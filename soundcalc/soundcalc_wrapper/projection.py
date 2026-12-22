"""Exact factorization of Stage B's fixed multilinear wiring into field FMAs.

This is offline deployment data. The prover never supplies an instruction.
Index order is little endian, with bits 0..6 local to a permutation, 7..8
selecting a tile in a WHIR block, and 9..16 indexing the final polynomial.
"""

import heapq
import subprocess
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

from .field import P
from .poseidon2 import DIAG, M4, constants

ROOT = Path(__file__).resolve().parents[2]
M = [[M4[i % 4][j % 4] * (1 + (i // 4 == j // 4)) for j in range(8)] for i in range(8)]


def inverse():
    a = [r + [int(i == j) for j in range(8)] for i, r in enumerate(M)]
    for i, row in enumerate(a):
        k = pow(row[i], -1, P)
        row[:] = [v * k % P for v in row]
        for j, r in enumerate(a):
            if i != j:
                r[:] = [(x - r[i] * y) % P for x, y in zip(r, row)]
    return [r[8:] for r in a]


def transform(a, output):
    """Pull first/last diffusion through the dot product just once per template."""
    groups = defaultdict(lambda: [0] * 8)
    for r, c, x, j in list(a):
        if not output and r >= 28672 and r % 128 < 8 and c == 0:
            groups[r // 128 * 128, c, x, j][r % 128] = a.pop((r, c, x, j))
        elif output and x >= 28672 and 113 <= x % 128 < 121:
            groups[r, c, x // 128 * 128 + 113, j][x % 128 - 113] = a.pop((r, c, x, j))
    inv = inverse()
    if output:
        inv = list(zip(*inv))
    for (r, c, x, j), y in groups.items():
        for i, row in enumerate(inv):
            v = sum(k * z for k, z in zip(y, row)) % P
            if v:
                a[r + i * (not output), c, x + i * output, j] = v


class Circuit:
    """Hash-cons arithmetic, then recycle registers at their last read."""

    def __init__(self):
        # zero, one, 17 row coins, 9 fold coins, 256 coefficients,
        # four column weights and eight Goldilocks lanes.
        self.ops = [0, 1] + list(range(-1, -295, -1))
        self.ids = {k: i for i, k in enumerate(self.ops)}

    def intern(self, op):
        if op not in self.ids:
            self.ids[op] = len(self.ops)
            self.ops.append(op)
        return self.ids[op]

    def fma(self, a, b, c=0):
        if not a or not b:
            return c
        if a > b:
            a, b = b, a
        if a == 1:
            if not c:
                return b
            if b > c:
                b, c = c, b
        return self.intern((a, b, c))

    def dot(self, pairs):
        value = 0
        for a, b in sorted((min(a, b), max(a, b)) for a, b in pairs):
            value = self.fma(a, b, value)
        return value

    def eq(self, start, n):
        out = [1]
        for x in range(start, start + n):
            y = self.fma(self.intern(P - 1), x, 1)
            out = [self.fma(z, w) for z in (y, x) for w in out]
        return out

    def diffusion(self, v, transpose=False):
        matrix = zip(*M) if transpose else M
        return [self.dot((self.intern(k), x) for k, x in zip(row, v)) for row in matrix]

    def interior(self, r, x, mix, unit, tiles, high, mid, poly):
        """Contract every aligned S-box interior with the same low tensor."""
        # The first eight inputs (including keys) remain in the sparse map.
        pairs = []
        state = self.diffusion(x[:8])
        cursor = 8
        for i in range(1, 65):
            partial = 4 <= i < 61
            for j in range(1 if partial else 8):
                pairs.append((r[cursor], state[j]))
                state[j] = x[cursor]
                cursor += 1
            if partial:
                total = self.dot((1, v) for v in state)
                state = [
                    self.fma(self.intern(k), v, total) for k, v in zip(DIAG, state)
                ]
            elif i < 64:
                state = self.diffusion(state)
        if cursor != 121 or len(constants()) != cursor:
            raise ValueError("unexpected permutation shape")
        y = self.dot(zip(r[:121], x[:121]))
        body = self.fma(mix[3], y, self.dot(pairs))
        rc = self.dot((u, self.intern(v)) for u, v in zip(r[8:], constants()[8:]))
        # Sum the row and joint row/witness weights over occupied tiles.
        by_block = defaultdict(list)
        for t in sorted(tiles):
            by_block[t >> 2].append(t % 4)
        joint = self.dot(
            (self.fma(high[b], poly[b]), self.dot(mid[i] for i in indices))
            for b, indices in by_block.items()
        )
        row = self.dot(
            (high[b], self.dot((mid[i][0], 1) for i in indices))
            for b, indices in by_block.items()
        )
        return self.fma(body, joint, self.fma(rc, self.fma(unit, row)))

    def geometric(self, table, row, witness, mix):
        """Extract affine geometric series from bit recomposition and ZK lifting.

        Use all-or-nothing checks on the actual coefficients. On each
        aligned interval the weighted sum is a product of binomials.
        """
        families = [(2, 0, 1, range(191)), (10, -1, -1, range(3813, 5632))]
        total = 0
        for base, offset, sign, indices in families:
            powers = {(offset + sign * pow(base, i, P)) % P: i for i in indices}
            groups = defaultdict(list)
            for (r, c, x, j), v in table.items():
                if not j and v in powers:
                    # ZK lifting occupies every other row. Bit recomposition
                    # allocates its bits from high to low.
                    if base == 10:
                        groups[x, c, r - 2 * powers[v]].append((r, powers[v]))
                    else:
                        groups[r, c, x + powers[v]].append((x, powers[v]))
            for (fixed, c, _), terms in groups.items():
                if len(terms) < 16:
                    continue
                terms.sort()
                acc = 0
                stride = int(base == 10)
                at = 0
                while at < len(terms):
                    first, exp = terms[at]
                    width = 0
                    while (
                        width + stride < 9
                        and not (first >> (width + stride)) & 1
                        and at + (2 << width) <= len(terms)
                        and terms[at + (2 << width) - 1][0]
                        == first + ((2 << width) - 1) * (1 << stride)
                    ):
                        width += 1
                    scale = self.intern(sign * pow(base, exp, P) % P)
                    for bit in range(width):
                        coin = (3 if stride else 19) + bit
                        factor = pow(base, (1 if stride else -1) * (1 << bit), P)
                        scale = self.fma(
                            scale, self.fma(coin, self.intern((factor - 1) % P), 1)
                        )
                    scale = self.fma(1, scale, self.intern(offset % P))
                    weight = (
                        row(first, width, stride) if stride else witness(first, width)
                    )
                    acc = self.fma(weight, scale, acc)
                    at += 1 << width
                weight = witness(fixed, 0) if stride else row(fixed, 0, 0)
                total = self.fma(acc, self.fma(weight, mix[c]), total)
                for pos, _ in terms:
                    r, x = (pos, fixed) if stride else (fixed, pos)
                    del table[r, c, x, 0]
        return total

    def build(self, entries):
        a = {}
        tiles = set()
        for (r, c, x, j), v in entries.items():
            if r >= 28672:
                tiles.add(r >> 7)
                if r % 128 >= 8 or c == 3:
                    continue
            a[r, c, x, j] = v
        transform(a, False)
        transform(a, True)
        r0, r1, r2 = (self.eq(i, w) for i, w in [(2, 3), (5, 4), (9, 2)])
        r3 = [self.fma(i, j) for j in self.eq(15, 4) for i in self.eq(11, 4)]
        x0, x1, x2 = (self.eq(i, w) for i, w in [(19, 3), (22, 4), (26, 2)])
        poly = list(range(28, 284))
        mix = [1, 285, 286, 287]
        public = [1] + list(range(288, 296))
        rlow = [self.fma(i, j) for j in r1 for i in r0]
        xlow = [self.fma(i, j) for j in x1 for i in x0]
        unit = self.fma(self.fma(xlow[0], x2[0]), poly[0])
        body = self.interior(rlow, xlow, mix, unit, tiles, r3, list(zip(r2, x2)), poly)
        left = self.diffusion(r0, True)
        right = self.diffusion(xlow[113:121])

        def suffix(start, i, width, stride):
            weight = self.eq(start, 1)[i % 2] if stride else 1
            for bit in range(width + stride, 9):
                weight = self.fma(weight, self.eq(start + bit, 1)[(i >> bit) & 1])
            return weight

        def row(i, width, stride):
            h = r3[i >> 9]
            if i >= 28672:
                if width or stride:
                    raise ValueError("geometric interval crosses input diffusion")
                return self.fma(
                    left[i % 8], self.fma(r1[0], self.fma(r2[i // 128 % 4], h))
                )
            return self.fma(h, suffix(2, i, width, stride))

        def witness(i, width):
            if i >= 28672 and 113 <= i % 128 < 121:
                if width:
                    raise ValueError("geometric interval crosses output diffusion")
                return self.fma(
                    right[i % 128 - 113], self.fma(x2[i // 128 % 4], poly[i >> 9])
                )
            return self.fma(poly[i >> 9], suffix(19, i, width, 0))

        body = self.fma(1, body, self.geometric(a, row, witness, mix))
        # Eliminate one group of bits at a time. Identical sparse slices
        # share a single subexpression even across columns and queries.
        table = {}
        for (r, c, x, j), v in a.items():
            u, w = x0[x % 8], x1[x // 8 % 16]
            if x >= 28672 and 113 <= x % 128 < 121:
                u, w = right[x % 128 - 113], 1
            t = (left if r >= 28672 else r0)[r % 8]
            key = (
                self.fma(mix[c], public[j]),
                t,
                u,
                self.fma(w, r1[r // 8 % 16]),
                self.fma(x2[x // 128 % 4], r2[r // 128 % 4]),
                poly[x >> 9],
                r3[r >> 9],
            )
            if key in table:
                raise ValueError("ambiguous sparse tensor key")
            table[key] = self.intern(v)
        while len(next(iter(table))):
            groups = defaultdict(list)
            for k, v in table.items():
                groups[k[1:]].append((k[0], v))
            table = {k: self.dot(terms) for k, terms in groups.items()}
        return self.fma(1, table[()], body)


class Factor(Circuit):
    """Fold repeated operands in a dot product before materializing its sum."""

    def dot(self, terms):
        t = sorted((min(a, b), max(a, b)) for a, b in terms if a and b)
        if len(t) < 2:
            return Circuit.dot(self, t)
        if len(t) == 2 and t[0][0] == 1:
            return self.fma(*t[1], t[0][1])
        # combine repeated products by most frequent operand
        counter = Counter(k for a, b in t for k in dict.fromkeys((a, b)) if k != 1)
        while counter:
            v, n = counter.most_common(1)[0]
            if n < 2:
                break
            group = [b if a == v else a for a, b in t if v in (a, b)]
            for k in set(group):
                if k in counter:
                    counter[k] -= group.count(k)
            del counter[v]
            t = [(a, b) for a, b in t if v not in (a, b)]
            t.append((v, Circuit.dot(self, [(1, x) for x in group])))
        return Circuit.dot(self, t)


def rewrite(c, r):
    """Reassociate single-use chains. Never duplicate a shared subexpression.

    Flatten only pure products and the additive spine of a multiply-add.
    Prefer factors that already have a register in the new DAG.
    """
    ops = c.ops
    refs = Counter([r])
    for i in reversed(range(len(ops))):
        if refs[i] and isinstance(ops[i], tuple):
            refs.update(ops[i])

    def expand(i):
        if not isinstance(ops[i], tuple):
            return [i]
        a, b, z = ops[i]
        if not z and refs[i] == 1:
            return expand(a) + expand(b)
        return [i]

    def flatten(i):
        a, b, z = ops[i]
        return [tuple(sorted(j for j in expand(a) + expand(b) if j != 1))] + (
            flatten(z)
            if z and refs[z] == 1 and isinstance(ops[z], tuple)
            else [(z,)] if z else []
        )

    val = {0: 0, 1: 1}
    out = Factor()

    def resolve(i):
        if i not in val:
            if isinstance(ops[i], int):
                val[i] = out.intern(ops[i])
            else:
                pairs = []
                for term in flatten(i):
                    t = sorted(resolve(j) for j in term)
                    if not t:
                        t = [1]
                    while len(t) > 2:
                        a, b = max(
                            combinations(t, 2),
                            key=lambda pair: ((min(pair), max(pair), 0) in out.ids),
                        )
                        t.remove(a)
                        t.remove(b)
                        t.append(out.fma(a, b))
                    pairs.append((t[0], t[1] if len(t) > 1 else 1))
                val[i] = out.dot(pairs)
        return val[i]

    return out, resolve(r)


def graph(ops, r):
    """Keep unshared partial sums on the stack within a dot product."""
    refs = Counter([r])
    for i in reversed(range(len(ops))):
        if refs[i] and isinstance(ops[i], tuple):
            refs.update(ops[i])
    order = {}

    def visit(i):
        if i in order or not isinstance(ops[i], tuple):
            return
        acc = i
        terms = []
        while True:
            a, b, acc = ops[acc]
            terms.append((a, b))
            if acc == 0 or refs[acc] > 1 or not isinstance(ops[acc], tuple):
                break
        for j in [acc] + [j for t in terms[::-1] for j in t]:
            visit(j)
        order[i] = [acc, *[j for t in terms[::-1] for j in t]]

    visit(r)
    return order


# Tag in bits 253..255. Each inner product is [dst, initial, a0, b0, ...].
# A plain product (0) omits the initial register. The other tags pack
# multiple independent dot products plus a spare multiply where it fits.
SHAPES = [(0,) * 7, (1,) * 5 + (0,), (2,) * 3 + (0,), (4,) * 2 + (0,), (10,)]


def schedule(ops, r):
    """List-schedule ready expressions with stable topological tie breaking."""
    dots = graph(ops, r)
    batches = []
    nodes = {}
    for i, (acc, *operands) in dots.items():
        n = len(operands) // 2
        while n:
            j = next(k for k in (10, 4, 2, 1) if k <= n)
            # Negative IDs denote partial sums internal to this dot.
            dest = i if j == n else -len(nodes) - 1
            nodes[dest] = (0 if j == 1 and not acc else j, [acc, *operands[: 2 * j]])
            operands = operands[2 * j :]
            n -= j
            acc = dest
    pending = {i: sum(j in nodes for j in t) for i, (k, t) in nodes.items()}
    users = defaultdict(list)
    order = {i: idx for idx, i in enumerate(nodes)}
    ready = {k: [] for k in [0, 1, 2, 4, 10]}
    for i, (k, t) in nodes.items():
        for j in t:
            users[j].append(i)
        if not pending[i]:
            heapq.heappush(ready[k], (order[i], i))
    shapes = {shape[0]: shape for shape in SHAPES}
    while any(ready.values()):

        # Prefer full bundles, saving multiplies for spare slots.
        def rank(k):
            return (len(ready[k]) < shapes[k].count(k), k == 0, ready[k][0][0])

        k = min((k for k in ready if ready[k]), key=rank)
        batch = []
        for lane in shapes[k]:
            if not ready[lane]:
                batch.append(None)
                continue
            _, i = heapq.heappop(ready[lane])
            batch.append(i)
            for user in users[i]:
                pending[user] -= 1
                if not pending[user]:
                    heapq.heappush(ready[nodes[user][0]], (order[user], user))
        batches.append((SHAPES.index(shapes[k]), batch))

    if sum(i is not None for _, batch in batches for i in batch) != len(nodes):
        raise ValueError("incomplete projection schedule")
    return batches, nodes


def pack(ops, result):
    batches, nodes = schedule(ops, result)
    refs = Counter(j for _, t in nodes.values() for j in t)
    regs = {i: i for i in range(296)}
    literals = [i for i in sorted(refs) if i >= 296 and i not in nodes]
    # Four 192-bit field constants in three words. All constants fit
    # inside page zero. Zero padding is never addressed.
    values = [ops[i] for i in literals]
    if any(not 0 <= v < P for v in values):
        raise ValueError("noncanonical projection literal")
    values.extend([0] * (-len(values) % 4))
    for i, node in enumerate(literals):
        regs[node] = 296 + i
    free = []
    size = 296 + len(values)
    code = []
    for tag, batch in batches:
        lanes = []
        for width, node in zip(SHAPES[tag], batch, strict=True):
            if node is None:
                lanes.extend([0] * (3 if width == 0 else 2 + 2 * width))
                continue
            kind, inputs = nodes[node]
            if kind != width:
                raise ValueError("wrong dot shape")
            slots = [regs[j] for j in inputs]
            for j in inputs:
                refs[j] -= 1
                if not refs[j] and j not in (0, 1):
                    free.append(regs[j])
            if not free:
                free.append(size)
                size += 1
            regs[node] = free.pop()
            lanes.extend([regs[node], *slots[int(width == 0) :]])
        if len(lanes) > 23 or size > 2048:
            raise ValueError("projection exceeds packed register format")
        code.append((tag << 253) + sum(v << (11 * i) for i, v in enumerate(lanes)))
    live = sum(max(1, k) for k, _ in nodes.values())
    padded = sum(sum(max(k, 1) for k in SHAPES[tag]) for tag, _ in batches)
    print(
        f"{live} live, {padded} padded FMAs, {size} registers, {len(values)} constants, {len(code)} bundles"
    )
    raw = b"".join(v.to_bytes(24, "big") for v in values)
    constants = [int.from_bytes(raw[i : i + 32], "big") for i in range(0, len(raw), 32)]
    if len(constants) + 2 > 766 or len(code) + len(constants) + 2 > 2298:
        raise ValueError("projection exceeds three data pages")
    return [len(values), regs[result], *constants, *code]


def optimize(entries):
    circuit = Factor()
    root = circuit.build(entries)
    for _ in range(6):
        circuit, root = rewrite(circuit, root)
    return circuit, root


def compile_map(entries):
    circuit, root = optimize(entries)
    return pack(circuit.ops, root)


def digest(data):
    return bytes.fromhex(
        subprocess.check_output(
            ["cast", "keccak"], input="0x" + data.hex(), text=True
        ).strip()[2:]
    )


def entries_by_mode():
    """Export the exact sparse affine map for each production layout."""
    raw = subprocess.check_output(
        [
            "cargo",
            "run",
            "--quiet",
            "--release",
            "-p",
            "starkryoshka-wrapper-core",
            "--features",
            "prover",
            "--example",
            "export_wiring",
        ],
        cwd=ROOT,
        text=True,
    )
    maps = [{}, {}]
    for line in raw.splitlines():
        m, j, r, c, x, v = line.split()
        maps[int(m)][int(r), int(c), int(x), int(j)] = int(v, 16)
    return maps


def generate(check):
    """Pin the ordered codehash chain of STOP-prefixed ABI pages.

    The high byte of the ABI offset 32 doubles as STOP. A page carries
    24,512 payload bytes plus two words under EIP-170.
    """
    roots = []
    for m, entries in enumerate(entries_by_mode()):
        tiles = {r >> 7 for r, _, _, _ in entries if r >= 28672}
        if tiles != set(range(224, 224 + (708, 769)[m])):
            raise ValueError("unexpected SIMD layout")
        words = compile_map(entries)
        # The bounded Lean decoder fixes its trip counts by mode. Reject
        # drift even when the resulting map would still fit three pages.
        count, bundles = ((524, 1539), (608, 1820))[m]
        if words[0] != count or len(words) != 2 + 3 * count // 4 + bundles:
            raise ValueError("update Stage B decoder dimensions before regenerating")
        data = b"".join(w.to_bytes(32, "big") for w in words)
        path = ROOT / "contracts/src/generated" / ("zk.bin" if m else "nonzk.bin")
        if check:
            if path.read_bytes() != data:
                raise ValueError(f"stale projection {path}")
        else:
            path.write_bytes(data)
        root = bytes(32)
        for at in range(0, len(data), 24512):
            part = data[at : at + 24512]
            code = (
                (32).to_bytes(32, "big") + (len(part) // 32).to_bytes(32, "big") + part
            )
            root = digest(root + digest(code))
        roots.append(root.hex())
    return roots
