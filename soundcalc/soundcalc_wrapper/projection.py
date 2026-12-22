"""Exact factorization of Stage B's fixed wiring into Goldilocks^3 FMAs.

This is offline deployment data. The prover never supplies an instruction.
Index order is little endian: bits 0..8 are local to a 512-slot block (three
permutation tiles at 128k with partial rounds at 384 + 32k), bits 9..16
select the block and the terminal coefficient.
"""

import heapq
import subprocess
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

from .field import P
from .poseidon2 import DIAG, M4, constants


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
            else [(z,)]
            if z
            else []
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
                            key=lambda pair: (min(pair), max(pair), 0) in out.ids,
                        )
                        t.remove(a)
                        t.remove(b)
                        t.append(out.fma(a, b))
                    pairs.append((t[0], t[1] if len(t) > 1 else 1))
                val[i] = out.dot(pairs)
        return val[i]

    return out, resolve(r)


def graph(ops, r, chunk=10):
    """Keep unshared partial sums on the stack within a dot product.

    Long chains are emitted in chunks right after their operands, so a
    chain never holds more than one chunk of operands live.
    """
    refs = Counter([r])
    for i in reversed(range(len(ops))):
        if refs[i] and isinstance(ops[i], tuple):
            refs.update(ops[i])
    order = {}
    fresh = iter(range(len(ops), 1 << 62))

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
        terms.reverse()
        visit(acc)
        for start in range(0, len(terms), chunk):
            part = terms[start : start + chunk]
            for a, b in part:
                visit(a)
                visit(b)
            dest = i if start + chunk >= len(terms) else next(fresh)
            order[dest] = [acc, *[j for t in part for j in t]]
            acc = dest

    visit(r)
    return order


# Tag in bits 253..255. Each inner product is [dst, initial, a0, b0, ...].
# A plain product (0) omits the initial register. The other tags pack
# multiple independent dot products plus a spare multiply where it fits.
SHAPES = [(0,) * 7, (1,) * 5 + (0,), (2,) * 3 + (0,), (4,) * 2 + (0,), (10,)]


def schedule(ops, r, window=48):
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
        # Prefer full bundles, saving multiplies for spare slots, but only
        # among nodes close to the earliest ready one in program order.
        first = min(ready[k][0][0] for k in ready if ready[k])

        def near(k):
            return sum(1 for o, _ in ready[k] if o < first + window)

        def rank(k):
            return (near(k) < shapes[k].count(k), k == 0, ready[k][0][0])

        k = min((k for k in ready if ready[k] and ready[k][0][0] < first + window), key=rank)
        batch = []
        for lane in shapes[k]:
            if not ready[lane] or ready[lane][0][0] >= first + window:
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


# A page carries 24,512 payload bytes (766 words) under EIP-170.
PAGE_WORDS = 766
MAX_PAGES = 4


def pack(ops, result, window=2048):
    batches, nodes = schedule(ops, result, window)
    refs = Counter(j for _, t in nodes.values() for j in t)
    regs = {i: i for i in range(296)}
    literals = [i for i in sorted(refs) if i >= 296 and i not in nodes]
    # Four base-field literals per word. All constants fit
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
    raw = b"".join(v.to_bytes(8, "big") for v in values)
    constants = [int.from_bytes(raw[i : i + 32], "big") for i in range(0, len(raw), 32)]
    words = len(code) + len(constants) + 2
    if len(constants) + 2 > PAGE_WORDS or words > MAX_PAGES * PAGE_WORDS:
        raise ValueError(f"projection exceeds {MAX_PAGES} data pages: {words} words")
    return [len(values), regs[result], *constants, *code]


# Stage B layout: 512-slot blocks hold three permutation tiles. Tile k has
# 128 full-round S-boxes at 128k and 22 partial-round S-boxes at 384 + 32k.
SIZE, BLOCK = 1 << 17, 512
ME = [[M4[i % 4][j % 4] * (1 + (i // 4 == j // 4)) for j in range(16)] for i in range(16)]


def sbox_slot(i):
    """Tile-local slot of S-box i: (partial, offset)."""
    if i < 64:
        return False, i
    if i < 86:
        return True, i - 64
    return False, i - 22


class StageB(Factor):
    """Contract the Stage B wiring on the WHIR terminal tensor."""

    def tables(self):
        # Row bits 0..8 come from the point, 9..16 select the block.
        # Witness bits 0..8 come from the fold coins, 9..16 select poly.
        self.r0, self.r1, self.r2 = (self.eq(i, w) for i, w in [(2, 3), (5, 4), (9, 2)])
        self.r3 = [self.fma(i, j) for j in self.eq(15, 4) for i in self.eq(11, 4)]
        self.x0, self.x1, self.x2 = (self.eq(i, w) for i, w in [(19, 3), (22, 4), (26, 2)])
        self.poly = list(range(28, 284))
        self.mix = [1, 285, 286, 287]
        self.public = [1] + list(range(288, 296))
        # Weights of a tile-local full-round index and a partial index
        # inside tile k (bits 5..6) of the partial quarter (bits 7..8 = 3).
        self.rf = [self.fma(self.r0[i % 8], self.r1[i >> 3]) for i in range(128)]
        self.xf = [self.fma(self.x0[i % 8], self.x1[i >> 3]) for i in range(128)]
        lo_r, lo_x = self.eq(5, 2), self.eq(22, 2)
        self.rp = [self.fma(self.r0[i % 8], lo_r[i >> 3]) for i in range(22)]
        self.xp = [self.fma(self.x0[i % 8], lo_x[i >> 3]) for i in range(22)]
        self.gr, self.gx = self.eq(7, 2), self.eq(24, 2)
        # Input lanes enter the first full round through the external layer.
        # Output lanes leave the last full round through it.
        self.left = [self.dot((self.intern(ME[l][m]), self.rf[l]) for l in range(16)) for m in range(16)]
        self.right = [
            self.dot((self.intern(ME[m][l]), self.xf[112 + l]) for l in range(16)) for m in range(16)
        ]

    def external(self, v):
        m = [
            self.dot((self.intern(k), x) for k, x in zip(row, v[i : i + 4]))
            for i in range(0, 16, 4)
            for row in M4
        ]
        return [self.fma(1, x, self.dot((1, y) for y in m[i % 4 :: 4])) for i, x in enumerate(m)]

    def interior(self):
        """Tile-local bilinear pieces, independent of the tile and block.

        Returns (F row, F cell), (F, P), (P, F), (P, P) contractions of the
        S-box inputs (column 0) and outputs (column 3), and the row-weighted
        round keys of both quarters.
        """
        keys = constants()
        f = [0] * 16
        p = [0] * 16
        pairs = {(a, b): [] for a in "FP" for b in "FP"}
        rc = {"F": [], "P": []}

        def sbox(i, lane):
            partial, at = sbox_slot(i)
            kind = "P" if partial else "F"
            weight = (self.rp if partial else self.rf)[at]
            pairs[kind, "F"].append((weight, f[lane]))
            pairs[kind, "P"].append((weight, p[lane]))
            rc[kind].append((weight, self.intern(keys[i])))
            f[lane], p[lane] = (0, self.xp[at]) if partial else (self.xf[at], 0)

        i = 0
        for rnd in range(30):
            if 4 <= rnd < 26:
                sbox(i, 0)
                i += 1
                for v in (f, p):
                    total = self.dot((1, x) for x in v)
                    v[:] = [self.fma(self.intern(d), x, total) for d, x in zip(DIAG, v)]
            else:
                for lane in range(16):
                    sbox(i, lane)
                    i += 1
                if rnd < 29:
                    f[:], p[:] = self.external(f), self.external(p)
        if i != 150:
            raise ValueError("unexpected permutation shape")
        q = {k: self.dot(v) for k, v in pairs.items()}
        # Column 3 is the S-box output in its own row.
        y_f = self.dot(zip(self.rf, self.xf))
        y_p = self.dot(zip(self.rp, self.xp))
        return q, y_f, y_p, {k: self.dot(v) for k, v in rc.items()}

    def permutations(self, perms):
        """Sum the interiors of every tile, grouped by block occupancy."""
        q, y_f, y_p, rc = self.interior()
        mix0, mix3 = self.mix[0], self.mix[3]
        h, hx = self.r2, self.x2
        joint, rows = [], []
        for k in range(3):
            # Row weight of F/P quarters and witness weight of F/P quarters.
            rw = {"F": h[k], "P": self.fma(self.gr[k], h[3])}
            xw = {"F": hx[k], "P": self.fma(self.gx[k], hx[3])}
            body = self.dot(
                (self.fma(q[a, b], mix0), self.fma(rw[a], xw[b])) for a in "FP" for b in "FP"
            )
            body = self.fma(
                mix3,
                self.dot([(y_f, self.fma(rw["F"], xw["F"])), (y_p, self.fma(rw["P"], xw["P"]))]),
                body,
            )
            joint.append(body)
            rows.append(self.dot((rc[a], rw[a]) for a in "FP"))
        blocks = defaultdict(set)
        for base in perms:
            blocks[base // BLOCK].add(base % BLOCK // 128)
        by_set = defaultdict(list)
        for b, ks in blocks.items():
            by_set[tuple(sorted(ks))].append(b)
        unit = self.fma(self.fma(self.x0[0], self.x1[0]), self.fma(self.x2[0], self.poly[0]))
        total = 0
        for ks, bs in sorted(by_set.items()):
            j = self.dot((1, joint[k]) for k in ks)
            r = self.dot((1, rows[k]) for k in ks)
            jsum = self.dot((self.r3[b], self.poly[b]) for b in bs)
            rsum = self.dot((self.r3[b], 1) for b in bs)
            total = self.fma(jsum, j, total)
            total = self.fma(self.fma(rsum, unit), self.fma(r, mix0), total)
        return total

    def factors(self, r, x):
        """Row and witness factors of an exported index."""
        if r >= SIZE:
            f, m = (r - SIZE) & ~127, (r - SIZE) & 127
            row = (self.left[m], 1, self.r2[f % BLOCK >> 7], self.r3[f >> 9])
        else:
            row = (self.r0[r % 8], self.r1[r >> 3 & 15], self.r2[r >> 7 & 3], self.r3[r >> 9])
        if x >= SIZE:
            f, m = (x - SIZE) & ~127, (x - SIZE - 112) & 127
            col = (self.right[m], 1, self.x2[f % BLOCK >> 7], self.poly[f >> 9])
        else:
            col = (self.x0[x % 8], self.x1[x >> 3 & 15], self.x2[x >> 7 & 3], self.poly[x >> 9])
        return row, col

    def build(self, entries, perms):
        self.tables()
        body = self.permutations(perms)
        table = {}
        for (r, c, x, j), v in entries.items():
            (ra, rb, rt, rB), (xa, xb, xt, xB) = self.factors(r, x)
            key = (
                self.fma(self.mix[c], self.public[j]),
                ra,
                xa,
                xb,
                rb,
                self.fma(rt, xt),
                xB,
                rB,
            )
            if key in table:
                raise ValueError("ambiguous sparse tensor key")
            table[key] = self.intern(v)
        # Eliminate one factor at a time. Identical sparse slices share a
        # single subexpression even across columns and queries.
        while len(next(iter(table))):
            groups = defaultdict(list)
            for k, v in table.items():
                groups[k[1:]].append((k[0], v))
            table = {k: self.dot(terms) for k, terms in groups.items()}
        return self.fma(1, table[()], body)


def optimize(entries, perms):
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 100000))
    circuit = StageB()
    root = circuit.build(entries, perms)
    for _ in range(6):
        circuit, root = rewrite(circuit, root)
    return circuit, root


def compile_map(entries, perms):
    circuit, root = optimize(entries, perms)
    return pack(circuit.ops, root)


def parse(lines):
    """Read the sparse affine export of both inner profiles."""
    maps, perms = [{}, {}], [[], []]
    for line in lines:
        t = line.split()
        if t[0] == "P":
            perms[int(t[1])].append(int(t[2]))
            continue
        m, j, r, c, x, v = t
        maps[int(m)][int(r), int(c), int(x), int(j)] = int(v, 16)
    return maps, perms


ROOT = Path(__file__).resolve().parents[2]
GENERATED = ROOT / "contracts/src/generated"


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
    return parse(raw.splitlines())


def digest(data):
    return bytes.fromhex(
        subprocess.check_output(
            ["cast", "keccak"], input="0x" + data.hex(), text=True
        ).strip()[2:]
    )


def page_root(data):
    """Ordered codehash chain of STOP-prefixed ABI pages.

    The high byte of the ABI offset 32 doubles as STOP.
    """
    root = bytes(32)
    step = 32 * PAGE_WORDS
    for at in range(0, len(data), step):
        part = data[at : at + step]
        code = (32).to_bytes(32, "big") + (len(part) // 32).to_bytes(32, "big") + part
        root = digest(root + digest(code))
    return root


def generate(active, check):
    """Compile both maps. Returns (mode, root, pages, words) per profile."""
    maps, perms = entries_by_mode()
    out = []
    for m, name in enumerate(("nonzk", "zk")):
        blocks = {(r - SIZE if r >= SIZE else r) >> 9 for r, _, _, _ in maps[m]}
        if max(blocks) >= active[m] or any(f % 128 or f >= SIZE for f in perms[m]):
            raise ValueError("unexpected Stage B layout")
        words = compile_map(maps[m], perms[m])
        data = b"".join(w.to_bytes(32, "big") for w in words)
        path = GENERATED / f"{name}.bin"
        if check:
            if not path.exists() or path.read_bytes() != data:
                raise ValueError(f"stale projection {path}")
        else:
            path.write_bytes(data)
        pages = -(-len(words) // PAGE_WORDS)
        out.append((name, page_root(data).hex(), pages, len(words)))
    return out
