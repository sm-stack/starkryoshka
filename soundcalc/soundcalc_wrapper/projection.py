"""Scalar Goldilocks FMA scheduling. Deployment maps require the G2 circuit."""

import heapq
from collections import Counter, defaultdict
from itertools import combinations

from .field import P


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
    if len(constants) + 2 > 766 or len(code) + len(constants) + 2 > 2298:
        raise ValueError("projection exceeds three data pages")
    return [len(values), regs[result], *constants, *code]
