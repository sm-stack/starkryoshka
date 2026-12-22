"""Independent replay of the packed map after product reassociation."""

from soundcalc_wrapper.field import P
from soundcalc_wrapper.projection import Circuit, pack, rewrite


def replay(words, inputs):
    count, result, *body = words
    assert count % 4 == 0
    pool = b"".join(word.to_bytes(32, "big") for word in body[: 3 * count // 4])
    values = [None] * 2048
    values[:296] = inputs
    for offset in range(0, len(pool), 24):
        values[296 + offset // 24] = int.from_bytes(pool[offset : offset + 24], "big")
    shapes = [(0,) * 7, (1,) * 5 + (0,), (2,) * 3 + (0,), (4, 4, 0), (10,)]
    for word in body[3 * count // 4 :]:
        lanes = iter((word >> (11 * i)) & 2047 for i in range(23))
        for n in shapes[word >> 253]:
            destination = next(lanes)
            acc = values[next(lanes)] if n else 0
            for _ in range(max(1, n)):
                acc += values[next(lanes)] * values[next(lanes)]
            values[destination] = acc % P
            assert values[:2] == [0, 1]
    return values[result]


def test_rewrite_and_pack():
    # Force shared products, a square, repeated factors, long dot products,
    # short final bundles, and register reuse at the last read.
    original = Circuit()
    shared = original.fma(2, 2)
    total = original.fma(3, shared, original.intern(P - 77))
    for i in range(4, 200, 7):
        partial = original.dot((j, j + 1) for j in range(i, i + 7))
        total = original.fma(shared, partial, original.fma(i, i + 1, total))
    circuit, root = original, total
    for _ in range(6):
        circuit, root = rewrite(circuit, root)
    words = pack(circuit.ops, root)
    for seed in (0, 1, P - 1, 673):
        values = [0, 1] + [pow(seed, i, P) for i in range(1, 295)]
        actual = replay(words, values)
        for op in original.ops[296:]:
            if isinstance(op, tuple):
                a, b, c = op
                op = (values[a] * values[b] + values[c]) % P
            values.append(op)
        assert actual == values[total]
