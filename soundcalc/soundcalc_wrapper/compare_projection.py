"""Compare the fixed S3-B map with two S3-A cubic-message buses.

Run with python -m soundcalc_wrapper.compare_projection from soundcalc.
The bus is a sizing experiment only. It is never emitted as deployment data.
"""

import argparse

from . import stages
from .projection import Factor, entries_by_mode, optimize, schedule


def fmas(circuit, result):
    """Count live field multiply-adds before register packing and padding."""
    _, nodes = schedule(circuit.ops, result)
    return sum(max(1, width) for width, _ in nodes.values())


def bus_cost(entries, log_slots):
    """Route the 90 triples through a tagged copy of the cubic messages.

    The tags are public slot indices. The scalar bus reserves four slots
    per triple in the unused witness band at 28160. Assertion rows use
    these indices but have no output wires. The compressed variant uses
    the three spare wires immediately after the absorbing S-boxes.
    """
    # The smaller alternative projects triples with (1, lambda, lambda²)
    # after commitment. Align the copies with the absorbing permutation,
    # using three of its seven unused tail cells.
    tiles = {}
    for row, _, wire, _ in entries:
        i, j = divmod(wire - 3072, 8)
        if row >= 28672 and 0 <= i < 90 and j < 3:
            if tiles.setdefault(i, row // 128) != row // 128:
                raise ValueError("cubic record split across permutations")
    if len(set(tiles.values())) != 90 or log_slots not in (7, 9):
        raise ValueError("unsupported bus shape")
    copies = {}
    for i in range(90):
        start = 28160 + 4 * i if log_slots == 9 else 128 * tiles[i] + 121
        for j in range(3):
            copies[3072 + 8 * i + j] = start + j
    occupied = set(copies.values())
    touched = set()
    rewired = {}
    for (row, column, wire, lane), value in entries.items():
        if wire in occupied:
            raise ValueError("bus overlaps a live wire")
        if row >= 28672 and wire in copies:
            touched.add(wire)
            wire = copies[wire]
        rewired[row, column, wire, lane] = value
    if len(touched) != 270:
        raise ValueError("incomplete bus")

    # Both terminal MLEs share the lookup point.
    # Slots 296..304 stand for fresh coins in this independent circuit.
    bus = Factor()
    for i in range(11):
        bus.intern(-300 - i)

    def triple_claim(source):
        # 296 is lambda, 298..304 are the lookup point. The source and
        # destination lanes repeat across all records, independent of i.
        weights = bus.eq(298, 7)
        lanes = [1, 296, bus.fma(296, 296)]
        if source:
            lane = bus.dot(zip(lanes, bus.eq(19, 3)[:3]))
            low = bus.eq(22, 6)
            total = bus.dot(
                (34 + i, bus.dot(zip(low, weights[64 * i : 90]))) for i in range(2)
            )
        else:
            lane = bus.dot(zip(lanes, bus.eq(19, 7)[121:124]))
            mid = bus.eq(26, 2)
            total = bus.dot(
                (weights[i], bus.fma(mid[tile % 4], 28 + tile // 4))
                for i, tile in tiles.items()
            )
        return bus.fma(lane, total)

    def claim(base, shift):
        lane = bus.dot(zip(bus.eq(296, 2)[:3], bus.eq(19, 2)[:3]))
        if shift == 3:
            lane = bus.fma(lane, bus.eq(21, 1)[0])
        low = bus.eq(19 + shift, 9 - shift)
        weights = bus.eq(298, 7)
        terms = []
        for start in range(0, 90, len(low)):
            coefficient = 28 + ((base + (start << shift)) >> 9)
            terms.append((coefficient, bus.dot(zip(low, weights[start:90]))))
        return bus.fma(lane, bus.dot(terms))

    if log_slots == 7:
        left, right = triple_claim(True), triple_claim(False)
    else:
        left, right = claim(3072, 3), claim(28160, 2)
    terminals = bus.fma(305, left, bus.fma(306, right))
    # One more addition combines this projection with the existing one.
    return fmas(*optimize(rewired)), fmas(bus, terminals) + 1


def family_costs(entries, mode, full):
    """Measure marginal costs, keeping the common S-box template fixed.

    Dropping a band is an offline diagnostic. Since subexpressions are
    shared and the optimizer runs again, the differences are not additive.
    """
    leaf, path = (407, 536) if mode == "NonZk" else (459, 609)
    ranges = [
        ("control", 0, 1536),
        ("equality and masks", 1536, 3072),
        ("cubic rounds", 3072, 3840),
        ("powers and bits", 3840, 6528),
        ("checkpoints and terminal", 6528, 7168),
        ("linear functional", 7168, 11264),
        ("query bands", 11264, 28160),
        ("assertions", 28160, 28672),
        ("transcript inputs", 28672, 128 * leaf),
        ("leaf inputs", 128 * leaf, 128 * path),
        ("path inputs", 128 * path, 1 << 17),
    ]
    for family, start, end in ranges:
        # The Y diagonal identifies occupied tiles even without input rows.
        remaining = {
            key: value
            for key, value in entries.items()
            if not start <= key[0] < end
            or (key[0] >= 28672 and key[0] % 128 == 0 and key[1] == 3)
        }
        yield family, full - fmas(*optimize(remaining))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--families", action="store_true", help="measure marginal wiring costs"
    )
    args = parser.parse_args()
    modes, cpu = stages.profiles()
    outer = stages.stage_b(cpu)
    for mode, entries in zip(("NonZk", "Zk"), entries_by_mode(), strict=True):
        profile = modes[mode]
        inner = stages.stage_a(profile, mode == "Zk")
        size = stages.transport(outer, mode)[0]
        for log_slots in (7, 9):
            bus, extra = stages.bus_estimate(outer, log_slots)
            residual, claims = bus_cost(entries, log_slots)
            print(
                f"{mode} S3-A {1<<log_slots} slots {residual}+{claims} FMAs excluding lookup verification, "
                f"{size+extra} B max, {stages.compose(inner, bus).bits:.6f} bits"
            )
        full = fmas(*optimize(entries))
        print(
            f"{mode} S3-B {full} FMAs, "
            f"{size} B max, {stages.compose(inner, outer).bits:.6f} bits"
        )
        if args.families:
            for family, delta in family_costs(entries, mode, full):
                print(f"  {family} {delta} marginal FMAs")


if __name__ == "__main__":
    main()
