"""Check every profile and print Markdown tables for review."""

import argparse
import math
import sys

from .field import verify_field
from .gas_model import estimate
from .profiles import analyze, load_profiles, mask_schedule, verify
from .zk import zk_dof_requirement
from .sizes import mask_tail_bytes, piop_bytes, piop_rounds, proof_size


def table(header, rows):
    print("| " + " | ".join(header) + " |")
    print("|" + "---|" * len(header))
    for row in rows:
        print("| " + " | ".join(map(str, row)) + " |")
    print()


def report(profiles, details=False):
    summary, sizes, gas, components, rounds = [], [], [], [], []
    expanded = []
    mask, error = mask_schedule()
    tails = 2 * mask_tail_bytes(mask, expected=False)
    for filename, p in sorted(
        profiles.items(),
        key=lambda item: (item[1].insecure_test_only, item[1].log_degree, item[1].log_inv_rate),
    ):
        try:
            a = analyze(p) if p.insecure_test_only else verify(p)
            if not p.insecure_test_only:
                private = verify(p, expanded=True)
                expanded.append([filename, private.whir.log_degrees[0], private.minimum,
                                 f"{private.bits:.6f}", zk_dof_requirement(private.whir)])
            w = a.whir
            expected, worst = proof_size(w, True), proof_size(w, False)
            g = estimate(w)
        except (ValueError, TypeError, ArithmeticError) as exc:
            raise ValueError(f"{filename}: {exc}") from exc
        label = "fast (INSECURE)" if p.insecure_test_only else f"n{p.log_degree}"
        if filename.startswith("comparison/"):
            label += " alt"
        summary.append(
            [
                label,
                p.log_inv_rate,
                p.explicit_m,
                p.folding_factors,
                p.domain_shrink,
                p.num_queries,
                a.minimum,
                f"{a.oods_bits:.3f}",
                f"{a.bits:.3f}",
                f"{w.log_grinding_overhead:.2f}",
                zk_dof_requirement(w),
            ]
        )
        sizes.append(
            [
                label,
                piop_rounds(p.log_degree),
                worst.piop,
                piop_bytes(p.log_degree, private=True),
                piop_bytes(p.log_degree, private=True) + tails,
                expected.dual,
                worst.dual,
                worst.whir_bytes,
                expected.single,
                worst.single,
                expected.saved,
                worst.saved,
            ]
        )
        gas.append(
            [
                label,
                g.total_bytes,
                g.calldata,
                g.execution,
                g.standard_tx_gas,
                g.eip7623_floor,
                g.safety_margin,
                g.eip7623_absorbed,
                g.l1_gas,
            ]
        )
        components.append(
            [
                label,
                g.decoding,
                g.memory,
                g.leaves,
                g.nodes,
                g.transcript,
                g.folding,
                g.sumcheck,
                g.piop,
                g.frontier,
                g.overhead,
            ]
        )
        if details:
            for term, e in {**a.errors, **a.piop}.items():
                rounds.append([label, term, f"{float(e):.14e}", f"{-math.log2(e):.6f}"])
    print("# Proth191_3 · WHIR JBR · Keccak-256\n")
    print(
        "Production query PoW 26/24 bits. Fast uses 8 bits for testing only. "
        "Union includes conservative OODS, one gate batch and one lookup. Private bounds include both mask openings.\n"
    )
    table(
        [
            "Profile",
            "b0",
            "m",
            "k",
            "Δ",
            "Queries",
            "Min bits",
            "OODS bits",
            "Union bits",
            "log2 work",
            "Min WHIR mask DOF",
        ],
        summary,
    )
    print("## Expanded private WHIR schedules (interactive bounds)\n")
    print(f"Each packed mask opening has {-math.log2(error):.6f} bits "
          f"and requires {zk_dof_requirement(mask)} WHIR mask dimensions.\n")
    table(["Schedule", "Log dimension", "Min bits", "Union bits", "Min mask DOF"], expanded)
    print("## Public proof bytes including GKR and nonces. Private GKR max includes both mask PCS tails.\n")
    table(
        [
            "Profile",
            "Rounds",
            "GKR",
            "Private prefix",
            "Private GKR max",
            "Dual avg",
            "Dual max",
            "WHIR max",
            "Single avg",
            "Single max",
            "L9 saved avg",
            "L9 saved max",
        ],
        sizes,
    )
    print("## Planning model for unexpanded dual proofs (not measured verifier gas)\n")
    table(
        [
            "Profile",
            "Tx bytes",
            "Base + data",
            "Execution",
            "Standard",
            "Floor",
            "Margin",
            "Absorbed",
            "L1",
        ],
        gas,
    )
    table(
        [
            "Profile",
            "Decode",
            "Memory",
            "Leaves",
            "Nodes",
            "Transcript",
            "Folding",
            "OODS + SC",
            "PIOP",
            "Frontier",
            "Overhead",
        ],
        components,
    )
    if details:
        table(["Profile", "Term", "Error", "Bits"], rounds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true", help="include every error term")
    args = parser.parse_args()
    try:
        verify_field()
        report(load_profiles(), args.details)
    except (OSError, TypeError, ValueError, ArithmeticError) as exc:
        sys.exit(f"soundcalc: {exc}")
