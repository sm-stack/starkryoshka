"""Check every profile and print Markdown tables for review."""

import argparse
import math
import sys

from . import stage_b_rvm, stages, track2
from .field import verify_field
from .gas_model import estimate
from .profiles import analyze, load_profiles, verify
from .sizes import piop_rounds, proof_size
from .zk import zk_dof_requirement


def table(header, rows):
    print("| " + " | ".join(header) + " |")
    print("|" + "---|" * len(header))
    for row in rows:
        print("| " + " | ".join(map(str, row)) + " |")
    print()


def report(profiles, details=False):
    summary, sizes, gas, components, rounds = [], [], [], [], []

    def projection(label, analysis, private, rows, width):
        w = analysis.whir
        options = {"private": private, "row_log": rows, "width": width}
        expected = proof_size(w, True, **options)
        worst = proof_size(w, False, **options)
        g = estimate(w, **options)
        setup = "DirectEval" if w.config.batch_size == 1 else "CommittedTree"
        case = [label, "Zk" if private else "NonZk", setup]
        sizes.append(
            [
                *case,
                rows,
                width,
                piop_rounds(rows),
                worst.piop,
                expected.total,
                worst.total,
                worst.whir_bytes,
                worst.saved if setup == "CommittedTree" else 0,
                analysis.minimum,
                f"{analysis.bits:.6f}",
                zk_dof_requirement(w),
            ]
        )
        gas.append(
            [
                *case,
                g.total_bytes,
                g.execution,
                g.standard_tx_gas,
                g.eip7623_floor,
                g.safety_margin,
                g.eip7623_absorbed,
                g.l1_gas,
                g.eip7976_floor,
                g.eip7976_margin,
                g.eip7976_absorbed,
                g.glamsterdam_gas,
            ]
        )
        components.append(
            [
                *case,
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
            for term, e in {**analysis.errors, **analysis.piop}.items():
                rounds.append([*case, term, f"{float(e):.14e}", f"{-math.log2(e):.6f}"])

    for filename, p in sorted(
        profiles.items(),
        key=lambda item: (
            item[1].insecure_test_only,
            item[1].log_degree,
            item[1].log_inv_rate,
        ),
    ):
        label = "fast (INSECURE)" if p.insecure_test_only else f"n{p.log_degree}"
        if filename.startswith("comparison/"):
            label += " alt"
        try:
            a = analyze(p) if p.insecure_test_only else verify(p)
            w = a.whir
            if p.insecure_test_only:
                projection(label, a, False, p.log_degree, 3)
            else:
                layouts = [(label, p.log_degree, 3)]
                if p.log_degree == 16:
                    layouts.append(("n16 wide", 12, 16))
                for layout, rows, width in layouts:
                    for batch in (1, 2):
                        for private in (False, True):
                            result = verify(
                                p, expanded=private, batch_size=batch, row_log=rows
                            )
                            projection(layout, result, private, rows, width)
        except (ValueError, TypeError, ArithmeticError) as exc:
            raise ValueError(f"{filename}: {exc}") from exc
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
    print("# Goldilocks³ · WHIR JBR · Keccak-256\n")
    print(
        "Production query PoW 26/24 bits. Fast uses 8 bits for testing only. "
        "Union includes conservative OODS, one gate batch and one lookup. Private masks share one WHIR proof. The first table uses public dual-tree schedules.\n"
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
    case = ["Profile", "Mode", "Setup"]
    print(
        "## Unified proof bytes and JBR bounds (n16 wide uses 4096 rows × 16 columns)\n"
    )
    table(
        [
            *case,
            "Row log",
            "Width",
            "Rounds",
            "GKR",
            "Avg",
            "Max",
            "WHIR max",
            "L9 saved max",
            "Min bits",
            "Union bits",
            "Min WHIR DOF",
        ],
        sizes,
    )
    print(
        "## Worst-size planning estimates. Margins compare each floor to standard gas.\n"
    )
    table(
        [
            *case,
            "Tx bytes",
            "Execution",
            "Standard",
            "Pectra EIP-7623 floor",
            "Margin",
            "Absorbed",
            "Pectra L1",
            "Glamsterdam EIP-7976 floor",
            "Margin",
            "Absorbed",
            "Glamsterdam L1",
        ],
        gas,
    )
    table(
        [
            *case,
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
        table([*case, "Term", "Error", "Bits"], rounds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--details", action="store_true", help="include every error term"
    )
    parser.add_argument(
        "--inner-bits",
        type=int,
        default=None,
        help="assumed security of the inner zkVM proof, added to the RVM chain",
    )
    args = parser.parse_args()
    try:
        verify_field()
        report(load_profiles(), args.details)
        stages.report(args.details)
        stage_b_rvm.report(args.inner_bits)
        track2.report()
    except (OSError, TypeError, ValueError, ArithmeticError) as exc:
        sys.exit(f"soundcalc: {exc}")
