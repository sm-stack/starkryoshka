"""Conservative linear exposure budget and exact finite-field rank checks."""

from .field import P
from .sizes import PIOP_CLAIMS
from .whir_jbr import integer


def zk_dof_requirement(whir, *, c_piop=PIOP_CLAIMS, blinding_dof=None):
    """Count every potentially independent witness response, including folds."""
    integer(c_piop, 0, 2**32 - 1)
    c = whir.config
    openings = sum(
        t << k for t, k in zip(c.num_queries, c.folding_factors, strict=True)
    )
    fold_messages = (c.constraint_degree - 1) * sum(c.folding_factors)
    final = 1 << whir.log_degrees[-1]
    # One Ef observation can expose three independent Fp coordinates.
    base = c.num_queries[0] << c.folding_factors[0]
    required = base + 3 * (
        openings - base + sum(c.num_ood_samples) + fold_messages + final + c_piop
    )
    integer(required, 1, 2**32 - 1)
    if blinding_dof is not None:
        integer(blinding_dof, 0, 2**32 - 1)
        if blinding_dof < required:
            raise ValueError(f"insufficient blinding DOF: need {required}")
    return required


def _rank(rows):
    basis = {}
    for row in rows:
        v = [x % P for x in row]
        for j, x in enumerate(v):
            if x == 0:
                continue
            if j not in basis:
                inv = pow(x, -1, P)
                basis[j] = [y * inv % P for y in v]
                break
            for k in range(j, len(v)):
                v[k] = (v[k] - x * basis[j][k]) % P
    return len(basis)


def check_mask_rank(witness, masks):
    """Check one instantiated view A*w+B*r. Return remaining mask dimension."""
    if not masks or len(witness) != len(masks):
        raise ValueError("missing or unmatched observations")
    for matrix in (witness, masks):
        if any(
            len(row) != len(matrix[0]) or any(type(v) is not int for v in row)
            for row in matrix
        ):
            raise ValueError("expected rectangular integer matrices")
    rank = _rank(masks)
    if rank != _rank([list(b) + list(a) for a, b in zip(witness, masks, strict=True)]):
        raise ValueError("mask span does not hide witness differences")
    return len(masks[0]) - rank
