"""Compare two fixed-path scalar layouts for the proposed native G2 circuit."""

from .sizes import trees
from .stages import circuit, profiles, stage_a


def comparison(inner, private):
    """Cell counts for five-point vs six-product arithmetic and path routing."""
    layout = circuit(inner.whir, private)
    # Materializing all children and checking the selected digest uses
    # four additional inputs per parent, with the same three muxes per lane.
    extra_inputs = 4 * sum(q * (h // 2) for h, q, _ in trees(inner.whir))
    return {
        "five-point with swaps": layout.cells,
        "six-product with swaps": layout.cells + layout.extension_products,
        "six-product with full children": layout.cells
        + layout.extension_products
        + extra_inputs,
    }


if __name__ == "__main__":
    for mode, profile in profiles()[0].items():
        private = mode == "Zk"
        print(mode, comparison(stage_a(profile, private), private))
