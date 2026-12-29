"""Cross-check the exact inputs and outputs of the Lean composition proof."""
from pathlib import Path

from soundcalc_wrapper import track3, track4, vmless_core
from soundcalc_wrapper.profiles import LIMIT


def render():
    layers = vmless_core.compose()
    inputs = {
        "leanVM": layers["leanVM AIR n25 including bytecode opening"],
        "zisk": track3.compose()["ZisK AIR n22"],
        "sp1": track4.compose()["SP1 AIR n26"],
        "bridge": layers["bridge n22"],
        "shrink": layers["shrink n20"],
        "core": layers["fixed circuit n19"],
        "outer": layers["Stage B n17"],
    }
    return (
        "-- Exact soundcalc fractions checked by soundcalc/tests/test_vmless_lean.py\n"
        "import Beep.Basic\n\nnamespace BeepVmless.Pins\n\n"
        + "".join(
            f"def {name} : ℚ :=\n  {x.numerator} /\n  {x.denominator}\n\n"
            for name, x in inputs.items()
        )
        + "end BeepVmless.Pins\n"
    )


def test_exact_lean_budget():
    root = Path(__file__).resolve().parents[2]
    pins = root / "tarn/stage-b-vmless/soundness/BeepVmless/Pins.lean"
    assert pins.read_text() == render()


def test_production_margin():
    # Use the same exact 129-bit target as BeepVmless.sharp.
    for layers in (vmless_core.compose(), track3.compose(), track4.compose()):
        assert 2 * sum(layers.values()) < LIMIT
        assert 2**11 * layers["bridge n22"]**2 <= LIMIT**2
    assert 2**9 * track3.compose()["ZisK AIR n22"]**2 <= LIMIT**2
