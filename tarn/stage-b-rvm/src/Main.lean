import Verify
open Tarn.Surface
set_option maxRecDepth 32000

def verify : Pure (List Nat) := StageBRvm.run
