import Verify
open Tarn.Surface
-- Keep the export proof obligations serial under the shared memory cap.
set_option Elab.async false
set_option maxRecDepth 32000

def verify : Pure (List Nat) := Vmless.run
