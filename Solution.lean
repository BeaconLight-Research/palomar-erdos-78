/-
Copyright 2026 Drew Garman / BeaconLight Research.
Licensed under the MIT License; see LICENSE.
-/
module

public import Erdos78.Defs
import Erdos78

@[expose] public section

open Filter

namespace Erdos78

theorem erdos_78.variants.nonconstructive :
    ∃ C > (1 : ℝ), ∀ᶠ k in atTop, C ^ k < (SimpleGraph.diagonalRamsey k : ℝ) :=
  nonconstructive_proved

theorem erdos_78.variants.erdos_1947 (k : ℕ) (hk : 3 ≤ k) :
    (Real.sqrt 2) ^ k < (SimpleGraph.diagonalRamsey k : ℝ) :=
  erdos_1947_proved k hk

end Erdos78
