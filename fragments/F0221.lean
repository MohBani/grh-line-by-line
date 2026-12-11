-- Excerpt of grh-compact New/Curve/IntegralVacuum.lean:97 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.IntegralVacuum

open Ideal Fintype Int Modulus NumberField
variable {P s n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε)
variable {n : Type} [Fintype n] {ε : n → ℤˣ} {V : Space (Parameters.E P s) n ε} [V.IsStd]
open algebraMap

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem Parameters.excerpt_exists_intVacuum_ne_zero : ∃ x, intVacuum V (finVec x) ≠ 0 := by
  simpa [intVacuum] using norm_dataInner_le (f := V.vacElem) (M := 0).mt

