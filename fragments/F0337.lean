-- Excerpt of grh-compact New/Curve/IntegralVacuum.lean:84 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.IntegralVacuum

open Ideal Fintype Int Modulus NumberField
variable {P s n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε)
variable {n : Type} [Fintype n] {ε : n → ℤˣ} {V : Space (Parameters.E P s) n ε} [V.IsStd]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a standard space V of rank |n|, a finite adelic vector x and any ι: ℂ → ℂ_p, the number
ι(κ₀^{|n|}·vac(x)), x read in V_𝔸 by `finVec`, has absolute value at most 1. -/
theorem Parameters.excerpt_norm_intVacuum_le_one {x p} [Fact p.Prime] [PadicPlace p] : ‖ιₚ
  (intVacuum V (finVec x))‖ ≤ 1 := by
    grw [intVacuum_finVec_eq_prod, map_prod, norm_prod, Finset.prod_le_one₀] <;> grind [vacuumScale]

