-- Excerpt of grh-compact New/Curve/IntegralVacuum.lean:77 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.IntegralVacuum

open Ideal Fintype Int Modulus NumberField
variable {P s n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε)
variable {n : Type} [Fintype n] {ε : n → ℤˣ} {V : Space (Parameters.E P s) n ε} [V.IsStd]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a standard space V of rank |n|, a finite adelic vector x and σ ∈ Aut(ℂ/K):
|σ(κ₀^{|n|}·vac(x))| (x read in V_𝔸 by `finVec`) ≤ exp(C·N₁²)^{|n|}, with C the constant chosen from
`Parameters.exists_isJetConjugate_generator`. -/
theorem Parameters.excerpt_norm_intVacuum_le {x} (σ : Gal(ℂ/K P)) : ‖σ (intVacuum V (finVec x))‖ ≤ .exp
    (P.exists_isJetConjugate_generator.choose * P.N₁ s ^ 2) ^ card
  n := by grw [intVacuum_finVec_eq_prod, map_prod, norm_prod, vacuumScale,
  ((P.exists_isJetConjugate_generator.choose_spec s).choose_spec _).1.choose_spec.2.2]; simp

