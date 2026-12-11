-- Excerpt of grh-compact New/Curve/FormalParameter.lean:119 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.FormalParameter

open PowerSeries Complex IsUltrametricDist ComplexConjugate Nat
attribute [local simp] coeff_X subst_smul subst_sub subst_pow subst_X coeff_derivative
  congruencePart ite_apply ModEq.rfl NeZero.one_le NeZero.ne norm_p_eq_inv pow_eq_one_iff_of_nonneg
  MulChar.map_zero pow_le_one_iff_of_nonneg
attribute [local simp ←] subst_comp_subst_apply Real.rpow_mul_natCast Real.rpow_add_one

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- First-order Taylor formula for a substitution tangent to the identity: if Z ≡ X modulo
X^{m+1}, then g(Z) ≡ g + g′(0)(Z − X) modulo X^{m+2}. -/
theorem excerpt_coeff_subst_tangent {p} [Fact p.Prime] {Z : ℂ_[p]⟦X⟧} {m} (h : X ^ (m + 1) ∣ Z - X) k
    (hk : k ≤ m + 1) g : coeff k (subst Z g) = coeff k g + coeff 1 g * coeff k (Z - X) := by
  obtain ⟨W, ⟨⟩⟩ := h.imp fun _ ↦ eq_add_of_sub_eq
  induction k generalizing g <;> rw [g.eq_X_mul_shift_add_const, subst_add, subst_mul] <;> simp_all
    [add_mul, tsub_eq_zero_of_le, mul_assoc, coeff_X_pow_mul', le_of_succ_le, ← C.eq_def]; grind

