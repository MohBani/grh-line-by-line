-- Excerpt of grh-compact New/DiscreteSeries/TwoFactorSetup.lean:59 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.TwoFactorSetup

noncomputable section
open Finset Matrix Norms.Frobenius Complex ComplexConjugate Set ComplexOrder Int HCParam Sgn
variable {n m X S : Type} [Fintype n] [Fintype m] [Fintype X] [Group S] {ε} (l : @HCParam n ε) {η}
  (k : @HCParam m η) (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M} (e : X ⊕ Fin M ≃ n) (φ :
  S → ℂ) {u : Matrix X X ℂ}
attribute [local simp] diagonal_apply phase Matrix.mul_apply

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_norm_sq_add_re_trace_le (g : USign ε) (a C : ℝ) (v w : n → ℤ) (h : ∀ i j, a * v i ^ 2 ≤ w i ∧
    (ε i ≠ ε j → w i ≤ C)) : a * ‖intDiagonal v * (g.1.1 - 1)‖ ^ 2 + 2 *
  (intDiagonal w * (g.1.1 - 1)).trace.re ≤ 2 * C * ‖g.1.1 - blockDiagPart ε g‖ ^ 2 := by
  rw [(?_ : 2 * _ = (intDiagonal w * ((g - 1) * (1 - g.1⁻¹))).trace.re)]
  simp [frobenius_norm_sq_eq_sum, trace, mul_sum, ← sum_add_distrib, blockDiagPart, eq_comm]
  gcongr with i _ j; cases h i j
  split_ifs <;> simp_all [mul_right_comm, ← cast_mul, mul_pow,
    Complex.sq_norm, normSq, signMatrix, U.inv_mat] <;> nlinarith
  simp [↓mul_sub, ↓sub_mul, ↓Units.mul_inv, trace, signMatrix, U.inv_mat, mul_right_comm,
    ← cast_mul]; ring

end
