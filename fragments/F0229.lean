-- Excerpt of grh-compact New/DiscreteSeries/TwoFactorSetup.lean:88 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.TwoFactorSetup

noncomputable section
open Finset Matrix Norms.Frobenius Complex ComplexConjugate Set ComplexOrder Int HCParam Sgn
variable {n m X S : Type} [Fintype n] [Fintype m] [Fintype X] [Group S] {ε} (l : @HCParam n ε) {η}
  (k : @HCParam m η) (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M} (e : X ⊕ Fin M ≃ n) (φ :
  S → ℂ) {u : Matrix X X ℂ}
attribute [local simp] diagonal_apply phase Matrix.mul_apply
variable {l k j τ B e φ}
open MatMul

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_dsCoeff_mul_eq_of_zero_weight_block {σ} (z : ∀ x : X, ε (σ x) = 1 ∧ l.lowestKType (σ x) = 0)
  {k g t : USign ε} (hk : k.1.1 - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) (e : t = k * g) :
  intDiagonal l.lowestKType * (k.1.1 - 1) = 0 ∧ l.dsCoeff t =
  l.dsCoeff g ∧ ‖t.1.1 - 1‖ ^ 2 + 2 * (t.1.1 - 1).trace.re ≤ 2 * ‖g.1.1 - blockDiagPart ε g‖ ^ 2 :=
  have F i j : i ∉ range σ ∨ j ∉ range σ → k.1 i j = ite (i = j) 1 0 := by
    simp_all [or_imp, sub_eq_iff_eq_add, inclMatrix, eq_comm]
  have M x : weightMinors l.lowestKType (k * x) = weightMinors l.lowestKType x :=
    finprod_congr fun t ↦ by rw [principalMinor_mul (by grind), principalMinor_eq_det,
    (?_ : 1 - _ = ite (t ≤ 0) k.1.1 1)] <;> split <;> simp [field, ← ext_iff] <;> grind
  have c : ↑k ∈ blockDiagAlg ε := by grind [mem_blockDiagAlg]
  ⟨ext (by simp; grind), by
    simpa [*, ← frobenius_norm_mul_of_unitary (U_one_mem_unitaryGroup ⟨_, mem_maxCompactU.2 c⟩).1
      (g - _), dsCoeff, flenstedJensen] using norm_sq_add_re_trace_le t 1 1 1 1⟩

end
