-- Excerpt of grh-compact New/Rows/LineCoordinates.lean:248 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LineCoordinates

noncomputable section
open Finset Complex ComplexOrder Equiv Fintype PolyRep Ideal Matrix MvPolynomial LevelPlaces Sum
  WeilData Matrix.Module
namespace Data
variable {P} (D : Data P) (ϑ : D.TameChar) (j : D.LiftIndex) (h : ℕ)
variable {D}
attribute [local grind .] reducedHalfGap auxPair rowParameter
attribute [local simp↓] card_rowIndex detRows Matrix.mul_apply inclMatrix ite_apply
open Norms.L2Operator
variable (i : D.LineChoice) (Y : Matrix _ _ D.E) (φ : ℂ →+* ℂ)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For 1 ≤ j ≤ m there are d ≤ 31m·∑_τ |`Data.DetIndex` j τ| and an integer 0 < H ≤ d^{3d} such
that every H·`Data.linePolyCoords` is homogeneous of degree d, with coefficients in any subring of ℂ
containing all τ(Y_ab). -/
theorem excerpt_exists_denom_linePolyCoords : ∃ d ≤ 31 * D.m * ∑ τ, card (DetIndex j τ), ∃ H : ℤ, 0 < H ∧ H ≤
  (d ^ d) ^ 3 ∧ ∀ i Y l,
  let Q := H • linePolyCoords j i Y l; (∀ c ≠ (0 : ℂ), aeval (c • .X ·) Q = c ^ d • Q) ∧
  ∀ A : Subring ℂ, (∀ τ a b, Φ τ (Y a b) ∈ A) → Q ∈ (MvPolynomial.map A.subtype).range := by
  obtain ⟨J, K, a, -, c, -⟩ :=
    exists_dual_isometry (κ := (untwistedAuxPair j).colsPlus) (rowPos (BigIndex j)) _ rfl (by tauto)
  have b i Y := congr((Kᵀ * $(c ▸ weylGram_mul_fockPairing) * Jᵀ)ᵀ • linePolyCoords j i
    Y); simp [← Matrix.mul_assoc, a, mul_smul, ↓Kᵀ.mul_smul, weylGram_isSymm.eq,
    Int.cast_smul_eq_zsmul, -zsmul_eq_mul, -card_sum] at b
  refine ⟨∑ τ, ∑ h ∈ range (card (BigIndex j)), (card (BigIndex j) - h) *
    (untwistedAuxPair j).colsPlus τ h, ?_, _, hookNumber_pos, hookNumber_le (sum_mono fun _ ↦ ?_),
    fun i Y l ↦ ⟨fun c h ↦ ?_, fun A hA ↦ (_root_.prod_mem fun τ _ ↦ _root_.prod_mem fun k _ ↦
    IsIntMatrix.det_mem fun a b ↦ ?_ : _ ∈ (MvPolynomial.map (MvPolynomial.map
    A.subtype)).range.comap inFirstCols.1).elim fun F e ↦ congr($(b ..) l ∈ _).mp (_root_.sum_mem
    fun k _ ↦ zsmul_mem (coord_mem_of_coeff_mem (MvPolynomial.map A.subtype).range.toAddSubgroup 0
    (by simpa using e ▸ toPoly_linePolyCoords ..) (by simp [coeff_map]) _) _)⟩⟩
  simp [↓card_detIndex, mul_sum]; gcongr 2; grind [Nat.mul_lt_mul_right]
  grw [range_mono le_self_add, ← sum_flip]; grind only [sum_range_succ]
  simpa [schur_smul, Pi.smul_def, ↓card_detIndex, *, -detRows, sum_range, ← prod_pow_eq_pow_sum,
    pow_mul, pow_sub_of_lt, ← eq_inv_smul_iff₀, smul_smul, ← division_def, div_pow, inv_mul_eq_div,
    prod_ne_zero_iff] using congr(_ * $(twoSidedSubst_firstColsCoord (c • 1) 1
    (twoSidedSubst_stackedDetProd _ (detRows j i Y) ..) _ l))
  cases a <;> simp [inFirstCols] <;> obtain b := posEquiv j b
  refine ⟨C (C ⟨_, ?_⟩), by simp; rfl⟩; revert k b; simp [apply_ite, hA]
  cases b; exacts [⟨_, map_X ..⟩, ⟨C (.X _), by simp; rfl⟩]

end Data
end
