-- Excerpt of grh-compact New/DiscreteSeries/BesselExistence.lean:108 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.BesselExistence

open Matrix
open Fin Subgroup Complex ComplexConjugate Filling Finset IsHermInvolution MatMul MeasureTheory
  Norms.L2Operator
variable (𝔰 : Shape)
variable {𝔰} (s : 𝔰.besselGraph) {x : 𝔰.G₁} {ε} [p : Frame 𝔰 ε]
attribute [local simp] FI.level forall_fin_succ' BlockTriangular inclMatrix val_toBesselH_apply_coe

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Assume `IsSteep`, p unitary, `lowestKType` 1 u = (0,…,0,a), B ≥ 1, 3B+a ≤ 2b², b ≥ 8(ϱ+1).
For some x with `besselSize` x ≤ b^{5(ϱ+1)}, the map `besselPairHom` x satisfies `IsTwoFactor`, with
phase σ − σ̄, σ(s) = `simpleRootSum` of s. -/
theorem IsSteep.excerpt_exists_isTwoFactor_besselPairHom {X} [Fintype X] {B} {l : HCParam ε} {e :
  X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} (H : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ) {u : HCParam 1}
  {a : ℕ} (ha : ∀ i, u.lowestKType i = ite (i = τ (.inr ())) a 0) {b} (hB : 1 ≤ B) (hb : 3 * B + a ≤
  b ^ 2 * 2) (b1 : 8 * (𝔰.ϱ + 1) ≤ b) : ∃ x, besselSize x ≤ b ^ (5 * 𝔰.n) ∧ IsTwoFactor l u
  (besselPairHom x) (τ ∘ .inl) B e fun s ↦ simpleRootSum s.1.1 - conj (simpleRootSum s.1.1) := by
  let t i := l.lowestKType (e (.inr i)) - a
  have : 1 ≤ b := by bound
  have tb i : t i ^ 2 ≤ b ^ 5 := by simp [t]; nlinarith [(H.weight_mem i).symm, sq_nonneg (b ^ 2)]
  have ⟨c, c1, hc⟩ := exists_lagrange_weights (.vecCons (f :=
    t) (H.weight_strictAnti.add_const _) (sub_neg.2 (by rify; linarith [(H.weight_mem 0).2])))
  let C := (fromBlocks (l := X) 1 0 0
    (of fun i n ↦ (c 0 ^ 0 ^ n * t i ^ n / c i.succ : ℂ))).submatrix e.symm id
  let V := p.p.1 * C
  have hC : ∀ {a b}, a.elim 0 .pred + b.elim 0 .pred ≤ 2 * 𝔰.ϱ → (Vᴴ * 𝔰.J₁ * V) a b = fromBlocks
      1 0 0 (of fun j k ↦ ite (j + k = 0) 1 (ite (j + k = 2 * 𝔰.ϱ + 2) (-1) 0)) a b := by
    simp [V, ↓gram_mul, p.gram_eq, ↓mul_apply (N := C), signMatrix, reindex_equiv e, C, H.sign_inl,
      H.sign_inr, @eq_comm X]
    intro a b h; linear_combination (norm := skip) c 0 ^ 0 ^ a * c 0 ^ 0 ^ b * congr(ofReal
      $((hc (.X ^ (a + b)) (by simp; norm_cast; lia)).trans (sum_univ_succ _)))
    simp [mul_add, mul_sum, pow_succ, zero_pow_eq]; grind [ofReal_eq_zero, ofReal_one]
  let f := @Sum.map X _ Unit ℕ id 0 ⊕ᵥ .inr ∘ .succ ∘ @val 𝔰.n
  let Y := inclMatrix ℂ (.inr ∘ .inl ∘ .inl ∘ τ ⊕ᵥ 𝔰.besselFrame)
  have ⟨g, z⟩ : ∃ g : 𝔰.G₁, (g.1 * p.p).1 * C.submatrix id f = Y := by
    simp [-Subtype.exists]; refine witt ⟨I, by simp⟩ isHermitian isUnit ⟨_,
      (Matrix.mul_assoc ..).trans (nonsing_inv_mul _
      (det_eq_one_of_unitriangular (lev := 0 ⊕ᵥ Fin.val) (Z := diagonal (1 ⊕ᵥ -1) * (Vᴴ *
      𝔰.J₁).submatrix (f ∘ .inl ⊕ᵥ (.inr <| 2 * 𝔰.ϱ + 1 - Fin.val ·)) id * _) (fun a b h ↦ ?_) ▸
      isUnit_one))⟩ ⟨_, inclMatrix_gram_eq_one (by simp)⟩ (ext fun a b ↦ (hC ?_).trans ?_)
    on_goal 3 => erw [Matrix.mul_assoc, diagonal_mul, hC]
    all_goals revert a b; simp [mul_apply, Y, splitGram, middleGram, f]; grind
  use g, pow_succ' b _ ▸ ge_trans (by gcongr) (besselSize_le_of_dual g (by bound) (.toLp 2 <| Vᵀ <|
    .inr ·.succ) (fun k ↦ by ext; simpa [frameVector, Y, ↓mul_inclMatrix] using! (congr((g⁻¹.1.1 *
    $z) _ (.inr k)).symm)) (fun k h ↦ (l2_opNorm_mulVec _ (.toLp 2 _)).trans (le_of_sq_le_sq (by
    simp [CStarRing.norm_of_mem_unitary p.2, PiLp.norm_sq_eq_of_L2, reindex_equiv e, div_pow,
      pow_right_comm _ _ 2]; grw [← (c1 _).1, tb]; simp [← pow_mul]
    grw [(by bound : _ + 2 ≤ b), ← pow_succ']; gcongr; lia) (by bound))) fun a b h ↦ .trans
    (dotProduct_comm ..) (by simpa +arith using! @hC (.inr a.succ) (.inr b.succ) h))
  have hq := gram_mul_of_gram_eq g.2 p.gram_eq; set q := _ * p.p
  have J s : subOnePair (besselPairHom g) s = (q⁻¹.1 * (s.1.1 - 1) * q,
    s.1.2.1.1 - 1) := by simp [q, besselPairHom, frameEquiv, U.conj]
  refine ⟨H, fun s ↦ ?_, fun s ↦ ?_, by simp [simpleRootSum_mul]; intros; ring, by simp, by
    simp [ha], by simp [ha, ite_nonneg], fun v hw ↦
    (exists_unitary_sub_one_eq_inclMatrix τ (by simp) hw.1).rec fun (⟨k, _⟩ : USign 1) hk ↦
    ⟨𝔰.besselGraphChart (1, ⟨k, by rwa [← signMatrix_one]⟩), (J _).trans (Prod.ext ?_ hk)⟩⟩
  rw [HCParam.phase, J, trace_mul_comm, mul_assoc, trace_mul_cycle]
  set D := _ * q⁻¹.1
  have d i := by simpa [↓mul_inclMatrix, Y, f, @eq_comm 𝔰.BesselIndex i] using (z ▸ by
    simp [D, q.1.mul_apply, f, C, t, reindex_equiv e, H.weight_eq_zero, sum_mul, ← sum_add_distrib]
    constructor <;> congr! 1 <;> ring : ∀ j, let m := Sum.map id castSucc j
    (D * Y) i m = (f m).elim (fun _ ↦ 0) (Y i m * a + Y i (.inr (j.elim 0 succ)) * c 0 ^ 0 ^ ·))
  have o : ∀ c x, 𝔰.besselFrame c = .inr x ↔ c = 𝔰.top ∧ .inl (.inr ()) = x := by simp
  rw [← sub_eq_zero, ← besselGraph_trace_mul_sub_eq_zero s (M := D - besselCharMatrix
    (𝔰.middleGram 1)) (by simp [besselCharMatrix, *, splitGram, ↓Sum.forall, ↓fun b
    j ↦ by simpa [mul_apply, splitGram, d, add_mul] using (congrFun₂ (show 𝔰.J₁ * D =
    Dᴴ * 𝔰.J₁ by simp [D, signMatrix, ← gram_inv_of_gram_eq hq, mul_comm,
    conjTranspose_nonsing_inv, ← mul_assoc (diagonal _)]) (.inl b) j)]; lia)]
  simp [↓trace_besselCharMatrix_mul, simpleRootSum_inv,
    simpleRootSum_eq_zero_of_mem_besselH, -val_toBesselH_apply_coe]
  simp [trace, mul_apply, diagonal, reindex_equiv τ, *]; ring
  rw [J, trace_mul_cycle, ← sub_eq_zero,
    ← besselGraph_trace_mul_sub_eq_zero s blockTriangular_one]; simp [trace]; ring
  have m i x := by simpa [f, C, mul_apply, reindex_equiv e, Y] using congrFun₂ z i (.inl (.inl x))
  erw [mul_assoc, Units.inv_mul_eq_iff_eq_mul]; simp_rw [← Matrix.mul_assoc, mul_inclMatrix]
  ext i; revert i; simp [mul_apply, m, (eq_add_of_sub_eq hk : k.1 = _), reindex_equiv τ,
    fun x j ↦ by simpa [mul_apply, m, splitGram, middleGram, signMatrix, diagonal,
    H.sign_inl] using congrFun₂ hq (e (.inl x)) j]

