-- Excerpt of grh-compact New/Rows/LineCoordinates.lean:201 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LineCoordinates

seal Finset.univ Finset.sum Finset.prod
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
/-- For 1 ≤ j ≤ m, specialising the coordinates `Data.linePolyCoords` by z and φ: ℂ → ℂ gives a
vector y whose polynomial is the specialised determinant product. If all |φτ(Y_ab)| and |φ(z_x)| are
at most g⁴, then ‖y‖² ≤ (g⁹)^{31m·Σ_τ #`Data.DetIndex` j τ}. -/
lemma excerpt_weylNormSq_linePolyCoords_le z : let y := φ ∘ eval z ∘ linePolyCoords j i Y; toPoly _ _ y =
    .map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (detRows j i Y))) ∧
    (((∀ τ a b, ‖φ (Φ τ (Y a b))‖ ≤ D.gProd ^ 4) ∧ ∀ x, ‖φ (z x)‖ ≤ D.gProd ^ 4) → weylNormSq y ≤
    ↑(D.gProd ^ 9) ^ (31 * D.m * ∑ τ, card (DetIndex j τ))) := by
  clear_aux_decl; refine (?_ : HasWeightNormLe ..).elim fun ξ h ↦ (?_ : _ ∘ _ = ξ) ▸ h
  simp_rw [stackedDetProd, map_prod, Fintype.card_eq_sum_ones, mul_sum, ← prod_pow_eq_pow_sum]
  convert HasWeightNormLe.prod (n := BigIndex j) fun τ _ ↦ .prod (κ := fun l : DetIndex j τ ↦
    Pi.single τ (Pi.single (l.elim (·.1) fun _ ↦ D.posRank j) 1)) fun l _ ↦ ?_
  simp [funext_iff, Fintype.sum_sigma, sum_fin_eq_sum_range, ← mem_range]
  grind; generalize e : l.elim .. = h
  have ⟨H, A, B⟩ : h ≤ D.posRank j ∧ D.posRank j - h ≤ j ∧
    h < card (BigIndex j) := by simp; grind [Fin, Sigma]
  let E := ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le H))).symm.sumCongr
    (.refl (LPlusIndex j))).trans (.sumAssoc ..)
  let Z :=
    of (φ <| (detRows j i Y τ l).fromRows (fromCols 0 (of (z ⟨τ, ·, ·⟩))) · <| E.symm <| .inr ·)
  choose Y γ d b using exists_det_fromCols ((posEquiv j).trans E) Z
  use γ • weylEval _ _ fun (x, i) ↦ (List.ofFn (Yᵀ (.inr x.2)))[i]!, funext fun x ↦
    .symm (.trans (by
    simp [stackedDet, AlgHom.map_det, RingHom.map_det]
    refine det_eq_of_eq_det_one_mul (fromBlocks 1 0 (of fun u a ↦
      ite (h + a < D.posRank j) (x (⟨τ, u⟩, h + a)) 0) 1) (by simp) (Matrix.ext fun a ↦
      (reindex_equiv ((posEquiv j).trans E).symm).1.2 ?_)
    cases l <;> cases a <;> simp [Z] at e ⊢ <;> simp +contextual [E, inFirstCols, e, Fin.cast]
    all_goals first | lia | intro b; rw [univ.sum_eq_single ⟨b, by grind⟩] <;> clear * - <;> grind)
    ((d (fromRows 0 (of (x ⟨⟨τ, ·⟩, ·⟩)))).trans ?_))
  refine fun q ↦ .trans ?_ (b.trans (by
    grw [norm_det_le_norm_pow, l2_opNorm_conjTranspose_mul_self, ← sq,
      l2_opNorm_le_of_apply (M := D.gProd ^ 4)
      (by cases l <;> simp [Z, E, apply_ite, q, NeZero.one_le, one_le_pow₀])]; norm_cast
    simp; exact pow_le_pow (by grw [A, Nat.sub_le, j.2.2]; exact D.nat_le_of_hasLogBound)
      D.nat_le_of_hasLogBound (by grw [A, Nat.sub_le, j.2.2]; grind)))
  grw [weylNormSq_smul, weylNormSq, re_le_norm,
    ← norm_det_le_norm_det_of_posSemidef (posSemidef_self_mul_conjTranspose
    Y.toCols₂) (by convert Y.toCols₁.posSemidef_self_mul_conjTranspose; ext; simp)]
  iterate 2 simp [star_weylEval, weylKernel, highestPoly, tableauPoly, minor, det_apply,
    rowSubst, ↓det_transpose, Fin.val_eq_val _ ⟨h, B⟩, -sum_sum_type, @sum_sum_type (Fin _)]
  simp [_root_.funext_iff, firstColsCoord, map_fockPairing, MvPolynomial.map_map, ← h.1]

end Data
end
