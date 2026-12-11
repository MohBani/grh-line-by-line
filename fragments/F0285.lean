-- Excerpt of grh-compact New/DiscreteSeries/RestrictionLemma.lean:200 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.RestrictionLemma

open MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate
open Complex Real HCParam
open Finset Lagrange

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let l, l' satisfy `IsSteep` for X, B ≥ 1 and M, M+1, with M even and l' of some gap. Some
ω in U(diag(ε) ⊕ 1) has ‖ω‖ ≤ (n+1)²(6B)^{2M+1}, and j(r) = (r, ω⁻¹(r ⊕ 1)ω) satisfies
`IsTwoFactor` for l, −l', with phase `HCParam.phase` zero and second component of j(r) − 1 equal
to ω⁻¹((r−1) ⊕ 0)ω. -/
lemma IsSteep.excerpt_exists_isTwoFactor_restriction {n X} [Fintype n] [Fintype X] {ε B h l l' M} {e :
  X ⊕ Fin M ≃ n} {e' : X ⊕ Fin (M + 1) ≃ n ⊕ Unit} (hM : Even M) (H : IsSteep l B e) (H' :
  IsSteep l' B e') (hg : l'.HasGap h) (hB : 1 ≤ B) : ∃ ω : USign (ε ⊕ᵥ 1),
  let j := (MonoidHom.id _).prod ((MulAut.conj ω).symm.toMonoidHom.comp (U.inl ..))
  ‖ω.1.1‖ ≤ card (n ⊕ Unit) ^ 2 * (6 * B) ^ (M + (M + 1)) ∧ IsTwoFactor l (-l') j (e' ∘ .inl) B
    e 0 ∧ ∀ s, (subOnePair j s).2 = ω⁻¹.1.1 * (subOnePair j s).1.fromBlocks 0 0 0 * ω.1.1 :=
  let x := Fin.append (-l'.lowestKType <| e' <| .inr ·.rev) (l.lowestKType ∘ e ∘ .inr)
  have o : ∀ i j, _ ∧ |(x i - x j : ℝ)| ≤ 6 * B := by simp [x, @Fin.forall_fin_add (_ + 1),
    H.weight_strictAnti.lt_iff_gt, H'.weight_strictAnti.lt_iff_gt]; rify; grind [IsSteep]
  have ⟨c, c1, hc⟩ := @exists_lagrange_weights _ x (o · · |>.1)
  let r {n} (g : Fin n → _) s y := (∏ j ∈ s, (x y - x (g j) : ℝ)) / c y
  let d a := r (.natAdd _) Finset.univ (.castAdd _ a) * (-1) ^ a.1
  let R y a := d a * r (.castAdd _) (Finset.univ.erase a) y
  have E a b : R (.castAdd _ b) a = ite (a = b) 1 0 := (c1 (a.castAdd _)).elim (by
    simp_rw [R, r, ← filter_ne', prod_filter]
    grind (splits := 20) [prod_eq_zero_iff, Fin.prod_univ_add])
  let f := e.sumCongr 1
  let ω := U.of IsHermInvolution.isUnit (Matrix.reindex f e' (fromRows (fromBlocks 1 0 0 (Matrix.of
    fun k a ↦ R (.natAdd _ k) a.rev)) (Matrix.of fun () ↦ 0 ⊕ᵥ (d ·.rev)))) (Matrix.ext (by
    have k a b := congr(ofReal $((Fin.sum_univ_add fun y ↦ R y a * (-1) ^ y.1 * R y b).symm.trans
      (.trans (by simp [mul_sum, eval_nodal]; grind) congr(d a * d b * $((hc (nodal (disjSum
      (Finset.univ.erase a) (Finset.univ.erase b)) (x <| .castAdd _ <| ·.elim id id))
      (by simp [-Nat.cast_add])).symm.trans (.trans (congrArg _ (by simp)) nodal_monic))))))
    simp [↓(reindex_equiv e').1, mul_apply, reindex_equiv e, signMatrix, H'.sign_inl, H'.sign_inr,
      Matrix.diagonal, f,
      H.sign_inl, H.sign_inr, pow_add, apply_ite, *] at k ⊢; grind [neg_one_pow_eq_ite]))
  ⟨ω, by
  refine ⟨sq (_ : ℝ) ▸ l2_opNorm_le_of_apply ((reindex_equiv f).1.2 ?_), have A s := ?_; ⟨⟨H,
      fun s ↦ ?_, by simp [trace_conj']; simp [trace], by simp, by simp, by simp [H'.sign_inl,
      H'.weight_eq_zero], by
              simp [↓reindex_equiv e', H'.weight_eq_zero]; rify; grind [IsSteep], fun u hu ↦
      (exists_unitary_sub_one_eq_inclMatrix e H.sign_inl hu.1).imp fun s hs ↦ Prod.ext hs ?_⟩, A⟩⟩
  · simp [↓reindex_equiv e', ω, R, d, apply_ite, pow_add]; split_ands <;>
      (repeat grw [fun n g s y ↦ (by grw [abs_div, div_le_self, abs_prod, (o ..).2,
      prod_const, card_finset_fin_le] <;> grind : |@r n g s y| ≤ _)]) <;> bound
  · erw [mul_assoc, Units.eq_inv_mul_iff_mul_eq]
    simp [mul_sub, ← sub_one_mul, mul_assoc, ← ext_iff]
  · rw [HCParam.phase, A, trace_mul_cycle', ← mul_assoc, ← fromRows_toRows (ω.1.1 * _),
      ((Matrix.reindex e e').symm.injective (Matrix.ext ?_) : toRows₁ _ = fromCols (intDiagonal
      l.lowestKType) (replicateCol Unit (ofReal ∘ (0 ⊕ᵥ -r (.castAdd _) Finset.univ ∘ .natAdd _) ∘
      e.symm)) * ω.1.1)] <;> simp [Matrix.mul_assoc, trace, mul_apply, Matrix.diagonal]
    simp +zetaDelta [H.weight_eq_zero, H'.weight_eq_zero]; grind [mul_prod_erase]
  erw [A, hs, mul_assoc, Units.inv_mul_eq_iff_eq_mul, ← (Matrix.reindex f e').symm.apply_eq_iff_eq]
  simp [← Matrix.mul_assoc, entrywise, ω, f, inclMatrix, reindex_equiv e]⟩
