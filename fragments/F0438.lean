-- Excerpt of grh-compact New/DiscreteSeries/RestrictionLemma.lean:25 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.RestrictionLemma

open MeasureTheory Matrix Space G EuclideanSpace Fintype Set Measure Subtype U Norms.L2Operator
  ComplexConjugate

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For F automorphic of level K(a), |F| ≤ S, |a| ≥ R at infinity, max(f, 10) ≤ d, d² ≤ Rλ(x),
gap bounds, φ = conj ψ_l(α⁻¹·ω): φ is integrable on U(V)_∞, and the period of F against ∑_γ
(φ ⊗ 1_{K(a)})(x⁻¹γh), γ rational on V ⊕ ⟨1⟩, is vR(φ)F(x) up to 10vLS/d, v = vol K(a);
λ(x) = `firstMinimum` of V moved by x, and L is the product named in the statement. -/
lemma excerpt_norm_poincare_period_sub_le {E n s} [Field E] [CMType E] [Fintype n] {V : Space E n s}
  [StablyUnram E] {F S a R A d} (hF : V.IsAutomorphic F) (hS : ∀ g, ‖F g‖ ≤ S) (ha : a ≠ 0) {l : _ →
    @HCParam (n ⊕ Unit) (s ⊕ᵥ 1)} (hl : HasLevel F (principalLevel n a)) (hR : ∀ w,
  R ≤ ‖Φ w a.val‖) (hA : 2 * numInfPlaces E * (card n + 1) + 2 ≤
  A) (hB : 8 * (card n + 1) ^ 2 < A) (hg : ∀ w, (l w).HasLargeGap (2 * A)) (R0 : 0 ≤ R) x (hx :
  d ^ 2 ≤ R * (V.move x).firstMinimum) (hd : numInfPlaces E ≤ d) (hD : 10 ≤ d)
  (ω α : GInf ..) : let φ (g : GInf ..) := ∏ w, conj ((l w).dsCoeff ((α w)⁻¹ * g w * ω w :))
  let ψ g (r : GInf E s) := φ (g * inl s _ ∘ r)
  let L := ∏ w, (2 * (‖(α w).1.1‖ * ‖(ω w).1.1‖) ^ 2) ^ A *
    (16 ^ A * volume.real {r : USign s | ‖r.1.1 - 1‖ ≤ 1})
  let Z := V.sum (signedSpace (n := Unit) E 1); let i := sum.comp (.inl ..)
    let v :=
      volume.real (SetLike.coe (principalLevel n a)); let X (γ : Z.Γ) h := (i x)⁻¹ * γ.1 * i h
      let K γ h := φ (X γ h).1 * indicator (principalLevel (n ⊕ Unit) a) 1 (X γ h).2
      Integrable (ψ 1) ∧ ‖∫ h, ∑' γ, K γ h * F h ∂V.quotMeasure - v • realConv (ψ 1) F x‖ ≤
        v * L * S * (10 / d) := by
  intro φ ψ L Z j v X K
  have hL g t (h : 0 < t) (e : ∀ r : _ → _, t ≤ ∏ w, ‖(g w * inl s _ (r w)).1.1‖) :
    Integrable (ψ g) ∧ ∫ r, ‖ψ g r‖ ≤ L * t⁻¹ ^ A := open Finset in by
    have k w := integral_decay_le volume isProperMap_inl (by simpa) (g w)⁻¹
    refine have i := (Integrable.fintype_prod (k · |>.1.comp_inv.const_mul _)).mul_const _
      have N := ae_of_all _ fun r ↦ ?_; ⟨i.mono' (Continuous.aestronglyMeasurable (by fun_prop)) N,
      (integral_mono_of_nonneg (.of_forall (by simp)) i N).trans <| by
      simp_rw [integral_mul_const, L, prod_mul_distrib, integral_const_mul]; gcongr
      simpa [← fromBlocks_one', sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, mul_pow] using
        (integral_fintype_prod_eq_prod _).trans_le (prod_le_prod₀ (by positivity [·, ·]) fun w _ ↦
        (integral_inv_eq_self ..).trans_le (k w).2)⟩
    grw [e r, ← prod_inv_distrib, ← Finset.prod_pow, ← prod_mul_distrib, norm_prod]; gcongr
    nth_grw 1 [Complex.norm_conj, norm_dsCoeff_le_pow (hg _) (by bound), pow_mul, ← mul_pow,
      ← mul_pow, map_inv, ← _root_.mul_inv_rev, U.norm_inv, ← U.norm_inv (ω _)]
    gcongr; have (x : type_of% (α ‹_›).1) := x.norm_pos; simp only [field, *]
    grw [← mul_pow, ← mul_pow, mul_comm ‖_‖, ← norm_mul₃_le]; simp [mul_assoc]
  have H g := (hL g 1 one_pos (by simp [↓le_prod_opNorm])).1; use H 1
  choose y hy using
    (fun ⟨_, g, rfl⟩ ↦ ⟨g.1.1 *ᵥ (0 ⊕ᵥ 1), by simp [↓move_vecAtPoint, ↓← ratEmbed_mulVec_vecAtPoint,
    funext_iff, Z, j, ↓sum_vecAtPoint, Space.vecAtPoint, signedSpace, entrywise]⟩ :
    ∀ γ : Z.Γ, ∃ y, ∀ k u, (Z.move u).vecAtPoint y = (u⁻¹ * γ * j k).mat *ᵥ Pi.single (.inr ()) 1)
  have ⟨C, hC, h1⟩ := (j.range.subgroupOf Z.Γ).exists_isComplement_left 1
  let W := {γ : C | ∃ k, (X γ k).2 ∈ principalLevel _ a}
  have key {u k} (hu : (X u k).2 ∈ principalLevel _ a) h :
      K u (k * h) = ψ (X u k).1 h.1 * indicator (principalLevel n a) 1 h.2 := by
    simp [K, X, ← mul_assoc, indicator]; congr!
    erw [mul_mem_cancel_left hu]; simp [principalLevel, mem_Kf, ← mat_snd, j,
      (show ∃ y ∈ Ô E, 0 = · * y by use 0; simp)]
  have M {W} [RCLike W] {f : _ → W} hf := ((measurePreserving_orbitMeasure.comp
    (measurePreserving_swap (ν := V.quotMeasure))).fubini (f := f) hf).elim fun i e ↦
    And.intro i.prod_right_ae (e ▸ hasSum_integral_measure i.integral_prod_left)
  let f (γ : W) := (Z.move (j x)).archCoords (y γ); let o : W := ⟨⟨_, h1⟩, x, by simp [X]⟩
  choose k h using @mem _ W
  have sep : Pairwise (d ^ 2 ≤ ‖f · - f ·‖) := fun γ γ' ne ↦ by
    obtain ⟨w, hw⟩ := MulAction.surjective₀ (a.ext.mt ha) (y γ - y γ')
    grw [← map_sub, ← hw, hx, ((le_inf le_rfl (by grw [← one_le_firstMinimum]; simp)).trans
      inf_le_firstMinimum_sum).trans ((Z.move (j x)).firstMinimum_le (fun i ↦ ?_) fun e ↦
      ne (val_injective (hC.leftQuotientEquiv.symm.injective (QuotientGroup.eq.2 ((((mem_range_sum
      stdForm_sum).1 (by simp)).2 ?_).imp' toUnitary.symm fun _ ↦ (toUnitary.injective <| .trans (by
      ext : 2; exact (mat_sum _).trans (by simp; rfl)) ·)))))), ← norm_smul_of_nonneg R0]
    simp [norm_eq, archCoords, -algebraMap_smul, mul_pow]; grw [← hR]
    choose t ht e using (h · |>.2 i (.inr ())); convert sub_mem (ht γ) (ht γ')
    use (isUnit_algebraMap_finAdele ha).mul_left_cancel (by
      simpa [mul_sub, ← e, fun γ ↦ hy γ.1 (k γ), X,
                        -mat_mul, ↓map_smulₛₗ] using! congr(((Z.move _).vecAtPoint $hw i).2))
    simpa [mat, ← ext_iff, hy _ 1, e, eq_sub_iff_add_eq, Unique.forall_iff] using
      (congr((Z.move γ).vecAtPoint $hw ·))
  obtain ⟨m, _, _, O : ‖f o‖ ≤ d⟩ := (isOpen_principalLevel (n := n) ha).measurableSet,
    C.to_countable.to_subtype, (norm_nonneg _).trans (hS x), by simp [hd.trans', hy _ x, o, f,
    archCoords, -mat_mul, sum_prod_type, norm_eq, NeZero.one_le]
  have N (γ : Elem {o}ᶜ) : d ^ 2 / 2 ≤ ‖f γ‖ := by nlinarith [(sep γ.2).trans (norm_sub_le ..)]
  have T := tsum_inv_pow_le_of_separated (by bound) (by nlinarith [@sep · · <| coe_ne_coe.2 ·]) N
    (by simpa [← mul_assoc])
  have J γ := ((integrable_congr (ae_of_all volume (key (h γ)))).2 ((H _).mul_prod (((
    integrableOn_const (by simp)).mono_set principalLevel_le_Kf).integrable_indicator
    m))).comp_mul_left (k γ)⁻¹
  simp [Subgroup.smul_def, -Subtype.forall] at M J
  have I γ := (J γ).mul_bdd hF.1.aestronglyMeasurable (.of_forall hS)
  have b (γ : Elem {o}ᶜ) : _ ≤ v * L * S * d ^ A * ‖f γ‖⁻¹ ^ A := (integral_mono (I γ).norm
    ((J γ).norm.mul_const S) (by grw [norm_mul, hS ·])).trans <| by
    rw [integral_mul_const, ← integral_mul_left_eq_self _ (k γ)]
    simp [key, h, volume_eq_prod, norm_indicator_eq_indicator_norm]
    grw [integral_prod_mul (‖ψ _ ·‖), (hL _ (‖f γ‖ / d) (by grw [← N]; bound) fun r ↦ by
      grw [(mem_and_norm_le_of_vecAtPoint _ _ _ (X γ (k γ * (r, 1))).mat 1
        (le_prod_opNorm (X γ _).1).2 _).2,
        O] <;> simp [hy 1 x, hy γ (k γ * (r, 1)), X, o, -mulVec_single, mul_assoc, field]
      rfl).2] <;> simp [m]; linear_combination
  convert! (((hasSum_singleton ..).hasSum_iff_compl.1 ((hasSum_integral_of_summable_integral_norm
    (fun p : _ × _ ↦ (M (I p.1)).1 p.2) ((summable_prod_of_nonneg (by positivity [·])).2 ⟨(I ·
    |>.norm |> M |>.2.summable), .compl_add (.of_nonneg_of_le (by simp; positivity [·])
    ((M (I _).norm).2.tsum_eq.trans_le <| b ·) (T.1.mul_left _)) .of_finite⟩)).prod_fiberwise
    (I · |> M |>.2))).norm_le_of_bounded (T.1.hasSum.mul_left _) (b · |>.trans'
    (norm_integral_le_integral_norm _))).trans _ with h
  rw [← (hC.1.comp (val_injective.prodMap (g := fun δ : V.Γ ↦
    ⟨⟨_, by simp [Z, sum_mem_Γ]⟩, δ, rfl⟩) _)).tsum_eq (hC.2.forall.2 _)]
  simp [hF.2, K, X, mul_assoc]; rfl
  simp_intro _ [isClosedEmbedding_sum.1.2.eq_iff]
  rintro ⟨σ, ⟨_, e⟩, δ, ⟨⟩⟩ m; exists ⟨⟨σ, δ * h, by
    simp [K, X, mul_assoc] at m ⊢; tauto⟩, δ, ((sum_mem_Γ ..).1 e).1⟩
  erw [← integral_mul_left_eq_self _ x, ← mul_smul_one, ← integral_indicator_const _ m,
    ← integral_prod_mul]
  simp [key, indicator, X, o]; congr! 3
  simp [← hl _ ‹_› (x * (_, 1)), mul_assoc]
  grw [mul_assoc, T.2, ← mul_pow, pow_le_of_le_one _ _ (by omega)] <;> field_simp <;> linarith
