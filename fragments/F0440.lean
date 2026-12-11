-- Excerpt of grh-compact New/Rows/MemberOrthogonality.lean:62 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.MemberOrthogonality

open AutChar ComplexConjugate Fintype G Gf MatMul Matrix MeasureTheory AuxPair Prod Space Sum
  ThetaKernel
variable {E r n N a l} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype l]
    [WeilData E] {O : AuxPair E r n} {z} (V : DividedSplitting N l a O z) {l₀} [Nonempty r] (hO :
  O.FitsParams l₀) (hQ : ∀ i, O.ψ (O.twistPlace i) ≠ 1) {Ξ} (hM :
  ∀ (i) (v : (x : O.ChosenIndex) → _), v i ≠ 0 → (O.formAction.asAlgebraHom
  (piTensorElem fun i ↦ reflectionSum (O.ψ _) (v i))) Ξ = 0) (h0 : O.θ Ξ = 0) {w} {hw : _ ≠ w} {hS}
  (hH : O.heckePolyOnForms hw hS (O.testValue w) Ξ = 0) (hn : 2 * card r + 2 * card N + 3 < card n)
include hO hQ hM h0 hH hn
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Under the hypotheses of `descentsVanish_hypSum`, let C be U(l)(ℝ)-equivariant, x supported at M,
the rows e′ in N, and each k in the open K ≤ K₀ fix Ψ with x⁻¹kx ∈ K₀ fixing Y. Then h ↦ ⟨point form
at (h₁,h)x of C(kernel at h), Ξ⟩ has K-class sum zero.

Non-lifts sharing one Hecke root have zero theta periods. -/
lemma excerpt_stdClassSum_period_eq_zero (ε : N ⊕ l ≃ n) {κ Y e'} hY (C : _ →ₗ⋆[ℂ] _) (hC : ∀ (g y :
  GInf E 1) ζ, (∀ τ, (g τ).1 = reindexGL ε (blockGL (1, y τ))) → conjWeylRep _ O.detExp g (C ζ) =
  C (conjWeylRep κ 0 y ζ)) {b 𝔪} (h𝔪 : 𝔪.places ⊆ O.places) {Ψ g h₁ x} (hx :
  x ∈ supportedOn n (.range O.chosenPlace)) {K} [ho : IsLevel K] {f} (hf : ∀ h, f h =
  inner ℂ (pointForm (Y := Y) (U.block ε (h₁, h) * x) hY e' (C (kernelVector O b 𝔪 Ψ κ g h))) Ξ) {u}
  (he : ⇑e' = ε ∘ inl ∘ u) (hk : ∀ k, k.1 ∈ K → (∀ T, Ψ ((𝔪.reductionK₀ k⁻¹).1 * T) = Ψ T) ∧ ∃ m,
  ∀ i, (Kf.reduceAt _ ⟨x⁻¹ * U.block ε (1, k) * x, m⟩).1 * Y i = Y i) : stdClassSum K f = 0 := by
  obtain ⟨o, s, t⟩ := (exists_reduceAt_mul_incl_eq hY e').choose_spec
  simp_rw [inner_pointForm] at hf; set A := Exists.choose _
  let D : _ →* G E 1 := blockEmb (e := ε) elim_one_one.symm
  have ⟨y, z⟩ := not_forall.1 (eq_zero_of_realVec (f := pairWeil O.W (stdSpace ..) O.a b⁻¹ (g, 1,
    h₁) (vacElem _)).mt fun e ↦ by simpa using congr(dataInner _ $e $e))
  rw [← θ_ϱ, varrho_pairWeil, ← pairTheta] at z
  set v := (O.W.hom (stdSpace E N)).ϱ _ _
  let φ j := (O.W.hom (stdSpace ..)).boxProd (homSigns_sum_target (e := ε) (by simp)) v (modDatum
    O.W (stdSpace ..) 𝔪 Ψ (polyVector _ (fockLetters O.signs O.ord (-1) (nablaBasis ℂ _ κ j))))
  have hφ j : projOn _ O.places.conjClosureᶜ (φ j) = φ j := by erw [← boxProd_projOn,
    projOn_ϱ _ (by simp [matToVec, vecToMat, realVec, mul_apply, snd_sum]), projOn_vacElem,
    projOn_integrated, projOn_name_vacElem _ (by clear * - h𝔪; grind)]; rfl
  let L j := gramForm (C (Pi.single j 1))
  have Y j := (isAutomorphic_star_algFormCoeff (L j) Ξ).comp_mul_right (1, x * A)
  let F h := ∑ j, pairTheta _ _ O.a 1 (φ j) (g, h) * star (algFormCoeff 1 (L j) Ξ.1) (h * (1,
    x * A))
  obtain ⟨this, o⟩ := (Y · |>.1), mul_mem (supportedOn_mono (by simp) hx) o
  have hΓ γ m h : F (γ * h) =
    F h := congr(∑ j, $((pairThetaKer ..).swap.theta_rat_mul _ m h) * $((Y j).2 _ m h))
  have e y h : F (D (h₁, y, h)) = pairTheta _ _ O.a b⁻¹ v (g, h₁) * conj (f h) := by
    simp (disch := simp [blockEmb]) only [F, φ, pairTheta, D, ← inv_mul_cancel b,
      theta_boxProd_target, mul_assoc, modDatum, pairWeil_boxProd_target (g₁ := (1, h₁)) (g₂ := (y,
      h)) .., ← Finset.mul_sum, ← rep_apply_apply, pairWeil_integrated_right,
      (by simp : (g, y, h) = (g, ↑h) * (1, y, 1)), realPairWeil_fockLetters]
    erw [hf, ← gramForm_conjWeylRep (D (1, y, h)).1⁻¹, hC _ y⁻¹ _ (by tauto),
      pi_eq_sum_univ' (conjWeylRep κ _ _ _), toLin'_apply, ← star_inj]
    simp [algFormCoeff_apply, mul_assoc, weylRep, schur_map, -map_inv]; tauto
  have := (period_eq_zero (by fun_prop) hΓ (fun c m h ↦ sum_congr _ _ fun j ↦ by erw [← mul_one g, ←
    mk_mul_mk, pairTheta_mul, pairWeil_eq_smul_of_projOn_eq _ (hφ j)] <;> simp [↓m,
    upsilonU1_det_of_mem_Kf m.1, mul_assoc h, ← (commute_supportedOn_trivialOn
    o (supportedOn_compl.le m.2)).eq, ← algFormCoeff_algFormRep, Ξ.algFormRep_eq_self_of_mem
    (inf_trivialOn_le_levelOf ⟨m.1, supportedOn_compl.le m.2⟩)]) ε (by simp) (fun ψ hψ ↦ funext
    fun a ↦ .trans (by simp [hypSum, lift, F, theta_boxProd_source, pairTheta, Finset.mul_sum,
    mul_comm O.a, pairWeil_boxProd_source, mul_assoc, -θ_apply]) ((integral_finsetSum _ fun j _ ↦
    integrable_theta_mul _ (Y j).mem_rapidFunctions ..).trans (sum_eq_zero _ fun j ↦
    congrFun ((lift_omega_left _ (isAutomorphic_star_algFormCoeff _ Ξ) (1, x *
    A)⁻¹).symm.trans (descentsVanish_hypSum hO hQ hM h0 hH hn _ _ (projOn_pairWeil
    ((boxProd_projOn ..).symm.trans congr(boxProd homSigns_sum_source $hψ $(hφ j))) _ fun w m ↦
    onHom_atPlace_mem (by simp) ((not_or.1 m).elim (mem_supportedOn.1 (inv_mem o) w) ▸ one_mem _))))
    (.sum (a, g))))) h₁).symm.trans (integral_quotMeasure_eq_classSum (fun γ _ h ↦ .trans (by
    simp [D, ← map_mul]) (hΓ (D (1, γ)) (by simpa [D]) _)) (by simp [e, D]; tauto) K fun k q h ↦ ?_)
  simpa [z, ← mul_classSum, ← map_classSum]
  lift k to Kf E l using ho.1 q; obtain ⟨p, m, a⟩ := hk k q
  have := congr($(O.smul_chosenGLRep_eq Ξ 1 (k := A⁻¹ * ⟨_, m⟩ * A) rfl ?_).1 (U.block ε (h₁,
    h) * x * A))
  simp [← mul_assoc, ← Pi.one_def, ← (U.block ε).map_mul] at this p
  simp +unfoldPartialApp [kernelVector, modKernel_mul_Kf_right, *]
  simp [*, Kf.reduceFamily, ← t, transpose_nonsing_inv, -elim_inl, -elim_inr,
    inv_mul_eq_iff_eq_mul_of_invertible, Matrix.mul_right_inj_of_invertible]; intro
  erw [((MonoidHom.eq_iff _).2 (Kf.reduceAt_eq_one_of_atPlace (w :=
    O.twistPlace _) (by simp [atPlace_twistPlace_eq_one hx]))).trans (map_block_eq_blockGL _ ε
    1 k).2, mul_inclMatrix]; simp [← ext_iff, reindex_equiv ε, inclMatrix, @eq_comm N]
