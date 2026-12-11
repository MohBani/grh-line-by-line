-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:33 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.GluedFormTheta

open Finset _root_.Nat CMLattice ComplexConjugate Fintype IsUltrametricDist Matrix Modulus
  MvPowerSeries PadicInt Parameters Real Sum

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let w(σ) ≤ m_σ ≤ w(σ) + x^42. Some t ≠ 0, with conjugates at most exp(fmb/k), works for all
moduli (ϖ) and ι: ℂ → ℂ_p: some indicator datum on Hom(I_1, I_12) has a scaled Taylor coefficient a
of degrees m_σ with |ι(κ₀^12·∏m_σ!·a/t)| ≥ p^{−F(p)}. Here w = `Data.nominalWeight`, F =
`Data.forcedPart`, κ₀ = `Parameters.vacuumScale`, ϖ = `Data.piGBar`; x, f, m, b, k are the data's.

Some jet is no more divisible than predicted. -/
theorem Data.excerpt_depth_indicator_jet {P} (D : Data P) (m : _ → ℕ) (hm : ∀ σ, D.nominalWeight σ ≤ m σ ∧
  m σ ≤ D.nominalWeight σ + D.x ^ 42) : ∃ t ≠ 0, (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ exp (D.f * D.m / D.k *
  D.b)) ∧ ∀ 𝔪, 𝔪.ideal = .span {D.piGBar} → ∀ p [Fact p.Prime] [PadicPlace p], ∃ α x₀,
  (∀ σ, ∑ i, α (σ, i, ()) = m σ) ∧ p ^ (-D.forcedPart p) ≤ ‖ιₚ (P.vacuumScale D.s ^ 12 / t * (∏ σ,
  (m σ)!) * coeff α (Space.jetSeries _ (conj ↑D.piG * P.jetScale D.s)
  (modDatum (stdSpace _ _) (stdSpace _ (Fin 12)) 𝔪 (Pi.single x₀ 1) vacVector)))‖ := by
  let V := (stdSpace D.E Unit).hom (stdSpace _ (Fin 12))
  obtain ⟨g0, y, t0⟩ := NeZero.ne D.gProd, exists_intVacuum_ne_zero (V := V)
  let Q := D.gProd ^ (2 * (D.f * 12)) * ∏ σ, D.depthLossInt (m σ)
  have Q0 : Q ≠ 0 := by unfold Q depthLossInt; positivity
  refine ⟨Q * _, by positivity, fun σ ↦ by
    grw [(P.exists_algEquiv_norm_eq σ).choose_spec, map_mul, norm_mul, norm_intVacuum_le,
      ← exp_nat_mul, ((le_add_of_nonneg_right (by positivity)).trans (add_assoc ..).ge : _ ≤ P.c)]
    simp [Q, depthLossInt]; grw [ascFactorial_le_pow_add, tsub_le_self, le_floor (hm _).2,
      nominalWeight_add_le, floor_le_ceil, le_exp_log (_ ^ _ * _), ← exp_add]
    simpa using D.le_of_hasLogBound, fun 𝔪 hS p o _ ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : _ × _ →₀ _, (a ⟨·, ()⟩) = m := ⟨Finsupp.equivFunOnFinite.2 (m ·.1), rfl⟩
  obtain ⟨q, hp1, J, _, w, c, hw, hc, i, h⟩ := o.1.pos, o.1.one_lt, @exists_isTightFrame P D.s p _ _
    D.gProd (a.degree * 3)
    (by rify [Finsupp.degree_eq_sum]; grw [(hm _).2, nominalWeight_add_le]; simpa using
    D.le_of_hasLogBound)
  set S := P.periodFactor _
  let μ i := fun (x, ()) ↦ ιₚ (S * conj (Φ x (w i)))
  let Θ := ∏ i, (taylorVia ιₚ P.cmCurve.θ).subst (linearSeries (μ i)) ^ c i
  choose e he hN' using exists_monomial_max_norm_coeff (P.cmCurve.multiPhiRing μ) rfl Θ
  let Φ α :=
    (∏ i, (taylorVia ιₚ P.cmCurve.translatedWpDeriv).subst (linearSeries (μ i)) ^ e α i) * Θ
  let N α := ‖coeff α (Φ α)‖₊
  have hΘ H h : IsCarriedBy N 1 (H * Θ) := (⟨![·], by simpa using! hN' _ _ h⟩)
  have r : IsCarriedBy N 5 Θ⁻¹
  obtain ⟨⟨_, _, H⟩, j, hj⟩ := P.cmCurve.exists_log_theta, isClosed_property denseRange_natCast
    (isCompact_range (f := (∑ b, · b ^ 2)) (by fun_prop)).isClosed (·.sum_four_squares.elim
    fun a ⟨b, c, d, e⟩ ↦ ⟨![(a : ℤ_[p]), b, c, d], by simp [← e]⟩) (-1 + -1)
  have r b {k H} (h : IsCarriedBy N k H) := h.mul (H' := Θ.rescale fun _ ↦ (j b).1 • 1)
    (hΘ 1 (by simp) · |>.mono (by simp; grw [norm_le_one]; simp))
  have ⟨u, v, k⟩ := P.cmCurve.isSeriesGenerator_translatedWpDeriv.exists_mul_eq_one (SetLike.coe_mem
    (∏ b, ⟨_, (H.2.2.2.2.2 ((j b).1 • 1, (j
    b).1 ^ 2 • 1) (denseRange_natCast.induction_on (j b) (isClosed_closure.preimage (by fun_prop))
    (subset_closure ⟨·, by simp [sq, Algebra.smul_def]⟩))).2.1⟩)) (by simp [*])
  convert r 3 (r 2
    (r 1 (r 0 (hΘ _ (SetLike.coe_mem (∏ i, ⟨_, subst_mem_multiPhiRing _ v i⟩ ^ c i))))))
  refine .mp ?_ congr(∏ i, PowerSeries.substAlgHom (a := linearSeries (μ i)) (by simp) $k ^ c i)
  simp [*, Θ, MvPowerSeries.inv_eq_iff_mul_eq_one, expSubst_add, rescale_subst, add_smul,
    ← sum_smul, mul_pow, ← expSubst_sum, by simpa using congr(($hj).1)]; ring
  have h6 := by simpa [mul_assoc, Θ] using (hΘ · · |>.mul r)
  choose f k l using katz_divisibility_limit P.cmCurve
  have hC a := by simpa [norm_natCast_eq_inv_pow_padicValNat, ← rpow_natCast, ← rpow_mul, q,
    ← rpow_sum_of_pos] using ((h6 _ (subst_mem_multiPhiRing _ (k _) i) a).mono
    (by simp [μ, -map_mul, h]; grw [← norm_mul, ← l]) :)
  obtain ⟨α, hα, H⟩ : HasLargeSplit N 12 a (p ^ (-D.forcedPart p - ∑ x,
    ↑(padicValNat p (D.depthLossInt (a x))) + ∑ x, ↑(padicValNat p (a x)!)))
  · by_cases l : chiK P.d p = 1
    · convert ((hC a).mul (hC 0)).mono _ <;> simp [forcedPart, localAsk, nonsplitWeight, *,
        Finset.sum_nonneg]
    have k i := (coprime_primes o.1 (D.g_prime i)).2 (l <|
      chiK_eq_one_of_modEq_one <| · ▸ D.g_modEq_one _)
    obtain ⟨s1, i, y, A, h4⟩ := (@norm_iota_periodFactor_eq_one P D.s p _ · (l ∘ chiK_eq_one_of_dvd
      _ o.1)), D.exists_isFrobPacking hm o.1 l
    obtain ⟨b, e, τ, t, u, z, G⟩ := exists_hasLargeSplit_of_pairs l A (by simpa using hΘ 1)
      (by simp [Θ]) r ⟨_, _, _, _, 1, S, 0, hw.repeat_vectors, by
      simpa [Θ, μ, S, *, prod_prod_type, Fintype.prod_sigma] using .mul_right (k 0) (k 1)⟩
    obtain ⟨⟨a, rfl⟩, ⟨h, rfl, h4⟩ | h4⟩ := exists_add_of_le e, h4
    obtain ⟨F, H⟩ : ∃ F : P.cmCurve.multiPhiRing μ,
      IsLowestTerm 1 F a (ιₚ (conj S * S * D.gProd) ^ a.degree) := a.toMultiset_toFinsupp ▸
      a.toMultiset.induction_on ⟨1, by simp [IsLowestTerm]⟩ fun (x, _) _ ⟨F, v⟩ ↦ by
      simp_rw [← Multiset.singleton_add, map_add, pow_add]
      refine ⟨⟨_, ∑ i, .C (c i * ⟨_, norm_periodFactor_mul_conj_le_one (ι :=
        ⟨ιₚ.comp conj⟩) (hw.1 i) x⟩) * .X i, RingHom.comp_apply ..⟩ * F, .mul (fun d hd ↦ ?_) v⟩
      simp [Finsupp.weight_apply, le_succ_iff, Finsupp.sum_eq_one_iff, map_mul, -map_natCast,
        ↓substAlgHom_X, coeff_monomial, mul_assoc, @eq_comm _ d] at hd ⊢
      obtain rfl | ⟨y, _, ⟨⟩⟩ := hd.imp_left d.degree_eq_zero_iff.1 <;> simp [Finsupp.single_apply]
      simpa [μ, mul_sum, mul_assoc, mul_left_comm (ιₚ S), apply_ite ιₚ, cast_comm,
        apply_ite factorial, Finsupp.single_left_inj] using congr(ιₚ (conj S * S * $(hw.2 _ y)))
    apply (G.mul (h6 _ F.2 _)).mono
    simp [H a, gProd, (k _).norm_natCast_eq_one, show ‖ιₚ (conj _)‖ = 1 from s1 ⟨.comp ..⟩, *, S,
      nonsplitWeight, sq,
      ← sum_mul, sum_prod_type, field, mul_self_sub_one, ← cast_sum] at h4 ⊢; linarith
    apply (G.mul (hC a)).mono
    have v {x n} (h : n ≤ (b + a) x) := @padicValNat_factorial_mem_Icc p _ n (D.b₂ * 2) (by
      grw [h, pow_mul, ← Nat.lt_pow_self hp1, ← @cast_le ℝ, (hm _).2]
      use D.le_of_hasLogBound)
    grw [(v le_rfl).2, ← (v le_add_self).1, ← (v (t _)).1] <;> simp [← rpow_add, ← cast_sum, ← z,
      hp1, q, ← mul_sum, div_eq_inv_mul, Finsupp.degree_eq_sum, sum_prod_type] at h4 ⊢ <;> linarith
  let γ := Finsupp.equivFunOnFinite.2 fun (s, i, ()) ↦ α i (s, ())
  set L := V.jetSeries _
  have he b i : e (α b) i * 3 ≤ c i
  grw [Finsupp.le_degree, he, ← hc, ← hα, map_sum, ← single_le_sum] <;> simp
  obtain ⟨F, -, hF, hA, K, u, k, hx, hK, hs⟩ := exists_finitePart_of_isTightFrame V D.piG g0
    (by simpa [gProd] using congr($(D.norm_piG).val.1)) hw (fun (i, b, _) ↦ (_, 0, e (α b) i))
    (Nat.sub_add_cancel <| he _ ·.1) omega₀_mem_cmCurve_lattice
    (by simp [QuadField.area_eq_of_eq_scaledIdeal latticeModule_cmCurve])
  obtain ⟨x, -, E⟩ := (by simpa only [(exists_heis_vacElem_eq_sum_modDatum _ _ hS (hx
    _)).choose_spec, sum_smul, map_sum, V, map_smul, map_mul, mul_sum, ← sum_product',
    Space.rho_finVec, LinearMap.comp_apply, ← coeff_map, smul_eq_mul] using congr(ιₚ (V.θ (V.ϱ
    (finVec y) $(hs (coeff γ ∘ₗ L))))) : _) ▸ exists_norm_finsetSum_le ..
  use γ, x.2, by simp [γ, ← hα]
  rw [(by simpa using (hF 0).2 :), show _ * _ = S by simp [jetScale, field], (?_ : MvPowerSeries.map
    ιₚ _ = ∏ b, rename (·.1, b, ()) (Φ (α b))), (?_ : coeff _ _ = ∏ b, coeff _ (Φ (α b)))] at E
  simp [Q, N, intVacuum, prod_prod_type, rpow_add, rpow_sub, q, rpow_sum_of_pos,
    prod_eq_zero_iff] at Q0 E H t0 ⊢
  grw [hA, norm_natCast_le_one, ← H] at E
  simp [field, *, norm_natCast_eq_inv_pow_padicValNat] at E ⊢; linarith
  simp [coeff_prod, coeff_rename, prod_univ_sum]
  rw [sum_comm' (t' := {α}) (s' := fun β ↦ {∑ b, .single b ((β b).mapDomain (·.1, b, ()))})] <;>
    simp [Finsupp.ext_iff, ite_and, Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply,
      sum_prod_type, @eq_comm _ (ite ..)]
  clear * -; aesop
  simp (disch := fun_prop) [Φ, Θ, taylorAtZero_congr _ (monomialSection_eq _ _), taylorVia]
  simp [μ, rename_eq_subst, subst_comp_subst_apply, he, subst_mul, PowerSeries.subst, map_subst,
    subst_pow, ← prod_mul_distrib, prod_prod_type_right, PowerSeries.map]
  simp [← rename_eq_subst, linearSeries, sum_prod_type, mul_comm (_ ^ c _), smul_eq_C_mul]

