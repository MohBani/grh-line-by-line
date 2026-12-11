-- Excerpt of grh-compact New/Curve/ConjugatesOfJets.lean:55 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.ConjugatesOfJets

open CMLattice Fintype Function stdLattice LinearMap Matrix MvPowerSeries NeZero Real Space
  Submodule Subtype
variable {P s n n'} [Fintype n] [Fintype n'] {κ e ea eb c K} {a b : AutChar (Parameters.E P s)} {ψ
  ψ'} {ha : a.HasWeight ea ψ} {hb : b.HasWeight eb ψ'} {p : ℕ} [Fact p.Prime] [PadicPlace p] {hκ :
  IsLiftWeight n n' κ eb e} {S} [AddCommGroup S] [Module ℂ S] (k : Kernel n n' κ e ea K S) {ε :
  n → ℤˣ} (V : Space (Parameters.E P s) n ε)
namespace Parameters

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let V be standard, f standard data for ι and δ, and L a ℂ-linear form on power series. If |ι
L(Θ)| ≤ r whenever ιΘ is a theta product in `Parameters.thetaProducts` with scale c·s₁, then |ι L| ≤
r at the Taylor series of f scaled by c·per. -/
lemma excerpt_norm_jetSeries_le {ε} {V : Space (E P s) n ε} {p : ℕ} [q : Fact p.Prime] [PadicPlace p] {δ f}
    [V.IsStd] (hf : f ∈ standardData V δ) c (L : _ →ₗ[ℂ] ℂ) {r : NNReal} (H : ∀ Θ,
  .map ιₚ Θ ∈ P.thetaProducts s δ ‖ιₚ (c * P.periodFactor s)‖ n → ‖ιₚ (L Θ)‖ ≤
  r) : ‖ιₚ (L (V.jetSeries (c * P.jetScale s) f))‖ ≤ r := by
  let M := p * (P.d * P.N₁ s) ^ 6 + 1
  obtain ⟨hM, _, _, w, k, hw, -⟩ := (by simp [M] : p.Coprime M), P.exists_isTightFrame s (by
    unfold M; grw [← q.1.one_le]; lia : _ * 1 ≤ M * M)
  obtain ⟨F, hW, hF, -, K, y, _, hy, _, hs⟩ := exists_finitePart_of_isTightFrame V M (by simp :
    M * M ≠ 0) (by simp) hw.repeat_vectors (fun _ ↦ (1, 0)) (by simp) omega₀_mem_cmCurve_lattice
    (by simp [QuadField.area_eq_of_eq_scaledIdeal latticeModule_cmCurve])
  apply span_le (p :=
    (Valuation.leSubmodule _ r).comap (.restrictScalars _ (L ∘ₗ V.jetSeries _))).2 _ hf
  rintro _ ⟨x, h, rfl⟩
  simp_rw [intVacuum, ← by simpa [by simpa [monomialSection] using hF 0, mul_div_cancel₀, *] using
         hs <| (P.vacuumScale s ^ card n / card K) • V.θ, map_sum, map_smul]
  refine sum_mem fun j _ ↦ smul_mem _ (⟨_, mul_mem (by simp) (by simpa [hM.norm_natCast_eq_one,
    intVacuum] using norm_intVacuum_le_one : ‖_‖ ≤ 1)⟩ : embValRing) (?_ : ‖_‖ ≤ r)
  have ⟨γ, hγ, e⟩ := exists_finiteImage_approx hW (x + -y j)
  simp [finHeisOp, semichar, ↓rho_finVec, ← e]
  have ⟨_, h', hN⟩ := exists_forall_mul_mem_Ô (finiteImage (algebraMap P.K _ δ * M • γ ·))
  obtain ⟨_, m, _, ⟨⟩⟩ := WfDvdMonoid.max_power_factor h' q.1
  use H _ ⟨_, _, _, _, m * M * M, _ / M / _ * (_ * _), _, hw.repeat_vectors, by
    simp [hF, PowerSeries.map_subst, linearSeries, smul_eq_C_mul, apply_ite, monomialSection]
    rfl, by grind [q.1.dvd_mul, q.1.coprime_iff_not_dvd], by simp [hM.norm_natCast_eq_one, jetScale,
    field], fun (i, t) ↦ by convert neg_mem (mul_mem_of_quadInt _ (herm_mem_quadInt (_ * m • M • _)
    (mem_Ô.2 fun w ↦ by_cases (by simpa [finiteImage, add_sub, -smul_eq_mul] using nsmul_mem
                                    (sub_mem (nsmul_mem (add_mem h (integralAfter.of_integral hγ))
    M) (integralAfter.of_integral (hy j))) m t w ·) (by simpa [by simpa using v_algebraMap_eq_one ·,
    finiteImage, (mul_left_comm _ m.cast)] using (mem_Ô.1 (hN t) w))) (hw.1 i.1))
    omega₀_mem_cmCurve_lattice); simp [← Finset.mul_sum, mul_assoc, field]⟩

end Parameters
