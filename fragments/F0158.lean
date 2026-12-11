-- Excerpt of grh-compact New/Filling/Moments.lean:189 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.Moments

open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [ok :
  S.IsAdmissible] {V} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Second moment bound: under `Filling.IsAdmissible`, for i = 0, 1, the energy `Filling.energy` of
the terms outside the Bessel subgroup S(E⁺), over the s whose i-th component is that of an element
of the image S̄ of S, is at most b⁻¹²d₁, d₁ = |S̄|·D_c, D_c = `Filling.columnDim`. -/
lemma excerpt_energy_compl_besselS_le [StablyUnram E] i :
    energy (S.amplitudeSum (S.ratMiddle E).besselSᶜ) {s | ∃ t ∈ S.reducedImage besselS, s i = t i} ≤
  (S.b ^ 12)⁻¹ * S.besselEnergy := S.of_size_bounds (by
  intros; obtain _ := S.ϱ_le_k, @besselFrame_castSucc 𝔰 ⟨0, pos_of_gt S.ϱ_le⟩
  grw [energy_le_of_linkEnergy_le (by bound) (by grind [IsStable, S.isStable_besselS]) ?_ (by simp)
    (fun s h ↦ ⟨image (.map (.mk i) id) ⊤, (prod_image (by intro; grind)).ge,
    forall_mem_image.2 fun p _ ↦ ⟨⟨Pi.single (0 : Fin (𝔰.ϱ + 1)) 1, by simp⟩,
    .symm ?_⟩⟩) le_rfl le_rfl ∅ (by
    simp [S.card_chosenPlaces]; grw [← ok.mainEnergy_le, codimFactor, g_le_b_pow, ← le_levelPrime]
    simp [div_pow, field, pow_mul _ 4 2, tailScale_pow_four]; ring_nf; bound)
    (by simp [linkEnergy])]; simp
  · rintro ⟨γ, n, c, c', _, ⟨_, ⟨t, ht, rfl⟩, hs⟩, ⟨k, rfl, hk⟩, ζ, hζ, h⟩
    choose X Y e h using (h · bot_le)
    have h3 : (1⁻¹ * stdEmbFin (U.of isUnit_one (scalar Unit ζ) (by simp [mul_comm, hζ])) *
        1).1 () () = k.1.1 (𝔰.besselFrame 0) (𝔰.besselFrame 0) := by
      obtain _ := congrFun (e 0) (𝔰.besselFrame 0),
        congrFun₂ (hk ▸ frameImage_termPosition) (𝔰.besselFrame 0) 0
      simp_all [classCoord_eq_fromBlocks, mul_apply, U.of, mulVec_eq_sum, Fin.sum_univ_succ]
    have := S.eq_one_of_reduceAt_eq_one (by simp; omega) _ (mem_Kf.2 fun _ _ ↦
      h3 ▸ k.2.isIntMatrix _ _) fun w ↦ by
      ext; convert hs ▸ reduction_apply_congr 1 i w
        (mem_besselS_iff_frameImage.1 ht (𝔰.besselFrame 0) 0 bot_le)
      use congr(reduceAt _ ⟨$h3, _⟩); simp
    cases (by simpa [U.of] using congr($this.1 () ()) : ζ = 1)
    cases n (mem_besselS_iff_frameImage.2 fun j ↦
      wellFounded_lt.fix fun b ↦ by clear * - e h; grind [congrFun
      (e b) j, mulVec_apply_eq_sum, Fintype.sum_eq_single b, Matrix.one_apply, submatrix_apply])
  obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := h; have := (mem_besselS_iff_frameImage.1 hk · 0)
  simp [h, ← intGL_map_reduceAboveG, Units.smul_def]; simp_all [funext_iff, mulVec_eq_sum,
    inclMatrix, -Sum.forall, ite_eq_iff', ← Submonoid.one_def, ← ZeroMemClass.zero_def])

end Filling
