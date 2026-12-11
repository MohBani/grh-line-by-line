-- Excerpt of grh-compact New/Rows/LiftVolumeHeight.lean:47 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LiftVolumeHeight

open Module ComplexConjugate Finset Function PolyRep IsAlgClosed LinearMap Matrix NumberField
  AuxPair Real Space LevelPlaces.LevelForm
variable {T U V} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Module.Finite ℂ T]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Module.Finite ℂ V] {gl : T →ₗ[ℂ] V} {u : U →ₗ[ℂ] V} {A} {γ : ℂ} (k : ℂ)
namespace Data
variable {P} {D : Data P} {j : D.LiftIndex} {ϑ : D.Twist} {gl : Tables j →ₗ[ℂ]
  (D.auxPair ϑ j).FormV} {L : Submodule ℂ _} {β} (sep : ∀ z : L, gl.adjoint z = 0 → z = 0)
  (tst : ∀ (z : SubmoduleElem L), (D.auxPair ϑ.toTameChar j).IsTested D.e₀ Lᗮ (gl ((adjoint gl) z)))

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
include sep tst in
/-- Let gl* be injective on L, gl gl*L tested (`AuxPair.IsTested`), gl ζ integral at φ: ℂ → ℂ_ℓ
whenever ζ̄ is integral at φ∘conj, and `DenominatorLe` hold at ι. Then |ι det(𝗁·pr_L gl
gl* on L)| ≤ exp(dim L·rβ), 𝗁 = `smallHookNumber`. -/
lemma excerpt_norm_det_compressedGramOp_padic_le (ι : PrimePadicIso) (int : ∀ ζ (φ : PadicPlace ι.1),
  (∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0
  a.2.out (star (ζ a)) ≤ 1) → gl ζ ∈ integralForms φ) (h : DenominatorLe ι.2 _ D.e₀ L β) :
  ‖ι.2 (compressedGramOp (smallHookNumber j) L gl).det‖ ≤ exp (finrank ℂ L * (D.r * β)) := by
  choose δ hγ _ using fun c : D.SmallClasses ↦ exists_mul_mem_integralAbove ι.1 c.out 1
  let f (a : _ × _) : Tables j := .toLp 2 fun b ↦ (star (weightRep _ 0 _ (δ b.2)⁻¹
    (star (((ite (b = a.1) (of fun i k ↦ fockPairing ℤ (nablaBasis ℤ _ _ i)
    (nablaBasis ℤ _ (untwistedAuxPair j).colsMinus k)) 0).map (↑)).col a.2))) :)
  have Y a ζ : inner ℂ (f a) ζ = smallHookNumber j * conj (weightRep _ 0 _ (δ a.1.2) (star (ζ a.1))
    a.2) := by erw [PiLp.inner_apply, Fintype.sum_eq_single a.1, show inner .. = gramForm _ _ from
    dotProduct_comm .., ← conj_gramForm, ← star_star (R := _ → ℂ) (ζ _), ← gramForm_map_weightRep
    (e := 0) conj (δ a.1.2)] <;> simp +contextual [f, comp_def, gramForm_apply, ← mulVec_single_one,
    -mulVec_single, ← map_mul_intCast, weylGram_mul_fockPairing, ← diagonal_intCast]
  choose c z e hz using exists_auerbach (finBasis ..) (fun a ↦ innerₛₗ ℂ (f a) ∘ₗ
    gl.adjoint.domRestrict _) (fun v h ↦ sep v (PiLp.ext fun c ↦ star_injective (R := _ → ℂ)
    ((Representation.apply_bijective ..).1 (by ext; simpa [Y] using h (c, _)))))
    (complexToCp ι.2) fun _ ↦ continuous_bot
  convert card_rowIndex D ▸ h _ rfl (gl ∘ f ∘ c) _ ?_ fun a ↦
    ⟨?_, tst ((smallHookNumber j : ℂ) • z a)⟩
  any_goals intros; apply int; intro; rw [← weylGauge_embFin, @weylGauge_le_one_iff (hk := hγ _)]
  simp [← det_toMatrix z, toMatrix_apply, ← z.coord_apply, e, compressedGramOp, adjoint_inner_right,
    det_apply]
  · simp [f, IsUltrametricDist.norm_intCast_le_one]
  simpa [Y] using fun i ↦ hz (_, i) a

end Data
