-- Excerpt of grh-compact New/Rows/MonomialCoefficientVector.lean:47 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.MonomialCoefficientVector

open Nat Fint Fintype Function PolyRep Ideal LValueData Matrix MvPolynomial AuxPair LevelPlaces Real

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Passage to the good part keeps integrality: for j : ℂ → ℂ_l, a twist ϑ, a in ℂ, s in 𝖦 =
`Data.G` and z in `Data.principalForms` on Y₀, if a·ι(z) is integral at j (ι = `iotaAtLevel` ϑ),
so is a·ι(|𝖦|e₀sz), with e₀ =
`Data.e₀`. -/
theorem Data.excerpt_goodProjTranslate_mem_integralForms {P} {D : Data P} {l} [Fact l.Prime] (j :
  PadicPlace l) {ϑ} {a : ℂ} {z} (h : a • iotaAtLevel ϑ z ∈ LevelForm.integralForms j) s :
  a • iotaAtLevel ϑ (D.goodProjTranslate s z).1 ∈ LevelForm.integralForms j := fun _ ↦ by
  erw [weylGauge_smul, iota_goodProjTranslate_apply, ← weylGauge_smul,
    Finset.smul_sum]; apply weylGauge_sum_le <;> intros; simp
  grw [smul_comm, weylGauge_smul, norm_le_one_of_isIntegral, one_mul, ← weylGauge_mul]
  exacts [h _, Kf_le_localLevel (groupLift ..).2, norm_nonneg _,
    D.isCentralProj_e₀.isChar.isIntegral _]

