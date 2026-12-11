-- Excerpt of grh-compact New/Filling/AmplitudeSums.lean:30 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.AmplitudeSums

open NumberField MeasureTheory Measure Complex ENNReal Classical Finset Fintype
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} {S :
  Filling E 𝔰}
attribute [local simp] mul_assoc SMul.smul
variable {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : IsUnimodularHaar ν]

lemma excerpt_tsum_integral_apply {X J I} [MeasurableSpace X] {μ : Measure X} [Countable J] [Fintype I]
    {g : J → X → EuclideanSpace ℂ I} (m : ∀ j, Measurable (g j)) (h : ∑' j, ∫⁻ x, ‖g j x‖ₑ ∂μ < ∞)
    i : (∑' j, ∫ x, g j x ∂μ) i = ∫ x, ∑' j, g j x i ∂μ := .trans ((funext fun j ↦
  eval_integral_piLp (.eval_piLp ⟨by fun_prop, (ENNReal.le_tsum j).trans_lt h⟩) i) ▸
  (EuclideanSpace.proj i).map_tsum (.of_enorm (ne_of_lt (by grw [enorm_integral_le_lintegral_enorm,
  h])))) (integral_tsum (by fun_prop) (ne_of_lt (by grw [PiLp.enorm_apply_le, h]))).symm

end Filling
