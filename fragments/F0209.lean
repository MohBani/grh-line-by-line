-- Excerpt of grh-compact New/Rows/ComparisonForms.lean:116 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.ComparisonForms

noncomputable section
open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair
variable {P} {D : Data P} (j : D.LiftIndex)
variable (ϑ : D.Twist)
attribute [local simp] apply_eq_evalForm map_classSum levelOf_le_Kf classSum

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let p be prime to the norm N(Q) of the twist ϑ and φ a p-adic place. If each conj ζ(a) is
integral (`weylGauge` ≤ 1) at its class representative for φ∘conj, then the form `comparisonForm` ζ
is integral at φ. -/
lemma excerpt_comparisonForm_mem_integralForms ζ p [Fact p.Prime] (φ : PadicPlace p) (q : p.Coprime
  ϑ.levelNorm) (hζ : ∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0 a.2.out (star (ζ a)) ≤ 1) :
  comparisonForm j ϑ ζ ∈ LevelForm.integralForms φ := by
  simp_rw [comparisonForm_apply, classSum, finsum_eq_sum_of_fintype, smul_sum]
  refine sum_mem fun b _ ↦ sum_mem fun _ _ _ ↦ ?_
  simp [↓classAut_rowFixingLevel_eq_bot j ϑ b.1.1]
  grw (transparency := default) [weylGauge_smul, weylGauge_deltaForm_le isOfFinOrder_level_char,
    weylGauge_mul, (splittingV j ϑ).weylGauge_cartanProduct_le (M := D.gProd)
    (D.ideal_untwistedModulus_eq_span.ge (by simp [← piGBar_mul_star, Ideal.mul_mem_right]))
    (glueLattice ..).2, ((lineScale j).2.2
    ..).1 _ q, hζ] <;> simp [Kf_le_localLevel _, mul_inv_le_one]; simp [weylGauge]

end
