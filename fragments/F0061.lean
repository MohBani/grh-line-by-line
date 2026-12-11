-- Excerpt of grh-compact New/Filling/TopFloor.lean:210 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.TopFloor

noncomputable section
open Finset Subgroup ENNReal InnerProductSpace Level Matrix MeasureTheory IntegralPlace Place
  QuotientGroup SemilocalField Set Size MeasureTheory.Measure Measure ComplexOrder Function Filter
attribute [local simp] div_eq_top mul_eq_top mul_mem indicator Units.smul_def weylRatio intVectors
  le_of_lt mul_assoc mul_pow genIndex_pos prod_mem
variable {A ι} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P :
  IntegralPlace A] [Fintype ι] {m} {T : 𝔰.Form A}
  [IsHermUnit T.splitGram] {F : Level ι T (m + 1)} {x y u k : T.G} {g : Aˣ} {u' : T.G} {g' : Aˣ}
variable (Z : F.IntermediateGroup) [h : IsStdLevel F] {j K : ℕ} (r t) {p q : ℕ → Aˣ} {ξ : Aˣ} {Γ :
  Gauge F} (hj : j ≤ 𝔰.ϱ) (hr : r + 10 ^ 8 * 𝔰.n ^ 4 ≤ 𝔰.k) (ht : t + 10 ^ 10 * 𝔰.n ^ 4 ≤ 𝔰.k)
namespace IntegralPlace.IsStdLevel

lemma excerpt_iv {B} (hB : 2 ≤ B ∧ volume (P.R \ P.intUnits) ≤ B⁻¹) : 2⁻¹ ^ 𝔰.n ≤
  F.groupMeasure (unitaryLevel R 1 T.splitGram) := by
  grw [← h.box_eq.2.1, ← h.le_stackMeasure_boxSet _ _ (zero_add _), ← one_sub_inv_two, hB.1, ← hB.2,
    ← @volume_O A, le_measure_sdiff, sdiff_sdiff_le]

end IntegralPlace.IsStdLevel
end
