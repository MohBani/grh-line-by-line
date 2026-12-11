-- Excerpt of grh-compact New/Filling/TopFloor.lean:55 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.TopFloor

noncomputable section
open Finset Subgroup ENNReal InnerProductSpace Level Matrix MeasureTheory IntegralPlace Place
  QuotientGroup SemilocalField Set Size MeasureTheory.Measure Measure ComplexOrder Function Filter
attribute [local simp] div_eq_top mul_eq_top mul_mem indicator Units.smul_def weylRatio intVectors
  le_of_lt mul_assoc mul_pow genIndex_pos prod_mem
variable {A ι} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P :
  IntegralPlace A] [Fintype ι] {m} {T : 𝔰.Form A}
  [IsHermUnit T.splitGram] {F : Level ι T (m + 1)} {x y u k : T.G} {g : Aˣ} {u' : T.G} {g' : Aˣ}
section
omit [IsHermUnit T.splitGram]

lemma IntegralPlace.excerpt_pbu (hu : u ∈ besselU) : phase g (u * y) = ψ (g⁻¹ * simpleRootSum
  u) * phase g y := phase_besselS_mul (mem_unitriGroup_of_mem_besselU hu) hu (by simp)

end
end
