-- Excerpt of grh-compact New/Filling/TopFloor.lean:111 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.TopFloor

noncomputable section
open Finset Subgroup ENNReal InnerProductSpace Level Matrix MeasureTheory IntegralPlace Place
  QuotientGroup SemilocalField Set Size MeasureTheory.Measure Measure ComplexOrder Function Filter
attribute [local simp] div_eq_top mul_eq_top mul_mem indicator Units.smul_def weylRatio intVectors
  le_of_lt mul_assoc mul_pow genIndex_pos prod_mem
variable {A ι} {𝔰 : Shape} [SemilocalField A] [StarRing A] [P :
  IntegralPlace A] [Fintype ι] {m} {T : 𝔰.Form A}
  [IsHermUnit T.splitGram] {F : Level ι T (m + 1)} {x y u k : T.G} {g : Aˣ} {u' : T.G} {g' : Aˣ}

lemma Level.IntermediateGroup.excerpt_isOpen (Z : F.IntermediateGroup) : Z.1.IsOpen :=
  isOpen_mono Z.2.1 unitaryLevel_open_compact.1

end
