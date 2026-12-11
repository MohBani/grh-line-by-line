-- Excerpt of grh-compact New/Filling/AmplitudeSums.lean:41 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.AmplitudeSums

open NumberField MeasureTheory Measure Complex ENNReal Classical Finset Fintype
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} {S :
  Filling E 𝔰}
attribute [local simp] mul_assoc SMul.smul
variable {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : IsUnimodularHaar ν]
variable [σ : Side]

lemma excerpt_besselFn_mul_of_mem_classUnip {c} (u : S.classUnip c) y : S.besselFn (S.ratToInf u * y) =
  S.besselFn y := have := u.2
  by simp_all [classUnip, besselFn_ratToInf_mul,
    unipotentChar_eq_of_mem_principalLevel (one_mem _) _ c.out]

end Filling
