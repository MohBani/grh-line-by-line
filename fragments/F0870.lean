-- Excerpt of grh-compact New/Filling/GlobalToLocal.lean:52 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.GlobalToLocal

open Complex Subgroup Classical ComplexOrder ENNReal Function Matrix MeasureTheory SemilocalField
  Set Valued
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) (T : Finset (FinPlace E))
variable {𝔰 : Shape} (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable] (x :
  S.GFin)

lemma excerpt_eventually_mem_integralOff (a : 𝔸f E) : ∀ᶠ T in .atTop, a ∈ integralOff T :=
  Filter.eventually_atTop.2 ⟨a.2.toFinset, by simp [integralOff, compl_subset_comm]; tauto⟩

end Filling
