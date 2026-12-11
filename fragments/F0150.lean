-- Excerpt of grh-compact New/Seesaw/NamesAtSplitLevel.lean:385 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.NamesAtSplitLevel

noncomputable section
open Matrix GeneralLinearGroup Fintype WeilData Finset Gf stdLattice Space ContinuousLinearMap
  SemilocalField NeZero
variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] {m : Type} [Fintype m]
namespace IsSplitLevel
variable [h : IsSplitLevel P N] (g : GL n (LocProd P))
attribute [local simp] mem_O_locProd idem_mul_mem_Ô detCharAt idem_apply ne dotProduct mul_sum
include h
section
omit [WeilData E] [Fact N.Prime]

lemma excerpt_natCast_mem : ∀ w ∈ P, ↑N ∈ w.1 := by simp_all [h.4]

end
end IsSplitLevel
end
