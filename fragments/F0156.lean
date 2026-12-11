-- Excerpt of grh-compact New/Seesaw/NamesAtSplitLevel.lean:423 at commit 72fead1, modified as described in REFERENCE.md.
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
variable (f : Matrix n' n _ → ℂ) (a b : AutChar E)

instance excerpt_isSchwartzBruhat_liftFn : IsSchwartzBruhat P (h.liftFn f ∘ (vecToMat · |>.map
  (evalPlaces _))) := by simpa [liftFn_eq_residueDatum] using
  isSchwartzBruhat_residueDatum (w := fun w : P ↦ w.1) _ (by grind [star_notMem])

end IsSplitLevel
end
