-- Excerpt of grh-compact New/Data/ChosenPlaceLevels.lean:59 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.ChosenPlaceLevels

noncomputable section
variable {P} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n] {K :
  Subgroup (Gf D.E n)}
namespace Data

lemma excerpt_range_chosen : .range D.chosen =
  {w | D.IsChosen w} := by ext; rw [Set.mem_ofPred, isChosen_iff]; aesop

end Data
end
