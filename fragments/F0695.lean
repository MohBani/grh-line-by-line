-- Excerpt of grh-compact New/Data/ChosenPlaceLevels.lean:81 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.ChosenPlaceLevels

noncomputable section
variable {P} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n] {K :
  Subgroup (Gf D.E n)}
namespace Data

lemma IsChosen.excerpt_IsChosen_not_star : D.IsChosen w →
  ¬D.IsChosen (star w) := by grind [isChosen_iff, isChosen_star_iff]

end Data
end
