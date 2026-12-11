-- Excerpt of grh-compact New/Data/ChosenPlaceLevels.lean:62 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.ChosenPlaceLevels

noncomputable section
variable {P} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n] {K :
  Subgroup (Gf D.E n)}
namespace Data

lemma excerpt_principalLevel_le_chosenLevel {a} (h : D.piGBar ∣ a) : principalLevel n a ≤ D.chosenLevel :=
  principalLevel_le_levelOf (Ideal.mem_of_dvd _ h ·.2.2.1)

end Data
end
