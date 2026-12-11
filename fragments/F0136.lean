-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:65 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.IndexTypes

noncomputable section
open Ideal Nat AutChar Finset Fint MulChar NeZero NumberField Parameters Polynomial
variable {P} (D : Data P) {w : FinPlace D.E} (a n j : ℕ) {S T α : Type}
namespace Data

lemma excerpt_finite_isChosen :
  {w | D.IsChosen w}.Finite := by simp [IsChosen, ← dvd_span_singleton, finite_factors]

end Data
end
