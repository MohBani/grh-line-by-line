-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:57 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.IndexTypes

noncomputable section
open Ideal Nat AutChar Finset Fint MulChar NeZero NumberField Parameters Polynomial
variable {P} (D : Data P) {w : FinPlace D.E} (a n j : ℕ) {S T α : Type}
namespace Data

lemma excerpt_isChosen_iff : D.IsChosen w ↔ ∃ i, D.IsChosen w ∧ ↑(D.g i) ∈ w.1 := by
  simpa using (w.2.2 <| mod_cast D.piGBar_mul_star ▸ mul_mem_right _ _ ·)

end Data
end
