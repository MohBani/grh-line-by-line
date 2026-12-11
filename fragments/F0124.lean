-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:79 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.IndexTypes

noncomputable section
open Ideal Nat AutChar Finset Fint MulChar NeZero NumberField Parameters Polynomial
variable {P} (D : Data P) {w : FinPlace D.E} (a n j : ℕ) {S T α : Type}
namespace Data

lemma excerpt_orderOf_ω (h : D.IsChosen w) : orderOf (D.ω w) = P.Mω D.s := by
  simp [ω, orderOf_pow, (exists_residue_char_of_order ..).choose_spec.trans (sq _), *, ne]

end Data
end
