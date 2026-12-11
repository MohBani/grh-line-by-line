-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:62 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.IndexTypes

noncomputable section
open Ideal Nat AutChar Finset Fint MulChar NeZero NumberField Parameters Polynomial
variable {P} (D : Data P) {w : FinPlace D.E} (a n j : ℕ) {S T α : Type}
namespace Data

lemma excerpt_q_eq_g {i} {w : FinPlace D.E} : ↑(D.g i) ∈ w.1 → w.q = D.g i :=
  q_eq_of_modEq_one (g_modEq_one ..)

end Data
end
