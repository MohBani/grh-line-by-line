-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:105 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.IndexTypes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Ideal Nat AutChar Finset Fint MulChar NeZero NumberField Parameters Polynomial
variable {P} (D : Data P) {w : FinPlace D.E} (a n j : ℕ) {S T α : Type}
namespace Data

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight 0 and tame part ω
(`Data.ω`). -/
def excerpt_χ := (D.exists_char_hasWeight 0 1).choose

end Data
end
