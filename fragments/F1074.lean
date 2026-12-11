-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:259 at commit 72fead1, modified as described in REFERENCE.md.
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
variable [Fintype S] [Fintype T] {P : Parameters} (D : Data P) (j : ℕ)

/-- The basis index set of X_j: n_j − 1 indices together with one extra point for the last basis
vector e. -/
abbrev excerpt_X := D.InitIndex j ⊕ Unit

end Data
end
