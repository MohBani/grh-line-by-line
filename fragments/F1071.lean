-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:178 at commit 72fead1, modified as described in REFERENCE.md.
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

/-- A chosen integer π of E with ππ̄ = N, the level. -/
def excerpt_π := D.exists_pi_mul_star.choose

end Data
end
