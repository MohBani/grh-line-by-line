-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:206 at commit 72fead1, modified as described in REFERENCE.md.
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

/-- The trivial character, as a tame character with empty set Q and trivial tame part. -/
abbrev TameChar.excerpt_one {D} : @TameChar P D := Twist.toTameChar 1

end Data
end
