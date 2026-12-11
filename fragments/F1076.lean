-- Excerpt of grh-compact New/Seesaw/IndexTypes.lean:302 at commit 72fead1, modified as described in REFERENCE.md.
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

/-- The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w above g₀ and g₁. -/
abbrev excerpt_G := ∀ x, GL D.RowIndex (ResField (D.chosen x))

end Data
end
