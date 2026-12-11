-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:46 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodIdempotent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)
namespace Data
open Ideal

/-- The modulus M^c Q, or M^c if b is false; M is the product of the chosen places, Q the
product of the places of the tame character ϑ. -/
abbrev excerpt_𝔪 c (b := true) := (D.levelPlaces ϑ).levelModulus c b

end Data
end
