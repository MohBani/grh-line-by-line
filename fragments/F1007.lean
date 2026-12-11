-- Excerpt of grh-compact New/Data/AdmissibleData.lean:95 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.AdmissibleData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Set NumberField Real
namespace Data
variable {P} (D : Data P) (y : ℝ) (j)

/-- The gap h = 2h₂, twice the half-gap h₂ = r⁸ of the data. -/
def excerpt_h := 2 * D.h₂

end Data
end
