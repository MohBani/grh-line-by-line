-- Excerpt of grh-compact New/Data/AdmissibleData.lean:82 at commit 72fead1, modified as described in REFERENCE.md.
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

/-- The rank k = r − m + 1 formed from the numbers r and m of the data, as a natural number: (r
+ 1) − m with truncated subtraction. -/
def excerpt_k := D.r + 1 - D.m

end Data
end
