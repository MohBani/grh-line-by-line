-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:154 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodIdempotent

noncomputable section
variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)
namespace Data
open Ideal
variable {P : _} (D : Data P) (j : _) (v) {s : _} [hs : ∀ v, (toHCParam s (D.paramW v)).HasGap D.h]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If the doubled parameter `Data.paramW` v has gap h for the signs s at every infinite place
v, then the product function `typeKernel` on G_∞ for this parameter and s is a cusp kernel
(`IsCuspKernel`) of order h₂. -/
theorem excerpt_isCuspKernel_paramW : IsCuspKernel D.h₂ (typeKernel D.paramW s) := isCuspKernel_typeKernel
  (hs · |>.mono (by simpa [↓card_rowIndex, h, two_mul] using D.le_of_hasLogBound))

end Data
end
