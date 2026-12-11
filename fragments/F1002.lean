-- Excerpt of grh-compact New/Curve/LiveSum.lean:80 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.LiveSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
namespace Data
variable {P} (D : Data P) (p : ℕ) (τ h)

lemma excerpt_κ_le a : ite (h = 1) a (D.κ τ h) ≤ ite (h = 1) a 0 + ite (h = D.k) (D.w 1 τ) 0 + D.h := by
  grind [κ]

end Data
end
