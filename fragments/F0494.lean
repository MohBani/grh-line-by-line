-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:148 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem excerpt_hasGap_paramW : (toHCParam (D.signsW j) (D.paramW v)).HasGap D.h := {D.hasGap_signsY_paramW
  v with gap := mod_cast by have := D.varsigma_add_w_gap j v; grind [paramW, signsW]}

end Data
end
