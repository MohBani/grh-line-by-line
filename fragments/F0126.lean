-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:145 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodIdempotent

noncomputable section
variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)
namespace Data
open Ideal
variable {P : _} (D : Data P) (j : _) (v) {s : _} [hs : ∀ v, (toHCParam s (D.paramW v)).HasGap D.h]

theorem excerpt_hgs : (@toHCParam D.RowIndex (D.signsY 0) (D.paramW v)).HasGap D.h := by
  have h1 : (@toHCParam D.RowIndex (D.signsY 0) (D.paramW v)).HasGap D.h := D.hasGap_gridParam v false 0 0
  exact h1

end Data
end
