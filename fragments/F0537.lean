-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:138 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- −w_j(τ) is at distance at least h₂ from the entries of the row parameter: ς(τ,p) + w_j(τ) ≥
h₂ if p + 1 < k + j, and ≤ −h₂ otherwise. -/
theorem excerpt_varsigma_add_w_gap τ p : ite (p < D.posRank j) (D.h₂ ≤
  D.rowParameter τ p + D.w j τ) (D.rowParameter τ p + D.w j τ ≤ -D.h₂) := by
    obtain _ := D.w_add_gap_le τ j,
      (D.w_add_gap_le τ · j); grind [rowParameter, (D.nat_le_of_hasLogBound : D.h ≤ D.w j τ)]

end Data
end
