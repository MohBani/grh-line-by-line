-- Excerpt of grh-compact New/Columns/JetExponentBound.lean:30 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.JetExponentBound

open Nat Finset Parameters Real
variable {P} {D : Data P} {p : ℕ} (D' : Data P) {e : ℕ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem Data.excerpt_le_loss p : D'.f * D'.logB ^ 2 * (D'.a / p) ≤ D'.loss p := by rw [loss]; bound [D'.le_m]

