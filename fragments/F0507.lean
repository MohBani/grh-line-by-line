-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:34 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodIdempotent

noncomputable section
variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)
namespace Data
open Ideal

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_levelNorm_mem_and_notMem_of_mem_Q {w} : w ∈ ϑ.Q ∨ star w ∈ ϑ.Q → ↑ϑ.levelNorm ∈ w.1 ∧ D.piGBar
  ∉ w.1 ∧ ↑D.N ∉ w.1 := by grind [mem_of_dvd, Dvd.dvd.natCast, absNorm_mem, Finset.dvd_prod_of_mem,
  q_star, piGBar_mul_star, w.2.notMem_of_isCoprime_of_mem ϑ.7.cast, mul_mem_left, mul_mem_right]

end Data
end
