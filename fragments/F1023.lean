-- Excerpt of grh-compact New/Filling/DegreeBounds.lean:52 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.DegreeBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

attribute [-simp] Fintype.card_pi
open Space Fintype Matrix Grading ProbabilityTheory
open Nat Finset Real
namespace Data
variable {P} (D : Data P)

lemma excerpt_rowParameter_sub_mem v {i l} (h : i < l) :
  (D.rowParameter v i - D.rowParameter v l : ℝ) ∈ Set.Icc 1 ↑(D.w (l + 2 - D.k) v) :=
  by simp; norm_cast; grind [D.varsigma_strictAnti v h, rowParameter]

end Data
