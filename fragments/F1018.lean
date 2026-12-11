-- Excerpt of grh-compact New/Exchange/CostOfSquares.lean:38 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.CostOfSquares

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

namespace Data
open Finset Fintype Modulus MulChar
variable {P} {D : Data P} {n n' N : ℕ} {c c' : D.MFoldTwist → ℂ}

lemma CostsSquares.excerpt_one : D.CostsSquares 0 1 := .of_norm_sq_eq_mul_card_zpow 0 1 0 (by simp)

end Data
