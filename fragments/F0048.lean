-- Excerpt of grh-compact New/Exchange/CostOfSquares.lean:33 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.CostOfSquares

namespace Data
open Finset Fintype Modulus MulChar
variable {P} {D : Data P} {n n' N : ℕ} {c c' : D.MFoldTwist → ℂ}

lemma CostsSquares.excerpt_norm e C (k : ℤ) (h : ∀ ϑ, ‖c ϑ‖ ^ 2 =
  C * card (D.𝔪 ϑ e).ResRing ^ k) : D.CostsSquares 0 c
  | _, o => o.heightLe_of_eq_zpow_mul (@.prod _ ∅ id 1 nofun) (by simp) fun _ _ ↦
    ⟨-k, by simp_all [div_pow, card_𝔪, mul_zpow, field, twist_one_spec]⟩

end Data
