-- Excerpt of grh-compact New/Exchange/GridParameters.lean:32 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridParameters

noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)

lemma excerpt_entrySign_eq j a : entrySign o j a = ite ((o + a + min (a - o) j) % 2 = 1) (-1) 1 := by
  fun_induction entrySign <;> grind [neg_neg, neg_one_pow_eq_ite]

end Data
end
