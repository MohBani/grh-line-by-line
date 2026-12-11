-- Excerpt of grh-compact New/Exchange/GridParameters.lean:116 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridParameters

noncomputable section
namespace Data
open Fintype Function Finset BlockIndex
variable {j : ℕ} {P} (D : Data P) (z : Bool) (o i : ℕ) (τ : D.Φ)
variable {z o i}
attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ
attribute [local grind norm] ite_mul card_gridIndex
attribute [local typevec] gridParam gridSigns ite_odd_eq_sub_emod entrySign_eq pairSign
  Equiv.apply_symm_apply Sum.elim Pi.one_apply Injective ite_mul neg_mul one_mul Bool.cond_true
  Bool.cond_false IsMatchedPair FockDualPair.centredParam gridWeight Pi.neg_apply

lemma excerpt_gridSigns_eq_one (h : D.m ≤ j) : D.gridSigns z 0 i j = 1 :=
  funext (by simp [reindex_equiv D.gridBlockEquiv.symm, typevec]; grind)

end Data
end
