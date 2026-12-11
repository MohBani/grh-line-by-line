-- Excerpt of grh-compact New/Exchange/GridMove.lean:149 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.GridMove

noncomputable section
open BigOperators Finset Fintype Function Matrix
variable {P} {D' : Data P} (ϑ : D'.MFoldTwist) {ϑ' : D'.MFoldTwist} (g :
  ∀ p, GL (D'.NodeIndex p) (Data.gridModulus ϑ').ResRing) (n : ℕ)
namespace Data
variable {D : Data P} {ϑ : D.MFoldTwist} (S : EdgeTuple ϑ) (z : Bool) {j} (ϑ₁ : D.MFoldTwist) (w :
  Finset (Node × Node))
variable (S' : EdgeTuple ϑ) (z : Bool) (b a b' : ℕ) {j : ℕ}

lemma excerpt_card_matrix_le_tupleBound {p q} (h : p.2 ≤ (D.m, D.m)) (h' : q.2 ≤ (D.m, D.m)) :
    card (Matrix (D.NodeIndex p) (D.NodeIndex q) (gridModulus ϑ).ResRing) ≤ tupleBound ϑ := by
  erw [card_fun, card_fun, ← pow_mul, tupleBound, sq]
  gcongr <;> apply_rules [Fintype.card_pos, card_gridIndex_le]

end Data
end
