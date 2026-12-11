-- Excerpt of grh-compact New/Exchange/BlockPartners.lean:44 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.BlockPartners

noncomputable section
open Matrix schwartzBruhat SemilocalField Classical Finsupp MatMul MulChar Function
variable {F : Type} [SemilocalField F] {a b n : Type} [Fintype a] [Fintype b] [Fintype n] (χ :
  MulChar F ℂ) (e : b ⊕ a ≃ n) (y : Matrix n b F)
omit [Fintype a] [Fintype b] in

theorem excerpt_mul_firstCols (g k : GL n F) : g.1 * firstCols e k = firstCols e (g * k) := by
  have h1 : g.1 * firstCols e k = firstCols e (g * k) := rfl
  exact h1

end
