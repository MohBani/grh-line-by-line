-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:166 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodIdempotent

noncomputable section
variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)
open Finset Fint

theorem Data.excerpt_cpe {P} (D : Data P) : IsCentralProj D.e₀ := by
  have h1 : IsCentralProj D.e₀ := isCentralProj_sum_tupleIdem
  exact h1

end
