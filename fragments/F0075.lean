-- Excerpt of grh-compact New/Columns/JetExponentBound.lean:40 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.JetExponentBound

open Nat Finset Parameters Real
variable {P} {D : Data P} {p : ℕ} (D' : Data P) {e : ℕ}
variable {p : ℕ} [hq : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

theorem Data.excerpt_pmi σ : ↑p ∈ (D'.inducedPlace σ).1 := by
  have h1 : ↑p ∈ (D'.inducedPlace σ).1 := natCast_mem_placeOfEmb _
  exact h1

