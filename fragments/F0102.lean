-- Excerpt of grh-compact New/Columns/JetExponentBound.lean:42 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.JetExponentBound

open Nat Finset Parameters Real
variable {P} {D : Data P} {p : ℕ} (D' : Data P) {e : ℕ}
variable {p : ℕ} [hq : Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

lemma Data.excerpt_ipx σ τ : D'.inducedPlace (σ * τ) =
  τ • inducedPlace σ := by ext; simp [inducedPlace, phi_mul]
