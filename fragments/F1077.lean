-- Excerpt of grh-compact New/Seesaw/LiftCharacters.lean:37 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.LiftCharacters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Finset Fintype Gf IsSplitLevel Matrix NeZero Valued WithZero Equiv
attribute [-simp] WithZero.inv_exp
variable {P} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Let p ≠ N be prime and ι : ℂ → ℂ_p. If the gauge at ι of φ(g) on the lattice of g is at most
c for all g, the same holds for the restriction of φ to Y_m. -/
lemma Data.GaugeLe.excerpt_restrictToY (hp : p ≠ D.N) {c φ} :
    GaugeLe 1 c φ → GaugeLe 1 c (D.restrictToY φ) :=
  restrictToY_of_diag D (by simp [D.notMem_piPlaces_of_ne hp, p_mem_inducedPlace, Units.ext_iff])
