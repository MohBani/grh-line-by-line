-- Excerpt of grh-compact New/Selmer/AptTuples.lean:79 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.AptTuples

open Data Finset Fint Gf LinearMap Matrix NeZero
variable {P} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]
variable {D ℓ} {n} [Fintype n] {O : CoeffRing ℓ} {R} {u : AbsGal D →* Matrix n n O} (h :
  IsLatticeIn R u)
variable {r} {n : Type} [Fintype r] [Fintype n] {O : AuxPair D.E r n} {c : (i : O.ChosenIndex) →
  Polynomial (ResField (O.chosenPlace i))} {ϑ y w} (hw : _ ≠ w) (hS : w ∉ O.places.conjClosure)
namespace IsApt

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem _root_.excerpt_frequently_isSplit_notMem_places (O : AuxPair D.E r n) : ∃ᶠ w in .cofinite, w.IsSplit ∧
  w ∉ O.places.conjClosure := frequently_prime_q.mp
  ((eventually_notMem_star_notMem 1 O.places.toFinset).mono (by grind [isSplit_of_q_prime]))

end IsApt
