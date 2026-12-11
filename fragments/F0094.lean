-- Excerpt of grh-compact New/Selmer/AptTuples.lean:64 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.AptTuples

open Data Finset Fint Gf LinearMap Matrix NeZero
variable {P} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]
variable {D ℓ} {n} [Fintype n] {O : CoeffRing ℓ} {R} {u : AbsGal D →* Matrix n n O} (h :
  IsLatticeIn R u)
variable {r} {n : Type} [Fintype r] [Fintype n] {O : AuxPair D.E r n} {c : (i : O.ChosenIndex) →
  Polynomial (ResField (O.chosenPlace i))} {ϑ y w} (hw : _ ≠ w) (hS : w ∉ O.places.conjClosure)
namespace IsApt

lemma excerpt_acl : IsApt O c ϑ → Fintype.card n ≤ 2 * D.n D.m := by
  grind [IsApt, Data.n, mul_le_mul_left D.le_m D.t]

end IsApt
