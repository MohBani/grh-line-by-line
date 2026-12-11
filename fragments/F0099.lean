-- Excerpt of grh-compact New/Selmer/AptTuples.lean:53 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.AptTuples

open Data Finset Fint Gf LinearMap Matrix NeZero
variable {P} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]
variable {D ℓ} {n} [Fintype n] {O : CoeffRing ℓ} {R} {u : AbsGal D →* Matrix n n O} (h :
  IsLatticeIn R u)

lemma IsLatticeIn.excerpt_leo (h : IsLatticeIn R u) {g} (e : R g = 1) : u g = 1 :=
  h.exists_algHom.elim (by aesop)
