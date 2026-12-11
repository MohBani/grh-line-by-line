-- Excerpt of grh-compact New/Selmer/AptTuples.lean:56 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.AptTuples

open Data Finset Fint Gf LinearMap Matrix NeZero
variable {P} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]
variable {D ℓ} {n} [Fintype n] {O : CoeffRing ℓ} {R} {u : AbsGal D →* Matrix n n O} (h :
  IsLatticeIn R u)

lemma IsLatticeIn.excerpt_ltr (h : IsLatticeIn R u) g : (u g).trace.1 = (R g).1.trace :=
  h.exists_algHom.elim (by grind)
