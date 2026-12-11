-- Excerpt of grh-compact New/TwistedHecke/RootLemma.lean:61 at commit 72fead1, modified as described in REFERENCE.md.
import New.TwistedHecke.RootLemma

variable {σ R A N k W} [CommRing R] [CommRing A] [Algebra R A] (F : ℝ → AddSubgroup R) (c : σ → ℝ)
  (w : R) (t : ℝ) (χ : MvPolynomial σ R →ₐ[R] A) [NeZero N] [CommRing W] [IsLocalRing W]
  (T : TwistingData N W R)
open MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient IsRealFiltration AddSubgroup
variable {c t F w} {a a' : Fin k}

lemma excerpt_mgf {α x} : x ∈ F (t - weight c α) →
  monomial α x ∈ gaussFiltration F c t := fun _ _ ↦ by aesop
