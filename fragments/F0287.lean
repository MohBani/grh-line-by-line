-- Excerpt of grh-compact New/GaloisRep/LabelUniqueness.lean:13 at commit 72fead1, modified as described in REFERENCE.md.
import New.GaloisRep.LabelUniqueness

open Matrix Polynomial Finset minpoly
variable {P n} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E _ s) [Fintype n]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma Data.excerpt_isEigenform_of_hasHeckePolyAt {M} {f : Gf _ n → M → ℂ} (h0 : f ≠ 0) {Q} (h : ∀ w
    (h : D.IsSplitOffLevel w), HasHeckePolyAt f w h.1 (Q w)) : IsEigenform f Q :=
  ⟨h0, (eventually_notMem_star_notMem 1 (image D.chosen ⊤)).mono
  fun w _ q ↦ ⟨_, h w ⟨isSplit_of_q_prime q, by simp_all⟩⟩⟩
