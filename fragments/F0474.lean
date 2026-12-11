-- Excerpt of grh-compact New/Selmer/ValueFamilies.lean:82 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.ValueFamilies

open AutChar AlgHeckeChar Complex Data Finset HeckeChar Matrix
variable {P} {D : Data P} {ℓ} [ThePrime ℓ]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_coprime_q_of_isAuxiliary {I} (c : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.gProd * D.N).Coprime (∏ w ∈ I, w.q) := Nat.coprime_mul_iff_left.1
    (.symm (.prod_left fun w h ↦ (c w h).2.1.coprime_iff_not_dvd.2 ((c w h).1 <| by
    simpa [badPlaces] using w.1.mem_of_dvd ·.natCast w.1.absNorm_mem)))

