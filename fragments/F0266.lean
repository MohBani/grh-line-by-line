-- Excerpt of grh-compact New/Columns/LocalStatement.lean:246 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.LocalStatement

open Polynomial Finset Gf Kernel Module Parameters Real Submodule
variable {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {Λ} {ϑ : D.Twist} {Ψ}
  (H : Data.IsGoodDatum ϑ Ψ) (hQ : p.Coprime ϑ.levelNorm) {v} (hv : v ∈ Data.integralColumns) (hΛ :
  D.IsMarked Λ)
include H hQ
omit H hQ
include H hQ hv

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let Ψ be good for ϑ, and p a prime prime to the primes of ϑ, p ≠ N, p ≠ d. If the column v
is integral at ιₚ, so is B_μ v. -/
theorem Data.IsGoodDatum.excerpt_gaugeLe_one (hN : p ≠ D.N) (hd : p ≠ P.d) : GaugeLe 1 1 (Bμ ϑ Ψ v) :=
  GaugeLe.restrictToY D hN
  (by simpa using H.gaugeLe_chain hQ 1 (by simp) 1 (r := 0) (fun _ a _ _ ↦ by
  simpa [((p.coprime_primes hp.1 P.4).2 hd).norm_natCast_eq_one] using! P.mem_raises_of_standardData
    (c := star D.piG) (by simp) (H.translateDatum_mem_standardData hQ hN a _ (.inl rfl))) hv.2)

