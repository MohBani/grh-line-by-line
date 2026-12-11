-- Excerpt of grh-compact New/Exchange/CrudeModularData.lean:111 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.CrudeModularData

noncomputable section
open Finset Fintype Function Ideal
attribute [local grind] Data.card_X Data.n
variable {P} {D : Data P} (ϑ : D.TameChar) {p : ℕ} [Fact p.Prime] [PadicPlace p] (σ : D.Φ)
  (Λ : Finset (FinPlace D.E)) {s} {𝔪 : Modulus (Parameters.E P s)}
attribute [local simp↓] absNorm_span_natCast NumberField.RingOfIntegers.rank
  finrank_eq_two_mul_card_infinitePlace pow_mul

lemma Modulus.excerpt_card_resRing_le {k : ℕ} (h : ↑k ∈ 𝔪.ideal) (p : 0 < k) : .card 𝔪.ResRing ≤
  k ^ (2 * numInfPlaces (P.E s)) :=
  Nat.le_of_dvd (by bound) ((map_dvd absNorm (dvd_span_singleton.2 h)).trans (by simp))

end
