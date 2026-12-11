-- Excerpt of grh-compact New/Data/WeilDataOfE.lean:105 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.WeilDataOfE

open Algebra Ideal CharP FiniteField QuadField NeZero NumberField Polynomial ZMod
  IsDedekindDomain.HeightOneSpectrum NumberField.RingOfIntegers
namespace Parameters
attribute [local simp] coe_frobeniusAlgHom ne placeOfInt_pow map_ofNat neg_one_pow_eq_ite
variable {P : Parameters} {s} {p : ℕ} [hp : Fact p.Prime] {R} [CommRing R] [CharP R p] {v :
  P.Φ s} {w w' : FinPlace (P.E s)} (h : ¬p ∣ P.N₁ s) (φ : 𝓞 (P.E s) →+* R) (n) {c e} (he : c =
  RingEquiv.refl (𝓞 (P.E s))
  ∧ e = 1 ∨ c = starRingAut ∧ e = -1) (g : p ≡ 1 [MOD P.N₁ s * P.d]) (hw : ↑p ∈ w.1) (hc : ¬p ∣ P.N₁
  s * P.d) (hL : chiK P.d p = -1) {a : 𝓞 (P.E s)} (ha : ∃ c : ℕ, a * star a = p * c ∧ p.Coprime c)
attribute [local instance] Quotient.field ZMod.algebra

lemma excerpt_es (hw : ↑p ∈ w.1) (h : ↑p ∈ w'.1) : ∃ v : P.Φ s, v • w = w' ∨
  star (v • w) = w' := (IsInvariant.exists_smul_of_under_eq ℤ _ Gal(P.E s/ℚ) w'.1 w
  (by ext (_ | _) <;> simp [*, -Nat.cast_add, @FinPlace.natCast_mem_iff_dvd _ _ _ p])).rec fun g _ ↦
  ⟨_, by refine (Φ_eq_or ((Φ 1).comp g.toRingHom)).imp ?_ ?_ <;> intro e <;> ext <;> simp <;>
  convert smul_mem_pointwise_smul_iff <;> ext <;> apply (Φ 1).injective <;>
  simpa [← phi_mul] using! congr($e _)⟩

end Parameters
