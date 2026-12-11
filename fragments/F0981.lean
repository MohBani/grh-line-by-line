-- Excerpt of grh-compact New/Data/WeilDataOfE.lean:24 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.WeilDataOfE

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
open Algebra Ideal CharP FiniteField QuadField NeZero NumberField Polynomial ZMod
  IsDedekindDomain.HeightOneSpectrum NumberField.RingOfIntegers
namespace Parameters
attribute [local simp] coe_frobeniusAlgHom ne placeOfInt_pow map_ofNat neg_one_pow_eq_ite
variable {P : Parameters} {s} {p : ℕ} [hp : Fact p.Prime] {R} [CommRing R] [CharP R p] {v :
  P.Φ s} {w w' : FinPlace (P.E s)} (h : ¬p ∣ P.N₁ s) (φ : 𝓞 (P.E s) →+* R) (n) {c e} (he : c =
  RingEquiv.refl (𝓞 (P.E s))
  ∧ e = 1 ∨ c = starRingAut ∧ e = -1) (g : p ≡ 1 [MOD P.N₁ s * P.d]) (hw : ↑p ∈ w.1) (hc : ¬p ∣ P.N₁
  s * P.d) (hL : chiK P.d p = -1) {a : 𝓞 (P.E s)} (ha : ∃ c : ℕ, a * star a = p * c ∧ p.Coprime c)
noncomputable def excerpt_galOfPlaceInt v := MulSemiringAction.toRingHom _ (𝓞 (P.E s)) (P.galOfPlace s v)
end Parameters
end

section
open Algebra Ideal CharP FiniteField QuadField NeZero NumberField Polynomial ZMod
  IsDedekindDomain.HeightOneSpectrum NumberField.RingOfIntegers
namespace Parameters
attribute [local simp] coe_frobeniusAlgHom ne placeOfInt_pow map_ofNat neg_one_pow_eq_ite
variable {P : Parameters} {s} {p : ℕ} [hp : Fact p.Prime] {R} [CommRing R] [CharP R p] {v :
  P.Φ s} {w w' : FinPlace (P.E s)} (h : ¬p ∣ P.N₁ s) (φ : 𝓞 (P.E s) →+* R) (n) {c e} (he : c =
  RingEquiv.refl (𝓞 (P.E s))
  ∧ e = 1 ∨ c = starRingAut ∧ e = -1) (g : p ≡ 1 [MOD P.N₁ s * P.d]) (hw : ↑p ∈ w.1) (hc : ¬p ∣ P.N₁
  s * P.d) (hL : chiK P.d p = -1) {a : 𝓞 (P.E s)} (ha : ∃ c : ℕ, a * star a = p * c ∧ p.Coprime c)
noncomputable def excerpt_frobElem (p : ℕ) := (P.placeOfInt n (chiK P.d p * p), chiK P.d p)
end Parameters
end

section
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
attribute [local simp] not_dvd_N₁_mul_d_of_inert
include hw hL
lemma excerpt_smul_eq_iff_inert : v • w = w ↔ ∃ n, v = P.placeOfInt s (-p) ^ n ∧ Even n := by
  simpa [*] using! smul_eq_iff_exists_frobElem_pow (.inl ⟨rfl, rfl⟩) hw
end Parameters
end

section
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
attribute [local simp] not_dvd_N₁_mul_d_of_inert
include hw hL
lemma excerpt_smul_eq_star_iff_inert : v • w = star w ↔ ∃ n, v = P.placeOfInt s (-p) ^ n ∧ Odd n := by
  simpa [*] using! smul_eq_iff_exists_frobElem_pow (.inr ⟨rfl, rfl⟩) hw
end Parameters
end

section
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
attribute [local simp] not_dvd_N₁_mul_d_of_inert
include hw hL
omit hw hL
include g
attribute [local simp] not_dvd_N₁_mul_d_of_modEq_one
include hw
lemma excerpt_smul_ne_star : v • w ≠ star
  w := by simpa [↓frobElem_eq_one, *] using! smul_eq_iff_exists_frobElem_pow (.inr ⟨rfl, rfl⟩) hw
end Parameters
end

section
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
attribute [local simp] not_dvd_N₁_mul_d_of_inert
include hw hL
omit hw hL
include g
attribute [local simp] not_dvd_N₁_mul_d_of_modEq_one
include hw
lemma excerpt_smul_eq_self_iff_eq_one : v • w = w ↔ v = 1 := by
  simpa [↓frobElem_eq_one, *] using! smul_eq_iff_exists_frobElem_pow (.inl ⟨rfl, rfl⟩) hw
end Parameters
end

section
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
attribute [local simp] not_dvd_N₁_mul_d_of_inert
include hw hL
omit hw hL
include g
attribute [local simp] not_dvd_N₁_mul_d_of_modEq_one
include hw
include ha
lemma excerpt_star_mem_iff : star a ∈ w.1 ↔ a ∉ w.1 :=
  ha.rec fun _ c ↦ by grind [mul_mem_right, natCast_notMem_sq
  hw (by aesop), sq, mul_mem_mul, w.2.mem_pow_mul, w.2.notMem_of_isCoprime_of_mem c.2.cast hw]
end Parameters
end

section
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
attribute [local simp] not_dvd_N₁_mul_d_of_inert
include hw hL
omit hw hL
include g
attribute [local simp] not_dvd_N₁_mul_d_of_modEq_one
include hw
include ha
lemma excerpt_intValuation_eq_of_mul_star (k : a ∈ w.1) : w.intValuation a = .exp (-1) := by
  grind [intValuation_p, not_dvd_N₁_mul_d_of_modEq_one, intValuation_eq_one_iff, star_mem_iff,
    w.natCast_mem_iff_dvd, hp.1.coprime_iff_not_dvd, map_mul w.intValuation a (star a)]
end Parameters
end

section
open Algebra Ideal CharP FiniteField QuadField NeZero NumberField Polynomial ZMod
  IsDedekindDomain.HeightOneSpectrum NumberField.RingOfIntegers
variable {P : Parameters} {s}
noncomputable def Parameters.excerpt_α P s := let e := idem {w | c₀InE P s ∈ w.1}
  (Units.mk0 _ (P.relDifferentGen_ne_zero s))⁻¹.map
    ⟨⟨(e * algebraMap _ _ · + (1 - e)), by simp⟩, by grind [idem_mul_self]⟩
end

