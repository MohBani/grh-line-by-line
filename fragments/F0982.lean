-- Excerpt of grh-compact New/Data/Different.lean:23 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.Different

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
structure excerpt_Parameters where
  (N₀ d : ℕ)
  dvd_N₀ : 18480 ∣ N₀
  d_prime : d.Prime
  /-- `d ≡ N₀/2 - 1 mod N₀`. -/
  d_congr : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
def _root_.excerpt_towerDeg := 3 ^ (.log 3 s + 5) * 2 ^ s deriving NeZero
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
abbrev excerpt_N₁ := P.N₀ * towerDeg s
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
lemma excerpt_chiK_eq_one_of_dvd {s} (hp : p.Prime) (h : p ∣ P.N₁ s) : chiK P.d p = 1 := by
  rw [chiK_eq_legendreSym, legendreSym.to_jacobiSym, mod_right', (Nat.mod_eq_sub_iff one_pos _).2,
    ← one_left (4 * p - 1), ← mod_left' (Int.add_emod_right 1 _)] <;>
    grind [hp.pos, Nat.mul_dvd_of_dvd_div, dvd_norm_c₀, =_ div_four_left, PrimeSevenModEight]
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
abbrev excerpt_K := QuadField P.d
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
def excerpt_Mω := (P.N₀ * P.d) ^ (s + 6) deriving NeZero
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
lemma excerpt_coprime_N₁_d : (P.N₁ s).Coprime P.d :=
  (P.4.coprime_iff_not_dvd.2 ((P.chiK_eq_one_of_dvd P.4).mt (by simp [chiK]))).symm
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
def excerpt_E := CyclotomicField (P.N₁ s) P.K deriving Field, Algebra P.K, NumberField
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
def excerpt_bigOmega := (chowlaSelbergConst P.d).exp * (2 * .pi / rootDiscr (P.E s))
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
lemma excerpt_irreducible_cyclotomic : Irreducible (cyclotomic (P.N₁ s) P.K) := let M := cycloField P.d
  have hζ := zeta_spec (P.N₁ s) M (CyclotomicField (P.N₁ s) M)
  (monic ..).irreducible_of_irreducible_map
    (QuadField.nonempty_algHom_of_isPrimitiveRoot _ (zeta_spec _ ℚ M)).1 _ (by simpa using ((
    associated_of_dvd_of_natDegree_le (minpoly.dvd _ _ (aeval_zeta ..)) (monic ..).ne_zero (by
    simpa [← Module.finrank_mul_finrank ℚ M, (hζ.powerBasis _).finrank, ↓Rat.finrank P.d, pos,
    natDegree_cyclotomic] using
      totient_mul_totient_le_finrank _ _ (coprime_N₁_d ..) hζ ((zeta_spec _ ℚ M).map_of_injective
    (algebraMap ..).injective))).irreducible (minpoly.irreducible (.of_finite ..))))
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
def excerpt_toCycloField {P s} : E P s →ₐ[ℚ] cycloField (P.N₁ s * P.d) :=
  have hζ := zeta_spec (P.N₁ s * _) ℚ (cycloField (P.N₁ s * P.d))
  let := (QuadField.nonempty_algHom_of_isPrimitiveRoot P.d (hζ.pow one_le rfl)).toAlgebra
  (SplittingField.lift _ (by simp [cyclotomic_eq_prod_X_sub_primitiveRoots (hζ.pow one_le
    (mul_comm ..))])).toRatAlgHom
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
lemma excerpt_algHom_eq_of_mk_eq {φ ψ : P.E s →ₐ[P.K] ℂ} (h : InfinitePlace.mk φ.1 = .mk ψ.1) : φ = ψ :=
  (mk_eq_iff.1 h).elim (by grind [AlgHom]) (by simpa using congr($(·).comp (algebraMap P.K _)))
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
def excerpt_galOfPlace : P.Φ s ≃* Gal(P.E s/P.K) := Equiv.mulEquiv _
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
def excerpt_placeMulEquiv := (P.galOfPlace s).trans (autEquivPow _ (P.irreducible_cyclotomic s))
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
def excerpt_placeOfInt ν := if h : IsUnit (Int.cast ν) then (P.placeMulEquiv s).symm h.unit else 1
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
namespace Parameters
variable (P : Parameters) (s) {p : ℕ}
attribute [local grind! .] instHeegD
def excerpt_placeClass {s m} (d : m ∣ P.N₁ s) := (ZMod.unitsMap d).comp (P.placeMulEquiv s).toMonoidHom
end Parameters
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
lemma Parameters.excerpt_expand_pow_cyclotomic {p N} (h : p.Prime) (e : p ∣ N) k R [CommRing R] :
    expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R := by
  induction k <;> simp [*, pow_succ', expand_mul, e.mul_right]; ring
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}
lemma Parameters.excerpt_expand_towerDeg_cyclotomic : expand ℂ (towerDeg s) (cyclotomic P.N₀ ℂ) =
  cyclotomic (P.N₁ s) ℂ := by erw [expand_mul, expand_pow_cyclotomic,
  expand_pow_cyclotomic] <;> norm_num <;> grind [Parameters, towerDeg]
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}
lemma Parameters.excerpt_isPrimitiveRoot_zeta : IsPrimitiveRoot (P.ζ s) (P.N₁ s) :=
  IsCyclotomicExtension.zeta_spec ..
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}
lemma Parameters.excerpt_placeOfInt_pow i : P.placeOfInt s ν ^ i =
  P.placeOfInt s (ν ^ i) := by cases i <;> simp [placeOfInt, ← map_pow]; rfl
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}
lemma Parameters.excerpt_placeClass_placeOfInt (h : IsCoprime ν P.N₀) {m d} :
  (@placeClass P s m d (P.placeOfInt s ν)).1 = ν := by
  simp (disch := grind [Parameters, h.symm.of_isCoprime_of_dvd_left]) [placeClass, placeOfInt,
    unitsMap_val, towerDeg, coe_int_isUnit_iff_isCoprime, mul_left_iff, IsCoprime.pow_left, h.symm]
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}
lemma Parameters.excerpt_galOfPlace_placeOfInt_zeta (h : IsCoprime ν P.N₀) :
  P.galOfPlace s (P.placeOfInt s ν) (P.ζ s) = P.ζ s ^ ν := by simp [galOfPlace_zeta,
  placeClass_placeOfInt h, ← zpow_natCast, coe_intCast, Int.emod_def, zpow_sub₀,
  isPrimitiveRoot_zeta.ne_zero out, (isPrimitiveRoot_zeta.zpow_eq_one_iff_dvd _).2]
end
end
end

section
noncomputable section
section
open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative
open Finset Fintype IsCoprime ZMod
variable {P : Parameters} {s} {ν : ℤ}
def Parameters.excerpt_placePerm {P} s (σ : Gal(ℂ/K P)) := Equiv.mulLeft (.mk (.comp σ (Φ 1)) : P.Φ s)
end
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
lemma Parameters.excerpt_exists_zeta_pow_eq (h : IsOfFinOrder y) : ∃ k < P.N₁ s, ζ P s ^ k = y :=
  isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one (by_contra (by grind [lt_d, by
  simpa [finrank_eq_two_mul_card_infinitePlace, Fintype.card_congr (placeMulEquiv ..).1, NeZero.pos,
    d_prime, Nat.totient_prime] using totient_mul_totient_le_finrank _ _ (coprime_N₁_d ..)
    isPrimitiveRoot_zeta <| .iff_orderOf.2 <| orderOf_eq_prime (pow_mul y .. ▸
    orderOf_dvd_iff_pow_eq_one.1 ((IsCyclotomicExtension.Rat.torsionOrder_eq.trans
      (ite_eq_left (by grind
    [Parameters]))).subst (@NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot _ _ _ ⟨by simpa⟩ _
    (.map_of_injective (.orderOf y) toCycloField.injective)))) ·]))
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
lemma Parameters.excerpt_prod_phi_eq_norm : ∏ v, Φ v y = Algebra.norm P.K y := by
  simp [← phi_algebraMap _ s 1, Φ, Algebra.norm_eq_prod_automorphisms, ← (galOfPlace ..).prod_comp]
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
abbrev excerpt_zetaInt P s := (@isPrimitiveRoot_zeta P s).toInteger
end Parameters
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
lemma excerpt_coe_zetaInt : P.zetaInt s = P.ζ s := rfl
end Parameters
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
lemma excerpt_isPrimitiveRoot_zetaInt : IsPrimitiveRoot (P.zetaInt s) (P.N₁ s) :=
  isPrimitiveRoot_zeta.toInteger_isPrimitiveRoot
end Parameters
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
abbrev excerpt_c₀InE P s : 𝓞 (E P s) := c₀ P.d
end Parameters
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
def excerpt_sqrtNegDInE P s := algebraMap _ (𝓞 (E P s)) (sqrtNegDInt P.d)
end Parameters
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE
lemma excerpt_relDifferent_spec (hz :
  IsPrimitiveRoot z (P.N₁ s)) : let y := (cyclotomic (P.N₁ s) _).derivative.eval z
  y ∣ P.N₁ s ∧ span {y} = differentIdeal (𝓞 P.K) _ ∧ (𝓞 P.K)[z] = ⊤ := by
  have hz' := hz.map_of_injective coe_injective
  have : IsCyclotomicExtension _ ℚ ℚ⟮_⟯ := hz'.intermediateField_adjoin_isCyclotomicExtension _
  have h := IsPrimitiveRoot.coe_submonoidClass_iff (ζ := AdjoinSimple.gen ℚ _).1 hz'
  rcases hz.isRoot_cyclotomic one_le, (cyclotomic_eq_minpoly h one_le).trans (minpoly_coe
    h.toInteger) ▸ conductor_mul_differentIdeal _ ℚ _ _ (adjoin_primitive_root_eq_top h),
    congr($((cyclotomic.dvd_X_pow_sub_one (P.N₁ s) _).choose_spec).derivative.eval z * z)
  refine ⟨?d, have := (coprime_N₁_d ..).symm.cast.mono sqrtNegDInE_dvd ?d; .imp_left .symm
    (differentIdeal_eq_span_of_dvd P.K (adjoin_primitive_root_eq_top hz') (cyclotomic (P.N₁ s)
      _) ?_ ?_ (.trans ?_ (IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ _ _ (𝓞 ℚ⟮z.val⟯)
      ?_)))⟩ <;> simp_all [isCoprime_span_singleton_iff, ← derivative_map, ← eval_map_apply, hz.1,
    ← eval_map_algebraMap, conductor_eq_top_of_adjoin_eq_top, Rat.adjoin_singleton_eq_top,
    derivative_pow, mul_assoc, pow_sub_one_mul, mem_span_singleton] <;> trivial
end Parameters
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE
abbrev excerpt_relDifferentGen P s := (cyclotomic (N₁ P s) _).derivative.eval (P.zetaInt s)
end Parameters
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE
lemma excerpt_relDifferentGen_ne_zero P s :
  (relDifferentGen P s).val ≠ 0 := mod_cast ne_zero_of_dvd_ne_zero out relDifferentGen_dvd_N₁
end Parameters
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE
lemma excerpt_exists_unit_mul_relDifferentGen_real : ∃ c, star c * c = 1 ∧ star (c * P.relDifferentGen s) =
  c * P.relDifferentGen s := by
  rw [relDifferentGen, cyclotomic_eq_prod_X_sub_primitiveRoots isPrimitiveRoot_zetaInt,
    ← mul_prod_erase (a := zetaInt ..)]
  refine induction_on' (erase ..) ⟨1, ?_⟩ ?_ <;> simp [isPrimitiveRoot_zetaInt.isPrimitiveRoot_iff]
  rintro _ _ - l - h rfl - _ k _ _
  cases (h.of_dvd_right (by grind [Parameters])).odd_of_right
  use StablyUnram.exists_i_c₀.choose * k * star (zetaInt ..) ^ ‹ℕ›.succ
  repeat simp_all <;> grind [star_zetaInt_pow_mul, pow_mul']
end Parameters
end
end

section
noncomputable section
variable {P s} {y : Parameters.E P s}
namespace Parameters
open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap
variable {P s : _} {z : 𝓞 (E P s)}
attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE
lemma excerpt_different_eq_span_varpi : differentIdeal ℤ _ = span {P.ϖ s} := by
  grind [ϖ, span_singleton_mul_left_unit, isUnit_iff_exists, different_eq_span_relDifferentGen_mul]
end Parameters
end
end

