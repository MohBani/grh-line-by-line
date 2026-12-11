-- Excerpt of grh-compact New/Data/WeilDataOfE.lean:211 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.WeilDataOfE

open Algebra Ideal CharP FiniteField QuadField NeZero NumberField Polynomial ZMod
  IsDedekindDomain.HeightOneSpectrum NumberField.RingOfIntegers
variable {P : Parameters} {s}
attribute [local simp] valuation_le_one Parameters.star_c₀InE Parameters.α idem_apply mem_Ô
  mul_le_one'

lemma Parameters.excerpt_vam w :
  Valued.v ((P.α s * star (P.α s).1 * P.relDifferentGen s) w) = 1 := by
  simp [-star_add]
  split_ifs <;> simp_all [w.1.sub_mem_iff_left, valuation_map_relDifferentGen _ star_injective _ ▸
    valuation_star w _, one_notMem, mt (w.2.2 ∘ (c₀InE_mul_one_sub ..).substr ∘ w.2.mem_of_pow_mem
    (P.N₁ s) ∘ mem_of_dvd _ (.trans relDifferentGen_dvd_N₁
    (mod_cast .natCast (by grind [(N₁ ..).dvd_pow_self_iff out, dvd_norm_c₀, lt_d]))))]
