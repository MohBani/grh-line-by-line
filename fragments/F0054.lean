-- Excerpt of grh-compact New/Data/WeilDataOfE.lean:219 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.WeilDataOfE

open Algebra Ideal CharP FiniteField QuadField NeZero NumberField Polynomial ZMod
  IsDedekindDomain.HeightOneSpectrum NumberField.RingOfIntegers
variable {P : Parameters} {s}
attribute [local simp] valuation_le_one Parameters.star_c₀InE Parameters.α idem_apply mem_Ô
  mul_le_one'

lemma Parameters.excerpt_nam : P.N₁ s * (P.α s).1 ∈ Ô _ := by simp_all [field, apply_ite,
  ite_apply, by simpa using congr(($((@relDifferentGen_dvd_N₁ P s).choose_spec).val : 𝔸f (P.E s)))]
