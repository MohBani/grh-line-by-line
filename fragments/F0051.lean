-- Excerpt of grh-compact New/Data/WeilDataOfE.lean:207 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.WeilDataOfE

open Algebra Ideal CharP FiniteField QuadField NeZero NumberField Polynomial ZMod
  IsDedekindDomain.HeightOneSpectrum NumberField.RingOfIntegers
variable {P : Parameters} {s}
attribute [local simp] valuation_le_one Parameters.star_c₀InE Parameters.α idem_apply mem_Ô
  mul_le_one'

lemma Parameters.excerpt_iam : (P.α s)⁻¹.1 ∈ Ô _ := by aesop
