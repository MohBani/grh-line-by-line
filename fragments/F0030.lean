-- Excerpt of grh-compact New/Data/WeilDataOfE.lean:192 at commit 72fead1, modified as described in REFERENCE.md.
import New.Data.WeilDataOfE

open Algebra Ideal CharP FiniteField QuadField NeZero NumberField Polynomial ZMod
  IsDedekindDomain.HeightOneSpectrum NumberField.RingOfIntegers
variable {P : Parameters} {s}

lemma Parameters.excerpt_vm (f : _ →+* 𝓞 (P.E s)) (h : (⇑f).Injective) (w :
  FinPlace (P.E s)) : w.valuation _ (f (P.relDifferentGen s)).val =
  w.valuation _ (P.relDifferentGen s).val := by simp [↓valuation_of_algebraMap, intValuation_def,
  ← span_singleton_eq_bot, ← eval_map_apply, ← derivative_map, relDifferent_spec,
  isPrimitiveRoot_zetaInt.map_of_injective h, isPrimitiveRoot_zetaInt]
