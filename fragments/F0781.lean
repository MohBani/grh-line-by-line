-- Excerpt of grh-compact New/Filling/SchurTest.lean:30 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.SchurTest

open Subgroup ComplexOrder ENNReal Finset MeasureTheory Real
namespace Filling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {V : Type _} {S : Filling E 𝔰}
  [NormedAddCommGroup V] (A : S.Classes → S.GRes → S.Classes → V) (Ω : Set _) (T : Set ↥(S.G E))
  (Ω' : Set _)
variable [StablyUnram E] [S.IsAdmissible] (U : Set ↥(S.G E)) {ε : ℝ}
  {A B : S.Classes → S.GRes → S.Classes → V} {Ω : Set _}

lemma excerpt_amplitudeSum_split [Side] : S.amplitudeSum T = S.amplitudeSum (T ∩ Uᶜ) + S.amplitudeSum
  (T ∩ U) := funext₃ fun _ _ _ ↦ (tsum_congr_set_coe _ (by grind)).trans
  ((summable_amplitude ..).tsum_union_disjoint (by grind) (summable_amplitude ..))

end Filling
