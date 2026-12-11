-- Excerpt of grh-compact New/Exchange/CharacterLiftNorm.lean:147 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.CharacterLiftNorm

open Fin AutChar Finset Fint Fintype Function Matrix AuxPair LevelPlaces Space Sum
variable {E r n} [Field E] [CMType E] [Fintype n] [Fintype r] [WeilData E] (O : AuxPair E r n) {P}
  (D : Data P) (ϑ : D.TameChar) {s} {j : D.LiftIndex}

theorem Data.excerpt_auxLift_injective : Injective (D.auxLift ϑ j) := by
  have h1 : Injective (D.auxLift ϑ j) := (D.auxLift_injective_and_hasSum_inner.choose_spec.2 ϑ).1
  exact h1

