-- Excerpt of grh-compact New/Exchange/CharacterLiftNorm.lean:105 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.CharacterLiftNorm

open Fin AutChar Finset Fint Fintype Function Matrix AuxPair LevelPlaces Space Sum
variable {E r n} [Field E] [CMType E] [Fintype n] [Fintype r] [WeilData E] (O : AuxPair E r n) {P}
  (D : Data P) (ϑ : D.TameChar) {s} {j : D.LiftIndex}

lemma Data.excerpt_inner_auxLift y Ξ : inner ℂ (D.auxLift ϑ j y) Ξ = (D.spaceW j).petersson y ((D.auxPair ϑ
  j).θ Ξ) := (exists_theta_to_principalForms ..).choose_spec j.2 Ξ ▸ LinearMap.adjoint_inner_left ..
