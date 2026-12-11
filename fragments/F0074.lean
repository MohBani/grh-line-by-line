-- Excerpt of grh-compact New/Forms/AuxiliaryPair.lean:79 at commit 72fead1, modified as described in REFERENCE.md.
import New.Forms.AuxiliaryPair

open Finset Kf MatMul Matrix MulChar Fintype PolyRep
variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] [WeilData E] (O : AuxPair E n n')
variable {E : _} {r} {n : _} [Field E] [CMType E] [Fintype r] [Fintype n] (O :
  AuxPair E r n)

theorem AuxPair.excerpt_hcp : IsHCParam O.κ O.detExp O.paramV := by
  have h1 : IsHCParam O.κ O.detExp O.paramV := isHCParam_hcParameter _ _ _
  exact h1

