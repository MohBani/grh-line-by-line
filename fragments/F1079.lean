-- Excerpt of grh-compact New/Seesaw/NamesAtSplitLevel.lean:334 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.NamesAtSplitLevel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Matrix GeneralLinearGroup Fintype WeilData Finset Gf stdLattice Space ContinuousLinearMap
  SemilocalField NeZero
variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] {m : Type} [Fintype m]

omit [WeilData E] in
@[simp] lemma excerpt_scalarFin_atPlace ν (w : FinPlace E) : ((scalarFin n ν).atPlace w).1 =
  diagonal fun _ ↦ ν.1 w := diagonal_map rfl

end
