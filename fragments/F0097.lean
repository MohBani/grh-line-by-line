-- Excerpt of grh-compact New/Curve/ConjugateGenerator.lean:15 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.ConjugateGenerator

namespace Parameters
open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation

lemma excerpt_bop {P s} : 0 < bigOmega P s := by simp [bigOmega, rootDiscr_pos, pi_pos, exp_pos]

end Parameters
