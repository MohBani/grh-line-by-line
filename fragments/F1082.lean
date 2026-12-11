-- Excerpt of grh-compact New/Selmer/RankOneDenominator.lean:13 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.RankOneDenominator

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

variable {P} {D : Data P} {n} [Fintype n] (Y : LValueData D.E n) (z)

/-- The representation of the finite adelic group U(1) on the forms on V of the auxiliary pair
`LValueData.auxPair`, with z acting by right translation by the central scalar `scalarFin` z. -/
noncomputable def LValueData.excerpt_centralRep : Representation ℂ (Gf D.E Unit) Y.auxPair.FormV :=
  algFormCentralRep.comp (U.det (by simp))
