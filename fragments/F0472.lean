-- Excerpt of grh-compact New/Selmer/AptTupleDefs.lean:73 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.AptTupleDefs

noncomputable section
variable {ℓ} [ThePrime ℓ] {P} (D : Data P) [PadicIso ℓ] {n} [Fintype n] (t)
  (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S) (R : GalRep ℓ D.E n)
open Polynomial Fintype Set AlgHeckeChar AutChar
variable {ℓ : _} [ThePrime ℓ] {P : _} {D : Data P} [PadicIso ℓ] {r} {n : _} {m} [Fintype r] [Fintype
  n] [Fintype m] (O : AuxPair D.E r n) (k) (J : _) (c : ∀ i, (ResField (O.chosenPlace i))[X]) (S :
  _) (z) (R : _)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let A lie over w ∤ ℓ and let s⁻¹ act on the residue field of A as the (Nw)^k-th power. Then
`chiOneInv` sends s to ι(ν_w)^{−k}, ν_w the scalar `AutChar.frobValue` for υ^{r₋} and the
rank of W. -/
theorem excerpt_chiOneInv_spec {O : AuxPair D.E r n} {w : FinPlace _} {A : ClosurePlace} (a :
  IsPlaceOver A w) (l : ↑ℓ ∉ w.1) k {s} (h :
  IsFrob A (w.q ^ k) s⁻¹) : chiOneInv O s = ιℓ (O.a.frobValue r w)⁻¹ ^ k := by
  choose z _ e using a.exists_localArtin_eq h k
  simp [avatar_localArtin _ a _ e, ↓CharUnramifiedAt.apply_locIdele_eq_zpow _ z, *, frobValue,
    AutChar.spaceChar, HasWeight.toAlgebraic,
    HeckeChar.atUnif, ↓HasWeight.charUnramifiedAt_toAlgebraic]; ring

end
