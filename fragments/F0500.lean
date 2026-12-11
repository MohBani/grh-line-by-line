-- Excerpt of grh-compact New/Selmer/LevelPlacesChosen.lean:78 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.LevelPlacesChosen

open Matrix.GeneralLinearGroup Polynomial Units AlgHeckeChar WeilData AutChar.HasWeight
variable {P} (D : Data P) (ℓ) [ThePrime ℓ]
variable {D ℓ}
variable [PadicIso ℓ] {a : AutChar D.E} {e ψ} (h : a.HasWeight e ψ) (k j : ℤ)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let w be split, A a place over w, and the tame part ψ of a trivial at w̄. Then inertia at A
acts on the avatar of bc(a)·υ^{−k}·|·|^{j−k/2} through the tame character given by the label
of ψ_w. -/
theorem excerpt_isLabelledAt_avatar {w A f} (b : ψ (star w) = 1) (c :
  w.IsSplit) : let T := faithfulChar (ResField w); IsLabelledAt A T f (PolyKillsAt ((scalar
    (Fin 1)).comp (h.toAlgebraic k j).avatar) A) (X - C (charName T (ψ w)).1) := fun s y hy ↦ by
  choose x a b H using
    (avatarCompatAt_of_stablyUnram (h.toAlgebraic k j) hy.1).2.2 s 0 bot_le (inv_mem hy.2.2.1)
  simpa [*, hy.pow_apply_charName _ a b, toAlgebraic, baseChange_finPart_locIdele,
    charUnramifiedAt_upsilon ..] using H

