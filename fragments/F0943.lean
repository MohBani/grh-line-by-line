-- Excerpt of grh-compact New/Exchange/LValueRatio.lean:22 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.LValueRatio

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
variable {P : Parameters} {D : Data P}
noncomputable def Data.TameChar.excerpt_pow ϑ n :=
  @mk P D (toAutChar ϑ ^ n) _ (ϑ.ψ ^ n) (mod_cast ϑ.hasWeight.zpow n) (by simp_all [ϑ.5]) ϑ.6 ϑ.7
end

section
variable {P : Parameters} {D : Data P}
structure Data.excerpt_MFoldTwist (D :
  Data P) extends D.Twist where pow_ne_one : ∀ n ∈ D.LiftIndex, ∀ w ∈ Q, ψ w ^ n ≠ 1
end

section
variable {P : Parameters} {D : Data P}
noncomputable abbrev Data.excerpt_chainChar (D : Data P) ϑ j := D.liftChar (.pow ϑ j) j
end

section
variable {P : Parameters} {D : Data P}
noncomputable def Data.MFoldTwist.excerpt_powTwist ϑ (n : LiftIndex D) :=
  Twist.mk (ϑ.pow n) (@pow_ne_one P D ϑ n n.2)
end

section
variable {P : Parameters} {D : Data P}
lemma Data.excerpt_twist_one_spec : ((1 : D.Twist).toAutChar = 1 ∧ (1 : D.MFoldTwist).1 = 1) ∧
  (1 : D.Twist).Q = ∅ := by tauto
end

section
variable {P : Parameters} {D : Data P}
noncomputable def Data.Pair.excerpt_ratio (p : D.Pair) (ϑ : D.TameChar) (s : ℤˣ := 1) := (‖(p.ν *
  ϑ.toAutChar ^ s.1)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z‖ / ‖p.ν⁻¹.L {w | D.IsChosen w} p.z‖ : ℂ)
end

