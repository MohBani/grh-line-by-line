-- Excerpt of grh-compact New/Seesaw/NamesAtSplitLevel.lean:37 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.NamesAtSplitLevel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
section
open Matrix Finset Function MulAction GeneralLinearGroup SemilocalField Valued WithZero MatMul Fint
  Ring
variable {E n n' : Type} [Field E] [CMType E] [WeilData E] {P S :
  Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [Fintype n'] (y : P → ZMod N)

omit [WeilData E] [Fact N.Prime] in
@[simp] lemma excerpt_residueOverN_apply w : residueOverN y w = if h : w ∈ P then ((y ⟨w, h⟩).val / N :
  LocField w) else 0 := rfl

end
end
