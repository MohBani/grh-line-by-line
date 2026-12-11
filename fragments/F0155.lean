-- Excerpt of grh-compact New/Seesaw/GradingsOfY.lean:69 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.GradingsOfY

noncomputable section
open Fin Kf MatMul Matrix NeZero
section
variable {P} {D : Data P} (ϑ : D.TameChar) (j) (s : D.G) (N T : Type) [Fintype N] [Fintype T] {E}
  [Field E] [CMType E] (X : LevelPlaces E)

lemma excerpt_blockNumber_eq_zero {R T} j : ∀ i, @blockNumber R T j i = 0 ↔ i ∈ Set.range
  (BlockIndex.firstBlock j) := j.rec (by tauto) fun _ _ ↦ show ∀ i, _ ↔ ∃ _, Sum.inl _ = i by simpa!

end
end
