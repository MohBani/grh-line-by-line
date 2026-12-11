-- Excerpt of grh-compact New/Seesaw/PairTensorData.lean:188 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.PairTensorData

noncomputable section
open Matrix Finset Fintype PolyRep Space Real
variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] {κ κ' e e'}
attribute [local grind] hcParameter diagramWeight_apply Ioo_eq_empty
namespace Data
variable {P} {D : Data P} (ϑ : D.MFoldTwist) {z : Bool} {i j a b} (c :
  Bool) (l : ℕ) (n : Type) [Fintype n]
variable {ϑ}
variable {P : _} (D : Data P) (ϑ : D.TameChar)

lemma excerpt_absNorm_piGBar : Ideal.absNorm (.span {D.piGBar}) =
  D.gProd ^ D.f := by simp [span_piGBar, prod_q_chosenPlace]

end Data
end
