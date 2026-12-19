module

public import SharpLN.SmoothSignFace
public import SharpLN.SmoothMatrixExpr

@[expose] public section

/-!
# Direction choices on closed faces

Only words of positive length at most the target
dimension are tested. The projected tangent
inequality uses the orthogonal complement of all
directions attached to the word.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Degree Ordinary
open scoped InnerProductSpace

noncomputable section

set_option autoImplicit false

variable {m q k D d : ℕ} {ι : Type} [DecidableEq ι]
  {p : Piece m k} {b η : ℝ} (c : Presentation q b η D p) (P : Patch m d)
  (f : ι → Pol m) (age : ι → ℕ) (v : Finset ι → Finset ι → E k) (l : E k →L[ℝ] ℝ)

def DirectionChoices : Prop :=
  ∀ n, 0 < n → n ≤ k → ∀ u : Word age n, ∀ x ∈ P.source, x ∈ u.closed (values f) →
    LinearIndependent ℝ (u.ray v) ∧ (∀ i, 1/2 ≤ l (u.ray v i)) ∧
      ∀ w ∈ P.plane x, (∀ i, gradient (f (u.pick i)) x w = 0) →
        FlagRecursion.angle k n b * ‖c.B (point x) (point w)‖ ≤
          ‖(Submodule.span ℝ (range (u.ray v)))ᗮ.starProjection (c.L (c.B (point x) (point w)))‖

end
end SharpLN.SmoothSA
