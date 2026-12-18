module

public import SharpLN.SmoothDirectionChoices
public import SharpLN.SmoothRegularStep

@[expose] public section

/-!
# Compact clipping for a finite sample

The initial walls enclose a compact part of the
patch and the sample avoids their boundary.
Later walls give compatible direction choices.
-/

namespace SharpLN.SmoothSA

open FiberDescent Degree Set

noncomputable section

set_option autoImplicit false

variable {m q k D : ℕ} {b η : ℝ} {p : Piece m k}

def Clipped (c : Presentation q b η D p) (P : Patch m D) (s : Finset p.source) (M : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : ι → Pol m) (age : ι → ℕ)
    (v : Finset ι → Finset ι → E k) (l : E k →L[ℝ] ℝ),
    Fintype.card ι ≤ M ∧ (∀ i, (f i).totalDegree ≤ M) ∧ P.Crossing f ∧
    IsCompact (P.source ∩ (Word.root age).closed (values f)) ∧
    (∀ x ∈ s, coords x.val ∈ (Word.root age).face (values f)) ∧ DirectionChoices c P f age v l

def Clipping (a : ℕ → ℕ → ℕ) : Prop :=
  ∀ m q k b η D (p : Piece m k) (P : Patch m D),
    2 ≤ k → k ≤ q → 0 < b → b ≤ 1 → η ≤ FlagRecursion.threshold k b →
    ∀ c : Presentation q b η D p,
    p.source = P.sourceE → P.r+k=m → Barrier D P.source → p.source.Nonempty →
    ∀ s, Clipped c P s ((D+2)^a m q)

end
end SharpLN.SmoothSA
