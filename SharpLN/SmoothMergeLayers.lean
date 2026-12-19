module

public import SharpLN.FlagLayers
import Mathlib.Data.Finset.Sum

@[expose] public section

/-!
# Adjoining one age of cuts

Active indices at the new stage are older than the new
labels. At all earlier stages both the active indices
and the relevant labels are in the old summand.
-/

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Ordinary

noncomputable section

set_option autoImplicit false

variable {m q k D n s : ℕ} {p : Piece m k} {b η : ℝ}
    {c : Presentation q b η D p} {P : Patch m D} {C : ℕ → Finset (E k)}
    {ι : Type} [DecidableEq ι] {f : ι → Pol m} {age : ι → ℕ} {K : Set (Space m)}

def later (age : ι → ℕ) (n : ℕ) : ι ⊕ Fin s → ℕ := Sum.elim age (fun _ => n+1)

theorem Layers.merge (h : Layers c P C f age K n) (g : Fin s → Pol m)
    (h' : ∀ A : Finset ι, A.card = n+1 → ∀ N : Finset (Fin s), ∃ v ∈ C n,
      ∀ x ∈ K, (∀ i ∈ A, MvPolynomial.eval x (f i) = 0) → closedProfile g N x →
        separated c P C f n A x v) :
    Layers c P C (Sum.elim f g) (later age n) K (n+1) := by
  intro j hj A hA ha N
  have he : A.toRight = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have ht := ha (.inr i) (Finset.mem_toRight.mp hi)
    change n+1 ≤ j at ht
    omega
  have hcard : A.toLeft.card = j+1 := by
    have ht := Finset.card_toLeft_add_card_toRight (u := A)
    rw [he,Finset.card_empty,add_zero,hA] at ht
    exact ht
  have hage (i) (hi : i ∈ A.toLeft) : age i ≤ j := ha (.inl i) (Finset.mem_toLeft.mp hi)
  have hsep {x v} (hs : separated c P C f j A.toLeft x v) :
      separated c P C (Sum.elim f g) j A x v :=
    fun u hu t ht hz => hs u hu t ht fun i hi => hz (.inl i) (Finset.mem_toLeft.mp hi)
  by_cases heq : j = n
  · subst j
    obtain ⟨v,hv,hx⟩ := h' A.toLeft hcard N.toRight
    refine ⟨v,hv,fun x hx' hz ht => hsep (hx x hx' (fun i hi => hz (.inl i) (Finset.mem_toLeft.mp hi)) ?_)⟩
    intro i
    simpa only [Finset.mem_toRight,Sum.elim_inr] using ht (Sum.inr i) rfl
  · obtain ⟨v,hv,hx⟩ := h j (by omega) A.toLeft hcard hage N.toLeft
    refine ⟨v,hv,fun x hx' hz ht => hsep (hx x hx' (fun i hi => hz (.inl i) (Finset.mem_toLeft.mp hi)) ?_)⟩
    intro i hi
    simpa only [Finset.mem_toLeft,Sum.elim_inl] using ht (Sum.inl i) hi

end
end SharpLN.SmoothSA.Flags
