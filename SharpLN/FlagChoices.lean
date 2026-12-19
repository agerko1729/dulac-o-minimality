module

public import SharpLN.SmoothFlagAngle

@[expose] public section

/-!
# Direction choices for all words

The common label selector works for all orders of
the active cuts and all realizations of the word.
-/

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Degree Ordinary

noncomputable section

set_option autoImplicit false

variable {m k q D : ℕ} {b η : ℝ} {p : Piece m k} {ι : Type} [DecidableEq ι]
    {c : Presentation q b η D p} {P : Patch m D} {C : ℕ → Finset (E k)}
    {f : ι → Pol m} {age : ι → ℕ}

theorem Layers.choices (h : Layers c P C f age (P.source ∩ (Word.root age).closed (values f)) k)
    (hs : P.sourceE ⊆ p.source) (l : E k →L[ℝ] ℝ)
    (hp : ∀ n v, v ∈ C n → ‖v‖ = 1 ∧ 1/2 ≤ l v) :
    ∃ d, DirectionChoices c P f age d l := by
  obtain ⟨d,hd⟩ := h.selector
  refine ⟨d,fun n _ hn u x hx hu => ?_⟩
  obtain ⟨hi,hr,ha⟩ := hd.angles hs (fun j v h' => (hp j v h').1) n hn u x hx hu
  refine ⟨hi,fun i => (hp _ _ (hr i)).2,fun w hw hz => ha _ hw ?_⟩
  intro i h'
  obtain ⟨j,_,rfl⟩ := (u.mem_active _ _).mp h'
  exact hz j

end
end SharpLN.SmoothSA.Flags
