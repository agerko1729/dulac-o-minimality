module

public import Hilbert16.Interior.BridgeElimination
public import Hilbert16.Interior.BridgeLog
public import Hilbert16.Interior.Tube

@[expose] public section

/-!
# Uniform bounds for fibres with equations and strict inequalities

The equations may be singular. We code the barrier and both extra
inequalities in the Hilbert16 tube construction. Counting with zero
equations, followed by compact sublevel separation, gives the bound
for the original datum. The special case of total analytic functions
is the sign-condition estimate used in both manuscripts.

The code for the tube follows the presentation argument of
[Hilbert16/Interior/Tube.lean](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/Interior/Tube.lean)
and uses its transfer theorem directly.
-/

noncomputable section

open Set Hilbert16 Hilbert16.Interior.Bridge

namespace DulacOmin

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {T : Set Atom} {D : Datum P X Y}

theorem code_rho (h : Code T D.dom.U D.basic) : Code T D.dom.U D.rho := by
  have hg (i) : Code T D.dom.U (D.dom.g i) := h.snd.proj i
  have hs (i) : Code T D.dom.U (fun z => (D.dom.g i z)⁻¹ ^ 2) :=
    ((hg i).inv fun z hz => (D.dom.positive i z hz).ne').sq
  exact ((Code.const 1).add Code.second.quad).add (Code.sum Finset.univ (fun i _ => hs i))

theorem code_tube (h : Code T D.dom.U D.basic) :
    Code T (Datum.Tube.tube D).dom.U (Datum.Tube.tube D).basic := by
  let U := (Datum.Tube.tube D).dom.U
  let π := Datum.Tube.base (P := P) (X := X)
  have hm : MapsTo π U D.dom.U := fun _ hz => hz.1.1
  have hb : Code T U (fun z => D.basic (π z)) := h.comp (Code.linear π) hm
  have hr : Code T U (fun z => D.rho (π z)) := (code_rho h).comp (Code.linear π) hm
  have hp : Code T U (Datum.Tube.pars (P := P) (X := X)) := Code.linear _
  have hw : Code T U (Datum.Tube.width D) := hp.snd.sub hb.fst.quad
  have hl : Code T U (Datum.Tube.limit D) := hp.fst.sub hr
  have hg (i) : Code T U ((Datum.Tube.tube D).dom.g i) := by
    refine Fin.cases hw (fun j => ?_) i
    refine Fin.cases hl (fun k => ?_) j
    exact hb.snd.proj k
  exact (Code.const _).pair (Code.pi hg)

/-- A single bound works for all parameters, without a rank condition. -/
theorem componentBound_of_code (ht : Tests T) (h : Code T D.dom.U D.basic) :
    D.ComponentBound :=
  Datum.Tube.transfer D ((Datum.Tube.tube D).counting_of_HF
    (Datum.Tube.rank D) ((code_tube h).hereditary ht))

variable {m : ℕ}

/-- For total functions, continuity gives ambient closedness at each positive margin. -/
def signDomain (g : Fin m → X → ℝ) (ha : ∀ i, AnalyticOnNhd ℝ (g i) univ) :
    Domain X where
  U := {x | ∀ i, 0 < g i x}
  isOpen := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuousOn_univ.mp (ha i).continuousOn)
  size := m
  g := g
  positive i x hx := hx i
  analytic i := (ha i).mono (subset_univ _)
  complete δ hd := by
    have he : {x | (∀ i, 0 < g i x) ∧ ∀ i, δ ≤ g i x} = {x | ∀ i, δ ≤ g i x} := by
      ext x
      exact ⟨fun h => h.2, fun h => ⟨fun i => hd.trans_le (h i), h⟩⟩
    change IsClosed {x | (∀ i, 0 < g i x) ∧ ∀ i, δ ≤ g i x}
    rw [he, ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (continuousOn_univ.mp (ha i).continuousOn)

/-- The output space of the equation is arbitrary, including dimension zero. -/
theorem sign_bound (ht : Tests T) {g : Fin m → P × X → ℝ} {f : P × X → Y}
    (ha : ∀ i, AnalyticOnNhd ℝ (g i) univ) (hc : ∀ i, Code T univ (g i))
    (ha' : AnalyticOnNhd ℝ f univ) (hc' : Code T univ f) :
    ∃ N : ℕ, ∀ p : P, ENat.card (ConnectedComponents
      {x : X | (∀ i, 0 < g i (p, x)) ∧ f (p, x) = 0}) ≤ N := by
  let D : Datum P X Y := ⟨signDomain g ha, f, ha'.mono (subset_univ _)⟩
  have h : Code T D.dom.U D.basic := (hc'.pair (Code.pi hc)).mono (subset_univ _)
  exact componentBound_of_code ht h

/-- Connected components cannot proliferate under a continuous surjection. -/
theorem surjection_bound {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hc : Continuous f) (hs : Function.Surjective f) :
    ENat.card (ConnectedComponents B) ≤ ENat.card (ConnectedComponents A) :=
  ENat.card_le_card_of_injective
    (Function.injective_surjInv (hc.connectedComponentsMap_surjective hs))

/-- Two disjuncts contribute at most the sum of their component bounds. -/
theorem union_bound {A : Type*} [TopologicalSpace A] {s t : Set A} {a b : ℕ}
    (hs : ENat.card (ConnectedComponents s) ≤ a)
    (ht : ENat.card (ConnectedComponents t) ≤ b) :
    ENat.card (ConnectedComponents ↥(s ∪ t)) ≤ (a + b : ℕ) := by
  let f : ConnectedComponents s ⊕ ConnectedComponents t → ConnectedComponents ↥(s ∪ t) :=
    Sum.elim (continuous_inclusion subset_union_left).connectedComponentsMap
      (continuous_inclusion subset_union_right).connectedComponentsMap
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases hx with hx | hx
    · exact ⟨.inl (.mk ⟨x, hx⟩), rfl⟩
    · exact ⟨.inr (.mk ⟨x, hx⟩), rfl⟩
  have h := ENat.card_le_card_of_injective (Function.injective_surjInv hf)
  rw [ENat.card_sum] at h
  rw [Nat.cast_add]
  exact h.trans (add_le_add hs ht)

end DulacOmin
