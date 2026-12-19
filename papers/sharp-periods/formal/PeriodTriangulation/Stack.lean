module

public import PeriodTriangulation.Snap
public import PeriodTriangulation.Sweep
public import PeriodTriangulation.Sign

@[expose] public section

/-!
# The triangulation of a continuous stack

The map sends the heights of the prism linearly
to the original heights in each vertical band.
Its inverse is jointly continuous in the base.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set Cycles.Transport.Flags Cycles.Chains
open scoped Classical

namespace Levels

variable {V : Type} [Fintype V] {k : ℕ} {K : Set (Vector V)}
  {W : Type} [TopologicalSpace W] (H : Levels (W × K) k) (u : W) (hd : Downward K)
  (hs : K ⊆ std V) (h : H.ConstantTies)

abbrev nodes := (H.samples u hd).complex (flags K)

def start : W × H.nodes u hd ≃ₜ (W × flags K) × line :=
  ((Homeomorph.refl W).prodCongr
    ((H.samples u hd).prism (flags_sub K) (core_downward _))).trans
      (Homeomorph.prodAssoc W (flags K) line).symm

def stack : W × H.nodes u hd ≃ₜ (W × K) × line :=
  (((H.start u hd).trans (h.aligned u hd hs).homeo).trans
    ((liftBase hd hs).prodCongr (Homeomorph.refl line)))

variable (x : W × H.nodes u hd)

theorem start_base : (H.start u hd x).1.2.val = rowSum x.2.val := rfl

theorem start_height : (H.start u hd x).2.val = average x.2.val (H.samples u hd).level := rfl

theorem stack_fst : (H.stack u hd hs h x).1.1 = x.1 := rfl

theorem stack_base : (H.stack u hd hs h x).1.2.val = blend (rowSum x.2.val) := rfl

theorem stack_couples : (H.linearize u hd).couples (H.original hd hs)
    (H.start u hd x).1 (H.start u hd x).2.val (H.stack u hd hs h x).2.val :=
  (H.linearize u hd).moves (H.original hd hs) _ _

def guide (z : Vector (Node (Face V) k)) (i : ℕ) := average (rowSum z) ((H.samples u hd).val i)

def plan (z : Vector (Node (Face V) k)) (t : ℝ) (v : ℕ → ℝ) : Prop :=
  ∃ i ≤ k, between (H.guide u hd z i) (H.guide u hd z (i+1)) (v i) (v (i+1))
    (average z (H.samples u hd).level) t

theorem stack_plan (t : ℝ) :
    H.plan u hd x.2.val t (fun i => H.val i (H.stack u hd hs h x).1) ↔
      t = (H.stack u hd hs h x).2.val := by
  change (H.linearize u hd).couples (H.original hd hs) (H.start u hd x).1 (H.start u hd x).2.val t ↔ _
  have hp := H.stack_couples u hd hs h x
  exact ⟨fun ht => (h.aligned u hd hs).unique ht hp,fun he => he.symm ▸ hp⟩

variable {x} {y : W × H.nodes u hd}

theorem blend_support {v w : flags K} (hv : support v.val = support w.val) :
    support (blend v.val) = support (blend w.val) := by
  obtain ⟨F,hF⟩ := exists_last v.2.1 v.2.2.1
  have h' : Last w.val F := ⟨support_transfer hv.subset hF.1,fun j hj => hF.2 j (support_transfer hv.symm.subset hj)⟩
  rw [last_support v.2.1.1 hF,last_support w.2.1.1 h']

theorem stack_support (he : support x.2.val = support y.2.val) :
    support (H.stack u hd hs h x).1.2.val = support (H.stack u hd hs h y).1.2.val := by
  have hv := rowSum.support_eq x.2.property.1.1 y.2.property.1.1 he
  rw [stack_base,stack_base]
  exact blend_support (v := (H.start u hd x).1.2) (w := (H.start u hd y).1.2) hv

def SameBand (z w : (W × K) × line) : Prop :=
  ∃ i ≤ k, z.2.val ∈ H.layer i z.1 ∧ w.2.val ∈ H.layer i w.1 ∧
    (z.2.val = H.val i z.1 ↔ w.2.val = H.val i w.1) ∧
    (z.2.val = H.val (i+1) z.1 ↔ w.2.val = H.val (i+1) w.1)

theorem stack_band (he : support x.2.val = support y.2.val) :
    H.SameBand (H.stack u hd hs h x) (H.stack u hd hs h y) := by
  obtain ⟨i,hi,hx⟩ := x.2.property.2.2
  have hy := hx.transfer he.symm.subset
  have ha := h.aligned u hd hs
  have px := H.stack_couples u hd hs h x
  have py := H.stack_couples u hd hs h y
  have lx := ha.band hi (hx.interval x.2.property.1.1) px
  have ly := ha.band hi (hy.interval y.2.property.1.1) py
  refine ⟨i,hi,lx.2.1,ly.2.1,?_⟩
  have help (j : ℕ) (hj : j = i ∨ j = i+1) :
      (H.stack u hd hs h x).2.val = H.val j (H.stack u hd hs h x).1 ↔
        (H.stack u hd hs h y).2.val = H.val j (H.stack u hd hs h y).1 := by
    have hj' : j ≤ k+1 := by omega
    have h' := hx.section_same x.2.property.1.1 y.2.property.1.1 he hj
    exact (ha.section_iff px hj').symm.trans (h'.trans (ha.section_iff py hj'))
  exact ⟨help i (Or.inl rfl),help (i+1) (Or.inr rfl)⟩

end Levels


end SharpPeriods.Triangulating
