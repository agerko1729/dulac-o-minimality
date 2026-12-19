module

public import SharpLN.ArityBase

@[expose] public section

/-!
# The step of the sharp decomposition induction (§9.3)

There are at most three successive uses of a previous
arity. Decompose the tests in the base. Above thin cells
project through the chart and use the induction hypothesis
again. Above open cells use the individual wall bounds.
Finally align the projections by common refinement.
-/

namespace SharpLN.Presentation.Arity

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {R : Blocks} {A : Assignment} {H U V : ℕ → ℕ}
variable {n N f b y d : ℕ} {X : Fin N → Set (RealSpace (n+1))} {B : Set (RealSpace n)}

theorem Control.thin_block (h : Control A R H U V) (hb : 2 ≤ b) (hy : 2 ≤ y)
    (hc : IsCell B) (ho : ¬ IsOpen B) (hB : Cost A n B f (b^f))
    (hN : 0 < N) (hcnt : N ≤ y^f) (hx : ∀ i, Cost A (n+1) (X i) f (b^f))
    (hr : Ready A H b y n d) :
    ∃ m ≤ y^iter H f (1+d+1), ∃ P : VerticalBlock X B m,
      ∀ j, Cost A (n+1) (P.part j) (iter H f (1+d+1)) (b^iter H f (1+d+1)) := by
  obtain ⟨k,hk,⟨c⟩⟩ := thin_chart hc ho
  let a := grow H f
  let g := iter H a d
  have hn := h.arity _ _ _ _ (hx ⟨0,hN⟩)
  have hfa : f ≤ a := grow_le H f
  have hfg : f ≤ g := hfa.trans (iter_le H a d)
  have hp (i) : Cost A (k+1) (c.projected X i) a (b^a) := by
    have hl := grow_large H f
    have hh := expand_linear H hb f
    exact (c.projected_cost hB hn hx i).enlarge (by unfold a; omega) (by unfold a; omega)
  obtain ⟨m,hm,Q,hQ⟩ := hr (k+1) (by omega) a N (c.projected X) hN
    (hcnt.trans (power_le hy hfa)) hp
  obtain ⟨P,hP⟩ := c.block_of_chart Q hc.definable (widen hB hb hfg) (show k+1 ≤ g by omega) hQ
  have he : iter H f (1+d+1) = grow H g := by rw [iter_next,iter_append]; rfl
  rw [he]
  refine ⟨m,hm.trans (power_le hy (grow_le H g)),P,fun j => ?_⟩
  have hl := grow_large H g
  have hh := expand_linear H hb g
  have hc' : Cost A (n+1) (P.part j) (max (g+1) (g+n+1)) (b^g+b^g+2) := hP j
  exact hc'.enlarge (by omega) (by omega)

theorem Control.vertical (h : Control A R H U V) (hb : 2 ≤ b) (hby : b ≤ y)
    (hN : 0 < N) (hc : N ≤ y^f) (hx : ∀ i, Cost A (n+1) (X i) f (b^f))
    (hr : Ready A H b y n d) :
    ∃ m ≤ y^iter H f (2+d+(6+d)+1), ∃ P : VerticalPartition X m,
      ∀ j, Cost A (n+1) (P.part j) (iter H f (2+d+(6+d)+1)) (b^iter H f (2+d+(6+d)+1)) := by
  let a := iter H f (2+d)
  let g := iter H a (6+d)
  have hy := hb.trans hby
  have hfa : f ≤ a := iter_le H _ _
  have hag : a ≤ g := iter_le H _ _
  obtain ⟨C⟩ := h.prepare hb hby hN hc hx hr
  have hc' : N ≤ y^a := hc.trans (power_le hy hfa)
  let T := C.partition.part
  have hblock (i) : ∃ l ≤ y^g, ∃ P : VerticalBlock X (T i) l,
      ∀ j, Cost A (n+1) (P.part j) g (b^g) := by
    by_cases ho : IsOpen (T i)
    · obtain ⟨l,hl,P,hP⟩ := h.open_block hb hy hN hc' (C.partition.connected i)
        (C.regular i ho) C.fibers (C.cost i) C.inputs
      have hh : iter H a 4 ≤ g := iter_mono H a (by omega)
      exact ⟨l,hl.trans (power_le hy hh),P,fun j => widen (hP j) hb hh⟩
    · obtain ⟨l,hl,P,hP⟩ := h.thin_block hb hy (C.partition.cell i) ho (C.cost i)
        hN hc' (fun j => widen (hx j) hb hfa) hr
      have hh : iter H a (1+d+1) ≤ g := iter_mono H a (by omega)
      exact ⟨l,hl.trans (power_le hy hh),P,fun j => widen (hP j) hb hh⟩
  obtain ⟨L,hL,P,hP⟩ := assemble_blocks T C.partition.covers C.partition.separate hblock
  have he : iter H f (2+d+(6+d)+1) = grow H g := by rw [iter_next,iter_append]
  rw [he]
  have hm : C.m ≤ y^g := C.count.trans (power_le hy hag)
  have hcount : L ≤ y^grow H g := by
    have hl := hL.trans (Nat.mul_le_mul_right _ hm)
    have hp := expand_product H hy g
    omega
  exact ⟨L,hcount,P,fun j => widen (hP j) hb (grow_le H g)⟩

theorem Control.next (h : Control A R H U V) (hb : 2 ≤ b) (hby : b ≤ y)
    (hr : Ready A H b y n d) (f : ℕ) : Decomposes A b y (n+1) f (iter H f (3*d+32)) := by
  let t := 2+d+(6+d)+1
  let a := iter H f t
  let g := iter H a d
  have hy := hb.trans hby
  have hag : a ≤ g := iter_le H _ _
  have he : iter H f (t+d+1) = grow H g := by rw [iter_next,iter_append]
  have hdepth : grow H g ≤ iter H f (3*d+32) := by
    rw [← he]
    exact iter_mono H f (by unfold t; omega)
  refine Decomposes.mono ?_ hb hy hdepth
  intro N X hN hcnt hx
  obtain ⟨m,hm,P,hP⟩ := h.vertical hb hby hN hcnt hx hr
  obtain ⟨i,_⟩ := P.covers 0
  have hmpos : 0 < m := by have := i.isLt; omega
  obtain ⟨l,hl,Q,hQ⟩ := hr n le_rfl a m P.bases hmpos hm (fun j => (hP j).project)
  obtain ⟨L,hL,Z,hZ⟩ := P.refine_cost Q (fun j => h.definable _ _ _ _ (hQ j))
    (fun j => widen (hP j) hb hag) hQ
  have hh : L ≤ y^g*y^g := hL.trans (Nat.mul_le_mul (hm.trans (power_le hy hag)) hl)
  have hp := expand_product H hy g
  refine ⟨L,by omega,Z,fun j => ?_⟩
  have hz : Cost A (n+1) (Z.part j) (max g (g+1)) (b^g+b^g) := hZ j
  have hfmt := grow_large H g
  have hdeg := expand_linear H hb g
  exact hz.enlarge (by omega) (by omega)

end

end SharpLN.Presentation.Arity
