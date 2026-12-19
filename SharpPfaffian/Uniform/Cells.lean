module

public import SharpPfaffian.Uniform.Blocks
import all SharpPfaffian.Extension.Cells

@[expose] public section

/-!
# Sharp cylindrical decomposition with separated format

Use the stack and refinement theorems of the general expansion.
All three lower-arity calls run with the same source rate.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity Presentation.HeightTest Extension

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {U H : ℕ → ℕ} {n N f g b y d : ℕ}
variable {X : Fin N → Set (RealSpace (n+1))} {B : Set (RealSpace n)}

theorem Selection.vertical (h : Selection A U H) (hb : 2 ≤ b) (hby : b ≤ y)
    (hN : 0 < N) (hc : N ≤ size H y f) (hx : ∀ i, Cost A (n+1) (X i) f (size H b f))
    (hr : CellReady A U H b y n d) :
    ∃ m ≤ size H y (iter U f (2+d+(6+d)+1)), ∃ P : StackPartition X m,
      ∀ j, Cost A (n+1) (P.part j) (iter U f (2+d+(6+d)+1)) (size H b (iter U f (2+d+(6+d)+1))) := by
  let a := iter U f (2+d)
  let g := iter U a (6+d)
  have hy := hb.trans hby
  have hfa : f ≤ a := iter_le U _ _
  have hag : a ≤ g := iter_le U _ _
  obtain ⟨C⟩ := h.prepare hb hby hN hc hx hr
  have hc' : N ≤ size H y a := hc.trans (size_mono h.monoH hy hfa)
  let T := C.partition.part
  have hblock (i) : ∃ l ≤ size H y g, ∃ P : StackBlock X (T i) l,
      ∀ j, Cost A (n+1) (P.part j) g (size H b g) := by
    by_cases ho : IsOpen (T i)
    · obtain ⟨l,hl,P,hP⟩ := h.open_block hb hy hN hc' (C.partition.connected i)
        (C.regular i ho) C.fibers (C.cost i) C.inputs
      have hh : iter U a 4 ≤ g := iter_mono U a (by omega)
      exact ⟨l,hl.trans (size_mono h.monoH hy hh),P,fun j => increase h.monoH (hP j) hb hh⟩
    · obtain ⟨l,hl,P,hP⟩ := h.thin_block hb hy (C.partition.cell i) ho (C.cost i)
        hN hc' (fun j => increase h.monoH (hx j) hb hfa) hr
      have hh : iter U a (1+d+1) ≤ g := iter_mono U a (by omega)
      exact ⟨l,hl.trans (size_mono h.monoH hy hh),P,fun j => increase h.monoH (hP j) hb hh⟩
  obtain ⟨L,hL,P,hP⟩ := Extension.assemble_blocks T C.partition.covers C.partition.separate hblock
  have he : iter U f (2+d+(6+d)+1) = grow U g := by rw [iter_next,iter_append]
  rw [he]
  have hm : C.m ≤ size H y g := C.count.trans (size_mono h.monoH hy hag)
  have hcount : L ≤ size H y (grow U g) := by
    have hl := hL.trans (Nat.mul_le_mul_right _ hm)
    have hp := square h.monoH hy U g
    omega
  exact ⟨L,hcount,P,fun j => increase h.monoH (hP j) hb (grow_le U g)⟩

theorem Selection.next (h : Selection A U H) (hb : 2 ≤ b) (hby : b ≤ y)
    (hr : CellReady A U H b y n d) (f : ℕ) : Decomposes A H b y (n+1) f (iter U f (3*d+32)) := by
  let t := 2+d+(6+d)+1
  let a := iter U f t
  let g := iter U a d
  have hy := hb.trans hby
  have hag : a ≤ g := iter_le U _ _
  have he : iter U f (t+d+1) = grow U g := by rw [iter_next,iter_append]
  have hdepth : grow U g ≤ iter U f (3*d+32) := by
    rw [← he]
    exact iter_mono U f (by unfold t; omega)
  refine Decomposes.mono ?_ h.monoH hb hy hdepth
  intro N X hN hcnt hx
  obtain ⟨m,hm,P,hP⟩ := h.vertical hb hby hN hcnt hx hr
  obtain ⟨i,_⟩ := P.covers 0
  have hmpos : 0 < m := by have := i.isLt; omega
  obtain ⟨l,hl,Q,hQ⟩ := hr n le_rfl a m P.bases hmpos hm (fun j => (hP j).project)
  obtain ⟨L,hL,Z,hZ⟩ := P.refine_cost Q
    (fun j => increase h.monoH (hP j) hb hag) hQ
  have hh : L ≤ size H y g*size H y g := hL.trans (Nat.mul_le_mul (hm.trans (size_mono h.monoH hy hag)) hl)
  have hp := square h.monoH hy U g
  refine ⟨L,by omega,Z,fun j => ?_⟩
  have hz : Cost A (n+1) (Z.part j) (max g (g+1)) (size H b g+size H b g) := hZ j
  have hfmt := grow_large U g
  have hdeg := linear h.monoH hb U g
  exact hz.enlarge (by omega) (by omega)

theorem Selection.ready (h : Selection A U H) (hb : 2 ≤ b) (hby : b ≤ y) (n : ℕ) :
    CellReady A U H b y n (depth n) := by
  have hy := hb.trans hby
  induction n with
  | zero =>
    intro k hk f N X _ _ _
    have he : k = 0 := by omega
    subst k
    obtain ⟨P,hP⟩ := Extension.start (A := A) X
    exact ⟨1,size_one hy H _,P,fun i => (hP i).enlarge (by omega) (by omega)⟩
  | succ n ih =>
    intro k hk f
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact (ih k (by omega) f).mono h.monoH hb hy (iter_mono U f (depth_mono (Nat.le_succ n)))
    · exact (h.next hb hby ih f).mono h.monoH hb hy (iter_mono U f (depth_next n))

/-- The degree of each part and the number of parts have the same
exponent. Only the count depends on the number of inputs. -/
theorem Selection.sharp_cells (h : Selection A U H) :
    CellEstimate (Cost A) (fun F => rate (total U F) (H (total U F))) (total U) := by
  intro n N F D X hN hX
  have hn : n ≤ F := h.arity _ _ _ _ (hX ⟨0,hN⟩)
  have hr := h.ready (show 2 ≤ D+2 by omega) (show D+2 ≤ N+D+2 by omega) F n hn (F+1)
  have hp (b : ℕ) (hb : 2 ≤ b) : b ≤ size H b (F+1) := by
    have hh := power_le (radix_large hb H (F+1)) (show 1 ≤ F+1 by omega)
    rw [pow_one] at hh
    exact (le_radix hb H (F+1)).trans hh
  let k := total U F
  change ∃ m ≤ (N+D+2)^rate k (H k), ∃ P : Partition X m,
    ∀ i, Cost A n (P.part i) k ((D+2)^rate k (H k))
  rw [← size_eq, ← size_eq]
  apply hr N X hN (le_trans (by omega) (hp (N+D+2) (by omega)))
  exact fun i => (hX i).enlarge (by omega) (le_trans (by omega) (hp (D+2) (by omega)))

end

end SharpLN.Uniform
