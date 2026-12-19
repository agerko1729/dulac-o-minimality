module

public import SharpPfaffian.Extension.Stacks
public import SharpPfaffian.Extension.Walls
public import SharpLN.ArityBase
import all SharpLN.ArityBase

@[expose] public section

/-!
# Cost of a cylindrical decomposition in a general expansion

Apply the arity induction of `PeriodCells` with continuous wall graphs
and the corresponding refinement on thin bases. The only selection
hypothesis concerns sets already expressible in the expansion. The
cost of an individual cell is independent of the size of the input
family.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Presentation.Arity Presentation.HeightTest

variable {R : Blocks} {A : Assignment} {H U V : ℕ → ℕ}
variable {n N f g b y d : ℕ} {X : Fin N → Set (RealSpace (n+1))}

def Decomposes (A : Assignment) (b y n f g : ℕ) :=
  ∀ N (S : Fin N → Set (RealSpace n)), 0 < N → N ≤ y^f →
    (∀ i, Cost A n (S i) f (b^f)) →
    ∃ m ≤ y^g, ∃ P : Partition S m, ∀ i, Cost A n (P.part i) g (b^g)

def Ready (A : Assignment) (H : ℕ → ℕ) (b y n d : ℕ) :=
  ∀ k ≤ n, ∀ f, Decomposes A b y k f (iter H f d)

theorem Decomposes.mono {j : ℕ} (h : Decomposes A b y n f g)
    (hb : 2 ≤ b) (hy : 2 ≤ y) (hj : g ≤ j) : Decomposes A b y n f j := by
  intro N S hn hN hS
  obtain ⟨m,hm,P,hP⟩ := h N S hn hN hS
  exact ⟨m,hm.trans (power_le hy hj),P,fun i => widen (hP i) hb hj⟩

theorem Decomposes.generic (h : Decomposes A b y n f g)
    (hy : 2 ≤ y) {Y : Set (RealSpace n)} (hc : Cost A n Y f (b^f)) : Dense (frontier Y)ᶜ := by
  obtain ⟨m,_,P,_⟩ := h 1 (fun _ => Y) (by omega) (Nat.one_le_pow _ _ (by omega)) (fun _ => hc)
  exact frontier_of_decomposition P 0

structure BaseData (A : Assignment) (X : Fin N → Set (RealSpace (n+1))) (b y g : ℕ) where
  s : Fin N → RealSpace n → Finset ℝ
  fibers : ∀ j x, (s j x).card ≤ y^g ∧ fiber (withZero (X j)) x = (s j x : Set ℝ)
  inputs : ∀ j, Cost A (n+1) (withZero (X j)) g (b^g)
  m : ℕ
  count : m ≤ y^g
  partition : Partition (tests X s) m
  cost : ∀ i, Cost A n (partition.part i) g (b^g)
  regular : ∀ i, IsOpen (partition.part i) → WallRegularity (partition.part i) s (labels X)

private theorem start {N : ℕ} (X : Fin N → Set (RealSpace 0)) :
    ∃ P : Partition X 1, ∀ i, Cost A 0 (P.part i) 0 0 := by
  let p (_ : Fin 1) := (univ : Set (RealSpace 0))
  have hcompat (i : Fin 1) (j : Fin N) : p i ⊆ X j ∨ Disjoint (p i) (X j) := by
    rcases (X j).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact Or.inr (by rw [he]; simp)
    · exact Or.inl (fun y _ => Subsingleton.elim x y ▸ hx)
  let P : Partition X 1 :=
    ⟨p, fun _ => .start, fun _ => isConnected_univ, fun x => ⟨0, mem_univ x⟩,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ _ _ _ => Or.inl rfl, hcompat⟩
  refine ⟨P, fun i => ?_⟩
  have he : P.part i = zeros (0 : MvPolynomial (Fin 0) ℝ) := by ext; simp [P, p, zeros]
  rw [he]
  simpa using Cost.poly (A := A) (0 : MvPolynomial (Fin 0) ℝ)

variable {A : Assignment} {H : ℕ → ℕ}
variable {n N f b y d : ℕ} {X : Fin N → Set (RealSpace (n+1))} {B : Set (RealSpace n)}
variable {s : Fin N → RealSpace n → Finset ℝ}

theorem Selection.open_block (h : Selection A H)
    (hb : 2 ≤ b) (hy : 2 ≤ y) (hN : 0 < N) (hcnt : N ≤ y^f)
    (hc : IsConnected B) (hr : WallRegularity B s (labels X))
    (hs : ∀ j x, (s j x).card ≤ y^f ∧ fiber (withZero (X j)) x = (s j x : Set ℝ))
    (hB : Cost A n B f (b^f)) (hW : ∀ j, Cost A (n+1) (withZero (X j)) f (b^f)) :
    ∃ m ≤ y^iter H f 4, ∃ P : StackBlock X B m,
      ∀ j, Cost A (n+1) (P.part j) (iter H f 4) (b^iter H f 4) := by
  let a := grow H f
  let c := grow H a
  let d := grow H c
  let e := grow H d
  have ha := grow_large H f
  have hp := expand_linear H hb f
  have hn := h.arity _ _ _ _ (hW ⟨0,hN⟩)
  have hwt (j) : Cost A (n+1) (onBase B (withZero (X j))) a (b^a) :=
    (hB.last.inter (hW j)).enlarge (by unfold a; omega) (by unfold a; omega)
  obtain ⟨k,hk,g,ho,he,hw,hl⟩ := h.ordered_walls hN hc
    (fun j => withZero (X j)) (range (labels X)) (fun j => ⟨(j,false,false),rfl⟩)
    hwt (restrictFamily B s) (fun j x => (hs j x.val).2) (fun j x => (hs j x.val).1)
    hr.bounded hr.pairs hr.labels
  have hd : f ≤ d := (grow_le H f).trans ((grow_le H a).trans (grow_le H c))
  have hge : n+1 ≤ d := hn.trans hd
  have hg (i) : Cost A (n+1) (sectionGraph B (g i)) d (b^d) := by
    have hf : H a ≤ c := (h.mono (Nat.le_succ a)).trans (grow_query H a)
    exact widen ((hw i).2.enlarge hf (convert_power hb h.mono le_rfl)) hb (grow_le H c)
  obtain ⟨P,hP⟩ := labeled_block hN hc.1 ho (fun i => (hw i).1) he hl hge
    (hB.enlarge hd (power_le hb hd)) hg
  have ht : k ≤ y^d*y^d := hk.trans (Nat.mul_le_mul (hcnt.trans (power_le hy hd)) (power_le hy hd))
  have hm : 2*k+1 ≤ y^e := by
    have hh := expand_product H hy d
    unfold e
    omega
  have hfmt := grow_large H d
  have hdeg := expand_linear H hb d
  have hp' (i) : Cost A (n+1) (P.part i) e (b^e) :=
    (hP i).enlarge (by unfold e; omega) (by unfold e; omega)
  exact ⟨_,hm,P,hp'⟩

theorem Selection.prepare (h : Selection A H) (hb : 2 ≤ b) (hby : b ≤ y)
    (hN : 0 < N) (hc : N ≤ y^f) (hx : ∀ i, Cost A (n+1) (X i) f (b^f))
    (hr : Ready A H b y n d) : Nonempty (BaseData A X b y (iter H f (2+d))) := by
  let a := grow H f
  let c := grow H a
  let g := iter H c d
  have hy := hb.trans hby
  have hac : a ≤ c := grow_le H a
  have hcg : c ≤ g := iter_le H c d
  have hn := h.arity _ _ _ _ (hx ⟨0,hN⟩)
  have hn' : n+1 ≤ a := hn.trans (grow_le H f)
  have hfmt := grow_large H f
  have hdeg := expand_linear H hb f
  have hq j : Cost A (n+1) (labels X j) a (b^a) :=
    (labels_cost hn hx j).enlarge (by unfold a; omega) (by unfold a; omega)
  have hw j : Cost A (n+1) (withZero (X j)) a (b^a) := hq (j,false,false)
  obtain ⟨s,hs⟩ := withZero_finite h.unary hn hx
  have hw' j : Cost A (n+1) (heights (s j)) a (b^a) := by
    rw [heights_eq (fun x => (hs j x).2)]
    exact hw j
  have hpow : (b^f+4)^H (f+1) ≤ y^a :=
    (expand_power hb le_rfl).trans (Nat.pow_le_pow_left hby _)
  have hsize j x : (s j x).card ≤ y^c := by
    have hh := (hs j x).1
    have hp := expand_linear H hy a
    unfold c
    omega
  have hfmt' : a+4*n+12 ≤ c := by have hh := grow_large H a; unfold c; omega
  have hdeg' : 18*b^a+18*n+84 ≤ b^c := by have hh := expand_linear H hb a; unfold c; omega
  have hcost i : Cost A n (tests X s i) c (b^c) :=
    (test_cost hn' hw' hq _).enlarge hfmt' hdeg'
  have hh := hr n le_rfl c
  have hd p : Dense (testSets s (labels X) p) :=
    test_dense hn' hw' hq (fun _ hh' => hh.generic hy (hh'.enlarge hfmt' hdeg')) p
  obtain ⟨hp,hp'⟩ := count_tests H hy hN hc
  obtain ⟨m,hm,P,hP⟩ := hh _ (tests X s) hp (hp'.trans (power_le hy hac)) hcost
  have hreg i (ho : IsOpen (P.part i)) : WallRegularity (P.part i) s (labels X) := by
    refine regularity_of_tests ho hd fun p => ?_
    simpa only [tests,Equiv.symm_apply_apply] using P.compatible i ((Fintype.equivFin _) p)
  rw [iter_append]
  exact ⟨⟨s,fun j x => ⟨(hsize j x).trans (power_le hy hcg),(hs j x).2⟩,
    fun j => widen (hw j) hb (hac.trans hcg),m,hm,P,hP,hreg⟩⟩

theorem Selection.thin_block (h : Selection A H) (hb : 2 ≤ b) (hy : 2 ≤ y)
    (hc : CellShape B) (ho : ¬ IsOpen B) (hB : Cost A n B f (b^f))
    (hN : 0 < N) (hcnt : N ≤ y^f) (hx : ∀ i, Cost A (n+1) (X i) f (b^f))
    (hr : Ready A H b y n d) :
    ∃ m ≤ y^iter H f (1+d+1), ∃ P : StackBlock X B m,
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
  obtain ⟨P,hP⟩ := block_of_chart c Q (widen hB hb hfg) (show k+1 ≤ g by omega) hQ
  have he : iter H f (1+d+1) = grow H g := by rw [iter_next,iter_append]; rfl
  rw [he]
  refine ⟨m,hm.trans (power_le hy (grow_le H g)),P,fun j => ?_⟩
  have hl := grow_large H g
  have hh := expand_linear H hb g
  have hc' : Cost A (n+1) (P.part j) (max (g+1) (g+n+1)) (b^g+b^g+2) := hP j
  exact hc'.enlarge (by omega) (by omega)

theorem Selection.vertical (h : Selection A H) (hb : 2 ≤ b) (hby : b ≤ y)
    (hN : 0 < N) (hc : N ≤ y^f) (hx : ∀ i, Cost A (n+1) (X i) f (b^f))
    (hr : Ready A H b y n d) :
    ∃ m ≤ y^iter H f (2+d+(6+d)+1), ∃ P : StackPartition X m,
      ∀ j, Cost A (n+1) (P.part j) (iter H f (2+d+(6+d)+1)) (b^iter H f (2+d+(6+d)+1)) := by
  let a := iter H f (2+d)
  let g := iter H a (6+d)
  have hy := hb.trans hby
  have hfa : f ≤ a := iter_le H _ _
  have hag : a ≤ g := iter_le H _ _
  obtain ⟨C⟩ := h.prepare hb hby hN hc hx hr
  have hc' : N ≤ y^a := hc.trans (power_le hy hfa)
  let T := C.partition.part
  have hblock (i) : ∃ l ≤ y^g, ∃ P : StackBlock X (T i) l,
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

theorem Selection.next (h : Selection A H) (hb : 2 ≤ b) (hby : b ≤ y)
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
  obtain ⟨L,hL,Z,hZ⟩ := P.refine_cost Q
    (fun j => widen (hP j) hb hag) hQ
  have hh : L ≤ y^g*y^g := hL.trans (Nat.mul_le_mul (hm.trans (power_le hy hag)) hl)
  have hp := expand_product H hy g
  refine ⟨L,by omega,Z,fun j => ?_⟩
  have hz : Cost A (n+1) (Z.part j) (max g (g+1)) (b^g+b^g) := hZ j
  have hfmt := grow_large H g
  have hdeg := expand_linear H hb g
  exact hz.enlarge (by omega) (by omega)

theorem Selection.ready (h : Selection A H) (hb : 2 ≤ b) (hby : b ≤ y) (n : ℕ) :
    Ready A H b y n (depth n) := by
  have hy := hb.trans hby
  induction n with
  | zero =>
    intro k hk f N X _ _ _
    have he : k = 0 := by omega
    subst k
    obtain ⟨P,hP⟩ := start (A := A) X
    exact ⟨1,Nat.one_le_pow _ _ (by omega),P,fun i => (hP i).enlarge (by omega) (by omega)⟩
  | succ n ih =>
    intro k hk f
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact (ih k (by omega) f).mono hb hy (iter_mono H f (depth_mono (Nat.le_succ n)))
    · exact (h.next hb hby ih f).mono hb hy (iter_mono H f (depth_next n))

/-- The count uses the input family size. The format and
degree of each part are independent of that size. -/
theorem Selection.sharp_cells (h : Selection A H) : CellEstimate (Cost A) (total H) (total H) := by
  intro n N F D X hN hX
  have hn : n ≤ F := h.arity _ _ _ _ (hX ⟨0,hN⟩)
  have hr := h.ready (show 2 ≤ D+2 by omega) (show D+2 ≤ N+D+2 by omega) F n hn (F+1)
  have hp (b : ℕ) (hb : 2 ≤ b) : b ≤ b^(F+1) := by
    simpa only [pow_one] using power_le hb (show 1 ≤ F+1 by omega)
  apply hr N X hN (le_trans (by omega) (hp (N+D+2) (by omega)))
  exact fun i => (hX i).enlarge (by omega) (le_trans (by omega) (hp (D+2) (by omega)))

end SharpLN.Extension
