module

public import SharpPfaffian.Uniform.Selection
public import SharpPfaffian.Extension.Cells
import all SharpLN.ArityBase

@[expose] public section

/-!
# Two independent bases in the sharp cell induction

The source rate may change both exponents. The family size
affects only the count, and neither exponent changes the format.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity Presentation.HeightTest Extension

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {U H : ℕ → ℕ} {n N f g b y d : ℕ}
variable {X : Fin N → Set (RealSpace (n+1))} {B : Set (RealSpace n)}
variable {s : Fin N → RealSpace n → Finset ℝ}

def Decomposes (A : Assignment) (H : ℕ → ℕ) (b y n f g : ℕ) : Prop :=
  ∀ N (S : Fin N → Set (RealSpace n)), 0 < N → N ≤ size H y f →
    (∀ i, Cost A n (S i) f (size H b f)) →
    ∃ m ≤ size H y g, ∃ P : Partition S m, ∀ i, Cost A n (P.part i) g (size H b g)

def CellReady (A : Assignment) (U H : ℕ → ℕ) (b y n d : ℕ) : Prop :=
  ∀ k ≤ n, ∀ f, Decomposes A H b y k f (iter U f d)

abbrev CellData (A : Assignment) (X : Fin N → Set (RealSpace (n+1)))
    (H : ℕ → ℕ) (b y g : ℕ) :=
  Extension.BaseData A X (radix H b g) (radix H y g) g

theorem size_one (hb : 2 ≤ b) (H : ℕ → ℕ) (f : ℕ) : 1 ≤ size H b f :=
  Nat.one_le_pow _ _ (by have := radix_large hb H f; omega)

theorem increase (hh : Monotone H) {Y : Set (RealSpace n)}
    (p : Cost A n Y f (size H b f)) (hb : 2 ≤ b) (hg : f ≤ g) :
    Cost A n Y g (size H b g) :=
  p.enlarge hg (size_mono hh hb hg)

theorem Decomposes.mono {j : ℕ} (h : Decomposes A H b y n f g) (hh : Monotone H)
    (hb : 2 ≤ b) (hy : 2 ≤ y) (hj : g ≤ j) : Decomposes A H b y n f j := by
  intro N S hn hN hS
  obtain ⟨m,hm,P,hP⟩ := h N S hn hN hS
  exact ⟨m,hm.trans (size_mono hh hy hj),P,fun i => increase hh (hP i) hb hj⟩

theorem Decomposes.generic (h : Decomposes A H b y n f g)
    (hy : 2 ≤ y) {Y : Set (RealSpace n)} (hc : Cost A n Y f (size H b f)) :
    Dense (frontier Y)ᶜ := by
  obtain ⟨m,_,P,_⟩ := h 1 (fun _ => Y) (by omega) (size_one hy H f) (fun _ => hc)
  exact Extension.frontier_of_decomposition P 0

theorem Selection.open_block (h : Selection A U H)
    (hb : 2 ≤ b) (hy : 2 ≤ y) (hN : 0 < N) (hcnt : N ≤ size H y f)
    (hc : IsConnected B) (hr : WallRegularity B s (labels X))
    (hs : ∀ j x, (s j x).card ≤ size H y f ∧ fiber (withZero (X j)) x = (s j x : Set ℝ))
    (hB : Cost A n B f (size H b f)) (hW : ∀ j, Cost A (n+1) (withZero (X j)) f (size H b f)) :
    ∃ m ≤ size H y (iter U f 4), ∃ P : StackBlock X B m,
      ∀ j, Cost A (n+1) (P.part j) (iter U f 4) (size H b (iter U f 4)) := by
  let a := grow U f
  let c := grow U a
  let d := grow U c
  let e := grow U d
  have ha := grow_large U f
  have hp := linear h.monoH hb U f
  have hn := h.arity _ _ _ _ (hW ⟨0,hN⟩)
  have hwt (j) : Cost A (n+1) (onBase B (withZero (X j))) a (size H b a) :=
    (hB.last.inter (hW j)).enlarge (by unfold a; omega) (by unfold a; omega)
  obtain ⟨k,hk,g,ho,he,hw,hl⟩ := h.ordered_walls hN hc
    (fun j => withZero (X j)) (range (labels X)) (fun j => ⟨(j,false,false),rfl⟩)
    hwt (restrictFamily B s) (fun j x => (hs j x.val).2) (fun j x => (hs j x.val).1)
    hr.bounded hr.pairs hr.labels
  have hd : f ≤ d := (grow_le U f).trans ((grow_le U a).trans (grow_le U c))
  have hge : n+1 ≤ d := hn.trans hd
  have hg (i) : Cost A (n+1) (sectionGraph B (g i)) d (size H b d) := by
    have hf : U a ≤ c := (h.monoU (Nat.le_succ a)).trans (grow_query U a)
    have hd' : (size H b a+2)^H a ≤ size H b c :=
      selection_power h.monoH hb U (by omega) (h.monoH (Nat.le_succ a))
    exact increase h.monoH ((hw i).2.enlarge hf hd') hb (grow_le U c)
  obtain ⟨P,hP⟩ := Extension.labeled_block hN hc.1 ho (fun i => (hw i).1) he hl hge
    (hB.enlarge hd (size_mono h.monoH hb hd)) hg
  have ht : k ≤ size H y d*size H y d :=
    hk.trans (Nat.mul_le_mul (hcnt.trans (size_mono h.monoH hy hd)) (size_mono h.monoH hy hd))
  have hm : 2*k+1 ≤ size H y e := by
    have hh := square h.monoH hy U d
    unfold e
    omega
  have hfmt := grow_large U d
  have hdeg := linear h.monoH hb U d
  have hp' (i) : Cost A (n+1) (P.part i) e (size H b e) :=
    (hP i).enlarge (by unfold e; omega) (by unfold e; omega)
  exact ⟨_,hm,P,hp'⟩

theorem Selection.prepare (h : Selection A U H) (hb : 2 ≤ b) (hby : b ≤ y)
    (hN : 0 < N) (hc : N ≤ size H y f) (hx : ∀ i, Cost A (n+1) (X i) f (size H b f))
    (hr : CellReady A U H b y n d) : Nonempty (CellData A X H b y (iter U f (2+d))) := by
  let a := grow U f
  let c := grow U a
  let g := iter U c d
  have hy := hb.trans hby
  have hac : a ≤ c := grow_le U a
  have hcg : c ≤ g := iter_le U c d
  have hn := h.arity _ _ _ _ (hx ⟨0,hN⟩)
  have hn' : n+1 ≤ a := hn.trans (grow_le U f)
  have hfmt := grow_large U f
  have hdeg := linear h.monoH hb U f
  have hq j : Cost A (n+1) (labels X j) a (size H b a) :=
    (labels_cost hn hx j).enlarge (by unfold a; omega) (by unfold a; omega)
  have hw j : Cost A (n+1) (withZero (X j)) a (size H b a) := hq (j,false,false)
  obtain ⟨s,hs⟩ := withZero_finite h.unary hn hx
  have hw' j : Cost A (n+1) (heights (s j)) a (size H b a) := by
    rw [heights_eq (fun x => (hs j x).2)]
    exact hw j
  have hpow : (size H b f+4)^H (f+1) ≤ size H y a :=
    (selection_power h.monoH hb U le_rfl le_rfl).trans (size_base H hby _)
  have hsize j x : (s j x).card ≤ size H y c := by
    have hh := (hs j x).1
    have hp := linear h.monoH hy U a
    unfold c
    omega
  have hfmt' : a+4*n+12 ≤ c := by have hh := grow_large U a; unfold c; omega
  have hdeg' : 18*size H b a+18*n+84 ≤ size H b c := by have hh := linear h.monoH hb U a; unfold c; omega
  have hcost i : Cost A n (tests X s i) c (size H b c) :=
    (test_cost hn' hw' hq _).enlarge hfmt' hdeg'
  have hh := hr n le_rfl c
  have hd p : Dense (testSets s (labels X) p) :=
    test_dense hn' hw' hq (fun _ hh' => hh.generic hy (hh'.enlarge hfmt' hdeg')) p
  obtain ⟨hp,hp₀⟩ := count_tests U (radix_large hy H f) hN hc
  have hp' : Fintype.card (InputIndex N) ≤ size H y a :=
    hp₀.trans (Nat.pow_le_pow_left (radix_mono h.monoH hy (grow_le U f)) _)
  obtain ⟨m,hm,P,hP⟩ := hh _ (tests X s) hp (hp'.trans (size_mono h.monoH hy hac)) hcost
  have hreg i (ho : IsOpen (P.part i)) : WallRegularity (P.part i) s (labels X) := by
    refine regularity_of_tests ho hd fun p => ?_
    simpa only [tests,Equiv.symm_apply_apply] using P.compatible i ((Fintype.equivFin _) p)
  rw [iter_append]
  exact ⟨⟨s,fun j x => ⟨(hsize j x).trans (size_mono h.monoH hy hcg),(hs j x).2⟩,
    fun j => increase h.monoH (hw j) hb (hac.trans hcg),m,hm,P,hP,hreg⟩⟩

theorem Selection.thin_block (h : Selection A U H) (hb : 2 ≤ b) (hy : 2 ≤ y)
    (hc : CellShape B) (ho : ¬ IsOpen B) (hB : Cost A n B f (size H b f))
    (hN : 0 < N) (hcnt : N ≤ size H y f) (hx : ∀ i, Cost A (n+1) (X i) f (size H b f))
    (hr : CellReady A U H b y n d) :
    ∃ m ≤ size H y (iter U f (1+d+1)), ∃ P : StackBlock X B m,
      ∀ j, Cost A (n+1) (P.part j) (iter U f (1+d+1)) (size H b (iter U f (1+d+1))) := by
  obtain ⟨k,hk,⟨c⟩⟩ := thin_chart hc ho
  let a := grow U f
  let g := iter U a d
  have hn := h.arity _ _ _ _ (hx ⟨0,hN⟩)
  have hfa : f ≤ a := grow_le U f
  have hfg : f ≤ g := hfa.trans (iter_le U a d)
  have hp (i) : Cost A (k+1) (c.projected X i) a (size H b a) := by
    have hl := grow_large U f
    have hh := linear h.monoH hb U f
    exact (c.projected_cost hB hn hx i).enlarge (by unfold a; omega) (by unfold a; omega)
  obtain ⟨m,hm,Q,hQ⟩ := hr (k+1) (by omega) a N (c.projected X) hN
    (hcnt.trans (size_mono h.monoH hy hfa)) hp
  obtain ⟨P,hP⟩ := Extension.block_of_chart c Q (increase h.monoH hB hb hfg) (show k+1 ≤ g by omega) hQ
  have he : iter U f (1+d+1) = grow U g := by rw [iter_next,iter_append]; rfl
  rw [he]
  refine ⟨m,hm.trans (size_mono h.monoH hy (grow_le U g)),P,fun j => ?_⟩
  have hl := grow_large U g
  have hh := linear h.monoH hb U g
  have hc' : Cost A (n+1) (P.part j) (max (g+1) (g+n+1)) (size H b g+size H b g+2) := hP j
  exact hc'.enlarge (by omega) (by omega)

end

end SharpLN.Uniform
