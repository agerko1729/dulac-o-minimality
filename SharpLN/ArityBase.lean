module

public import SharpLN.SharpBlocks
public import SharpLN.ThinBlocks
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Preparing the base for the arity induction (§9.3)

The lower-arity hypothesis both proves the qualitative
density needed by Baire and supplies the quantitative
decomposition of all regularity tests simultaneously.
-/

namespace SharpLN.Presentation.Arity

open LN Filtration Set HeightTest

set_option autoImplicit false

noncomputable section

variable {R : Blocks} {A : Assignment} {H U V : ℕ → ℕ}
variable {n N f g b y d : ℕ} {X : Fin N → Set (RealSpace (n+1))}

def Decomposes (A : Assignment) (b y n f g : ℕ) :=
  ∀ N (S : Fin N → Set (RealSpace n)), 0 < N → N ≤ y^f →
    (∀ i, Cost A n (S i) f (b^f)) →
    ∃ m ≤ y^g, ∃ P : Decomposition S m, ∀ i, Cost A n (P.part i) g (b^g)

def Ready (A : Assignment) (H : ℕ → ℕ) (b y n d : ℕ) :=
  ∀ k ≤ n, ∀ f, Decomposes A b y k f (iter H f d)

theorem widen {k : ℕ} {S : Set (RealSpace k)} (h : Cost A k S f (b^f))
    (hb : 2 ≤ b) (hg : f ≤ g) : Cost A k S g (b^g) := h.enlarge hg (power_le hb hg)

theorem Decomposes.mono {j : ℕ} (h : Decomposes A b y n f g)
    (hb : 2 ≤ b) (hy : 2 ≤ y) (hj : g ≤ j) : Decomposes A b y n f j := by
  intro N S hn hN hS
  obtain ⟨m,hm,P,hP⟩ := h N S hn hN hS
  exact ⟨m,hm.trans (power_le hy hj),P,fun i => widen (hP i) hb hj⟩

theorem Decomposes.generic (h : Decomposes A b y n f g)
    (hy : 2 ≤ y) {Y : Set (RealSpace n)} (hc : Cost A n Y f (b^f)) : Dense (frontier Y)ᶜ := by
  obtain ⟨m,_,P,_⟩ := h 1 (fun _ => Y) (by omega) (Nat.one_le_pow _ _ (by omega)) (fun _ => hc)
  exact frontier_of_decomposition P 0

abbrev InputIndex (N : ℕ) := TestIndex N (Fin N × Bool × Bool)

def tests (X : Fin N → Set (RealSpace (n+1))) (s : Fin N → RealSpace n → Finset ℝ)
    (i : Fin (Fintype.card (InputIndex N))) :=
  testSets s (labels X) ((Fintype.equivFin (InputIndex N)).symm i)

private theorem count_tests (H : ℕ → ℕ) (hy : 2 ≤ y) (hN : 0 < N) (hc : N ≤ y^f) :
    0 < Fintype.card (InputIndex N) ∧ Fintype.card (InputIndex N) ≤ y^grow H f := by
  have he : Fintype.card (InputIndex N) = N + 9*(N*N) := by
    simp only [InputIndex, test_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [he]
  have h₁ := Nat.mul_le_mul hc hc
  have h₂ : N ≤ N*N := Nat.le_mul_of_pos_right _ hN
  have h₃ := expand_product H hy f
  omega

/-- Everything about the base and the input families
needed in the open and thin cases. -/
structure BaseData (A : Assignment) (X : Fin N → Set (RealSpace (n+1))) (b y g : ℕ) where
  s : Fin N → RealSpace n → Finset ℝ
  fibers : ∀ j x, (s j x).card ≤ y^g ∧ fiber (withZero (X j)) x = (s j x : Set ℝ)
  inputs : ∀ j, Cost A (n+1) (withZero (X j)) g (b^g)
  m : ℕ
  count : m ≤ y^g
  partition : Decomposition (tests X s) m
  cost : ∀ i, Cost A n (partition.part i) g (b^g)
  regular : ∀ i, IsOpen (partition.part i) → WallRegularity (partition.part i) s (labels X)

theorem Control.prepare (h : Control A R H U V) (hb : 2 ≤ b) (hby : b ≤ y)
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

end

end SharpLN.Presentation.Arity
