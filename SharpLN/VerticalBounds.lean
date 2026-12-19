module

public import SharpLN.CellRefinement
public import SharpLN.PresentationCosts
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Aligning all lower projections with effective costs (§9.3)

It suffices to construct partitions by individual vertical pieces
without imposing any cylindrical condition on their bases. A second
induction aligns the bases. The cardinality budget grows in terms
of the family size, while the individual degree budget uses only
the degree and the format.
-/

namespace SharpLN.Filtration

open LN Set Presentation

set_option autoImplicit false

noncomputable section

/-- Separately controlled vertical pieces over possibly different and
overlapping bases. The bases need not themselves be cells. -/
def VerticalBounds (A : Assignment) (E U : ℕ → ℕ) : Prop :=
  ∀ n N F D (X : Fin N → Set (RealSpace (n+1))), 0 < N → (∀ i, A (n+1) (X i) F D) →
    ∃ m ≤ (N+D+2)^E F, ∃ P : VerticalPartition X m,
      ∀ i, A (n+1) (P.part i) (U F) ((D+2)^E F)

namespace VerticalBounds

variable {A : Assignment} {E U : ℕ → ℕ}

private theorem start {N : ℕ} (X : Fin N → Set (RealSpace 0)) :
    ∃ P : Decomposition X 1, ∀ i, Cost A 0 (P.part i) 0 0 := by
  let p (_ : Fin 1) := (univ : Set (RealSpace 0))
  have hcompat (i : Fin 1) (j : Fin N) : p i ⊆ X j ∨ Disjoint (p i) (X j) := by
    rcases (X j).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact Or.inr (by rw [he]; simp)
    · exact Or.inl (fun y _ => Subsingleton.elim x y ▸ hx)
  let P : Decomposition X 1 :=
    ⟨p, fun _ => .start, fun _ => isConnected_univ, fun x => ⟨0, mem_univ x⟩,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ _ _ _ => Or.inl rfl, hcompat⟩
  refine ⟨P, fun i => ?_⟩
  have he : P.part i = zeros (0 : MvPolynomial (Fin 0) ℝ) := by ext; simp [P, p, zeros]
  rw [he]
  simpa using Cost.poly (A := A) (0 : MvPolynomial (Fin 0) ℝ)

def layers (U E : ℕ → ℕ) (F i : ℕ) : ℕ × ℕ :=
  budget (fun k => U k+1) (fun k => E k+1) F i

theorem layers_mono (F : ℕ) : Monotone (layers U E F) :=
  budget_mono_depth _ _ F

private theorem layers_next (F i : ℕ) :
    let a := layers U E F i
    let b := layers U E F (i+1)
    a.1+1 ≤ b.1 ∧ U a.1 ≤ b.1 ∧
    (a.2+2)*E a.1 ≤ b.2 ∧ a.2+a.2+1 ≤ b.2 := by
  let a := layers U E F i
  change a.1+1 ≤ a.1 + (U a.1+1) ∧ U a.1 ≤ a.1 + (U a.1+1) ∧
    (a.2+2)*E a.1 ≤ (a.2+2)*(E a.1+1+1) ∧ a.2+a.2+1 ≤ (a.2+2)*(E a.1+1+1)
  refine ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), ?_⟩
  exact le_trans (by omega) (Nat.mul_le_mul_left _ (show 2 ≤ E a.1+1+1 by omega))

private theorem scale {a Y N d : ℕ} (hY : 2 ≤ Y) (hn : N ≤ Y^a) (hd : d ≤ Y^a) :
    N + d + 2 ≤ Y^(a+2) := by
  have hp : 1 ≤ Y^a := Nat.one_le_pow _ _ (by omega)
  have hr : 4 ≤ Y^2 := by nlinarith
  rw [pow_add]
  exact le_trans (by omega) (Nat.mul_le_mul_left _ hr)

private theorem double_degree {a Y : ℕ} (hY : 2 ≤ Y) :
    Y^a + Y^a ≤ Y^(a+a+1) := by
  rw [← mul_two, pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hY

private theorem align (vh : VerticalBounds (Cost A) E U)
    (hdef : ∀ n X F D, Cost A n X F D → Definable X)
    (F B Y : ℕ) (hb : 2 ≤ B) (hy : B ≤ Y) (n i N : ℕ)
    (X : Fin N → Set (RealSpace n)) (hn : 0 < N) (hN : N ≤ Y^(layers U E F i).2)
    (hX : ∀ j, Cost A n (X j) (layers U E F i).1 (B^(layers U E F i).2)) :
    ∃ m ≤ Y^(layers U E F (i+2*n)).2, ∃ C : Decomposition X m,
      ∀ j, Cost A n (C.part j) (layers U E F (i+2*n)).1 (B^(layers U E F (i+2*n)).2) := by
  have hY : 2 ≤ Y := hb.trans hy
  induction n generalizing i N with
  | zero =>
    obtain ⟨P, hp⟩ := start (A := A) X
    exact ⟨1, Nat.one_le_pow _ _ (by omega), P, fun j => (hp j).enlarge (by omega) (by omega)⟩
  | succ n ih =>
    let a := layers U E F i
    let b := layers U E F (i+1)
    let c := layers U E F (i+1+2*n)
    let d := layers U E F (i+2*(n+1))
    have hbc : b ≤ c := layers_mono F (by omega)
    have hnext := layers_next (U := U) (E := E) F i
    have hl : U a.1 ≤ b.1 := hnext.2.1
    have hr : (a.2+2)*E a.1 ≤ b.2 := hnext.2.2.1
    have hnext' := layers_next (U := U) (E := E) F (i+1+2*n)
    rw [show i+1+2*n+1 = i+2*(n+1) by omega] at hnext'
    have hl' : c.1+1 ≤ d.1 := hnext'.1
    have hr' : c.2+c.2+1 ≤ d.2 := hnext'.2.2.2
    obtain ⟨M, hm, P, hp⟩ := vh n N a.1 (B^a.2) X hn hX
    have hM : M ≤ Y^b.2 := calc
      _ ≤ (N+B^a.2+2)^E a.1 := hm
      _ ≤ Y^((a.2+2)*E a.1) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (scale hY hN (Nat.pow_le_pow_left hy _)) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hr
    have hcost : (B^a.2+2)^E a.1 ≤ B^b.2 := calc
      _ ≤ B^((a.2+2)*E a.1) := by
        rw [pow_mul]
        apply Nat.pow_le_pow_left
        simpa only [zero_add] using scale hb (Nat.zero_le (B^a.2)) le_rfl
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hr
    have hP (j : Fin M) : Cost A (n+1) (P.part j) b.1 (B^b.2) := (hp j).enlarge hl hcost
    obtain ⟨j, _⟩ := P.covers 0
    obtain ⟨L, hL, Q, hQ⟩ := ih (i+1) M P.bases (by have := j.isLt; omega) hM
      (fun j => (hP j).project)
    obtain ⟨m, hm, C, hC⟩ := P.refine_cost Q (fun j => hdef _ _ _ _ (hQ j)) hP hQ
    have hcount : M*L ≤ Y^d.2 := calc
      _ ≤ Y^c.2 * Y^c.2 :=
        Nat.mul_le_mul (hM.trans (Nat.pow_le_pow_right (by omega) hbc.2)) hL
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hdegree : B^b.2+B^c.2 ≤ B^d.2 :=
      ((Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hbc.2) _).trans
        (double_degree hb)).trans (Nat.pow_le_pow_right (by omega) hr')
    have hformat : max b.1 (c.1+1) ≤ d.1 := max_le (hbc.1.trans (le_trans (by omega) hl')) hl'
    exact ⟨m, hm.trans hcount, C, fun j => (hC j).enlarge hformat hdegree⟩

/-- Iterate twice per coordinate, once for the vertical partition
and once for the common refinement. -/
def finalLayers (U E : ℕ → ℕ) (F : ℕ) := layers U E F (2*F)

theorem finalLayers_primrec (hu : Primrec U) (he : Primrec E) : Primrec (finalLayers U E) :=
  (budget_primrec (Primrec.succ.comp hu) (Primrec.succ.comp he)).comp
    .id (Primrec.nat_mul.comp (.const 2) .id)

theorem finalLayers_mono (hu : Monotone U) (he : Monotone E) : Monotone (finalLayers U E) := by
  intro F G hfg
  have h₁ : Monotone (fun F => U F+1) := fun _ _ h => Nat.succ_le_succ (hu h)
  have h₂ : Monotone (fun F => E F+1) := fun _ _ h => Nat.succ_le_succ (he h)
  exact (budget_mono_format h₁ h₂ (2*F) hfg).trans (layers_mono G (by omega))

theorem cellBounds (vh : VerticalBounds (Cost A) E U)
    (hdef : ∀ n X F D, Cost A n X F D → Definable X)
    (harity : ∀ n X F D, A n X F D → n ≤ F) :
    CellBounds (Cost A) (fun F => (finalLayers U E F).2) (fun F => (finalLayers U E F).1) := by
  intro n N F D X hn hX
  have hn' := arity_le harity (hX ⟨0, hn⟩)
  have hl (i : ℕ) (hi : 0 < i) : i ≤ i^(layers U E F 0).2 := by
    have hh := Nat.pow_le_pow_right hi (show 1 ≤ E F+1 by omega)
    change i ≤ i^(E F+1)
    simpa only [pow_one] using hh
  obtain ⟨m, hm, C, hC⟩ := align vh hdef F (D+2) (N+D+2) (by omega) (by omega) n 0 N X hn
    (le_trans (by omega) (hl (N+D+2) (by omega)))
    (fun j => (hX j).enlarge (budget_format_le _ _ _ _) (le_trans (by omega) (hl (D+2) (by omega))))
  have he := layers_mono (U := U) (E := E) F (show 0+2*n ≤ 2*F by omega)
  exact ⟨m, hm.trans (Nat.pow_le_pow_right (by omega) he.2), C,
    fun j => (hC j).enlarge he.1 (Nat.pow_le_pow_right (by omega) he.2)⟩

end VerticalBounds

end

end SharpLN.Filtration
