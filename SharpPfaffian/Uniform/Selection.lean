module

public import SharpPfaffian.Uniform.Scale
public import SharpPfaffian.Extension.Walls

@[expose] public section

/-!
# Separated costs for component selection

First use the qualitative wall construction. Each individual graph
is then a component selection of one contributing input, so its
format depends only on the selection format of that input.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity Presentation.HeightTest

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {H U : ℕ → ℕ} {n k N M F D : ℕ} {B : Set (RealSpace n)}

structure Selection (A : Assignment) (U H : ℕ → ℕ) : Prop where
  monoU : Monotone U
  monoH : Monotone H
  arity : ∀ n X F D, Cost A n X F D → n ≤ F
  unary : ∀ X (F D : ℕ), Cost A 1 X F D → b₀ X ≤ (↑((D+2)^H F) : ℕ∞)
  select : ∀ n X Y F D, Cost A n X F D → ComponentSelection X Y →
    Extension.Expressible A Y → Cost A n Y (U F) ((D+2)^H F)

theorem Selection.qualitative (h : Selection A U H) : Extension.Selection A (fun f => U f + H f) := by
  refine ⟨fun _ _ hh => Nat.add_le_add (h.monoU hh) (h.monoH hh),h.arity,?_,?_⟩
  · intro X F D hx
    exact (h.unary _ _ _ hx).trans (Nat.cast_le.mpr (power_le (by omega) (Nat.le_add_left _ _)))
  · intro n X Y F D hx hy he
    exact (h.select _ _ _ _ _ hx hy he).enlarge (Nat.le_add_right _ _)
      (power_le (by omega) (Nat.le_add_left _ _))

theorem selection_power {b f d e : ℕ} (hh : Monotone H) (hb : 2 ≤ b)
    (U : ℕ → ℕ) (hd : d ≤ size H b f+4) (he : e ≤ H (f+1)) : d^e ≤ size H b (grow U f) := by
  have hm := (degree_major hh).bounds (f+1)
  have hp : e ≤ degreeMajor H (f+1) := by omega
  exact (Nat.pow_le_pow_left hd _).trans
    ((expand_power (radix_large hb H f) hp).trans (absorb hh hb U f))

theorem Selection.ordered_walls (ctrl : Selection A U H) (hN : 0 < N)
    (hB : IsConnected B) (W : Fin N → Set (RealSpace (n+1)))
    (Q : Set (Set (RealSpace (n+1)))) (hQ : ∀ i, W i ∈ Q)
    (hw : ∀ i, Cost A (n+1) (onBase B (W i)) F D)
    (s : Fin N → B → Finset ℝ)
    (hs : ∀ i x, fiber (W i) x.val = (s i x : Set ℝ))
    (hsz : ∀ i x, (s i x).card ≤ M)
    (hb : ∀ x i, locallyBoundedHeight (s i) x)
    (hr : ∀ x i j, RegularHeight (pairHeights s i j) x)
    (hl : ∀ x i T, T ∈ Q → RegularHeight (labeled (s i) (baseLabel B T)) x ∧
      RegularHeight (labeled (s i) (baseLabel B T)ᶜ) x) :
    ∃ k ≤ N*M, ∃ f : Fin k → RealSpace n → ℝ,
      (∀ x ∈ B, StrictMono (fun i => f i x)) ∧ walls B f = ⋃ j, onBase B (W j) ∧
      (∀ i, ContinuousOn (f i) B ∧ Cost A (n+1) (sectionGraph B (f i))
        (U F) ((D+2)^H F)) ∧
      ∀ i T, T ∈ Q → sectionGraph B (f i) ⊆ T ∨ Disjoint (sectionGraph B (f i)) T := by
  obtain ⟨k,hk,f,ho,ht,hc,hql⟩ :=
    ctrl.qualitative.ordered_walls hN hB W Q hQ hw s hs hsz hb hr hl
  obtain ⟨a,ha⟩ := hB.1
  refine ⟨k,hk,f,ho,ht,fun i => ⟨(hc i).1,?_⟩,hql⟩
  have ha' : Fin.snoc a (f i a) ∈ sectionGraph B (f i) := by simp [sectionGraph,ha]
  have hm : Fin.snoc a (f i a) ∈ walls B f := mem_iUnion_of_mem i ha'
  rw [ht] at hm
  obtain ⟨j,_,hj⟩ := mem_iUnion.mp hm
  have hi := (hql i _ (hQ j)).resolve_right (fun hn => Set.disjoint_left.mp hn ha' hj)
  apply ctrl.select _ _ _ _ _ (hw j) _ ⟨_,_,(hc i).2⟩
  exact wall_selection (fun i => (hc i).1) (fun x hx => (ho x hx).injective) i
    (fun _ hh => ⟨hh.1, hi hh⟩)
    (ht.symm ▸ subset_iUnion (fun i => onBase B (W i)) j)

end

end SharpLN.Uniform
