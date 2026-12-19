module

public import PeriodDiagram.PrismSeed
public import PeriodCycles.Affine

@[expose] public section

/-!
# Affine coordinates of the prism simplices

All the precompositions in the homotopy are affine
in the barycentric coordinates of their source.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

local notation "I" => unitInterval

namespace SharpPeriods.Diagram.Prism

variable {n p : ℕ}

def Linear (f : Delta p → ℝ) : Prop := ∃ v, ∀ x, f x = affine v x

theorem Linear.const (z : ℝ) : Linear (fun _ : Delta p => z) := by
  refine ⟨fun _ => z,fun x => ?_⟩
  simp [affine_apply,← Finset.sum_mul]

theorem Linear.weight (i : Fin (p+1)) : Linear (fun x : Delta p => x.weights i) := by
  refine ⟨fun j => if j = i then 1 else 0,fun x => ?_⟩
  simp [affine_apply,mul_ite]

theorem Linear.cone {X : Type} [TopologicalSpace X] [Segments X] (f : X → ℝ)
    (he : ∀ t x y, f (line t x y) = line t (f x) (f y)) {σ : Simp X p}
    (h : Linear (fun x => f (σ x))) (v : X) : Linear (fun x => f (Cycles.Chains.cone v σ x)) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨Fin.cons (f v) w,fun z => ?_⟩
  obtain ⟨t,y,rfl⟩ := join_surj z
  change f (Cycles.Chains.cone v σ (join t y)) = _
  rw [cone_join,he,show f (σ y) = _ from hw y,affine_join]

structure Flat (σ : Simp (Body n) p) : Prop where
  time : Linear (fun x => (σ x).1.val)
  space : ∀ j, Linear (fun x => (σ x).2.weights j)

theorem Flat.endMap (n : ℕ) (t : I) : Flat (Prism.endMap (Delta n) t) :=
  ⟨Linear.const t.val,Linear.weight⟩

theorem Flat.side {σ : Simp (Body n) p} (h : Flat σ) (i : Fin (n+2)) : Flat ((tower (front i)).comp σ) := by
  refine ⟨h.time,fun j => ?_⟩
  change Linear (fun x => (front i (σ x).2).weights j)
  refine Fin.succAboveCases i ?_ (fun t => ?_) j
  · simp only [front_self]; exact Linear.const 0
  · simp only [front_other]; exact h.space _

theorem Flat.cone {σ : Simp (Body n) p} (h : Flat σ) (v : Body n) : Flat (Cycles.Chains.cone v σ) := by
  refine ⟨Linear.cone (fun y : Body n => y.1.val) (fun _ _ _ => rfl) h.time v,fun j => ?_⟩
  exact Linear.cone (fun y : Body n => y.2.weights j)
    (fun t a b => simplex_line t a.2 b.2 j) (h.space j) v

end SharpPeriods.Diagram.Prism

end

/-!
## Number of simplices in the prism

At each degree the construction adds two ends and
one copy of the preceding chain on each face.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

local notation "I" => unitInterval

namespace SharpPeriods.Diagram.Prism

variable {n p k b : ℕ}

def regular (n p : ℕ) : Set (Simp (Body n) p) := {σ | Flat σ}

theorem end_count (n : ℕ) (t : I) : Limited (regular n n) 1 (endChain n t) :=
  Limited.atom (Flat.endMap n t)

theorem sides_count {z : Chain (Body n) p} (h : Limited (regular n p) b z) :
    Limited (regular (n+1) p) ((n+2)*b) (sides n p z) := by
  rw [sides_apply]
  apply Limited.indexed
  intro i
  exact (h.push _ (fun _ hσ => Flat.side hσ i)).smul (sign i)

theorem cone_count {z : Chain (Body n) p} (h : Limited (regular n p) b z) (v : Body n) :
    Limited (regular n (p+1)) b (coning v p z) :=
  h.push _ fun _ hσ => Flat.cone hσ v

theorem seed_count (n k : ℕ) (h : n ≤ k) : Limited (regular n (n+1)) ((k+4)^(n+1)) (seed n) := by
  induction n with
  | zero =>
    rw [seed]
    exact (cone_count ((end_count 0 1).sub (end_count 0 0)) _).widen (by simp)
  | succ n ih =>
    rw [seed]
    have hs := sides_count (ih (by omega))
    have he := (end_count (n+1) 1).sub (end_count (n+1) 0)
    apply (cone_count (he.sub hs) _).widen
    rw [show (k+4)^(n+1+1) = (k+4)*(k+4)^(n+1) from pow_succ' ..]
    have hp : 1 ≤ (k+4)^(n+1) := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 2*(k+4)^(n+1) + (n+2)*(k+4)^(n+1) := by omega
      _ = (2+(n+2))*(k+4)^(n+1) := (Nat.add_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def price (k : ℕ) := (k+4)^(k+1)

theorem priced (h : n ≤ k) : Limited (regular n (n+1)) (price k) (seed n) :=
  (seed_count _ _ h).widen (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h))

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (H : C(I × X,Y))
    {P : Set (Simp X n)} {Q : Set (Simp Y (n+1))}

theorem transport_count (hn : n ≤ k) {z : Chain X n} (hz : Limited P b z)
    (hg : ∀ σ ∈ P, ∀ τ : Simp (Body n) (n+1), Flat τ → (H.comp (tower σ)).comp τ ∈ Q) :
    Limited Q (b*price k) (prism H n z) := by
  apply hz.apply
  intro σ hσ
  rw [prism,carry_atom]
  exact (priced hn).push _ (hg σ hσ)

end SharpPeriods.Diagram.Prism