module

public import PeriodCycles.Natural

@[expose] public section

/-!
# The chain maps of a finite de Rham diagram

Each arrow goes down by one column. Its coefficient
is a complex scalar, which includes the rational
coefficients in a de Rham presentation. Cancellation
is an identity of formal sums of continuous maps.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram

structure Shape where
  count : ℕ
  level : Fin count → ℕ
  edges : Fin count → Fin count → ℕ
  weight : ∀ i j, Fin (edges i j) → ℂ
  order : ∀ i j, Fin (edges i j) → level j = level i + 1

abbrev Shape.Node (G : Shape) := Fin G.count

abbrev Shape.Edge (G : Shape) (i j : G.Node) := Fin (G.edges i j)

def Shape.sign (G : Shape) (i : G.Node) : ℂ := (-1)^(G.level i)

theorem Shape.sign_sq (G : Shape) (i : G.Node) : G.sign i * G.sign i = 1 := by
  rw [sign,← mul_pow]
  simp

theorem Shape.sign_step (G : Shape) {i j : G.Node} (e : G.Edge i j) : G.sign j = -G.sign i := by
  simp [sign,G.order i j e,pow_succ]

structure System (G : Shape) where
  X : G.Node → TopCat.{0}
  map : ∀ i j, G.Edge i j → C(X j,X i)

namespace System

variable {G : Shape} (D : System G)

def Cancel : Prop := ∀ i j, ∑ t, ∑ e : G.Edge i t, ∑ f : G.Edge t j,
    (G.weight i t e * G.weight t j f) • atom ((D.map i t e).comp (D.map t j f)) = 0

def edge (i j : G.Node) (n : ℕ) : Chain (D.X j) n →ₗ[ℂ] Chain (D.X i) n :=
  ∑ e, G.weight i j e • mapping (D.map i j e) n

theorem edge_apply (i j : G.Node) (n : ℕ) (z : Chain (D.X j) n) :
    D.edge i j n z = ∑ e, G.weight i j e • mapping (D.map i j e) n z := by simp [edge]

theorem edge_zero {i j : G.Node} (h : G.level j ≠ G.level i+1) (n : ℕ) : D.edge i j n = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  exact (h (G.order i j e)).elim

theorem edge_boundary (i j : G.Node) (n : ℕ) (z : Chain (D.X j) (n+1)) :
    boundary _ n (D.edge i j (n+1) z) = D.edge i j n (boundary _ n z) := by
  simp only [edge_apply,map_sum,map_smul,boundary_mapping]

theorem edge_anticommute (i j : G.Node) (n : ℕ) (z : Chain (D.X j) n) :
    D.edge i j n (G.sign j • z) = -(G.sign i • D.edge i j n z) := by
  by_cases h : G.level j = G.level i + 1
  · rw [map_smul,show G.sign j = -G.sign i by simp [Shape.sign,h,pow_succ],neg_smul]
  · simp [D.edge_zero h]

theorem through (h : D.Cancel) (i j : G.Node) (n : ℕ) (z : Chain (D.X j) n) :
    ∑ t, D.edge i t n (D.edge t j n z) = 0 := by
  let F := extend (fun f : C(D.X j,D.X i) => mapping f n z)
  have he := congrArg F (h i j)
  simp only [map_sum,map_smul,F,extend_atom,map_zero,mapping_comp] at he
  rw [← he]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [edge_apply]
  simp only [edge_apply,map_sum,map_smul,Finset.smul_sum,smul_smul]

end System

end SharpPeriods.Diagram

end

/-!
## The total differential

A chain is indexed by simplex dimension and node.
Homogeneity forces only one simplex dimension per node,
and excludes columns above the total degree. Boundaries
in degree zero can therefore receive arrows from column one.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G)

abbrev Layer (n : ℕ) := ∀ i, Chain (D.X i) n

abbrev Total := ∀ n, D.Layer n

def vert (n : ℕ) : D.Layer (n+1) →ₗ[ℂ] D.Layer n where
  toFun z i := G.sign i • boundary _ n (z i)
  map_add' _ _ := by funext i; simp [smul_add]
  map_smul' _ _ := by funext i; simp [smul_smul,mul_comm]

def horiz (n : ℕ) : D.Layer n →ₗ[ℂ] D.Layer n where
  toFun z i := ∑ j, D.edge i j n (z j)
  map_add' _ _ := by funext i; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by funext i; simp [Finset.smul_sum]

theorem vert_apply (n : ℕ) (z : D.Layer (n+1)) (i) : D.vert n z i = G.sign i • boundary _ n (z i) := rfl

theorem horiz_apply (n : ℕ) (z : D.Layer n) (i) : D.horiz n z i = ∑ j, D.edge i j n (z j) := rfl

theorem vert_sq (n : ℕ) (z : D.Layer (n+2)) : D.vert n (D.vert (n+1) z) = 0 := by
  funext i
  simp [vert_apply]

theorem horiz_sq (h : D.Cancel) (n : ℕ) (z : D.Layer n) : D.horiz n (D.horiz n z) = 0 := by
  funext i
  simp only [horiz_apply,map_sum,Pi.zero_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => D.through h i j n (z j)

theorem anticommute (n : ℕ) (z : D.Layer (n+1)) :
    D.horiz n (D.vert n z) = -D.vert n (D.horiz (n+1) z) := by
  funext i
  simp only [Pi.neg_apply,horiz_apply,vert_apply,map_sum,edge_boundary,edge_anticommute,
    Finset.smul_sum,Finset.sum_neg_distrib]

def diff : D.Total →ₗ[ℂ] D.Total where
  toFun z n := D.vert n (z (n+1)) + D.horiz n (z n)
  map_add' _ _ := by funext n; simp [add_add_add_comm]
  map_smul' _ _ := by funext n; simp [smul_add]

theorem diff_apply (z : D.Total) (n : ℕ) : D.diff z n = D.vert n (z (n+1)) + D.horiz n (z n) := rfl

theorem squared (h : D.Cancel) (z : D.Total) : D.diff (D.diff z) = 0 := by
  funext n
  simp only [diff_apply,map_add,vert_sq,horiz_sq D h,anticommute,Pi.zero_apply,zero_add,add_zero,add_neg_cancel]

def grade (k : ℕ) : Submodule ℂ D.Total where
  carrier := {z | ∀ n i, n+G.level i ≠ k → z n i = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy n i ht := by simp [hx n i ht,hy n i ht]
  smul_mem' _ _ hx n i ht := by simp [hx n i ht]

theorem diff_below {k : ℕ} {z : D.Total} (h : z ∈ D.grade k) (n i) (ht : n+G.level i+1 ≠ k) :
    D.diff z n i = 0 := by
  rw [diff_apply,Pi.add_apply,vert_apply,h (n+1) i (by omega),map_zero,smul_zero,zero_add,horiz_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : G.level j = G.level i+1
  · rw [h n j (by omega),map_zero]
  · rw [D.edge_zero hj,LinearMap.zero_apply]

theorem diff_grade {k : ℕ} {z : D.Total} (h : z ∈ D.grade (k+1)) : D.diff z ∈ D.grade k :=
  fun n i ht => D.diff_below h n i (by omega)

theorem degree_zero {z : D.Total} (h : z ∈ D.grade 0) : D.diff z = 0 :=
  funext fun n => funext fun i => D.diff_below h n i (by omega)

def cycles (k : ℕ) := D.grade k ⊓ LinearMap.ker D.diff

def boundaries (k : ℕ) := (D.grade (k+1)).map D.diff

theorem complex (h : D.Cancel) (k : ℕ) : D.boundaries k ≤ D.cycles k := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨D.diff_grade hx,D.squared h x⟩

def same (k : ℕ) (x y : D.Total) : Prop := x-y ∈ D.boundaries k

theorem same_refl (k : ℕ) (x : D.Total) : D.same k x x := by simp [same]

variable {D} {k : ℕ} {x y z : D.Total}

theorem same.symm (h : D.same k x y) : D.same k y x := by
  rw [same,← neg_sub]
  exact (D.boundaries k).neg_mem h

theorem same.trans (h : D.same k x y) (g : D.same k y z) : D.same k x z := by
  rw [same,← sub_add_sub_cancel x y z]
  exact (D.boundaries k).add_mem h g

theorem same.cycle (h : D.same k x y) (hc : D.Cancel) (hy : y ∈ D.cycles k) : x ∈ D.cycles k := by
  rw [← sub_add_cancel x y]
  exact (D.cycles k).add_mem (D.complex hc k h) hy

end SharpPeriods.Diagram.System