module

public import PeriodDiagram.Total

@[expose] public section

/-!
# Maps of diagrams

A commuting family of continuous maps acts on total
chains and preserves homogeneous cycles and boundaries.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D E : System G)

structure Morphism where
  map : ∀ i, C(D.X i,E.X i)
  comm : ∀ i j e, (map i).comp (D.map i j e) = (E.map i j e).comp (map j)

namespace Morphism

variable {D E} (f : D.Morphism E)

def layer (n : ℕ) : D.Layer n →ₗ[ℂ] E.Layer n where
  toFun x i := mapping (f.map i) n (x i)
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

def lift : D.Total →ₗ[ℂ] E.Total where
  toFun x n := f.layer n (x n)
  map_add' _ _ := by funext n; simp
  map_smul' _ _ := by funext n; simp

theorem layer_apply (n) (x : D.Layer n) (i) : f.layer n x i = mapping (f.map i) n (x i) := rfl

theorem lift_apply (x : D.Total) (n) : f.lift x n = f.layer n (x n) := rfl

theorem edge (i j) (n : ℕ) (x : Chain (D.X j) n) :
    mapping (f.map i) n (D.edge i j n x) = E.edge i j n (mapping (f.map j) n x) := by
  simp only [edge_apply,map_sum,map_smul,← mapping_comp,f.comm]

theorem vertical (n : ℕ) (x : D.Layer (n+1)) : f.layer n (D.vert n x) = E.vert n (f.layer (n+1) x) := by
  funext i
  simp only [layer_apply,vert_apply,map_smul,boundary_mapping]

theorem horizontal (n : ℕ) (x : D.Layer n) : f.layer n (D.horiz n x) = E.horiz n (f.layer n x) := by
  funext i
  simp only [layer_apply,horiz_apply,map_sum,edge]

theorem differential (x : D.Total) : f.lift (D.diff x) = E.diff (f.lift x) := by
  funext n
  simp only [lift_apply,diff_apply,map_add,vertical,horizontal]

variable {k : ℕ} {x y : D.Total}

theorem grade (hx : x ∈ D.grade k) : f.lift x ∈ E.grade k := by
  intro n i hn
  rw [lift_apply,layer_apply,hx n i hn,map_zero]

theorem cycle (hx : x ∈ D.cycles k) : f.lift x ∈ E.cycles k := by
  refine ⟨f.grade hx.1,?_⟩
  change E.diff _ = 0
  rw [← f.differential,show D.diff x = 0 from hx.2,map_zero]

theorem boundary (hx : x ∈ D.boundaries k) : f.lift x ∈ E.boundaries k := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨f.lift z,f.grade hz,(f.differential z).symm⟩

theorem same (h : D.same k x y) : E.same k (f.lift x) (f.lift y) := by
  rw [System.same,← map_sub]
  exact f.boundary h

def Injective := ∀ i, Function.Injective (f.map i)

theorem injective (h : f.Injective) : Function.Injective f.lift := by
  intro x y he
  funext n i
  exact map_injective _ (h i) _ (congrFun (congrFun he n) i)

theorem grade_of (h : f.Injective) (hx : f.lift x ∈ E.grade k) : x ∈ D.grade k := by
  intro n i hn
  apply map_injective _ (h i) n
  rw [map_zero]
  exact hx n i hn

theorem cycle_of (h : f.Injective) (hx : f.lift x ∈ E.cycles k) : x ∈ D.cycles k := by
  refine ⟨f.grade_of h hx.1,?_⟩
  change D.diff x = 0
  apply f.injective h
  rw [f.differential,map_zero]
  exact hx.2

variable {F : System G}

def comp (g : E.Morphism F) (f : D.Morphism E) : D.Morphism F where
  map i := (g.map i).comp (f.map i)
  comm i j e := by rw [ContinuousMap.comp_assoc,f.comm,← ContinuousMap.comp_assoc,g.comm,ContinuousMap.comp_assoc]

theorem lift_comp (g : E.Morphism F) (x : D.Total) : (g.comp f).lift x = g.lift (f.lift x) := by
  funext n i
  exact mapping_comp _ _ _

end Morphism

end SharpPeriods.Diagram.System

end

/-!
## Correcting one column

The simplex dimension increases as the column decreases.
Subtracting a signed total boundary changes only the
current dimension and the next one.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G) {k : ℕ}

def splice (n : ℕ) (u : D.Layer (n+1)) : D.Total := Pi.single (n+1) (fun i => G.sign i • u i)

theorem splice_here (n : ℕ) (u : D.Layer (n+1)) : D.splice n u (n+1) = fun i => G.sign i • u i :=
  Pi.single_eq_same _ _

theorem splice_other (n : ℕ) (u : D.Layer (n+1)) {j : ℕ} (h : j ≠ n+1) : D.splice n u j = 0 :=
  Pi.single_eq_of_ne h _

def Admissible (k n : ℕ) (u : D.Layer (n+1)) : Prop := ∀ i, n+G.level i ≠ k → u i = 0

theorem splice_grade (n : ℕ) (u : D.Layer (n+1)) (h : D.Admissible k n u) :
    D.splice n u ∈ D.grade (k+1) := by
  intro j i hj
  by_cases he : j = n+1
  · subst j
    rw [splice_here]
    simp [h i (by omega)]
  · rw [splice_other D _ _ he,Pi.zero_apply]

def repair (n : ℕ) (u : D.Layer (n+1)) (z : D.Total) := z - D.diff (D.splice n u)

theorem repair_same (n : ℕ) (u : D.Layer (n+1)) (z : D.Total) (h : D.Admissible k n u) :
    D.same k z (D.repair n u z) := by
  rw [same,repair,sub_sub_cancel]
  exact ⟨_,D.splice_grade _ _ h,rfl⟩

theorem repair_diff (h : D.Cancel) (n : ℕ) (u : D.Layer (n+1)) (z : D.Total) :
    D.diff (D.repair n u z) = D.diff z := by rw [repair,map_sub,D.squared h,sub_zero]

theorem repair_grade (n : ℕ) (u : D.Layer (n+1)) (z : D.Total) (h : D.Admissible k n u)
    (hz : z ∈ D.grade k) : D.repair n u z ∈ D.grade k :=
  (D.grade k).sub_mem hz (D.diff_grade (D.splice_grade _ _ h))

theorem repair_here (n : ℕ) (u : D.Layer (n+1)) (z : D.Total) (i) :
    D.repair n u z n i = z n i - boundary _ n (u i) := by
  rw [repair,Pi.sub_apply,diff_apply,splice_here,splice_other D _ _ (by omega),map_zero,add_zero,
    Pi.sub_apply,vert_apply]
  simp only [map_smul,smul_smul,G.sign_sq,one_smul]

theorem repair_next (n : ℕ) (u : D.Layer (n+1)) (z : D.Total) :
    D.repair n u z (n+1) = z (n+1) - D.horiz (n+1) (fun i => G.sign i • u i) := by
  rw [repair,Pi.sub_apply,diff_apply,splice_here,splice_other D _ _ (by omega),map_zero,zero_add]

theorem repair_else (n : ℕ) (u : D.Layer (n+1)) (z : D.Total) {j : ℕ} (h : j ≠ n) (g : j ≠ n+1) :
    D.repair n u z j = z j := by
  rw [repair,Pi.sub_apply,diff_apply,splice_other D _ _ g,splice_other D _ _ (by omega),map_zero,map_zero,add_zero,sub_zero]

end SharpPeriods.Diagram.System

end

/-!
## Choosing controlled representatives

Work from the largest column down. In each node
the boundary of the next entry is already determined
by the controlled entries. Fill that boundary with
controlled simplices and reduce the remaining ordinary
cycle up to a boundary. The latter filler need not have
controlled size.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G)

def Rules := ∀ (n : ℕ) (i : G.Node), Chain (D.X i) n → Prop

def Partial (T : D.Rules) (n : ℕ) (x : D.Total) : Prop := ∀ m < n, ∀ i, T m i (x m i)

theorem partial_repair {T : D.Rules} {n : ℕ} {x : D.Total} (h : D.Partial T n x) (u : D.Layer (n+1))
    (hu : ∀ i, T n i (x n i - boundary _ n (u i))) : D.Partial T (n+1) (D.repair n u x) := by
  intro m hm i
  by_cases he : m = n
  · subst m
    rw [repair_here]
    exact hu i
  · rw [repair_else D _ _ _ he (by omega)]
    exact h _ (by omega) i

def Reduction (k : ℕ) (T : D.Rules) : Prop :=
  ∀ (n : ℕ), n ≤ k → ∀ (x : D.Total), x ∈ D.cycles k → D.Partial T n x →
    ∀ i, ∃ u : Chain (D.X i) (n+1), T n i (x n i - boundary _ n u)

theorem normalize (h : D.Cancel) {k : ℕ} {T : D.Rules} (hz : ∀ n i, T n i 0)
    (hr : D.Reduction k T) {x : D.Total} (hx : x ∈ D.cycles k) :
    ∃ y ∈ D.cycles k, D.same k x y ∧ ∀ n i, T n i (y n i) := by
  have hh (n : ℕ) (hn : n ≤ k+1) : ∃ y, D.same k x y ∧ D.Partial T n y := by
    induction n with
    | zero => exact ⟨x,D.same_refl _ _,fun _ he => (Nat.not_lt_zero _ he).elim⟩
    | succ n ih =>
      obtain ⟨y,hy,ht⟩ := ih (by omega)
      have hc := hy.symm.cycle h hx
      have hf (i) : ∃ u : Chain (D.X i) (n+1), (n+G.level i ≠ k → u = 0) ∧
          T n i (y n i - boundary _ n u) := by
        by_cases he : n+G.level i = k
        · obtain ⟨u,hu⟩ := hr n (by omega) y hc ht i
          exact ⟨u,fun hn => (hn he).elim,hu⟩
        · exact ⟨0,fun _ => rfl,by rw [hc.1 n i he,map_zero,sub_zero]; exact hz _ _⟩
      choose u hu hv using hf
      exact ⟨D.repair n u y,hy.trans (D.repair_same _ _ _ hu),D.partial_repair ht u hv⟩
  obtain ⟨y,hy,ht⟩ := hh (k+1) (le_refl _)
  have hc := hy.symm.cycle h hx
  refine ⟨y,hc,hy,fun n i => ?_⟩
  by_cases hn : n ≤ k
  · exact ht _ (by omega) i
  · rw [hc.1 n i (by omega)]
    exact hz _ _

theorem boundary_eq {k : ℕ} {x : D.Total} (hx : x ∈ D.cycles k) (n : ℕ) (i : G.Node) :
    boundary _ n (x (n+1) i) = -G.sign i • D.horiz n (x n) i := by
  have he : G.sign i • boundary _ n (x (n+1) i) + D.horiz n (x n) i = 0 :=
    congrFun (congrFun hx.2 n) i
  have ht := congrArg (fun c => G.sign i • c) (eq_neg_of_add_eq_zero_left he)
  simpa only [smul_smul,G.sign_sq,one_smul,smul_neg,neg_smul] using ht

end SharpPeriods.Diagram.System