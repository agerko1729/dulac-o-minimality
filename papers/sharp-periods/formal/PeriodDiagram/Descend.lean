module

public import PeriodDiagram.Rates

@[expose] public section

/-!
# Cocycles of total degree k

The column of level k+1 contributes an equation
on vertices despite having no form of its own.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles.Chains

namespace SharpPeriods.Diagram.System

variable {G : Shape} (D : System G)

abbrev Cochain := ∀ n i, Chain (D.X i) n →ₗ[ℂ] ℂ

namespace Cochain

variable {D} (L : D.Cochain) (n k : ℕ)

def column (x : D.Layer n) := ∑ i, L n i (x i)

def total : D.Total →ₗ[ℂ] ℂ where
  toFun x := ∑ n ∈ Finset.range (k+1), L.column n (x n)
  map_add' x y := by simp [column,Finset.sum_add_distrib]
  map_smul' a x := by simp [column,Finset.mul_sum]

def incoming (j : G.Node) : Chain (D.X j) n →ₗ[ℂ] ℂ :=
  ∑ i, (L n i).comp (D.edge i j n)

theorem incoming_apply (j : G.Node) (x : Chain (D.X j) n) :
    L.incoming n j x = ∑ i, L n i (D.edge i j n x) := by simp [incoming]

theorem incoming_sum (x : D.Layer n) :
    ∑ j, L.incoming n j (x j) = L.column n (D.horiz n x) := by
  simp only [column,horiz_apply,map_sum,incoming_apply]
  rw [Finset.sum_comm]

def check : (n : ℕ) → (j : G.Node) → Chain (D.X j) n →ₗ[ℂ] ℂ
  | 0,j => L.incoming 0 j
  | n+1,j => G.sign j • (L n j).comp (boundary _ n) + L.incoming (n+1) j

theorem check_sum (x : D.Layer (n+1)) :
    ∑ j, L.check (n+1) j (x j) = L.column n (D.vert n x) + L.column (n+1) (D.horiz (n+1) x) := by
  rw [← incoming_sum]
  simp only [check,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,Finset.sum_add_distrib,
    column,vert_apply,map_smul]

theorem telescope (x : D.Total) :
    ∑ n ∈ Finset.range (k+2), ∑ j, L.check n j (x n j) =
      L.total k (D.diff x) + L.column (k+1) (D.horiz (k+1) (x (k+1))) := by
  have hcol (m : ℕ) : L.column m (D.diff x m) =
      L.column m (D.vert m (x (m+1))) + L.column m (D.horiz m (x m)) := by
    simp only [column,diff_apply,Pi.add_apply,map_add,Finset.sum_add_distrib]
  change _ = (∑ n ∈ Finset.range (k+1), L.column n (D.diff x n)) + _
  simp only [hcol,Finset.sum_add_distrib]
  rw [add_assoc,← Finset.sum_range_succ]
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (fun n => L.column n (D.horiz n (x n)))]
  simp only [check_sum,Finset.sum_add_distrib,add_assoc]
  rw [show ∑ j, L.check 0 j (x 0 j) = _ from L.incoming_sum 0 (x 0)]

theorem top_zero {x : D.Total} (hx : x ∈ D.grade k) : L.column k (D.horiz k (x k)) = 0 := by
  have ht (i j) : D.edge i j k (x k j) = 0 := by
    by_cases h : G.level j = G.level i+1
    · rw [hx k j (by omega),map_zero]
    · rw [D.edge_zero h,LinearMap.zero_apply]
  simp [column,horiz_apply,ht]

def Closed (S : D.Supported) : Prop :=
  ∀ n j, n+G.level j = k+1 → ∀ x ∈ S.node n j, L.check n j x = 0

variable {k L}

theorem Closed.zero {S : D.Supported} (h : L.Closed k S) {x : D.Total}
    (hx : x ∈ D.grade (k+1)) (hs : x ∈ S.all) : L.total k (D.diff x) = 0 := by
  have he := L.telescope k x
  rw [L.top_zero _ hx,add_zero] at he
  rw [← he]
  refine Finset.sum_eq_zero (fun m _ => Finset.sum_eq_zero fun j _ => ?_)
  by_cases hm : m+G.level j = k+1
  · exact h m j hm _ (hs m j)
  · rw [hx m j hm,map_zero]

end Cochain

end SharpPeriods.Diagram.System

end

/-!
## Descent to ordinary total homology

It suffices to verify the cocycle identity on
the prescribed supports. Nodewise corrections
handle representatives and relations.
-/

noncomputable section

set_option autoImplicit false

namespace SharpPeriods.Diagram.System

variable {G : Shape} {D : System G} {k : ℕ} (L : D.Cochain) (S : D.Supported)

def Cochain.Evaluates (v : D.H k → ℂ) : Prop :=
  ∀ x : D.cycles k, x.val ∈ S.all → v (D.project k x) = L.total k x.val

theorem Supported.lift_class (h : D.Cancel) (P : S.Shift) (v : D.H k) :
    ∃ x : D.cycles k, x.val ∈ S.all ∧ D.project k x = v := by
  obtain ⟨y,rfl⟩ := D.project_surjective k v
  obtain ⟨x,hx,hs,he⟩ := S.representative h P y.2
  exact ⟨⟨x,hx⟩,hs,(D.class_eq k).mpr he.symm⟩

variable {L S}

theorem Cochain.Closed.equal (h : L.Closed k S) (hc : D.Cancel) (P : S.Shift) (x y : D.cycles k)
    (hx : x.val ∈ S.all) (hy : y.val ∈ S.all) (he : D.project k x = D.project k y) :
    L.total k x = L.total k y := by
  obtain ⟨z,hz,hs,hr⟩ := S.filling hc P ((D.class_eq k).mp he) (S.all.sub_mem hx hy)
  have ht := h.zero hz hs
  rwa [hr,map_sub,sub_eq_zero] at ht

theorem Cochain.Closed.descend (h : L.Closed k S) (hc : D.Cancel) (P : S.Shift) :
    ∃! v : D.H k → ℂ, L.Evaluates S v := by
  choose x hx he using S.lift_class (k := k) hc P
  refine ⟨fun y => L.total k (x y),fun y hy => h.equal hc P _ _ (hx _) hy (he _),fun v hv => ?_⟩
  funext y
  exact (congrArg v (he y)).symm.trans (hv _ (hx y))

theorem Cochain.Evaluates.linear (hc : D.Cancel) (P : S.Shift) {v : D.H k → ℂ}
    (h : L.Evaluates S v) : ∃ f : D.cycles k →ₗ[ℂ] ℂ, ∀ x, f x = v (D.project k x) := by
  let g := v ∘ D.project k
  have ha (x y : D.cycles k) : g (x+y) = g x + g y := by
    obtain ⟨u,hu,hx⟩ := S.lift_class hc P (D.project k x)
    obtain ⟨w,hw,hy⟩ := S.lift_class hc P (D.project k y)
    have he : D.project k (u+w) = D.project k (x+y) := by
      apply (D.class_eq k).mpr
      change u.val+w.val-(x.val+y.val) ∈ D.boundaries k
      rw [add_sub_add_comm]
      exact (D.boundaries k).add_mem ((D.class_eq k).mp hx) ((D.class_eq k).mp hy)
    dsimp only [g,Function.comp_apply]
    rw [← he,← hx,← hy,h (u+w) (S.all.add_mem hu hw),h u hu,h w hw]
    exact (L.total k).map_add _ _
  have hs (a : ℂ) (x : D.cycles k) : g (a • x) = a • g x := by
    obtain ⟨u,hu,hx⟩ := S.lift_class hc P (D.project k x)
    have he : D.project k (a • u) = D.project k (a • x) := by
      apply (D.class_eq k).mpr
      change a • u.val - a • x.val ∈ D.boundaries k
      rw [← smul_sub a u.val x.val]
      exact (D.boundaries k).smul_mem a ((D.class_eq k).mp hx)
    dsimp only [g,Function.comp_apply]
    rw [← he,← hx,h (a • u) (S.all.smul_mem a hu),h u hu]
    exact (L.total k).map_smul _ _
  exact ⟨{ toFun := g, map_add' := ha, map_smul' := hs },fun _ => rfl⟩

end SharpPeriods.Diagram.System