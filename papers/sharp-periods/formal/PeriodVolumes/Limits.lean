module

public import PeriodVolumes.Logic
public import PeriodGeometry.Dense
import all PeriodGeometry.Dense

@[expose] public section

/-!
# Taking graph limits separately over every parameter

Fixing the original parameter before taking the closure excludes
spurious values when a polynomial vanishes identically at an
exceptional parameter. All perturbations and the graph value
are compared with a single quadratic test.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Filter SharpLN.Formula Boxes MvPolynomial
open scoped Topology

variable {k v n F D : ℕ}

def limits (Q : Set (RealSpace (k+(v+1)))) : Set (RealSpace (k+1)) :=
  {z | Fin.snoc (0 : RealSpace v) (z (Fin.last k)) ∈ closure (Fin.append (Fin.init z) ⁻¹' Q)}

private theorem ball_cost (a r : Fin n) (i : Fin (v+1) → Fin n) :
    Psi n {z | (∑ j : Fin (v+1), ((Fin.snoc (0 : RealSpace v) (z a) : RealSpace (v+1)) j - z (i j))^2) < z r}
      (n+1) 4 := by
  let p : Fin (v+1) → RPoly n := Fin.snoc (fun _ => 0) (X a)
  have hp : ∀ j, (p j).totalDegree ≤ 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) <;> simp [p]
  have he (z : RealSpace n) : ∀ j, eval z (p j) = (Fin.snoc (0 : RealSpace v) (z a) : RealSpace (v+1)) j := by
    refine Fin.lastCases ?_ (fun j => ?_) <;> simp [p]
  let q := X r - ∑ j, (p j - X (i j))^2
  have hq : q.totalDegree ≤ 2 := by
    refine (totalDegree_sub ..).trans (max_le (by simp) (totalDegree_finsetSum_le fun j _ => ?_))
    refine (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (show _ ≤ 1 from ?_))
    exact (totalDegree_sub ..).trans (max_le (hp _) (by simp))
  simpa only [q,eval_sub,eval_X,map_sum,eval_pow,he,sub_pos] using positive hq

theorem limits_cost {Q : Set (RealSpace (k+(v+1)))} (h : Psi (k+(v+1)) Q F D) :
    Psi (k+1) (limits Q) (F+k+v+4) (D+9) := by
  let n := k+2+(v+1)
  let p (x : RealSpace n) := Fin.init (Fin.init (front (Nat.le_add_right (k+2) (v+1)) x))
  let q (x : RealSpace n) := back (Nat.le_add_left (v+1) (k+2)) x
  let a := (Fin.last k).castSucc.castAdd (v+1)
  let r := (Fin.last (k+1)).castAdd (v+1)
  let i := rightIndex (Nat.le_add_left (v+1) (k+2))
  have hp : Copy p := ((Copy.init k).comp (Copy.init (k+1))).comp (Copy.left _ _)
  have hq : Copy q := Copy.right _ _
  let W := (fun x => Fin.append (p x) (q x)) ⁻¹' Q ∩
    {z : RealSpace n | (∑ j : Fin (v+1), ((Fin.snoc (0 : RealSpace v) (z a) : RealSpace (v+1)) j - q z j)^2) < z r}
  have hw : Psi n W (F+k+v+4) (D+6) :=
    (((hp.append hq).cost h).inter (ball_cost a r i)).enlarge (by unfold n; omega) (by omega)
  let T := {z : RealSpace (k+2) | ∃ y : RealSpace (v+1), Fin.append z y ∈ W}
  have ht : Psi (k+2) T (F+k+v+4) (D+6) := project_app hw
  have he : limits Q = (existsLast ({z | 0 < z (Fin.last (k+1))} ∩ Tᶜ))ᶜ := by
    ext z
    have hw' (c : ℝ) (y : RealSpace (v+1)) : Fin.append (Fin.snoc z c) y ∈ W ↔
        Fin.append (Fin.init z) y ∈ Q ∧
          (∑ j, ((Fin.snoc (0 : RealSpace v) (z (Fin.last k)) : RealSpace (v+1)) j - y j)^2) < c := by
      simp only [W,p,q,n,a,r,mem_inter_iff,mem_preimage,mem_ofPred_eq,front_app,back_app,
        Fin.append_left,Fin.init_snoc,Fin.snoc_last,Fin.snoc_castSucc]
    simp only [limits,mem_ofPred_eq,Boxes.near_iff,mem_preimage,existsLast,mem_inter_iff,
      mem_compl_iff,not_exists,not_and,not_not,Fin.snoc_last]
    simp only [T,mem_ofPred_eq,hw']
  rw [he]
  exact (existsLast_cost ((pos_var _).inter ht.compl)).compl.enlarge (by omega) (by omega)

theorem at_graph_limit {U : Set (RealSpace v)} {f : RealSpace v → ℝ} {a b : ℝ}
    (hd : (0 : RealSpace v) ∈ closure U) (ht : Tendsto f (𝓝[U] 0) (𝓝 a)) :
    Fin.snoc (0 : RealSpace v) b ∈ closure (graph U f) ↔ b = a := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := mem_closure_iff_seq_limit.mp h
    have hu : Tendsto (fun n => Fin.init (z n)) atTop (𝓝[U] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (hz n).1⟩
      have hc : Continuous (Fin.init : RealSpace (v+1) → RealSpace v) :=
        continuous_pi fun i => continuous_apply i.castSucc
      simpa only [Function.comp_def,Fin.init_snoc] using (hc.tendsto _).comp he
    have hb : Tendsto (fun n => f (Fin.init (z n))) atTop (𝓝 b) := by
      have hp : ∀ n, z n (Fin.last v) = f (Fin.init (z n)) := fun n => (hz n).2
      simpa only [Function.comp_def,Fin.snoc_last,hp] using
        ((continuous_apply (Fin.last v)).tendsto _).comp he
    exact tendsto_nhds_unique hb (ht.comp hu)
  · intro hab
    subst b
    have : NeBot (𝓝[U] (0 : RealSpace v)) := mem_closure_iff_nhdsWithin_neBot.mp hd
    have he : Tendsto (fun x => Fin.snoc x (f x)) (𝓝[U] 0) (𝓝 (Fin.snoc (0 : RealSpace v) a : RealSpace (v+1))) := by
      apply tendsto_pi_nhds.mpr
      refine Fin.lastCases ?_ (fun i => ?_)
      · simpa only [Fin.snoc_last] using ht
      · simpa only [Fin.snoc_castSucc] using (continuous_apply i).continuousWithinAt.tendsto
    exact mem_closure_of_tendsto he (eventually_mem_nhdsWithin.mono fun x hx => mem_graph.mpr ⟨hx,rfl⟩)

def bundle (U : RealSpace k → Set (RealSpace v)) (f : RealSpace k → RealSpace v → ℝ) :
    Set (RealSpace (k+(v+1))) :=
  {z | let t := front (Nat.le_add_right k (v+1)) z
       back (Nat.le_add_left (v+1) k) z ∈ graph (U t) (f t)}

theorem bundle_limit {U : RealSpace k → Set (RealSpace v)} {f : RealSpace k → RealSpace v → ℝ}
    {g : RealSpace k → ℝ} (hd : ∀ t, (0 : RealSpace v) ∈ closure (U t))
    (ht : ∀ t, Tendsto (f t) (𝓝[U t] 0) (𝓝 (g t))) :
    graph univ g = limits (bundle U f) := by
  have he (t : RealSpace k) : Fin.append t ⁻¹' bundle U f = graph (U t) (f t) := by
    ext; simp [bundle]
  ext z
  simp only [graph,limits,mem_ofPred_eq,mem_univ,true_and,he]
  exact (at_graph_limit (hd _) (ht _)).symm

end SharpPeriods.Volumes
