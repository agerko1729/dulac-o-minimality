module

public import SharpPfaffian.Geometry.BaseCosts
public import SharpLN.SmoothBoundedExpr

@[expose] public section

/-!
# Metric constructions over an arbitrary sharp assignment

Use the coordinate supremum distance. The explicit positivity
condition in the strict test includes the zero-dimensional case.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration SmoothSA Set Metric

set_option autoImplicit false

noncomputable section

variable {m n F D : ℕ} {A : Assignment}

theorem cost_lt {f g : RealSpace n → ℝ} (hf : BExpr D f) (hg : BExpr D g) :
    Cost A n {x | f x < g x} (n+1) (D+2) := by
  obtain ⟨p,hp,he⟩ := hg.sub hf
  have h := Formula.positive_cost (A := A) p
  simp only [he,sub_pos] at h
  exact h.enlarge le_rfl (by omega)

theorem cost_le {f g : RealSpace n → ℝ} (hf : BExpr D f) (hg : BExpr D g) :
    Cost A n {x | f x ≤ g x} (n+1) (D+2) := by
  have he : {x | f x ≤ g x} = {x | g x < f x}ᶜ := by ext; simp
  rw [he]
  exact (cost_lt hg hf).compl

theorem cost_dist_lt {X Y : RealSpace n → RealSpace m} {r : RealSpace n → ℝ}
    (hX : BExprs 1 X) (hY : BExprs 1 Y) (hr : BExpr 1 r) :
    Cost A n {z | dist (X z) (Y z) < r z} (n+1) (6*m+3) := by
  let p i z := X z i - Y z i < r z ∧ Y z i - X z i < r z
  have hc (i : Fin m) : Cost A n {z | p i z} (n+1) 6 := by
    exact ((cost_lt ((hX i).sub (hY i)) hr).inter (cost_lt ((hY i).sub (hX i)) hr)).enlarge
      (max_le le_rfl le_rfl) le_rfl
  have he : {z | dist (X z) (Y z) < r z} = {z | 0 < r z} ∩ {z | ∀ i, p i z} := by
    ext z
    by_cases h : 0 < r z
    · simp only [mem_ofPred_eq,mem_inter_iff,h,true_and,dist_pi_lt_iff h,Real.dist_eq,abs_lt,p]
      exact forall_congr' fun i => by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    · exact iff_of_false (fun h' => h (dist_nonneg.trans_lt h')) (fun h' => h h'.1)
  rw [he]
  exact ((cost_lt (BExpr.const 0) hr).inter (cost_every p (by omega) hc)).enlarge
    (by omega) (by simp; omega)

theorem cost_dist_le {X Y : RealSpace n → RealSpace m} {r : RealSpace n → ℝ}
    (hX : BExprs 1 X) (hY : BExprs 1 Y) (hr : BExpr 1 r) :
    Cost A n {z | dist (X z) (Y z) ≤ r z} (n+1) (6*m+3) := by
  let p i z := X z i - Y z i ≤ r z ∧ Y z i - X z i ≤ r z
  have hc (i : Fin m) : Cost A n {z | p i z} (n+1) 6 := by
    exact ((cost_le ((hX i).sub (hY i)) hr).inter (cost_le ((hY i).sub (hX i)) hr)).enlarge
      (max_le le_rfl le_rfl) le_rfl
  have he : {z | dist (X z) (Y z) ≤ r z} = {z | 0 ≤ r z} ∩ {z | ∀ i, p i z} := by
    ext z
    by_cases h : 0 ≤ r z
    · simp only [mem_ofPred_eq,mem_inter_iff,h,true_and,dist_pi_le_iff h,Real.dist_eq,abs_le,p]
      exact forall_congr' fun i => by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    · exact iff_of_false (fun h' => h (dist_nonneg.trans h')) (fun h' => h h'.1)
  rw [he]
  exact ((cost_le (BExpr.const 0) hr).inter (cost_every p (by omega) hc)).enlarge
    (by omega) (by simp; omega)

def near (S : Set (RealSpace m)) (strict : Bool) : Set (RealSpace (m+1)) :=
  {z | ∃ y ∈ S, if strict then dist (Fin.init z) y < z (Fin.last m) else dist (Fin.init z) y ≤ z (Fin.last m)}

theorem near_cost {S : Set (RealSpace m)} (hm : m ≤ F) (hs : Cost A m S F D) (b : Bool) :
    Cost A (m+1) (near S b) (F+2*m+2) (D+6*m+5) := by
  let k := (m+1)+m
  let X : RealSpace k → RealSpace m := fun z => Fin.init (project (left (m+1) m) z)
  let Y := project (right (m+1) m)
  let r := fun z : RealSpace k => project (left (m+1) m) z (Fin.last m)
  have hx : BExprs 1 X := fun i => BExpr.var (left (m+1) m i.castSucc)
  have hy : BExprs 1 Y := fun i => BExpr.var (right (m+1) m i)
  have hr : BExpr 1 r := BExpr.var (left (m+1) m (Fin.last m))
  have ht : Cost A k {z | if b then dist (X z) (Y z) < r z else dist (X z) (Y z) ≤ r z}
      (k+1) (6*m+3) := by
    cases b
    · exact cost_dist_le hx hy hr
    · exact cost_dist_lt hx hy hr
  unfold near
  apply exists_vector
  exact ((cost_project hs hm (right (m+1) m)).inter ht).enlarge (by dsimp [k]; omega) (by omega)

theorem closure_cost {S : Set (RealSpace m)} (hm : m ≤ F) (hs : Cost A m S F D) :
    Cost A m (closure S) (F+2*m+2) (D+6*m+8) := by
  let Z : Set (RealSpace (m+1)) := {z | z (Fin.last m) ≤ 0}
  have hZ : Cost A (m+1) Z (m+1+1) 3 := cost_le (BExpr.var _) (BExpr.const 0)
  have he : closure S = Formula.forallLast (Z ∪ near S true) := by
    ext x
    simp only [Metric.mem_closure_iff,Formula.forallLast,mem_ofPred_eq,Set.mem_union,Z,near,
      Fin.snoc_last,Fin.init_snoc,ite_true]
    exact forall_congr' fun r => by rw [imp_iff_not_or,not_lt]
  rw [he]
  exact Formula.forallLast_cost ((hZ.union (near_cost hm hs true)).enlarge (by omega) (by omega))

def lift (f : RealSpace m → ℝ) (x : RealSpace m) : RealSpace (m+1) := Fin.snoc x (f x)

def liftedGraph (f : RealSpace m → ℝ) : Set (RealSpace (m+1)) :=
  {z | z (Fin.last m) = f (Fin.init z)}

theorem lifted_image (f : RealSpace m → ℝ) (S : Set (RealSpace m)) :
    lift f '' S = Fin.init ⁻¹' S ∩ liftedGraph f := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [lift,liftedGraph] using hx
  · rintro ⟨hx,he⟩
    refine ⟨Fin.init z,hx,?_⟩
    rw [lift,← he,Fin.snoc_init_self]

theorem lifted_lipschitz {f : RealSpace m → ℝ} (h : LipschitzWith 1 f) :
    LipschitzWith 1 (lift f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr (Fin.lastCases ?_ (fun i => ?_))
  · simpa [lift] using h.dist_le_mul x y
  · simpa [lift] using dist_le_pi_dist x y i

theorem distance_graph {S : Set (RealSpace m)} (hm : m ≤ F) (hs : Cost A m S F D)
    (hk : IsClosed S) :
    ∃ f : RealSpace m → ℝ, LipschitzWith 1 f ∧ (∀ x, 0 < f x ↔ x ∉ S) ∧
      Cost A (m+1) (liftedGraph f) (F+2*m+2) (2*(D+6*m+5)) := by
  rcases S.eq_empty_or_nonempty with h | hn
  · refine ⟨fun _ => 1,LipschitzWith.of_dist_le_mul (by simp),by simp [h],?_⟩
    let p : MvPolynomial (Fin (m+1)) ℝ := MvPolynomial.X (Fin.last m) - MvPolynomial.C 1
    have he : liftedGraph (fun _ : RealSpace m => 1) = zeros p := by ext; simp [liftedGraph,zeros,p,sub_eq_zero]
    have hd : p.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)
    rw [he]
    exact (Cost.poly p).enlarge (by omega) (by omega)
  let f := fun x => infDist x S
  have he : liftedGraph f = near S false ∩ (near S true)ᶜ := by
    ext z
    change z (Fin.last m) = infDist (Fin.init z) S ↔
      (∃ y ∈ S, dist (Fin.init z) y ≤ z (Fin.last m)) ∧ ¬ ∃ y ∈ S, dist (Fin.init z) y < z (Fin.last m)
    rw [← infDist_lt_iff hn,not_lt]
    constructor
    · intro he
      obtain ⟨y,hy,he'⟩ := hk.exists_infDist_eq_dist hn (Fin.init z)
      exact ⟨⟨y,hy,(he.trans he').ge⟩,he.le⟩
    · rintro ⟨⟨y,hy,hd⟩,he⟩
      exact he.antisymm ((infDist_le_dist_of_mem hy).trans hd)
  refine ⟨f,lipschitz_infDist_pt _,fun _ => (hk.notMem_iff_infDist_pos hn).symm,?_⟩
  rw [he]
  exact ((near_cost hm hs false).inter (near_cost hm hs true).compl).enlarge (by omega) (by omega)

end
end SharpLN.Triangular
