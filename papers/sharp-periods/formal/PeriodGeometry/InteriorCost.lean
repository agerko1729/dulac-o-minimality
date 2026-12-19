module

public import PeriodGeometry.RealExtension
public import PeriodGeometry.Atlas
public import PeriodGeometry.RealResidue
public import PeriodGeometry.ChartSigns
import SharpLN.OrdinarySigns

@[expose] public section

/-!
# Cost of real solutions without a flatness hypothesis

Regard one continued solution as the rows of a rectangular
presentation of the rank-one constant equation. The left
coefficients are the given system. The cost is independent
of the values of the solution.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix Filter SharpLN SharpLN.LN SharpLN.Formula SharpPeriods.Boxes SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Horizontal.Interior

variable {n r k v b m d L D : ℕ}

theorem disc_zero (R : ℝ) : regularDisc n 0 R = polydisc n R := by
  ext z
  simp [regularDisc,Cover.regular]

def constantSystem (n : ℕ) : System n 0 1 16 where
  axes := Nat.zero_le n
  radius := by norm_num
  left := fun _ _ => 0
  analytic := fun _ _ _ _ _ => analyticAt_const
  flat := by
    intro z _ i j
    ext a b
    simp [md,mixed]

theorem constant_branch {α : Type*} [TopologicalSpace α] (W : Set α) (z : α → Space n) :
    (constantSystem n).Branch W z (fun _ => 1) := by
  intro x _ hx
  have hi : z x ∈ polydisc n 16 := fun i => (hx.1 i).trans (by norm_num)
  refine ⟨polydisc n 16,Cover.disc_open,by rw [disc_zero],hi,fun _ => 1,?_,Eventually.of_forall fun _ => rfl⟩
  exact ⟨fun _ _ _ => analyticAt_const,fun w _ j i => by simp [constantSystem,mixed]⟩

variable {A : Fin n → Space n → Mat r} {Y : Space n → Vector r}

def rows (Y : Space n → Vector r) (z : Space n) : Rect r 1 := fun i _ => Y z i

theorem rows_one (Y : Space n → Vector r) (z : Space n) : rows Y z *ᵥ 1 = Y z := by
  ext i
  simp [rows,mulVec,dotProduct]

def present (hY : Section (polydisc n 16) A Y) : Presentation (constantSystem n) r where
  rows := rows Y
  analytic _ hz i _ := hY.1 i _ hz.1
  left := A
  compatible z hz j := by
    simp only [constantSystem,Matrix.mul_zero,add_zero]
    ext i q
    change mixed 0 (fun w => Y w i) z j = (A j z *ᵥ Y z) i
    rw [mixed_direction (hY.1 i z hz.1).differentiableAt]
    simpa only [multiplier,Nat.not_lt_zero,↓reduceIte,one_mul,dv] using congrFun (hY.2 j z hz.1) i

def source (W : Set (RealSpace (k+(n+n)))) : Set (RealSpace k) :=
  {x | ∃ z ∈ polydisc n 1, Fin.append x (Grid.split z) ∈ W}

variable {W : Set (RealSpace (k+(n+n)))} {V : RealSpace k → Vector r}

theorem projection_eq (Q : Pairing k r v b) (hQ : Q.regular (source W))
    (H : ComplexSystem n m 0 d L 16) (hY : Section (polydisc n 16) A Y)
    (he : ∀ x z, z ∈ polydisc n 1 → Fin.append x (Grid.split z) ∈ W → V x = Y z) :
    valueGraph (source W) (Q.value V) =
      (present hY).projection (Q.system (1 : Mat r) n m) H (fun _ => 1) W := by
  ext y
  let w := front (Nat.le_add_right (v+v) k) y
  let x := back (Nat.le_add_left k (v+v)) y
  have e : Fin.append w x = y := app_sides _
  rw [← e,mem_valueGraph]
  simp only [Presentation.projection,mem_ofPred_eq,Pairing.system_cartesian,disc_zero,present,rows_one]
  have eqn (z : Space n) (hz : z ∈ polydisc n 1) (hw : Fin.append x (Grid.split z) ∈ W) :=
    Q.equations_iff (1 : Mat r) H w x z (1 : Mat r) (V x) (Matrix.mul_one _) (hQ _ ⟨z,hz,hw⟩)
  constructor
  · rintro ⟨⟨z,hz,hw⟩,h⟩
    refine ⟨z,hz,hw,?_⟩
    rw [← he x z hz hw]
    simpa only [one_mulVec] using (eqn z hz hw).mpr h
  · rintro ⟨z,hz,hw,h⟩
    rw [← he x z hz hw] at h
    exact ⟨⟨z,hz,hw⟩,(eqn z hz hw).mp (by simpa only [one_mulVec] using h)⟩

/-- The parameters can be restricted by any semialgebraic
relation with the real points in the inner polydisc. -/
theorem local_cost (Q : Pairing k r v b) (hQ : Q.regular (source W))
    (H : ComplexSystem n m 0 d L 16) (hA : LeftCoefficients H A)
    (hw : FiberDescent.SignBudget id W D) {X : RealSpace n → Vector r}
    (hX : Solves (box n 16) A X)
    (he : ∀ x z, z ∈ polydisc n 1 → Fin.append x (Grid.split z) ∈ W →
      ∃ t, z = liftReal t ∧ V x = X t) :
    Psi ((v+v)+k) (valueGraph (source W) (Q.value V))
      (Presentation.format n m 0 r 1 d L k ((v+v)+k)) (Presentation.degree n 0 r 1 L (b+1) k D) := by
  obtain ⟨Y,hY,hy⟩ := hX.extension (by norm_num) hA.analytic
  have hh x z (hz : z ∈ polydisc n 1) (hx : Fin.append x (Grid.split z) ∈ W) : V x = Y z := by
    obtain ⟨t,rfl,e⟩ := he _ _ hz hx
    exact e.trans (hy t (fun i => (hz i).trans (by norm_num))).symm
  rw [projection_eq Q hQ H hY hh]
  exact (present hY).projection_cost _ _ _ _ hA (fun i => Fin.elim0 i) hw (constant_branch W Grid.join)

end SharpPeriods.Horizontal.Interior

end

/-!
## Graph costs on compact interior parameter sets

Translate and rescale near each center. A finite subcover
suffices, with no compatibility required between the
coefficient tuples on different windows.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Matrix SharpLN SharpLN.LN SharpLN.Formula SharpPeriods.Boxes
open SharpPeriods.Exponential SharpPeriods.AlgebraicChart MvPolynomial

namespace SharpPeriods.Horizontal.Interior

variable {n r k v b d : ℕ}

def realMap (p : RealSpace n) (ρ : ℝ) (x : RealSpace n) : RealSpace n := fun i => p i + ρ*x i

def complexMap (p : RealSpace n) (ρ : ℝ) (z : Space n) : Space n := fun i => p i + (ρ : ℂ)*z i

def inverse (p : RealSpace n) (ρ : ℝ) (x : RealSpace n) : RealSpace n := fun i => (x i-p i)/ρ

def scaled (A : Fin n → Space n → Mat r) (p : RealSpace n) (ρ : ℝ) (i : Fin n) (z : Space n) : Mat r :=
  (ρ : ℂ) • A i (complexMap p ρ z)

theorem map_lift (p : RealSpace n) (ρ : ℝ) (x : RealSpace n) :
    complexMap p ρ (liftReal x) = liftReal (realMap p ρ x) := by
  ext i
  simp [complexMap,liftReal,realMap]

theorem map_update (p : RealSpace n) (ρ : ℝ) (x : RealSpace n) (i : Fin n) (t : ℝ) :
    realMap p ρ (Function.update x i t) = Function.update (realMap p ρ x) i (p i + ρ*t) := by
  funext k
  by_cases h : k = i <;> simp [h,realMap]

variable {ρ R : ℝ} {p x : RealSpace n}

theorem map_inverse (hρ : 0 < ρ) : realMap p ρ (inverse p ρ x) = x := by
  funext i
  simp only [realMap,inverse,mul_div_cancel₀ _ hρ.ne']
  abel

theorem inverse_eq (hρ : 0 < ρ) {z : Space n} (h : liftReal x = complexMap p ρ z) :
    z = liftReal (inverse p ρ x) := by
  funext i
  have hh := congrFun h i
  unfold liftReal complexMap at hh
  simp only [liftReal,inverse,Complex.ofReal_div,Complex.ofReal_sub]
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hρ.ne'),hh]
  ring

theorem inverse_mem (hρ : 0 < ρ) : inverse p ρ x ∈ box n 1 ↔ x ∈ ball p ρ := by
  rw [mem_ball,dist_pi_lt_iff hρ]
  change (∀ i, ‖(inverse p ρ x i : ℂ)‖ < 1) ↔ _
  simp only [Complex.norm_real,Real.norm_eq_abs,inverse,abs_div,abs_of_pos hρ,div_lt_iff₀ hρ,one_mul,
    Real.dist_eq]

variable {A : Fin n → Space n → Mat r} {U K : Set (RealSpace n)} {X : RealSpace n → Vector r}

theorem Solves.scaled (h : Solves U A X) (hu : MapsTo (realMap p ρ) (box n R) U) :
    Solves (box n R) (scaled A p ρ) (X ∘ realMap p ρ) := by
  intro x hx i a
  have he := h _ (hu hx) i a
  have hd := ((hasDerivAt_id' (x i)).const_mul ρ).const_add (p i)
  have hh := he.scomp (h := fun t => p i + ρ*t) (x i) hd
  simpa only [Function.comp_def,map_update,Interior.scaled,map_lift,smul_mulVec,Pi.smul_apply,
    mul_one,smul_eq_mul,Complex.real_smul] using hh

structure Window (A : Fin n → Space n → Mat r) (U : Set (RealSpace n)) where
  center : RealSpace n
  radius : ℝ
  positive : 0 < radius
  inside : MapsTo (realMap center radius) (box n 16) U
  m : ℕ
  d : ℕ
  L : ℕ
  system : ComplexSystem n m 0 d L 16
  left : LeftCoefficients system (scaled A center radius)

namespace Window

variable (P : Window A U)

def inner := ball P.center P.radius

def relation (K : Set (RealSpace n)) : Set (RealSpace (n+(n+n))) :=
  {w | front (Nat.le_add_right n (n+n)) w ∈ K ∧
    liftReal (front (Nat.le_add_right n (n+n)) w) = complexMap P.center P.radius (Grid.join w)}

theorem relation_iff (x : RealSpace n) (z : Space n) :
    Fin.append x (Grid.split z) ∈ P.relation K ↔ x ∈ K ∧ liftReal x = complexMap P.center P.radius z := by
  simp only [relation,mem_ofPred_eq,front_app,Grid.join_split]

theorem source_relation : source (P.relation K) = K ∩ P.inner := by
  ext x
  simp only [source,mem_ofPred_eq,relation_iff,mem_inter_iff]
  constructor
  · rintro ⟨z,hz,hx,he⟩
    rw [inverse_eq P.positive he] at hz
    exact ⟨hx,(inverse_mem P.positive).mp hz⟩
  · rintro ⟨hx,hi⟩
    exact ⟨liftReal (inverse P.center P.radius x),(inverse_mem P.positive).mpr hi,hx,
      by rw [map_lift,map_inverse P.positive]⟩

theorem relation_budget (hK : FiberDescent.SignBudget id K d) :
    FiberDescent.SignBudget id (P.relation K) (d+(n+n+1)) := by
  let f := front (Nat.le_add_right n (n+n))
  have hk : FiberDescent.SignBudget id (f ⁻¹' K) d :=
    SharpLN.Ordinary.budget_affine hK (fun i => MvPolynomial.X (i.castAdd (n+n))) (by simp) (fun _ _ => eval_X _)
  have hl (i : Fin n) : PolyOnReal (fun w => liftReal (f w) i) 1 := PolyOnReal.coord _
  have hz (i : Fin n) : PolyOnReal (fun w : RealSpace (n+(n+n)) => Grid.join w i) 1 := PolyOnReal.pair _ _
  have hr (i : Fin n) :
      PolyOnReal (fun w : RealSpace (n+(n+n)) => complexMap P.center P.radius (Grid.join w) i) 1 := by
    let p : CPoly n := C (P.center i : ℂ) + C (P.radius : ℂ)*MvPolynomial.X i
    have hp : p.totalDegree ≤ 1 := (totalDegree_add ..).trans (max_le (by simp)
      ((totalDegree_mul ..).trans (by simp)))
    simpa only [p,map_add,map_mul,eval_X,eval_C,complexMap] using (PolyOnReal.poly hz p).mono hp
  have he := PolyOnReal.equations hl hr
  simp only [← funext_iff] at he
  exact SharpLN.Ordinary.budget_inter hk he

def format (v : ℕ) := Presentation.format n P.m 0 r 1 P.d P.L n ((v+v)+n)

def degree (b d : ℕ) := Presentation.degree n 0 r 1 P.L (b+1) n (d+(n+n+1))

theorem graph_cost (Q : Pairing n r v b) (hQ : Q.regular K) (hK : FiberDescent.SignBudget id K d)
    (hX : Solves U A X) :
    Psi ((v+v)+n) (valueGraph (K ∩ P.inner) (Q.value X)) (P.format v) (P.degree b d) := by
  rw [← P.source_relation]
  have hr : Q.regular (source (P.relation K)) := by
    rw [P.source_relation]
    exact fun x hx => hQ _ hx.1
  refine local_cost Q hr P.system P.left (P.relation_budget hK) (hX.scaled P.inside) ?_
  intro x z _ hx
  have he := ((P.relation_iff x z).mp hx).2
  exact ⟨inverse P.center P.radius x,inverse_eq P.positive he,by rw [Function.comp_apply,map_inverse P.positive]⟩

end Window

theorem compact_cost (hK : IsCompact K) (hs : FiberDescent.SignBudget id K d)
    (hw : ∀ x ∈ K, ∃ P : Window A U, x ∈ P.inner) (v b : ℕ) :
    ∃ F D, ∀ (Q : Pairing n r v b) (X : RealSpace n → Vector r), Q.regular K → Solves U A X →
      Psi ((v+v)+n) (valueGraph K (Q.value X)) F D := by
  classical
  have h : K ⊆ ⋃ P : Window A U, P.inner := fun x hx => mem_iUnion.mpr (hw x hx)
  obtain ⟨s,hs'⟩ := hK.elim_finite_subcover Window.inner (fun _ => isOpen_ball) h
  let F := max ((v+v)+n) (s.sup fun i => i.format v)
  refine ⟨F,∑ i ∈ s, i.degree b d,fun Q X hQ hX => ?_⟩
  have he : valueGraph K (Q.value X) = ⋃ i ∈ s, valueGraph (K ∩ i.inner) (Q.value X) := by
    ext y
    constructor
    · rintro ⟨hx,hv⟩
      obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (hs' hx)
      exact mem_iUnion₂.mpr ⟨i,hi,⟨hx,hh⟩,hv⟩
    · intro h
      obtain ⟨i,_,⟨hx,_⟩,hv⟩ := mem_iUnion₂.mp h
      exact ⟨hx,hv⟩
  rw [he]
  exact union_cost s _ _ (le_max_left _ _) fun i hi =>
    (i.graph_cost Q hQ hs hX).enlarge ((Finset.le_sup (f := fun P => P.format v) hi).trans
      (le_max_right _ _)) le_rfl

end SharpPeriods.Horizontal.Interior