module

public import PeriodGeometry.InteriorCost
public import PeriodGeometry.Model

@[expose] public section

/-!
# Interior rational systems

A full differentiable solution of a rational system extends
holomorphically on small polydiscs. On each compact
semialgebraic subset of the regular real locus the graph
of any rational pairing has bounded charges, uniform in
the solution. Flatness of the rational matrices and
existence of a basis of solutions are unnecessary.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Matrix Filter SharpLN SharpLN.LN SharpPeriods.Boxes
open SharpPeriods.Exponential SharpPeriods.AlgebraicChart MvPolynomial
open scoped Topology

namespace SharpPeriods.Horizontal.Interior

variable {n r v b d : ℕ} {U K : Set (RealSpace n)} {A : Fin n → Space n → Mat r}
    {X : RealSpace n → Vector r}

theorem Solves.of_fderiv (hd : ∀ x ∈ U, ∀ i, DifferentiableAt ℝ (fun y => X y i) x)
    (he : ∀ x ∈ U, ∀ j i, fderiv ℝ (fun y => X y i) x (Pi.single j 1) = (A j (liftReal x) *ᵥ X x) i) :
    Solves U A X := by
  intro x hx j i
  rw [← he x hx]
  have hh : HasFDerivAt (fun y => X y i) (fderiv ℝ (fun y => X y i) x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]
    exact (hd x hx i).hasFDerivAt
  exact hh.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))

abbrev Rational (n r : ℕ) := Fin n → Fin r → Fin r → Fraction n

namespace Rational

variable (F : Rational n r) (p : RealSpace n) (ρ : ℝ)

def coefficient (i : Fin n) := values (F i)

def regular (z : Space n) : Prop := ∀ i a b, (F i a b).regular z

theorem eventually_regular {z : Space n} (hz : F.regular z) : ∀ᶠ w in 𝓝 z, F.regular w := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  exact (eval_analytic (F i a b).den z).continuousAt.eventually_ne (hz i a b)

theorem radius (ho : IsOpen U) (hp : p ∈ U) (hf : F.regular (liftReal p)) :
    ∃ t : ℝ, 0 < t ∧ MapsTo (realMap p t) (box n 16) U ∧
      ∀ z ∈ polydisc n 32, F.regular (complexMap p t z) := by
  let realPart := fun w : Space n => fun i => (w i).re
  have hc : Continuous realPart := continuous_pi fun _ => Complex.continuous_re.comp (continuous_apply _)
  have he : realPart (liftReal p) ∈ U := hp
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hc.continuousAt (ho.mem_nhds he)) (F.eventually_regular hf))
  let t := R/32
  have ht : 0 < t := by positivity
  have hh {z : Space n} (hz : z ∈ polydisc n 32) : complexMap p t z ∈ ball (liftReal p) R := by
    rw [mem_ball,dist_pi_lt_iff hR]
    intro i
    simp only [dist_eq_norm,complexMap,liftReal,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht]
    exact (mul_lt_mul_of_pos_left (hz i) ht).trans_eq (by unfold t; ring)
  refine ⟨t,ht,?_,fun _ hz => (hsub (hh hz)).2⟩
  intro x hx
  have hz : liftReal x ∈ polydisc n 32 := fun i => (hx i).trans (by norm_num)
  have h := (hsub (hh hz)).1
  rw [map_lift] at h
  exact h

def affinePoly (i : Fin n) : CPoly n := C (p i : ℂ) + C (ρ : ℂ)*MvPolynomial.X i

theorem affine_eq (i : Fin n) : (fun z => complexMap p ρ z i) = (fun z => eval z (affinePoly p ρ i)) := by
  ext z
  simp [affinePoly,complexMap]

def initialChain : Chain n n (polydisc n 32) where
  value := complexMap p ρ
  analytic _ _ := AnalyticAt.pi fun i => by rw [affine_eq]; exact eval_analytic _ _
  rule i j := rename (Fin.castAdd n) (pderiv j (affinePoly p ρ i))
  eqn z _ i j := by
    rw [affine_eq,direction_eval,eval_rename]
    have h : Fin.append z (complexMap p ρ z) ∘ Fin.castAdd n = z := funext fun _ => Fin.append_left ..
    rw [h]

def listing (u : Fin (n*(r*r))) : Fraction n :=
  let x := finProdFinEquiv.symm u
  let y := finProdFinEquiv.symm x.2
  let f := F x.1 y.1 y.2
  ⟨C (ρ : ℂ)*f.num,f.den⟩

theorem listing_entry (x : Space n) (i : Fin n) (a b : Fin r) :
    (F.listing ρ (Affine.Model.index i a b)).value x = (ρ : ℂ) * F.coefficient i x a b := by
  simp only [listing,Affine.Model.index,Equiv.symm_apply_apply,Fraction.value,map_mul,eval_C,
    coefficient,values,mul_div_assoc]

theorem window (ho : IsOpen U) (hp : p ∈ U) (hf : F.regular (liftReal p)) :
    ∃ P : Window F.coefficient U, p ∈ P.inner := by
  obtain ⟨t,ht,hi,hr⟩ := F.radius p ho hp hf
  have hb : (initialChain p t).Regular (F.listing t) := fun z hz _ => hr z hz _ _ _
  let C := (initialChain p t).extend (F.listing t) hb
  have hu : closedBall (0 : Space n) 16 ⊆ polydisc n 32 := by
    intro z hz i
    rw [mem_closedBall,dist_pi_le_iff (by norm_num)] at hz
    have h : ‖z i‖ ≤ 16 := by simpa using hz i
    exact h.trans_lt (by norm_num)
  obtain ⟨B,H,hH⟩ := C.exists_system (Nat.zero_le n) hu (by norm_num)
  have h : LeftCoefficients H (scaled F.coefficient p t) := by
    refine ⟨fun i a b => Chain.extIndex (Affine.Model.index i a b),fun z _ i a b => ?_⟩
    rw [hH]
    unfold C
    rw [Chain.extend_value,listing_entry]
    rfl
  exact ⟨⟨p,t,ht,hi,_,_,_,H,h⟩,mem_ball_self ht⟩

theorem compact_cost (ho : IsOpen U) (hK : IsCompact K) (hsub : K ⊆ U) (hs : FiberDescent.SignBudget id K d)
    (hr : ∀ x ∈ K, F.regular (liftReal x)) (v b : ℕ) :
    ∃ f e, ∀ (Q : Pairing n r v b) (X : RealSpace n → Vector r), Q.regular K → Solves U F.coefficient X →
      Psi ((v+v)+n) (valueGraph K (Q.value X)) f e :=
  Interior.compact_cost hK hs (fun x hx => F.window x ho (hsub hx) (hr x hx)) v b

end Rational

end SharpPeriods.Horizontal.Interior