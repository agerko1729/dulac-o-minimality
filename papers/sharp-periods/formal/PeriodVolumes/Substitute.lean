module

public import PeriodVolumes.Approach
public import PeriodVolumes.Signs

@[expose] public section

/-!
# Substituting slot parameters into a coefficient arrangement

The coefficient vector is existentially quantified. Agreement of
its evaluations with the specified polynomials is tested in all
fiber coordinates. Only one sum of squares is needed.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes Connection MvPolynomial SharpLN.Formula

variable {k m d l F D : ℕ}

/-- All labels, including the upper polynomial, are represented
simultaneously. -/
def Fits (P : Fin (l+2) → RPoly (k+m)) (t : RealSpace k) (s : Arrangement m d l) : Prop :=
  ∀ x i, eval x (poly s i) = eval (Fin.append t x) (P i)

theorem coefficients_exist (P : Fin (l+2) → RPoly (k+m))
    (hp : ∀ i, (P i).totalDegree ≤ d) (t : RealSpace k) :
    ∃ s : Arrangement m d l, Fits P t s := by
  let g : Fin (k+m) → RPoly m := Fin.append (fun i => C (t i)) X
  have hg : ∀ i, (g i).totalDegree ≤ 1 := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;> simp [g]
  let p i := (P i).eval₂ C g
  have hd (i) : (p i).totalDegree ≤ d :=
    (substitution_degree (P i) g hg).trans (by simpa using hp i)
  refine ⟨coefficients d p,fun x i => ?_⟩
  rw [poly_rep p hd]
  have he : (eval x).comp C = RingHom.id ℝ := by ext; simp
  have hx : (fun j => eval x (g j)) = Fin.append t x := by
    refine funext (Fin.addCases (fun j => ?_) (fun j => ?_)) <;> simp [g]
  unfold p
  rw [eval_eval₂, he, hx, eval₂_id]

theorem fits_cost {n : ℕ} {p : RealSpace n → RealSpace k} {b : RealSpace n → RealSpace (arity m d l)}
    (hp : Copy p) (hb : Copy b) (P : Fin (l+2) → RPoly (k+m)) (hP : ∀ i, (P i).totalDegree ≤ d) :
    Psi n {z | Fits P (p z) (decode (b z))} (n+m) (2*(1+d)) := by
  let a := front (Nat.le_add_right n m)
  let x := back (Nat.le_add_left m n)
  have ha : Copy a := Copy.left _ _
  have hx : Copy x := Copy.right _ _
  let C (i : Fin (l+2)) (z) := eval (x z) (poly (decode (b (a z))) i)
  let T (i : Fin (l+2)) (z) := eval (Fin.append (p (a z)) (x z)) (P i)
  have hc (i) : Rep (C i) (1+d) := eval_rep (decode_rep (hb.comp ha)) hx i
  have ht (i) : Rep (T i) (1+d) := (Rep.evaluate ((hp.comp ha).append hx) _ (hP i)).mono (by omega)
  have hh := forall_app (Rep.equalities hc ht)
  simpa only [C,T,a,x,Fits,mem_ofPred_eq,front_app,back_app] using hh

/-- Transfer the weighted limit to a polynomial family. No uniqueness
or choice of its coefficient parametrization is needed. -/
theorem specialize_cost (G : Set (Arrangement m d l)) (hG : Dense G)
    (h : Psi (arity m d l+1) (weightedGraph G) F D)
    (P : Fin (l+2) → RPoly (k+m)) (hP : ∀ i, (P i).totalDegree ≤ d)
    (S : RealSpace k → Set (RealSpace m))
    (hs : ∀ t (s : Arrangement m d l), Fits P t s →
      (∀ x, roof s x = product (labels s) x) ∧
      (∀ x ∈ sphereTwo m, labels s 0 x < 0) ∧ active (labels s) = S t) :
    Psi (k+1) (graph univ (fun t => (volume (S t)).toReal))
      (F+5*arity m d l+m+k+7) (D+17+(l+1)*(d+3)+2*(1+d)) := by
  let v := arity m d l
  let a := front (Nat.le_add_right (k+1) v)
  let t (z) := Fin.init (a z)
  let b := back (Nat.le_add_left v (k+1))
  let i := (Fin.last k).castAdd v
  let p (z) : RealSpace (v+1) := Fin.snoc (b z) (z i)
  have ht : Copy t := (Copy.init _).comp (Copy.left _ _)
  have hb : Copy b := Copy.right _ _
  have hp : Copy p := hb.snoc _
  let W := p ⁻¹' limits (centered G) ∩ {z | Fits P (t z) (decode (b z))}
  have he : graph univ (fun u => (volume (S u)).toReal) =
      {u | ∃ y : RealSpace v, Fin.append u y ∈ W} := by
    ext z
    simp only [graph,W,p,a,b,i,t,mem_univ,true_and,mem_ofPred_eq,mem_inter_iff,
      mem_preimage,front_app,back_app,Fin.append_left]
    constructor
    · intro hz
      obtain ⟨c,hc⟩ := coefficients_exist P hP (Fin.init z)
      have hy : Fits P (Fin.init z) (decode (encode c)) := by rwa [decode_encode]
      obtain ⟨h₁,h₂,h₃⟩ := hs _ _ hy
      exact ⟨encode c,(mem_prepared G _ _ hG h₁ h₂).mpr (by rwa [h₃]),hy⟩
    · rintro ⟨y,hy,hc⟩
      obtain ⟨h₁,h₂,h₃⟩ := hs _ _ hc
      rw [← h₃]
      exact (mem_prepared G _ _ hG h₁ h₂).mp hy
  have hf := fits_cost ht hb P hP
  have hh := (hp.cost (prepared_cost G h)).inter hf
  rw [he]
  exact (project_app hh).enlarge (by omega) (by omega)

end SharpPeriods.Volumes
