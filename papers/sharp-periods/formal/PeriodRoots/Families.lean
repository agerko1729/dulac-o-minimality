module

public import PeriodRoots.Complex
public import PeriodGeometry.ChartSigns
public import PeriodVolumes.Polynomial

@[expose] public section

/-!
# Polynomial maps on real parameter space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.AlgebraicChart

variable {k d e : ℕ} {ι : Type} {f g : RealSpace k → ℂ}

theorem poly_const (c : ℂ) : PolyOnReal (fun _ : RealSpace k => c) d :=
  ⟨C c,by simp,by simp⟩

theorem poly_add (h : PolyOnReal f d) (h' : PolyOnReal g d) : PolyOnReal (fun x => f x+g x) d := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,he'⟩ := h'
  exact ⟨p+q,(totalDegree_add ..).trans (max_le hp hq),fun x => by rw [map_add,he,he']⟩

theorem poly_div (h : PolyOnReal f d) (c : ℂ) : PolyOnReal (fun x => f x / c) d := by
  simpa only [Nat.add_zero,div_eq_mul_inv] using h.mul (poly_const (d := 0) c⁻¹)

theorem poly_star (h : PolyOnReal f d) : PolyOnReal (fun x => star (f x)) d := by
  obtain ⟨p,hp,he⟩ := h
  let q := MvPolynomial.map (starRingEnd ℂ) p
  have hd : q.totalDegree ≤ p.totalDegree := by
    refine Finset.sup_le fun u hu => le_totalDegree ?_
    simpa [q,mem_support_iff,coeff_map] using hu
  refine ⟨q,hd.trans hp,fun x => ?_⟩
  have hz : (starRingEnd ℂ) ∘ liftReal x = liftReal x := by ext; simp [liftReal]
  have hh := map_eval (starRingEnd ℂ) (liftReal x) p
  rw [hz,he] at hh
  exact hh.symm

theorem poly_re (h : PolyOnReal f d) : Volumes.Rep (fun x => (f x).re) d := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨rp k p,(SharpLN.Ordinary.coeffs_degree ..).trans hp,fun x => ?_⟩
  exact (SharpLN.Ordinary.coeffs_eval ..).trans (congrArg Complex.re (he x))

theorem poly_diff (h : PolyOnReal f d) : Differentiable ℝ f := by
  obtain ⟨p,hp,he⟩ := h
  have hf : f = fun x => eval (liftReal x) p := (funext he).symm
  rw [hf]
  clear hf he hp
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (Complex.ofRealCLM.differentiable.comp (differentiable_apply i))

variable {F : ι → RealSpace k → ℂ}

theorem poly_sum (t : Finset ι) (h : ∀ i ∈ t, PolyOnReal (F i) d) :
    PolyOnReal (fun x => ∑ i ∈ t, F i x) d := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using poly_const (d := d) (k := k) 0
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact poly_add (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem poly_prod (t : Finset ι) (h : ∀ i ∈ t, PolyOnReal (F i) d) :
    PolyOnReal (fun x => ∏ i ∈ t, F i x) (t.card*d) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using poly_const (d := 0) (k := k) 1
  | @insert i t hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,add_mul,one_mul,Nat.add_comm (t.card*d)]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end SharpPeriods.Roots
