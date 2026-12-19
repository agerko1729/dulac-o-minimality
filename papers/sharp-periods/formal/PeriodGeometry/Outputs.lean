module

public import PeriodGeometry.LogPowers
public import PeriodGeometry.Reflection
public import SharpLN.OrdinaryPolynomial

@[expose] public section

/-!
# Complex polynomial outputs on a real log–power chart

The polynomial can involve both the projected data and free
coordinates. This permits equations for algebraic coordinate
changes and clearing nonzero denominators. A finite system of
complex equations costs at most twice the maximum degree.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN.LN SharpLN.Filtration
open SharpLN.Ordinary (coeffs coeffs_eval coeffs_degree)

namespace SharpPeriods.Boxes.LogChart

variable {n m s k q v a d e F D : ℕ} {ι : Type*}

local notation "N" => n+m+(s+q)

/-- The polynomial need only represent the output on the real box. -/
def Output (L : LogChart n m s k q) (f : RealSpace v → RealSpace n → ℂ) (d : ℕ) : Prop :=
  ∃ P : CPoly (v+N), P.totalDegree ≤ d ∧
    ∀ y x, x ∈ realBox n s → eval (liftReal (Fin.append y (L.data x))) P = f y x

namespace Output

variable {L : LogChart n m s k q} {f g : RealSpace v → RealSpace n → ℂ}

theorem mono (h : L.Output f d) (hd : d ≤ e) : L.Output f e := by
  obtain ⟨P,hP,h⟩ := h
  exact ⟨P,hP.trans hd,h⟩

theorem congr (h : L.Output f d) (he : ∀ y x, x ∈ realBox n s → f y x = g y x) :
    L.Output g d := by
  obtain ⟨P,hP,h⟩ := h
  exact ⟨P,hP,fun y x hx => (h y x hx).trans (he y x hx)⟩

theorem const (c : ℂ) : L.Output (fun (_ : RealSpace v) _ => c) 0 :=
  ⟨C c, by simp, by simp⟩

theorem coord (i : Fin N) : L.Output (fun (_ : RealSpace v) x => ↑(L.data x i)) 1 :=
  ⟨X (i.natAdd v), by simp, by simp [liftReal]⟩

theorem arg (i : Fin n) : L.Output (fun (_ : RealSpace v) x => ↑(x i)) 1 := by
  simpa only [data_argument] using coord (L := L) (v := v) (argument i)

theorem free (i : Fin v) : L.Output (fun y _ => ↑(y i)) 1 :=
  ⟨X (i.castAdd N), by simp, by simp [liftReal]⟩

theorem add (h : L.Output f d) (h' : L.Output g d) :
    L.Output (fun y x => f y x + g y x) d := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,h'⟩ := h'
  exact ⟨P+Q, (totalDegree_add ..).trans (max_le hP hQ), by intro y x hx; rw [eval_add,h y x hx,h' y x hx]⟩

theorem sub (h : L.Output f d) (h' : L.Output g d) :
    L.Output (fun y x => f y x - g y x) d := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,h'⟩ := h'
  exact ⟨P-Q, (totalDegree_sub ..).trans (max_le hP hQ), by intro y x hx; rw [eval_sub,h y x hx,h' y x hx]⟩

theorem mul (h : L.Output f d) (h' : L.Output g e) :
    L.Output (fun y x => f y x * g y x) (d+e) := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,h'⟩ := h'
  exact ⟨P*Q, (totalDegree_mul ..).trans (Nat.add_le_add hP hQ),
    by intro y x hx; rw [eval_mul,h y x hx,h' y x hx]⟩

theorem scale (h : L.Output f d) (c : ℂ) : L.Output (fun y x => c * f y x) d := by
  simpa only [zero_add] using (const c).mul h

theorem pow (h : L.Output f d) (l : ℕ) :
    L.Output (fun y x => f y x ^ l) (l*d) := by
  obtain ⟨P,hP,h⟩ := h
  exact ⟨P^l, (totalDegree_pow ..).trans (Nat.mul_le_mul_left l hP),
    by intro y x hx; rw [eval_pow,h y x hx]⟩

theorem conj (h : L.Output f d) : L.Output (fun y x => star (f y x)) d := by
  obtain ⟨P,hP,h⟩ := h
  refine ⟨map (starRingEnd ℂ) P, ?_, ?_⟩
  · rw [totalDegree, support_map_of_injective _ (starRingEnd ℂ).injective]
    exact hP
  · intro y x hx
    let u := liftReal (Fin.append y (L.data x))
    have he : (starRingEnd ℂ) ∘ u = u := by ext i; simp [u, liftReal]
    have hc := map_eval (starRingEnd ℂ) u P
    rw [he] at hc
    exact hc.symm.trans (congrArg star (h y x hx))

theorem sum (t : Finset ι) {f : ι → RealSpace v → RealSpace n → ℂ}
    (h : ∀ i ∈ t, L.Output (f i) d) : L.Output (fun y x => ∑ i ∈ t, f i y x) d := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (const (L := L) (v := v) 0).mono (Nat.zero_le d)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem prod (t : Finset ι) {f : ι → RealSpace v → RealSpace n → ℂ}
    (h : ∀ i ∈ t, L.Output (f i) d) :
    L.Output (fun y x => ∏ i ∈ t, f i y x) (t.card*d) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (L := L) (v := v) 1
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    exact ((h i (by simp)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).mono (by omega)

theorem polynomial {f : Fin a → RealSpace v → RealSpace n → ℂ} (h : ∀ i, L.Output (f i) d)
    (p : CPoly a) : L.Output (fun y x => eval (fun i => f i y x) p) (p.totalDegree*d) := by
  choose w hw he using h
  refine ⟨p.eval₂ C w, SharpLN.Polynomial.degree_subst _ _ hw, ?_⟩
  intro y x hx
  have hc : (eval (liftReal (Fin.append y (L.data x)))).comp C = RingHom.id ℂ := by ext; simp
  rw [eval_eval₂, hc, funext (fun i => he i y x hx), eval₂_id]

end Output

variable {L : LogChart n m s k q}

private theorem constraints [Fintype ι] {f : ι → RealSpace v → RealSpace n → ℂ}
    (h : ∀ i, L.Output (f i) d) :
    ∃ S : Set (RealSpace (v+N)), Psi (v+N) S (v+N) (2*d) ∧
      ∀ y x, x ∈ realBox n s → (Fin.append y (L.data x) ∈ S ↔ ∀ i, f i y x = 0) := by
  choose P hP he using h
  let p : ι ⊕ ι → RPoly (v+N) :=
    Sum.elim (fun i => coeffs Complex.reCLM (P i)) (fun i => coeffs Complex.imCLM (P i))
  have hp (i) : (p i).totalDegree ≤ d := by cases i <;> exact (coeffs_degree ..).trans (hP _)
  refine ⟨_, equations_cost p hp, fun y x hx => ?_⟩
  simp only [mem_ofPred_eq, Sum.forall, p, Sum.elim_inl, Sum.elim_inr, coeffs_eval]
  change ((∀ i, (eval (liftReal (Fin.append y (L.data x))) (P i)).re = 0) ∧
    (∀ i, (eval (liftReal (Fin.append y (L.data x))) (P i)).im = 0)) ↔ _
  simp only [he _ y x hx, Complex.ext_iff, Complex.zero_re, Complex.zero_im, forall_and]

theorem outputs_cost [Fintype ι] {f : ι → RealSpace v → RealSpace n → ℂ}
    (h : ∀ i, L.Output (f i) d) :
    Psi v {y | ∃ x ∈ realBox n s, ∀ i, f i y x = 0}
      (max k (n+m+2)+(s+q)+v) (1+3*(s+q)+2*d) := by
  obtain ⟨S,hS,he⟩ := constraints h
  have hset : {y | ∃ x ∈ realBox n s, ∀ i, f i y x = 0} = L.image S := by
    ext y
    exact exists_congr fun x => and_congr_right fun hx => (he y x hx).symm
  rw [hset]
  exact (L.image_cost hS).enlarge (by omega) le_rfl

/-- Allow a predicate such as a sector or a branch component test
on any list of polynomial outputs. Imaginary parts may be selected
by multiplying an output by minus the imaginary unit. -/
theorem restricted_cost [Fintype ι] {f : ι → RealSpace v → RealSpace n → ℂ}
    {g : Fin a → RealSpace v → RealSpace n → ℂ} {W : Set (RealSpace a)}
    (hf : ∀ i, L.Output (f i) d) (hg : ∀ j, L.Output (g j) e) (hw : Psi a W F D) :
    Psi v {y | ∃ x ∈ realBox n s, (fun j => (g j y x).re) ∈ W ∧ ∀ i, f i y x = 0}
      (max (max k (n+m+2)) (F+n+m)+(s+q)+v)
      (1+3*(s+q)+(D+2*max 1 e)+2*d) := by
  obtain ⟨S,hS,he⟩ := constraints hf
  choose P hP hval using hg
  let p j := coeffs Complex.reCLM (P j)
  let U := {z : RealSpace (v+N) | (fun j => eval z (p j)) ∈ W}
  have hU : Psi _ U (F+(v+N)) (D+2*max 1 e) :=
    polynomial_pullback hw p (fun j => (coeffs_degree ..).trans (hP j))
  have hu y x (hx : x ∈ realBox n s) :
      Fin.append y (L.data x) ∈ U ↔ (fun j => (g j y x).re) ∈ W := by
    have h j : eval (Fin.append y (L.data x)) (p j) = (g j y x).re :=
      (coeffs_eval ..).trans (congrArg Complex.re (hval j y x hx))
    simp only [U, mem_ofPred_eq, h]
  have hset : {y | ∃ x ∈ realBox n s, (fun j => (g j y x).re) ∈ W ∧ ∀ i, f i y x = 0} =
      L.image (U ∩ S) := by
    ext y
    exact exists_congr fun x => and_congr_right fun hx => and_congr (hu y x hx).symm (he y x hx).symm
  rw [hset]
  exact (L.image_cost (hU.inter hS)).enlarge (by omega) (by omega)

end SharpPeriods.Boxes.LogChart
