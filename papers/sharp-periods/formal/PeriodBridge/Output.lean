module

public import PeriodBridge.Germ
public import PeriodVolumes.Logic

@[expose] public section

/-!
# Encoding the real scalar as a complex value

The analytic estimates put values before arguments and include
the imaginary part. Insert a zero imaginary part and move the
real value to the last coordinate used by the integral statements.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Set MvPolynomial SharpPeriods.Horizontal

variable {n r b F E : ℕ} {D : Data n r} {U : Set (RealSpace n)} {f : RealSpace n → RealSpace r}
  {w : RealSpace n → ℝ} {L : Fin r → RPoly n}

def pair (hb : D.den.totalDegree ≤ b) (hl : ∀ i, (L i).totalDegree ≤ b) : Pairing n r 1 b where
  numerator _ i := extend n (L i)
  denominator _ := extend n D.den
  deg_num _ i := by rw [extend_degree]; exact hl i
  deg_den _ := by rw [extend_degree]; exact hb

def scalar (y : ℝ) : RealSpace (1+1) := Fin.append (fun _ : Fin 1 => y) (fun _ : Fin 1 => 0)

theorem scalar_inj : Function.Injective scalar := by
  intro x y h
  exact congrFun h 0

variable (hb : D.den.totalDegree ≤ b) (hl : ∀ i, (L i).totalDegree ≤ b)

theorem pair_regular (hs : U ⊆ D.regular) : (pair hb hl).regular U :=
  fun x hx _ => (base_real D x).mpr (hs hx)

theorem pair_value (hw : Evaluates D U f L w) {x : RealSpace n} (hx : x ∈ U)
    (hn : x ∈ D.regular) :
    (pair hb hl).value (raised f) x = scalar (w x) := by
  have hv (i : Fin 1) : (pair hb hl).pair x (raised f x) i = (w x : ℂ) :=
    value_real hw hx hn (Z := fun _ => raised f x) rfl
  rw [Pairing.value, show (pair hb hl).pair x (raised f x) = fun _ => (w x : ℂ) from funext hv]
  rfl

def copying (n : ℕ) : Fin ((1+1)+n) → RPoly (n+1) :=
  Fin.append (Fin.append (fun _ : Fin 1 => X (Fin.last n)) (fun _ : Fin 1 => 0))
    (fun j => X j.castSucc)

theorem copying_degree (i : Fin ((1+1)+n)) : (copying n i).totalDegree ≤ 1 := by
  refine Fin.addCases (m := 1+1) (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (m := 1) (n := 1) (fun k => ?_) (fun k => ?_) j <;>
      simp only [copying, Fin.append_left, Fin.append_right, totalDegree_X, totalDegree_zero, le_refl, Nat.zero_le]
  · simp [copying]

theorem copying_eval (z : RealSpace (n+1)) :
    (fun i => eval z (copying n i)) = Fin.append (scalar (z (Fin.last n))) (Fin.init z) := by
  funext i
  refine Fin.addCases (m := 1+1) (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (m := 1) (n := 1) (fun k => ?_) (fun k => ?_) j <;>
      simp only [copying, scalar, Fin.append_left, Fin.append_right, eval_X, map_zero]
  · simp [copying, Fin.init]

theorem scalar_cost (hw : Evaluates D U f L w) (hs : U ⊆ D.regular)
    (hp : Psi _ (valueGraph U ((pair hb hl).value (raised f))) F E) :
    Psi (n+1) (Volumes.graph U w) (F+(n+1)) (E+2) := by
  have he : Volumes.graph U w =
      {z | (fun i => eval z (copying n i)) ∈ valueGraph U ((pair hb hl).value (raised f))} := by
    ext z
    simp only [Volumes.graph, mem_ofPred_eq, copying_eval, mem_valueGraph]
    exact and_congr_right fun hx => by rw [pair_value hb hl hw hx (hs hx), scalar_inj.eq_iff]
  rw [he]
  exact polynomial_pullback hp _ copying_degree

end SharpPeriods.Bridge
