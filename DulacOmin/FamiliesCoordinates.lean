module

public import DulacOmin.FamiliesPolynomial

@[expose] public section

/-!
# Polynomial fields in linear coordinates

A fixed change of basis preserves the class of fields of uniformly
bounded degree. The same argument interprets a polynomial jointly
in parameter and phase variables.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Connector Hilbert16.Interior.Bridge
namespace DulacOmin

variable {A : Type} {d : ℕ} {T : Set Atom}

def frameField (e : Plane ≃L[ℝ] Plane) (V : A × Plane → Plane) (w : A × Plane) :=
  e.symm (V (w.1, e w.2))

def ScalarFamily (f : A × Plane → ℝ) : Prop :=
  ∃ d : ℕ, ∀ a, ∃ P : Poly, P.totalDegree ≤ d ∧ ∀ w, f (a, w) = eval P w

namespace ScalarFamily

variable {f g : A × Plane → ℝ}

theorem parameter (h : A → ℝ) : ScalarFamily (fun w => h w.1) :=
  ⟨0, fun a => ⟨MvPolynomial.C (h a), by simp, fun _ => by simp [eval]⟩⟩

theorem const (c : ℝ) : ScalarFamily (fun _ : A × Plane => c) := parameter (fun _ => c)

theorem xcoord : ScalarFamily (fun w : A × Plane => w.2.1) :=
  ⟨1, fun _ => ⟨MvPolynomial.X 0, by simp, fun _ => by simp [eval]⟩⟩

theorem ycoord : ScalarFamily (fun w : A × Plane => w.2.2) :=
  ⟨1, fun _ => ⟨MvPolynomial.X 1, by simp, fun _ => by simp [eval]⟩⟩

theorem add (hf : ScalarFamily f) (hg : ScalarFamily g) : ScalarFamily (fun w => f w + g w) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m, fun a => ?_⟩
  obtain ⟨P, hP, hP'⟩ := hn a
  obtain ⟨Q, hQ, hQ'⟩ := hm a
  exact ⟨P + Q, (MvPolynomial.totalDegree_add _ _).trans (max_le_max hP hQ),
    fun w => by simp [hP', hQ', eval]⟩

theorem mul (hf : ScalarFamily f) (hg : ScalarFamily g) : ScalarFamily (fun w => f w * g w) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨n + m, fun a => ?_⟩
  obtain ⟨P, hP, hP'⟩ := hn a
  obtain ⟨Q, hQ, hQ'⟩ := hm a
  exact ⟨P * Q, (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP hQ),
    fun w => by simp [hP', hQ', eval]⟩

theorem pow (hf : ScalarFamily f) (n : ℕ) : ScalarFamily (fun w => f w ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (A := A) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type} {f : ι → A × Plane → ℝ} (s : Finset ι)
    (h : ∀ i, ScalarFamily (f i)) : ScalarFamily (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (A := A) 0)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem linear (l : Plane →L[ℝ] ℝ) (hf : ScalarFamily f) (hg : ScalarFamily g) :
    ScalarFamily (fun w => l (f w, g w)) := by
  have he (x y : ℝ) : l (x, y) = x * l (1, 0) + y * l (0, 1) := by
    rw [show (x, y) = x • ((1, 0) : Plane) + y • ((0, 1) : Plane) by ext <;> simp,
      map_add, map_smul, map_smul]
    rfl
  have h := (hf.mul (const (l (1, 0)))).add (hg.mul (const (l (0, 1))))
  exact (congrArg ScalarFamily (funext fun w => (he (f w) (g w)).symm)).mp h

theorem array (p : A → Coeff d) (hf : ScalarFamily f) (hg : ScalarFamily g) :
    ScalarFamily (fun w => val (p w.1) (f w, g w)) :=
  sum Finset.univ (fun i : Mon d =>
    ((parameter (fun a => p a i)).mul (hf.pow i.1.val)).mul (hg.pow i.2.val))

theorem field (hf : ScalarFamily f) (hg : ScalarFamily g) :
    ∃ d, PolynomialFamily d (fun w => (f w, g w)) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m, .of_polys fun a => ?_⟩
  obtain ⟨P, hP, hP'⟩ := hn a
  obtain ⟨Q, hQ, hQ'⟩ := hm a
  exact ⟨P, Q, hP.trans (le_max_left _ _), hQ.trans (le_max_right _ _),
    funext fun w => Prod.ext (hP' w) (hQ' w)⟩

end ScalarFamily

theorem PolynomialFamily.frame {V : A × Plane → Plane} (hp : PolynomialFamily d V)
    (e : Plane ≃L[ℝ] Plane) : ∃ m, PolynomialFamily m (frameField e V) := by
  choose q hq using hp
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hh (l : Plane →L[ℝ] ℝ) : ScalarFamily (fun w : A × Plane => l (e w.2)) :=
    .linear (l.comp e.toContinuousLinearMap) .xcoord .ycoord
  have hf (l : Plane →L[ℝ] ℝ) : ScalarFamily (fun w : A × Plane => l (frameField e V w)) := by
    have h := ScalarFamily.linear (l.comp e.symm.toContinuousLinearMap)
      (ScalarFamily.array (fun a => (q a).1) (hh X) (hh Y))
      (ScalarFamily.array (fun a => (q a).2) (hh X) (hh Y))
    have he : (fun w : A × Plane => l (frameField e V w)) =
        fun w : A × Plane => l (e.symm (system (q w.1) (e w.2))) :=
      funext fun w => congrArg (l ∘ e.symm) (congrFun (hq w.1) (e w.2))
    rw [he]
    exact h
  exact (hf X).field (hf Y)

/-- Parameters and the two phase variables have disjoint index sets. -/
abbrev JointPoly (n : ℕ) := MvPolynomial (Fin n ⊕ Fin 2) ℝ

def jointVal {n : ℕ} (P : JointPoly n) (w : (Fin n → ℝ) × Plane) :=
  MvPolynomial.eval (Sum.elim w.1 ![w.2.1, w.2.2]) P

def jointField {n : ℕ} (P Q : JointPoly n) (w : (Fin n → ℝ) × Plane) :=
  (jointVal P w, jointVal Q w)

theorem jointVal_properties {n : ℕ} (P : JointPoly n) :
    ScalarFamily (jointVal P) ∧ AnalyticOnNhd ℝ (jointVal P) univ ∧ Code T univ (jointVal P) := by
  let F := fun (i : Fin n ⊕ Fin 2) (w : (Fin n → ℝ) × Plane) => Sum.elim w.1 ![w.2.1, w.2.2] i
  have hF (i : Fin n ⊕ Fin 2) :
      ScalarFamily (F i) ∧ AnalyticOnNhd ℝ (F i) univ ∧ Code T univ (F i) := by
    cases i with
    | inl j =>
      let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      exact ⟨.parameter p, fun _ _ => (p.analyticAt _).comp analyticAt_fst, Code.first.proj j⟩
    | inr j =>
      fin_cases j
      · exact ⟨.xcoord, fun _ _ => analyticAt_fst.comp analyticAt_snd, Code.second.fst⟩
      exact ⟨.ycoord, fun _ _ => analyticAt_snd.comp analyticAt_snd, Code.second.snd⟩
  induction P using MvPolynomial.induction_on with
  | C r =>
    have he : jointVal (MvPolynomial.C r : JointPoly n) = fun _ => r := by ext; simp [jointVal]
    rw [he]
    exact ⟨.const r, fun _ _ => analyticAt_const, Code.const r⟩
  | add p q hp hq =>
    have he : jointVal (p + q) = fun w => jointVal p w + jointVal q w := by ext; simp [jointVal]
    rw [he]
    exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, hp.2.2.add hq.2.2⟩
  | mul_X p i hp =>
    have he : jointVal (p * MvPolynomial.X i) = fun w => jointVal p w * F i w := by
      ext; simp [jointVal, F]
    rw [he]
    exact ⟨hp.1.mul (hF i).1, hp.2.1.mul (hF i).2.1, hp.2.2.mul (hF i).2.2⟩

theorem jointField_properties {n : ℕ} (P Q : JointPoly n) :
    (∃ d, PolynomialFamily d (jointField P Q)) ∧ AnalyticOnNhd ℝ (jointField P Q) univ ∧
      DefMap T univ (jointField P Q) := by
  obtain ⟨h, ha, hc⟩ := jointVal_properties (T := T) P
  obtain ⟨k, ka, kc⟩ := jointVal_properties (T := T) Q
  exact ⟨h.field k, ha.prod ka, Definable.graph (ha.prod ka) (hc.pair kc)⟩

end DulacOmin
