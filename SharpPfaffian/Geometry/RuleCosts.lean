module

public import SharpPfaffian.Geometry.Regular
public import SharpPfaffian.Geometry.Distance

@[expose] public section

/-!
# Contact kernels from partial coefficient graphs

At any point of the open restriction a tuple of witnesses
records the values of the coefficients of a row. A single
quadratic equation tests the velocity against that row.
No extension of a coefficient outside its domain is charged.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration SmoothSA Set

set_option autoImplicit false

noncomputable section

variable {p n m F D : ℕ} {A : Assignment}

/-- The linear functional with the prescribed coefficients. -/
def linearForm (p : ℕ) : RealSpace p →L[ℝ] (RealSpace p →L[ℝ] ℝ) :=
  ∑ i : Fin p, (ContinuousLinearMap.proj i : RealSpace p →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : RealSpace p →L[ℝ] ℝ)

theorem linearForm_apply (x y : RealSpace p) : linearForm p x y = ∑ i, x i * y i := by
  simp [linearForm,smul_eq_mul]

/-- A graph test agrees with a prescribed function on W. -/
def GraphCost (A : Assignment) (W : Set (RealSpace m)) (f : RealSpace m → ℝ) (F D : ℕ) :=
  ∃ X : Set (RealSpace (m+1)), Cost A (m+1) X F D ∧ ∀ x ∈ W, ∀ y, Fin.snoc x y ∈ X ↔ y = f x

theorem cost_eq {f g : RealSpace n → ℝ} (hf : BExpr D f) (hg : BExpr D g) :
    Cost A n {x | f x = g x} n D := by
  obtain ⟨p,hp,he⟩ := hf.sub hg
  have h : {x | f x = g x} = zeros p := by ext; simp [zeros,he,sub_eq_zero]
  rw [h]; exact (Cost.poly p).enlarge le_rfl hp

theorem GraphCost.mono {W : Set (RealSpace m)} {f : RealSpace m → ℝ} {G d : ℕ}
    (h : GraphCost A W f F D) (hf : F ≤ G) (hd : D ≤ d) : GraphCost A W f G d := by
  obtain ⟨X,hX,he⟩ := h
  exact ⟨X,hX.enlarge hf hd,he⟩

theorem dot_kernel {W : Set (RealSpace m)} {r : RealSpace m → RealSpace p}
    (e : Fin p ↪ Fin m) (j : Fin m) (hm : m+1 ≤ F)
    (hc : ∀ k, GraphCost A W (fun x => r x k) F D) :
    ∃ X : Set (RealSpace (m+m)), Cost A (m+m) X (F+m+m+p) (p*(D+2)+2) ∧
      ∀ x ∈ W, ∀ v, join (x,v) ∈ X ↔ v j = ∑ k, r x k * v (e k) := by
  choose R hR hr using hc
  let X : Set (RealSpace (m+m)) := {z | ∃ y : RealSpace p,
    (∀ k, Fin.snoc (project (left m m) z) (y k) ∈ R k) ∧
    project (right m m) z j = ∑ k, y k * project (right m m) z (e k)}
  refine ⟨X,?_,?_⟩
  · let a := m+m+p
    let ix := (left m m).trans (left (m+m) p)
    let iv := (right m m).trans (left (m+m) p)
    let iy := right (m+m) p
    let ψ (k : Fin p) (z : RealSpace a) := Fin.snoc (project ix z) (z (iy k)) ∈ R k
    have hψ (k : Fin p) : Cost A a {z | ψ k z} (F+a) (D+2) := by
      let σ : Fin (m+1) → Formula.Arg a := Fin.snoc (fun i => .inl (ix i)) (.inl (iy k))
      have he (z) : Formula.args σ z = Fin.snoc (project ix z) (z (iy k)) := by
        refine funext (Fin.lastCases ?_ (fun i => ?_))
        · simp [Formula.args,σ]
        · simp [Formula.args,σ,Presentation.project]
      have h := Formula.pullback (hR k) hm σ
      change Cost A a {z | Formula.args σ z ∈ R k} _ _ at h
      simp only [he] at h
      exact h
    have hh := cost_every ψ (by omega) hψ
    have heq : Cost A a {z | z (iv j) = ∑ k, z (iy k) * z (iv (e k))} a 2 :=
      cost_eq ((BExpr.var _).mono (by omega)) (BExpr.sum fun k => (BExpr.var _).mul (BExpr.var _))
    unfold X
    apply exists_vector
    exact (hh.inter heq).enlarge (by unfold a; omega) (by simp)
  · intro x hx v
    simp only [X,mem_ofPred_eq,left_join,right_join]
    constructor
    · rintro ⟨y,hy,he⟩
      have hy' : y = r x := funext fun k => (hr k x hx _).mp (hy k)
      rwa [hy'] at he
    · exact fun he => ⟨r x,fun k => (hr k x hx _).mpr rfl,he⟩

variable {W : Set (RealSpace (p+n))} {g : RealSpace p → RealSpace n}
  {q : Fin n → RealSpace (p+n) → RealSpace p →L[ℝ] ℝ}

theorem Regular.kernels (h : Regular W g q)
    (r : Fin n → RealSpace (p+n) → RealSpace p)
    (hm : p+n+1 ≤ F) (hc : ∀ i k, GraphCost A W (fun x => r i x k) F D)
    (he : ∀ i x, x ∈ W → ∀ v, q i x v = ∑ k, r i x k * v k) :
    Kernels A h.model (F+(p+n)+(p+n)+p) (p*(D+2)+2) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · exact ⟨univ,cost_univ (by omega),fun _ _ _ => by simp [Regular.model,Regular.rows]⟩
  · obtain ⟨X,hX,he'⟩ := dot_kernel (left p n) (right p n i) hm (hc i)
    refine ⟨X,hX,fun x hx v => ?_⟩
    rw [he' _ hx]
    simp only [Regular.model,Regular.rows,Fin.append_right]
    change _ ↔ v (right p n i) - q i x (project (left p n) v) = 0
    rw [he i x hx,sub_eq_zero]
    rfl

end
end SharpLN.Triangular
