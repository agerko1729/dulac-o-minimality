module

public import PeriodGeometry.MatrixLog
public import PeriodGeometry.Cover

@[expose] public section

/-!
# Generators of a logarithmic fiber

An equality checked after one positive circuit in each lifted
coordinate propagates to all points over the same parameter.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes.Cover

variable {n s : ℕ} {R : ℝ} {α : Type*}

def circuit (h : s ≤ n) (j : Fin s) : Space n := Pi.single (Fin.castLE h j) turn

theorem proj_circuit (h : s ≤ n) (j : Fin s) (w : Space n) :
    proj s (w+circuit h j) = proj s w := by
  ext i
  by_cases hi : i = Fin.castLE h j
  · subst i
    simp only [proj,Fin.val_castLE,j.isLt,↓reduceIte,Pi.add_apply,circuit,Pi.single_eq_same]
    exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨1,by simp [turn]⟩
  · simp [proj,circuit,hi]

theorem circuit_mem (h : s ≤ n) (j : Fin s) {w : Space n} :
    w+circuit h j ∈ domain n s R ↔ w ∈ domain n s R := by
  simp only [domain,Set.mem_preimage,proj_circuit]

theorem flow_circuit {r : ℕ} (h : s ≤ n) (L : Fin s → Mat r) (j : Fin s) :
    flow h L (circuit h j) = NormedSpace.exp (turn • L j) := by
  rw [circuit, flow_single]
  simp [extend]

theorem fiber_differences (h : s ≤ n) {w z : Space n} (he : proj s z = proj s w) :
    ∃ t : Fin s → ℤ, z-w = ∑ i, t i • circuit h i := by
  have hh (i : Fin s) : ∃ t : ℤ, z (Fin.castLE h i) = w (Fin.castLE h i) + t * turn := by
    have e := congrFun he (Fin.castLE h i)
    simp only [proj, Fin.val_castLE,i.isLt,↓reduceIte] at e
    exact Complex.exp_eq_exp_iff_exists_int.mp e
  choose t ht using hh
  refine ⟨t,funext fun j => ?_⟩
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply]
  by_cases hj : j.val < s
  · let i : Fin s := ⟨j.val,hj⟩
    have hi : Fin.castLE h i = j := rfl
    have hzi := ht i
    rw [hi] at hzi
    rw [Finset.sum_eq_single i]
    · simp [hzi,circuit,hi,zsmul_eq_mul]
    · intro k _ hk
      have hn : j ≠ Fin.castLE h k := fun hh => hk (Fin.ext (congrArg Fin.val hh).symm)
      simp [circuit,hn]
    · simp
  · have e : z j = w j := by simpa [proj,hj] using congrFun he j
    rw [e,sub_self]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hn : j ≠ Fin.castLE h i := by intro he; subst j; exact hj i.isLt
    simp [circuit,hn]

/-- Equality for local monodromy generators implies equality
on every fiber, including simultaneous negative shifts. -/
theorem invariant_of_circuits (h : s ≤ n) (f : Space n → α)
    (hc : ∀ w ∈ domain n s R, ∀ j, f (w+circuit h j) = f w)
    {w z : Space n} (hw : w ∈ domain n s R) (he : proj s z = proj s w) : f z = f w := by
  classical
  let F := fun x => if x ∈ domain n s R then f x else f w
  have hp (j) : Function.Periodic F (circuit h j) := by
    intro x
    by_cases hx : x ∈ domain n s R
    · simpa [F,circuit_mem,hx] using hc x hx j
    · simp [F,circuit_mem,hx]
  obtain ⟨t,ht⟩ := fiber_differences h he
  have hs (S : Finset (Fin s)) : Function.Periodic F (∑ j ∈ S,t j • circuit h j) := by
    induction S using Finset.induction_on with
    | empty => intro x; simp
    | insert j S hj ih =>
      intro x
      rw [Finset.sum_insert hj, ← add_assoc, ih, (hp j).zsmul]
  have hz : z ∈ domain n s R := by simpa [domain,he] using hw
  have h' := hs Finset.univ w
  rw [← ht,show w+(z-w) = z by abel] at h'
  simpa only [F,hz,hw,↓reduceIte] using h'

end SharpPeriods.Boxes.Cover