module

public import PeriodGeometry.Wedge

@[expose] public section

/-!
# Eight sectors per divisor coordinate

The product cover of the regular inner polydisc uses open
polyhedral sectors. Each one has a holomorphic logarithmic
lift matching the polar tuple throughout its parameter box.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN SharpPeriods.Boxes SharpPeriods.Boxes.Cover Complex

namespace SharpPeriods.Grid

abbrev Index (s : ℕ) := Fin s → Fin 8

variable {n s : ℕ} (h : s ≤ n) (b : Index s)

def angle : Angles n s 0 where
  axes := h
  center i := Wedge.center (b i)
  scale _ := Wedge.width
  scale_bound _ := by rw [abs_of_pos Wedge.width_pos]; exact Wedge.width_lt.le
  axis := Fin.elim0
  frequency := Fin.elim0
  frequency_bound i := i.elim0

def cone : Set (Space n) := {z | ∀ i, z (Fin.castLE h i) ∈ Wedge.sector (Wedge.center (b i))}

def lift (z : Space n) (i : Fin n) : ℂ :=
  if hi : i.val < s then Wedge.branch (Wedge.center (b ⟨i.val,hi⟩)) (z i) else z i

theorem regular : cone h b ⊆ Cover.regular n s :=
  fun _ hz i hi => Wedge.ne_zero (hz ⟨i.val,hi⟩)

theorem cover {z : Space n} (hz : z ∈ Cover.regular n s) : ∃ b, z ∈ cone h b := by
  choose b hb using fun i : Fin s => Wedge.cover (hz (Fin.castLE h i) i.isLt)
  exact ⟨b,hb⟩

theorem lift_analytic : AnalyticOnNhd ℂ (lift (n := n) b) (cone h b) := by
  intro z hz
  apply AnalyticAt.pi
  intro i
  have hp : AnalyticAt ℂ (fun y : Space n => y i) z :=
    (ContinuousLinearMap.proj (R := ℂ) i).analyticAt z
  unfold lift
  split
  next hi => exact (Wedge.branch_analytic (hz ⟨i.val,hi⟩)).comp (f := fun y : Space n => y i) hp
  next _ => exact hp

theorem offset {x : RealSpace (n+n)} (hx : x ∈ realBox (n+n) s) (i : Fin s) :
    |(angle h b).angle x i-Wedge.center (b i)| < Wedge.width := by
  let j := (Fin.castLE h i).natAdd n
  have hj : ¬ j.val < s := by unfold j; simp; omega
  have hi : |x j| < 1 := abs_lt.mpr (by simpa [hj] using hx j)
  change |Wedge.center (b i) + Wedge.width * x j - Wedge.center (b i)| < _
  rw [add_sub_cancel_left,abs_mul,abs_of_pos Wedge.width_pos]
  exact mul_lt_of_lt_one_right Wedge.width_pos hi

theorem point_mem {x : RealSpace (n+n)} (hx : x ∈ realBox (n+n) s) :
    (angle h b).point (liftReal x) ∈ cone h b := by
  intro i
  change (angle h b).point (liftReal x) ((angle h b).radial i) ∈ _
  rw [Angles.coordinate]
  exact Wedge.polar_mem ((angle h b).radius_pos hx i) (offset h b hx i)

theorem lift_point {x : RealSpace (n+n)} (hx : x ∈ realBox (n+n) s) :
    lift b ((angle h b).point (liftReal x)) = (angle h b).logPoint x := by
  funext j
  by_cases hj : j.val < s
  · let i : Fin s := ⟨j.val,hj⟩
    have hi : (angle h b).radial i = j := rfl
    have he := Wedge.branch_polar ((angle h b).radius_pos hx i) (offset h b hx i)
    simp only [lift,Angles.logPoint,hj,↓reduceDIte]
    have hz := (angle h b).coordinate x i
    rw [hi] at hz
    rw [hz]
    exact he
  · simp only [lift,Angles.logPoint,hj,↓reduceDIte]

/-- The ordinary Cartesian coordinates may map outside the
unit disc. Every point of the unit disc is attained. -/
theorem represents {z : Space n} (hz : z ∈ polydisc n 1) (hb : z ∈ cone h b) :
    ∃ x ∈ realBox (n+n) s, (angle h b).point (liftReal x) = z := by
  choose u hu he using fun i => Wedge.inverse (hb i)
  let r := fun j : Fin n => if j.val < s then ‖z j‖ else (z j).re
  let t := fun j : Fin n => if hj : j.val < s then u ⟨j.val,hj⟩ else (z j).im
  let x := Fin.append r t
  refine ⟨x,?_,?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · by_cases hi : i.val < s
      · simpa [x,r,hi] using And.intro (norm_pos_iff.mpr (regular h b hb _ hi)) (hz i)
      · simpa [x,r,hi] using abs_lt.mp ((abs_re_le_norm _).trans_lt (hz i))
    · have h' : ¬ (i.natAdd n).val < s := by simp; omega
      have ht : |t i| < 1 := by
        unfold t
        split
        · exact hu _
        · exact (abs_im_le_norm _).trans_lt (hz i)
      simpa only [x,Fin.append_right,h',↓reduceIte,mem_Ioo] using abs_lt.mp ht
  · funext j
    by_cases hj : j.val < s
    · let i : Fin s := ⟨j.val,hj⟩
      have hi : (angle h b).radial i = j := rfl
      have h₁ : (angle h b).radius x i = ‖z j‖ := by simp [Angles.radius,hi,x,r,hj]
      have h₂ : (angle h b).angle x i = Wedge.center (b i) + Wedge.width*u i := by
        rw [Angles.angle,hi]
        simp only [angle,x,Fin.append_right,t,hj,↓reduceDIte,i]
      have hv := (angle h b).coordinate x i
      rw [hi,h₁,h₂] at hv
      exact hv.trans (he i)
    · simp only [Angles.point,Angles.plane,liftReal,x,Fin.append_left,Fin.append_right,
        r,t,hj,↓reduceDIte,↓reduceIte]
      rw [mul_comm I,re_add_im]

theorem proj_lift {z : Space n} (hz : z ∈ polydisc n 1) (hb : z ∈ cone h b) :
    proj s (lift b z) = z := by
  obtain ⟨x,hx,rfl⟩ := represents h b hz hb
  rw [lift_point _ _ hx,Angles.proj_logPoint _ hx]

end SharpPeriods.Grid