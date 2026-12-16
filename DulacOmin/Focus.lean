module

public import DulacOmin.Cone
public import DulacOmin.Interpretation
public import DulacOmin.FamiliesDefinable
public import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

/-!
# First returns and unrestricted reachability at a linear focus

This is the focus example from §1 of *A common o-minimal structure for Dulac maps
and first returns*. The positive horizontal
axis sees a linear first return. The set of all positive-time
returns from one point is countably infinite.
-/

noncomputable section
open Set Function Dulac Dulac.Surface Hilbert16.Interior.Bridge
namespace DulacOmin.Focus

def field (z : Plane) := (z.1 - z.2, z.1 + z.2)
def axis : Set Plane := {z | 0 < z.1 ∧ z.2 = 0}
def trajectory (s t : ℝ) : Plane := (s * Real.exp t * Real.cos t, s * Real.exp t * Real.sin t)
def time (n : ℤ) : ℝ := n * (2 * Real.pi)

theorem analytic : AnalyticOnNhd ℝ field univ :=
  fun _ _ => (analyticAt_fst.sub analyticAt_snd).prod (analyticAt_fst.add analyticAt_snd)

theorem trajectory_deriv (s t : ℝ) :
    HasDerivAt (trajectory s) (field (trajectory s t)) t := by
  have h := (Real.hasDerivAt_exp t).const_mul s
  refine ((h.mul (Real.hasDerivAt_cos t)).prodMk (h.mul (Real.hasDerivAt_sin t))).congr_deriv ?_
  ext <;> simp [trajectory, field] <;> ring

theorem trajectory_nonzero {s : ℝ} (hs : 0 < s) (t : ℝ) : field (trajectory s t) ≠ 0 := by
  intro he
  have h₁ : (trajectory s t).1 - (trajectory s t).2 = 0 := congrArg Prod.fst he
  have h₂ : (trajectory s t).1 + (trajectory s t).2 = 0 := congrArg Prod.snd he
  have hn : s * Real.exp t ≠ 0 := (mul_pos hs (Real.exp_pos t)).ne'
  have hx : (trajectory s t).1 = 0 := by linarith
  have hy : (trajectory s t).2 = 0 := by linarith
  have hc : Real.cos t = 0 := (mul_eq_zero.mp hx).resolve_left hn
  have hh : Real.sin t = 0 := (mul_eq_zero.mp hy).resolve_left hn
  simpa [hc, hh] using Real.sin_sq_add_cos_sq t

@[simp] theorem trajectory_zero (s : ℝ) : trajectory s 0 = (s, 0) := by simp [trajectory]

theorem trajectory_time (s : ℝ) (n : ℤ) :
    trajectory s (time n) = (s * Real.exp (time n), 0) := by
  have hc : Real.cos (time n) = 1 := Real.cos_int_mul_two_pi n
  have hh := Real.sin_eq_zero_iff_cos_eq.mpr (.inl hc)
  simp only [trajectory, hc, hh, mul_one, mul_zero]

theorem trajectory_hit {s t : ℝ} (hs : 0 < s) :
    trajectory s t ∈ axis ↔ ∃ n, time n = t := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hp := mul_pos hs (Real.exp_pos t)
    have hh : Real.sin t = 0 := (mul_eq_zero.mp h₂).resolve_left hp.ne'
    have hc : 0 < Real.cos t := pos_of_mul_pos_right h₁ hp.le
    have he : Real.cos t = 1 := (Real.sin_eq_zero_iff_cos_eq.mp hh).resolve_right (by linarith)
    exact (Real.cos_eq_one_iff t).mp he
  rintro ⟨n, rfl⟩
  rw [trajectory_time]
  exact ⟨mul_pos hs (Real.exp_pos _), rfl⟩

theorem unique {s T : ℝ} {u : ℝ → Plane} (h₀ : u 0 = (s, 0))
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (field (u t)) t) : EqOn u (trajectory s) (Icc 0 T) := by
  let F := fun z : ℝ × Plane => field z.2
  have h (z) : AnalyticAt ℝ F (0, z) := (analytic _ (mem_univ z)).comp_of_eq analyticAt_snd rfl
  exact GermFlow.Solution.unique (F := F) (c := 0) (fun t ht => ⟨hu t ht, h _⟩)
    (fun t _ => ⟨trajectory_deriv s t, h _⟩) (h₀.trans (trajectory_zero s).symm)

theorem time_pos {n : ℤ} : 0 < time n ↔ 0 < n := by
  rw [time, mul_pos_iff_of_pos_right Real.two_pi_pos, Int.cast_pos]

theorem reach {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    Runs field (Cone.regular field univ) (s, 0) (x, 0) ↔
      ∃ n : ℤ, 0 < n ∧ x = s * Real.exp (time n) := by
  constructor
  · rintro ⟨T, u, hT, h₀, h₁, hu⟩
    have he := (unique h₀ (fun _ ht => (hu _ ht).1) (right_mem_Icc.mpr hT.le)).symm.trans h₁
    have hm : trajectory s T ∈ axis := he.symm ▸ (show (x, 0) ∈ axis from ⟨hx, rfl⟩)
    obtain ⟨n, rfl⟩ := (trajectory_hit hs).mp hm
    rw [trajectory_time] at he
    exact ⟨n, time_pos.mp hT, congrArg Prod.fst he.symm⟩
  rintro ⟨n, hn, rfl⟩
  exact ⟨time n, trajectory s, time_pos.mpr hn, trajectory_zero s, trajectory_time s n,
    fun t _ => ⟨trajectory_deriv s t, mem_univ _, trajectory_nonzero hs t⟩⟩

theorem first {s x : ℝ} (hs : 0 < s) :
    Cone.FirstHit field (Cone.regular field univ) axis (s, 0) (x, 0) ↔
      x = s * Real.exp (2 * Real.pi) := by
  have ht : time 1 = 2 * Real.pi := by simp [time]
  have hleast {t} (hpos : 0 < t) (hm : trajectory s t ∈ axis) : time 1 ≤ t := by
    obtain ⟨n, rfl⟩ := (trajectory_hit hs).mp hm
    have hn : (1 : ℤ) ≤ n := time_pos.mp hpos
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr hn) Real.two_pi_pos.le
  have hpos : 0 < time 1 := time_pos.mpr one_pos
  rw [← ht]
  constructor
  · rintro ⟨hy, T, u, hT, h₀, h₁, hu, hint⟩
    have he := unique h₀ (fun _ ht => (hu _ ht).1)
    have hhit := (he (right_mem_Icc.mpr hT.le)).symm.trans h₁
    have hge := hleast hT (hhit.symm ▸ hy)
    rcases hge.eq_or_lt with rfl | hlt
    · exact congrArg Prod.fst (hhit.symm.trans (trajectory_time s 1))
    have hno := hint _ ⟨hpos, hlt⟩
    rw [he ⟨hpos.le, hlt.le⟩] at hno
    exact (hno ((trajectory_hit hs).mpr ⟨1, rfl⟩)).elim
  rintro rfl
  exact ⟨⟨mul_pos hs (Real.exp_pos _), rfl⟩, time 1, trajectory s, hpos, trajectory_zero s,
    trajectory_time s 1, fun t _ => ⟨trajectory_deriv s t, mem_univ _, trajectory_nonzero hs t⟩,
    fun _ ht hm => ht.2.not_ge (hleast ht.1 hm)⟩

private theorem finite_of_countable {S : Set ℝ} (h : Wilkie.UnaryPieceDecomposable S)
    (hc : S.Countable) : S.Finite := by
  obtain ⟨n, p, rfl⟩ := h
  apply Set.finite_iUnion
  intro i
  have hi := hc.mono (subset_iUnion (fun j => (p j).carrier) i)
  have ho : IsOpen (p i).carrier → (p i).carrier.Finite := by
    intro hh
    have he := interior_eq_empty_iff_dense_compl.mpr (hi.dense_compl ℝ)
    rw [hh.interior_eq] at he
    rw [he]
    exact Set.finite_empty
  cases he : p i with
  | point a => exact finite_singleton _
  | bounded a b => rw [he] at ho; exact ho isOpen_Ioo
  | leftRay a => rw [he] at ho; exact ho isOpen_Iio
  | rightRay a => rw [he] at ho; exact ho isOpen_Ioi
  | whole => rw [he] at ho; exact ho isOpen_univ

def returns : Set ℝ := {x | 0 < x ∧ Runs field (Cone.regular field univ) (1, 0) (x, 0)}

/-- Even the points of one forward orbit on one section cannot
have an o-minimal unary decomposition. -/
theorem returns_not_tame : ¬ Wilkie.UnaryPieceDecomposable returns := by
  let f := fun n : ℤ => Real.exp (time n)
  have hi : Injective f := by
    intro u v h
    exact Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' (Real.exp_injective h))
  have he : returns = f '' Ioi 0 := by
    ext x
    constructor
    · rintro ⟨hx, hr⟩
      obtain ⟨n, hn, hh⟩ := (reach zero_lt_one hx).mp hr
      exact ⟨n, hn, by simpa [f] using hh.symm⟩
    rintro ⟨n, hn, rfl⟩
    have hp : 0 < f n := Real.exp_pos _
    exact ⟨hp, (reach zero_lt_one hp).mpr ⟨n, hn, (one_mul _).symm⟩⟩
  rw [he]
  intro h
  have hf := finite_of_countable h ((Set.to_countable (Ioi (0 : ℤ))).image f)
  exact Set.Ioi_infinite 0 (hf.of_finite_image hi.injOn)

/-- Definability of unrestricted positive-time reachability would
define the return set by a linear section and a fixed start. -/
theorem unrestricted_not_definable {T : Set Atom} (ho : OMinimal T) :
    ¬ Definable T {w : Plane × Plane | Runs field (Cone.regular field univ) w.1 w.2} := by
  intro hd
  let k := DefMap.var (T := T) (X := ℝ)
  have he : Definable T returns := Definable.positive.inter
    (((DefMap.const (1, 0)).pair (k.pair (DefMap.const 0))).test hd)
  exact returns_not_tame (ho _ he)

end DulacOmin.Focus
