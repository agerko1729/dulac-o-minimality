module

public import DulacOmin.EndpointsPole

@[expose] public section

/-! # The physical orbit relation at an isolated saddle-node -/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge

namespace DulacOmin.Transport

variable {T : Set Atom} {k : ℕ} {p : ℕ → ℝ} {B : Plane → ℝ}

private theorem sign_exists {a : ℝ} (ha : |a| = 1) : ∃ b : Bool, sign b = a := by
  rcases le_total 0 a with h | h
  · exact ⟨false, by simpa [abs_of_nonneg h, sign] using ha.symm⟩
  refine ⟨true, ?_⟩
  rw [abs_of_nonpos h] at ha
  change -1 = a
  linarith

theorem prepared_local (h : Supply T) (rev : Bool) (hk : 0 < k) (hp : p 0 < 0)
    (ha : AnalyticAt ℝ B 0) : Local T (prepared rev k p B) := by
  obtain ⟨rev', he⟩ := sign_exists (a := sign rev * (-1)^k) (by cases rev <;> simp [sign, abs_pow])
  let q := fun i => p i * (-1)^i
  let D := fun w : Plane => (-1)^(k+1) * B (flipX w)
  have hq (x : ℝ) : trunc p (k+1) (-x) = trunc q (k+1) x := by
    unfold trunc q
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_pow]
    ring
  have hD : AnalyticAt ℝ D 0 := analyticAt_const.mul (ha.comp_of_eq (flipX.analyticAt 0) (map_zero _))
  have he' : reflect (prepared rev k p B) = prepared rev' k q D := by
    funext w
    simp only [prepared, reflect, D, flipX_apply, hq, he]
    rw [neg_pow]
    simp only [pow_succ]
    congr 1 <;> ring
  have h' : Side T (reflect (prepared rev k p B)) := by
    rw [he']
    exact prepared_side h rev' hk (by simpa [q] using hp) hD
  refine local_of_sides (f := fun x => sign rev * x^(k+1))
    (prepared_side h rev hk hp ha) h' (fun _ => analyticAt_const.mul (analyticAt_id.fun_pow _))
    (by simp) (fun _ => rfl) (neg_pos.mpr hp) ?_
  intro z
  simp [prepared]

theorem diagonal_node_local (h : Supply T) {X : Plane → Plane} {l : ℝ}
    (hX : SaddleNode.Semi X l) : Local T X := by
  obtain ⟨C, k, u, P, B, hk, hu, h₀, hdeg, hne, hB, he⟩ := hX.prepared
  have hP (x : ℝ) : P.eval x = trunc P.coeff (k+1) x :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) _
  apply Local.pullback C
  rcases lt_or_gt_of_ne hne with hn | hn
  · have hp : P.coeff 0 < 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero]
    apply (prepared_local h false hk hp hB).unit hu h₀
    filter_upwards [he] with w hw
    rw [hw, hP]
    simp [prepared, sign]
  let p := fun i => -P.coeff i
  have hp : p 0 < 0 := by simpa [p, Polynomial.coeff_zero_eq_eval_zero]
  have he' (x : ℝ) : trunc p (k+1) x = -P.eval x := by simp [hP, trunc, p]
  apply (prepared_local h true hk hp hB.neg).unit hu.neg (neg_ne_zero.mpr h₀)
  filter_upwards [he] with w hw
  rw [hw]
  simp [prepared, sign, he', Prod.ext_iff, smul_eq_mul]
  ring

end DulacOmin.Transport
