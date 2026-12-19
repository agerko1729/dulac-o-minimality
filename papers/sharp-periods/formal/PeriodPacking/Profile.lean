module

public import PeriodAlteration.Circuit
public import PeriodPacking.Compact
public import SharpLN.NormalizationCosts

@[expose] public section

/-!
# Elementary profile bound for the full coefficient chain
-/

namespace SharpPeriods.Packing

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Elementary bounds for bounded-degree polynomials on a complex box
-/

section ArithmeticSize

open SharpLN.LN SharpLN.Polynomial Boxes AlgebraicChart Horizontal MvPolynomial

variable {m T : ℕ}

def width (T : ℕ) := 1+T+T

def mass (T : ℕ) := (T+1)^(T+T)*T

def entry (T : ℕ) := width T+mass T+mass T*(width T)^T

theorem width_le (T : ℕ) : width T ≤ entry T := by unfold entry; omega

theorem index_le (T : ℕ) : T ≤ entry T := (by unfold width; omega : T ≤ width T) |>.trans (width_le T)

theorem one_le (T : ℕ) : 1 ≤ entry T := (by unfold width; omega : 1 ≤ width T) |>.trans (width_le T)

theorem CoeffBound.mass {p : CPoly m} (h : CoeffBound p T) (hm : m ≤ T+T) : norm₁ p ≤ Packing.mass T := by
  have hc : p.support.card ≤ (T+1)^(T+T) :=
    (Alteration.Circuit.support_bound h.1).trans (Nat.pow_le_pow_right (by omega) hm)
  have hs : norm₁ p ≤ p.support.card * (T:ℝ) := by
    unfold norm₁
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s := p.support) (fun d _ => h.2 d)
  rw [Packing.mass,Nat.cast_mul]
  exact hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _))

theorem CoeffBound.size {p : CPoly m} (h : CoeffBound p T) (hm : m ≤ T+T) : Size p (entry T) :=
  ⟨h.1.trans (index_le T),(h.mass hm).trans (Nat.cast_le.mpr (by unfold entry; omega))⟩

theorem CoeffBound.eval {p : CPoly m} (h : CoeffBound p T) (hm : m ≤ T+T) {x : Space m}
    (hx : ∀ i, ‖x i‖ ≤ width T) : ‖MvPolynomial.eval x p‖ ≤ entry T := by
  have hw : 1 ≤ (width T:ℝ) := by unfold width; push_cast; linarith
  refine (norm_eval_le p hw hx).trans ?_
  calc
    _ ≤ (Packing.mass T : ℝ) * (width T:ℝ)^T :=
      mul_le_mul (h.mass hm) (pow_le_pow_right₀ hw h.1) (by positivity) (by positivity)
    _ ≤ _ := by rw [← Nat.cast_pow,← Nat.cast_mul,Nat.cast_le]; exact Nat.le_add_left ..

theorem reciprocal {z : ℂ} (h : 1 ≤ (T:ℝ)*‖z‖) : ‖z⁻¹‖ ≤ entry T := by
  have hz : z ≠ 0 := by intro he; simp [he] at h; linarith
  rw [norm_inv]
  exact ((inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hz)).mpr h).trans (Nat.cast_le.mpr (index_le T))

def pairCost (T : ℕ) := Size.product (entry T) (entry T)

def profileRate (T : ℕ) := entry T+pairCost T+pairCost T*pairCost T

theorem entry_pair (T : ℕ) : entry T ≤ pairCost T := by unfold pairCost Size.product; omega

theorem square_pair (T : ℕ) : entry T * entry T ≤ pairCost T := Nat.le_add_left ..

theorem pair_profile (T : ℕ) : pairCost T ≤ profileRate T := by unfold profileRate; omega

theorem entry_profile (T : ℕ) : entry T ≤ profileRate T := (entry_pair T).trans (pair_profile T)

theorem norm_mul_le {x y : ℂ} (hx : ‖x‖ ≤ entry T) (hy : ‖y‖ ≤ entry T) : ‖x*y‖ ≤ pairCost T := by
  rw [norm_mul]
  exact (mul_le_mul hx hy (norm_nonneg _) (Nat.cast_nonneg _)).trans
    (by rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (square_pair T))

end ArithmeticSize

/-!
## Selector and regularized rational coefficient costs
-/

section EstSelector

open SharpLN.LN Boxes AlgebraicChart Horizontal Metric MvPolynomial

namespace Estimates

variable {n a j l r T : ℕ} {A : Affine n a} {B : Ordinary j r} {P : A.Model B l} {D : A.Disc}
  (h : Estimates P D T)

include h

theorem ambient : n+a ≤ T+T := Nat.add_le_add h.dim h.aux

theorem rho : ‖(D.ρ:ℂ)‖ ≤ entry T := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos D.scale]
  exact h.scale.trans (Nat.cast_le.mpr (index_le T))

theorem box {y : Space (n+a)} (hy : y ∈ ball D.center D.R) (i) : ‖y i‖ ≤ width T := by
  rw [mem_ball,dist_pi_lt_iff D.radius] at hy
  have he := (hy i).le.trans h.radius
  have hc := h.center i
  have ht := dist_triangle (y i) (D.center i) 0
  simp only [dist_zero_right] at ht
  unfold width
  push_cast
  linarith

theorem small : D.selector.small (profileRate T) := by
  intro i
  refine ⟨((h.equations i).size h.ambient).mono (entry_profile T),?_⟩
  change Size (A.targets D.center D.ρ D.order i) (profileRate T)
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp only [Affine.targets,Fin.append_left]
    have ht : ‖A.u D.center k‖ ≤ entry T :=
      (h.equations _).eval h.ambient (h.box (mem_ball_self D.radius))
    exact ((Size.const ht).add ((Size.const h.rho).mul ((Size.var _).mono (one_le T)))).mono (Nat.le_add_right ..)
  simp only [Affine.targets,Fin.append_right,Pi.zero_apply]
  exact .zero

theorem base_bound : D.selector.chain.Bounded 16 (entry T) := by
  apply Selector.chain_bound
  intro z hz
  have he : z ∈ polydisc n 32 := fun i => (hz i).trans (by norm_num)
  have hh := h.inverse z (D.lift z) (fun i => (hz i).le) (D.within he) (D.equation he)
  refine ⟨fun i => (h.box (D.within he) i).trans (Nat.cast_le.mpr (width_le T)),?_⟩
  rw [Selector.det_eq]
  exact reciprocal hh.1

theorem coefficient_size (i : Fin n) (t q : Fin l) :
    (P.coefficient D i t q).small (pairCost T) := by
  let k := D.order.symm i
  have hn := (h.num k t q).size h.ambient
  have hd := (h.den k t q).size h.ambient
  by_cases hi : i.val < D.s
  · rw [Affine.Model.coefficient,ite_eq_left hi]
    exact ⟨hn.mono (entry_pair T),hd.mono (entry_pair T)⟩
  rw [Affine.Model.coefficient,ite_eq_right hi]
  exact ⟨(Size.const h.rho).mul hn,((h.equations _).size h.ambient).mul hd⟩

theorem coefficient_values {z : Space n} (hz : z ∈ polydisc n 16) (i : Fin n) (t q : Fin l) :
    ‖eval (D.lift z) (P.coefficient D i t q).num‖ ≤ pairCost T ∧
      ‖(eval (D.lift z) (P.coefficient D i t q).den)⁻¹‖ ≤ pairCost T := by
  let k := D.order.symm i
  have he : z ∈ polydisc n 32 := fun i => (hz i).trans (by norm_num)
  have hh := h.inverse z (D.lift z) (fun i => (hz i).le) (D.within he) (D.equation he)
  have hn := (h.num k t q).eval h.ambient (h.box (D.within he))
  have hd := reciprocal (hh.2.1 k t q)
  by_cases hi : i.val < D.s
  · rw [Affine.Model.coefficient,ite_eq_left hi]
    exact ⟨hn.trans (Nat.cast_le.mpr (entry_pair T)),hd.trans (Nat.cast_le.mpr (entry_pair T))⟩
  have hu : A.u D.center k ≠ 0 := mt (D.first k).mpr (by simpa [k] using hi)
  have hl := reciprocal (hh.2.2 k hu)
  simp only [Affine.Model.coefficient,ite_eq_right hi,map_mul,eval_C,mul_inv_rev]
  exact ⟨norm_mul_le h.rho hn,norm_mul_le hd hl⟩

end Estimates

end EstSelector

/-!
## Elementary profile bound for the full coefficient chain
-/

section FullProfile

open SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial

namespace Estimates

variable {n a j l r T : ℕ} {A : Affine n a} {B : Ordinary j r} {P : A.Model B l} {D : A.Disc}
  (h : Estimates P D T)

include h

theorem listing (i : Fin (n*(l*l))) : (P.listing D i).small (profileRate T) := by
  let x := finProdFinEquiv.symm i
  let y := finProdFinEquiv.symm x.2
  have hh := h.coefficient_size x.1 y.1 y.2
  exact ⟨(hh.1.rename _).mono (pair_profile T),(hh.2.rename _).mono (pair_profile T)⟩

theorem listing_values (z : Space n) (hz : z ∈ polydisc n 16) (i : Fin (n*(l*l))) :
    let x := D.selector.chain.value z
    let E := pairCost T
    ‖(eval x (P.listing D i).den)⁻¹‖ ≤ (E+E*E:ℕ) ∧ ‖(P.listing D i).value x‖ ≤ (E+E*E:ℕ) := by
  let x := finProdFinEquiv.symm i
  let y := finProdFinEquiv.symm x.2
  obtain ⟨hn,hd⟩ := h.coefficient_values hz x.1 y.1 y.2
  simp only [Affine.Model.listing,Fraction.value,Fraction.rename,eval_rename,Affine.Model.original]
  refine ⟨hd.trans (Nat.cast_le.mpr (Nat.le_add_right ..)),?_⟩
  rw [div_eq_mul_inv,norm_mul]
  exact (mul_le_mul hn hd (norm_nonneg _) (Nat.cast_nonneg _)).trans
    (by rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (Nat.le_add_left ..))

theorem profile : P.Profile D (profileRate T) := by
  refine ⟨h.small,h.listing,?_⟩
  unfold profileRate
  rw [Nat.add_assoc]
  exact D.selector.chain.extend_bounded _ (P.listing_regular D) h.base_bound h.listing_values

end Estimates

end FullProfile

end
end SharpPeriods.Packing
