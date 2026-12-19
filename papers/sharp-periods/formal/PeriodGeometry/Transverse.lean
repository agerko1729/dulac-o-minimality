module

public import PeriodGeometry.Monodromy
import SharpLN.AnnularSlice
public import PeriodGeometry.Indicial

@[expose] public section

/-!
# An eigenvector on a transverse punctured disc

Restrict the rectangular matrix to one coordinate line on the
logarithmic cover. Pairing with a monodromy eigenvector reduces
the right action to a scalar, without any spectral hypothesis.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes.Transverse

open Cover

variable {n s l r : ℕ} (h : s ≤ n) (i : Fin s)

def line (w : Space 1) : Space n := Function.update 0 (Fin.castLE h i) (w 0)

def base (z : Space 1) : Space n := Function.update (proj s 0) (Fin.castLE h i) (z 0)

theorem line_zero : line h i 0 = 0 := by simp [line]

theorem update_analytic (x : Space n) (j : Fin n) (w : Space 1) :
    AnalyticAt ℂ (fun y : Space 1 => Function.update x j (y 0)) w := by
  apply AnalyticAt.pi
  intro k
  by_cases e : k = j
  · subst k
    simp only [Function.update_self]
    exact (ContinuousLinearMap.proj (R := ℂ) 0 : Space 1 →L[ℂ] ℂ).analyticAt _
  · simp only [Function.update_of_ne e]
    exact analyticAt_const

theorem proj_line (w : Space 1) : proj s (line h i w) = base h i (proj 1 w) := by
  rw [line,base,proj_update]
  simp [proj,i.isLt]

theorem base_mem {R : ℝ} (hR : 1 < R) {z : Space 1} (hz : z ∈ polydisc 1 R) :
    base h i z ∈ polydisc n R := by
  intro j
  by_cases e : j = Fin.castLE h i
  · subst j; simpa [base] using hz 0
  · simp only [base,Function.update_of_ne e,proj,Pi.zero_apply,Complex.exp_zero]
    split
    · simpa using hR
    · simpa using zero_lt_one.trans hR

theorem line_mem {w : Space 1} (hw : w ∈ domain 1 1 16) : line h i w ∈ domain n s 16 := by
  rw [domain,mem_preimage,proj_line]
  exact base_mem h i (by norm_num) hw

theorem line_update (w : Space 1) (u : ℂ) :
    line h i (Function.update w 0 u) = Function.update (line h i w) (Fin.castLE h i) u := by
  simp [line,Function.update_idem]

theorem line_circuit (w : Space 1) :
    line h i (w+circuit le_rfl 0) = line h i w + circuit h i := by
  ext j
  by_cases he : j = Fin.castLE h i
  · subst j; simp [line,circuit]
  · simp [line,circuit,he]

variable (Y : MonodromySolution n s l r 16) (v : Fin r → ℂ) (a : ℂ)

def column (w : Space 1) : Rect l 1 := fun b _ => (Y.value (line Y.axes i w) *ᵥ v) b

def coefficient (z : Space 1) : Mat l := Y.left (Fin.castLE Y.axes i) (base Y.axes i z)

def restrict (he : Y.monodromy i *ᵥ v = a • v) : MonodromySolution 1 1 l 1 16 where
  axes := le_rfl
  left _ := coefficient i Y
  monodromy _ := a • (1 : Mat 1)
  value := column i Y v
  analytic w hw b _ := by
    simp only [column,mulVec,dotProduct]
    refine Finset.analyticAt_fun_sum _ fun c _ => ?_
    have ha : AnalyticAt ℂ (line Y.axes i) w := update_analytic _ _ w
    exact ((Y.analytic _ (line_mem _ _ hw) b c).comp ha).mul analyticAt_const
  eqn w hw j b c := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    let x := line Y.axes i w
    let e := Fin.castLE Y.axes i
    have hx : x ∈ domain n s 16 := line_mem _ _ hw
    have hu : x e = w 0 := by simp [x,e,line]
    have hd (k : Fin r) : HasDerivAt (fun u => Y.value (Function.update x e u) b k)
        ((Y.left e (proj s x)*Y.value x) b k) (w 0) := by
      rw [← hu,← Y.eqn _ hx]
      exact (SharpLN.Annular.coordinate_diff (Y.analytic _ hx b k).differentiableAt e).hasDerivAt
    have hh := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hd k).mul_const (v k)).deriv
    have hv : (coefficient i Y (proj 1 w) * column i Y v w) b c =
        ((Y.left e (proj s x)*Y.value x) *ᵥ v) b := by
      rw [← mulVec_mulVec,coefficient,← proj_line]
      rfl
    rw [hv]
    simp only [column,line_update]
    exact hh
  generator w hw j := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [Matrix.mul_smul,Matrix.mul_one]
    ext b c
    change (Y.value (line Y.axes i (w+circuit le_rfl 0)) *ᵥ v) b = _
    rw [line_circuit,Y.generator _ (line_mem _ _ hw),← mulVec_mulVec,he,mulVec_smul]
    rfl

def exponent (a : ℂ) := turn⁻¹ * Complex.log a

theorem exp_exponent {a : ℂ} (ha : a ≠ 0) : Complex.exp (turn * exponent a) = a := by
  rw [exponent,← mul_assoc,mul_inv_cancel₀ turn_ne_zero,one_mul,Complex.exp_log ha]

def scalarLog (he : Y.monodromy i *ᵥ v = a • v) (ha : a ≠ 0) : LogSolution 1 1 l 1 16 where
  axes := le_rfl
  left _ := coefficient i Y
  residue _ := exponent a • (1 : Mat 1)
  commute _ _ := Commute.refl _
  value := column i Y v
  analytic := (restrict i Y v a he).analytic
  eqn := (restrict i Y v a he).eqn
  continuation _ hw _ hp := by
    apply (restrict i Y v a he).continuation (fun _ _ => Commute.refl _) _ hw hp
    intro j
    rw [smul_smul,scalar_exp,exp_exponent ha]
    rfl

end SharpPeriods.Boxes.Transverse

end

/-!
## Boundary spectrum of a scalar continuation law

Regularize a single eigenvector, allowing an arbitrary complex
monodromy logarithm. The indicial equation shows that this
logarithm differs from a boundary eigenvalue by an integer.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set Filter Metric Matrix SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Boxes.Transverse

open Cover

variable {l B T : ℕ}

def point (z : ℂ) : Space 1 := fun _ => z

theorem point_analytic (z : ℂ) : AnalyticAt ℂ point z := AnalyticAt.pi (fun _ => analyticAt_id)

theorem point_update (z u : ℂ) : Function.update (point z) 0 u = point u := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  simp [hi,point]

theorem point_mem {R : ℝ} {z : ℂ} (hz : z ∈ ball 0 R) : point z ∈ polydisc 1 R :=
  fun _ => mem_ball_zero_iff.mp hz

variable (Y : LogSolution 1 1 l 1 16)

def adjusted (N : ℕ) (z : ℂ) : Fin l → ℂ := (Y.reduced N (point z)).col 0

theorem adjusted_one (N : ℕ) : adjusted Y N 1 = (Y.value 0).col 0 := by
  have hp : proj 1 (0 : Space 1) = point 1 := by ext j; simp [proj,point]
  have hw : (0 : Space 1) ∈ domain 1 1 16 := by rw [domain,mem_preimage,hp]; intro i; norm_num [point]
  rw [adjusted,← hp,Y.reduced_proj N hw,LogSolution.gauge,flow_zero,Matrix.mul_one]

theorem adjusted_rule {a : ℂ} (ha : Y.residue 0 = a • (1 : Mat 1)) (N : ℕ)
    {z : ℂ} (hz : z ∈ ball 0 16) (i : Fin l) :
    z * deriv (fun u => adjusted Y N u i) z =
      (Y.left 0 (point z) *ᵥ adjusted Y N z) i + ((N : ℂ)-a)*adjusted Y N z i := by
  have h := Y.reduced_eqn N (point_mem hz) 0 i 0
  have he (G : Rect l 1) : rightTerm N Y.residue G (0 : Fin 1) = ((N : ℂ)-a) • G := by
    change (N : ℂ) • G - G * Y.residue 0 = _
    rw [ha,Matrix.mul_smul,Matrix.mul_one,sub_smul]
  rw [he] at h
  simp only [mixed,Fin.val_zero,zero_lt_one,↓reduceIte,point_update] at h
  exact h

theorem scalar_indicial {a : ℂ} (ha : Y.residue 0 = a • (1 : Mat 1))
    (hb : Y.Bounds B T) (hf : ∀ i j, AnalyticAt ℂ (fun z => Y.left 0 z i j) 0)
    (hn : (Y.value 0).col 0 ≠ 0) :
    ∃ t : ℤ, (endo (Y.left 0 0)).HasEigenvalue (a+t) := by
  let N := l*B+1*T+1
  have ht : l*B+1*T < N := by unfold N; omega
  have hg : AnalyticOnNhd ℂ (adjusted Y N) (ball 0 8) := by
    intro z hz
    refine AnalyticAt.pi fun i => ?_
    exact ((Y.holomorphic_reduced hb ht i 0) _ (point_mem hz)).comp (point_analytic z)
  have h0 : (0 : ℂ) ∈ ball 0 8 := mem_ball_self (by norm_num)
  have hnon : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), adjusted Y N z = 0 := by
    intro he
    have he' := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected h0 he
    have h1 := he' (show (1 : ℂ) ∈ ball 0 8 by simp)
    exact hn (by simpa only [adjusted_one,Pi.zero_apply] using h1)
  have hA (i j) : AnalyticAt ℂ (fun z => Y.left 0 (point z) i j) 0 := by
    have he : AnalyticAt ℂ (fun z => Y.left 0 z i j) (point 0) := hf i j
    exact he.comp (point_analytic _)
  have hh := indicial (A := fun z => Y.left 0 (point z)) (d := (N : ℂ)-a) hA (hg _ h0) hnon
    (Filter.mem_of_superset (ball_mem_nhds (0 : ℂ) (show 0 < (16 : ℝ) by norm_num)) fun _ hz => adjusted_rule Y ha N hz)
  obtain ⟨n,hn⟩ := hh
  refine ⟨(n : ℤ)-(N : ℤ),?_⟩
  have he : a + ((↑n-↑N : ℤ) : ℂ) = (n : ℂ) - ((N : ℂ)-a) := by push_cast; ring
  rw [he]
  exact hn

end SharpPeriods.Boxes.Transverse