module

public import SharpLN.ExpLevels
public import SharpLN.RealJacobian

/-!
# Detecting a regular exponential crossing

Scale the last derivative row by the reciprocal exponential
and the columns by the frame weights. The determinant then
belongs to the algebra with one fewer exponential.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Rectangle

noncomputable section

open Set Function Morse

variable {B n r d : ℕ} {T : Rectangle B} {g : Fin r → T.states → ℝ}
  {f : T.states → ℝ} (hg : ∀ i, T.test B (g i))

include hg in
theorem Algebra.strict (hf : T.Algebra g d f) {z : T.states} (hz : z ∈ T.box) :
    HasStrictFDerivAt f (fderiv ℝ f z) z :=
  strict_of_jet (box_open _ _) hz (fun _ h => hf.diff hg h) (hf.jet_diff hg hz).continuousAt

theorem Algebra.det {M : T.states → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, T.Algebra g d (fun z => M z i j)) :
    T.Algebra g (n*d) (fun z => (M z).det) := by
  simp only [Matrix.det_apply']
  apply Algebra.sum
  intro σ _
  have hp := Algebra.prod Finset.univ (fun i _ => hM (σ i) i)
  simp only [Finset.card_univ, Fintype.card_fin] at hp
  exact hp.c_mul _

namespace Curve

variable (hn : T.dim = n+1) (H : T.states → R n) (v w : T.states → ℝ)

def map (z : T.states) := (H z, Real.exp (-v z) * w z)

def column (z : T.states) (j : Fin T.dim) : R (n+1) :=
  Fin.snoc (fun i => T.weighted j (fun x => H x i) z) (T.weighted j w z - w z * T.weighted j v z)

def matrix (z : T.states) : Matrix (Fin T.dim) (Fin T.dim) ℝ :=
  fun i j => column H v w z j (Fin.cast hn i)

def scale (z : T.states) (i : Fin T.dim) := if Fin.cast hn i = Fin.last n then Real.exp (-v z) else 1

def join (hn : T.dim = n+1) : R n × ℝ →ₗ[ℝ] R T.dim where
  toFun y i := (Fin.snoc y.1 y.2 : R (n+1)) (Fin.cast hn i)
  map_add' x y := by
    funext i
    change (Fin.snoc _ _ : R (n+1)) (Fin.cast hn i) = (Fin.snoc _ _ : R (n+1)) (Fin.cast hn i) + (Fin.snoc _ _ : R (n+1)) (Fin.cast hn i)
    generalize Fin.cast hn i = j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  map_smul' c y := by
    funext i
    change (Fin.snoc _ _ : R (n+1)) (Fin.cast hn i) = c • (Fin.snoc _ _ : R (n+1)) (Fin.cast hn i)
    generalize Fin.cast hn i = j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

theorem join_inj : Injective (join hn) := by
  intro x y h
  have he : (Fin.snoc x.1 x.2 : R (n+1)) = Fin.snoc y.1 y.2 := funext fun i =>
    congrFun h (Fin.cast hn.symm i)
  exact Prod.ext (by simpa using congrArg Fin.init he) (by simpa using congrFun he (Fin.last n))

variable (hH : ∀ i, T.Algebra g d (fun z => H z i)) (hv : T.test B v) (hw : T.test B w)

include hg hH hv hw in
theorem determinant_degree :
    T.Algebra g (B*(d + 4*B)) (fun z => (matrix hn H v w z).det) := by
  have hdim : T.dim ≤ B := by simpa using T.chain.dim_le
  apply Algebra.mono _ (Nat.mul_le_mul_right _ hdim)
  apply Algebra.det
  intro i j
  unfold matrix
  generalize Fin.cast hn i = k
  refine Fin.lastCases ?_ (fun a => ?_) k
  · simp only [column, Fin.snoc_last]
    have h₁ : T.Algebra g (B+B) (T.weighted j w) := .base (test_weighted hw j)
    have h₂ : T.Algebra g (B+(B+B)) (fun z => w z * T.weighted j v z) :=
      (Algebra.base hw).mul (.base (test_weighted hv j))
    exact (h₁.mono (by omega)).sub (h₂.mono (by omega))
  · simp only [column, Fin.snoc_castSucc]
    exact ((hH a).derivative hg j).mono (by omega)

include hg hH hv hw in
theorem strict {z : T.states} (hz : z ∈ T.box) :
    HasStrictFDerivAt (map H v w) (fderiv ℝ (map H v w) z) z := by
  have h := hasStrictFDerivAt_pi.mpr fun i => (hH i).strict hg hz
  have hv' := (Algebra.base hv).strict hg hz
  have hw' := (Algebra.base hw).strict hg hz
  have ha := h.prodMk (hv'.neg.exp.fun_mul hw')
  rw [show fderiv ℝ (map H v w) z = _ from ha.hasFDerivAt.fderiv]
  exact ha

include hg hH hv hw in
theorem det_iff {z : T.states} (hz : z ∈ T.box) :
    (matrix hn H v w z).det ≠ 0 ↔ Injective (fderiv ℝ (map H v w) z) := by
  have h : DifferentiableAt ℝ H z := differentiableAt_pi.mpr fun i => (hH i).diff hg hz
  have hv' := (test_diff hv hz).hasFDerivAt
  have hw' := (test_diff hw hz).hasFDerivAt
  have ha := h.hasFDerivAt.prodMk (hv'.neg.exp.fun_mul hw')
  let L := fderiv ℝ (map H v w) z
  have hl (t : T.states) : L t = (fderiv ℝ H z t,
      Real.exp (-v z) * (fderiv ℝ w z t - w z * fderiv ℝ v z t)) := by
    rw [show L = _ from ha.fderiv]
    apply Prod.ext
    · rfl
    · simp only [ContinuousLinearMap.prod_apply, Pi.neg_apply, add_apply, smul_apply, smul_eq_mul, neg_apply]
      ring
  let u := scale hn v z
  have hs (i) : u i ≠ 0 := by unfold u scale; split <;> simp
  apply Morse.determinant L.toLinearMap (join hn) (join_inj hn) _ u (T.A.realWeight z) hs (weight_ne hz)
  intro i j
  change u i * column H v w z j (Fin.cast hn i) = T.A.realWeight z j *
    (Fin.snoc (L (Pi.single j 1)).1 (L (Pi.single j 1)).2 : R (n+1)) (Fin.cast hn i)
  rw [hl]
  unfold u scale column
  generalize Fin.cast hn i = k
  refine Fin.lastCases ?_ (fun a => ?_) k
  · simp only [↓reduceIte, Fin.snoc_last, weighted, jet]
    ring
  · simp only [Fin.castSucc_ne_last, ↓reduceIte, one_mul, Fin.snoc_castSucc, weighted, jet, fderiv_apply h]
    rfl

end Curve

end

end SharpLN.Annular.Rectangle
