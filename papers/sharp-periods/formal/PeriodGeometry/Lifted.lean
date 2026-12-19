module

public import PeriodGeometry.Fundamental
public import PeriodGeometry.Monodromy

@[expose] public section

/-!
# From a flat system to its monodromy on the logarithmic cover

The flatness equations are imposed only on the regular locus.
Solving on the lifted domain gives normalized fundamental
solutions. Uniqueness constructs the continuation matrices from
their values after the coordinate circuits.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes SharpPeriods.Boxes.Cover

namespace SharpPeriods.Horizontal

variable {n s l r : ℕ} {R : ℝ}

def regularDisc (n s : ℕ) (R : ℝ) := polydisc n R ∩ regular n s

def md (s : ℕ) (j : Fin n) (M : Space n → Rect l r) (z : Space n) : Rect l r :=
  fun a b => mixed s (fun y => M y a b) z j

def liftMatrix (s : ℕ) (M : Space n → Mat r) (w : Space n) : Mat r := M (proj s w)

theorem HolMat.lifted {A : Space n → Mat r} (ha : HolMat A (regularDisc n s R)) :
    HolMat (liftMatrix s A) (domain n s R) :=
  fun i j w hw => (ha i j _ ⟨hw,proj_regular s w⟩).comp (Cover.proj_analytic s w)

theorem dm_lift {A : Space n → Mat r} (ha : HolMat A (regularDisc n s R)) (j : Fin n)
    {w : Space n} (hw : w ∈ domain n s R) :
    dm j (liftMatrix s A) w = md s j A (proj s w) := by
  ext a b
  exact direction_eq_of_slice (ha.lifted a b _ hw).differentiableAt _
    (proj_deriv (ha a b _ ⟨hw,proj_regular s w⟩).differentiableAt j)

theorem origin_mem (h : 1 < R) : (0 : Space n) ∈ domain n s R := by
  intro i
  by_cases hi : i.val < s
  · simpa [proj,hi] using h
  · simpa [proj,hi] using zero_lt_one.trans h

/-- A square connection on a punctured polydisc. Its entries
need not extend through the boundary. -/
structure System (n s r : ℕ) (R : ℝ) where
  axes : s ≤ n
  radius : 1 < R
  left : Fin n → Space n → Mat r
  analytic : ∀ j, HolMat (left j) (regularDisc n s R)
  flat : ∀ z ∈ regularDisc n s R, ∀ i j,
    md s i (left j) z + left j z * left i z = md s j (left i) z + left i z * left j z

namespace System

variable (S : System n s r R)

def lifted (j : Fin n) := liftMatrix s (S.left j)

theorem connection : Connection S.lifted (domain n s R) where
  isOpen := domain_open
  stable i := domain_stable i S.radius
  origin := origin_mem S.radius
  analytic i := (S.analytic i).lifted
  flat w hw i j := by
    unfold lifted
    rw [dm_lift (S.analytic j) i hw, dm_lift (S.analytic i) j hw]
    exact S.flat _ ⟨hw,proj_regular s w⟩ i j

def normalized : Space n → Mat r := S.connection.fundamental.choose

theorem normalized_spec : Fundamental (domain n s R) S.lifted S.normalized :=
  S.connection.fundamental.choose_spec

def monodromy (i : Fin s) := S.normalized (circuit S.axes i)

theorem monodromy_unit (i : Fin s) : IsUnit (S.monodromy i) := by
  apply S.connection.invertible S.normalized_spec
  simpa using (circuit_mem S.axes i).mpr S.connection.origin

theorem shifted_section (i : Fin s) (b : Fin r) :
    Section (domain n s R) S.lifted (fun w => (S.normalized (w+circuit S.axes i)).col b) := by
  let v := circuit S.axes i
  have hv (w) (hw : w ∈ domain n s R) : w+v ∈ domain n s R := (circuit_mem _ _).mpr hw
  have ha : HolVec (fun w => (S.normalized (w+v)).col b) (domain n s R) :=
    fun a w hw => (S.normalized_spec.1 a b _ (hv w hw)).comp (f := fun w => w+v) (analyticAt_id.add analyticAt_const)
  refine ⟨ha,fun j w hw => ?_⟩
  have h := S.normalized_spec.2.1 (w+v) (hv w hw) j
  have hl : S.lifted j (w+v) = S.lifted j w := by simp [lifted,liftMatrix,v,proj_circuit]
  rw [hl] at h
  funext a
  have hd := (S.normalized_spec.1 a b _ (hv w hw)).differentiableAt.hasFDerivAt.comp w
    ((hasFDerivAt_id (𝕜 := ℂ) w).add_const v)
  have he : dv j (fun w => (S.normalized (w+v)).col b) w a = dm j S.normalized (w+v) a b := by
    exact congrArg (fun L : Space n →L[ℂ] ℂ => L (Pi.single j 1)) hd.fderiv
  exact he.trans (congrArg (fun M : Mat r => M a b) h)

theorem generator (w : Space n) (hw : w ∈ domain n s R) (i : Fin s) :
    S.normalized (w+circuit S.axes i) = S.normalized w * S.monodromy i := by
  ext a b
  have h := S.connection.represent S.normalized_spec (S.shifted_section i b) w hw
  simp only [zero_add] at h
  exact congrFun h a

def solution : MonodromySolution n s r r R where
  axes := S.axes
  left := S.left
  value := S.normalized
  monodromy := S.monodromy
  analytic w hw a b := S.normalized_spec.1 a b w hw
  eqn w hw j a b := by
    rw [(slice_deriv (S.normalized_spec.1 a b w hw).differentiableAt j).deriv]
    exact congrArg (fun M : Mat r => M a b) (S.normalized_spec.2.1 w hw j)
  generator := S.generator

theorem commute : Commuting S.monodromy := by
  apply S.solution.commuting_of_rank S.connection.origin
  change Function.Injective (S.normalized 0).mulVec
  rw [S.normalized_spec.2.2]
  exact fun _ _ h => by simpa using h

end System

end SharpPeriods.Horizontal