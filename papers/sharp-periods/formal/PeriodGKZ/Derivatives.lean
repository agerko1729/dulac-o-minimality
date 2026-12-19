module

public import PeriodGKZ.Laws
public import PeriodHeight.Numerator

@[expose] public section

/-!
# Passing a coefficient power into the numerator of a moment
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes Transport Set

variable {m d l : ℕ}

def moment (p : Poly m) (x : Space m d l) := pmoment (decode x) p

def origin (m d : ℕ) : Power m d := ⟨0,by simp⟩

theorem anchor (a : Fin (l+2)) (b : Power m d) :
    units (a,b) = mon b • units (a,origin m d) := by
  funext i
  by_cases h : i = a <;> simp [units,h,mon,origin]

variable (T : Pivot m d (l+2))

def localSet : Set (Space m d l) := decode ⁻¹' (T.regular ∩ {s | Boundary s})

theorem local_open : IsOpen (localSet T) :=
  (T.open_regular.inter boundary_open).preimage (decode_continuous ..)

variable {T} {x : Space m d l} (hx : x ∈ localSet T)

include hx

theorem differentiable (p : Poly m) : DifferentiableAt ℝ (moment p) x :=
  (T.derivative hx.1 hx.2 p).1.comp x (reading m d l).differentiableAt

theorem along (p : Poly m) (v : Space m d l) :
    fderiv ℝ (moment p) x v = fderiv ℝ (fun s => pmoment s p) (decode x) (decode v) := by
  have h := ((T.derivative hx.1 hx.2 p).1.hasFDerivAt.comp x (reading m d l).hasFDerivAt).fderiv
  exact congrArg (fun w : Space m d l →L[ℝ] ℝ => w v) h

theorem along_slot (p : Poly m) (j : Slot m d l) :
    dir j (moment p) x =
      fderiv ℝ (fun s => pmoment s p) (decode x) (direction ((index m d l).symm j)) := by
  rw [dir,along hx,← reading_eval (Pi.single j 1),reading_dir]

theorem lifted (p : Poly m) (j : Slot m d l) :
    dir j (moment p) x = pmoment (decode x)
      (evolve (T.driver (units ((index m d l).symm j)) (T.lift (decode x))) p) := by
  rw [along_slot hx,(T.derivative hx.1 hx.2 p).2]

theorem shift (p : Poly m) (a : Fin (l+2)) (b : Power m d) :
    dir (atSlot a b) (moment p) x = dir (atSlot a (origin m d)) (moment (p*mon b)) x := by
  let u := units (a,b)
  let w := units (a,origin m d)
  let g := T.driver u (T.lift (decode x))
  let h := T.driver w (T.lift (decode x))
  simp only [lifted hx,atSlot,Equiv.symm_apply_apply]
  change pmoment (decode x) (evolve g p) = pmoment (decode x) (evolve h (p*mon b))
  rw [← Height.boundary_mul,← Height.boundary_mul]
  apply Height.same_lift (T.moments_invariant hx.1 hx.2)
  have hu (j : Connection.Slot m d (l+2)) (i) : (units j i).totalDegree ≤ cutoff m d (l+2) :=
    (units_degree j i).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [Height.balance_mul,Height.balance_mul,show balance _ g = -u from T.driver_solve _ hx.1 _ (hu _),
    show balance _ h = -w from T.driver_solve _ hx.1 _ (hu _),smul_neg,smul_neg,
    show u = mon b • w from anchor a b,smul_smul]

end SharpPeriods.GKZ
