module

public import PeriodCycles.Size
public import PeriodCycles.Family

@[expose] public section

/-!
# A fixed number of elementary iterations for simplex differentiation

The size includes the ambient dimensions and the budgets of
the original simplex and coefficient graphs. It does not
include any derivative or density description.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Volumes Boxes

namespace Size.Fits

variable {t p k n m u D H : ℕ}

theorem test (hn : Fits t p n) (hm : Fits t p m) : Fits t (p+3) (Jet.testCost n m) := by
  have he := ((two t).add ((two t).mul hn)).add ((const t (x := 4) (by decide)).mul hm)
  exact he.widen (by omega)

theorem valid (hu : Fits t p u) (hn : Fits t p n) (hm : Fits t p m) (hd : Fits t p D) :
    Fits t (p+15) (Jet.validCost u n m D) := by
  have hi : Fits t (p+3) (Jet.inputs n m) := ((hn.add (hm.add hm)).add (one t)).widen (by omega)
  have hu' := hu.add (two t)
  have hr : Fits t (p+7) (Jet.remainderCost (u+2) n m D) :=
    ((hu'.add hi).project ((hd.add hd).add (hn.test hm))).widen (by omega)
  exact ((hu.add (one t)).project ((one t).add (hu'.project ((one t).add hr)))).widen (by omega)

theorem derivative (hu : Fits t p u) (hn : Fits t p n) (hm : Fits t p m) (hd : Fits t p D) :
    Fits t (p+22) (Jet.derivativeCost u n m D) := by
  have hv : Fits t (p+2) (u+n*m) := (hu.add (hn.mul hm)).widen (by omega)
  have h : p ≤ p+2 := by omega
  have he := hv.valid (hn.widen h) (hm.widen h) (hd.widen h)
  exact ((hu.valid hn hm hd).add ((two t).add (hv.project he))).widen (by omega)

theorem inputSize (hk : Fits t p k) (hn : Fits t p n) (hm : Fits t p m)
    (hd : Fits t p D) (hh : Fits t p H) :
    Fits t (p+34) (Family.inputSize k n m D H) := by
  have hw : Fits t (p+3) (witnesses n m) := (hm.add ((hn.mul hm).add (hm.pow hn))).widen (by omega)
  have hl := hk.add (hn.add (one t))
  let u := k+(n+1)+witnesses n m
  have hu : Fits t (p+7) u := (hl.add hw).widen (by omega)
  have ht : Fits t (p+7) (Tests.totalCost (k+n) m D) :=
    (hd.add ((((hk.add hn).add hm).project hd).add (two t))).widen (by omega)
  have h' : p ≤ p+7 := by omega
  have he := hu.derivative (hn.widen h') (hm.widen h') ht
  have hg := hh.add ((two t).mul (hn.add (one t)))
  have hc : Fits t (p+34) (densityCost k n m D H) :=
    (hu.project (hd.add (he.add hg))).widen (by omega)
  exact (hl.merge hc).widen (by omega)

end Size.Fits

/-- A uniform format and degree for the graph of each real
component over the slot set. -/
def simplexCost (P : ℕ → ℕ) (N : ℕ) := P (Size.height N 34) + N + 2

theorem simplexCost_primrec {P : ℕ → ℕ} (hp : Primrec P) : Primrec (simplexCost P) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (hp.comp (Size.primitive _)) .id) (.const _)

theorem simplexCost_mono {P : ℕ → ℕ} (hp : Monotone P) : Monotone (simplexCost P) :=
  fun _ _ h => Nat.add_le_add_right (Nat.add_le_add (hp (Size.monotone _ h)) h) _

theorem Family.cost {k n m N : ℕ} {U : Set (RealSpace k)} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (S : Family U n m N E)
    {L : E →L[ℝ] ℝ} (hL : S.Coefficients L N) (hk : k ≤ N) (hn : n ≤ N) (hm : m ≤ N)
    {P : ℕ → ℕ} (hP : IntegralBound P) :
    GraphOn U (fun t (_ : Fin 1) => L (S.value t)) (simplexCost P N) (simplexCost P N) := by
  have hb : Family.inputSize k n m N N ≤ Size.height N 34 :=
    (Size.Fits.start hk).inputSize (Size.Fits.start hn) (Size.Fits.start hm)
      (Size.Fits.start le_rfl) (Size.Fits.start le_rfl)
  exact (S.integral_cost hL hb hP).enlarge (by unfold simplexCost; omega) (by unfold simplexCost; omega)


end SharpPeriods.Cycles
