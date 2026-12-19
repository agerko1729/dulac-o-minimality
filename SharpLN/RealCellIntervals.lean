module

public import SharpLN.GraphMargins
import all SharpLN.GraphMargins
import Mathlib.Tactic.Linarith

/-!
# The topology of real cells including point fibers

On the real part every non-point fiber is an open
interval. Give a point fiber a dummy interval and
collapse its coordinate by a linear mask.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

open Set Filter Function
open scoped Topology

noncomputable section

variable {n k : ℕ} {δ : ℝ}

namespace Fiber

def mask (F : Fiber n) : ℝ := match F with
  | .point => 0
  | _ => 1

def lo (F : Fiber n) (x : RealSpace n) : ℝ := match F with
  | .point => -1
  | .disc r => -‖r‖
  | .punctured _ => 0
  | .annulus r _ => ‖r (liftReal x)‖

def hi (F : Fiber n) (x : RealSpace n) : ℝ := match F with
  | .point => 1
  | .disc r => ‖r‖
  | .punctured r | .annulus _ r => ‖r (liftReal x)‖

variable (F : Fiber n) (x : RealSpace n) (t : ℝ)

theorem real_interval : F.contains (liftReal x) t ∧ F.positive t ↔
    F.mask * t = t ∧ t ∈ Ioo (F.lo x) (F.hi x) := by
  rw [← F.gap_pos]
  cases F with
  | point =>
    simp only [pointCondition,gap,mask,lo,hi,zero_mul,zero_lt_one,and_true]
    exact ⟨fun h => by subst t; simp,fun h => h.1.symm⟩
  | disc | punctured | annulus => simp [pointCondition,gap,mask,lo,hi,abs_lt]

theorem mask_interval (h : t ∈ Ioo (F.lo x) (F.hi x)) :
    F.contains (liftReal x) (↑(F.mask*t) : ℂ) ∧ F.positive (F.mask*t) := by
  rw [real_interval]
  cases F <;> simp [mask,lo,hi] at * <;> assumption

theorem lo_hi (ho : F.orderedAt (liftReal x)) : F.lo x < F.hi x := by
  cases F with
  | point => norm_num [lo,hi]
  | disc => exact neg_lt_self (norm_pos_iff.mpr ho)
  | punctured => exact norm_pos_iff.mpr ho
  | annulus => exact ho.2

theorem ends_cont {C : Cell n} {c : ℕ} (hp : 0 < δ) (hq : δ ≤ 1)
    (hb : (F.extend δ).budget (C.extend δ) c k) :
    ContinuousOn F.lo C.realDomain ∧ ContinuousOn F.hi C.realDomain := by
  cases F with
  | point | disc => exact ⟨continuousOn_const,continuousOn_const⟩
  | punctured => exact ⟨continuousOn_const,(real_outer hp hq hb).norm⟩
  | annulus =>
    obtain ⟨i,j,hl,hu,_⟩ := hb
    exact ⟨(real_inner hp hq hl).norm,(real_outer hp hq hu).norm⟩

@[simp]
theorem mask_extend : (F.extend δ).mask = F.mask := by cases F <;> rfl

end Fiber

namespace Cell

def mask : {n : ℕ} → Cell n → RealSpace n
  | _, .nil => Fin.elim0
  | _, .snoc C F => Fin.snoc C.mask F.mask

def flatten (C : Cell n) : RealSpace n →L[ℝ] RealSpace n :=
  ContinuousLinearMap.pi (fun i => C.mask i • (ContinuousLinearMap.proj i : RealSpace n →L[ℝ] ℝ))

theorem flatten_init (C : Cell n) (F : Fiber n) (x : RealSpace (n+1)) :
    Fin.init ((C.snoc F).flatten x) = C.flatten (Fin.init x) := by
  ext i
  change Fin.snoc (α := fun _ => ℝ) C.mask F.mask i.castSucc * _ = C.mask i * _
  rw [Fin.snoc_castSucc]
  rfl

theorem flatten_last (C : Cell n) (F : Fiber n) (x : RealSpace (n+1)) :
    (C.snoc F).flatten x (Fin.last n) = F.mask * x (Fin.last n) := by
  change Fin.snoc (α := fun _ => ℝ) C.mask F.mask (Fin.last n) * _ = _
  rw [Fin.snoc_last]
  rfl

theorem flatten_real (C : Cell n) {x : RealSpace n} (hx : x ∈ C.realDomain) : C.flatten x = x := by
  induction C with
  | nil => exact Subsingleton.elim _ _
  | snoc C F ih =>
    refine funext (Fin.lastCases ?_ fun i => ?_)
    · rw [flatten_last]
      exact ((F.real_interval _ _).mp hx.2).1
    · exact congrFun ((flatten_init C F x).trans (ih hx.1)) i

@[simp]
theorem mask_extend (C : Cell n) : (C.extend δ).mask = C.mask := by
  induction C with
  | nil => rfl
  | snoc C F ih => simp only [extend,mask,ih,Fiber.mask_extend]

theorem flatten_extend (C : Cell n) : (C.extend δ).flatten = C.flatten := by
  simp only [flatten,mask_extend]

end Cell

end

end SharpLN.LN
