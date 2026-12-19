module

public import PeriodSphere.Rank
public import PeriodSphere.Principal

@[expose] public section

/-!
# The finite sheets over the nonvanishing locus of the quadric
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

variable {d z : ℂ}

theorem root_nonzero_eqn (h : d ≠ 0) : root d ^ 2 * d = 1 := by
  rw [root,inv_pow,sqrt_sq,inv_mul_cancel₀ h]

theorem root_cases (h : d ≠ 0) (hz : z ^ 2 * d = 1) : ∃ b : Bool, (unit b : ℂ) * root d = z := by
  have he := mul_right_cancel₀ h (hz.trans (root_nonzero_eqn h).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with eq | eq
  · exact ⟨true,by simp [unit,eq]⟩
  exact ⟨false,by simp [unit,eq]⟩

namespace System

variable {a n q : ℕ} (P : System a n q) (s : CSpace a) (y : CSpace (n+1))

def base := {y : CSpace (n+1) | (∑ i, y i ^ 2) = 1 ∧ ∀ j, P.denom s y j ≠ 0}
def above := {x : Point n q | P.system s x = 1 ∧ Y x = y}

def sheet (e : Fin q → Bool) : Point n q := Fin.append y (fun j => (unit (e j) : ℂ) * root (P.denom s y j))

variable {s y}

theorem base_of_mem {x : Point n q} (h : x ∈ P.above s y) : y ∈ P.base s := by
  rcases h with ⟨h,rfl⟩
  exact ⟨(P.equations h).1,fun j => (P.nonzero h j).1⟩

theorem sheet_mem (hy : y ∈ P.base s) (e : Fin q → Bool) : P.sheet s y e ∈ P.above s y := by
  refine ⟨?_,Y_append _ _⟩
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [system,Fin.cons_zero,sheet,Y_append,Pi.one_apply] using hy.1
  simp only [system,Fin.cons_succ,sheet,Y_append,Z_append,Pi.one_apply,mul_pow,← Complex.ofReal_pow,unit_sq,
    Complex.ofReal_one,one_mul]
  exact root_nonzero_eqn (hy.2 j)

def sectionMap (hy : y ∈ P.base s) (e : Fin q → Bool) : P.above s y := ⟨P.sheet s y e,P.sheet_mem hy e⟩

theorem bijective (hy : y ∈ P.base s) : Function.Bijective (P.sectionMap hy) := by
  constructor
  · intro b c he
    funext j
    have hh := congrArg (fun z : P.above s y => Z z.val j) he
    simp only [sectionMap,sheet,Z_append] at hh
    have hd : root (P.denom s y j) ≠ 0 := by
      have hz := root_nonzero_eqn (hy.2 j)
      intro he
      simp [he] at hz
    have ht := mul_right_cancel₀ hd hh
    cases h₁ : b j <;> cases h₂ : c j <;> first | rfl | norm_num [unit,h₁,h₂] at ht
  rintro ⟨x,hx,he⟩
  have hr := (P.equations hx).2
  rw [he] at hr
  choose b hb using fun j => root_cases (hy.2 j) (hr j)
  refine ⟨b,Subtype.ext ?_⟩
  change Fin.append y (fun j => (unit (b j) : ℂ) * root (P.denom s y j)) = x
  rw [funext hb,← he,recover]

theorem fiber_count (s : CSpace a) (y : CSpace (n+1)) :
    (P.above s y).Finite ∧ (P.above s y).ncard = if y ∈ P.base s then 2^q else 0 := by
  by_cases h : y ∈ P.base s
  · let e := Equiv.ofBijective (P.sectionMap h) (P.bijective h)
    let _ := Fintype.ofEquiv _ e
    refine ⟨Set.toFinite _,?_⟩
    rw [ite_eq_left h,← Nat.card_coe_set_eq,Nat.card_congr e.symm]
    simp
  have he : P.above s y = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ hx => h (P.base_of_mem hx))
  simp [he,h]

end System
end SharpPeriods.Sphere
