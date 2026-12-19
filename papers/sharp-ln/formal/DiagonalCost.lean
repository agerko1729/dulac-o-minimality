module

public import FixedRestriction
public import SharpLN.Unary
import Mathlib.Order.Interval.Set.Infinite

/-! # The diagonal test needs one polynomial and one projection -/

@[expose] public section
noncomputable section
open Set
namespace Pfaffian.Fixed
open SharpLN.LN SharpLN.Filtration SharpLN.Unary

def line : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.X 1

def tests (n : ℕ) : Fin 2 → Set (RealSpace 2) := ![functionGraph G (f n),zeros line]

theorem trace_diagonal (n : ℕ) : trace (Fin.init '' ⋂ i, tests n i) = diagonal n := by
  ext x
  change (∃ y ∈ ⋂ i, tests n i, Fin.init y = fun _ => x) ↔ x ∈ G ∧ f n x = x
  constructor
  · rintro ⟨y,hy,he⟩
    have h : y 0 ∈ G ∧ f n (y 0) = y 1 := mem_iInter.mp hy 0
    have k : y ∈ zeros line := mem_iInter.mp hy 1
    have e : y 0 = y 1 := by simpa [zeros,line,sub_eq_zero] using k
    have ex : y 0 = x := congrFun he 0
    rw [← e,ex] at h
    exact h
  intro h
  refine ⟨fun _ => x,mem_iInter.mpr fun i => ?_,rfl⟩
  fin_cases i
  · exact h
  change (fun _ => x) ∈ zeros line
  simp [zeros,line]

theorem partition_card {S : Set ℝ} {k : ℕ} (hs : S.Finite) (h : IntervalPartition S k) :
    S.ncard ≤ 2*k := by
  obtain ⟨P,I,hp,_,hi,_,he⟩ := h
  have hem : I = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro J hJ
    have hf : J.Finite := hs.subset fun _ hx => he.symm ▸ Or.inr (mem_iUnion₂_of_mem hJ hx)
    cases (hi J hJ).1 with
    | bounded h => exact Ioo_infinite h hf
    | above a => exact Ioi_infinite a hf
    | below b => exact Iio_infinite b hf
    | whole => exact infinite_univ hf
  simpa [he,hem] using hp

end Pfaffian.Fixed
