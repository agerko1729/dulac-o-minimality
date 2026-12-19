module

public import PeriodVolumes.Coordinates
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# Polynomial open sets in the full coefficient space

Nonvanishing may be tested by a single polynomial in the
flattened coefficient list. Its degree has no effect on
density.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes MvPolynomial
open scoped Topology

variable {m d l n : ℕ}

theorem dense_nonzero (p : RPoly n) (hp : p ≠ 0) : Dense {z | eval z p ≠ 0} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra! hh
  apply hp
  let s i := Ioo (x i - ε) (x i + ε)
  have hs : ∀ i, (s i).Infinite := fun i => Ioo_infinite (by linarith)
  refine MvPolynomial.funext_set s hs fun y hy => ?_
  rw [map_zero]
  by_contra h
  have hd : dist x y < ε := (dist_pi_lt_iff hε).mpr fun i => by
    rw [Real.dist_eq,abs_lt]
    obtain ⟨hl,hu⟩ := hy i (mem_univ i)
    constructor <;> linarith
  exact hd.not_ge (hh y h)

def genericSet (p : RPoly (arity m d l)) : Set (Arrangement m d l) :=
  {s | eval (encode s) p ≠ 0}

theorem generic_dense (p : RPoly (arity m d l)) (hp : p ≠ 0) : Dense (genericSet p) := by
  intro s
  have hc := (decode_continuous m d l).continuousAt (x := encode s)
  have hd := (dense_nonzero p hp) (encode s)
  rw [← decode_encode s]
  refine closure_mono ?_ (mem_closure_image hc hd)
  rintro y ⟨x,hx,rfl⟩
  simpa only [genericSet,mem_ofPred_eq,encode_decode] using hx

theorem generic_open (p : RPoly (arity m d l)) : IsOpen (genericSet p) :=
  isOpen_ne_fun (p.continuous_eval.comp (encode_continuous m d l)) continuous_const

def region (p : RPoly (arity m d l)) := decode ⁻¹' (genericSet p ∩ admissible m d l)

theorem region_open (p : RPoly (arity m d l)) : IsOpen (region p) :=
  ((generic_open p).inter (admissible_open m d l)).preimage (decode_continuous m d l)


end SharpPeriods.Volumes
