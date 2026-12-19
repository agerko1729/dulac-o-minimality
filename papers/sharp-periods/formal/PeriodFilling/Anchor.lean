module

public import PeriodFilling.Price
public import PeriodFilling.Adapted

@[expose] public section

/-!
# Graph estimates on all successive first faces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {n k p : ℕ} {N : Budget} {α : Type} [Fintype α]

/-- Read the coordinates of a parametrized simplex from its
image, only testing on the image itself. -/
def Anchor (N : Budget) (p : ℕ) (σ : Simp (Vector α) n) :=
  ∃ R : Vector α → RealSpace (n+1) → Prop, Binary N p R ∧ ∀ x y, R (σ x) y ↔ y = coordinates n x

theorem first_coords (x : Delta n) : coordinates (n+1) (front 0 x) = Fin.cons 0 (coordinates n x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact front_self 0 x
  change (front 0 x).weights j.succ = x.weights j
  simpa using front_other 0 x j

theorem first_slot {w : RealSpace k → RealSpace (n+1)} (h : LinearSlot w) :
    LinearSlot (fun z => Fin.cons 0 (w z)) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Rep.const 0 1
  simpa using h j

omit [Fintype α] in
theorem Anchor.face {σ : Simp (Vector α) (n+1)} (h : Anchor N p σ) :
    Anchor N p (Chains.face σ 0) := by
  obtain ⟨R,hR,he⟩ := h
  refine ⟨fun x y => R x (Fin.cons 0 y),⟨fun hu hv => hR.test hu (first_slot hv)⟩,fun x y => ?_⟩
  change R (σ (front 0 x)) (Fin.cons 0 y) ↔ _
  rw [he,first_coords]
  exact ⟨fun hh => by simpa using congrArg Fin.tail hh,fun hh => by rw [hh]⟩

def average (v : Fin (n+1) → Vector α) (x : RealSpace (n+1)) := ∑ i, x i • v i

omit [Fintype α] in
theorem average_slot (v : Fin (n+1) → Vector α) {w : RealSpace k → RealSpace (n+1)} (h : LinearSlot w) :
    LinearSlot (average v ∘ w) := by
  intro i
  simpa only [Function.comp_apply,average,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Nat.add_zero] using
    Rep.sum (fun j => (h j).mul (Rep.const (v j i) 0))

theorem Anchor.price {σ : Simp (Vector α) n} (h : Anchor N p σ) {τ : Simp (Delta n) n}
    (hg : σ.comp τ ∈ geometric α n) (hn : Short N (n+1)) : Priced N (p+3) (coordinates n ∘ τ) := by
  obtain ⟨R,hR,he⟩ := h
  obtain ⟨v,hv⟩ := hg
  have hh (x) : average (vertex ∘ v) (coordinates n x) = σ (τ x) := DFunLike.congr_fun hv x
  constructor
  intro k u w hu hw
  have ha := (hR.test (average_slot (vertex ∘ v) hu) hw).widen (show p ≤ p+2 by omega)
  refine ((std_low hu (by simpa using hn.fits p)).both ha).iff (fun z => ?_)
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨hu',hw'⟩
    obtain ⟨x,hx⟩ := Stokes.coord_exists _ hu'
    rw [hx,hh,he] at hw'
    exact ⟨x,hx,hw'⟩
  · rintro ⟨x,hx,hw'⟩
    rw [hx,hh,he]
    exact ⟨Stokes.coord_mem x,hw'⟩
end SharpPeriods.Filling
