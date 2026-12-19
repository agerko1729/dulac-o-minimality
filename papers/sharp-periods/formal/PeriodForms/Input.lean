module

public import PeriodForms.Family
public import PeriodForms.Bounds

@[expose] public section

/-!
# Size of the coverage guard and selected integration data
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Triangulating Transport Chains Volumes Counts

variable {a d n m N : ℕ} {X : Type} [TopologicalSpace X]

theorem regular_mono {F : Frame X m} {U : Set (RealSpace a)} {S : RealSpace a → Set X}
    {ω : RealSpace (a+m) → Form n m ℂ} (h : Regular F U S ω d) (hd : d ≤ N) :
    Regular F U S ω N := by
  refine ⟨h.continuous,fun i => ?_⟩
  obtain ⟨Q,hQ,hv⟩ := h.coefficients i
  exact ⟨Q,hQ.mono hd,hv⟩

namespace RationalFamily

variable (A : RationalFamily a X d)

theorem guard : Signs A.valid (upper 7 d) := by
  have hm := Size.Fits.start A.size
  have hd := Size.Fits.start (show d ≤ d from le_rfl)
  have h₁ := Low.of_signs A.locus hd
  have h₂ := Low.of_signs A.boundary hd
  have hx := Charts.guard A.upperBound hd hm h₁
  have hz : Low d 1 (· ∈ A.frame.incidence (boundaryOn A.bundle)) := by
    unfold boundaryOn
    rw [incident_inter]
    exact h₁.both h₂
  have hq : Low d 6 (fun t => A.dimension ≠ 0 → t ∈ A.lower.valid A.frame (boundaryOn A.bundle)) := by
    by_cases hn : A.dimension = 0
    · exact (Low.always True).iff (fun _ => by simp [hn])
    · have hh := Charts.guard (A.lowerBound hn) (hd.widen (by decide)) (hm.widen (by decide)) hz
      exact hh.iff (fun _ => by simp [hn])
  exact (hx.widen (by decide)).both hq

theorem graph_size (d : ℕ) : 3*(2*d+1) ≤ upper 7 d := by
  have h := Size.Fits.start (show d ≤ d from le_rfl)
  have hc := Size.Fits.const d (x := 3) (by decide)
  exact (hc.mul (((Size.Fits.two d).mul h).add (Size.Fits.one d))).widen (by decide)

attribute [local irreducible] upper

def selected : Selected A.pairing (upper 7 d) where
  ambient := A.ambient
  size := A.size.trans (ascend _ _)
  dimension := A.degree.trans (ascend _ _)
  frame := A.frame
  locus := A.locus.mono (ascend _ _)
  boundary := A.boundary.mono (ascend _ _)
  valid := A.valid
  guard := A.guard
  used := A.used
  included := A.included
  closed := A.closed
  top := A.top.blended
  lower := A.lower.blended
  regular := regular_mono (A.upperBound.on_image (fun _ ht => ht.1)) (graph_size d)
  relative hn := regular_mono ((A.lowerBound hn).on_image (fun _ ht => ht.2 hn)) (graph_size d)
  computes _ ht := A.evaluates ht

end RationalFamily

end SharpPeriods.Forms
