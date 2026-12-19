module

public import PeriodVolumes.Boolean
public import PeriodVolumes.Signed

@[expose] public section

/-!
# Volumes of Boolean sign conditions from strict polynomial regions

Splitting a test into success and failure requires three smaller
volumes. Equality conditions, including tests that vanish identically
on a whole fiber, are retained by subtraction.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes MvPolynomial SharpLN.Filtration

variable {k m F D : ℕ} {s L : Finset (RPoly (k+m))} {Q : Set (RealSpace (k+m))}

theorem continuous_fiber (t : RealSpace k) :
    Continuous (fun x : RealSpace m => Fin.append t x) := by
  apply continuous_pi
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · simpa only [Fin.append_left] using (continuous_const : Continuous (fun _ : RealSpace m => t j))
  · simpa only [Fin.append_right] using (continuous_apply j : Continuous (fun x : RealSpace m => x j))

def strictRegion (L : Finset (RPoly (k+m))) (t : RealSpace k) : Set (RealSpace m) :=
  {x ∈ unit m | ∀ p ∈ L, 0 < eval (Fin.append t x) p}

def window (L : Finset (RPoly (k+m))) (Q : Set (RealSpace (k+m))) (t : RealSpace k) :=
  strictRegion L t ∩ (Fin.append t ⁻¹' Q)

theorem window_finite (L : Finset (RPoly (k+m))) (Q : Set (RealSpace (k+m))) (t : RealSpace k) :
    volume (window L Q t) ≠ ⊤ :=
  measure_ne_top_of_subset (show window L Q t ⊆ unit m from fun _ hx => hx.1.1) (finite_unit m).ne

theorem measurable_region (L : Finset (RPoly (k+m))) (t : RealSpace k) :
    MeasurableSet (strictRegion L t) := by
  have he : strictRegion L t = unit m ∩ ⋂ p ∈ L, Fin.append t ⁻¹' strictTest p := by
    ext; simp [strictRegion,strictTest]
  rw [he]
  exact (measurable_unit m).inter (L.measurableSet_biInter fun p _ =>
    (measurable_strict p).preimage (continuous_fiber t).measurable)

theorem measurable_window (L : Finset (RPoly (k+m))) (h : MeasurableSet Q) (t : RealSpace k) :
    MeasurableSet (window L Q t) :=
  (measurable_region L t).inter (h.preimage (continuous_fiber t).measurable)

theorem window_insert (L : Finset (RPoly (k+m))) (p : RPoly (k+m))
    (Q : Set (RealSpace (k+m))) (t : RealSpace k) :
    window (insert p L) Q t = window L Q t ∩ (Fin.append t ⁻¹' strictTest p) := by
  ext x
  simp only [window,strictRegion,strictTest,mem_inter_iff,mem_ofPred_eq,mem_preimage,
    Finset.forall_mem_insert]
  tauto

theorem window_split {p : RPoly (k+m)} (h : Decides (insert p s) Q)
    (L : Finset (RPoly (k+m))) (t : RealSpace k) :
    let A := saturation s (Q ∩ strictTest p)
    let B := saturation s (Q \ strictTest p)
    realVolume (window L Q) t = realVolume (window (insert p L) A) t +
      (realVolume (window L B) t - realVolume (window (insert p L) B) t) := by
  let A := saturation s (Q ∩ strictTest p)
  let B := saturation s (Q \ strictTest p)
  let T := Fin.append t ⁻¹' strictTest p
  let X := window (insert p L) A t
  let Y := window L B t
  have hT : MeasurableSet T := (measurable_strict p).preimage (continuous_fiber t).measurable
  have hY : MeasurableSet Y := measurable_window L (saturation_decides _ _).measurable t
  have he : window L Q t = X ∪ (Y \ T) := by
    have he' : Q = (strictTest p ∩ A) ∪ (B \ strictTest p) := h.split
    unfold X Y T
    rw [window_insert]
    ext x
    simp only [window,mem_inter_iff,mem_preimage,mem_union,mem_sdiff]
    have := Set.ext_iff.mp he' (Fin.append t x)
    simp only [mem_inter_iff,mem_union,mem_sdiff] at this
    tauto
  have hd : Disjoint X (Y \ T) := Set.disjoint_left.mpr fun _ hx hy =>
    hy.2 ((Set.ext_iff.mp (window_insert L p A t) _).mp hx).2
  have hXF : volume X ≠ ⊤ := window_finite _ _ _
  have hYF : volume Y ≠ ⊤ := window_finite _ _ _
  change volume.real (window L Q t) = volume.real X +
    (volume.real Y - volume.real (window (insert p L) B t))
  rw [he,measureReal_union hd (hY.diff hT) hXF (measure_ne_top_of_subset sdiff_subset hYF),
    window_insert]
  exact congrArg (volume.real X + ·) (eq_sub_of_add_eq (measureReal_sdiff_add_inter hT hYF))

def strictBound (P : Finset (RPoly (k+m))) (F D : ℕ) : Prop :=
  ∀ L ⊆ P, Psi (k+1) (graph univ (realVolume (strictRegion L))) F D

theorem zero_cost (k : ℕ) : Psi (k+1) (graph univ (fun _ => 0)) (k+1) 1 := by
  have he : graph univ (fun _ : RealSpace k => 0) = zeros (X (Fin.last k)) := by
    ext x; simp [graph,zeros]
  rw [he]
  simpa only [totalDegree_X] using Cost.poly (A := Leaves) (X (Fin.last k))

/-- A uniform strict-region estimate suffices for every Boolean
combination. The length of the Boolean expression is immaterial. -/
theorem window_cost {P : Finset (RPoly (k+m))} (hb : strictBound P F D)
    (hs : s ⊆ P) (hl : L ⊆ P) (hq : Decides s Q) :
    Psi (k+1) (graph univ (realVolume (window L Q)))
      (F+s.card*(2*(k+3))) (4^s.card*(D+10)) := by
  classical
  induction s using Finset.induction_on generalizing Q L with
  | empty =>
    simp only [Finset.card_empty,zero_mul,add_zero,pow_zero,one_mul]
    have h := hb L hl
    rcases hq.empty with rfl | rfl
    · have he : realVolume (window L ∅) = fun _ => 0 := by funext t; simp [realVolume,window]
      rw [he]
      exact (zero_cost k).enlarge (psi_arity h) (by omega)
    · have he : window L univ = strictRegion L := by funext t; simp [window]
      rw [he]
      exact h.enlarge le_rfl (by omega)
  | @insert p s hp ih =>
    let A := saturation s (Q ∩ strictTest p)
    let B := saturation s (Q \ strictTest p)
    have hs' : s ⊆ P := (Finset.subset_insert _ _).trans hs
    have hl' : insert p L ⊆ P := Finset.insert_subset (hs (Finset.mem_insert_self _ _)) hl
    have ha := ih (Q := A) hs' hl' (saturation_decides _ _)
    have h₁ := ih (Q := B) hs' hl (saturation_decides _ _)
    have h₂ := ih (Q := B) hs' hl' (saturation_decides _ _)
    have h := combine_cost ha (combine_cost h₁ h₂ 1 (-1)) 1 1
    simp only [inter_self,one_mul,neg_one_mul,← sub_eq_add_neg,max_self] at h
    have he : realVolume (window L Q) = fun t => realVolume (window (insert p L) A) t +
        (realVolume (window L B) t - realVolume (window (insert p L) B) t) :=
      funext (window_split hq L)
    rw [he,Finset.card_insert_of_notMem hp,Nat.succ_mul,pow_succ]
    have hd : 10 ≤ 4^s.card*(D+10) :=
      (Nat.le_add_left 10 D).trans (Nat.le_mul_of_pos_left _ (by positivity))
    rw [show 4^s.card*4*(D+10) = 4*(4^s.card*(D+10)) by ring]
    exact h.enlarge (by omega) (by omega)

def boundedFamily (Q : Set (RealSpace (k+m))) (t : RealSpace k) : Set (RealSpace m) :=
  unit m ∩ Fin.append t ⁻¹' Q

theorem boolean_cost (hb : strictBound s F D) (hq : Decides s Q) :
    Psi (k+1) (graph univ (realVolume (boundedFamily Q)))
      (F+s.card*(2*(k+3))) (4^s.card*(D+10)) := by
  have he : boundedFamily Q = window ∅ Q := by
    funext t; ext; simp [boundedFamily,window,strictRegion]
  rw [he]
  exact window_cost hb (Finset.Subset.refl s) (Finset.empty_subset _) hq

end SharpPeriods.Volumes
