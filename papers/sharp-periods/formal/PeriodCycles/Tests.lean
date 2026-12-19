module

public import PeriodDomains.Branches
public import PeriodVolumes.Polynomial
public import PeriodVolumes.Signs

@[expose] public section

/-!
# Polynomial tests on semialgebraic graphs

Use a sum of squares for a system of polynomial equations.
A linear coordinate substitution preserves the number and
degree of the tests.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes Volumes MvPolynomial SharpLN.Delineation

namespace Tests

variable {n m D E : ℕ} {S T : Set (RealSpace n)} {ι : Type*}

theorem pull (hs : Signs S D) {f : RealSpace m → RealSpace n} (hf : Copy f) :
    Signs (f ⁻¹' S) D := by simpa only [mul_one] using hs.pull (hf.poly le_rfl) le_rfl

theorem compl (hs : Signs S D) : Signs Sᶜ D := by
  obtain ⟨s,h,hb⟩ := hs
  exact ⟨s,fun x y hxy => (h x y hxy).not,hb⟩

theorem union (hs : Signs S D) (ht : Signs T E) : Signs (S ∪ T) (D+E) := by
  simpa only [compl_inter,compl_compl] using compl ((compl hs).inter (compl ht))

theorem positive {f : RealSpace n → ℝ} (hf : Rep f D) (hd : 1 ≤ D) :
    Signs {x | 0 < f x} D := by
  obtain ⟨p,hp,he⟩ := hf
  simpa only [strictTest,he] using Signs.strict hp hd

theorem equations [Fintype ι] {f g : ι → RealSpace n → ℝ}
    (hf : ∀ i, Rep (f i) D) (hg : ∀ i, Rep (g i) D) (hd : 1 ≤ D) :
    Signs {x | ∀ i, f i x = g i x} (2*D) := by
  have hh := Rep.sum (fun i => ((hf i).sub (hg i)).power 2)
  have he : {x | ∀ i, f i x = g i x} = {x | 0 < ∑ i, (f i x-g i x)^2}ᶜ := by
    ext x
    have hp : 0 ≤ ∑ i, (f i x-g i x)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simp only [mem_ofPred_eq,mem_compl_iff,not_lt,le_iff_eq_or_lt,not_lt.mpr hp,or_false]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp [sub_eq_zero]
  rw [he]
  exact compl (positive hh (by omega))

theorem copy_eq {f g : RealSpace n → RealSpace m} (hf : Copy f) (hg : Copy g) :
    Signs {x | f x = g x} 2 := by
  have h := equations (Rep.coordinate hf) (Rep.coordinate hg) le_rfl
  have he : {x | f x = g x} = {x | ∀ i, f x i = g x i} := by ext; exact funext_iff
  rw [he]
  exact h

theorem budget (h : Signs S D) : SharpLN.FiberDescent.SignBudget id S D := by
  obtain ⟨s,hs,hb⟩ := h
  exact ⟨s,hb.card,hb.degree,fun x y hy => hs x y (fun p hp => (hy p hp).1)⟩

theorem measurable_region (s : Finset (RPoly n)) (z : RealSpace n) :
    MeasurableSet (SharpLN.Delineation.region s z) := by
  refine (doubled_decides (s := s) ?_).measurable
  exact fun x y hy => ⟨fun hx => reg_trans hx hy,fun hx => reg_trans hx (reg_symm hy)⟩

end Tests

/-- Domain variables precede target coordinates. -/
def mapGraph {n m : ℕ} (S : Set (RealSpace n)) (f : RealSpace n → RealSpace m) :
    Set (RealSpace (n+m)) := {z | initial z ∈ S ∧ suffix z = f (initial z)}

@[simp] theorem mem_mapGraph {n m : ℕ} {S : Set (RealSpace n)} {f : RealSpace n → RealSpace m}
    {x : RealSpace n} {y : RealSpace m} :
    Fin.append x y ∈ mapGraph S f ↔ x ∈ S ∧ y = f x := by
  simp only [mapGraph,mem_ofPred_eq,initial_append,suffix_append]


end SharpPeriods.Cycles
