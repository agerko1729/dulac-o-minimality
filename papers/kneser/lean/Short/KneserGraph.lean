import Short.KneserSpec
import Short.KneserApplication
import Short.Reduct

/-! The definite description of the Kneser graph. The nonempty case
uses uniqueness and the preservation theorem. In the empty case it is
the base structure. The exact domain statement records this distinction. -/
noncomputable section
open Set
namespace Short.Kneser

theorem spec_iff (A : ℝ → ℝ) : Spec A ↔ IsCoordinate A := by
  constructor
  · rintro ⟨han,hn,he,a,F,h0,h1,hfix,hf,hs,hb,hr⟩
    exact ⟨han,hn,he,a,F,⟨h0,h1,hfix⟩,⟨hf,hs,hb⟩,hr⟩
  · rintro ⟨han,hn,he,a,F,⟨h0,h1,hfix⟩,⟨hf,hs,hb⟩,hr⟩
    exact ⟨han,hn,he,a,F,h0,h1,hfix,hf,hs,hb,hr⟩

theorem spec_unique {A B : ℝ → ℝ} (ha : Spec A) (hb : Spec B) : A = B :=
  ((spec_iff A).mp ha).unique ((spec_iff B).mp hb)

theorem graph_iff {A : ℝ → ℝ} (h : Spec A) (t x : ℝ) : graph t x ↔ A x = t := by
  constructor
  · rintro ⟨B,hb,he⟩
    rw [spec_unique h hb]
    exact he
  · exact fun he => ⟨A,h,he⟩

theorem graph_domain (t : ℝ) : (∃ x, graph t x) ↔ -2 < t ∧ ∃ A, Spec A := by
  constructor
  · rintro ⟨x,A,h,rfl⟩
    have hh := ((spec_iff A).mp h).range_eq
    exact ⟨show A x ∈ Ioi (-2) by rw [← hh]; exact mem_range_self x, A, h⟩
  · rintro ⟨ht,A,h⟩
    have hh := ((spec_iff A).mp h).range_eq
    obtain ⟨x,hx⟩ : t ∈ range A := by rw [hh]; exact ht
    exact ⟨x,A,h,hx⟩

theorem graph_reduction (ha : AbelTheorem) (hbase : GraphOMinimal (fun _ _ => False)) :
    GraphTheorem := by
  refine ⟨?_, graph_domain, fun _ h => graph_iff h, fun _ _ => spec_unique⟩
  by_cases hex : ∃ A, Spec A
  · obtain ⟨A,h⟩ := hex
    have hc := (spec_iff A).mp h
    have he : graph = (fun t x => A x = t) :=
      funext fun t => funext fun x => propext (graph_iff h t x)
    rw [he]
    exact ha A hc.analytic hc.deriv_pos hc.normalized hc.abel
  · have he : graph = (fun _ _ => False) := by
      funext t x
      apply propext
      exact iff_false_intro (fun ⟨A,h,_⟩ => hex ⟨A,h⟩)
    rw [he]
    exact hbase

end Short.Kneser
