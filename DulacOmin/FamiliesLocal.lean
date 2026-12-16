module

public import DulacOmin.FamiliesFrame

@[expose] public section

/-!
# Local passages and moving sections at a simple real spectrum point

This formalizes the deduction of the local theorem of *A common o-minimal
structure for Dulac maps and first returns* from monotone
passage in the unit square. We allow a definable restriction on the
trajectory inside the product neighborhood. Positive travel time is
required and the regularity test applies to the whole closed segment.
-/

noncomputable section

open Set Function Filter Topology Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly
open Hilbert16.Interior.Bridge

namespace DulacOmin.Cone

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {T : Set Atom} {V : A × Plane → Plane} {H : Set (A × Plane)} {d : ℕ}

theorem frame_reach_of_gap (h : SquarePassage T) (hp : PolynomialFamily d V)
    (hv : DefMap T univ V) (hH : Definable T H) (e : Plane ≃L[ℝ] Plane)
    (hg : ∀ a, Gap (fun y => frameField e V (a,y)) (fibre (frameRegion e H) a)) :
    Definable T (reach V H) ∧ ∀ a w, (a, w, w) ∉ reach V H := by
  obtain ⟨m, hm⟩ := hp.frame e
  let k := DefMap.var (T := T) (X := A × Plane)
  let p := k.fst.pair (k.snd.apply e.toContinuousLinearMap)
  have hK : Definable T (frameRegion e H) := p.test hH
  have hV : DefMap T univ (frameField e V) := (p.map hv).apply e.symm.toContinuousLinearMap
  have hreach := reach_definable hm.analytic hg (h.monoX hm hV hK) (h.monoY hm hV hK)
  constructor
  · let j := DefMap.var (T := T) (X := A × Ends)
    have he : reach V H = {w : A × Ends |
        (w.1, e.symm w.2.1, e.symm w.2.2) ∈ reach (frameField e V) (frameRegion e H)} :=
      Set.ext fun w => frame_iff e w.1 w.2.1 w.2.2
    rw [he]
    exact (j.fst.pair ((j.snd.fst.apply e.symm.toContinuousLinearMap).pair
      (j.snd.snd.apply e.symm.toContinuousLinearMap))).test hreach
  intro a w hw
  exact no_loop (hm.analytic a) (hg a) ((frame_iff e a w w).mp hw)

theorem frame_reach (h : SquarePassage T) (hp : PolynomialFamily d V)
    (hv : DefMap T univ V) (ha : AnalyticOnNhd ℝ V univ) (hH : Definable T H)
    (e : Plane ≃L[ℝ] Plane) (hgap : frameRegion e H ⊆ gapLocus (frameField e V)) :
    Definable T (reach V H) ∧ ∀ a w, (a, w, w) ∉ reach V H :=
  frame_reach_of_gap h hp hv hH e (gap_of_subset (analytic_frame ha e) hgap)

/-- Reachability and first hits of definable targets in one neighborhood.
The last clause is in section coordinates, retaining the parameter. -/
def LocalPassage (T : Set Atom) (V : A × Plane → Plane) (a : A) (o : Plane) : Prop :=
  ∃ (Λ : Set A) (U : Set Plane), a ∈ Λ ∧ IsOpen Λ ∧ o ∈ U ∧ IsOpen U ∧
    Definable T (Λ ×ˢ U) ∧ Definable T (reach V (Λ ×ˢ U)) ∧
    ∀ H : Set (A × Plane), Definable T H → H ⊆ Λ ×ˢ U → Definable T (reach V H) ∧
      (∀ S : Set (A × Plane), Definable T S → Definable T (hits V H S)) ∧
      ∀ (D E : Set (A × ℝ)) (s t : A × ℝ → Plane), DefMap T D s → DefMap T E t →
        Definable T (sectionHits V H D E s t)

theorem local_family_of_gap (h : SquarePassage T) (hp : PolynomialFamily d V)
    (hv : DefMap T univ V) {a : A} {o : Plane} (e : Plane ≃L[ℝ] Plane) {Λ : Set A} {U : Set Plane}
    (hla : a ∈ Λ) (hlo : IsOpen Λ) (hld : Definable T Λ)
    (hua : o ∈ U) (huo : IsOpen U) (hud : Definable T U)
    (hgap : ∀ b, Gap (fun y => frameField e V (b,y)) (fibre (frameRegion e (Λ ×ˢ U)) b)) :
    LocalPassage T V a o := by
  have hD : Definable T (Λ ×ˢ U) :=
    (hld.pull (ContinuousLinearMap.fst ℝ A Plane)).inter (hud.pull (ContinuousLinearMap.snd ℝ A Plane))
  refine ⟨Λ, U, hla, hlo, hua, huo, hD, (frame_reach_of_gap h hp hv hD e hgap).1, ?_⟩
  intro H hH hsub
  obtain ⟨hr, hn⟩ := frame_reach_of_gap h hp hv hH e (fun b x hx => hgap b x (hsub hx))
  exact ⟨hr, fun _ hs => hits_of_noLoop hp.analytic hn hr hs,
    fun _ _ _ _ hs ht => sectionHits_of_noLoop hp.analytic hn hr hs ht⟩

theorem local_family (h : SquarePassage T) (hp : PolynomialFamily d V)
    (hv : DefMap T univ V) (ha : AnalyticOnNhd ℝ V univ) {a : A} {o : Plane}
    (hs : SimpleReal (fderiv ℝ (fun y => V (a, y)) o)) : LocalPassage T V a o := by
  rw [← jac_eq (ha (a, o) (mem_univ _))] at hs
  obtain ⟨e, Λ, U, hla, hlo, hld, hua, huo, hud, hgap⟩ := frame_neighborhood (T := T) ha hs
  exact local_family_of_gap h hp hv e hla hlo hld hua huo hud
    (gap_of_subset (analytic_frame ha e) hgap)

/-- The phase derivative is taken at the reference parameter only.
Opposite signs or a single zero eigenvalue both give simple real spectrum. -/
theorem local_polynomial (h : SquarePassage T) {n : ℕ} (P Q : JointPoly n)
    {a : Fin n → ℝ} {o : Plane}
    (hs : SimpleReal (fderiv ℝ (fun y => jointField P Q (a, y)) o)) :
    LocalPassage T (jointField P Q) a o := by
  obtain ⟨⟨d, hp⟩, ha, hv⟩ := jointField_properties (T := T) P Q
  exact local_family h hp hv ha hs

/-- Jointly analytic germs of sections admit definable domains through
the limiting points. Transversality and injectivity are unnecessary
for definability of the first-hit relation. -/
theorem LocalPassage.analytic_sections {a : A} {o : Plane} (h : LocalPassage T V a o)
    {s t : A × ℝ → Plane} {b c : ℝ} (hs : AnalyticAt ℝ s (a, b)) (ht : AnalyticAt ℝ t (a, c)) :
    ∃ (Λ : Set A) (U : Set Plane) (D E : Set (A × ℝ)),
      a ∈ Λ ∧ IsOpen Λ ∧ o ∈ U ∧ IsOpen U ∧ (a, b) ∈ D ∧ IsOpen D ∧ (a, c) ∈ E ∧ IsOpen E ∧
      Definable T (reach V (Λ ×ˢ U)) ∧ Definable T (sectionHits V (Λ ×ˢ U) D E s t) := by
  obtain ⟨Λ, U, hla, hlo, hua, huo, hD, hr, hh⟩ := h
  have hs' : AnalyticOnNhd ℝ s {(a, b)} := by rintro _ rfl; exact hs
  have ht' : AnalyticOnNhd ℝ t {(a, c)} := by rintro _ rfl; exact ht
  obtain ⟨D, hDo, hDs, _, hs''⟩ := compact_analytic_graph (T := T) isCompact_singleton hs'
  obtain ⟨E, hEo, hEs, _, ht''⟩ := compact_analytic_graph (T := T) isCompact_singleton ht'
  exact ⟨Λ, U, D, E, hla, hlo, hua, huo, hDs rfl, hDo, hEs rfl, hEo, hr,
    (hh _ hD Subset.rfl).2.2 D E s t hs'' ht''⟩

end DulacOmin.Cone
