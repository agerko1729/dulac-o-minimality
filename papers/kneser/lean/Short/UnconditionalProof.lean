import Short.UnconditionalStatement
import Short.TilingTheorem

noncomputable section
namespace Short.Kneser

theorem T_eq_of_graph {U : ℝ → ℝ} (hg : ∀ t x, graph t x ↔ -2 < t ∧ U t = x)
    (hz : ∀ t, t ≤ -2 → U t = 0) : T = U := by
  classical
  funext t
  by_cases h : ∃ x, graph t x
  · rw [T, dite_eq_left h]
    exact ((hg _ _).mp (Classical.choose_spec h)).2.symm
  · rw [T, dite_eq_right h]
    exact (hz t (le_of_not_gt (fun ht => h ⟨U t, (hg _ _).mpr ⟨ht,rfl⟩⟩))).symm

theorem realization_of_region (hm : MapExists) (hr : RegionTheorem) (hg : GraphTheorem) :
    Realization := by
  obtain ⟨L,F,hF⟩ := hm
  obtain ⟨A,U,hs,hA,hinv,he,hn,hrec,han,hz,hgrowth,ho,hO⟩ := hr L F hF
  have hspec := hA.spec
  have heq := T_eq_of_graph he hz
  subst U
  have hd (t : ℝ) : (∃! x, graph t x) ↔ -2 < t := by
    constructor
    · rintro ⟨x,hx,_⟩
      exact ((he t x).mp hx).1
    · intro ht
      exact ⟨T t, (he t _).mpr ⟨ht,rfl⟩, fun x hx => ((he t x).mp hx).2.symm⟩
  exact ⟨⟨A,hspec,fun B hb => hg.2.2.2 B A hb hspec⟩,⟨L,F,A,hF,hs,hA,hspec,hinv⟩,
    hd,he,hn,hrec,han,hz,hgrowth,hg.1,ho,hO⟩

theorem preservation_of_realization (h : Realization) : Preservation := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ho⟩ := h
  exact ho

theorem hasCoordinate_of_realization (h : Realization) : HasCoordinate :=
  let ⟨A,ha,_⟩ := h.1
  ⟨A,(spec_iff A).mp ha⟩

theorem realization_eq_expω (h : Realization) (e : HasCoordinate) : T = expω e := by
  obtain ⟨_,⟨L,F,A,_,_,_,hs,hi⟩,_,_,_,_,_,hz,_⟩ := h
  have ha := (spec_iff A).mp hs
  rw [expω_eq e ha]
  funext t
  by_cases ht : -2 < t
  · obtain ⟨x,rfl⟩ : t ∈ Set.range A := by rw [ha.range_eq]; exact ht
    rw [hi,ha.tetration_abel]
  · simp [hz t (not_lt.mp ht),tetration,ht]

end Short.Kneser
