import Short.Kneser
import Short.KneserUnivalent
import Short.GraphStatement
import Short.LanguageDefinable

/-! Apply the analytic Abel theorem to the inverse on its natural domain,
using only the fundamental-region properties of Kneser's map. -/
noncomputable section
namespace Short

theorem application (ha : AbelTheorem) : KneserTheorem := by
  intro A T han hn he hc hleft
  let h : Kneser.IsUnivalentAbel A := ⟨han, hn, he, hc⟩
  have hext : (fun t x => -2 < t ∧ T t = x) = (fun t x => A x = t) := by
    funext t x
    apply propext
    constructor
    · rintro ⟨ht,rfl⟩
      obtain ⟨y,rfl⟩ : t ∈ Set.range A := by rw [h.range_eq]; exact ht
      rw [hleft]
    · intro hx
      subst t
      exact ⟨show A x ∈ Set.Ioi (-2) by rw [← h.range_eq]; exact Set.mem_range_self x,
        hleft x⟩
  refine ⟨h.range_eq, ?_, ?_, ?_⟩
  · rw [← hn, hleft]
  · intro t ht
    obtain ⟨x,rfl⟩ : t ∈ Set.range A := by rw [h.range_eq]; exact ht
    rw [← he, hleft, hleft]
  · rw [TetrationOMinimal, hext]
    exact ha A han h.deriv_pos hn he

theorem Kneser.IsUnivalentAbel.definable_tetration {A : ℝ → ℝ} (h : Kneser.IsUnivalentAbel A) :
    letI := structureOf A
    (Set.univ : Set ℝ).DefinableFun language (fun x : Fin 1 → ℝ => Kneser.tetration A (x 0)) :=
  definable_inverse A h.strictMono.injective h.range_eq

end Short
