import Short.Main
import Short.KneserApplication
import Short.TetrationReduction
import Short.Full

noncomputable section
namespace Short

theorem analytic_abel_oMinimal : AbelTheorem :=
  fun _ han hp hn he =>
    graph_of_inverse (fun _ _ => Iff.rfl) (oMinimal han hp hn he)

theorem real_tetration_oMinimal : RealTetrationTheorem :=
  RealTetration.reduction analytic_abel_oMinimal

theorem kneser_oMinimal : KneserTheorem :=
  application analytic_abel_oMinimal

theorem Kneser.IsUnivalentAbel.oMinimal {A : ℝ → ℝ} (h : Kneser.IsUnivalentAbel A) :
    TetrationOMinimal (Kneser.tetration A) :=
  (kneser_oMinimal A _ h.analytic h.normalized h.abel h.complex h.tetration_abel).2.2.2

/-- The uniquely determined Kneser solution, given existence of the
conformal tiling. -/
theorem Kneser.expω_oMinimal (h : Kneser.HasCoordinate) :
    TetrationOMinimal (Kneser.expω h) :=
  (Kneser.isCoordinate_logω h).univalent.oMinimal

theorem Full.real_tetration_oMinimal : Full.RealTheorem :=
  fun T hn he hp => Full.fromGraph (Short.real_tetration_oMinimal T hn he hp)

theorem Full.kneser_oMinimal : Full.KneserTheorem :=
  fun A T han hn he hc ht => Full.fromGraph (Short.kneser_oMinimal A T han hn he hc ht).2.2.2

theorem Full.expω_oMinimal (h : Kneser.HasCoordinate) : Full.OMinimal (Kneser.expω h) :=
  Full.fromGraph (Kneser.expω_oMinimal h)

end Short
