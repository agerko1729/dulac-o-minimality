import Short.Initial
import Short.DescentTerminal
import Short.HermiteRankInput
import Short.StreamAnalytic

/-! Compare the Hermite lower bound with the strict upper bound
obtained by one-polynomial descent. -/

noncomputable section
namespace Short
open AbelFormalization Filter
open scoped Topology

theorem separated_rank {A : ℝ → ℝ} (hA : IsAbel A)
    {m p a : ℕ} {ι : Type} [Nonempty (Fin m)] (D : RestrictedBox p)
    (rep : ι → Fin m) (off : ι → D.analyticNearClosedBoxSubalgebra)
    (R : ℝ) (F : Fin (m + p + a) → RestrictedSource m p a → ℝ)
    (hF : ∀ i, F i ∈ restrictedExpressionBase D
      (restrictedAbelJetGenerators (a := a) A rep off))
    (x : ℕ → RestrictedSource m p a)
    (hxm : ∀ n, x n ∈ regularZeroSet (restrictedBaseOpenDomain D R) (constraintMap F))
    (hxs : ∀ i, Tendsto (fun n => (x n).1.1 i) atTop atTop)
    (w : RestrictedBoxSpace p) (hw : w ∈ D.closedBox)
    (hwl : Tendsto (fun n => (x n).1.2) atTop (𝓝 w))
    (hsep : ∀ i j : Fin m, i ≠ j → ∀ u v,
      LogScale (fun n => (x n).1.1 i) u ≤ LogScale (fun n => (x n).1.1 j) v →
      Flat.Negl (LogScale (fun n => (x n).1.1 i) u) (LogScale (fun n => (x n).1.1 j) v)⁻¹) :
    False := by
  obtain ⟨d,Y,g,hconst,hg,hY,hhigh⟩ :=
    hA.hermite_hyperreal_rank D rep off R F hF x hxm hxs w hw hwl
  let W : Fin m → Stream d := fun i => stream hA (hxs i) (hY i)
  have hs : Separated W := hsep
  let _ : Algebra ℚ (RealAnalyticGerm p) :=
    ((algebraMap ℝ (RealAnalyticGerm p)).comp (algebraMap ℚ ℝ)).toAlgebra
  have ht : TerminalBound g p := by
    intro h hh t ht hg' z hz hinf'
    exact Descent.terminal_height hh ht g hg' hconst z hz hinf'
  have he : jetAssignment A (fun i n => (x n).1.1 i) Y = initial W := by
    funext v
    rcases v with i | (⟨i,r⟩ | i) <;> rfl
  rw [he] at hhigh
  have hlow := rank_bound g p ht hg W hs (fun _ => 0)
  have hbad := (hhigh.trans (initial_low W g)).trans_lt hlow
  simp only [Fintype.card_fin, ← Nat.cast_add, Nat.add_comm p m, lt_self_iff_false] at hbad

end Short
