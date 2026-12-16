module

public import DulacOmin.Tangency
public import DulacOmin.FamiliesDerivatives

@[expose] public section

/-!
# Joint definability of the implicit tangency test

The parameter of the field and the parameter of the rule vary
independently. Three linear tests express the regularity of the
auxiliary block and the two required properties of the outlet
derivative. No choice of a local inverse enters the defining formula.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
namespace DulacOmin.Tangency

variable {A P Z : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom}

theorem linearTest_definable :
    Definable T {w : ((Ends × Z) →L[ℝ] (Z × ℝ)) × Plane | linearTest w.1 w.2} := by
  let E := ((Ends × Z) →L[ℝ] (Z × ℝ)) × Plane
  let k := DefMap.var (T := T) (X := E × Z)
  let a := k.fst.fst.eval ((DefMap.const (0 : Ends)).pair k.snd)
  have hi : Definable T {w : E | ∀ u, (w.1 (0, u)).1 = 0 → u = 0} :=
    ((a.fst.test .origin).imp (k.snd.test .origin)).every
  let j := DefMap.var (T := T) (X := (E × Plane) × Z)
  let b := j.fst.fst.fst.eval (((DefMap.const (0 : Plane)).pair j.fst.snd).pair j.snd)
  have hn : Definable T {w : E | ∃ v u, (w.1 ((0, v), u)).1 = 0 ∧
      (w.1 ((0, v), u)).2 ≠ 0} :=
    ((b.fst.test .origin).inter (b.snd.test .origin).compl).ex.ex
  let c := k.fst.fst.eval (((DefMap.const (0 : Plane)).pair k.fst.snd).pair k.snd)
  have hz : Definable T {w : E | ∃ u, w.1 ((0, w.2), u) = 0} := (c.test .origin).ex
  exact hi.inter (hn.inter hz)

theorem test_definable {V : A × Plane → Plane} {R : Rule P Z}
    (hv : DefMap T univ V) (hr : DefMap T R.dom.U R.f) :
    Definable T {w : A × P × Ends × Z |
      Test R w.2.1 (fun b => V (w.1, b)) w.2.2.1.1 w.2.2.1.2 w.2.2.2} := by
  let Q := Ends × Z
  let F := Z × ℝ
  let B := P × Q
  let D := A × B
  let m := ContinuousLinearMap.inr ℝ P Q
  have hd := hr.derivative R.dom.isOpen (fun w hw => (R.analytic w hw).differentiableAt)
  have hm : DefMap T R.dom.U (jac R.f) :=
    DefMap.bilin (ContinuousLinearMap.compL ℝ Q B F) hd
      ((DefMap.const m).restrict hr.domain (subset_univ _))
  let p := ContinuousLinearMap.snd ℝ A B
  let U := p ⁻¹' R.dom.U
  let k := DefMap.var (T := T) (X := D)
  have hV := ((k.fst.pair k.snd.snd.fst.snd).map hv).restrict (hr.domain.pull p) (subset_univ _)
  have ht := ((hm.pull p).pair hV).preimage linearTest_definable
  have hr' := (hr.pull p).preimage .origin
  have he : {w : D | Test R w.2.1 (fun b => V (w.1, b)) w.2.2.1.1 w.2.2.1.2 w.2.2.2} =
      {w : D | w ∈ U ∧ R.f w.2 = 0} ∩
      {w : D | w ∈ U ∧ linearTest (jac R.f w.2) (V (w.1, w.2.2.1.2))} := by
    ext ⟨a, p, ⟨x, y⟩, z⟩
    simp only [mem_ofPred_eq, mem_inter_iff]
    rw [test_iff]
    constructor
    · rintro ⟨hU, h₀, h⟩
      refine ⟨⟨hU, h₀⟩, hU, ?_⟩
      rw [jac_eq (R.analytic _ hU)]
      exact h
    rintro ⟨⟨hU, h₀⟩, _, h⟩
    rw [jac_eq (R.analytic _ hU)] at h
    exact ⟨hU, h₀, h⟩
  rw [he]
  exact hr'.inter ht

theorem projected_test_definable {V : A × Plane → Plane} {R : Rule P Z}
    (hv : DefMap T univ V) (hr : DefMap T R.dom.U R.f) :
    Definable T {w : (A × P × Plane) × Plane |
      ∃ z, Test R w.1.2.1 (fun b => V (w.1.1, b)) w.1.2.2 w.2 z} := by
  let k := DefMap.var (T := T) (X := ((A × P × Plane) × Plane) × Z)
  let l := k.fst.fst
  have hp := l.fst.pair (l.snd.fst.pair ((l.snd.snd.pair k.fst.snd).pair k.snd))
  exact (hp.test (test_definable hv hr)).ex

end DulacOmin.Tangency
