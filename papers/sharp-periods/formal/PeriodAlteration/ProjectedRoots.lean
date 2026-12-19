module

public import PeriodAlteration.Roots

@[expose] public section

/-!
# Implicit roots and bounded separation after one polynomial descent
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

namespace Probe

open Polynomial Clusters

variable {n d D m k : ℕ} (P : Source n d D)

def Source.family (x : Space n) : Space d := fun i => -pol (P.c i) x

theorem Source.family_poly : PolyMap P.family :=
  PolyMap.pi fun i => (PolyMap.mv (P.c i)).neg

theorem Source.family_root (x : Space n) (z : ℂ) :
    (form (P.family x)).IsRoot z ↔ P.roots x z := by
  simp [IsRoot,form_eval,Source.family,Source.roots,← sub_eq_add_neg,sub_eq_zero]

variable {P} (S : Projection P) {β : Space m → Space n}

theorem Projection.control (h : Regular β 0) (hb : Bounded k (fun x => pol S.A (β x))) :
    Control S β (fun x => P.family (β x)) k := by
  refine ⟨le_rfl,h.post P.family_poly,h,hb,⟨⟨fun _ => 0,fun _ => 1,.const _ _,.const _ _,
    nonzero_of_value one_ne_zero,?_⟩⟩⟩
  exact .of_forall fun x z hz => by simpa using (P.family_root (β x) z).mp hz

private theorem pair_coeff (x y : ℂ) : coeff 0 ![x,y] = -(1/4) * (x-y) * (x-y) := by
  simp [coeff,centered,factors,Polynomial.coeff_zero_eq_eval_zero,mean,Fin.sum_univ_two,Fin.prod_univ_two]
  ring

theorem Projection.separation (hd : 2 ≤ d) (h : Regular β 0)
    (hb : Bounded k (fun x => pol S.A (β x))) {f g : Space m → ℂ}
    (hf : Regular f 0) (hg : Regular g 0)
    (he : ∀ᶠ x in 𝓝 0, P.roots (β x) (f x) ∧ P.roots (β x) (g x)) :
    Null (fun x => f x-g x) 0 ∨ Bounded k (fun x => f x-g x) := by
  by_cases hz : Null (fun x => f x-g x) 0
  · exact .inl hz
  have hq := Regular.const (-(1/4) : ℂ) (0 : Space m)
  have hn : ¬ Null (fun _ : Space m => -(1/4) : Space m → ℂ) 0 := nonzero_of_value (by norm_num)
  apply test (S.coeff 2 hd 0 (by decide)) h hb (hq.mul (hf.sub hg))
    (nonzero_mul hq (hf.sub hg) hn hz) (hf.sub hg)
  filter_upwards [he] with x hx
  refine ⟨![f x,g x],?_,(pair_coeff _ _).symm⟩
  intro i
  fin_cases i
  · exact hx.1
  exact hx.2

/-- A single polynomial of bounded degree on the base controls the splitting.
No distinct-root hypothesis is imposed. -/
theorem Projection.roots (h : Regular β 0) (hb : Bounded k (fun x => pol S.A (β x))) :
    ∃ z : Space m → Space d, Regular z 0 ∧
      (∀ᶠ x in 𝓝 0, form (P.family (β (powers (common d) x))) = factors (z x)) ∧
        ∀ i j, Null (fun x => z x i - z x j) 0 ∨ Bounded (k*common d) (fun x => z x i - z x j) := by
  obtain ⟨z,hz,he⟩ := (S.control h hb).roots
  refine ⟨z,hz,he,fun i j => ?_⟩
  by_cases hd : 2 ≤ d
  swap
  · have hij : i = j := Fin.ext (by omega)
    exact .inl (.of_forall fun _ => by simp [hij])
  have hc := (common_pos d).ne'
  apply S.separation hd (h.power_pull hc) (hb.ramified hc)
    (hz.post (axis_poly i)) (hz.post (axis_poly j))
  filter_upwards [he] with x hx
  have hu (i : Fin d) : P.roots (β (powers (common d) x)) (z x i) :=
    (P.family_root _ _).mp (hx.symm ▸ factors_root (z x) i)
  exact ⟨hu i,hu j⟩

end Probe

end
end SharpPeriods.Alteration
