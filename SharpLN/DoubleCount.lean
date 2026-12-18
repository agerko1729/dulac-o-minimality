module

public import SharpLN.MultiDegree
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Algebra.Ring.Commute

@[expose] public section

/-!
# A singular zero of multiplicity two

For the centered complex square, the targets `a^2` with
arbitrarily small nonzero `a` have precisely the two
nonsingular preimages `1+a` and `1-a`.
-/

namespace SharpLN.Annular.Multiplicity.Double

open Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

abbrev Line := Fin 1 → ℂ

def point (a : ℂ) : Line := fun _ => a

def F (z : Line) (i : Fin 1) : ℂ := (z i-1)^2

private theorem eq_point {z : Line} {a : ℂ} (h : z 0 = a) : z = point a := by
  funext i
  rw [Fin.eq_zero i]
  exact h

theorem solutions (z : Line) (a : ℂ) :
    F z = point (a^2) ↔ z = point (1+a) ∨ z = point (1-a) := by
  constructor
  · intro h
    have he := congrFun h 0
    change (z 0-1)^2 = a^2 at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · left; apply eq_point; linear_combination he
    · right; apply eq_point; linear_combination he
  · rintro (rfl|rfl) <;> funext i <;> unfold F point <;> ring

theorem unique (x : Line) : F x = 0 ↔ x = 1 := by
  have h := solutions x 0
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero,or_self] at h
  exact h

theorem deriv (z v : Line) (i : Fin 1) : fderiv ℂ F z v i = 2*(z i-1)*v i := by
  have hf : DifferentiableAt ℂ F z := by unfold F; fun_prop
  have he := DFunLike.congr_fun (fderiv_apply hf i) v
  let p := (ContinuousLinearMap.proj i : Line →L[ℂ] ℂ)
  have hh := ((p.hasFDerivAt (x := z)).sub_const (1 : ℂ)).pow 2
  change fderiv ℂ (fun x => (p x - 1)^2) z v = fderiv ℂ F z v i at he
  rw [← he,hh.fderiv]
  simp [p]

theorem singular : ¬Injective (fderiv ℂ F 1) := by
  intro h
  have he : fderiv ℂ F 1 (0 : Line) = fderiv ℂ F 1 (1 : Line) := by ext; simp [deriv]
  exact zero_ne_one (congrFun (h he) 0)

theorem regular {K : Set Line} {a : ℂ} (ha : a ≠ 0) : RegularTarget F K (point (a^2)) := by
  intro z hz v w he
  funext i
  have h : z i - 1 ≠ 0 := by
    intro h
    have ht := congrFun hz.2 i
    change (z i-1)^2 = a^2 at ht
    rw [h,zero_pow (by decide : 2 ≠ 0)] at ht
    exact pow_ne_zero _ ha ht.symm
  have ht := congrFun he i
  rw [deriv,deriv] at ht
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero h) ht

theorem counted : mult F 1 = 2 := by
  have hs : (1 : Line) ∈ isolated F :=
    ⟨(unique _).mpr rfl,Eventually.of_forall fun z hz => (unique _).mp hz⟩
  have hf : ∀ x : Line, ContDiffAt ℂ 2 F x := by intro x; unfold F; fun_prop
  obtain ⟨K,_,h⟩ := localizes_exists hs (Eventually.of_forall hf) (U := univ) univ_mem
  have ht := (h.multiplicity.2.2 _ h)
  have hb := mem_interior_iff_mem_nhds.mp h.center
  have h₁ : Tendsto (fun a : ℂ => point (1+a)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℂ => point (1+a)) := by unfold point; fun_prop
    simpa only [add_zero,show point 1 = 1 from rfl] using hc.tendsto 0
  have h₂ : Tendsto (fun a : ℂ => point (1-a)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun a : ℂ => point (1-a)) := by unfold point; fun_prop
    simpa only [sub_zero,show point 1 = 1 from rfl] using hc.tendsto 0
  have h₃ : Tendsto (fun a : ℂ => point (a^2)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℂ => point (a^2)) := by unfold point; fun_prop
    simpa only [zero_pow (by decide : 2 ≠ 0),show point 0 = 0 from rfl] using hc.tendsto 0
  have hn := ((h₁.eventually hb).and (h₂.eventually hb)).and (h₃.eventually ht)
  obtain ⟨a,⟨⟨ha₁,ha₂⟩,ha₃⟩,ha⟩ := mem_closure_iff_nhds.mp (dense_compl_singleton (0 : ℂ) 0) _ hn
  have ha' : a ≠ 0 := ha
  have he : fiber F K (point (a^2)) = {point (1+a),point (1-a)} := by
    ext z
    simp only [fiber,mem_inter_iff,mem_preimage,mem_singleton_iff,solutions,mem_insert_iff]
    exact ⟨And.right,fun h => ⟨h.elim (fun h => h ▸ ha₁) (fun h => h ▸ ha₂),h⟩⟩
  have hne : point (1+a) ≠ point (1-a) := by
    intro h
    have hh := congrFun h 0
    change 1+a=1-a at hh
    apply ha'
    linear_combination hh/2
  rw [← (ha₃ (regular ha')).2,he,ncard_pair hne]

end
end SharpLN.Annular.Multiplicity.Double
