module

public import PeriodStokes.Limit
public import PeriodCycles.Fiber

@[expose] public section

/-!
# Stokes on the Mathlib singular boundary
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains

variable {n m : ℕ}

def facet (i : Fin (n+2)) : RealSpace n → RealSpace (n+1) := Fin.cases (top 0) bottom i

theorem facet_mem (i : Fin (n+2)) : MapsTo (facet i) (simplex n) (simplex (n+1)) :=
  Fin.cases (top_mem 0) bottom_mem i

theorem facet_poly (i : Fin (n+2)) :
    PolyMap (fun z : RealSpace (n+m) => facet i (Boxes.initial z)) 1 :=
  Fin.cases (top_poly 0) bottom_poly i

theorem front_enter (i : Fin (n+2)) (x : simplex n) :
    front i (enter x) = asDelta (facet i x) := by
  rw [asDelta_mem (facet_mem i x.prop)]
  apply (chart (n+1)).symm.injective
  apply Subtype.ext
  funext j
  change (front i (enter x)).weights j.succ = (enter ⟨facet i x,facet_mem i x.prop⟩).weights j.succ
  simp only [enter_weights,bary,Fin.cons_succ]
  refine Fin.cases ?_ (fun i => ?_) i
  · have h := front_other 0 (enter x) j
    simpa [facet,top,ins,slack,enter_weights,bary] using h
  · refine i.succAboveCases ?_ (fun k => ?_) j
    · simp [facet,bottom,ins]
    · have h := front_other i.succ (enter x) k.succ
      simpa [facet,bottom,ins,Fin.succ_succAbove_succ,enter_weights,bary] using h

theorem face_sample {X : Type} [TopologicalSpace X] (σ : Simp X (n+1)) (i : Fin (n+2)) :
    EqOn (sample (face σ i)) (sample σ ∘ facet i) (simplex n) := by
  intro x hx
  change σ (front i (asDelta x)) = σ (asDelta (facet i x))
  rw [asDelta_mem hx,front_enter]

theorem graph_congr {f g : RealSpace n → RealSpace m} {S : Set (RealSpace n)}
    (h : EqOn f g S) : mapGraph S f = mapGraph S g := by
  ext z
  exact and_congr_right (fun hx => by rw [h hx])

theorem tame_face {X : Type} [TopologicalSpace X] {f : C(X,RealSpace m)}
    {σ : Simp X (n+1)} (h : σ ∈ tame f (n+1)) (i : Fin (n+2)) : face σ i ∈ tame f n := by
  obtain ⟨d,hd⟩ := h
  refine ⟨n+1+d,?_⟩
  change Signs (mapGraph (simplex n) (sample (face (f.comp σ) i))) _
  rw [graph_congr (face_sample _ i)]
  exact simplex_pre hd (facet_mem i) (facet_poly i)

theorem chain_sign {k : ℕ} (i : Fin k) (u : ℂ) : Chains.sign i • u = Stokes.sign i • u := by
  simp only [Chains.sign,Stokes.sign,smul_eq_mul,Complex.real_smul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one]

theorem face_stokes {σ : Simp (RealSpace m) (n+1)} {ω : RealSpace m → Form n m ℂ}
    (h : ∃ d, Signs (mapGraph (simplex (n+1)) (sample σ)) d)
    (hw : ∀ x, ContDiffAt ℝ 1 ω (σ x)) :
    integrate σ (extDeriv ω) = ∑ i, Chains.sign i • integrate (face σ i) ω := by
  obtain ⟨d,hd⟩ := h
  have he := simplex_stokes hd (sample_continuous σ) (fun x _ => hw (asDelta x))
  have hf (i : Fin (n+2)) : integrate (face σ i) ω = simplexIntegral (sample σ ∘ facet i) ω :=
    simplex_congr (face_sample σ i) (fun _ _ => rfl)
  simp only [hf,chain_sign]
  rw [Fin.sum_univ_succ]
  simpa [integrate,facet,Stokes.sign,pow_succ,Finset.sum_neg_distrib,sub_eq_add_neg] using he

end SharpPeriods.Stokes
