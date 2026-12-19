module

public import PeriodStokes.Budget
public import PeriodStokes.Slice

@[expose] public section

/-!
# Restriction of the regularized maps to simplex faces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Boxes

variable {k n m d : ℕ} {S : Set (RealSpace k)} {f : RealSpace k → RealSpace m}

theorem simplex_pre {u : RealSpace n → RealSpace k} (h : Signs (mapGraph S f) d)
    (hm : MapsTo u (simplex n) S)
    (hp : PolyMap (fun z : RealSpace (n+m) => u (initial z)) 1) :
    Signs (mapGraph (simplex n) (f ∘ u)) (n+1+d) := by
  let p (z : RealSpace (n+m)) := Fin.append (u (initial z)) (suffix z)
  have he : mapGraph (simplex n) (f ∘ u) = initial ⁻¹' simplex n ∩ p ⁻¹' mapGraph S f := by
    ext z
    simp only [mem_inter_iff,mem_preimage,p,mem_mapGraph]
    exact ⟨fun hz => ⟨hz.1,hm hz.1,hz.2⟩,fun hz => ⟨hz.1,hz.2.2⟩⟩
  rw [he]
  have hq : PolyMap p 1 := hp.append ((Copy.right n m).poly le_rfl)
  simpa only [mul_one] using (Tests.pull (Polynomial.simplex_signs n) (Copy.left n m)).inter (h.pull hq le_rfl)

theorem ins_poly (i : Fin (n+1)) {T : RealSpace (n+m) → ℝ} (hT : Rep T 1) :
    PolyMap (fun z => ins i (initial z) (T z)) 1 := by
  apply Tests.of_rep
  intro j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simpa [ins] using hT
  · simpa [ins] using Rep.coordinate (Copy.left n m) k

theorem top_poly (i : Fin (n+1)) : PolyMap (fun z : RealSpace (n+m) => top i (initial z)) 1 :=
  ins_poly i ((Rep.const 1 1).sub (Rep.sum (Rep.coordinate (Copy.left n m))))

theorem bottom_poly (i : Fin (n+1)) : PolyMap (fun z : RealSpace (n+m) => bottom i (initial z)) 1 :=
  ins_poly i (Rep.const 0 1)

theorem regular_map (h : ContinuousOn f (simplex k)) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (Regularize.map h t) ∧ ∃ K, LipschitzWith K (fderiv ℝ (Regularize.map h t)) := by
  obtain ⟨K,hK⟩ := Regularize.linear_lipschitz h t ht
  rw [← funext (fun x => (Regularize.derivative h t ht x).fderiv)] at hK
  exact ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (Regularize.derivative h t ht x).differentiableAt,
    hK.continuous⟩,K,hK⟩

end SharpPeriods.Stokes
