module

public import PeriodTriangulation.Syntax
public import PeriodCycles.Smooth
public import PeriodCycles.Simplex

@[expose] public section

/-!
# Two maps as projections of a bounded map

Divide the difference in the target by a scale.
Recover the old and new maps by linear projections.
This keeps the sign budget independent of the scale.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Boxes

variable {m n d e : ℕ} {S : Set (RealSpace n)} {g f : RealSpace n → RealSpace m} {t : ℝ}

def project (m : ℕ) (t : ℝ) : RealSpace (m+m) →L[ℝ] RealSpace m :=
  rows (Fin.castAdd m) + t • rows (Fin.natAdd m)

theorem project_eq (y : RealSpace (m+m)) (t : ℝ) : project m t y = initial y + t • suffix y := by
  ext i
  rw [Pi.add_apply,Pi.smul_apply,suffix_apply]
  rfl

theorem project_join (u v : RealSpace m) (t : ℝ) : project m t (Fin.append u v) = u + t • v := by
  rw [project_eq,initial_append,suffix_append]

theorem project_continuous (m : ℕ) : Continuous (project m) := continuous_const.add (continuous_id.smul continuous_const)

theorem project_linear {h : RealSpace n → RealSpace (m+m)} (hc : Copy h) (t : ℝ) :
    PolyMap (fun z => project m t (h z)) 1 := by
  apply Tests.of_rep
  intro i
  have hl := Rep.coordinate ((Copy.left m m).comp hc) i
  have hr := Rep.coordinate ((Copy.right m m).comp hc) i
  simp only [project_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact hl.add ((Rep.const t 0).mul hr)

def secant (g f : RealSpace n → RealSpace m) (t : ℝ) (x : RealSpace n) :=
  Fin.append (g x) (t⁻¹ • (f x - g x))

theorem secant_old (x : RealSpace n) : project m 0 (secant g f t x) = g x := by
  rw [secant,project_join,zero_smul,add_zero]

theorem secant_new (ht : t ≠ 0) (x : RealSpace n) : project m t (secant g f t x) = f x := by
  rw [secant,project_join,smul_inv_smul₀ ht,add_sub_cancel]

theorem secant_iff (ht : t ≠ 0) (x : RealSpace n) (y : RealSpace (m+m)) :
    y = secant g f t x ↔ project m 0 y = g x ∧ project m t y = f x := by
  refine ⟨by rintro rfl; exact ⟨secant_old x,secant_new ht x⟩,?_⟩
  rintro ⟨hl,hr⟩
  rw [project_eq,zero_smul,add_zero] at hl
  rw [project_eq,hl] at hr
  rw [secant,← hr,add_sub_cancel_left,inv_smul_smul₀ ht,← hl,append_split]

theorem secant_signs (ht : t ≠ 0) (hg : Signs (mapGraph S g) d) (hf : Signs (mapGraph S f) e) :
    Signs (mapGraph S (secant g f t)) (d+e) := by
  let p (s : ℝ) (z : RealSpace (n+(m+m))) := Fin.append (initial z) (project m s (suffix z))
  have hp (s : ℝ) : PolyMap (p s) 1 := ((Copy.left n (m+m)).poly le_rfl).append
    (project_linear (Copy.right n (m+m)) s)
  have he : mapGraph S (secant g f t) = p 0 ⁻¹' mapGraph S g ∩ p t ⁻¹' mapGraph S f := by
    ext z
    simp only [mem_inter_iff,mem_preimage,p,mem_mapGraph]
    change (initial z ∈ S ∧ suffix z = secant g f t (initial z)) ↔ _
    rw [secant_iff ht]
    tauto
  rw [he]
  simpa only [mul_one] using (hg.pull (hp 0) le_rfl).inter (hf.pull (hp t) le_rfl)

theorem secant_continuous (hg : ContinuousOn g S) (hf : ContinuousOn f S) :
    ContinuousOn (secant g f t) S :=
  SharpLN.Presentation.continuous_join.comp_continuousOn (hg.prodMk ((hf.sub hg).const_smul t⁻¹))

def target (K : Set (RealSpace m)) := SharpLN.Presentation.join '' (K ×ˢ Metric.closedBall (0 : RealSpace m) 1)

theorem target_compact {K : Set (RealSpace m)} (h : IsCompact K) : IsCompact (target K) :=
  (h.prod (isCompact_closedBall _ _)).image SharpLN.Presentation.continuous_join

theorem target_old {K : Set (RealSpace m)} {y : RealSpace (m+m)} (hy : y ∈ target K) : project m 0 y ∈ K := by
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := hy
  simpa only [SharpLN.Presentation.join,project_join,zero_smul,add_zero] using hu.1

theorem secant_target (ht : 0 < t) (hfg : ∀ x ∈ S, ‖f x - g x‖ ≤ t) :
    MapsTo (secant g f t) S (target (g '' S)) := by
  intro x hx
  refine ⟨(g x,t⁻¹ • (f x-g x)),⟨mem_image_of_mem _ hx,?_⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (mul_le_mul_of_nonneg_left (hfg x hx) (inv_nonneg.mpr ht.le)).trans_eq (inv_mul_cancel₀ ht.ne')


end SharpPeriods.Stokes
