module

public import SharpPfaffian.Geometry.SelectedValue
public import SharpPfaffian.Geometry.LocalRule

@[expose] public section

/-!
# Substituting the preceding states of a branch equation

Keep all state coordinates but overwrite the earlier ones
by their attained values. This preserves the arity of the
row. On a fixed fiber the substitution is affine, so the
full differential system need only have C¹ solutions.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {p n F D : ℕ} {A : Assignment}

def replaceBefore (i : Fin n) (x y : RealSpace n) : RealSpace n :=
  fun j => if j < i then x j else y j

def substitute (i : Fin n) (g : RealSpace p → RealSpace n) (z : RealSpace (p+n)) :=
  join (project (left p n) z,replaceBefore i (g (project (left p n) z)) (project (right p n) z))

theorem substitute_join (i : Fin n) (g : RealSpace p → RealSpace n) (x : RealSpace p) (y : RealSpace n) :
    substitute i g (join (x,y)) = join (x,replaceBefore i (g x) y) := by simp [substitute]

theorem substitute_self (i : Fin n) (g : RealSpace p → RealSpace n) (x : RealSpace p) :
    substitute i g (join (x,g x)) = join (x,g x) := by
  have he : replaceBefore i (g x) (g x) = g x := by ext; simp [replaceBefore]
  rw [substitute_join,he]

theorem substitute_prefix (i : Fin n) (g : RealSpace p → RealSpace n) (x : RealSpace p)
    {y z : RealSpace n} (he : y i = z i) :
    samePrefix i (substitute i g (join (x,y))) (substitute i g (join (x,z))) := by
  rw [substitute_join,substitute_join]
  refine ⟨by simp,fun j hj => ?_⟩
  change project (right p n) (join (x,_)) j = project (right p n) (join (x,_)) j
  rw [right_join,right_join]
  rcases hj.lt_or_eq with hj | rfl
  · simp [replaceBefore,hj]
  · simp [replaceBefore,he]

theorem substitute_continuous (i : Fin n) {g : RealSpace p → RealSpace n} {G : Set (RealSpace p)}
    (hg : ContinuousOn g G) : ContinuousOn (substitute i g) (project (left p n) ⁻¹' G) := by
  let a := project (left p n)
  let b := project (right p n)
  have h₁ : ContinuousOn (g ∘ a) (a ⁻¹' G) := hg.comp (continuous_project _).continuousOn (fun _ hx => hx)
  have h₂ : ContinuousOn (fun z => replaceBefore i (g (a z)) (b z)) (a ⁻¹' G) := by
    apply continuousOn_pi.mpr
    intro j
    by_cases h : j < i
    · simp only [replaceBefore,ite_eq_left h]
      exact (continuous_apply j).comp_continuousOn h₁
    · simp only [replaceBefore,ite_eq_right h]
      exact continuous_apply _ |>.continuousOn
  exact continuous_join.comp_continuousOn ((continuous_project _).continuousOn.prodMk h₂)

theorem substitute_analytic (i : Fin n) (g : RealSpace p → RealSpace n) (x : RealSpace p) (y : RealSpace n) :
    AnalyticAt ℝ (fun w => substitute i g (join (x,w))) y := by
  simp only [substitute_join]
  apply analyticAt_pi_iff.mpr
  intro k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Presentation.join,Fin.append_left]; exact analyticAt_const
  · simp only [Presentation.join,Fin.append_right,replaceBefore]
    by_cases h : j < i
    · simp only [ite_eq_left h]; exact analyticAt_const
    · simp only [ite_eq_right h]
      exact analyticAt_pi_iff.mp (analyticAt_id : AnalyticAt ℝ id y) j

variable {G : Set (RealSpace p)} {g : RealSpace p → RealSpace n} {i : Fin n}
  {W : Set (RealSpace (p+n))} {q : RealSpace (p+n) → RealSpace p}

def actualDomain (G : Set (RealSpace p)) (g : RealSpace p → RealSpace n)
    (i : Fin n) (W : Set (RealSpace (p+n))) (q : RealSpace (p+n) → RealSpace p) :=
  project (left p n) ⁻¹' G ∩ substitute i g ⁻¹' ruleDomain i W q

theorem AnalyticRow.actual_open (h : AnalyticRow A G g i W q F D)
    (ho : IsOpen G) (hg : ContinuousOn g G) : IsOpen (actualDomain G g i W q) :=
  (substitute_continuous i hg).isOpen_inter_preimage
    (ho.preimage (continuous_project _)) (ruleDomain_open i q h.open_set)

theorem AnalyticRow.actual_graph (h : AnalyticRow A G g i W q F D)
    {x : RealSpace p} (hx : x ∈ G) :
    join (x,g x) ∈ vertical (baseProjection p n) (actualDomain G g i W q) x := by
  refine ⟨⟨by simpa using hx,?_⟩,left_join _ _⟩
  change substitute i g (join (x,g x)) ∈ ruleDomain i W q
  rw [substitute_self]; exact h.attained _ hx

theorem AnalyticRow.actual_fiber (h : AnalyticRow A G g i W q F D) :
    FiberAnalytic i (actualDomain G g i W q) (q ∘ substitute i g) := by
  intro x y hxy
  let t := fun w => substitute i g (join (x,w))
  have ht : AnalyticAt ℝ t y := substitute_analytic i g x y
  have hr : t y ∈ ruleDomain i W q := hxy.2
  obtain ⟨V,hv,hmatch⟩ := hr.2
  exact ⟨analytic_restrict i ((h.analytic _ hr.1).comp ht),t ⁻¹' V,ht.continuousAt hv,
    fun _ ha _ hb he => hmatch _ ha _ hb (substitute_prefix i g x he)⟩

end
end SharpLN.Triangular
