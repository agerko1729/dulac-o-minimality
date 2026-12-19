module

public import PeriodDomains.ZeroForms
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Initial zero-cycles and topological path lifting

It suffices to specify a class once on each path component and
require path independence of its scalar integral. For covering
families the point-lifting hypothesis follows from the covering
map theorem.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN.LN
open scoped unitInterval

namespace SharpPeriods.Boxes

variable {a b h q m : ℕ} {ι : Type*}
    {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
    {X : RealSpace a → Set (RealSpace h)} {ω : RealSpace a → RealSpace h → RealSpace q}
    {P : RealSpace (b+a) → RealSpace m}

/-- Lift a path of slots by a path of points of the moving fiber. -/
def Follows (X : RealSpace a → Set (RealSpace h)) {x y : RealSpace (b+a)}
    (γ : Path x y) {p r : RealSpace h} (g : Path p r) : Prop :=
  ∀ t, g t ∈ X (suffix (γ t))

theorem Follows.trans {x y z : RealSpace (b+a)} {γ : Path x y} {δ : Path y z}
    {p r t : RealSpace h} {g : Path p r} {u : Path r t} (hg : Follows X γ g) (hu : Follows X δ u) :
    Follows X (γ.trans δ) (g.trans u) := by
  intro s
  rw [Path.trans_apply, Path.trans_apply]
  split
  · exact hg _
  · exact hu _

def PointLifts (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (X : RealSpace a → Set (RealSpace h)) : Prop :=
  ∀ {x y : RealSpace (b+a)} (γ : Path x y), Admissible U l γ → ∀ p ∈ X (suffix x),
    ∃ r : RealSpace h, ∃ g : Path p r, Follows X γ g

/-- Scalar continuation may use an initial point far from y.
The scalar sum must be the same for every admissible continuation
from that initial cycle. -/
def InitialPoints (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (X : RealSpace a → Set (RealSpace h)) (ω : RealSpace a → RealSpace h → RealSpace q)
    (P : RealSpace (b+a) → RealSpace m) : Prop :=
  ∀ y ∈ U, ∃ x, ∃ γ : Path x y, Admissible U l γ ∧
    ∃ k : ℕ, ∃ M : Fin k → Fin m → Fin q → ℝ, ∃ p : Fin k → RealSpace h,
      (∀ i, p i ∈ X (suffix x)) ∧ ∀ z (δ : Path x z), Admissible U l δ →
        ∀ (r : Fin k → RealSpace h) (g : ∀ i, Path (p i) (r i)), (∀ i, Follows X δ (g i)) →
          P z = weighted M (fun i => ω (suffix z) (r i))

theorem InitialPoints.cycles (hP : InitialPoints U l X ω P) (hl : PointLifts U l X) :
    PointCycles U l X ω P := by
  intro y hy
  obtain ⟨x, γ, hγ, k, M, p, hp, hval⟩ := hP y hy
  choose r g hg using fun i => hl γ hγ (p i) (hp i)
  have hr (i) : r i ∈ X (suffix y) := by simpa using hg i 1
  refine ⟨k, M, r, hr, fun z δ hδ => ?_⟩
  choose t u hu using fun i => hl δ hδ (r i) (hr i)
  refine ⟨fun i s => u i s, fun i => ⟨(u i).continuous, (u i).source, hu i⟩, ?_⟩
  simpa only [Path.target] using hval z (γ.trans δ) (hγ.trans hδ) t
    (fun i => (g i).trans (u i)) (fun i => (hg i).trans (hu i))

def branchBase (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι) (i : ι) :=
  {z ∈ U | l z = i}

/-- Total space of a fiber family restricted to one branch. -/
def branchTotal (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (X : RealSpace a → Set (RealSpace h)) (i : ι) :=
  {z : branchBase U l i × RealSpace h | z.2 ∈ X (suffix z.1.val)}

def familyProjection (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)
    (X : RealSpace a → Set (RealSpace h)) (i : ι) : branchTotal U l X i → branchBase U l i :=
  fun z => z.val.1

theorem covering_pointLifts (hc : ∀ i, IsCoveringMap (familyProjection U l X i)) :
    PointLifts U l X := by
  intro x y γ hγ p hp
  let i := l x
  let B := branchBase U l i
  let Z := branchTotal U l X i
  let δ : C(I, B) := ⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩
  have hx : x ∈ B := by simpa using (show γ 0 ∈ B from hγ 0)
  let e : Z := ⟨(⟨x, hx⟩, p), hp⟩
  have h₀ : δ 0 = familyProjection U l X i e := Subtype.ext γ.source
  obtain ⟨Γ, hlift, hinit⟩ := (hc i).exists_path_lifts δ e h₀
  let f : C(I, RealSpace h) := ⟨fun t => (Γ t).val.2,
    continuous_snd.comp (continuous_subtype_val.comp Γ.continuous)⟩
  have hf : f 0 = p := congrArg (fun u : Z => u.val.2) hinit
  refine ⟨f 1, ⟨f, hf, rfl⟩, fun t => ?_⟩
  have ht : (Γ t).val.1.val = γ t := congrArg Subtype.val (congrFun hlift t)
  rw [← ht]
  exact (Γ t).prop

end SharpPeriods.Boxes
