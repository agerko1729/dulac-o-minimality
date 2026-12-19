module

public import SharpLN.HeightPairs
public import SharpLN.AugmentedCoordinates
public import SharpLN.IsolatedLimits

@[expose] public section

/-!
# Collisions are null and have compact presentations (§8.1)

In a compact null relation, two different heights over
the same point of the base may converge to a single
height. The collision locus is covered by the projected
missing frontier of the strictly ordered pair relation.
Both augmented projections lie in the original null set.
-/

namespace SharpLN.Presentation

open LN Set Filter Metric MeasureTheory
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {R : Blocks} {E : ℕ → ℕ} {K : Compact (n+1)}

def collision (K : Compact (n+1)) : Compact n :=
  projectSet ((left n 1).trans (left (n+1) 1)) (patchGap (heightPair K) _ (heightGap_levels n).continuous)

def collisionFormat (F : ℕ) := (F+F)+(F+F)

def collisionDegree (E : ℕ → ℕ) (F D : ℕ) :=
  let a := interDegree E (F+F) (cylinderDegree D)
  let b := collisionFormat F
  levelDegree E b (levelDegree E b a 2) 2

theorem SourceEstimate.collision_cost (h : SourceEstimate R E) (hn : n+1+1 ≤ F)
    (hk : K ∈ family (sources R) (n+1) F D) :
    collision K ∈ family (sources R) n (collisionFormat F) (collisionDegree E F D) :=
  family_projection (h.family_gap (h.heightPair hn hk) (heightGap_levels n)) _

private theorem extra_pair (x : RealSpace n) (t u : ℝ) (j : Fin 2) (ha : n+1+1 = 2+n) :
    Fin.snoc (Fin.snoc x t) u ∘ (extra n j ha : Fin (n+1) → Fin (n+1+1)) =
      Fin.snoc x (if j = 0 then t else u) := by
  refine funext (Fin.lastCases ?_ (fun i => ?_))
  · by_cases h : j = 0
    · have he : extra n j ha (Fin.last n) = (Fin.last n).castSucc := by
        apply Fin.ext
        simp [extra,h]
      simp only [Function.comp_apply, he, ite_eq_left h, Fin.snoc_last, Fin.snoc_castSucc]
    · have he : extra n j ha (Fin.last n) = Fin.last (n+1) := by
        apply Fin.ext
        have hh : j.val = 1 := by omega
        simp [extra,hh]
      simp [he,h]
  · have he : extra n j ha i.castSucc = i.castSucc.castSucc := by
      apply Fin.ext
      simp [extra,i.isLt]
    simp [he]

theorem SourceEstimate.collision_null (h : SourceEstimate R E) (hn : n+1+1 ≤ F)
    (hk : K ∈ family (sources R) (n+1) F D) (hz : volume (K : Set (RealSpace (n+1))) = 0) :
    volume (collision K : Set (RealSpace n)) = 0 := by
  have ha : n+1+1 = 2+n := by omega
  refine h.gap_projections (h.heightPair hn hk) (heightGap_levels n) ha
    (show n+1 = 1+n by omega) (by omega) (fun j => ?_)
  refine measure_mono_null ?_ hz
  rintro _ ⟨z,⟨hm,_⟩,rfl⟩
  let x := Fin.init (Fin.init z)
  let t := Fin.init z (Fin.last n)
  let u := z (Fin.last (n+1))
  have he : Fin.snoc (Fin.snoc x t) u = z := by simp [x,t,u]
  have ht := (mem_heightPair x t u).mp (he.symm ▸ hm)
  change z ∘ extra n j ha ∈ K
  rw [← he,extra_pair]
  split
  · exact ht.1.1
  · exact ht.2.1

private theorem snoc_ball {x y : RealSpace n} {t u r : ℝ} (hr : 0 < r)
    (hy : y ∈ ball x r) (hu : u ∈ ball t r) :
    (Fin.snoc y u : RealSpace (n+1)) ∈ ball (Fin.snoc x t) r := by
  apply (dist_pi_lt_iff hr).mpr
  refine Fin.lastCases ?_ (fun i => ?_)
  · simpa only [Fin.snoc_last,mem_ball] using hu
  · simpa only [Fin.snoc_castSucc] using (dist_pi_lt_iff hr).mp hy i

/-- Over any base point outside this projected frontier,
each vertical point is isolated throughout a neighborhood. -/
theorem noCollision_of_avoid (hc : (K : Set (RealSpace (n+1))) ⊆ Icc 0 1)
    {x : RealSpace n} (hx : x ∉ collision K) : NoCollision K x := by
  intro t _
  let z : RealSpace (n+1+1) := Fin.snoc (Fin.snoc x t) t
  have hn : z ∉ closure (patch (heightPair K) heightGap) := by
    intro hh
    have hm : z ∈ patchGap (heightPair K) _ (heightGap_levels n).continuous :=
      ⟨hh,by simp [heightGap,z]⟩
    refine hx ⟨z,hm,?_⟩
    change Fin.init (Fin.init z) = x
    simp [z]
  obtain ⟨r,hr,hm⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hn
  refine ⟨ball t r,isOpen_ball,mem_ball_self hr,?_⟩
  filter_upwards [ball_mem_nhds _ hr] with y hy u hu v hv
  have hb (t' : ℝ) (ht : t' ∈ fiber (K : Set (RealSpace (n+1))) y) : t' ∈ Icc 0 1 := by
    have hh := hc ht
    simpa using And.intro (hh.1 (Fin.last n)) (hh.2 (Fin.last n))
  have hlt (p q : ℝ) (h₁ : p ∈ fiber (K : Set (RealSpace (n+1))) y ∩ ball t r)
      (h₂ : q ∈ fiber (K : Set (RealSpace (n+1))) y ∩ ball t r) : ¬ p < q := by
    intro hh
    have hp : Fin.snoc (Fin.snoc y p) q ∈ patch (heightPair K) heightGap :=
      ⟨(mem_heightPair y p q).mpr ⟨⟨h₁.1,hb _ h₂.1⟩,h₂.1,hb _ h₁.1⟩,by simp [heightGap,hh]⟩
    exact hm (snoc_ball hr (snoc_ball hr hy h₁.2) h₂.2) (subset_closure hp)
  exact le_antisymm (le_of_not_gt (hlt _ _ hv hu)) (le_of_not_gt (hlt _ _ hu hv))

end

end SharpLN.Presentation
