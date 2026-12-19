module

public import SharpLN.NullLimits
import all SharpLN.NullLimits

@[expose] public section

/-!
# Projecting the missing frontier of an increasing exhaustion (§7.3)

Consider compact sets increasing to a dense subset of a compact
limit. Suppose their projections to the base with any one extra
coordinate are null, and that all closed box cuts have uniformly
bounded component counts. Then the projection of any compact part
of the limit missed by the exhaustion is null.

Slice in the base coordinates one at a time. Almost every level
has the exact approximation property of §7.2. With no base
coordinates left, each component of an approximant must be a
singleton. The increasing sequence of finite sets stabilizes.
This argument avoids taking levels of a distance function.
-/

namespace SharpLN.Presentation

open LN Set TopologicalSpace MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {k m n M : ℕ}

/-- Retain the first `m` coordinates. The order of addition in
the dimension index supports induction by removing coordinate zero. -/
def firstCoords (k : ℕ) : (m : ℕ) → RealSpace (k+m) → RealSpace m
  | 0, _ => 0
  | m+1, x => Fin.cons (x 0) (firstCoords k m (Fin.tail x))

/-- Keep the first `m` coordinates and the `j`-th of the remaining `k`. -/
def withCoord (j : Fin k) : (m : ℕ) → RealSpace (k+m) → RealSpace (1+m)
  | 0, x => fun _ => x j
  | m+1, x => Fin.cons (x 0) (withCoord j m (Fin.tail x))

private theorem continuous_lift {f : RealSpace k → RealSpace n} (hf : Continuous f) :
    Continuous (fun x : RealSpace (k+1) => Fin.cons (x 0) (f (Fin.tail x)) : _ → RealSpace (n+1)) := by
  apply continuous_pi
  refine Fin.cases ?_ (fun j => ?_)
  · exact continuous_apply 0
  · exact (continuous_apply j).comp (hf.comp tail_continuous)

theorem continuous_firstCoords (k m : ℕ) : Continuous (firstCoords k m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact continuous_lift ih

theorem continuous_withCoord (j : Fin k) (m : ℕ) : Continuous (withCoord j m) := by
  induction m with
  | zero => exact continuous_pi fun _ => continuous_apply j
  | succ m ih => exact continuous_lift ih

private theorem slice_lift (f : RealSpace k → RealSpace n)
    (S : Set (RealSpace (k+1))) (t : ℝ) :
    slice ((fun x : RealSpace (k+1) => Fin.cons (x 0) (f (Fin.tail x)) : _ → RealSpace (n+1)) '' S) t =
      f '' slice S t := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have h₁ : y 0 = t := congrFun he 0
    have h₂ : f (Fin.tail y) = x := congrArg Fin.tail he
    refine ⟨Fin.tail y, ?_, h₂⟩
    change Fin.cons t (Fin.tail y) ∈ S
    rwa [← h₁, Fin.cons_self_tail]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Fin.cons t y, hy, rfl⟩

private theorem one_null {S : Set (RealSpace 1)} (hc : IsPreconnected S) (hz : volume S = 0) :
    S.Subsingleton := by
  let f (x : RealSpace 1) := x 0
  have hf : Continuous f := continuous_apply 0
  have hi : Function.Injective f := by
    intro x y he
    funext j
    simpa only [Subsingleton.elim j 0] using he
  have hn {x y : RealSpace 1} (hx : x ∈ S) (hy : y ∈ S) : ¬ f x < f y := by
    intro h
    let U := f ⁻¹' Ioo (f x) (f y)
    have hU : IsOpen U := isOpen_Ioo.preimage hf
    obtain ⟨t, h₁, h₂⟩ := exists_between h
    have hu : U.Nonempty := ⟨fun _ => t, h₁, h₂⟩
    have hs : U ⊆ S := by
      intro z hz
      obtain ⟨w, hw, he⟩ := (hc.image f hf.continuousOn).Icc_subset (mem_image_of_mem f hx)
        (mem_image_of_mem f hy) (Ioo_subset_Icc_self hz)
      exact hi he ▸ hw
    exact hU.measure_ne_zero volume hu (measure_mono_null hs hz)
  exact fun x hx y hy => hi (le_antisymm (not_lt.mp (hn hy hx)) (not_lt.mp (hn hx hy)))

private theorem sparse_finite {S : Set (RealSpace k)} {v w : RealSpace k}
    (hb : S ⊆ Icc v w) (hc : BoxCover S M)
    (hz : ∀ j, volume (withCoord (k := k) j 0 '' S) = 0) : S.encard ≤ M := by
  obtain ⟨q, hp, hq⟩ := hc v w
  have hsub (i : Fin M) : (q i : Set (RealSpace k)) ⊆ S :=
    fun x hx => ((hq x).mpr ⟨i, hx⟩).1
  have hh (i : Fin M) : (q i : Set (RealSpace k)).Subsingleton := by
    intro x hx y hy
    funext j
    have ht := one_null ((hp i).image _ (continuous_withCoord j 0).continuousOn)
      (measure_mono_null (image_mono (hsub i)) (hz j))
    exact congrFun (ht (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)) 0
  choose ix hix using fun x : S => (hq x.val).mp ⟨x.property, hb x.property⟩
  have hi : Function.Injective ix := by
    intro x y he
    exact Subtype.ext (hh (ix y) (he ▸ hix x) (hix y))
  change ENat.card S ≤ M
  simpa using ENat.card_le_card_of_injective hi

private theorem increasing_stable {p : ℕ → Compacts (RealSpace k)}
    (hs : ∀ i, (p i : Set (RealSpace k)).encard ≤ M) (hm : Monotone p) :
    ∃ j, Tendsto p atTop (𝓝 (p j)) := by
  have hf (i : ℕ) : (p i : Set (RealSpace k)).Finite := finite_of_encard_le_coe (hs i)
  let c (i : ℕ) := (p i : Set (RealSpace k)).ncard
  have hb : BddAbove (range c) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact_mod_cast (hf i).cast_ncard_eq.le.trans (hs i)
  obtain ⟨j, hj⟩ := Nat.sSup_mem (range_nonempty c) hb
  have he : p =ᶠ[atTop] (fun _ => p j) := by
    filter_upwards [eventually_ge_atTop j] with i hi
    have ht : c i ≤ c j := by rw [hj]; exact le_csSup hb (mem_range_self i)
    exact SetLike.coe_injective (eq_of_subset_of_ncard_le (hm hi) ht (hf i)).symm
  exact ⟨j, (tendsto_congr' he).mpr tendsto_const_nhds⟩

private theorem missing_ultralimit {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {p : ℕ → Compacts (RealSpace (k+m))} {L : Compacts (RealSpace (k+m))}
    (h : Tendsto p (u : Filter ℕ) (𝓝 L)) (hm : Monotone p)
    {v w : RealSpace (k+m)} (hb : ∀ i, (p i : Set (RealSpace (k+m))) ⊆ Icc v w)
    (hc : ∀ i, BoxCover (p i : Set (RealSpace (k+m))) M)
    (hz : ∀ i j, volume (withCoord j m '' (p i : Set (RealSpace (k+m)))) = 0)
    {S : Set (RealSpace (k+m))} (hs : IsCompact S) (hs' : S ⊆ L)
    (hd : ∀ i, Disjoint S (p i : Set (RealSpace (k+m)))) :
    volume (firstCoords k m '' S) = 0 := by
  induction m with
  | zero =>
    obtain ⟨j, hj⟩ := increasing_stable (fun i => sparse_finite (hb i) (hc i) (hz i)) hm
    have he : L = p j := tendsto_nhds_unique h (hj.mono_left hu)
    rw [he] at hs'
    have hs'' : S = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hx => Set.disjoint_left.mp (hd j) hx (hs' hx))
    rw [hs'', image_empty, measure_empty]
  | succ m ih =>
    apply (fubini_slice (hs.image (continuous_firstCoords k (m+1))).isClosed.measurableSet).mpr
    have he : ∀ᵐ t : ℝ, ∀ i j, volume
        (withCoord j m '' slice (p i : Set (RealSpace (k+(m+1)))) t) = 0 := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      have hh := (fubini_slice ((p i).isCompact.image
        (continuous_withCoord j (m+1))).isClosed.measurableSet).mp (hz i j)
      filter_upwards [hh] with t ht
      rw [← slice_lift]
      exact ht
    filter_upwards [he, slice_subset h hb hc] with t ht hs''
    let q (i : ℕ) : Compacts (RealSpace (k+m)) :=
      ⟨slice (p i : Set (RealSpace (k+(m+1)))) t, slice_compact (p i).isCompact t⟩
    have hq : ∀ i, (q i : Set (RealSpace (k+m))) ⊆ Icc (Fin.tail v) (Fin.tail w) := by
      intro i x hx
      have hl := hb i hx
      exact ⟨fun j => hl.1 j.succ, fun j => hl.2 j.succ⟩
    obtain ⟨R, hR⟩ := limit_exists (u := u) isCompact_Icc q hq
    have hsub : slice S t ⊆ R := fun x hx => hs'' q R (fun _ => rfl) hR (hs' hx)
    have hmono : Monotone q := fun i j hij _ hx => hm hij hx
    have hdis : ∀ i, Disjoint (slice S t) (q i : Set (RealSpace (k+m))) :=
      fun i => Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp (hd i) hx hy)
    have heq : slice (firstCoords k (m+1) '' S) t = firstCoords k m '' slice S t :=
      slice_lift _ S t
    rw [heq]
    exact ih hR hmono hq (fun i => (hc i).slice t) ht (slice_compact hs t) hsub hdis

/-- A compact missing part of an increasing exhaustion has null
projection if each approximant has null projections to the base
augmented by any one coordinate. -/
theorem missing_projection {p : ℕ → Compacts (RealSpace (k+m))} {L : Compacts (RealSpace (k+m))}
    (h : Tendsto p atTop (𝓝 L)) (hm : Monotone p)
    {v w : RealSpace (k+m)} (hb : ∀ i, (p i : Set (RealSpace (k+m))) ⊆ Icc v w)
    (hc : ∀ i a b, Filtration.b₀ ((p i : Set (RealSpace (k+m))) ∩ Icc a b) ≤ M)
    (hz : ∀ i j, volume (withCoord j m '' (p i : Set (RealSpace (k+m)))) = 0)
    {S : Set (RealSpace (k+m))} (hs : IsCompact S) (hs' : S ⊆ L)
    (hd : ∀ i, Disjoint S (p i : Set (RealSpace (k+m)))) :
    volume (firstCoords k m '' S) = 0 := by
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  exact missing_ultralimit hu (h.mono_left hu) hm hb
    (fun i => boxCover_of_components (p i).isCompact (hc i)) hz hs hs' hd

end

end SharpLN.Presentation
