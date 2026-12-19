module

public import SharpLN.CompactExhaustion
public import SharpLN.FrontierDimension
public import SharpLN.CompactCosts

@[expose] public section

/-!
# Missing frontiers on open parts of compact graph sources (§7.3)

Use a continuous function positive on the chosen part, with
uniform polynomial sign costs for its closed upper and lower
levels. Polynomial tests and minima of finitely many polynomial
tests have this property. The block data and any geometric
hypotheses on the dimension of the part remain explicit.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n m k F D d : ℕ} {R : Blocks} {E : ℕ → ℕ}

/-- The strict locus of a function on a compact source. -/
def patch (K : Compact n) (f : RealSpace n → ℝ) : Set (RealSpace n) :=
  (K : Set (RealSpace n)) ∩ {x | 0 < f x}

def patchClosure (K : Compact n) (f : RealSpace n → ℝ) : Compact n :=
  ⟨closure (patch K f), K.isCompact.of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_left K.isCompact.isClosed)⟩

def patchGap (K : Compact n) (f : RealSpace n → ℝ) (hf : Continuous f) : Compact n :=
  cut f hf 0 (patchClosure K f)

theorem patchGap_eq (K : Compact n) (f : RealSpace n → ℝ) (hf : Continuous f) :
    (patchGap K f hf : Set (RealSpace n)) = closure (patch K f) \ patch K f := by
  have hs : closure (patch K f) ⊆ K := closure_minimal inter_subset_left K.isCompact.isClosed
  ext x
  change (x ∈ closure (patch K f) ∧ f x ≤ 0) ↔ x ∈ closure (patch K f) ∧ ¬ (x ∈ K ∧ 0 < f x)
  exact ⟨fun h => ⟨h.1, fun hx => not_lt.mpr h.2 hx.2⟩,
    fun h => ⟨h.1, not_lt.mp fun hx => h.2 ⟨hs h.1, hx⟩⟩⟩

private def approx (K : Compact n) (f : RealSpace n → ℝ) (hf : Continuous f) (i : ℕ) : Compact n :=
  ⟨(K : Set (RealSpace n)) ∩ {x | 1 / (i+1 : ℝ) ≤ f x},
    K.isCompact.inter_right (isClosed_le continuous_const hf)⟩

private theorem approx_mono {K : Compact n} {f : RealSpace n → ℝ} {hf : Continuous f} :
    Monotone (approx K f hf) := by
  intro i j hij x hx
  refine ⟨hx.1, ?_⟩
  have hh : (1 : ℝ)/(j+1) ≤ 1/(i+1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  exact hh.trans hx.2

private theorem approx_sub {K : Compact n} {f : RealSpace n → ℝ} {hf : Continuous f} (i : ℕ) :
    (approx K f hf i : Set (RealSpace n)) ⊆ patch K f :=
  fun _ hx => ⟨hx.1, (show 0 < (1 : ℝ)/(i+1) by positivity).trans_le hx.2⟩

private theorem approx_union {K : Compact n} {f : RealSpace n → ℝ} {hf : Continuous f} :
    (⋃ i, (approx K f hf i : Set (RealSpace n))) = patch K f := by
  refine Subset.antisymm (iUnion_subset approx_sub) ?_
  rintro x ⟨hx, ht⟩
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (show 0 < f x from ht)
  exact mem_iUnion.mpr ⟨i, hx, hi.le⟩

private theorem approx_limit {K : Compact n} {f : RealSpace n → ℝ} {hf : Continuous f} :
    Tendsto (approx K f hf) atTop (𝓝 (patchClosure K f)) :=
  increasing_limit approx_mono (congrArg closure approx_union)

theorem compact_box (K : Compact n) : ∃ v w, (K : Set (RealSpace n)) ⊆ Icc v w := by
  have he (i : Fin n) : IsCompact ((fun x : RealSpace n => x i) '' (K : Set (RealSpace n))) :=
    K.isCompact.image (continuous_apply i)
  choose v hv using fun i => (he i).bddBelow
  choose w hw using fun i => (he i).bddAbove
  exact ⟨v, w, fun x hx => ⟨fun i => hv i ⟨x, hx, rfl⟩, fun i => hw i ⟨x, hx, rfl⟩⟩⟩

/-- Closed levels in both directions have uniform support cost. -/
structure LevelCosts (f : RealSpace n → ℝ) (d : ℕ) : Prop where
  continuous : Continuous f
  lower : ∀ r, Signs {x | f x ≤ r} d
  upper : ∀ r, Signs {x | r ≤ f x} d

private theorem approx_family (h : SourceEstimate R E) {K : Compact n}
    (hs : sources R n (K : Set (RealSpace n)) F D)
    {f : RealSpace n → ℝ} (hf : LevelCosts f d) (i : ℕ) :
    approx K f hf.continuous i ∈ family (sources R) n F (fullDegree E F (D+d)) :=
  subset_closure (h.primitive (sources_cut hs (isClosed_le continuous_const hf.continuous) (hf.upper _)))

theorem SourceEstimate.patch_closure (h : SourceEstimate R E) {K : Compact n}
    (hs : sources R n (K : Set (RealSpace n)) F D)
    {f : RealSpace n → ℝ} (hf : LevelCosts f d) :
    patchClosure K f ∈ family (sources R) n F (fullDegree E F (D+d)) :=
  family_closed.mem_of_tendsto approx_limit (Eventually.of_forall (approx_family h hs hf))

theorem SourceEstimate.patch_frontier (h : SourceEstimate R E) {K : Compact n}
    (hs : sources R n (K : Set (RealSpace n)) F D)
    {f : RealSpace n → ℝ} (hf : LevelCosts f d) :
    patchGap K f hf.continuous ∈ family (sources R) n F
      ((fullDegree E F (D+d) + d + 2)^(E F + 2)) := by
  have hh := family_cut (h.patch_closure hs hf) le_rfl f hf.continuous
    (fun r _ => h.cutBounds (isClosed_le hf.continuous continuous_const) (hf.lower r))
  exact family_mono le_rfl (cut_degree _ _ _ (Nat.le_add_right _ _)) hh

theorem SourceEstimate.patch_thin (h : SourceEstimate R E) {K : Compact n}
    (hs : sources R n (K : Set (RealSpace n)) F D)
    {f : RealSpace n → ℝ} (hf : LevelCosts f d) (e : Fin m ↪ Fin n)
    (hd : dimH (project e '' patch K f) < m) :
    volume (project e '' closure (patch K f)) = 0 := by
  obtain ⟨v, w, hb⟩ := compact_box K
  exact h.thin_projection e approx_limit (fun i => (approx_sub i).trans (inter_subset_left.trans hb))
    (approx_family h hs hf) (fun i => (dimH_mono (image_mono (approx_sub i))).trans_lt hd)

theorem SourceEstimate.patch_missing (h : SourceEstimate R E) {K : Compact (k+m)}
    (hs : sources R (k+m) (K : Set (RealSpace (k+m))) F D)
    {f : RealSpace (k+m) → ℝ} (hf : LevelCosts f d) (hd : dimH (patch K f) ≤ m) :
    volume (project (firstIndex k m) '' (closure (patch K f) \ patch K f)) = 0 := by
  obtain ⟨v, w, hb⟩ := compact_box K
  rw [← patchGap_eq K f hf.continuous]
  refine h.missing_projection approx_limit approx_mono
    (fun i => (approx_sub i).trans (inter_subset_left.trans hb))
    (approx_family h hs hf) (fun i => (dimH_mono (approx_sub i)).trans hd)
    (patchGap K f hf.continuous).isCompact inter_subset_left ?_
  intro i
  rw [patchGap_eq]
  exact Set.disjoint_left.mpr fun _ hx hy => hx.2 (approx_sub i hy)

end

end SharpLN.Presentation
