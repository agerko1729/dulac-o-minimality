module

public import SharpLN.PresentationComponents
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Null compact limits (§7.2)

We use Fubini and induction in place of a mesh-volume estimate.
For almost every level, points of the limit slice are approximated
by points in that exact slice of the sets. Cut the remaining
coordinates by a countable basis of rational boxes. Each cut projects
onto a bounded number of compact intervals. Only limiting endpoints
may prevent a level from being attained. An ultrafilter makes all
choices of limits compatible without repeated subsequence extraction.
-/

namespace SharpLN.Presentation

open LN Set TopologicalSpace MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n M : ℕ}

/-- Uniform bound on the numbers of compact connected pieces required
to cover a set cut by a closed coordinate box. Empty pieces pad the tuple. -/
def BoxCover (K : Set (RealSpace n)) (M : ℕ) : Prop :=
  ∀ a b : RealSpace n, ∃ p : Fin M → Compacts (RealSpace n),
    (∀ i, IsPreconnected (p i : Set (RealSpace n))) ∧
    (∀ x, x ∈ K ∩ Icc a b ↔ ∃ i, x ∈ p i)

private theorem compact_components {T : Type*} [TopologicalSpace T]
    (K : Set T) (hc : IsCompact K) (h : ENat.card (ConnectedComponents K) ≤ M) :
    ∃ p : Fin M → Compacts T,
      (∀ i, IsPreconnected (p i : Set T)) ∧ (∀ x, x ∈ K ↔ ∃ i, x ∈ p i) := by
  classical
  let Q := ConnectedComponents K
  change ENat.card Q ≤ M at h
  have : Finite Q := by
    rcases finite_or_infinite Q with hf | hi
    · exact hf
    · rw [ENat.card_eq_top_of_infinite] at h
      simp at h
  let _ := Fintype.ofFinite Q
  have hsize : Fintype.card Q ≤ M := by
    simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_le] using h
  choose r hr using (ConnectedComponents.surjective_coe (α := K))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let c (i : Q) : Compacts T := ⟨Subtype.val '' connectedComponent (r i),
    isClosed_connectedComponent.isCompact.image continuous_subtype_val⟩
  let e := Fintype.equivFin Q
  let p (i : Fin M) := if hi : i.val < Fintype.card Q then c (e.symm ⟨i.val, hi⟩) else ⊥
  refine ⟨p, ?_, ?_⟩
  · intro i
    unfold p
    split_ifs
    · exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    · exact isPreconnected_empty
  · intro x
    constructor
    · intro hx
      let y : K := ⟨x, hx⟩
      let q := ConnectedComponents.mk y
      refine ⟨Fin.castLE hsize (e q), ?_⟩
      have he : p (Fin.castLE hsize (e q)) = c q := by simp [p]
      rw [he]
      exact ⟨y, ConnectedComponents.coe_eq_coe'.mp (hr q).symm, rfl⟩
    · rintro ⟨i, hi⟩
      unfold p at hi
      split_ifs at hi
      · obtain ⟨y, _, rfl⟩ := hi
        exact y.property
      · exact hi.elim

theorem boxCover_of_components {K : Set (RealSpace n)} (hc : IsCompact K)
    (h : ∀ a b, Filtration.b₀ (K ∩ Icc a b) ≤ M) : BoxCover K M :=
  fun a b => compact_components _ (hc.inter_right isClosed_Icc) (h a b)

private theorem cons_box (s t : ℝ) (a b : RealSpace n) (x : RealSpace (n+1)) :
    x ∈ Icc (Fin.cons s a) (Fin.cons t b) ↔ x 0 ∈ Icc s t ∧ Fin.tail x ∈ Icc a b := by
  constructor
  · intro h
    exact ⟨⟨h.1 0, h.2 0⟩, ⟨fun i => h.1 i.succ, fun i => h.2 i.succ⟩⟩
  · rintro ⟨⟨hs, ht⟩, ha, hb⟩
    exact ⟨fun i => Fin.cases hs (fun j => ha j) i, fun i => Fin.cases ht (fun j => hb j) i⟩

private def slice (K : Set (RealSpace (n+1))) (t : ℝ) : Set (RealSpace n) :=
  {x | Fin.cons t x ∈ K}

private theorem tail_continuous : Continuous (Fin.tail : RealSpace (n+1) → RealSpace n) :=
  continuous_pi fun i => continuous_apply i.succ

private theorem slice_compact {K : Set (RealSpace (n+1))} (hK : IsCompact K) (t : ℝ) :
    IsCompact (slice K t) := by
  have he : slice K t = Fin.tail '' (K ∩ {x | x 0 = t}) := by
    ext x
    constructor
    · intro hx
      exact ⟨Fin.cons t x, ⟨hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨hy, rfl⟩, rfl⟩
      simpa [slice] using hy
  rw [he]
  exact (hK.inter_right (isClosed_eq (continuous_apply 0) continuous_const)).image tail_continuous

private theorem BoxCover.slice {K : Set (RealSpace (n+1))} (h : BoxCover K M) (t : ℝ) :
    BoxCover (slice K t) M := by
  intro a b
  obtain ⟨p, hp, he⟩ := h (Fin.cons t a) (Fin.cons t b)
  refine ⟨fun i => ⟨Fin.tail '' (p i : Set (RealSpace (n+1))),
    (p i).isCompact.image tail_continuous⟩, ?_, ?_⟩
  · exact fun i => (hp i).image _ tail_continuous.continuousOn
  · intro x
    constructor
    · rintro ⟨hx, hab⟩
      have hl := (cons_box t t a b (Fin.cons t x)).mpr ⟨⟨le_rfl, le_rfl⟩, hab⟩
      obtain ⟨i, hi⟩ := (he _).mp ⟨hx, hl⟩
      exact ⟨i, Fin.cons t x, hi, rfl⟩
    · rintro ⟨i, y, hy, rfl⟩
      obtain ⟨hk, hb⟩ := (he y).mpr ⟨i, hy⟩
      obtain ⟨ht, hy⟩ := (cons_box t t a b y).mp hb
      refine ⟨?_, hy⟩
      change Fin.cons t (Fin.tail y) ∈ K
      rwa [le_antisymm ht.1 ht.2, Fin.cons_self_tail]

private theorem fubini_slice {K : Set (RealSpace (n+1))} (hK : MeasurableSet K) :
    volume K = 0 ↔ ∀ᵐ t : ℝ, volume (slice K t) = 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  rw [← he.measure_preimage hK.nullMeasurableSet]
  change (volume.prod volume) (e ⁻¹' K) = 0 ↔ _
  rw [Measure.measure_prod_null (e.measurable hK)]
  have eqn (t : ℝ) : Prod.mk t ⁻¹' (e ⁻¹' K) = slice K t := by
    ext x
    simp [slice, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  simp only [eqn, EventuallyEq, Pi.zero_apply]

variable {T : Type*} [TopologicalSpace T] {u : Ultrafilter ℕ}

private theorem limit_exists {B : Set T} (hB : IsCompact B) (p : ℕ → Compacts T)
    (h : ∀ i, (p i : Set T) ⊆ B) : ∃ L, Tendsto p (u : Filter ℕ) (𝓝 L) := by
  have hb := Compacts.isCompact_subsets_of_isCompact hB
  have hh : ∀ᶠ i in (u : Filter ℕ), (p i : Set T) ⊆ B := Eventually.of_forall h
  obtain ⟨L, _, hL⟩ := hb.ultrafilter_le_nhds' (u.map p) hh
  exact ⟨L, hL⟩

private theorem hit {p : ℕ → Compacts T} {L : Compacts T}
    (h : Tendsto p (u : Filter ℕ) (𝓝 L)) {B : Set T} (hB : IsOpen B)
    (hx : ((L : Set T) ∩ B).Nonempty) :
    ∀ᶠ i in (u : Filter ℕ), ((p i : Set T) ∩ B).Nonempty :=
  h.eventually ((Compacts.isOpen_inter_nonempty_of_isOpen hB).mem_nhds hx)

private theorem stay {p : ℕ → Compacts T} {L : Compacts T}
    (h : Tendsto p (u : Filter ℕ) (𝓝 L)) {B : Set T} (hB : IsOpen B)
    (hx : (L : Set T) ⊆ B) :
    ∀ᶠ i in (u : Filter ℕ), (p i : Set T) ⊆ B :=
  h.eventually ((Compacts.isOpen_subsets_of_isOpen hB).mem_nhds hx)

/-- If the compact projected pieces converge, only their finitely many
limiting endpoints can fail to be hit eventually. -/
private theorem level_eventually {p : ℕ → Compacts ℝ} {L : Compacts ℝ}
    (h : Tendsto p (u : Filter ℕ) (𝓝 L)) (hc : ∀ i, IsPreconnected (p i : Set ℝ)) :
    ∀ᵐ t : ℝ, t ∈ L → ∀ᶠ i in (u : Filter ℕ), t ∈ p i := by
  filter_upwards [volume.ae_ne (sInf (L : Set ℝ)), volume.ae_ne (sSup (L : Set ℝ))]
    with t hlo hhi ht
  have hn : (L : Set ℝ).Nonempty := ⟨t, ht⟩
  have ha := (csInf_le L.isCompact.bddBelow ht).lt_of_ne hlo.symm
  have hb := (le_csSup L.isCompact.bddAbove ht).lt_of_ne hhi
  obtain ⟨a, haL, hat⟩ := (isGLB_lt_iff (isGLB_csInf hn L.isCompact.bddBelow)).mp ha
  obtain ⟨b, hbL, htb⟩ := (lt_isLUB_iff (isLUB_csSup hn L.isCompact.bddAbove)).mp hb
  filter_upwards [hit h isOpen_Iio ⟨a, haL, hat⟩, hit h isOpen_Ioi ⟨b, hbL, htb⟩]
    with i hi hj
  obtain ⟨x, hx, hxt⟩ := hi
  obtain ⟨y, hy, hty⟩ := hj
  exact (hc i).Icc_subset hx hy ⟨hxt.le, hty.le⟩

/-- First cut in the remaining coordinates, then project each compact
piece to the first coordinate. -/
private theorem hit_slice {p : ℕ → Compacts (RealSpace (n+1))} {L : Compacts (RealSpace (n+1))}
    (h : Tendsto p (u : Filter ℕ) (𝓝 L))
    {v w : RealSpace (n+1)} (hb : ∀ i, (p i : Set (RealSpace (n+1))) ⊆ Icc v w)
    (hc : ∀ i, BoxCover (p i : Set (RealSpace (n+1))) M) (a b : RealSpace n) :
    ∀ᵐ t : ℝ, (slice (L : Set (RealSpace (n+1))) t ∩ interior (Icc a b)).Nonempty →
      ∀ᶠ i in (u : Filter ℕ), (slice (p i : Set (RealSpace (n+1))) t ∩ Icc a b).Nonempty := by
  choose c hconn hcov using fun i => hc i (Fin.cons (v 0) a) (Fin.cons (w 0) b)
  let f : RealSpace (n+1) → ℝ := fun x => x 0
  have hf : Continuous f := continuous_apply 0
  let q i j := Compacts.map f hf (c i j)
  have hq (j : Fin M) (i : ℕ) : (q i j : Set ℝ) ⊆ Icc (v 0) (w 0) := by
    rintro t ⟨x, hx, rfl⟩
    exact ((cons_box (v 0) (w 0) a b x).mp ((hcov i x).mpr ⟨j, hx⟩).2).1
  choose Q hQ using fun j => limit_exists (u := u) isCompact_Icc (fun i => q i j) (hq j)
  let A := Finset.univ.sup Q
  have hA : Tendsto (fun i => Finset.univ.sup (q i)) (u : Filter ℕ) (𝓝 A) :=
    ((continuous_parts Finset.univ).tendsto Q).comp (tendsto_pi_nhds.mpr hQ)
  have he : ∀ᵐ t : ℝ, ∀ j, t ∈ Q j → ∀ᶠ i in (u : Filter ℕ), t ∈ q i j :=
    ae_all_iff.mpr fun j => level_eventually (hQ j) (fun i => (hconn i j).image f hf.continuousOn)
  filter_upwards [he] with t ht hx
  obtain ⟨x, hx, hx'⟩ := hx
  have htA : t ∈ A := by
    by_contra hn
    have hd : Disjoint ({t} : Set ℝ) (A : Set ℝ) := disjoint_singleton_left.mpr hn
    obtain ⟨V, W, hv, hw, htv, haw, hvw⟩ :=
      SeparatedNhds.of_isCompact_isCompact isCompact_singleton A.isCompact hd
    have hh := hit h ((hv.preimage hf).inter
      ((isOpen_interior (s := Icc a b)).preimage tail_continuous))
      ⟨Fin.cons t x, hx, htv (mem_singleton t), hx'⟩
    obtain ⟨i, ⟨y, hy, hyV, hyt⟩, hiW⟩ := (hh.and (stay hA hw haw)).exists
    have hyb := hb i hy
    have hz := (cons_box (v 0) (w 0) a b y).mpr ⟨⟨hyb.1 0, hyb.2 0⟩, interior_subset hyt⟩
    obtain ⟨j, hj⟩ := (hcov i y).mp ⟨hy, hz⟩
    have hmem := (mem_parts (q i) Finset.univ (f y)).mpr
      ⟨j, Finset.mem_univ _, y, hj, rfl⟩
    exact Set.disjoint_left.mp hvw hyV (hiW hmem)
  obtain ⟨j, _, htj⟩ := (mem_parts Q Finset.univ t).mp htA
  filter_upwards [ht j htj] with i hi
  obtain ⟨y, hy, he⟩ := hi
  obtain ⟨hy, hz⟩ := (hcov i y).mpr ⟨j, hy⟩
  refine ⟨Fin.tail y, ?_, ((cons_box (v 0) (w 0) a b y).mp hz).2⟩
  change Fin.cons t (Fin.tail y) ∈ (p i : Set (RealSpace (n+1)))
  rwa [← he, show f y = y 0 from rfl, Fin.cons_self_tail]

private def realVec (q : Fin n → ℚ) : RealSpace n := fun i => q i

private theorem rational_box {U : Set (RealSpace n)} {x : RealSpace n} (hU : IsOpen U)
    (hx : x ∈ U) : ∃ a b : Fin n → ℚ,
      x ∈ interior (Icc (realVec a) (realVec b)) ∧ Icc (realVec a) (realVec b) ⊆ U := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  choose a ha ha' using fun i => exists_rat_btwn (sub_lt_self (x i) hr)
  choose b hb hb' using fun i => exists_rat_btwn (lt_add_of_pos_right (x i) hr)
  refine ⟨a, b, ?_, fun y hy => hsub ?_⟩
  · let V := univ.pi (fun i => Ioo (realVec a i) (realVec b i))
    have ho : IsOpen V := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    have hv : V ⊆ Icc (realVec a) (realVec b) :=
      fun y hy => ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩
    exact interior_maximal hv ho (fun i _ => ⟨ha' i, hb i⟩)
  · apply (dist_pi_lt_iff hr).mpr
    intro i
    rw [Real.dist_eq, abs_lt]
    have hl := (ha i).trans_le (hy.1 i)
    have hu := (hy.2 i).trans_lt (hb' i)
    constructor <;> linarith

/-- For almost every level the slice of the limit is contained
in any compact limit of the corresponding slices. -/
private theorem slice_subset {p : ℕ → Compacts (RealSpace (n+1))} {L : Compacts (RealSpace (n+1))}
    (h : Tendsto p (u : Filter ℕ) (𝓝 L))
    {v w : RealSpace (n+1)} (hb : ∀ i, (p i : Set (RealSpace (n+1))) ⊆ Icc v w)
    (hc : ∀ i, BoxCover (p i : Set (RealSpace (n+1))) M) :
    ∀ᵐ t : ℝ, ∀ (q : ℕ → Compacts (RealSpace n)) (S : Compacts (RealSpace n)),
      (∀ i, (q i : Set (RealSpace n)) = slice (p i : Set (RealSpace (n+1))) t) →
      Tendsto q (u : Filter ℕ) (𝓝 S) → slice (L : Set (RealSpace (n+1))) t ⊆ S := by
  have he : ∀ᵐ t : ℝ, ∀ a b : Fin n → ℚ,
      (slice (L : Set (RealSpace (n+1))) t ∩ interior (Icc (realVec a) (realVec b))).Nonempty →
      ∀ᶠ i in (u : Filter ℕ),
        (slice (p i : Set (RealSpace (n+1))) t ∩ Icc (realVec a) (realVec b)).Nonempty :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => hit_slice h hb hc (realVec a) (realVec b)
  filter_upwards [he] with t ht q S heq hq x hx
  by_contra hn
  obtain ⟨a, b, ha, hab⟩ := rational_box S.isCompact.isClosed.isOpen_compl hn
  have hs : (S : Set (RealSpace n)) ⊆ (Icc (realVec a) (realVec b))ᶜ :=
    fun _ hy hz => hab hz hy
  obtain ⟨i, ⟨y, hy, hz⟩, hi⟩ :=
    ((ht a b ⟨x, hx, ha⟩).and (stay hq isClosed_Icc.isOpen_compl hs)).exists
  rw [heq i] at hi
  exact hi hy hz

private theorem null_ultralimit {p : ℕ → Compacts (RealSpace n)} {L : Compacts (RealSpace n)}
    (h : Tendsto p (u : Filter ℕ) (𝓝 L))
    {v w : RealSpace n} (hb : ∀ i, (p i : Set (RealSpace n)) ⊆ Icc v w)
    (hc : ∀ i, BoxCover (p i : Set (RealSpace n)) M)
    (hz : ∀ i, volume (p i : Set (RealSpace n)) = 0) :
    volume (L : Set (RealSpace n)) = 0 := by
  induction n with
  | zero =>
    rcases (L : Set (RealSpace 0)).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he, measure_empty]
    · obtain ⟨i, y, hy, _⟩ := (hit h isOpen_univ ⟨x, hx, mem_univ _⟩).exists
      exact measure_mono_null (fun z _ => (Subsingleton.elim y z) ▸ hy) (hz i)
  | succ n ih =>
    apply (fubini_slice L.isCompact.isClosed.measurableSet).mpr
    have he : ∀ᵐ t : ℝ, ∀ i, volume (slice (p i : Set (RealSpace (n+1))) t) = 0 :=
      ae_all_iff.mpr fun i => (fubini_slice (p i).isCompact.isClosed.measurableSet).mp (hz i)
    filter_upwards [he, slice_subset h hb hc] with t ht hs
    let q (i : ℕ) : Compacts (RealSpace n) :=
      ⟨slice (p i : Set (RealSpace (n+1))) t, slice_compact (p i).isCompact t⟩
    have hq : ∀ i, (q i : Set (RealSpace n)) ⊆ Icc (Fin.tail v) (Fin.tail w) := by
      intro i x hx
      have hl := hb i hx
      exact ⟨fun j => hl.1 j.succ, fun j => hl.2 j.succ⟩
    obtain ⟨S, hS⟩ := limit_exists (u := u) isCompact_Icc q hq
    exact measure_mono_null (hs q S (fun _ => rfl) hS) (ih hS hq (fun i => (hc i).slice t) ht)

/-- Uniform bounds for connected components of every closed box cut
suffice to preserve Lebesgue nullity under convergence of compact sets
in a common box. This includes the empty set and dimension zero. -/
theorem null_limit {p : ℕ → Compacts (RealSpace n)} {L : Compacts (RealSpace n)}
    (h : Tendsto p atTop (𝓝 L))
    {v w : RealSpace n} (hb : ∀ i, (p i : Set (RealSpace n)) ⊆ Icc v w)
    (hc : ∀ i a b, Filtration.b₀ ((p i : Set (RealSpace n)) ∩ Icc a b) ≤ M)
    (hz : ∀ i, volume (p i : Set (RealSpace n)) = 0) :
    volume (L : Set (RealSpace n)) = 0 := by
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  exact null_ultralimit (h.mono_left hu) hb (fun i => boxCover_of_components (p i).isCompact (hc i)) hz

end

end SharpLN.Presentation
