module

public import SharpLN.SheetSelection
public import SharpLN.CompactExhaustion
public import SharpLN.HeightFamilies
public import SharpLN.VerticalLabels
import all SharpLN.CompressCylinders

@[expose] public section

/-!
# Presenting individual compact limit graphs (§8.1)

Restrict to each level of a compact exhaustion. Selecting
all components contained in a single ordered wall does
not increase the budget. Neither simple connectivity nor
connectedness of the compact levels is required.
-/

namespace SharpLN.Presentation

open LN Filtration Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n k F D : ℕ} {B : Set (RealSpace n)} {f : Fin k → RealSpace n → ℝ}
variable {R : Blocks} {E : ℕ → ℕ} {K : Compact (n+1)}

theorem section_closure {g : RealSpace n → ℝ} (hg : ContinuousOn g B) :
    closure (sectionGraph B g) ∩ Fin.init ⁻¹' B = sectionGraph B g := by
  refine Subset.antisymm ?_ (fun z hz => ⟨subset_closure hz,hz.1⟩)
  rintro z ⟨hz,hb⟩
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have hs : Tendsto (fun i => Fin.init (u i)) atTop (𝓝[B] (Fin.init z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(CellChart.init_cont.tendsto z).comp ht,
      Eventually.of_forall fun i => (hu i).1⟩
  have hh : Tendsto (fun i => (u i) (Fin.last n)) atTop (𝓝 (z (Fin.last n))) :=
    ((continuous_apply _).tendsto z).comp ht
  exact ⟨hb,tendsto_nhds_unique
    ((tendsto_congr' (Eventually.of_forall fun i => (hu i).2)).mp hh) ((hg _ hb).tendsto.comp hs)⟩

/-- Compact levels of the base, with no requirement that
these levels themselves be connected. -/
def Exhausted (R : Blocks) (B : Set (RealSpace n)) (F D : ℕ) :=
  ∃ p : ℕ → Compact n, Monotone p ∧ (∀ i, p i ∈ family (sources R) n F D) ∧
    (⋃ i, (p i : Set (RealSpace n))) = B

theorem Exhausted.closure (h : Exhausted R B F D) (hc : IsCompact (closure B)) :
    (⟨closure B,hc⟩ : Compact n) ∈ family (sources R) n F D := by
  obtain ⟨p,hm,hp,he⟩ := h
  exact family_closed.mem_of_tendsto (increasing_limit hm (congrArg _root_.closure he))
    (Eventually.of_forall hp)

def restrictCompact (K : Compact (n+1)) (L : Compact n) := K ⊓ product L (cube 1)

theorem mem_restrictCompact (hK : (K : Set (RealSpace (n+1))) ⊆ Icc 0 1) (L : Compact n)
    (z : RealSpace (n+1)) : z ∈ restrictCompact K L ↔ z ∈ K ∧ Fin.init z ∈ L := by
  change (z ∈ K ∧ z ∈ product L (cube 1)) ↔ _
  rw [mem_product]
  have he (hz : z ∈ K) : project (right n 1) z ∈ cube 1 :=
    ⟨fun i => (hK hz).1 _,fun i => (hK hz).2 _⟩
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,he h.1⟩⟩

def restrictFormat (F : ℕ) := (F+F)+(F+F)

def restrictDegree (E : ℕ → ℕ) (F D : ℕ) := interDegree E (F+F) (cylinderDegree D)

theorem SourceEstimate.restrictCompact (h : SourceEstimate R E) (hn : n+1 ≤ F)
    (hk : K ∈ family (sources R) (n+1) F D)
    {L : Compact n} (hl : L ∈ family (sources R) n F D) :
    restrictCompact K L ∈ family (sources R) (n+1) (restrictFormat F) (restrictDegree E F D) :=
  h.inter (by omega) (family_mono (by omega) (Nat.le_add_right _ _) hk) (product_interval hl hn).1

theorem SourceEstimate.exhausted_wall (h : SourceEstimate R E) (hn : n+1 ≤ F)
    (hk : K ∈ family (sources R) (n+1) F D) (hK : (K : Set (RealSpace (n+1))) ⊆ Icc 0 1)
    (hp : Exhausted R B F D)
    (hc : ∀ i, ContinuousOn (f i) B) (ho : ∀ x ∈ B, StrictMono (fun i => f i x))
    (hw : (K : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' B = walls B f) (i : Fin k) :
    Exhausted R (sectionGraph B (f i)) (restrictFormat F) (restrictDegree E F D) := by
  obtain ⟨p,hm,hp,he⟩ := hp
  have hsub (j) : (p j : Set (RealSpace n)) ⊆ B := fun _ hx => he ▸ mem_iUnion_of_mem j hx
  have hsat (j) : ComponentSelection (Presentation.restrictCompact K (p j) : Set (RealSpace (n+1)))
      (sectionGraph (p j : Set (RealSpace n)) (f i)) := by
    apply wall_selection (fun i => (hc i).mono (hsub j))
      (fun x hx => (ho x (hsub j hx)).injective) i
    · intro z hz
      have hz' : z ∈ walls B f := mem_iUnion_of_mem i ⟨hsub j hz.1,hz.2⟩
      rw [← hw] at hz'
      exact (mem_restrictCompact hK (p j) z).mpr ⟨hz'.1,hz.1⟩
    · intro z hz
      obtain ⟨hz,hz'⟩ := (mem_restrictCompact hK (p j) z).mp hz
      have hwall : z ∈ walls B f := by rw [← hw]; exact ⟨hz,hsub j hz'⟩
      obtain ⟨l,hl⟩ := mem_iUnion.mp hwall
      exact mem_iUnion_of_mem l ⟨hz',hl.2⟩
  choose q hq hq' using fun j => family_select (h.restrictCompact hn hk (hp j)) (hsat j).1 (hsat j).2
  refine ⟨q,?_,hq,?_⟩
  · intro r t hrt
    change (q r : Set (RealSpace (n+1))) ⊆ q t
    rw [hq',hq']
    exact fun _ hh => ⟨hm hrt hh.1,hh.2⟩
  · simp_rw [hq']
    ext z
    simp [sectionGraph,← he,exists_and_right]

end

end SharpLN.Presentation
