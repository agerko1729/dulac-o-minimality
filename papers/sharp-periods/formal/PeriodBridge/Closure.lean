module

public import PeriodBridge.Continuity
public import PeriodGeometry.Dense
public import PeriodVolumes.Region
public import PeriodVolumes.Universal
public import PeriodDomains.Signs

@[expose] public section

/-!
# The graph over the full admissible locus costs only a closure and a restriction
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Set Volumes

variable {m d l n F D : ℕ}

theorem graph_closure {S W : Set (RealSpace n)} {f : RealSpace n → ℝ}
    (hf : ContinuousOn f W) (hs : S ⊆ W) (hd : W ⊆ closure S) :
    Volumes.graph W f = closure (Volumes.graph S f) ∩ Fin.init ⁻¹' W := by
  have hi : Continuous (Fin.init : RealSpace (n+1) → RealSpace n) :=
    continuous_pi fun _ => continuous_apply _
  let g : RealSpace n → RealSpace (n+1) := fun x => Fin.snoc x (f x)
  have hg : ContinuousOn g W := by
    apply continuousOn_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [g] using hf
    · simpa [g] using (continuous_apply j).continuousOn (s := W)
  have hmap : MapsTo g S (Volumes.graph S f) := fun _ hx => mem_graph.mpr ⟨hx,rfl⟩
  ext z
  constructor
  · rintro ⟨h,he⟩
    refine ⟨?_,h⟩
    have hh := ((hg _ h).mono hs).mem_closure (hd h) hmap
    simpa only [g,← he,Fin.snoc_init_self] using hh
  · rintro ⟨hz,hw⟩
    have hc : ContinuousWithinAt (fun u => u (Fin.last n) - f (Fin.init u)) (Volumes.graph S f) z :=
      (continuous_apply _).continuousWithinAt.sub
        ((hf _ hw).comp hi.continuousWithinAt (fun _ hu => hs hu.1))
    have he : z (Fin.last n) - f (Fin.init z) = 0 :=
      hc.eq_const_of_mem_closure hz fun _ hu => sub_eq_zero.mpr hu.2
    exact ⟨hw,sub_eq_zero.mp he⟩

def admissibleSet (m d l : ℕ) := decode ⁻¹' admissible m d l

def admissibleDegree (m d l : ℕ) :=
  (SharpLN.Delineation.price (arity m d l+m) (regionDegree d l 0)+2)^cadExponent (arity m d l)

theorem admissible_cost (m d l : ℕ) : Psi _ (admissibleSet m d l)
    (arity m d l+1) (admissibleDegree m d l) := by
  have he : Volumes.region (1 : RPoly (arity m d l)) = admissibleSet m d l := by
    ext x
    simp [region,admissibleSet,genericSet]
  simpa only [he,admissibleDegree,MvPolynomial.totalDegree_one] using
    sign_cost (region_budget (1 : RPoly (arity m d l)))

theorem weighted_closure {G : Set (Arrangement m d l)} (h : Dense G) :
    weightedGraph (Set.univ : Set (Arrangement m d l)) =
      closure (weightedGraph G) ∩ Fin.init ⁻¹' admissibleSet m d l := by
  have hd : admissibleSet m d l ⊆ closure (decode ⁻¹' (G ∩ admissible m d l)) := by
    intro x hx
    have hh : decode x ∈ closure (G ∩ admissible m d l) := by
      rw [mem_closure_iff]
      intro U ho hu
      obtain ⟨y,hy,ha⟩ := h.exists_mem_open (ho.inter (admissible_open ..)) ⟨_,hu,hx⟩
      exact ⟨y,ha.1,hy,ha.2⟩
    rw [← encode_decode x]
    apply closure_mono _ (mem_closure_image (encode_continuous ..).continuousAt hh)
    rintro _ ⟨y,hy,rfl⟩
    simpa using hy
  unfold weightedGraph
  rw [Set.univ_inter]
  exact graph_closure ((approximation_continuous m d l).comp
    (decode_continuous m d l).continuousOn (fun _ hx => hx)) (fun _ hx => hx.2) hd

theorem full_cost (h : WeightedEstimate m d l F D) :
    Psi _ (weightedGraph (Set.univ : Set (Arrangement m d l)))
      (F + arity m d l+3) (D+7+admissibleDegree m d l) := by
  obtain ⟨G,hg,hc⟩ := h
  rw [weighted_closure hg]
  exact ((closure_cost hc).inter (last_block (admissible_cost m d l) 1)).enlarge (by omega) le_rfl

end SharpPeriods.Bridge
