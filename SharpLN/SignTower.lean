module

public import SharpLN.ProjectionTests
public import SharpLN.SmoothSemialgebraic
import Mathlib.Topology.Constructions

/-!
# A sign-invariant cylindrical step in real affine space

Over a preconnected base sign region, every nonempty lifted
profile is connected and projects onto the whole base region.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set SmoothSA MvPolynomial

noncomputable section

variable {n D F : ℕ}

def region (s : Finset (Pol n)) (x : Space n) := {y | SameSigns s x y}

theorem reg_refl (s : Finset (Pol n)) (x : Space n) : x ∈ region s x :=
  fun _ _ => SignsEq.refl _

theorem reg_symm {s : Finset (Pol n)} {x y : Space n} (h : y ∈ region s x) : x ∈ region s y :=
  fun q hq => SignsEq.symm (h q hq)

theorem reg_trans {s : Finset (Pol n)} {x y z : Space n}
    (h : y ∈ region s x) (g : z ∈ region s y) : z ∈ region s x :=
  fun q hq => SignsEq.trans (h q hq) (g q hq)

theorem reg_mono {s t : Finset (Pol n)} (h : s ⊆ t) (x : Space n) : region t x ⊆ region s x :=
  fun _ hy q hq => hy q (h hq)

structure ListBound (s : Finset (Pol n)) (D : ℕ) : Prop where
  card : s.card ≤ D
  degree : ∀ p ∈ s, p.totalDegree ≤ D

theorem ListBound.mono {s : Finset (Pol n)} (h : ListBound s D) (hf : D ≤ F) : ListBound s F :=
  ⟨h.card.trans hf, fun p hp => (h.degree p hp).trans hf⟩

def tower (s : Finset (Pol (n+1))) (D : ℕ) (t : Finset (Pol n)) :=
  s ∪ (lifting s D).image flatten ∪ t.image (rename Fin.castSucc)

theorem tower_subset (s : Finset (Pol (n+1))) (D : ℕ) (t : Finset (Pol n)) :
    s ⊆ tower s D t := (Finset.subset_union_left.trans Finset.subset_union_left)

theorem eval_up (x : Space n) (s : ℝ) (p : Pol n) :
    eval (Fin.snoc x s) (rename Fin.castSucc p) = eval x p := by
  rw [eval_rename, show Fin.snoc x s ∘ Fin.castSucc = x from funext (by simp)]

variable {s : Finset (Pol (n+1))} {t : Finset (Pol n)}

theorem tower_iff {x y : Space n} {u v : ℝ} :
    Fin.snoc y v ∈ region (tower s D t) (Fin.snoc x u) ↔
      y ∈ region t x ∧ profile (lifting s D) x u y v := by
  constructor
  · intro h
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have hh := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
      simpa only [eval_up] using hh
    · have hh := h _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)))
      simpa only [flatten_eval, SignsEq] using hh
  · rintro ⟨hb,hp⟩ p hmem
    simp only [tower, Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with (hm | ⟨q,hq,rfl⟩) | ⟨q,hq,rfl⟩
    · simpa only [separate_eval, SignsEq] using hp _ (lifting_base hm)
    · simpa only [flatten_eval, SignsEq] using hp _ hq
    · simpa only [eval_up] using hb _ hq

theorem tower_bound (hs : ListBound s D) (ht : ListBound t F) :
    ListBound (tower s D t) (D+(D+2)^2+F) := by
  have hm := lifting_card hs.card
  constructor
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans ht.card))
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs.card (Finset.card_image_le.trans hm))
  · intro p hp
    simp only [tower, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with (hp | ⟨q,hq,rfl⟩) | ⟨q,hq,rfl⟩
    · exact (hs.degree _ hp).trans (by omega)
    · exact (lifting_degree hs.degree hq).flatten.trans (by ring_nf; omega)
    · exact (totalDegree_rename_le _ _).trans ((ht.degree _ hq).trans (by omega))

theorem on_region (hs : ListBound s D) (ht : project (lifting s D) (D+1) ⊆ t)
    (x : Space n) : System (lifting s D) ((↑) : region t x → Space n) := by
  apply system continuous_subtype_val (lifting_full hs.degree)
  intro a b q hq
  exact (reg_trans (reg_symm a.prop) b.prop q (ht hq)).2

theorem tower_lift (hs : ListBound s D) (ht : project (lifting s D) (D+1) ⊆ t)
    {x y : Space n} (hc : IsPreconnected (region t x)) (hy : y ∈ region t x) (u : ℝ) :
    ∃ v, Fin.snoc y v ∈ region (tower s D t) (Fin.snoc x u) := by
  have : PreconnectedSpace (region t x) := isPreconnected_iff_preconnectedSpace.mp hc
  obtain ⟨v,hv⟩ := (on_region hs ht x).transport (lifting_full hs.degree)
    ⟨x,reg_refl t x⟩ ⟨y,hy⟩ u
  exact ⟨v,tower_iff.mpr ⟨hy,hv⟩⟩

theorem tower_preconnected (hs : ListBound s D) (ht : project (lifting s D) (D+1) ⊆ t)
    (hc : ∀ x, IsPreconnected (region t x)) (z : Space (n+1)) :
    IsPreconnected (region (tower s D t) z) := by
  let x := Fin.init z
  let v := z (Fin.last n)
  let B := region t x
  have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (hc x)
  let a : B := ⟨x,reg_refl t x⟩
  let f : B × ℝ → Space (n+1) := fun y => Fin.snoc y.1.val y.2
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [f] using (continuous_snd : Continuous (fun y : B × ℝ => y.2))
    · simp only [f, Fin.snoc_castSucc]
      exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
  have hz : Fin.snoc x v = z := Fin.snoc_init_self z
  let A := lift (lifting s D) ((↑) : B → Space n) a v
  have he : region (tower s D t) z = f '' A := by
    ext w
    rw [← hz]
    constructor
    · intro h
      rw [← Fin.snoc_init_self w, tower_iff] at h
      exact ⟨(⟨_,h.1⟩,_), h.2, Fin.snoc_init_self w⟩
    · rintro ⟨⟨b,r⟩, h, rfl⟩
      exact tower_iff.mpr ⟨b.prop,h⟩
  rw [he]
  exact ((on_region hs ht x).preconnected (lifting_full hs.degree) a v).image f hf.continuousOn

end
end SharpLN.Delineation
