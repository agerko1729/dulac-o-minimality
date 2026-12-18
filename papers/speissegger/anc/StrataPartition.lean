module
public import StrataIncident
public import StrataVertical

/-! # Gluing the open and vertical columns -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

variable {F : Set Height} {E : Set ℝ} {B : ℝ → Set ℝ} {H D : Set Plane}
  {V : Plane → Plane} {S : Set (Set Plane)}
  {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]

def layers (E : Set ℝ) (F : Set Height) := ⋃ I ∈ intervals E, stack I F
def columns (E : Set ℝ) (F : Set Height) (B : ℝ → Set ℝ) :=
  layers E F ∪ ⋃ x ∈ E, verticals x (B x)

theorem layers_finite (he : E.Finite) (hf : F.Finite) (hr : ∀ I ∈ intervals E, Ready V S F I) :
    (layers E F).Finite := (intervals_finite he).biUnion fun _ h => stack_finite (hr _ h).ordered hf

theorem columns_mem (h : H ∈ columns E F B) :
    (∃ I ∈ intervals E, H ∈ stack I F) ∨ (∃ x ∈ E, H ∈ verticals x (B x)) := by
  simpa only [columns,layers,mem_union,mem_iUnion,exists_prop] using h

theorem columns_unique (h : H ∈ columns E F B) (k : D ∈ columns E F B)
    {z : Plane} (hp : z ∈ H) (hq : z ∈ D) : H = D := by
  rcases columns_mem h with ⟨I,hi,hH⟩ | ⟨x,hx,hH⟩ <;>
    rcases columns_mem k with ⟨J,hj,hD⟩ | ⟨y,hy,hD⟩
  · rw [intervals_unique hi hj (stack_fst hH hp) (stack_fst hD hq)] at hH
    exact stack_unique hH hD hp hq
  · exact (intervals_sub hi (stack_fst hH hp) ((vertical_fst hD hq).symm ▸ hy)).elim
  · exact (intervals_sub hj (stack_fst hD hq) ((vertical_fst hH hp).symm ▸ hx)).elim
  rw [(vertical_fst hH hp).symm.trans (vertical_fst hD hq)] at hH
  exact vertical_unique hH hD hp hq

theorem partition (he : E.Finite) (hf : F.Finite) (hr : ∀ I ∈ intervals E, Ready V S F I)
    (hb : ∀ x ∈ E, (B x).Finite) : Partition (columns E F B) univ := by
  refine ⟨(layers_finite he hf hr).union (he.biUnion fun x hx => vertical_finite (hb x hx)),
    eq_univ_iff_forall.mpr ?_,?_,?_⟩
  · rintro ⟨x,y⟩
    by_cases h : x ∈ E
    · obtain ⟨H,k,m⟩ := vertical_cover x y (B x)
      exact ⟨H,.inr (mem_iUnion₂_of_mem h k),m⟩
    obtain ⟨I,hi,hx⟩ := intervals_cover h
    exact ⟨tile I F (x,y),.inl (mem_iUnion₂_of_mem hi ⟨(x,y),hx,rfl⟩),tile_self hx⟩
  · intro H h
    rcases columns_mem h with ⟨_,_,hH⟩ | ⟨_,_,hH⟩
    · exact stack_nonempty hH
    exact vertical_nonempty hH
  intro H h D k hn
  exact disjoint_left.mpr fun _ hp hq => hn (columns_unique h k hp hq)

theorem same_projection (hf : F.Finite) (hr : ∀ I ∈ intervals E, Ready V S F I)
    (h : H ∈ columns E F B) (k : D ∈ columns E F B)
    (hp : ((Prod.fst '' H) ∩ (Prod.fst '' D)).Nonempty) : Prod.fst '' H = Prod.fst '' D := by
  have ha {D : Set Plane} (h : D ∈ columns E F B) :
      Prod.fst '' D ∈ intervals E ∨ ∃ x ∈ E, Prod.fst '' D = {x} := by
    rcases columns_mem h with ⟨I,hi,hD⟩ | ⟨x,hx,hD⟩
    · rw [stack_projection (hr _ hi).ordered hf hD]; exact .inl hi
    exact .inr ⟨x,hx,vertical_projection hD⟩
  obtain ⟨z,h₁,h₂⟩ := hp
  rcases ha h with hi | ⟨x,hx,he⟩ <;> rcases ha k with hj | ⟨y,hy,he'⟩
  · exact intervals_unique hi hj h₁ h₂
  · rw [he'] at h₂; subst z; exact (intervals_sub hi h₁ hy).elim
  · rw [he] at h₁; subst z; exact (intervals_sub hj h₂ hx).elim
  rw [he] at h₁
  rw [he'] at h₂
  rw [he,he',h₁.symm.trans h₂]

theorem incident (he : E.Finite) (hf : F.Finite) (hr : ∀ I ∈ intervals E, Ready V S F I)
    (hb : ∀ x ∈ E, (B x).Finite)
    (hv : ∀ x ∈ E, ∀ D ∈ verticals x (B x), ∀ H ∈ layers E F, agreesOn D (closure H)) :
    Incident (columns E F B) := by
  rintro H h D k ⟨p,hp,hp'⟩
  have hp'' : p.1 ∈ closure (Prod.fst '' H) := (mapsTo_image Prod.fst H).closure continuous_fst hp'
  rcases columns_mem h with ⟨I,hi,hH⟩ | ⟨x,hx,hH⟩ <;>
    rcases columns_mem k with ⟨J,hj,hD⟩ | ⟨y,hy,hD⟩
  · rw [stack_projection (hr _ hi).ordered hf hH] at hp''
    rw [intervals_touch he hj hi (stack_fst hD hp) hp''] at hD
    exact stack_incident (hr _ hi).ordered hf (hr _ hi).2 H hH D hD ⟨p,hp,hp'⟩
  · exact fun _ hq => hv y hy D hD H (mem_iUnion₂_of_mem hi hH) _ hp _ hq hp'
  · rw [vertical_projection hH,closure_singleton,mem_singleton_iff] at hp''
    exact (intervals_sub hj (stack_fst hD hp) (hp''.symm ▸ hx)).elim
  rw [vertical_projection hH,closure_singleton,mem_singleton_iff] at hp''
  rw [hp''.symm.trans (vertical_fst hD hp)] at hH
  exact vertical_incident (hb _ hy) H hH D hD ⟨p,hp,hp'⟩

end Speissegger.Strata
