module
public import StrataPartition

/-! # Planar decomposition with prescribed labels -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

variable {V : Plane → Plane} {S : Set (Set Plane)}
  {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]

theorem decompose (ht : Tame L) (hv : Orders.Map L V) (hs : S.Finite)
    (hn : ∀ H ∈ S, Defined L H) :
    ∃ K : Set (Set Plane), Partition K univ ∧ Incident K ∧
      (∀ H ∈ K, ∀ D ∈ K, ((Prod.fst '' H) ∩ (Prod.fst '' D)).Nonempty →
        Prod.fst '' H = Prod.fst '' D) ∧
      ∀ H ∈ K, Defined L H ∧ (∃ b, Shape V H b) ∧ ∀ D ∈ S, agreesOn H D := by
  obtain ⟨F,hf,hm,hcuts⟩ := cut_heights ht hs hn
  obtain ⟨E,he,k⟩ := select_cuts ht (tests_finite hf hs) (tests_named hv hm hn) hf hm
  have hr : ∀ I ∈ intervals E, Ready V S F I := k
  let J := layers E F
  have hj := layers_finite he hf hr
  have h₁ {H} (h : H ∈ J) : Defined L H ∧ (∃ b, Shape V H b) ∧ ∀ D ∈ S, agreesOn H D := by
    obtain ⟨I,hi,hH⟩ := mem_iUnion₂.mp h
    obtain ⟨hd,hh⟩ := (hr _ hi).shape (intervals_open he hi) hf hm (intervals_named he hi) hH
    exact ⟨hd,hh,fun _ hD => (hr _ hi).uniform hf hcuts hH hD⟩
  let U := S ∪ closure '' J
  have hU : ∀ H ∈ U, Defined L H := by
    rintro H (h | ⟨D,h,rfl⟩)
    · exact hn _ h
    exact (h₁ h).1.closure
  choose B hB using vertical_build ht hv (hs.union (hj.image closure)) hU
  have hb : ∀ x ∈ E, (B x).Finite := fun x _ => (hB x).1
  have h₂ : ∀ x ∈ E, ∀ D ∈ verticals x (B x), ∀ H ∈ J, agreesOn D (closure H) :=
    fun x _ D h H hH => ((hB x).2 D h).2.2 _ (.inr ⟨H,hH,rfl⟩)
  refine ⟨columns E F B,partition he hf hr hb,incident he hf hr hb h₂,
    fun _ h _ h' => same_projection hf hr h h',?_⟩
  rintro H (h | h)
  · exact h₁ h
  obtain ⟨x,_,hx⟩ := mem_iUnion₂.mp h
  obtain ⟨hd,hh,hg⟩ := (hB x).2 _ hx
  exact ⟨hd,hh,fun D hD => hg D (.inl hD)⟩

def colors (f : Plane → ℝ) : Set (Set Plane) := {{z | f z < 0},{z | 0 < f z}}

theorem colors_finite (f : Plane → ℝ) : (colors f).Finite := (finite_singleton _).insert _

theorem colors_named {f : Plane → ℝ} (h : Orders.Map L f) : ∀ H ∈ colors f, Defined L H := by
  rintro _ (rfl | rfl)
  · exact h.lt (.const 0)
  exact (Orders.Map.const 0).lt h

theorem color_sign {f : Plane → ℝ} {H : Set Plane} (h : ∀ D ∈ colors f, agreesOn H D) :
    sign H f := by
  by_cases hn : ∃ z ∈ H, f z < 0
  · obtain ⟨z,hz,hz'⟩ := hn
    exact .inl (fun w hw => h _ (.inl rfl) z hz w hw hz')
  by_cases hp : ∃ z ∈ H, 0 < f z
  · obtain ⟨z,hz,hz'⟩ := hp
    exact .inr (.inr (fun w hw => h _ (.inr rfl) z hz w hw hz'))
  exact .inr (.inl (fun w hw => le_antisymm (le_of_not_gt (fun k => hp ⟨w,hw,k⟩))
    (le_of_not_gt (fun k => hn ⟨w,hw,k⟩))))

theorem planar (ht : Tame (Strata.over V)) (hv : Orders.Map (Strata.over V) V) :
    ∃ K g, Planar V K g := by
  let P := fun z => (V z).1
  let Q := fun z => (V z).2
  have hs : ∀ H ∈ colors P ∪ colors Q, Defined (Strata.over V) H := by
    rintro H (h | h)
    · exact colors_named hv.fst _ h
    exact colors_named hv.snd _ h
  obtain ⟨K,hK,hi,hh,h⟩ := decompose ht hv ((colors_finite P).union (colors_finite Q)) hs
  have hg (H) : ∃ b, H ∈ K → Shape V H b := by
    by_cases hm : H ∈ K
    · obtain ⟨b,hb⟩ := (h H hm).2.1
      exact ⟨b,fun _ => hb⟩
    exact ⟨false,fun k => (hm k).elim⟩
  choose g k using hg
  exact ⟨K,g,hK,hi,hh,fun H hm => ⟨(h _ hm).1,k H hm,
    color_sign (fun _ hD => (h _ hm).2.2 _ (.inl hD)),
    color_sign (fun _ hD => (h _ hm).2.2 _ (.inr hD))⟩⟩

end Speissegger.Strata
