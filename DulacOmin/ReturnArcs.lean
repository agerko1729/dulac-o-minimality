module

public import Dulac.Geometry.Jordan

@[expose] public section

/-!
# Simple connectors in open planar sets

For the return argument in §7 we only need a simple
connector avoiding two compact sets. Thus we can work in their open
complement. Erasing the overlap when concatenating two arcs proves
transitivity, and balls supply the local connection.
-/

noncomputable section
open Set Function Dulac
open scoped Topology

namespace DulacOmin.Returns

structure Arc (U : Set Plane) (x y : Plane) where
  len : ℝ
  nonneg : 0 ≤ len
  f : ℝ → Plane
  start : f 0 = x
  finish : f len = y
  cont : ContinuousOn f (Icc 0 len)
  inj : InjOn f (Icc 0 len)
  maps : MapsTo f (Icc 0 len) U

namespace Arc

variable {U V : Set Plane} {x y z : Plane} (A : Arc U x y)

def trace : Set Plane := A.f '' Icc 0 A.len
theorem compact : IsCompact A.trace := isCompact_Icc.image_of_continuousOn A.cont
theorem first : x ∈ A.trace := ⟨0,⟨le_rfl,A.nonneg⟩,A.start⟩
theorem last : y ∈ A.trace := ⟨A.len,⟨A.nonneg,le_rfl⟩,A.finish⟩
theorem within : A.trace ⊆ U := image_subset_iff.mpr A.maps

def reverse : Arc U y x := by
  have h : MapsTo (fun t => A.len-t) (Icc 0 A.len) (Icc 0 A.len) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ⟨A.len,A.nonneg,fun t => A.f (A.len-t),by simpa using A.finish,by simpa using A.start,
    A.cont.comp (continuous_const.sub continuous_id).continuousOn h,
    fun _ hs _ ht he => sub_right_injective (A.inj (h hs) (h ht) he), A.maps.comp h⟩

def ofInterval {f : ℝ → Plane} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hm : MapsTo f (Icc a b) U) (h0 : f a = x) (h1 : f b = y) : Arc U x y := by
  have h : MapsTo (fun t => a+t) (Icc 0 (b-a)) (Icc a b) :=
    fun _ ht => ⟨le_add_of_nonneg_right ht.1,by linarith [ht.2]⟩
  exact ⟨b-a,sub_nonneg.mpr hab,fun t => f (a+t),by simpa using h0,by simpa using h1,
    hc.comp (continuous_const.add continuous_id).continuousOn h,
    fun _ hs _ ht he => add_left_cancel (hi (h hs) (h ht) he), hm.comp h⟩

theorem between {u v : Plane} (hu : u ∈ A.trace) (hv : v ∈ A.trace) :
    Nonempty (Arc A.trace u v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  have H {a b : ℝ} (ha : a ∈ Icc 0 A.len) (hb : b ∈ Icc 0 A.len) (h : a ≤ b) :
      Arc A.trace (A.f a) (A.f b) :=
    ofInterval h (A.cont.mono (Icc_subset_Icc ha.1 hb.2))
      (A.inj.mono (Icc_subset_Icc ha.1 hb.2))
      (fun t ht => ⟨t,Icc_subset_Icc ha.1 hb.2 ht,rfl⟩) rfl rfl
  rcases le_total a b with h | h
  · exact ⟨H ha hb h⟩
  · exact ⟨(H hb ha h).reverse⟩

def paste (B : Arc V y z) (t : ℝ) : Plane :=
  if t < A.len then A.f t else B.f (t - A.len)

theorem paste_left (B : Arc V y z) {t : ℝ} (ht : t ≤ A.len) : A.paste B t = A.f t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [paste,A.finish,B.start]
  · simp [paste,ht]

theorem paste_right (B : Arc V y z) {t : ℝ} (ht : A.len ≤ t) : A.paste B t = B.f (t-A.len) :=
  ite_eq_right ht.not_gt

theorem paste_cont (B : Arc V y z) : ContinuousOn (A.paste B) (Icc 0 (A.len + B.len)) := by
  have h : ContinuousOn (A.paste B) (Icc 0 A.len) :=
    A.cont.congr fun _ ht => A.paste_left B ht.2
  have hr : MapsTo (fun t => t-A.len) (Icc A.len (A.len+B.len)) (Icc 0 B.len) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have k : ContinuousOn (A.paste B) (Icc A.len (A.len+B.len)) :=
    (B.cont.comp (continuous_id.sub continuous_const).continuousOn hr).congr
      fun _ ht => A.paste_right B ht.1
  refine (h.union_of_isClosed k isClosed_Icc isClosed_Icc).mono ?_
  intro t ht
  exact (le_total t A.len).imp (fun he => ⟨ht.1,he⟩) (fun he => ⟨he,ht.2⟩)

theorem paste_image (B : Arc V y z) :
    A.paste B '' Icc 0 (A.len+B.len) = A.trace ∪ B.trace := by
  ext v
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases le_total t A.len with he | he
    · exact Or.inl ⟨t,⟨ht.1,he⟩,(A.paste_left B he).symm⟩
    · exact Or.inr ⟨_,⟨sub_nonneg.mpr he,by linarith [ht.2]⟩,(A.paste_right B he).symm⟩
  · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact ⟨t,⟨ht.1,ht.2.trans (le_add_of_nonneg_right B.nonneg)⟩,A.paste_left B ht.2⟩
    · refine ⟨A.len+t,⟨add_nonneg A.nonneg ht.1,by linarith [ht.2]⟩,?_⟩
      rw [A.paste_right B (le_add_of_nonneg_right ht.1), add_sub_cancel_left]

theorem paste_inj (B : Arc V y z) {J : Set ℝ} (hJ : J ⊆ Icc 0 (A.len + B.len))
    (hd : ∀ u ∈ J, ∀ v ∈ J, u < A.len → A.len ≤ v → A.f u ≠ B.f (v - A.len)) :
    InjOn (A.paste B) J := by
  have hright {t} (ht : t ∈ J) (ht' : A.len ≤ t) : t-A.len ∈ Icc 0 B.len :=
    ⟨sub_nonneg.mpr ht',by linarith [(hJ ht).2]⟩
  intro u hu v hv he
  rcases lt_or_ge u A.len with hl | hr <;> rcases lt_or_ge v A.len with hl' | hr'
  · rw [A.paste_left B hl.le, A.paste_left B hl'.le] at he
    exact A.inj ⟨(hJ hu).1,hl.le⟩ ⟨(hJ hv).1,hl'.le⟩ he
  · rw [A.paste_left B hl.le,A.paste_right B hr'] at he
    exact (hd u hu v hv hl hr' he).elim
  · rw [A.paste_right B hr,A.paste_left B hl'.le] at he
    exact (hd v hv u hu hl' hr he.symm).elim
  · rw [A.paste_right B hr,A.paste_right B hr'] at he
    exact sub_left_injective (B.inj (hright hu hr) (hright hv hr') he)

include A in
theorem trans (B : Arc U y z) : Nonempty (Arc U x z) := by
  let M := Icc 0 A.len ∩ A.f ⁻¹' B.trace
  have hm : IsCompact M := isCompact_Icc.of_isClosed_subset
    (A.cont.preimage_isClosed_of_isClosed isClosed_Icc B.compact.isClosed) inter_subset_left
  obtain ⟨t,⟨ht,hbt⟩,hle⟩ := hm.exists_isLeast
    ⟨A.len,⟨A.nonneg,le_rfl⟩,show A.f A.len ∈ B.trace by rw [A.finish]; exact B.first⟩
  let C : Arc U x (A.f t) := ⟨t,ht.1,A.f,A.start,rfl,
    A.cont.mono (Icc_subset_Icc_right ht.2), A.inj.mono (Icc_subset_Icc_right ht.2),
    fun _ hu => A.maps (Icc_subset_Icc_right ht.2 hu)⟩
  obtain ⟨D⟩ := B.between hbt B.last
  refine ⟨⟨t+D.len,add_nonneg ht.1 D.nonneg,C.paste D,(C.paste_left D ht.1).trans C.start,
    ?_,C.paste_cont D,C.paste_inj D Subset.rfl ?_,?_⟩⟩
  · change C.paste D (C.len + D.len) = z
    rw [C.paste_right D (le_add_of_nonneg_right D.nonneg),add_sub_cancel_left,D.finish]
  · intro u hu v hv hu' hv' he
    have he' : A.f u ∈ B.trace := by
      change C.f u ∈ B.trace
      rw [he]
      exact D.maps ⟨sub_nonneg.mpr hv',by linarith [hv.2]⟩
    exact hu'.not_ge (hle ⟨⟨hu.1,hu'.le.trans ht.2⟩,he'⟩)
  · apply image_subset_iff.mp
    change C.paste D '' Icc 0 (C.len + D.len) ⊆ U
    rw [paste_image]
    exact union_subset C.within (D.within.trans B.within)

theorem line {U C : Set Plane} (hC : Convex ℝ C) (hU : C ⊆ U) {x y : Plane}
    (hx : x ∈ C) (hy : y ∈ C) : Nonempty (Arc U x y) := by
  by_cases he : x = y
  · exact ⟨⟨0,le_rfl,fun _ => x,rfl,he,continuousOn_const,
        fun _ hu _ hv _ => (le_antisymm hu.2 hu.1).trans (le_antisymm hv.1 hv.2),
        fun _ _ => hU hx⟩⟩
  refine ⟨⟨1,zero_le_one,AffineMap.lineMap x y,by simp,by simp,?_,?_,?_⟩⟩
  · fun_prop
  · exact (AffineMap.lineMap_injective ℝ he).injOn
  · exact fun _ ht => hU (hC.lineMap_mem hx hy ht)

end Arc

theorem simple_connector {U W : Set Plane} (ho : IsOpen U) (hW : IsPreconnected W)
    (hWU : W ⊆ U) {x y : Plane} (hx : x ∈ W) (hy : y ∈ W) : Nonempty (Arc U x y) := by
  let A := {z | Nonempty (Arc U x z)}
  have near (z : Plane) (hz : z ∈ U) :
      ∀ᶠ w in 𝓝 z, w ∈ U ∧ (z ∈ A ↔ w ∈ A) := by
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho z hz
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    obtain ⟨B⟩ := Arc.line (convex_ball z r) hb (Metric.mem_ball_self hr) hw
    exact ⟨hb hw, fun ⟨C⟩ => C.trans B, fun ⟨D⟩ => D.trans B.reverse⟩
  have ha : IsOpen (U ∩ A) := isOpen_iff_mem_nhds.mpr fun z hz =>
    (near z hz.1).mono fun _ h => ⟨h.1,h.2.mp hz.2⟩
  have hb : IsOpen (U ∩ Aᶜ) := isOpen_iff_mem_nhds.mpr fun z hz =>
    (near z hz.1).mono fun _ h => ⟨h.1,fun hh => hz.2 (h.2.mpr hh)⟩
  have hxA : x ∈ A := Arc.line (convex_singleton x) (singleton_subset_iff.mpr (hWU hx)) rfl rfl
  rcases hW.subset_or_subset ha hb (by exact disjoint_left.mpr fun _ a b => b.2 a.2)
    (by simpa only [← inter_union_distrib_left, union_compl_self,inter_univ] using hWU) with h | h
  · exact (h hy).2
  · exact ((h hx).2 hxA).elim

end DulacOmin.Returns
