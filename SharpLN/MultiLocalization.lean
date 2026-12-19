module

public import SharpLN.MultiRegularCount
public import SharpLN.MultiConvex
public import SharpLN.MultiFix

@[expose] public section

/-!
# Stability near an isolated zero

For a compact localization the number of regular roots
of every sufficiently small regular affine perturbation
is a fixed positive integer.
-/

namespace SharpLN.Annular.Multiplicity

open Set Filter Function Ray
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {F : V ι → V ι} {K : Set (V ι)} {x : V ι}

def isolated (F : V ι → V ι) := {x | F x = 0 ∧ ∀ᶠ y in 𝓝 x, F y = 0 → y = x}

structure Localizes (F : V ι → V ι) (K : Set (V ι)) (x : V ι) : Prop where
  compact : IsCompact K
  center : x ∈ interior K
  zero : F x = 0
  only : ∀ y ∈ K, F y = 0 → y = x
  smooth : ∀ y ∈ K, ContDiffAt ℂ 2 F y

theorem localizes_exists (hx : x ∈ isolated F) (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℂ 2 F y)
    {U : Set (V ι)} (hU : U ∈ 𝓝 x) : ∃ K ⊆ U, Localizes F K x := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((hx.2.and h).and hU)
  exact ⟨Metric.closedBall x r,fun _ hy => (hs hy).2,isCompact_closedBall _ _,
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds x hr),hx.1,
    fun _ hy => (hs hy).1.1,fun _ hy => (hs hy).1.2⟩

variable (h : Localizes F K x)

namespace Localizes

include h

theorem one : ∀ y ∈ K, ContDiffAt ℂ 1 F y := fun y hy => (h.smooth y hy).of_le (by norm_num)

theorem diff : ∀ y ∈ K, DifferentiableAt ℂ F y := fun y hy => (h.one y hy).differentiableAt one_ne_zero

theorem single : roots F K 0 = {x} := by
  ext y
  simp only [roots,mem_ofPred_eq,shift_zero,mem_singleton_iff]
  exact ⟨fun hy => h.only y hy.1 hy.2,fun hy => hy ▸ ⟨interior_subset h.center,h.zero⟩⟩

theorem inside {U : Set (V ι)} (hx : x ∈ interior U) :
    ∀ᶠ p in 𝓝 0, roots F K p ⊆ interior U :=
  roots_inside h.compact h.one isOpen_interior (by rw [h.single]; exact singleton_subset_iff.mpr hx)

theorem occupied {U : Set (Param ι)} (ho : IsOpen U) (hm : 0 ∈ U) :
    ∃ p ∈ U, Regular F K p ∧ (roots F K p).Nonempty := by
  classical
  have hx := interior_subset h.center
  obtain ⟨p,hp,hz,hi⟩ := fix_regular (h.diff x hx) h.zero (ho.mem_nhds hm)
  let u : K × Mat ι := (⟨x,hx⟩,p.2)
  have he : compactMap F K u = p := (compact_iff u p).mpr ⟨⟨hx,hz⟩,rfl⟩
  obtain ⟨b,hb⟩ := interior_branch u h.center (h.one x hx) (by rw [he]; exact hi)
  have hn := b.right
  rw [hb,nhdsWithin_univ,he] at hn
  obtain ⟨q,⟨hq,he'⟩,hd⟩ := mem_closure_iff_nhds.mp (regular_lines h.smooth 0 p) _
    (Filter.Eventually.and (ho.mem_nhds hp) hn)
  exact ⟨q,hq,by simpa using hd 0,(b.inv q).1.val,((compact_iff _ _).mp he').1⟩

theorem count :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ p in 𝓝 0, Regular F K p → (roots F K p).Finite ∧ (roots F K p).ncard = n := by
  classical
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (h.inside h.center)
  let U := Metric.ball (0 : Param ι) r
  obtain ⟨p,hp,hp',hn⟩ := h.occupied (U := U) Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hc (q : Param ι) (hq : q ∈ U) (hq' : Regular F K q) :=
    regular_count h.compact h.one (hs hq) hq'
  refine ⟨(roots F K p).ncard,(ncard_pos (hc p hp hp').self_of_nhds.1).mpr hn,?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hr] with q hq hq'
  refine ⟨(hc q hq hq').self_of_nhds.1,?_⟩
  exact convex_counts (G := {t | Regular F K t}) (U := U) (f := fun t => (roots F K t).ncard)
    Metric.isOpen_ball (convex_ball _ _) (regular_lines h.smooth)
    (fun t ht ht' => (hc t ht ht').mono fun _ he => he.2) hq hp hq' hp'

end Localizes
end
end SharpLN.Annular.Multiplicity
