module

public import SharpLN.RayGeneric
public import SharpLN.RayBoundary
public import SharpLN.PhaseCounting
public import SharpLN.CurveReduction
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The two-cut count after lateral separation

The lateral part of the compact box boundary must stay off the
inverse real axis of the unperturbed test system. This persists
under small affine perturbations. Almost every such perturbation
gives regularity on the inverse axis and both fixed cuts. Compact
exit counting uses the phase estimate once on each of the cuts.
-/

namespace SharpLN.Annular

open AnnularRecursion Strips Set Function Filter MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  {F : Ray.V ι → Ray.V ι} {i : ι} {K L : Set (Ray.V ι)}

theorem Ray.avoids (hc : IsCompact L) (hf : ∀ y ∈ L, ContinuousAt F y)
    (ha : ∀ y ∈ L, F y ≠ line i (F y i).re) :
    ∀ᶠ p in 𝓝 (0 : Param ι), ∀ y ∈ L, shift F p y ≠ line i (shift F p y i).re := by
  apply hc.eventually_forall_of_forall_eventually
  intro y hy
  have h : ContinuousAt (fun a : Param ι × V ι => shift F a.1 a.2) (0, y) := by
    have := hf y hy
    simp only [shift, lin_apply]
    fun_prop
  have hr : ContinuousAt (fun a : Param ι × V ι => line i (shift F a.1 a.2 i).re) (0, y) :=
    (line_cont i).continuousAt.comp
      (Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp h))
  exact (h.ne_iff_eventually_ne hr).mp (by simpa using ha y hy)

open Ray

/-- A compact box and its closed lateral walls. The test tuple
need not be regular away from the finite sample. -/
theorem Chain.band_count (G : Chain A l m B) (T : Tests ι m d) (hi : i ∈ A.euler)
    {a b w : ℝ} (hw : 0 ≤ w)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w)
    (hK : IsCompact K) (hs : K ⊆ A.K (phaseRadius B)) (hL : IsCompact L) (hsub : L ⊆ K)
    (ha : ∀ y ∈ L, G.system T y ≠ line i (G.system T y i).re)
    (he : ∀ y ∈ K, y ∉ L → ‖y i‖ ≠ a → ‖y i‖ ≠ b → K ∈ 𝓝 y)
    {α : Type*} [Finite α] (z : α → V ι) (hinj : Injective z)
    (hm : ∀ j, K ∈ 𝓝 (z j)) (hz : ∀ j, G.system T (z j) = 0)
    (hj : ∀ j, Injective (fderiv ℂ (G.system T) (z j))) :
    (Nat.card α : ℝ) ≤ 2 * ((100 / Strip.β B) ^ (2 * Fintype.card ι) * w) := by
  rcases isEmpty_or_nonempty α with hem | hne
  · have := Strip.β_pos G.format_ge
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity
  have hd := degree_pos G T i (hj (Classical.choice hne))
  have hP : K ⊆ A.P l := hs.trans (A.K_subset_P (by
    unfold phaseRadius
    linarith [extension_room G.format_ge G.enlarged G.gap_le, margin_pos G.format_ge]))
  have hf (y : V ι) (hy : y ∈ K) := G.system_diff T (hP hy)
  have hg := (regular_axis i (fun y hy => G.system_contDiffAt T 2 (hP hy))).and
    ((regular_cut i a hf).and (regular_cut i b hf))
  have hl := avoids hL (fun y hy => (hf y (hsub hy)).continuousAt) ha
  have hr := persists z hinj hm
    (fun j => G.system_contDiffAt T 1 (hP (mem_of_mem_nhds (hm j)))) hz hj
  obtain ⟨p, ⟨hp, u, hu, hz'⟩, hi', ha', hb'⟩ :=
    mem_closure_iff_nhds.mp (Measure.dense_of_ae hg 0) _ (hl.and hr)
  let Q := perturb T hd p
  have hQ : G.system Q = shift (G.system T) p := system_perturb G T hd p
  rw [← hQ] at hp hz' hi' ha' hb'
  let D := G.crossings Q i 1 a ∪ G.crossings Q i 1 b
  have h₁ := G.phase_count Q hi 1 a hw hchild
  have h₂ := G.phase_count Q hi 1 b hw hchild
  have hD : D.Finite := h₁.1.union h₂.1
  have hc (x : V ι) (hx : x ∈ trace (G.system Q) i K) (hn : x ∉ D) : K ∈ 𝓝 x := by
    have hnz := ((hs hx.1).2 i hi).1
    have hrow := (rows_zero i _).mpr hx.2
    apply he x hx.1 (fun h => hp x h hx.2)
    · intro h
      exact hn (.inl ⟨⟨hs hx.1, h⟩, hrow, ha' x hx h hnz⟩)
    · intro h
      exact hn (.inr ⟨⟨hs hx.1, h⟩, hrow, hb' x hx h hnz⟩)
  obtain ⟨y, hy, hyv⟩ := Ray.exit hK (fun _ h => G.system_strict Q (hP h))
    hi' hD hc u hu hz'
  have ht := (ncard_le_ncard_of_injOn (s := univ) y (fun j _ => hyv j) hy.injOn hD).trans
    (ncard_union_le _ _)
  rw [ncard_univ] at ht
  calc
    (Nat.card α : ℝ) ≤ (G.crossings Q i 1 a).ncard + (G.crossings Q i 1 b).ncard := by
      exact_mod_cast ht
    _ ≤ _ := by rw [two_mul]; exact add_le_add h₁.2 h₂.2

end

end SharpLN.Annular
