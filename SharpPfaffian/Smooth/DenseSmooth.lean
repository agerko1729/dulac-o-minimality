module

public import SharpPfaffian.Smooth.PieceTest
public import SharpPfaffian.Geometry.Scalar

@[expose] public section

/-!
# A dense C¹ locus with an absolute cost bound

Project the intrinsic regular part of the graph. The large
decomposition used to prove density is absent from the formula
for this locus. This matters when iterating scalar extensions.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Filter

open scoped Topology

namespace Smooth

variable {m F D : ℕ} {L A : Assignment} {H : ℕ → ℕ}

private theorem graph_empty_interior (f : RealSpace m → ℝ) :
    interior (sectionGraph univ f) = ∅ := by
  by_contra hn
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hn
  let g (t : ℝ) : RealSpace (m+1) := Fin.snoc (Fin.init x) t
  have hg : Continuous g := by
    apply continuous_pi
    refine Fin.lastCases ?_ (fun j => ?_) <;> simp only [g, Fin.snoc_last, Fin.snoc_castSucc]
    · exact continuous_id
    · exact continuous_const
  have he : g (x (Fin.last m)) = x := Fin.snoc_init_self _
  have hh : ∀ᶠ y in 𝓝 (x (Fin.last m)), g y ∈ sectionGraph univ f := by
    apply (hg.tendsto _).eventually
    rw [he]
    exact mem_interior_iff_mem_nhds.mp hx
  have hz : ∀ᶠ y in 𝓝[≠] (x (Fin.last m)), False := by
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    have hye : y = f (Fin.init x) := by simpa [g] using hy.2
    exact hy' (hye.trans (interior_subset hx).2.symm)
  exact hz.exists.elim fun _ hy => hy

theorem small_full {S : Set (RealSpace m)} (h : interior S = ∅) : Small S m := by
  intro e
  have he : Function.Injective (project e) := by
    intro x y hh
    funext i
    obtain ⟨j, rfl⟩ := Finite.surjective_of_injective e.injective i
    exact congrFun hh j
  have hs : project e ⁻¹' interior (project e '' S) ⊆ S := by
    intro x hx
    obtain ⟨z, hz, heq⟩ := interior_subset hx
    exact he heq ▸ hz
  have hi := interior_maximal hs (isOpen_interior.preimage (continuous_project _))
  rw [h] at hi
  apply subset_empty_iff.mp
  intro y hy
  obtain ⟨x, _, rfl⟩ := interior_subset hy
  exact (hi hy).elim

def smoothRate (F : ℕ) := 2048*((F+1)*(F+1))

theorem smoothRate_mono : Monotone smoothRate := by
  intro a b h
  unfold smoothRate
  gcongr

theorem smoothRate_primrec : Primrec smoothRate :=
  Primrec.nat_mul.comp (.const _) (Primrec.nat_mul.comp .succ .succ)

theorem linear_power (D w : ℕ) : (D+1)*w+2 ≤ (D+2)^(w+2) := by
  have hh := Arity.index_le_power (show 2 ≤ D+2 by omega) (w+1)
  calc
    _ ≤ (w+1+1)*(D+2) := by nlinarith
    _ ≤ (D+2)^(w+1)*(D+2) := Nat.mul_le_mul_right _ hh
    _ = _ := (pow_succ _ _).symm

/-- A universal pair works in every sharp base, independently of
the format or the exponent of its decomposition theorem. -/
theorem denseSmooth (h : Sharp L A H) : Triangular.DenseSmooth A smoothRate smoothRate := by
  intro n F D f hn hf
  let S := sectionGraph univ f
  let e := left n 1
  let T := piece S e univ
  let W := project e '' T
  have hd : Dense W := by
    have ht : Expressible A (univ : Set (RealSpace (n+1))) := by
      exact ⟨_, _, (Test.const (σ := Fin (n+1)) (F := F) (D := D) True).cost⟩
    obtain ⟨V, _, hv, he⟩ := generic_pieces h ⟨_, _, hf⟩
      (small_full (graph_empty_interior f)) e (fun _ : Unit => univ) (fun _ => ht)
    apply hv.mono
    intro x hx
    let y : RealSpace (n+1) := Fin.snoc x (f x)
    have hy : y ∈ S := by simp [S, y, sectionGraph]
    have hp : project e y = x := by
      change Fin.init (Fin.snoc x (f x) : RealSpace (n+1)) = x
      rw [Fin.init_snoc]
    exact ⟨y, he y hy (hp.symm ▸ hx) () (mem_univ _), hp⟩
  refine ⟨W, piece_open_image e, hd, ?_, ?_⟩
  · let w := pieceWeight (n+1) 0
    have ht : Test A F D w (fun z => z ∈ T) :=
      piece_test e (Test.atom hf hn id) (Test.const True)
    have hp : F+(n+1)+w+n+2 ≤ smoothRate F := by
      unfold w pieceWeight Test.nearWeight sheetWeight smoothRate
      nlinarith [Nat.mul_self_le_mul_self hn]
    have hc := Formula.image_cost ht.cost (by omega) e
    exact hc.enlarge (by omega) ((linear_power D w).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨B, hb, hs, ⟨c⟩⟩ := sheet_piece hx
    have hd' := c.smooth (fun _ hy => (relative_mem (hs hy)).1) hb
    apply (contDiffAt_pi.mp hd' (Fin.last n)).congr_of_eventuallyEq
    filter_upwards [c.chart.open_image.mem_nhds (c.base hb)] with y hy
    obtain ⟨hz, he⟩ := c.back hy
    have hf' := (c.sub hz).2
    change c.chart.decode y (Fin.last n) = f (project e (c.chart.decode y)) at hf'
    rw [he] at hf'
    exact hf'.symm

end Smooth

end SharpLN.Extension
