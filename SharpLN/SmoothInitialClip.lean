module

public import SharpLN.SmoothClipping
public import SharpLN.SmoothCrossing
public import SharpLN.SmoothRegularReduction
public import SharpLN.Elimination

@[expose] public section

/-!
# The first transverse clipping wall

The level is positive and lies below the barrier
value at each sample point. On the positive side
the barrier excludes all added frontier points.
-/

namespace SharpLN.SmoothSA

open Set Filter Function FiberDescent Degree Ordinary
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m q k d D : ℕ} {p : Piece m k} {b η : ℝ}

theorem Patch.barrier_level (P : Patch m d) (hB : Barrier D P.source)
    (hc : IsCompact (closure P.source)) (s : Finset (Space m)) (hs : ∀ x ∈ s, x ∈ P.source) :
    ∃ g : Pol m, g.totalDegree ≤ D ∧ P.Crossing (fun _ : Fin 1 => g) ∧
      IsCompact (P.source ∩ {x | 0 ≤ MvPolynomial.eval x g}) ∧ ∀ x ∈ s, 0 < MvPolynomial.eval x g := by
  classical
  obtain ⟨u,hd,hp,hq⟩ := hB
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ s, t < MvPolynomial.eval x u :=
    (eventually_all_finset s).mpr fun x hx => gt_mem_nhds (hp _ (hs x hx))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp h
  have ha := P.regular_cofinite u Delineation.smoothCover Delineation.eliminate.qe
  obtain ⟨t,ht,ht'⟩ := ((Ioo_infinite hr).frequently_cofinite.and_eventually ha).exists
  let g := offset u t
  refine ⟨g,(offset_degree u t).trans hd,?_,?_,?_⟩
  · intro x hx w
    by_cases he : MvPolynomial.eval x g = 0
    · have he' := sub_eq_zero.mp ((offset_eval u t x).symm.trans he)
      obtain ⟨v,hv,hv'⟩ := ht' x hx he'
      refine ⟨w 0 • v,(P.plane x).smul_mem _ hv,fun i _ => ?_⟩
      simp [g,offset_gradient,hv',Subsingleton.elim i 0]
    · exact ⟨0,(P.plane x).zero_mem,fun _ hz => (he hz).elim⟩
  · let T := {x | 0 ≤ MvPolynomial.eval x g}
    have he : P.source ∩ T = closure P.source ∩ T := by
      refine subset_antisymm (inter_subset_inter_left _ subset_closure) fun x hx => ?_
      have hh : t ≤ MvPolynomial.eval x u := sub_nonneg.mp (show 0 ≤ _ from offset_eval u t x ▸ hx.2)
      exact ⟨hq x hx.1 (ht.1.trans_le hh),hx.2⟩
    change IsCompact (P.source ∩ T)
    rw [he]
    exact hc.inter_right (isClosed_le continuous_const (smooth_polynomial _).continuous)
  · intro x hx
    rw [show g = offset u t from rfl,offset_eval,sub_pos]
    exact hr' (by simpa [Real.dist_eq,abs_of_pos ht.1] using ht.2) x hx

theorem Patch.compact_span (P : Patch m d) (c : Presentation q b η D p) (hs : P.sourceE ⊆ p.source) :
    IsCompact (closure P.source) := by
  let K := coords '' c.K
  have hc : IsCompact K := c.compact.image (EuclideanSpace.equiv (Fin m) ℝ).continuous
  have hi : P.source ⊆ K := fun x hx => ⟨point x,c.included (hs hx),rfl⟩
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal hi hc.isClosed)

end
end SharpLN.SmoothSA
