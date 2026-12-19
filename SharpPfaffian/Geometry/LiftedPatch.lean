module

public import SharpPfaffian.Geometry.Alternatives
public import SharpPfaffian.Geometry.LiftedStrata
public import SharpPfaffian.Geometry.RelativeEstimate
public import SharpLN.CompactPatchSigns

@[expose] public section

/-!
# A graph of a distance as a projected wall

The lifted support is defined by a closed base predicate.
The additional coordinate has no differential equation.
The distance graph is Lipschitz, so Hausdorff dimension
does not increase.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {m n F D : ℕ} {A : Assignment} {W : Set (RealSpace m)}

theorem init_lift (f : RealSpace m → ℝ) (x : RealSpace m) : Fin.init (lift f x) = x := Fin.init_snoc _ _

theorem image_lift (f : RealSpace m → ℝ) (S : Set (RealSpace m)) : Fin.init '' lift f '' S = S := by
  rw [← image_comp]
  have h : Fin.init ∘ lift f = id := funext (init_lift f)
  rw [h,image_id]

theorem project_lift (e : Fin n ↪ Fin m) (f : RealSpace m → ℝ) (S : Set (RealSpace m)) :
    project (liftIndex e) '' lift f '' S = project e '' S := by
  change (project e ∘ Fin.init) '' lift f '' S = _
  rw [image_comp,image_lift]

theorem height_levels (m : ℕ) : LevelCosts (fun z : RealSpace (m+1) => z (Fin.last m)) 2 := by
  simpa using levels_polynomial (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m+1)) ℝ)

theorem free_last (P : Model W) :
    (P.product (Model.free 1)).locus (m+1) = Fin.init ⁻¹' P.locus m := by
  rw [P.product_locus,Model.locus_all (Model.free 1)]
  ext z
  change Fin.init z ∈ P.locus m ∧ 0 = (0 : RealSpace 1) ↔ _
  exact and_iff_left rfl

namespace Patch

variable {P : Model W} (T : Patch P)

theorem lifted_patch {K : Compact m} (hk : (K : Set (RealSpace m)) ⊆ W)
    (ht : T.source ⊆ K) {u q : ℕ → ℕ} (hm : m+m ≤ F) (hr : Kernels A P F D)
    (hc : Cost A m T.source (u F) ((D+2)^q F)) (hl : IsLocallyClosed T.source) :
    ∃ (f : RealSpace m → ℝ) (S : Compact (m+1)), LipschitzWith 1 f ∧
      sources (RelativeBlocks A) (m+1) (S : Set (RealSpace (m+1))) (padded u F) ((D+2)^padded q F) ∧
      patch S (fun z => z (Fin.last m)) = lift f '' T.carrier m := by
  obtain ⟨v⟩ := margin (by omega : m ≤ u F+F) (hc.enlarge (Nat.le_add_right _ _) le_rfl) hl
  let f := v.f
  let B := closure T.source
  have hB : B ⊆ K := closure_minimal ht K.isCompact.isClosed
  have hBk := K.isCompact.of_isClosed_subset isClosed_closure hB
  let Y := lift f '' B
  have hY : IsCompact Y := hBk.image (lifted_lipschitz v.lip).continuous
  have hW : Y ⊆ joinSet W univ := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,mem_univ _⟩
    change Fin.init (lift f x) ∈ W
    rw [init_lift]
    exact hk (hB hx)
  let Q := P.product (Model.free 1)
  let S : Compact (m+1) := ⟨Y ∩ Q.locus (m+1),Q.compact _ hY hW⟩
  let H := u F + F + 4*m + 4
  let c := D + 5*(D+2)^q F + 30*m + 34
  have hk' : Kernels A Q H c :=
    (((hr.copies hm).product Copies.free).kernels).mono (by unfold H; omega) (by unfold c; omega)
  have hY' : Cost A (m+1) Y H c := v.cost.enlarge le_rfl (by unfold c; omega)
  have hs := relative_source Q (by unfold H; omega) hY hW hY' hk'
  have hp := padding q F D
  refine ⟨f,S,v.lip,sources_mono hs (by unfold H padded; omega) (by unfold c; omega),?_⟩
  change (Y ∩ (P.product (Model.free 1)).locus (m+1)) ∩ _ = _
  rw [free_last]
  ext z
  constructor
  · rintro ⟨⟨⟨x,hx,rfl⟩,hx'⟩,hp⟩
    have hf : 0 < f x := by simpa [lift] using hp
    have ht : x ∈ T.source := (Set.ext_iff.mp v.pos _).mpr ⟨hx,hf⟩
    exact ⟨x,⟨ht,by simpa only [mem_preimage,init_lift] using hx'⟩,rfl⟩
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    have hf := (Set.ext_iff.mp v.pos _).mp hx
    exact ⟨⟨mem_image_of_mem _ hf.1,by simpa only [mem_preimage,init_lift] using hx'⟩,
      by simpa [lift] using hf.2⟩

theorem lifted_wall {R : Blocks} (e : Fin (n+1) ↪ Fin m) (hd : T.dimension m ≤ n)
    {f : RealSpace m → ℝ} (hf : LipschitzWith 1 f)
    (S : Compact (m+1)) (hc : sources R (m+1) (S : Set (RealSpace (m+1))) F D) (hD : 2 ≤ D)
    (hs : patch S (fun z => z (Fin.last m)) = lift f '' T.carrier m) :
    ∃ Q : WallStratum R (liftIndex e) F D, Fin.init '' Q.carrier = T.carrier m := by
  have hL := lifted_lipschitz hf
  let Q : WallStratum R (liftIndex e) F D := {
    K := S
    f := fun z => z (Fin.last m)
    source := hc
    levels := ⟨(height_levels m).continuous,fun r => ((height_levels m).lower r).mono hD,
      fun r => ((height_levels m).upper r).mono hD⟩
    dim := by
      rw [hs]
      exact ((hL.dimH_image_le _).trans (T.dimension_bound le_rfl)).trans (by exact_mod_cast hd)
    base := by
      rw [hs,show baseIndex (liftIndex e) = liftIndex (baseIndex e) from rfl]
      rcases T.base_alternative le_rfl e with h | h
      · left; rwa [project_lift]
      · right
        intro U hU
        rw [← image_inter_preimage,project_lift]
        exact h _ (hU.preimage hL.continuous) }
  exact ⟨Q,by change Fin.init '' patch S _ = _; rw [hs,image_lift]⟩

end Patch
end
end SharpLN.Triangular
