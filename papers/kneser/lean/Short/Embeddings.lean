import Short.Measure

noncomputable section
open MvPolynomial
namespace Short.Flat
variable {K R σ τ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [CommRing R] [IsNoetherianRing R] [Finite σ] [Finite τ]

theorem height_extend (x : K) (g : R →+* K) (z : σ → K) (v : τ → K) :
    height x g v ≤ height x g (Sum.elim z v) := by
  rw [height_sum]
  let I := hspan x (eval₂Hom g v)
  have hh : I.map (C (σ := σ)) ≤ hspan x (eval₂Hom (eval₂Hom g v) z) := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    intro a ha
    apply Ideal.subset_span
    simpa using ha
  exact (AbelFormalization.mvPolynomial_height_map_C I).symm.le.trans (Ideal.height_mono hh)

/-- A subtuple has at most the height of the complete tuple. -/
theorem height_embed (x : K) (g : R →+* K) (f : σ → τ) (hf : Function.Injective f)
    (z : σ → K) (v : τ → K) (he : ∀ i, z i = v (f i)) :
    height x g z ≤ height x g v := by
  classical
  let A := {j // j ∉ Set.range f}
  let h : A ⊕ σ → τ := Sum.elim Subtype.val f
  have hb : Function.Bijective h := by
    constructor
    · rintro (a | i) (b | j) hh
      · exact congrArg Sum.inl (Subtype.ext hh)
      · exact (a.property ⟨j, hh.symm⟩).elim
      · exact (b.property ⟨i, hh⟩).elim
      · exact congrArg Sum.inr (hf hh)
    · intro j
      by_cases hj : j ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hj
        exact ⟨.inr i, rfl⟩
      · exact ⟨.inl ⟨j,hj⟩, rfl⟩
  apply (height_extend x g (fun a : A => v a.val) z).trans_eq
  apply height_congr x g (Equiv.ofBijective h hb)
  rintro (a | i)
  · rfl
  · exact he i

end Short.Flat
