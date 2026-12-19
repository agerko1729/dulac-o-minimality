module

public import SharpPfaffian.Geometry.SignCosts
public import SharpPfaffian.Geometry.Estimate
public import SharpLN.PatchSupports

@[expose] public section

/-!
# The triangular component bound over the semialgebraic base

The exponent is uniform in the regular solutions and in the
ambient domains. Only the compact test and the kernel tests
are charged. Open restrictions remain in force through all
the prefix steps.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration FiberDescent Set Filter

set_option autoImplicit false

noncomputable section

variable {m F D C M : ℕ} {W : Set (RealSpace m)}

private theorem capture (A : Set (RealSpace m)) (hk : IsCompact A) (hs : Signs A D)
    (T : SmoothSA.Patch m C) (hT : T.source ⊆ A) (h₁ : D+(m+C) ≤ M)
    (h₂ : distanceCost m (D+(m+C)+C) ≤ M)
    (B : Finset (RealSpace m)) (hB : (B : Set (RealSpace m)) ⊆ T.source) :
    ∃ U, Signs U (M+M) ∧ IsCompact U ∧ (B : Set (RealSpace m)) ⊆ U ∧ U ⊆ T.source := by
  rcases T.source.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · exact ⟨∅,SmoothSA.empty_budget,isCompact_empty,he ▸ hB,empty_subset _⟩
  have hr : T.r ≤ m := by have := T.dim hx; omega
  let Z := zeroLocus T
  let Y := A ∩ (Z \ T.source)
  have hc : IsCompact Y := hk.inter_right (offPatch_closed T)
  have hZ : Signs Z (m+C) := (zeroLocus_cost T).mono (by omega)
  have hY : Signs Y (D+(m+C)+C) := by
    have ht : Signs T.source C := T.cost
    exact (hs.inter (hZ.inter ht.compl)).mono (by omega)
  obtain ⟨f,hf,hf'⟩ := exclude_compact hc hY
  have hp : ∀ᶠ k : ℕ in atTop, ∀ x ∈ B, 1/(k+1 : ℝ) ≤ f x := by
    apply (eventually_all_finite B.finite_toSet).mpr
    intro x hx
    have hi : 0 < f x := (hf' x).mpr fun hy => hy.2.2 (hB hx)
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hi
    filter_upwards [eventually_ge_atTop k] with l hl
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hl 1)).trans hk.le
  obtain ⟨k,hp⟩ := hp.exists
  let r := 1/(k+1 : ℝ)
  let U := (A ∩ Z) ∩ {x | r ≤ f x}
  refine ⟨U,((hs.inter hZ).mono h₁).inter ((hf.upper _).mono h₂),
    (hk.inter_right (zeroLocus_closed T)).inter_right (isClosed_le continuous_const hf.continuous),
    fun x hx => ⟨⟨hT (hB hx),T.zero _ (hB hx)⟩,hp x hx⟩,?_⟩
  intro x hx
  by_contra hn
  exact (hf' x).mp ((show 0 < r by unfold r; positivity).trans_le hx.2) ⟨hx.1.1,hx.1.2,hn⟩

def signCost (P : Model W) (F D : ℕ) (A : Set (RealSpace m)) :=
  m ≤ F ∧ SignKernels P D ∧ Signs A D

def coverPower (F : ℕ) := stratumPower F+2

theorem signDescent (P : Model W) : Descent P (signCost P) id coverPower componentExponent := by
  classical
  constructor
  · rintro F D A ⟨hm,_,hs⟩ _ _
    have he : componentExponent m ≤ componentExponent F := by unfold componentExponent; omega
    exact (SignBudget.polynomial_bound (Homeomorph.refl _) hs).trans
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) he))
  · rintro F D A ⟨hm,hr,hs⟩ hk hW
    let C := (D+F+1+2)^patchPower m
    let M := (D+2)^stratumPower F
    obtain ⟨n,hn,T,hT,hc⟩ := colored P hr hW (hs.mono (show D ≤ D+F+1 by omega)) (by omega) (by omega)
    have hi (i : Fin n) : (T i).source ⊆ A := hT.symm ▸ subset_iUnion (fun i => (T i).source) i
    let Q (i) := signPatch P (T i) ((hi i).trans hW) (hc i)
    obtain ⟨h₁,h₂⟩ := stratum_cost hm D
    change D+(m+C) ≤ M at h₁
    have hp : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have hq : M+M+2 ≤ (D+2)^coverPower F := by
      unfold coverPower
      rw [pow_add]
      exact (show M+M+2 ≤ M*4 by omega).trans (Nat.mul_le_mul_left M (Nat.pow_le_pow_left (by omega : 2 ≤ D+2) 2))
    refine ⟨Finset.univ.image Q,Finset.card_image_le.trans ?_,?_,?_⟩
    · rw [Finset.card_univ,Fintype.card_fin]
      exact hn.trans ((show C ≤ M+M+2 by omega).trans hq)
    · rw [hT]
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hx⟩ := mem_iUnion.mp hx
        exact mem_iUnion₂_of_mem (Finset.mem_image_of_mem Q (Finset.mem_univ i)) hx
      · intro hx
        obtain ⟨T,hT,hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hT
        exact mem_iUnion_of_mem i hx
    · intro X hX B hB
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨U,hu,hc,hs,ht⟩ := capture A hk hs (T i) (hi i) h₁ h₂ B hB
      exact ⟨M+M,U,hq,⟨hm,hr.mono (by omega),hu⟩,hc,hs,ht⟩

def signPower (F : ℕ) := (2*(coverPower F+1))^F*(componentExponent F+1)

theorem signPower_primrec : Primrec signPower := by
  have h : Primrec coverPower := Primrec.nat_add.comp stratumPower_primrec (.const _)
  exact Primrec.nat_mul.comp ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
    (Primrec.nat_mul.comp (.const 2) (Primrec.succ.comp h)) .id)
    (Primrec.succ.comp componentExponent_primrec)

theorem signPower_mono : Monotone signPower := by
  intro x y h
  have hu := stratumPower_mono h
  unfold signPower coverPower componentExponent
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) h)) (by omega)

theorem sign_bound (P : Model W) {A : Set (RealSpace m)} {j : ℕ}
    (hm : m ≤ F) (hj : j ≤ m) (hr : SignKernels P D)
    (hs : Signs A D) (hk : IsCompact A) (hW : A ⊆ W) :
    b₀ (A ∩ P.locus j) ≤ (↑((D+2)^signPower F) : ℕ∞) := by
  have h := (signDescent P).bound (fun _ => le_rfl)
    (fun _ _ h => Nat.add_le_add_right (stratumPower_mono h) _)
    (fun _ _ h => by unfold componentExponent; omega) hj (hj.trans hm)
    ⟨hm,hr,hs⟩ hk hW
  simpa only [ExpCrossing.exponent,Function.iterate_id,id_eq,signPower] using h

theorem sign_sources : SourceEstimate SignBlocks signPower := by
  rintro m X F D ⟨hm,W,H,b,f,d,c,S,h,_,_,hd,_,hW,hc,rfl⟩
  obtain ⟨P,hp,rfl⟩ := product_model h
  exact sign_bound P hm le_rfl (hp.mono (by omega)) (hc.mono (by omega)) S.isCompact hW

end
end SharpLN.Triangular
