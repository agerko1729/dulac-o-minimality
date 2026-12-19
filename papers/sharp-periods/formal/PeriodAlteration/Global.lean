module

public import PeriodAlteration.Reciprocal

@[expose] public section

/-!
# A single finite list with compact lifting everywhere
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Returning to the original affine target
-/

section Rechart

open AlgebraicChart Projective

variable {n : ℕ} {P : Boxes.CPoly n} {i : Option (Fin n)} (S : Pull i P)
  (A : Chart (pol S.Q))

theorem rechart_exp : ∃ B : Chart (pol P), B.e = A.e ∧ ∀ K : Set (Space (n+A.a)), IsCompact K →
    K ⊆ A.V.part → (∀ p ∈ K, den i (evaluate A.π p) ≠ 0) →
    ∃ C : Piece (pol P), C.A = B ∧ change i '' (evaluate A.π '' K) ⊆ C.image := by
  let m := n+A.a
  let b p := den i (evaluate A.π p)
  have hb : PolyMap b := (den_poly i).comp (PolyMap.evaluate _)
  obtain ⟨T,hT,hu⟩ := adjoin_affine A.V hb
  have hg : PolyMap (fun z : Cyl m => z.2 • num i (evaluate A.π z.1)) :=
    PolyMap.snd.smul (((num_poly i).comp (PolyMap.evaluate _)).comp .fst)
  obtain ⟨g,hg'⟩ := (hg.comp (.linear (splitL m))).coordinates
  have hg'' (p : Space (n+A.a)) : evaluate (n := n+(A.a+1)) g (adjoin b p) = change i (evaluate A.π p) := by
    simp [hg',adjoin,change,b,m]
  have hq : PolyMap (fun z : Cyl m => MvPolynomial.eval z.1 A.unit * z.2^S.k) :=
    ((PolyMap.mv _).comp .fst).mul (PolyMap.snd.pow _)
  obtain ⟨q,hq'⟩ := (hq.comp (.linear (splitL m))).polynomial
  have hq'' (p) : MvPolynomial.eval (adjoin b p) q = MvPolynomial.eval p A.unit * (b p)⁻¹^S.k := by
    simp [hq',adjoin,m]
  have hpart (p) (hp : p ∈ A.V.part) (hn : b p ≠ 0) : adjoin b p ∈ T.part :=
    (hT _).mpr ⟨p,hp,hn,rfl⟩
  have hd (z) (hz : z ∈ T.part) (W : Set _) (hw : W ∈ 𝓝 z) :
      (interior (evaluate g '' (W ∩ T.part))).Nonempty := by
    obtain ⟨p,hp,hn,rfl⟩ := (hT _).mp hz
    have h₁ := (adjoin_cont hb hn) hw
    have h₂ := (hb.analytic p).continuousAt.eventually_ne hn
    obtain ⟨v,hv⟩ := A.dom p hp _ (inter_mem h₁ h₂)
    obtain ⟨p',⟨⟨_,hp'⟩,_⟩,rfl⟩ := interior_subset hv
    refine (full i _ hp' _ (isOpen_interior.mem_nhds hv)).mono (interior_mono ?_)
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨t,⟨⟨ht,ht'⟩,ht''⟩,rfl⟩ := interior_subset hw
    exact ⟨adjoin b t,⟨ht,hpart _ ht'' ht'⟩,hg'' _⟩
  let B : Chart (pol P) :=
    { a := A.a+1, V := T, π := g, unit := q, e := A.e
      inv := fun z hz => by
        obtain ⟨p,hp,hn,rfl⟩ := (hT _).mp hz
        rw [hq'']
        exact mul_ne_zero (A.inv p hp) (pow_ne_zero _ (inv_ne_zero hn))
      eqn := fun z hz => by
        obtain ⟨p,hp,hn,rfl⟩ := (hT _).mp hz
        rw [hg'',hu,hq'',← mul_assoc,← A.eqn p hp,S.eqn _ hn]
        change _ = b p^S.k * _ * (b p)⁻¹^S.k
        rw [mul_right_comm,← mul_pow,mul_inv_cancel₀ hn,one_pow,one_mul]
      unused := fun z hz => by
        obtain ⟨p,hp,_,rfl⟩ := (hT _).mp hz
        rw [hu]
        exact A.unused p hp
      dom := hd }
  refine ⟨B,rfl,fun K hK hp hn => ?_⟩
  have hc : ContinuousOn (adjoin b) K := fun p ht => (adjoin_cont hb (hn p ht)).continuousWithinAt
  let C : Piece (pol P) :=
    ⟨B,adjoin b '' K,hK.image_of_continuousOn hc,image_subset_iff.mpr fun p h => hpart p (hp h) (hn p h)⟩
  refine ⟨C,rfl,?_⟩
  rintro _ ⟨_,⟨p,h,rfl⟩,rfl⟩
  exact ⟨adjoin b p,⟨p,h,rfl⟩,hg'' p⟩

theorem rechart : ∃ B : Chart (pol P), ∀ K : Set (Space (n+A.a)), IsCompact K →
    K ⊆ A.V.part → (∀ p ∈ K, den i (evaluate A.π p) ≠ 0) →
    ∃ C : Piece (pol P), C.A = B ∧ change i '' (evaluate A.π '' K) ⊆ C.image := by
  obtain ⟨B,_,hB⟩ := rechart_exp S A
  exact ⟨B,hB⟩

end Rechart

/-!
## A single finite list with compact lifting everywhere
-/

section Global

open AlgebraicChart Projective

variable {n : ℕ} {f : Space n → ℂ} {P : Boxes.CPoly n}

/-- Each compact target is covered by finitely many compact pieces of the
fixed list. -/
def CompactLifting (s : Finset (Chart f)) : Prop :=
  ∀ K : Set (Space n), IsCompact K → ∃ t : Finset (Piece f),
    (∀ B ∈ t, B.A ∈ s) ∧ ∀ x ∈ K, ∃ B ∈ t, x ∈ B.image

theorem global_alteration (hP : P ≠ 0) : ∃ s : Finset (Chart (pol P)), CompactLifting s := by
  classical
  let S i := Classical.choice (pull i hP)
  have hh i := polynomial_cover (isCompact_closedBall (0 : Space n) 1) (S i).nonzero
  choose t hcov using hh
  let J := Σ i : Option (Fin n), {C // C ∈ t i}
  have he (j : J) := rechart (S j.1) j.2.val.A
  choose B hB using he
  refine ⟨Finset.univ.image B,fun K hK => ?_⟩
  let D i := K ∩ {p | 1 ≤ ‖den i p‖}
  have hn i p (h : p ∈ D i) : den i p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h.2)
  have hd i : IsCompact (change i '' D i) := by
    have hc : Continuous (den i) := continuous_iff_continuousAt.mpr (fun x => ((den_poly i).analytic x).continuousAt)
    exact (hK.inter_right (isClosed_le continuous_const hc.norm)).image_of_continuousOn
      (fun x hx => (cont i x (hn i x hx)).continuousWithinAt)
  let sub (j : J) := j.2.val.K ∩ evaluate j.2.val.A.π ⁻¹' (change j.1 '' D j.1)
  have hsub (j : J) : ∃ C : Piece (pol P), C.A = B j ∧
      change j.1 '' (evaluate j.2.val.A.π '' sub j) ⊆ C.image := by
    have hc : Continuous (evaluate j.2.val.A.π) :=
      continuous_iff_continuousAt.mpr fun x => ((PolyMap.evaluate _).analytic x).continuousAt
    apply hB j _ (j.2.val.compact.inter_right ((hd j.1).isClosed.preimage hc))
      (inter_subset_left.trans j.2.val.part)
    rintro p ⟨_,x,hx,h⟩
    rw [← h,den_change]
    exact inv_ne_zero (hn _ _ hx)
  choose C heq he using hsub
  refine ⟨Finset.univ.image C,?_,?_⟩
  · rintro c hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    rw [heq]
    exact Finset.mem_image_of_mem _ hj
  intro x hx
  obtain ⟨i,hi,hi'⟩ := choose_chart x
  obtain ⟨A,hA,p,hp,heval⟩ := hcov i (change i x) (by simpa using hi')
  let j : J := ⟨i,A,hA⟩
  have hm : x ∈ D i := ⟨hx,hi⟩
  refine ⟨C j,Finset.mem_image_of_mem _ (Finset.mem_univ j),he j ?_⟩
  exact ⟨change i x,⟨p,⟨hp,x,hm,heval.symm⟩,heval⟩,change_change i x (hn i x hm)⟩

/-- The sequential version of compact lifting, with equality at every lifted
index, including points on the divisor. -/
theorem CompactLifting.sequences {s : Finset (Chart f)} (h : CompactLifting s)
    {K : Set (Space n)} (hc : IsCompact K) {x : ℕ → Space n} (hx : ∀ i, x i ∈ K) :
    ∃ A ∈ s, ∃ (y : ℕ → Space (n+A.a)) (p : Space (n+A.a)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto y atTop (𝓝 p) ∧ p ∈ A.V.part ∧
        ∀ i, y i ∈ A.V.part ∧ evaluate A.π (y i) = x (φ i) := by
  classical
  obtain ⟨t,ht,hcov⟩ := h K hc
  have hf : ∃ᶠ i in atTop, ∃ B : {b // b ∈ t}, x i ∈ B.val.image := by
    refine (Eventually.of_forall fun i => ?_).frequently
    obtain ⟨b,hb,he⟩ := hcov _ (hx i)
    exact ⟨⟨b,hb⟩,he⟩
  obtain ⟨⟨B,hB⟩,hh⟩ := frequently_exists.mp hf
  obtain ⟨φ,hφ,hq⟩ := extraction_of_frequently_atTop hh
  choose y hy he using hq
  obtain ⟨p,hp,ψ,hψ,hl⟩ := B.compact.tendsto_subseq hy
  exact ⟨B.A,ht B hB,y ∘ ψ,p,φ ∘ ψ,hφ.comp hψ,hl,B.part hp,fun i => ⟨B.part (hy _),he _⟩⟩

end Global

end
end SharpPeriods.Alteration
