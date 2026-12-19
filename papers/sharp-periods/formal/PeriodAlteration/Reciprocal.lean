module

public import PeriodAlteration.Projective

@[expose] public section

/-!
# Charts above a principal open
-/

namespace SharpPeriods.Alteration

open Set Filter AlgebraicChart
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Preserving the nonsingular Jacobian when adjoining a reciprocal
-/

section Reciprocal

open AlgebraicChart

variable {m : ℕ} (E : Fin m → Boxes.CPoly m) {b : Space m → ℂ}

theorem matrix_inj (p : Space m) :
    IsUnit (matrix E p) ↔ Function.Injective (fderiv ℂ (evaluate E) p) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  simp only [Function.Injective,evaluate_derivative]

def tag (b : Space m → ℂ) (p : Cyl m) : Cyl m :=
  (evaluate E p.1,b p.1*p.2-1)

theorem tag_poly (hb : PolyMap b) : PolyMap (tag E b) :=
  ((PolyMap.evaluate E).comp .fst).pair (((hb.comp .fst).mul .snd).sub (.const 1))

theorem tag_inj (hb : PolyMap b) {p : Cyl m} (hp : IsUnit (matrix E p.1)) (hn : b p.1 ≠ 0) :
    Function.Injective (fderiv ℂ (tag E b) p) := by
  have hf := ((PolyMap.evaluate E).analytic p.1).differentiableAt.hasFDerivAt
  have hg := (hb.analytic p.1).differentiableAt.hasFDerivAt
  have h₁ := (ContinuousLinearMap.fst ℂ (Space m) ℂ).hasFDerivAt (x := p)
  have h₂ := (ContinuousLinearMap.snd ℂ (Space m) ℂ).hasFDerivAt (x := p)
  have hd := ((hf.comp p h₁).prodMk (((hg.comp p h₁).mul h₂).sub_const 1)).fderiv
  have he (v) : D (tag E b) p v = (D (evaluate E) p.1 v.1,b p.1*v.2+p.2*D b p.1 v.1) :=
    congrArg (fun l : Cyl m →L[ℂ] Cyl m => l v) hd
  intro v w h
  change D (tag E b) p v = D (tag E b) p w at h
  rw [he,he] at h
  have hv := (matrix_inj E _).mp hp (congrArg Prod.fst h)
  refine Prod.ext hv (mul_left_cancel₀ hn ?_)
  rw [hv] at h
  exact add_right_cancel (congrArg Prod.snd h)

theorem tag_exists (hb : PolyMap b) :
    ∃ P : Fin (m+1) → Boxes.CPoly (m+1),
      (∀ p, evaluate P (joinL m p) = joinL m (tag E b p)) ∧
      (∀ p, IsUnit (matrix E p.1) → b p.1 ≠ 0 → IsUnit (matrix P (joinL m p))) := by
  have h := tag_poly E hb
  obtain ⟨P,hP⟩ := ((h.comp (.linear (splitL m))).post (joinL m)).coordinates
  refine ⟨P,fun p => by simp [hP],fun p hp hn => ?_⟩
  rw [matrix_inj,hP]
  have hf := ((joinL m).hasFDerivAt.comp _
    ((h.analytic _).differentiableAt.hasFDerivAt.comp (joinL m p) (splitL m).hasFDerivAt)).fderiv
  rw [split_join] at hf
  change Function.Injective (fderiv ℂ (joinL m ∘ tag E b ∘ splitL m) (joinL m p))
  rw [hf]
  exact (Function.LeftInverse.injective split_join).comp
    ((tag_inj E hb hp hn).comp (Function.LeftInverse.injective join_split))

end Reciprocal

/-!
## Charts above a principal open
-/

section Adjoin

open AlgebraicChart

variable {n a : ℕ} (V : Affine n a) {b : Space (n+a) → ℂ}

def adjoin (b : Space (n+a) → ℂ) (p : Space (n+a)) : Space (n+(a+1)) :=
  joinL (n+a) (p,(b p)⁻¹)

theorem adjoin_cont (hb : PolyMap b) {p : Space (n+a)} (hn : b p ≠ 0) :
    ContinuousAt (adjoin b) p := (joinL _).continuous.continuousAt.comp
      (continuousAt_id.prodMk ((hb.analytic p).continuousAt.inv₀ hn))

theorem adjoin_affine (hb : PolyMap b) :
    ∃ T : Affine n (a+1),
      (∀ z, z ∈ T.part ↔ ∃ p ∈ V.part, b p ≠ 0 ∧ adjoin b p = z) ∧
      ∀ p, T.u (adjoin b p) = V.u p := by
  let m := n+a
  obtain ⟨E,he,hi⟩ := tag_exists V.eqs hb
  let S : Set (Space (m+1)) :=
    {p | (splitL m p).1 ∈ V.domain ∧ b (splitL m p).1 ≠ 0}
  have h₁ := continuous_fst.comp (splitL m).continuous
  have hs : IsOpen S := (V.isOpen.preimage h₁).inter
    (isOpen_ne_fun ((continuous_iff_continuousAt.mpr (fun x => (hb.analytic x).continuousAt)).comp h₁) continuous_const)
  let T : Affine n (a+1) :=
    { eqs := E, domain := S, isOpen := hs
      nonsingular := fun z hz => by
        have h := hi (splitL m z) (V.nonsingular _ hz.1) hz.2
        simpa [m] using h }
  have hpart (p : Space m) (u : ℂ) : joinL m (p,u) ∈ T.part ↔
      p ∈ V.part ∧ b p ≠ 0 ∧ b p * u = 1 := by
    have hcast (i : Fin a) :
        evaluate E (joinL m (p,u)) (i.castSucc.natAdd n) = evaluate V.eqs p (i.natAdd n) := by
      change evaluate E (joinL (n+a) (p,u)) (i.natAdd n).castSucc = _
      rw [he,join_cast]; rfl
    have hlast : evaluate E (joinL m (p,u)) ((Fin.last a).natAdd n) = b p*u-1 := by
      change evaluate E (joinL (n+a) (p,u)) (Fin.last (n+a)) = _
      rw [he,join_last]; rfl
    have hm : joinL m (p,u) ∈ S ↔ p ∈ V.domain ∧ b p ≠ 0 := by simp [S]
    constructor
    · rintro ⟨ha,hv⟩
      obtain ⟨h₁,h₂⟩ := hm.mp ha
      exact ⟨⟨h₁,fun i => (hcast i).symm.trans (hv i.castSucc)⟩,h₂,
        sub_eq_zero.mp (hlast.symm.trans (hv (Fin.last a)))⟩
    · rintro ⟨⟨hp,h₁⟩,h₂,h₃⟩
      refine ⟨hm.mpr ⟨hp,h₂⟩,?_⟩
      intro i
      exact Fin.lastCases (hlast.trans (sub_eq_zero.mpr h₃)) (fun j => (hcast j).trans (h₁ j)) i
  refine ⟨T,fun z => ?_,fun p => ?_⟩
  · constructor
    · intro hz
      generalize hh : splitL m z = pu
      obtain ⟨p,u⟩ := pu
      have hj : joinL m (p,u) = z := by rw [← hh,join_split]
      rw [← hj,hpart] at hz
      obtain ⟨hp,hn,hu⟩ := hz
      have he' : (b p)⁻¹ = u := mul_left_cancel₀ hn ((mul_inv_cancel₀ hn).trans hu.symm)
      exact ⟨p,hp,hn,by unfold adjoin; rw [he']; exact hj⟩
    · rintro ⟨p,hp,hn,rfl⟩
      exact (hpart p _).mpr ⟨hp,hn,mul_inv_cancel₀ hn⟩
  · ext i
    change evaluate E (joinL (n+a) (p,(b p)⁻¹)) (i.castAdd a).castSucc = _
    rw [he,join_cast]; rfl

end Adjoin

end
end SharpPeriods.Alteration
