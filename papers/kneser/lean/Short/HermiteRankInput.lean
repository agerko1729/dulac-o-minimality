import AbelFormalization.HermiteBeforeRankSequenceTranslation
import Short.HermiteHeight
import Short.HermiteAssignment

noncomputable section
namespace AbelFormalization

open Filter
open scoped Topology

/-- A divergent sequence of regular zeros has a full padded Hermite
jet whose evaluation in the ultrapower has kernel of height at least
the number of center and bounded box coordinates. -/
theorem IsAbel.hermite_hyperreal_rank {A : ℝ → ℝ} (hA : IsAbel A)
    {m p a : ℕ} {ι : Type*} (D : RestrictedBox p)
    (representative : ι → Fin m) (offset : ι → D.analyticNearClosedBoxSubalgebra)
    (R : ℝ) (F : Fin (m + p + a) → RestrictedSource m p a → ℝ)
    (hF : ∀ i, F i ∈ restrictedExpressionBase D
      (restrictedAbelJetGenerators (a := a) A representative offset))
    (x : ℕ → RestrictedSource m p a)
    (hx : ∀ n, x n ∈ regularZeroSet (restrictedBaseOpenDomain D R) (constraintMap F))
    (hs : ∀ i, Tendsto (fun n => (x n).1.1 i) atTop atTop)
    (w₀ : RestrictedBoxSpace p) (hw₀ : w₀ ∈ D.closedBox)
    (hw : Tendsto (fun n => (x n).1.2) atTop (𝓝 w₀)) :
    ∃ (d : ℕ) (Y : Fin m → Fin (d+1) → ℕ → ℝ)
      (g : RealAnalyticGerm p →+* Hyperreal),
      (∀ c : ℝ, g (analyticGermConst 0 c) = Hyperreal.ofReal c) ∧
      (∀ c, ∃ C : ℝ, |g c| ≤ Hyperreal.ofReal C) ∧
      (∀ i, jetEstimate A (fun n => (x n).1.1 i) (Y i)) ∧
      ((m + p : ℕ) : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval₂Hom g
        (jetAssignment A (fun i n => (x n).1.1 i) Y))).height := by
  obtain ⟨S, Q, _C, _hC, hQ⟩ :=
    exists_restrictedPaperPolynomialFamilyValue_eq_of_mem_base A D representative offset F hF
  obtain ⟨B, hB, hbound⟩ := exists_paperRankHermiteOffsetBound D offset S
  obtain ⟨Xstrip, K, K0, Fbranch, _hXstrip, hFbranch, _hreal, H⟩ :=
    hA.exists_commonStrip_abelHermiteFamily hB
      (paperRankHermiteNodeMultiplicity S) (paperRankHermiteCoefficientCount_pos S)
  obtain ⟨u0, ε, Kr, FF, HH⟩ := hA.exists_hermiteLemma_of_family hB _ H
  let x₀ n := restrictedSourceTranslateToZero w₀ (x n)
  let D₀ := D.translateToZero w₀
  let offset₀ := restrictedOffsetTranslateToZero w₀ offset
  let w n := (x₀ n).1.2
  have hw' : Tendsto w atTop (𝓝 0) :=
    tendsto_restrictedSourceTranslateToZero_box_zero w₀ x hw
  have hbound' (n : ℕ) (j : Fin S.card) :
      |(offset₀ (restrictedJetEnumeration S j).1 : RestrictedBoxSpace p → ℝ) (w n)| ≤ B := by
    have hb := hbound (x n).1.2 (D.openBox_subset_closedBox (hx n).1.2) j
    simpa only [offset₀, restrictedOffsetTranslateToZero,
      RestrictedBox.translateCoefficientToZero_apply,RestrictedBox.translateFromZero,
      w, x₀,restrictedSourceTranslateToZero,sub_add_cancel] using hb
  obtain ⟨Y, hY, hz⟩ := exists_jetAssignment_hermite D₀ representative offset₀ S HH hB
    (fun n => (x₀ n).1) hs hbound'
  obtain ⟨I, c, P, G, W, _hI, hheight, hspan, _hwopen, _hwmem, _hsupp, _han, hG, hz'⟩ :=
    exists_hermiteBeforeRankElimination_at_limit D representative offset S
      R Xstrip (Xstrip + B + 3) B K K0 Fbranch hFbranch hB H hbound Q F hQ
      x hx hs w₀ hw₀ hw
  simp only [paperRankRetainedArgument_fullHermiteSmoothValue] at hz'
  let g := hyperGerm w hw'
  let s := fun i n => (x n).1.1 i
  let v := fun n => paperRankFullHermiteRetainedValue D₀ representative offset₀
    S B Fbranch (x₀ n).1
  let ds := paperRankHermitePositiveDerivativeCount S
  have h' : ((m+p : ℕ) : ℕ∞) ≤
      (RingHom.ker (MvPolynomial.eval₂Hom g (jetAssignment A s Y))).height :=
    hheight.trans (height_evalHyperPoly (paperRankRetainedFlatHermiteEquiv m ds)
      w hw' v (jetAssignment A s Y) hz I P G hspan hG hz')
  let Good (d : ℕ) := ∃ (Y : Fin m → Fin d → ℕ → ℝ),
    (∀ i, jetEstimate A (s i) (Y i)) ∧
    ((m+p : ℕ) : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval₂Hom g (jetAssignment A s Y))).height
  have hgood : Good ds := ⟨Y,hY,h'⟩
  have hd : 0 < ds := paperRankHermitePositiveDerivativeCount_pos S
  rw [show ds = (ds - 1) + 1 by omega] at hgood
  obtain ⟨Y',hj,hk⟩ := hgood
  exact ⟨ds - 1, Y',g, hyperGerm_const w hw',hyperGerm_bounded w hw',hj,hk⟩

end AbelFormalization
