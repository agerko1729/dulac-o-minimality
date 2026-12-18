import Short.AnalyticGraph
import AbelFormalization.RegularZeroLinearEquiv
import AbelFormalization.SmoothRegularZeroBridge

/-! All rows now lie in a single, zero-offset, restricted expression algebra.
Finite coordinate concatenation follows Chernikov's
`RestrictedPairMergeExceptionalFlatSystem` (Apache-2.0). -/

noncomputable section
open AbelFormalization Set Function
namespace Short.AnalyticLift
set_option autoImplicit false

def concat (n m : ℕ) : (RealEuclidean n × RealEuclidean m) ≃ₗ[ℝ] RealEuclidean (n+m) where
  toFun z := Fin.addCases z.1 z.2
  invFun v := (fun i ↦ v (Fin.castAdd m i), fun i ↦ v (Fin.natAdd n i))
  left_inv := by intro z; ext <;> simp
  right_inv := by
    intro x
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  map_add' := by
    intro x y
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  map_smul' := by
    intro c x
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp

def flatten (m n : ℕ) : ProductSpace m n ≃L[ℝ] RealEuclidean ((m+m)+n) :=
  swap.trans (((concat m m).prodCongr (LinearEquiv.refl ℝ _)).trans
    (concat (m+m) n)).toContinuousLinearEquiv

variable {A : ℝ → ℝ} {m n : ℕ} (a : Fin m → Aff n)

def system (P : Fin n → Space m n → ℝ) : Space m n → RealEuclidean ((m+m)+n) :=
  flatten m n ∘ finiteImplicitGraphLiftSystem (lifted P) (graphRow a) ∘ swap.symm

theorem system_mem {P : Fin n → Space m n → ℝ} (hP : ∀ i, P i ∈ base A m n)
    (i : Fin ((m+m)+n)) : (fun z ↦ system a P z i) ∈ base A m n := by
  change (fun z : Space m n ↦ Fin.addCases
    (Fin.addCases (fun j ↦ hs a j z) (fun j ↦ hw a j z) : RealEuclidean (m+m))
    (fun j ↦ P j z) i) ∈ base A m n
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simpa only [Fin.addCases_left] using hs_mem a A k
    · simpa only [Fin.addCases_left, Fin.addCases_right] using hw_mem a A k
  · simpa only [Fin.addCases_right] using hP k

def domain (m n : ℕ) : Set (Space m n) :=
  {z | (∀ i, (1/2 : ℝ) < z.1.1 i) ∧ z.1.2 ∈ (unitBox m).openBox}

theorem mem_domain (x : RealEuclidean n) : source a x ∈ domain m n := by
  constructor
  · intro i
    change (1/2 : ℝ) < 1 + (a i x)^2
    nlinarith [sq_nonneg (a i x)]
  · exact (unitBox m).mem_openBox.mpr fun i ↦ smallRho_open (a i x)

theorem mem_system {P : Fin n → Space m n → ℝ} {x : RealEuclidean n}
    (hx : (x, added a x) ∈ regularZeroSet Set.univ
      (finiteImplicitGraphLiftSystem (lifted P) (graphRow a))) :
    source a x ∈ regularZeroSet (domain m n) (system a P) := by
  have h := regularZeroSet_preimage_continuousLinearEquiv swap.symm
    (flatten m n) Set.univ (finiteImplicitGraphLiftSystem (lifted P) (graphRow a))
  have ht : source a x ∈ regularZeroSet Set.univ (system a P) :=
    (Set.ext_iff.mp h (source a x)).mpr hx
  exact ⟨mem_domain a x, ht.2⟩

/-- The sole finiteness input for the enlarged family. -/
def FiniteBase (A : ℝ → ℝ) : Prop :=
  ∀ (m n : ℕ) (g : Space m n → RealEuclidean ((m+m)+n)),
    (∀ i, (fun z ↦ g z i) ∈ base A m n) → (regularZeroSet (domain m n) g).Finite

theorem finite_zero (hA : AnalyticOnNhd ℝ A (Ioi 0)) (hb : FiniteBase A)
    (F : RealEuclidean n → RealEuclidean n) (hF : ∀ i, AnalyticForm A n (fun x ↦ F x i)) :
    (regularZeroSet Set.univ F).Finite := by
  classical
  obtain ⟨m, a, ha⟩ := common_support (fun i x ↦ F x i) hF
  choose P Q hp hq hn he using ha
  have ht := hb m n (system a P) (system_mem a hp)
  have hi : Injective (source a) := fun _ _ h ↦ congrArg Prod.snd h
  refine (Set.Finite.preimage (Set.injOn_of_injective hi) ht).subset ?_
  intro x hx
  have hd : DifferentiableAt ℝ F x :=
    differentiableAt_pi.mpr (fun i ↦ ((hF i).analytic hA x).differentiableAt)
  exact mem_system a (graph_regular a hA hp hq hn he hd hx)

theorem zero_regular (hA : AnalyticOnNhd ℝ A (Ioi 0)) (hb : FiniteBase A) :
    IsZeroRegularFunctionFamily (analyticFamily A) := by
  apply IsZeroRegularFunctionFamily.of_regularZeroSet_finite (analyticFamily_smooth hA)
  intro n g hg t
  apply finite_zero hA hb
  intro i
  exact (analyticFamily_geometric A).sub_mem (hg i) (AnalyticForm.const (t i))

end Short.AnalyticLift
