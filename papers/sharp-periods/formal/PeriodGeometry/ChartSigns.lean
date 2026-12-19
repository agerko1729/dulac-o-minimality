module

public import PeriodGeometry.Atlas
public import PeriodDomains.Tower
import SharpLN.OrdinarySigns

@[expose] public section

/-!
# Eliminating a block of complex chart coordinates

One cylindrical decomposition eliminates all the auxiliary
real and imaginary coordinates together. Splitting a
complex polynomial into its real and imaginary parts
preserves degree.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN SharpLN.LN SharpLN.Formula SharpPeriods.Boxes MvPolynomial
open SharpLN.Ordinary (coeffs coeffs_eval coeffs_degree)

namespace SharpPeriods.AlgebraicChart

variable {t n k m d e b : ℕ}

theorem project_signs {W : Set (RealSpace n)} (hn : k ≤ n)
    (hw : FiberDescent.SignBudget id W d) :
    FiberDescent.SignBudget id (front hn '' W) (Delineation.price n d) := by
  obtain ⟨s,hs,hd,he⟩ := hw
  obtain ⟨T,ht,hb⟩ := SignTower.build s ⟨hs,hd⟩
  refine ⟨T.tests k,(hb k hn).card,(hb k hn).degree,?_⟩
  have move (x y : RealSpace k) (h : y ∈ Delineation.region (T.tests k) x)
      (hx : x ∈ front hn '' W) : y ∈ front hn '' W := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [← T.image hn le_rfl] at h
    obtain ⟨w,hw,rfl⟩ := h
    exact ⟨w,(he _ _ (fun p hp => hw _ (ht hp))).mp hz,rfl⟩
  intro x y h
  exact ⟨move x y h,move y x (fun p hp => ⟨(h p hp).1.symm,(h p hp).2.symm⟩)⟩

def PolyOnReal (f : RealSpace n → ℂ) (d : ℕ) : Prop :=
  ∃ p : CPoly n, p.totalDegree ≤ d ∧ ∀ x, eval (liftReal x) p = f x

namespace PolyOnReal

variable {f g : RealSpace n → ℂ}

theorem mono (h : PolyOnReal f d) (hk : d ≤ e) : PolyOnReal f e := by
  obtain ⟨p,hp,h⟩ := h
  exact ⟨p,hp.trans hk,h⟩

theorem coord (i : Fin n) : PolyOnReal (fun x => (x i : ℂ)) 1 :=
  ⟨X i,by simp,by simp [liftReal]⟩

theorem pair (i j : Fin n) : PolyOnReal (fun x => (⟨x i,x j⟩ : ℂ)) 1 := by
  refine ⟨X i + X j * C Complex.I,(totalDegree_add ..).trans (max_le (by simp)
    ((totalDegree_mul ..).trans (by simp))),fun x => ?_⟩
  simp only [map_add,eval_X,map_mul,eval_C,liftReal]
  exact Complex.re_add_im ⟨x i,x j⟩

theorem poly {v : RealSpace n → Space m} (hv : ∀ i, PolyOnReal (fun x => v x i) 1)
    (p : CPoly m) : PolyOnReal (fun x => eval (v x) p) p.totalDegree := by
  choose g hg he using hv
  have h := SharpLN.Polynomial.degree_subst p g hg
  refine ⟨p.eval₂ C g,by simpa using h,fun x => ?_⟩
  have hc : (eval (liftReal x)).comp C = RingHom.id ℂ := by ext; simp
  rw [eval_eval₂,hc,funext (fun i => he i x),eval₂_id]

theorem mul (h : PolyOnReal f d) (h' : PolyOnReal g e) : PolyOnReal (fun x => f x*g x) (d+e) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,he'⟩ := h'
  exact ⟨p*q,(totalDegree_mul ..).trans (Nat.add_le_add hp hq),fun x => by rw [map_mul,he,he']⟩

theorem difference (h : PolyOnReal f d) (h' : PolyOnReal g d) : PolyOnReal (fun x => f x-g x) d := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,he'⟩ := h'
  exact ⟨p-q,(totalDegree_sub ..).trans (max_le hp hq),fun x => by rw [map_sub,he,he']⟩

theorem equations {f g : Fin t → RealSpace n → ℂ}
    (hf : ∀ i, PolyOnReal (f i) d) (hg : ∀ i, PolyOnReal (g i) d) :
    FiberDescent.SignBudget id {x | ∀ i, f i x = g i x} (t+t+d) := by
  choose p hp he using fun i => (hf i).difference (hg i)
  let q : Fin t ⊕ Fin t → RPoly n :=
    Sum.elim (fun i => coeffs Complex.reCLM (p i)) (fun i => coeffs Complex.imCLM (p i))
  have hq (i) : (q i).totalDegree ≤ d := by cases i <;> exact (coeffs_degree ..).trans (hp _)
  have h : {x | ∀ i, f i x = g i x} = {x | ∀ i, eval x (q i) = 0} := by
    ext x
    simp only [mem_ofPred_eq,Sum.forall,q,Sum.elim_inl,Sum.elim_inr,coeffs_eval]
    change _ ↔ (∀ i, (eval (liftReal x) (p i)).re = 0) ∧ ∀ i, (eval (liftReal x) (p i)).im = 0
    simp only [he]
    constructor
    · intro hx
      simp [hx]
    · rintro ⟨ha,hb⟩ i
      exact sub_eq_zero.mp (Complex.ext (ha i) (hb i))
  rw [h]
  simpa only [Fintype.card_sum,Fintype.card_fin,id_eq] using SharpLN.Ordinary.budget_zero (c := id) q hq

end PolyOnReal

theorem ball_signs (c : Space m) (R : ℝ) (hR : 0 < R) :
    FiberDescent.SignBudget id {x : RealSpace (b+(m+m)) | Grid.join x ∈ Metric.ball c R} (m+2) := by
  let q (i : Fin m) : RPoly (b+(m+m)) := C (R^2) -
    (X (Grid.first b i)-C (c i).re)^2 - (X (Grid.second b i)-C (c i).im)^2
  have hq (i) : (q i).totalDegree ≤ 2 := by
    have h (t : Fin (b+(m+m))) (v : ℝ) : ((X t - C v)^2).totalDegree ≤ 2 := by
      have hi : (X t-C v).totalDegree ≤ 1 := (totalDegree_sub_C_le ..).trans (by simp)
      exact (totalDegree_pow ..).trans (by omega)
    unfold q
    exact (totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans
      (max_le (by rw [totalDegree_C]; omega) (h _ _))) (h _ _))
  have he (x) (i) : 0 < eval x (q i) ↔ ‖Grid.join x i - c i‖ < R := by
    have h := Complex.sq_norm (Grid.join x i - c i)
    rw [Complex.normSq_apply] at h
    change ‖Grid.join x i - c i‖^2 = (x (Grid.first b i) - (c i).re)*(x (Grid.first b i) - (c i).re) +
      (x (Grid.second b i) - (c i).im)*(x (Grid.second b i) - (c i).im) at h
    simp only [q,map_sub,map_pow,eval_X,eval_C]
    constructor <;> intro hx <;> nlinarith [norm_nonneg (Grid.join x i - c i)]
  have hb (x : RealSpace (b+(m+m))) : Grid.join x ∈ Metric.ball c R ↔ ∀ i, 0 < eval x (q i) := by
    rw [Metric.mem_ball,dist_pi_lt_iff hR]
    simp only [dist_eq_norm,he]
  have h : FiberDescent.SignBudget id {x : RealSpace (b+(m+m)) | Grid.join x ∈ Metric.ball c R}
      (Fintype.card (Fin m)+2) := by
    refine SharpLN.Ordinary.budget_tests q hq fun x y h => ?_
    rw [mem_ofPred_eq,mem_ofPred_eq,hb,hb]
    exact forall_congr' fun i => (h i).1
  simpa only [Fintype.card_fin] using h

end SharpPeriods.AlgebraicChart