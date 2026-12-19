module

public import PeriodVolumes.Logic

@[expose] public section

/-!
# Polynomial representations of coordinate expressions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes MvPolynomial SharpLN.Filtration

variable {n m a b : ℕ} {f g : RealSpace n → ℝ} {ι : Type*}

def Rep (f : RealSpace n → ℝ) (d : ℕ) : Prop :=
  ∃ p : RPoly n, p.totalDegree ≤ d ∧ ∀ x, eval x p = f x

namespace Rep

theorem mono (h : Rep f a) (hab : a ≤ b) : Rep f b := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.trans hab,he⟩

theorem const (c : ℝ) (a : ℕ) : Rep (fun _ : RealSpace n => c) a :=
  ⟨C c,by simp,fun _ => eval_C _⟩

theorem var (i : Fin n) : Rep (fun x => x i) 1 := ⟨X i,by simp,fun _ => eval_X _⟩

theorem add (hf : Rep f a) (hg : Rep g a) : Rep (fun x => f x + g x) a := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,ht⟩ := hg
  exact ⟨p+q,(totalDegree_add ..).trans (max_le hp hq),fun x => by simp [he,ht]⟩

theorem sub (hf : Rep f a) (hg : Rep g a) : Rep (fun x => f x - g x) a := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,ht⟩ := hg
  exact ⟨p-q,(totalDegree_sub ..).trans (max_le hp hq),fun x => by simp [he,ht]⟩

theorem mul (hf : Rep f a) (hg : Rep g b) : Rep (fun x => f x * g x) (a+b) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,ht⟩ := hg
  exact ⟨p*q,(totalDegree_mul ..).trans (Nat.add_le_add hp hq),fun x => by simp [he,ht]⟩

theorem power (hf : Rep f a) (r : ℕ) : Rep (fun x => f x^r) (r*a) := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p^r,(totalDegree_pow ..).trans (Nat.mul_le_mul_left r hp),fun x => by simp [he]⟩

theorem sum [Fintype ι] {f : ι → RealSpace n → ℝ} (h : ∀ i, Rep (f i) a) :
    Rep (fun x => ∑ i, f i x) a := by
  choose p hd he using h
  exact ⟨∑ i, p i,totalDegree_finsetSum_le fun i _ => hd i,fun x => by simp only [map_sum,he]⟩

theorem prod [Fintype ι] {f : ι → RealSpace n → ℝ} (h : ∀ i, Rep (f i) a) :
    Rep (fun x => ∏ i, f i x) (Fintype.card ι*a) := by
  choose p hd he using h
  refine ⟨∏ i, p i,(totalDegree_finsetProd _ _).trans ?_,fun x => by simp only [map_prod,he]⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)

theorem coordinate {p : RealSpace n → RealSpace m} (hp : Copy p) (i : Fin m) :
    Rep (fun x => p x i) 1 := by
  obtain ⟨s,hs⟩ := hp
  simp only [hs]
  exact var _

theorem evaluate {p : RealSpace n → RealSpace m} (hp : Copy p) (q : RPoly m)
    (hd : q.totalDegree ≤ a) : Rep (fun x => eval (p x) q) a := by
  obtain ⟨s,hs⟩ := hp
  refine ⟨rename s q,(totalDegree_rename_le ..).trans hd,fun x => ?_⟩
  rw [eval_rename,show x ∘ s = p x from (funext (hs x)).symm]

theorem pos (hf : Rep f a) : Psi n {x | 0 < f x} (n+1) (a+2) := by
  obtain ⟨p,hp,he⟩ := hf
  simpa only [he] using positive hp

theorem equalities [Fintype ι] {f g : ι → RealSpace n → ℝ}
    (hf : ∀ i, Rep (f i) a) (hg : ∀ i, Rep (g i) a) :
    Psi n {x | ∀ i, f i x = g i x} n (2*a) := by
  choose p hd he using fun i => (hf i).sub (hg i)
  simpa only [he,sub_eq_zero] using equations_cost p hd

theorem pull {Q : Set (RealSpace m)} {F D : ℕ} (h : Psi m Q F D)
    {p : RealSpace n → RealSpace m} (hp : ∀ i, Rep (fun x => p x i) a) :
    Psi n (p ⁻¹' Q) (F+n) (D+2*max 1 a) := by
  choose q hd he using hp
  have hq : p = fun x i => eval x (q i) := funext fun x => funext fun i => (he i x).symm
  rw [hq]
  exact polynomial_pullback h q hd

end Rep

end SharpPeriods.Volumes
