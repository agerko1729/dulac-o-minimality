module

public import PeriodAlteration.RootActions

@[expose] public section

/-!
# Centered tests on clusters of roots
-/

namespace SharpPeriods.Alteration

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Projections controlling all nonzero root tests
-/

section Probes

namespace Probe

open Polynomial

variable {n d D r m : ℕ} {P : Source n d D} {H : Space r → ℂ}

def Provides (P : Source n d D) (H : Space r → ℂ) (A : Boxes.CPoly n) : Prop :=
  ∀ m (z : Space m) (β : Space m → Space n) (g : Space m → ℂ), Regular β z → Regular g z →
    (∀ᶠ x in 𝓝 z, ∃ v, P.tuple (β x) v ∧ g x = H v) → ¬ Null g z →
    ∃ h, Regular h z ∧ ∀ᶠ x in 𝓝 z, pol A (β x) = g x * h x

private theorem trailing (f : Polynomial (Boxes.CPoly n)) :
    ∃ p, f = X^f.natTrailingDegree * (C (f.coeff f.natTrailingDegree) + X*p) := by
  obtain ⟨q,hq⟩ := (X_pow_dvd_iff (f := f)).mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)
  have he : f.coeff f.natTrailingDegree = q.coeff 0 := by
    have h := coeff_X_pow_mul q f.natTrailingDegree 0
    rw [zero_add,← hq] at h
    exact h
  obtain ⟨p,hp⟩ := (X_dvd_iff (f := q - C (q.coeff 0))).mpr (by simp)
  refine ⟨p,?_⟩
  rw [he,← hp,add_sub_cancel]
  exact hq

theorem eval_regular {z : Space m} {β : Space m → Space n} {g : Space m → ℂ}
    (hβ : Regular β z) (hg : Regular g z) (f : Polynomial (Boxes.CPoly n)) :
    Regular (fun x => f.eval₂ (MvPolynomial.eval (β x)) (g x)) z := by
  simp_rw [eval₂_eq_sum_range]
  exact Regular.sum _ fun i _ => (hβ.post (PolyMap.mv _)).mul (hg.pow i)

theorem Source.Acts.provides {k : ℕ} (ha : P.Acts H k) (hd : 0 < d) :
    ∃ A : Boxes.CPoly n, A ≠ 0 ∧ A.totalDegree ≤ d^r*k ∧ Provides P H A := by
  obtain ⟨f,hf,hdeg,heq⟩ := ha.equation hd
  let l := f.natTrailingDegree
  let A := f.coeff l
  obtain ⟨p,hp⟩ := trailing f
  refine ⟨A,coeff_natTrailingDegree_ne_zero.mpr hf.ne_zero,hdeg l,?_⟩
  intro m z β g hβ hg h hn
  let y x := p.eval₂ (MvPolynomial.eval (β x)) (g x)
  have hy : Regular y z := eval_regular hβ hg p
  have hn' (j : ℕ) : ¬ Null (fun x => g x^j) z := by
    induction j with
    | zero => apply nonzero_of_value; simp
    | succ j ih => simpa only [pow_succ] using nonzero_mul (hg.pow j) hg ih hn
  let u x := pol A (β x) + g x * y x
  have hu : Regular u z := (hβ.post (PolyMap.mv _)).add (hg.mul hy)
  have hnull : Null (fun x => g x ^ l * u x) z := by
    filter_upwards [h] with x hx
    obtain ⟨v,hv,hg⟩ := hx
    have he := heq _ v hv
    rw [← hg,hp,eval₂_mul,eval₂_pow,eval₂_X,eval₂_add,eval₂_C,eval₂_mul,eval₂_X] at he
    exact he
  refine ⟨fun x => -y x,hy.neg,?_⟩
  filter_upwards [(null_mul (hg.pow l).analytic hu.analytic hnull).resolve_left (hn' l)] with t ht
  exact (eq_neg_of_add_eq_zero_left ht).trans (mul_neg _ _).symm

theorem Provides.mul {A : Boxes.CPoly n} (h : Provides P H A) (B : Boxes.CPoly n) :
    Provides P H (A*B) := by
  intro m z β g hβ hg hz hn
  obtain ⟨u,hu,he⟩ := h m z β g hβ hg hz hn
  refine ⟨fun x => u x * pol B (β x),hu.mul (hβ.post (PolyMap.mv _)),?_⟩
  filter_upwards [he] with x hx
  rw [show pol (A*B) (β x) = pol A (β x)*pol B (β x) from map_mul _ _ _,hx,mul_assoc]

theorem Provides.dvd {A B : Boxes.CPoly n} (h : Provides P H A) (hd : A ∣ B) :
    Provides P H B := by
  obtain ⟨q,rfl⟩ := hd
  exact h.mul q

theorem projection {J : Type*} [Fintype J] (R : J → ℕ) (H : ∀ j, Space (R j) → ℂ)
    (k : J → ℕ) (ha : ∀ j, P.Acts (H j) (k j)) (hd : 0 < d) :
    ∃ A : Boxes.CPoly n, A ≠ 0 ∧ A.totalDegree ≤ ∑ j, d^(R j) * k j ∧
      ∀ j, Provides P (H j) A := by
  classical
  choose f hf hg hh using fun j => (ha j).provides hd
  exact ⟨∏ j, f j,Finset.prod_ne_zero_iff.mpr (fun i _ => hf i),
    (MvPolynomial.totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ => hg i),
    fun i => (hh i).dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩

end Probe

end Probes

/-!
## Centered tests on clusters of roots
-/

section Cluster

namespace Probe

open Polynomial

variable {n d D r s t : ℕ} (P : Source n d D)

def mean (z : Space r) := (r : ℂ)⁻¹ * ∑ i, z i

def factors (z : Space r) : Polynomial ℂ := ∏ i, (X - C (z i))

def centered (z : Space r) : Polynomial ℂ := factors (fun i => z i - mean z)

def coeff (k : ℕ) (z : Space r) := (centered z).coeff k

def comparison (k l : ℕ) (z : Space r) := coeff k z^(r-l) - coeff l z^(r-k)

def Controlled (s : ℕ) (G : Space r → Polynomial ℂ) :=
  ∀ k, P.Acts (fun z => (G z).coeff k) s

variable {P}

theorem Controlled.mul {F G : Space r → Polynomial ℂ} (hf : Controlled P s F)
    (hg : Controlled P t G) : Controlled P (s+t) (fun x => F x * G x) := by
  intro k
  simp only [coeff_mul]
  exact Source.Acts.sum _ fun j _ => (hf j.1).mul (hg j.2)

theorem Controlled.prod {J : Type*} {F : J → Space r → Polynomial ℂ}
    (S : Finset J) (hf : ∀ j ∈ S, Controlled P s (F j)) :
    Controlled P (S.card*s) (fun z => ∏ j ∈ S, F j z) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ => .scalar _
  | @insert i S hi ih =>
    simp_rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    rw [Nat.add_comm]
    exact (hf i (Finset.mem_insert_self ..)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem Controlled.linear {g : Space r → ℂ} (h : P.Acts g s) :
    Controlled P s (fun x => X - C (g x)) := by
  intro k
  simp only [coeff_sub,coeff_C]
  by_cases hv : k = 0
  · simp only [hv,↓reduceIte]
    exact (Source.Acts.scalar _).sub h
  simp only [hv,↓reduceIte]
  exact .scalar _

variable (P)

theorem coeff_acts (k : ℕ) : P.Acts (coeff (r := r) k) (r*D) := by
  have ha : P.Acts (mean (r := r)) D :=
    (Source.Acts.sum _ (fun i _ => P.axis_acts i)).smul _
  have hh : Controlled P (Finset.univ.card*D) (centered (r := r)) :=
    Controlled.prod (Finset.univ : Finset (Fin r))
      (fun i _ => Controlled.linear ((P.axis_acts i).sub ha))
  change P.Acts (fun z : Space r => (centered z).coeff k) (r*D)
  simpa using hh k

theorem comparison_acts (k l : ℕ) : P.Acts (comparison (r := r) k l) (r*D*r) :=
  ((coeff_acts (r := r) P k).pow (r-l) |>.mono (Nat.mul_le_mul_left _ (Nat.sub_le ..))).sub
    ((coeff_acts (r := r) P l).pow (r-k) |>.mono (Nat.mul_le_mul_left _ (Nat.sub_le ..)))

def cap (d D : ℕ) := 2*(d+1)^3 * (d^d * (d*D*(d+1)))

/-- One base polynomial controls the centered coefficients of every subcluster
and all the weighted differences, even after degree drops. -/
structure Projection where
  A : Boxes.CPoly n
  nonzero : A ≠ 0
  degree : A.totalDegree ≤ cap d D
  coeff : ∀ r ≤ d, ∀ k < r, Provides P (Probe.coeff (r := r) k) A
  comparison : ∀ r ≤ d, ∀ k < r, ∀ l < r, Provides P (Probe.comparison (r := r) k l) A

theorem descend (hd : 0 < d) : Nonempty (Projection P) := by
  let J := Bool × Fin (d+1) × Fin (d+1) × Fin (d+1)
  let R (j : J) := j.2.1.val
  let H (j : J) : Space (R j) → ℂ :=
    if j.1 then coeff j.2.2.1 else comparison j.2.2.1 j.2.2.2
  let T := d*D*(d+1)
  have hr (j : J) : R j ≤ d := Nat.le_of_lt_succ j.2.1.isLt
  have hh (j : J) : P.Acts (H j) T := by
    unfold H
    split
    · exact (coeff_acts _ _).mono ((Nat.mul_le_mul_right D (hr j)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)))
    exact (comparison_acts _ _ _).mono (Nat.mul_le_mul (Nat.mul_le_mul_right D (hr j))
      ((hr j).trans (Nat.le_succ _)))
  obtain ⟨A,hA,hdeg,h⟩ := projection R H (fun _ => T) hh hd
  refine ⟨⟨A,hA,hdeg.trans ?_,?_,?_⟩⟩
  · calc
      _ ≤ ∑ _ : J, d^d * T := Finset.sum_le_sum (fun j _ =>
        Nat.mul_le_mul_right T (Nat.pow_le_pow_right hd (hr j)))
      _ = cap d D := by simp [J,T,cap,pow_succ,mul_assoc]
  · intro r hr k hk
    exact h (true,⟨r,by omega⟩,⟨k,by omega⟩,0)
  · intro r hr k hk l hl
    exact h (false,⟨r,by omega⟩,⟨k,by omega⟩,⟨l,by omega⟩)

end Probe

end Cluster

end
end SharpPeriods.Alteration
