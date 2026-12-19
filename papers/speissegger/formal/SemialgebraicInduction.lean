module

public import SemialgebraicCells
public import SemialgebraicCancellation

/-!
# Projecting sign conditions on a compact interval

The induction first raises the maximum allowed degree from `n` to `n+1`,
then admits polynomials of the new degree one at a time. The other test
polynomials, their derivatives and the derivative of the new polynomial
give the cells. Testing the new polynomial at an anchor requires only
polynomials already admitted.
-/

@[expose] public section
noncomputable section

namespace Speissegger.Orders.Elimination
open Set SignType
set_option autoImplicit false

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def signs {ι : Type} (q : ι → Family E) (x : E) (t : ℝ) (i : ι) :=
  sign ((spec (q i) x).eval t)

def Projects (D : Family E → Prop) : Prop :=
  ∀ {ι : Type} [Finite ι] (q : ι → Family E), (∀ i, D (q i)) →
    ∀ (R : (ι → SignType) → Prop),
      Semialgebraic (fun x => ∃ t ∈ Icc (-1 : ℝ) 1, R (signs q x t))

variable {D : Family E → Prop} {ι : Type} [Finite ι] {q : ι → Family E} {p : Family E}
  {n : ℕ}

private lemma endpoint (s : ι → SignType) (w : Bool) (v : SignType) (t : ℝ) :
    Semialgebraic (fun x => t ∈ cell (fun i => spec (q i) x) s w ∧
      sign ((spec p x).eval t) = v) := by
  refine ((Semialgebraic.fixed _).both (Semialgebraic.forall_finite fun i => ?_)).both
    (.test (poly_eval p t) v)
  exact (Semialgebraic.test (poly_eval (q i) t) (s i)).either
    ((Semialgebraic.fixed _).both (.test (poly_eval (q i) t) 0))

private lemma at_root (h : Projects D) (hq : ∀ i, D (q i))
    (hlo : ∀ r, r.natDegree ≤ n → D r) (hp : p.natDegree ≤ n+1)
    (s : ι → SignType) (w : Bool) (v : SignType) (j : ι) (d : Fin (n+2)) :
    Semialgebraic (fun x => exactDegree (spec (q j) x) d ∧
      ∃ t ∈ cell (fun i => spec (q i) x) s w, (spec (q j) x).eval t = 0 ∧
        sign ((spec p x).eval t) = v) := by
  let r := lower n d p (q j)
  let u : Option ι → Family E := fun i => i.elim r q
  have hu : ∀ i, D (u i) := by
    rintro (_ | i)
    · exact hlo r (truncate_degree _ _)
    · exact hq i
  let R (f : Option ι → SignType) := (∀ i, f (some i) = s i ∨ (w = true ∧ f (some i) = 0)) ∧
    f (some j) = 0 ∧ f none = v
  apply ((degree_test (q j) d).both (h u hu R)).congr
  intro x
  constructor
  · rintro ⟨hd,t,ht,hs,hz,he⟩
    have hez : (spec (q j) x).eval t = 0 := sign_eq_zero_iff.mp hz
    exact ⟨hd,t,⟨ht,hs⟩,hez,(lower_sign hp (by omega) hd hez).symm.trans he⟩
  · rintro ⟨hd,t,⟨ht,hs⟩,hz,he⟩
    exact ⟨hd,t,ht,hs,sign_eq_zero_iff.mpr hz,(lower_sign hp (by omega) hd hz).trans he⟩

private lemma hits (h : Projects D) (hq : ∀ i, D (q i))
    (hlo : ∀ r, r.natDegree ≤ n → D r) (hhi : ∀ r, D r → r.natDegree ≤ n+1)
    (hp : p.natDegree ≤ n+1) (s : ι → SignType) (w : Bool) (v : SignType) :
    Semialgebraic (fun x => hit (fun i => spec (q i) x) s (spec p x) w v) := by
  have H := Semialgebraic.exists_finite fun j => Semialgebraic.exists_finite
    (at_root h hq hlo hp s w v j)
  have B := endpoint (q := q) (p := p) s w v
  apply ((B (-1)).either ((B 1).either H)).congr
  intro x
  constructor
  · rintro (⟨ht,he⟩ | ⟨ht,he⟩ | ⟨j,d,hd,t,ht,hz,he⟩)
    · exact ⟨-1,ht,.inl rfl,he⟩
    · exact ⟨1,ht,.inr (.inl rfl),he⟩
    have hn : spec (q j) x ≠ 0 := fun e => hd.2 (by rw [e,Polynomial.coeff_zero])
    exact ⟨t,ht,.inr (.inr ⟨j,hn,hz⟩),he⟩
  · rintro ⟨t,ht,(rfl | rfl | ⟨j,hn,hz⟩),he⟩
    · exact .inl ⟨ht,he⟩
    · exact .inr (.inl ⟨ht,he⟩)
    have hd := (spec_degree (q j) x).trans (hhi _ (hq j))
    exact .inr (.inr ⟨j,⟨_,Nat.lt_succ_of_le hd⟩,⟨le_rfl,Polynomial.leadingCoeff_ne_zero.mpr hn⟩,
      t,ht,hz,he⟩)

private lemma reachable (h : Projects D) (hq : ∀ i, D (q i))
    (hlo : ∀ r, r.natDegree ≤ n → D r) (hhi : ∀ r, D r → r.natDegree ≤ n+1)
    (hp : p.natDegree ≤ n+1) (hd : ∀ i, ∃ j, q j = (q i).derivative)
    (hder : ∃ j, q j = p.derivative) (s : ι → SignType) (v : SignType) :
    Semialgebraic (fun x => reaches (fun i => spec (q i) x) s (spec p x) v) := by
  let Q x i := spec (q i) x
  have hD (x : E) (i : ι) : ∃ j, Q x j = (Q x i).derivative := by
    obtain ⟨j,hj⟩ := hd i
    exact ⟨j,by simp only [Q,hj,spec_deriv]⟩
  have hP (x : E) : ∃ j, Q x j = (spec p x).derivative := by
    obtain ⟨j,hj⟩ := hder
    exact ⟨j,by simp only [Q,hj,spec_deriv]⟩
  have ne : Semialgebraic (fun x => (cell (Q x) s false).Nonempty) :=
    h q hq (fun f => ∀ i, f i = s i ∨ (false = true ∧ f i = 0))
  have hc : Semialgebraic (fun x => (spec p x).derivative = 0) :=
    (degree_le p 0).congr (by simp)
  have H := hits h hq hlo hhi hp s
  have Hc : Semialgebraic (fun x => (spec p x).derivative = 0 ∧ reaches (Q x) s (spec p x) v) := by
    apply (hc.both (ne.both (.test (poly_coeff p 0) v))).congr
    intro x
    refine and_congr_right fun hx => ?_
    have hh (t : ℝ) : (spec p x).eval t = (spec p x).coeff 0 := by
      nth_rw 1 [Polynomial.eq_C_of_derivative_eq_zero hx]
      exact Polynomial.eval_C
    simp only [reaches,hh,exists_and_right]
    rfl
  have Hn (a : SignType) (ha : a ≠ 0) :
      Semialgebraic (fun x => (spec p x).derivative ≠ 0 ∧ reaches (Q x) s (spec p x) a) := by
    apply (hc.neg.both (ne.both (H true a))).congr
    exact fun x => and_congr_right fun hx => (reaches_nonzero (hD x) hx (hP x) ha).symm
  have H' : Semialgebraic (fun x => (spec p x).derivative ≠ 0 ∧ reaches (Q x) s (spec p x) v) := by
    rcases eq_or_ne v 0 with rfl | hv
    · apply ((hc.neg.both (H false 0)).either ((Hn (-1) (by decide)).both (Hn 1 (by decide)))).congr
      intro x
      by_cases hx : (spec p x).derivative ≠ 0
      · simp only [ne_eq,hx,not_false_eq_true,true_and,reaches_zero (hD x) hx (hP x),Q]
      · simp [not_not.mp hx]
    exact Hn v hv
  exact (Hc.either H').congr fun _ => by unfold Q; tauto

private lemma step (h : Projects D)
    (hlo : ∀ r, r.natDegree ≤ n → D r) (hhi : ∀ r, D r → r.natDegree ≤ n+1)
    (hp : p.natDegree ≤ n+1) : Projects (fun r => r = p ∨ D r) := by
  classical
  intro ι _ f hf R
  let g : Option ι → Family E := fun i => i.elim p.derivative
    (fun j => if f j = p then p.derivative else f j)
  have hdp : D p.derivative := hlo _ (p.natDegree_derivative_le.trans (by omega))
  have hg (i) : D (g i) := by
    cases i with
    | none => exact hdp
    | some j =>
      change D (if f j = p then p.derivative else f j)
      split
      · exact hdp
      · exact (hf j).resolve_left ‹_›
  let I := Option ι × Fin (n+3)
  let q (i : I) := Polynomial.derivative^[i.2.val] (g i.1)
  have hq (i : I) : D (q i) := by
    have hi := hhi _ (hg i.1)
    by_cases hz : i.2.val = 0
    · simpa only [q,hz,Function.iterate_zero_apply] using hg i.1
    exact hlo _ ((Polynomial.natDegree_iterate_derivative _ _).trans (by omega))
  have hd (i : I) : ∃ j, q j = (q i).derivative := by
    by_cases hj : i.2.val+1 < n+3
    · exact ⟨(i.1,⟨_,hj⟩),Function.iterate_succ_apply' _ _ _⟩
    have hi := hhi _ (hg i.1)
    have he : q i = 0 := Polynomial.iterate_derivative_eq_zero (by omega)
    exact ⟨i,by simp [he]⟩
  have hder : ∃ j, q j = p.derivative := ⟨(none,0),rfl⟩
  let profile (s : I → SignType) (v : SignType) (i : ι) :=
    if f i = p then v else s (some i,0)
  have recover (x : E) (t : ℝ) :
      profile (signs q x t) (sign ((spec p x).eval t)) = signs f x t := by
    funext i
    by_cases hi : f i = p <;> simp [profile,signs,q,g,hi]
  have H (s : I → SignType) (v : SignType) :=
    (Semialgebraic.fixed (R (profile s v))).both (reachable h hq hlo hhi hp hd hder s v)
  apply (Semialgebraic.exists_finite fun s => Semialgebraic.exists_finite (H s)).congr
  intro x
  constructor
  · rintro ⟨s,v,hR,t,⟨ht,hs⟩,he⟩
    have eq : signs q x t = s := funext fun i => (hs i).resolve_right (by simp)
    exact ⟨t,ht,by rwa [← recover x t,he,eq]⟩
  · rintro ⟨t,ht,hR⟩
    exact ⟨signs q x t,sign ((spec p x).eval t),by rwa [recover],t,⟨ht,fun _ => .inl rfl⟩,rfl⟩

private lemma degrees (n : ℕ) : Projects (fun p : Family E => p.natDegree ≤ n) := by
  classical
  induction n with
  | zero =>
    intro ι _ q hq R
    have eq (x : E) (t : ℝ) : signs q x t = signs q x 0 := by
      funext i
      have hd := Nat.eq_zero_of_le_zero ((spec_degree (q i) x).trans (hq i))
      unfold signs
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.eval_C,Polynomial.eval_C]
    have H (s : ι → SignType) := (Semialgebraic.fixed (R s)).both
      (Semialgebraic.forall_finite (fun i => Semialgebraic.test (poly_eval (q i) 0) (s i)))
    apply (Semialgebraic.exists_finite H).congr
    intro x
    constructor
    · rintro ⟨s,hR,hs⟩
      have he : signs q x 0 = s := funext hs
      exact ⟨0,by simp,he.symm ▸ hR⟩
    · rintro ⟨t,_,hR⟩
      exact ⟨signs q x 0,(eq x t) ▸ hR,fun _ => rfl⟩
  | succ n ih =>
    have H (S : Finset (Family E)) (hS : ∀ p ∈ S, p.natDegree ≤ n+1) :
        Projects (fun p => p ∈ S ∨ p.natDegree ≤ n) := by
      induction S using Finset.induction with
      | empty =>
        intro ι _ q hq R
        exact ih q (fun i => (hq i).resolve_left (by simp)) R
      | insert p S _ h =>
        have hh : Projects (fun r => r ∈ S ∨ r.natDegree ≤ n) :=
          h (fun r hr => hS r (Finset.mem_insert_of_mem hr))
        have hi (r : Family E) (hr : r ∈ S ∨ r.natDegree ≤ n) : r.natDegree ≤ n+1 :=
          hr.elim (fun h => hS _ (Finset.mem_insert_of_mem h)) Nat.le_succ_of_le
        intro ι _ q hq R
        refine step hh (fun _ h => .inr h) hi (hS p (Finset.mem_insert_self p S)) q ?_ R
        simpa only [Finset.mem_insert,or_assoc] using hq
    intro ι _ q hq R
    let _ := Fintype.ofFinite ι
    let S := Finset.univ.image q
    have hS (p : Family E) (h : p ∈ S) : p.natDegree ≤ n+1 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hq i
    exact H S hS q (fun i => .inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)) R

lemma project_signs (q : ι → Family E) (R : (ι → SignType) → Prop) :
    Semialgebraic (fun x => ∃ t ∈ Icc (-1 : ℝ) 1, R (signs q x t)) := by
  let _ := Fintype.ofFinite ι
  let n := Finset.univ.sup fun i => (q i).natDegree
  exact degrees n q (fun i => Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_univ i)) R

end Speissegger.Orders.Elimination
