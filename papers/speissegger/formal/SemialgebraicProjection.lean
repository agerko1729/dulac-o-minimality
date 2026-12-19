module

public import SemialgebraicInduction

/-!
# Tarski–Seidenberg projection over the reals

Parametrize the two closed half-lines by `±(1-t)/t` with `0 < t ≤ 1`.
Clearing a positive denominator preserves the entire sign condition. This
reduces unbounded quantification to compact-interval elimination.
-/

@[expose] public section
noncomputable section

namespace Speissegger.Orders
open Set SignType
set_option autoImplicit false

variable {E : Type} [AddCommGroup E] [Module ℝ E]

namespace Elimination

private def value (x : E) (t : ℝ) : Family E →+* ℝ :=
  Polynomial.eval₂RingHom (atPoint x) t

private lemma value_eq (x : E) (t : ℝ) (p : Family E) : value x t p = (spec p x).eval t :=
  (Polynomial.eval_map _ _).symm

private def lift {f : E → ℝ} (h : Poly f) : Family E := Polynomial.C ⟨f,h⟩

private lemma lift_value {f : E → ℝ} (h : Poly f) (x : E) (t : ℝ) :
    value x t (lift h) = f x := by
  rw [value_eq,spec,lift,Polynomial.map_C,Polynomial.eval_C]
  rfl

private lemma variable_value (x : E) (t : ℝ) : value x t Polynomial.X = t := by
  rw [value_eq,spec,Polynomial.map_X,Polynomial.eval_X]

private def half (c t : ℝ) := c * (1 - t) / t

private lemma clear_denominator (c : ℝ) {f : E × ℝ → ℝ} (h : Poly f) :
    ∃ p q : Family E, ∀ (x : E) (t : ℝ), 0 < t → 0 < value x t q ∧
      value x t p = value x t q * f (x,half c t) := by
  induction h with
  | const a =>
    exact ⟨lift (.const a),1,fun _ _ _ => by simp [lift_value]⟩
  | linear l =>
    let u := l.comp (LinearMap.inl ℝ E ℝ)
    have he (x : E) (y : ℝ) : l (x,y) = u x + y * l (0,1) := by
      rw [show (x,y) = (x,0) + y • ((0,1) : E × ℝ) by simp,map_add,map_smul]
      rfl
    refine ⟨Polynomial.X * lift (.linear u) + (1-Polynomial.X) * lift (.const (c * l (0,1))),
      Polynomial.X,fun x t ht => ?_⟩
    simp only [variable_value,map_add,map_sub,map_mul,map_one,lift_value]
    refine ⟨ht,?_⟩
    rw [he x (half c t),half]
    field_simp
  | add _ _ ih jh =>
    obtain ⟨p,q,hp⟩ := ih
    obtain ⟨r,s,hr⟩ := jh
    refine ⟨p*s+q*r,q*s,fun x t ht => ?_⟩
    obtain ⟨hq,he⟩ := hp x t ht
    obtain ⟨hs,hf⟩ := hr x t ht
    rw [map_add,map_mul,map_mul,map_mul,he,hf]
    exact ⟨mul_pos hq hs,by ring⟩
  | mul _ _ ih jh =>
    obtain ⟨p,q,hp⟩ := ih
    obtain ⟨r,s,hr⟩ := jh
    refine ⟨p*r,q*s,fun x t ht => ?_⟩
    obtain ⟨hq,he⟩ := hp x t ht
    obtain ⟨hs,hf⟩ := hr x t ht
    rw [map_mul,map_mul,he,hf]
    exact ⟨mul_pos hq hs,by ring⟩

private lemma half_signs (c : ℝ) {S : Set (E × ℝ)} (h : Semialgebraic S) :
    ∃ (ι : Type) (_ : Finite ι) (p : ι → Family E) (R : (ι → SignType) → Prop),
      ∀ x t, 0 < t → ((x,half c t) ∈ S ↔ R (signs p x t)) := by
  induction h with
  | test hf v =>
    obtain ⟨p,q,hp⟩ := clear_denominator c hf
    refine ⟨Unit,inferInstance,fun _ => p,fun s => s () = v,fun x t ht => ?_⟩
    obtain ⟨hq,he⟩ := hp x t ht
    simp only [mem_ofPred_eq,signs,← value_eq,he,sign_mul,sign_pos hq,one_mul]
  | neg _ ih =>
    obtain ⟨ι,hi,p,R,hp⟩ := ih
    exact ⟨ι,hi,p,fun s => ¬ R s,fun x t ht => not_congr (hp x t ht)⟩
  | both _ _ ih jh =>
    obtain ⟨ι,hi,p,R,hp⟩ := ih
    obtain ⟨κ,hk,q,T,hq⟩ := jh
    let _ := Fintype.ofFinite ι
    let _ := Fintype.ofFinite κ
    exact ⟨ι ⊕ κ,inferInstance,Sum.elim p q,fun s => R (s ∘ Sum.inl) ∧ T (s ∘ Sum.inr),
      fun x t ht => and_congr (hp x t ht) (hq x t ht)⟩

private lemma project_half (c : ℝ) {S : Set (E × ℝ)} (h : Semialgebraic S) :
    Semialgebraic (fun x => ∃ t ∈ Ioc (0 : ℝ) 1, (x,half c t) ∈ S) := by
  obtain ⟨ι,hi,p,R,hp⟩ := half_signs c h
  let q : Option ι → Family E := fun i => i.elim Polynomial.X p
  have eq (x : E) (t : ℝ) : signs q x t none = 1 ↔ 0 < t := by
    simp [signs,q,spec,sign_eq_one_iff]
  apply (project_signs q (fun s => s none = 1 ∧ R (s ∘ some))).congr
  intro x
  constructor
  · rintro ⟨t,ht,h₀,hR⟩
    have hpos := (eq x t).mp h₀
    exact ⟨t,⟨hpos,ht.2⟩,(hp x t hpos).mpr hR⟩
  · rintro ⟨t,ht,hS⟩
    exact ⟨t,⟨by linarith [ht.1],ht.2⟩,(eq x t).mpr ht.1,(hp x t ht.1).mp hS⟩

private lemma half_cover (y : ℝ) :
    ∃ t ∈ Ioc (0 : ℝ) 1, y = half 1 t ∨ y = half (-1) t := by
  have h : 0 < 1 + |y| := by positivity
  let t := 1 / (1 + |y|)
  have e (c : ℝ) : half c t = c * |y| := by
    unfold half t
    field_simp
    ring
  refine ⟨t,⟨one_div_pos.mpr h,(div_le_one h).mpr (le_add_of_nonneg_right (abs_nonneg y))⟩,?_⟩
  rcases le_total 0 y with hy | hy
  · exact .inl (by simp [e,abs_of_nonneg hy])
  · exact .inr (by simp [e,abs_of_nonpos hy])

end Elimination

open Elimination

/-- Tarski–Seidenberg for the projection that forgets one real coordinate. -/
theorem Semialgebraic.project {S : Set (E × ℝ)} (h : Semialgebraic S) :
    Semialgebraic {x | ∃ t : ℝ, (x,t) ∈ S} := by
  apply ((project_half 1 h).either (project_half (-1) h)).congr
  intro x
  constructor
  · rintro (⟨t,_,ht⟩ | ⟨t,_,ht⟩) <;> exact ⟨_,ht⟩
  · rintro ⟨y,hy⟩
    obtain ⟨t,ht,rfl | rfl⟩ := half_cover y
    · exact .inl ⟨t,ht,hy⟩
    · exact .inr ⟨t,ht,hy⟩

end Speissegger.Orders
