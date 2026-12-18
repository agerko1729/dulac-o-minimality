module

public import AlgebraicRank
public import Orders

@[expose] public section
noncomputable section
open Set Speissegger.Orders
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Field L]

/-- Counting finite fibres up to any fixed number uses ordinary first-order
quantifiers only. Remove one isolated entry at a time. -/
theorem count_named (n : ℕ) :
    ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      (S : Set (A × ℝ)), Defined L S → (∀ a, (fibre S a).Finite) →
      Defined L {a : A | (fibre S a).ncard = n} := by
  induction n with
  | zero =>
    intro A _ _ _ S hs hf
    have h : Defined L {w : A × ℝ | w ∈ S} := hs
    convert h.ex.compl using 1
    ext a
    change (fibre S a).ncard = 0 ↔ ¬ (fibre S a).Nonempty
    rw [ncard_eq_zero (hf a),not_nonempty_iff_eq_empty]
  | succ n ih =>
    intro A _ _ _ S hs hf
    let D := {w : (A × ℝ) × ℝ | (w.1.1,w.2) ∈ S ∧ w.2 ≠ w.1.2}
    let p := Map.var (L := L) (X := (A × ℝ) × ℝ)
    have hd : Defined L D := ((p.fst.fst.pair p.snd).test hs).inter (p.snd.eq p.fst.snd).compl
    have hm : Defined L {w : A × ℝ | w ∈ S ∧ (fibre D w).ncard = n} :=
      hs.inter (ih D hd (fun w => (hf w.1).subset fun _ h => h.1))
    convert hm.ex using 1
    ext a
    change (fibre S a).ncard = n+1 ↔ ∃ t ∈ fibre S a, ((fibre S a) \ {t}).ncard = n
    constructor
    · intro h
      have he : (fibre S a).Nonempty := nonempty_iff_ne_empty.mpr (fun he => by simp [he] at h)
      obtain ⟨t,ht⟩ := he
      exact ⟨t,ht,Nat.add_right_cancel ((ncard_sdiff_singleton_add_one ht (hf a)).trans h)⟩
    rintro ⟨x,hx,he⟩
    rw [← ncard_sdiff_singleton_add_one hx (hf a),he]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {S : Set (A × ℝ)}

theorem sizes_named (hs : Defined L S) (hf : ∀ a, (fibre S a).Finite) (n : ℕ) :
    Defined L {a : A | (fibre S a).ncard = n} := count_named n S hs hf

theorem ranks_named (hs : Defined L S) (hf : ∀ a, (fibre S a).Finite) (n : ℕ) :
    Defined L {w : A × ℝ | rank (fibre S w.1) w.2 = n} := by
  let D := {w : (A × ℝ) × ℝ | (w.1.1,w.2) ∈ S ∧ w.2 < w.1.2}
  let p := Map.var (L := L) (X := (A × ℝ) × ℝ)
  have hd : Defined L D := ((p.fst.fst.pair p.snd).test hs).inter (p.snd.lt p.fst.snd)
  exact sizes_named hd (fun w => (hf w.1).subset fun _ h => h.1) n

theorem row_named (hs : Defined L S) (hf : ∀ a, (fibre S a).Finite) (n : ℕ) :
    Defined L (row S n) := hs.inter (ranks_named hs hf n)

theorem as_function (hs : Defined L S) (hf : ∀ a, (fibre S a).Subsingleton) :
    ∃ f : A → ℝ, Map L f ∧ ∀ a x, (a,x) ∈ S → f a = x := by
  classical
  let f := fun a => if h : ∃ x, (a,x) ∈ S then h.choose else 0
  have h (a x) (hx : (a,x) ∈ S) : f a = x := by
    have he : ∃ x, (a,x) ∈ S := ⟨x,hx⟩
    rw [show f a = he.choose from dite_eq_left he]
    exact hf a he.choose_spec hx
  refine ⟨f,Map.of_relation ?_,h⟩
  have he : {z : A × ℝ | f z.1 = z.2} = S ∪ {w : A × ℝ | (¬∃ x, (w.1,x) ∈ S) ∧ w.2 = 0} := by
    ext ⟨a,x⟩
    simp only [mem_union,mem_ofPred_eq]
    constructor
    · rintro rfl
      by_cases ha : ∃ x, (a,x) ∈ S
      · exact .inl (show (a,f a) ∈ S from (h _ _ ha.choose_spec).symm ▸ ha.choose_spec)
      exact .inr ⟨ha,dite_eq_right ha⟩
    rintro (hx | ⟨ha,rfl⟩)
    · exact h _ _ hx
    exact dite_eq_right ha
  rw [he]
  let p := Map.var (L := L) (X := A × ℝ)
  have hS : Defined L {w : A × ℝ | w ∈ S} := hs
  exact hs.union ((p.fst.test hS.ex).compl.inter (p.snd.test .origin))

end Speissegger.AlgebraicSections

