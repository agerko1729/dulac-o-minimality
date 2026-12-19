module

public import SharpLN.TrackJoin
public import SharpLN.CutSwitch

/-!
# The pairing of all regular cone faces

Pair terminal endpoints with their parents. Pair
intermediate endpoints by the involution on cuts.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Track

open Set Function

noncomputable section

variable {I X : Type*} [DecidableEq I] {age : I → ℕ} {H : I → X → ℝ}
  {w z z' : Track age H} {n : ℕ}

def turn (w : Track age H) (i j : Fin w.size) (h : j.val = i.val+1) : Track age H :=
  make (w.word.switch i j h) w.x w.t (w.word.switch_in H i j h w.mem) w.nn

def Turn (w z : Track age H) :=
  ∃ (i j : Fin w.size) (h : j.val = i.val+1), w.t i = 0 ∧ w.turn i j h = z

theorem Turn.symm (hp : Turn w z) : Turn z w := by
  obtain ⟨i,j,h,ht,rfl⟩ := hp
  refine ⟨i,j,h,ht,?_⟩
  have he : ((w.turn i j h).word.switch i j h) = w.word := w.word.switch_twice i j h
  have hm (u : Word age w.size) (hu : w.x ∈ u.closed H) (he : u = w.word) :
      make u w.x w.t hu w.nn = w := by subst u; exact w.make_eq
  exact hm _ _ he

theorem out [Fintype I] (hd : w.depth ≤ 1) {i j : Fin w.size} (hi : w.t i = 0) (hj : w.t j = 0) :
    j = i := by
  by_contra hn
  exact ((w.ray_zero hd hi).1.2.2 _ hn).ne' hj

theorem Turn.unique [Fintype I] (hd : w.depth ≤ 1) (h : Turn w z) (h' : Turn w z') : z = z' := by
  obtain ⟨i,j,h,hi,rfl⟩ := h
  obtain ⟨i',j',h',hi',rfl⟩ := h'
  have := out hd hi hi'
  subst i'
  have : j = j' := Fin.ext (h.trans h'.symm)
  subst j'
  rfl

inductive Pair : Track age H → Track age H → Prop where
  | inside (w : Track age H) (h : w.middle) : Pair w w
  | up {w z : Track age H} : Join w z → Pair w z
  | down {w z : Track age H} : Join z w → Pair w z
  | side {w z : Track age H} : Turn w z → Pair w z

theorem Pair.symm (h : Pair w z) : Pair z w := by
  cases h with
  | inside h => exact .inside _ h
  | up h => exact .down h
  | down h => exact .up h
  | side h => exact .side h.symm

theorem Pair.exists [Fintype I] (hd : w.depth ≤ 1) : ∃ z, Pair w z := by
  rcases w.regular hd with hm | ⟨i,hi⟩ | ⟨j,hj⟩
  · exact ⟨w,.inside _ hm⟩
  · by_cases h : i.val+1 = w.size
    · obtain ⟨z,hz⟩ := Join.down (w := w) ⟨i,h,hi.2.1⟩
      exact ⟨z,.down hz⟩
    · let j : Fin w.size := ⟨i.val+1,by omega⟩
      exact ⟨_,.side ⟨i,j,rfl,hi.2.1,rfl⟩⟩
  · obtain ⟨z,hz⟩ := Join.up hj
    exact ⟨z,.up hz⟩

private theorem middle_up (hm : w.middle) (h : Join w z) : False := by
  obtain ⟨i,hi⟩ := h.lower
  exact hm.1.2 i hi.1 hi.2.1 hi.2.2

private theorem clear_down (hm : w.clear) (h : Join z w) : False := by
  obtain ⟨i,_,hi⟩ := h.upper
  exact (hm i).ne' hi

private theorem clear_turn (hm : w.clear) (h : Turn w z) : False := by
  obtain ⟨i,_,_,hi,_⟩ := h
  exact (hm i).ne' hi

private theorem up_clear [Fintype I] (hd : w.depth ≤ 1) (h : Join w z) : w.clear := by
  obtain ⟨i,hi⟩ := h.lower
  exact (w.cut_zero hd hi).1

private theorem down_turn [Fintype I] (hd : w.depth ≤ 1) (h : Join z w) (h' : Turn w z') : False := by
  obtain ⟨i,ht,hi⟩ := h.upper
  obtain ⟨j,k,hk,hj,_⟩ := h'
  have := out hd hi hj
  omega

theorem Pair.unique [Fintype I] (hd : w.depth ≤ 1) (h : Pair w z) (h' : Pair w z') : z = z' := by
  cases h with
  | inside h =>
    cases h' with
    | inside => rfl
    | up b => exact (middle_up h b).elim
    | down b => exact (clear_down h.2 b).elim
    | side b => exact (clear_turn h.2 b).elim
  | up h =>
    cases h' with
    | inside b => exact (middle_up b h).elim
    | up b => exact Join.up_unique hd h b
    | down b => exact (clear_down (up_clear hd h) b).elim
    | side b => exact (clear_turn (up_clear hd h) b).elim
  | down h =>
    cases h' with
    | inside b => exact (clear_down b.2 h).elim
    | up b => exact (clear_down (up_clear hd b) h).elim
    | down b => exact Join.down_unique h b
    | side b => exact (down_turn hd h b).elim
  | side h =>
    cases h' with
    | inside b => exact (clear_turn b.2 h).elim
    | up b => exact (clear_turn (up_clear hd b) h).elim
    | down b => exact (down_turn hd b h).elim
    | side b => exact Turn.unique hd h b

variable {E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : X → E} {d : Finset I → Finset I → E} {l : E →L[ℝ] ℝ} (a : Arrangement g age H d l)

theorem Join.image (h : Join w z) : a.imagePoint w = a.imagePoint z := by
  cases h with
  | mk v x t hx ht =>
    exact congrArg (g x + ·) (v.parent_rays d t).symm

theorem Pair.image (h : Pair w z) : a.imagePoint w = a.imagePoint z := by
  cases h with
  | inside => rfl
  | up h => exact h.image a
  | down h => exact (h.image a).symm
  | side h =>
    obtain ⟨i,j,h,hi,rfl⟩ := h
    change g w.x + w.word.rays d w.t = g w.x + (w.word.switch i j h).rays d w.t
    apply congrArg (g w.x + ·)
    exact (punctured (fun k hk => by simp only [Word.rays_axis,w.word.switch_ray d i j h k hk]) hi).symm

theorem regular_mates [Fintype I] {y : E} (hy : y ∉ a.exceptions 2) :
    ∃ f : Equiv.Perm (a.imagePoint ⁻¹' {y}), ∀ w, Pair w.val (f w).val := by
  classical
  let T := a.imagePoint ⁻¹' {y}
  have hd (w : T) : w.val.depth ≤ 1 := by
    exact Nat.lt_succ_iff.mp (lt_of_not_ge (fun h => hy ⟨w.val,h,w.prop⟩))
  have h (w : T) : ∃ z : T, Pair w.val z.val := by
    obtain ⟨z,hz⟩ := Pair.exists (hd w)
    exact ⟨⟨z,(hz.image a).symm.trans w.prop⟩,hz⟩
  choose f hf using h
  have hi : Involutive f := fun x => Subtype.ext (Pair.unique (hd (f x)) (hf _) (hf x).symm)
  exact ⟨Equiv.ofBijective f hi.bijective,hf⟩

end

end SharpLN.FiberDescent.Degree.Track
