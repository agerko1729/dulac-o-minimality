module

public import SharpLN.TrackDepth
public import SharpLN.CutChildren

/-!
# Incidence at the last ray
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Track

open Set Function

noncomputable section

variable {I X : Type*} [DecidableEq I] {age : I → ℕ} {H : I → X → ℝ}
  {w z z' : Track age H} {n : ℕ}

theorem make_eq (w : Track age H) : make w.word w.x w.t w.mem w.nn = w := by
  rcases w with ⟨⟨n,u⟩,⟨⟨x,t⟩,h⟩⟩; rfl

theorem make_inj {u v : Word age n} {x y : X} {t s : Params n}
    {hx : x ∈ u.closed H} {hy : y ∈ v.closed H} {ht : 0 ≤ t} {hs : 0 ≤ s}
    (h : make u x t hx ht = make v y s hy hs) : u = v ∧ x = y ∧ t = s := by
  have he : (⟨n,u⟩ : Index age) = ⟨n,v⟩ := congrArg Sigma.fst h
  have hu : u = v := eq_of_heq (Sigma.mk.inj he).2
  subst v
  have h' : (⟨(x,t),hx,ht⟩ : u.domain H) = ⟨(y,s),hy,hs⟩ := eq_of_heq (Sigma.mk.inj h).2
  exact ⟨rfl,Prod.mk.inj (congrArg Subtype.val h')⟩

theorem snoc_nn {t : Params n} (ht : 0 ≤ t) : (0 : Params (n+1)) ≤ Fin.snoc t 0 := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simpa using ht j

variable (v : Word age (n+1)) (x : X) (t : Params n) (hx : x ∈ v.closed H) (ht : 0 ≤ t)

def lower := make v.parent x t (v.take_closed H (Nat.le_succ n) hx) ht
def upper := make v x (Fin.snoc t 0) hx (snoc_nn ht)

theorem lower_extra : (lower v x t hx ht).extra v.endCut :=
  ⟨v.born (Fin.last n),v.end_not,(v.signed_zero H _ _).mp (congrFun hx.1 _)⟩

def tip (w : Track age H) := ∃ i, i.val + 1 = w.size ∧ w.t i = 0

theorem upper_tip : (upper v x t hx ht).tip :=
  ⟨Fin.last n,rfl,Fin.snoc_last (α := fun _ => ℝ) 0 t⟩

inductive Join : Track age H → Track age H → Prop where
  | mk {n : ℕ} (v : Word age (n+1)) (x : X) (t : Params n) (hx : x ∈ v.closed H) (ht : 0 ≤ t) :
      Join (lower v x t hx ht) (upper v x t hx ht)

namespace Join

theorem upper {w z : Track age H} (h : Join w z) : z.tip := by
  cases h; exact upper_tip _ _ _ _ _

theorem lower {w z : Track age H} (h : Join w z) : ∃ i, w.extra i := by
  cases h; exact ⟨_,lower_extra _ _ _ _ _⟩

theorem rep (h : Join w z) :
    ∃ (n : ℕ) (v : Word age (n+1)) (x : X) (t : Params n) (hx : x ∈ v.closed H) (ht : 0 ≤ t),
      Track.lower v x t hx ht = w ∧ Track.upper v x t hx ht = z := by
  cases h
  exact ⟨_,_,_,_,_,_,rfl,rfl⟩

theorem down_unique {z' : Track age H} (h : Join z w) (h' : Join z' w) : z = z' := by
  obtain ⟨n,v,x,t,hx,ht,rfl,hw⟩ := h.rep
  obtain ⟨n',v',x',t',hx',ht',rfl,hw'⟩ := h'.rep
  have he := hw.trans hw'.symm
  have hn : n = n' := Nat.succ.inj (congrArg size he)
  subst n'
  obtain ⟨rfl,rfl,hee⟩ := make_inj he
  have : t = t' := by simpa using congrArg Fin.init hee
  subst t'
  rfl

theorem up_unique [Fintype I] (hd : w.depth ≤ 1) (h : Join w z) (h' : Join w z') : z = z' := by
  obtain ⟨n,v,x,t,hx,ht,hw,rfl⟩ := h.rep
  obtain ⟨n',v',x',t',hx',ht',hw',rfl⟩ := h'.rep
  have he := hw.trans hw'.symm
  have hn : n = n' := congrArg size he
  subst n'
  obtain ⟨hp,rfl,rfl⟩ := make_inj he
  have hx₁ := hw ▸ lower_extra v x t hx ht
  have hx₂ := hw' ▸ lower_extra v' x t hx' ht'
  have hc : v'.endCut = v.endCut := (w.cut_zero hd hx₁).2 _ hx₂.2.1 hx₂.2.2
  have hy := w.young hd hx₁
  rw [← hw] at hy
  have he : v = v' := Word.child_unique H x hp hc.symm hx hx' hy
  subst v'
  rfl

theorem up [Fintype I] {i : I} (h : w.extra i) : ∃ z, Join w z := by
  obtain ⟨v,hv,_,hx⟩ := w.word.exists_child H w.x w.mem i h.1 h.2.1 h.2.2
  have hh : Track.lower v w.x w.t hx w.nn = w := by
    unfold Track.lower
    simp only [hv,make_eq]
  exact ⟨_,hh ▸ mk v w.x w.t hx w.nn⟩

theorem down (h : w.tip) : ∃ z, Join z w := by
  rcases w with ⟨⟨n,u⟩,⟨⟨x,t⟩,hx,ht⟩⟩
  change ∃ i : Fin n, i.val+1 = n ∧ t i = 0 at h
  obtain ⟨i,he,hz⟩ := h
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hi : i = Fin.last n := Fin.ext (by simpa using Nat.succ.inj he)
    rw [hi] at hz
    have hinit : 0 ≤ Fin.init t := fun j => ht j.castSucc
    have hm := mk u x (Fin.init t) hx hinit
    have heq : Fin.snoc (Fin.init t) 0 = t := by simpa only [hz] using Fin.snoc_init_self t
    simp only [Track.upper,heq] at hm
    exact ⟨_,hm⟩

end Join

end

end SharpLN.FiberDescent.Degree.Track
