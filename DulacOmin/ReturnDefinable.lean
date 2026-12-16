module

public import DulacOmin.ReturnBounds
public import DulacOmin.FamiliesScale

@[expose] public section

/-!
# Definability of first returns and their marked arcs

The section is only required to be preconnected. The allowed interior
can be any disjoint definable set. The endpoints are included among
the possible marks. Neither bounded travel time nor bounded orbit size
is assumed.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge

namespace DulacOmin.Returns

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {T : Set Atom} {d : ℕ} {H W : Set (A × Plane)}

theorem plane_eq {f g : A → Plane} (hf : DefMap T univ f) (hg : DefMap T univ g) :
    Definable T {x | f x = g x} := by
  simpa only [mem_singleton_iff, sub_eq_zero] using (hf.sub hg).test Definable.origin

def chains (V : A × Plane → Plane) (H : Set (A × Plane)) (n : ℕ) : Set (A × Ends) :=
  {w | Chain (fun b => V (w.1,b)) (sliceAt H w.1) n w.2.1 w.2.2}

def joints (V : A × Plane → Plane) (H : Set (A × Plane)) (n : ℕ) : Set ((A × Ends) × Plane) :=
  {w | (w.1.1,w.2) ∈ H ∧ (w.1.1,w.1.2.1,w.2) ∈ chains V H n ∧
    (w.1.1,w.2,w.1.2.2) ∈ chains V H n}

theorem joints_definable {n : ℕ} (hh : Definable T H) (hc : Definable T (chains V H n)) :
    Definable T (joints V H n) := by
  let p := DefMap.var (T := T) (X := (A × Ends) × Plane)
  exact ((p.fst.fst.pair p.snd).test hh).inter
    (((p.fst.fst.pair (p.fst.snd.fst.pair p.snd)).test hc).inter
    ((p.fst.fst.pair (p.snd.pair p.fst.snd.snd)).test hc))

theorem chains_definable (hm : SquarePassage T) (hp : PolynomialFamily d V)
    (hv : DefMap T univ V) (hh : Definable T H) (n : ℕ) : Definable T (chains V H n) := by
  induction n with
  | zero =>
    let V' := fun w : (A × Ends) × Plane => V (w.1.1,w.2)
    let H' := {w : (A × Ends) × Plane | (w.1.1,w.2) ∈ H ∨ w.2 = w.1.2.1 ∨ w.2 = w.1.2.2}
    let p := DefMap.var (T := T) (X := (A × Ends) × Plane)
    let q := DefMap.var (T := T) (X := A × Ends)
    have hp' : PolynomialFamily d V' := fun a => hp a.1
    have hv' : DefMap T univ V' := (p.fst.fst.pair p.snd).map hv
    have hh' : Definable T H' := ((p.fst.fst.pair p.snd).test hh).union
      ((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd))
    let M := fun i => {w : A × Ends | (w,w.2) ∈ Cone.mono V' H' (Geometry.axis i)}
    have he : chains V H 0 = M true ∪ M false := by
      ext w
      constructor
      · rintro ⟨_ | _, h⟩
        · exact .inr h
        · exact .inl h
      rintro (h | h)
      · exact ⟨true,h⟩
      exact ⟨false,h⟩
    rw [he]
    exact ((q.pair q.snd).test (hm.monoX hp' hv' hh')).union
      ((q.pair q.snd).test (hm.monoY hp' hv' hh'))
  | succ n ih =>
    exact ih.union (joints_definable hh ih).ex

theorem marked_iff {X : Plane → Plane} {K : Set Plane} {x y z : Plane} {n : ℕ}
    (h : ∀ γ t, Segment X K γ 0 t → γ 0 = x → γ t = y → Bounded X K γ t n) :
    Marked X K x y z ↔ ((z = x ∨ z = y) ∧ Chain X K n x y) ∨
      (z ∈ K ∧ Chain X K n x z ∧ Chain X K n z y) := by
  constructor
  · rintro ⟨t,γ,hs,rfl,rfl,s,⟨h₀,h₁⟩,rfl⟩
    have hb := h γ t hs rfl rfl
    have hxy := hb 0 t le_rfl hs.lt le_rfl
    rcases h₀.eq_or_lt with he | hl
    · exact .inl ⟨.inl (congrArg γ he.symm),hxy⟩
    rcases h₁.eq_or_lt with he | hr
    · exact .inl ⟨.inr (congrArg γ he),hxy⟩
    exact .inr ⟨hs.inside _ ⟨hl,hr⟩,hb 0 s le_rfl hl hr.le,hb s t hl.le hr le_rfl⟩
  rintro (⟨rfl | rfl, hc⟩ | ⟨hz,hc,hk⟩)
  · exact hc.travel.first
  · exact hc.travel.last
  exact hc.travel.paste hk.travel hz

def markedReturns (V : A × Plane → Plane) (W H : Set (A × Plane)) : Set ((A × Ends) × Plane) :=
  {w | (w.1.1,w.1.2.1) ∈ W ∧ (w.1.1,w.1.2.2) ∈ W ∧
    Marked (fun b => V (w.1.1,b)) (sliceAt H w.1.1) w.1.2.1 w.1.2.2 w.2}

def returns (V : A × Plane → Plane) (W H : Set (A × Plane)) : Set (A × Ends) :=
  {w | (w.1,w.2.1) ∈ W ∧ (w.1,w.2.2) ∈ W ∧
    Travel (fun b => V (w.1,b)) (sliceAt H w.1) w.2.1 w.2.2}

theorem marks_definable_of_depth (hm : SquarePassage T) (hp : PolynomialFamily d V)
    (hv : DefMap T univ V) (hw : Definable T W) (hh : Definable T H) (n : ℕ)
    (hb : ∀ a γ t, Segment (fun z => V (a,z)) (sliceAt H a) γ 0 t →
      γ 0 ∈ sliceAt W a → γ t ∈ sliceAt W a → Bounded (fun z => V (a,z)) (sliceAt H a) γ t n) :
    Definable T (markedReturns V W H) := by
  have hc := chains_definable hm hp hv hh n
  let p := DefMap.var (T := T) (X := (A × Ends) × Plane)
  have he : markedReturns V W H = {w | (w.1.1,w.1.2.1) ∈ W ∧ (w.1.1,w.1.2.2) ∈ W ∧
      (((w.2 = w.1.2.1 ∨ w.2 = w.1.2.2) ∧ w.1 ∈ chains V H n) ∨ w ∈ joints V H n)} := by
    refine Set.ext fun ⟨⟨a,x,y⟩,z⟩ => and_congr_right fun hx => and_congr_right fun hy => ?_
    exact marked_iff (fun γ t hs h₀ h₁ => hb a γ t hs (h₀.symm ▸ hx) (h₁.symm ▸ hy))
  rw [he]
  exact ((p.fst.fst.pair p.fst.snd.fst).test hw).inter
    (((p.fst.fst.pair p.fst.snd.snd).test hw).inter
    ((((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd)).inter
    (p.fst.test hc)).union (joints_definable hh hc)))

theorem returns_definable_of_marks (hm : Definable T (markedReturns V W H)) :
    Definable T (returns V W H) := by
  have he : returns V W H = {w | (w,w.2.1) ∈ markedReturns V W H} :=
    Set.ext fun _ => and_congr_right fun _ => and_congr_right fun _ => ⟨Travel.first,Marked.travel⟩
  rw [he]
  let p := DefMap.var (T := T) (X := A × Ends)
  exact (p.pair p.snd.fst).test hm

theorem marks_definable (hm : SquarePassage T) (hbound : PlanarBound T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V) (hw : Definable T W) (hh : Definable T H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable T (markedReturns V W H) := by
  obtain ⟨n,hn⟩ := family_depth hbound hp hv hw hc
  exact marks_definable_of_depth hm hp hv hw hh n fun a => hn a _ (hd a)

theorem returns_definable (hm : SquarePassage T) (hbound : PlanarBound T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V) (hw : Definable T W) (hh : Definable T H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable T (returns V W H) :=
  returns_definable_of_marks (marks_definable hm hbound hp hv hw hh hc hd)

end DulacOmin.Returns
