module

public import DulacOmin.ReturnDefinable

@[expose] public section

/-!
# Passages inside domains with few transverse crossings

A first hit uses a smaller allowed interior, obtained by removing the
target section. Endpoint membership is imposed separately.
-/

noncomputable section
open Set Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
namespace DulacOmin.Returns

variable {X : Plane → Plane} {K G S : Set Plane} {γ : ℝ → Plane} {x y : Plane} {t : ℝ}

theorem Segment.in_domain (h : Segment X K γ 0 t) (hk : K ⊆ G) (h₀ : γ 0 ∈ G) (h₁ : γ t ∈ G) :
    ∀ s ∈ Icc 0 t, HasDerivAt γ (X (γ s)) s ∧ γ s ∈ Cone.regular X G := by
  intro s hs
  refine ⟨h.deriv _ hs,?_,h.regular _ hs⟩
  rcases hs.1.eq_or_lt with rfl | hl
  · exact h₀
  rcases hs.2.eq_or_lt with rfl | hr
  · exact h₁
  exact hk (h.inside _ ⟨hl,hr⟩)

theorem reach_iff : Runs X (Cone.regular X G) x y ↔ x ∈ G ∧ y ∈ G ∧ Travel X G x y := by
  constructor
  · rintro ⟨t,γ,ht,rfl,rfl,h⟩
    exact ⟨(h _ (left_mem_Icc.mpr ht.le)).2.1,(h _ (right_mem_Icc.mpr ht.le)).2.1,
      t,γ,⟨ht,fun _ hs => (h _ hs).1,fun _ hs => (h _ hs).2.2,
        fun _ hs => (h _ (Ioo_subset_Icc_self hs)).2.1⟩,rfl,rfl⟩
  rintro ⟨hx,hy,t,γ,h,rfl,rfl⟩
  exact ⟨t,γ,h.lt,rfl,rfl,h.in_domain Subset.rfl hx hy⟩

theorem hits_iff : Cone.FirstHit X (Cone.regular X G) S x y ↔
    y ∈ S ∧ x ∈ G ∧ y ∈ G ∧ Travel X (G \ S) x y := by
  constructor
  · rintro ⟨hs,t,γ,ht,rfl,rfl,h,hk⟩
    exact ⟨hs,(h _ (left_mem_Icc.mpr ht.le)).2.1,(h _ (right_mem_Icc.mpr ht.le)).2.1,
      t,γ,⟨ht,fun _ hu => (h _ hu).1,fun _ hu => (h _ hu).2.2,
        fun _ hu => ⟨(h _ (Ioo_subset_Icc_self hu)).2.1,hk _ hu⟩⟩,rfl,rfl⟩
  rintro ⟨hs,hx,hy,t,γ,h,rfl,rfl⟩
  exact ⟨hs,t,γ,h.lt,rfl,rfl,h.in_domain (fun _ hz => hz.1) hx hy,fun _ hu => (h.inside _ hu).2⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {T : Set Atom} {d : ℕ} {D H W : Set (A × Plane)}

theorem domain_marks (hm : SquarePassage T) (hbound : PlanarBound T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V) (hd : Definable T D)
    (hf : ∀ a, FewCrossings (fun z => V (a,z)) (sliceAt D a)) (hh : Definable T H) (hsub : H ⊆ D) :
    Definable T (markedReturns V D H) := by
  obtain ⟨n,hn⟩ := depth_in_domain hbound hp hv hd hf
  exact marks_definable_of_depth hm hp hv hd hh n fun a => hn a _ (fun _ hx => hsub hx)

theorem domain_reach (hm : SquarePassage T) (hbound : PlanarBound T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V) (hd : Definable T D)
    (hf : ∀ a, FewCrossings (fun z => V (a,z)) (sliceAt D a)) :
    Definable T (Cone.reach V D) := by
  have he : Cone.reach V D = returns V D D := Set.ext fun ⟨a,x,y⟩ =>
    reach_iff (X := fun z => V (a,z)) (G := sliceAt D a) (x := x) (y := y)
  rw [he]
  exact returns_definable_of_marks (domain_marks hm hbound hp hv hd hf hd Subset.rfl)

theorem domain_hits (hm : SquarePassage T) (hbound : PlanarBound T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V) (hd : Definable T D)
    (hf : ∀ a, FewCrossings (fun z => V (a,z)) (sliceAt D a)) (hw : Definable T W) :
    Definable T (Cone.hits V D W) := by
  have he : Cone.hits V D W = {w | (w.1,w.2.2) ∈ W} ∩ returns V D (D \ W) :=
    Set.ext fun ⟨a,x,y⟩ =>
      hits_iff (X := fun z => V (a,z)) (G := sliceAt D a) (S := sliceAt W a) (x := x) (y := y)
  rw [he]
  let p := DefMap.var (T := T) (X := A × Ends)
  exact ((p.fst.pair p.snd.snd).test hw).inter
    (returns_definable_of_marks (domain_marks hm hbound hp hv hd hf (hd.inter hw.compl)
      (fun _ hx => hx.1)))

end DulacOmin.Returns
