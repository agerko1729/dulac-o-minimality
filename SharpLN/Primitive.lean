module

public import SharpLN.PresentationComponents

@[expose] public section

/-!
# Compact presentations by projected components (§7.1)

The assignment `A` specifies the costs of whole sources, such as
intersections of compact base sets with blocks of graphs. No bound
on the components of these sources is implicit in the definition.
A term selects a single component and projects it. Its cost includes
the arity of the source. The degree of a union is the sum of positive
degrees. Repeated identical terms can be discarded.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {n m F D : ℕ} {A : Assignment}

abbrev Compact (n : ℕ) := Compacts (RealSpace n)

def project (e : Fin n ↪ Fin m) (x : RealSpace m) : RealSpace n := x ∘ e

theorem continuous_project (e : Fin n ↪ Fin m) : Continuous (project e) :=
  continuous_pi fun j => continuous_apply (e j)

def projected (e : Fin n ↪ Fin m) (S : Compact m) (x : (S : Set (RealSpace m))) :
    Compact n := by
  have : CompactSpace (S : Set (RealSpace m)) := isCompact_iff_compactSpace.mp S.isCompact
  exact ⟨project e '' (Subtype.val '' connectedComponent x),
    (isClosed_connectedComponent.isCompact.image continuous_subtype_val).image (continuous_project e)⟩

theorem coe_projected (e : Fin n ↪ Fin m) (S : Compact m) (x : (S : Set (RealSpace m))) :
    (projected e S x : Set (RealSpace n)) = project e '' connectedComponentIn (S : Set (RealSpace m)) x := by
  rw [connectedComponentIn_eq_image x.property]
  rfl

/-- Cost of a projection of one connected component of a compact source. -/
def Term (A : Assignment) (K : Compact n) (F d : ℕ) : Prop :=
  0 < d ∧ ∃ m ≤ F, ∃ (S : Compact m) (G c : ℕ), G ≤ F ∧ c ≤ d ∧
    A m (S : Set (RealSpace m)) G c ∧ ∃ (e : Fin n ↪ Fin m) (x : (S : Set (RealSpace m))),
      projected e S x = K

theorem Term.preconnected {K : Compact n} (h : Term A K F D) :
    IsPreconnected (K : Set (RealSpace n)) := by
  obtain ⟨_, m, _, S, _, _, _, _, _, e, x, rfl⟩ := h
  rw [coe_projected]
  exact isPreconnected_connectedComponentIn.image _ (continuous_project e).continuousOn

theorem Term.mono {K : Compact n} {G c : ℕ} (h : Term A K F D) (hf : F ≤ G) (hd : D ≤ c) :
    Term A K G c := by
  obtain ⟨hp, m, hm, S, g, d, hg, hd', hs, ht⟩ := h
  exact ⟨hp.trans_le hd, m, hm.trans hf, S, g, d, hg.trans hf, hd'.trans hd, hs, ht⟩

/-- Empty unions have minimum degree one. -/
def primitive (A : Assignment) (n F D : ℕ) : Set (Compact n) :=
  {K | n ≤ F ∧ 0 < D ∧ ∃ s : Finset (Compact n × ℕ),
    (∀ t ∈ s, Term A t.1 F t.2) ∧ (∑ t ∈ s, t.2) ≤ D ∧ s.sup Prod.fst = K}

/-- The family of compact limits at uniform costs. -/
def family (A : Assignment) (n F D : ℕ) : Set (Compact n) :=
  closure (primitive A n F D)

theorem family_closed : IsClosed (family A n F D) := isClosed_closure

theorem primitive_mono {G c : ℕ} (hf : F ≤ G) (hd : D ≤ c) :
    primitive A n F D ⊆ primitive A n G c := by
  rintro K ⟨hn, hp, s, hs, hc, he⟩
  exact ⟨hn.trans hf, hp.trans_le hd, s, fun t ht => (hs t ht).mono hf le_rfl, hc.trans hd, he⟩

theorem family_mono {G c : ℕ} (hf : F ≤ G) (hd : D ≤ c) :
    family A n F D ⊆ family A n G c :=
  closure_mono (primitive_mono hf hd)

theorem primitive_size (s : Finset (Compact n × ℕ)) (h : ∀ t ∈ s, Term A t.1 F t.2)
    (hs : (∑ t ∈ s, t.2) ≤ D) : s.card ≤ D := by
  have hh : (∑ _t ∈ s, 1) ≤ ∑ t ∈ s, t.2 := Finset.sum_le_sum fun t ht => (h t ht).1
  simpa using hh.trans hs

theorem mem_union {α : Type*} (s : Finset α) (p : α → Compact n) (x : RealSpace n) :
    x ∈ (↑(s.sup p) : Set (RealSpace n)) ↔ ∃ i ∈ s, x ∈ (p i : Set (RealSpace n)) := by
  simp [Compacts.coe_finset_sup, Finset.sup_eq_iSup]

theorem primitive_terms {K : Compact n} (h : K ∈ primitive A n F D) :
    HasTerms (primitive A n F D) D K := by
  classical
  obtain ⟨hn, hp, s, hs, hc, rfl⟩ := h
  have he : Fintype.card s ≤ D := by simpa using primitive_size s hs hc
  let e := Fintype.equivFin s
  let q (i : Fin D) := if hi : i.val < Fintype.card s then (e.symm ⟨i.val, hi⟩).val.1 else ⊥
  have hr (t : s) : q (Fin.castLE he (e t)) = t.val.1 := by
    simp only [q, Fin.val_castLE, (e t).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  let keep (v : Finset (Fin D)) := s.filter (fun t => ∃ i ∈ v, q i = t.1)
  have eqn (v : Finset (Fin D)) : (keep v).sup Prod.fst = v.sup q := by
    apply SetLike.ext
    intro x
    change x ∈ (↑((keep v).sup Prod.fst) : Set (RealSpace n)) ↔ x ∈ (↑(v.sup q) : Set (RealSpace n))
    rw [mem_union, mem_parts]
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨_, i, hi, hi'⟩ := Finset.mem_filter.mp ht
      exact ⟨i, hi, hi' ▸ hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases hl : i.val < Fintype.card s
      · let t := e.symm ⟨i.val, hl⟩
        have hq : q i = t.val.1 := dite_eq_left hl
        exact ⟨t.val, Finset.mem_filter.mpr ⟨t.property, i, hi, hq⟩, hq ▸ hx⟩
      · have hq : q i = ⊥ := dite_eq_right hl
        rw [hq] at hx
        exact hx.elim
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [← eqn]
    have : keep Finset.univ = s := by
      ext t
      simp only [keep, Finset.mem_filter, and_iff_left_iff_imp]
      intro ht
      exact ⟨_, Finset.mem_univ _, hr ⟨t, ht⟩⟩
    rw [this]
  · intro i
    unfold q
    split_ifs with hi
    · exact (hs _ (e.symm ⟨i.val, hi⟩).property).preconnected
    · exact isPreconnected_empty
  · intro v
    have hv : keep v ⊆ s := Finset.filter_subset _ _
    exact ⟨hn, hp, keep v, fun t ht => hs t (hv ht),
      (Finset.sum_le_sum_of_subset hv).trans hc, eqn v⟩

theorem family_components {K : Compact n} (h : K ∈ family A n F D) :
    b₀ (K : Set (RealSpace n)) ≤ D :=
  limit_components (fun _ hh => primitive_terms hh) h

theorem family_select {K : Compact n} (h : K ∈ family A n F D)
    {Y : Set (RealSpace n)} (hY : Y ⊆ (K : Set (RealSpace n)))
    (hsat : ∀ x ∈ Y, connectedComponentIn (K : Set (RealSpace n)) x ⊆ Y) :
    ∃ L ∈ family A n F D, (L : Set (RealSpace n)) = Y :=
  select_limit (fun _ hh => primitive_terms hh) h hY hsat

theorem primitive_empty (hn : n ≤ F) (hd : 0 < D) : ⊥ ∈ primitive A n F D :=
  ⟨hn, hd, ∅, by simp, by simp, by simp⟩

theorem Term.primitive {K : Compact n} (h : Term A K F D) (hn : n ≤ F) :
    K ∈ primitive A n F D :=
  ⟨hn, h.1, {(K, D)}, by simpa, by simp, by simp⟩

theorem primitive_sup {K L : Compact n} {c : ℕ} (hK : K ∈ primitive A n F D)
    (hL : L ∈ primitive A n F c) : K ⊔ L ∈ primitive A n F (D+c) := by
  classical
  obtain ⟨hn, hd, s, hs, hsd, rfl⟩ := hK
  obtain ⟨_, _, t, ht, htd, rfl⟩ := hL
  refine ⟨hn, by omega, s ∪ t, ?_, ?_, Finset.sup_union⟩
  · intro z hz
    exact (Finset.mem_union.mp hz).elim (hs z) (ht z)
  · have he : (∑ z ∈ s ∪ t, z.2) + (∑ z ∈ s ∩ t, z.2) =
        (∑ z ∈ s, z.2) + (∑ z ∈ t, z.2) := Finset.sum_union_inter
    omega

theorem primitive_unions {α : Type*} (hn : n ≤ F) (s : Finset α) (q : α → Compact n)
    (h : ∀ i ∈ s, q i ∈ primitive A n F D) :
    s.sup q ∈ primitive A n F (s.card * D + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using primitive_empty (A := A) hn (by decide : 0 < 1)
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hh := primitive_sup (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    simpa [add_assoc, add_left_comm, add_comm] using hh

theorem family_sup {K L : Compact n} {c : ℕ} (hK : K ∈ family A n F D)
    (hL : L ∈ family A n F c) : K ⊔ L ∈ family A n F (D+c) := by
  have hp : (K, L) ∈ closure (primitive A n F D ×ˢ primitive A n F c) := by
    rw [closure_prod_eq]
    exact ⟨hK, hL⟩
  have hm : MapsTo (fun z : Compact n × Compact n => z.1 ⊔ z.2)
      (primitive A n F D ×ˢ primitive A n F c) (primitive A n F (D+c)) :=
    fun _ hz => primitive_sup hz.1 hz.2
  exact hm.closure (continuous_fst.sup continuous_snd) hp

end

end SharpLN.Presentation
