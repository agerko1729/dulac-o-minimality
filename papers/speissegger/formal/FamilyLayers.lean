module

public import FamilyTests
public import UniformQuestion
public import StrataPartition

/-! # Joint descriptions of the cells over open base intervals -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question Orders
open FamilyQuestion (fibre)
open AlgebraicSections (band cuts rank)

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {n b : ℕ} {E : Set (A × ℝ)} {F : Fin n → A × ℝ → ℝ}


theorem gap_index {D I : Set ℝ} (hf : D.Finite) (hb : D.ncard ≤ b)
    (h : I ∈ intervals D) : ∃ i : Fin (b+1), band Dᶜ i = I := by
  obtain ⟨⟨x,hx⟩,i,rfl⟩ := h
  have hl : i ≤ D.ncard := hx.2 ▸ ncard_le_ncard (inter_subset_left.trans (cut_subset D)) hf
  exact ⟨⟨i,Nat.lt_succ_of_le (hl.trans hb)⟩,rfl⟩

def gap (E : Set (A × ℝ)) (i : ℕ) := family fun a => band (fibre E a)ᶜ i

theorem gap_named (h : Defined L E) (hf : ∀ a, (fibre E a).Finite) (i : ℕ) :
    Defined L (gap E i) :=
  AlgebraicSections.band_named h.compl (fun a => (hf a).subset (cut_subset _)) i

abbrev Pattern (n : ℕ) := Set (Fin n) × Set (Fin n)

def pattern (f : Fin n → Height) (p : Plane) : Pattern n :=
  ({i | f i p.1 < p.2}, {i | p.2 < f i p.1})

theorem pattern_eq (f : Fin n → Height) (p q : Plane) :
    pattern f p = pattern f q ↔ Match (range f) p q := by
  constructor
  · rintro h _ ⟨i,rfl⟩
    exact ⟨Set.ext_iff.mp (congrArg Prod.fst h) i,Set.ext_iff.mp (congrArg Prod.snd h) i⟩
  intro h
  exact Prod.ext (Set.ext fun i => (h _ (mem_range_self i)).1)
    (Set.ext fun i => (h _ (mem_range_self i)).2)

theorem pattern_named (hf : ∀ i, Orders.Map L (F i)) (s : Pattern n) :
    Defined L {w : A × Plane | s = pattern (atHeights F w.1) w.2} := by
  have h {U : Set (A × Plane)} (hu : Defined L U) (P : Prop) :
      Defined L {w | P ↔ w ∈ U} := by
    by_cases hp : P
    · simpa only [hp,true_iff,ofPred_mem_eq] using hu
    simpa only [hp,false_iff] using (show Defined L {w | w ∉ U} from hu.compl)
  let p := Orders.Map.var (L := L) (X := A × Plane)
  have he : {w : A × Plane | s = pattern (atHeights F w.1) w.2} =
      ⋂ i, {w | i ∈ s.1 ↔ F i (w.1,w.2.1) < w.2.2} ∩
        {w | i ∈ s.2 ↔ w.2.2 < F i (w.1,w.2.1)} := by
    ext w
    simp only [mem_iInter,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun e i => ⟨Set.ext_iff.mp (congrArg Prod.fst e) i,
      Set.ext_iff.mp (congrArg Prod.snd e) i⟩,
      fun k => Prod.ext (Set.ext fun i => (k i).1) (Set.ext fun i => (k i).2)⟩
  rw [he]
  refine .finite_iInter fun i => ?_
  let t := (p.fst.pair p.snd.fst).map (hf i)
  exact (h (t.lt p.snd.snd) _).inter (h (p.snd.snd.lt t) _)

abbrev LayerIndex (n b : ℕ) := Fin (b+1) × Pattern n

def layer (E : Set (A × ℝ)) (F : Fin n → A × ℝ → ℝ) (j : LayerIndex n b) :=
  {w : A × Plane | (w.1,w.2.1) ∈ gap E j.1 ∧ j.2 = pattern (atHeights F w.1) w.2}

theorem layer_named (he : Defined L E) (h : ∀ a, (fibre E a).Finite)
    (hf : ∀ i, Orders.Map L (F i)) (j : LayerIndex n b) :
    Defined L (layer E F j) := by
  let p := Orders.Map.var (L := L) (X := A × Plane)
  exact ((p.fst.pair p.snd.fst).test (gap_named he h _)).inter (pattern_named hf _)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem layer_eq {a : A} (hf : (fibre E a).Finite) (hb : (fibre E a).ncard ≤ b) :
    cells (layer (b := b) E F) a = layers (fibre E a) (heights F a) := by
  have he (i : Fin (b+1)) (p : Plane) :
      fibre (layer E F (i,pattern (atHeights F a) p)) a =
        tile (band (fibre E a)ᶜ i) (heights F a) p :=
    Set.ext fun q => and_congr_right fun _ => pattern_eq _ p q
  ext H
  constructor
  · rintro ⟨⟨p,hp⟩,⟨i,s⟩,rfl⟩
    obtain ⟨hx,hp⟩ := hp
    change s = pattern (atHeights F a) p at hp
    subst s
    rw [he]
    exact mem_iUnion₂_of_mem (show band (fibre E a)ᶜ i ∈ intervals (fibre E a)
      from ⟨⟨_,hx⟩,_,rfl⟩) ⟨p,hx,rfl⟩
  intro h
  obtain ⟨I,hi,p,hp,rfl⟩ := mem_iUnion₂.mp h
  obtain ⟨i,rfl⟩ := gap_index hf hb hi
  exact ⟨⟨p,tile_self hp⟩,_,he i p⟩

end Speissegger.Strata.Family
