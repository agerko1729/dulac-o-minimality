module

public import SharpLN.GraphExtrusions
public import SharpLN.ExhaustedWalls

@[expose] public section

/-!
# Compact levels of bands (§8.2)

Use a vanishing additive margin on either side of
each interval. Empty early levels are allowed. Two
opposite weak inequalities cut out the missing
vertical frontier over the base.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {B : Set (RealSpace n)} {K L : Compact (n+1)} {f g : RealSpace n → ℝ}

def Supports (B : Set (RealSpace n)) (K : Compact (n+1)) (f : RealSpace n → ℝ) :=
  (K : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' B = sectionGraph B f

theorem Supports.mono {T : Set (RealSpace n)} (h : Supports B K f) (ht : T ⊆ B) : Supports T K f := by
  ext z
  have he := Set.ext_iff.mp h z
  exact ⟨fun hh => ⟨hh.2,(he.mp ⟨hh.1,ht hh.2⟩).2⟩,
    fun hh => ⟨(he.mpr ⟨ht hh.1,hh.2⟩).1,hh.1⟩⟩

def bandLevel (K L : Compact (n+1)) (P : Compact n) (d : ℝ) :=
  restrictCompact (extrude K true d ⊓ extrude L false d) P

private theorem mem_unit (z : RealSpace (n+1)) :
    project (right n 1) z ∈ cube 1 ↔ z (Fin.last n) ∈ Icc 0 1 := by
  have he : right n 1 0 = Fin.last n := by apply Fin.ext; simp [right]
  have hh : project (right n 1) z = fun _ => z (Fin.last n) := by
    funext i
    simp only [project,Function.comp_apply,Fin.eq_zero i,he]
  rw [hh]
  exact ⟨fun h => ⟨h.1 0,h.2 0⟩,fun h => ⟨fun _ => h.1,fun _ => h.2⟩⟩

theorem mem_level (hK : Supports B K f) (hL : Supports B L g)
    {P : Compact n} (hP : (P : Set (RealSpace n)) ⊆ B) (d : ℝ) (z : RealSpace (n+1)) :
    z ∈ bandLevel K L P d ↔ Fin.init z ∈ P ∧ z (Fin.last n) ∈ Icc 0 1 ∧
      f (Fin.init z)+d ≤ z (Fin.last n) ∧ z (Fin.last n)+d ≤ g (Fin.init z) := by
  change ((z ∈ extrude K true d ∧ z ∈ extrude L false d) ∧ z ∈ product P (cube 1)) ↔ _
  rw [mem_product,mem_unit]
  by_cases hz : Fin.init z ∈ P
  · rw [extrude_graph hK (hP hz),extrude_graph hL (hP hz)]
    exact ⟨fun h => ⟨hz,h.2.2,h.1.1.2,h.1.2.2⟩,fun h =>
      ⟨⟨⟨h.2.1,h.2.2.1⟩,h.2.1,h.2.2.2⟩,hz,h.2.1⟩⟩
  · exact iff_of_false (fun h => hz h.2.1) (fun h => hz h.1)

def bandLevels (K L : Compact (n+1)) (p : ℕ → Compact n) (i : ℕ) :=
  bandLevel K L (p i) (1/(i+1:ℝ))

theorem band_levels (hK : Supports B K f) (hL : Supports B L g)
    (hb : ∀ x ∈ B, 0 ≤ f x ∧ g x ≤ 1) {p : ℕ → Compact n} (hp : Monotone p)
    (he : (⋃ i, (p i : Set (RealSpace n))) = B) :
    Monotone (bandLevels K L p) ∧
    (⋃ i, (bandLevels K L p i : Set (RealSpace (n+1)))) = band B (some f) (some g) := by
  have hs i : (p i : Set (RealSpace n)) ⊆ B := fun _ hx => he ▸ mem_iUnion_of_mem i hx
  let d (i : ℕ) : ℝ := 1/(i+1)
  have hd : Antitone d := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hmem (i) (z) := mem_level hK hL (hs i) (d i) z
  constructor
  · intro i j hij z hz
    obtain ⟨hx,hu,hl,hr⟩ := (hmem i z).mp hz
    exact (hmem j z).mpr ⟨hp hij hx,hu,(add_le_add_right (hd hij) _).trans hl,
      (add_le_add_right (hd hij) _).trans hr⟩
  · ext z
    let t := z (Fin.last n)
    let x := Fin.init z
    have hz : z ∈ band B (some f) (some g) ↔ x ∈ B ∧ f x < t ∧ t < g x := by
      simp [band,x,t]
    rw [hz,mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨hx,_,hl,hr⟩ := (hmem i z).mp hi
      have hd' : 0 < d i := by unfold d; positivity
      exact ⟨hs i hx,(lt_add_of_pos_right _ hd').trans_le hl,(lt_add_of_pos_right _ hd').trans_le hr⟩
    · rintro ⟨hx,hl,hr⟩
      have hu : t ∈ Icc 0 1 := ⟨(hb x hx).1.trans hl.le,hr.le.trans (hb x hx).2⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (he.symm ▸ hx)
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr))
      have hj' : d (max i j) < min (t - f x) (g x - t) := (hd (le_max_right _ _)).trans_lt hj
      refine ⟨max i j,(hmem _ z).mpr ⟨hp (le_max_left _ _) hi,hu,?_,?_⟩⟩
      · exact (lt_sub_iff_add_lt'.mp (hj'.trans_le (min_le_left _ _))).le
      · exact (lt_sub_iff_add_lt'.mp (hj'.trans_le (min_le_right _ _))).le

/-- Over the original base the weak extrusions remove
the heights outside the strict interval. -/
theorem band_gap (hK : Supports B K f) (hL : Supports B L g)
    {P : Compact n} (hP : (P : Set (RealSpace n)) = closure B \ B)
    {T : Compact (n+1)} (hT : (T : Set (RealSpace (n+1))) = closure (band B (some f) (some g)))
    (hbox : (T : Set (RealSpace (n+1))) ⊆ Icc 0 1) :
    (↑(T ⊓ (product P (cube 1) ⊔ (extrude K false 0 ⊔ extrude L true 0))) : Set (RealSpace (n+1))) =
      closure (band B (some f) (some g)) \ band B (some f) (some g) := by
  ext z
  change (z ∈ T ∧ (z ∈ product P (cube 1) ∨ z ∈ extrude K false 0 ∨ z ∈ extrude L true 0)) ↔ _
  rw [← hT]
  refine and_congr_right fun hz => ?_
  have hu : z (Fin.last n) ∈ Icc 0 1 := ⟨(hbox hz).1 _,(hbox hz).2 _⟩
  rw [mem_product,mem_unit]
  change (Fin.init z ∈ (P : Set (RealSpace n)) ∧ _ ∨ _) ↔ _
  rw [hP]
  by_cases hx : Fin.init z ∈ B
  · rw [extrude_graph hK hx,extrude_graph hL hx]
    simp [hx,hu,band]
    rw [imp_iff_not_or,not_lt]
  · have he : Fin.init z ∈ closure B := by
      have hv : band B (some f) (some g) ⊆ Fin.init ⁻¹' closure B := fun _ h => subset_closure h.1
      exact closure_minimal hv (isClosed_closure.preimage CellChart.init_cont) (hT ▸ hz)
    exact iff_of_true (.inl ⟨⟨he,hx⟩,hu⟩) (fun h => hx h.1)

end

end SharpLN.Presentation
