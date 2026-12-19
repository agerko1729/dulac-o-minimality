module

public import SharpLN.MultiLocalization

@[expose] public section

/-!
# Analytic multiplicity via regular fibers

At an isolated zero the multiplicity is the number of
preimages of a sufficiently close regular value, counted
inside an isolating neighborhood. Such values are dense.
The count is independent of the neighborhood, positive,
and equal to one at a nonsingular zero.
-/

namespace SharpLN.Annular.Multiplicity

open Set Filter Function Ray MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {F : V ι → V ι} {K T : Set (V ι)} {x : V ι}

def fiber (F : V ι → V ι) (K : Set (V ι)) (y : V ι) := K ∩ F ⁻¹' {y}

def RegularTarget (F : V ι → V ι) (K : Set (V ι)) (y : V ι) : Prop :=
  ∀ z ∈ fiber F K y, Injective (fderiv ℂ F z)

def NearCount (F : V ι → V ι) (K : Set (V ι)) (n : ℕ) : Prop :=
  ∀ᶠ y in 𝓝 0, RegularTarget F K y → (fiber F K y).Finite ∧ (fiber F K y).ncard = n

def HasMultiplicity (F : V ι → V ι) (x : V ι) (n : ℕ) : Prop :=
  (∃ K, Localizes F K x) ∧ ∀ K, Localizes F K x → NearCount F K n

def mult (F : V ι → V ι) (x : V ι) := sInf {n | HasMultiplicity F x n}

theorem roots_target (y : V ι) : roots F K (y,0) = fiber F K y := by
  ext z
  simp [roots,shift,fiber,sub_eq_zero]

theorem target_iff (h : ∀ z ∈ K, DifferentiableAt ℂ F z) (y : V ι) :
    Regular F K (y,0) ↔ RegularTarget F K y := by
  unfold Regular RegularTarget
  rw [roots_target]
  refine forall₂_congr fun z hz => ?_
  rw [(shift_deriv _ (h _ hz.1)).fderiv,lin_zero,add_zero]

theorem ae_regularTarget (h : ∀ z ∈ K, DifferentiableAt ℂ F z) :
    ∀ᵐ y ∂Measure.addHaar, RegularTarget F K y :=
  (regular_targets h).mono fun _ he => (target_iff h _).mp he

omit [Fintype ι] in
private theorem tendsto_target : Tendsto (fun y : V ι => (y,(0 : Mat ι))) (𝓝 0) (𝓝 0) :=
  (continuous_id'.prodMk continuous_const).tendsto 0

theorem Localizes.nearCount (h : Localizes F K x) : ∃ n : ℕ, 0 < n ∧ NearCount F K n := by
  obtain ⟨n,hn,he⟩ := h.count
  refine ⟨n,hn,?_⟩
  unfold NearCount
  filter_upwards [tendsto_target.eventually he] with y hy
  rwa [target_iff h.diff,roots_target] at hy

theorem Localizes.fiber_eq (h : Localizes F K x) (h' : Localizes F T x) :
    ∀ᶠ y in 𝓝 0, fiber F K y = fiber F T y := by
  filter_upwards [tendsto_target.eventually (h.inside h'.center),
    tendsto_target.eventually (h'.inside h.center)] with y hy hy'
  rw [roots_target] at hy hy'
  exact subset_antisymm (fun _ hz => ⟨interior_subset (hy hz),hz.2⟩)
    (fun _ hz => ⟨interior_subset (hy' hz),hz.2⟩)

theorem Localizes.unique (h : Localizes F K x) {m n : ℕ} (hm : NearCount F K m)
    (hn : NearCount F K n) : m = n := by
  have hd := Measure.dense_of_ae (ae_regularTarget h.diff)
  obtain ⟨y,⟨hy,hy'⟩,hr⟩ := mem_closure_iff_nhds.mp (hd 0) _ (hm.and hn)
  exact (hy hr).2.symm.trans (hy' hr).2

theorem Localizes.hasMultiplicity (h : Localizes F K x) {n : ℕ} (hn : NearCount F K n) :
    HasMultiplicity F x n := by
  refine ⟨⟨K,h⟩,fun T h' => ?_⟩
  unfold NearCount
  filter_upwards [h.fiber_eq h',hn] with y hy he
  unfold RegularTarget at *
  rwa [hy] at he

theorem HasMultiplicity.eq {n : ℕ} (h : HasMultiplicity F x n) : mult F x = n := by
  obtain ⟨K,hK⟩ := h.1
  have he : {m | HasMultiplicity F x m} = {n} := by
    ext m
    exact ⟨fun hm => hK.unique (hm.2 _ hK) (h.2 _ hK),fun he => he ▸ h⟩
  rw [mult,he,csInf_singleton]

theorem Localizes.multiplicity (h : Localizes F K x) :
    0 < mult F x ∧ HasMultiplicity F x (mult F x) := by
  obtain ⟨n,hn,he⟩ := h.nearCount
  have hh := h.hasMultiplicity he
  exact hh.eq.symm ▸ ⟨hn,hh⟩

theorem Localizes.regular (h : Localizes F K x) (hi : Injective (fderiv ℂ F x)) :
    mult F x = 1 := by
  have hr : Regular F K 0 := by
    unfold Regular
    rw [h.single,show shift F 0 = F from funext shift_zero]
    simpa using hi
  have he := regular_count h.compact h.one (h.inside h.center).self_of_nhds hr
  rw [h.single,ncard_singleton] at he
  apply HasMultiplicity.eq
  apply h.hasMultiplicity
  unfold NearCount
  filter_upwards [tendsto_target.eventually he] with y hy _
  rwa [roots_target] at hy

end
end SharpLN.Annular.Multiplicity
