module

public import SharpLN.DegreeCuts

/-!
# Active cuts and prefixes of an ordered face
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Word

open Set Function Module

noncomputable section

variable {I X E : Type*} [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {age : I → ℕ} {n m : ℕ} (u : Word age n) (H : I → X → ℝ) (d : Finset I → Finset I → E)

omit [DecidableEq I] in
theorem eq_of {v : Word age n} (h : u.pick = v.pick) (he : u.neg = v.neg) : u = v := by
  cases u; cases v; cases h; cases he; rfl

theorem mem_active (j : ℕ) (i : I) : i ∈ u.active j ↔ ∃ b, b.val < j ∧ u.pick b = i := by
  simp [active]

theorem pick_active (i : Fin n) (j : ℕ) : u.pick i ∈ u.active j ↔ i.val < j := by
  simp [mem_active,u.unique.eq_iff]

theorem active_mono {j k : ℕ} (h : j ≤ k) : u.active j ⊆ u.active k := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := (u.mem_active _ _).mp hi
  exact (u.pick_active _ _).mpr (ha.trans_le h)

theorem active_card (j : ℕ) (h : j ≤ n) : (u.active j).card = j := by
  let v := u.pick ∘ Fin.castLE h
  have he : u.active j = Finset.univ.image v := by
    ext i
    simp only [mem_active,Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨a,ha,he⟩ => ⟨⟨a.val,ha⟩,he⟩,fun ⟨a,he⟩ => ⟨Fin.castLE h a,a.isLt,he⟩⟩
  rw [he,Finset.card_image_of_injective _ (u.unique.comp (Fin.castLE_injective h))]
  simp

theorem rays_apply (a : Params n) : u.rays d a = ∑ i, a i • u.ray d i := by
  simp [rays]

@[simp]
theorem rays_axis (i : Fin n) : u.rays d (axis i) = u.ray d i := by simp [rays_apply,axis,Pi.single_apply]

@[simp]
theorem signed_zero (i : I) (x : X) : u.signed H i x = 0 ↔ H i x = 0 := by
  by_cases h : i ∈ u.neg <;> simp [signed,h]

theorem cuts_zero (x : X) : u.cuts H x = 0 ↔ ∀ i ∈ u.active n, H i x = 0 := by
  constructor
  · intro he i hi
    obtain ⟨a,_,rfl⟩ := (u.mem_active _ _).mp hi
    exact (u.signed_zero _ _ _).mp (congrFun he a)
  · intro he
    exact funext (fun i => (u.signed_zero _ _ _).mpr (he _ ((u.pick_active _ _).mpr i.isLt)))

theorem root_closed (x : X) : x ∈ (root age).closed H ↔ ∀ i, age i = 0 → 0 ≤ H i x := by
  change (root age).cuts H x = 0 ∧ _ ↔ _
  rw [and_iff_right (Subsingleton.elim ((root age).cuts H x) 0)]
  simp [signed,root]

theorem to_root {x : X} (hx : x ∈ u.closed H) : x ∈ (root age).closed H := by
  apply (root_closed H _).mpr
  intro i hi
  have hn : i ∉ u.neg := by intro h; have := u.assigned i h; omega
  simpa [signed,hn] using hx.2 i (by omega)

def take (h : m ≤ n) : Word age m where
  pick := u.pick ∘ Fin.castLE h
  neg := u.neg.filter (fun i => age i ≤ m)
  unique := u.unique.comp (Fin.castLE_injective h)
  born i := u.born (Fin.castLE h i)
  assigned _ hi := ⟨(u.assigned _ (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩

variable (h : m ≤ n)

theorem take_active {j : ℕ} (hj : j ≤ m) : (u.take h).active j = u.active j := by
  ext i
  simp only [mem_active]
  exact ⟨fun ⟨a,ha,he⟩ => ⟨Fin.castLE h a,ha,he⟩,
    fun ⟨a,ha,he⟩ => ⟨⟨a.val,ha.trans_le hj⟩,ha,he⟩⟩

theorem take_labels {j : ℕ} (hj : j ≤ m) : (u.take h).labels j = u.labels j := by
  unfold labels
  rw [take_active _ _ hj]
  ext i
  simp only [take,Finset.mem_sdiff,Finset.mem_filter]
  by_cases hi : age i ≤ j
  · simp [hi,hi.trans hj]
  · simp [hi]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem take_ray (i : Fin m) : (u.take h).ray d i = u.ray d (Fin.castLE h i) := by
  unfold ray
  rw [take_active _ _ i.isLt,take_labels _ _ i.isLt]
  rfl

theorem take_signed (i : I) (hi : age i ≤ m) : (u.take h).signed H i = u.signed H i := by
  ext x
  simp [signed,take,hi]

theorem take_cuts (x : X) (i : Fin m) : (u.take h).cuts H x i = u.cuts H x (Fin.castLE h i) :=
  congrFun (u.take_signed H h _ ((u.born _).trans i.isLt.le)) x

theorem take_closed : u.closed H ⊆ (u.take h).closed H := by
  intro x hx
  exact ⟨funext fun i => (u.take_cuts H h x i).trans (congrFun hx.1 _),
    fun i hi => by rw [take_signed _ _ _ _ hi]; exact hx.2 _ (hi.trans h)⟩

theorem parent_rays (v : Word age (n+1)) (t : Params n) :
    v.rays d (Fin.snoc t 0) = (v.take (Nat.le_succ n)).rays d t := by
  rw [rays_apply,rays_apply,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_smul,add_zero,take_ray]
  rfl

end

end SharpLN.FiberDescent.Degree.Word
