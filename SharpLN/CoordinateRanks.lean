module

public import SharpLN.RankStrata

@[expose] public section

/-!
# Reading ranks from coordinate kernel labels

The labels record whether a coordinate can be nonzero
while a prescribed set of coordinates vanishes. Adding
one more coordinate constraint drops the dimension by
one exactly when the corresponding label holds.
-/

namespace SharpLN.Presentation

open LN Set Module

set_option autoImplicit false

noncomputable section

variable {m n : ℕ}

theorem rank_inf_kernel {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ (RealSpace m)) (f : RealSpace m →ₗ[ℝ] E) :
    finrank ℝ (S.map f) + finrank ℝ ↥(S ⊓ f.ker) = finrank ℝ S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S (f.ker.comap S.subtype),Submodule.map_comap_subtype] at h
  exact h

namespace CoordinateRanks

abbrev Plane (m : ℕ) := Submodule ℝ (RealSpace m)
abbrev Label (m : ℕ) := Finset (Fin m) × Fin m

def cut (S : Plane m) (I : Finset (Fin m)) : Plane m where
  carrier := {v ∈ S | ∀ i ∈ I, v i = 0}
  add_mem' h₁ h₂ := ⟨S.add_mem h₁.1 h₂.1,fun i hi => by simp [h₁.2 i hi,h₂.2 i hi]⟩
  zero_mem' := ⟨S.zero_mem,fun _ _ => rfl⟩
  smul_mem' c _ h := ⟨S.smul_mem c h.1,fun i hi => by simp [h.2 i hi]⟩

def label (S : Plane m) (a : Label m) := ∃ v ∈ cut S a.1, v a.2 ≠ 0

theorem cut_empty (S : Plane m) : cut S ∅ = S := by ext v; simp [cut]

theorem cut_full (S : Plane m) : cut S Finset.univ = ⊥ :=
  bot_unique fun _ h => funext (fun i => h.2 i (Finset.mem_univ _))

def reading (i : Fin m) := (ContinuousLinearMap.proj i : RealSpace m →L[ℝ] ℝ).toLinearMap

theorem cut_insert (S : Plane m) (I : Finset (Fin m)) (i : Fin m) :
    cut S (insert i I) = cut S I ⊓ (reading i).ker := by
  ext v
  change (v ∈ S ∧ ∀ j ∈ insert i I, v j = 0) ↔ (v ∈ S ∧ ∀ j ∈ I, v j = 0) ∧ v i = 0
  simp only [Finset.forall_mem_insert]
  tauto

theorem reading_eq {S T : Plane m} (h : label S = label T) (I : Finset (Fin m)) (i : Fin m) :
    (cut S I).map (reading i) = (cut T I).map (reading i) := by
  have ha (S : Plane m) (h : label S (I,i)) : (cut S I).map (reading i) = ⊤ := by
    obtain ⟨v,hv,hv'⟩ := h
    change v i ≠ 0 at hv'
    apply top_unique
    intro z _
    exact ⟨(z/v i) • v,(cut S I).smul_mem _ hv,div_mul_cancel₀ z hv'⟩
  have hb (S : Plane m) (h : ¬ label S (I,i)) : (cut S I).map (reading i) = ⊥ := by
    apply bot_unique
    rintro _ ⟨v,hv,rfl⟩
    exact Classical.byContradiction (fun hn => h ⟨v,hv,hn⟩)
  by_cases hh : label S (I,i)
  · exact (ha S hh).trans (ha T (h ▸ hh)).symm
  · exact (hb S hh).trans (hb T (h ▸ hh)).symm

theorem dimension_cut {S T : Plane m} (h : label S = label T) (I : Finset (Fin m)) :
    finrank ℝ (cut S I) = finrank ℝ (cut T I) := by
  have he (J : Finset (Fin m)) : ∀ I : Finset (Fin m), I ∪ J = Finset.univ →
      finrank ℝ (cut S I) = finrank ℝ (cut T I) := by
    induction J using Finset.induction_on with
    | empty =>
      intro I he
      rw [Finset.union_empty] at he
      rw [he,cut_full,cut_full]
    | @insert i J _ ih =>
      intro I he
      have hd := ih (insert i I) (by simpa only [Finset.insert_union,Finset.union_insert] using he)
      rw [cut_insert,cut_insert] at hd
      have hr := rank_inf_kernel (cut S I) (reading i)
      rw [reading_eq h I i,hd] at hr
      exact hr.symm.trans (rank_inf_kernel (cut T I) (reading i))
  exact he Finset.univ I (by simp)

theorem dimension {S T : Plane m} (h : label S = label T) : finrank ℝ S = finrank ℝ T := by
  have he := dimension_cut h ∅
  rwa [cut_empty,cut_empty] at he

def keys (e : Fin n ↪ Fin m) := Finset.univ.map e

theorem cut_keys (e : Fin n ↪ Fin m) (S : Plane m) :
    cut S (keys e) = S ⊓ (linearProject e).ker := by
  ext v
  change (v ∈ S ∧ ∀ i ∈ keys e, v i = 0) ↔ v ∈ S ∧ project e v = 0
  simp [keys,funext_iff,project]

theorem image {S T : Plane m} (h : label S = label T) (e : Fin n ↪ Fin m) :
    finrank ℝ (S.map (linearProject e).toLinearMap) = finrank ℝ (T.map (linearProject e).toLinearMap) := by
  have ha := rank_inf_kernel S (linearProject e).toLinearMap
  have hb := rank_inf_kernel T (linearProject e).toLinearMap
  have he := dimension_cut h (keys e)
  rw [cut_keys,cut_keys] at he
  rw [he,dimension h] at ha
  omega

theorem vanish {S T : Plane m} (h : label S = label T) (e : Fin n ↪ Fin m) (i : Fin m)
    (hs : ∀ v ∈ S, project e v = 0 → v i = 0) : ∀ v ∈ T, project e v = 0 → v i = 0 := by
  have hh : ¬ label S (keys e,i) := by
    rintro ⟨v,hv,hi⟩
    rw [cut_keys] at hv
    exact hi (hs v hv.1 hv.2)
  rw [h] at hh
  intro v hv he
  by_contra hn
  exact hh ⟨v,by rw [cut_keys]; exact ⟨hv,he⟩,hn⟩

end CoordinateRanks

end

end SharpLN.Presentation
