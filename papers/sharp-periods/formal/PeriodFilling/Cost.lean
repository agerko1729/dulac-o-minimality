module

public import PeriodFilling.Cone
public import PeriodFilling.Count

@[expose] public section

/-!
# Graph and support estimates for a chain
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {N : Budget} {p q n m : ℕ} {α β : Type}
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Simultaneous bounds for support size and for each ambient
graph. The coefficients of a chain are unrestricted. -/
structure Cost (N : Budget) (p : ℕ) (u : X → Vector α) (c : Chain X n) : Prop where
  count : Fits N p c.support.card
  test : ∀ σ ∈ c.support, Priced N p (u ∘ σ)

namespace Cost

variable {u : X → Vector α} {v : Y → Vector β} {c d : Chain X n} {f : C(X,Y)}

theorem widen (hc : Cost N p u c) (hp : p ≤ q) : Cost N q u c :=
  ⟨hc.count.widen hp,fun σ hσ => (hc.test σ hσ).widen hp⟩

theorem zero : Cost N p u (0 : Chain X n) :=
  ⟨by simp [Fits],by simp⟩

theorem atom {σ : Simp X n} (h : Priced N p (u ∘ σ)) : Cost N p u (Chains.atom σ) :=
  ⟨atom_count _,supported_atom (S := {σ : Simp X n | Priced N p (u ∘ σ)}) h⟩

theorem add (hc : Cost N p u c) (hd : Cost N p u d) : Cost N (p+1) u (c+d) :=
  ⟨add_count hc.count hd.count,fun σ hσ =>
    ((Finset.mem_union.mp (Finsupp.support_add hσ)).elim (hc.test σ) (hd.test σ)).widen (Nat.le_succ _)⟩

theorem sub (hc : Cost N p u c) (hd : Cost N p u d) : Cost N (p+1) u (c-d) :=
  ⟨sub_count hc.count hd.count,fun σ hσ =>
    ((Finset.mem_union.mp (Finsupp.support_sub hσ)).elim (hc.test σ) (hd.test σ)).widen (Nat.le_succ _)⟩

theorem smul (hc : Cost N p u c) (t : ℂ) : Cost N p u (t • c) :=
  ⟨smul_count _ hc.count,fun σ hσ => hc.test σ (Finsupp.support_smul hσ)⟩

theorem sum {ι : Type} (s : Finset ι) (g : ι → Chain X n) (hs : Fits N p s.card)
    (hg : ∀ i ∈ s, Cost N p u (g i)) : Cost N (p+1) u (∑ i ∈ s, g i) :=
  ⟨sum_count s g hs (fun i hi => (hg i hi).count),
    Submodule.sum_mem (supports {σ : Simp X n | Priced N (p+1) (u ∘ σ)}) (fun i hi => ((hg i hi).widen (Nat.le_succ _)).test)⟩

theorem apply (L : Chain X n →ₗ[ℂ] Chain Y m) (hs : Fits N p c.support.card)
    (h : ∀ σ ∈ c.support, Cost N p v (L (Chains.atom σ))) : Cost N (p+1) v (L c) := by
  rw [← sum_atoms c,map_sum]
  exact sum _ _ hs (fun σ hσ => by rw [map_smul]; exact (h σ hσ).smul _)

theorem push (g : Simp X n → Simp Y m) (hs : Fits N p c.support.card)
    (h : ∀ σ ∈ c.support, Priced N p (v ∘ g σ)) : Cost N p v (Chains.push g c) :=
  ⟨hs.down (mapped_count _ _),supports_push (S := (↑c.support : Set _))
    (T := {τ : Simp Y m | Priced N p (v ∘ τ)}) (fun σ hσ => h σ hσ) (fun _ hσ => hσ)⟩

theorem map (h : Cost N p (v ∘ f) c) : Cost N p v (mapping f n c) :=
  push _ h.count h.test

theorem reflect (hi : Function.Injective f) (h : Cost N p v (mapping f n c)) :
    Cost N p (v ∘ f) c := by
  have he : (mapping f n c).support.card = c.support.card :=
    faithful_count (fun _ _ hh => ContinuousMap.ext (fun x => hi (DFunLike.congr_fun hh x))) _
  exact ⟨he ▸ h.count,reflect_mapping (T := {σ : Simp Y n | Priced N p (v ∘ σ)}) hi h.test⟩

end Cost
end SharpPeriods.Filling
