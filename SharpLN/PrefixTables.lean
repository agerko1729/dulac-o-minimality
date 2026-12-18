module

public import SharpLN.CompactBudgets
public import SharpLN.TableProjection

@[expose] public section

/-!
# Removing a bounded tuple of chart variables
-/

namespace SharpLN.Presentation

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {g : ℝ → ℝ} {U V : ℕ → ℕ} {n F D : ℕ}

theorem table_biUnion {ι : Type*} (s : Finset ι) (T : ι → Set (RealSpace n)) (hn : n ≤ F)
    (h : ∀ i ∈ s, table g A n (T i) F D) : table g A n (⋃ i ∈ s, T i) F (s.card*D) := by
  let l := s.toList.map T
  have hd : Depends (⋃ i ∈ s, T i) l := by
    intro x y hxy
    simp only [mem_iUnion]
    exact exists_congr fun i => exists_congr fun hi =>
      hxy (T i) (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
  have hc := table_boolean (g := g) (A := A) (D := D) l hn hd (by
    intro Y hY
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hY
    exact h i (Finset.mem_toList.mp hi))
  simpa [l] using hc

def projectionGrow (U V : ℕ → ℕ) (F : ℕ) := U F + V F + V F

theorem projectionGrow_primrec (hu : Primrec U) (hv : Primrec V) : Primrec (projectionGrow U V) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp hu hv) hv

theorem projectionGrow_mono (hu : Monotone U) (hv : Monotone V) : Monotone (projectionGrow U V) :=
  fun _ _ h => Nat.add_le_add (Nat.add_le_add (hu h) (hv h)) (hv h)

theorem CoverBounds.prefix (h : CoverBounds A g U V) (hu : Monotone U) (hv : Monotone V)
    (m : ℕ) {X : Set (RealSpace (n+m))} (hx : table g A (n+m) X F (3^F)) :
    table g A n (project (left n m) '' X)
      (iter (projectionGrow U V) F m) (3^iter (projectionGrow U V) F m) := by
  let H := projectionGrow U V
  have hm := projectionGrow_mono hu hv
  induction m generalizing F with
  | zero =>
    have he : project (left n 0) = id := by ext; rfl
    rw [he,image_id]
    exact hx
  | succ m ih =>
    have he : project (left n (m+1)) = project (left n m) ∘ Fin.init := by ext; rfl
    rw [he,image_comp]
    have hF : U F ≤ H F := by unfold H projectionGrow; omega
    have he' : V F+V F ≤ H (F+1) :=
      (show V F+V F ≤ H F by unfold H projectionGrow; omega).trans (hm (Nat.le_succ _))
    have hp := h.projection (n := n+m) hx
    have hf : U F ≤ grow H F := (hF.trans (hm (Nat.le_succ _))).trans (grow_query H _)
    have hd : (3^F+2)^(V F+V F) ≤ 3^grow H F :=
      (Nat.pow_le_pow_left (show 3^F+2 ≤ 3^F+4 by omega) _).trans (expand_power (by omega) he')
    have hi := ih (table_mono hp hf hd)
    rw [show iter (projectionGrow U V) F (m+1) = iter (projectionGrow U V) (grow H F) m by
      rw [Nat.add_comm,iter_append]; rfl]
    exact hi

end

end SharpLN.Presentation
