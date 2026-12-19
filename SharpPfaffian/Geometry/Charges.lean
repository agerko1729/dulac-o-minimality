module

public import SharpPfaffian.Geometry.Generators

@[expose] public section

/-!
# Graph and base predicate charges

The format of a compact table is independent of the base
component exponent when the formats of locally closed pieces
are. Keep the degree exponent separate from the format.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {A L : Assignment} {m F D : ℕ} {E v r : ℕ → ℕ}

def inputFormat (v : ℕ → ℕ) := tableFormat ∘ padded v

def inputExponent (E v r : ℕ → ℕ) (F : ℕ) := padded r F * (tableExponent E (padded v F) + 1)

theorem inputFormat_primrec (hv : Primrec v) : Primrec (inputFormat v) :=
  tableFormat_primrec.comp (padded_primrec hv)

theorem inputFormat_mono (hv : Monotone v) : Monotone (inputFormat v) :=
  tableFormat_mono.comp (padded_mono hv)

theorem inputExponent_primrec (he : Primrec E) (hv : Primrec v) (hr : Primrec r) :
    Primrec (inputExponent E v r) :=
  Primrec.nat_mul.comp (padded_primrec hr)
    (Primrec.succ.comp ((tableExponent_primrec he).comp (padded_primrec hv)))

theorem inputExponent_mono (he : Monotone E) (hv : Monotone v) (hr : Monotone r) :
    Monotone (inputExponent E v r) :=
  fun _ _ h => Nat.mul_le_mul (padded_mono hr h) (Nat.succ_le_succ (tableExponent_mono he (padded_mono hv h)))

private theorem estimate (F D : ℕ) (E v r : ℕ → ℕ) :
    (D+2)^r F * ((D+2)^r F+2)^tableExponent E (padded v F) ≤ (D+2)^inputExponent E v r F := by
  have hp := padding r F D
  rw [inputExponent,pow_mul,pow_succ,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

theorem Inputs.charges (src : SourceEstimate (RelativeBlocks A) E) (h : Inputs A L v r) :
    Extension.Charges L (RelativeBlocks A) (inputFormat v) (inputExponent E v r) := by
  refine ⟨fun n X F D hx => (h n X F D hx).1,fun n X F hx => ((h n X F 0 hx).2.1.false).elim,?_⟩
  intro n X F D hx _
  obtain ⟨_,_,W,P,hw,⟨hn,hk,hW⟩,rfl⟩ := h _ _ _ _ hx
  have ht : v F ≤ padded v F := by unfold padded; omega
  have hc : baseCost A P (padded v F) ((D+2)^r F) W := ⟨hn.trans ht,hk.mono ht le_rfl,hW.enlarge ht le_rfl⟩
  exact table_mono (model_table src P hw hc) le_rfl
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans (estimate F D E v r))

theorem BasePieces.charges (src : SourceEstimate (RelativeBlocks A) E) (h : BasePieces A v r)
    (ha : ∀ n X F D, Cost A n X F D → n ≤ F) (hz : Extension.TrivialAtZero (Cost A)) :
    Extension.Charges (Cost A) (RelativeBlocks A) (inputFormat v) (inputExponent E v r) := by
  classical
  refine ⟨ha,hz,?_⟩
  intro n X F D hx _
  obtain ⟨s,hs,he,hc⟩ := h _ _ _ _ hx
  have hn := ha n X F D hx
  have ht : v F ≤ padded v F := by unfold padded; omega
  have hn' : n+n ≤ padded v F := by unfold padded; omega
  have hh (Y) (hY : Y ∈ s) : table compress (sources (RelativeBlocks A)) n Y
      (inputFormat v F) (((D+2)^r F+2)^tableExponent E (padded v F)) := by
    have hK : baseCost A (zeroModel Y) (padded v F) ((D+2)^r F) Y :=
      ⟨hn',zero_kernels hn',(hc Y hY).2.enlarge ht le_rfl⟩
    have he := model_table src (zeroModel Y) (hc Y hY).1 hK
    rwa [zero_locus,inter_univ] at he
  have hd : Depends X s.toList := by
    intro x y hxy
    rw [he]
    simp only [mem_iUnion]
    exact exists_congr fun Y => exists_congr fun hY => hxy _ (Finset.mem_toList.mpr hY)
  have hF : n ≤ inputFormat v F := by
    change n ≤ padded id (padded v F) + padded id (padded v F)
    have := le_padded id (padded v F); omega
  refine table_mono (table_boolean s.toList hF hd (fun Y hY => hh Y (Finset.mem_toList.mp hY))) le_rfl ?_
  rw [Finset.length_toList]
  exact (Nat.mul_le_mul_right _ hs).trans (estimate F D E v r)

theorem charges_adjoin {u q v r : ℕ → ℕ} {R : Blocks}
    (hA : Extension.Charges (Cost A) R u q) (hL : Extension.Charges L R v r) :
    Extension.Charges (adjoin A L) R (fun F => u F + v F) (fun F => q F + r F) := by
  refine ⟨fun n X F D hx => hx.elim (hA.arity _ _ _ _) (hL.arity _ _ _ _),
    fun n X F hx => hx.elim (hA.zero _ _ _) (hL.zero _ _ _),?_⟩
  intro n X F D hx hd
  rcases hx with hx | hx
  · exact table_mono (hA.atom _ _ _ _ hx hd) (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  · exact table_mono (hL.atom _ _ _ _ hx hd) (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

end
end SharpLN.Triangular
