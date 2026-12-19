module

public import SharpPfaffian.Chain.Budgets
public import SharpPfaffian.Tower.Union

@[expose] public section

/-!
# Simultaneous costs for all triangular chains

The scalar iteration length and the common final graph pair are
bounded uniformly in the original format. A controlled family of
additional generators can be included with its own prescribed
charges.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Tower Triangular

namespace Chain

variable {A B : Assignment} (T : System A) {n F D : ℕ} {X : Set (RealSpace n)}

def total (F : ℕ) := format F (F+1) + (jump F)^(F+1) + 2

theorem total_mono : Monotone total := by
  intro a b h
  unfold total format jump
  gcongr
  omega

theorem total_primrec : Primrec total := by
  have hj : Primrec jump := Primrec.nat_mul.comp (.const 8) (Primrec.nat_add.comp .id (.const 2))
  have hf : Primrec (fun F => format F (F+1)) :=
    Primrec.nat_add.comp .id (Primrec.nat_mul.comp .succ hj)
  have hp : Primrec₂ (fun x y : ℕ => x^y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_add.comp (Primrec.nat_add.comp hf (hp.comp hj .succ)) (.const 2)

theorem total_ge (F : ℕ) : F ≤ total F := by unfold total format; omega

theorem chain_transfer {i : ℕ} (hi : i ≤ F)
    (hx : Cost (T.atom i) n X (format F (i+1)) (degree F D (i+1))) :
    Cost (T.atom (total F)) n X (total F) ((D+2)^total F) := by
  have ht := T.retain (hi.trans (total_ge F)) hx
  have hf : format F (i+1) ≤ total F := by
    have hh := Nat.mul_le_mul_right (jump F) (Nat.add_le_add_right hi 1)
    unfold format total format
    omega
  refine ht.enlarge hf ?_
  let w := jump F^(F+1)
  have hdeg : degree F D (i+1) ≤ (D+2)*(D+2)^w := by
    have hp := Arity.index_le_power (by omega : 2 ≤ D+2) w
    have he : jump F^(i+1) ≤ w :=
      Nat.pow_le_pow_right (by unfold jump; omega) (Nat.add_le_add_right hi 1)
    exact Nat.mul_le_mul (by omega) (he.trans (by omega))
  rw [← pow_succ'] at hdeg
  exact hdeg.trans (Nat.pow_le_pow_right (by omega) (by unfold total w; omega))

theorem conversion : Conversion T (adjoin A (Graphs A)) total := by
  have ha : ∀ n X F D, Cost A n X F D → n ≤ F :=
    fun _ _ _ _ hx => (T.sharp 0).arity _ _ _ _ (T.base 0 hx)
  constructor
  · rintro n X F D (hb | hg)
    · exact ha _ _ _ _ hb
    · cases hg with
      | graph _ hc => exact hc.arity
      | test _ _ _ _ hr _ => exact hr
  · rintro n X F (hb | hg)
    · exact (T.sharp 0).zero _ _ _ (T.base 0 hb)
    · cases hg with
      | graph _ hc => exact (Nat.lt_irrefl 0 hc.positive).elim
      | test _ _ _ hc _ _ => exact (Nat.lt_irrefl 0 hc.positive).elim
  · rintro n X F D (hb | hg) hd
    · have he : 1 ≤ total F := by unfold total; omega
      have hp := Nat.pow_le_pow_right (by omega : 0 < D+2) he
      rw [pow_one] at hp
      exact (T.base _ hb).enlarge (total_ge F) (by omega)
    · cases hg with
      | graph g hc =>
        exact chain_transfer T (by have := hc.arity; omega) (Data.joint_cost T hc)
      | test g s B hc hr hB =>
        exact chain_transfer T (by have := hc.arity; omega) (Data.output_cost T hc s B hr hB)

include T in
theorem sharp_relative : Effective (adjoin A (Graphs A)) :=
  (conversion T).effective total_primrec total_mono

end Chain

end SharpLN.Extension
