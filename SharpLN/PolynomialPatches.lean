module

public import SharpLN.RegularRegions
public import SharpLN.RegionBarrier

/-!
# Smooth semialgebraic pieces with polynomial complexity

One common sign family suffices for all original tests. Its realized
regions are preconnected and relatively open in regular polynomial
zero sets. The exponent is primitive recursive in the ambient dimension.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open SmoothSA Set FiberDescent

noncomputable section

variable {n D : ℕ} {s : Finset (Pol n)}

def patchExponent (n : ℕ) := (power n + 2) * componentExponent n

theorem patchExponent_primrec : Primrec patchExponent :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp power_primrec (.const 2)) componentExponent_primrec

theorem patchPrice (n D : ℕ) : (price n D + 2)^componentExponent n ≤ (D+2)^patchExponent n := by
  rw [patchExponent, pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_add]
  have hp : 1 ≤ price n D := Nat.one_le_pow _ _ (by omega)
  have hq : 4 ≤ (D+2)^2 := Nat.pow_le_pow_left (show 2 ≤ D+2 by omega) 2
  change price n D + 2 ≤ price n D * (D+2)^2
  exact (show price n D + 2 ≤ price n D * 4 by omega).trans (Nat.mul_le_mul_left _ hq)

theorem price_patch (n D : ℕ) : price n D ≤ (D+2)^patchExponent n := by
  apply Nat.pow_le_pow_right (by omega)
  unfold patchExponent componentExponent
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega))

abbrev barrierExponent := patchExponent

theorem barrierExponent_primrec : Primrec barrierExponent := patchExponent_primrec

theorem barrierPrice (n D : ℕ) : 2*(price n D)^2 ≤ (D+2)^patchExponent n := by
  have he : power n * 2 + 1 ≤ patchExponent n := by
    cases n with
    | zero => decide
    | succ n =>
      have h := Nat.mul_le_mul_left (power (n+1) + 2) (show 2 ≤ componentExponent (n+1) by
        unfold componentExponent
        omega)
      unfold patchExponent
      omega
  calc
    _ ≤ (price n D)^2 * (D+2) := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    _ = (D+2)^(power n * 2 + 1) := by rw [pow_succ (D+2), pow_mul, price]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) he

theorem regular_patch (hd : ListBound s D) (hc : Cylindrical s) (x : Space n) :
    ∃ c : Patch n D, c.source = region s x := by
  obtain ⟨r,p,hm,hp⟩ := hc.regular x
  exact ⟨⟨_,hd.region x,r,p,fun i => hd.degree _ (hm i),fun y hy => (hp y hy).1,
    fun y hy => (hp y hy).2.2,fun y hy => (hp y hy).2.1⟩,rfl⟩

/-- A disjoint smooth decomposition of the whole space with
constant polynomial signs. The pieces need not have the frontier
condition relative to one another. -/
theorem barrier_cover (h : ListBound s D) :
    ∃ N ≤ (D+2)^patchExponent n, ∃ c : Fin N → Patch n ((D+2)^patchExponent n),
      (∀ x, ∃! i, x ∈ (c i).source) ∧ (∀ i, IsConnected (c i).source) ∧
      (∀ i x, x ∈ (c i).source → ∀ y ∈ (c i).source, SameSigns s x y) ∧
      (∀ i, Barrier ((D+2)^patchExponent n) (c i).source) := by
  classical
  obtain ⟨t,ht,hb,hc⟩ := cylindrical s h
  let I := range (region t)
  obtain ⟨hf,hn⟩ := encard_le_coe_iff_finite_ncard_le.mp
    ((region_count hb).trans (Nat.cast_le.mpr (patchPrice n D)))
  let _ : Fintype I := hf.fintype
  let e := Fintype.equivFin I
  choose x hx using fun i : I => i.prop
  choose c he using fun i : I => regular_patch (hb.mono (price_patch n D)) hc (x i)
  have hmem (i : I) (z : Space n) : z ∈ (c i).source ↔ region t z = i.val := by
    rw [he]
    constructor
    · exact fun h => (reg_eq h).symm.trans (hx i)
    · intro hz
      rw [hx, ← hz]
      exact reg_refl _ _
  refine ⟨Fintype.card I, ?_, fun j => c (e.symm j), ?_, ?_, ?_, ?_⟩
  · simpa [I, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hn
  · intro z
    let i : I := ⟨region t z,mem_range_self z⟩
    refine ⟨e i, by simp [hmem,i], fun j hj => ?_⟩
    have he : e.symm j = i := Subtype.ext ((hmem _ _).mp hj).symm
    exact e.symm.injective (by simpa using he)
  · intro j
    rw [he]
    exact ⟨⟨_,reg_refl _ _⟩,hc.connected _⟩
  · intro j u hu v hv
    rw [he] at hu hv
    exact reg_mono ht u (reg_trans (reg_symm hu) hv)

  · intro j
    rw [he]
    exact (hb.barrier _).mono (barrierPrice _ _)

theorem labeledCover : LabeledCover patchExponent := by
  intro n D s hc hd
  obtain ⟨N,hN,p,hp,_,hl,_⟩ := barrier_cover (s := s) ⟨hc,hd⟩
  exact ⟨N,hN,p,fun x => (hp x).exists,hl⟩

theorem smoothCover : SmoothCover patchExponent := labeledCover.smooth

end
end SharpLN.Delineation
