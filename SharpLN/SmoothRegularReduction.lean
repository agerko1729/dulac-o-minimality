module

public import SharpLN.SmoothRegularCover
public import SharpLN.PolynomialPatches

@[expose] public section

/-!
# The fiber induction from clipped regular pieces

The top reduction uses sign-invariant cylindrical pieces
with barriers. It preserves the original perturbation
threshold and uses only a polynomial increase in the
bound supplied for regular pieces.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent

noncomputable section

set_option autoImplicit false

theorem barrierCover : BarrierCover Delineation.patchExponent := by
  classical
  rintro m D S ⟨t,ht,hd,hs⟩
  obtain ⟨n,hn,c,hc,_,hl,hb⟩ := Delineation.barrier_cover (s := t) ⟨ht,hd⟩
  let I := {i : Fin n // (c i).source ⊆ S}
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, (show Fintype.card I ≤ n from ?_).trans hn, fun i => c (e.symm i).val, ?_,
    fun i => hb (e.symm i).val⟩
  · simpa using Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := (hc x).exists
      let j : I := ⟨i,fun y hy => (hs x y (hl i x hi y hy)).mp hx⟩
      exact mem_iUnion.mpr ⟨e j,by simpa using hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact (e.symm i).prop hi

theorem BudgetInduction.mono {m q k d D V : ℕ} {b η : ℝ}
    (h : BudgetInduction m q k b η D V) (hd : d ≤ D) : BudgetInduction m q k b η d V :=
  fun j hj hj' i hi => h j hj hj' i (hi.trans hd)

theorem higher_of_regular {a : ℕ → ℕ} {e : ℕ → ℕ → ℕ} (ha : BarrierCover a)
    (h : RegularStep e) : HigherStep (regularExponent a e) := by
  intro m q k b η D p hk hq hb hb' ht c _
  let P := (D+2)^regularExponent a e m q
  let d := (D+2)^(a m+1)
  let M := (d+2)^e m q
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hd : D ≤ d := price_up _ (by omega)
  have hM : (D+2)^a m * M ≤ P := regularExponent_bound _ _ _ _ _
  have hM' : M ≤ P := (Nat.le_mul_of_pos_left _ (by positivity)).trans hM
  obtain ⟨n,hn,u,hu,hB⟩ := ha.pieces c
  have hs (i) : (u i).sourceE ⊆ p.source := hu.symm ▸ subset_iUnion (fun j => (u j).sourceE) i
  refine ⟨P,le_rfl,hP,fun V hV y => ?_⟩
  have hlt := (ht.trans (FlagRecursion.threshold_le_half _ hb.le)).trans_lt (half_lt_self hb)
  have hm (i : Fin n) (hi : (u i).r+k=m) (hne : (u i).sourceE.Nonempty) (z : E k) :
      (((u i).piece c c.L).map ⁻¹' {z}).encard ≤ (↑(M*V) : ℕ∞) := by
    let T := (u i).presentation c (hs i) c.L hb ((u i).inherits_angle c (hs i)) hi c.projection hd le_rfl
    exact h _ _ _ _ _ _ _ (u i) hk hq hb hb' ht T rfl hi (hB i) hne V
      (BudgetInduction.mono hV hM') z
  refine (count_full_pieces c hlt u hu hm y).trans (Nat.cast_le.mpr ?_)
  calc
    _ = (n*M)*V := (mul_assoc _ _ _).symm
    _ ≤ P*V := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hn).trans hM)
    _ ≤ P^(2*(0+1))*V := Nat.mul_le_mul_right _ (by
      simpa [pow_two] using (Nat.le_mul_of_pos_right P hP))
    _ ≤ _ := Finset.single_le_sum (f := fun j => P^(2*(j+1))*V) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))

theorem of_regular_step {e : ℕ → ℕ → ℕ} (he : Primrec₂ e) (h : RegularStep e) : FactoredFiberBound :=
  of_higher_step _ (regularExponent_primrec Delineation.patchExponent_primrec he) (higher_of_regular barrierCover h)

end
end SharpLN.SmoothSA
