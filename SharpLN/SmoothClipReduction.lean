module

public import SharpLN.SmoothClipCosts
public import SharpLN.SmoothFaceCount
public import SharpLN.SmoothOrthogonalChoices
public import SharpLN.SmoothRegularReduction
public import SharpLN.ArrangementBound

@[expose] public section

/-!
# The fiber bound from regular clipping

Move a finite sample into regular pieces and clip
around it. The arrangement counting rule uses only
the realized words and the lower dimensional bounds
at the stated perturbation threshold.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Degree

noncomputable section

set_option autoImplicit false

variable {a : ℕ → ℕ → ℕ}

theorem regular_of_clipping (h : Clipping a) : RegularStep (clipPower a) := by
  classical
  intro m q k b η D p P hk hq hb hb' ht c hs hr hB hne V hV y
  let M := (D+2)^a m q
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  obtain ⟨x,hx,hi⟩ := (le_encard_iff_exists_fin_injective _ n).mp hn
  obtain ⟨ι,F,e,f,age,v,l,hcard,hd,hc,hK,hx',hdirs⟩ :=
    h m q k b η D p P hk hq hb hb' ht c hs hr hB hne (Finset.univ.image x)
  let _ := F
  let _ := e
  obtain ⟨t,w,hw,H⟩ := hdirs.words.normalized (by omega)
  obtain ⟨A⟩ := H.arrangement hs hr hb ht hc hK
  have hN := face_price a hq le_rfl hcard
  have he := H.lower_bound hs hr hb hc hd hN hV
  have hF (j : ℕ) (hj : j ≤ k) := realized_word_count p f age hcard hd hj
  have H' : (n : ℕ∞) ≤ ((Word.root age).face (wall p f) ∩ p.map ⁻¹' {y}).encard := by
    refine (le_encard_iff_exists_fin_injective _ n).mpr ⟨x,fun i => ⟨?_,hx i⟩,hi⟩
    exact hx' _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hg := A.bound (by simp [E]) hk w hw he hF y
  have hh : (k+1)*wordCost m k M ≤ (D+2)^clipPower a m q := word_price a hq le_rfl
  exact H'.trans (hg.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hh)))

theorem fibers_of_clipping (ha : Primrec₂ a) (h : Clipping a) : FactoredFiberBound :=
  of_regular_step (clipPower_primrec ha) (regular_of_clipping h)

end
end SharpLN.SmoothSA
