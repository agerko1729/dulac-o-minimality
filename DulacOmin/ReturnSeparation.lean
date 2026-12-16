module

public import DulacOmin.ReturnJordan
public import DulacOmin.ReturnsSide

@[expose] public section

/-!
# A transversal disjoint from a connected return set is met at most once

Fix two candidate crossings and the compact part of the transversal between
them. We close the middle of the trajectory in its complement. This
variation on the argument in §7 does not use triangulation
or definable path connectedness of the return set.
-/

open Set Dulac

namespace DulacOmin.Returns

theorem separation {X : Plane → Plane} (hX : ContDiff ℝ 1 X) {T : ℝ} (_hT : 0 < T)
    {γ : ℝ → Plane}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt γ (X (γ t)) t)
    (hv : ∀ t ∈ Icc 0 T, X (γ t) ≠ 0) (hi : InjOn γ (Icc 0 T))
    {W H : Set Plane} (hw : IsPreconnected W) (h0 : γ 0 ∈ W) (h1 : γ T ∈ W)
    (hdis : Disjoint (γ '' Ioo 0 T) W) (htr : Hilbert16.Geometry.TransversePiece X H)
    (hH : Disjoint H W) : (γ '' Ioo 0 T ∩ H).Subsingleton := by
  obtain ⟨I,σ,v,rfl,hI,hσ,hv',ht⟩ := htr
  rintro x ⟨⟨s,hs,rfl⟩,j,hj,hj'⟩ y ⟨⟨t,ht',rfl⟩,k,hk,hk'⟩
  let J := Icc (min j k) (max j k)
  have hJI : J ⊆ I := by
    rcases le_total j k with h | h
    · simpa [J,min_eq_left h,max_eq_right h] using hI.out hj hk
    · simpa [J,min_eq_right h,max_eq_left h] using hI.out hk hj
  let C := σ '' J
  have hσ' (u) (hu : u ∈ J) := hσ u (hJI hu)
  have hc : IsClosed C := (isCompact_Icc.image_of_continuousOn
    (show ContinuousOn σ J from fun u hu => (hσ' u hu).continuousAt.continuousWithinAt)).isClosed
  have hd' : ContinuousOn γ (Icc 0 T) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  obtain ⟨a,b,ha,ha',hb',hb,F,hf,hfa,hfb,hfdis,hJ,hCF⟩ :=
    close_middle hd' hi (lt_min hs.1 ht'.1) (min_le_max (a := s) (b := t))
      (max_lt hs.2 ht'.2) hw h0 h1 hdis hc (hH.mono_left (image_mono hJI))
  have hsub := Icc_subset_Icc ha hb
  have hC : Hilbert16.Geometry.TransversePiece X C :=
    ⟨J,σ,v,rfl,ordConnected_Icc,hσ',hv'.mono hJI,fun u hu => ht u (hJI hu)⟩
  apply partial_crossing hX (fun u hu => hd u (hsub hu)) (fun u hu => hv u (hsub hu))
    (hi.mono hsub) hf hfa hfb hfdis hJ hC hCF
  · exact ⟨⟨s,⟨ha'.trans_le (min_le_left ..),(le_max_left ..).trans_lt hb'⟩,rfl⟩,
      j,⟨min_le_left ..,le_max_left ..⟩,hj'⟩
  · exact ⟨⟨t,⟨ha'.trans_le (min_le_right ..),(le_max_right ..).trans_lt hb'⟩,rfl⟩,
      k,⟨min_le_right ..,le_max_right ..⟩,hk'⟩

end DulacOmin.Returns
