module

public import SharpLN.SmoothArrangement
public import SharpLN.SmoothRegularStep

@[expose] public section

/-!
# Bounding the cone over a regular face

A word projection kills the rays. Points of the face
contributing to a target value therefore belong to one
fiber of a smaller factored map.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Degree

noncomputable section

set_option autoImplicit false

variable {m q k D d n V N : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]
  {p : Piece m k} {b η : ℝ} {c : Presentation q b η D p} {P : Patch m D}
  {f : ι → Pol m} {age : ι → ℕ} {v : Finset ι → Finset ι → E k} {l : E k →L[ℝ] ℝ}
  (hs : p.source = P.sourceE) (hr : P.r+k=m) (hb : 0 < b)
  (hc : P.Crossing f) (hd : ∀ i, (f i).totalDegree ≤ d) (hN : faceCost D k d (Fintype.card ι) ≤ N)
  (hV : BudgetInduction m q k b η N V)

include hs hr hb hc hd hN hV

theorem WordProjection.count_face {u : Word age n} (H : WordProjection c P f u v)
    (hn : 0 < n) (hk : n ≤ k) (y : E k) :
    {x ∈ u.face (wall p f) | y - p.map x ∈ (u.rays v).range}.encard ≤ V := by
  let T := P.facePatch u f hc hd
  let L := H.proj.comp c.L
  let F := T.piece c L
  have hs' : T.sourceE ⊆ p.source := fun _ hx => hs.ge hx.1.1
  have hr' : T.r+(k-n) = m := by change P.r+n+_=m; omega
  have ha : T.inclination c L (FlagRecursion.angle k n b) := by
    intro x hx w hw
    obtain ⟨hx',hx''⟩ := (P.facePatch_mem u f hc hd x).mp hx
    obtain ⟨hw',hw''⟩ := (P.facePatch_plane u f hc hd x w).mp hw
    exact H.inclined x hx' hx''.1 w hw' hw''
  have ht : faceCost D n d (Fintype.card ι) ≤ N := by unfold faceCost at *; omega
  have hD : D ≤ N := by unfold faceCost at hN; omega
  let C := T.presentation c hs' L (FlagRecursion.angle_pos k n hb) ha hr'
    (fun z => (H.contract _).trans (c.projection z)) hD ht
  let W := F.map ⁻¹' {H.proj y}
  have hW : W.encard ≤ V := by
    apply ENat.forall_natCast_le_iff_le.mp
    intro j hj
    exact Nat.cast_le.mpr (hV n hn hk N le_rfl j ⟨F,⟨C⟩,H.proj y,hj⟩)
  let S := {x ∈ u.face (wall p f) | y - p.map x ∈ (u.rays v).range}
  have he : Subtype.val '' S ⊆ Subtype.val '' W := by
    rintro _ ⟨x,⟨hx,z,hz⟩,rfl⟩
    have hx' : x.val ∈ T.sourceE := (P.facePatch_mem u f hc hd _).mpr
      ⟨show x.val ∈ P.sourceE from hs ▸ x.prop,hx⟩
    have hh : H.proj (y-p.map x) = 0 := (congrArg H.proj hz).symm.trans (H.kills z)
    rw [map_sub,sub_eq_zero,c.map_eq] at hh
    exact ⟨⟨x.val,hx'⟩,hh.symm,rfl⟩
  change S.encard ≤ V
  rw [← Subtype.val_injective.encard_image S]
  exact (encard_mono he).trans ((Subtype.val_injective.encard_image W).le.trans hW)

theorem WordChoices.lower_bound (H : WordChoices c P f age v l) :
    LowerBound p.map age (wall p f) v k V := by
  intro n hn hk u y
  rcases (u.face (wall p f)).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  obtain ⟨⟨A⟩,_⟩ := H.get hs hn hk hx.1
  exact A.count_face hs hr hb hc hd hN hV hn hk y

end
end SharpLN.SmoothSA
