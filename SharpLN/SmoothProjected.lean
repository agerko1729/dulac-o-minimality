module

public import SharpLN.SmoothPatch
public import SharpLN.SmoothChart
public import SharpLN.SmoothRegions

@[expose] public section

/-!
# From regular equations to projected pieces

Intersect a regular piece with each open region that has a
sufficiently large projected minor. The corresponding
projection works at every point of that intersection.
-/

namespace SharpLN.SmoothSA

open FiberDescent Set Function Ordinary Minors Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m q k B D d : ℕ} (S : Patch m D) (P : Bundle m q)

def Patch.projected (hk : S.r+k=m) (e : Keys S.r k ≃ Fin m) (s : Fin k → Fin q)
    (hs : Injective s) (hq : k ≤ q) (hb : q ≤ 2*B) (hd : ∀ i j, (P i j).totalDegree ≤ d) :
    Projected P (inclination B) (D + (q^k + 2*(m*(D+d)))) where
  k := k
  small := hq
  source := S.sourceE ∩ region e S.polys P s
  locClosed := S.sourceE_locClosed.inter (region_open e S.polys P s).isLocallyClosed
  cost := budget_inter S.sourceE_cost (region_cost e S.polys P s
    (fun i => (S.degree i).trans (Nat.le_add_right _ _)) (fun i j => (hd i j).trans (Nat.le_add_left _ _)))
  L := projection s
  contract := projection_contract hs
  charts := by
    intro x
    have hr := (complete_iff e S.polys P s x.val).mpr (region_det e S.polys P s x.prop.2)
    refine projected_chart x (level S.polys) _ _ (level_smooth _) (fun u hu => S.zero _ hu.1)
      ?_ (complete_bijective _ _ _ hk hr) (region_angle e S.polys P s hq hb x.prop.2)
    have h := ((EuclideanSpace.equiv (Fin m) ℝ).continuous.tendsto x.val).eventually
      (S.local_eq _ x.prop.1)
    filter_upwards [h,(region_open _ _ _ _).mem_nhds x.prop.2] with y hy hy' hz
    exact ⟨hy hz,hy'⟩

def projectionCount (B : ℕ) := (2*B+1)^(2*B)

def projectCost (B D d : ℕ) := D + (projectionCount B + 2*(4*B*(D+d)))

def Covered (P : Bundle m q) (B : ℕ) (X : Set (E m)) (N D : ℕ) : Prop :=
  ∃ n ≤ N, ∃ c : Fin n → Projected P (inclination B) D, X = ⋃ i, (c i).source

theorem Covered.mono {P : Bundle m q} {X : Set (E m)} {N N' : ℕ} (h : Covered P B X N D)
    (hn : N ≤ N') (hd : D ≤ d) : Covered P B X N' d := by
  obtain ⟨n,hN,c,hc⟩ := h
  refine ⟨n,hN.trans hn, fun i => {(c i) with cost := budget_mono (c i).cost hd},hc⟩

theorem Patch.covered {U : Set (E m)} (hr : FullRank P U) (hS : S.sourceE ⊆ U)
    (hm : m ≤ 4*B) (hq : q ≤ 2*B) (hd : ∀ i j, (P i j).totalDegree ≤ d) :
    Covered P B S.sourceE (projectionCount B) (projectCost B D d) := by
  classical
  rcases S.sourceE.eq_empty_or_nonempty with hz | ⟨x,hx⟩
  · refine ⟨0,Nat.zero_le _,Fin.elim0,?_⟩
    simp [hz]
  let k := m-S.r
  have hk : S.r+k=m := by
    have := S.dim hx
    unfold k
    omega
  have hq' := (S.projections hr hS hk hx).1
  let e : Keys S.r k ≃ Fin m := Fintype.equivOfCardEq (by simpa [Keys] using hk)
  let A := {s : Fin k → Fin q // Injective s}
  let f := Fintype.equivFin A
  let c (s : A) := S.projected P hk e s.val s.prop hq' hq hd
  have ha : Fintype.card A ≤ q^k := by
    simpa using Fintype.card_le_of_injective (fun s : A => s.val) Subtype.val_injective
  have hs : Covered P B S.sourceE (q^k) (D + (q^k + 2*(m*(D+d)))) := by
    refine ⟨Fintype.card A,ha, fun i => c (f.symm i),?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨s,hs⟩ := region_cover e _ _ (S.projections hr hS hk hy).2
      let u : A := ⟨s, selected_injective _ _ _ _ (region_det _ _ _ _ hs)⟩
      refine mem_iUnion.mpr ⟨f u,?_⟩
      simp only [Equiv.symm_apply_apply]
      exact ⟨hy,hs⟩
    · intro hy
      obtain ⟨_,hy⟩ := mem_iUnion.mp hy
      exact hy.1
  have hp : q^k ≤ projectionCount B :=
    (Nat.pow_le_pow_left (show q ≤ 2*B+1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (hq'.trans hq))
  exact hs.mono hp (by unfold projectCost; gcongr)

end
end SharpLN.SmoothSA
