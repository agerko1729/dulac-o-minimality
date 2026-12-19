module

public import PeriodTriangulation.Jets
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# Discarding identically vanishing fiber labels

The active sublist, the direction and the jet order
range over bounded finite sets. Some choice works
at every parameter, without a genericity assumption.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits

open MvPolynomial SharpLN.Delineation

variable {a m d N j : ℕ} {s : Finset (RPoly (a+(m+1)))}

abbrev Sheet (m : ℕ) {a : ℕ} (s : Finset (RPoly (a+(m+1)))) (d : ℕ) :=
  ↥s.powerset × Axis m (d*d) × Fin (d*d+1)

namespace Sheet

variable (c : Sheet m s d)

abbrev active := c.1.val
abbrev axis := c.2.1
abbrev order := c.2.2.val

theorem subset : c.active ⊆ s := Finset.mem_powerset.mp c.1.property

theorem order_le : c.order ≤ d*d := Nat.lt_succ_iff.mp c.2.2.isLt

def product (u : Finset (RPoly (a+(m+1)))) := ∏ p ∈ u, p

theorem product_le (hs : ListBound s d) {u : Finset (RPoly (a+(m+1)))} (hu : u ⊆ s) :
    (product u).totalDegree ≤ d*d := by
  have hh := (Finset.card_le_card hu).trans hs.card
  refine (totalDegree_finsetProd u id).trans (le_trans ?_ (Nat.mul_le_mul_right d hh))
  simpa using Finset.sum_le_sum (s := u) (fun p hp => hs.degree p (hu hp))

theorem product_exists {t : RealSpace a} {u : Finset (RPoly (a+(m+1)))}
    (h : ∀ p ∈ u, ∃ x, eval (Fin.append t x) p ≠ 0) :
    ∃ x, eval (Fin.append t x) (product u) ≠ 0 := by
  have he : ∀ p : RPoly (a+(m+1)), ∃ f : RPoly (m+1), ∀ x, eval x f = eval (Fin.append t x) p := by
    intro p
    obtain ⟨f,_,hf⟩ := Cycles.Polynomial.right (show Rep (fun z => eval z p) p.totalDegree from
      ⟨p,le_rfl,fun _ => rfl⟩) t
    exact ⟨f,hf⟩
  choose f hf using he
  have hn : ∏ p ∈ u, f p ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro p hp he
    obtain ⟨x,hx⟩ := h p hp
    exact hx (by rw [← hf p x,he,map_zero]))
  by_contra! hh
  apply hn
  refine MvPolynomial.funext (fun x => ?_)
  simpa only [map_prod,hf,product,map_zero] using hh x

def blank (p : RPoly (a+(m+1))) : Set (RealSpace a) := {t | ∀ x, eval (Fin.append t x) p = 0}

def valid : Set (RealSpace a) :=
  {t | (∀ p ∈ s, p ∉ c.active → t ∈ blank p) ∧ t ∈ c.axis.Good (product c.active) c.order}

theorem exists_valid (hs : ListBound s d) (t : RealSpace a) : ∃ c : Sheet m s d, t ∈ c.valid := by
  classical
  let u := s.filter (fun p => t ∉ blank p)
  have he (p) : p ∈ u ↔ p ∈ s ∧ t ∉ blank p := Finset.mem_filter
  have hu : u ⊆ s := Finset.filter_subset _ _
  have hp : ∃ x, eval (Fin.append t x) (product u) ≠ 0 := by
    apply product_exists
    intro p h
    simpa only [blank,mem_ofPred_eq,not_forall] using ((he p).mp h).2
  obtain ⟨v,q,hq,h'⟩ := Axis.choose_good (product u) (product_le hs hu) t hp
  exact ⟨(⟨u,Finset.mem_powerset.mpr hu⟩,v,⟨q,by omega⟩),
    fun p h h' => by_contra (fun h'' => h' ((he p).mpr ⟨h,h''⟩)),h'⟩

def base : Set (RealSpace (a+m)) := {x | initial x ∈ c.valid}

def tower : Tower c.base c.order := c.axis.tower (product c.active) (fun _ hx => hx.2)

def model (hs : ListBound s d) : c.tower.Model (d*d) :=
  c.axis.towerModel _ (fun _ hx => hx.2) (product_le hs c.subset)

abbrev heights := c.tower.levels

theorem active_root (x : c.base) (p : RPoly (a+(m+1))) (hp : p ∈ c.active)
    {t : ℝ} (ht : t ∈ line) (h : eval (c.axis.place x.val t) p = 0) :
    ∃ j < c.order, t = c.heights.val (j+1) x := by
  apply c.tower.captures x t ht
  change c.axis.jet (product c.active) (c.order-c.order) _ _ = 0
  rw [Nat.sub_self,Axis.jet_zero,product,map_prod]
  exact Finset.prod_eq_zero hp h

theorem inactive (x : c.base) (p : RPoly (a+(m+1))) (hp : p ∈ s) (h : p ∉ c.active) (t : ℝ) :
    eval (c.axis.place x.val t) p = 0 := x.property.1 p hp h _

theorem count (hs : ListBound s d) : Fintype.card (Sheet m s d) ≤ 2^d*((d*d+1)^(m+1)*(d*d+1)) := by
  simp only [Sheet,Axis,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Finset.card_powerset,Directions.card_grid]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs.card)

end Sheet


end SharpPeriods.Triangulating
