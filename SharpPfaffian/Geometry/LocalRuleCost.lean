module

public import SharpPfaffian.Geometry.LocalRule
public import SharpPfaffian.Smooth.Near

@[expose] public section

/-!
# A first-order test for the locus of local independence

The neighborhood test in doubled coordinates quantifies
only one pair of arguments. Values outside the domain
are irrelevant.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension SmoothSA Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {p n F D : ℕ} {A : Assignment} {σ : Type} {G : Set (RealSpace p)}
  {g : RealSpace p → RealSpace n} {i : Fin n} {W : Set (RealSpace (p+n))}
  {q : RealSpace (p+n) → RealSpace p}

theorem samePrefix_test (i : Fin n) (x y : Fin (p+n) → σ) :
    Test A F D (p+n) (fun z => samePrefix i (z ∘ x) (z ∘ y)) := by
  have h (j : Fin n) : Test A F D 1 (fun z => j ≤ i → z (x (right p n j)) = z (y (right p n j))) :=
    (Test.const (j ≤ i)).implies (Test.equal (BExpr.var _) (BExpr.var _))
  have hs : Test A F D n (fun z => ∀ j ≤ i, z (x (right p n j)) = z (y (right p n j))) := by
    simpa only [Fintype.card_fin,mul_one] using Test.all h
  exact (Test.vecEq (x ∘ left p n) (y ∘ left p n)).both hs

private def agreeOn (W : Set (RealSpace (p+n))) (q : RealSpace (p+n) → RealSpace p)
    (x y : RealSpace (p+n)) := ∀ k, ∃ t, (x ∈ W ∧ t = q x k) ∧ (y ∈ W ∧ t = q y k)

private theorem agree_test (h : AnalyticRow A G g i W q F D) (hm : p+n+1 ≤ F)
    (x y : Fin (p+n) → σ) :
    Test A F D (p*5) (fun z => agreeOn W q (z ∘ x) (z ∘ y)) := by
  have hk (k : Fin p) : Test A F D 5
      (fun z => ∃ t, (z ∘ x ∈ W ∧ t = q (z ∘ x) k) ∧ (z ∘ y ∈ W ∧ t = q (z ∘ y) k)) := by
    apply Test.existsReal (u := 4)
    have hg : Contact.GraphTest A F D 2 W (fun x => q x k) := Contact.graphTest (h.coefficient k) hm
    exact (hg (Sum.inl ∘ x) (.inr 0)).both (hg (Sum.inl ∘ y) (.inr 0))
  simpa only [agreeOn,Fintype.card_fin] using Test.all hk

private theorem rule_near (ho : IsOpen W) {z : RealSpace (p+n)} (hz : z ∈ W) :
    (∀ᶠ w in 𝓝 (join (z,z)),
      samePrefix i (project (left (p+n) (p+n)) w) (project (right (p+n) (p+n)) w) →
      agreeOn W q (project (left (p+n) (p+n)) w) (project (right (p+n) (p+n)) w)) ↔ localRule i q z := by
  rw [pair_near (P := fun a b => samePrefix i a b → agreeOn W q a b)]
  constructor
  · rintro ⟨V,hv,he⟩
    refine ⟨V,hv,fun a ha b hb hab => funext fun k => ?_⟩
    obtain ⟨t,ht,ht'⟩ := he a ha b hb hab k
    exact ht.2.symm.trans ht'.2
  · rintro ⟨V,hv,he⟩
    exact ⟨V ∩ W,Filter.inter_mem hv (ho.mem_nhds hz),fun a ha b hb hab k =>
      ⟨q a k,⟨ha.2,rfl⟩,hb.2,congrFun (he a ha.1 b hb.1 hab) k⟩⟩

def ruleWeight (p n : ℕ) := 2+Test.nearWeight ((p+n)+(p+n)) (p+n+p*5)

theorem AnalyticRow.rule_test (h : AnalyticRow A G g i W q F D) (hm : p+n+1 ≤ F) :
    Test A F D (ruleWeight p n) (fun z => z ∈ ruleDomain i W q) := by
  let m := p+n
  let t : Fin (m+m) → Fin m := Fin.append id id
  have ht (z : RealSpace m) : z ∘ t = join (z,z) := by
    refine funext (Fin.addCases (fun j => ?_) (fun j => ?_)) <;> simp only [Function.comp_apply,t,Presentation.join,Fin.append_left,Fin.append_right,id_eq]
  let X : Fin m → Fin m ⊕ Fin (m+m) := Sum.inr ∘ left m m
  let Y : Fin m → Fin m ⊕ Fin (m+m) := Sum.inr ∘ right m m
  let P (_ : RealSpace m) (w : RealSpace (m+m)) :=
    samePrefix i (project (left m m) w) (project (right m m) w) →
      agreeOn W q (project (left m m) w) (project (right m m) w)
  have hn := Test.near (P := P) t ((samePrefix_test i X Y).implies (agree_test h hm X Y))
  refine ((Test.atom h.domain (by omega) id).both hn).congr fun z => ?_
  rw [ht]
  exact and_congr_right fun hz => rule_near h.open_set hz

end
end SharpLN.Triangular
