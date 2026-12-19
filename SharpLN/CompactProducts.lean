module

public import SharpLN.Primitive

@[expose] public section

/-!
# Binary products of projected components (§7.1)

The product of two selected components is itself one component
in the product source. The target projection acts separately on
the two coordinate blocks.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {n m l k F D G c : ℕ} {A : Assignment}

def left (n m : ℕ) : Fin n ↪ Fin (n+m) :=
  ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩

def right (n m : ℕ) : Fin m ↪ Fin (n+m) :=
  ⟨Fin.natAdd n, Fin.natAdd_injective m n⟩

def join (z : RealSpace n × RealSpace m) : RealSpace (n+m) :=
  Fin.append z.1 z.2

theorem continuous_join : Continuous (join (n := n) (m := m)) := by
  apply continuous_pi
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · simp only [join, Fin.append_left]
    exact (continuous_apply i).comp continuous_fst
  · simp only [join, Fin.append_right]
    exact (continuous_apply i).comp continuous_snd

@[simp] theorem left_join (x : RealSpace n) (y : RealSpace m) :
    project (left n m) (join (x, y)) = x := by
  funext i
  exact Fin.append_left _ _ _

@[simp] theorem right_join (x : RealSpace n) (y : RealSpace m) :
    project (right n m) (join (x, y)) = y := by
  funext i
  exact Fin.append_right _ _ _

theorem join_split (z : RealSpace (n+m)) :
    join (project (left n m) z, project (right n m) z) = z := by
  refine funext (Fin.addCases (fun i => ?_) (fun i => ?_))
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _

def joinIndex (e : Fin n ↪ Fin l) (f : Fin m ↪ Fin k) : Fin (n+m) ↪ Fin (l+k) :=
  (finSumFinEquiv.symm.toEmbedding.trans (e.sumMap f)).trans finSumFinEquiv.toEmbedding

theorem project_join (e : Fin n ↪ Fin l) (f : Fin m ↪ Fin k) (x : RealSpace l) (y : RealSpace k) :
    project (joinIndex e f) (join (x, y)) = join (project e x, project f y) := by
  refine funext (Fin.addCases (fun i => ?_) (fun i => ?_)) <;>
    simp [project, join, joinIndex]

def product (K : Compact n) (L : Compact m) : Compact (n+m) :=
  Compacts.map join continuous_join (K ×ˢ L)

theorem continuous_product :
    Continuous (fun z : Compact n × Compact m => product z.1 z.2) :=
  continuous_join.compacts_map.comp Compacts.continuous_prod

theorem mem_product (K : Compact n) (L : Compact m) (z : RealSpace (n+m)) :
    z ∈ product K L ↔ project (left n m) z ∈ K ∧ project (right n m) z ∈ L := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [left_join, right_join]
    exact ⟨hx, hy⟩
  · intro h
    exact ⟨_, h, join_split z⟩

theorem component_product {K : Compact n} {L : Compact m}
    {x : RealSpace n} {y : RealSpace m} (hx : x ∈ K) (hy : y ∈ L) :
    connectedComponentIn (product K L : Set (RealSpace (n+m))) (join (x, y)) =
      join '' (connectedComponentIn (K : Set (RealSpace n)) x ×ˢ
        connectedComponentIn (L : Set (RealSpace m)) y) := by
  let P := (product K L : Set (RealSpace (n+m)))
  have hp : join (x, y) ∈ P := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  apply Subset.antisymm
  · have hl : MapsTo (project (left n m)) P (K : Set (RealSpace n)) :=
      fun z hz => ((mem_product K L z).mp hz).1
    have hr : MapsTo (project (right n m)) P (L : Set (RealSpace m)) :=
      fun z hz => ((mem_product K L z).mp hz).2
    intro z hz
    have h₁ := (continuous_project (left n m)).continuousOn.mapsTo_connectedComponentIn hp hz
    have h₂ := (continuous_project (right n m)).continuousOn.mapsTo_connectedComponentIn hp hz
    rw [left_join] at h₁
    rw [right_join] at h₂
    exact ⟨_, ⟨connectedComponentIn_mono x hl.image_subset h₁,
      connectedComponentIn_mono y hr.image_subset h₂⟩, join_split z⟩
  · apply ((isPreconnected_connectedComponentIn.prod isPreconnected_connectedComponentIn).image
      join continuous_join.continuousOn).subset_connectedComponentIn
    · exact ⟨(x, y), ⟨mem_connectedComponentIn hx, mem_connectedComponentIn hy⟩, rfl⟩
    · exact image_mono (prod_mono (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))

/-- A product estimate for whole compact sources. -/
def ProductBounds (A : Assignment) (F D G c : ℕ) : Prop :=
  ∀ n m, n ≤ F → m ≤ F → ∀ (S : Compact n) (T : Compact m) (F₁ F₂ d₁ d₂ : ℕ),
    F₁ ≤ F → F₂ ≤ F → d₁ ≤ D → d₂ ≤ D →
    A n (S : Set (RealSpace n)) F₁ d₁ → A m (T : Set (RealSpace m)) F₂ d₂ →
    A (n+m) (product S T : Set (RealSpace (n+m))) G c

theorem Term.product {K : Compact n} {L : Compact m} (hK : Term A K F D)
    (hL : Term A L F D) (hg : F+F ≤ G) (hb : ProductBounds A F D G c) :
    Term A (Presentation.product K L) G (c+1) := by
  obtain ⟨_, l, hl, S, F₁, d₁, hf, hd, hs, e, x, rfl⟩ := hK
  obtain ⟨_, k, hk, T, F₂, d₂, hf', hd', ht, f, y, rfl⟩ := hL
  let z : (Presentation.product S T : Set (RealSpace (l+k))) :=
    ⟨join (x.val, y.val), (x.val, y.val), ⟨x.property, y.property⟩, rfl⟩
  refine ⟨by omega, l+k, by omega, Presentation.product S T, G, c, le_rfl, by omega,
    hb l k hl hk S T F₁ F₂ d₁ d₂ hf hf' hd hd' hs ht, joinIndex e f, z, ?_⟩
  apply SetLike.coe_injective
  change (projected (joinIndex e f) _ z : Set (RealSpace (n+m))) =
    join '' ((projected e S x : Set (RealSpace n)) ×ˢ (projected f T y : Set (RealSpace m)))
  rw [coe_projected, coe_projected, coe_projected,
    show z.val = join (x.val, y.val) from rfl, component_product x.property y.property]
  ext t
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
    exact ⟨(project e a, project f b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, (project_join _ _ _ _).symm⟩
  · rintro ⟨⟨a, b⟩, ⟨⟨x', hx, rfl⟩, ⟨y', hy, rfl⟩⟩, rfl⟩
    exact ⟨_, ⟨(x', y'), ⟨hx, hy⟩, rfl⟩, project_join _ _ _ _⟩

/-- Product of at most `D` terms on each side. -/
def productDegree (D c : ℕ) := D * D * (c+1) + 1

theorem primitive_product {K : Compact n} {L : Compact m}
    (hK : K ∈ primitive A n F D) (hL : L ∈ primitive A m F D)
    (hg : F+F ≤ G) (hb : ProductBounds A F D G c) :
    product K L ∈ primitive A (n+m) G (productDegree D c) := by
  classical
  obtain ⟨hn, _, s, hs, hs', rfl⟩ := hK
  obtain ⟨hm, _, t, ht, ht', rfl⟩ := hL
  have hn' : n+m ≤ G := by omega
  let q (i : (Compact n × ℕ) × (Compact m × ℕ)) := product i.1.1 i.2.1
  have hq : ∀ i ∈ s ×ˢ t, q i ∈ primitive A (n+m) G (c+1) := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hi' : i.2 ≤ D := (Finset.single_le_sum (fun z _ => Nat.zero_le z.2) hi).trans hs'
    have hj' : j.2 ≤ D := (Finset.single_le_sum (fun z _ => Nat.zero_le z.2) hj).trans ht'
    exact (((hs i hi).mono le_rfl hi').product ((ht j hj).mono le_rfl hj') hg hb).primitive hn'
  have he : product (s.sup Prod.fst) (t.sup Prod.fst) = (s ×ˢ t).sup q := by
    apply SetLike.ext
    intro z
    rw [mem_product]
    change (project (left n m) z ∈ (↑(s.sup Prod.fst) : Set (RealSpace n)) ∧
      project (right n m) z ∈ (↑(t.sup Prod.fst) : Set (RealSpace m))) ↔
      z ∈ (↑((s ×ˢ t).sup q) : Set (RealSpace (n+m)))
    rw [mem_union, mem_union, mem_union]
    constructor
    · rintro ⟨⟨i, hi, hzi⟩, ⟨j, hj, hzj⟩⟩
      exact ⟨(i,j), Finset.mem_product.mpr ⟨hi, hj⟩, (mem_product _ _ z).mpr ⟨hzi, hzj⟩⟩
    · rintro ⟨⟨i,j⟩, hij, hz⟩
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      obtain ⟨hzi, hzj⟩ := (mem_product _ _ z).mp hz
      exact ⟨⟨i, hi, hzi⟩, ⟨j, hj, hzj⟩⟩
  rw [he]
  have hsize : (s ×ˢ t).card ≤ D * D := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (primitive_size s hs hs') (primitive_size t ht ht')
  exact primitive_mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ hsize) 1)
    (primitive_unions hn' _ q hq)

theorem family_product {K : Compact n} {L : Compact m}
    (hK : K ∈ family A n F D) (hL : L ∈ family A m F D)
    (hg : F+F ≤ G) (hb : ProductBounds A F D G c) :
    product K L ∈ family A (n+m) G (productDegree D c) := by
  have hp : (K, L) ∈ closure (primitive A n F D ×ˢ primitive A m F D) := by
    rw [closure_prod_eq]
    exact ⟨hK, hL⟩
  have hm : MapsTo (fun z : Compact n × Compact m => product z.1 z.2)
      (primitive A n F D ×ˢ primitive A m F D) (primitive A (n+m) G (productDegree D c)) :=
    fun _ hz => primitive_product hz.1 hz.2 hg hb
  exact hm.closure continuous_product hp

end

end SharpLN.Presentation
