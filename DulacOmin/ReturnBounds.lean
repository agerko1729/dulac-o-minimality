module

public import DulacOmin.ReturnLevels
public import DulacOmin.ReturnUniqueness
public import DulacOmin.ReturnCuts
public import DulacOmin.ReturnSeparation
public import DulacOmin.Pieces

@[expose] public section

/-!
# Uniform depth for first returns

Positive-length subsegments have a common depth bound in the whole family.
This includes periodic trajectories and marked subsegments. The decomposition
uses the zero set of the first velocity outside the section. The allowed
interior set need not be open.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Connector Hilbert16.Interior.Bridge

namespace DulacOmin.Returns

variable {X : Plane → Plane} {H W : Set Plane} {γ : ℝ → Plane} {t : ℝ}

theorem Segment.single (h : Segment X H γ 0 t) (ha : ∀ x, AnalyticAt ℝ X x)
    (hW : IsPreconnected W) (h₀ : γ 0 ∈ W) (h₁ : γ t ∈ W) (hH : Disjoint H W)
    {S : Set Plane} (htr : Geometry.TransversePiece X S) (hS : Disjoint S W) :
    (γ '' Ioo 0 t ∩ S).Subsingleton := by
  have hX : ContDiff ℝ 1 X := contDiff_iff_contDiffAt.mpr fun x => (ha x).contDiffAt
  by_cases he : γ 0 = γ t
  · obtain ⟨I, σ, v, hs, hI, hd, hv, ht⟩ := htr
    have hC := periodicOrbit_of_closed h.lt he.symm h.deriv (h.regular _ (left_mem_Icc.mpr h.lt.le))
    rw [hs]
    exact (hC.one_crossing_image hX hI hd hv ht).anti
      (inter_subset_inter (image_mono Ioo_subset_Ico_self) Subset.rfl)
  exact separation hX h.lt h.deriv h.regular (h.inj_closed ha h₀ hH he) hW h₀ h₁
    (hH.mono_left (image_subset_iff.mpr h.inside)) htr hS

theorem count_intersections {S : Set Plane}
    (hinj : InjOn γ (Ioo 0 t))
    (hsingle : ∀ x ∈ S, (γ '' Ioo 0 t ∩ connectedComponentIn S x).Subsingleton) :
    {u ∈ Ioo 0 t | γ u ∈ S}.encard ≤ (connectedComponentIn S '' S).encard := by
  let c := fun u => connectedComponentIn S (γ u)
  let D := {u ∈ Ioo 0 t | γ u ∈ S}
  have hi : InjOn c D := by
    intro u hu v hv he
    have hu' : γ u ∈ c u := mem_connectedComponentIn hu.2
    have hv' : γ v ∈ c u := he.symm ▸ mem_connectedComponentIn hv.2
    have hs := hsingle _ hu.2
    apply hinj hu.1 hv.1
    exact hs ⟨mem_image_of_mem _ hu.1, hu'⟩ ⟨mem_image_of_mem _ hv.1, hv'⟩
  change D.encard ≤ _
  rw [← hi.encard_image]
  exact encard_mono (image_subset_iff.mpr (fun _ hx => mem_image_of_mem _ hx.2))

private theorem bounded_union {ι Y : Type} [Fintype ι] (F : ι → Set Y) (N : ι → ℕ)
    (h : ∀ i, (F i).encard ≤ N i) : (⋃ i, F i).encard ≤ (∑ i, N i : ℕ) := by
  classical
  have ho (s : Finset ι) : (⋃ i ∈ s, F i).encard ≤ (∑ i ∈ s, N i : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.set_biUnion_insert, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (h i) ih)
  simpa using ho Finset.univ

/-- The uniform component estimate needed in the return proof. -/
def PlanarBound (T : Set Atom) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {S : Set (P × Plane)}, Definable T S →
      ∃ N : ℕ, ∀ p, (connectedComponentIn (sliceAt S p) '' sliceAt S p).encard ≤ N

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {T : Set Atom} {d : ℕ}

theorem depth_of_crossings (hbound : PlanarBound T) (hp : PolynomialFamily d V) (hv : DefMap T univ V)
    {W : Set (A × Plane)} (hw : Definable T W) :
    ∃ n, ∀ (a : A) (H : Set Plane), Disjoint H (sliceAt W a) → ∀ (γ : ℝ → Plane) (t : ℝ),
      Segment (fun z => V (a,z)) H γ 0 t → InjOn γ (Ioo 0 t) →
      (∀ S, Geometry.TransversePiece (fun z => V (a,z)) S → Disjoint S (sliceAt W a) →
        (∀ x ∈ S, (V (a,x)).1 = 0) → (γ '' Ioo 0 t ∩ S).Subsingleton) →
        Bounded (fun z => V (a,z)) H γ t n := by
  classical
  choose N hN using (fun i : Fin d => hbound (level_definable hv hw i))
  let n := ∑ i, N i
  refine ⟨2*(n+2), fun a H hH γ t h hi hsingle => ?_⟩
  let X := fun z => V (a,z)
  obtain ⟨p, he⟩ := hp a
  have he' (x) : (X x).1 = val p.1 x := congrArg Prod.fst (congrFun he x)
  have ha (x) : AnalyticAt ℝ X x := hp.analytic a x (mem_univ _)
  by_cases hline : ∃ s ∈ Icc 0 t, ∀ y, val p.1 ((γ s).1,y) = 0
  · obtain ⟨s, hs, hl⟩ := hline
    have hzero := h.line ha hs (fun y => (he' _).trans (hl y))
    intro u v hu huv hv'
    apply Leg.chain
    apply (h.restrict hu huv hv').leg false
    intro w hw' hz
    have htime := Icc_subset_Icc hu hv' hw'
    exact h.regular _ htime (Prod.ext (hzero _ htime) hz)
  let F := fun i : Fin d => sliceAt (level V W i) (a,p.1)
  let K := fun i => {u ∈ Ioo 0 t | γ u ∈ F i}
  have hF (i : Fin d) (x) (hx : x ∈ F i) :
      Geometry.TransversePiece X (connectedComponentIn (F i) x) := by
    apply transverse_level (jet_slice i.val p.1) isPreconnected_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx⟩
    intro z hz
    obtain ⟨_, h₁, h₂, h₃, h₄⟩ := connectedComponentIn_subset _ _ hz
    rw [jet_vertical]
    exact ⟨h₃, h₄, h₁, h₂⟩
  have hK (i) : (K i).encard ≤ N i :=
    (count_intersections hi (S := F i) (fun x hx => hsingle _ (hF i x hx)
      (Set.disjoint_left.mpr fun _ hz => (connectedComponentIn_subset _ _ hz).1)
      (fun _ hz => (connectedComponentIn_subset _ _ hz).2.1))).trans
      (hN i (a,p.1))
  have hsub : {u ∈ Ioo 0 t | (X (γ u)).1 = 0} ⊆ ⋃ i, K i := by
    rintro u ⟨hu,hx⟩
    have hy : (X (γ u)).2 ≠ 0 := fun he => h.regular _ (Ioo_subset_Icc_self hu) (Prod.ext hx he)
    rcases vertical_dichotomy p.1 (γ u) ((he' _).symm.trans hx) with hl | ⟨i,hi⟩
    · exact (hline ⟨u,Ioo_subset_Icc_self hu,hl⟩).elim
    exact mem_iUnion_of_mem i ⟨hu,Set.disjoint_left.mp hH (h.inside _ hu),hx,hy,hi⟩
  exact h.bounded_of_cuts (continuous_iff_continuousAt.mpr fun x => (ha x).continuousAt)
    ((encard_mono hsub).trans (bounded_union K N hK))

theorem family_depth (hbound : PlanarBound T) (hp : PolynomialFamily d V) (hv : DefMap T univ V)
    {W : Set (A × Plane)} (hw : Definable T W) (hconn : ∀ a, IsPreconnected (sliceAt W a)) :
    ∃ n, ∀ (a : A) (H : Set Plane), Disjoint H (sliceAt W a) → ∀ (γ : ℝ → Plane) (t : ℝ),
      Segment (fun z => V (a,z)) H γ 0 t → γ 0 ∈ sliceAt W a → γ t ∈ sliceAt W a →
        Bounded (fun z => V (a,z)) H γ t n := by
  obtain ⟨n,hn⟩ := depth_of_crossings hbound hp hv hw
  refine ⟨n,fun a H hH γ t h h₀ h₁ => ?_⟩
  have ha (x) := hp.analytic a x (mem_univ _)
  exact hn a H hH γ t h (h.inj_open ha h₀ hH)
    fun _ ht hs _ => h.single ha (hconn a) h₀ h₁ hH ht hs

def FewCrossings (X : Plane → Plane) (G : Set Plane) : Prop :=
  ∀ γ t, Segment X G γ 0 t → γ 0 ∈ G → γ t ∈ G → InjOn γ (Ioo 0 t) ∧
    ∀ S, Geometry.TransversePiece X S → S ⊆ G → (∀ x ∈ S, (X x).1 = 0) →
      (γ '' Ioo 0 t ∩ S).Subsingleton

theorem depth_in_domain (hbound : PlanarBound T) (hp : PolynomialFamily d V) (hv : DefMap T univ V)
    {G : Set (A × Plane)} (hg : Definable T G)
    (hf : ∀ a, FewCrossings (fun z => V (a,z)) (sliceAt G a)) :
    ∃ n, ∀ a (H : Set Plane), H ⊆ sliceAt G a → ∀ γ t,
      Segment (fun z => V (a,z)) H γ 0 t → γ 0 ∈ sliceAt G a → γ t ∈ sliceAt G a →
      Bounded (fun z => V (a,z)) H γ t n := by
  classical
  obtain ⟨n,hn⟩ := depth_of_crossings hbound hp hv hg.compl
  refine ⟨n,fun a H hH γ t h h₀ h₁ => ?_⟩
  obtain ⟨hi,hs⟩ := hf a γ t ⟨h.lt,h.deriv,h.regular,fun _ hz => hH (h.inside _ hz)⟩ h₀ h₁
  apply hn a H (Set.disjoint_left.mpr fun _ hz hn => hn (hH hz)) γ t h hi
  exact fun _ ht hd => hs _ ht (fun _ hz => not_not.mp (Set.disjoint_left.mp hd hz))

end DulacOmin.Returns
