module

public import PeriodGeometry.ResiduePlace
public import PeriodGeometry.MovingLoop
public import PeriodGeometry.PrincipalCover

@[expose] public section

/-!
# Quasi-unipotence from the logarithmic valuation frame

Specialize the recovery and differential identities at
one general point of the marked hyperplane. The right
monodromy is unchanged when the transverse line is
moved to that point on the logarithmic cover.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix SharpLN.LN SharpPeriods.Lattice SharpPeriods.Horizontal SharpPeriods.Exponential
open SharpPeriods.Boxes
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a r l : ℕ} {A : Affine n a} (D : A.Disc) (S : System n D.s r 16) (j : Fin D.s)

abbrev idx := Fin.castLE D.axes j

def MerRows (U : Matrix (Fin l) (Fin r) D.Field) (F : Space n → Rect l r) : Prop :=
  ∀ a b, D.Mer (U a b) (fun z => F z a b)

theorem mer_rows (U : Matrix (Fin l) (Fin r) D.Field) : ∃ F, D.MerRows U F := by
  choose f hf _ using fun a b => D.meromorphic (U a b)
  exact ⟨fun z a b => f a b z,hf⟩

variable {D} {V : D.Actions r}

theorem MerRows.recover {U : Matrix (Fin l) (Fin r) D.Field} {W : Matrix (Fin r) (Fin l) D.Field}
    {F : Space n → Rect l r} {G : Space n → Rect r l} (hF : D.MerRows U F) (hG : D.MerRows W G)
    (h : W*U = 1) : ∀ᶠ z in D.generic, G z * F z = 1 := by
  have he : ∀ᶠ z in D.generic, ∀ a b, (G z * F z) a b = (1 : Mat r) a b := by
    simp only [eventually_all]
    intro a b
    have ht := Mer.sum Finset.univ fun t _ => (hG a t).mul (hF t b)
    change D.Mer ((W*U) a b) (fun z => (G z * F z) a b) at ht
    have hh : D.Mer ((1 : Matrix (Fin r) (Fin r) D.Field) a b) (fun _ => (1 : Mat r) a b) := by
      by_cases e : a=b <;> simp only [Matrix.one_apply,e,↓reduceIte]
      · exact Mer.one
      · exact Mer.zero
    exact ht.observe hh (by rw [h])
  filter_upwards [he] with z hz
  ext a b
  exact hz a b

variable (G : D.LocalSheet (D.idx j) V)
    (hV : D.MerRows (V (D.order.symm (D.idx j))) (S.left (D.idx j)))

include hV in
theorem local_sheet_rule {F : Space n → Rect G.size r} {H : Space n → Mat G.size}
    (hf : D.MerRows G.rows F) (hh : D.Specs (D.idx j) (LocalSheet.limiting G) H) :
    ∀ᶠ z in D.generic, md D.s (D.idx j) F z + F z * S.left (D.idx j) z = H z * F z := by
  let i := D.idx j
  have hi : i.val < D.s := j.isLt
  have he : ∀ᶠ z in D.generic, ∀ a b, mixed D.s (fun y => F y a b) z i +
      (F z * S.left i z) a b = (H z * F z) a b := by
    simp only [eventually_all]
    intro a b
    have hd : D.Mer (D.calculus.diff (D.order.symm i) (G.rows a b))
        (fun z => mixed D.s (fun y => F y a b) z i) := by
      refine (D.mer_derivative i hi (hf a b)).congr ?_
      filter_upwards [D.mer_analytic (hf a b)] with z hz
      rw [mixed_direction hz.differentiableAt,multiplier,ite_eq_left hi]
      rfl
    have ht := hd.add (Mer.sum Finset.univ fun t _ => (hf a t).mul (hV t b))
    have hu := Mer.sum Finset.univ fun t _ => (hh a t).mer.mul (hf t b)
    exact ht.observe hu (LocalSheet.equation G a b)
  filter_upwards [he] with z hz
  ext a b
  exact hz a b

include hV in
theorem transversal_sheet (hr : G.Residues D.embed) :
    ∃ F : Transversal S j G.size, RationalSpectrum (F.left F.center) := by
  let i := D.idx j
  obtain ⟨H,hH,he⟩ := LocalSheet.specialization G j.isLt hr
  obtain ⟨F,hF⟩ := D.mer_rows G.rows
  obtain ⟨K,hK⟩ := D.mer_rows G.recover
  have hd : ∀ᶠ z in D.generic, z ∈ regularDisc n D.s 16 := by
    have hz : polydisc n 16 ∈ 𝓝 (0 : Space n) :=
      Cover.disc_open.mem_nhds (fun _ => by simp)
    filter_upwards [D.near_le _ hz,eventually_all.mpr D.generic_coord] with z hz h
    exact ⟨hz,fun t _ => h t⟩
  have ha : ∀ᶠ z in D.generic, ∀ a b, AnalyticAt ℂ (fun y => F y a b) z := by
    simp only [eventually_all]
    exact fun a b => D.mer_analytic (hF a b)
  have hb : ∀ᶠ z in D.along i, ∀ a b, AnalyticAt ℂ (fun y => H y a b) z := by
    simp only [eventually_all]
    exact fun a b => (hH a b).analytic
  have hc := hF.recover hK G.identity
  have ht := local_sheet_rule S j G hV hF hH
  obtain ⟨x,hx,h⟩ := D.on_axis i ((hb.and he).and (D.off_axis i (hd.and (ha.and (hc.and ht)))))
  have h₀ := h.self_of_nhds
  let T : Transversal S j G.size := ⟨x,hx,F,K,H,h₀.1.1,h.mono fun _ hv => hv.2⟩
  exact ⟨T,h₀.1.2 hx⟩

include hV in
theorem quasi_of_sheet (hr : G.Residues D.embed) : QuasiUnipotent (S.monodromy j) := by
  obtain ⟨T,hT⟩ := transversal_sheet S j G hV hr
  exact T.quasi hT

end SharpPeriods.AlgebraicChart.Affine.Disc

end

/-!
## The global graph theorem for projective logarithmic systems

A projective logarithmic extension with commuting
rational residues produces the compact parts and all
monodromy estimates on the full principal open.
No alteration chart, local gauge, fundamental solution
or monodromy matrix is an input of the cover theorem.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.Exponential SharpPeriods.AlgebraicChart
open SharpPeriods.Horizontal.Principal
open scoped Topology

namespace SharpPeriods.Alteration.Projective.Window

variable {n r l : ℕ} {P : CPoly n} (W : Window P) (C : Ordinary.Numerators n r)

theorem center_sheet (Y : Logarithmic P C) (hr : Y.Residues) (D : W.V.Disc) (i : Fin n) :
    ∃ F : D.LocalSheet i (W.action D C), F.Residues D.embed := by
  obtain ⟨F,hF⟩ := Y.centered (W.pulls D C) hr (W.local_scalars D (D.prime i))
  have he : (W.up D).comp coefficients = D.embed := RingHom.ext (W.up_C D)
  exact ⟨F,he ▸ hF⟩

variable {B : Ordinary n r} {U : Set (Space (n+W.a))} {hu : IsOpen U}
    (M : (W.V.cut U hu).Model B l)

theorem mer_action (h : B.OnPrincipal P C) (hπ : M.map = W.map)
    (X : (W.V.cut U hu).Disc) (j : Fin X.s) :
    let D := Affine.widen X
    D.MerRows (W.action D C (D.order.symm (D.idx j))) ((M.chart X).system.left (D.idx j)) := by
  let D := Affine.widen X
  let t := X.order.symm (X.idx j)
  have he : X.order t = X.idx j := X.order.apply_symm_apply _
  have hz : ∀ᶠ z in D.generic, z ∈ regularDisc n X.s 32 := by
    filter_upwards [Affine.Disc.large_near.filter_mono (D.near_le _),eventually_all.mpr D.generic_coord] with z hz hc
    exact ⟨hz,fun i _ => hc i⟩
  change D.MerRows (W.action D C t) ((M.chart X).system.left (X.idx j))
  intro a b
  refine (D.mer_of_link (W.supported D) (W.linked D C h t a b)).congr ?_
  filter_upwards [hz] with z h'
  have ht : X.factor t (X.lift z) = 1 := by rw [Affine.Disc.factor,he,ite_eq_left (show (X.idx j).val < X.s from j.isLt)]
  have hh := M.coeff_order X h' t
  rw [he,ht,one_smul,hπ] at hh
  exact congrArg (fun Y : Mat r => Y a b) hh.symm

theorem quasi (h : B.OnPrincipal P C) (Y : Logarithmic P C) (hr : Y.Residues) (hπ : M.map = W.map)
    (X : (W.V.cut U hu).Disc) (j : Fin X.s) : QuasiUnipotent ((M.chart X).system.monodromy j) := by
  let D := Affine.widen X
  obtain ⟨F,hF⟩ := W.center_sheet C Y hr D (D.idx j)
  exact Affine.Disc.quasi_of_sheet (D := D) (M.chart X).system j F (W.mer_action C M h hπ X j) hF

theorem models (h : B.OnPrincipal P C) (Y : Logarithmic P C) (hr : Y.Residues) :
    W.V.LocalModels B W.map W.K := by
  intro x hx
  obtain ⟨U,hu,hx',l,M,hM⟩ := W.regularization C h Y x (W.B.part hx)
  exact ⟨U,hu,hx',l,M,hM,fun X i => (W.quasi C M h Y hr hM X i).circle⟩

end SharpPeriods.Alteration.Projective.Window

namespace SharpPeriods.Horizontal.Principal

variable {n r k d : ℕ} {P : CPoly n} {C : Ordinary.Numerators n r} {B : Ordinary n r}

theorem cover (hp : P ≠ 0) (h : B.OnPrincipal P C) (Y : Logarithmic P C) (hr : Y.Residues) :
    ∃ b₀, ∀ b ≥ b₀, Nonempty (PrincipalCover B P b) := by
  obtain ⟨T⟩ := Alteration.Projective.atlas hp
  exact ⟨T.degrees,fun _ h' => T.principal_cover B (fun i => (T.W i).models C h Y hr) h'⟩

theorem family (hp : P ≠ 0) (h : B.OnPrincipal P C) (Y : Logarithmic P C) (hr : Y.Residues) :
    ∃ b₀, ∀ b ≥ b₀, ∀ (I : Input k n d b), MapsTo (baseMap I.map) I.source {x | eval x P ≠ 0} →
      ∃ t, Nonempty (Family B I t) := by
  obtain ⟨b,hb⟩ := cover hp h Y hr
  refine ⟨b,fun b' h' I hI => ?_⟩
  obtain ⟨L⟩ := hb b' h'
  exact ⟨L.count,⟨L.family I hI⟩⟩

/-- The scale is uniform in the real pullback and the pairing
of fixed dimensions and degrees, and in all horizontal sections. -/
theorem graph_of_cover (h : ∃ b₀, ∀ b ≥ b₀, Nonempty (PrincipalCover B P b))
    (k d b v e : ℕ) :
    ∃ J : ℕ, ∀ (I : Input k n d b), MapsTo (baseMap I.map) I.source {x | eval x P ≠ 0} →
      ∀ (Q : Pairing k r v e) (X : RealSpace k → Horizontal.Vector r),
        Q.regular I.source → B.RealSolution I.source (baseMap I.map) X →
        Psi ((v+v)+k) (valueGraph I.source (Q.value X)) (Family.formatCap J) (Family.degreeCap J) := by
  obtain ⟨b₀,hb⟩ := h
  let c := max b₀ b
  obtain ⟨S⟩ := hb c (le_max_left ..)
  choose L hl using fun i => (S.part i).scale_exists
  let J := v+e+k+n+r+d+c+S.count+Finset.univ.sup L
  refine ⟨J,fun I hI Q X hQ hX => ?_⟩
  let I' : Input k n d c := ⟨I.source,I.map,I.regular,
    fun i => ⟨(I.degrees i).1.trans (le_max_right ..),(I.degrees i).2.trans (le_max_right ..)⟩,I.signs⟩
  let T := S.family I' hI
  have hT : T.Scale J := by
    refine ⟨by unfold J; omega,by unfold J; omega,by unfold J; omega,by unfold J; omega,by unfold J; omega,
      by unfold J; omega,?_⟩
    exact fun i => (hl i).mono ((Finset.le_sup (f := L) (Finset.mem_univ i)).trans (Nat.le_add_left ..))
  exact T.uniform_cost hT (by unfold J; omega) (by unfold J; omega) Q hQ hX

theorem graph_cost (hp : P ≠ 0) (h : B.OnPrincipal P C) (Y : Logarithmic P C) (hr : Y.Residues)
    (k d b v e : ℕ) :
    ∃ J : ℕ, ∀ (I : Input k n d b), MapsTo (baseMap I.map) I.source {x | eval x P ≠ 0} →
      ∀ (Q : Pairing k r v e) (X : RealSpace k → Horizontal.Vector r),
        Q.regular I.source → B.RealSolution I.source (baseMap I.map) X →
        Psi ((v+v)+k) (valueGraph I.source (Q.value X)) (Family.formatCap J) (Family.degreeCap J) :=
  graph_of_cover (cover hp h Y hr) k d b v e

end SharpPeriods.Horizontal.Principal