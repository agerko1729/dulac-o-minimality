module

public import DulacOmin.IndexDisk
public import DulacOmin.FamiliesComponents
public import DulacOmin.FamiliesCone
public import DulacOmin.FamiliesPolynomial

@[expose] public section

/-!
# Selecting parameters by the index

Following the index argument of *A common o-minimal structure for Dulac maps and
first returns*, use finite definable components in
the space of parameters, centers and isolating radii. The index is
locally constant there. Coefficient variables also allow the given
field to depend discontinuously on the family parameter.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge Hilbert16.Connector
namespace DulacOmin.Index

variable {T : Set Atom}

theorem Nonpositive.finite {V : Plane → Plane} {G : Set Plane}
    (hn : Nonpositive V G) (hc : ComponentTheorem T) (hv : DefMap T univ V) (hg : Definable T G) :
    {x ∈ G | V x = 0}.Finite := by
  let Z := {x ∈ G | V x = 0}
  have hz : Definable T Z := hg.inter (hv.test Definable.origin)
  apply (hc hz).1.of_finite_image
  intro x hx y hy he
  obtain ⟨r, hr, _⟩ := hn _ hx.1 hx.2
  have hu : {w : Z | w.val = x} = {w : Z | ‖vec (w.val - x)‖ < r} := by
    ext w
    constructor
    · intro hw
      change w.val = x at hw
      simpa [hw] using hr.1
    intro hw
    exact not_not.mp fun h => (hr.2 _ hw.le).2 h w.property.2
  have hcl : IsClopen {w : Z | w.val = x} := by
    refine ⟨isClosed_eq continuous_subtype_val continuous_const, ?_⟩
    rw [hu]
    exact isOpen_lt (vec.continuous.comp (continuous_subtype_val.sub continuous_const)).norm
      continuous_const
  have hmem : y ∈ connectedComponentIn Z x := he.symm ▸ mem_connectedComponentIn hy
  rw [connectedComponentIn_eq_image hx] at hmem
  obtain ⟨v, hv', rfl⟩ := hmem
  exact (hcl.connectedComponent_subset (x := ⟨x, hx⟩) rfl hv').symm

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {G : Set (A × Plane)}

private theorem norm_le {f : A → Plane} {g : A → ℝ} (hf : DefMap T univ f) (hg : DefMap T univ g) :
    Definable T {a | ‖vec (f a)‖ ≤ g a} := by
  have h : Definable T {a | ¬ g a < 0 ∧
      ¬ g a * g a < (f a).1 * (f a).1 + (f a).2 * (f a).2} :=
    (hg.less (DefMap.const 0)).compl.inter
      ((hg.smul hg).less ((hf.fst.smul hf.fst).add (hf.snd.smul hf.snd))).compl
  have hs (y : Plane) : ‖vec y‖ ^ 2 = y.1 * y.1 + y.2 * y.2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  simp only [not_lt, ← hs] at h
  simp only [← pow_two] at h
  convert h using 1
  ext a
  change ‖vec (f a)‖ ≤ g a ↔ 0 ≤ g a ∧ ‖vec (f a)‖ ^ 2 ≤ g a ^ 2
  constructor
  · intro ha
    exact ⟨(norm_nonneg _).trans ha, pow_le_pow_left₀ (norm_nonneg _) ha _⟩
  rintro ⟨h₁, h₂⟩
  exact (sq_le_sq₀ (norm_nonneg _) h₁).mp h₂

theorem isolates_definable (hv : DefMap T univ V) (hg : Definable T G) :
    Definable T {w : (A × Plane) × ℝ |
      Isolates (fun y => V (w.1.1, y)) (Cone.fibre G w.1.1) w.1.2 w.2} := by
  let k := DefMap.var (T := T) (X := ((A × Plane) × ℝ) × Plane)
  let j := k.fst.fst.fst.pair k.snd
  let h := k.snd.sub k.fst.fst.snd
  have hd : Definable T {w : ((A × Plane) × ℝ) × Plane | w.2 ≠ w.1.1.2} := by
    have hh : Definable T {w : ((A × Plane) × ℝ) × Plane | w.2 - w.1.1.2 ≠ 0} :=
      (h.test Definable.origin).compl
    simpa only [ne_eq, sub_eq_zero] using hh
  exact (Definable.positive.pull (ContinuousLinearMap.snd ℝ (A × Plane) ℝ)).inter
    ((norm_le h k.fst.snd).imp ((j.test hg).inter
      (hd.imp ((j.map hv).test Definable.origin).compl))).every

theorem nonpositive_definable_of_continuous (hc : ComponentTheorem T)
    (hv : DefMap T univ V) (hg : Definable T G) (hV : Continuous V) :
    Definable T {a | Nonpositive (fun y => V (a, y)) (Cone.fibre G a)} := by
  let S := {w : (A × Plane) × ℝ |
    Isolates (fun y => V (w.1.1, y)) (Cone.fibre G w.1.1) w.1.2 w.2}
  let U := {w ∈ S | diskIndex (fun y => V (w.1.1, y)) w.1.2 w.2 ≤ 0}
  let M := fun w : ((A × Plane) × ℝ) × ℝ => vec (V (w.1.1.1, diskPoint w.1.1.2 w.1.2 w.2))
  have hm : Continuous M := vec.continuous.comp (hV.comp (continuous_fst.fst.fst.prodMk
    (diskPoint_cont.comp (continuous_fst.fst.snd.prodMk (continuous_fst.snd.prodMk continuous_snd)))))
  have hl : ∀ w ∈ S, Loop (fun t => M (w, t)) :=
    fun w hw => Isolates.loop hw (hV.comp (continuous_const.prodMk continuous_id))
  have hu : Definable T U := by
    apply (isolates_definable hv hg).clopen hc (fun _ hw => hw.1)
    have he : {w : S | w.val ∈ U} = (fun w : S => turn (fun t => M (w.val, t))) ⁻¹' Iic 0 :=
      Set.ext fun w => and_iff_right w.property
    rw [he]
    exact (isClopen_discrete (Iic (0 : ℤ))).preimage (family_turn hm hl).continuous
  exact (hg.imp ((hv.test Definable.origin).imp hu.ex)).every

theorem nonpositive_definable {d : ℕ} (hc : ComponentTheorem T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V) (hg : Definable T G) :
    Definable T {a | Nonpositive (fun y => V (a, y)) (Cone.fibre G a)} := by
  let k := DefMap.var (T := T) (X := (A × Data d) × Plane)
  let j := k.fst.fst.pair k.snd
  let W := fun w : (A × Data d) × Plane => system w.1.2 w.2
  have hw : DefMap T univ W := (k.fst.snd.pair k.snd).map (coefficientField_definable d)
  have hW : Continuous W :=
    (continuousOn_univ.mp (analytic_coefficientField d).continuousOn).comp
      (continuous_fst.snd.prodMk continuous_snd)
  have hnp := nonpositive_definable_of_continuous hc hw (j.test hg) hW
  have heq : Definable T {w : A × Data d | ∀ y, V (w.1, y) = system w.2 y} := by
    have he : Definable T {w : (A × Data d) × Plane | V (w.1.1, w.2) - system w.1.2 w.2 = 0} :=
      ((j.map hv).sub hw).test Definable.origin
    simpa only [sub_eq_zero] using he.every
  have he : {a | Nonpositive (fun y => V (a, y)) (Cone.fibre G a)} =
      {a | ∃ q : Data d, (∀ y, V (a, y) = system q y) ∧ Nonpositive (system q) (Cone.fibre G a)} := by
    ext a
    constructor
    · intro h
      obtain ⟨q, hq⟩ := hp a
      exact ⟨q, congrFun hq, hq ▸ h⟩
    rintro ⟨q, hq, h⟩
    change Nonpositive (fun y => V (a, y)) (Cone.fibre G a)
    exact (funext hq).symm ▸ h
  rw [he]
  exact (heq.inter hnp).ex

end DulacOmin.Index
