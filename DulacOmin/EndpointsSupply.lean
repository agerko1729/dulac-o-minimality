module

public import DulacOmin.EndpointsCompact
public import DulacOmin.EndpointsDomains
public import DulacOmin.FamiliesDefinable

@[expose] public section

/-!
# Transfer rules with definable atoms

We shrink the ordinary parameter domain before making the endpoint an atom.
Analyticity through the finite boundary comes from the source corner theorems.
There is no need to show that the initial class of atoms is contained in the
new class of definable atoms.
-/

noncomputable section
open Set Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge

namespace DulacOmin

variable {T : Set Atom} {Q : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {O O' : Domain Q} {K K' : Set Q} {m n : ℕ} {ρ R : ℝ}

private theorem atom_code (a : Atom) (A : Chart T a.box) (h : Code T a.box a.f) :
    Code (defAtoms T) a.box a.f :=
  Code.atom (a := a) (.transfer (A.graph a.analytic h))

private def restrictEnvelope {f : KernelArg Q n → ℝ} {E : Profile n}
    (G : Envelope f K ρ R E) (h : K' ⊆ K) : Envelope f K' ρ R E where
  analytic _ hx := G.analytic _ ⟨h hx.1, hx.2⟩
  radius := G.radius
  cap := G.cap
  pos := G.pos
  small := G.small
  C := G.C
  nonneg := G.nonneg
  gain := G.gain
  bound a ha := G.bound a (h ha)

private def restrictBox {B : Box Q n} (A : B.Kit O K ρ R) (h : closure O'.U ⊆ O.U) :
    B.Kit O' (closure O'.U) ρ R where
  regular _ hx := A.regular _ ⟨A.subset (h hx.1), hx.2⟩
  subset := subset_closure
  cap := A.cap
  pos := A.pos
  small := A.small
  one := A.one
  solves b _ hx := A.solves b ⟨A.subset (h hx.1), hx.2⟩
  room b p hx := A.room b p ⟨A.subset (h hx.1), hx.2⟩

private def restrictRoot {B : Damped Q n} (A : B.Kit O K ρ R) (h : closure O'.U ⊆ O.U) :
    B.Kit O' (closure O'.U) ρ R where
  regular := ⟨fun _ hx => A.regular.1 _ ⟨A.subset (h hx.1), hx.2⟩,
    fun _ hx => A.regular.2.1 _ ⟨A.subset (h hx.1), hx.2⟩,
    fun _ hx => A.regular.2.2 _ ⟨A.subset (h hx.1), hx.2⟩⟩
  subset := subset_closure
  cap := A.cap
  pos := A.pos
  small := A.small
  solves _ hx := A.solves ⟨A.subset (h hx.1), hx.2⟩

private def restrictLarge {B : Box Q n} (A : Additive.Kit B O K ρ R)
    (h : closure O'.U ⊆ O.U) : Additive.Kit B O' (closure O'.U) ρ R where
  G := restrictEnvelope A.G (h.trans A.subset)
  subset := subset_closure
  low := A.low + 1
  width := A.width / 2
  nonneg := (add_pos_of_nonneg_of_pos A.nonneg zero_lt_one).le
  pos := half_pos A.pos
  small := (half_le_self A.pos.le).trans A.small

private def restrictAnnulus {S : Profile m} {E : Profile n} {β : Amplitudes n}
    {f : KernelArg (Q × Amplitudes m) n → ℝ} {d : ℝ}
    (A : Additive.Annulus.Kit f K d ρ R S E β) (h : K' ⊆ K) :
    Additive.Annulus.Kit f K' d ρ R S E β where
  G := restrictEnvelope A.G (fun _ hx => ⟨h hx.1, hx.2⟩)
  slowPos := A.slowPos
  low := A.low
  positive := A.positive
  slope := A.slope

/-- All endpoint rules can be supplied by atoms with definable graphs. -/
theorem supply_definable (h : Supply T) : Supply (defAtoms T) where
  box Q n B p hg hf := by
    obtain ⟨O, K, ρ, A, hp, _, hc⟩ := h.box Q B hg hf
    obtain ⟨D, hp', hm, _, hD, ⟨C⟩⟩ := small_chart (T := T) (O.isOpen.mem_nhds hp)
    let G := restrictBox A hD
    refine ⟨D, closure D.U, ρ, G, hp', hm, fun b => ?_⟩
    have hs : (G.domain b).U ⊆ (A.domain b).U := by
      intro w hw
      have he := (box_mem G b w).mp hw
      exact (box_mem A b w).mpr ⟨hD (subset_closure he.1), he.2⟩
    exact atom_code (boxAtom G isClosed_closure b) (boxChart G b C) ((hc b).mono hs)
  root Q n B p hw hg hf hu hu' := by
    obtain ⟨O, K, ρ, A, hp, _, hc⟩ := h.root Q B hw hg hf hu hu'
    obtain ⟨D, hp', hm, _, hD, ⟨C⟩⟩ := small_chart (T := T) (O.isOpen.mem_nhds hp)
    let G := restrictRoot A hD
    refine ⟨D, closure D.U, ρ, G, hp', hm, ?_⟩
    have hs : (G.domain Domain.whole).U ⊆ (A.domain Domain.whole).U := by
      intro w hh
      have he := (root_mem G hw w).mp hh
      exact (root_mem A hw w).mpr ⟨hD (subset_closure he.1), he.2⟩
    exact atom_code (rootAtom G isClosed_closure Domain.whole) (rootChart G hw C) (hc.mono hs)
  large Q n B up p hg hf := by
    obtain ⟨O, K, ρ, A, hp, _, hc⟩ := h.large Q B up hg hf
    obtain ⟨D, hp', hm, _, hD, ⟨C⟩⟩ := small_chart (T := T) (O.isOpen.mem_nhds hp)
    let G := restrictLarge A hD
    have hq : 0 < G.low := add_pos_of_nonneg_of_pos A.nonneg zero_lt_one
    have hw : G.width < 1/2 := (half_lt_self A.pos).trans_le A.small
    refine ⟨D, closure D.U, ρ, G, hp', hm, ?_⟩
    have hs : G.domain.U ⊆ A.domain.U := by
      intro w hh
      obtain ⟨hx, ha, hv, hz⟩ := (Additive.mem_inputBox D G.positive G.G.pos w).mp hh
      obtain ⟨h₁, h₂, h₃⟩ := (Additive.mem_domain _ _ G.pos.le).mp hv
      refine (Additive.mem_inputBox O A.positive A.G.pos w).mpr
        ⟨hD (subset_closure hx), ha, (Additive.mem_domain _ _ A.pos.le).mpr ?_, hz⟩
      exact ⟨(lt_add_one A.low).trans h₁, h₂, h₃.trans (half_lt_self A.pos)⟩
    exact atom_code (largeAtom G isClosed_closure hq hw up) (largeChart G C) (hc.mono hs)
  two Q m n D p f hpure hl hf := by
    obtain ⟨O, K, d, ρ, G, hp, _, hs, hd, hc⟩ := h.two Q D hpure hl hf
    obtain ⟨U, hp', hm, _, hU, ⟨C⟩⟩ := small_chart (T := T) (O.isOpen.mem_nhds hp)
    let H : Envelope f (TwoClock.working (closure U.U) d) ρ ρ D.envelope :=
      restrictEnvelope G (fun _ hx => ⟨hs (hU hx.1), hx.2⟩)
    refine ⟨U, closure U.U, d, ρ, H, hp', hm, subset_closure, hd, ?_⟩
    have hs' : (D.domain U d H.cap).U ⊆ (D.domain O d G.cap).U := by
      intro w hw
      have he := (D.mem_domain U hd H.pos w).mp hw
      exact (D.mem_domain O hd G.pos w).mpr ⟨hU (subset_closure he.1), he.2⟩
    by_cases hn : D.region.U.Nonempty
    · obtain ⟨A⟩ := cone_chart (T := T) D hn
      exact atom_code (coneAtom D H isClosed_closure (O := U) subset_closure hd)
        (twoChart D hd H.pos C A) (hc.mono hs')
    apply (Code.const (0 : ℝ)).congr (D.domain U d H.cap).isOpen
    intro w hw
    exact (hn ⟨_, ((D.mem_domain U hd H.pos w).mp hw).2.2.2.1⟩).elim
  annulus Q m n S E β p f hg hh hb hf := by
    obtain ⟨O, K, d, ρ, G, δ, hp, _, hs, hd, hd', hc⟩ := h.annulus Q S E β hg hh hb hf
    obtain ⟨U, hp', hm, _, hU, ⟨C⟩⟩ := small_chart (T := T) (O.isOpen.mem_nhds hp)
    let H := restrictAnnulus G (hU.trans hs)
    refine ⟨U, closure U.U, d, ρ, H, δ, hp', hm, subset_closure, hd, hd', ?_⟩
    have hs' : (H.dom U δ).U ⊆ (G.dom O δ).U := by
      intro w hw
      have he := (H.mem_dom U δ w).mp hw
      exact (G.mem_dom O δ w).mpr ⟨hU (subset_closure he.1), he.2⟩
    exact atom_code (annulusAtom H isClosed_closure (O := U) subset_closure hd hd')
      (annulusChart H hd C) (hc.mono hs')

end DulacOmin
