module
public import PuiseuxLead

/-! If the initial logarithmic speed has a rational limit, subtract
it once. Otherwise a resonance with rational exponents is impossible. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false
variable {X : Type} {l : Filter X} [l.NeBot] {x y q : X → ℝ} {b : ℝ → ℝ} {σ : ℝ}

def distanceTo (x y : X → ℝ) (b : ℝ → ℝ) (σ : ℝ) (z : X) := σ * (y z - b (x z))

def Raw (l : Filter X) (x y q : X → ℝ) (b : ℝ → ℝ) (σ : ℝ) (γ : ℚ) :=
  (∀ᶠ z in l, tilted x y q b γ z = 0) ∨
    ∃ ν j, Lead l x (distanceTo x y b σ) (tilted x y q b γ) ν j

theorem retune (hb : Germ b) (hs : σ = 1 ∨ σ = -1)
    (hu : Separated l x (distanceTo x y b σ)) (raw : ∀ γ, Raw l x y q b σ γ) :
    Annular l x y q := by
  let V := tilted x y q b
  have adjust (γ : ℚ) (z : X) : V γ z = V 0 z - (γ:ℝ) := by simp [V,tilted]
  obtain ⟨γ,hγ⟩ : ∃ γ : ℚ, ∀ c : ℚ, Tendsto (V γ) l (𝓝 (c:ℝ)) → c = 0 := by
    by_cases h : ∃ γ : ℚ, Tendsto (V 0) l (𝓝 (γ:ℝ))
    · obtain ⟨γ,hγ⟩ := h
      have hlim : Tendsto (V γ) l (𝓝 0) := by
        have hh := hγ.sub_const (γ:ℝ)
        rw [sub_self] at hh
        exact hh.congr' (.of_forall fun z => (adjust γ z).symm)
      refine ⟨γ,fun c hc => ?_⟩
      exact_mod_cast tendsto_nhds_unique hc hlim
    · exact ⟨0,fun c hc => (h ⟨c,hc⟩).elim⟩
  refine ⟨b,σ,γ,hb,hs,hu,?_⟩
  rcases raw γ with hz | ⟨ν,j,f,a,ha,hn,he⟩
  · exact .inl hz
  right
  obtain ⟨n,r,s,F,hF,hF₀,hl,hf⟩ := ha.named
  refine ⟨ν,j,n,r,s,F,hF,hF₀.symm ▸ hn,hl,?_,?_⟩
  · filter_upwards [he,hf] with z h h'
    exact h.trans (congrArg _ h')
  intro e e' i hne bad
  subst ν
  subst j
  have hlim : Tendsto (V γ) l (𝓝 a) := by
    apply ha.limit.congr'
    filter_upwards [he] with z hz
    simpa only [mono,H_zero,one_mul] using hz.symm
  let d := r i + γ*s i
  have hn' : (d:ℝ) ≠ 0 := by exact_mod_cast hne
  have heq : (d:ℝ) + (s i : ℝ)*a = 0 := by rwa [hF₀] at bad
  have hs' : (s i : ℝ) ≠ 0 := by
    intro hh
    rw [hh,zero_mul,add_zero] at heq
    exact hn' heq
  have eq : a = ((-d / s i : ℚ) : ℝ) := by
    rw [Rat.cast_div,Rat.cast_neg,eq_div_iff hs']
    linarith only [heq]
  have h := hγ _ (eq ▸ hlim)
  exact hn (by rw [eq,h,Rat.cast_zero])

end Speissegger.Puiseux
