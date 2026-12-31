import Delone.Refine
import Delone.Sectors
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! Isometries that are scalar on every summand of a decomposition. The summands need
not be orthogonal. Sixty-four labels per summand separate the elements. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset Module
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem scalar_norm {g : Iso V} {v : V} {μ : ℂ} (hv : v ≠ 0) (h : g v = μ • v) : ‖μ‖ = 1 := by
  have e := g.norm_map v
  rw [h, norm_smul] at e
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (e.trans (one_mul _).symm)

theorem eigen_orthogonal {g : Iso V} {v w : V} {μ ν : ℂ} (ne : μ ≠ ν) (hv : g v = μ • v)
    (hw : g w = ν • w) : inner ℂ v w = 0 := by
  by_cases v0 : v = 0
  · rw [v0, inner_zero_left]
  have n := scalar_norm v0 hv
  have e := g.inner_map_map v w
  rw [hv, hw, inner_smul_left, inner_smul_right] at e
  by_contra z
  apply ne
  have k : (starRingEnd ℂ) μ * ν = 1 := by
    apply mul_right_cancel₀ z
    rw [one_mul, mul_assoc]; exact e
  have k' : μ * (starRingEnd ℂ) μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n]; norm_num
  calc μ = μ * ((starRingEnd ℂ) μ * ν) := by rw [k, mul_one]
    _ = ν := by rw [← mul_assoc, k', one_mul]

/-- Scalars close to one on every summand give an isometry close to the identity. -/
theorem block_near {S : Set (Submodule ℂ V)} (top : sSup S = ⊤) (g : Iso V) (μ : S → ℂ)
    [Finite S] {ε : ℝ} (e0 : 0 ≤ ε) (act : ∀ W : S, ∀ w ∈ W.val, g w = μ W • w)
    (small : ∀ W, ‖μ W - 1‖ ≤ ε) : Near g ε := by
  have := Fintype.ofFinite S
  let M : Finset ℂ := univ.image μ
  let E : M → Submodule ℂ V := fun m => (lm g).eigenspace m.val
  have mem {m : M} {v : V} : v ∈ E m ↔ g v = m.val • v := Module.End.mem_eigenspace_iff
  have orth : OrthogonalFamily ℂ (fun m : M => E m) fun m => (E m).subtypeₗᵢ := by
    intro m m' ne v w
    exact eigen_orthogonal (fun e => ne (Subtype.ext e)) (mem.mp v.property) (mem.mp w.property)
  have full : ⨆ m, E m = ⊤ := by
    apply top_unique
    rw [← top]
    apply sSup_le
    intro W hW
    have hm : μ ⟨W,hW⟩ ∈ M := mem_image_of_mem μ (mem_univ _)
    exact le_trans (fun w hw => (mem (m := ⟨_,hm⟩)).mpr (act ⟨W,hW⟩ w hw)) (le_iSup E ⟨_,hm⟩)
  intro v
  have hv : v ∈ ⨆ m ∈ (univ : Finset M), E m := by
    have : v ∈ ⨆ m, E m := full ▸ Submodule.mem_top
    simpa using this
  obtain ⟨p,hp⟩ := (Submodule.mem_iSup_finset_iff_exists_sum E v).mp hv
  have n1 := orth.norm_sum p univ
  let q : ∀ m : M, E m := fun m => (m.val-1) • p m
  have n2 := orth.norm_sum q univ
  have s1 : ∑ m, (E m).subtypeₗᵢ (p m) = v := hp
  have s2 : ∑ m, (E m).subtypeₗᵢ (q m) = g v - v := by
    rw [← s1, map_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    change (m.val-1) • (p m : V) = g (p m : V) - (p m : V)
    rw [mem.mp (p m).property, sub_smul, one_smul]
  rw [s1] at n1
  rw [s2] at n2
  apply le_of_sq_le_sq _ (mul_nonneg e0 (norm_nonneg v))
  rw [n2, mul_pow, n1, mul_sum]
  apply sum_le_sum
  intro m _
  change ‖(m.val-1) • p m‖^2 ≤ _
  rw [norm_smul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  obtain ⟨W,_,hW⟩ := mem_image.mp m.property
  rw [← hW]
  exact pow_le_pow_left₀ (norm_nonneg _) (small W) 2

/-- The argument, moved to the half-open interval used by the labels. -/
def phase (μ : ℂ) : Phase :=
  ⟨Real.pi - Complex.arg μ,by
    have := Complex.arg_le_pi μ
    have := Complex.neg_pi_lt_arg μ
    constructor <;> linarith⟩

theorem phase_close {μ ν : ℂ} (hm : ‖μ‖ = 1) (hn : ‖ν‖ = 1) (same : sector (phase μ) = sector (phase ν)) :
    ‖μ⁻¹*ν - 1‖ ≤ 1/8 := by
  have m0 : μ ≠ 0 := by rintro rfl; simp at hm
  have h := sector_close same
  have e : (phase μ).val - (phase ν).val = Complex.arg ν - Complex.arg μ := by
    change (Real.pi - _) - (Real.pi - _) = _; ring
  rw [e] at h
  have k : ‖μ⁻¹*ν-1‖ = ‖ν-μ‖ := by
    have : μ⁻¹*ν-1 = μ⁻¹*(ν-μ) := by rw [mul_sub, inv_mul_cancel₀ m0]
    rw [this, norm_mul, norm_inv, hm, inv_one, one_mul]
  have cm := Complex.norm_mul_exp_arg_mul_I μ
  have cn := Complex.norm_mul_exp_arg_mul_I ν
  rw [hm] at cm
  rw [hn] at cn
  have re1 : μ.re = Real.cos (Complex.arg μ) := by
    rw [Complex.cos_arg m0, hm, div_one]
  have im1 : μ.im = Real.sin (Complex.arg μ) := by rw [Complex.sin_arg, hm, div_one]
  have n0 : ν ≠ 0 := by rintro rfl; simp at hn
  have re2 : ν.re = Real.cos (Complex.arg ν) := by
    rw [Complex.cos_arg n0, hn, div_one]
  have im2 : ν.im = Real.sin (Complex.arg ν) := by rw [Complex.sin_arg, hn, div_one]
  rw [k]
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_trans (le_of_eq _) h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    re1, re2, im1, im2, Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq (Complex.arg μ), Real.sin_sq_add_cos_sq (Complex.arg ν)]

/-- A separated group that is scalar on each of h nonzero summands has at most 64 to the h elements. -/
theorem scalar_size [FiniteDimensional ℂ V] {E : Type*} [Group E] (ρ : E →* Iso V)
    (sep : ∀ g, Near (ρ g) (1/8) → g = 1) {S : Finset (Submodule ℂ V)}
    (split : Splitting (S : Set (Submodule ℂ V)))
    (sc : ∀ g, ∀ W ∈ S, ∃ μ : ℂ, ∀ w ∈ W, ρ g w = μ • w) : Nat.card E ≤ 2^(6*S.card) := by
  choose μ hμ using sc
  have norm1 (g : E) (W : S) : ‖μ g W W.property‖ = 1 := by
    have : W.val ≠ ⊥ := fun e => split.2.2 (e ▸ W.property)
    obtain ⟨w,hw,w0⟩ := (Submodule.ne_bot_iff _).mp this
    exact scalar_norm w0 (hμ g W W.property w hw)
  let label : E → S → Fin 64 := fun g W => sector (phase (μ g W W.property))
  have inj : Function.Injective label := by
    intro a b e
    have near : Near (ρ (a⁻¹*b)) (1/8) := by
      apply block_near (S := (S : Set (Submodule ℂ V))) split.2.1 _
        (fun W => (μ a W.val W.property)⁻¹ * μ b W.val W.property) (by norm_num)
      · intro W w hw
        have m0 : μ a W.val W.property ≠ 0 := by
          intro z
          have := norm1 a ⟨W.val,W.property⟩
          simp only [z, norm_zero] at this
          exact zero_ne_one this
        have ha := hμ a W.val W.property w hw
        have hb := hμ b W.val W.property w hw
        have ia : (ρ a)⁻¹ w = (μ a W.val W.property)⁻¹ • w := by
          have k := congrArg ((ρ a)⁻¹ ·) ha
          simp only [map_smul] at k
          have k' : (ρ a)⁻¹ (ρ a w) = w := by
            change ((ρ a)⁻¹*ρ a) w = w; rw [inv_mul_cancel]; rfl
          rw [k'] at k
          conv_rhs => rw [k, smul_smul, inv_mul_cancel₀ m0, one_smul]
        rw [map_mul, map_inv, iso_mul, hb, map_smul, ia, smul_smul, mul_comm]
      · intro W
        exact phase_close (norm1 a ⟨W.val,W.property⟩) (norm1 b ⟨W.val,W.property⟩)
          (congrFun e ⟨W.val,W.property⟩)
    exact inv_mul_eq_one.mp (sep _ near)
  have h := Nat.card_le_card_of_injective label inj
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := S), Fintype.card_coe] at h
  rw [pow_mul]
  exact h

end Delone
