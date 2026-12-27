import Delone.Radius
import Delone.Products
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The 64 labels are joint across the blocks. The input allows a different
spectral resolution for each quotient, even when the blocks are not orthogonal. -/
noncomputable section
namespace Delone
open Real Finset
variable {h d : ℕ}

abbrev Phase := Set.Ico (0:ℝ) (2*π)

theorem width_pos : 0 < 2*π/64 := by positivity

def sector (x : Phase) : Fin 64 :=
  ⟨⌊x.val/(2*π/64)⌋₊,by
    apply (Nat.floor_lt (div_nonneg x.property.1 width_pos.le)).mpr
    apply (div_lt_iff₀ width_pos).mpr
    norm_num
    linarith [x.property.2]⟩

theorem sector_mem (x : Phase) :
    ((sector x).val:ℝ)*(2*π/64) ≤ x.val ∧ x.val < ((sector x).val+1:ℝ)*(2*π/64) :=
  ⟨(le_div_iff₀ width_pos).mp (Nat.floor_le (div_nonneg x.property.1 width_pos.le)),
   (div_lt_iff₀ width_pos).mp (Nat.lt_floor_add_one _)⟩

theorem sector_close {x y : Phase} (same : sector x = sector y) :
    2*(1-cos (x.val-y.val)) ≤ (1/8:ℝ)^2 := by
  have a := sector_mem x
  rw [same] at a
  have b := sector_mem y
  have gap : |(x.val-y.val)/2| ≤ 1/16 := by
    rw [abs_le]
    constructor <;> linarith [pi_lt_four]
  have s := Real.abs_sin_le_abs.trans gap
  have t := Real.sin_sq_eq_half_sub ((x.val-y.val)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at t
  nlinarith [sq_le_sq.mpr (s.trans (le_abs_self _))]

def Spectrum {G : Type} [Group G] (A : G →* Orth d) (h : ℕ) :=
  ∃ θ : G → Fin h → Phase, ∀ a b : G, ∀ v : E d, ∃ w : Fin h → ℝ,
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = ‖v‖^2 ∧
      ‖A (a⁻¹*b) v-v‖^2 =
        ∑ i, 2*(1-cos ((θ a i).val-(θ b i).val))*w i

theorem spectral_size {G : Type} [Group G] (U : Subgroup (Orth d)) (sep : Separated U)
    (f : G →* U) (inj : Function.Injective f) (s : Spectrum (U.subtype.comp f) h) :
    Nat.card G ≤ 2^(6*h) := by
  obtain ⟨θ,witness⟩ := s
  let label := fun a i => sector (θ a i)
  have k : Function.Injective label := by
    intro a b e
    have small : Dev (f (a⁻¹*b)).val (1/8) := by
      intro v
      obtain ⟨w,p,sw,energy⟩ := witness a b v
      have h1 : ‖(f (a⁻¹*b)).val v - v‖^2 ≤ (1/8 * ‖v‖)^2 := by
        change ‖(U.subtype.comp f) (a⁻¹*b) v - v‖^2 ≤ _
        rw [energy,mul_pow,← sw,mul_sum]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sector_close (congrFun e i)) (p i)
      exact le_of_sq_le_sq h1 (by positivity)
    have one := sep _ (f (a⁻¹*b)).property small
    have z : f (a⁻¹*b) = f 1 := by rw [map_one]; exact Subtype.ext one
    exact inv_mul_eq_one.mp (inj z)
  have b := Nat.card_le_card_of_injective label k
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin] at b
  rw [pow_mul]
  exact b

end Delone
