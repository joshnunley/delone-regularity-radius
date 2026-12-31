import Delone.Radius
import Delone.Products
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The 64 labels are joint across the blocks. The
blocks need not be orthogonal. -/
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

end Delone
