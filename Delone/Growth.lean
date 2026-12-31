import Delone.Products
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A coarse absolute linear estimate suffices. No asymptotic oracle is needed. -/
noncomputable section
namespace Delone

theorem exp_cost :
    ∃ k : ℕ, ∀ b : ℕ, 2 ≤ b → Real.exp (b / Real.log b) ≤ (2:ℝ)^(k*b) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (1/Real.log 2))
  refine ⟨k,fun b hb => ?_⟩
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have u := Real.log_le_log (by norm_num : (0:ℝ) < 2) h2
  have v := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have l : Real.exp (1/Real.log 2) ≤ (2:ℝ)^k :=
    hk.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le)
  rw [pow_mul]
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le l b)
  rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) v u

/-- The multiplicity bound, for constants that come before the dimension. -/
def spare (c : ℕ) := (8*c)^2 * (8:ℕ).factorial

theorem log_eighth {b : ℕ} (pb : 1 ≤ b) : (Real.log b)^8 ≤ (8:ℕ).factorial * b := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr pb
  have h := Real.pow_div_factorial_le_exp _
    (Real.log_nonneg (by exact_mod_cast pb : (1:ℝ) ≤ b)) 8
  rw [Real.exp_log bp,div_le_iff₀ (by positivity)] at h
  rwa [mul_comm]

theorem few_copies {c b n r : ℕ} (pb : 1 ≤ b) (size : n*r ≤ 8*b)
    (green : (b:ℝ) ≤ c*(n:ℝ)*(Real.log b)^4) : r^2 ≤ spare c * b := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr pb
  have rn : (n:ℝ)*r ≤ 8*b := by exact_mod_cast size
  have aux : (r:ℝ) ≤ (8*c:ℝ)*(Real.log b)^4 := by
    apply le_of_mul_le_mul_right _ bp
    calc
      _ ≤ (r:ℝ)*(c*(n:ℝ)*(Real.log b)^4) := mul_le_mul_of_nonneg_left green (Nat.cast_nonneg _)
      _ = ((n:ℝ)*r)*((c:ℝ)*(Real.log b)^4) := by ring
      _ ≤ (8*b)*((c:ℝ)*(Real.log b)^4) := mul_le_mul_of_nonneg_right rn (by positivity)
      _ = _ := by ring
  have f : (r:ℝ)^2 ≤ (8*c:ℝ)^2 * (8:ℕ).factorial * b := by
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) aux 2)
    rw [mul_pow,← pow_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (log_eighth pb) (sq_nonneg (8*(c:ℝ))))
    exact le_of_eq (by ring)
  unfold spare
  exact_mod_cast f

/-- In large dimensions the alternating subgroup has large degree. -/
theorem large_degree {c b n : ℕ} (pb : 1 ≤ b) (big : (7*c)^2*(8:ℕ).factorial < b)
    (green : (b:ℝ) ≤ c*(n:ℝ)*(Real.log b)^4) : 7 ≤ n := by
  by_contra! small
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr pb
  have n7 : (n:ℝ) ≤ 7 := by exact_mod_cast small.le
  have h : (b:ℝ) ≤ (7*c:ℝ)*(Real.log b)^4 := green.trans (by
    have : (c:ℝ)*n ≤ 7*c := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right n7 (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right this (by positivity))
  have s := pow_le_pow_left₀ bp.le h 2
  rw [mul_pow, ← pow_mul] at s
  have t := s.trans (mul_le_mul_of_nonneg_left (log_eighth pb) (sq_nonneg (7*(c:ℝ))))
  have u : (b:ℝ) ≤ (7*c:ℝ)^2*(8:ℕ).factorial := by
    apply le_of_mul_le_mul_right _ bp
    calc (b:ℝ)*b = b^2 := (sq _).symm
      _ ≤ _ := t
      _ = _ := by ring
  have : b ≤ (7*c)^2*(8:ℕ).factorial := by exact_mod_cast u
  omega

end Delone
