import Delone.Products
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A coarse absolute linear estimate suffices. No asymptotic oracle is needed. -/
noncomputable section
namespace Delone

def JordanSize (j : ℕ → ℕ) := ∀ r, 71 ≤ r → j r ≤ (r+1).factorial

def factor (c : ℕ) := (6*c)^2 * (8:ℕ).factorial

theorem jordan_cost {j : ℕ → ℕ} (h : JordanSize j) :
    ∃ k : ℕ, ∀ r, 1 ≤ r → j r ≤ 2^(k*r^2) := by
  obtain ⟨M,hM⟩ := ((Finset.range 71).finite_toSet.image j).bddAbove
  refine ⟨max 4 M,fun r hr => ?_⟩
  by_cases b : r < 71
  · have le : j r ≤ M := hM ⟨r,Finset.mem_range.mpr b,rfl⟩
    apply le.trans (le_trans Nat.lt_two_pow_self.le _)
    exact Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  apply (h r (by omega)).trans
  apply (Nat.factorial_le_pow _).trans
  apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=r+1)).le (r+1))
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  nlinarith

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

theorem digit_bound {n a : ℕ} (code : (Fin (n/3) → Fin 3) ↪ (Fin a → Fin 3)) :
    n ≤ 3*a+2 := by
  have k := Nat.card_le_card_of_injective _ code.injective
  simp only [Nat.card_fun, Nat.card_fin] at k
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp k
  omega

theorem multiplicity {c b n a r : ℕ} (pb : 1 ≤ b) (pn : 4 ≤ n)
    (ar : a*r = b) (size : n ≤ 3*a+2)
    (green : (b:ℝ) ≤ c*(n:ℝ)*(Real.log b)^4) : r^2 ≤ factor c * b := by
  have bp : (0:ℝ) < b := Nat.cast_pos.mpr pb
  have rn : (r:ℝ)*n ≤ 6*b := by
    have aux := Nat.mul_le_mul_left r (show n ≤ 6*a by omega)
    have : r*n ≤ 6*b := by nlinarith
    exact_mod_cast this
  have aux : (r:ℝ) ≤ (6*c:ℝ)*(Real.log b)^4 := by
    apply le_of_mul_le_mul_right _ bp
    calc
      _ ≤ (r:ℝ)*(c*(n:ℝ)*(Real.log b)^4) := mul_le_mul_of_nonneg_left green (Nat.cast_nonneg _)
      _ = ((r:ℝ)*n)*((c:ℝ)*(Real.log b)^4) := by ring
      _ ≤ (6*b)*((c:ℝ)*(Real.log b)^4) := mul_le_mul_of_nonneg_right rn (by positivity)
      _ = _ := by ring
  have log8 := Real.pow_div_factorial_le_exp _
    (Real.log_nonneg (by exact_mod_cast pb : (1:ℝ) ≤ b)) 8
  rw [Real.exp_log bp,div_le_iff₀ (by positivity)] at log8
  have f : (r:ℝ)^2 ≤ (6*c:ℝ)^2 * (8:ℕ).factorial * b := by
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) aux 2)
    rw [mul_pow,← pow_mul]
    apply le_trans (mul_le_mul_of_nonneg_left log8 (sq_nonneg (6*(c:ℝ))))
    exact le_of_eq (by ring)
  unfold factor
  exact_mod_cast f

end Delone
