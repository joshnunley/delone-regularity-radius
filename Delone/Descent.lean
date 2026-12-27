import Delone.Deviation

/-! A finite orbit telescopes. No finite order of the intermediate local words is assumed. -/
noncomputable section
namespace Delone
variable {d : ℕ} {g h : Motion d}
open Finset

theorem short_cycle {D : Motion d} {n : ℕ} (p : 0 < n) (e : D^n = 1)
    (b : ∀ i : ℕ, Dev (lin (D^i)) (1/4)) : D = 1 := by
  apply AffineIsometryEquiv.ext
  intro w
  change D w = w
  let v := D w - w
  have f (i : ℕ) : lin (D^i) v = (D^(i+1)) w - (D^i) w := by
    rw [pow_succ]
    exact diff (D^i) _ _
  have tel : ∑ i ∈ range n, lin (D^i) v = (0:E d) := by
    simp_rw [f]
    rw [sum_range_sub (fun i => (D^i) w),e,pow_zero,sub_self]
  have k := (norm_sum_le (range n) (fun i => lin (D^i) v - v)).trans
    (sum_le_sum (fun i _ => b i v))
  rw [sum_sub_distrib,tel,zero_sub,norm_neg,sum_const,card_range,sum_const,card_range,
    ← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    nsmul_eq_mul] at k
  by_contra ne
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  nlinarith [mul_pos (Nat.cast_pos.mpr p : (0:ℝ) < n) hv]

theorem bracket_pow (c : Commute g (bracket g h)) (n : ℕ) :
    bracket g h ^ n = bracket (g^n) h := by
  induction n with
  | zero => simp [bracket]
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    have k : bracket (g^n*g) h = g^n * bracket g h * (g^n)⁻¹ * bracket (g^n) h := by
      simp [bracket,mul_assoc]
    rw [k,(c.pow_left n).eq,mul_inv_cancel_right]
    rw [← ih,← pow_succ,← pow_succ']

theorem descent {n : ℕ} (p : 0 < n) (e : g^n = 1)
    (b : Small h) (c : Commute g (bracket g h)) : Commute g h := by
  apply bracket_one.mp
  apply short_cycle p
  · rw [bracket_pow c, e]
    simp [bracket]
  · intro i
    rw [bracket_pow c]
    exact all_comm _ b

end Delone
