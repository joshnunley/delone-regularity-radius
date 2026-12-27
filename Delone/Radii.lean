import Delone.Match
noncomputable section
namespace Delone

def K (B : ℕ) : ℝ := 34 + 2*(B : ℝ)
def L (J : ℕ) (R : ℝ) := 16*((J:ℝ)+1)*R
def q (m B d : ℕ) := m*B*d+m
def step (t R : ℝ) (i : ℕ) := t + 2*(i:ℝ)*R
def H (m B d : ℕ) (R : ℝ) := step (L (m*d) R) R (q m B d)
def grid (R : ℝ) (i : ℕ) := 2*((i:ℝ)+1)*R

theorem step_next (t R : ℝ) (i : ℕ) : step t R (i+1) = step t R i + 2*R := by
  unfold step
  push_cast
  ring

@[simp] theorem step_zero (t R : ℝ) : step t R 0 = t := by simp [step]

theorem step_mono {R : ℝ} (hr : 0 < R) (t : ℝ) : Monotone (step t R) :=
  monotone_nat_of_le_succ fun i => by rw [step_next]; linarith

theorem L_lower (J : ℕ) {R : ℝ} (hr : 0 < R) : 2*R ≤ L J R := by
  unfold L
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) hr.le]

theorem room (m B d : ℕ) (hb : 1 ≤ B) : m*d ≤ q m B d := by
  have := Nat.mul_le_mul_right d (Nat.mul_le_mul_left m hb)
  unfold q
  simpa using this.trans (Nat.le_add_right _ m)

theorem radius_bound {m B d : ℕ} {R : ℝ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hr : 0 < R) :
    H m B d R ≤ K B * (m:ℝ) * (d:ℝ) * R := by
  have a : (1:ℝ) ≤ m := by exact_mod_cast hm
  have b : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold H L q K step
  push_cast
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hr.le
  nlinarith

def leadIn (d : ℕ) : ℕ := 8*(d+1)-1

theorem grid_step (d i : ℕ) (R : ℝ) : grid R (leadIn d+i) = step (L d R) R i := by
  have a : leadIn d + 1 = 8*(d+1) := by unfold leadIn; omega
  have b : (leadIn d : ℝ) + 1 = 8*((d:ℝ)+1) := by exact_mod_cast a
  unfold grid step L
  push_cast
  rw [add_right_comm, b]
  ring

end Delone
