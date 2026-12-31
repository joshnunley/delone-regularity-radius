import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Horizontal offsets of the layers. Passing step k moves the coordinate k modulo n by one
unit. If the flag is set, step zero moves in the opposite direction. -/
namespace Delone
variable {n : ℕ} {f : Bool}

/-- The accumulated offset after step i. -/
def off (f : Bool) (i : ℤ) (j : Fin n) : ℤ :=
  (i-j)/n - if f = true ∧ (j:ℤ) = 0 ∧ 0 ≤ i then 2 else 0

/-- The direction of step k. -/
def dir (f : Bool) (k : ℤ) : ℤ := if f = true ∧ k = 0 then -1 else 1

theorem dir_sq (f : Bool) (k : ℤ) : dir f k * dir f k = 1 := by
  unfold dir; split_ifs <;> rfl

theorem fin_pos (j : Fin n) : (0:ℤ) < n := by exact_mod_cast j.pos

theorem ediv_window {n x : ℤ} (hn : 0 < n) (lo : -n ≤ x) (hi : x < n) :
    x/n = if 0 ≤ x then 0 else -1 := by
  split_ifs with h
  · exact Int.ediv_eq_zero_of_lt h hi
  · have : x = (x+n) + n*(-1) := by ring
    rw [this, Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    rfl

/-- Across n consecutive steps every coordinate moves once. -/
theorem off_window {w i k : ℤ} {j : Fin n} (kj : k % n = j) (wk : w < k) (kw : k ≤ w+n)
    (wi : w ≤ i) (iw : i ≤ w+n) : off f i j - off f w j = if k ≤ i then dir f k else 0 := by
  have hn := fin_pos j
  have e := Int.emod_add_mul_ediv k n
  rw [kj] at e
  set q := k/(n:ℤ)
  have a (x : ℤ) : (x-(j:ℤ))/n = (x-k)/n + q := by
    rw [show x-(j:ℤ) = (x-k)+n*q by linarith, Int.add_mul_ediv_left _ _ hn.ne']
  have zero : (j:ℤ) = 0 → -n < k → k < n → k = 0 := by
    intro h0 h1 h2
    rw [h0] at kj
    obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero kj
    have u1 : u < 1 := by
      by_contra! h
      have := Int.mul_le_mul_of_nonneg_left h hn.le
      linarith
    have u2 : -1 < u := by
      by_contra! h
      have := Int.mul_le_mul_of_nonneg_left h hn.le
      linarith
    have : u = 0 := by omega
    rw [hu, this, mul_zero]
  have back : k = 0 → (j:ℤ) = 0 := by
    intro h; rw [← kj, h, Int.zero_emod]
  unfold off dir
  rw [a i, a w, ediv_window hn (by omega) (by omega : i-k < n),
    ediv_window hn (by omega) (by omega : w-k < n)]
  by_cases j0 : (j:ℤ) = 0
  · cases f with
    | true =>
      by_cases c : w < 0 ∧ 0 ≤ i
      · have k0 := zero j0 (by omega) (by omega)
        simp only [k0, j0, true_and]
        split_ifs <;> omega
      · have k0 : k ≤ i → k ≠ 0 := by omega
        simp only [j0, true_and]
        split_ifs <;> omega
    | false =>
      simp only [Bool.false_eq_true, false_and, ite_false]
      split_ifs <;> omega
  · have k0 : k ≠ 0 := fun h => j0 (back h)
    simp only [j0, k0, false_and, and_false, ite_false]
    split_ifs <;> omega

/-- Every coordinate moves at some step of a window. -/
theorem step_exists (w : ℤ) (j : Fin n) : ∃ k : ℤ, k % n = j ∧ w < k ∧ k ≤ w+n := by
  have hn := fin_pos j
  have h1 := Int.emod_nonneg ((j:ℤ)-(w+1)) hn.ne'
  have h2 := Int.emod_lt_of_pos ((j:ℤ)-(w+1)) hn
  refine ⟨w+1+((j:ℤ)-(w+1)) % n,?_,by omega,by omega⟩
  rw [Int.add_emod_emod, add_sub_cancel]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)

/-- The coordinate that takes the role of j after exchanging step k and step c-k. -/
def flip (c : ℤ) (j : Fin n) : Fin n :=
  ⟨((c-j) % n).toNat,by
    have hn := fin_pos j
    have h1 := Int.emod_nonneg (c-j) hn.ne'
    have h2 := Int.emod_lt_of_pos (c-j) hn
    omega⟩

theorem flip_val (c : ℤ) (j : Fin n) : ((flip c j : Fin n) : ℤ) = (c-j) % n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (fin_pos j).ne')

theorem flip_flip (c : ℤ) : Function.Involutive (flip (n := n) c) := by
  intro j
  apply Fin.ext
  have : ((flip c (flip c j) : Fin n) : ℤ) = j := by
    rw [flip_val, flip_val, Int.sub_emod_emod, sub_sub_cancel]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)
  exact_mod_cast this

/-- Reversing the order of the steps in a window exchanges the offsets up to signs. -/
theorem off_reverse (f : Bool) (c w : ℤ) (j : Fin n) : ∃ ε : ℤ, ε*ε = 1 ∧
    ∀ p P : ℤ, w ≤ p → p ≤ w+n → w ≤ P → P ≤ w+n →
      ε*(off f P (flip (c+1) j) - off f p (flip (c+1) j)) = off f (c-P) j - off f (c-p) j := by
  obtain ⟨k,kj,wk,kw⟩ := step_exists w (flip (c+1) j)
  rw [flip_val] at kj
  have kj' : (c+1-k) % n = j := by
    rw [← Int.sub_emod_emod, kj, Int.sub_emod_emod, sub_sub_cancel]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)
  have kj2 : k % n = (flip (c+1) j : Fin n) := by rw [flip_val, kj]
  refine ⟨-(dir f k * dir f (c+1-k)),?_,?_⟩
  · have a := dir_sq f k
    have b := dir_sq f (c+1-k)
    calc _ = (dir f k * dir f k)*(dir f (c+1-k) * dir f (c+1-k)) := by ring
      _ = 1 := by rw [a, b]; rfl
  · intro p P h1 h2 h3 h4
    have a1 := off_window (f := f) kj2 wk kw h1 h2
    have a2 := off_window (f := f) kj2 wk kw h3 h4
    have b1 := off_window (f := f) (w := c-w-n) kj' (by omega) (by omega)
      (by omega : c-w-n ≤ c-p) (by omega)
    have b2 := off_window (f := f) (w := c-w-n) kj' (by omega) (by omega)
      (by omega : c-w-n ≤ c-P) (by omega)
    have a : off f P (flip (c+1) j) - off f p (flip (c+1) j) =
        (if k ≤ P then dir f k else 0) - if k ≤ p then dir f k else 0 := by
      rw [← a1, ← a2]; ring
    have b : off f (c-P) j - off f (c-p) j =
        (if c+1-k ≤ c-P then dir f (c+1-k) else 0) -
          if c+1-k ≤ c-p then dir f (c+1-k) else 0 := by
      rw [← b1, ← b2]; ring
    rw [a, b]
    have s1 := dir_sq f k
    have e : -(dir f k * dir f (c+1-k)) * dir f k = -dir f (c+1-k) := by
      calc _ = -((dir f k * dir f k) * dir f (c+1-k)) := by ring
        _ = _ := by rw [s1, one_mul]
    by_cases x : k ≤ P <;> by_cases y : k ≤ p
    · rw [ite_eq_left x, ite_eq_left y, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_left x, ite_eq_right y, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [sub_zero, e]; ring
    · rw [ite_eq_right x, ite_eq_left y, ite_eq_left (by omega), ite_eq_right (by omega)]
      rw [zero_sub, mul_neg, e]; ring
    · rw [ite_eq_right x, ite_eq_right y, ite_eq_left (by omega), ite_eq_left (by omega)]; ring

/-- Without the exceptional step the exchange is global and changes every sign. -/
theorem off_global (c : ℤ) (j : Fin n) (P p : ℤ) :
    -(off false P (flip (c+1) j) - off false p (flip (c+1) j)) =
      off false (c-P) j - off false (c-p) j := by
  have hn := fin_pos j
  have e := Int.emod_add_mul_ediv (c+1-j) n
  rw [← flip_val] at e
  set q := (c+1-(j:ℤ))/(n:ℤ)
  have neg (x : ℤ) : (-x-1)/(n:ℤ) = -(x/n)-1 := by
    have d := Int.emod_add_mul_ediv x n
    have h1 := Int.emod_nonneg x hn.ne'
    have h2 := Int.emod_lt_of_pos x hn
    have r : -x-1 = (n-1-x % n)+n*(-(x/n)-1) := by linarith
    rw [r, Int.add_mul_ediv_left _ _ hn.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
      zero_add]
  have a (x : ℤ) : (c-x-(j:ℤ))/n = -((x-(flip (c+1) j : Fin n))/n)-1+q := by
    rw [← neg, ← Int.add_mul_ediv_left _ _ hn.ne']
    congr 1
    linarith
  simp only [off, Bool.false_eq_true, false_and, ite_false, sub_zero]
  rw [a, a]; ring

end Delone
