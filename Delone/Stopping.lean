import Delone.Observation

noncomputable section
namespace Delone
variable {d m B : ℕ} {X : Set (E d)} {R U : ℝ}

def passes (X : Set (E d)) (o : E d) (m : ℕ) (U : ℝ) (i : ℕ) :=
  localTest (patch X (query m U (grid U i)) o) o m U (grid U i)

theorem grid_mono (h : 0 < U) : Monotone (grid U) := by
  intro i j e
  unfold grid
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr e) _) (by norm_num)) h.le

theorem grid_lower (h : 0 < U) (i : ℕ) : 2*U ≤ grid U i := by
  simpa [grid] using grid_mono h (Nat.zero_le i)

theorem query_bound (hm : 1 ≤ m) (hd : 1 ≤ d) (p : 0 < U) :
    reach m U + H m B d U ≤ (36+2*(B:ℝ))*(m:ℝ)*(d:ℝ)*U := by
  have z := radius_bound (B:=B) hm hd p
  apply (add_le_add_right z _).trans
  unfold reach K
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ p.le
  have b : (1:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [Nat.cast_nonneg (α:=ℝ) m]

theorem stop (b : DegreeBound d B) (hb : 1 ≤ B) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (a : Data X R) (up : R ≤ U) (h : OrbitLimit X m) (o : X) :
    ∃ n : ℕ, passes X o m U n ∧ (∀ i < n, ¬passes X o m U i) ∧
      query m U (grid U n) ≤ reach m U + H m B d U ∧
      reach m U + H m B d U ≤ (36+2*(B:ℝ))*(m:ℝ)*(d:ℝ)*U := by
  classical
  have A := a.enlarge up
  have p := A.positive
  have f := h.few (H m B d U)
  have fit : reach (m*d) U + L (m*d) U ≤ H m B d U := by
    rw [add_comm]
    exact step_mono p _ (room _ _ _ hb)
  have fr := separation A f.reps (Nat.mul_le_mul_right d f.2) fit
  obtain ⟨i,hi,k⟩ := stabilize_index A f (fr.cap_at b A (L_lower _ p))
  have pass : passes X o m U (leadIn (m*d)+i) := by
    apply (test_iff A h o (by linarith [grid_lower p (leadIn (m*d)+i)])).mpr
    rwa [grid_step]
  have ok : ∃ n, passes X o m U n := ⟨_,pass⟩
  refine ⟨Nat.find ok,Nat.find_spec ok,fun _ e => Nat.find_min ok e,?_,query_bound hm hd p⟩
  have le := grid_mono p (Nat.find_min' ok pass)
  rw [grid_step] at le
  have k1 : grid U (Nat.find ok) + 2*U ≤ H m B d U := by
    apply (add_le_add_left le _).trans
    rw [← step_next]
    exact step_mono p _ hi
  unfold query
  linarith

end Delone
