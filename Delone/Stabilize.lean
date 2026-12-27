import Delone.Types
import Delone.Propagation

noncomputable section
namespace Delone
variable {d m B n : ℕ} {X : Set (E d)} {R t ρ : ℝ}

theorem cap_cost {x : E d} (hr : 0 < R) (c : Cap (stab X t x) n) (k : ℕ) :
    cost (fun i => stab X (step t R i) x) k ≤ n :=
  c _ (fun _ _ ij => desc X x (step_mono hr t ij)) (by simp) k

theorem stabilize_index (a : Data X R) (f : Few X (H m B d R) m)
    (c : ∀ x : X, Cap (stab X (L (m*d) R) x) (B*d)) :
    ∃ i < q m B d, Plateau X R (step (L (m*d) R) R i) := by
  let u := step (L (m*d) R) R
  let F := fun i => types X (u i)
  let r := f.reps
  let G := fun i a => stab X (u i) (r.site a)
  have hf : cost F (q m B d) < m := type_cost f a
  have hg : cost G (q m B d) ≤ m*B*d := by
    apply le_trans (cost_family _ _)
    apply le_trans (Finset.sum_le_sum (fun i _ => cap_cost a.positive (c (r.site i)) _))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul_right B f.2)
  have h := cost_union F G (q m B d)
  obtain ⟨i,hi,e⟩ := exists_flat (fun i => (F i,G i)) (q m B d)
    (lt_of_le_of_lt h (by unfold q at *; omega))
  have le : u i + 2*R ≤ H m B d R := by
    rw [show u i + 2*R = u (i+1) from (step_next _ _ _).symm]
    exact step_mono a.positive _ hi
  have hr := a.positive
  refine ⟨i,hi,?_,?_⟩
  · intro x y hxy
    have b : types X (u i) = types X (u i+2*R) := by
      rw [← show u (i+1) = u i + 2*R from step_next _ _ _]
      exact congrArg Prod.fst e
    change (types X (u i+2*R)).r x y
    rw [← b]
    exact hxy
  · intro x
    obtain ⟨j,g,hg⟩ := r.cover x
    apply (hg.cut le).transfer (by linarith)
    rw [← show u (i+1) = u i + 2*R from step_next _ _ _]
    exact (congrFun (congrArg Prod.snd e) j).symm

theorem stabilize (a : Data X R) (f : Few X (H m B d R) m)
    (c : ∀ x : X, Cap (stab X (L (m*d) R) x) (B*d)) :
    ∃ t, R ≤ t ∧ t + 2*R ≤ H m B d R ∧ Plateau X R t := by
  obtain ⟨i,hi,h⟩ := stabilize_index a f c
  have hr := a.positive
  have h0 := step_mono hr (L (m*d) R) (Nat.zero_le i)
  rw [step_zero] at h0
  exact ⟨_, by linarith [L_lower (m*d) hr],
    (step_next _ _ _).symm.trans_le (step_mono hr _ hi),h⟩

def tower (X : Set (E d)) (R : ℝ) (x : E d) := fun i => stab X (grid R i) x

theorem drop_bound {x : E d} (hr : 0 < R) (c : Cap (stab X (L d R) x) (B*d)) :
    (drops (tower X R x)).Finite ∧
    (drops (tower X R x)).ncard ≤ 8*(d+1)-1+B*d := by
  apply finite_drops
  intro n
  have bigger : cost (tower X R x) n ≤ cost (tower X R x) (leadIn d+n) := by
    unfold cost
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
  apply bigger.trans
  apply (cost_delay _ _ _).trans
  apply Nat.add_le_add_left
  simp only [tower, grid_step]
  exact cap_cost hr c n

end Delone
