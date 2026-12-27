import Delone.Fixed
import Delone.Count

noncomputable section
namespace Delone
open Finset
variable {d p J : ℕ}

def rank (s : AffineSubspace ℝ (E d)) := Module.finrank ℝ s.direction

theorem rank_le (s : AffineSubspace ℝ (E d)) : rank s ≤ d :=
  s.direction.finrank_le.trans_eq finrank_euclideanSpace_fin

theorem rank_equal {s t : AffineSubspace ℝ (E d)} (le : s ≤ t)
    (ne : ∃ x, x ∈ s) (eq : rank s = rank t) : s = t := by
  obtain ⟨x,hx⟩ := ne
  have e := Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le le) eq
  exact (AffineSubspace.mk'_eq hx).symm.trans
    ((congrArg (AffineSubspace.mk' x) e).trans (AffineSubspace.mk'_eq (le hx)))

theorem rank_top {s : AffineSubspace ℝ (E d)} (ne : ∃ x, x ∈ s)
    (bad : s ≠ ⊤) : rank s < d := by
  refine lt_of_le_of_ne (rank_le s) ?_
  intro e
  apply bad
  apply rank_equal le_top ne
  rw [e,rank,AffineSubspace.direction_top,finrank_top,finrank_euclideanSpace_fin]

theorem common_index (F : ℕ → Fin p → AffineSubspace ℝ (E d))
    (size : p*d ≤ J) (ne : ∀ j ≤ J, ∀ i, ∃ w, w ∈ F j i)
    (down : ∀ j i, F (j+1) i ≤ F j i) (bad : ∃ i, F 0 i ≠ ⊤) :
    ∃ j < J, ∀ i, F (j+1) i = F j i := by
  let r := fun j => ∑ i, rank (F j i)
  obtain ⟨i,hi⟩ := bad
  have init : r 0 < J := by
    have t := sum_lt_sum (s := (univ : Finset (Fin p))) (f := fun a => rank (F 0 a))
      (g := fun _ => d) (fun a _ => rank_le _)
      ⟨i,mem_univ i,rank_top (ne 0 (Nat.zero_le _) i) hi⟩
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
    exact t.trans_le size
  by_contra! fail
  have strict (j : ℕ) (hj : j < J) : r (j+1) < r j := by
    have le (a) : rank (F (j+1) a) ≤ rank (F j a) :=
      Submodule.finrank_mono (AffineSubspace.direction_le (down j a))
    obtain ⟨a,ha⟩ := fail j hj
    exact sum_lt_sum (fun a _ => le a) ⟨a,mem_univ a,lt_of_le_of_ne (le a)
      (fun h => ha (rank_equal (down j a) (ne _ hj a) h))⟩
  have step (j : ℕ) (hj : j ≤ J) : r j + j ≤ r 0 := by
    induction j with
    | zero => simp
    | succ j ih => specialize ih (by omega); have := strict j hj; omega
  have := step J le_rfl
  omega

end Delone
