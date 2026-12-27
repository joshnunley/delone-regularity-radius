import Delone.Commute

/-! Successive finite orbit averages, without any assumption about the ambient group. -/
noncomputable section
namespace Delone
open Finset
variable {d : ℕ}

def mean (n : ℕ) (f : ℕ → E d) := (n:ℝ)⁻¹ • ∑ i ∈ range n, f i

theorem map_mean (g : Motion d) {n : ℕ} (p : 0 < n) (f : ℕ → E d) :
    g (mean n f) = mean n (fun i => g (f i)) := by
  have add (x : E d) : g x = lin g x + g 0 := (congrArg g (add_zero x)).symm.trans (plus g 0 x)
  rw [add,mean,mean,map_smul,map_sum]
  have e : ∑ i ∈ range n, g (f i) = ∑ i ∈ range n, (lin g (f i) + g 0) :=
    sum_congr rfl fun i _ => add _
  rw [e,sum_add_distrib,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_add,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr p.ne')]

theorem fixed_point (S : Set (Motion d)) (f : S.Finite)
    (ord : ∀ g ∈ S, ∃ n : ℕ, 0 < n ∧ g^n = 1)
    (pair : ∀ g ∈ S, ∀ h ∈ S, Commute g h) : ∃ w : E d, ∀ g ∈ S, g w = w := by
  induction S, f using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert g s _ _ ih =>
    have sub := Set.subset_insert g s
    obtain ⟨w,hw⟩ := ih (fun h b => ord h (sub b))
      (fun h b k c => pair h (sub b) k (sub c))
    obtain ⟨n,p,e⟩ := ord g (Set.mem_insert _ _)
    let z := fun i : ℕ => (g^i) w
    refine ⟨mean n z,fun h hh => ?_⟩
    rw [map_mean h p]
    rcases Set.mem_insert_iff.mp hh with rfl|b
    · have u := (sum_range_succ' z n).symm.trans (sum_range_succ z n)
      have last : z n = z 0 := by simp only [z,e,pow_zero]
      rw [last] at u
      have next (i : ℕ) : h (z i) = z (i+1) := by simp only [z,pow_succ',act_mul]
      simp_rw [mean,next,add_right_cancel u]
    · have u (i : ℕ) : h (z i) = z i := by
        have c := pair h hh g (Set.mem_insert _ _)
        change (h * g^i) w = (g^i) w
        rw [(c.pow_right i).eq,act_mul,hw h b]
      simp_rw [u]

end Delone
