import Delone.Chains

/-! Equivalence with testing every finite (n+1)-term descending chain. -/
noncomputable section
namespace Delone
open Finset
open scoped Classical

def changes {α : Type*} {n : ℕ} (s : Fin (n+1) → α) :=
  ∑ i : Fin n, if s i.castSucc = s i.succ then 0 else 1

theorem cost_changes {α : Type*} (f : ℕ → α) (n : ℕ) :
    cost f n = changes (fun i : Fin (n+1) => f i) := by
  rw [cost,← Fin.sum_univ_eq_sum_range]
  rfl

theorem cap_finite {G : Type*} [Group G] {U : Subgroup G} {b : ℕ} :
    Cap U b ↔ ∀ (n : ℕ) (s : Fin (n+1) → Subgroup G),
      Antitone s → s 0 ≤ U → changes s ≤ b := by
  constructor
  · intro c n s down start
    let index := fun i : ℕ => (⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n+1))
    have mono : Monotone index := fun _ _ e => Fin.mk_le_mk.mpr (min_le_min_right _ e)
    have ext (i : Fin (n+1)) : index i.val = i :=
      Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
    have first : index 0 = 0 := ext 0
    have h := c (fun i => s (index i)) (fun _ _ e => down (mono e)) (by rwa [first]) n
    rw [cost_changes] at h
    simpa only [ext] using h
  · intro c f down start n
    rw [cost_changes]
    exact c _ _ (fun _ _ e => down e) start

end Delone
