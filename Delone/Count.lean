import Delone.Match

/-! Counts of strict changes, including the comparison with the last endpoint. -/
noncomputable section
namespace Delone
open Finset
open scoped Classical

def cost {α : Type*} (f : ℕ → α) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if f i = f (i+1) then 0 else 1

variable {α β : Type*}

theorem cost_inc (f : ℕ → α) (a : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, a i ≤ a (i+1) ∧ (f i ≠ f (i+1) → a i < a (i+1))) :
    a 0 + cost f n ≤ a n := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    obtain ⟨ha,hb⟩ := h n (by omega)
    unfold cost at *
    rw [sum_range_succ]
    split
    · omega
    · rename_i ne; specialize hb ne; omega

theorem cost_union (f : ℕ → α) (g : ℕ → β) (n : ℕ) :
    cost (fun i => (f i,g i)) n ≤ cost f n + cost g n := by
  unfold cost
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : f i = f (i+1) <;> by_cases k : g i = g (i+1) <;> simp [h,k]

theorem cost_family {p : ℕ} (f : ℕ → Fin p → α) (n : ℕ) :
    cost f n ≤ ∑ a, cost (fun i => f i a) n := by
  unfold cost
  rw [sum_comm (s := univ)]
  refine sum_le_sum fun i _ => ?_
  split
  · exact Nat.zero_le _
  · rename_i h
    obtain ⟨a,ha⟩ : ∃ a, f i a ≠ f (i+1) a := not_forall.mp fun he => h (funext he)
    exact le_trans (by simp [ha]) (single_le_sum (f := fun a =>
      if f i a = f (i+1) a then (0:ℕ) else 1) (fun _ _ => Nat.zero_le _) (mem_univ a))

theorem exists_flat (f : ℕ → α) (n : ℕ) (h : cost f n < n) :
    ∃ i < n, f i = f (i+1) := by
  by_contra! h'
  have : cost f n = ∑ _i ∈ range n, 1 :=
    sum_congr rfl fun i hi => by simp [h' i (mem_range.mp hi)]
  simp at this
  omega

theorem cost_delay (f : ℕ → α) (n k : ℕ) :
    cost f (k+n) ≤ k + cost (fun i => f (k+i)) n := by
  unfold cost
  rw [sum_range_add]
  apply Nat.add_le_add_right
  exact (sum_le_sum (g := fun _ => 1) (fun _ _ => by split <;> simp)).trans (by simp)

def drops (f : ℕ → α) := {i | f i ≠ f (i+1)}

theorem finite_drops (f : ℕ → α) (b : ℕ) (h : ∀ n, cost f n ≤ b) :
    (drops f).Finite ∧ (drops f).ncard ≤ b := by
  have small : ∀ s ⊆ drops f, s.Finite → s.ncard ≤ b := by
    intro s hs hf
    obtain ⟨N,hN⟩ := hf.bddAbove
    rw [Set.ncard_eq_toFinset_card _ hf]
    apply le_trans _ (h (N+1))
    unfold cost
    have aux (i : ℕ) : (if f i = f (i+1) then 0 else 1) =
        (if f i ≠ f (i+1) then (1:ℕ) else 0) := by by_cases k : f i = f (i+1) <;> simp [k]
    simp only [aux]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    apply card_le_card
    intro i hi
    have hi' := hf.mem_toFinset.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hN hi')),hs hi'⟩
  have fin : (drops f).Finite := by
    by_contra bad
    obtain ⟨s,hs,hf,hc⟩ := Set.Infinite.exists_subset_ncard_eq bad (b+1)
    have := small s hs hf
    omega
  exact ⟨fin, small _ Set.Subset.rfl fin⟩

def Cap {G : Type*} [Group G] (U : Subgroup G) (b : ℕ) :=
  ∀ f : ℕ → Subgroup G, Antitone f → f 0 ≤ U → ∀ n, cost f n ≤ b

end Delone
