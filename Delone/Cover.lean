import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A few random points meet every member of a family of large sets. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset

theorem bernoulli_nat (v a q : ℕ) : v^(q+1) + (q+1)*a*v^q ≤ (v+a)^(q+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      v^(q+1+1) + (q+1+1)*a*v^(q+1) ≤ (v^(q+1) + (q+1)*a*v^q)*(v+a) := by
        have : (v^(q+1) + (q+1)*a*v^q)*(v+a) =
          v^(q+1+1) + (q+1+1)*a*v^(q+1) + (q+1)*a*v^q*a := by ring
        rw [this]
        exact Nat.le_add_right _ _
      _ ≤ (v+a)^(q+1)*(v+a) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

theorem half_power {u a q : ℕ} (au : a ≤ u) (pos : 0 < u) (h : u ≤ q*a) :
    2*(u-a)^q ≤ u^q := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' au
  rw [Nat.add_sub_cancel]
  obtain ⟨p,rfl⟩ : ∃ p, q = p+1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; omega)
  apply le_trans _ (bernoulli_nat v a p)
  have : v * v^p ≤ (p+1)*a*v^p := Nat.mul_le_mul_right _ (by omega)
  rw [two_mul, pow_succ']
  omega

theorem hit {ι U : Type*} [Fintype ι] [Fintype U] [Nonempty U] (A : ι → Finset U)
    {a q l : ℕ} (_ : 0 < a) (big : ∀ i, a ≤ (A i).card) (hq : Fintype.card U ≤ q*a)
    (hl : Fintype.card ι < 2^l) : ∃ f : Fin (q*l) → U, ∀ i, ∃ k, f k ∈ A i := by
  by_contra! bad
  let u := Fintype.card U
  have up : 0 < u := Fintype.card_pos
  let F := fun i => Fintype.piFinset (fun _ : Fin (q*l) => (A i)ᶜ)
  have cov : (univ : Finset (Fin (q*l) → U)) ⊆ univ.biUnion F := by
    intro f _
    obtain ⟨i,hi⟩ := bad f
    exact mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr fun k => mem_compl.mpr (hi k)⟩
  have ub (i : ι) : (F i).card ≤ (u-a)^(q*l) := by
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_compl]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (big i) _) _
  have total : u^(q*l) ≤ Fintype.card ι * (u-a)^(q*l) := by
    have h := (card_le_card cov).trans card_biUnion_le
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    apply h.trans
    apply (sum_le_sum fun i _ => ub i).trans
    rw [sum_const, card_univ, smul_eq_mul]
  have ne : Nonempty ι := by
    by_contra e
    rw [not_nonempty_iff] at e
    rw [Fintype.card_eq_zero, zero_mul] at total
    have := Nat.pow_pos (n := q*l) up
    omega
  obtain ⟨i⟩ := ne
  have au : a ≤ u := (big i).trans (card_le_univ _)
  have h2 : 2^l * (u-a)^(q*l) ≤ u^(q*l) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (half_power au up hq) l
  rcases Nat.eq_zero_or_pos ((u-a)^(q*l)) with z | z
  · rw [z, mul_zero] at total
    have := Nat.pow_pos (n := q*l) up
    omega
  · have := Nat.mul_lt_mul_of_pos_right hl z
    omega

end Delone
