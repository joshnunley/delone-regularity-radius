import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Delone.Bochert
import Delone.Index
import Mathlib.NumberTheory.Bertrand
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Period

/-! A highly transitive group contains an element with many prime cycles.
Its powers would move few points, so the transitivity is small. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset

/-- One prime in every dyadic interval. -/
theorem dyadic_primes : ∃ p : ℕ → ℕ, ∀ i, (p i).Prime ∧ 2^i < p i ∧ p i ≤ 2^(i+1) := by
  have (i : ℕ) : ∃ p : ℕ, p.Prime ∧ 2^i < p ∧ p ≤ 2^(i+1) := by
    obtain ⟨p,h⟩ := Nat.exists_prime_lt_and_le_two_mul (2^i) (by positivity)
    exact ⟨p,h.1,h.2.1,by rw [pow_succ, mul_comm]; exact h.2.2⟩
  choose p hp using this
  exact ⟨p,hp⟩

theorem primes_inj {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime ∧ 2^i < p i ∧ p i ≤ 2^(i+1)) :
    Function.Injective p := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro i
  exact (hp i).2.2.trans_lt (hp (i+1)).2.1

theorem primes_sum {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime ∧ 2^i < p i ∧ p i ≤ 2^(i+1)) (k : ℕ) :
    ∑ i ∈ range k, p i ≤ 2^(k+1) := by
  have : ∑ i ∈ range k, p i + 2 ≤ 2^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      have := (hp k).2.2
      omega
  omega

variable {α : Type*} [Fintype α]

theorem weight {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime ∧ 2^i < p i ∧ p i ≤ 2^(i+1))
    (s : Finset ℕ) {m n : ℕ} (pos : 0 < m) (le : m ≤ n) (div : ∀ i ∈ s, p i ∣ m) :
    ∑ i ∈ s, i ≤ lg n := by
  have h1 : ∏ i ∈ s, p i ∣ m := by
    rw [← prod_image (f := fun q => q) (g := p) (s := s) (fun _ _ _ _ e => primes_inj hp e)]
    apply Finset.prod_primes_dvd
    · intro q hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact (hp i).1.prime
    · intro q hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact div i hi
  have h2 : 2^(∑ i ∈ s, i) ≤ ∏ i ∈ s, p i := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun i _ => (hp i).2.1.le
  exact (Nat.pow_le_pow_iff_right (by decide)).mp
    ((h2.trans (Nat.le_of_dvd pos h1)).trans (le.trans (le_lg n)))

theorem moved_dvd {g : Equiv.Perm α} {q : ℕ} (hq : q.Prime) (d : q ∣ orderOf g) {x : α}
    (h : (g^(orderOf g/q)) x ≠ x) : q ∣ Function.minimalPeriod g x := by
  have ho := orderOf_pos g
  have pd : Function.minimalPeriod g x ∣ orderOf g := by
    apply Function.IsPeriodicPt.minimalPeriod_dvd
    change g^[orderOf g] x = x
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  obtain ⟨c,hc⟩ := pd
  by_contra nd
  have cop : Nat.Coprime q (Function.minimalPeriod g x) := (Nat.Prime.coprime_iff_not_dvd hq).mpr nd
  have qc : q ∣ c := cop.dvd_of_dvd_mul_left (hc ▸ d)
  apply h
  have : Function.minimalPeriod g x ∣ orderOf g/q := by
    obtain ⟨c',rfl⟩ := qc
    refine ⟨c',Nat.div_eq_of_eq_mul_right hq.pos ?_⟩
    rw [hc]; ring
  have := (Function.isPeriodicPt_iff_minimalPeriod_dvd).mpr this
  rw [← Equiv.Perm.iterate_eq_pow]
  exact this

theorem not_highly {G : Subgroup (Equiv.Perm α)} (two : MulAction.IsMultiplyPretransitive G α 2)
    (na : ¬alternatingGroup α ≤ G) {k t : ℕ} (hk : 16*lg (Fintype.card α) < k*(k-1))
    (ht : 2^(k+1) ≤ t) (tn : t ≤ Fintype.card α) : ¬MulAction.IsMultiplyPretransitive G α t := by
  intro tr
  obtain ⟨p,hp⟩ := dyadic_primes
  let n := Fintype.card α
  let m : Multiset ℕ := (range k).val.map p
  obtain ⟨σ,hσ⟩ : ∃ σ : Equiv.Perm (Fin t), σ.cycleType = m := by
    apply (Equiv.Perm.exists_with_cycleType_iff _).mpr
    constructor
    · rw [Fintype.card_fin]
      exact (primes_sum hp k).trans ht
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (hp i).1.two_le
  obtain ⟨f⟩ : Nonempty (Fin t ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G f (σ.toEmbedding.trans f)
  have step (i : Fin t) : g.val (f i) = f (σ i) := DFunLike.congr_fun hg i
  have steps (r : ℕ) (i : Fin t) : (g.val^r) (f i) = f ((σ^r) i) := by
    induction r generalizing i with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, step, ih]
  have od : orderOf σ ∣ orderOf g.val := by
    apply orderOf_dvd_of_pow_eq_one
    ext i
    have := steps (orderOf g.val) i
    rw [pow_orderOf_eq_one] at this
    exact congrArg Fin.val (f.injective this).symm
  have pd (i : ℕ) (hi : i ∈ range k) : p i ∣ orderOf g.val :=
    (Equiv.Perm.dvd_of_mem_cycleType (by
      rw [hσ]; exact Multiset.mem_map.mpr ⟨i,hi,rfl⟩)).trans od
  let h := fun i => g.val^(orderOf g.val/p i)
  have ho := orderOf_pos g.val
  have big (i : ℕ) (hi : i ∈ range k) : n < 8*(h i).support.card := by
    apply moves_many two na (G.pow_mem g.property _)
    apply pow_ne_one_of_lt_orderOf
    · exact (Nat.div_pos (Nat.le_of_dvd ho (pd i hi)) (hp i).1.pos).ne'
    · exact Nat.div_lt_self ho (hp i).1.one_lt
  have pt (x : α) : ∑ i ∈ (range k).filter (fun i => x ∈ (h i).support), i ≤ lg n := by
    apply weight hp _ (m := Function.minimalPeriod g.val x)
    · apply Function.minimalPeriod_pos_of_mem_periodicPts
      refine ⟨orderOf g.val,ho,?_⟩
      change g.val^[orderOf g.val] x = x
      rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
    · exact Function.minimalPeriod_le_card
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact moved_dvd (hp i).1 (pd i h1) (Equiv.Perm.mem_support.mp h2)
  have dc : ∑ i ∈ range k, i*(h i).support.card ≤ n*lg n := by
    calc
      ∑ i ∈ range k, i*(h i).support.card = ∑ i ∈ range k, ∑ x : α, if x ∈ (h i).support then i else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
        congr 2
        ext x; simp
      _ = ∑ x : α, ∑ i ∈ range k, if x ∈ (h i).support then i else 0 := sum_comm
      _ ≤ ∑ _x : α, lg n := sum_le_sum fun x _ => by rw [← sum_filter]; exact pt x
      _ = n*lg n := by rw [sum_const, card_univ, smul_eq_mul]
  have low : (∑ i ∈ range k, i)*n ≤ 8*∑ i ∈ range k, i*(h i).support.card := by
    rw [sum_mul, mul_sum]
    apply sum_le_sum
    intro i hi
    calc i*n ≤ i*(8*(h i).support.card) := Nat.mul_le_mul_left _ (big i hi).le
      _ = _ := by ring
  have npos : 0 < n := by
    have : 0 < t := lt_of_lt_of_le (by positivity) ht
    exact Fintype.card_pos_iff.mpr ⟨f ⟨0,this⟩⟩
  have gauss := sum_range_id_mul_two k
  have : k*(k-1)*n ≤ 16*lg n*n := by
    rw [← gauss]
    calc (∑ i ∈ range k, i)*2*n = 2*((∑ i ∈ range k, i)*n) := by ring
      _ ≤ 2*(8*(n*lg n)) := Nat.mul_le_mul_left 2 (low.trans (Nat.mul_le_mul_left 8 dc))
      _ = _ := by ring
  exact absurd (Nat.le_of_mul_le_mul_right this npos) (not_le.mpr hk)

end Delone
