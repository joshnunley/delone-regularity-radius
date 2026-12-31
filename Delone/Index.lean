import Delone.Products
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Nat.Log

/-! Chain length against the index of a subgroup that need not be normal,
pointwise stabilizers, and invariant equivalence relations. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset

section index
variable {G : Type*} [Group G] {b c : ℕ}

theorem card_part (H U : Subgroup G) :
    Nat.card (U ⊓ H : Subgroup G) * H.relIndex U = Nat.card U := by
  have e : Nat.card (H.subgroupOf U) = Nat.card (U ⊓ H : Subgroup G) := by
    rw [Nat.card_congr ((H.subgroupOf U).equivMapOfInjective U.subtype
      U.subtype_injective).toEquiv, Subgroup.subgroupOf_map_subtype, inf_comm]
  rw [← e]
  exact (H.subgroupOf U).card_mul_index

theorem finite_below {U V : Subgroup G} [Finite U] (le : V ≤ U) : Finite V :=
  Finite.of_injective _ (Subgroup.inclusion_injective le)

theorem relIndex_half {H U V : Subgroup G} [Finite U] (le : V ≤ U) (ne : U ≠ V)
    (same : U ⊓ H = V ⊓ H) : 2 * H.relIndex V ≤ H.relIndex U := by
  have a := card_part H U
  have b := card_part H V
  rw [same] at a
  have s := strict_card le ne
  have : Finite (V ⊓ H : Subgroup G) := finite_below (inf_le_left.trans le)
  have p : 0 < Nat.card (V ⊓ H : Subgroup G) := Nat.card_pos
  rw [← a, ← b] at s
  exact Nat.le_of_mul_le_mul_left (by linarith) p

theorem relIndex_ne (H U : Subgroup G) [Finite U] : H.relIndex U ≠ 0 :=
  Subgroup.index_ne_zero_of_finite (H := H.subgroupOf U)

/-- Every subgroup controls the chain length at the cost of the logarithm of its index. -/
theorem Cap.index {U H : Subgroup G} [Finite U] (a : Cap (U ⊓ H) c)
    (size : H.relIndex U ≤ 2^b) : Cap U (b+c) := by
  intro f down start n
  have fin (i : ℕ) : Finite (f i) := finite_below ((down (Nat.zero_le i)).trans start)
  let W := fun i => f i ⊓ H
  have key : ∀ n, 2 ^ cost f n * H.relIndex (f n) ≤ 2 ^ cost W n * H.relIndex (f 0) := by
    intro n
    induction n with
    | zero => simp [cost]
    | succ n ih =>
      have := fin n
      unfold cost at *
      rw [sum_range_succ, sum_range_succ]
      have le := down (Nat.le_succ n)
      by_cases e : f n = f (n+1)
      · have e' : W n = W (n+1) := by simp only [W, e]
        simpa [← e, ← e'] using ih
      · by_cases e' : W n = W (n+1)
        · rw [ite_eq_right e, ite_eq_left e', pow_succ, add_zero, mul_assoc]
          exact (Nat.mul_le_mul_left _ (relIndex_half le e e')).trans ih
        · rw [ite_eq_right e, ite_eq_right e', pow_succ, pow_succ, mul_right_comm, mul_right_comm _ 2]
          exact Nat.mul_le_mul_right 2 ((Nat.mul_le_mul_left _
            (Subgroup.relIndex_le_of_le_right le (relIndex_ne _ _))).trans ih)
  have w := a W (fun _ _ e => inf_le_inf_right _ (down e)) (inf_le_inf_right _ start) n
  have := fin n
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  calc
    2 ^ cost f n ≤ 2 ^ cost f n * H.relIndex (f n) :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (relIndex_ne _ _))
    _ ≤ _ := key n
    _ ≤ 2^c * 2^b := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) w)
      ((Subgroup.relIndex_le_of_le_right start (relIndex_ne _ _)).trans size)
    _ = 2^(b+c) := by rw [← pow_add, add_comm]

theorem short_index [Finite G] (H : Subgroup G) (a : Short H c) (size : H.index ≤ 2^b) :
    Short G (b+c) := by
  apply Cap.index (H := H)
  · rw [top_inf_eq]; exact cap_iff_short.mpr a
  · rwa [Subgroup.relIndex_top_right]

theorem Short.mono (a : Short G b) (le : b ≤ c) : Short G c := Cap.cut a le_rfl le

end index

section action
variable {G : Type*} [Group G] {α : Type*} [MulAction G α] {b : ℕ}

def lg (n : ℕ) := Nat.clog 2 n

theorem le_lg (n : ℕ) : n ≤ 2^lg n := Nat.le_pow_clog (by decide) n

theorem lg_mono {m n : ℕ} (h : m ≤ n) : lg m ≤ lg n := Nat.clog_mono_right 2 h

theorem stabilizer_index [Finite α] (x : α) :
    (MulAction.stabilizer G x).index ≤ Nat.card α := by
  rw [MulAction.index_stabilizer, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

theorem short_stabilizer [Finite G] [Finite α] (x : α)
    (a : Short (MulAction.stabilizer G x) b) : Short G (lg (Nat.card α) + b) :=
  short_index _ a ((stabilizer_index x).trans (le_lg _))

/-- A base gives a bound on the chain length. -/
theorem short_base [Finite G] [Finite α] (s : Finset α)
    (h : ∀ g : G, (∀ x ∈ s, g • x = x) → g = 1) : Short G (s.card * lg (Nat.card α)) := by
  apply short_card
  have inj : Function.Injective (fun (g : G) (x : s) => g • (x:α)) := by
    intro g k e
    have t := h (k⁻¹*g) (fun x hx => by
      have := congrFun e ⟨x,hx⟩
      simp only at this
      rw [mul_smul, this, inv_smul_smul])
    exact (inv_mul_eq_one.mp t).symm
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := s), Fintype.card_coe, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (le_lg _) _

variable (r : Setoid α) (k : ∀ (h : G) (x y : α), r x y → r (h • x) (h • y))

/-- The action on the classes of an invariant equivalence relation. -/
def classHom : G →* Equiv.Perm (Quotient r) where
  toFun h :=
    { toFun := Quotient.map (h • ·) (k h)
      invFun := Quotient.map (h⁻¹ • ·) (k h⁻¹)
      left_inv := fun q => Quotient.inductionOn q fun x => by simp [Quotient.map_mk]
      right_inv := fun q => Quotient.inductionOn q fun x => by simp [Quotient.map_mk] }
  map_one' := by
    ext q
    induction q using Quotient.inductionOn with | _ x => simp [Quotient.map_mk]
  map_mul' a b := by
    ext q
    induction q using Quotient.inductionOn with | _ x => simp [Quotient.map_mk, mul_smul]

theorem classHom_mk (h : G) (x : α) :
    classHom r k h (Quotient.mk r x) = Quotient.mk r (h • x) := rfl

theorem ker_class (h : (classHom r k).ker) (x : α) :
    Quotient.mk r (h.val • x) = Quotient.mk r x := by
  rw [← classHom_mk r k, MonoidHom.mem_ker.mp h.property]
  rfl

def partHom (b : Quotient r) :
    (classHom r k).ker →* Equiv.Perm {x : α // Quotient.mk r x = b} where
  toFun h :=
    { toFun := fun x => ⟨h.val • x.val, (ker_class r k h x.val).trans x.property⟩
      invFun := fun x => ⟨(h⁻¹).val • x.val, (ker_class r k h⁻¹ x.val).trans x.property⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_smul]

theorem short_classes [Finite α] [FaithfulSMul G α] [Fintype (Quotient r)] {s : ℕ}
    (hs : Cap (classHom r k).range s) (t : Quotient r → ℕ)
    (ht : ∀ b, Short (Equiv.Perm {x : α // Quotient.mk r x = b}) (t b)) :
    Short G (s + ∑ b, t b) := by
  apply Cap.extension (classHom r k)
  · rwa [← MonoidHom.range_eq_map]
  rw [top_inf_eq]
  apply cap_iff_short.mpr
  have z : joint (partHom r k) univ ≤ ⊥ := by
    intro h hh
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α := α)
    intro x
    have e := hh (Quotient.mk r x) (mem_univ _)
    have e' := congrArg Subtype.val (DFunLike.congr_fun e ⟨x,rfl⟩)
    change h.val • x = (1:G) • x
    rw [one_smul]
    exact e'
  exact projective_short (partHom r k) t ht (cap_zero.cut z le_rfl)

end action

section top
variable {α : Type*} [Fintype α] [DecidableEq α] {b : ℕ}

/-- The two largest subgroups cost at most two steps. -/
theorem short_perm (h : ∀ G : Subgroup (Equiv.Perm α), ¬alternatingGroup α ≤ G → Cap G b) :
    Short (Equiv.Perm α) (b+2) := by
  intro f down _ n
  let A := alternatingGroup α
  have two (G : Subgroup (Equiv.Perm α)) (hG : A ≤ G) (ne : G ≠ ⊤) : G = A := by
    rcases subsingleton_or_nontrivial α with s | s
    · exact absurd (Subsingleton.elim _ _) ne
    refine le_antisymm ?_ hG
    have i2 : A.index = 2 := alternatingGroup.index_eq_two
    have m := Subgroup.relIndex_mul_index hG
    rw [i2] at m
    have ne1 : G.index ≠ 1 := fun e => ne (Subgroup.index_eq_one.mp e)
    have d : G.index ∣ 2 := ⟨_, by rw [mul_comm]; exact m.symm⟩
    have e2 : G.index = 2 := ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left ne1
    rw [e2] at m
    exact Subgroup.relIndex_eq_one.mp (by omega)
  let u := fun i => if A ≤ f i then (if f i = ⊤ then 2 else 1) else 0
  have u2 (i : ℕ) : u i ≤ 2 := by simp only [u]; split_ifs <;> omega
  have udown (i : ℕ) : u (i+1) ≤ u i := by
    have le := down (Nat.le_succ i)
    simp only [u]
    by_cases a : A ≤ f (i+1)
    · have a' := a.trans le
      by_cases t : f (i+1) = ⊤
      · have : f i = ⊤ := top_unique (t ▸ le)
        simp [t, this]
      · simp only [a, a', t, ite_true, ite_false]; split_ifs <;> omega
    · simp [a]
  have cu : cost u n ≤ 2 := by
    have t := cost_inc u (fun i => 2 - u i) n (fun i _ => by
      have := udown i
      have := u2 i
      constructor
      · omega
      · intro ne; omega)
    omega
  by_cases ex : ∃ i, ¬A ≤ f i
  · let i0 := Nat.find ex
    let g := fun i => f (max i i0)
    have gc := h (f i0) (Nat.find_spec ex) g
      (fun _ _ e => down (max_le_max_right _ e)) (by simp [g]) n
    have tot := cost_union g u n
    have : cost f n ≤ cost (fun i => (g i, u i)) n := by
      apply cost_le
      intro i e
      have e1 : f (max i i0) = f (max (i+1) i0) := congrArg Prod.fst e
      have e2 : u i = u (i+1) := congrArg Prod.snd e
      by_cases c : i0 ≤ i
      · rwa [max_eq_left c, max_eq_left (by omega)] at e1
      have a : A ≤ f i := not_not.mp (Nat.find_min ex (by omega : i < i0))
      by_cases a' : A ≤ f (i+1)
      · simp only [u, a, a', ite_true] at e2
        by_cases t : f i = ⊤ <;> by_cases t' : f (i+1) = ⊤
        · rw [t,t']
        · simp [t,t'] at e2
        · simp [t,t'] at e2
        · rw [two _ a t, two _ a' t']
      · simp only [u, a, a', ite_true, ite_false] at e2
        split_ifs at e2
    omega
  · push Not at ex
    have : cost f n ≤ cost u n := by
      apply cost_le
      intro i e2
      simp only [u, ex, ite_true] at e2
      by_cases t : f i = ⊤ <;> by_cases t' : f (i+1) = ⊤
      · rw [t,t']
      · simp [t,t'] at e2
      · simp [t,t'] at e2
      · rw [two _ (ex _) t, two _ (ex _) t']
    omega

end top
end Delone
