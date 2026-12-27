import Delone.Chains

noncomputable section
namespace Delone
open scoped Classical
variable {G : Type*} [Group G] {U V : Subgroup G} {b : ℕ}

def Short (G : Type*) [Group G] (b : ℕ) := Cap (⊤ : Subgroup G) b

theorem cap_iff_short : Cap U b ↔ Short U b := by
  constructor
  · intro h
    apply Cap.pullback U.subtype (h.cut (Subgroup.map_subtype_le ⊤) le_rfl)
    exact fun _ _ e => Subtype.ext e
  intro h f down start n
  let s := fun i => (f i).subgroupOf U
  apply le_trans _ (h s (fun _ _ ij => Subgroup.subgroupOf_mono U (down ij)) le_top n)
  have m (i : ℕ) : (s i).map U.subtype = f i :=
    (Subgroup.subgroupOf_map_subtype _ _).trans
      (inf_eq_left.mpr ((down (Nat.zero_le _)).trans start))
  exact cost_le f s n fun i e => (m i).symm.trans ((congrArg _ e).trans (m (i+1)))

theorem strict_card [Finite U] (le : V ≤ U) (ne : U ≠ V) :
    2 * Nat.card V ≤ Nat.card U := by
  let W := V.subgroupOf U
  have b : W.index ≠ 1 := by
    intro h
    have e := Subgroup.index_eq_one.mp h
    apply ne
    refine le_antisymm (fun x hx => ?_) le
    have u : (⟨x,hx⟩ : U) ∈ W := e.symm ▸ Subgroup.mem_top _
    exact u
  have a : W.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have c : Nat.card W = Nat.card V :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le).toEquiv
  rw [← c, ← W.index_mul_card]
  exact Nat.mul_le_mul_right _ (by omega)

theorem chain_power (f : ℕ → Subgroup G) (down : Antitone f) [Finite (f 0)] (n : ℕ) :
    2 ^ cost f n * Nat.card (f n) ≤ Nat.card (f 0) := by
  have finite (i : ℕ) : Finite (f i) :=
    Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp (inferInstance : Finite (f 0))).subset
      (show (f i : Set G) ⊆ (f 0 : Set G) from down (Nat.zero_le _)))
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    unfold cost at *
    rw [Finset.sum_range_succ]
    apply le_trans _ ih
    split
    · next e => rw [← e,add_zero]
    · next ne =>
        rw [pow_succ,mul_assoc]
        let := finite n
        exact Nat.mul_le_mul_left _ (strict_card (down (Nat.le_succ _)) ne)

theorem cap_card [Finite U] (size : Nat.card U ≤ 2^b) : Cap U b := by
  intro f down start n
  have finite (i : ℕ) : Finite (f i) :=
    Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp (inferInstance : Finite U)).subset
      (show (f i : Set G) ⊆ (U : Set G) from (down (Nat.zero_le _)).trans start))
  let := finite 0
  let := finite n
  apply (Nat.pow_le_pow_iff_right (show 1 < (2:ℕ) by decide)).mp
  exact le_trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
    ((chain_power f down n).trans ((Subgroup.card_le_of_le start).trans size))

theorem short_card [Finite G] (size : Nat.card G ≤ 2^b) : Short G b := by
  apply cap_card
  exact (Nat.card_le_card_of_injective (fun x : (⊤:Subgroup G) => (x:G))
    Subtype.val_injective).trans size

end Delone
