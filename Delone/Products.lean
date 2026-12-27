import Delone.Length

/-! Extend through a genuine homomorphism or the joint kernel of a family. -/
noncomputable section
namespace Delone
open Finset
variable {G Q : Type*} [Group G] [Group Q] {b c : ℕ}

theorem extend_short (φ : G →* Q) (a : Short Q b) (k : Cap φ.ker c) :
    Short G (b+c) :=
  Cap.extension φ (Cap.cut a le_top le_rfl) (k.cut inf_le_right le_rfl)

theorem subgroup_short {U : Subgroup G} (a : Short G b) : Short U b :=
  cap_iff_short.mp (Cap.cut a le_top le_rfl)

theorem equivalent_short (φ : Q ≃* G) (a : Short G b) : Short Q b :=
  Cap.pullback φ.toMonoidHom (Cap.cut a le_top le_rfl)
    (fun _ _ e => φ.injective (e.trans φ.map_one.symm))

variable {ι : Type*} {P : ι → Type*} [∀ i, Group (P i)]

def joint (φ : ∀ i, G →* P i) (s : Finset ι) : Subgroup G where
  carrier := {x | ∀ i ∈ s, φ i x = 1}
  one_mem' _ _ := map_one _
  mul_mem' := by intro a b ha hb i hi; rw [map_mul,ha i hi,hb i hi,one_mul]
  inv_mem' := by intro a ha i hi; rw [map_inv,ha i hi,inv_one]

theorem family_cap (φ : ∀ i, G →* P i) (s : Finset ι)
    (costs : ι → ℕ) (each : ∀ i, Short (P i) (costs i)) (U : Subgroup G)
    (joint_bound : Cap (U ⊓ joint φ s) c) : Cap U ((∑ i ∈ s, costs i)+c) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have e : U ⊓ joint φ ∅ = U :=
      le_antisymm inf_le_left fun x h => ⟨h,by intro i hi; simp at hi⟩
    simpa [e] using joint_bound
  | @insert i s hi ih =>
    have e : (U ⊓ (φ i).ker) ⊓ joint φ s = U ⊓ joint φ (insert i s) := by
      ext x
      change (x ∈ U ∧ φ i x = 1) ∧ (∀ j ∈ s, φ j x = 1) ↔
        x ∈ U ∧ (∀ j ∈ insert i s, φ j x = 1)
      simp [and_assoc]
    rw [sum_insert hi,add_assoc]
    exact Cap.extension (φ i) (Cap.cut (each i) le_top le_rfl)
      (ih _ (by rw [e]; exact joint_bound))

theorem projective_short [Fintype ι] (φ : ∀ i, G →* P i)
    (costs : ι → ℕ) (each : ∀ i, Short (P i) (costs i)) (k : Cap (joint φ univ) c) :
    Short G ((∑ i, costs i)+c) :=
  family_cap φ univ costs each ⊤ (k.cut inf_le_right le_rfl)

theorem product_short [Fintype ι] (costs : ι → ℕ) (each : ∀ i, Short (P i) (costs i)) :
    Short (∀ i, P i) (∑ i, costs i) := by
  let π : ∀ i, (∀ i, P i) →* P i := fun i => ⟨⟨fun x => x i,rfl⟩,fun _ _ => rfl⟩
  have k : joint π univ ≤ ⊥ :=
    fun x hx => Subgroup.mem_bot.mpr (funext fun i => hx i (mem_univ i))
  exact projective_short π costs each (cap_zero.cut k le_rfl)

end Delone
