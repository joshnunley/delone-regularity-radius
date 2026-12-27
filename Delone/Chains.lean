import Delone.Count

/-! Chains need not be normal series. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset
variable {G H' : Type*} [Group G] [Group H'] {U V : Subgroup G} {b c : ℕ}

theorem cost_le {α β : Type*} (f : ℕ → α) (g : ℕ → β) (n : ℕ)
    (h : ∀ i, g i = g (i+1) → f i = f (i+1)) : cost f n ≤ cost g n := by
  unfold cost
  refine sum_le_sum fun i _ => ?_
  by_cases e : g i = g (i+1)
  · simp [e,h i e]
  · simp [e]; split <;> simp

theorem Cap.cut (a : Cap U b) (le : V ≤ U) (bc : b ≤ c) : Cap V c :=
  fun f down start n => (a f down (start.trans le) n).trans bc

theorem cap_zero : Cap (⊥ : Subgroup G) 0 := by
  intro f down start n
  have h (i : ℕ) := bot_unique ((down (Nat.zero_le i)).trans start)
  simp [cost,h]

theorem same_subgroup (φ : G →* H') (le : V ≤ U) (im : U.map φ = V.map φ)
    (ker : U ⊓ φ.ker = V ⊓ φ.ker) : U = V := by
  refine le_antisymm (fun x hx => ?_) le
  have ht : φ x ∈ V.map φ := by rw [← im]; exact ⟨x,hx,rfl⟩
  obtain ⟨y,hy,e⟩ := Subgroup.mem_map.mp ht
  have h : x * y⁻¹ ∈ U ⊓ φ.ker :=
    ⟨U.mul_mem hx (U.inv_mem (le hy)), MonoidHom.mem_ker.mpr (by simp [e])⟩
  rw [ker] at h
  simpa using V.mul_mem h.1 hy

theorem Cap.extension (φ : G →* H') (hi : Cap (U.map φ) b)
    (hk : Cap (U ⊓ φ.ker) c) : Cap U (b+c) := by
  intro f down start n
  let I := fun i => (f i).map φ
  let W := fun i => f i ⊓ φ.ker
  have a := hi I (fun _ _ e => Subgroup.map_mono (down e)) (Subgroup.map_mono start) n
  have k := hk W (fun _ _ e => inf_le_inf_right _ (down e)) (inf_le_inf_right _ start) n
  apply le_trans _ (le_trans (cost_union I W n) (add_le_add a k))
  apply cost_le
  intro i h
  exact same_subgroup φ (down (Nat.le_succ _)) (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem Cap.pullback (φ : G →* H') (hi : Cap (U.map φ) b)
    (inj : ∀ g ∈ U, φ g = 1 → g = 1) : Cap U b := by
  have k : U ⊓ φ.ker ≤ ⊥ :=
    fun x hx => Subgroup.mem_bot.mpr (inj x hx.1 (MonoidHom.mem_ker.mp hx.2))
  exact Cap.extension φ hi (cap_zero.cut k le_rfl)

end Delone
