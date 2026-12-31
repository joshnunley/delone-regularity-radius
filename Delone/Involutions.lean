import Delone.Splitting
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Commuting involutions of an alternating group cut out a small common eigenspace. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset Module

section eigen
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {m : ℕ} {T : Fin m → Iso V}

theorem small_common (S : Fin m → Fin m → Iso V) (comm : ∀ i j, Commute (T i) (T j))
    (sq : ∀ i, T i * T i = 1) (conj : ∀ i j k, i ≠ j → S i j * T k = T (Equiv.swap i j k) * S i j)
    {i j : Fin m} (ne : T i * T j ≠ 1) : ∃ χ : Fin m → ℂ, common T χ ≠ ⊥ ∧
      m * finrank ℂ (common T χ) ≤ 2 * finrank ℂ V := by
  have square {χ : Fin m → ℂ} (h : common T χ ≠ ⊥) (k : Fin m) : χ k * χ k = 1 := by
    obtain ⟨v,hv,v0⟩ := (Submodule.ne_bot_iff _).mp h
    have a := mem_common.mp hv k
    have b : (T k * T k) v = v := by rw [sq]; rfl
    rw [iso_mul, a, map_smul, a, smul_smul] at b
    have : (χ k * χ k - 1) • v = 0 := by rw [sub_smul, b, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right v0)
  obtain ⟨χ,hχ,dif⟩ : ∃ χ : Fin m → ℂ, common T χ ≠ ⊥ ∧ χ i ≠ χ j := by
    by_contra! all
    apply ne
    have full : (⊤ : Submodule ℂ V) ≤ (lm (T i * T j)).eigenspace 1 := by
      rw [← common_top comm]
      apply iSup_le
      intro χ
      by_cases h : common T χ = ⊥
      · rw [h]; exact bot_le
      intro v hv
      rw [Module.End.mem_eigenspace_iff, lm_apply, iso_mul, mem_common.mp hv j, map_smul,
        mem_common.mp hv i, smul_smul, ← all χ h, square h i]
    apply LinearIsometryEquiv.ext
    intro v
    have := Module.End.mem_eigenspace_iff.mp (full (Submodule.mem_top (x := v)))
    rw [lm_apply, one_smul] at this
    exact this
  refine ⟨χ,hχ,?_⟩
  let J := fun p => univ.filter fun k => χ k ≠ χ p
  obtain ⟨p,hp⟩ : ∃ p, m ≤ 2*(J p).card := by
    by_contra! all
    have cov : (univ : Finset (Fin m)) ⊆ J i ∪ J j := by
      intro k _
      by_contra h
      simp only [J, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at h
      exact dif (h.1.symm.trans h.2)
    have := (card_le_card cov).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fin] at this
    have := all i
    have := all j
    omega
  have move (k : J p) : finrank ℂ (common T χ) ≤
      finrank ℂ (common T (fun l => χ (Equiv.swap p k.val l))) := by
    have pk : p ≠ k.val := fun e => (mem_filter.mp k.property).2 (by rw [← e])
    rw [← mv_finrank (S p k.val)]
    apply Submodule.finrank_mono
    rintro _ ⟨v,hv,rfl⟩
    refine mem_common.mpr fun l => ?_
    have c := conj p k.val (Equiv.swap p k.val l) pk
    rw [Equiv.swap_apply_self] at c
    rw [lm_apply, ← iso_mul, ← c, iso_mul, mem_common.mp hv, map_smul]
  have inj : Function.Injective fun (k : J p) l => χ (Equiv.swap p k.val l) := by
    intro k k' e
    by_contra n
    have h := congrFun e k.val
    have k1 := (mem_filter.mp k.property).2
    simp only [Equiv.swap_apply_right] at h
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => k1 (by rw [e])) (fun e => n (Subtype.ext e))] at h
    exact k1 h.symm
  have ind := finrank_sum_le ((common_indep comm).comp inj)
  have low := sum_le_sum fun (k : J p) (_ : k ∈ univ) => move k
  rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at low
  have := low.trans ind
  calc m * finrank ℂ (common T χ) ≤ 2*(J p).card * finrank ℂ (common T χ) :=
        Nat.mul_le_mul_right _ hp
    _ = 2*((J p).card * finrank ℂ (common T χ)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 this

end eigen

section alternating
open Equiv Equiv.Perm
variable {α : Type*} [DecidableEq α] [Fintype α] {m : ℕ} (f : Fin (m+1) × Bool ↪ α)

def pairSwap (k : Fin (m+1)) : Perm α := swap (f (k,false)) (f (k,true))

def pairMove (i j : Fin (m+1)) : Perm α :=
  swap (f (i,false)) (f (j,false)) * swap (f (i,true)) (f (j,true))

omit [Fintype α] in
omit [DecidableEq α] in
theorem pair_ne (k : Fin (m+1)) : f (k,false) ≠ f (k,true) := fun e => by
  have := f.injective e; simp at this

omit [Fintype α] in
theorem pairMove_apply {i j : Fin (m+1)} (k : Fin (m+1)) (b : Bool) :
    pairMove f i j (f (k,b)) = f (swap i j k,b) := by
  have other {b c : Bool} (bc : b ≠ c) (k : Fin (m+1)) :
      swap (f (i,c)) (f (j,c)) (f (k,b)) = f (k,b) :=
    swap_apply_of_ne_of_ne (fun e => bc (congrArg Prod.snd (f.injective e)))
      (fun e => bc (congrArg Prod.snd (f.injective e)))
  have same (c : Bool) (k : Fin (m+1)) :
      swap (f (i,c)) (f (j,c)) (f (k,c)) = f (swap i j k,c) := by
    by_cases ki : k = i
    · rw [ki, swap_apply_left, swap_apply_left]
    by_cases kj : k = j
    · rw [kj, swap_apply_right, swap_apply_right]
    rw [swap_apply_of_ne_of_ne ki kj, swap_apply_of_ne_of_ne]
    · exact fun e => ki (congrArg Prod.fst (f.injective e))
    · exact fun e => kj (congrArg Prod.fst (f.injective e))
  rw [pairMove, mul_apply]
  cases b
  · rw [other (by decide), same]
  · rw [same, other (by decide)]

omit [Fintype α] in
theorem pairMove_conj (i j k : Fin (m+1)) :
    pairMove f i j * pairSwap f k = pairSwap f (swap i j k) * pairMove f i j := by
  rw [← mul_inv_eq_iff_eq_mul, pairSwap, ← swap_apply_apply, pairMove_apply, pairMove_apply]
  rfl

omit [Fintype α] in
theorem pairSwap_comm (i j : Fin (m+1)) : Commute (pairSwap f i) (pairSwap f j) := by
  by_cases ij : i = j
  · rw [ij]
  apply Equiv.Perm.Disjoint.commute
  rw [disjoint_iff_eq_or_eq]
  intro z
  by_cases z1 : z = f (i,false)
  · right; rw [z1]
    exact swap_apply_of_ne_of_ne (fun e => ij (congrArg Prod.fst (f.injective e)))
      (fun e => ij (congrArg Prod.fst (f.injective e)))
  by_cases z2 : z = f (i,true)
  · right; rw [z2]
    exact swap_apply_of_ne_of_ne (fun e => ij (congrArg Prod.fst (f.injective e)))
      (fun e => ij (congrArg Prod.fst (f.injective e)))
  left; exact swap_apply_of_ne_of_ne z1 z2

omit [Fintype α] in
theorem pairSwap_sq (k : Fin (m+1)) : pairSwap f k * pairSwap f k = 1 := swap_mul_self _ _

/-- The even involutions, all using the last pair. -/
def evenSwap (k : Fin m) : Perm α := pairSwap f k.castSucc * pairSwap f (Fin.last m)

theorem evenSwap_mem (k : Fin m) : evenSwap f k ∈ alternatingGroup α :=
  mul_mem_alternatingGroup_of_isSwap ⟨_,_,pair_ne f _,rfl⟩ ⟨_,_,pair_ne f _,rfl⟩

theorem evenMove_mem {i j : Fin (m+1)} (ij : i ≠ j) : pairMove f i j ∈ alternatingGroup α :=
  mul_mem_alternatingGroup_of_isSwap
    ⟨_,_,fun e => ij (congrArg Prod.fst (f.injective e)),rfl⟩
    ⟨_,_,fun e => ij (congrArg Prod.fst (f.injective e)),rfl⟩

omit [Fintype α] in
theorem evenSwap_comm (i j : Fin m) : Commute (evenSwap f i) (evenSwap f j) :=
  ((pairSwap_comm f _ _).mul_right (pairSwap_comm f _ _)).mul_left
    ((pairSwap_comm f _ _).mul_right (pairSwap_comm f _ _))

omit [Fintype α] in
theorem evenSwap_sq (k : Fin m) : evenSwap f k * evenSwap f k = 1 := by
  rw [evenSwap]
  calc pairSwap f k.castSucc * pairSwap f (Fin.last m) * (pairSwap f k.castSucc * pairSwap f (Fin.last m))
      = pairSwap f k.castSucc * (pairSwap f (Fin.last m) * pairSwap f k.castSucc) *
          pairSwap f (Fin.last m) := by group
    _ = pairSwap f k.castSucc * (pairSwap f k.castSucc * pairSwap f (Fin.last m)) *
          pairSwap f (Fin.last m) := by rw [(pairSwap_comm f _ _).eq]
    _ = (pairSwap f k.castSucc * pairSwap f k.castSucc) *
          (pairSwap f (Fin.last m) * pairSwap f (Fin.last m)) := by group
    _ = 1 := by rw [pairSwap_sq, pairSwap_sq, one_mul]

omit [Fintype α] in
theorem evenSwap_conj (i j k : Fin m) : pairMove f i.castSucc j.castSucc * evenSwap f k =
    evenSwap f (swap i j k) * pairMove f i.castSucc j.castSucc := by
  have a : swap i.castSucc j.castSucc k.castSucc = (swap i j k).castSucc :=
    ((Fin.castSucc_injective m).map_swap i j k).symm
  have b : swap i.castSucc j.castSucc (Fin.last m) = Fin.last m :=
    swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last j).ne'
  rw [evenSwap, evenSwap, ← mul_assoc, pairMove_conj, mul_assoc, pairMove_conj, ← mul_assoc, a, b]

omit [Fintype α] in
theorem evenSwap_ne {i j : Fin m} (ij : i ≠ j) : evenSwap f i * evenSwap f j ≠ 1 := by
  intro h
  have e : evenSwap f i = evenSwap f j := by
    have := mul_eq_one_iff_eq_inv.mp h
    rwa [inv_eq_of_mul_eq_one_left (evenSwap_sq f j)] at this
  have := mul_right_cancel e
  have k := DFunLike.congr_fun this (f (i.castSucc,false))
  rw [pairSwap, pairSwap, swap_apply_left, swap_apply_of_ne_of_ne] at k
  · exact pair_ne f _ k.symm
  · exact fun e => ij (Fin.castSucc_injective m (congrArg Prod.fst (f.injective e)))
  · exact fun e => ij (Fin.castSucc_injective m (congrArg Prod.fst (f.injective e)))

end alternating

end Delone
