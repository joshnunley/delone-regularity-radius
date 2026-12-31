import Delone.Green
import Delone.Scalar
import Delone.Complexify

/-! Finite separated groups of real isometries have chains of linear length. A decomposition
of the complex coordinate space with the largest number of permuted summands gives primitive
stabilizers. The permutation of the summands, the primitive quotients, and the subgroup
acting by scalars on every summand each contribute a linear number of steps. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset Module

section action
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {G : Type*} [Group G] {ρ : G →* Iso V} {S : Finset (Submodule ℂ V)}

/-- The permutation of the summands. -/
def summands (h : Permuted ρ S) : G →* Equiv.Perm S where
  toFun g := {
    toFun := fun W => ⟨mv (ρ g) W,h.move g W W.property⟩
    invFun := fun W => ⟨mv (ρ g⁻¹) W,h.move g⁻¹ W W.property⟩
    left_inv := fun W => Subtype.ext (by
      change mv (ρ g⁻¹) (mv (ρ g) W) = W
      rw [map_inv, mv_inv_cancel])
    right_inv := fun W => Subtype.ext (by
      change mv (ρ g) (mv (ρ g⁻¹) W) = W
      rw [map_inv, mv_cancel_inv]) }
  map_one' := by
    ext W : 2
    change mv (ρ 1) W = W
    rw [map_one, mv_one]
  map_mul' a b := by
    ext W : 2
    change mv (ρ (a*b)) W = mv (ρ a) (mv (ρ b) W)
    rw [map_mul, mv_mul]

theorem summands_ker (h : Permuted ρ S) (W : S) : (summands h).ker ≤ keep ρ W.val := by
  intro g hg
  exact congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) W)

/-- The quotient of the action on one summand by scalars. -/
def toBlock (h : Permuted ρ S) (W : S) : (summands h).ker →*
    (onBlock ρ W.val).range ⧸ (scalars W.val).subgroupOf (onBlock ρ W.val).range :=
  (QuotientGroup.mk' _).comp
    ((onBlock ρ W.val).rangeRestrict.comp (Subgroup.inclusion (summands_ker h W)))

theorem toBlock_scalar (h : Permuted ρ S) (W : S) {g : (summands h).ker}
    (one : toBlock h W g = 1) : ∃ μ : ℂ, ∀ w ∈ W.val, ρ g.val w = μ • w := by
  have := (QuotientGroup.eq_one_iff _).mp one
  obtain ⟨μ,hμ⟩ := Subgroup.mem_subgroupOf.mp this
  exact ⟨μ,fun w hw => congrArg Subtype.val (hμ ⟨w,hw⟩)⟩

end action

theorem linear_bound (green : GreenAlternating) : ∃ B, 1 ≤ B ∧ LinearBound B := by
  obtain ⟨B,primitive⟩ := primitive_linear green
  refine ⟨B+306,by omega,?_⟩
  intro d hd U finite sep
  let ρ : U →* Iso (C d) := cplx.comp U.subtype
  obtain ⟨S,perm,prim⟩ := primitive_blocks ρ
  have dim : finrank ℂ (C d) = d := finrank_euclideanSpace_fin
  have le : S.card ≤ d := (parts_le perm.split).trans dim.le
  have total := parts_sum perm.split
  rw [dim] at total
  have each (W : S) : Short ((onBlock ρ W.val).range ⧸
      (scalars W.val).subgroupOf (onBlock ρ W.val).range) (B*finrank ℂ W.val) := by
    apply primitive W.val _ (Finite.of_surjective _ (onBlock ρ W.val).rangeRestrict_surjective)
      (prim W.val W.property)
    apply Nat.one_le_iff_ne_zero.mpr
    intro e
    exact perm.split.2.2 (Submodule.finrank_eq_zero.mp e ▸ W.property)
  have size : Nat.card (joint (toBlock perm) univ) ≤ 2^(6*S.card) := by
    apply scalar_size (ρ.comp ((summands perm).ker.subtype.comp
      (joint (toBlock perm) univ).subtype)) _ perm.split
    · intro g W hW
      exact toBlock_scalar perm ⟨W,hW⟩ (g.property ⟨W,hW⟩ (mem_univ _))
    · intro g hg
      have := sep g.val.val.val g.val.val.property (near_dev hg)
      exact Subtype.ext (Subtype.ext (Subtype.ext this))
  have k := projective_short (toBlock perm) (fun W => B*finrank ℂ W.val) each (cap_card size)
  rw [← mul_sum, sum_coe_sort S (fun W => finrank ℂ W), total] at k
  have t := extend_short (summands perm)
    (short_fin (Fintype.card_coe S) (perm_linear S.card)) (cap_iff_short.mpr k)
  apply cap_iff_short.mpr
  apply t.mono
  rw [add_mul]
  omega

theorem criterion (green : GreenAlternating) :
    ∃ B : ℕ, 1 ≤ B ∧
      (∀ (d m : ℕ), 1 ≤ d → 1 ≤ m → ∀ (X : Set (E d)) (R ρ : ℝ), Data X R →
        K B * (m:ℝ) * (d:ℝ) * R ≤ ρ → Few X ρ m → Conclusion X ρ m) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ (X : Set (E d)) (R ρ : ℝ), Data X R →
        K B * (d:ℝ) * R ≤ ρ → (∀ x y : X, Rel X ρ x y) → Regular X) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ (X : Set (E d)) (R : ℝ), Data X R → Regular X → ∀ x : X,
        (drops (tower X R x)).Finite ∧
        (drops (tower X R x)).ncard ≤ 8*(d+1)-1+B*d) := by
  obtain ⟨B,hb,b⟩ := linear_bound green
  exact ⟨B,hb,fun _ _ hd hm _ _ _ => radius b hb hd hm,
    fun _ hd _ _ _ => transitivity b hb hd,fun _ hd _ _ => regular_drops b hd⟩

end Delone
