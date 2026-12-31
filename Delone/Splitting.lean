import Mathlib.LinearAlgebra.DirectSum.Finite
import Delone.Jordan
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DFinsupp

/-! Direct sum decompositions permuted by a group of isometries, and primitive groups. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset Module

section maps
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The underlying linear map. -/
def lm (g : Iso V) : End ℂ V := g.toLinearEquiv.toLinearMap

theorem lm_apply (g : Iso V) (v : V) : lm g v = g v := rfl

/-- The image of a subspace. -/
def mv (g : Iso V) (W : Submodule ℂ V) : Submodule ℂ V := W.map (lm g)

theorem mem_mv {g : Iso V} {W : Submodule ℂ V} {v : V} : v ∈ mv g W ↔ ∃ w ∈ W, g w = v := Iff.rfl

theorem mv_mem {g : Iso V} {W : Submodule ℂ V} {w : V} (h : w ∈ W) : g w ∈ mv g W := ⟨w,h,rfl⟩

theorem mv_one (W : Submodule ℂ V) : mv 1 W = W := by
  ext v; rw [mem_mv]
  exact ⟨by rintro ⟨w,h,rfl⟩; exact h,fun h => ⟨v,h,rfl⟩⟩

theorem mv_mul (g h : Iso V) (W : Submodule ℂ V) : mv (g*h) W = mv g (mv h W) := by
  ext v; rw [mem_mv, mem_mv]
  constructor
  · rintro ⟨w,hw,rfl⟩; exact ⟨h w,mv_mem hw,rfl⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩; exact ⟨w,hw,rfl⟩

theorem mv_inv_cancel (g : Iso V) (W : Submodule ℂ V) : mv g⁻¹ (mv g W) = W := by
  rw [← mv_mul, inv_mul_cancel, mv_one]

theorem mv_cancel_inv (g : Iso V) (W : Submodule ℂ V) : mv g (mv g⁻¹ W) = W := by
  rw [← mv_mul, mul_inv_cancel, mv_one]

theorem mv_inj {g : Iso V} {W X : Submodule ℂ V} (h : mv g W = mv g X) : W = X := by
  rw [← mv_inv_cancel g W, h, mv_inv_cancel]

theorem mv_mono (g : Iso V) {W X : Submodule ℂ V} (h : W ≤ X) : mv g W ≤ mv g X :=
  Submodule.map_mono h

theorem mv_bot (g : Iso V) : mv g ⊥ = ⊥ := Submodule.map_bot _

theorem mv_top (g : Iso V) : mv g ⊤ = ⊤ :=
  top_unique fun v _ => ⟨g⁻¹ v,Submodule.mem_top,by
    change (g*g⁻¹) v = v; rw [mul_inv_cancel]; rfl⟩

theorem mv_sSup (g : Iso V) (S : Set (Submodule ℂ V)) : mv g (sSup S) = sSup (mv g '' S) := by
  unfold mv
  rw [sSup_eq_iSup', Submodule.map_iSup, sSup_image', ]

theorem mv_finrank (g : Iso V) (W : Submodule ℂ V) : finrank ℂ (mv g W) = finrank ℂ W :=
  LinearEquiv.finrank_map_eq g.toLinearEquiv W

theorem mv_stable {g : Iso V} {W : Submodule ℂ V} [FiniteDimensional ℂ V] (h : mv g W ≤ W) :
    mv g W = W := Submodule.eq_of_le_of_finrank_eq h (mv_finrank g W)

/-- The restriction of an isometry to a subspace that it preserves. -/
def onSub {W : Submodule ℂ V} (g : Iso V) (h : mv g W = W) : Iso W where
  toFun w := ⟨g w,h.le (mv_mem w.property)⟩
  invFun w := ⟨g⁻¹ w,by
    have : g⁻¹ w ∈ mv g⁻¹ (mv g W) := mv_mem (h.ge w.property)
    rwa [mv_inv_cancel] at this⟩
  left_inv w := Subtype.ext (by change (g⁻¹*g) w = w; rw [inv_mul_cancel]; rfl)
  right_inv w := Subtype.ext (by change (g*g⁻¹) w = w; rw [mul_inv_cancel]; rfl)
  map_add' _ _ := Subtype.ext (map_add g _ _)
  map_smul' _ _ := Subtype.ext (map_smul g _ _)
  norm_map' w := g.norm_map w

end maps

section dimension
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type*} [Fintype ι] {A : ι → Submodule ℂ V}

theorem finrank_sum_le (h : iSupIndep A) : ∑ i, finrank ℂ (A i) ≤ finrank ℂ V := by
  rw [← Module.finrank_directSum]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := DirectSum.coeLinearMap A) h.dfinsupp_lsum_injective

theorem finrank_le_sum (h : ⨆ i, A i = ⊤) : finrank ℂ V ≤ ∑ i, finrank ℂ (A i) := by
  rw [← Module.finrank_directSum]
  apply LinearMap.finrank_le_finrank_of_surjective (f := DirectSum.coeLinearMap A)
  rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap, h]

theorem indep_of_finrank (h : ⨆ i, A i = ⊤) (e : ∑ i, finrank ℂ (A i) ≤ finrank ℂ V) :
    iSupIndep A := by
  apply iSupIndep_of_dfinsupp_lsum_injective
  have s : Function.Surjective (DirectSum.coeLinearMap A) := by
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap, h]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := DirectSum.coeLinearMap A) ?_).mpr s
  rw [Module.finrank_directSum]
  exact le_antisymm e (finrank_le_sum h)

end dimension

section splitting
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A direct sum decomposition into nonzero subspaces. -/
def Splitting (S : Set (Submodule ℂ V)) : Prop := sSupIndep S ∧ sSup S = ⊤ ∧ ⊥ ∉ S

/-- The group permutes no direct sum decomposition into more than one nonzero subspace. -/
def Primitive (P : Subgroup (Iso V)) : Prop :=
  ∀ S : Set (Submodule ℂ V), Splitting S → (∀ g ∈ P, ∀ W ∈ S, mv g W ∈ S) → S.Subsingleton

variable [FiniteDimensional ℂ V]

/-- Primitive groups are irreducible. -/
theorem Primitive.irreducible {P : Subgroup (Iso V)} (h : Primitive P) {W : Submodule ℂ V}
    (inv : ∀ g ∈ P, mv g W ≤ W) : W = ⊥ ∨ W = ⊤ := by
  by_contra! ne
  have perp : ∀ g ∈ P, mv g Wᗮ = Wᗮ := by
    intro g hg
    apply mv_stable
    rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_orthogonal] at *
    intro u hu
    obtain ⟨w,hw,rfl⟩ := (mv_stable (inv g hg)).ge hu
    change inner ℂ (g w) (g v) = 0
    rw [LinearIsometryEquiv.inner_map_map]
    exact hv w hw
  have ne' : Wᗮ ≠ ⊥ := fun e => ne.2 (Submodule.orthogonal_eq_bot_iff.mp e)
  have dis : Disjoint W Wᗮ := W.isOrtho_orthogonal_right.disjoint
  have distinct : W ≠ Wᗮ := by
    intro e
    rw [← e] at dis
    exact ne.1 (disjoint_self.mp dis)
  have split : Splitting ({W,Wᗮ} : Set (Submodule ℂ V)) := by
    refine ⟨(sSupIndep_pair distinct).mpr dis,?_,?_⟩
    · rw [sSup_pair]
      exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
    · rintro (e|e)
      · exact ne.1 e.symm
      · exact ne' e.symm
  apply distinct
  refine h _ split ?_ (Or.inl rfl) (Or.inr rfl)
  rintro g hg X (rfl|rfl)
  · exact Or.inl (mv_stable (inv g hg))
  · exact Or.inr (perp g hg)

theorem iso_semisimple (g : Iso V) : (lm g).IsSemisimple := by
  rw [Module.End.isSemisimple_iff]
  intro W hW
  have e : mv g W = W := mv_stable (Submodule.map_le_iff_le_comap.mpr hW)
  refine ⟨Wᗮ,?_,Submodule.isCompl_orthogonal W⟩
  intro v hv
  change g v ∈ Wᗮ
  rw [Submodule.mem_orthogonal] at *
  intro u hu
  obtain ⟨w,hw,rfl⟩ := e.ge hu
  change inner ℂ (g w) (g v) = 0
  rw [LinearIsometryEquiv.inner_map_map]
  exact hv w hw

/-- The common eigenspace of a family of isometries. -/
def common {ι : Type*} (f : ι → Iso V) (χ : ι → ℂ) : Submodule ℂ V := ⨅ i, (lm (f i)).eigenspace (χ i)

omit [FiniteDimensional ℂ V] in
theorem mem_common {ι : Type*} {f : ι → Iso V} {χ : ι → ℂ} {v : V} :
    v ∈ common f χ ↔ ∀ i, f i v = χ i • v := by
  simp only [common, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, lm_apply]

variable {ι : Type*} {f : ι → Iso V}

theorem common_gen (χ : ι → ℂ) : common f χ = ⨅ i, (lm (f i)).maxGenEigenspace (χ i) := by
  unfold common
  congr 1; ext1 i
  rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr
    (iso_semisimple (f i))).maxGenEigenspace_eq_eigenspace]

omit [FiniteDimensional ℂ V] in
theorem lm_commute {g h : Iso V} (c : Commute g h) : Commute (lm g) (lm h) :=
  LinearMap.ext fun v => DFunLike.congr_fun c.eq v

theorem common_indep (c : ∀ i j, Commute (f i) (f j)) : iSupIndep (common f) := by
  have : common f = fun χ => ⨅ i, (lm (f i)).maxGenEigenspace (χ i) := funext common_gen
  rw [this]
  apply Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
  intro i j φ
  exact Module.End.mapsTo_maxGenEigenspace_of_comm (lm_commute (c j i)) φ

theorem common_top (c : ∀ i j, Commute (f i) (f j)) : ⨆ χ, common f χ = ⊤ := by
  have : common f = fun χ => ⨅ i, (lm (f i)).maxGenEigenspace (χ i) := funext common_gen
  rw [this]
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun i => lm (f i)) (fun i j _ => lm_commute (c i j))
    (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)

/-- Abelian normal subgroups of a primitive group consist of scalars. -/
theorem Primitive.scalar {P : Subgroup (Iso V)} (h : Primitive P) (A : Subgroup (Iso V))
    (_ : A ≤ P) (norm : ∀ g ∈ P, ∀ a ∈ A, g*a*g⁻¹ ∈ A)
    (ab : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {a : Iso V} (ha : a ∈ A) :
    ∃ μ : ℂ, ∀ v, a v = μ • v := by
  let f : A → Iso V := fun a => a.val
  have c : ∀ i j, Commute (f i) (f j) := fun i j => ab _ i.property _ j.property
  let S : Set (Submodule ℂ V) := Set.range (common f) \ {⊥}
  have top : sSup S = ⊤ := by
    rw [sSup_sdiff_singleton_bot, sSup_range]; exact common_top c
  have split : Splitting S :=
    ⟨(common_indep c).sSupIndep_range.mono Set.sdiff_subset,top,fun h => h.2 rfl⟩
  have sub : S.Subsingleton := by
    apply h S split
    rintro g hg _ ⟨⟨χ,rfl⟩,ne⟩
    refine ⟨⟨fun a => χ ⟨g⁻¹*a.val*g,?_⟩,?_⟩,?_⟩
    · have := norm g⁻¹ (P.inv_mem hg) a.val a.property
      rwa [inv_inv] at this
    · ext v
      rw [mem_common, mem_mv]
      constructor
      · intro hv
        refine ⟨g⁻¹ v,mem_common.mpr fun a => ?_,by change (g*g⁻¹) v = v; rw [mul_inv_cancel]; rfl⟩
        have m : g*a.val*g⁻¹ ∈ A := norm g hg a.val a.property
        have := hv ⟨g*a.val*g⁻¹,m⟩
        have e : (⟨g⁻¹*(g*a.val*g⁻¹)*g,by
          have := norm g⁻¹ (P.inv_mem hg) _ m; rwa [inv_inv] at this⟩ : A) = a :=
          Subtype.ext (by group)
        change (g*a.val*g⁻¹) v = χ _ • v at this
        rw [e] at this
        have k := congrArg (g⁻¹ ·) this
        simp only [map_smul] at k
        rw [← k]
        change a.val (g⁻¹ v) = (g⁻¹*(g*a.val*g⁻¹)) v
        rw [show g⁻¹*(g*a.val*g⁻¹) = a.val*g⁻¹ by group]
        rfl
      · rintro ⟨w,hw,rfl⟩ a
        have := mem_common.mp hw ⟨g⁻¹*a.val*g,by
          have := norm g⁻¹ (P.inv_mem hg) a.val a.property
          rwa [inv_inv] at this⟩
        have k := congrArg (g ·) this
        simp only [map_smul] at k
        rw [← k]
        change (a.val*g) w = (g*(g⁻¹*a.val*g)) w
        congr 1; group
    · intro e
      exact ne (by
        rw [Set.mem_singleton_iff] at *
        rw [← mv_inv_cancel g (common f χ), e, mv_bot])
  by_cases em : S = ∅
  · rw [em, sSup_empty] at top
    refine ⟨1,fun v => ?_⟩
    have z (u : V) : u = 0 := (Submodule.mem_bot ℂ).mp (top ▸ Submodule.mem_top)
    rw [z (a v), z ((1:ℂ) • v)]
  obtain ⟨X,hX⟩ := Set.nonempty_iff_ne_empty.mpr em
  have e : S = {X} := sub.eq_singleton_of_mem hX
  rw [e, sSup_singleton] at top
  obtain ⟨⟨χ,rfl⟩,_⟩ := hX
  exact ⟨χ ⟨a,ha⟩,fun v => mem_common.mp (top ▸ Submodule.mem_top : v ∈ common f χ) ⟨a,ha⟩⟩

end splitting
end Delone
