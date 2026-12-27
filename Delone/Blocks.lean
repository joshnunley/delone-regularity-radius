import Delone.Primitive
import Delone.Sectors

noncomputable section
namespace Delone
open Finset

/-- The setwise stabilizer quotients Q carry primitive representation data.
The action of the permutation kernel only needs maps into those quotients. -/
def Blocks {d : ℕ} (U : Subgroup (Orth d)) (j : ℕ → ℕ) (c T : ℕ) :=
  ∃ (h : ℕ) (b : Fin h → ℕ), (∀ i, 1 ≤ b i) ∧ ∑ i, b i = d ∧
    ∃ (σ : U →* Equiv.Perm (Fin h)) (Q : Fin h → Type) (_ : ∀ i, Group (Q i))
      (φ : ∀ i, σ.ker →* Q i),
        (∀ i, PrimitiveData j c T (b i) (Q i)) ∧
        Spectrum (U.subtype.comp (σ.ker.subtype.comp (joint φ univ).subtype)) h

def RepresentationInput :=
  ∃ j : ℕ → ℕ, JordanSize j ∧ ∃ c T : ℕ,
    ∀ (d : ℕ), 1 ≤ d → ∀ U : Subgroup (Orth d), Finite U → Blocks U j c T

theorem linear_bound (perm : PermutationBound) (rep : RepresentationInput) :
    ∃ B, 1 ≤ B ∧ LinearBound B := by
  obtain ⟨j,hj,c,T,blocks⟩ := rep
  obtain ⟨C,primitive⟩ := primitive_linear perm hj c T
  refine ⟨C+8,by omega,?_⟩
  intro d hd U finite sep
  obtain ⟨h,b,pos,sum,σ,Q,_,φ,pr,spec⟩ := blocks d hd U finite
  have le : h ≤ d := by
    have a := sum_le_sum (s:=univ) (f:=fun _ => 1) (g:=b) (fun i _ => pos i)
    simpa [sum] using a
  have ph : 0 < h := by
    by_contra! a
    have : h = 0 := by omega
    subst h
    simp at sum
    omega
  have size := spectral_size U sep _
    (show Function.Injective (σ.ker.subtype.comp (joint φ univ).subtype) from
      fun _ _ e => Subtype.ext (Subtype.ext e)) spec
  have k := projective_short φ (fun i => C*b i)
    (fun i => primitive (Q i) (b i) (pos i) (pr i)) (cap_card size)
  rw [← mul_sum,sum] at k
  have t := extend_short σ (perm _ ph) (cap_iff_short.mpr k)
  apply cap_iff_short.mpr
  apply Cap.cut t le_rfl
  rw [add_mul]
  omega

theorem criterion (perm : PermutationBound) (rep : RepresentationInput) :
    ∃ B : ℕ, 1 ≤ B ∧
      (∀ (d m : ℕ), 1 ≤ d → 1 ≤ m → ∀ (X : Set (E d)) (R ρ : ℝ), Data X R →
        K B * (m:ℝ) * (d:ℝ) * R ≤ ρ → Few X ρ m → Conclusion X ρ m) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ (X : Set (E d)) (R ρ : ℝ), Data X R →
        K B * (d:ℝ) * R ≤ ρ → (∀ x y : X, Rel X ρ x y) → Regular X) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ (X : Set (E d)) (R : ℝ), Data X R → Regular X → ∀ x : X,
        (drops (tower X R x)).Finite ∧
        (drops (tower X R x)).ncard ≤ 8*(d+1)-1+B*d) := by
  obtain ⟨B,hb,b⟩ := linear_bound perm rep
  exact ⟨B,hb,fun _ _ hd hm _ _ _ => radius b hb hd hm,
    fun _ hd _ _ _ => transitivity b hb hd,fun _ hd _ _ => regular_drops b hd⟩

end Delone
