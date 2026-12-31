import Delone.Jordan
import Delone.Radius
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Real isometries act on the complex coordinate space by the same matrices. -/
noncomputable section
namespace Delone
variable {d : ℕ}

abbrev C (d : ℕ) := EuclideanSpace ℂ (Fin d)

def rePart (z : C d) : E d := WithLp.toLp 2 fun i => (z i).re
def imPart (z : C d) : E d := WithLp.toLp 2 fun i => (z i).im

/-- The vector with the given real and imaginary parts. -/
def mix (x y : E d) : C d := WithLp.toLp 2 fun i => ⟨x i,y i⟩

theorem re_mix (x y : E d) : rePart (mix x y) = x := rfl
theorem im_mix (x y : E d) : imPart (mix x y) = y := rfl
theorem mix_parts (z : C d) : mix (rePart z) (imPart z) = z := rfl

theorem mix_norm (x y : E d) : ‖mix x y‖^2 = ‖x‖^2+‖y‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change x i * x i + y i * y i = _
  ring

theorem mix_add (x y x' y' : E d) : mix (x+x') (y+y') = mix x y + mix x' y' := rfl

theorem mix_smul (c : ℂ) (x y : E d) :
    mix (c.re • x - c.im • y) (c.re • y + c.im • x) = c • mix x y := by
  ext i
  apply Complex.ext
  · change c.re * x i - c.im * y i = (c * (⟨x i,y i⟩ : ℂ)).re
    rw [Complex.mul_re]
  · change c.re * y i + c.im * x i = (c * (⟨x i,y i⟩ : ℂ)).im
    rw [Complex.mul_im]

theorem mix_sub (x y x' y' : E d) : mix (x-x') (y-y') = mix x y - mix x' y' := rfl

theorem parts_smul (c : ℂ) (z : C d) : rePart (c • z) = c.re • rePart z - c.im • imPart z ∧
    imPart (c • z) = c.re • imPart z + c.im • rePart z := by
  have h := mix_smul c (rePart z) (imPart z)
  rw [mix_parts] at h
  rw [← h]
  exact ⟨re_mix _ _,im_mix _ _⟩

/-- The complex linear extension of a real isometry. -/
def cplx : Orth d →* Iso (C d) where
  toFun A := {
    toFun := fun z => mix (A (rePart z)) (A (imPart z))
    invFun := fun z => mix (A.symm (rePart z)) (A.symm (imPart z))
    left_inv := fun z => by
      change mix (A.symm (A (rePart z))) (A.symm (A (imPart z))) = z
      rw [A.symm_apply_apply, A.symm_apply_apply, mix_parts]
    right_inv := fun z => by
      change mix (A (A.symm (rePart z))) (A (A.symm (imPart z))) = z
      rw [A.apply_symm_apply, A.apply_symm_apply, mix_parts]
    map_add' := fun z w => by
      change mix (A (rePart z + rePart w)) (A (imPart z + imPart w)) = _
      rw [map_add, map_add, mix_add]
    map_smul' := fun c z => by
      rw [(parts_smul c z).1, (parts_smul c z).2, map_sub, map_add, map_smul, map_smul, map_smul,
        map_smul, mix_smul]
      rfl
    norm_map' := fun z => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖mix (A (rePart z)) (A (imPart z))‖^2 = _
      rw [mix_norm, A.norm_map, A.norm_map, ← mix_norm, mix_parts] }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem cplx_real (A : Orth d) (x : E d) : cplx A (mix x 0) = mix (A x) 0 := by
  change mix (A x) (A 0) = _
  rw [map_zero]

theorem real_norm (x : E d) : ‖mix x 0‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [mix_norm, norm_zero]; ring

/-- A real isometry is as close to one as its complex extension. -/
theorem near_dev {A : Orth d} {v : ℝ} (h : Near (cplx A) v) : Dev A v := by
  intro x
  have := h (mix x 0)
  rw [cplx_real, real_norm] at this
  have e : mix (A x) 0 - mix x 0 = mix (A x - x) 0 := by
    rw [← mix_sub, sub_zero]
  rwa [e, real_norm] at this

end Delone
