import Delone.Radius
import Delone.Products
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Real

/-! The explicit prescribed-window alternative uses only volume, not classification. -/
noncomputable section
namespace Delone
open MeasureTheory Metric Module

theorem packing {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Finite ι] (f : ι → V) (bounded : ∀ i, ‖f i‖ ≤ 1)
    (gap : ∀ i j, i ≠ j → 1/8 ≤ dist (f i) (f j)) :
    Nat.card ι ≤ 17^finrank ℝ V := by
  let := Fintype.ofFinite ι
  let := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  have ball_scale (x : V) (r : ℝ) (p : 0 < r) :
      μ.real (ball x r) = r^(finrank ℝ V) * μ.real (ball 0 1) := by
    rw [measureReal_def,μ.addHaar_ball_of_pos x p,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),measureReal_def]
  have pos : 0 < μ.real (ball (0:V) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  let F := fun i => ball (f i) (1/16)
  have disjoint : Pairwise (Function.onFun Disjoint F) := by
    intro i j ne
    exact ball_disjoint_ball (by linarith [gap i j ne])
  have sub : (⋃ i, F i) ⊆ ball (0:V) (17/16) := by
    intro v hv
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv
    have u : dist v (f i) < 1/16 := hi
    have b : dist (f i) 0 ≤ 1 := by simpa using bounded i
    exact lt_of_le_of_lt (dist_triangle _ (f i) _) (by linarith)
  have h := measureReal_mono (μ:=μ) sub measure_ball_lt_top.ne
  rw [measureReal_iUnion_fintype disjoint (fun _ => measurableSet_ball)
    (fun _ => measure_ball_lt_top.ne),ball_scale _ _ (by norm_num)] at h
  simp only [F,ball_scale _ (1/16) (by norm_num), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc] at h
  have k := le_of_mul_le_mul_right h pos
  rw [show (17/16:ℝ) = 17*(1/16) by norm_num, mul_pow] at k
  have le := le_of_mul_le_mul_right k (by positivity)
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast le

variable {d : ℕ}

abbrev Operators (d : ℕ) := E d →L[ℝ] E d

theorem matrix_dimension (d : ℕ) : finrank ℝ (Operators d) ≤ d^2 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let ev : Operators d →ₗ[ℝ] (Fin d → E d) :=
    {toFun := fun A i => A (b i),map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
  have h : Function.Injective ev := by
    intro A B e
    have u := b.ext (f₁:=A.toLinearMap) (f₂:=B.toLinearMap) (fun i => congrFun e i)
    exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun u x
  apply (LinearMap.finrank_le_finrank_of_injective h).trans
  rw [Module.finrank_pi_fintype]
  simp [sq]

def op (A : Orth d) : Operators d := A.toContinuousLinearEquiv.toContinuousLinearMap

theorem separated_card (U : Subgroup (Orth d)) [Finite U] (s : Separated U) :
    Nat.card U ≤ 17^(d^2) := by
  refine le_trans (packing (fun a : U => op a.val) ?_ ?_)
    (Nat.pow_le_pow_right (by decide) (matrix_dimension d))
  · intro i
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (i.val.norm_map x).trans_le (by rw [one_mul])
  · intro i j ne
    by_contra! bad
    rw [dist_eq_norm] at bad
    have h : Dev (j.val⁻¹*i.val) (1/8) := by
      intro v
      have b := (op i.val - op j.val).le_opNorm v
      apply le_trans _ (b.trans (mul_le_mul_of_nonneg_right bad.le (norm_nonneg _)))
      rw [← j.val.norm_map, map_sub]
      change ‖j.val (j.val.symm (i.val v)) - j.val v‖ ≤ ‖i.val v - j.val v‖
      rw [j.val.apply_symm_apply]
    exact ne (Subtype.ext (inv_mul_eq_one.mp (s _ (U.mul_mem (U.inv_mem j.property) i.property) h)).symm)

theorem packed_cap (U : Subgroup (Orth d)) [Finite U] (s : Separated U) :
    Cap U (5*d*d) := by
  apply cap_card
  apply (separated_card U s).trans
  rw [mul_assoc,← sq,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem packed_degree : DegreeBound d (5*d) := fun U _ s => packed_cap U s

/-- The recognition theorem with a radius quadratic in the dimension needs no input. -/
theorem quadratic_radius {m : ℕ} {X : Set (E d)} {R ρ : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (a : Data X R) (big : K (5*d) * (m:ℝ) * (d:ℝ) * R ≤ ρ) (f : Few X ρ m) :
    Conclusion X ρ m := radius_at packed_degree (by omega) hd hm a big f

end Delone
