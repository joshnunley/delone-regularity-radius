import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Delone.Packing
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! An elementary bound of Jordan type. Elements of a finite group of isometries that are
close to the identity commute, and volume bounds the index of the subgroup they generate. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset Module

abbrev Iso (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] := V ≃ₗᵢ[ℂ] V

section near
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {g h : Iso V} {v : ℝ}

theorem iso_mul (g h : Iso V) (w : V) : (g*h) w = g (h w) := rfl
def Near (A : Iso V) (v : ℝ) := ∀ w, ‖A w - w‖ ≤ v*‖w‖

def brk (g h : Iso V) := g*h*g⁻¹*h⁻¹

theorem brk_mul (g h : Iso V) : brk g h * (h*g) = g*h := by simp [brk, mul_assoc]

theorem brk_one : brk g h = 1 ↔ Commute g h := by
  constructor
  · intro e
    have := brk_mul g h
    rw [e, one_mul] at this
    exact this.symm
  · intro c
    simp [brk, c.eq, mul_assoc]

theorem near_brk (bound : ∀ w, ‖g (h w) - h (g w)‖ ≤ v*‖w‖) : Near (brk g h) v := by
  intro z
  obtain ⟨w,rfl⟩ := (h*g).surjective z
  rw [← iso_mul, brk_mul, LinearIsometryEquiv.norm_map]
  exact bound w

theorem near_small (a : Near g (1/8)) (b : Near h v) (hv : 0 ≤ v) : Near (brk g h) (v/4) := by
  apply near_brk
  intro w
  have eq : g (h w) - h (g w) =
      (g (h w - w) - (h w - w)) - (h (g w - w) - (g w - w)) := by
    rw [map_sub,map_sub]
    abel
  rw [eq]
  apply (norm_sub_le _ _).trans
  have e := add_le_add (a (h w - w)) (b (g w - w))
  apply e.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (b w) (by norm_num : (0:ℝ) ≤ 1/8))
    (mul_le_mul_of_nonneg_left (a w) hv)).trans (by linarith)

theorem near_all (g : Iso V) (b : Near h (1/8)) : Near (brk g h) (1/4) := by
  apply near_brk
  intro w
  rw [show g (h w) - h (g w) = g (h w - w) - (h (g w) - g w) by rw [map_sub]; abel]
  apply (norm_sub_le _ _).trans
  rw [LinearIsometryEquiv.norm_map]
  apply (add_le_add (b w) (b (g w))).trans
  rw [LinearIsometryEquiv.norm_map]
  linarith

theorem Near.conj (b : Near h v) (g : Iso V) : Near (g*h*g⁻¹) v := by
  intro w
  obtain ⟨u,rfl⟩ := g.surjective w
  rw [← iso_mul, inv_mul_cancel_right, iso_mul, ← map_sub, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  exact b u

theorem near_cycle {D : Iso V} {n : ℕ} (p : 0 < n) (e : D^n = 1)
    (b : ∀ i : ℕ, Near (D^i) (1/4)) : D = 1 := by
  apply LinearIsometryEquiv.ext
  intro w
  change D w = w
  let v := D w - w
  have f (i : ℕ) : (D^i) v = (D^(i+1)) w - (D^i) w := by
    rw [pow_succ]
    exact map_sub (D^i) _ _
  have tel : ∑ i ∈ range n, (D^i) v = (0:V) := by
    simp_rw [f]
    rw [sum_range_sub (fun i => (D^i) w),e,pow_zero,sub_self]
  have k := (norm_sum_le (range n) (fun i => (D^i) v - v)).trans
    (sum_le_sum (fun i _ => b i v))
  rw [sum_sub_distrib,tel,zero_sub,norm_neg,sum_const,card_range,sum_const,card_range,
    ← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    nsmul_eq_mul] at k
  by_contra ne
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  nlinarith [mul_pos (Nat.cast_pos.mpr p : (0:ℝ) < n) hv]

theorem brk_pow (c : Commute g (brk g h)) (n : ℕ) : brk g h ^ n = brk (g^n) h := by
  induction n with
  | zero => simp [brk]
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    have k : brk (g^n*g) h = g^n * brk g h * (g^n)⁻¹ * brk (g^n) h := by
      simp [brk,mul_assoc]
    rw [k,(c.pow_left n).eq,mul_inv_cancel_right]
    rw [← ih,← pow_succ,← pow_succ']

theorem near_descent {n : ℕ} (p : 0 < n) (e : g^n = 1)
    (b : Near h (1/8)) (c : Commute g (brk g h)) : Commute g h := by
  apply brk_one.mp
  apply near_cycle p
  · rw [brk_pow c, e]
    simp [brk]
  · intro i
    rw [brk_pow c]
    exact near_all _ b

end near

section jordan
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {R : Type*} [Group R] [Finite R]

theorem near_gap (π : R →* Iso V) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ h : R, ∀ v < σ, Near (π h) v → π h = 1 := by
  have each (h : R) : ∃ σ : ℝ, 0 < σ ∧ ∀ v < σ, Near (π h) v → π h = 1 := by
    by_cases e : π h = 1
    · exact ⟨1,one_pos,fun _ _ _ => e⟩
    obtain ⟨w,hw⟩ : ∃ w, π h w ≠ w := by
      by_contra! all; exact e (LinearIsometryEquiv.ext all)
    have w0 : w ≠ 0 := by rintro rfl; exact hw (map_zero _)
    have wp : 0 < ‖w‖ := norm_pos_iff.mpr w0
    refine ⟨‖π h w - w‖/‖w‖,div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) wp,fun v hv n => ?_⟩
    exact absurd (n w) (not_le.mpr ((lt_div_iff₀ wp).mp hv))
  choose σ p q using each
  have := Fintype.ofFinite R
  refine ⟨univ.inf' ⟨1,mem_univ _⟩ σ,(lt_inf'_iff _).mpr fun h _ => p h,fun h v hv => ?_⟩
  exact q h v (hv.trans_le (inf'_le _ (mem_univ h)))

theorem near_commute (π : R →* Iso V) {g h : R} (a : Near (π g) (1/8)) (b : Near (π h) (1/8)) :
    Commute (π g) (π h) := by
  obtain ⟨σ,p,gap⟩ := near_gap π
  obtain ⟨n,pos,e⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  have e' : π g ^ n = 1 := by rw [← map_pow, e, map_one]
  have main (k : ℕ) : ∀ h : R, ∀ v : ℝ, 0 ≤ v → v ≤ 1/8 → v < σ*4^k → Near (π h) v →
      Commute (π g) (π h) := by
    induction k with
    | zero =>
      intro h v _ _ small nh
      rw [pow_zero, mul_one] at small
      rw [gap h v small nh]
      exact Commute.one_right _
    | succ k ih =>
      intro h v v0 v8 small nh
      have nb := near_small a nh v0
      have eq : brk (π g) (π h) = π (g*h*g⁻¹*h⁻¹) := by simp [brk]
      have c := ih (g*h*g⁻¹*h⁻¹) (v/4) (by linarith) (by linarith)
        (by rw [pow_succ] at small; linarith) (eq ▸ nb)
      exact near_descent pos e' (fun w => (nh w).trans
        (mul_le_mul_of_nonneg_right v8 (norm_nonneg _))) (eq ▸ c)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1/8)/σ) (by norm_num : (1:ℝ) < 4)
  exact main k h (1/8) (by norm_num) le_rfl (by
    rw [mul_comm]; exact (div_lt_iff₀ p).mp hk) b

/-- The subgroup generated by the elements close to the identity. -/
def nearby (π : R →* Iso V) : Subgroup R := Subgroup.closure {g | Near (π g) (1/8)}

instance nearby_normal (π : R →* Iso V) : (nearby π).Normal := by
  constructor
  intro x hx g
  have : nearby π ≤ (nearby π).comap (MulAut.conj g).toMonoidHom :=
    (Subgroup.closure_le _).mpr fun s hs => Subgroup.subset_closure (by
      change Near (π (g*s*g⁻¹)) (1/8)
      rw [map_mul, map_mul, map_inv]
      exact Near.conj hs (π g))
  exact this hx

theorem nearby_comm (π : R →* Iso V) : ∀ x ∈ nearby π, ∀ y ∈ nearby π, Commute (π x) (π y) := by
  let S := {g : R | Near (π g) (1/8)}
  let K := fun T : Set R => (Subgroup.centralizer (π '' T)).comap π
  have mem {T : Set R} {x : R} : x ∈ K T ↔ ∀ t ∈ T, Commute (π x) (π t) := by
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
    constructor
    · intro h t ht; exact (h _ ⟨t,ht,rfl⟩).symm
    · rintro h _ ⟨t,ht,rfl⟩; exact (h t ht).symm
  have one : nearby π ≤ K S := (Subgroup.closure_le _).mpr fun x hx =>
    mem.mpr fun t ht => near_commute π hx ht
  have two : nearby π ≤ K (nearby π) := (Subgroup.closure_le _).mpr fun x hx =>
    mem.mpr fun t ht => (mem.mp (one ht) x hx).symm
  exact fun x hx y hy => mem.mp (two hx) y hy

end jordan

section size
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {R : Type} [Group R] [Finite R]

theorem operators_dimension : finrank ℝ (V →L[ℂ] V) = 2*(finrank ℂ V)^2 := by
  rw [finrank_real_of_complex, ← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V)
    (F' := V)).finrank_eq, Module.finrank_linearMap, sq]

def oper (A : Iso V) : V →L[ℂ] V := A.toContinuousLinearEquiv.toContinuousLinearMap

theorem nearby_index (π : R →* Iso V) : (nearby π).index ≤ 17^(2*(finrank ℂ V)^2) := by
  rw [Subgroup.index, ← operators_dimension]
  apply packing (fun q : R ⧸ nearby π => oper (π q.out))
  · intro q
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      ((π q.out).norm_map x).trans_le (by rw [one_mul])
  · intro i j ne
    by_contra! bad
    rw [dist_eq_norm] at bad
    have h : Near (π (j.out⁻¹*i.out)) (1/8) := by
      intro v
      have b := (oper (π i.out) - oper (π j.out)).le_opNorm v
      apply le_trans _ (b.trans (mul_le_mul_of_nonneg_right bad.le (norm_nonneg _)))
      rw [← (π j.out).norm_map, map_sub, ← iso_mul, ← map_mul, mul_inv_cancel_left]
      exact le_rfl
    apply ne
    have := QuotientGroup.eq.mpr (show j.out⁻¹*i.out ∈ nearby π from Subgroup.subset_closure h)
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    exact this.symm

end size
end Delone
