import Delone.Layers
import Delone.Example
import Mathlib.Topology.Instances.Irrational

/-! The layered sets with one exceptional step are not regular, although their patches of
radius below twice the dimension are all equivalent. -/
noncomputable section
namespace Delone
open Finset

section steps
variable {n : ℕ}

theorem off_rise (j : Fin n) : off true n j - off true (-1) j = if (j:ℤ) = 0 then 0 else 1 := by
  have hn := fin_pos j
  have jn : (j:ℤ) < n := by exact_mod_cast j.isLt
  have j0 : (0:ℤ) ≤ j := Int.natCast_nonneg _
  have a : ((n:ℤ)-j)/n = if (j:ℤ) = 0 then 1 else 0 := by
    split_ifs with h
    · rw [h, sub_zero, Int.ediv_self hn.ne']
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have b : (-1-(j:ℤ))/n = -1 := by
    rw [ediv_window hn (by omega) (by omega), ite_eq_right (by omega)]
  unfold off
  rw [a, b]
  by_cases h : (j:ℤ) = 0
  · simp [h]
  · simp only [h, false_and, and_false, ite_false]
    norm_num

theorem off_up (j : Fin n) : ¬(4:ℤ) ∣ off true (n+1) j - off true 0 j := by
  have hn := fin_pos j
  have jn : (j:ℤ) < n := by exact_mod_cast j.isLt
  have j0 : (0:ℤ) ≤ j := Int.natCast_nonneg _
  have a : ((n:ℤ)+1-j)/n = (1-j)/n+1 := by
    rw [show (n:ℤ)+1-j = (1-j)+n*1 by ring, Int.add_mul_ediv_left _ _ hn.ne']
  have b : (0-(j:ℤ))/n = if 0 ≤ 0-(j:ℤ) then 0 else -1 :=
    ediv_window hn (by omega) (by omega)
  have c : (1-(j:ℤ))/n = if n = 1 then 1 else if 0 ≤ 1-(j:ℤ) then 0 else -1 := by
    split_ifs with h h'
    · have : (j:ℤ) = 0 := by omega
      rw [this, h]; rfl
    · rw [ediv_window hn (by omega) (by omega), ite_eq_left h']
    · rw [ediv_window hn (by omega) (by omega), ite_eq_right h']
  unfold off
  rw [a, b, c]
  simp only [true_and]
  split_ifs <;> omega

theorem off_down (j : Fin n) : ¬(4:ℤ) ∣ off true (-n) j - off true 0 j := by
  have hn := fin_pos j
  have jn : (j:ℤ) < n := by exact_mod_cast j.isLt
  have j0 : (0:ℤ) ≤ j := Int.natCast_nonneg _
  have a : (-(n:ℤ)-j)/n = (0-j)/n-1 := by
    rw [show -(n:ℤ)-j = (0-j)+n*(-1) by ring, Int.add_mul_ediv_left _ _ hn.ne']; ring
  unfold off
  rw [a]
  split_ifs <;> omega

end steps

/-- If the square of the horizontal scale is irrational, the exceptional step is visible. -/
theorem layered_irregular {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (irr : Irrational (c^2)) :
    ¬Regular (Layered true n c) := by
  intro reg
  let x : Layered true n c := ⟨base true n c (-1),base_mem _ _ _ _⟩
  let y : Layered true n c := ⟨base true n c 1,base_mem _ _ _ _⟩
  obtain ⟨g,gx,sym⟩ := reg x y
  have hz : base true n c (2*n) ∈ Layered true n c := base_mem _ _ _ _
  have hg : g (base true n c (2*n)) ∈ Layered true n c := by
    have := Set.mem_image_of_mem g hz
    rwa [sym] at this
  obtain ⟨N,z0,t,ht⟩ := hg
  have e : dist (g (base true n c (2*n))) y.val ^2 = dist (base true n c (2*n)) x.val ^2 := by
    rw [← gx, metric_eq]
  rw [dist_sq, dist_sq, z0] at e
  let S : ℤ := ∑ j : Fin n, (t j - off true 0 j)^2
  let T : ℤ := ∑ j : Fin n, (off true n j - off true (-1) j)^2
  have e' : (2*(N:ℝ) - 2*((1:ℤ):ℝ))^2 + c^2*(S:ℝ) =
      (2*((2*n:ℤ):ℝ) - 2*((-1:ℤ):ℝ))^2 + c^2*(T:ℝ) := by
    have h1 : c^2*(S:ℝ) = ∑ j : Fin n,
        ((g (base true n c (2*n))) j.succ - y.val j.succ)^2 := by
      simp only [S]
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [(ht j).1]
      change _ = (c*(t j) - c*(off true (1/2) j : ℤ))^2
      rw [show (1:ℤ)/2 = 0 by rfl]
      ring
    have h2 : c^2*(T:ℝ) = ∑ j : Fin n,
        ((base true n c (2*n)) j.succ - x.val j.succ)^2 := by
      simp only [T]
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      change _ = (c*(off true (2*n/2) j : ℤ) - c*(off true (-1/2) j : ℤ))^2
      rw [show (2*n:ℤ)/2 = n by omega, show (-1:ℤ)/2 = -1 by rfl]
      ring
    rw [h1, h2]
    exact e
  have ST : S = T := by
    by_contra ne
    have ne' : ((T:ℝ)-S) ≠ 0 := by
      intro h
      exact ne (by exact_mod_cast (sub_eq_zero.mp h).symm)
    apply irr
    refine ⟨((2*(N:ℚ)-2)^2-(4*n+2)^2)/(T-S),?_⟩
    push_cast
    rw [div_eq_iff ne']
    push_cast at e'
    linarith
  rw [ST] at e'
  have hN : (N-1)^2 = (2*(n:ℤ)+1)^2 := by
    have : ((N:ℝ)-1)^2 = (2*(n:ℝ)+1)^2 := by
      push_cast at e'
      linarith
    exact_mod_cast this
  have cases' : N/2 = n+1 ∨ N/2 = -n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hN with h | h
    · left; omega
    · right; omega
  have low : (n:ℤ) ≤ S := by
    have : ∑ _j : Fin n, (1:ℤ) ≤ S := by
      apply sum_le_sum
      intro j _
      have ne : t j - off true 0 j ≠ 0 := by
        intro h
        have d := (ht j).2
        rw [sub_eq_zero.mp h] at d
        have d' := (dvd_neg (α := ℤ)).mpr d
        rw [neg_sub] at d'
        rcases cases' with h' | h' <;> rw [h'] at d'
        · exact off_up j d'
        · exact off_down j d'
      have := Int.one_le_abs ne
      rw [← sq_abs]
      nlinarith
    simpa using this
  have high : T < n := by
    have : T < ∑ _j : Fin n, (1:ℤ) := by
      apply sum_lt_sum
      · intro j _
        rw [off_rise]
        split_ifs <;> norm_num
      · refine ⟨⟨0,by omega⟩,mem_univ _,?_⟩
        rw [off_rise]
        norm_num
    simpa using this
  omega

/-- In dimension at least two, one type at radius below 2dR does not imply regularity. -/
theorem lower_examples_large {n : ℕ} (hn : 1 ≤ n) : LowerExamples (n+1) := by
  intro ε pε lt
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  push_cast at lt ⊢
  set s := 2*((n:ℝ)+1) with hs
  have ps : 0 < s := by positivity
  have gap : 0 < s^2-(s-ε)^2 := by nlinarith
  let q0 : ℝ := min ((s^2-(s-ε)^2)/(4*(n:ℝ)*s^2)) (2/(n:ℝ))
  have pq : 0 < q0 := lt_min (by positivity) (by positivity)
  obtain ⟨q,irr,q1,q2⟩ := exists_irrational_btwn pq
  have a1 := q2.trans_le (min_le_left _ _)
  have a2 := q2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at a1 a2
  have sq : Real.sqrt q ^2 = q := Real.sq_sqrt q1.le
  have pc : 0 < Real.sqrt q := Real.sqrt_pos.mpr q1
  refine ⟨Layered true n (Real.sqrt q),coverRadius n (Real.sqrt q),
    layered_exact true n pc ?_,layered_types true ?_,
    layered_irregular hn (by rwa [sq])⟩
  · rw [mul_pow, sq]; linarith
  · have p1 : 0 ≤ coverRadius n (Real.sqrt q) := zero_le_one.trans (coverRadius_one _ _)
    apply lt_of_pow_lt_pow_left₀ 2 ps.le
    rw [mul_pow, coverRadius_sq, mul_pow, sq]
    have : (s-ε)^2 ≤ s^2 := by linarith
    have : (s-ε)^2*(4*n*q) ≤ s^2*(4*n*q) := mul_le_mul_of_nonneg_right this (by positivity)
    linarith

section line
open Controls

/-- The points of a line with unit covering radius and one shorter gap. -/
def place (μ : ℝ) (k : ℤ) : ℝ := if k ≤ 0 then 2*k else 2*k-μ

def Gapped (μ : ℝ) : Set (E 1) := {x | ∃ k : ℤ, x 0 = place μ k}

theorem place_gap {μ : ℝ} (h0 : 0 < μ) {k l : ℤ} (h : k < l) :
    2-μ ≤ place μ l - place μ k := by
  have r : (k:ℝ)+1 ≤ l := by exact_mod_cast h
  unfold place
  split_ifs <;> linarith

theorem place_apart {μ : ℝ} (h0 : 0 < μ) {k l : ℤ}
    (h : |place μ k - place μ l| < 2-μ) : k = l := by
  rw [abs_lt] at h
  rcases lt_trichotomy k l with a | a | a
  · linarith [place_gap h0 a, h.1]
  · exact a
  · linarith [place_gap h0 a, h.2]

theorem gapped_exact {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : Exact (Gapped μ) 1 := by
  refine ⟨⟨one_pos,fun z => ?_,1,one_pos,?_⟩,fun s hs => ?_⟩
  · have near : ∃ k : ℤ, |z 0 - place μ k| ≤ 1 := by
      by_cases h : z 0 ≤ 1-μ
      · have b := abs_le.mp (abs_sub_round (z 0/2))
        by_cases k0 : round (z 0/2) ≤ 0
        · refine ⟨round (z 0/2),?_⟩
          rw [place, ite_eq_left k0, abs_le]
          constructor <;> linarith [b.1,b.2]
        · have : (1:ℝ) ≤ round (z 0/2) := by exact_mod_cast (by omega : (1:ℤ) ≤ round (z 0/2))
          linarith [b.1]
      · have b := abs_le.mp (abs_sub_round ((z 0+μ)/2))
        by_cases k0 : round ((z 0+μ)/2) ≤ 0
        · have : (round ((z 0+μ)/2):ℝ) ≤ 0 := by exact_mod_cast k0
          linarith [b.2]
        · refine ⟨round ((z 0+μ)/2),?_⟩
          rw [place, ite_eq_right k0, abs_le]
          constructor <;> linarith [b.1,b.2]
    obtain ⟨k,hk⟩ := near
    refine ⟨⟨point (place μ k),k,coordinate _⟩,?_⟩
    rw [line_dist, coordinate]
    exact hk
  · rintro ⟨x,k,hk⟩ ⟨y,l,hl⟩ h
    change dist x y < 1 at h
    rw [line_dist, hk, hl] at h
    apply Subtype.ext
    apply line_ext
    change x 0 = y 0
    rw [hk, hl, place_apart h0 (h.trans (by linarith))]
  · obtain ⟨⟨x,k,hk⟩,h⟩ := hs (point (-1))
    refine le_trans ?_ h
    change 1 ≤ dist (point (-1)) x
    rw [line_dist, coordinate, hk]
    by_cases k0 : k ≤ 0
    · rw [place, ite_eq_left k0]
      rcases le_or_gt 0 k with a | a
      · have : (0:ℝ) ≤ k := by exact_mod_cast a
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        rw [abs_of_nonneg (by linarith)]; linarith
    · have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [place, ite_eq_right k0, abs_of_nonpos (by linarith)]; linarith

theorem gapped_types {μ ρ : ℝ} (h0 : 0 < μ) (h : ρ < 2-μ) (x y : Gapped μ) :
    Rel (Gapped μ) ρ x y := by
  have alone {x : E 1} (hx : x ∈ Gapped μ) {z : E 1} (hz : dist z x ≤ ρ) :
      z ∈ Gapped μ ↔ z = x := by
    constructor
    · rintro ⟨l,hl⟩
      obtain ⟨k,hk⟩ := hx
      rw [line_dist, hl, hk] at hz
      apply line_ext
      rw [hl, hk, place_apart h0 (hz.trans_lt h)]
    · rintro rfl; exact hx
  let g : Motion 1 := AffineIsometryEquiv.constVAdd ℝ (E 1) (y.val-x.val)
  have gx : g x.val = y.val := sub_add_cancel _ _
  refine ⟨g,gx,fun z hz => ?_⟩
  rw [alone x.property hz, alone y.property (by rwa [← gx, metric_eq]), ← gx]
  exact g.injective.eq_iff.symm

theorem gapped_irregular {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : ¬Regular (Gapped μ) := by
  intro reg
  let x : Gapped μ := ⟨point (place μ 0),0,coordinate _⟩
  let y : Gapped μ := ⟨point (place μ (-2)),-2,coordinate _⟩
  obtain ⟨g,gx,sym⟩ := reg x y
  have hz : point (place μ 1) ∈ Gapped μ := ⟨1,coordinate _⟩
  have hg : g (point (place μ 1)) ∈ Gapped μ := by
    have := Set.mem_image_of_mem g hz
    rwa [sym] at this
  obtain ⟨k,hk⟩ := hg
  have e : dist (g (point (place μ 1))) y.val = dist (point (place μ 1)) x.val := by
    rw [← gx, metric_eq]
  rw [line_dist, line_dist, hk] at e
  change |place μ k - point (place μ (-2)) 0| =
    |point (place μ 1) 0 - point (place μ 0) 0| at e
  rw [coordinate, coordinate, coordinate] at e
  have v0 : place μ 0 = 0 := by simp [place]
  have v1 : place μ 1 = 2-μ := by simp [place]
  have v2 : place μ (-2) = -4 := by norm_num [place]
  rw [v0, v1, v2, sub_zero, abs_of_nonneg (by linarith : 0 ≤ 2-μ)] at e
  by_cases k0 : k ≤ 0
  · rw [place, ite_eq_left k0] at e
    have : (2:ℝ)*k - -4 = ((2*k+4:ℤ):ℝ) := by push_cast; ring
    rw [this, ← Int.cast_abs] at e
    have a : ((|2*k+4| : ℤ):ℝ) < (2:ℤ) := by rw [e]; push_cast; linarith
    have b : ((1:ℤ):ℝ) < (|2*k+4| : ℤ) := by rw [e]; push_cast; linarith
    have a' : |2*k+4| < 2 := by exact_mod_cast a
    have b' : 1 < |2*k+4| := by exact_mod_cast b
    omega
  · have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    rw [place, ite_eq_right k0, abs_of_nonneg (by linarith)] at e
    linarith

theorem lower_examples_one : LowerExamples 1 := by
  intro ε pε lt
  let μ := min (ε/2) (1/2)
  have p : 0 < μ := lt_min (by linarith) (by norm_num)
  have a : μ ≤ ε/2 := min_le_left _ _
  have b : μ ≤ 1/2 := min_le_right _ _
  refine ⟨Gapped μ,1,gapped_exact p (by linarith),gapped_types p ?_,
    gapped_irregular p (by linarith)⟩
  push_cast
  linarith

end line

/-- In every dimension d and for every radius below 2dR there is a nonregular set
with covering radius R whose patches of that radius are all equivalent. -/
theorem lower_examples {d : ℕ} (hd : 1 ≤ d) : LowerExamples d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact lower_examples_one
  · exact lower_examples_large h

/-- The optimal multiplier is at least twice the dimension. -/
theorem radius_lower {d : ℕ} (hd : 1 ≤ d) : 2*(d:ℝ) ≤ regularityRadius d :=
  lower_order hd (lower_examples hd)

/-- The optimal multiplier is at least twice the dimension, and at most a constant times the
dimension if Green's theorem holds. -/
theorem order (green : GreenAlternating) : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    2*(d:ℝ) ≤ regularityRadius d ∧ regularityRadius d ≤ C*d := by
  obtain ⟨C,pC,h⟩ := order_of_examples green
  exact ⟨C,pC,fun d hd => h d hd (lower_examples hd)⟩

end Delone
