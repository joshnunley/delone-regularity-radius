import Delone.Order
import Delone.Offsets
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Algebra.Order.Round

/-! Point sets made of cubic layers, after Engel. The layer of height 2M consists of the
points whose horizontal coordinates are c times integers congruent to the offset of step
M/2 modulo four. Two consecutive layers are aligned, and then one coordinate moves. -/
noncomputable section
namespace Delone
open Finset
variable {n : ℕ} {f : Bool} {c : ℝ}

/-- The point of height h with the given horizontal coordinates. -/
def site (h : ℝ) (v : Fin n → ℝ) : E (n+1) := WithLp.toLp 2 (Fin.cons h v)

theorem site_ext {x y : E (n+1)} (h : x 0 = y 0) (v : ∀ j : Fin n, x j.succ = y j.succ) :
    x = y := by
  ext i
  exact Fin.cases h v i

theorem dist_sq (x y : E (n+1)) :
    dist x y ^ 2 = (x 0 - y 0)^2 + ∑ j : Fin n, (x j.succ - y j.succ)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

/-- The layered set. -/
def Layered (f : Bool) (n : ℕ) (c : ℝ) : Set (E (n+1)) :=
  {z | ∃ M : ℤ, z 0 = 2*(M:ℝ) ∧ ∃ t : Fin n → ℤ, ∀ j,
    z j.succ = c*(t j) ∧ 4 ∣ t j - off f (M/2) j}

/-- The central point of a layer. -/
def base (f : Bool) (n : ℕ) (c : ℝ) (M : ℤ) : E (n+1) :=
  site (2*(M:ℝ)) fun j => c*(off f (M/2) j : ℤ)

theorem base_mem (f : Bool) (n : ℕ) (c : ℝ) (M : ℤ) : base f n c M ∈ Layered f n c :=
  ⟨M,rfl,fun j => off f (M/2) j,fun j => ⟨rfl,(_root_.sub_self (off f (M/2) j)).symm ▸ dvd_zero _⟩⟩

def coverRadius (n : ℕ) (c : ℝ) := Real.sqrt (1+n*(2*c)^2)

theorem coverRadius_sq (n : ℕ) (c : ℝ) : coverRadius n c ^ 2 = 1+n*(2*c)^2 :=
  Real.sq_sqrt (by positivity)

theorem coverRadius_one (n : ℕ) (c : ℝ) : 1 ≤ coverRadius n c := by
  rw [coverRadius]
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

theorem layered_data (f : Bool) (n : ℕ) (pc : 0 < c) :
    Data (Layered f n c) (coverRadius n c) := by
  refine ⟨zero_lt_one.trans_le (coverRadius_one n c),fun z => ?_,min 1 c,
    lt_min one_pos pc,?_⟩
  · let M := round (z 0/2)
    let t : Fin n → ℤ := fun j => off f (M/2) j + 4*round ((z j.succ/c - off f (M/2) j)/4)
    refine ⟨⟨site (2*(M:ℝ)) fun j => c*(t j),M,rfl,t,fun j => ⟨rfl,?_⟩⟩,?_⟩
    · exact ⟨_,add_sub_cancel_left _ _⟩
    · apply (sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
      change dist _ _ ^2 ≤ coverRadius n c ^2
      rw [coverRadius_sq, dist_sq]
      apply add_le_add
      · change (z 0 - 2*(M:ℝ))^2 ≤ 1
        have := abs_le.mp (abs_sub_round (z 0/2))
        rw [sq_le_one_iff_abs_le_one, abs_le]
        constructor <;> linarith [this.1,this.2]
      · calc _ ≤ ∑ _j : Fin n, (2*c)^2 := ?_
          _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        apply sum_le_sum
        intro j _
        change (z j.succ - c*(t j))^2 ≤ _
        have b := abs_le.mp (abs_sub_round ((z j.succ/c - off f (M/2) j)/4))
        have e : z j.succ = c*(z j.succ/c) := by field_simp
        rw [e, ← mul_sub, mul_pow, mul_comm (2:ℝ), mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
        rw [sq_le_sq, abs_two, abs_le]
        simp only [t]
        push_cast
        constructor <;> linarith [b.1,b.2]
  · rintro ⟨x,M,x0,t,ht⟩ ⟨y,N,y0,u,hu⟩ lt
    have d := dist_sq x y
    have l1 := lt.trans_le (min_le_left _ _)
    have l2 := lt.trans_le (min_le_right _ _)
    have s0 : 0 ≤ ∑ j : Fin n, (x j.succ - y j.succ)^2 := sum_nonneg fun _ _ => sq_nonneg _
    change dist x y < 1 at l1
    change dist x y < c at l2
    have nn : 0 ≤ dist x y := dist_nonneg
    have MN : M = N := by
      have h : (x 0 - y 0)^2 < 1 := by nlinarith
      rw [x0, y0, sq_lt_one_iff_abs_lt_one, abs_lt] at h
      have h1 : (M:ℝ) < N+1 := by linarith [h.2]
      have h2 : (N:ℝ) < M+1 := by linarith [h.1]
      have h1' : M < N+1 := by exact_mod_cast h1
      have h2' : N < M+1 := by exact_mod_cast h2
      omega
    apply Subtype.ext
    apply site_ext
    · change x 0 = y 0
      rw [x0, y0, MN]
    · intro j
      change x j.succ = y j.succ
      have one := single_le_sum (f := fun j : Fin n => (x j.succ - y j.succ)^2)
        (fun _ _ => sq_nonneg _) (mem_univ j)
      simp only at one
      have h : (x j.succ - y j.succ)^2 < c^2 := by nlinarith [sq_nonneg (x 0 - y 0)]
      rw [(ht j).1, (hu j).1, ← mul_sub, mul_pow] at h
      have h' : ((t j:ℝ)-u j)^2 < 1 := by
        by_contra! k
        nlinarith [sq_nonneg c]
      rw [sq_lt_one_iff_abs_lt_one, abs_lt] at h'
      have h1 : (t j:ℝ) < u j+1 := by linarith [h'.2]
      have h2 : (u j:ℝ) < t j+1 := by linarith [h'.1]
      have h1' : t j < u j+1 := by exact_mod_cast h1
      have h2' : u j < t j+1 := by exact_mod_cast h2
      rw [(ht j).1, (hu j).1, show t j = u j by omega]

/-- The covering radius is attained halfway between two aligned layers. -/
theorem layered_exact (f : Bool) (n : ℕ) (pc : 0 < c) (small : n*(2*c)^2 ≤ 8) :
    Exact (Layered f n c) (coverRadius n c) := by
  refine ⟨layered_data f n pc,fun s hs => ?_⟩
  obtain ⟨⟨x,M,x0,t,ht⟩,le⟩ := hs (site 1 fun j => c*(off f 0 j + 2))
  refine le_trans ?_ le
  change _ ≤ dist _ x
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg).mp
  change coverRadius n c ^2 ≤ _
  rw [coverRadius_sq, dist_sq]
  change _ ≤ (1 - x 0)^2 + ∑ j : Fin n, (c*(off f 0 j + 2) - x j.succ)^2
  have s0 : 0 ≤ ∑ j : Fin n, (c*(off f 0 j + 2) - x j.succ)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [x0]
  by_cases h : M = 0 ∨ M = 1
  · apply add_le_add
    · rcases h with rfl | rfl <;> norm_num
    · calc _ = ∑ _j : Fin n, (2*c)^2 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := ?_
      apply sum_le_sum
      intro j _
      have M2 : M/2 = 0 := by rcases h with rfl | rfl <;> rfl
      obtain ⟨e,k,hk⟩ := ht j
      rw [M2] at hk
      have tk : (t j:ℝ) = off f 0 j + 4*k := by
        have : t j = off f 0 j + 4*k := by linarith
        exact_mod_cast this
      rw [e, tk, ← mul_sub, mul_pow, mul_pow, mul_comm ((2:ℝ)^2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      have : (2:ℤ)^2 ≤ (2-4*k)^2 := by
        rw [sq_le_sq]
        rcases le_or_gt k 0 with h | h
        · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
        · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ 2), abs_of_nonpos (by omega)]; omega
      have : (2:ℝ)^2 ≤ (2-4*k)^2 := by exact_mod_cast this
      linarith [show ((off f 0 j:ℝ) + 2 - (off f 0 j + 4*k))^2 = (2-4*k)^2 by ring]
  · have : (3:ℤ)^2 ≤ (1-2*M)^2 := by
      rw [sq_le_sq]
      rw [not_or] at h
      rcases le_or_gt M 0 with k | k
      · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonneg (by omega : (0:ℤ) ≤ 3), abs_of_nonpos (by omega)]; omega
    have : (3:ℝ)^2 ≤ (1-2*M)^2 := by exact_mod_cast this
    linarith

section motions

/-- Permute the horizontal coordinates and change signs. -/
def signed (η : ℝ) (π : Equiv.Perm (Fin n)) (ε : Fin n → ℝ) (hη : η*η = 1)
    (hε : ∀ j, ε j * ε j = 1) : Orth (n+1) :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun z => site (η*z 0) fun j => ε j * z (π j).succ
      map_add' := fun x y => site_ext (mul_add _ _ _) fun j => mul_add _ _ _
      map_smul' := fun a x => site_ext (mul_left_comm _ _ _) fun j => mul_left_comm _ _ _
      norm_map' := fun z => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
          Fin.sum_univ_succ]
        change (η*z 0)^2 + ∑ j, (ε j * z (π j).succ)^2 = _
        congr 1
        · rw [mul_pow, sq η, hη, one_mul]
        · rw [← Equiv.sum_comp π (fun j => z j.succ ^ 2)]
          apply sum_congr rfl
          intro j _
          rw [mul_pow, sq (ε j), hε, one_mul] } rfl

/-- The motion with a given linear part taking x to y. -/
def about {d : ℕ} (A : Orth d) (x y : E d) : Motion d :=
  ((AffineIsometryEquiv.constVAdd ℝ (E d) (-x)).trans A.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.constVAdd ℝ (E d) y)

theorem about_apply {d : ℕ} (A : Orth d) (x y z : E d) : about A x y z = y + A (z-x) := by
  change y + A (-x+z) = _
  rw [neg_add_eq_sub]

theorem about_center {d : ℕ} (A : Orth d) (x y : E d) : about A x y x = y := by
  rw [about_apply, _root_.sub_self, map_zero, add_zero]

variable {η : ℝ} {π : Equiv.Perm (Fin n)} {ε : Fin n → ℝ} {hη : η*η = 1}
  {hε : ∀ j, ε j * ε j = 1}

theorem signed_height (x y z : E (n+1)) :
    about (signed η π ε hη hε) x y z 0 = y 0 + η*(z 0 - x 0) := by
  rw [about_apply]; rfl

theorem signed_side (x y z : E (n+1)) (j : Fin n) :
    about (signed η π ε hη hε) x y z j.succ =
      y j.succ + ε j * (z (π j).succ - x (π j).succ) := by
  rw [about_apply]; rfl

end motions

/-- Exchange the layers M and M+1. The condition on offsets is only needed near M. -/
theorem layer_flip (M : ℤ) (π : Equiv.Perm (Fin n)) (ε : Fin n → ℤ)
    (hε : ∀ j, ε j * ε j = 1) {x y : E (n+1)} (x0 : x 0 = 2*(M:ℝ)) (y0 : y 0 = 2*((M+1:ℤ):ℝ))
    {t u : Fin n → ℤ} (ht : ∀ j, x j.succ = c*(t j) ∧ 4 ∣ t j - off f (M/2) j)
    (hu : ∀ j, y j.succ = c*(u j) ∧ 4 ∣ u j - off f ((M+1)/2) j) (good : ℤ → Prop)
    (rev : ∀ N, good N → ∀ j, ε j * (off f (N/2) (π j) - off f (M/2) (π j)) =
      off f ((2*M+1-N)/2) j - off f ((M+1)/2) j) (z : E (n+1))
    (near : ∀ N : ℤ, z 0 = 2*(N:ℝ) → good N) :
    z ∈ Layered f n c ↔ about (signed (-1) π (fun j => (ε j:ℝ)) (by norm_num)
      (fun j => by exact_mod_cast hε j)) x y z ∈ Layered f n c := by
  constructor
  · rintro ⟨N,z0,s,hs⟩
    have g := near N z0
    refine ⟨2*M+1-N,?_,fun j => u j + ε j*(s (π j) - t (π j)),fun j => ⟨?_,?_⟩⟩
    · rw [signed_height, z0, x0, y0]; push_cast; ring
    · rw [signed_side, (hs _).1, (ht _).1, (hu _).1]; push_cast; ring
    · have r := rev N g j
      obtain ⟨a,ha⟩ := (hs (π j)).2
      obtain ⟨b,hb⟩ := (ht (π j)).2
      obtain ⟨e,he⟩ := (hu j).2
      refine ⟨e+ε j*(a-b),?_⟩
      linear_combination he + ε j*ha - ε j*hb + r
  · rintro ⟨N,z0,s,hs⟩
    rw [signed_height, x0, y0] at z0
    have z0' : z 0 = 2*((2*M+1-N : ℤ):ℝ) := by push_cast at z0 ⊢; linarith
    have g := near _ z0'
    refine ⟨2*M+1-N,z0',fun j => t j + ε (π.symm j)*(s (π.symm j) - u (π.symm j)),fun j => ?_⟩
    obtain ⟨i,rfl⟩ := π.surjective j
    simp only [Equiv.symm_apply_apply]
    have e := hε i
    have e' : (ε i:ℝ)*ε i = 1 := by exact_mod_cast e
    constructor
    · have h := (hs i).1
      rw [signed_side, (ht _).1, (hu _).1] at h
      push_cast
      linear_combination (ε i:ℝ)*h - (z (π i).succ - c*(t (π i)))*e'
    · have r := rev _ g i
      rw [show 2*M+1-(2*M+1-N) = N by ring] at r
      obtain ⟨a,ha⟩ := (ht (π i)).2
      obtain ⟨b,hb⟩ := (hs i).2
      obtain ⟨k,hk⟩ := (hu i).2
      refine ⟨a+ε i*(b-k),?_⟩
      linear_combination ha + ε i*hb - ε i*hk - ε i*r +
        (off f ((2*M+1-N)/2) (π i) - off f (M/2) (π i))*e

/-- The members of a layer. -/
def InLayer (f : Bool) (n : ℕ) (c : ℝ) (M : ℤ) (x : E (n+1)) :=
  x 0 = 2*(M:ℝ) ∧ ∃ t : Fin n → ℤ, ∀ j, x j.succ = c*(t j) ∧ 4 ∣ t j - off f (M/2) j

/-- An equivalence relating all members of consecutive layers relates all points. -/
theorem layer_chain (r : Setoid (Layered f n c))
    (step : ∀ (M : ℤ) (x y : Layered f n c), InLayer f n c M x.val → InLayer f n c (M+1) y.val →
      r x y) (x y : Layered f n c) : r x y := by
  have up (k : ℕ) : ∀ (M : ℤ) (x y : Layered f n c), InLayer f n c M x.val →
      InLayer f n c (M+k) y.val → r x y := by
    induction k with
    | zero =>
      intro M x y hx hy
      rw [Nat.cast_zero, add_zero] at hy
      let z : Layered f n c := ⟨base f n c (M+1),base_mem _ _ _ _⟩
      have hz : InLayer f n c (M+1) z.val :=
        ⟨rfl,_,fun j => ⟨rfl,by rw [_root_.sub_self]; exact dvd_zero _⟩⟩
      exact r.trans (step M x z hx hz) (r.symm (step M y z hy hz))
    | succ k ih =>
      intro M x y hx hy
      let z : Layered f n c := ⟨base f n c (M+k),base_mem _ _ _ _⟩
      have hz : InLayer f n c (M+k) z.val :=
        ⟨rfl,_,fun j => ⟨rfl,by rw [_root_.sub_self]; exact dvd_zero _⟩⟩
      refine r.trans (ih M x z hx hz) (step (M+k) z y hz ?_)
      rwa [add_assoc, ← Nat.cast_succ]
  obtain ⟨M,hx⟩ := x.property
  obtain ⟨N,hy⟩ := y.property
  rcases le_total M N with h | h
  · obtain ⟨k,hk⟩ := Int.le.dest h
    exact up k M x y hx (by rw [hk]; exact hy)
  · obtain ⟨k,hk⟩ := Int.le.dest h
    exact r.symm (up k N y x hy (by rw [hk]; exact hx))

/-- All patches of radius less than twice the dimension are equivalent. -/
theorem layered_types (f : Bool) {ρ : ℝ} (hρ : ρ < 2*((n:ℝ)+1))
    (x y : Layered f n c) : Rel (Layered f n c) ρ x y := by
  apply layer_chain (types (Layered f n c) ρ) _ x y
  rintro M x y ⟨x0,t,ht⟩ ⟨y0,u,hu⟩
  choose ε hε rev using off_reverse (n := n) f M ((M-n)/2)
  refine ⟨_,about_center _ _ _,fun z hz => layer_flip M (flip_flip (M+1)).toPerm ε hε
    x0 y0 ht hu (fun N => |N-M| ≤ n) ?_ z ?_⟩
  · intro N hN j
    rw [abs_le] at hN
    have h := rev j (M/2) (N/2) (by omega) (by omega) (by omega) (by omega)
    rw [show M-N/2 = (2*M+1-N)/2 by omega, show M-M/2 = (M+1)/2 by omega] at h
    exact h
  · intro N z0
    have d := dist_sq z x.val
    have s0 : 0 ≤ ∑ j : Fin n, (z j.succ - x.val j.succ)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have h : |z 0 - x.val 0| ≤ dist z x.val := abs_le_of_sq_le_sq (by linarith) dist_nonneg
    rw [z0, x0, ← mul_sub, abs_mul, abs_two] at h
    have h' : |(N:ℝ)-M| < n+1 := by linarith
    have : |N-M| < n+1 := by exact_mod_cast h'
    omega

/-- Without the exceptional step the set is regular. -/
theorem layered_regular (n : ℕ) (c : ℝ) : Regular (Layered false n c) := by
  intro x y
  apply layer_chain (orbits (Layered false n c)) _ x y
  rintro M x y ⟨x0,t,ht⟩ ⟨y0,u,hu⟩
  have all := layer_flip M (flip_flip (M+1)).toPerm (fun _ => -1) (fun _ => rfl)
    x0 y0 ht hu (fun _ => True) (fun N _ j => by
      have h := off_global M j (N/2) (M/2)
      rw [show M-N/2 = (2*M+1-N)/2 by omega, show M-M/2 = (M+1)/2 by omega] at h
      rw [neg_one_mul]
      exact h)
  refine ⟨about (signed (-1) (flip_flip (M+1)).toPerm (fun _ => ((-1:ℤ):ℝ))
    (by norm_num) (fun _ => by norm_num)) x.val y.val,about_center _ _ _,?_⟩
  apply Set.ext
  intro w
  obtain ⟨z,rfl⟩ := (about (signed (-1) (flip_flip (M+1)).toPerm (fun _ => ((-1:ℤ):ℝ))
    (by norm_num) (fun _ => by norm_num)) x.val y.val).surjective w
  rw [(AffineIsometryEquiv.injective _).mem_set_image]
  exact all z (fun _ _ => trivial)

end Delone
