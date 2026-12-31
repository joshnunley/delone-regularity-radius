import Delone.Layers

/-! In the regular layered set every radius up to the dimension excludes one more
reflection, so the chain of pointed symmetry groups drops at least d-2 times. -/
noncomputable section
namespace Delone
open Finset
variable {n : ℕ} {c : ℝ}

/-- The reflection of one horizontal coordinate about a point. -/
def mirror (j : Fin n) (x : E (n+1)) : Motion (n+1) :=
  about (signed 1 1 (fun i => if i = j then -1 else 1) (one_mul 1)
    (fun i => by split_ifs <;> norm_num)) x x

theorem mirror_height (j : Fin n) (x z : E (n+1)) : mirror j x z 0 = z 0 := by
  unfold mirror; rw [signed_height]; ring

theorem mirror_side (j i : Fin n) (x z : E (n+1)) : mirror j x z i.succ =
    if i = j then 2*x i.succ - z i.succ else z i.succ := by
  unfold mirror
  rw [signed_side]
  change x i.succ + (if i = j then (-1:ℝ) else 1) * (z i.succ - x i.succ) = _
  split_ifs <;> ring

/-- A reflection is a local symmetry as long as its coordinate has not moved. -/
theorem mirror_mem {j : Fin n} {z : E (n+1)}
    (still : ∀ N : ℤ, z 0 = 2*(N:ℝ) → off false (N/2) j = off false 0 j)
    (h : z ∈ Layered false n c) : mirror j (base false n c 0) z ∈ Layered false n c := by
  obtain ⟨N,z0,t,ht⟩ := h
  refine ⟨N,by rw [mirror_height, z0],fun i => if i = j then 2*off false 0 j - t j else t i,
    fun i => ?_⟩
  rw [mirror_side]
  by_cases e : i = j
  · subst e
    rw [ite_eq_left rfl]
    simp only [ite_true]
    constructor
    · rw [(ht i).1]
      change 2*(c*(off false (0/2) i : ℤ)) - _ = _
      rw [show (0:ℤ)/2 = 0 by rfl]
      push_cast; ring
    · obtain ⟨k,hk⟩ := (ht i).2
      rw [still N z0] at hk ⊢
      exact ⟨-k,by linarith⟩
  · rw [ite_eq_right e]
    simp only [e, ite_false]
    exact ht i

theorem mirror_twice (j : Fin n) (x z : E (n+1)) : mirror j x (mirror j x z) = z := by
  apply site_ext
  · rw [mirror_height, mirror_height]
  · intro i
    rw [mirror_side, mirror_side]
    split_ifs <;> ring

theorem radius_layers {i : ℕ} (small : ((i:ℝ)+1)^2*(n*(2*c)^2) ≤ 1) {z : E (n+1)}
    (hz : dist z (base false n c 0) ≤ grid (coverRadius n c) i) {N : ℤ} (z0 : z 0 = 2*(N:ℝ)) :
    |N| ≤ i+1 := by
  have d := dist_sq z (base false n c 0)
  have s0 : 0 ≤ ∑ j : Fin n, (z j.succ - base false n c 0 j.succ)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have b0 : base false n c 0 0 = 0 := by
    change 2*((0:ℤ):ℝ) = 0; norm_num
  rw [b0, z0, sub_zero] at d
  have h : dist z (base false n c 0) ^2 ≤ grid (coverRadius n c) i ^2 :=
    pow_le_pow_left₀ dist_nonneg hz 2
  have g : grid (coverRadius n c) i ^2 = 4*(((i:ℝ)+1)^2 + ((i:ℝ)+1)^2*(n*(2*c)^2)) := by
    rw [grid, mul_pow, coverRadius_sq]; ring
  have k : (N:ℝ)^2 < ((i:ℝ)+2)^2 := by
    rw [g] at h
    have : (0:ℝ) ≤ i := Nat.cast_nonneg _
    nlinarith
  have k' : N^2 < ((i:ℤ)+2)^2 := by exact_mod_cast k
  have := abs_lt_of_sq_lt_sq k' (by positivity)
  omega

theorem base_near {i : ℕ} {N : ℤ} (hN : |N| ≤ i+2)
    (hi : i+2 ≤ n) : dist (base false n c N) (base false n c 0) ≤ grid (coverRadius n c) (i+1) := by
  apply (sq_le_sq₀ dist_nonneg ?_).mp
  swap
  · unfold grid
    have := coverRadius_one n c
    positivity
  rw [dist_sq, grid, mul_pow, coverRadius_sq]
  have h0 : (base false n c N 0 - base false n c 0 0)^2 ≤ 4*((i:ℝ)+2)^2 := by
    change (2*(N:ℝ) - 2*((0:ℤ):ℝ))^2 ≤ _
    have : N^2 ≤ ((i:ℤ)+2)^2 := sq_le_sq' (by linarith [neg_abs_le N]) (by linarith [le_abs_self N])
    have : (N:ℝ)^2 ≤ ((i:ℝ)+2)^2 := by exact_mod_cast this
    push_cast
    linarith
  have h1 : ∑ j : Fin n, (base false n c N j.succ - base false n c 0 j.succ)^2 ≤ n*(2*c)^2 := by
    calc _ ≤ ∑ _j : Fin n, (2*c)^2 := ?_
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply sum_le_sum
    intro j _
    change (c*(off false (N/2) j : ℤ) - c*(off false (0/2) j : ℤ))^2 ≤ _
    rw [show (0:ℤ)/2 = 0 by rfl]
    obtain ⟨k,kj,wk,kw⟩ := step_exists (-((i+3)/2) : ℤ) j
    rw [abs_le] at hN
    have a1 := off_window (f := false) kj wk kw (i := N/2) (by omega) (by omega)
    have a2 := off_window (f := false) kj wk kw (i := 0) (by omega) (by omega)
    have b : |off false (N/2) j - off false 0 j| ≤ 1 := by
      have : off false (N/2) j - off false 0 j =
          (if k ≤ N/2 then dir false k else 0) - if k ≤ 0 then dir false k else 0 := by
        rw [← a1, ← a2]; ring
      rw [this]
      unfold dir
      simp only [Bool.false_eq_true, false_and, ite_false]
      split_ifs <;> norm_num
    have b' : (off false (N/2) j - off false 0 j)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr b
    have b'' : ((off false (N/2) j:ℝ) - off false 0 j)^2 ≤ 1 := by exact_mod_cast b'
    rw [← mul_sub, mul_pow, mul_pow]
    nlinarith [sq_nonneg c]
  push_cast
  have p : (0:ℝ) ≤ n*(2*c)^2 := by positivity
  have pi : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have := le_mul_of_one_le_left p (by nlinarith : 1 ≤ (2*((i:ℝ)+1+1))^2)
  linarith

/-- One more reflection is lost at every radius up to the dimension. -/
theorem strict_drop {i : ℕ} (hi : i+2 ≤ n) (pc : 0 < c)
    (small : ((i:ℝ)+1)^2*(n*(2*c)^2) ≤ 1) :
    tower (Layered false n c) (coverRadius n c) (base false n c 0) i ≠
      tower (Layered false n c) (coverRadius n c) (base false n c 0) (i+1) := by
  -- the next step and a layer that sees it
  obtain ⟨k,N,hN,k1,k2,seen,unseen⟩ : ∃ k N : ℤ, |N| ≤ i+2 ∧ -((i+3)/2:ℤ) < k ∧
      k ≤ -((i+3)/2:ℤ)+n ∧ (if k ≤ N/2 then (1:ℤ) else 0) - (if k ≤ 0 then 1 else 0) ≠ 0 ∧
      ∀ N : ℤ, |N| ≤ i+1 → ((k ≤ N/2) ↔ k ≤ 0) := by
    rcases Nat.even_or_odd' i with ⟨a,ha | ha⟩
    · refine ⟨a+1,2*a+2,by rw [abs_of_nonneg (by omega)]; omega,by omega,by omega,?_,?_⟩
      · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
      · intro N h
        rw [abs_le] at h
        omega
    · refine ⟨-a-1,-(2*a+3),by rw [abs_neg, abs_of_nonneg (by omega)]; omega,by omega,by omega,
        ?_,?_⟩
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
      · intro N h
        rw [abs_le] at h
        omega
  have pn : (0:ℤ) < n := by omega
  let j : Fin n := ⟨(k % n).toNat,by
    have h1 := Int.emod_nonneg k pn.ne'
    have h2 := Int.emod_lt_of_pos k pn
    omega⟩
  have kj : k % n = (j:ℤ) := (Int.toNat_of_nonneg (Int.emod_nonneg k pn.ne')).symm
  have value {M : ℤ} (hM : |M| ≤ i+2) : off false (M/2) j - off false 0 j =
      (if k ≤ M/2 then (1:ℤ) else 0) - if k ≤ 0 then 1 else 0 := by
    rw [abs_le] at hM
    have a1 := off_window (f := false) kj k1 k2 (i := M/2) (by omega) (by omega)
    have a2 := off_window (f := false) kj k1 k2 (i := 0) (by omega) (by omega)
    simp only [dir, Bool.false_eq_true, false_and, ite_false] at a1 a2
    rw [← a1, ← a2]; ring
  intro same
  have mem : mirror j (base false n c 0) ∈
      tower (Layered false n c) (coverRadius n c) (base false n c 0) i := by
    refine ⟨about_center _ _ _,fun z hz => ?_⟩
    have still (N : ℤ) (z0 : z 0 = 2*(N:ℝ)) : off false (N/2) j = off false 0 j := by
      have b := radius_layers small hz z0
      have v := value (M := N) (by omega)
      simp only [unseen N b] at v
      omega
    refine ⟨mirror_mem still,fun h => ?_⟩
    have := mirror_mem (c := c) (j := j) (z := mirror j (base false n c 0) z)
      (fun N z0 => still N (by rwa [mirror_height] at z0)) h
    rwa [mirror_twice] at this
  rw [same] at mem
  have b := (mem.2 _ (base_near hN hi)).mp (base_mem _ _ _ _)
  obtain ⟨M,z0,t,ht⟩ := b
  rw [mirror_height] at z0
  have MN : M = N := by
    change 2*(N:ℝ) = 2*(M:ℝ) at z0
    have : (N:ℝ) = M := by linarith
    exact_mod_cast this.symm
  subst MN
  have h := ht j
  rw [mirror_side, ite_eq_left rfl] at h
  obtain ⟨h1,h2⟩ := h
  change 2*(c*(off false (0/2) j : ℤ)) - c*(off false (M/2) j : ℤ) = _ at h1
  rw [show (0:ℤ)/2 = 0 by rfl] at h1
  have h3 : t j = 2*off false 0 j - off false (M/2) j := by
    have : c*(t j:ℝ) = c*(2*off false 0 j - off false (M/2) j) := by linarith
    have := mul_left_cancel₀ pc.ne' this
    exact_mod_cast this
  rw [h3] at h2
  have v := value hN
  have bound : off false (M/2) j - off false 0 j = 1 ∨ off false (M/2) j - off false 0 j = -1 := by
    rw [v] at *
    split_ifs at seen ⊢ <;> omega
  omega

/-- For every dimension d at least two there is a regular set whose pointed symmetry groups
shrink at each of the first d-2 steps. -/
theorem lower_steps {d : ℕ} (hd : 2 ≤ d) : ∃ (X : Set (E d)) (R : ℝ), Exact X R ∧ Regular X ∧
    ∀ x : X, ∀ i : ℕ, i+2 < d → tower X R x i ≠ tower X R x (i+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hd)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  let c : ℝ := 1/(2*n^2)
  have pc : 0 < c := by positivity
  have mesh : (n:ℝ)*(2*c)^2 = 1/n^3 := by
    simp only [c]; field_simp
  have s1 : (n:ℝ)*(2*c)^2 ≤ 1 := by
    rw [mesh, div_le_one (by positivity)]; exact one_le_pow₀ hn
  have reg := layered_regular n c
  refine ⟨Layered false n c,coverRadius n c,layered_exact false n pc (by linarith),reg,?_⟩
  intro x i hi
  have small : ((i:ℝ)+1)^2*(n*(2*c)^2) ≤ 1 := by
    have h : (i:ℝ)+1 ≤ n := by exact_mod_cast (by omega : i+1 ≤ n)
    rw [mesh, mul_one_div, div_le_one (by positivity)]
    calc ((i:ℝ)+1)^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ (by positivity) h 2
      _ ≤ _ := pow_le_pow_right₀ hn (by norm_num)
  intro same
  obtain ⟨g,gx,sym⟩ := reg ⟨base false n c 0,base_mem _ _ _ _⟩ x
  have m (t : ℝ) := Symmetry.localMatch sym gx t
  apply strict_drop (i := i) (by omega) pc small
  have le : grid (coverRadius n c) i ≤ grid (coverRadius n c) (i+1) := by
    have := coverRadius_one n c
    unfold grid
    push_cast
    nlinarith
  exact ((m _).inv.transfer le same.symm).symm

/-- The lower bound of the corollary on drops, without any hypothesis. -/
theorem lower_drops {d : ℕ} (hd : 2 ≤ d) : ∃ (X : Set (E d)) (R : ℝ), Exact X R ∧ Regular X ∧
    ∀ x : X, (drops (tower X R x)).Finite ∧ d-2 ≤ (drops (tower X R x)).ncard := by
  obtain ⟨X,R,a,reg,h⟩ := lower_steps hd
  refine ⟨X,R,a,reg,fun x => ?_⟩
  have fin := (regular_drops_at packed_degree a.1 reg x).1
  refine ⟨fin,?_⟩
  have sub : (range (d-2) : Set ℕ) ⊆ drops (tower X R x) := by
    intro i hi
    exact h x i (by have := mem_range.mp (mem_coe.mp hi); omega)
  have := Set.ncard_le_ncard sub fin
  rwa [Set.ncard_coe_finset, card_range] at this

end Delone
