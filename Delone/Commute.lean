import Delone.Local

noncomputable section
namespace Delone
variable {d J : ℕ} {g h : Motion d} {X : Set (E d)} {R t : ℝ}

theorem Data.contract (a : Data X R) (x : X)
    (ht : 2*R ≤ t) (ag : Match X X t x x g) (bg : Small g)
    {s u v : ℝ} (le : s ≤ t) (room : 2*R ≤ s-8*u/3)
    (b : Valid X x s h) (hu : dist (h x) x ≤ u)
    (c : Dev (lin h) v) (pv : 0 ≤ v) (hv : v ≤ 1/8) : Commute g h := by
  obtain ⟨σ,p,sep⟩ := a.spacing
  let := a.groupFinite x ht
  obtain ⟨N,pos,order⟩ := periodic (show g ∈ stab X t x from ag)
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*R*v+u)/σ)
  have budget : 2*R*v+u < ((n:ℝ)+1)*σ := by
    have := (div_lt_iff₀ p).mp hn
    linarith
  clear hn
  induction n generalizing s h u v with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul] at budget
    have e : h = 1 := by
      apply a.faithful x
      intro z hz
      have pu := dist_nonneg.trans hu
      have mem := b.1 z z.property (by linarith)
      have est : dist (h z) z < σ := by
        apply lt_of_le_of_lt (move_dev x z h c)
        apply lt_of_le_of_lt _ budget
        rw [mul_comm (2*R)]
        exact add_le_add (mul_le_mul_of_nonneg_left hz pv) hu
      exact congrArg Subtype.val (sep ⟨_,mem⟩ z est)
    rw [e]
    exact Commute.one_right _
  | succ n ih =>
    have d1 := small_comm bg c pv
    have d2 := move_comm ag.center bg d1 hv hu
    have b' := b.comm ag le hu
    have pu := dist_nonneg.trans hu
    have sm : Small h := fun w => (c w).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
    apply descent pos order sm
    apply ih (s := s-2*u) (u := u/4) (v := v/4) (by linarith) (by linarith)
      b' d2 d1 (by linarith) (by linarith)
    push_cast at budget
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p.le]

theorem Data.local_commute (a : Data X R) (x y : X)
    (distxy : dist (x:E d) y ≤ 4*(J:ℝ)*R)
    (ag : g ∈ stab X (L J R) x) (bg : Small g)
    (ah : h ∈ stab X (L J R) y) (bh : Small h) : Commute g h := by
  have m : Match X X (L J R) y y h := ah
  have hr := a.positive
  have valid := m.valid (x := x) (s := L J R - 4*(J:ℝ)*R) (by linarith)
  have u : dist (h x) x ≤ (J:ℝ)*R/2 := by linarith [bh.at_site m.center x]
  have ge := mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) hr.le
  exact a.contract x (L_lower J hr) ag bg (by linarith) (by unfold L; linarith)
    valid u bh (by norm_num) le_rfl

end Delone
