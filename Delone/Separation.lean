import Delone.Rank
import Delone.Types

/-! A common fixed space gives a bounded displacement on sites, hence everywhere. -/
noncomputable section
namespace Delone
variable {d p J : ℕ} {X : Set (E d)} {R U t : ℝ} {g : Motion d} {x : E d}

theorem centered_bounded (e : g x = x) {M : ℝ} (h : ∀ z, dist (g z) z ≤ M) :
    g = 1 := by
  apply AffineIsometryEquiv.ext
  intro w
  change g w = w
  by_contra ne
  have pos := dist_pos.mpr ne
  obtain ⟨n,hn⟩ := exists_nat_gt (M / dist (g w) w)
  have k := h ((n:ℝ) • (w-x) + x)
  rw [plus,map_smul,diff,e,dist_eq_norm, add_sub_add_right_eq_sub,← smul_sub,
    sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← dist_eq_norm] at k
  exact (not_lt_of_ge k) ((div_lt_iff₀ pos).mp hn)

theorem all_centers (a : Data X R) (r : Reps X U p) (ht : 0 ≤ t)
    (room : reach J R + t ≤ U)
    (flat : ∀ i, fixed X R t (J+1) (r.site i) = fixed X R t J (r.site i))
    (more : reach (J+1) R + t ≤ U) :
    ∀ y z : X, fixed X R t J y = fixed X R t J z := by
  have eq (y : X) : fixed X R t (J+1) y = fixed X R t J y := by
    refine le_antisymm (fixed_anti a.positive (Nat.le_succ _)) ?_
    obtain ⟨i,g,hg⟩ := r.cover y
    intro w hw
    have k := hg.inv.carry room ht hw
    rw [← flat i] at k
    have u := hg.carry more ht k
    rwa [show g (g⁻¹ w) = w from g.apply_symm_apply _] at u
  intro y z
  refine a.joined (fun u => fixed X R t J y = fixed X R t J u) ?_ y z rfl
  intro u v huv ih
  apply ih.trans
  apply le_antisymm
  · exact le_trans (eq u).ge (neighbor huv)
  · exact le_trans (eq v).ge (neighbor (by rwa [dist_comm]))

theorem fixed_bound (a : Data X R) (r : Reps X U p) (ht : 0 ≤ t)
    (room : reach J R + t ≤ U)
    (same : ∀ y z : X, fixed X R t J y = fixed X R t J z)
    (x : X) (ne : ∃ w, w ∈ fixed X R t J x)
    (hg : g ∈ stab X t x) (sm : Small g) : g = 1 := by
  obtain ⟨w,hw⟩ := ne
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => dist (r.site i : E d) w)).bddAbove
  have m : Match X X t x x g := hg
  apply centered_bounded m.center (M := 2*(R+b))
  intro z
  obtain ⟨y,hy⟩ := a.cover z
  obtain ⟨i,u,h⟩ := r.cover y
  have hi : w ∈ fixed X R t J (r.site i) := by rw [same _ x]; exact hw
  have hu := h.carry room ht hi
  rw [same y x] at hu
  have hx : x ∈ near X x (reach J R) := by
    change dist (x:E d) x ≤ 2*(J:ℝ)*R
    rw [dist_self]
    exact mul_nonneg (by positivity) a.positive.le
  have fix : g (u w) = u w := hu g ⟨x,hx,hg,sm⟩
  have di : dist (r.site i : E d) w ≤ b := hb (Set.mem_range_self i)
  have uy : dist (y:E d) (u w) ≤ b := by rw [← h.center,metric_eq]; exact di
  have f := metric_eq g z (u w)
  rw [fix] at f
  linarith [dist_triangle z (y:E d) (u w),dist_triangle_right (g z) z (u w)]

def FreeAt (X : Set (E d)) (t : ℝ) :=
  ∀ x : X, ∀ g ∈ stab X t x, Small g → g = 1

theorem separation (a : Data X R) (r : Reps X U p)
    (size : p*d ≤ J) (room : reach J R + L J R ≤ U) : FreeAt X (L J R) := by
  intro x g hg sm
  by_contra ne
  have ht := (show 0 ≤ 2*R by linarith [a.positive]).trans (L_lower J a.positive)
  have fit (i : ℕ) (hi : i ≤ J) : reach i R + L J R ≤ U :=
    (add_le_add_left (reach_mono a.positive hi) _).trans room
  let F := fun j i => fixed X R (L J R) j (r.site i)
  have proper : ∃ i, F 0 i ≠ ⊤ := by
    obtain ⟨i,u,b⟩ := r.cover x
    refine ⟨i,fun e => ne (AffineIsometryEquiv.ext fun z => ?_)⟩
    obtain ⟨v,rfl⟩ := u.surjective z
    have hv : v ∈ F 0 i := by rw [e]; trivial
    have k := b.carry (fit 0 (Nat.zero_le _)) ht hv
    exact k g ⟨x,show dist (x:E d) x ≤ reach 0 R by simp [reach],hg,sm⟩
  obtain ⟨j,hj,flat⟩ := common_index F size (fun _ hj i => a.fixed_ne (r.site i) hj)
    (fun _ _ => fixed_anti a.positive (Nat.le_succ _)) proper
  have b := fit j hj.le
  have same := all_centers a r ht b flat (fit _ hj)
  exact ne (fixed_bound a r ht b same x (a.fixed_ne x hj.le) hg sm)

end Delone
