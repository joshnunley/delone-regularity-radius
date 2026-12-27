import Delone.Geometry

/-! A pointwise 2R-patch stabilizer is trivial, even for a nonminimal covering bound. -/
noncomputable section
namespace Delone
variable {d : ℕ} {X : Set (E d)} {R : ℝ}

theorem diff (g : Motion d) (x y : E d) :
    g.linearIsometryEquiv (x-y) = g x - g y := g.map_vsub x y

theorem plus (g : Motion d) (x v : E d) :
    g (v+x) = g.linearIsometryEquiv v + g x := g.map_vadd x v

theorem Data.normal (a : Data X R) (x v : E d)
    (hv : ∀ z : X, dist (z : E d) x ≤ 2*R → inner ℝ v ((z:E d)-x) = 0) : v = 0 := by
  by_contra ne
  have p := norm_pos_iff.mpr ne
  obtain ⟨ε,he,gap⟩ := a.gap x (2*R)
  let r := (R+ε/2)/‖v‖
  have hr := a.positive
  have rp : 0 < r := div_pos (by linarith) p
  have n : ‖r • v‖ = R+ε/2 := by
    rw [norm_smul,Real.norm_of_nonneg rp.le,div_mul_cancel₀ _ p.ne']
  obtain ⟨z,hz⟩ := a.cover (r • v + x)
  have hx : dist (r • v + x) x = R+ε/2 := by rw [dist_eq_norm, add_sub_cancel_right,n]
  have h := hv z (gap z (by linarith [dist_triangle_left (z:E d) x (r • v + x)]))
  rw [dist_eq_norm, add_sub_assoc] at hz
  rw [← sub_neg_eq_add, neg_sub] at hz
  have b := norm_sub_sq_real (r • v) ((z:E d)-x)
  rw [real_inner_smul_left, h, n] at b
  nlinarith [norm_nonneg (r • v - ((z:E d)-x)), sq_nonneg ‖(z:E d)-x‖]

theorem Data.faithful (a : Data X R) (x : X) (g : Motion d)
    (fix : ∀ z : X, dist (z : E d) x ≤ 2*R → g z = z) : g = 1 := by
  have e := fix x (by rw [dist_self]; linarith [a.positive])
  apply AffineIsometryEquiv.ext
  intro w
  change g w = w
  apply sub_eq_zero.mp
  apply a.normal x
  intro z hz
  have b := g.linearIsometryEquiv.inner_map_map (w - x) ((z:E d)-x)
  rw [diff, diff, fix z hz, e] at b
  rw [show g w - w = (g w - x) - (w - (x:E d)) by abel, inner_sub_left, b, sub_self]

theorem Data.groupFinite (a : Data X R) (x : X) {t : ℝ} (h : 2*R ≤ t) :
    Finite (stab X t x) := by
  let s := near X (x:E d) (2*R)
  let : Finite s := (a.finite x (2*R)).to_subtype
  have act (g : stab X t x) (z : s) : ∃ u : s, (g.val z.val) = u.val := by
    have m : Match X X t x x g.val := g.property
    have hz : dist (z.val:E d) x ≤ 2*R := z.property
    exact ⟨⟨⟨_, (m.mem _ (hz.trans h)).mp z.val.property⟩,(m.rad _).trans_le hz⟩,rfl⟩
  choose f hf using act
  apply Finite.of_injective f
  intro g k he
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply a.faithful x
  intro z hz
  have u := hf k ⟨z,hz⟩
  rw [← he, ← hf] at u
  change g.val.symm (k.val z) = z
  rw [u]
  exact g.val.symm_apply_apply z

end Delone
