import Delone.Faithful

/-! Uniform vector bounds are the operator bounds. Products act from right to left. -/
noncomputable section
namespace Delone
variable {d : ℕ}

abbrev Orth (d : ℕ) := E d ≃ₗᵢ[ℝ] E d

def lin : Motion d →* Orth d where
  toFun g := g.linearIsometryEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem act_mul (g h : Motion d) (w : E d) : (g*h) w = g (h w) := rfl
theorem lin_act (g h : Motion d) (w : E d) : lin (g*h) w = lin g (lin h w) := rfl

def Dev (A : Orth d) (v : ℝ) := ∀ w, ‖A w - w‖ ≤ v*‖w‖
def Small (g : Motion d) := Dev (lin g) (1/8)

def bracket (g h : Motion d) := g*h*g⁻¹*h⁻¹

theorem bracket_mul (g h : Motion d) : bracket g h * (h*g) = g*h := by
  simp [bracket, mul_assoc]

theorem bracket_one {g h : Motion d} : bracket g h = 1 ↔ Commute g h := by
  constructor
  · intro e
    have := bracket_mul g h
    rw [e, one_mul] at this
    exact this.symm
  · intro c
    simp [bracket,c.eq,mul_assoc]

theorem Small.conjugate {h : Motion d} (b : Small h) (g : Motion d) : Small (g*h*g⁻¹) := by
  intro w
  obtain ⟨v,rfl⟩ := (lin g).surjective w
  rw [← lin_act, inv_mul_cancel_right, lin_act, ← map_sub, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  exact b v

theorem Small.at_site {g : Motion d} (b : Small g) {z : E d} (hz : g z = z)
    (w : E d) : dist (g w) w ≤ 1/8 * dist w z := by
  have h := b (w-z)
  change ‖g.linearIsometryEquiv (w-z) - (w-z)‖ ≤ _ at h
  rwa [diff,hz,sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm] at h

theorem dev_comm {g h : Motion d} {v : ℝ}
    (bound : ∀ w, ‖lin g (lin h w) - lin h (lin g w)‖ ≤ v*‖w‖) :
    Dev (lin (bracket g h)) v := by
  intro z
  obtain ⟨w,rfl⟩ := (lin (h*g)).surjective z
  rw [← lin_act, bracket_mul, LinearIsometryEquiv.norm_map]
  exact bound w

theorem small_comm {g h : Motion d} {v : ℝ} (a : Small g) (b : Dev (lin h) v)
    (hv : 0 ≤ v) : Dev (lin (bracket g h)) (v/4) := by
  apply dev_comm
  intro w
  let A := lin g
  let B := lin h
  have eq : A (B w) - B (A w) =
      (A (B w - w) - (B w - w)) - (B (A w - w) - (A w - w)) := by
    rw [map_sub,map_sub]
    abel
  rw [eq]
  apply (norm_sub_le _ _).trans
  have e := add_le_add (a (B w - w)) (b (A w - w))
  apply e.trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (b w) (by norm_num : (0:ℝ) ≤ 1/8))
    (mul_le_mul_of_nonneg_left (a w) hv)).trans (by linarith)

theorem all_comm (g : Motion d) {h : Motion d} (b : Small h) :
    Dev (lin (bracket g h)) (1/4) := by
  apply dev_comm
  intro w
  rw [show lin g (lin h w) - lin h (lin g w) =
    lin g (lin h w - w) - (lin h (lin g w) - lin g w) by rw [map_sub]; abel]
  apply (norm_sub_le _ _).trans
  rw [LinearIsometryEquiv.norm_map]
  apply (add_le_add (b w) (b (lin g w))).trans
  rw [LinearIsometryEquiv.norm_map]
  linarith

theorem periodic {G : Type*} [Group G] {U : Subgroup G} [Finite U] {g : G} (h : g ∈ U) :
    ∃ n : ℕ, 0 < n ∧ g^n = 1 := by
  obtain ⟨n,pos,k⟩ := (isOfFinOrder_of_finite (⟨g,h⟩ : U)).exists_pow_eq_one
  exact ⟨n,pos,congrArg (U.subtype) k⟩

end Delone
