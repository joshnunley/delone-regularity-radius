import Delone.Average

noncomputable section
namespace Delone
variable {d J i j : ℕ} {X : Set (E d)} {R t U : ℝ} {x y w : E d} {g : Motion d}

def reach (j : ℕ) (R : ℝ) := 2*(j:ℝ)*R

theorem reach_mono (hr : 0 < R) (e : i ≤ j) : reach i R ≤ reach j R :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e)
    (by norm_num : (0:ℝ) ≤ 2)) hr.le

theorem reach_next (j : ℕ) (R : ℝ) : reach (j+1) R = reach j R + 2*R := by
  unfold reach
  push_cast
  ring

def actors (X : Set (E d)) (R t : ℝ) (j : ℕ) (x : E d) : Set (Motion d) :=
  {h | ∃ z ∈ near X x (reach j R), h ∈ stab X t z ∧ Small h}

def fixed (X : Set (E d)) (R t : ℝ) (j : ℕ) (x : E d) : AffineSubspace ℝ (E d) where
  carrier := {u | ∀ h ∈ actors X R t j x, h u = u}
  smul_vsub_vadd_mem' := by
    intro c a b u ha hb hu h hh
    change h (c • (a-b) + u) = c • (a-b) + u
    rw [plus,map_smul,diff,ha h hh,hb h hh,hu h hh]

theorem fixed_anti (hr : 0 < R) (e : i ≤ j) :
    fixed X R t j x ≤ fixed X R t i x := by
  intro w hw h hh
  obtain ⟨z,hz,hg,b⟩ := hh
  exact hw h ⟨z, le_trans hz (reach_mono hr e), hg,b⟩

theorem neighbor (e : dist y x ≤ 2*R) :
    fixed X R t (j+1) x ≤ fixed X R t j y := by
  intro w hw h hh
  obtain ⟨z,hz,hg,b⟩ := hh
  exact hw h ⟨z,show dist (z:E d) x ≤ reach (j+1) R by
    rw [reach_next]; exact (dist_triangle _ y _).trans (add_le_add hz e),hg,b⟩

theorem Data.fixed_ne (a : Data X R) (x : E d) (e : j ≤ J) :
    ∃ w, w ∈ fixed X R (L J R) j x := by
  have finite (z : X) : Finite (stab X (L J R) z) := a.groupFinite z (L_lower J a.positive)
  have f : (actors X R (L J R) j x).Finite := by
    have u := (a.finite x (reach j R)).biUnion (t := fun z : X =>
      (stab X (L J R) z : Set (Motion d))) (fun z _ => Set.finite_coe_iff.mp (finite z))
    apply u.subset
    rintro h ⟨z,hz,hg,_⟩
    exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,hg⟩⟩
  apply fixed_point _ f
  · rintro g ⟨z,_,hg,_⟩
    let := finite z
    exact periodic hg
  · rintro g ⟨z,hz,hg,bg⟩ h ⟨v,hv,hh,bh⟩
    have p := reach_mono a.positive e
    apply a.local_commute z v _ hg bg hh bh
    have h1 := add_le_add (le_trans hz p) (le_trans hv p)
    unfold reach at h1
    exact (dist_triangle_right _ _ x).trans (by linarith)

theorem Match.carry (a : Match X X U x y g) (le : reach j R + t ≤ U) (ht : 0 ≤ t)
    (b : w ∈ fixed X R t j x) : g w ∈ fixed X R t j y := by
  rintro h ⟨z,hz,hz',bh⟩
  have u : dist (z:E d) y ≤ reach j R := hz
  have m : g⁻¹ z ∈ X := (a.inv.mem _ (by linarith : dist (z:E d) y ≤ U)).mp z.property
  have k := a.inv.shift (by linarith : dist (z:E d) y + t ≤ U)
  have d1 := (a.inv.rad z).trans_le u
  have e := b (g⁻¹*h*(g⁻¹)⁻¹) ⟨⟨g⁻¹ z,m⟩,d1,k.conj hz',bh.conjugate _⟩
  rw [inv_inv,act_mul,act_mul] at e
  exact g.symm.injective (e.trans (g.symm_apply_apply w).symm)

end Delone
