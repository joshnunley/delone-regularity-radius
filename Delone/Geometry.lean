import Delone.Match

/-! Local finiteness, the closed 2R graph and rigidity of the 2R patch. -/
noncomputable section
namespace Delone
variable {d : ℕ} {X : Set (E d)} {R : ℝ}

def near (X : Set (E d)) (x : E d) (s : ℝ) := {z : X | dist (z : E d) x ≤ s}

theorem Data.finite (a : Data X R) (x : E d) (s : ℝ) : (near X x s).Finite := by
  obtain ⟨σ,pos,sep⟩ := a.spacing
  obtain ⟨t,_,ht,b⟩ := (isCompact_closedBall x s).finite_cover_balls
    (show 0 < σ/2 by linarith)
  have z (u : near X x s) : ∃ w : t, dist (u.val : E d) w < σ/2 := by
    have h := b (show (u.val : E d) ∈ Metric.closedBall x s from u.property)
    obtain ⟨w,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hw,k⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨w,hw⟩,k⟩
  choose f hf using z
  let := Set.finite_coe_iff.mpr ht
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro u v e
  apply Subtype.ext
  apply sep
  have hu := hf u
  rw [e] at hu
  exact lt_of_le_of_lt (dist_triangle_right _ _ (f v : E d)) (by linarith [hf v])

theorem Data.gap (a : Data X R) (x : E d) (s : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : X, dist (z : E d) x < s + ε → dist (z : E d) x ≤ s := by
  classical
  let f := (a.finite x (s+1)).toFinset.filter (fun z : X => s < dist (z : E d) x)
  by_cases b : f.Nonempty
  · obtain ⟨w,hw,k⟩ := Finset.exists_min_image f (fun z : X => dist (z : E d) x) b
    have h := Finset.mem_filter.mp hw
    have bw : dist (w : E d) x ≤ s+1 := (a.finite x (s+1)).mem_toFinset.mp h.1
    refine ⟨dist (w : E d) x - s, sub_pos.mpr h.2, fun z hz => ?_⟩
    by_contra! bad
    have := k z (Finset.mem_filter.mpr ⟨(a.finite x (s+1)).mem_toFinset.mpr (by
      change dist (z : E d) x ≤ s+1; linarith), bad⟩)
    linarith
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    by_contra! bad
    exact b ⟨z, Finset.mem_filter.mpr ⟨(a.finite x (s+1)).mem_toFinset.mpr hz.le,bad⟩⟩

theorem Data.joined (a : Data X R) : Joined X R := by
  intro P adj x y hx
  let U := {z : E d | ∀ w : X, dist (w : E d) z ≤ R → P w}
  have agree (z : E d) (w : X) (hw : dist (w : E d) z ≤ R) : z ∈ U ↔ P w := by
    refine ⟨fun u => u w hw, fun pw v hv => adj w v ?_ pw⟩
    exact (dist_triangle_right _ _ z).trans (by linarith)
  have localEq (z : E d) : ∃ ε > 0, ∀ v ∈ Metric.ball z ε, v ∈ U ↔ z ∈ U := by
    obtain ⟨ε,p,h⟩ := a.gap z R
    refine ⟨ε,p,fun v hv => ?_⟩
    obtain ⟨w,hw⟩ := a.cover v
    rw [dist_comm] at hw
    have t := h w ((dist_triangle _ v z).trans_lt (add_lt_add_of_le_of_lt hw hv))
    exact (agree v w hw).trans (agree z w t).symm
  have cl : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      apply Metric.isOpen_iff.mpr
      intro z hz
      obtain ⟨ε,p,h⟩ := localEq z
      exact ⟨ε,p,fun v hv hv' => hz ((h v hv).mp hv')⟩
    · apply Metric.isOpen_iff.mpr
      intro z hz
      obtain ⟨ε,p,h⟩ := localEq z
      exact ⟨ε,p,fun v hv => (h v hv).mpr hz⟩
  have self (v : X) := agree v v (by rw [dist_self]; exact a.positive.le)
  apply (self y).mp
  rw [cl.eq_univ ⟨x,(self x).mpr hx⟩]
  trivial

end Delone
