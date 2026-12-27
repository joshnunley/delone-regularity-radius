import Delone.Representatives

/-! Actual source differences for the finite match enumeration. -/
noncomputable section
namespace Delone
variable {d : ℕ} {X : Set (E d)} {U t : ℝ} {x : E d}

def Frames (X : Set (E d)) (t : ℝ) (x : E d) (b : Module.Basis (Fin d) ℝ (E d)) :=
  ∀ i, b i + x ∈ patch X t x

theorem Data.span (a : Data X U) (x : E d) (ht : 2*U ≤ t) :
    Submodule.span ℝ {v | v+x ∈ patch X t x} = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro v hv
  change v = 0
  apply a.normal x
  intro z hz
  apply (Submodule.mem_orthogonal' _ _).mp hv
  apply Submodule.subset_span
  change (z:E d)-x+x ∈ patch X t x
  rw [sub_add_cancel]
  exact ⟨z.property,hz.trans ht⟩

theorem Data.frame (a : Data X U) (x : E d) (ht : 2*U ≤ t) :
    ∃ b, Frames X t x b := by
  let S := {v | v+x ∈ patch X t x}
  let e := linearIndepOn_empty ℝ (id : E d → E d)
  let sub := Set.empty_subset S
  let A := e.extend sub
  have indep := (e.linearIndepOn_extend sub).linearIndependent
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range (fun u : A => id u.val)) := by
    change ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : A → E d))
    rw [Subtype.range_val,show Submodule.span ℝ A = ⊤ from
      (e.span_extend_eq_span sub).trans (a.span x ht)]
  let B := Module.Basis.mk indep sp
  let u := B.indexEquiv (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  refine ⟨B.reindex u, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  unfold B
  rw [Module.Basis.mk_apply]
  exact e.extend_subset sub (u.symm i).property

theorem window_frame (a : Data X U) (hm : 1 ≤ m) (ht : 2*U ≤ t)
    {o p : E d} (hp : dist p o ≤ reach (m-1) U) (hx : dist x p ≤ 2*U) :
    ∃ b, Frames (patch X (query m U t) o) t x b := by
  have le := safe_radius hp hx hm (by linarith [a.positive] : t ≤ t+2*U)
  unfold Frames
  rw [patch_visible le]
  exact a.frame _ ht

end Delone
