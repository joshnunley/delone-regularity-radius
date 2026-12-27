import Delone.Descent
import Delone.Radii

/-! Validity controls inputs only. We never treat a commutator as a patch symmetry. -/
noncomputable section
namespace Delone
variable {d : ℕ} {g h : Motion d} {x : E d} {X : Set (E d)} {s t u v : ℝ}

def Takes (X : Set (E d)) (x : E d) (s : ℝ) (h : Motion d) :=
  ∀ z ∈ X, dist z x ≤ s → h z ∈ X

def Valid (X : Set (E d)) (x : E d) (s : ℝ) (h : Motion d) :=
  Takes X x s h ∧ Takes X x s h⁻¹

theorem Match.valid {y : E d} (a : Match X X t y y h) (hxy : s + dist x y ≤ t) :
    Valid X x s h := by
  have k (z : E d) (hz : dist z x ≤ s) : dist z y ≤ t :=
    (dist_triangle z x y).trans ((add_le_add_left hz _).trans hxy)
  exact ⟨fun z hz b => (a.mem _ (k z b)).mp hz,fun z hz b => (a.inv.mem _ (k z b)).mp hz⟩

theorem drift (h : Motion d) (x z : E d) : dist (h z) x ≤ dist z x + dist (h x) x := by
  have a := dist_triangle (h z) (h x) x
  rwa [metric_eq] at a

theorem Valid.comm (b : Valid X x s h) (a : Match X X t x x g) (le : s ≤ t)
    (hu : dist (h x) x ≤ u) : Valid X x (s - 2*u) (bracket g h) := by
  have hi : dist (h⁻¹ x) x ≤ u := by
    rw [← metric_eq h, show h (h⁻¹ x) = x from h.apply_symm_apply _, dist_comm]
    exact hu
  have pos := dist_nonneg.trans hu
  constructor
  · intro z hz e
    have t1 : dist (h⁻¹ z) x ≤ s-u := by linarith [drift h⁻¹ x z]
    have t2 : dist (g⁻¹ (h⁻¹ z)) x ≤ s-u := by rw [a.inv.rad]; exact t1
    have t3 : dist (h (g⁻¹ (h⁻¹ z))) x ≤ s := by linarith [drift h x (g⁻¹ (h⁻¹ z))]
    exact (a.mem _ (t3.trans le)).mp
      (b.1 _ ((a.inv.mem _ (by linarith : dist (h⁻¹ z) x ≤ t)).mp
        (b.2 _ hz (by linarith))) (by linarith))
  · intro z hz e
    rw [show (bracket g h)⁻¹ = bracket h g by simp [bracket,mul_assoc]]
    have t1 : dist (g⁻¹ z) x ≤ s-2*u := by rw [a.inv.rad]; exact e
    have t2 : dist (h⁻¹ (g⁻¹ z)) x ≤ s-u := by linarith [drift h⁻¹ x (g⁻¹ z)]
    have t3 : dist (g (h⁻¹ (g⁻¹ z))) x ≤ s-u := by rw [a.rad]; exact t2
    exact b.1 (g (h⁻¹ (g⁻¹ z))) ((a.mem _ (by linarith : dist (h⁻¹ (g⁻¹ z)) x ≤ t)).mp
      (b.2 _ ((a.inv.mem z (by linarith)).mp hz) (by linarith))) (by linarith)

theorem move_comm (a : g x = x) (b : Small g) (c : Dev (lin (bracket g h)) (v/4))
    (hv : v ≤ 1/8) (hu : dist (h x) x ≤ u) : dist (bracket g h x) x ≤ u/4 := by
  let D := bracket g h
  have eq : D (h x) = g (h x) := by
    have e := congrArg (fun k : Motion d => k x) (bracket_mul g h)
    simp only [act_mul, a] at e
    exact e
  have k : D x - x = (g (h x) - h x) - (D.linearIsometryEquiv (h x - x) - (h x - x)) := by
    rw [diff,eq]; abel
  rw [dist_eq_norm,k]
  apply (norm_sub_le _ _).trans
  have e := b.at_site a (h x)
  rw [dist_eq_norm] at e
  apply (add_le_add e (c (h x - x))).trans
  rw [← dist_eq_norm]
  nlinarith [dist_nonneg (x:=h x) (y:=x)]

theorem move_dev (x z : E d) (h : Motion d) (b : Dev (lin h) v) :
    dist (h z) z ≤ v*dist z x + dist (h x) x := by
  have e : h z - z = (h.linearIsometryEquiv (z-x) - (z-x)) + (h x - x) := by rw [diff];abel
  rw [dist_eq_norm,e,dist_eq_norm,dist_eq_norm]
  exact (norm_add_le _ _).trans (add_le_add (b _) le_rfl)

end Delone
