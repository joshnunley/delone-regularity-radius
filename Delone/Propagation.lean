import Delone.Match

/-! Same isometry throughout, including the passage to another set. -/
noncomputable section
namespace Delone
variable {d : ℕ} {X Y : Set (E d)} {R t ρ : ℝ}

structure Plateau (X : Set (E d)) (R t : ℝ) : Prop where
  liftType : ∀ x y : X, Rel X t x y → Rel X (t+2*R) x y
  flat : ∀ x : X, stab X (t+2*R) x = stab X t x

def Occurs (X Y : Set (E d)) (ρ : ℝ) :=
  ∀ y : Y, ∃ (x : X) (u : Motion d), Match Y X ρ y x u

theorem Plateau.same (a : Plateau X R t) (hr : 0 < R)
    {x y : X} {g : Motion d} (hg : Match X X t x y g) : Match X X (t+2*R) x y g := by
  obtain ⟨h, hh⟩ := a.liftType x y ⟨g, hg⟩
  have k : h⁻¹ * g ∈ stab X t (x : E d) := ((hh.cut (by linarith : t ≤ t+2*R)).inv).mul hg
  rw [← a.flat] at k
  simpa only [mul_inv_cancel_left] using hh.mul k

theorem Plateau.other (a : Plateau X R t) (hr : 0 < R)
    (le : t + 2*R ≤ ρ) (occ : Occurs X Y ρ) {x : X} {y : Y} {g : Motion d}
    (hg : Match X Y t x y g) : Match X Y (t+2*R) x y g := by
  obtain ⟨w,u,hu⟩ := occ y
  have k := a.same hr (x := x) (y := w) ((hu.cut (by linarith : t ≤ ρ)).mul hg)
  simpa only [inv_mul_cancel_left] using (hu.cut le).inv.mul k

theorem Plateau.propagate (a : Plateau X R t) (hX : Data X R) (join : Joined X R)
    (ht : R ≤ t) (le : t + 2*R ≤ ρ) (occ : Occurs X Y ρ)
    {x : X} {y : Y} {g : Motion d} (hg : Match X Y t x y g) :
    (∀ z : X, Match X Y t z (g z) g) ∧ g '' X = Y := by
  have hr := hX.positive
  have all : ∀ z : X, Match X Y t z (g z) g := by
    intro z
    refine join (fun w => Match X Y t w (g w) g) ?_ x z ?_
    · intro v w hw h
      have hv : g v ∈ Y := (h.mem v (by rw [dist_self]; linarith)).mp v.property
      exact (a.other hr le occ (x := v) (y := ⟨_,hv⟩) h).shift (by linarith)
    · rw [hg.center]
      exact hg
  refine ⟨all, Set.ext fun w => ?_⟩
  obtain ⟨v,rfl⟩ := g.surjective w
  obtain ⟨u,hu⟩ := hX.cover v
  rw [g.injective.mem_set_image]
  exact (all u).mem v (hu.trans ht)

theorem Plateau.extend (a : Plateau X R t) (hX : Data X R) (join : Joined X R)
    (ht : R ≤ t) {x y : X} {g : Motion d} (hg : Match X X t x y g) :
    Symmetry X g :=
  (a.propagate hX join ht le_rfl (fun u => ⟨u,1,Match.id⟩) hg).2

theorem Plateau.rigid (a : Plateau X R t) (hX : Data X R) (join : Joined X R)
    (ht : R ≤ t) (le : t+2*R ≤ ρ) (occ : Occurs X Y ρ) (ne : Y.Nonempty) :
    ∃ g : Motion d, g '' X = Y := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨x,h,m⟩ := occ ⟨y,hy⟩
  exact ⟨_, (a.propagate hX join ht le occ (x := x) (y := ⟨y,hy⟩)
    (m.inv.cut (by linarith [hX.positive] : t ≤ ρ))).2⟩

theorem Symmetry.localMatch {g : Motion d} (s : Symmetry X g)
    {x y : E d} (e : g x = y) (t : ℝ) : Match X X t x y g := by
  refine ⟨e, fun z _ => ?_⟩
  exact (g.injective.mem_set_image).symm.trans
    (by rw [show g '' X = X from s])

theorem Plateau.eq_orbits (a : Plateau X R t) (hX : Data X R) (join : Joined X R)
    (ht : R ≤ t) (le : t ≤ ρ) : types X ρ = orbits X := by
  apply Setoid.ext
  intro x y
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g,h.center,a.extend hX join ht (h.cut le)⟩
  · rintro ⟨g,e,h⟩
    exact ⟨g,h.localMatch e ρ⟩

end Delone
