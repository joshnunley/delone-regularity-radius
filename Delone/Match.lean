import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointed patches. Products act from right to left. -/
noncomputable section
namespace Delone

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Motion (d : ℕ) := E d ≃ᵃⁱ[ℝ] E d

variable {d : ℕ} {X Y Z : Set (E d)} {x y z : E d} {s t : ℝ} {g h : Motion d}

def patch (X : Set (E d)) (t : ℝ) (x : E d) : Set (E d) :=
  {z | z ∈ X ∧ dist z x ≤ t}

structure Match (X Y : Set (E d)) (t : ℝ) (x y : E d) (g : Motion d) : Prop where
  center : g x = y
  mem : ∀ z, dist z x ≤ t → (z ∈ X ↔ g z ∈ Y)

theorem metric_eq (g : Motion d) (x y : E d) : dist (g x) (g y) = dist x y :=
  g.isometry.dist_eq x y

theorem Match.rad (a : Match X Y t x y g) (w : E d) : dist (g w) y = dist w x := by
  rw [← a.center, metric_eq]

theorem match_iff : Match X Y t x y g ↔ g x = y ∧ g '' patch X t x = patch Y t y := by
  constructor
  · intro a
    refine ⟨a.center, Set.ext fun w => ?_⟩
    constructor
    · rintro ⟨u, ⟨hu, hw⟩, rfl⟩
      exact ⟨(a.mem _ hw).mp hu, (a.rad u).trans_le hw⟩
    · rintro ⟨hu, hw⟩
      obtain ⟨v, rfl⟩ := g.surjective w
      rw [a.rad] at hw
      exact ⟨v, ⟨(a.mem _ hw).mpr hu, hw⟩, rfl⟩
  · rintro ⟨rfl, hf⟩
    refine ⟨rfl, fun w hw => ⟨fun u => ?_, fun u => ?_⟩⟩
    · have v : g w ∈ g '' patch X t x := ⟨w, ⟨u, hw⟩, rfl⟩
      rw [hf] at v
      exact v.1
    · have v : g w ∈ patch Y t (g x) := ⟨u, (metric_eq _ _ _).trans_le hw⟩
      rw [← hf] at v
      obtain ⟨z, hz, he⟩ := v
      exact g.injective he ▸ hz.1

theorem Match.id : Match X X t x x 1 := ⟨rfl, fun _ _ => Iff.rfl⟩

theorem Match.cut (a : Match X Y t x y g) (hs : s ≤ t) : Match X Y s x y g :=
  ⟨a.center, fun _ hw => a.mem _ (hw.trans hs)⟩

theorem Match.inv (a : Match X Y t x y g) : Match Y X t y x g⁻¹ := by
  refine ⟨by rw [← a.center]; exact g.symm_apply_apply x, fun w hw => ?_⟩
  obtain ⟨v, rfl⟩ := g.surjective w
  rw [a.rad] at hw
  change g v ∈ Y ↔ g.symm (g v) ∈ X
  rw [g.symm_apply_apply]
  exact (a.mem _ hw).symm

theorem Match.mul (a : Match Y Z t y z h) (b : Match X Y t x y g) :
    Match X Z t x z (h * g) :=
  ⟨(congrArg h b.center).trans a.center, fun w hw =>
    (b.mem w hw).trans (a.mem (g w) ((b.rad w).trans_le hw))⟩

theorem Match.shift (a : Match X Y t x y g) (hz : dist z x + s ≤ t) :
    Match X Y s z (g z) g :=
  ⟨rfl, fun w hw => a.mem w (by linarith [dist_triangle w z x])⟩

def stab (X : Set (E d)) (t : ℝ) (x : E d) : Subgroup (Motion d) where
  carrier := {g | Match X X t x x g}
  one_mem' := Match.id
  mul_mem' a b := a.mul b
  inv_mem' a := a.inv

theorem desc (X : Set (E d)) (x : E d) (hs : s ≤ t) : stab X t x ≤ stab X s x :=
  fun _ (a : Match X X t x x _) => a.cut hs

theorem Match.conj (a : Match X Y t x y g) (b : h ∈ stab X t x) :
    g * h * g⁻¹ ∈ stab Y t y := (a.mul b).mul a.inv

theorem Match.conj_iff (a : Match X Y t x y g) :
    g * h * g⁻¹ ∈ stab Y t y ↔ h ∈ stab X t x := by
  refine ⟨fun b => ?_, a.conj⟩
  simpa [mul_assoc] using a.inv.conj b

theorem Match.transfer (a : Match X Y t x y g) (hs : s ≤ t)
    (flat : stab X t x = stab X s x) : stab Y t y = stab Y s y := by
  refine le_antisymm (desc _ _ hs) fun h hh => ?_
  apply (a.inv.conj_iff).mp
  rw [flat]
  exact (a.cut hs).inv.conj hh

def Rel (X : Set (E d)) (t : ℝ) (x y : E d) := ∃ g, Match X X t x y g

def types (X : Set (E d)) (t : ℝ) : Setoid X where
  r a b := Rel X t a b
  iseqv := ⟨fun _ => ⟨_, Match.id⟩, by rintro _ _ ⟨g, h⟩; exact ⟨_, h.inv⟩,
    by rintro _ _ _ ⟨_, a⟩ ⟨_, b⟩; exact ⟨_, b.mul a⟩⟩

def Symmetry (X : Set (E d)) (g : Motion d) := g '' X = X

def orbits (X : Set (E d)) : Setoid X where
  r a b := ∃ g : Motion d, g a = b ∧ Symmetry X g
  iseqv := by
    refine ⟨fun x => ⟨1, rfl, Set.image_id _⟩, ?_, ?_⟩
    · rintro a b ⟨g, e, s⟩
      refine ⟨g⁻¹, by rw [← e]; exact g.symm_apply_apply a, ?_⟩
      unfold Symmetry at *
      calc
        _ = g.symm '' (g '' X) := congrArg (fun z => g.symm '' z) s.symm
        _ = X := by simp [Set.image_image]
    · rintro a b c ⟨g, e, s⟩ ⟨h, f, u⟩
      refine ⟨h*g, (congrArg h e).trans f, ?_⟩
      unfold Symmetry at *
      change (h ∘ g) '' X = _
      exact (Set.image_image h g X).symm.trans (by rw [s, u])

structure Data (X : Set (E d)) (R : ℝ) : Prop where
  positive : 0 < R
  cover : ∀ z : E d, ∃ x : X, dist z x ≤ R
  spacing : ∃ σ : ℝ, 0 < σ ∧ ∀ x y : X, dist (x : E d) y < σ → x = y

def Joined (X : Set (E d)) (R : ℝ) :=
  ∀ (P : X → Prop), (∀ x y : X, dist (y : E d) x ≤ 2*R → P x → P y) →
    ∀ a b, P a → P b

end Delone
