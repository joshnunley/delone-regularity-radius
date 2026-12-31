import Delone.Stabilize
import Delone.Separation
import Delone.Chains

/-! From a uniform finite linear group bound to all the geometric conclusions. -/
noncomputable section
namespace Delone

def Separated {d : ℕ} (U : Subgroup (Orth d)) :=
  ∀ A ∈ U, Dev A (1/8) → A = 1

def LinearBound (B : ℕ) :=
  ∀ d : ℕ, 1 ≤ d → ∀ U : Subgroup (Orth d), Finite U → Separated U → Cap U (B*d)

variable {B d m : ℕ} {X : Set (E d)} {R ρ t : ℝ}

def DegreeBound (d B : ℕ) :=
  ∀ U : Subgroup (Orth d), Finite U → Separated U → Cap U (B*d)

theorem FreeAt.cap_at (b : DegreeBound d B) (a : Data X R)
    (ht : 2*R ≤ t) (fr : FreeAt X t) (x : X) : Cap (stab X t x) (B*d) := by
  let S := stab X t x
  have finite : Finite (S.map lin) := by
    have u : ((S.map lin : Subgroup (Orth d)) : Set (Orth d)) = lin '' (S : Set (Motion d)) := rfl
    apply Set.finite_coe_iff.mp
    rw [u]
    exact (Set.finite_coe_iff.mp (a.groupFinite x ht)).image _
  have sep : Separated (S.map lin) := by
    rintro A ⟨g,hg,rfl⟩ c
    rw [fr x g hg c, map_one]
  apply Cap.pullback lin (b _ finite sep)
  intro g hg h
  apply fr x g hg
  unfold Small
  rw [h]
  intro w
  change ‖w-w‖ ≤ _
  simp

structure Conclusion (X : Set (E d)) (ρ : ℝ) (m : ℕ) : Prop where
  extendsMatch : ∀ x y : X, ∀ g : Motion d, Match X X ρ x y g → Symmetry X g
  samePartition : types X ρ = orbits X
  finiteOrbits : Finite (Quotient (orbits X))
  exactCount : Nat.card (Quotient (orbits X)) = number X ρ
  atMost : Nat.card (Quotient (orbits X)) ≤ m
  determines : ∀ Y : Set (E d), Y.Nonempty → Occurs X Y ρ → ∃ g : Motion d, g '' X = Y

theorem radius_at (b : DegreeBound d B) (hb : 1 ≤ B) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (a : Data X R) (big : K B * (m:ℝ) * (d:ℝ) * R ≤ ρ) (f : Few X ρ m) :
    Conclusion X ρ m := by
  have le := (radius_bound hm hd a.positive).trans big
  have k := f.cut le
  have fit : reach (m*d) R + L (m*d) R ≤ H m B d R := by
    rw [add_comm]
    exact step_mono a.positive _ (room _ _ _ hb)
  have fr := separation a k.reps (Nat.mul_le_mul_right d k.2) fit
  obtain ⟨t,ht,stepLe,P⟩ := stabilize a k (fr.cap_at b a (L_lower _ a.positive))
  have l := stepLe.trans le
  have h : t ≤ ρ := by linarith [a.positive]
  have e := P.eq_orbits a a.joined ht h
  exact ⟨fun _ _ _ hg => P.extend a a.joined ht (hg.cut h), e, by rw [← e]; exact f.1,
    by rw [← e]; rfl, by rw [← e]; exact f.2,
    fun _ ne occ => P.rigid a a.joined ht l occ ne⟩

def Regular (X : Set (E d)) := ∀ x y : X, (orbits X).r x y

theorem one_type (a : Data X R) (f : ∀ x y : X, Rel X t x y) : Few X t 1 := by
  obtain ⟨x,_⟩ := a.cover 0
  let u := fun _ : Unit => Quotient.mk (types X t) x
  have onto' : Function.Surjective u := by
    intro c
    induction c using Quotient.inductionOn with
    | _ y => exact ⟨(),Quotient.sound (f x y)⟩
  exact ⟨Finite.of_surjective u onto', by simpa [number] using Nat.card_le_card_of_surjective u onto'⟩

theorem transitivity_at (b : DegreeBound d B) (hb : 1 ≤ B) (hd : 1 ≤ d)
    (a : Data X R) (big : K B * (d:ℝ) * R ≤ ρ)
    (f : ∀ x y : X, Rel X ρ x y) : Regular X := by
  have u := radius_at b hb hd (m := 1) le_rfl a (by simpa using big) (one_type a f)
  intro x y
  rw [← u.samePartition]
  exact f x y

theorem regular_drops_at (b : DegreeBound d B) (a : Data X R) (h : Regular X) (x : X) :
    (drops (tower X R x)).Finite ∧ (drops (tower X R x)).ncard ≤ 8*(d+1)-1+B*d := by
  let U := reach d R + L d R
  have u : Few X U 1 := one_type a (by
    intro y z
    obtain ⟨g,hg,s⟩ := h y z
    exact ⟨g,s.localMatch hg _⟩)
  have f := separation a u.reps (J:=d) (by simpa using Nat.mul_le_mul_right d u.2) le_rfl
  exact drop_bound a.positive (f.cap_at b a (L_lower d a.positive) x)

theorem radius (b : LinearBound B) (hb : 1 ≤ B) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (a : Data X R) (big : K B * (m:ℝ) * (d:ℝ) * R ≤ ρ) (f : Few X ρ m) :
    Conclusion X ρ m := radius_at (b d hd) hb hd hm a big f

theorem transitivity (b : LinearBound B) (hb : 1 ≤ B) (hd : 1 ≤ d)
    (a : Data X R) (big : K B * (d:ℝ) * R ≤ ρ)
    (f : ∀ x y : X, Rel X ρ x y) : Regular X := transitivity_at (b d hd) hb hd a big f

theorem regular_drops (b : LinearBound B) (hd : 1 ≤ d)
    (a : Data X R) (h : Regular X) (x : X) :
    (drops (tower X R x)).Finite ∧ (drops (tower X R x)).ncard ≤ 8*(d+1)-1+B*d :=
  regular_drops_at (b d hd) a h x

theorem uniform_radius (h : ∃ B, 1 ≤ B ∧ LinearBound B) :
    ∃ C : ℝ, 0 < C ∧ ∀ d m : ℕ, 1 ≤ d → 1 ≤ m →
      ∀ (X : Set (E d)) (R ρ : ℝ), Data X R → C*(m:ℝ)*(d:ℝ)*R ≤ ρ →
      Few X ρ m → Conclusion X ρ m := by
  obtain ⟨B,hb,b⟩ := h
  exact ⟨K B, by unfold K; positivity,fun _ _ hd hm _ _ _ a big f => radius b hb hd hm a big f⟩

end Delone
