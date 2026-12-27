import Delone.Count
import Delone.Radii

/-! Work with all actual sites. Only the quotient of the site set is finite. -/
noncomputable section
namespace Delone
variable {d m : ℕ} {X : Set (E d)} {R t u ρ : ℝ}

abbrev Classes (X : Set (E d)) (t : ℝ) := Quotient (types X t)
def number (X : Set (E d)) (t : ℝ) := Nat.card (Classes X t)
def Few (X : Set (E d)) (t : ℝ) (m : ℕ) :=
  Finite (Classes X t) ∧ number X t ≤ m

def restrict (X : Set (E d)) (h : t ≤ u) : Classes X u → Classes X t :=
  Quotient.map id (by rintro a b ⟨g,hg⟩; exact ⟨g,hg.cut h⟩)

theorem onto (X : Set (E d)) (h : t ≤ u) : Function.Surjective (restrict X h) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ x => exact ⟨Quotient.mk _ x,rfl⟩

theorem Few.cut (a : Few X u m) (h : t ≤ u) : Few X t m := by
  let := a.1
  exact ⟨Finite.of_surjective _ (onto X h),
    (Nat.card_le_card_of_surjective _ (onto X h)).trans a.2⟩

theorem Few.refine (a : Few X u m) (h : t ≤ u) :
    number X t ≤ number X u ∧ (types X t ≠ types X u → number X t < number X u) := by
  let := a.1
  let := (a.cut h).1
  refine ⟨Nat.card_le_card_of_surjective _ (onto X h), fun ne => ?_⟩
  have ni : ¬Function.Injective (restrict X h) := by
    intro inj
    apply ne
    apply Setoid.ext
    intro x y
    constructor
    · intro r
      apply Quotient.exact
      apply inj
      exact Quotient.sound (s := types X t) r
    · rintro ⟨g,hg⟩
      exact ⟨g,hg.cut h⟩
  let := Fintype.ofFinite (Classes X u)
  let := Fintype.ofFinite (Classes X t)
  simpa only [number, Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective _ (onto X h) ni

theorem Few.positive (a : Few X t m) (h : Data X R) : 0 < number X t := by
  obtain ⟨x,_⟩ := h.cover 0
  let := a.1
  let : Nonempty (Classes X t) := ⟨Quotient.mk _ x⟩
  exact Nat.card_pos

structure Reps (X : Set (E d)) (t : ℝ) (p : ℕ) where
  site : Fin p → X
  cover : ∀ x : X, ∃ a, Rel X t (site a) x
  unique : ∀ a b, Rel X t (site a) (site b) → a = b

def Few.reps (a : Few X t m) : Reps X t (number X t) := by
  letI := a.1
  let e := Finite.equivFin (Classes X t)
  refine ⟨fun b => (e.symm b).out, fun x => ⟨e (Quotient.mk _ x), ?_⟩, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (types X t) x))
  · intro i j hij
    apply e.symm.injective
    have h := Quotient.sound (s := types X t) hij
    simpa only [Quotient.out_eq] using h

theorem type_cost {n : ℕ} (a : Few X (step t R n) m) (h : Data X R) :
    cost (fun i => types X (step t R i)) n < m := by
  have b := step_mono h.positive t
  have c := cost_inc (fun i => types X (step t R i)) (fun i => number X (step t R i)) n
    (fun i hi => (a.cut (b hi)).refine (b (Nat.le_succ i)))
  have e := (a.cut (b (Nat.zero_le n))).positive h
  have f := a.2
  omega

end Delone
