import Delone.Blocks

/-! The infimum over the multiples of R at which one type of patch forces regularity. -/
noncomputable section
namespace Delone
variable {d : ℕ}

/-- Least closed covering bound. The recognition implication itself uses any upper bound. -/
def Exact (X : Set (E d)) (R : ℝ) :=
  Data X R ∧ ∀ t : ℝ, (∀ z : E d, ∃ x : X, dist z x ≤ t) → R ≤ t

def scales (d : ℕ) := {s : ℝ | 0 < s ∧ ∀ X : Set (E d), ∀ R : ℝ,
  Exact X R → (∀ x y : X, Rel X (s*R) x y) → Regular X}

def regularityRadius (d : ℕ) := sInf (scales d)

/-- Nonregular sets with one type of patch below the radius 2dR. Proved in `Sharp`. The set can
vary with the scale. -/
def LowerExamples (d : ℕ) := ∀ ε : ℝ, 0 < ε → ε < 2*(d:ℝ) →
  ∃ (X : Set (E d)) (R : ℝ), Exact X R ∧
    (∀ x y : X, Rel X ((2*(d:ℝ)-ε)*R) x y) ∧ ¬Regular X

theorem scale_lower (ex : LowerExamples d) : 2*(d:ℝ) ∈ lowerBounds (scales d) := by
  rintro s ⟨p,h⟩
  by_contra! lt
  obtain ⟨X,R,a,hx,b⟩ := ex (2*(d:ℝ)-s) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hx
  exact b (h X R a hx)

theorem scale_upper {B : ℕ} (b : DegreeBound d B) (hb : 1 ≤ B) (hd : 1 ≤ d) :
    K B * (d:ℝ) ∈ scales d := by
  refine ⟨by unfold K; positivity, fun _ _ a => ?_⟩
  exact transitivity_at b hb hd a.1 le_rfl

/-- The lower bound for the optimal multiplier. The packing bound shows that some multiplier
works, so the infimum is not taken over the empty set. -/
theorem lower_order (hd : 1 ≤ d) (ex : LowerExamples d) : 2*(d:ℝ) ≤ regularityRadius d :=
  le_csInf ⟨_,scale_upper packed_degree (by omega) hd⟩ (scale_lower ex)

theorem order_of_examples (green : GreenAlternating) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → LowerExamples d →
      2*(d:ℝ) ≤ regularityRadius d ∧ regularityRadius d ≤ C*d := by
  obtain ⟨B,hb,b⟩ := linear_bound green
  refine ⟨K B,by unfold K; positivity,fun d hd ex => ?_⟩
  have mem := scale_upper (b d hd) hb hd
  exact ⟨le_csInf ⟨_,mem⟩ (scale_lower ex),csInf_le ⟨_,scale_lower ex⟩ mem⟩

end Delone
