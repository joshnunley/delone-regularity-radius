import Delone.Blocks

/-! Infimum convention and the precise independent sharpness input. -/
noncomputable section
namespace Delone
variable {d : ℕ}

/-- Least closed covering bound. The recognition implication itself uses any upper bound. -/
def Exact (X : Set (E d)) (R : ℝ) :=
  Data X R ∧ ∀ t : ℝ, (∀ z : E d, ∃ x : X, dist z x ≤ t) → R ≤ t

def scales (d : ℕ) := {s : ℝ | 0 < s ∧ ∀ X : Set (E d), ∀ R : ℝ,
  Exact X R → (∀ x y : X, Rel X (s*R) x y) → Regular X}

def regularityRadius (d : ℕ) := sInf (scales d)

/-- Separate literature input. The example and its spacing can vary with the scale. -/
def LowerExamples (d : ℕ) := ∀ ε : ℝ, 0 < ε → ε < 2*(d:ℝ) →
  ∃ (X : Set (E d)) (R : ℝ), Exact X R ∧
    (∀ x y : X, Rel X ((2*(d:ℝ)-ε)*R) x y) ∧ ¬Regular X

theorem scale_lower (ex : LowerExamples d) : 2*(d:ℝ) ∈ lowerBounds (scales d) := by
  rintro s ⟨p,h⟩
  by_contra! lt
  obtain ⟨X,R,a,hx,b⟩ := ex (2*(d:ℝ)-s) (by linarith) (by linarith)
  rw [sub_sub_cancel] at hx
  exact b (h X R a hx)

theorem scale_upper {B : ℕ} (b : LinearBound B) (hb : 1 ≤ B) (hd : 1 ≤ d) :
    K B * (d:ℝ) ∈ scales d := by
  refine ⟨by unfold K; positivity, fun _ _ a => ?_⟩
  exact transitivity b hb hd a.1 le_rfl

theorem order (perm : PermutationBound) (rep : RepresentationInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → LowerExamples d →
      2*(d:ℝ) ≤ regularityRadius d ∧ regularityRadius d ≤ C*d := by
  obtain ⟨B,hb,b⟩ := linear_bound perm rep
  refine ⟨K B,by unfold K; positivity,fun d hd ex => ?_⟩
  have mem := scale_upper b hb hd
  exact ⟨le_csInf ⟨_,mem⟩ (scale_lower ex),csInf_le ⟨_,scale_lower ex⟩ mem⟩

end Delone
