import Delone.Sharp
import Delone.Strict
import Delone.Window

/-! The numbered results of the paper with one absolute integer B. The only hypothesis is
Green's published theorem on large primitive unitary groups, and the lower bounds do not
use it. -/
noncomputable section
namespace Delone
variable {d : ℕ}

/-- The numbers of radii at which the pointed symmetry group of a regular set shrinks. -/
def dropCounts (d : ℕ) := {k : ℕ | ∃ (X : Set (E d)) (R : ℝ) (x : X),
  Exact X R ∧ Regular X ∧ k = (drops (tower X R x)).ncard}

/-- The maximal drop of regular sets in dimension d. -/
def maxDrops (d : ℕ) := sSup (dropCounts d)

theorem dropCounts_le {B : ℕ} (b : DegreeBound d B) :
    ∀ k ∈ dropCounts d, k ≤ 8*(d+1)-1+B*d := by
  rintro _ ⟨X,R,x,a,reg,rfl⟩
  exact (regular_drops_at b a.1 reg x).2

theorem maxDrops_le {B : ℕ} (b : DegreeBound d B) : maxDrops d ≤ 8*(d+1)-1+B*d :=
  csSup_le' (dropCounts_le b)

/-- The supremum is over a bounded set in every dimension, so the lower bound for the
maximal drop needs no input. -/
theorem maxDrops_lower (hd : 2 ≤ d) : d-2 ≤ maxDrops d := by
  obtain ⟨X,R,a,reg,h⟩ := lower_drops hd
  obtain ⟨x,_⟩ := a.1.cover 0
  exact (h x).2.trans (le_csSup ⟨_,dropCounts_le packed_degree⟩ ⟨X,R,x,a,reg,rfl⟩)

theorem main_results (green : GreenAlternating) : ∃ B : ℕ, 1 ≤ B ∧ LinearBound B ∧
    -- linear recognition radius
    (∀ d m : ℕ, 1 ≤ d → 1 ≤ m → ∀ (X : Set (E d)) (R ρ : ℝ), Data X R →
      K B * (m:ℝ) * (d:ℝ) * R ≤ ρ → Few X ρ m → Conclusion X ρ m) ∧
    -- the order of the optimal multiplier for one type
    (∀ d : ℕ, 1 ≤ d → 2*(d:ℝ) ≤ regularityRadius d ∧ regularityRadius d ≤ K B * d) ∧
    -- the maximal drop of regular sets
    (∀ d : ℕ, 2 ≤ d → d-2 ≤ maxDrops d) ∧
    (∀ d : ℕ, 1 ≤ d → maxDrops d ≤ 8*(d+1)-1+B*d) ∧
    -- reconstruction from one expanding window
    (∀ d m : ℕ, 1 ≤ d → 1 ≤ m → ∀ (X : Set (E d)) (R U : ℝ), Data X R → R ≤ U →
      OrbitLimit X m → ∀ o : X, ∃ n : ℕ, passes X o m U n ∧ (∀ i < n, ¬passes X o m U i) ∧
        query m U (grid U n) ≤ reach m U + H m B d U ∧
        reach m U + H m B d U ≤ (36+2*(B:ℝ))*(m:ℝ)*(d:ℝ)*U ∧
        Recovers X (patch X (query m U (grid U n)) o) o m U (grid U n)) := by
  obtain ⟨B,hb,b⟩ := linear_bound green
  exact ⟨B,hb,b,fun _ _ hd hm _ _ _ => radius b hb hd hm,
    fun d hd => ⟨radius_lower hd,csInf_le ⟨_,scale_lower (lower_examples hd)⟩
      (scale_upper (b d hd) hb hd)⟩,
    fun _ hd => maxDrops_lower hd,fun d hd => maxDrops_le (b d hd),
    fun _ _ hd hm _ _ _ a up h o => window b hb hd hm a up h o⟩

end Delone
