import Delone.Packing
import Delone.Window
import Delone.Enumeration

noncomputable section
namespace Delone

def prescribed (d m : ℕ) (U : ℝ) :=
  2*(m:ℝ)*U + 16*((m:ℝ)*d+1)*U + 2*(((5*m*d^2 + m : ℕ):ℝ))*U

theorem prescribed_eq (d m : ℕ) (U : ℝ) :
    prescribed d m U = reach m U + H m (5*d) d U := by
  unfold prescribed reach H step L q
  push_cast
  ring

theorem passes_restrict {d m i : ℕ} {X : Set (E d)} {U w : ℝ} {o : E d}
    (le : query m U (grid U i) ≤ w) :
    passes (patch X w o) o m U i ↔ passes X o m U i := by
  unfold passes
  rw [patch_visible (by rw [dist_self,zero_add]; exact le : dist o o + query m U (grid U i) ≤ w)]

/-- Single observation with an explicit reach. Only smaller concentric subwindows are used. -/
theorem prescribed_window {d m : ℕ} {X : Set (E d)} {R U : ℝ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (a : Data X R) (up : R ≤ U)
    (h : OrbitLimit X m) (o : X) :
    let W := patch X (prescribed d m U) o
    W.Finite ∧ ∃ n : ℕ, query m U (grid U n) ≤ prescribed d m U ∧
      passes W o m U n ∧ (∀ i < n, ¬passes W o m U i) ∧
      Recovers X (patch W (query m U (grid U n)) o) o m U (grid U n) := by
  have b : DegreeBound d (5*d) := fun V _ sep => packed_cap V sep
  obtain ⟨n,ok,first,reachLe,_⟩ := stop b (by omega) hd hm a up h o
  rw [← prescribed_eq] at reachLe
  have A := a.enlarge up
  refine ⟨a.patch_finite _ _, n,reachLe,(passes_restrict reachLe).mpr ok,?_,?_⟩
  · intro i hi t
    have le : query m U (grid U i) ≤ prescribed d m U := by
      apply le_trans _ reachLe
      unfold query
      linarith [grid_mono A.positive hi.le]
    exact first i hi ((passes_restrict le).mp t)
  · rw [patch_visible (by rw [dist_self,zero_add]; exact reachLe : dist (o:E d) o + query m U (grid U n) ≤ prescribed d m U)]
    exact recover A h hm o (grid_lower A.positive _) ok

end Delone
