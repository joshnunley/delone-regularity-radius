import Delone.Controls

/-! One actual Delone set, with a tight cover and observable reconstruction. -/
noncomputable section
namespace Delone.Controls

def point (r : ℝ) : E 1 := EuclideanSpace.single 0 r

@[simp] theorem coordinate (r : ℝ) : point r 0 = r := by simp [point]

@[simp] theorem point_at (x : E 1) : point (x 0) = x := by
  ext i
  rw [Subsingleton.elim i 0]
  exact coordinate _

theorem line_ext {x y : E 1} (h : x 0 = y 0) : x = y :=
  (point_at x).symm.trans ((congrArg point h).trans (point_at y))

theorem line_dist (x y : E 1) : dist x y = |x 0 - y 0| := by
  rw [dist_eq_norm, ← point_at (x-y)]
  exact (PiLp.norm_single 2 (fun _ : Fin 1 => ℝ) 0 ((x-y) 0)).trans (Real.norm_eq_abs _)

def integers : Set (E 1) := {x | ∃ k : ℤ, x 0 = k}
def origin : integers := ⟨0,0,by simp⟩

theorem lattice : Data integers (1/2) := by
  refine ⟨by norm_num, ?_, 1, one_pos, ?_⟩
  · intro z
    let k := ⌊z 0 + 1/2⌋
    refine ⟨⟨point k,k,coordinate _⟩,?_⟩
    rw [line_dist, coordinate, abs_le]
    unfold k
    constructor <;> linarith [Int.floor_le (z 0+1/2),Int.lt_floor_add_one (z 0+1/2)]
  · intro x y e
    obtain ⟨m,hm⟩ := x.property
    obtain ⟨n,hn⟩ := y.property
    rw [line_dist,hm,hn,abs_lt] at e
    have a : m < n+1 := by exact_mod_cast (by linarith : (m:ℝ) < n+1)
    have b : n < m+1 := by exact_mod_cast (by linarith : (n:ℝ) < m+1)
    apply Subtype.ext
    apply line_ext
    rw [hm,hn,show m = n by omega]

theorem translates : Regular integers := by
  intro x y
  let g := AffineIsometryEquiv.constVAdd ℝ (E 1) ((y:E 1)-x)
  obtain ⟨m,hm⟩ := x.property
  obtain ⟨n,hn⟩ := y.property
  have a (z : E 1) : g z 0 = n - (m:ℝ) + z 0 := by
    change (y.val 0 - x.val 0) + z 0 = _
    rw [hm,hn]
  refine ⟨g,sub_add_cancel _ _,Set.ext fun z => ?_⟩
  obtain ⟨v,rfl⟩ := g.surjective z
  rw [g.injective.mem_set_image]
  constructor
  · rintro ⟨k,e⟩
    exact ⟨n-m+k,by rw [a,e]; push_cast; rfl⟩
  · rintro ⟨k,e⟩
    rw [a] at e
    exact ⟨k-n+m,by push_cast; linarith⟩

theorem lattice_window :
    let W := patch integers 23 origin
    ∃ n : ℕ, passes W origin 1 (1/2) n ∧
      Recovers integers (patch W (query 1 (1/2) (grid (1/2) n)) origin)
        origin 1 (1/2) (grid (1/2) n) := by
  let f := fun _ : Unit => orbit origin
  have sur : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨(),Quotient.sound (translates origin x)⟩
  have b : OrbitLimit integers 1 :=
    ⟨Finite.of_surjective f sur,by simpa using Nat.card_le_card_of_surjective f sur⟩
  have u := prescribed_window le_rfl le_rfl lattice le_rfl b origin
  rw [show prescribed 1 1 (1/2) = 23 by norm_num [prescribed]] at u
  obtain ⟨_,n,_,e,_,k⟩ := u
  exact ⟨n,e,k⟩

theorem forward_fails :
    let X : Set (E 1) := {0}
    let Y : Set (E 1) := {0,point 1}
    patch X 1 0 ⊆ patch Y 1 0 ∧ ¬Match X Y 1 0 0 1 := by
  refine ⟨fun z h => ⟨Or.inl h.1,h.2⟩,fun k => ?_⟩
  have e := (k.mem (point 1) (by rw [line_dist]; simp)).mpr (Or.inr rfl)
  have b := congrArg (fun x : E 1 => x 0) (show point 1 = 0 from e)
  simp at b

end Delone.Controls
