import Delone.Prescribed

/-! Small boundary cases and counterexamples to tempting shortcuts. -/
noncomputable section
namespace Delone.Controls

theorem endpoints (R : ℝ) :
    q 1 1 1 = 2 ∧ H 1 1 1 R = K 1 * R ∧ leadIn 1 = 15 ∧ grid R 15 = 32*R := by
  norm_num [q,H,step,K,L,leadIn,grid]
  ring

theorem tangent {d : ℕ} {X : Set (E d)} {x y z : E d} {U t : ℝ} {g : Motion d}
    (e : dist z x = 2*U) (m : Match X X (t+2*U) x y g) :
    Match X X t z (g z) g := m.shift (by linarith)

/-- Two classes, two representatives, one drop each. -/
def split (i : ℕ) : Setoid (Fin 2) := if i = 0 then ⊤ else ⊥
def series (i : ℕ) (r : Fin 2) : Subgroup ℤˣ := if i ≤ r.val+1 then ⊤ else ⊥
def pair (i : ℕ) := (split i,series i)

theorem decreasing (r : Fin 2) : Antitone (fun i => series i r) := by
  intro i j h
  simp only [series]
  split <;> split <;> first | exact le_rfl | exact bot_le | exact le_top | omega

theorem type_only : split 0 ≠ split 1 ∧ series 0 = series 1 := by
  constructor
  · intro e
    have k : (split 0).r 0 1 := trivial
    rw [e] at k
    exact (by decide : (0:Fin 2) ≠ 1) k
  · funext r
    simp [series]

theorem missed_last : (∀ i < q 2 1 1 - 1, pair i ≠ pair (i+1)) ∧ pair 3 = pair 4 := by
  let : Nontrivial ℤˣ := ⟨-1,1,by decide⟩
  constructor
  · intro i hi h
    change i < 3 at hi
    have alts : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases alts with rfl|rfl|rfl
    · exact type_only.1 (congrArg Prod.fst h)
    · have := congrFun (congrArg Prod.snd h) (0:Fin 2)
      simp [pair,series] at this
    · have := congrFun (congrArg Prod.snd h) (1:Fin 2)
      simp [pair,series] at this
  · apply Prod.ext
    · rfl
    · funext r
      change series 3 r = series 4 r
      have a : ¬3 ≤ r.val+1 := by omega
      have b : ¬4 ≤ r.val+1 := by omega
      simp [series,a,b]

/-- Equal cardinality of unrelated subgroups does not identify them. -/
theorem unrelated :
    ∃ A B : Subgroup (ℤˣ × ℤˣ), Nat.card A = Nat.card B ∧ ¬A ≤ B ∧ ¬B ≤ A := by
  let A := (MonoidHom.fst ℤˣ ℤˣ).ker
  let B := (MonoidHom.snd ℤˣ ℤˣ).ker
  let e : A ≃ B :=
    { toFun := fun x => ⟨x.val.swap,x.property⟩
      invFun := fun x => ⟨x.val.swap,x.property⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  have ne : (-1:ℤˣ) ≠ 1 := by decide
  exact ⟨A,B,Nat.card_congr e, fun h => ne (h (show ((1,-1):ℤˣ × ℤˣ) ∈ A from rfl)),
    fun h => ne (h (show ((-1,1):ℤˣ × ℤˣ) ∈ B from rfl))⟩

def labels (p : Fin 2 × Fin 2) : Fin 64 × Fin 64 :=
  (⟨p.1.val,by omega⟩,⟨p.2.val,by omega⟩)

theorem joint_only : Function.Injective labels ∧
    ¬Function.Injective (Prod.fst ∘ labels) ∧ ¬Function.Injective (Prod.snd ∘ labels) := by
  refine ⟨fun a b e => ?_,fun h => ?_,fun h => ?_⟩
  · exact Prod.ext (Fin.ext (congrArg (fun p => p.1.val) e)) (Fin.ext (congrArg (fun p => p.2.val) e))
  · exact (by decide : (0,0) ≠ ((0,1):Fin 2 × Fin 2)) (h rfl)
  · exact (by decide : (0,0) ≠ ((1,0):Fin 2 × Fin 2)) (h rfl)

end Delone.Controls
