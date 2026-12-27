import Delone.Radius

/-! Locate an orbit transversal without knowing any symmetries. -/
noncomputable section
namespace Delone

def OrbitLimit {d : ℕ} (X : Set (E d)) (m : ℕ) :=
  Finite (Quotient (orbits X)) ∧ Nat.card (Quotient (orbits X)) ≤ m

variable {d m : ℕ} {X : Set (E d)} {R U : ℝ}

theorem Data.enlarge (a : Data X R) (h : R ≤ U) : Data X U := by
  refine ⟨a.positive.trans_le h,fun z => ?_,a.spacing⟩
  obtain ⟨x,e⟩ := a.cover z
  exact ⟨x,e.trans h⟩

theorem OrbitLimit.few (b : OrbitLimit X m) (t : ℝ) : Few X t m := by
  let := b.1
  let f : Quotient (orbits X) → Classes X t := Quotient.map id (by
    rintro x y ⟨g,hg,s⟩
    exact ⟨g,s.localMatch hg t⟩)
  have k : Function.Surjective f := by
    intro u
    induction u using Quotient.inductionOn with
    | _ x => exact ⟨Quotient.mk _ x,rfl⟩
  exact ⟨Finite.of_surjective _ k, (Nat.card_le_card_of_surjective _ k).trans b.2⟩

def orbit {X : Set (E d)} (x : X) := Quotient.mk (orbits X) x
def seen (o : X) (U : ℝ) (i : ℕ) := orbit '' near X o (reach i U)

theorem seen_full (a : Data X U) (o : X) (i : ℕ) (e : seen o U (i+1) ⊆ seen o U i) :
    seen o U i = Set.univ := by
  have base : orbit o ∈ seen o U i := by
    refine ⟨o,?_,rfl⟩
    change dist (o:E d) o ≤ 2*(i:ℝ)*U
    rw [dist_self]
    exact mul_nonneg (by positivity) a.positive.le
  have all (x : X) : orbit x ∈ seen o U i := by
    apply a.joined (fun v => orbit v ∈ seen o U i) _ o x base
    rintro u v h ⟨y,hy,he⟩
    obtain ⟨g,hg,s⟩ := Quotient.exact he
    have kv : g⁻¹ v ∈ X := by
      have b := (s.localMatch hg (2*U)).inv
      exact (b.mem _ h).mp v.property
    apply e
    refine ⟨⟨_,kv⟩,?_, Quotient.sound (s := orbits X) ⟨g,g.apply_symm_apply v,s⟩⟩
    change dist (g⁻¹ v) o ≤ reach (i+1) U
    rw [reach_next, add_comm]
    exact (dist_triangle _ (y:E d) _).trans
      (add_le_add (((s.localMatch hg (2*U)).inv.rad _).trans_le h) hy)
  apply Set.eq_univ_of_forall
  intro q
  exact q.out_eq ▸ all q.out

theorem locate (a : Data X U) (b : OrbitLimit X m) (o : X) :
    ∀ x : X, ∃ y ∈ near X o (reach (m-1) U), (orbits X).r y x := by
  let := b.1
  have full : seen o U (m-1) = Set.univ := by
    by_contra bad
    have mono : Monotone (seen o U) := by
      intro i j e
      apply Set.image_mono
      exact fun _ hz => le_trans hz (reach_mono a.positive e)
    have strict (i : ℕ) (hi : i < m-1) : seen o U i ⊂ seen o U (i+1) := by
      refine ⟨mono (Nat.le_succ _),fun h => bad (Set.eq_univ_of_univ_subset ?_)⟩
      rw [← seen_full a o i h]
      exact mono hi.le
    have size (i : ℕ) (hi : i ≤ m-1) : i < (seen o U i).ncard := by
      induction i with
      | zero =>
        exact (Set.ncard_pos (by toFinite_tac)).mpr ⟨orbit o,o,show dist (o:E d) o ≤ reach 0 U by simp [reach],rfl⟩
      | succ i ih =>
        have s := Set.ncard_lt_ncard (strict i hi)
        specialize ih (by omega)
        omega
    apply bad
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ]
    exact b.2.trans (by have := size (m-1) le_rfl; omega)
  intro x
  obtain ⟨y,hy,e⟩ := (show orbit x ∈ seen o U (m-1) by rw [full]; trivial)
  exact ⟨y,hy,Quotient.exact e⟩

end Delone
