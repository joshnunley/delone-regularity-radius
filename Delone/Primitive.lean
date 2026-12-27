import Delone.Growth
import Delone.Core

/-! Inputs from primitive complex representations, stated on the actual quotient groups. -/
noncomputable section
namespace Delone

def PermutationBound := ∀ n : ℕ, 0 < n → Short (Equiv.Perm (Fin n)) (2*n)

def HasJordan (P : Type) [Group P] (j : ℕ) :=
  ∃ A : Subgroup P, A.Normal ∧ AbelianPart A ∧ A.index ≤ j

def AlternatingCase {P Q : Type} [Group P] [Group Q]
    (q : P →* Q) (b c : ℕ) (j : ℕ → ℕ) :=
  ∃ n a r : ℕ, 15 < n ∧ a*r = b ∧
    Nonempty ((Fin (n/3) → Fin 3) ↪ (Fin a → Fin 3)) ∧
    (b:ℝ) ≤ c*(n:ℝ)*(Real.log b)^4 ∧
    ∃ (N D : Subgroup P) (φ : Q →* Equiv.Perm (Fin n)),
      D.Normal ∧ (∀ u ∈ N, ∀ x ∈ D, Commute u x) ∧ (N ⊔ D).index ≤ 2 ∧
      φ.ker ≤ (q.domRestrict D).range ∧ HasJordan D (j r)

def PrimitiveData (j : ℕ → ℕ) (c T b : ℕ) (Q : Type) [Group Q] :=
  ∃ (P : Type) (_ : Group P) (_ : Finite P) (q : P →* Q),
    Function.Surjective q ∧ Scalars q ∧
    ((b ≤ T ∧ HasJordan P (j b)) ∨
     (2 ≤ b ∧ (Nat.card Q : ℝ) ≤ Real.exp (b/Real.log b)) ∨ AlternatingCase q b c j)

variable {P Q : Type} [Group P] [Group Q] {b c T k e : ℕ} {j : ℕ → ℕ}

theorem jordan_quotient [Finite P] (q : P →* Q) (onto : Function.Surjective q)
    (scalar : Scalars q) (h : HasJordan P b) : Nat.card Q ≤ b := by
  obtain ⟨A,n,a,le⟩ := h
  have t := Subgroup.relIndex_le_of_le_left (L := ⊤) (scalar A n a)
    (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
  rw [Subgroup.relIndex_top_right,Subgroup.relIndex_top_right, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr onto,Subgroup.card_top] at t
  exact t.trans le

theorem large_short [Finite P] [Finite Q] (q : P →* Q) (scalar : Scalars q)
    (perm : PermutationBound) (costJ : ∀ r, 1 ≤ r → j r ≤ 2^(k*r^2))
    (pb : 1 ≤ b) (h : AlternatingCase q b c j) :
    Short Q ((10+2*k*factor c)*b) := by
  obtain ⟨n,a,r,pn,ar,⟨code⟩,green,N,D,φ,normal,com,two,le,A,an,ab,idx⟩ := h
  have pr : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; simp at ar; omega)
  have size := digit_bound code
  have m := multiplicity pb (by omega) ar size green
  have u := central_index q scalar N D com two A ab idx
  have card : Nat.card φ.ker ≤ 2^(2*k*factor c*b) := by
    apply (Subgroup.card_le_of_le le).trans
    apply u.trans
    apply le_trans (Nat.pow_le_pow_left (costJ r pr) 2)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.mul_le_mul_left (2*k) m]
  have v : Short Q (2*n + 2*k*factor c*b) :=
    extend_short φ (perm n (by omega)) (cap_card card)
  apply Cap.cut v le_rfl
  have a_le_b : a ≤ b := ar ▸ Nat.le_mul_of_pos_right a pr
  rw [add_mul]
  omega

theorem primitive_linear (perm : PermutationBound) (hj : JordanSize j) (c T : ℕ) :
    ∃ C : ℕ, ∀ (Q : Type) [Group Q] (b : ℕ), 1 ≤ b →
      PrimitiveData j c T b Q → Short Q (C*b) := by
  obtain ⟨k,costJ⟩ := jordan_cost hj
  obtain ⟨e,costE⟩ := exp_cost
  refine ⟨k*T+e+(10+2*k*factor c),fun Q _ b pb h => ?_⟩
  obtain ⟨P,_,_,q,onto,scalar,choice⟩ := h
  let := Finite.of_surjective q onto
  rcases choice with ⟨bt,jd⟩|⟨ge,size⟩|large
  · apply short_card
    apply le_trans ((jordan_quotient q onto scalar jd).trans (costJ b pb))
    apply Nat.pow_le_pow_right (by decide)
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left k bt).trans (by omega))
  · have val := size.trans (costE _ ge)
    have a : Nat.card Q ≤ 2^(e*b) := by exact_mod_cast val
    exact Cap.cut (short_card a) le_rfl (Nat.mul_le_mul_right _ (by omega))
  · exact Cap.cut (large_short q scalar perm costJ pb large) le_rfl
      (Nat.mul_le_mul_right _ (by omega))

end Delone
