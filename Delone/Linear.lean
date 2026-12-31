import Delone.Split
import Delone.Pairs
import Delone.Cycles

/-! Subgroup chains of the symmetric group have linear length.
The proof is elementary and does not use the classification of finite simple groups. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset

/-- The bound carried through the induction. -/
def goal (c n : ℕ) : ℕ := c*(n-1)-1

section classes
variable {K X : Type*} [Group K] [Finite K] [Fintype X] [MulAction K X] {c : ℕ}

theorem fiber_card (r : Setoid X) (x : X) :
    Fintype.card {y : X // Quotient.mk r y = Quotient.mk r x} = (univ.filter (r x)).card := by
  rw [Fintype.card_subtype]
  apply congrArg card
  ext y
  simp only [mem_filter, mem_univ, true_and]
  rw [Quotient.eq]
  exact ⟨fun s => r.symm s,fun s => r.symm s⟩

theorem short_fin {Y : Type*} [Fintype Y] {n b : ℕ} (e : Fintype.card Y = n)
    (h : Short (Equiv.Perm (Fin n)) b) : Short (Equiv.Perm Y) b :=
  equivalent_short (Equiv.permCongrHom (Fintype.equivFinOfCardEq e)) h

omit [Finite K] in
/-- An equal invariant partition saves more than the number of its classes. -/
theorem class_bound [FaithfulSMul K X] (r : Setoid X) {e m : ℕ}
    (inv : ∀ (h : K) (x y : X), r x y → r (h • x) (h • y)) (c2 : 2 ≤ c) (e2 : 2 ≤ e) (m2 : 2 ≤ m)
    (size : ∀ x, (univ.filter (r x)).card = e) (cm : Fintype.card (Quotient r) = m)
    (total : m*e = Fintype.card X)
    (ih : ∀ k < Fintype.card X, Short (Equiv.Perm (Fin k)) (goal c k)) :
    Short K (c*(Fintype.card X-1)-1-m) := by
  have mX : m < Fintype.card X := by
    rw [← total]; have := Nat.mul_le_mul_left m e2; omega
  have eX : e < Fintype.card X := by
    rw [← total]; have := Nat.mul_le_mul_right e m2; omega
  have h := short_classes (G := K) r inv (s := goal c m)
    (Cap.cut (short_fin cm (ih m mX)) le_top le_rfl) (fun _ => goal c e) (fun b => by
      induction b using Quotient.inductionOn with | _ x =>
      exact short_fin ((fiber_card r x).trans (size x)) (ih e eX))
  apply h.mono
  rw [sum_const, card_univ, cm, smul_eq_mul, ← total]
  unfold goal
  obtain ⟨m',rfl⟩ := Nat.exists_eq_add_of_le m2
  obtain ⟨e',rfl⟩ := Nat.exists_eq_add_of_le e2
  have a1 : 2+m'-1 = m'+1 := by omega
  have a2 : 2+e'-1 = e'+1 := by omega
  have a3 : (2+m')*(2+e')-1 = (2+m')*(e'+1)+(m'+1) := by
    have : (2+m')*(2+e') = (2+m')*(e'+1)+(m'+1)+1 := by ring
    omega
  have b1 : (2+m')*(c*(e'+1)) = c*((2+m')*(e'+1)) := by ring
  have b4 : (2+m')*(c*(e'+1)-1) = c*((2+m')*(e'+1)) - (2+m') := by
    rw [Nat.mul_sub, mul_one, b1]
  rw [a1, a2, a3, b4, mul_add c ((2+m')*(e'+1)) (m'+1)]
  have b2 : 2 ≤ c*(m'+1) := c2.trans (Nat.le_mul_of_pos_right _ (by omega))
  have b3 : 2+m' ≤ c*((2+m')*(e'+1)) := by
    rw [← b1]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  generalize c*((2+m')*(e'+1)) = u at *
  generalize c*(m'+1) = v at *
  omega

end classes

section stabilizer
variable {K γ : Type*} [Group K] [MulAction K γ]

theorem stabilizer_faithful [FaithfulSMul K γ] (x : γ) :
    FaithfulSMul (MulAction.stabilizer K x) (SubMulAction.ofStabilizer K x) := by
  constructor
  intro g h e
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := γ)
  intro y
  by_cases hy : y = x
  · rw [hy, MulAction.mem_stabilizer_iff.mp g.property, MulAction.mem_stabilizer_iff.mp h.property]
  · exact congrArg Subtype.val (e ⟨y,(SubMulAction.mem_ofStabilizer_iff K x).mpr hy⟩)

end stabilizer

/-- The primitive case, by induction on the degree of transitivity. -/
theorem primitive_short {c n L R T : ℕ} (hL : lg n ≤ L) (c2 : 2 ≤ c)
    (h1 : (Nat.sqrt (13*n)+1)*(2*L+1)*L ≤ T) (h2 : 8*R*(2*L+1)*L ≤ T)
    (h3 : c*(n-1) ≤ T+1+R)
    (ih : ∀ k < n, Short (Equiv.Perm (Fin k)) (goal c k)) (j : ℕ) :
    ∀ (K γ : Type) [Group K] [Finite K] [Fintype γ] [MulAction K γ] [FaithfulSMul K γ],
      MulAction.IsPreprimitive K γ → Fintype.card γ ≤ n →
      ¬MulAction.IsMultiplyPretransitive K γ (j+2) → Short K (j*L+T) := by
  have base (K γ : Type) [Group K] [Finite K] [Fintype γ] [MulAction K γ] [FaithfulSMul K γ]
      (prim : MulAction.IsPreprimitive K γ) (le : Fintype.card γ ≤ n)
      (nt : ¬MulAction.IsMultiplyPretransitive K γ 2) : Short K T := by
    obtain ⟨s,hs,hb⟩ := uniprimitive_base nt
    apply (short_base s fun g hg => FaithfulSMul.eq_of_smul_eq_smul (α := γ) fun x => by
      rw [hb g hg x, one_smul]).mono
    rw [Nat.card_eq_fintype_card]
    have l := (lg_mono le).trans hL
    refine (Nat.mul_le_mul (hs.trans (Nat.mul_le_mul (Nat.add_le_add_right
      (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 13 le)) 1) (by omega))) l).trans h1
  induction j with
  | zero =>
    intro K γ _ _ _ _ _ prim le nt
    rw [zero_mul, zero_add]
    exact base K γ prim le nt
  | succ j jh =>
    intro K γ _ _ _ _ _ prim le nt
    by_cases two : MulAction.IsMultiplyPretransitive K γ 2
    swap
    · exact (base K γ prim le two).mono (Nat.le_add_left _ _)
    obtain ⟨x⟩ : Nonempty γ := by
      by_contra e
      rw [not_nonempty_iff] at e
      exact nt ⟨fun a => (e.false (a ⟨0,by omega⟩)).elim⟩
    have faith := stabilizer_faithful (K := K) x
    have trans1 : MulAction.IsPretransitive (MulAction.stabilizer K x)
        (SubMulAction.ofStabilizer K x) :=
      MulAction.is_one_pretransitive_iff.mp
        ((SubMulAction.ofStabilizer.isMultiplyPretransitive (n := 1) (a := x)).mp two)
    have nt' : ¬MulAction.IsMultiplyPretransitive (MulAction.stabilizer K x)
        (SubMulAction.ofStabilizer K x) (j+2) := fun h =>
      nt ((SubMulAction.ofStabilizer.isMultiplyPretransitive (n := j+2) (a := x)).mpr h)
    have cd : Fintype.card (SubMulAction.ofStabilizer K x) + 1 = Fintype.card γ := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact SubMulAction.nat_card_ofStabilizer_add_one_eq K x
    have l : lg (Nat.card γ) ≤ L := by
      rw [Nat.card_eq_fintype_card]; exact (lg_mono le).trans hL
    have up : (j+1)*L+T = L + (j*L+T) := by ring
    by_cases pr : MulAction.IsPreprimitive (MulAction.stabilizer K x)
        (SubMulAction.ofStabilizer K x)
    · have := jh (MulAction.stabilizer K x) (SubMulAction.ofStabilizer K x) pr (by omega) nt'
      apply (short_stabilizer x this).mono
      omega
    obtain ⟨r,e,m,inv,e2,m2,size,cm,total⟩ := partition pr
    by_cases hm : R ≤ m
    · have := class_bound r inv c2 e2 m2 size cm total (fun k hk => ih k (by omega))
      apply (short_stabilizer x this).mono
      have : c*(Fintype.card (SubMulAction.ofStabilizer K x)-1) ≤ c*(n-1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · obtain ⟨s,hs,hb⟩ := (spread_local x r inv size).base two e2 m2 (by omega)
      apply (short_base s fun g hg => FaithfulSMul.eq_of_smul_eq_smul (α := γ) fun x => by
        rw [hb g hg x, one_smul]).mono
      have l' : lg (Fintype.card γ) ≤ L := (lg_mono le).trans hL
      have : s.card * lg (Nat.card γ) ≤ 8*R*(2*L+1)*L :=
        Nat.mul_le_mul (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega))) l
      omega

theorem square_power (s : ℕ) : (s+1)^2 ≤ 2^(s+2) := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    by_cases h : s ≤ 1
    · interval_cases s <;> norm_num
    · rw [pow_succ 2 (s+2)]
      nlinarith

theorem numbers {n : ℕ} (big : 121 ≤ lg n) : ∃ k J : ℕ,
    16*lg n < k*(k-1) ∧ 2^(k+1) = J+2 ∧ J+2 ≤ n ∧ J*lg n ≤ n ∧
      (Nat.sqrt (13*n)+1)*(2*lg n+1)*lg n ≤ 5*n ∧
      J*lg n + 8*(J*lg n+2)*(2*lg n+1)*lg n ≤ n := by
  let L := lg n
  let s := Nat.sqrt L
  have s1 : s*s ≤ L := Nat.sqrt_le L
  have s2 : L < (s+1)*(s+1) := Nat.lt_succ_sqrt L
  have s11 : 11 ≤ s := Nat.le_sqrt.mpr big
  have n1 : 1 < n := by
    by_contra h
    have : lg n = 0 := Nat.clog_of_right_le_one (by omega) 2
    omega
  have hn : 2^(s*s-1) ≤ n := by
    have := (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) n1).le
    exact (Nat.pow_le_pow_right (by decide) (by
      change _ ≤ (lg n).pred
      rw [Nat.pred_eq_sub_one]; exact Nat.sub_le_sub_right s1 1)).trans this
  have ss : 11*s ≤ s*s := Nat.mul_le_mul_right s s11
  have hL : L ≤ 2^(s+2) := by have := square_power s; rw [sq] at this; omega
  have hL2 : 2*L+1 ≤ 2^(s+4) := by
    have : 2^(s+4) = 4*2^(s+2) := by ring
    have : 0 < 2^(s+2) := by positivity
    omega
  have pw : 2^(4*s+5+1) = 64*2^(4*s) := by ring
  have p1 : 1 ≤ 2^(4*s) := Nat.one_le_two_pow
  refine ⟨4*s+5,2^(4*s+5+1)-2,?_,by omega,?_,?_,?_,?_⟩
  · change 16*L < _
    have : 4*s+5-1 = 4*s+4 := by omega
    rw [this]
    nlinarith
  · have : 2^(4*s+5+1) ≤ 2^(s*s-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · change _*L ≤ n
    calc (2^(4*s+5+1)-2)*L ≤ 2^(4*s+6)*2^(s+2) := Nat.mul_le_mul (Nat.sub_le _ _) hL
      _ = 2^(5*s+8) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2^(s*s-1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := hn
  · change (_+1)*(2*L+1)*L ≤ _
    let z := Nat.sqrt (13*n)
    let e := 2^(2*s+6)
    have z1 : z*z ≤ 13*n := Nat.sqrt_le _
    have e1 : e*e ≤ n := by
      calc e*e = 2^(4*s+12) := by change 2^(2*s+6)*2^(2*s+6) = _; rw [← pow_add]; congr 1; ring
        _ ≤ 2^(s*s-1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ n := hn
    have e0 : 1 ≤ e := Nat.one_le_two_pow
    have e2 : e ≤ n := (Nat.le_mul_self e).trans e1
    have ze : z*e ≤ 4*n := by
      by_contra! bad
      have b1 := Nat.mul_self_lt_mul_self bad
      have b2 := Nat.mul_le_mul z1 e1
      nlinarith
    have : (z+1)*(2*L+1)*L ≤ (z+1)*e := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      calc (2*L+1)*L ≤ 2^(s+4)*2^(s+2) := Nat.mul_le_mul hL2 hL
        _ = e := by change _ = 2^(2*s+6); rw [← pow_add]; congr 1; ring
    refine this.trans ?_
    rw [add_mul, one_mul]
    omega
  · change _*L + 8*(_*L+2)*(2*L+1)*L ≤ n
    let J := 2^(4*s+5+1)-2
    change J*L + 8*(J*L+2)*(2*L+1)*L ≤ n
    have j1 : J*L+2 ≤ 2^(5*s+8) := by
      have : (J+2)*L ≤ 2^(4*s+6)*2^(s+2) := Nat.mul_le_mul (by
        exact (Nat.sub_add_cancel (by rw [pw]; omega)).le) hL
      rw [← pow_add, show 4*s+6+(s+2) = 5*s+8 by ring, add_mul] at this
      omega
    have big2 : 8*(J*L+2)*(2*L+1)*L ≤ 2^(7*s+17) := by
      calc 8*(J*L+2)*(2*L+1)*L ≤ 2^3*2^(5*s+8)*2^(s+4)*2^(s+2) := by
            apply Nat.mul_le_mul _ hL
            apply Nat.mul_le_mul _ hL2
            exact Nat.mul_le_mul_left 8 j1
        _ = 2^(7*s+17) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have h5 : 2^(5*s+8) ≤ 2^(7*s+17) := Nat.pow_le_pow_right (by decide) (by omega)
    have h6 : 2^(7*s+18) ≤ 2^(s*s-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h7 : 2^(7*s+18) = 2*2^(7*s+17) := by ring
    omega

theorem proper_cap {n : ℕ} (big : 121 ≤ lg n)
    (ih : ∀ k < n, Short (Equiv.Perm (Fin k)) (goal 300 k))
    (G : Subgroup (Equiv.Perm (Fin n))) (na : ¬alternatingGroup (Fin n) ≤ G) :
    Short G (300*(n-1)-3) := by
  obtain ⟨k,J,k1,k2,Jn,JL,A,B⟩ := numbers big
  have n2 : 2 ≤ n := by omega
  have cn : Fintype.card (Fin n) = n := Fintype.card_fin n
  by_cases tr : MulAction.IsPretransitive G (Fin n)
  swap
  · let r := MulAction.orbitRel G (Fin n)
    have inv (h : G) (x y : Fin n) (s : r x y) : r (h • x) (h • y) := by
      change h • x ∈ MulAction.orbit G (h • y)
      rw [MulAction.orbit_smul]
      exact MulAction.mem_orbit_of_mem_orbit h s
    have hom : (classHom r inv).range ≤ ⊥ := by
      rintro _ ⟨h,rfl⟩
      rw [Subgroup.mem_bot]
      ext q
      induction q using Quotient.inductionOn with | _ x =>
      rw [classHom_mk]
      exact Quotient.sound (MulAction.mem_orbit x h)
    let t := fun b : Quotient r => Fintype.card {x : Fin n // Quotient.mk r x = b}
    have total : ∑ b, t b = n := by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)), cn]
    have pos (b : Quotient r) : 1 ≤ t b := by
      induction b using Quotient.inductionOn with | _ x =>
      exact Fintype.card_pos_iff.mpr ⟨⟨x,rfl⟩⟩
    have m2 : 2 ≤ Fintype.card (Quotient r) := by
      by_contra! h
      apply tr
      have : Subsingleton (Quotient r) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      constructor
      intro x y
      have : Quotient.mk r y = Quotient.mk r x := Subsingleton.elim _ _
      exact Quotient.exact this
    have small (b : Quotient r) : t b < n := by
      obtain ⟨b',hb⟩ : ∃ b', b' ≠ b := by
        have : Nontrivial (Quotient r) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        exact exists_ne b
      have h := sum_le_sum_of_subset (f := t) (subset_univ {b,b'})
      rw [sum_pair hb.symm, total] at h
      have := pos b'
      omega
    have h := short_classes (G := G) r inv (cap_zero.cut hom le_rfl) (fun b => goal 300 (t b))
      (fun b => short_fin rfl (ih _ (small b)))
    apply h.mono
    rw [zero_add]
    have : ∑ b, (goal 300 (t b) + 300) ≤ ∑ b, 300*t b := by
      apply sum_le_sum
      intro b _
      have := pos b
      unfold goal
      omega
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum, total] at this
    omega
  by_cases pr : MulAction.IsPreprimitive G (Fin n)
  swap
  · obtain ⟨r,e,m,inv,e2,m2,size,cm,total⟩ := partition pr
    have := class_bound r inv (by decide : 2 ≤ 300) e2 m2 size cm total (by rwa [cn])
    rw [cn] at this
    exact this.mono (by omega)
  have nt : ¬MulAction.IsMultiplyPretransitive G (Fin n) (J+2) := by
    intro h
    have two : MulAction.IsMultiplyPretransitive G (Fin n) 2 :=
      MulAction.isMultiplyPretransitive_of_le (n := J+2) (by omega) (by
        rw [Nat.card_eq_fintype_card, cn]; exact Jn)
    exact not_highly two (by convert na) (by rwa [cn]) k2.le (by rwa [cn]) h
  let T := max (5*n) (max n (300*(n-1)-1-(J*lg n+2)))
  have t1 : 5*n ≤ T := le_max_left _ _
  have t2 : n ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have t3 : 300*(n-1)-1-(J*lg n+2) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have := primitive_short (R := J*lg n+2) (T := T) le_rfl (by decide : 2 ≤ 300) (A.trans t1)
    (by omega) (by omega) ih J G (Fin n) pr cn.le nt
  apply this.mono
  have : T ≤ 300*(n-1)-3-J*lg n := by
    refine max_le (by omega) (max_le (by omega) (by omega))
  omega

theorem perm_goal (n : ℕ) : Short (Equiv.Perm (Fin n)) (goal 300 n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases n1 : n ≤ 1
  · apply short_card
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr n1
    rw [Nat.card_unique]
    exact Nat.one_le_two_pow
  by_cases h : lg n ≤ 120
  · apply short_card
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    calc n.factorial ≤ n^n := Nat.factorial_le_pow n
      _ ≤ (2^lg n)^n := Nat.pow_le_pow_left (le_lg n) n
      _ = 2^(lg n*n) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        have := Nat.mul_le_mul_right n h
        unfold goal
        omega)
  · have := short_perm (α := Fin n) (b := 300*(n-1)-3) fun G na =>
      cap_iff_short.mpr (proper_cap (by omega) ih G na)
    apply this.mono
    unfold goal
    omega

/-- Every chain of subgroups of the symmetric group on n letters has at most 300n steps. -/
theorem perm_linear (n : ℕ) : Short (Equiv.Perm (Fin n)) (300*n) :=
  (perm_goal n).mono (by unfold goal; omega)

end Delone
