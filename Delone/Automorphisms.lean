import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every automorphism of the alternating group on at least seven points is conjugation by a
unique permutation. Centralizer orders identify the three-cycles, and pairs of
three-cycles with a product of order two identify the points. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset Equiv Equiv.Perm
variable {α : Type*} [DecidableEq α]

/-- The cycle taking a to b, b to x and x to a. -/
def cyc (a b x : α) : Perm α := swap a b * swap b x

theorem cyc_first {a b x : α} (ab : a ≠ b) (ax : a ≠ x) : cyc a b x a = b := by
  rw [cyc, mul_apply, swap_apply_of_ne_of_ne ab ax, swap_apply_left]

theorem cyc_second {a b x : α} (ax : a ≠ x) (bx : b ≠ x) : cyc a b x b = x := by
  rw [cyc, mul_apply, swap_apply_left, swap_apply_of_ne_of_ne ax.symm bx.symm]

theorem cyc_third (a b x : α) : cyc a b x x = a := by
  rw [cyc, mul_apply, swap_apply_right, swap_apply_right]

theorem cyc_other {a b x y : α} (ya : y ≠ a) (yb : y ≠ b) (yx : y ≠ x) : cyc a b x y = y := by
  rw [cyc, mul_apply, swap_apply_of_ne_of_ne yb yx, swap_apply_of_ne_of_ne ya yb]

theorem cyc_conj (σ : Perm α) (a b x : α) : σ * cyc a b x * σ⁻¹ = cyc (σ a) (σ b) (σ x) := by
  rw [cyc, cyc, swap_apply_apply, swap_apply_apply]
  group

theorem cyc_ext {a b x : α} (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) {c : Perm α}
    (h1 : c a = b) (h2 : c b = x) (h3 : c x = a)
    (h4 : ∀ y, y ≠ a → y ≠ b → y ≠ x → c y = y) : c = cyc a b x := by
  ext y
  by_cases ya : y = a
  · rw [ya, h1, cyc_first ab ax]
  by_cases yb : y = b
  · rw [yb, h2, cyc_second ax bx]
  by_cases yx : y = x
  · rw [yx, h3, cyc_third]
  rw [h4 y ya yb yx, cyc_other ya yb yx]

theorem cyc_rotate {a b x : α} (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    cyc a b x = cyc b x a :=
  cyc_ext bx ab.symm ax.symm (cyc_second ax bx) (cyc_third a b x) (cyc_first ab ax)
    (fun _ h1 h2 h3 => cyc_other h3 h1 h2)

theorem cyc_inv {a b x : α} (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    (cyc a b x)⁻¹ = cyc b a x :=
  cyc_ext ab.symm bx ax (inv_eq_iff_eq.mpr (cyc_first ab ax).symm)
    (inv_eq_iff_eq.mpr (cyc_third a b x).symm) (inv_eq_iff_eq.mpr (cyc_second ax bx).symm)
    (fun _ h1 h2 h3 => inv_eq_iff_eq.mpr (cyc_other h2 h1 h3).symm)

variable [Fintype α]

theorem cyc_three {a b x : α} (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) : IsThreeCycle (cyc a b x) := by
  rw [cyc, swap_comm a b]
  exact isThreeCycle_swap_mul_swap_same ab.symm bx ax

/-- A three-cycle is determined by the images of a moved point. -/
theorem three_form {c : Perm α} (h : IsThreeCycle c) {a : α} (ha : c a ≠ a) :
    c = cyc a (c a) (c (c a)) ∧ a ≠ c a ∧ a ≠ c (c a) ∧ c a ≠ c (c a) := by
  have m : a ∈ c.support := mem_support.mpr ha
  have n := h.nodup_iff_mem_support.mpr m
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
  exact ⟨h.eq_swap_mul_swap_iff_mem_support.mpr m,n.1.1,n.1.2,n.2.1⟩

/-- Two three-cycles whose product has order two share exactly one step. -/
theorem linked {c c' : Perm α} (h : IsThreeCycle c) (h' : IsThreeCycle c') (ne : c*c' ≠ 1)
    (sq : (c*c')^2 = 1) : ∃ a b x y : α, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ a ≠ y ∧ b ≠ y ∧ x ≠ y ∧
      c = cyc a b x ∧ c' = cyc a b y := by
  have cube {d : Perm α} (hd : IsThreeCycle d) : d^3 = 1 := by
    rw [← hd.orderOf]; exact pow_orderOf_eq_one d
  have single : c.support ≠ c'.support → ∃ x, c x ≠ x ∧ c' x = x := by
    intro nes
    by_contra! all
    apply nes
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_support.mpr (all x (mem_support.mp hx))
    · rw [h.card_support, h'.card_support]
  have same : c.support ≠ c'.support := by
    intro e
    obtain ⟨p,hp⟩ : ∃ p, c p ≠ p := by
      by_contra! all; exact h.ne_one (Equiv.ext all)
    -- equal supports force equal or inverse cycles
    have key {d : Perm α} (hd : IsThreeCycle d) (es : c.support = d.support)
        (ep : d p = c p) : d = c := by
      have dp : d p ≠ p := ep ▸ hp
      obtain ⟨f1,a1,a2,a3⟩ := three_form h hp
      obtain ⟨g1,b1,b2,b3⟩ := three_form hd dp
      have m : d (d p) ∈ c.support := by
        rw [es]; exact apply_mem_support.mpr (apply_mem_support.mpr (mem_support.mpr dp))
      rw [h.support_eq_iff_mem_support.mpr (mem_support.mpr hp)] at m
      simp only [mem_insert, mem_singleton] at m
      rcases m with m | m | m
      · exact absurd m.symm b2
      · rw [← ep] at m; exact absurd m.symm b3
      · rw [g1, f1, m, ep]
    have m : c' p ∈ c.support := by
      rw [e]; exact apply_mem_support.mpr (e ▸ mem_support.mpr hp)
    have mp : c' p ≠ p := mem_support.mp (e ▸ mem_support.mpr hp)
    rw [h.support_eq_iff_mem_support.mpr (mem_support.mpr hp)] at m
    simp only [mem_insert, mem_singleton] at m
    rcases m with m | m | m
    · exact mp m
    · rw [key h' e m] at sq
      apply h.ne_one
      have : (c*c)^2 = c^3*c := by rw [← pow_two, ← pow_mul, ← pow_succ]
      rw [this, cube h, one_mul] at sq
      exact sq
    · have ci : c'⁻¹ p = c p := by
        rw [inv_eq_iff_eq]
        have t1 : c' (c' (c' p)) = p := by
          have := DFunLike.congr_fun (cube h') p
          simpa [pow_succ] using this
        have t2 : c (c (c p)) = p := by
          have := DFunLike.congr_fun (cube h) p
          simpa [pow_succ] using this
        obtain ⟨g1,b1,b2,b3⟩ := three_form h' mp
        have m' : c' (c' p) ∈ c.support := by
          rw [e]; exact apply_mem_support.mpr (apply_mem_support.mpr (mem_support.mpr mp))
        rw [h.support_eq_iff_mem_support.mpr (mem_support.mpr hp)] at m'
        simp only [mem_insert, mem_singleton] at m'
        rcases m' with m' | m' | m'
        · exact absurd m'.symm b2
        · rw [← m', t1]
        · rw [← m] at m'; exact absurd m'.symm b3
      have := key h'.inv (by rw [support_inv]; exact e) ci
      apply ne
      rw [← this, inv_mul_cancel]
  obtain ⟨x,hx,fx⟩ := single same
  obtain ⟨f1,a1,a2,a3⟩ := three_form h hx
  have t2 : c (c (c x)) = x := by
    have := DFunLike.congr_fun (cube h) x
    simpa [pow_succ] using this
  have step : c' (c x) = c (c x) := by
    have := DFunLike.congr_fun sq x
    rw [pow_two] at this
    change c (c' (c (c' x))) = x at this
    rw [fx] at this
    exact c.injective (this.trans t2.symm)
  have mv : c' (c x) ≠ c x := by rw [step]; exact a3.symm
  obtain ⟨g1,b1,b2,b3⟩ := three_form h' mv
  rw [step] at g1 b1 b2 b3
  refine ⟨c x,c (c x),x,c' (c (c x)),a3,a1.symm,a2.symm,b2,b3,?_,?_,g1⟩
  · intro e
    have : c' x = c' (c (c x)) := fx.trans e
    exact a2 (c'.injective this)
  · nth_rw 1 [f1]
    exact cyc_rotate a1 a2 a3

omit [Fintype α] in
theorem linked_iff {a b x y : α} (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) (ay : a ≠ y) (byy : b ≠ y)
    (xy : x ≠ y) : cyc a b x * cyc a b y ≠ 1 ∧ (cyc a b x * cyc a b y)^2 = 1 := by
  have e : cyc a b x * cyc a b y = swap a x * swap b y := by
    ext z
    rw [mul_apply, mul_apply]
    by_cases za : z = a
    · rw [za, cyc_first ab ay, cyc_second ax bx, swap_apply_of_ne_of_ne ab ay, swap_apply_left]
    by_cases zb : z = b
    · rw [zb, cyc_second ay byy, cyc_other ay.symm byy.symm xy.symm, swap_apply_left,
        swap_apply_of_ne_of_ne ay.symm xy.symm]
    by_cases zy : z = y
    · rw [zy, cyc_third, cyc_first ab ax, swap_apply_right, swap_apply_of_ne_of_ne ab.symm bx]
    by_cases zx : z = x
    · rw [zx, cyc_other ax.symm bx.symm xy, cyc_third, swap_apply_of_ne_of_ne bx.symm xy,
        swap_apply_right]
    rw [cyc_other za zb zy, cyc_other za zb zx, swap_apply_of_ne_of_ne zb zy,
      swap_apply_of_ne_of_ne za zx]
  constructor
  · intro h
    have := DFunLike.congr_fun h a
    rw [e, mul_apply, swap_apply_of_ne_of_ne ab ay, swap_apply_left] at this
    exact ax this.symm
  · have c : swap a x * swap b y = swap b y * swap a x := by
      apply Disjoint.commute
      rw [disjoint_iff_eq_or_eq]
      intro z
      by_cases za : z = a
      · right; rw [za, swap_apply_of_ne_of_ne ab ay]
      by_cases zx : z = x
      · right; rw [zx, swap_apply_of_ne_of_ne bx.symm xy]
      left; exact swap_apply_of_ne_of_ne za zx
    rw [e, pow_two]
    calc swap a x * swap b y * (swap a x * swap b y)
        = swap a x * (swap b y * swap a x) * swap b y := by group
      _ = swap a x * (swap a x * swap b y) * swap b y := by rw [c]
      _ = (swap a x * swap a x) * (swap b y * swap b y) := by group
      _ = 1 := by rw [swap_mul_self, swap_mul_self, one_mul]

/-- A third cycle linked to two cycles with a common step has the same step. -/
theorem linked_third {a b x y : α} (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) (ay : a ≠ y)
    (byy : b ≠ y) (xy : x ≠ y) {τ : Perm α} (h : IsThreeCycle τ)
    (n1 : cyc a b x * τ ≠ 1) (s1 : (cyc a b x * τ)^2 = 1)
    (n2 : cyc a b y * τ ≠ 1) (s2 : (cyc a b y * τ)^2 = 1) : τ a = b := by
  have facts {w : α} (aw : a ≠ w) (bw : b ≠ w) (n : cyc a b w * τ ≠ 1)
      (s : (cyc a b w * τ)^2 = 1) : τ a = b ∨ (τ b = w ∧ τ a = a) ∨ (τ w = a) := by
    obtain ⟨p,q,u,v,pq,pu,qu,pv,qv,uv,e1,e2⟩ := linked (cyc_three ab aw bw) h n s
    have c1 : cyc a b w p = q := by rw [e1, cyc_first pq pu]
    have c2 : cyc a b w q = u := by rw [e1, cyc_second pu qu]
    have t1 : τ p = q := by rw [e2, cyc_first pq pv]
    have t2 : τ u = u := by rw [e2, cyc_other pu.symm qu.symm uv]
    by_cases pa : p = a
    · left; rw [← pa, t1, ← c1, pa, cyc_first ab aw]
    by_cases pb : p = b
    · right; left
      have qw : q = w := by rw [← c1, pb, cyc_second aw bw]
      have ua : u = a := by rw [← c2, qw, cyc_third]
      exact ⟨by rw [← pb, t1, qw],by rw [← ua, t2]⟩
    by_cases pw : p = w
    · right; right
      rw [← pw, t1, ← c1, pw, cyc_third]
    · rw [cyc_other pa pb pw] at c1
      exact absurd c1 pq
  rcases facts ax bx n1 s1 with h1 | ⟨h1,h1'⟩ | h1
  · exact h1
  · rcases facts ay byy n2 s2 with h2 | ⟨h2,_⟩ | h2
    · exact h2
    · exact absurd (h1.symm.trans h2) xy
    · exact absurd (τ.injective (h1'.trans h2.symm)) ay
  · rcases facts ay byy n2 s2 with h2 | ⟨_,h2⟩ | h2
    · exact h2
    · exact absurd (τ.injective (h2.trans h1.symm)) ax
    · exact absurd (τ.injective (h1.trans h2.symm)) xy

omit [Fintype α] in
/-- The three-cycles with one fixed step generate all three-cycles. -/
theorem generate_three {p q : α} (pq : p ≠ q) (H : Subgroup (Perm α))
    (h : ∀ i, p ≠ i → q ≠ i → cyc p q i ∈ H) {a b x : α} (ab : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) :
    cyc a b x ∈ H := by
  have conj {g c : Perm α} (hg : g ∈ H) (hc : c ∈ H) : g*c*g⁻¹ ∈ H :=
    H.mul_mem (H.mul_mem hg hc) (H.inv_mem hg)
  -- cycles through q only
  have two {i j : α} (pi : p ≠ i) (qi : q ≠ i) (pj : p ≠ j) (qj : q ≠ j) (ij : i ≠ j) :
      cyc q j i ∈ H := by
    have := conj (h j pj qj) (h i pi qi)
    rwa [cyc_conj, cyc_first pq pj, cyc_second pj qj, cyc_other pi.symm qi.symm ij] at this
  have one {i j : α} (pi : p ≠ i) (qi : q ≠ i) (pj : p ≠ j) (qj : q ≠ j) (ij : i ≠ j) :
      cyc j p i ∈ H := by
    have := conj (H.inv_mem (h j pj qj)) (h i pi qi)
    rwa [cyc_conj, cyc_inv pq pj qj, cyc_second qj pj, cyc_first pq.symm qj,
      cyc_other qi.symm pi.symm ij] at this
  have zero {i j k : α} (pi : p ≠ i) (qi : q ≠ i) (pj : p ≠ j) (qj : q ≠ j) (pk : p ≠ k)
      (qk : q ≠ k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : cyc k j i ∈ H := by
    have := conj (h k pk qk) (two pi qi pj qj ij)
    rwa [cyc_conj, cyc_second pk qk, cyc_other pj.symm qj.symm jk,
      cyc_other pi.symm qi.symm ik] at this
  have back {i : α} (pi : p ≠ i) (qi : q ≠ i) : cyc q p i ∈ H := by
    rw [← cyc_inv pq pi qi]; exact H.inv_mem (h i pi qi)
  by_cases ap : a = p
  · subst ap
    by_cases bq : b = q
    · subst bq; exact h x ax bx
    by_cases xq : x = q
    · subst xq; rw [cyc_rotate ab ax bx, cyc_rotate bx ab.symm ax.symm]
      exact back ab (Ne.symm bq)
    · rw [cyc_rotate ab ax bx, cyc_rotate bx ab.symm ax.symm]
      exact one ab (Ne.symm bq) ax (Ne.symm xq) bx
  by_cases bp : b = p
  · subst bp
    by_cases aq : a = q
    · subst aq; exact back bx ax
    by_cases xq : x = q
    · subst xq; rw [cyc_rotate ab ax bx]; exact h a ab.symm ax.symm
    · exact one bx (Ne.symm xq) ab.symm (Ne.symm aq) ax.symm
  by_cases xp : x = p
  · subst xp
    by_cases aq : a = q
    · subst aq; rw [cyc_rotate ab ax bx, cyc_rotate bx ab.symm ax.symm]
      exact h b bx.symm ab
    by_cases bq : b = q
    · subst bq; rw [cyc_rotate ab ax bx]; exact back ax.symm ab.symm
    · rw [cyc_rotate ab ax bx]
      exact one ax.symm (Ne.symm aq) bx.symm (Ne.symm bq) ab
  by_cases aq : a = q
  · subst aq; exact two (Ne.symm xp) ax (Ne.symm bp) ab bx.symm
  by_cases bq : b = q
  · subst bq; rw [cyc_rotate ab ax bx]
    exact two (Ne.symm ap) ab.symm (Ne.symm xp) bx ax
  by_cases xq : x = q
  · subst xq; rw [cyc_rotate ab ax bx, cyc_rotate bx ab.symm ax.symm]
    exact two (Ne.symm bp) bx.symm (Ne.symm ap) ax.symm ab.symm
  · exact zero (Ne.symm xp) (Ne.symm xq) (Ne.symm bp) (Ne.symm bq) (Ne.symm ap) (Ne.symm aq)
      bx.symm ax.symm ab.symm

section centralizer

theorem factorial_gap {a m : ℕ} (hm : 2 ≤ m) (h : 7 ≤ a+3*m) :
    2*(a.factorial*3^m*m.factorial) < (a+3*m-3).factorial*3 := by
  have three (m : ℕ) : 2*(a.factorial*3^(m+3)*(m+3).factorial) < (a+3*(m+3)-3).factorial*3 := by
    induction m with
    | zero =>
      have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a 6)
      have f6 : Nat.factorial 6 = 720 := rfl
      have f3 : Nat.factorial 3 = 6 := rfl
      have p := Nat.factorial_pos a
      rw [f6] at this
      simp only [Nat.zero_add, f3]
      rw [show a+3*3-3 = a+6 by omega]
      omega
    | succ m ih =>
      have e : a+3*(m+1+3)-3 = (a+3*(m+3)-3)+1+1+1 := by omega
      have k : a+3*(m+3)-3 = a+3*m+6 := by omega
      have f : (m+1+3).factorial = (m+4)*(m+3).factorial := Nat.factorial_succ (m+3)
      rw [e, k, f, Nat.factorial_succ (a+3*m+6+1+1), Nat.factorial_succ (a+3*m+6+1),
        Nat.factorial_succ (a+3*m+6)]
      rw [k] at ih
      rw [show m+1+3 = (m+3)+1 by ring, pow_succ]
      calc 2*(a.factorial*(3^(m+3)*3)*((m+4)*(m+3).factorial))
          = (3*(m+4))*(2*(a.factorial*3^(m+3)*(m+3).factorial)) := by ring
        _ < (3*(m+4))*((a+3*m+6).factorial*3) := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ ≤ ((a+3*m+6+1+1+1)*((a+3*m+6+1+1)*(a+3*m+6+1)))*((a+3*m+6).factorial*3) := by
            apply Nat.mul_le_mul_right
            calc 3*(m+4) = (m+4)*(3*1) := by ring
              _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
        _ = _ := by ring
  by_cases m3 : 3 ≤ m
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' m3
    exact three k
  have : m = 2 := by omega
  subst this
  obtain ⟨b,rfl⟩ : ∃ b, a = b+1 := ⟨a-1,by omega⟩
  have e : b+1+3*2-3 = b+1+1+1+1 := by omega
  rw [e, Nat.factorial_succ (b+1+1+1), Nat.factorial_succ (b+1+1), Nat.factorial_succ (b+1)]
  have p := Nat.factorial_pos (b+1)
  have f2 : Nat.factorial 2 = 2 := rfl
  rw [f2]
  have : 4*(3*2) ≤ (b+1+1+1+1)*((b+1+1+1)*(b+1+1)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have := Nat.mul_le_mul_right ((b+1).factorial) this
  nlinarith

theorem centralizer_bounds (c : alternatingGroup α) :
    Nat.card (Subgroup.centralizer {c}) ≤ Nat.card (Subgroup.centralizer {c.val}) ∧
      Nat.card (Subgroup.centralizer {c.val}) ≤ 2*Nat.card (Subgroup.centralizer {c}) := by
  let A := alternatingGroup α
  let C := Subgroup.centralizer {c.val}
  have e : (Subgroup.centralizer {c}).map A.subtype = C ⊓ A := by
    ext x
    rw [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hy),y.property⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨x,h2⟩,Subgroup.mem_centralizer_singleton_iff.mpr (Subtype.ext h1),rfl⟩
  have k : Nat.card (Subgroup.centralizer {c}) = Nat.card (C ⊓ A : Subgroup (Perm α)) := by
    rw [← e]
    exact Nat.card_congr ((Subgroup.centralizer {c}).equivMapOfInjective _
      A.subtype_injective).toEquiv
  rw [k]
  refine ⟨Subgroup.card_le_of_le inf_le_left,?_⟩
  have m := (A.subgroupOf C).card_mul_index
  have r : Nat.card (A.subgroupOf C) = Nat.card (C ⊓ A : Subgroup (Perm α)) := by
    rw [Nat.card_congr ((A.subgroupOf C).equivMapOfInjective C.subtype
      C.subtype_injective).toEquiv, Subgroup.subgroupOf_map_subtype, inf_comm]
  have i : (A.subgroupOf C).index ≤ 2 := by
    have h2 : A.index ≤ 2 := by
      rcases subsingleton_or_nontrivial α with s | s
      · rw [alternatingGroup.index_eq_one]; norm_num
      · rw [alternatingGroup.index_eq_two]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.relIndex_dvd_index_of_normal A C)).trans h2
  rw [← m, r, mul_comm]
  exact Nat.mul_le_mul_right _ i

theorem auto_three (h7 : 7 ≤ Fintype.card α) (f : MulAut (alternatingGroup α))
    {c : alternatingGroup α} (hc : IsThreeCycle c.val) : IsThreeCycle (f c).val := by
  have o : orderOf (f c).val = 3 := by
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq f c, ← Subgroup.orderOf_coe, hc.orderOf]
  obtain ⟨k,hk⟩ := cycleType_prime_order (σ := (f c).val) (by rw [o]; exact Nat.prime_three)
  rw [o] at hk
  by_cases k0 : k = 0
  · rw [IsThreeCycle, hk, k0]; rfl
  exfalso
  have same : Nat.card (Subgroup.centralizer {c}) = Nat.card (Subgroup.centralizer {f c}) := by
    apply Nat.card_congr
    refine ⟨fun x => ⟨f x.val,?_⟩,fun x => ⟨f.symm x.val,?_⟩,fun x => ?_,fun x => ?_⟩
    · rw [Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul,
        Subgroup.mem_centralizer_singleton_iff.mp x.property]
    · rw [Subgroup.mem_centralizer_singleton_iff]
      apply f.injective
      rw [map_mul, map_mul, MulEquiv.apply_symm_apply,
        Subgroup.mem_centralizer_singleton_iff.mp x.property]
    · exact Subtype.ext (f.symm_apply_apply _)
    · exact Subtype.ext (f.apply_symm_apply _)
  have b1 := (centralizer_bounds c).2
  have b2 := (centralizer_bounds (f c)).1
  rw [same] at b1
  have le := b1.trans (Nat.mul_le_mul_left 2 b2)
  have support : 3*(k+1) ≤ Fintype.card α := by
    have := sum_cycleType (f c).val
    rw [hk, Multiset.sum_replicate, smul_eq_mul] at this
    have := card_le_univ (f c).val.support
    omega
  rw [nat_card_centralizer, nat_card_centralizer, hc.cycleType, hk] at le
  simp only [Multiset.sum_singleton, Multiset.prod_singleton, Multiset.toFinset_singleton,
    prod_singleton, Multiset.count_singleton_self, Nat.factorial_one, mul_one,
    Multiset.sum_replicate, smul_eq_mul, Multiset.prod_replicate] at le
  rw [Multiset.toFinset_replicate, ite_eq_right (Nat.succ_ne_zero k), prod_singleton,
    Multiset.count_replicate_self] at le
  have gap := factorial_gap (a := Fintype.card α - 3*(k+1)) (m := k+1) (by omega) (by omega)
  rw [show Fintype.card α - 3*(k+1) + 3*(k+1) - 3 = Fintype.card α - 3 by omega] at gap
  rw [show (k+1)*3 = 3*(k+1) by ring] at le
  omega

end centralizer

theorem mem_three {c : Perm α} (h : IsThreeCycle c) : c ∈ alternatingGroup α :=
  h.mem_alternatingGroup

/-- Two automorphisms agreeing on three-cycles are equal. -/
theorem auto_ext {f g : MulAut (alternatingGroup α)}
    (h : ∀ c : alternatingGroup α, IsThreeCycle c.val → f c = g c) : f = g := by
  have : (f : alternatingGroup α →* alternatingGroup α) = g := by
    apply MonoidHom.eq_of_eqOn_dense (s := {c : alternatingGroup α | IsThreeCycle c.val})
      alternatingGroup.closure_isThreeCycles_eq_top
    exact fun c hc => h c hc
  exact MulEquiv.ext fun c => DFunLike.congr_fun this c

theorem auto_inner (h7 : 7 ≤ Fintype.card α) (f : MulAut (alternatingGroup α)) :
    ∃ σ : Perm α, MulAut.conjNormal σ = f := by
  obtain ⟨p,q,pq⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card α by omega)
  let I := {i : α // p ≠ i ∧ q ≠ i}
  let c : I → alternatingGroup α := fun i =>
    ⟨cyc p q i.val,mem_three (cyc_three pq i.property.1 i.property.2)⟩
  have ct (i : I) : IsThreeCycle (c i).val := cyc_three pq i.property.1 i.property.2
  let τ : I → Perm α := fun i => (f (c i)).val
  have tt (i : I) : IsThreeCycle (τ i) := auto_three h7 f (ct i)
  have link {i j : I} (ij : i ≠ j) : τ i * τ j ≠ 1 ∧ (τ i * τ j)^2 = 1 := by
    have l := linked_iff pq i.property.1 i.property.2 j.property.1 j.property.2
      (fun e => ij (Subtype.ext e))
    have e : τ i * τ j = (f (c i * c j)).val := by rw [map_mul]; rfl
    rw [e]
    constructor
    · intro z
      have : c i * c j = 1 := by
        apply f.injective
        rw [map_one]; exact Subtype.ext z
      exact l.1 (congrArg Subtype.val this)
    · have : (c i * c j)^2 = 1 := Subtype.ext l.2
      have := congrArg (fun x => (f x).val) this
      simpa using this
  have cI : 5 ≤ Fintype.card I := by
    have : Fintype.card I = (univ \ {p,q} : Finset α).card := by
      rw [Fintype.card_subtype]
      apply congrArg card
      ext i
      simp [eq_comm]
    rw [this, card_sdiff_of_subset (subset_univ _), card_univ, card_pair pq]
    omega
  obtain ⟨i0,i1,i01⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card I by omega)
  obtain ⟨a,b,x,y,ab,ax,bx,ay,byy,xy,e0,e1⟩ := linked (tt i0) (tt i1) (link i01).1 (link i01).2
  have step (i : I) : τ i a = b := by
    by_cases h0 : i = i0
    · rw [h0, e0, cyc_first ab ax]
    by_cases h1 : i = i1
    · rw [h1, e1, cyc_first ab ay]
    have l0 := link (Ne.symm h0)
    have l1 := link (Ne.symm h1)
    rw [e0] at l0
    rw [e1] at l1
    exact linked_third ab ax bx ay byy xy (tt i) l0.1 l0.2 l1.1 l1.2
  have form (i : I) := three_form (tt i) (a := a) (by rw [step]; exact ab.symm)
  simp only [step] at form
  let s : α → α := fun i => if h : p ≠ i ∧ q ≠ i then τ ⟨i,h⟩ b else if i = p then a else b
  have sp : s p = a := by simp [s]
  have sq : s q = b := by simp [s, pq.symm]
  have si (i : I) : s i.val = τ i b := by
    have := i.property
    simp only [s]
    rw [dite_eq_left this]
  have inj : Function.Injective s := by
    have tri (i : α) : i = p ∨ i = q ∨ ∃ j : I, j.val = i := by
      by_cases h : p ≠ i ∧ q ≠ i
      · exact Or.inr (Or.inr ⟨⟨i,h⟩,rfl⟩)
      · by_cases hp : i = p
        · exact Or.inl hp
        · right; left
          by_contra hq
          exact h ⟨fun e => hp e.symm,fun e => hq e.symm⟩
    intro i j e
    rcases tri i with rfl | rfl | ⟨i,rfl⟩ <;> rcases tri j with rfl | rfl | ⟨j,rfl⟩
    · rfl
    · rw [sp, sq] at e; exact absurd e ab
    · rw [sp, si] at e; exact absurd e (form j).2.2.1
    · rw [sp, sq] at e; exact absurd e.symm ab
    · rfl
    · rw [sq, si] at e; exact absurd e (form j).2.2.2
    · rw [sp, si] at e; exact absurd e.symm (form i).2.2.1
    · rw [sq, si] at e; exact absurd e.symm (form i).2.2.2
    · rw [si, si] at e
      have t : τ i = τ j := by rw [(form i).1, (form j).1, e]
      have t' : c i = c j := f.injective (Subtype.ext t)
      have t'' := DFunLike.congr_fun (congrArg Subtype.val t') q
      change cyc p q i.val q = cyc p q j.val q at t''
      rwa [cyc_second i.property.1 i.property.2, cyc_second j.property.1 j.property.2] at t''
  let σ : Perm α := Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj)
  refine ⟨σ,?_⟩
  -- the two automorphisms agree on a subgroup containing every three-cycle
  let H : Subgroup (Perm α) := ((MulAut.conjNormal σ : MulAut (alternatingGroup α)).toMonoidHom.eqLocus
    f.toMonoidHom).map (alternatingGroup α).subtype
  have base (i : α) (pi : p ≠ i) (qi : q ≠ i) : cyc p q i ∈ H := by
    refine Subgroup.mem_map.mpr ⟨c ⟨i,pi,qi⟩,?_,rfl⟩
    apply Subtype.ext
    change ((MulAut.conjNormal σ) (c ⟨i,pi,qi⟩)).val = τ ⟨i,pi,qi⟩
    rw [MulAut.conjNormal_apply]
    change σ * cyc p q i * σ⁻¹ = _
    rw [cyc_conj, (form ⟨i,pi,qi⟩).1]
    have h1 : σ p = a := sp
    have h2 : σ q = b := sq
    have h3 : σ i = τ ⟨i,pi,qi⟩ b := si ⟨i,pi,qi⟩
    rw [h1, h2, h3]
  apply auto_ext
  intro d hd
  obtain ⟨u,hu⟩ : ∃ u, d.val u ≠ u := by
    by_contra! all; exact hd.ne_one (Equiv.ext all)
  obtain ⟨fd,u1,u2,u3⟩ := three_form hd hu
  have := generate_three pq H base u1 u2 u3
  rw [← fd] at this
  obtain ⟨d',hd',e⟩ := Subgroup.mem_map.mp this
  have : d' = d := Subtype.ext e
  rw [← this]
  exact hd'

theorem conj_injective (h4 : 4 ≤ Fintype.card α) :
    Function.Injective (MulAut.conjNormal : Perm α →* MulAut (alternatingGroup α)) := by
  rw [injective_iff_map_eq_one]
  intro σ h
  by_contra ne
  obtain ⟨a,ha⟩ : ∃ a, σ a ≠ a := by by_contra! all; exact ne (Equiv.ext all)
  have big : 2 ≤ (univ \ {a,σ a} : Finset α).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair ha.symm]; omega
  obtain ⟨b,hb,x,hx,bx⟩ := one_lt_card.mp big
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hb hx
  let c : alternatingGroup α := ⟨cyc a b x,mem_three (cyc_three (Ne.symm hb.1) (Ne.symm hx.1) bx)⟩
  have e := congrArg Subtype.val (DFunLike.congr_fun h c)
  rw [MulAut.conjNormal_apply] at e
  change σ * cyc a b x * σ⁻¹ = cyc a b x at e
  rw [cyc_conj] at e
  have k := DFunLike.congr_fun e (σ a)
  rw [cyc_first (fun t => hb.1 (σ.injective t).symm) (fun t => hx.1 (σ.injective t).symm),
    cyc_other ha (Ne.symm hb.2) (Ne.symm hx.2)] at k
  exact hb.1 (σ.injective k)

/-- Conjugation on a normal alternating subgroup is an action on the underlying points. -/
theorem natural_action (h7 : 7 ≤ Fintype.card α) {P : Type*} [Group P] (N : Subgroup P) [N.Normal]
    (e : N ≃* alternatingGroup α) : ∃ φ : P →* Perm α,
      (∀ x : N, φ x.val = (e x).val) ∧ ∀ p, φ p = 1 ↔ ∀ x ∈ N, Commute p x := by
  let F : Perm α ≃* MulAut (alternatingGroup α) :=
    MulEquiv.ofBijective MulAut.conjNormal ⟨conj_injective (by omega),auto_inner h7⟩
  let ψ : P →* MulAut (alternatingGroup α) :=
    (MulAut.congr e).toMonoidHom.comp (MulAut.conjNormal : P →* MulAut N)
  have ψa (p : P) (y : alternatingGroup α) : ψ p y = e (MulAut.conjNormal p (e.symm y)) := rfl
  refine ⟨F.symm.toMonoidHom.comp ψ,fun x => ?_,fun p => ?_⟩
  · change F.symm (ψ x.val) = _
    rw [MulEquiv.symm_apply_eq]
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    change _ = (MulAut.conjNormal (e x).val y).val
    rw [MulAut.conjNormal_apply, ψa]
    have : MulAut.conjNormal x.val (e.symm y) = x * e.symm y * x⁻¹ :=
      Subtype.ext (MulAut.conjNormal_apply _ _)
    rw [this, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    rfl
  · change F.symm (ψ p) = 1 ↔ _
    rw [MulEquiv.symm_apply_eq, map_one]
    constructor
    · intro h x hx
      have := DFunLike.congr_fun h (e ⟨x,hx⟩)
      rw [ψa, MulEquiv.symm_apply_apply] at this
      have := congrArg Subtype.val (e.injective this)
      rw [MulAut.conjNormal_apply] at this
      exact mul_inv_eq_iff_eq_mul.mp this
    · intro h
      apply MulEquiv.ext
      intro y
      rw [ψa]
      have : MulAut.conjNormal p (e.symm y) = e.symm y := by
        apply Subtype.ext
        rw [MulAut.conjNormal_apply]
        exact mul_inv_eq_iff_eq_mul.mpr (h _ (e.symm y).property)
      rw [this, MulEquiv.apply_symm_apply]; rfl

end Delone
