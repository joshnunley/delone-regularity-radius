import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-! Bochert's lower bound for the support of an element of a doubly transitive group. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset Equiv.Perm
variable {α : Type*} [Fintype α] {G : Subgroup (Equiv.Perm α)}

/-- Group elements taking one pair to another. -/
def carry (G : Subgroup (Equiv.Perm α)) (a b c d : α) : Finset G :=
  univ.filter fun g => g.val c = a ∧ g.val d = b

theorem carry_card (two : ∀ {a b c d : α}, a ≠ b → c ≠ d → ∃ g : G, g.val a = c ∧ g.val b = d)
    {a b c d a' b' c' d' : α} (ab : a ≠ b) (cd : c ≠ d) (ab' : a' ≠ b') (cd' : c' ≠ d') :
    (carry G a b c d).card = (carry G a' b' c' d').card := by
  obtain ⟨h,h1,h2⟩ := two ab ab'
  obtain ⟨k,k1,k2⟩ := two cd' cd
  apply card_bij (fun g _ => h*g*k)
  · intro g hg
    obtain ⟨_,g1,g2⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · change h.val (g.val (k.val c')) = a'
      rw [k1, g1, h1]
    · change h.val (g.val (k.val d')) = b'
      rw [k2, g2, h2]
  · intro g _ g' _ e
    exact mul_left_cancel (mul_right_cancel e)
  · intro g hg
    obtain ⟨_,g1,g2⟩ := mem_filter.mp hg
    refine ⟨h⁻¹*g*k⁻¹,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,by group⟩
    · change h.val⁻¹ (g.val (k.val⁻¹ c)) = a
      rw [Equiv.Perm.inv_eq_iff_eq.mpr k1.symm, g1, Equiv.Perm.inv_eq_iff_eq, h1]
    · change h.val⁻¹ (g.val (k.val⁻¹ d)) = b
      rw [Equiv.Perm.inv_eq_iff_eq.mpr k2.symm, g2, Equiv.Perm.inv_eq_iff_eq, h2]

theorem carry_sum (a b : α) (R : Finset (α × α)) :
    (univ.filter fun g : G => (g.val⁻¹ a,g.val⁻¹ b) ∈ R).card =
      ∑ p ∈ R, (carry G a b p.1 p.2).card := by
  refine (card_eq_sum_card_fiberwise (f := fun g : G => (g.val⁻¹ a,g.val⁻¹ b)) (t := R)
    (fun g hg => (mem_filter.mp (mem_coe.mp hg)).2)).trans ?_
  apply sum_congr rfl
  rintro ⟨c,d⟩ hp
  apply congrArg card
  ext g
  simp only [mem_filter, mem_univ, true_and, carry, Prod.mk.injEq, Equiv.Perm.inv_eq_iff_eq]
  constructor
  · rintro ⟨_,h1,h2⟩; exact ⟨h1.symm,h2.symm⟩
  · rintro ⟨h1,h2⟩
    refine ⟨?_,h1.symm,h2.symm⟩
    rw [Equiv.Perm.inv_eq_iff_eq.mpr h1.symm, Equiv.Perm.inv_eq_iff_eq.mpr h2.symm]
    exact hp

/-- The support of a commutator lies near the common support. -/
theorem commutator_support (x y : Equiv.Perm α) :
    (x*y*x⁻¹*y⁻¹).support ⊆ (x.support ∩ y.support) ∪
      ((x.support ∩ y.support).image x ∪ (x.support ∩ y.support).image y) := by
  intro z hz
  rw [mem_support] at hz
  by_contra bad
  rw [mem_union, mem_union, not_or, not_or, mem_inter] at bad
  obtain ⟨b1,b2,b3⟩ := bad
  have c2 : ¬(x (x⁻¹ z) ≠ x⁻¹ z ∧ y (x⁻¹ z) ≠ x⁻¹ z) := fun h =>
    b2 (mem_image.mpr ⟨x⁻¹ z,mem_inter.mpr ⟨mem_support.mpr h.1,mem_support.mpr h.2⟩,by simp⟩)
  have c3 : ¬(x (y⁻¹ z) ≠ y⁻¹ z ∧ y (y⁻¹ z) ≠ y⁻¹ z) := fun h =>
    b3 (mem_image.mpr ⟨y⁻¹ z,mem_inter.mpr ⟨mem_support.mpr h.1,mem_support.mpr h.2⟩,by simp⟩)
  rw [mem_support, mem_support] at b1
  apply hz
  change x (y (x⁻¹ (y⁻¹ z))) = z
  by_cases hy : y z = z
  · have e : y⁻¹ z = z := Equiv.Perm.inv_eq_iff_eq.mpr hy.symm
    rw [e]
    by_cases hx : x z = z
    · rw [Equiv.Perm.inv_eq_iff_eq.mpr hx.symm, hy, hx]
    · have : x (x⁻¹ z) ≠ x⁻¹ z := by
        intro h
        have h' : x⁻¹ z = z := by simpa using h.symm
        rw [h'] at h
        exact hx h
      have h2 : y (x⁻¹ z) = x⁻¹ z := by
        by_contra h; exact c2 ⟨this,h⟩
      rw [h2]; simp
  · have hx : x z = z := by
      by_contra h; exact b1 ⟨h,hy⟩
    have : y (y⁻¹ z) ≠ y⁻¹ z := by
      intro h
      have h' : y⁻¹ z = z := by simpa using h.symm
      rw [h'] at h
      exact hy h
    have h2 : x (y⁻¹ z) = y⁻¹ z := by
      by_contra h; exact c3 ⟨h,this⟩
    rw [Equiv.Perm.inv_eq_iff_eq.mpr h2.symm]
    simpa using hx

theorem commutator_card (x y : Equiv.Perm α) :
    (x*y*x⁻¹*y⁻¹).support.card ≤ 3*(x.support ∩ y.support).card := by
  apply (card_le_card (commutator_support x y)).trans
  have h1 := card_union_le (x.support ∩ y.support)
    ((x.support ∩ y.support).image x ∪ (x.support ∩ y.support).image y)
  have h2 := card_union_le ((x.support ∩ y.support).image x) ((x.support ∩ y.support).image y)
  have h3 := card_image_le (s := x.support ∩ y.support) (f := x)
  have h4 := card_image_le (s := x.support ∩ y.support) (f := y)
  omega

theorem mem_conj_support (g x : Equiv.Perm α) (i : α) :
    i ∈ (g*x*g⁻¹).support ↔ g⁻¹ i ∈ x.support := by
  rw [mem_support, mem_support, not_iff_not]
  change g (x (g⁻¹ i)) = i ↔ _
  constructor
  · intro h
    rw [← Equiv.Perm.inv_eq_iff_eq.mpr h.symm]
  · intro h; rw [h]; simp

/-- Some conjugate does not commute and meets the support rarely. -/
theorem rare_conjugate (two : ∀ {a b c d : α}, a ≠ b → c ≠ d → ∃ g : G, g.val a = c ∧ g.val b = d)
    {x : Equiv.Perm α} (hx : x ≠ 1) (small : x.support.card < Fintype.card α) :
    ∃ g : G, x*(g.val*x*g.val⁻¹)*x⁻¹*(g.val*x*g.val⁻¹)⁻¹ ≠ 1 ∧
      ∃ k, (x.support ∩ (g.val*x*g.val⁻¹).support).card = k+1 ∧
        k*(Fintype.card α - x.support.card) ≤ (x.support.card-1)*(x.support.card-2) := by
  obtain ⟨a,ha⟩ : ∃ a, x a ≠ a := by
    by_contra! h; exact hx (Equiv.ext h)
  let b := x a
  have ab : a ≠ b := ha.symm
  let I := x.support
  have aI : a ∈ I := mem_support.mpr ha
  have bI : b ∈ I := mem_support.mpr fun h => ha (x.injective h)
  let u := I.card
  let n := Fintype.card α
  have u2 : 2 ≤ u := two_le_card_support_of_ne_one hx
  let q := (carry G a b a b).card
  have qpos : 0 < q := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
  let S := univ.filter fun g : G => (g.val⁻¹ a,g.val⁻¹ b) ∈ Iᶜ ×ˢ I
  have cS : S.card = (n-u)*u*q := by
    rw [show S.card = _ from carry_sum a b _]
    rw [sum_congr rfl (fun p hp => carry_card two ab (fun h => by
      rw [mem_product, mem_compl] at hp
      exact hp.1 (h ▸ hp.2)) ab ab), sum_const, card_product, card_compl, smul_eq_mul]
  let J := (I.erase a).erase b
  have cJ : J.card = u-2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,bI⟩), card_erase_of_mem aI, Nat.sub_sub]
  have each (i : α) (hi : i ∈ J) : (S.filter fun g => g.val⁻¹ i ∈ I).card ≤ (u*(u-1))*q := by
    have ib : b ≠ i := (mem_erase.mp hi).1.symm
    have : (S.filter fun g => g.val⁻¹ i ∈ I) ⊆
        univ.filter fun g : G => (g.val⁻¹ b,g.val⁻¹ i) ∈ I.offDiag := by
      intro g hg
      obtain ⟨h1,h2⟩ := mem_filter.mp hg
      have h3 := (mem_filter.mp h1).2
      rw [mem_product] at h3
      exact mem_filter.mpr ⟨mem_univ _,mem_offDiag.mpr
        ⟨h3.2,h2,fun h => ib (g.val⁻¹.injective h)⟩⟩
    apply (card_le_card this).trans
    rw [carry_sum, sum_congr rfl (fun p hp => carry_card two ib (mem_offDiag.mp hp).2.2 ab ab),
      sum_const, offDiag_card, smul_eq_mul, Nat.mul_sub, mul_one]
  have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := J)
    (fun (g : G) i => g.val⁻¹ i ∈ I)
  have up := sum_le_sum each
  rw [sum_const, smul_eq_mul, cJ] at up
  have Sne : S.Nonempty := by
    rw [← card_pos, cS]
    exact Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt small) (by omega)) qpos
  obtain ⟨g,gS,hg⟩ : ∃ g ∈ S, (J.filter fun i => g.val⁻¹ i ∈ I).card*(n-u) ≤ (u-1)*(u-2) := by
    by_contra! bad
    have h1 := sum_lt_sum_of_nonempty Sne bad
    rw [sum_const, ← sum_mul, smul_eq_mul, cS] at h1
    have h2 : ∑ g ∈ S, (J.filter fun i => g.val⁻¹ i ∈ I).card ≤ (u-2)*(u*(u-1)*q) := by
      have : ∑ g ∈ S, (J.filter fun i => g.val⁻¹ i ∈ I).card =
        ∑ i ∈ J, (S.filter fun g => g.val⁻¹ i ∈ I).card := dc
      rw [this]; exact up
    have h3 := Nat.mul_le_mul_right (n-u) h2
    have h4 : (u-2)*(u*(u-1)*q)*(n-u) = (n-u)*u*q*((u-1)*(u-2)) := by ring
    omega
  have hS := (mem_filter.mp gS).2
  rw [mem_product, mem_compl] at hS
  refine ⟨g,?_,(J.filter fun i => g.val⁻¹ i ∈ I).card,?_,hg⟩
  · intro h
    let y := g.val*x*g.val⁻¹
    have comm : x*y = y*x := by
      have := mul_inv_eq_one.mp h
      exact mul_inv_eq_iff_eq_mul.mp this
    have ya : y a = a := by
      by_contra h
      exact hS.1 ((mem_conj_support g.val x a).mp (mem_support.mpr h))
    have yb : y b ≠ b := mem_support.mp ((mem_conj_support g.val x b).mpr hS.2)
    have := DFunLike.congr_fun comm a
    change x (y a) = y (x a) at this
    rw [ya] at this
    exact yb this.symm
  · have : I ∩ (g.val*x*g.val⁻¹).support = insert b (J.filter fun i => g.val⁻¹ i ∈ I) := by
      ext i
      rw [mem_inter, mem_conj_support, mem_insert, mem_filter, mem_erase, mem_erase]
      constructor
      · rintro ⟨h1,h2⟩
        by_cases e : i = b
        · exact Or.inl e
        · refine Or.inr ⟨⟨e,fun e' => ?_,h1⟩,h2⟩
          rw [e'] at h2
          exact hS.1 h2
      · rintro (rfl|⟨⟨_,_,h1⟩,h2⟩)
        · exact ⟨bI,hS.2⟩
        · exact ⟨h1,h2⟩
    change (I ∩ _).card = _
    rw [this, card_insert_of_notMem]
    intro h
    exact (mem_erase.mp (mem_filter.mp h).1).1 rfl

/-- A doubly transitive group without the alternating group moves many points. -/
theorem moves_many (two : MulAction.IsMultiplyPretransitive G α 2)
    (na : ¬alternatingGroup α ≤ G) {x : Equiv.Perm α} (xG : x ∈ G) (hx : x ≠ 1) :
    Fintype.card α < 8*x.support.card := by
  have prim : MulAction.IsPreprimitive G α := MulAction.isPreprimitive_of_is_two_pretransitive two
  have two' : ∀ {a b c d : α}, a ≠ b → c ≠ d → ∃ g : G, g.val a = c ∧ g.val b = d :=
    fun h h' => MulAction.is_two_pretransitive_iff.mp two h h'
  by_contra! small
  let P := (univ : Finset (Equiv.Perm α)).filter fun y => y ∈ G ∧ y ≠ 1
  obtain ⟨y,hy,hmin⟩ := exists_min_image P (fun y => y.support.card)
    ⟨x,mem_filter.mpr ⟨mem_univ _,xG,hx⟩⟩
  obtain ⟨_,yG,y1⟩ := mem_filter.mp hy
  have hle : 8*y.support.card ≤ Fintype.card α :=
    (Nat.mul_le_mul_left 8 (hmin x (mem_filter.mpr ⟨mem_univ _,xG,hx⟩))).trans small
  have u2 : 2 ≤ y.support.card := two_le_card_support_of_ne_one y1
  obtain ⟨g,ne,k,hk,hq⟩ := rare_conjugate two' y1 (by omega)
  let w := y*(g.val*y*g.val⁻¹)*y⁻¹*(g.val*y*g.val⁻¹)⁻¹
  have wG : w ∈ G := G.mul_mem (G.mul_mem (G.mul_mem yG
    (G.mul_mem (G.mul_mem g.property yG) (G.inv_mem g.property))) (G.inv_mem yG))
    (G.inv_mem (G.mul_mem (G.mul_mem g.property yG) (G.inv_mem g.property)))
  have w3 : w.support.card ≤ 3*(k+1) := by rw [← hk]; exact commutator_card _ _
  have wm := hmin w (mem_filter.mpr ⟨mem_univ _,wG,ne⟩)
  have w2 : 2 ≤ w.support.card := two_le_card_support_of_ne_one ne
  have k0 : k = 0 := by
    by_contra h
    obtain ⟨u,hu⟩ : ∃ u, y.support.card = u+2 := ⟨_,(Nat.sub_add_cancel u2).symm⟩
    rw [hu] at hq hle wm
    have h7 : 7*(u+2) ≤ Fintype.card α - (u+2) := by omega
    have h8 := (Nat.mul_le_mul_left k h7).trans hq
    have : u+2-1 = u+1 := by omega
    rw [this, Nat.add_sub_cancel] at h8
    have : u+2 ≤ 3*(k+1) := wm.trans w3
    have k1 : 1 ≤ k := by omega
    nlinarith
  rw [k0] at w3
  rcases (show w.support.card = 2 ∨ w.support.card = 3 by omega) with h | h
  · apply na
    rw [subgroup_eq_top_of_isPreprimitive_of_isSwap_mem prim w (card_support_eq_two.mp h) wG]
    exact le_top
  · exact na (alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem prim
      (card_support_eq_three_iff.mp h) wG)

end Delone
