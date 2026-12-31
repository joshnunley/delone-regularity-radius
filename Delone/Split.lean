import Delone.Cover
import Delone.Index
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Babai's argument for primitive actions that are not doubly transitive.
Every pair of points is separated by many points, so a small random set is a base. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset
variable {G : Type*} [Group G] {β : Type*} [Fintype β] [MulAction G β]

/-- Points whose stabilizer does not move x to y. -/
def split (G : Type*) [Group G] [MulAction G β] (x y : β) : Finset β :=
  univ.filter fun z => ∀ g : G, g • z = z → g • x ≠ y

theorem mem_split {x y z : β} : z ∈ split G x y ↔ ∀ g : G, g • z = z → g • x ≠ y := by
  simp [split]

theorem notMem_split {x y z : β} : z ∉ split G x y ↔ ∃ g : G, g • z = z ∧ g • x = y := by
  simp [split]

theorem split_self (x : β) : split G x x = ∅ :=
  eq_empty_of_forall_notMem fun _ => notMem_split.mpr ⟨1,one_smul _ _,one_smul _ _⟩

theorem split_symm (x y : β) : split G x y = split G y x := by
  ext z
  apply not_iff_not.mp
  rw [notMem_split, notMem_split]
  constructor <;> rintro ⟨g,a,b⟩ <;>
    exact ⟨g⁻¹, by rw [inv_smul_eq_iff, a], by rw [inv_smul_eq_iff, b]⟩

theorem split_tri (x y w : β) : split G x w ⊆ split G x y ∪ split G y w := by
  intro z hz
  by_contra b
  rw [mem_union, not_or, notMem_split, notMem_split] at b
  obtain ⟨⟨g,a,e⟩,⟨h,a',e'⟩⟩ := b
  exact mem_split.mp hz (h*g) (by rw [mul_smul, a, a']) (by rw [mul_smul, e, e'])

theorem split_card (g : G) (x y : β) : (split G (g • x) (g • y)).card = (split G x y).card := by
  symm
  apply card_bij (fun z _ => g • z)
  · intro z hz
    rw [mem_split] at *
    intro k hk e
    apply hz (g⁻¹*k*g)
    · rw [mul_smul, mul_smul, hk, inv_smul_smul]
    · rw [mul_smul, mul_smul, e, inv_smul_smul]
  · intro _ _ _ _ e
    exact MulAction.injective g e
  · intro z hz
    refine ⟨g⁻¹ • z, ?_, smul_inv_smul _ _⟩
    rw [mem_split] at *
    intro k hk e
    apply hz (g*k*g⁻¹)
    · rw [mul_smul, mul_smul, hk, smul_inv_smul]
    · rw [mul_smul, mul_smul, inv_smul_smul, e]

/-- The undirected orbital graph of a pair. -/
def orbital (G : Type*) [Group G] [MulAction G β] (x y : β) : SimpleGraph β where
  Adj u v := u ≠ v ∧ ((∃ g : G, g • x = u ∧ g • y = v) ∨ ∃ g : G, g • x = v ∧ g • y = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {x y : β}

omit [Fintype β] in
theorem orbital_smul (g : G) {u v : β} (h : (orbital G x y).Adj u v) :
    (orbital G x y).Adj (g • u) (g • v) := by
  refine ⟨fun e => h.1 (MulAction.injective g e), ?_⟩
  rcases h.2 with ⟨k,a,b⟩|⟨k,a,b⟩
  · exact Or.inl ⟨g*k, by rw [mul_smul,a], by rw [mul_smul,b]⟩
  · exact Or.inr ⟨g*k, by rw [mul_smul,a], by rw [mul_smul,b]⟩

def orbitalHom (g : G) : orbital G x y →g orbital G x y := ⟨(g • ·), fun h => orbital_smul g h⟩

theorem orbital_card {u v : β} (h : (orbital G x y).Adj u v) :
    (split G u v).card = (split G x y).card := by
  rcases h.2 with ⟨k,a,b⟩|⟨k,a,b⟩
  · rw [← a, ← b, split_card]
  · rw [← a, ← b, split_symm, split_card]

theorem walk_split {u v : β} (p : (orbital G x y).Walk u v) :
    (split G u v).card ≤ p.length * (split G x y).card := by
  induction p with
  | nil => simp [split_self]
  | @cons u v w h p ih =>
    apply (card_le_card (split_tri u v w)).trans
    apply (card_union_le _ _).trans
    rw [orbital_card h, SimpleGraph.Walk.length_cons, add_mul, one_mul, add_comm]
    exact Nat.add_le_add_right ih _

omit [Fintype β] in
theorem orbital_reach (g : G) {u v : β} (h : (orbital G x y).Reachable u v) :
    (orbital G x y).Reachable (g • u) (g • v) := h.map (orbitalHom g)

omit [Fintype β] in
theorem orbital_connected [MulAction.IsPreprimitive G β] (ne : x ≠ y) :
    (orbital G x y).Connected := by
  let B : Set β := {v | (orbital G x y).Reachable x v}
  have block : MulAction.IsBlock G B := by
    rw [MulAction.isBlock_iff_smul_eq_of_mem]
    intro g a ha hg
    have h1 : (orbital G x y).Reachable x (g • x) := hg.trans (orbital_reach g ha).symm
    ext w
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · intro h
      have := orbital_reach g h
      rw [smul_inv_smul] at this
      exact h1.trans this
    · intro h
      have := orbital_reach g⁻¹ (h1.symm.trans h)
      rwa [inv_smul_smul] at this
  have adj : (orbital G x y).Adj x y := ⟨ne, Or.inl ⟨1,one_smul _ _,one_smul _ _⟩⟩
  rcases block.subsingleton_or_eq_univ with s|s
  · exact absurd (s (show x ∈ B from SimpleGraph.Reachable.refl x) (show y ∈ B from adj.reachable)) ne
  · have all (v : β) : (orbital G x y).Reachable x v := by
      have : v ∈ B := s ▸ Set.mem_univ v
      exact this
    have : Nonempty β := ⟨x⟩
    exact ⟨fun u v => (all u).symm.trans (all v)⟩

def nbrs (G : Type*) [Group G] [MulAction G β] (x y u : β) : Finset β :=
  univ.filter ((orbital G x y).Adj u)

omit [Fintype β] in
theorem dist_smul (g : G) (c : (orbital G x y).Connected) (u v : β) :
    (orbital G x y).dist (g • u) (g • v) ≤ (orbital G x y).dist u v := by
  obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist u v
  rw [← hp, ← SimpleGraph.Walk.length_map (orbitalHom g) p]
  exact SimpleGraph.dist_le _

/-- A first step on a shortest path is separated from its source by the target. -/
theorem first_step (c : (orbital G x y).Connected) {u v : β}
    (h : 2 ≤ (orbital G x y).dist u v) :
    ∃ w, (orbital G x y).Adj u w ∧ (orbital G x y).dist w v + 1 = (orbital G x y).dist u v ∧
      v ∈ split G u w := by
  obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist u v
  cases p with
  | nil => rw [SimpleGraph.dist_self] at h; omega
  | @cons _ w _ a p =>
    rw [SimpleGraph.Walk.length_cons] at hp
    have l : (orbital G x y).dist w v ≤ p.length := SimpleGraph.dist_le p
    have t : (orbital G x y).dist u v ≤ (orbital G x y).dist u w + (orbital G x y).dist w v :=
      c.dist_triangle
    have one : (orbital G x y).dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr a
    refine ⟨w,a,by omega,mem_split.mpr fun g hg e => ?_⟩
    have s := dist_smul g⁻¹ c w v
    rw [← e, inv_smul_smul, inv_smul_eq_iff.mpr hg.symm, e] at s
    omega

theorem ball_count (c : (orbital G x y).Connected) (u : β) :
    Fintype.card β ≤ 1 + (nbrs G x y u).card + (nbrs G x y u).card * (split G x y).card := by
  have cov : (univ : Finset β) ⊆ ({u} ∪ nbrs G x y u) ∪ (nbrs G x y u).biUnion (split G u) := by
    intro v _
    rw [mem_union, mem_union, mem_singleton]
    by_cases e : v = u
    · exact Or.inl (Or.inl e)
    by_cases a : (orbital G x y).Adj u v
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ _,a⟩))
    right
    have d0 : (orbital G x y).dist u v ≠ 0 := fun h => e (c.dist_eq_zero_iff.mp h).symm
    have d1 : (orbital G x y).dist u v ≠ 1 := fun h => a (SimpleGraph.dist_eq_one_iff_adj.mp h)
    obtain ⟨w,hw,_,hv⟩ := first_step (u := u) (v := v) c (by omega)
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩,hv⟩
  have h := card_le_card cov
  rw [card_univ] at h
  apply h.trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (card_union_le _ _).trans
    rw [card_singleton]
  · apply card_biUnion_le.trans
    apply (sum_le_sum fun w hw => (orbital_card (mem_filter.mp hw).2).le).trans
    rw [sum_const, smul_eq_mul]
    exact le_rfl

theorem far_pair (c : (orbital G x y).Connected) (s : ℕ) :
    ∀ u v : β, (orbital G x y).dist u v = s + 3 → ∃ u' v', (orbital G x y).dist u' v' = 3 := by
  induction s with
  | zero => exact fun u v h => ⟨u,v,h⟩
  | succ s ih =>
    intro u v h
    obtain ⟨w,_,e,_⟩ := first_step c (show 2 ≤ (orbital G x y).dist u v by omega)
    exact ih w v (by omega)

/-- If the orbital graph has diameter at least three, separation is already large. -/
theorem far_count (c : (orbital G x y).Connected) {u v : β}
    (h : (orbital G x y).dist u v = 3) :
    (nbrs G x y u).card ≤ 3 * (split G x y).card := by
  have sub : nbrs G x y u ⊆ split G u v := by
    intro w hw
    have a := (mem_filter.mp hw).2
    refine mem_split.mpr fun g hg e => ?_
    have b := orbital_smul g a
    rw [hg, e] at b
    have t : (orbital G x y).dist u v ≤ (orbital G x y).dist u w + (orbital G x y).dist w v :=
      c.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr a, SimpleGraph.dist_eq_one_iff_adj.mpr b.symm] at t
    omega
  apply (card_le_card sub).trans
  obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist u v
  have := walk_split p
  rwa [hp, h] at this

/-- The orbit of v under the stabilizer of z. -/
def sub (G : Type*) [Group G] [MulAction G β] (z v : β) : Finset β :=
  univ.filter fun w => ∃ g : G, g • z = z ∧ g • v = w

theorem mem_sub {z v w : β} : w ∈ sub G z v ↔ ∃ g : G, g • z = z ∧ g • v = w := by simp [sub]

theorem sub_eq {z v w : β} (h : w ∈ sub G z v) : sub G z w = sub G z v := by
  obtain ⟨g,a,b⟩ := mem_sub.mp h
  ext u
  rw [mem_sub, mem_sub]
  constructor
  · rintro ⟨k,c,d⟩
    exact ⟨k*g,by rw [mul_smul,a,c],by rw [mul_smul,b,d]⟩
  · rintro ⟨k,c,d⟩
    exact ⟨k*g⁻¹,by rw [mul_smul,inv_smul_eq_iff.mpr a.symm,c],
      by rw [mul_smul,inv_smul_eq_iff.mpr b.symm,d]⟩

theorem sub_self (z : β) : sub G z z = {z} := by
  ext w
  rw [mem_sub, mem_singleton]
  constructor
  · rintro ⟨g,a,b⟩; rw [← b, a]
  · rintro rfl; exact ⟨1,one_smul _ _,one_smul _ _⟩

theorem self_sub (z v : β) : v ∈ sub G z v := mem_sub.mpr ⟨1,one_smul _ _,one_smul _ _⟩

/-- Two paired suborbits have the same size. -/
theorem paired [MulAction.IsPretransitive G β] (z v : β) :
    (sub G z v).card = (univ.filter fun w => ∃ g : G, g • v = z ∧ g • z = w).card := by
  let r : β → β → Prop := fun a b => ∃ g : G, g • z = a ∧ g • v = b
  have out (a : β) : (univ.bipartiteAbove r a).card = (sub G z v).card := by
    obtain ⟨k,rfl⟩ := MulAction.exists_smul_eq G z a
    symm
    apply card_bij (fun w _ => k • w)
    · intro w hw
      obtain ⟨g,a,b⟩ := mem_sub.mp hw
      exact mem_filter.mpr ⟨mem_univ _,k*g,by rw [mul_smul,a],by rw [mul_smul,b]⟩
    · intro _ _ _ _ e; exact MulAction.injective k e
    · intro w hw
      obtain ⟨_,g,a,b⟩ := mem_filter.mp hw
      exact ⟨k⁻¹ • w,mem_sub.mpr ⟨k⁻¹*g,by rw [mul_smul,a,inv_smul_smul],by rw [mul_smul,b]⟩,
        smul_inv_smul _ _⟩
  have into (b : β) : (univ.bipartiteBelow r b).card =
      (univ.filter fun w => ∃ g : G, g • v = z ∧ g • z = w).card := by
    obtain ⟨k,rfl⟩ := MulAction.exists_smul_eq G z b
    symm
    apply card_bij (fun w _ => k • w)
    · intro w hw
      obtain ⟨_,g,a,b⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_univ _,k*g,by rw [mul_smul,b],by rw [mul_smul,a]⟩
    · intro _ _ _ _ e; exact MulAction.injective k e
    · intro w hw
      obtain ⟨_,g,a,b⟩ := mem_filter.mp hw
      exact ⟨k⁻¹ • w,mem_filter.mpr ⟨mem_univ _,k⁻¹*g,by rw [mul_smul,b,inv_smul_smul],
        by rw [mul_smul,a]⟩, smul_inv_smul _ _⟩
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ) r
  simp only [out, into, sum_const, card_univ, smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨z⟩) h

/-- Some pair is separated by about the square root of the number of points. -/
theorem some_split [MulAction.IsPreprimitive G β]
    (h : ¬MulAction.IsMultiplyPretransitive G β 2) :
    ∃ u v : β, u ≠ v ∧
      Fintype.card β ≤ 1 + 2*((split G u v).card*((split G u v).card+1)) := by
  rw [MulAction.is_two_pretransitive_iff] at h
  push Not at h
  obtain ⟨a,b,c,d,ab,cd,none⟩ := h
  let n := Fintype.card β
  let P := (univ : Finset (β × β)).filter fun p => p.2 ≠ p.1
  obtain ⟨⟨z,v⟩,hp,hmax⟩ := exists_max_image P (fun p => (sub G p.1 p.2).card)
    ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ab.symm⟩⟩
  have hv : v ≠ z := (mem_filter.mp hp).2
  let M := (sub G z v).card
  have M1 : 1 ≤ M := card_pos.mpr ⟨v,self_sub z v⟩
  have top (p q : β) : (sub G p q).card ≤ M := by
    by_cases e : q = p
    · rw [e, sub_self, card_singleton]; exact M1
    · exact hmax (p,q) (mem_filter.mpr ⟨mem_univ _,e⟩)
  have small {w : β} (hw : w ≠ z) (nw : w ∉ sub G z v) : (sub G z w).card + M + 1 ≤ n := by
    have d1 : Disjoint (sub G z w) (sub G z v) := by
      rw [disjoint_left]
      intro t t1 t2
      exact nw (by rw [← sub_eq t2, sub_eq t1]; exact self_sub z w)
    have d2 : z ∉ sub G z w ∪ sub G z v := by
      rw [mem_union, not_or]
      constructor
      · intro t
        have := self_sub (G := G) z w
        rw [← sub_eq t, sub_self, mem_singleton] at this
        exact hw this
      · intro t
        have := self_sub (G := G) z v
        rw [← sub_eq t, sub_self, mem_singleton] at this
        exact hv this
    have := card_le_univ (insert z (sub G z w ∪ sub G z v))
    rwa [card_insert_of_notMem d2, card_union_of_disjoint d1] at this
  obtain ⟨w,hw,nw⟩ : ∃ w, w ≠ z ∧ w ∉ sub G z v := by
    by_contra! all
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G a z
    obtain ⟨k,hk⟩ := MulAction.exists_smul_eq G c z
    have e1 : g • b ≠ z := fun e => ab (MulAction.injective g (hg.trans e.symm))
    have e2 : k • d ≠ z := fun e => cd (MulAction.injective k (hk.trans e.symm))
    have m1 := all _ e1
    have m2 := all _ e2
    rw [← sub_eq m1] at m2
    obtain ⟨t,t1,t2⟩ := mem_sub.mp m2
    apply none (k⁻¹*t*g)
    · rw [mul_smul, mul_smul, hg, t1, inv_smul_eq_iff, hk]
    · rw [mul_smul, mul_smul, t2, inv_smul_smul]
  have sw := small hw nw
  -- the degree of the orbital graph of (z,w)
  have deg : (nbrs G z w z).card ≤ 2*(n-M-1) := by
    let O := univ.filter fun t => ∃ g : G, g • w = z ∧ g • z = t
    have cov : nbrs G z w z ⊆ sub G z w ∪ O := by
      intro t ht
      obtain ⟨_,_,⟨g,a,b⟩|⟨g,a,b⟩⟩ := mem_filter.mp ht
      · exact mem_union_left _ (mem_sub.mpr ⟨g,a,b⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g,b,a⟩)
    have := (card_le_card cov).trans (card_union_le _ _)
    rw [← paired z w] at this
    omega
  have conn := orbital_connected (G := G) (x := z) (y := w) hw.symm
  have bc := ball_count conn z
  -- the average pair
  obtain ⟨p,q,hpq⟩ : ∃ p q : β, n - M ≤ (split G p q).card := by
    by_contra! less
    let r : β → β × β → Prop := fun t p => t ∈ split G p.1 p.2
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset β)) (t := (univ : Finset (β × β))) r
    have up : ∑ p : β × β, (univ.bipartiteBelow r p).card < (n*n)*(n-M) := by
      have np : 0 < n := Fintype.card_pos_iff.mpr ⟨z⟩
      have : (n*n)*(n-M) = ∑ _p : β × β, (n-M) := by
        rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul]
      rw [this]
      apply sum_lt_sum_of_nonempty ⟨(z,z),mem_univ _⟩
      intro p _
      have : univ.bipartiteBelow r p = split G p.1 p.2 := by
        ext t; simp [bipartiteBelow, r]
      rw [this]
      exact less _ _
    have low (t : β) : n*(n-M) ≤ (univ.bipartiteAbove r t).card := by
      have e : (univ.bipartiteAbove r t).card = ∑ p : β, ((sub G t p)ᶜ).card := by
        rw [← card_sigma]
        apply card_bij (fun p _ => (⟨p.1,p.2⟩ : Σ _ : β, β))
        · intro p hp
          have hp := (mem_filter.mp hp).2
          rw [mem_sigma]
          refine ⟨mem_univ _,mem_compl.mpr fun hq => ?_⟩
          obtain ⟨g,a,b⟩ := mem_sub.mp hq
          exact mem_split.mp hp g a b
        · intro p _ q _ e
          simp only [Sigma.mk.injEq, heq_eq_eq] at e
          exact Prod.ext e.1 e.2
        · rintro ⟨p,q⟩ hq
          rw [mem_sigma] at hq
          refine ⟨(p,q),mem_filter.mpr ⟨mem_univ _,mem_split.mpr fun g a b => ?_⟩,rfl⟩
          exact mem_compl.mp hq.2 (mem_sub.mpr ⟨g,a,b⟩)
      rw [e]
      have : n*(n-M) = ∑ _p : β, (n-M) := by rw [sum_const, card_univ, smul_eq_mul]
      rw [this]
      apply sum_le_sum
      intro p _
      rw [card_compl]
      exact Nat.sub_le_sub_left (top t p) _
    have := sum_le_sum (fun (t : β) (_ : t ∈ univ) => low t)
    rw [sum_const, card_univ, smul_eq_mul, h, ← mul_assoc] at this
    exact absurd this (not_le.mpr up)
  have pne : p ≠ q := by
    rintro rfl
    rw [split_self, card_empty] at hpq
    omega
  let D1 := (split G p q).card
  let D2 := (split G z w).card
  by_cases le : D1 ≤ D2
  · refine ⟨z,w,hw.symm,?_⟩
    change n ≤ 1 + 2*(D2*(D2+1))
    have h1 : (nbrs G z w z).card ≤ 2*D2 := by omega
    have := Nat.mul_le_mul_right (D2+1) h1
    have e : n ≤ 1 + (nbrs G z w z).card*(D2+1) := by
      rw [mul_add, mul_one, add_comm (_*D2)]
      simpa [add_assoc] using bc
    rw [← mul_assoc]
    omega
  · refine ⟨p,q,pne,?_⟩
    change n ≤ 1 + 2*(D1*(D1+1))
    have h1 : (nbrs G z w z).card ≤ 2*D1 := by omega
    have := Nat.mul_le_mul h1 (show D2+1 ≤ D1+1 by omega)
    have e : n ≤ 1 + (nbrs G z w z).card*(D2+1) := by
      rw [mul_add, mul_one, add_comm (_*D2)]
      simpa [add_assoc] using bc
    rw [← mul_assoc]
    omega

/-- Every pair of distinct points is separated by at least about √n points. -/
theorem split_large [MulAction.IsPreprimitive G β]
    (h : ¬MulAction.IsMultiplyPretransitive G β 2) (ne : x ≠ y) :
    Fintype.card β ≤ 1 + 4*(split G x y).card*(2*(split G x y).card+1) := by
  have c := orbital_connected (G := G) ne
  let d := (split G x y).card
  change _ ≤ 1 + 4*d*(2*d+1)
  by_cases far : ∃ u v, 3 ≤ (orbital G x y).dist u v
  · obtain ⟨u,v,huv⟩ := far
    obtain ⟨u',v',e⟩ := far_pair c ((orbital G x y).dist u v - 3) u v (by omega)
    have a := far_count c e
    have b := ball_count c u'
    change _ ≤ 3*d at a
    change _ ≤ 1 + _ + _*d at b
    have := Nat.mul_le_mul_right (d+1) a
    nlinarith
  · push Not at far
    obtain ⟨u,v,_,s⟩ := some_split h
    obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist u v
    have w := walk_split p
    have l : p.length ≤ 2 := by have := far u v; omega
    have t : (split G u v).card ≤ 2*d := w.trans (Nat.mul_le_mul_right _ l)
    have := Nat.mul_le_mul t (Nat.add_le_add_right t 1)
    nlinarith

theorem uniprimitive_base [MulAction.IsPreprimitive G β]
    (h : ¬MulAction.IsMultiplyPretransitive G β 2) :
    ∃ s : Finset β, s.card ≤ (Nat.sqrt (13*Fintype.card β)+1)*(2*lg (Fintype.card β)+1) ∧
      ∀ g : G, (∀ z ∈ s, g • z = z) → ∀ x : β, g • x = x := by
  let n := Fintype.card β
  let P := (univ : Finset (β × β)).filter fun p => p.1 ≠ p.2
  by_cases ne : P.Nonempty
  swap
  · refine ⟨∅,by simp,fun g _ x => ?_⟩
    by_contra b
    exact ne ⟨(g • x,x),mem_filter.mpr ⟨mem_univ _,b⟩⟩
  obtain ⟨⟨x0,y0⟩,h0,hmin⟩ := exists_min_image P (fun p => (split G p.1 p.2).card) ne
  let a := (split G x0 y0).card
  have big := split_large h (mem_filter.mp h0).2
  change n ≤ 1 + 4*a*(2*a+1) at big
  have two : 2 ≤ n := by
    have : 1 < n := Fintype.one_lt_card_iff.mpr ⟨x0,y0,(mem_filter.mp h0).2⟩
    omega
  have pos : 0 < a := by
    by_contra! z
    have : a = 0 := by omega
    rw [this] at big
    omega
  let q := Nat.sqrt (13*n) + 1
  have hq : n ≤ q*a := by
    have s : 13*n < q*q := Nat.lt_succ_sqrt (13*n)
    have t : n ≤ 13*(a*a) := by nlinarith
    by_contra! bad
    have b1 : (q*a)*(q*a) < n*n := Nat.mul_self_lt_mul_self bad
    have b2 : 13*n*(a*a) ≤ (q*q)*(a*a) := Nat.mul_le_mul_right _ s.le
    have b3 : n*n ≤ n*(13*(a*a)) := Nat.mul_le_mul_left _ t
    nlinarith
  have : Nonempty β := ⟨x0⟩
  obtain ⟨f,hf⟩ := hit (ι := P) (U := β) (fun p => split G p.val.1 p.val.2) (a := a) (q := q)
    (l := 2*lg n+1) pos (fun p => hmin p.val p.property) hq (by
      rw [Fintype.card_coe]
      apply lt_of_le_of_lt (card_le_univ _)
      rw [Fintype.card_prod, pow_succ, mul_comm 2, pow_mul, sq]
      have := Nat.mul_le_mul (le_lg n) (le_lg n)
      change n*n < _
      have : 0 < n*n := by positivity
      omega)
  refine ⟨univ.image f,?_,fun g hg x => ?_⟩
  · apply card_image_le.trans
    rw [card_univ, Fintype.card_fin]
  · by_contra b
    obtain ⟨k,hk⟩ := hf ⟨(x,g • x),mem_filter.mpr ⟨mem_univ _,fun e => b e.symm⟩⟩
    exact mem_split.mp hk g (hg _ (mem_image_of_mem f (mem_univ k))) rfl

end Delone
