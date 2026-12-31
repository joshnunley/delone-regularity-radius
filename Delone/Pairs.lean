import Delone.Cover
import Delone.Index
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Block systems, and small bases of doubly transitive groups
whose point stabilizers have few blocks. -/
noncomputable section
namespace Delone
open scoped Classical Pointwise
open Finset

/-- A transitive action that is not primitive has an invariant equal partition. -/
theorem partition {H X : Type*} [Group H] [MulAction H X] [Fintype X]
    [MulAction.IsPretransitive H X] (np : ¬MulAction.IsPreprimitive H X) :
    ∃ (r : Setoid X) (e m : ℕ), (∀ (h : H) (x y : X), r x y → r (h • x) (h • y)) ∧
      2 ≤ e ∧ 2 ≤ m ∧ (∀ x, (univ.filter (r x)).card = e) ∧
      Fintype.card (Quotient r) = m ∧ m*e = Fintype.card X := by
  obtain ⟨B,hB,nt⟩ : ∃ B : Set X, MulAction.IsBlock H B ∧ ¬MulAction.IsTrivialBlock B := by
    by_contra! all
    exact np ⟨fun {B} hB => all B hB⟩
  rw [MulAction.IsTrivialBlock, not_or, Set.not_subsingleton_iff] at nt
  obtain ⟨⟨a,ha,b,hb,ab⟩,nu⟩ := nt
  let r : Setoid X := ⟨fun x y => ∀ h : H, x ∈ h • B ↔ y ∈ h • B,
    fun _ _ => Iff.rfl, fun s h => (s h).symm, fun s t h => (s h).trans (t h)⟩
  have class_eq {x : X} {h : H} (hx : x ∈ h • B) (y : X) : r x y ↔ y ∈ h • B := by
    refine ⟨fun s => (s h).mp hx,fun hy k => ?_⟩
    by_cases e : k • B = h • B
    · rw [e]; exact ⟨fun _ => hy,fun _ => hx⟩
    · have d := hB e
      exact ⟨fun t => absurd hx (Set.disjoint_left.mp d t),
        fun t => absurd hy (Set.disjoint_left.mp d t)⟩
  have inv (h : H) (x y : X) (s : r x y) : r (h • x) (h • y) := by
    intro k
    have t (z : X) : h • z ∈ k • B ↔ z ∈ (h⁻¹*k) • B := by
      rw [mul_smul, Set.mem_smul_set_iff_inv_smul_mem (a := h⁻¹), inv_inv]
    rw [t, t]
    exact s (h⁻¹*k)
  let e := (univ.filter (r a)).card
  have size (x : X) : (univ.filter (r x)).card = e := by
    obtain ⟨h,rfl⟩ := MulAction.exists_smul_eq H a x
    symm
    apply card_bij (fun y _ => h • y)
    · intro y hy; exact mem_filter.mpr ⟨mem_univ _,inv h _ _ (mem_filter.mp hy).2⟩
    · intro _ _ _ _ t; exact MulAction.injective h t
    · intro y hy
      refine ⟨h⁻¹ • y,mem_filter.mpr ⟨mem_univ _,?_⟩,smul_inv_smul _ _⟩
      have := inv h⁻¹ _ _ (mem_filter.mp hy).2
      rwa [inv_smul_smul] at this
  have a1 : a ∈ (1:H) • B := by rwa [one_smul]
  have b1 : b ∈ (1:H) • B := by rwa [one_smul]
  have e2 : 2 ≤ e := by
    have : ({a,b} : Finset X) ⊆ univ.filter (r a) := by
      intro y hy
      rw [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _,(class_eq a1 _).mpr a1⟩
      · exact mem_filter.mpr ⟨mem_univ _,(class_eq a1 _).mpr b1⟩
    have := card_le_card this
    rwa [card_pair ab] at this
  let m := Fintype.card (Quotient r)
  have total : m*e = Fintype.card X := by
    have h := card_eq_sum_card_fiberwise (f := Quotient.mk r) (s := (univ : Finset X))
      (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))
    rw [card_univ] at h
    rw [h]
    have : ∀ q ∈ (univ : Finset (Quotient r)),
        (univ.filter fun x => Quotient.mk r x = q).card = e := by
      intro q _
      induction q using Quotient.inductionOn with | _ x =>
      rw [← size x]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      rw [Quotient.eq]
      exact ⟨fun s => r.symm s,fun s => r.symm s⟩
    rw [sum_congr rfl this, sum_const, card_univ, smul_eq_mul]
  refine ⟨r,e,m,inv,e2,?_,size,rfl,total⟩
  by_contra! small
  have pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨a⟩
  have m1 : m = 1 := by
    have : m ≠ 0 := by intro z; rw [z, zero_mul] at total; omega
    omega
  rw [m1, one_mul] at total
  apply nu
  have full : univ.filter (r a) = univ := eq_univ_of_card _ total
  ext y
  refine ⟨fun _ => Set.mem_univ _,fun _ => ?_⟩
  have : y ∈ univ.filter (r a) := by rw [full]; exact mem_univ y
  have := (class_eq a1 y).mp (mem_filter.mp this).2
  rwa [one_smul] at this

/-- An invariant equivalence relation on the other points, one for every point. -/
structure Local (K : Type*) {γ : Type*} [Group K] [MulAction K γ] [Fintype γ]
    (E : γ → γ → γ → Prop) (e : ℕ) : Prop where
  smul : ∀ (g : K) {z y w}, E z y w → E (g • z) (g • y) (g • w)
  dom : ∀ {z y}, y ≠ z → E z y y
  off : ∀ {z y w}, E z y w → y ≠ z
  symm : ∀ {z y w}, E z y w → E z w y
  trans : ∀ {z y w t}, E z y w → E z w t → E z y t
  size : ∀ {z y}, y ≠ z → (univ.filter (E z y)).card = e

section pairs
variable {K γ : Type*} [Group K] [MulAction K γ] [Fintype γ] {E : γ → γ → γ → Prop} {e m : ℕ}

theorem Local.move (l : Local K E e) (g : K) {z y w : γ} :
    E (g • z) (g • y) (g • w) ↔ E z y w := by
  refine ⟨fun h => ?_,l.smul g⟩
  simpa only [inv_smul_smul] using l.smul g⁻¹ h

/-- Points seeing two given points in one class. -/
theorem Local.together (l : Local K E e) (two : MulAction.IsMultiplyPretransitive K γ 2)
    {y y' : γ} (ne : y ≠ y') : (univ.filter fun z => E z y y').card = e-1 := by
  rw [MulAction.is_two_pretransitive_iff] at two
  let c := fun t => (univ.filter fun z => E z y t).card
  have const {t : γ} (ht : t ≠ y) : c t = c y' := by
    obtain ⟨g,g1,g2⟩ := two ht.symm ne
    apply card_bij (fun z _ => g • z)
    · intro z hz
      have := l.smul g (mem_filter.mp hz).2
      rw [g1, g2] at this
      exact mem_filter.mpr ⟨mem_univ _,this⟩
    · intro _ _ _ _ s; exact MulAction.injective g s
    · intro z hz
      refine ⟨g⁻¹ • z,mem_filter.mpr ⟨mem_univ _,(l.move g).mp ?_⟩,smul_inv_smul _ _⟩
      rw [g1, g2, smul_inv_smul]
      exact (mem_filter.mp hz).2
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ.erase y) (t := univ.erase y) (fun t z => E z y t)
  have left (t : γ) (ht : t ∈ univ.erase y) :
      ((univ.erase y).bipartiteAbove (fun t z => E z y t) t).card = c y' := by
    rw [← const (mem_erase.mp ht).1]
    apply congrArg card
    ext z
    simp only [bipartiteAbove, mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨fun h => h.2,fun h => ⟨(l.off h).symm,h⟩⟩
  have right (z : γ) (hz : z ∈ univ.erase y) :
      ((univ.erase y).bipartiteBelow (fun t z => E z y t) z).card = e-1 := by
    have yz : y ≠ z := (mem_erase.mp hz).1.symm
    rw [← l.size yz, ← card_erase_of_mem (mem_filter.mpr ⟨mem_univ y,l.dom yz⟩)]
    apply congrArg card
    ext t
    simp only [bipartiteBelow, mem_filter, mem_erase, mem_univ, and_true, true_and]
  rw [sum_congr rfl left, sum_congr rfl right, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨y',mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩) h

/-- Pairs telling two points apart. -/
theorem Local.apart (l : Local K E e) (two : MulAction.IsMultiplyPretransitive K γ 2)
    {y y' : γ} (ne : y ≠ y') : (Fintype.card γ - 1 - (e-1))*e ≤
      (univ.filter fun p : γ × γ => E p.1 y p.2 ∧ ¬E p.1 y' p.2).card := by
  let Z := univ.erase y \ univ.filter fun z => E z y y'
  have cz : Fintype.card γ - 1 - (e-1) ≤ Z.card := by
    rw [← l.together two ne, ← card_univ, ← card_erase_of_mem (mem_univ y)]
    exact le_card_sdiff _ _
  have cs : (Z.sigma fun z => univ.filter (E z y)).card = Z.card*e := by
    rw [card_sigma, sum_congr rfl (fun z hz => l.size
      (mem_erase.mp (mem_sdiff.mp hz).1).1.symm), sum_const, smul_eq_mul]
  apply (Nat.mul_le_mul_right e cz).trans
  rw [← cs]
  apply card_le_card_of_injOn (fun p => (p.1,p.2))
  · rintro ⟨z,w⟩ h
    rw [mem_coe, mem_sigma, mem_sdiff] at h
    have h1 := (mem_filter.mp h.2).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,h1,fun h2 => ?_⟩)
    exact h.1.2 (mem_filter.mpr ⟨mem_univ _,l.trans h1 (l.symm h2)⟩)
  · rintro ⟨z,w⟩ _ ⟨z',w'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl

theorem Local.base (l : Local K E e) (two : MulAction.IsMultiplyPretransitive K γ 2)
    (e2 : 2 ≤ e) (m2 : 2 ≤ m) (total : m*e+1 = Fintype.card γ) :
    ∃ s : Finset γ, s.card ≤ 8*m*(2*lg (Fintype.card γ)+1) ∧
      ∀ g : K, (∀ z ∈ s, g • z = z) → ∀ x : γ, g • x = x := by
  let N := Fintype.card γ
  let a := (N-1-(e-1))*e
  have N1 : N = m*e+1 := total.symm
  have me : 2*e ≤ m*e := Nat.mul_le_mul_right _ m2
  have pos : 0 < a := Nat.mul_pos (by omega) (by omega)
  have hq : Fintype.card (γ × γ) ≤ (4*m)*a := by
    rw [Fintype.card_prod]
    change N*N ≤ 4*m*((N-1-(e-1))*e)
    obtain ⟨u,hu⟩ : ∃ u, N-1-(e-1) = u ∧ N ≤ 2*u := ⟨_,rfl,by omega⟩
    rw [hu.1]
    have h1 : N ≤ 2*(m*e) := by omega
    calc N*N ≤ (2*(m*e))*(2*u) := Nat.mul_le_mul h1 hu.2
      _ = _ := by ring
  have : Nonempty γ := Fintype.card_pos_iff.mp (by omega)
  let P := (univ : Finset (γ × γ)).filter fun p => p.1 ≠ p.2
  obtain ⟨f,hf⟩ := hit (ι := P) (U := γ × γ)
    (fun p => univ.filter fun q : γ × γ => E q.1 p.val.1 q.2 ∧ ¬E q.1 p.val.2 q.2)
    (a := a) (q := 4*m) (l := 2*lg N+1) pos
    (fun p => l.apart two (mem_filter.mp p.property).2) hq (by
      rw [Fintype.card_coe]
      apply lt_of_le_of_lt (card_le_univ _)
      rw [Fintype.card_prod, pow_succ, mul_comm 2, pow_mul, sq]
      have h1 := Nat.mul_le_mul (le_lg N) (le_lg N)
      change N*N < _
      have : 0 < N*N := Nat.mul_pos (by omega) (by omega)
      omega)
  refine ⟨univ.image (fun k => (f k).1) ∪ univ.image (fun k => (f k).2),?_,fun g hg x => ?_⟩
  · apply (card_union_le _ _).trans
    have h1 := card_image_le (s := univ) (f := fun k => (f k).1)
    have h2 := card_image_le (s := univ) (f := fun k => (f k).2)
    rw [card_univ, Fintype.card_fin] at h1 h2
    have : 8*m*(2*lg N+1) = 4*m*(2*lg N+1) + 4*m*(2*lg N+1) := by ring
    change _ ≤ 8*m*(2*lg N+1)
    omega
  · by_contra b
    obtain ⟨k,hk⟩ := hf ⟨(x,g • x),mem_filter.mpr ⟨mem_univ _,fun h => b h.symm⟩⟩
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hk
    apply h2
    have := l.smul g h1
    rwa [hg _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k))),
      hg _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))] at this

/-- Transport of a block system of one point stabilizer to every point. -/
def spread (x : γ) (r : Setoid (SubMulAction.ofStabilizer K x)) (z y w : γ) : Prop :=
  ∃ (g : K) (a b : SubMulAction.ofStabilizer K x), g • z = x ∧ g • y = a.val ∧ g • w = b.val ∧ r a b

theorem spread_local [MulAction.IsPretransitive K γ] (x : γ)
    (r : Setoid (SubMulAction.ofStabilizer K x))
    (inv : ∀ (h : MulAction.stabilizer K x) (a b : SubMulAction.ofStabilizer K x),
      r a b → r (h • a) (h • b))
    (size : ∀ a, (univ.filter (r a)).card = e) : Local K (spread x r) e := by
  have mv {g g' : K} {z y : γ} {a a' : SubMulAction.ofStabilizer K x} (h : g • z = x)
      (h' : g' • z = x) (ha : g • y = a.val) (ha' : g' • y = a'.val) :
      ∃ k : MulAction.stabilizer K x, k.val = g'*g⁻¹ ∧ k • a = a' := by
    have : (g'*g⁻¹) • x = x := by rw [mul_smul, inv_smul_eq_iff.mpr h.symm, h']
    refine ⟨⟨g'*g⁻¹,this⟩,rfl,Subtype.ext ?_⟩
    change (g'*g⁻¹) • a.val = a'.val
    rw [mul_smul, inv_smul_eq_iff.mpr ha.symm, ha']
  have good {z y : γ} (h : y ≠ z) {g : K} (hg : g • z = x) :
      ∃ a : SubMulAction.ofStabilizer K x, g • y = a.val :=
    ⟨⟨g • y,(SubMulAction.mem_ofStabilizer_iff K x).mpr fun e =>
      h (MulAction.injective g (e.trans hg.symm))⟩,rfl⟩
  constructor
  · rintro g z y w ⟨k,a,b,h1,h2,h3,h4⟩
    exact ⟨k*g⁻¹,a,b,by rw [mul_smul,inv_smul_smul,h1],by rw [mul_smul,inv_smul_smul,h2],
      by rw [mul_smul,inv_smul_smul,h3],h4⟩
  · intro z y h
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq K z x
    obtain ⟨a,ha⟩ := good h hg
    exact ⟨g,a,a,hg,ha,ha,r.refl _⟩
  · rintro z _ w ⟨g,a,b,h1,h2,_,_⟩ rfl
    exact (SubMulAction.mem_ofStabilizer_iff K x).mp a.property (h2.symm.trans h1)
  · rintro z y w ⟨g,a,b,h1,h2,h3,h4⟩
    exact ⟨g,b,a,h1,h3,h2,r.symm h4⟩
  · rintro z y w t ⟨g,a,b,h1,h2,h3,h4⟩ ⟨g',b',c,h1',h2',h3',h4'⟩
    obtain ⟨k,hk,kb⟩ := mv h1 h1' h3 h2'
    have ka : g' • y = (k • a).val := by
      change _ = k.val • a.val
      rw [hk, mul_smul, inv_smul_eq_iff.mpr h2.symm]
    exact ⟨g',k • a,c,h1',ka,h3',r.trans (kb ▸ inv k _ _ h4) h4'⟩
  · intro z y h
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq K z x
    obtain ⟨a,ha⟩ := good h hg
    rw [← size a]
    symm
    apply card_bij (fun b _ => g⁻¹ • b.val)
    · intro b hb
      exact mem_filter.mpr ⟨mem_univ _,g,a,b,hg,ha,smul_inv_smul _ _,(mem_filter.mp hb).2⟩
    · intro b _ b' _ s
      exact Subtype.ext (MulAction.injective g⁻¹ s)
    · intro w hw
      obtain ⟨_,g',a',b',h1,h2,h3,h4⟩ := mem_filter.mp hw
      obtain ⟨k,hk,ka⟩ := mv h1 hg h2 ha
      refine ⟨k • b',mem_filter.mpr ⟨mem_univ _,ka ▸ inv k _ _ h4⟩,?_⟩
      change g⁻¹ • (k.val • b'.val) = w
      rw [hk, ← h3, mul_smul, inv_smul_smul, inv_smul_smul]

end pairs
end Delone
