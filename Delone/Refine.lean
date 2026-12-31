import Delone.Splitting

/-! A permuted decomposition with the largest number of summands has primitive
setwise stabilizers. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset Module
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {G : Type*} [Group G] (ρ : G →* Iso V)

/-- The setwise stabilizer of a subspace. -/
def keep (W : Submodule ℂ V) : Subgroup G where
  carrier := {g | mv (ρ g) W = W}
  one_mem' := by change mv (ρ 1) W = W; rw [map_one, mv_one]
  mul_mem' := by
    intro a b (ha : mv (ρ a) W = W) (hb : mv (ρ b) W = W)
    change mv (ρ (a*b)) W = W
    rw [map_mul, mv_mul, hb, ha]
  inv_mem' := by
    intro a (ha : mv (ρ a) W = W)
    change mv (ρ a⁻¹) W = W
    rw [map_inv]
    nth_rw 1 [← ha]
    exact mv_inv_cancel _ _

/-- The action of the setwise stabilizer. -/
def onBlock (W : Submodule ℂ V) : keep ρ W →* Iso W where
  toFun g := onSub (ρ g.val) g.property
  map_one' := by
    apply LinearIsometryEquiv.ext; intro w; apply Subtype.ext
    change ρ 1 w = w
    rw [map_one]; rfl
  map_mul' a b := by
    apply LinearIsometryEquiv.ext; intro w; apply Subtype.ext
    change ρ (a.val*b.val) w = _
    rw [map_mul]; rfl

/-- A finite decomposition permuted by the group. -/
structure Permuted (S : Finset (Submodule ℂ V)) : Prop where
  split : Splitting (S : Set (Submodule ℂ V))
  move : ∀ g, ∀ W ∈ S, mv (ρ g) W ∈ S

variable {ρ}

theorem parts_sum {S : Finset (Submodule ℂ V)} (h : Splitting (S : Set (Submodule ℂ V))) :
    ∑ W ∈ S, finrank ℂ W = finrank ℂ V := by
  have i : iSupIndep (fun W : S => W.val) := (sSupIndep_iff _).mp h.1
  have t : ⨆ W : S, W.val = ⊤ := by rw [← h.2.1, sSup_eq_iSup']; rfl
  rw [← sum_coe_sort S (fun W => finrank ℂ W)]
  exact le_antisymm (finrank_sum_le i) (finrank_le_sum t)

theorem parts_le {S : Finset (Submodule ℂ V)} (h : Splitting (S : Set (Submodule ℂ V))) :
    S.card ≤ finrank ℂ V := by
  rw [← parts_sum h, card_eq_sum_ones]
  apply sum_le_sum
  intro W hW
  have : W ≠ ⊥ := fun e => h.2.2 (e ▸ hW)
  exact Nat.one_le_iff_ne_zero.mpr fun e => this (Submodule.finrank_eq_zero.mp e)

theorem parts_of_sum {S : Finset (Submodule ℂ V)} (t : sSup (S : Set (Submodule ℂ V)) = ⊤)
    (b : ⊥ ∉ S) (le : ∑ W ∈ S, finrank ℂ W ≤ finrank ℂ V) :
    Splitting (S : Set (Submodule ℂ V)) := by
  refine ⟨(sSupIndep_iff _).mpr ?_,t,b⟩
  apply indep_of_finrank (A := fun W : S => W.val)
  · rw [← t, sSup_eq_iSup']; rfl
  · rwa [sum_coe_sort S (fun W => finrank ℂ W)]

omit [FiniteDimensional ℂ V] in
theorem parts_unique {S : Finset (Submodule ℂ V)} (h : Splitting (S : Set (Submodule ℂ V)))
    {W X Y : Submodule ℂ V} (hW : W ∈ S) (hX : X ∈ S) (ne : Y ≠ ⊥) (yw : Y ≤ W) (yx : Y ≤ X) :
    W = X := by
  by_contra e
  have : Disjoint W X := h.1.pairwiseDisjoint hW hX e
  exact ne (bot_unique (this yw yx))

/-- A decomposition of one block refines the whole decomposition. -/
theorem refine_block [Finite G] {S : Finset (Submodule ℂ V)} (h : Permuted ρ S)
    {W : Submodule ℂ V} (hW : W ∈ S) (np : ¬Primitive (onBlock ρ W).range) :
    ∃ S' : Finset (Submodule ℂ V), Permuted ρ S' ∧ S.card < S'.card := by
  have := Fintype.ofFinite G
  unfold Primitive at np
  push Not at np
  obtain ⟨T,ht,perm,big⟩ := np
  have fin : T.Finite := WellFoundedGT.finite_of_sSupIndep ht.1
  let up : Submodule ℂ W → Submodule ℂ V := fun X => X.map W.subtype
  have upi : Function.Injective up := Submodule.map_injective_of_injective W.injective_subtype
  let T' : Finset (Submodule ℂ V) := fin.toFinset.image up
  have mem' {X : Submodule ℂ V} : X ∈ T' ↔ ∃ Y ∈ T, up Y = X := by
    simp [T']
  have supT : sSup (T' : Set (Submodule ℂ V)) = W := by
    have : (T' : Set (Submodule ℂ V)) = up '' T := by ext X; rw [mem_coe, mem']; rfl
    rw [this, sSup_image', ← Submodule.map_iSup, ← sSup_eq_iSup', ht.2.1, Submodule.map_top,
      Submodule.range_subtype]
  have leT {X : Submodule ℂ V} (hX : X ∈ T') : X ≤ W := supT ▸ le_sSup (mem_coe.mpr hX)
  have botT {X : Submodule ℂ V} (hX : X ∈ T') : X ≠ ⊥ := by
    obtain ⟨Y,hY,rfl⟩ := mem'.mp hX
    intro e
    have : Y = ⊥ := upi (e.trans (Submodule.map_bot _).symm)
    exact ht.2.2 (this ▸ hY)
  have sumT : ∑ X ∈ T', finrank ℂ X = finrank ℂ W := by
    rw [sum_image (fun _ _ _ _ e => upi e)]
    rw [sum_congr rfl (fun X _ => Submodule.finrank_map_subtype_eq W _)]
    apply parts_sum
    rwa [Set.Finite.coe_toFinset]
  have twoT : 2 ≤ T'.card := by
    rw [card_image_of_injective _ upi]
    obtain ⟨X,hX,Y,hY,ne⟩ := big
    exact one_lt_card.mpr ⟨X,fin.mem_toFinset.mpr hX,Y,fin.mem_toFinset.mpr hY,ne⟩
  have invT {g : G} (hg : mv (ρ g) W = W) {X : Submodule ℂ V} (hX : X ∈ T') :
      mv (ρ g) X ∈ T' := by
    obtain ⟨Y,hY,rfl⟩ := mem'.mp hX
    refine mem'.mpr ⟨_,perm _ ⟨⟨g,hg⟩,rfl⟩ Y hY,?_⟩
    ext v
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩; exact ⟨w,⟨w,hw,rfl⟩,rfl⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩; exact ⟨_,⟨w,hw,rfl⟩,rfl⟩
  let O := S.filter fun U => ∀ g : G, mv (ρ g) W ≠ U
  let N := (univ ×ˢ T').image fun p : G × Submodule ℂ V => mv (ρ p.1) p.2
  have memN {X : Submodule ℂ V} : X ∈ N ↔ ∃ g : G, ∃ Y ∈ T', mv (ρ g) Y = X := by
    simp only [N, mem_image, mem_product, mem_univ, true_and, Prod.exists]
  let S' := O ∪ N
  have bot : ⊥ ∉ S' := by
    intro hb
    rcases mem_union.mp hb with hb | hb
    · exact h.split.2.2 (mem_filter.mp hb).1
    · obtain ⟨g,Y,hY,e⟩ := memN.mp hb
      exact botT hY (mv_inj (e.trans (mv_bot _).symm))
  have parent {X : Submodule ℂ V} (hX : X ∈ S') : ∃ U ∈ S, X ≤ U := by
    rcases mem_union.mp hX with hX | hX
    · exact ⟨X,(mem_filter.mp hX).1,le_rfl⟩
    · obtain ⟨g,Y,hY,rfl⟩ := memN.mp hX
      exact ⟨_,h.move g W hW,mv_mono _ (leT hY)⟩
  let F := fun U => S'.filter (· ≤ U)
  have cover : S' = S.biUnion F := by
    ext X
    rw [mem_biUnion]
    constructor
    · intro hX
      obtain ⟨U,hU,le⟩ := parent hX
      exact ⟨U,hU,mem_filter.mpr ⟨hX,le⟩⟩
    · rintro ⟨U,_,hX⟩; exact (mem_filter.mp hX).1
  have disj : (S : Set (Submodule ℂ V)).PairwiseDisjoint F := by
    intro U hU U' hU' ne
    apply disjoint_left.mpr
    intro X h1 h2
    obtain ⟨h1,l1⟩ := mem_filter.mp h1
    obtain ⟨_,l2⟩ := mem_filter.mp h2
    exact ne (parts_unique h.split hU hU' (fun e => bot (e ▸ h1)) l1 l2)
  have orbit (g : G) : F (mv (ρ g) W) = T'.image (mv (ρ g)) := by
    ext X
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hX,le⟩
      have Xb : X ≠ ⊥ := fun e => bot (e ▸ hX)
      rcases mem_union.mp hX with hX | hX
      · obtain ⟨h1,h2⟩ := mem_filter.mp hX
        exact absurd (parts_unique h.split (h.move g W hW) h1 Xb le le_rfl) (h2 g)
      · obtain ⟨k,Y,hY,rfl⟩ := memN.mp hX
        have e := parts_unique h.split (h.move g W hW) (h.move k W hW) Xb le (mv_mono _ (leT hY))
        have st : mv (ρ (g⁻¹*k)) W = W := by
          rw [map_mul, mv_mul, ← e, map_inv, mv_inv_cancel]
        refine ⟨_,invT st hY,?_⟩
        rw [map_mul, mv_mul, map_inv, mv_cancel_inv]
    · rintro ⟨Y,hY,rfl⟩
      exact ⟨mem_union_right _ (memN.mpr ⟨g,Y,hY,rfl⟩),mv_mono _ (leT hY)⟩
  have single {U : Submodule ℂ V} (hU : U ∈ O) : F U = {U} := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hU
    ext X
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hX,le⟩
      have Xb : X ≠ ⊥ := fun e => bot (e ▸ hX)
      rcases mem_union.mp hX with hX | hX
      · exact parts_unique h.split (mem_filter.mp hX).1 h1 Xb le_rfl le
      · obtain ⟨k,Y,hY,rfl⟩ := memN.mp hX
        exact absurd (parts_unique h.split (h.move k W hW) h1 Xb (mv_mono _ (leT hY)) le) (h2 k)
    · rintro rfl
      exact ⟨mem_union_left _ hU,le_rfl⟩
  have type (U : Submodule ℂ V) (hU : U ∈ S) : U ∈ O ∨ ∃ g : G, mv (ρ g) W = U := by
    by_cases e : ∃ g : G, mv (ρ g) W = U
    · exact Or.inr e
    · push Not at e; exact Or.inl (mem_filter.mpr ⟨hU,e⟩)
  have sums (U : Submodule ℂ V) (hU : U ∈ S) : ∑ X ∈ F U, finrank ℂ X = finrank ℂ U := by
    rcases type U hU with hO | ⟨g,rfl⟩
    · rw [single hO, sum_singleton]
    · rw [orbit, sum_image (fun _ _ _ _ e => mv_inj e), mv_finrank, ← sumT]
      exact sum_congr rfl fun X _ => mv_finrank _ _
  have cards (U : Submodule ℂ V) (hU : U ∈ S) : 1 ≤ (F U).card := by
    rcases type U hU with hO | ⟨g,rfl⟩
    · rw [single hO, card_singleton]
    · rw [orbit, card_image_of_injective _ (fun _ _ e => mv_inj e)]; omega
  refine ⟨S',⟨parts_of_sum ?_ bot ?_,?_⟩,?_⟩
  · apply top_unique
    rw [← h.split.2.1]
    apply sSup_le
    intro U hU
    rcases type U hU with hO | ⟨g,rfl⟩
    · exact le_sSup (mem_coe.mpr (mem_union_left _ hO))
    · rw [← supT, mv_sSup]
      apply sSup_le
      rintro _ ⟨Y,hY,rfl⟩
      exact le_sSup (mem_coe.mpr (mem_union_right _ (memN.mpr ⟨g,Y,hY,rfl⟩)))
  · rw [cover, sum_biUnion disj, sum_congr rfl sums, parts_sum h.split]
  · intro g X hX
    rcases mem_union.mp hX with hX | hX
    · obtain ⟨h1,h2⟩ := mem_filter.mp hX
      refine mem_union_left _ (mem_filter.mpr ⟨h.move g X h1,fun k e => h2 (g⁻¹*k) ?_⟩)
      rw [map_mul, mv_mul, e, map_inv, mv_inv_cancel]
    · obtain ⟨k,Y,hY,rfl⟩ := memN.mp hX
      exact mem_union_right _ (memN.mpr ⟨g*k,Y,hY,by rw [map_mul, mv_mul]⟩)
  · rw [cover, card_biUnion disj, card_eq_sum_ones]
    apply sum_lt_sum cards
    refine ⟨W,hW,?_⟩
    have := orbit 1
    rw [map_one, mv_one] at this
    rw [this, card_image_of_injective _ (fun _ _ e => mv_inj e)]
    omega

/-- Some permuted decomposition has primitive stabilizers on every summand. -/
theorem primitive_blocks [Finite G] (ρ : G →* Iso V) :
    ∃ S : Finset (Submodule ℂ V), Permuted ρ S ∧ ∀ W ∈ S, Primitive (onBlock ρ W).range := by
  have main (k : ℕ) : ∀ S : Finset (Submodule ℂ V), Permuted ρ S → finrank ℂ V ≤ S.card + k →
      ∃ S : Finset (Submodule ℂ V), Permuted ρ S ∧ ∀ W ∈ S, Primitive (onBlock ρ W).range := by
    induction k with
    | zero =>
      intro S h le
      refine ⟨S,h,fun W hW => ?_⟩
      by_contra np
      obtain ⟨S',h',lt⟩ := refine_block h hW np
      have := parts_le h'.split
      omega
    | succ k ih =>
      intro S h le
      by_cases all : ∀ W ∈ S, Primitive (onBlock ρ W).range
      · exact ⟨S,h,all⟩
      push Not at all
      obtain ⟨W,hW,np⟩ := all
      obtain ⟨S',h',lt⟩ := refine_block h hW np
      exact ih S' h' (by omega)
  let S0 : Finset (Submodule ℂ V) := {⊤} \ {⊥}
  apply main (finrank ℂ V) S0 _ (Nat.le_add_left _ _)
  have S0top {W : Submodule ℂ V} (h : W ∈ S0) : W = ⊤ := mem_singleton.mp (mem_sdiff.mp h).1
  refine ⟨parts_of_sum ?_ (by simp [S0]) ?_,fun g W hW => ?_⟩
  · by_cases e : (⊤ : Submodule ℂ V) = ⊥
    · exact top_unique (e ▸ bot_le)
    · exact top_unique (le_sSup (mem_coe.mpr (mem_sdiff.mpr
        ⟨mem_singleton_self _,fun h => e (mem_singleton.mp h)⟩)))
  · apply (sum_le_sum_of_subset (sdiff_subset)).trans
    rw [sum_singleton, finrank_top]
  · rwa [S0top hW, mv_top, ← S0top hW]

end Delone
