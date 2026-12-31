import Delone.Linear
import Delone.Automorphisms
import Delone.Involutions
import Delone.Growth
import Delone.Core
import Delone.Refine

/-! Primitive groups of isometries modulo scalars have chains of linear length.
The only cited input is Green's theorem on large primitive groups. -/
noncomputable section
namespace Delone
open scoped Classical
open Finset Module

/-- The scalar isometries. -/
def scalars (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Subgroup (Iso V) where
  carrier := {g | ∃ μ : ℂ, ∀ v, g v = μ • v}
  one_mem' := ⟨1,fun v => (one_smul ℂ v).symm⟩
  mul_mem' := by
    rintro a b ⟨μ,ha⟩ ⟨ν,hb⟩
    exact ⟨μ*ν,fun v => by rw [iso_mul, hb, ha, smul_smul]⟩
  inv_mem' := by
    rintro a ⟨μ,ha⟩
    refine ⟨μ⁻¹,fun v => ?_⟩
    by_cases m : μ = 0
    · have z (u : V) : u = 0 := a.injective (by rw [ha, ha, m, zero_smul, zero_smul])
      rw [z v, map_zero, smul_zero]
    · apply a.injective
      rw [ha (μ⁻¹ • v), smul_smul, mul_inv_cancel₀ m, one_smul]
      change (a*a⁻¹) v = v
      rw [mul_inv_cancel]; rfl

theorem scalars_central {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {a : Iso V}
    (h : a ∈ scalars V) (g : Iso V) : Commute g a := by
  obtain ⟨μ,ha⟩ := h
  apply LinearIsometryEquiv.ext
  intro v
  rw [iso_mul, iso_mul, ha, ha, map_smul]

instance scalars_normal (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    (scalars V).Normal := ⟨fun a h g => by
  rw [(scalars_central h g).eq, mul_inv_cancel_right]; exact h⟩

/-- Green, On the width of transitive sets: bounds on matrix coefficients of finite groups,
Proposition 4.2 in the corrected version arXiv:1802.01904v3. The published proof uses the
classification of finite simple groups.
There are constants such that every finite primitive subgroup of the unitary group in a
large dimension b, whose index over its scalars is at least exp(b/log b), has a normal
subgroup isomorphic to an alternating group of degree at least a constant times b/log⁴ b. -/
def GreenAlternating : Prop :=
  ∃ c b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ P : Subgroup (Iso (EuclideanSpace ℂ (Fin b))),
    Finite P → Primitive P →
    Real.exp (b/Real.log b) ≤ ((scalars (EuclideanSpace ℂ (Fin b))).subgroupOf P).index →
    ∃ n : ℕ, (b:ℝ) ≤ c*(n:ℝ)*(Real.log b)^4 ∧
      ∃ N : Subgroup P, N.Normal ∧ Nonempty (N ≃* alternatingGroup (Fin n))

section transport
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Conjugation by an isometry of spaces. -/
def shift (e : V ≃ₗᵢ[ℂ] W) : Iso V ≃* Iso W where
  toFun g := (e.symm.trans g).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv g := by ext v; simp
  right_inv g := by ext v; simp
  map_mul' g h := by ext v; simp [iso_mul]

theorem shift_apply (e : V ≃ₗᵢ[ℂ] W) (g : Iso V) (v : V) : shift e g (e v) = e (g v) := by
  simp [shift]

theorem shift_scalars (e : V ≃ₗᵢ[ℂ] W) (g : Iso V) : shift e g ∈ scalars W ↔ g ∈ scalars V := by
  constructor
  · rintro ⟨μ,h⟩
    refine ⟨μ,fun v => e.injective ?_⟩
    rw [← shift_apply, h, map_smul]
  · rintro ⟨μ,h⟩
    refine ⟨μ,fun w => ?_⟩
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [shift_apply, h, map_smul]

theorem shift_primitive (e : V ≃ₗᵢ[ℂ] W) {P : Subgroup (Iso V)} (h : Primitive P) :
    Primitive (P.map (shift e).toMonoidHom) := by
  intro S hS perm
  let o : Submodule ℂ W ≃o Submodule ℂ V := Submodule.orderIsoMapComap e.symm.toLinearEquiv
  have om (X : Submodule ℂ W) (v : V) : v ∈ o X ↔ e v ∈ X := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      change e (e.symm w) ∈ X
      rwa [e.apply_symm_apply]
    · intro hv
      exact ⟨e v,hv,e.symm_apply_apply v⟩
  have key : (o '' S).Subsingleton := by
    apply h
    · refine ⟨?_,?_,?_⟩
      · have i := ((sSupIndep_iff _).mp hS.1).map_orderIso o
        have r : Set.range (o ∘ ((↑) : S → Submodule ℂ W)) = o '' S := by
          rw [Set.range_comp, Subtype.range_coe]
        rw [← r]
        exact i.sSupIndep_range
      · rw [sSup_image, ← OrderIso.map_sSup o, hS.2.1, OrderIso.map_top o]
      · rintro ⟨X,hX,z⟩
        have : X = ⊥ := o.injective (z.trans (OrderIso.map_bot o).symm)
        exact hS.2.2 (this ▸ hX)
    · rintro g hg _ ⟨X,hX,rfl⟩
      refine ⟨_,perm (shift e g) ⟨g,hg,rfl⟩ X hX,?_⟩
      ext v
      rw [om, mem_mv, mem_mv]
      constructor
      · rintro ⟨w,hw,ew⟩
        obtain ⟨u,rfl⟩ := e.surjective w
        rw [shift_apply] at ew
        exact ⟨u,(om X u).mpr hw,e.injective ew⟩
      · rintro ⟨u,hu,rfl⟩
        exact ⟨e u,(om X u).mp hu,shift_apply e g u⟩
  intro X hX Y hY
  exact o.injective (key ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩)

end transport

section primitive
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {P : Subgroup (Iso V)}

/-- Green's theorem in any complex inner product space of dimension b. -/
theorem green_transport {c b₀ : ℕ} (green : ∀ b : ℕ, b₀ ≤ b →
      ∀ P : Subgroup (Iso (EuclideanSpace ℂ (Fin b))), Finite P → Primitive P →
      Real.exp (b/Real.log b) ≤ ((scalars (EuclideanSpace ℂ (Fin b))).subgroupOf P).index →
      ∃ n : ℕ, (b:ℝ) ≤ c*(n:ℝ)*(Real.log b)^4 ∧
        ∃ N : Subgroup P, N.Normal ∧ Nonempty (N ≃* alternatingGroup (Fin n)))
    (large : b₀ ≤ finrank ℂ V) [Finite P] (prim : Primitive P)
    (big : Real.exp (finrank ℂ V/Real.log (finrank ℂ V)) ≤ ((scalars V).subgroupOf P).index) :
    ∃ n : ℕ, (finrank ℂ V:ℝ) ≤ c*(n:ℝ)*(Real.log (finrank ℂ V))^4 ∧
      ∃ N : Subgroup P, N.Normal ∧ Nonempty (N ≃* alternatingGroup (Fin n)) := by
  let e := (stdOrthonormalBasis ℂ V).repr
  let P' := P.map (shift e).toMonoidHom
  let f : P ≃* P' := P.equivMapOfInjective _ (shift e).injective
  have fv (p : P) : (f p).val = shift e p.val := rfl
  have : Finite P' := Finite.of_equiv P f.toEquiv
  have idx : ((scalars (EuclideanSpace ℂ (Fin (finrank ℂ V)))).subgroupOf P').index =
      ((scalars V).subgroupOf P).index := by
    have c : ((scalars (EuclideanSpace ℂ (Fin (finrank ℂ V)))).subgroupOf P').comap
        f.toMonoidHom = (scalars V).subgroupOf P := by
      ext p
      change (f p).val ∈ scalars _ ↔ p.val ∈ scalars _
      rw [fv, shift_scalars]
    rw [← c, Subgroup.index_comap_of_surjective _ f.surjective]
  obtain ⟨n,hn,N,normal,⟨a⟩⟩ := green _ large P' this (shift_primitive e prim) (by rwa [idx])
  refine ⟨n,hn,N.comap f.toMonoidHom,inferInstance,⟨MulEquiv.trans ?_ a⟩⟩
  exact {
    toFun := fun x => ⟨f x.val,x.property⟩
    invFun := fun y => ⟨f.symm y.val,by
      change f (f.symm y.val) ∈ N
      rw [f.apply_symm_apply]; exact y.property⟩
    left_inv := fun x => Subtype.ext (f.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (f.apply_symm_apply _)
    map_mul' := fun x y => Subtype.ext (map_mul f _ _) }

/-- Commutative normal subgroups of a primitive group are scalar. -/
theorem normal_scalar (prim : Primitive P) (A : Subgroup P) (normal : A.Normal)
    (ab : ∀ x ∈ A, ∀ y ∈ A, Commute x.val y.val) : A ≤ (scalars V).subgroupOf P := by
  intro a ha
  refine prim.scalar (A.map P.subtype) (Subgroup.map_subtype_le _) ?_ ?_ (Subgroup.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro g hg b hb
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hb
    let k : P := ⟨g,hg⟩
    exact Subgroup.mem_map.mpr ⟨k*x*k⁻¹,normal.conj_mem x hx k,rfl⟩
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hv
    exact ab x hx y hy

/-- Elements close to one make the index of the scalars bounded in terms of the dimension. -/
theorem scalar_index [Finite P] (prim : Primitive P) :
    ((scalars V).subgroupOf P).index ≤ 17^(2*(finrank ℂ V)^2) := by
  let A := nearby P.subtype
  have le : A ≤ (scalars V).subgroupOf P :=
    normal_scalar prim A (nearby_normal P.subtype) (nearby_comm P.subtype)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (Subgroup.index_dvd_of_le le)).trans (nearby_index P.subtype)

/-- Two members of the group commute if all conjugates of both commute on one nonzero
subspace. -/
theorem commute_of_block (prim : Primitive P) {Y : Submodule ℂ V} (ne : Y ≠ ⊥) (x y : P)
    (h : ∀ g : P, ∀ v ∈ Y, (g⁻¹*x*g).val ((g⁻¹*y*g).val v) = (g⁻¹*y*g).val ((g⁻¹*x*g).val v)) :
    Commute x.val y.val := by
  let U : Submodule ℂ V := ⨆ g : P, mv g.val Y
  have inv : ∀ g ∈ P, mv g U ≤ U := by
    intro g hg
    unfold U mv
    rw [Submodule.map_iSup]
    apply iSup_le
    intro k
    have : ((Y.map (lm k.val)).map (lm g)) = mv (⟨g,hg⟩*k : P).val Y := (mv_mul g k.val Y).symm
    rw [this]
    exact le_iSup (fun g : P => mv g.val Y) _
  have top : U = ⊤ := by
    rcases prim.irreducible inv with h | h
    · exfalso
      have : mv (1:P).val Y ≤ ⊥ := h ▸ le_iSup (fun g : P => mv g.val Y) 1
      change mv 1 Y ≤ ⊥ at this
      rw [mv_one] at this
      exact ne (bot_unique this)
    · exact h
  have le : U ≤ LinearMap.eqLocus (lm (x.val*y.val)) (lm (y.val*x.val)) := by
    apply iSup_le
    rintro g _ ⟨v,hv,rfl⟩
    have k := congrArg g.val (h g v hv)
    change (g*(g⁻¹*x*g)*(g⁻¹*y*g)).val v = (g*(g⁻¹*y*g)*(g⁻¹*x*g)).val v at k
    rw [show g*(g⁻¹*x*g)*(g⁻¹*y*g) = x*y*g by group,
      show g*(g⁻¹*y*g)*(g⁻¹*x*g) = y*x*g by group] at k
    exact k
  rw [top] at le
  apply LinearIsometryEquiv.ext
  intro v
  exact le (Submodule.mem_top (x := v))

/-- The action of a subgroup on a subspace that it preserves. -/
def blockHom {Y : Submodule ℂ V} (D : Subgroup P) (h : D ≤ keep P.subtype Y) : D →* Iso Y :=
  (onBlock P.subtype Y).comp (Subgroup.inclusion h)

/-- The elements of a normal subgroup that act on a nonzero subspace by products of
isometries close to one have a scalar core. -/
theorem core_scalar [Finite P] (prim : Primitive P) {Y : Submodule ℂ V} (ne : Y ≠ ⊥) (D : Subgroup P)
    (h : D ≤ keep P.subtype Y) :
    ((nearby (blockHom D h)).map D.subtype).normalCore ≤ (scalars V).subgroupOf P := by
  apply normal_scalar prim _ inferInstance
  intro x hx y hy
  apply commute_of_block prim ne x y
  intro g v hv
  have cx := hx g⁻¹
  have cy := hy g⁻¹
  rw [inv_inv] at cx cy
  obtain ⟨x',hx',ex⟩ := Subgroup.mem_map.mp cx
  obtain ⟨y',hy',ey⟩ := Subgroup.mem_map.mp cy
  have k := congrArg Subtype.val
    (DFunLike.congr_fun (nearby_comm (blockHom D h) x' hx' y' hy').eq ⟨v,hv⟩)
  rw [← ex, ← ey]
  exact k

/-- The centralizer of a large alternating subgroup preserves a small nonzero subspace. -/
theorem small_block {n : ℕ} (n7 : 7 ≤ n) (lift : alternatingGroup (Fin n) →* Iso V)
    (inj : Function.Injective lift) : ∃ Y : Submodule ℂ V, Y ≠ ⊥ ∧
      n * finrank ℂ Y ≤ 8 * finrank ℂ V ∧
      ∀ g : Iso V, (∀ y, Commute g (lift y)) → mv g Y = Y := by
  obtain ⟨m,hm⟩ : ∃ m, m = n/2-1 := ⟨_,rfl⟩
  have m2 : 2 ≤ m := by omega
  have cardle : Fintype.card (Fin (m+1) × Bool) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le cardle
  let t : Fin m → alternatingGroup (Fin n) := fun k => ⟨evenSwap f k,evenSwap_mem f k⟩
  let s : Fin m → Fin m → alternatingGroup (Fin n) := fun i j =>
    if h : i ≠ j then ⟨pairMove f i.castSucc j.castSucc,
      evenMove_mem f (fun e => h (Fin.castSucc_injective m e))⟩ else 1
  obtain ⟨χ,ne,small⟩ := small_common (T := fun k => lift (t k)) (fun i j => lift (s i j))
    (fun i j => (show Commute (t i) (t j) from
      Subtype.ext (evenSwap_comm f i j).eq).map lift)
    (fun i => by
      rw [← map_mul, show t i * t i = 1 from Subtype.ext (evenSwap_sq f i), map_one])
    (fun i j k h => by
      rw [← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      simp only [s, dite_eq_left h]
      exact evenSwap_conj f i j k)
    (i := ⟨0,by omega⟩) (j := ⟨1,by omega⟩) (fun h => by
      rw [← map_mul, ← map_one lift] at h
      exact evenSwap_ne f (by simp) (congrArg Subtype.val (inj h)))
  refine ⟨common (fun k => lift (t k)) χ,ne,?_,fun g hg => ?_⟩
  · have h4 : n ≤ 4*m := by omega
    calc _ ≤ 4*m*finrank ℂ (common (fun k => lift (t k)) χ) := Nat.mul_le_mul_right _ h4
      _ = 4*(m*finrank ℂ (common (fun k => lift (t k)) χ)) := by ring
      _ ≤ 4*(2*finrank ℂ V) := Nat.mul_le_mul_left 4 small
      _ = _ := by ring
  · apply mv_stable
    rintro _ ⟨v,hv,rfl⟩
    refine mem_common.mpr fun k => ?_
    have c := DFunLike.congr_fun (hg (t k)).eq v
    rw [iso_mul, iso_mul, mem_common.mp hv k, map_smul] at c
    exact c.symm

/-- The alternating subgroup and its centralizer have index at most two together. -/
theorem alternating_index {R : Type*} [Group R] {n : ℕ} (n2 : 2 ≤ n)
    (φ : R →* Equiv.Perm (Fin n)) (N : Subgroup R)
    (e : N ≃* alternatingGroup (Fin n)) (h : ∀ x : N, φ x.val = (e x).val) :
    (N ⊔ φ.ker).index ≤ 2 := by
  have le : (alternatingGroup (Fin n)).comap φ ≤ N ⊔ φ.ker := by
    intro p hp
    let x := e.symm ⟨φ p,hp⟩
    have hx : φ x.val = φ p := by rw [h, MulEquiv.apply_symm_apply]
    have : p = x.val*(x.val⁻¹*p) := by group
    rw [this]
    apply Subgroup.mul_mem_sup x.property
    rw [MonoidHom.mem_ker, map_mul, map_inv, hx, inv_mul_cancel]
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr n2
  have i2 : ((alternatingGroup (Fin n)).comap φ).index ∣ 2 := by
    rw [Subgroup.index_comap, ← alternatingGroup.index_eq_two (α := Fin n)]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  exact Nat.le_of_dvd (by decide) ((Subgroup.index_dvd_of_le le).trans i2)

/-- The case in which the primitive group has a normal alternating subgroup. -/
theorem alternating_short [Finite P] (prim : Primitive P) {c n : ℕ} (pb : 1 ≤ finrank ℂ V)
    (large : (7*c)^2*(8:ℕ).factorial < finrank ℂ V)
    (green : (finrank ℂ V:ℝ) ≤ c*(n:ℝ)*(Real.log (finrank ℂ V))^4)
    (N : Subgroup P) (normal : N.Normal) (e : N ≃* alternatingGroup (Fin n)) :
    Short (P ⧸ (scalars V).subgroupOf P) ((2400+20*spare c)*finrank ℂ V) := by
  have n7 := large_degree pb large green
  obtain ⟨φ,φN,φ1⟩ := natural_action (α := Fin n) (by rwa [Fintype.card_fin]) N e
  let lift : alternatingGroup (Fin n) →* Iso V :=
    P.subtype.comp (N.subtype.comp e.symm.toMonoidHom)
  have lifti : Function.Injective lift :=
    P.subtype_injective.comp (N.subtype_injective.comp e.symm.injective)
  obtain ⟨Y,ne,size,stable⟩ := small_block n7 lift lifti
  have r1 : 1 ≤ finrank ℂ Y :=
    Nat.one_le_iff_ne_zero.mpr fun h => ne (Submodule.finrank_eq_zero.mp h)
  have copies := few_copies pb size green
  have cen (x : P) (hx : φ x = 1) (u : P) (hu : u ∈ N) : Commute x u := (φ1 x).mp hx u hu
  have keepD : φ.ker ≤ keep P.subtype Y := fun x hx => stable _ fun y =>
    (cen x (MonoidHom.mem_ker.mp hx) (e.symm y).val (e.symm y).property).map P.subtype
  let q := QuotientGroup.mk' ((scalars V).subgroupOf P)
  have core : ((nearby (blockHom φ.ker keepD)).map φ.ker.subtype).normalCore ≤ q.ker :=
    (core_scalar prim ne φ.ker keepD).trans (QuotientGroup.ker_mk' _).ge
  have count := central_index q N φ.ker
    (fun u hu x hx => (cen x (MonoidHom.mem_ker.mp hx) u hu).symm)
    (alternating_index (by omega) φ N e φN) (nearby (blockHom φ.ker keepD)) core
    (nearby_index (blockHom φ.ker keepD))
  have zD : (scalars V).subgroupOf P ≤ φ.ker := by
    intro z hz
    rw [MonoidHom.mem_ker, φ1]
    intro x _
    exact Subtype.ext (scalars_central (Subgroup.mem_subgroupOf.mp hz) x.val).symm.eq
  let φ' : P ⧸ (scalars V).subgroupOf P →* Equiv.Perm (Fin n) := QuotientGroup.lift _ φ zD
  have ker : φ'.ker ≤ (q.domRestrict φ.ker).range := by
    intro x hx
    obtain ⟨p,rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact ⟨⟨p,hx⟩,rfl⟩
  have kcard : Nat.card φ'.ker ≤ 2^(20*spare c*finrank ℂ V) := by
    apply (Subgroup.card_le_of_le ker).trans
    apply count.trans
    calc (17^(2*(finrank ℂ Y)^2))^2 ≤ ((2^5)^(2*(finrank ℂ Y)^2))^2 :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) 2
      _ = 2^(20*(finrank ℂ Y)^2) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 20 copies)
  have total := extend_short φ' (perm_linear n) (cap_card kcard)
  apply total.mono
  have : n ≤ 8*finrank ℂ V := (Nat.le_mul_of_pos_right n r1).trans size
  rw [add_mul]
  omega

/-- Primitive groups modulo scalars have chains of length linear in the dimension. -/
theorem primitive_linear (green : GreenAlternating) : ∃ C : ℕ,
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (P : Subgroup (Iso V)), Finite P → Primitive P → 1 ≤ finrank ℂ V →
      Short (P ⧸ (scalars V).subgroupOf P) (C*finrank ℂ V) := by
  obtain ⟨c,b₀,green⟩ := green
  obtain ⟨e,costE⟩ := exp_cost
  let B := b₀+2+(7*c)^2*(8:ℕ).factorial
  refine ⟨10*B+e+(2400+20*spare c),fun V _ _ _ P _ prim pb => ?_⟩
  by_cases small : finrank ℂ V ≤ B
  · have : Short (P ⧸ (scalars V).subgroupOf P) (10*(finrank ℂ V)^2) := by
      apply short_card
      apply (scalar_index prim).trans
      calc 17^(2*(finrank ℂ V)^2) ≤ (2^5)^(2*(finrank ℂ V)^2) :=
            Nat.pow_le_pow_left (by decide) _
        _ = _ := by rw [← pow_mul]; congr 1; ring
    apply this.mono
    calc 10*(finrank ℂ V)^2 = 10*finrank ℂ V*finrank ℂ V := by ring
      _ ≤ 10*B*finrank ℂ V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 small)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have l1 : b₀ ≤ finrank ℂ V := by omega
  have l2 : 2 ≤ finrank ℂ V := by omega
  have l3 : (7*c)^2*(8:ℕ).factorial < finrank ℂ V := by omega
  by_cases big : Real.exp (finrank ℂ V/Real.log (finrank ℂ V)) ≤
      ((scalars V).subgroupOf P).index
  · obtain ⟨n,hn,N,normal,⟨a⟩⟩ := green_transport green l1 prim big
    exact (alternating_short prim pb l3 hn N normal a).mono (Nat.mul_le_mul_right _ (by omega))
  · have : (((scalars V).subgroupOf P).index : ℝ) ≤ (2:ℝ)^(e*finrank ℂ V) :=
      (not_le.mp big).le.trans (costE _ l2)
    have : ((scalars V).subgroupOf P).index ≤ 2^(e*finrank ℂ V) := by exact_mod_cast this
    exact (short_card this).mono (Nat.mul_le_mul_right _ (by omega))

end primitive

end Delone
