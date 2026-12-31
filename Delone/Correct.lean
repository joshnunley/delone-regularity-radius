import Delone.Algorithm
import Delone.Prescribed
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Correctness of the reconstruction program for a set whose sites have coordinates in an
ordered subfield K of the real numbers. For K = ℝ this covers every set. -/
noncomputable section
namespace Delone.Exec
open Module
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}
variable (φ : K →+* ℝ)

/-- The real point with the given coordinates. -/
def emb (p : Site K d) : E d := WithLp.toLp 2 fun i => φ (p i)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem emb_injective : Function.Injective (emb φ : Site K d → E d) := by
  intro p q h
  funext i
  exact φ.injective (congrArg (fun z : E d => z i) h)

/-- The list W names exactly the points of V. -/
def Names (W : List (Site K d)) (V : Set (E d)) := ∀ z : E d, z ∈ V ↔ ∃ p ∈ W, emb φ p = z

/-- The motion g has linear part A and takes x to y. -/
def Realizes (A : Matrix (Fin d) (Fin d) K) (x y : Site K d) (g : Motion d) :=
  ∀ z : E d, g z = emb φ y + Matrix.toEuclideanLin (A.map φ) (z - emb φ x)

section lists
theorem mem_tuples {α : Type*} {L : List α} {n : ℕ} {v : Fin n → α} :
    v ∈ tuples L n ↔ ∀ i, v i ∈ L := by
  induction n with
  | zero => simp [tuples, Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a,ha,u,hu,rfl⟩
      exact Fin.cases ha (ih.mp hu)
    · intro h
      exact ⟨v 0,h 0,Fin.tail v,ih.mpr fun i => h i.succ,Fin.cons_self_tail v⟩

variable {α : Type*} {T : α → α → Prop} [DecidableRel T]

theorem greedy_sub {P S : List α} : ∀ x ∈ greedy T S P, x ∈ S ∨ x ∈ P := by
  induction P generalizing S with
  | nil => intro x hx; exact Or.inl hx
  | cons a P ih =>
    intro x hx
    rw [greedy] at hx
    split at hx
    · exact (ih x hx).imp_right (List.mem_cons_of_mem a)
    · rcases ih x hx with h | h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_singleton.mp h ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem a h)

theorem greedy_keep {P S : List α} : ∀ x ∈ S, x ∈ greedy T S P := by
  induction P generalizing S with
  | nil => exact fun _ h => h
  | cons a P ih =>
    intro x hx
    rw [greedy]
    split
    · exact ih x hx
    · exact ih x (List.mem_append_left _ hx)

theorem greedy_hit {P S : List α} (refl : ∀ x ∈ P, T x x) :
    ∀ x ∈ P, ∃ r ∈ greedy T S P, T r x := by
  induction P generalizing S with
  | nil => intro x hx; cases hx
  | cons a P ih =>
    intro x hx
    rw [greedy]
    have rest := fun y hy => refl y (List.mem_cons_of_mem a hy)
    split
    · rename_i h
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨r,hr,k⟩ := h
        exact ⟨r,greedy_keep r hr,k⟩
      · exact ih rest x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x,greedy_keep x (List.mem_append_right _ (List.mem_singleton_self x)),
          refl x List.mem_cons_self⟩
      · exact ih rest x hx

theorem greedy_unique {P S : List α} (symm : ∀ x y, (x ∈ S ∨ x ∈ P) → (y ∈ S ∨ y ∈ P) → T x y → T y x)
    (h : ∀ x ∈ S, ∀ y ∈ S, T x y → x = y) :
    ∀ x ∈ greedy T S P, ∀ y ∈ greedy T S P, T x y → x = y := by
  induction P generalizing S with
  | nil => exact h
  | cons a P ih =>
    rw [greedy]
    split
    · exact ih (fun x y hx hy => symm x y (hx.imp_right (List.mem_cons_of_mem a))
        (hy.imp_right (List.mem_cons_of_mem a))) h
    · rename_i none
      have push {x} (hx : x ∈ S ++ [a] ∨ x ∈ P) : x ∈ S ∨ x ∈ a :: P := by
        rcases hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (List.mem_singleton.mp hx ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem a hx)
      apply ih fun x y hx hy => symm x y (push hx) (push hy)
      intro x hx y hy k
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
      · exact h x hx y hy k
      · rw [List.mem_singleton.mp hy] at k
        exact (none ⟨x,hx,k⟩).elim
      · rw [List.mem_singleton.mp hx] at k
        exact (none ⟨y,hy,symm _ _ (Or.inr List.mem_cons_self) (Or.inl hy) k⟩).elim
      · rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]

end lists

section algebra
variable {φ}

theorem emb_near (mono : StrictMono φ) {r : K} (hr : 0 ≤ r) (p x : Site K d) :
    dist (emb φ p) (emb φ x) ≤ φ r ↔ ∑ i, (p i - x i)^2 ≤ r^2 := by
  have r0 : 0 ≤ φ r := by rw [← map_zero φ]; exact mono.monotone hr
  rw [← abs_of_nonneg (dist_nonneg (x := emb φ p) (y := emb φ x)), ← abs_of_nonneg r0, ← sq_le_sq,
    EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← map_pow,
    ← mono.le_iff_le, map_sum]
  apply iff_of_eq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs, map_pow, map_sub]
  rfl

theorem ball_names (mono : StrictMono φ) {W : List (Site K d)} {V : Set (E d)} (h : Names φ W V)
    {r : K} (hr : 0 ≤ r) (x : Site K d) : Names φ (ball W r x) (patch V (φ r) (emb φ x)) := by
  intro z
  constructor
  · rintro ⟨hz,le⟩
    obtain ⟨p,hp,rfl⟩ := (h z).mp hz
    exact ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true ((emb_near mono hr p x).mp le)⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hp,le⟩ := List.mem_filter.mp hp
    exact ⟨(h _).mpr ⟨p,hp,rfl⟩,(emb_near mono hr p x).mpr (of_decide_eq_true le)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem emb_act (A : Matrix (Fin d) (Fin d) K) (x y z : Site K d) :
    emb φ (act A x y z) = emb φ y + Matrix.toEuclideanLin (A.map φ) (emb φ z - emb φ x) := by
  ext i
  change φ (y i + ∑ j, A i j * (z j - x j)) = φ (y i) + ∑ j, φ (A i j) * (φ (z j) - φ (x j))
  simp only [map_add, map_sum, map_mul, map_sub]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Realizes.apply {A : Matrix (Fin d) (Fin d) K} {x y : Site K d} {g : Motion d}
    (h : Realizes φ A x y g) (z : Site K d) : g (emb φ z) = emb φ (act A x y z) := by
  rw [h, emb_act]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Realizes.motion {A : Matrix (Fin d) (Fin d) K} {x y : Site K d} {g g' : Motion d}
    (h : Realizes φ A x y g) (h' : Realizes φ A x y g') : g = g' :=
  AffineIsometryEquiv.ext fun z => (h z).trans (h' z).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Realizes.matrix {A B : Matrix (Fin d) (Fin d) K} {x y : Site K d} {g : Motion d}
    (h : Realizes φ A x y g) (h' : Realizes φ B x y g) : A = B := by
  have e : Matrix.toEuclideanLin (A.map φ) = Matrix.toEuclideanLin (B.map φ) := by
    apply LinearMap.ext
    intro v
    have k := (h (v + emb φ x)).symm.trans (h' (v + emb φ x))
    rwa [add_sub_cancel_right, add_right_inj] at k
  have := Matrix.toEuclideanLin.injective e
  ext i j
  exact φ.injective (congrFun (congrFun this i) j)

/-- A real matrix preserves inner products exactly when it is orthogonal. -/
theorem inner_matrix (M : Matrix (Fin d) (Fin d) ℝ) (u v : E d) :
    inner ℝ (Matrix.toEuclideanLin M u) (Matrix.toEuclideanLin M v) =
      inner ℝ u (Matrix.toEuclideanLin (M.transpose * M) v) := by
  have e : Matrix.toEuclideanLin (M.transpose * M) v =
      Matrix.toEuclideanLin M.conjTranspose (Matrix.toEuclideanLin M v) := by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [e, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem realized {A : Matrix (Fin d) (Fin d) K} (h : A.transpose * A = 1) (x y : Site K d) :
    ∃ g : Motion d, Realizes φ A x y g := by
  let M := A.map φ
  have orth : M.transpose * M = 1 := by
    have := congrArg (fun B : Matrix (Fin d) (Fin d) K => B.map φ) h
    simpa [M, Matrix.map_mul, Matrix.transpose_map, Matrix.map_one] using this
  let I := (Matrix.toEuclideanLin M).isometryOfInner fun u v => by
    rw [inner_matrix, orth]
    congr 1
    ext i
    simp
  let L : Orth d := LinearIsometryEquiv.ofSurjective I
    (LinearMap.surjective_of_injective (f := Matrix.toEuclideanLin M) I.injective)
  let τ := fun w : E d => AffineIsometryEquiv.constVAdd ℝ (E d) w
  refine ⟨τ (emb φ y) * L.toAffineIsometryEquiv * τ (-emb φ x),fun z => ?_⟩
  change emb φ y + Matrix.toEuclideanLin M (-emb φ x + z) = _
  rw [neg_add_eq_sub]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Realizes.orthogonal {A : Matrix (Fin d) (Fin d) K} {x y : Site K d} {g : Motion d}
    (h : Realizes φ A x y g) : A.transpose * A = 1 := by
  let M := A.map φ
  have lin (v : E d) : Matrix.toEuclideanLin M v = g.linearIsometryEquiv v := by
    have a := h (v + emb φ x)
    have b := h (emb φ x)
    rw [add_sub_cancel_right] at a
    rw [_root_.sub_self, map_zero, add_zero] at b
    have c := diff g (v + emb φ x) (emb φ x)
    rw [add_sub_cancel_right, a, b, add_sub_cancel_left] at c
    exact c.symm
  have e : Matrix.toEuclideanLin (M.transpose * M) = Matrix.toEuclideanLin (1 : Matrix _ _ ℝ) := by
    apply LinearMap.ext
    intro v
    apply ext_inner_left ℝ
    intro u
    rw [← inner_matrix, lin, lin, LinearIsometryEquiv.inner_map_map]
    congr 1
    ext i
    simp
  have k := Matrix.toEuclideanLin.injective e
  ext i j
  apply φ.injective
  have m : M.transpose * M = (A.transpose * A).map φ := by
    rw [Matrix.map_mul, Matrix.transpose_map]
  have := congrFun (congrFun (m.symm.trans k) i) j
  rw [Matrix.map_apply] at this
  rw [this, Matrix.one_apply, Matrix.one_apply]
  split <;> simp

end algebra

section search
variable {φ}
variable {P Q : List (Site K d)} {S T : Set (E d)} {x y : Site K d}

omit [IsStrictOrderedRing K] in
theorem frame_some (hP : Names φ P S)
    (full : ∃ b : Basis (Fin d) ℝ (E d), ∀ i, b i + emb φ x ∈ S) :
    ∃ v : Fin d → Site K d, (∀ i, v i ∈ P) ∧ frame P x = some (columns x v) ∧
      (columns x v).det ≠ 0 := by
  obtain ⟨b,hb⟩ := full
  choose v hv e using fun i => (hP _).mp (hb i)
  let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have m : (columns x v).map φ = B.toMatrix b := by
    ext i j
    have k := congrArg (fun z : E d => z i) (e j)
    change φ (v j i) = b j i + φ (x i) at k
    change φ (v j i - x i) = b j i
    rw [map_sub, k, add_sub_cancel_right]
  have det : (columns x v).det ≠ 0 := by
    intro z
    have u := B.isUnit_det b
    rw [Basis.det_apply, ← m] at u
    have k := RingHom.map_det φ (columns x v)
    rw [z, map_zero, RingHom.mapMatrix_apply] at k
    rw [← k] at u
    exact not_isUnit_zero u
  have some : (frame P x).isSome := by
    unfold frame
    rw [List.find?_isSome]
    exact ⟨_,List.mem_map.mpr ⟨v,mem_tuples.mpr hv,rfl⟩,decide_eq_true det⟩
  obtain ⟨M,hM⟩ := Option.isSome_iff_exists.mp some
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hM)
  have k := List.find?_some (p := fun M : Matrix (Fin d) (Fin d) K => decide (M.det ≠ 0)) hM
  exact ⟨u,mem_tuples.mp hu,hM,of_decide_eq_true k⟩

omit [IsStrictOrderedRing K] in
theorem mem_search {M A : Matrix (Fin d) (Fin d) K} (h : frame P x = some M) :
    A ∈ search P Q x y ↔
      (∃ v : Fin d → Site K d, (∀ i, v i ∈ Q) ∧ columns y v * recip M = A) ∧ Fits P Q x y A := by
  unfold search
  rw [h]
  simp only [List.mem_filterMap, mem_tuples, table_get]
  constructor
  · rintro ⟨v,hv,e⟩
    split at e
    · rename_i f
      obtain rfl := Option.some.inj e
      exact ⟨⟨v,hv,rfl⟩,f⟩
    · cases e
  · rintro ⟨⟨v,hv,rfl⟩,f⟩
    exact ⟨v,hv,by rw [ite_eq_left f]⟩

omit [IsStrictOrderedRing K] in
theorem search_fits {A : Matrix (Fin d) (Fin d) K} (h : A ∈ search P Q x y) : Fits P Q x y A := by
  unfold search at h
  split at h
  · cases h
  · simp only [List.mem_filterMap, table_get] at h
    obtain ⟨v,_,e⟩ := h
    split at e
    · rename_i f
      obtain rfl := Option.some.inj e
      exact f
    · cases e

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem recip_right {M : Matrix (Fin d) (Fin d) K} (h : M.det ≠ 0) : M * recip M = 1 := by
  rw [recip, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The search finds exactly the motions that take x to y and one patch onto the other. -/
theorem search_spec (hP : Names φ P S) (hQ : Names φ Q T)
    (full : ∃ b : Basis (Fin d) ℝ (E d), ∀ i, b i + emb φ x ∈ S) (g : Motion d) :
    (g (emb φ x) = emb φ y ∧ g '' S = T) ↔ ∃ A ∈ search P Q x y, Realizes φ A x y g := by
  constructor
  · rintro ⟨e,im⟩
    obtain ⟨v,hv,hf,det⟩ := frame_some hP full
    have send (p : Site K d) (hp : p ∈ P) : ∃ q ∈ Q, emb φ q = g (emb φ p) :=
      (hQ _).mp (im ▸ Set.mem_image_of_mem g ((hP _).mpr ⟨p,hp,rfl⟩))
    choose w hw ew using fun i => send (v i) (hv i)
    let A := columns y w * recip (columns x v)
    let N : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.toEuclideanLin.symm g.linearIsometryEquiv.toLinearEquiv.toLinearMap
    have hN (z : E d) : Matrix.toEuclideanLin N z = g.linearIsometryEquiv z := by
      unfold N
      rw [LinearEquiv.apply_symm_apply]; rfl
    have col : N * (columns x v).map φ = (columns y w).map φ := by
      ext i j
      have k := congrArg (fun z : E d => z i) (hN (emb φ (v j) - emb φ x))
      rw [diff, e, ← ew j] at k
      change ∑ l, N i l * (φ (v j l) - φ (x l)) = φ (w j i) - φ (y i) at k
      change ∑ l, N i l * φ (v j l - x l) = φ (w j i - y i)
      simpa only [map_sub] using k
    have AN : A.map φ = N := by
      unfold A
      rw [Matrix.map_mul, ← col, Matrix.mul_assoc, ← Matrix.map_mul, recip_right det,
        Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.mul_one]
    have real : Realizes φ A x y g := by
      intro z
      rw [AN, hN, diff, e, add_sub_cancel]
    refine ⟨A,(mem_search hf).mpr ⟨⟨w,hw,rfl⟩,real.orthogonal,?_,?_⟩,real⟩
    · intro z hz
      obtain ⟨q,hq,k⟩ := send z hz
      rw [real.apply] at k
      exact emb_injective φ k ▸ hq
    · intro u hu
      have k : emb φ u ∈ g '' S := im ▸ (hQ _).mpr ⟨u,hu,rfl⟩
      obtain ⟨z,hz,k⟩ := k
      obtain ⟨p,hp,rfl⟩ := (hP z).mp hz
      rw [real.apply] at k
      exact ⟨p,hp,emb_injective φ k⟩
  · rintro ⟨A,hA,real⟩
    obtain ⟨_,into,onto⟩ := search_fits hA
    refine ⟨by rw [real, _root_.sub_self, map_zero, add_zero],Set.ext fun z => ⟨?_,?_⟩⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (hP u).mp hu
      rw [real.apply]
      exact (hQ _).mpr ⟨_,into p hp,rfl⟩
    · intro hz
      obtain ⟨q,hq,rfl⟩ := (hQ z).mp hz
      obtain ⟨p,hp,k⟩ := onto q hq
      exact ⟨emb φ p,(hP _).mpr ⟨p,hp,rfl⟩,by rw [real.apply, k]⟩

end search

section window
variable {φ} {W : List (Site K d)} {V : Set (E d)} {x y o : Site K d} {r t U : K} {m : ℕ}

theorem maps_spec (mono : StrictMono φ) (h : Names φ W V) (hr : 0 ≤ r)
    (full : ∃ b, Frames V (φ r) (emb φ x) b) (g : Motion d) :
    Match V V (φ r) (emb φ x) (emb φ y) g ↔ ∃ A ∈ maps W r x y, Realizes φ A x y g :=
  match_iff.trans (search_spec (ball_names mono h hr x) (ball_names mono h hr y) full g)

omit [IsStrictOrderedRing K] in
theorem maps_real {A : Matrix (Fin d) (Fin d) K} (h : A ∈ maps W r x y) :
    ∃ g : Motion d, Realizes φ A x y g := realized (search_fits h).1 x y

theorem maps_ne (mono : StrictMono φ) (h : Names φ W V) (hr : 0 ≤ r)
    (full : ∃ b, Frames V (φ r) (emb φ x) b) :
    maps W r x y ≠ [] ↔ Rel V (φ r) (emb φ x) (emb φ y) := by
  rw [Ne, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro k
    push Not at k
    obtain ⟨A,hA⟩ := k
    obtain ⟨g,hg⟩ := maps_real (φ := φ) hA
    exact ⟨g,(maps_spec mono h hr full g).mpr ⟨A,hA,hg⟩⟩
  · rintro ⟨g,hg⟩ k
    obtain ⟨A,hA,_⟩ := (maps_spec mono h hr full g).mp hg
    exact k A hA

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem two_eq : φ 2 = 2 := map_ofNat φ 2

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem start_eq (m : ℕ) (U : K) : φ (start m U) = reach (m-1) (φ U) := by
  simp [start, reach, two_eq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem radius_eq (U : K) (n : ℕ) : φ (radius U n) = grid (φ U) n := by
  simp [radius, grid, two_eq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem window_eq (m : ℕ) (U : K) (n : ℕ) :
    φ (window m U n) = query m (φ U) (grid (φ U) n) := by
  simp [window, query, reach, radius_eq, two_eq]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem next_eq (t U : K) : φ (t+2*U) = φ t + 2*φ U := by simp [two_eq]

theorem start_nonneg (hU : 0 ≤ U) : 0 ≤ start m U := by unfold start; positivity

/-- The program's test is the test of the paper. -/
theorem stable_iff (mono : StrictMono φ) (h : Names φ W V) (hU : 0 ≤ U) (ht : 0 ≤ t)
    (full : ∀ x ∈ ball W (start m U) o, ∃ b, Frames V (φ t) (emb φ x) b) :
    Stable W o m U t ↔ localTest V (emb φ o) m (φ U) (φ t) := by
  have ht' : 0 ≤ t+2*U := by positivity
  have fine : ∀ x ∈ ball W (start m U) o, ∃ b, Frames V (φ (t+2*U)) (emb φ x) b := by
    intro x hx
    obtain ⟨b,hb⟩ := full x hx
    refine ⟨b,fun i => ⟨(hb i).1,(hb i).2.trans (mono.monotone ?_)⟩⟩
    linarith
  have N := ball_names mono h (start_nonneg (m := m) hU) o
  rw [start_eq] at N
  unfold Stable localTest
  rw [← next_eq]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro x hx y hy k
      obtain ⟨p,hp,rfl⟩ := (N x).mp hx
      obtain ⟨q,hq,rfl⟩ := (N y).mp hy
      exact (maps_ne mono h ht' (fine p hp)).mp (a p hp q hq ((maps_ne mono h ht (full p hp)).mpr k))
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := (N x).mp hx
      refine le_antisymm (desc _ _ (mono.monotone (by linarith))) fun g hg => ?_
      obtain ⟨A,hA,k⟩ := (maps_spec mono h ht (full p hp) g).mp hg
      exact (maps_spec mono h ht' (fine p hp) g).mpr ⟨A,b p hp A hA,k⟩
  · rintro ⟨a,b⟩
    constructor
    · intro p hp q hq k
      exact (maps_ne mono h ht' (fine p hp)).mpr (a _ ((N _).mpr ⟨p,hp,rfl⟩) _ ((N _).mpr ⟨q,hq,rfl⟩)
        ((maps_ne mono h ht (full p hp)).mp k))
    · intro p hp A hA
      obtain ⟨g,hg⟩ := maps_real (φ := φ) hA
      have k : g ∈ stab V (φ t) (emb φ p) := (maps_spec mono h ht (full p hp) g).mpr ⟨A,hA,hg⟩
      rw [← b _ ((N _).mpr ⟨p,hp,rfl⟩)] at k
      obtain ⟨B,hB,hg'⟩ := (maps_spec mono h ht' (fine p hp) g).mp k
      exact hg.matrix hg' ▸ hB

/-- The chosen sites are one site of each type, with o among them. -/
theorem sites_spec (mono : StrictMono φ) (h : Names φ W V) (hU : 0 ≤ U) (ht : 0 ≤ t)
    (ho : emb φ o ∈ V) (full : ∀ x ∈ ball W (start m U) o, ∃ b, Frames V (φ t) (emb φ x) b) :
    Selection V (emb φ o) m (φ U) (φ t) (emb φ '' {p | p ∈ sites W o m U t}) ∧
      ∀ p ∈ sites W o m U t, p ∈ ball W (start m U) o := by
  have s0 := start_nonneg (m := m) hU
  have N := ball_names mono h s0 o
  have root : o ∈ ball W (start m U) o := by
    obtain ⟨p,hp,e⟩ := (N (emb φ o)).mp ⟨ho,by
      rw [dist_self, ← map_zero φ]; exact mono.monotone s0⟩
    exact emb_injective φ e ▸ hp
  have sub : ∀ p ∈ sites W o m U t, p ∈ ball W (start m U) o := by
    intro p hp
    rcases greedy_sub p hp with k | k
    · rw [List.mem_singleton.mp k]; exact root
    · exact k
  rw [start_eq] at N
  refine ⟨⟨?_,?_,?_,?_⟩,sub⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (N _).mpr ⟨p,sub p hp,rfl⟩
  · exact ⟨o,greedy_keep o (List.mem_singleton_self o),rfl⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := (N x).mp hx
    obtain ⟨r,hr,k⟩ := greedy_hit (S := [o]) (T := fun r x => maps W t r x ≠ [])
      (fun x hx => (maps_ne mono h ht (full x hx)).mpr ⟨1,Match.id⟩) p hp
    exact ⟨_,⟨r,hr,rfl⟩,(maps_ne mono h ht (full r (sub r hr))).mp k⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ k
    congr 1
    refine greedy_unique (T := fun r x => maps W t r x ≠ []) ?_ ?_ p hp q hq
      ((maps_ne mono h ht (full p (sub p hp))).mpr k)
    · intro x y hx hy e
      have hx : x ∈ ball W (start m U) o := hx.elim (fun k => List.mem_singleton.mp k ▸ root) _root_.id
      have hy : y ∈ ball W (start m U) o := hy.elim (fun k => List.mem_singleton.mp k ▸ root) _root_.id
      obtain ⟨g,hg⟩ := (maps_ne mono h ht (full x hx)).mp e
      exact (maps_ne mono h ht (full y hy)).mpr ⟨_,hg.inv⟩
    · intro x hx y hy _
      rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]

/-- The motion of a move. -/
def Move.Is (φ : K →+* ℝ) (v : Move K d) (g : Motion d) := Realizes φ v.linear v.source v.target g

omit [IsStrictOrderedRing K] in
theorem link_mem {S : List (Site K d)} {z : Site K d} {v : Move K d} (h : link W t S z = some v) :
    v.source ∈ S ∧ v.target = z ∧ v.linear ∈ maps W t v.source z := by
  obtain ⟨r,hr,e⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨A,hA,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨hr,rfl,List.mem_of_head? hA⟩

omit [IsStrictOrderedRing K] in
theorem link_exists {S : List (Site K d)} {r z : Site K d} (hr : r ∈ S) (h : maps W t r z ≠ []) :
    ∃ v, link W t S z = some v := by
  by_contra! none
  have k : link W t S z = Option.none := by
    rcases e : link W t S z with _ | v
    · rfl
    · exact (none v e).elim
  have := List.findSome?_eq_none_iff.mp k r hr
  rw [Option.map_eq_none_iff, List.head?_eq_none_iff] at this
  exact h this

/-- The moves are the list that generates the symmetry group in the paper. -/
theorem moves_spec (mono : StrictMono φ) (h : Names φ W V) (hU : 0 ≤ U) (ht : 0 ≤ t)
    {S : List (Site K d)} (full : ∀ x ∈ S, ∃ b, Frames V (φ t) (emb φ x) b)
    (near : ∀ p ∈ S, ∀ z ∈ edges V (φ U) (emb φ p), ∃ r ∈ S, Rel V (φ t) (emb φ r) z) :
    ∃ f, links V (emb φ '' {p | p ∈ S}) (φ U) (φ t) f ∧
      listed V (emb φ '' {p | p ∈ S}) (φ U) (φ t) f = {g | ∃ v ∈ moves W U t S, v.Is φ g} := by
  classical
  let f : E d → E d → Motion d := fun _ z =>
    if k : ∃ g, ∃ z0 v, emb φ z0 = z ∧ link W t S z0 = some v ∧ v.Is φ g then k.choose else 1
  have fspec (p : E d) {z : Site K d} {v : Move K d} {g : Motion d} (l : link W t S z = some v)
      (hg : v.Is φ g) : f p (emb φ z) = g := by
    have k : ∃ g, ∃ z0 v, emb φ z0 = emb φ z ∧ link W t S z0 = some v ∧ v.Is φ g :=
      ⟨g,z,v,rfl,l,hg⟩
    obtain ⟨z0,v',e,l',hg'⟩ := k.choose_spec
    obtain rfl := emb_injective φ e
    obtain rfl := Option.some.inj (l.symm.trans l')
    unfold f
    rw [dite_eq_left k]
    exact hg'.motion hg
  have linked {z : Site K d} {v : Move K d} (l : link W t S z = some v) : ∃ g, v.Is φ g ∧
      Match V V (φ t) (emb φ v.source) (emb φ z) g := by
    obtain ⟨hs,rfl,hA⟩ := link_mem l
    obtain ⟨g,hg⟩ := maps_real (φ := φ) hA
    exact ⟨g,hg,(maps_spec mono h ht (full _ hs) g).mpr ⟨_,hA,hg⟩⟩
  have U2 : 0 ≤ 2*U := by positivity
  have edge (p z : Site K d) : emb φ z ∈ edges V (φ U) (emb φ p) ↔
      z ∈ (ball W (2*U) p).filter fun z => z ≠ p := by
    have N := ball_names mono h U2 p
    rw [map_mul, two_eq] at N
    rw [List.mem_filter, decide_eq_true_iff]
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨q,hq,e⟩ := (N _).mp a
      obtain rfl := emb_injective φ e
      exact ⟨hq,fun e => b (congrArg (emb φ) e)⟩
    · rintro ⟨a,b⟩
      exact ⟨(N _).mpr ⟨z,a,rfl⟩,fun e => b (emb_injective φ e)⟩
  have named {p z : E d} (hz : z ∈ edges V (φ U) p) : ∃ z0, emb φ z0 = z := by
    obtain ⟨q,_,e⟩ := (h z).mp hz.1.1
    exact ⟨q,e⟩
  have found {p : Site K d} (hp : p ∈ S) {z : Site K d}
      (hz : emb φ z ∈ edges V (φ U) (emb φ p)) : ∃ v, link W t S z = some v := by
    obtain ⟨r,hr,k⟩ := near p hp _ hz
    exact link_exists hr ((maps_ne mono h ht (full r hr)).mpr k)
  refine ⟨f,?_,Set.ext fun g => ?_⟩
  · rintro _ ⟨p,hp,rfl⟩ z hz
    obtain ⟨z,rfl⟩ := named hz
    obtain ⟨v,l⟩ := found hp hz
    obtain ⟨g,hg,k⟩ := linked l
    rw [fspec (emb φ p) l hg]
    exact ⟨_,⟨_,(link_mem l).1,rfl⟩,k⟩
  · unfold listed
    simp only [Set.mem_iUnion, Set.mem_union, moves, List.mem_flatMap, List.mem_append, List.mem_map,
      List.mem_filterMap]
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,k | ⟨z,hz,e⟩⟩
      · obtain ⟨A,hA,hg⟩ := (maps_spec mono h ht (full p hp) g).mp k
        exact ⟨⟨A,p,p⟩,⟨p,hp,Or.inl ⟨A,hA,rfl⟩⟩,hg⟩
      · obtain ⟨z,rfl⟩ := named hz
        obtain ⟨v,l⟩ := found hp hz
        obtain ⟨g',hg,_⟩ := linked l
        rw [fspec (emb φ p) l hg] at e
        exact ⟨v,⟨p,hp,Or.inr ⟨z,(edge p z).mp hz,l⟩⟩,e ▸ hg⟩
    · rintro ⟨v,⟨p,hp,⟨A,hA,rfl⟩ | ⟨z,hz,l⟩⟩,hg⟩
      · exact ⟨_,⟨p,hp,rfl⟩,Or.inl ((maps_spec mono h ht (full p hp) g).mpr ⟨A,hA,hg⟩)⟩
      · exact ⟨_,⟨p,hp,rfl⟩,Or.inr ⟨_,(edge p z).mpr hz,fspec (emb φ p) l hg⟩⟩

end window

section run
variable {φ} {X : Set (E d)} {R : ℝ} {m : ℕ} {U : K} {o : Site K d} {Q : K → List (Site K d)}

/-- The list Q w names the sites of X within distance w of o. -/
def Observes (φ : K →+* ℝ) (Q : K → List (Site K d)) (X : Set (E d)) (o : Site K d) :=
  ∀ w, 0 ≤ w → Names φ (Q w) (patch X (φ w) (emb φ o))

omit [IsStrictOrderedRing K] in
/-- Such lists exist for every Delone set with coordinates in K. For K = ℝ and the identity
map this is no restriction. -/
theorem observable (a : Data X R) (coords : ∀ x ∈ X, ∃ p : Site K d, emb φ p = x) :
    ∃ Q : K → List (Site K d), Observes φ Q X o := by
  classical
  have one (w : K) : ∃ L : List (Site K d), Names φ L (patch X (φ w) (emb φ o)) := by
    have fin : (emb φ ⁻¹' patch X (φ w) (emb φ o)).Finite :=
      (a.patch_finite _ _).preimage (emb_injective φ).injOn
    refine ⟨fin.toFinset.toList,fun z => ⟨fun hz => ?_,?_⟩⟩
    · obtain ⟨p,rfl⟩ := coords z hz.1
      exact ⟨p,Finset.mem_toList.mpr (fin.mem_toFinset.mpr hz),rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact fin.mem_toFinset.mp (Finset.mem_toList.mp hp)
  choose Q hQ using one
  exact ⟨Q,fun w _ => hQ w⟩

theorem first_some {β : Type*} {f : ℕ → Option β} {n N : ℕ} (lt : n < N) (before : ∀ i < n, f i = none)
    {r : β} (at_n : f n = some r) : (List.range N).findSome? f = some r := by
  obtain ⟨k,rfl⟩ : ∃ k, N = n+(k+1) := ⟨N-n-1,by omega⟩
  have z : (List.range n).findSome? f = Option.none :=
    List.findSome?_eq_none_iff.mpr fun i hi => before i (List.mem_range.mp hi)
  rw [List.range_add, List.findSome?_append, z, List.range_succ_eq_map]
  simp [at_n]

/-- Under the promises the program returns one site of each orbit and generators of the
symmetry group. It stops at the first step at which the test of the paper succeeds, and the
last window obeys the bound of the paper for every admissible constant B. -/
theorem reconstruct_correct (mono : StrictMono φ) (hd : 1 ≤ d) (hm : 1 ≤ m) (a : Data X R)
    (up : R ≤ φ U) (h : OrbitLimit X m) (ho : emb φ o ∈ X) (obs : Observes φ Q X o) :
    ∃ r, reconstruct Q o m U = some r ∧
      Complete X (emb φ '' {p | p ∈ r.sites}) ∧
      (∀ v ∈ r.moves, ∃ g : Motion d, v.Is φ g) ∧
      Subgroup.closure {g : Motion d | ∃ v ∈ r.moves, v.Is φ g} = globalGroup X ∧
      (∀ i < r.step, ¬passes X (emb φ o) m (φ U) i) ∧
      φ (window m U r.step) ≤ prescribed d m (φ U) ∧
      ∀ B : ℕ, 1 ≤ B → DegreeBound d B →
        φ (window m U r.step) ≤ (36+2*(B:ℝ))*(m:ℝ)*(d:ℝ)*φ U := by
  have A := a.enlarge up
  have posU : 0 < U := by
    have := A.positive
    rw [← map_zero φ] at this
    exact mono.lt_iff_lt.mp this
  have hU := posU.le
  have rad (n : ℕ) : 0 ≤ radius U n := by unfold radius; positivity
  have win (n : ℕ) : 0 ≤ window m U n := by unfold window; have := rad n; positivity
  have low (n : ℕ) : 2*φ U ≤ φ (radius U n) := by
    rw [radius_eq]; exact grid_lower A.positive n
  have names (n : ℕ) : Names φ (Q (window m U n))
      (patch X (query m (φ U) (φ (radius U n))) (emb φ o)) := by
    rw [radius_eq, ← window_eq]; exact obs _ (win n)
  have full (n : ℕ) : ∀ x ∈ ball (Q (window m U n)) (start m U) o, ∃ b,
      Frames (patch X (query m (φ U) (φ (radius U n))) (emb φ o)) (φ (radius U n)) (emb φ x) b := by
    intro x hx
    have k := ((ball_names mono (names n) (start_nonneg hU) o) _).mpr ⟨x,hx,rfl⟩
    rw [start_eq] at k
    exact window_frame A hm (low n) k.2 (by rw [dist_self]; linarith [A.positive])
  have test (n : ℕ) : Stable (Q (window m U n)) o m U (radius U n) ↔ passes X (emb φ o) m (φ U) n := by
    rw [stable_iff mono (names n) hU (rad n) (full n)]
    unfold passes
    rw [← radius_eq]
  have pd : DegreeBound d (5*d) := packed_degree
  obtain ⟨n,ok,first,le,_⟩ := stop pd (by omega) hd hm a up h ⟨_,ho⟩
  have lt : n < limit d m := by
    unfold query H step L q grid at le
    have p := A.positive
    have k : (2*((n:ℝ)+1)+2)*φ U ≤ (16*(((m*d:ℕ):ℝ)+1)+2*((m*(5*d)*d+m : ℕ):ℝ))*φ U := by linarith
    have k := le_of_mul_le_mul_right k p
    have : n + 2 ≤ 8*(m*d+1) + (m*(5*d)*d+m) := by
      have : (n:ℝ) + 2 ≤ ((8*(m*d+1) + (m*(5*d)*d+m) : ℕ):ℝ) := by
        push_cast at k ⊢; linarith
      exact_mod_cast this
    unfold limit
    have e : 5*m*d^2 = m*(5*d)*d := by ring
    omega
  let W := Q (window m U n)
  let t := radius U n
  let S := sites W o m U t
  have stable := (test n).mpr ok
  have run : reconstruct Q o m U = some ⟨n,S,moves W U t S⟩ := by
    apply first_some lt
    · intro i hi
      unfold attempt
      exact ite_eq_right fun k => first i hi ((test i).mp k)
    · unfold attempt
      exact ite_eq_left stable
  have hoV : emb φ o ∈ patch X (query m (φ U) (φ t)) (emb φ o) := by
    refine ⟨ho,?_⟩
    rw [dist_self]
    have := reach_mono A.positive (Nat.zero_le m)
    have r0 : reach 0 (φ U) = 0 := by simp [reach]
    unfold query
    linarith [low n, A.positive]
  obtain ⟨sel,sub⟩ := sites_spec mono (names n) hU (rad n) hoV (full n)
  have local_test := (stable_iff mono (names n) hU (rad n) (full n)).mp stable
  have comp := selected_orbits A h ⟨_,ho⟩ (low n) local_test sel
  have fullS := fun x hx => full n x (sub x hx)
  have near : ∀ p ∈ S, ∀ z ∈ edges (patch X (query m (φ U) (φ t)) (emb φ o)) (φ U) (emb φ p),
      ∃ r ∈ S, Rel (patch X (query m (φ U) (φ t)) (emb φ o)) (φ t) (emb φ r) z := by
    intro p hp z hz
    obtain ⟨_,⟨r,hr,rfl⟩,g,e,sg⟩ := comp.hit z hz.1.1.1
    refine ⟨r,hr,(rel_visible ?_ ?_).mpr ⟨g,sg.localMatch e _⟩⟩
    · have k := ((ball_names mono (names n) (start_nonneg hU) o) _).mpr ⟨r,sub r hr,rfl⟩
      rw [start_eq] at k
      exact safe_radius k.2 (by rw [dist_self]; linarith [A.positive]) hm (by linarith [A.positive])
    · have k := ((ball_names mono (names n) (start_nonneg hU) o) _).mpr ⟨p,sub p hp,rfl⟩
      rw [start_eq] at k
      exact safe_radius k.2 hz.1.2 hm (by linarith [A.positive])
  obtain ⟨f,lk,list⟩ := moves_spec mono (names n) hU (rad n) fullS near
  obtain ⟨_,_,all⟩ := recover A h hm ⟨_,ho⟩ (low n) local_test
  obtain ⟨_,_,_,gen⟩ := all _ f ⟨sel,lk⟩
  refine ⟨_,run,comp,?_,by rw [← gen, list],first,?_,fun B hB b => ?_⟩
  · intro v hv
    simp only [moves, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filterMap] at hv
    obtain ⟨p,_,⟨A,hA,rfl⟩ | ⟨z,_,l⟩⟩ := hv
    · exact maps_real hA
    · obtain ⟨_,e,hA⟩ := link_mem l
      rw [← e] at hA
      exact maps_real hA
  · rw [window_eq, prescribed_eq]; exact le
  · obtain ⟨n',ok',first',le',bd⟩ := stop b hB hd hm a up h ⟨_,ho⟩
    have e : n = n' := by
      rcases lt_trichotomy n n' with k | k | k
      · exact (first' n k ok).elim
      · exact k
      · exact (first n' k ok').elim
    rw [window_eq, e]
    exact le'.trans bd

end run

end Delone.Exec
