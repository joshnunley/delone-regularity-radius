import Delone.Frame

/-! Enumerating all actual maps with a fixed source frame.
The matrix of fit is VM⁻¹ in standard coordinates. -/
noncomputable section
namespace Delone
variable {d : ℕ} {W : Set (E d)} {x y : E d} {t : ℝ}

def fit (b : Module.Basis (Fin d) ℝ (E d)) (y : E d) (v : Fin d → E d) :=
  b.constr ℝ (fun i => v i - y)

def trial (b : Module.Basis (Fin d) ℝ (E d)) (x y : E d) (v : Fin d → E d) (z : E d) :=
  fit b y v (z-x) + y

def gram (b : Module.Basis (Fin d) ℝ (E d)) (A : E d →ₗ[ℝ] E d) :=
  ∀ i j, inner ℝ (A (b i)) (A (b j)) = inner ℝ (b i) (b j)

theorem gram_all (b : Module.Basis (Fin d) ℝ (E d)) (A : E d →ₗ[ℝ] E d) (e : gram b A) :
    ∀ x y, inner ℝ (A x) (A y) = inner ℝ x y := by
  have left (w : E d) (h : ∀ i, inner ℝ (A (b i)) (A w) = inner ℝ (b i) w) :
      ∀ u, inner ℝ (A u) (A w) = inner ℝ u w := by
    intro u
    have k : u ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; trivial
    induction k using Submodule.span_induction with
    | mem _ hm => obtain ⟨i,rfl⟩ := hm; exact h i
    | zero => simp
    | add u v _ _ a c => rw [map_add,inner_add_left,inner_add_left,a,c]
    | smul c u _ a => rw [map_smul,real_inner_smul_left,real_inner_smul_left,a]
  intro u w
  apply left w _ u
  intro i
  rw [real_inner_comm,real_inner_comm w (b i)]
  exact left (b i) (fun j => e j i) w

def accepted (W : Set (E d)) (t : ℝ) (x y : E d) (b : Module.Basis (Fin d) ℝ (E d)) :
    Set (E d → E d) :=
  {f | ∃ v : Fin d → patch W t y,
    let u := fun i => (v i).val
    gram b (fit b y u) ∧ trial b x y u '' patch W t x = patch W t y ∧ f = trial b x y u}

theorem enumerate_matches {b : Module.Basis (Fin d) ℝ (E d)} (src : Frames W t x b) :
    accepted W t x y b = {f | ∃ g : Motion d, Match W W t x y g ∧ f = ⇑g} := by
  ext f
  constructor
  · rintro ⟨v,gr,eq,rfl⟩
    let u := fun i => (v i).val
    let A := fit b y u
    let I := A.isometryOfInner (gram_all _ _ gr)
    let L : Orth d := LinearIsometryEquiv.ofSurjective I
      (LinearMap.surjective_of_injective (f:=A) I.injective)
    let τ := fun w : E d => AffineIsometryEquiv.constVAdd ℝ (E d) w
    let g : Motion d := τ y * L.toAffineIsometryEquiv * τ (-x)
    have k : trial b x y u = ⇑g := by
      funext z
      change A (z-x)+y = y+A (-x+z)
      rw [add_comm y,add_comm (-x),sub_eq_add_neg]
    refine ⟨g,match_iff.mpr ?_,k⟩
    rw [← k]
    exact ⟨by simp [trial],eq⟩
  · rintro ⟨g,h,rfl⟩
    have eq := (match_iff.mp h).2
    have mem (i) : g (b i+x) ∈ patch W t y :=
      eq ▸ Set.mem_image_of_mem g (src i)
    let v := fun i => (⟨g (b i+x),mem i⟩ : patch W t y)
    let u := fun i => (v i).val
    have a : fit b y u = g.linearIsometryEquiv.toLinearEquiv.toLinearMap := by
      apply b.ext
      intro i
      unfold fit
      rw [Module.Basis.constr_basis]
      change g (b i+x) - y = g.linearIsometryEquiv (b i)
      rw [plus,h.center,add_sub_cancel_right]
    have k : trial b x y u = ⇑g := by
      funext z
      unfold trial
      rw [a]
      change g.linearIsometryEquiv (z-x)+y = g z
      rw [diff,h.center,sub_add_cancel]
    refine ⟨v,?_,?_,k.symm⟩
    · change gram b (fit b y u)
      rw [a]
      exact fun _ _ => g.linearIsometryEquiv.inner_map_map _ _
    · change trial b x y u '' _ = _
      rwa [k]

theorem accepted_finite (h : W.Finite) (x y : E d) (t : ℝ)
    (b : Module.Basis (Fin d) ℝ (E d)) : (accepted W t x y b).Finite := by
  let : Finite (patch W t y) := (h.subset (show patch W t y ⊆ W from fun _ hz => hz.1)).to_subtype
  apply (Set.finite_range (fun v : Fin d → patch W t y =>
    trial b x y (fun i => (v i).val))).subset
  rintro f ⟨v,_,_,e⟩
  exact ⟨v,e.symm⟩

theorem finite_search {X : Set (E d)} {m : ℕ} {U s : ℝ} {o p : E d}
    (a : Data X U) (hm : 1 ≤ m) (ht : 2*U ≤ t) (hs : t ≤ s) (le : s ≤ t+2*U)
    (hp : dist p o ≤ reach (m-1) U) (hx : dist x p ≤ 2*U) (y : E d) :
    let V := patch X (query m U t) o
    patch V s x = patch X s x ∧
    ∃ b, Frames V s x b ∧ (accepted V s x y b).Finite ∧
      accepted V s x y b = {f | ∃ g : Motion d, Match V V s x y g ∧ f = ⇑g} := by
  obtain ⟨b,src⟩ := window_frame a hm ht hp hx
  have fr : Frames (patch X (query m U t) o) s x b :=
    fun i => ⟨(src i).1,(src i).2.trans hs⟩
  have visible := patch_visible (X:=X) (safe_radius hp hx hm le)
  exact ⟨visible,b,fr,accepted_finite (a.patch_finite _ _) _ _ _ _,enumerate_matches fr⟩

end Delone
