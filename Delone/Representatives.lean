import Delone.Stopping

noncomputable section
namespace Delone
variable {d m : ℕ} {X W S : Set (E d)} {t U : ℝ} {o : E d}

structure Selection (W : Set (E d)) (o : E d) (m : ℕ) (U t : ℝ) (S : Set (E d)) : Prop where
  inside : S ⊆ patch W (reach (m-1) U) o
  root : o ∈ S
  hit : ∀ x ∈ patch W (reach (m-1) U) o, ∃ y ∈ S, Rel W t y x
  unique : ∀ x ∈ S, ∀ y ∈ S, Rel W t x y → x = y

theorem select (h : o ∈ W) (p : 0 < U) (m : ℕ) (t : ℝ) :
    ∃ S, Selection W o m U t S := by
  classical
  let P := patch W (reach (m-1) U) o
  let a : P := ⟨o,h,by rw [dist_self]; unfold reach; exact mul_nonneg (by positivity) p.le⟩
  let r : Setoid P := Setoid.comap (fun x => (⟨x,x.property.1⟩ : W)) (types W t)
  let f : Quotient r → P := fun q => if q = Quotient.mk r a then a else q.out
  have spec (q : Quotient r) : Quotient.mk r (f q) = q := by
    unfold f
    split
    · exact (by assumption : q = Quotient.mk r a).symm
    · exact q.out_eq
  refine ⟨Set.range (fun q => (f q).val), ?_,?_,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact (f q).property
  · exact ⟨Quotient.mk r a,by simp [f,a]⟩
  · intro x hx
    let q := Quotient.mk r ⟨x,hx⟩
    exact ⟨_,⟨q,rfl⟩,Quotient.exact (spec q)⟩
  · rintro _ ⟨q,rfl⟩ _ ⟨q',rfl⟩ k
    have e : Quotient.mk r (f q) = Quotient.mk r (f q') := Quotient.sound k
    rw [spec,spec] at e
    rw [e]

structure Complete (X : Set (E d)) (S : Set (E d)) : Prop where
  inside : S ⊆ X
  hit : ∀ x ∈ X, ∃ y ∈ S, ∃ g : Motion d, g y = x ∧ Symmetry X g
  unique : ∀ x ∈ S, ∀ y ∈ S, ∀ g : Motion d, g x = y → Symmetry X g → x = y

theorem selected_orbits (a : Data X U) (h : OrbitLimit X m) (o : X)
    (ht : 2*U ≤ t) (test : localTest (patch X (query m U t) o) o m U t)
    (sel : Selection (patch X (query m U t) o) o m U t S) : Complete X S := by
  have p := a.positive
  have B := (test_iff a h o (by linarith)).mp test
  obtain ⟨inside,_,hit,unique⟩ := sel
  rw [inner_visible p (by linarith : 0 ≤ t)] at inside hit
  have sub : S ⊆ X := fun _ hz => (inside hz).1
  have fit {z : E d} (hz : z ∈ patch X (reach (m-1) U) o) :=
    inner_safe p hz (by linarith : t ≤ t+2*U)
  refine ⟨sub,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,g,hg,sg⟩ := locate a h o ⟨z,hz⟩
    have hP : (u:E d) ∈ patch X (reach (m-1) U) o := ⟨u.property,hu⟩
    obtain ⟨y,hy,b⟩ := hit u hP
    obtain ⟨f,hf⟩ := (rel_visible (fit (inside hy)) (fit hP)).mp b
    have k := (sg.localMatch hg t).mul hf
    exact ⟨y,hy,_,k.center,B.extend a a.joined (by linarith)
      (x:=⟨y,sub hy⟩) (y:=⟨z,hz⟩) k⟩
  · intro x hx y hy g e sg
    exact unique x hx y hy ((rel_visible (fit (inside hx)) (fit (inside hy))).mpr
      ⟨g,sg.localMatch e t⟩)

theorem Data.patch_finite (a : Data X U) (x : E d) (t : ℝ) : (patch X t x).Finite := by
  apply ((a.finite x t).image Subtype.val).subset
  exact fun z hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩

end Delone
