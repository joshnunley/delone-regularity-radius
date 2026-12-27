import Delone.Representatives

noncomputable section
namespace Delone
variable {d : ℕ} {X W S : Set (E d)} {t U : ℝ}

def globalGroup (X : Set (E d)) : Subgroup (Motion d) where
  carrier := {g | Symmetry X g}
  one_mem' := Set.image_id _
  inv_mem' := by
    intro g hg
    change g '' X = X at hg
    change g.symm '' X = X
    exact (congrArg (fun s => g.symm '' s) hg.symm).trans (by simp [Set.image_image])
  mul_mem' := by
    intro g h hg hh
    change (g ∘ h) '' X = X
    exact (Set.image_image g h X).symm.trans
      ((congrArg (fun s => g '' s) (show h '' X = X from hh)).trans hg)

theorem global_mem {g : Motion d} (h : g ∈ globalGroup X) {x : E d} (hx : x ∈ X) :
    g x ∈ X := by
  rw [← show g '' X = X from h]
  exact Set.mem_image_of_mem _ hx

def edges (W : Set (E d)) (U : ℝ) (p : E d) := patch W (2*U) p \ {p}

def links (W S : Set (E d)) (U t : ℝ) (f : E d → E d → Motion d) :=
  ∀ p ∈ S, ∀ z ∈ edges W U p, ∃ r ∈ S, Match W W t r z (f p z)

def listed (W S : Set (E d)) (U t : ℝ) (f : E d → E d → Motion d) : Set (Motion d) :=
  ⋃ p ∈ S, (stab W t p : Set (Motion d)) ∪ (f p '' edges W U p)

theorem can_link (h : Complete X S) (U t : ℝ) :
    ∃ f, links X S U t f := by
  classical
  have k (p z : E d) : ∃ g : Motion d, z ∈ patch X (2*U) p → ∃ r ∈ S, Match X X t r z g := by
    by_cases e : z ∈ patch X (2*U) p
    · obtain ⟨r,hr,g,hg,sg⟩ := h.hit z e.1
      exact ⟨g,fun _ => ⟨r,hr,sg.localMatch hg t⟩⟩
    · exact ⟨1,fun hz => False.elim (e hz)⟩
  choose f hf using k
  exact ⟨f,fun p _ z hz => hf p z hz.1⟩

theorem generate (a : Data X U) (ht : 2*U ≤ t) (k : Plateau X U t)
    (h : Complete X S) {o : E d} (ho : o ∈ S) {f : E d → E d → Motion d}
    (e : links X S U t f) :
    Subgroup.closure (listed X S U t f) = globalGroup X := by
  let Γ := Subgroup.closure (listed X S U t f)
  have in_stab {p : E d} (hp : p ∈ S) {g : Motion d} (hg : g ∈ stab X t p) : g ∈ Γ :=
    Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,Or.inl hg⟩⟩)
  have in_edge {p z : E d} (hp : p ∈ S) (hz : z ∈ edges X U p) : f p z ∈ Γ :=
    Subgroup.subset_closure
      (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,Or.inr ⟨z,hz,rfl⟩⟩⟩)
  have up : Γ ≤ globalGroup X := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hg
    obtain ⟨ps,hg⟩ := Set.mem_iUnion.mp hp
    have le : U ≤ t := by linarith [a.positive]
    rcases hg with z|⟨z,hz,rfl⟩
    · exact k.extend a a.joined le (x:=⟨p,h.inside ps⟩) (y:=⟨p,h.inside ps⟩) z
    · obtain ⟨r,hr,l⟩ := e p ps z hz
      exact k.extend a a.joined le (x:=⟨r,h.inside hr⟩) (y:=⟨z,hz.1.1⟩) l
  have all (x : X) : ∃ p ∈ S, ∃ g ∈ Γ, g p = x := by
    refine a.joined (fun y => ∃ p ∈ S, ∃ g ∈ Γ, g p = y)
      ?_ ⟨o,h.inside ho⟩ x ⟨o,ho,1,Γ.one_mem,rfl⟩
    rintro u v uv ⟨p,hp,g,hg,eq⟩
    by_cases self : g⁻¹ v = p
    · exact ⟨p,hp,g,hg,(congrArg g self.symm).trans (g.apply_symm_apply v)⟩
    have hz : g⁻¹ v ∈ edges X U p := by
      refine ⟨?_,self⟩
      refine ⟨global_mem (up (Γ.inv_mem hg)) v.property,?_⟩
      rw [← metric_eq g, eq,show g (g⁻¹ v) = v from g.apply_symm_apply v]
      exact uv
    obtain ⟨r,hr,b⟩ := e p hp _ hz
    exact ⟨r,hr,_,Γ.mul_mem hg (in_edge hp hz),
      (congrArg g b.center).trans (g.apply_symm_apply v)⟩
  refine le_antisymm up ?_
  intro g hg
  obtain ⟨p,hp,k,hk,z⟩ := all ⟨g o,global_mem hg (h.inside ho)⟩
  have s := (globalGroup X).mul_mem ((globalGroup X).inv_mem hg) (up hk)
  have q : (g⁻¹*k) p = o := (congrArg g.symm z).trans (g.symm_apply_apply o)
  have u := h.unique _ hp _ ho _ q s
  subst p
  have sym : Symmetry X (g⁻¹*k) := s
  have l := in_stab ho (show g⁻¹*k ∈ stab X t o from sym.localMatch q t)
  simpa using Γ.mul_mem hk (Γ.inv_mem l)

end Delone
