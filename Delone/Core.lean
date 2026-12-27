import Delone.Products

/-! The index calculation in the centralizer, retaining both conjugates when needed. -/
noncomputable section
namespace Delone
variable {P Q : Type*} [Group P] [Group Q]

def AbelianPart (A : Subgroup P) := ∀ x ∈ A, ∀ y ∈ A, Commute x y

def Scalars (q : P →* Q) :=
  ∀ W : Subgroup P, W.Normal → AbelianPart W → W ≤ q.ker

theorem core_index [Finite P] {A A' W : Subgroup P} {j : ℕ}
    (a : A.index ≤ j) (b : A'.index ≤ j) (incl : A ⊓ A' ≤ W) : W.index ≤ j^2 := by
  have u := Subgroup.relIndex_le_of_le_left (L := ⊤) incl (by
    rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
  rw [Subgroup.relIndex_top_right,Subgroup.relIndex_top_right] at u
  rw [sq]
  exact u.trans (Subgroup.index_inf_le.trans (Nat.mul_le_mul a b))

theorem two_cosets [Finite P] (H : Subgroup P) (e : H.index ≤ 2) :
    ∃ g : P, ∀ u, u*g ∈ H ∨ u ∈ H := by
  by_cases b : H.index = 2
  · obtain ⟨g,fg⟩ := Subgroup.index_eq_two_iff.mp b
    exact ⟨g,fun u => (fg u).or⟩
  have z : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have k := Subgroup.index_eq_one.mp (show H.index = 1 by omega)
  exact ⟨1,fun u => Or.inr (by rw [k]; trivial)⟩

theorem central_index [Finite P] (q : P →* Q) (scalar : Scalars q)
    (N D : Subgroup P) [D.Normal] (central : ∀ n ∈ N, ∀ x ∈ D, Commute n x)
    (two : (N ⊔ D).index ≤ 2) (A : Subgroup D) [A.Normal] (ab : AbelianPart A)
    {j : ℕ} (idx : A.index ≤ j) : Nat.card (q.domRestrict D).range ≤ j^2 := by
  let T := A.map D.subtype
  have core : T.normalCore ≤ q.ker := by
    apply scalar _ inferInstance
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := Subgroup.mem_map.mp (T.normalCore_le hx)
    obtain ⟨v,hv,rfl⟩ := Subgroup.mem_map.mp (T.normalCore_le hy)
    exact (ab u hu v hv).map D.subtype
  have keeps (b : P) (hb : b ∈ N ⊔ D) (x : D) (hx : x ∈ A) :
      b * x.val * b⁻¹ ∈ T := by
    obtain ⟨n,hn,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hb
    let y : D := ⟨z,hz⟩
    let v := y * x * y⁻¹
    have u : v ∈ A := Subgroup.Normal.conj_mem inferInstance _ hx y
    have eq : n*z*x.val*(n*z)⁻¹ = v.val := by
      calc
        _ = n*v.val*n⁻¹ := by simp [v,y,mul_assoc]
        _ = v.val := by rw [(central n hn _ v.property).eq, mul_inv_cancel_right]
    rw [eq]
    exact ⟨v,u,rfl⟩
  obtain ⟨g,hg⟩ := two_cosets _ two
  let e : MulAut D := MulAut.conjNormal g⁻¹
  have idx' : (A.comap e.toMonoidHom).index ≤ j :=
    (A.index_comap_of_surjective (f:=e.toMonoidHom) e.surjective).trans_le idx
  rw [← Subgroup.index_ker]
  apply core_index idx idx'
  intro x hx
  suffices x.val ∈ T.normalCore from core this
  intro b
  rcases hg b with hb|hb
  · have t := keeps (b*g) hb (e x) hx.2
    simpa [e, MulAut.conjNormal_apply,mul_assoc] using t
  · exact keeps b hb x hx.1

end Delone
