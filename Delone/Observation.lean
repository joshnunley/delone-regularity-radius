import Delone.Locate

/-! The test is a predicate on the finite observed window alone. -/
noncomputable section
namespace Delone
variable {d m : ℕ} {X W : Set (E d)} {t s U w : ℝ} {x y o : E d} {g : Motion d}

def query (m : ℕ) (U t : ℝ) := reach m U + t + 2*U

def localTest (W : Set (E d)) (o : E d) (m : ℕ) (U t : ℝ) :=
  (∀ x ∈ patch W (reach (m-1) U) o, ∀ y ∈ patch W (reach (m-1) U) o,
    Rel W t x y → Rel W (t+2*U) x y) ∧
  (∀ x ∈ patch W (reach (m-1) U) o, stab W (t+2*U) x = stab W t x)

theorem patch_visible (e : dist x o + s ≤ w) :
    patch (patch X w o) s x = patch X s x := by
  ext z
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨hz,le⟩ =>
    ⟨⟨hz,(dist_triangle _ x _).trans ((add_le_add_left le _).trans (by rwa [add_comm]))⟩,le⟩⟩

theorem match_visible (ex : dist x o + s ≤ w) (ey : dist y o + s ≤ w) :
    Match (patch X w o) (patch X w o) s x y g ↔ Match X X s x y g := by
  rw [match_iff, match_iff, patch_visible ex, patch_visible ey]

theorem rel_visible (ex : dist x o + s ≤ w) (ey : dist y o + s ≤ w) :
    Rel (patch X w o) s x y ↔ Rel X s x y :=
  exists_congr fun _ => match_visible ex ey

theorem stab_visible (ex : dist x o + s ≤ w) :
    stab (patch X w o) s x = stab X s x := by
  ext g
  exact match_visible ex ex

theorem safe_radius (xP : dist x o ≤ reach (m-1) U)
    (xy : dist y x ≤ 2*U) (hm : 1 ≤ m) (le : s ≤ t+2*U) :
    dist y o + s ≤ query m U t := by
  have e : reach m U = reach (m-1) U + 2*U := by
    rw [← reach_next,Nat.sub_add_cancel hm]
  unfold query
  linarith [dist_triangle y x o]

theorem inner_visible (p : 0 < U) (ht : 0 ≤ t) :
    patch (patch X (query m U t) o) (reach (m-1) U) o = patch X (reach (m-1) U) o := by
  apply patch_visible
  rw [dist_self,zero_add]
  exact (reach_mono p (Nat.sub_le m 1)).trans (by unfold query; linarith)

theorem inner_safe (p : 0 < U) (h : x ∈ patch X (reach (m-1) U) o)
    (le : s ≤ t+2*U) : dist x o + s ≤ query m U t := by
  unfold query
  linarith [le_trans h.2 (reach_mono p (Nat.sub_le m 1))]

theorem test_iff (a : Data X U) (b : OrbitLimit X m) (o : X) (ht : 0 ≤ t) :
    localTest (patch X (query m U t) o) o m U t ↔ Plateau X U t := by
  have p := a.positive
  have e : t ≤ t+2*U := by linarith
  let P := patch X (reach (m-1) U) o
  have fit {x : E d} (h : x ∈ P) {s : ℝ} (le : s ≤ t+2*U) :=
    inner_safe p (x:=x) h le
  unfold localTest
  rw [inner_visible p ht]
  constructor
  · rintro ⟨lift,flat⟩
    constructor
    · intro x y k
      obtain ⟨u,hu,g,hg,sg⟩ := locate a b o x
      obtain ⟨v,hv,h,hh,sh⟩ := locate a b o y
      have uP : (u:E d) ∈ P := ⟨u.property,hu⟩
      have vP : (v:E d) ∈ P := ⟨v.property,hv⟩
      obtain ⟨f,hf⟩ := k
      have h1 := ((sh.localMatch hh t).inv.mul hf).mul (sg.localMatch hg t)
      have r := lift u uP v vP ((rel_visible (fit uP e) (fit vP e)).mpr ⟨_,h1⟩)
      obtain ⟨l,hl⟩ := (rel_visible (fit uP le_rfl) (fit vP le_rfl)).mp r
      exact ⟨_, ((sh.localMatch hh _).mul hl).mul (sg.localMatch hg _).inv⟩
    · intro x
      obtain ⟨u,hu,g,hg,sg⟩ := locate a b o x
      have uP : (u:E d) ∈ P := ⟨u.property,hu⟩
      apply (sg.localMatch hg _).transfer e
      have k := flat u uP
      rwa [stab_visible (fit uP le_rfl),stab_visible (fit uP e)] at k
  · intro A
    constructor
    · intro x hx y hy
      rw [rel_visible (fit hx e) (fit hy e),rel_visible (fit hx le_rfl) (fit hy le_rfl)]
      exact A.liftType ⟨x,hx.1⟩ ⟨y,hy.1⟩
    · intro x hx
      rw [stab_visible (fit hx le_rfl),stab_visible (fit hx e)]
      exact A.flat ⟨x,hx.1⟩

end Delone
