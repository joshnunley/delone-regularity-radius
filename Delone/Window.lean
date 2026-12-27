import Delone.Generators
import Delone.Blocks

/-! Mathematical correctness and the query radius, separate from coordinate algorithms. -/
noncomputable section
namespace Delone
variable {d m : ℕ} {X W S : Set (E d)} {t R U : ℝ} {o : E d}

theorem output_visible (a : Data X U) (hm : 1 ≤ m) (ht : 2*U ≤ t)
    (sel : Selection (patch X (query m U t) o) o m U t S)
    (f : E d → E d → Motion d) :
    (links (patch X (query m U t) o) S U t f ↔ links X S U t f) ∧
    listed (patch X (query m U t) o) S U t f = listed X S U t f := by
  have p := a.positive
  have inside := sel.inside
  rw [inner_visible p (by linarith : 0 ≤ t)] at inside
  have le : t ≤ t+2*U := by linarith
  have edges_eq {x} (hx : x ∈ S) : edges (patch X (query m U t) o) U x = edges X U x := by
    unfold edges
    rw [patch_visible (inner_safe p (inside hx) (by linarith : 2*U ≤ t+2*U))]
  have ok {x z r} (hx : x ∈ S) (hz : z ∈ edges X U x) (hr : r ∈ S) :
      Match (patch X (query m U t) o) (patch X (query m U t) o) t r z (f x z) ↔
        Match X X t r z (f x z) :=
    match_visible (inner_safe p (inside hr) le) (safe_radius (inside hx).2 hz.1.2 hm le)
  constructor
  · constructor
    · intro l x hx z hz
      obtain ⟨r,hr,k⟩ := l x hx z (by rwa [edges_eq hx])
      exact ⟨r,hr,(ok hx hz hr).mp k⟩
    · intro l x hx z hz
      rw [edges_eq hx] at hz
      obtain ⟨r,hr,k⟩ := l x hx z hz
      exact ⟨r,hr,(ok hx hz hr).mpr k⟩
  · unfold listed
    apply Set.iUnion_congr
    intro x
    apply Set.iUnion_congr
    intro hx
    rw [edges_eq hx,stab_visible (inner_safe p (inside hx) le)]

def Output (W : Set (E d)) (o : E d) (m : ℕ) (U t : ℝ) (S : Set (E d))
    (f : E d → E d → Motion d) := Selection W o m U t S ∧ links W S U t f

def Recovers (X W : Set (E d)) (o : E d) (m : ℕ) (U t : ℝ) :=
  W.Finite ∧ (∃ S f, Output W o m U t S f) ∧
    ∀ S f, Output W o m U t S f →
      S.Finite ∧ Complete X S ∧ (listed W S U t f).Finite ∧
      Subgroup.closure (listed W S U t f) = globalGroup X

theorem recover (a : Data X U) (h : OrbitLimit X m) (hm : 1 ≤ m) (o : X)
    (ht : 2*U ≤ t) (test : localTest (patch X (query m U t) o) o m U t) :
    Recovers X (patch X (query m U t) o) o m U t := by
  have p := a.positive
  have k := (test_iff a h o (by linarith)).mp test
  have win := a.patch_finite o (query m U t)
  refine ⟨win,?_,?_⟩
  · have mem : (o:E d) ∈ patch X (query m U t) o := by
      refine ⟨o.property,?_⟩
      rw [dist_self]
      unfold query reach
      have := mul_nonneg (by positivity : (0:ℝ) ≤ 2*(m:ℝ)) p.le
      linarith
    obtain ⟨S,s⟩ := select mem p m t
    have full := selected_orbits a h o ht test s
    obtain ⟨f,l⟩ := can_link full U t
    exact ⟨S,f,s,(output_visible a hm ht s f).1.mpr l⟩
  · rintro S f ⟨s,b⟩
    have full := selected_orbits a h o ht test s
    have finite : S.Finite := win.subset (fun _ hx => (s.inside hx).1)
    obtain ⟨linksEq,listEq⟩ := output_visible a hm ht s f
    rw [listEq]
    refine ⟨finite,full,?_,generate a ht k full s.root (linksEq.mp b)⟩
    apply finite.biUnion
    intro x hx
    have st : Finite (stab X t x) := a.groupFinite ⟨x,full.inside hx⟩ ht
    have ed : (edges X U x).Finite := (a.patch_finite x (2*U)).subset (fun _ hz => hz.1)
    exact (Set.finite_coe_iff.mp st).union (ed.image (f x))

theorem window {B : ℕ} (b : LinearBound B) (hb : 1 ≤ B) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (a : Data X R) (up : R ≤ U) (h : OrbitLimit X m) (o : X) :
    ∃ n : ℕ, passes X o m U n ∧ (∀ i < n, ¬passes X o m U i) ∧
      query m U (grid U n) ≤ reach m U + H m B d U ∧
      reach m U + H m B d U ≤ (36+2*(B:ℝ))*(m:ℝ)*(d:ℝ)*U ∧
      Recovers X (patch X (query m U (grid U n)) o) o m U (grid U n) := by
  obtain ⟨n,test,first,q1,q2⟩ := stop (b d hd) hb hd hm a up h o
  have data := a.enlarge up
  exact ⟨n,test,first,q1,q2,recover data h hm o (grid_lower data.positive _) test⟩

end Delone
