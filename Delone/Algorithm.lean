import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Ring.Defs

/-! The reconstruction from one expanding window as a program. It is written for any ordered
field and uses the coordinates only through field operations, equality and order tests.
Over the rational numbers it can be run. Correctness is proved in `Correct`. -/
namespace Delone.Exec
variable {K : Type*} [Field K] [LinearOrder K] {d : ℕ}

/-- A site with coordinates in K. -/
abbrev Site (K : Type*) (d : ℕ) := Fin d → K

/-- The listed sites within distance r of x, by squared distances. -/
def ball (W : List (Site K d)) (r : K) (x : Site K d) : List (Site K d) :=
  W.filter fun z => ∑ i, (z i - x i)^2 ≤ r^2

def tuples {α : Type*} (L : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => L.flatMap fun a => (tuples L n).map fun v => Fin.cons a v

/-- The matrix with the differences from x as columns. -/
def columns (x : Site K d) (v : Fin d → Site K d) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => v j i - x i

/-- The inverse by Cramer's rule. -/
def recip (M : Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K := M.det⁻¹ • M.adjugate

/-- A matrix with evaluated entries, so that they are computed once. -/
structure Table (K : Type*) (d : ℕ) where
  rows : Vector (Vector K d) d

def Table.get (T : Table K d) : Matrix (Fin d) (Fin d) K := fun i j => T.rows[i][j]

def table (A : Matrix (Fin d) (Fin d) K) : Table K d :=
  ⟨Vector.ofFn fun i => Vector.ofFn fun j => A i j⟩

omit [Field K] [LinearOrder K] in
@[simp] theorem table_get (A : Matrix (Fin d) (Fin d) K) : (table A).get = A := by
  funext i j
  simp [Table.get, table]

/-- Independent differences from x to members of the patch P. -/
def frame (P : List (Site K d)) (x : Site K d) : Option (Matrix (Fin d) (Fin d) K) :=
  ((tuples P d).map (columns x)).find? fun M => M.det ≠ 0

/-- The affine map with linear part A that takes x to y. -/
def act (A : Matrix (Fin d) (Fin d) K) (x y z : Site K d) : Site K d :=
  fun i => y i + ∑ j, A i j * (z j - x j)

/-- The matrix is orthogonal and the map takes the patch P onto the patch Q. -/
def Fits (P Q : List (Site K d)) (x y : Site K d) (A : Matrix (Fin d) (Fin d) K) : Prop :=
  A.transpose * A = 1 ∧ (∀ z ∈ P, act A x y z ∈ Q) ∧ ∀ w ∈ Q, ∃ z ∈ P, act A x y z = w

instance (P Q : List (Site K d)) (x y : Site K d) (A : Matrix (Fin d) (Fin d) K) :
    Decidable (Fits P Q x y A) := by unfold Fits; infer_instance

/-- All matches from x to y with the given patches, each given by its linear part. -/
def search (P Q : List (Site K d)) (x y : Site K d) : List (Matrix (Fin d) (Fin d) K) :=
  match frame P x with
  | none => []
  | some M =>
    let N := table (recip M)
    (tuples Q d).filterMap fun v =>
      let A := table (columns y v * N.get)
      if Fits P Q x y A.get then some A.get else none

/-- All matches from x to y at radius r. -/
def maps (W : List (Site K d)) (r : K) (x y : Site K d) : List (Matrix (Fin d) (Fin d) K) :=
  search (ball W r x) (ball W r y) x y

/-- The radius of the ball that meets every orbit. -/
def start (m : ℕ) (U : K) : K := 2*((m-1 : ℕ):K)*U

/-- The radius of the patches in step n. -/
def radius (U : K) (n : ℕ) : K := 2*((n:K)+1)*U

/-- The radius of the observation in step n. -/
def window (m : ℕ) (U : K) (n : ℕ) : K := 2*(m:K)*U + radius U n + 2*U

/-- No type splits and no pointed group shrinks between the radii t and t+2U. -/
def Stable (W : List (Site K d)) (o : Site K d) (m : ℕ) (U t : K) : Prop :=
  (∀ x ∈ ball W (start m U) o, ∀ y ∈ ball W (start m U) o,
    maps W t x y ≠ [] → maps W (t+2*U) x y ≠ []) ∧
  ∀ x ∈ ball W (start m U) o, ∀ A ∈ maps W t x x, A ∈ maps W (t+2*U) x x

instance (W : List (Site K d)) (o : Site K d) (m : ℕ) (U t : K) :
    Decidable (Stable W o m U t) := by unfold Stable; infer_instance

/-- Extend S by the members of the second list that are not related to an earlier choice. -/
def greedy {α : Type*} (T : α → α → Prop) [DecidableRel T] : List α → List α → List α
  | S, [] => S
  | S, x :: P => if ∃ r ∈ S, T r x then greedy T S P else greedy T (S ++ [x]) P

/-- One site of each type, starting with o. -/
def sites (W : List (Site K d)) (o : Site K d) (m : ℕ) (U t : K) : List (Site K d) :=
  greedy (fun r x => maps W t r x ≠ []) [o] (ball W (start m U) o)

/-- An affine map given by its linear part and one site with its image. -/
structure Move (K : Type*) (d : ℕ) where
  linear : Matrix (Fin d) (Fin d) K
  source : Site K d
  target : Site K d

/-- One match to z from a chosen site. -/
def link (W : List (Site K d)) (t : K) (S : List (Site K d)) (z : Site K d) : Option (Move K d) :=
  S.findSome? fun r => (maps W t r z).head?.map fun A => ⟨A,r,z⟩

/-- The pointed groups of the chosen sites and one match to each of their neighbors. -/
def moves (W : List (Site K d)) (U t : K) (S : List (Site K d)) : List (Move K d) :=
  S.flatMap fun p => (maps W t p p).map (fun A => ⟨A,p,p⟩) ++
    ((ball W (2*U) p).filter fun z => z ≠ p).filterMap (link W t S)

/-- The step in which the procedure stops, one site per orbit and generators. -/
structure Result (K : Type*) (d : ℕ) where
  step : ℕ
  sites : List (Site K d)
  moves : List (Move K d)

/-- One step. The argument Q w is the list of sites within distance w of o. -/
def attempt (Q : K → List (Site K d)) (o : Site K d) (m : ℕ) (U : K) (n : ℕ) :
    Option (Result K d) :=
  let W := Q (window m U n)
  let t := radius U n
  if Stable W o m U t then
    let S := sites W o m U t
    some ⟨n,S,moves W U t S⟩
  else none

/-- A number of steps that suffices for every set with at most m orbits. -/
def limit (d m : ℕ) : ℕ := 8*(m*d+1) + (5*m*d^2+m)

/-- Enlarge the window step by step until the test succeeds. -/
def reconstruct (Q : K → List (Site K d)) (o : Site K d) (m : ℕ) (U : K) : Option (Result K d) :=
  (List.range (limit d m)).findSome? (attempt Q o m U)

end Delone.Exec
