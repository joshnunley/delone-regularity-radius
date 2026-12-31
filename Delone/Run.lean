import Delone.Algorithm
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation

/-! Three runs over the rational numbers. The entries are the step at which the program
stops, the number of sites and the number of moves. This is a test and not part of a proof. -/
namespace Delone.Exec.Run

/-- The sites of a periodic set on the line, given by the sites in one unit interval. -/
def line (basis : List ℚ) (w : ℚ) : List (Site ℚ 1) :=
  let n := w.ceil.toNat + 1
  ((List.range (2*n+1)).flatMap fun (k : ℕ) => basis.map fun b => (k:ℚ)-(n:ℚ)+b).filterMap
    fun x => if x^2 ≤ w^2 then some (fun _ => x) else none

/-- The square lattice. -/
def square (w : ℚ) : List (Site ℚ 2) :=
  let n := w.ceil.toNat + 1
  let c := (List.range (2*n+1)).map fun (k : ℕ) => (k:ℚ)-(n:ℚ)
  (c.flatMap fun x => c.map fun y => ![x,y]).filter fun z => z 0^2 + z 1^2 ≤ w^2

def summary {d : ℕ} (r : Option (Result ℚ d)) : Option (ℕ × ℕ × ℕ) :=
  r.map fun r => (r.step,r.sites.length,r.moves.length)

#guard summary (reconstruct (line [0]) 0 1 (1/2)) = some (0,1,4)
#guard summary (reconstruct (line [0,1/5,1/2]) 0 3 (1/4)) = some (0,3,11)
#guard summary (reconstruct (line [0,1/3]) 0 2 (1/3)) = some (0,1,3)
#guard summary (reconstruct square 0 1 (3/4)) = some (0,1,16)

end Delone.Exec.Run
