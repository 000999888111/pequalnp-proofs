import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_13464 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,6),(0,8),(1,3),(1,5),(1,6),(1,9),(2,7),(3,6),(4,5),(4,6),(4,9),(5,6),(6,9)]; let x : List Int := [-1,-2,-1,2,3,3,-1,1,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-20 : Int) ∧ d - a = (124 : Int) ∧ bh 3 = (420 : Int)) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
