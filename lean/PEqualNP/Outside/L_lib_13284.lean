import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_13284 : (let edges : List (Nat × Nat) := [(0,1),(0,3),(0,7),(1,6),(2,4),(2,5),(2,7),(3,6),(4,6),(5,6),(5,7)]; let x : List Int := [3,-2,-2,2,-1,-3,1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (4 : Int) ∧ d - a = (87 : Int) ∧ bh 3 = (343 : Int)) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
