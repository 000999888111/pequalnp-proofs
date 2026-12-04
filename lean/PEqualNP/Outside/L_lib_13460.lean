import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_13460 : (let edges : List (Nat × Nat) := [(0,6),(1,4),(1,8),(2,4),(2,6),(2,7),(3,5),(3,7),(3,8),(4,5),(4,8),(6,7),(7,8)]; let x : List Int := [1,2,-3,2,2,2,0,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (12 : Int) ∧ d - a = (100 : Int) ∧ bh 4 = (604 : Int)) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
