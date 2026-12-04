import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_14269 : (let edges : List (Nat × Nat) := [(0,3),(0,4),(0,6),(0,7),(0,9),(1,3),(1,4),(1,8),(2,5),(2,6),(3,5),(3,6),(3,7),(3,8),(3,9),(4,6),(4,8),(5,8),(6,7),(6,9),(7,9)]; let x : List Int := [-1,-3,0,0,3,-2,-3,-1,2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-66 : Int) ∧ d - a = (256 : Int) ∧ bh 4 = (1144 : Int)) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
