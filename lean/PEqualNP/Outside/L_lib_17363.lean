import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_17363 : (let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(0,8),(0,9),(1,2),(1,4),(1,6),(1,7),(1,8),(2,4),(2,8),(2,9),(3,4),(3,6),(3,7),(4,5),(4,8),(5,6),(5,7),(6,7),(7,8),(8,9)]; let x : List Int := [-2,-1,0,0,2,0,-3,-2,0,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (26 : Int) ∧ d - a = (99 : Int) ∧ bh 2 = (142 : Int)) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
