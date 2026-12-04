import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_17366 : (let edges : List (Nat × Nat) := [(0,2),(0,4),(0,6),(0,8),(0,9),(1,5),(1,7),(1,8),(2,3),(2,5),(2,6),(2,9),(3,6),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(6,9),(7,9),(8,9)]; let x : List Int := [-1,0,0,2,3,2,-2,-2,0,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-12 : Int) ∧ d - a = (169 : Int) ∧ bh 3 = (473 : Int)) := by
  first
  | decide +kernel
  | (dsimp only; decide +kernel)
  | decide
  | (dsimp only; decide)
  | rfl
