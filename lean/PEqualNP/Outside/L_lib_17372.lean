import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17372 : let edges : List (Nat × Nat) := [(0,2),(0,8),(1,4),(1,5),(1,7),(2,3),(2,6),(2,8),(3,4),(3,6),(4,7),(4,8),(5,6),(5,8),(6,7),(7,8)]; let x : List Int := [3,-3,3,0,3,0,0,-2,2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (28 : Int) ∧ d - a = (125 : Int) ∧ bh 4 = (701 : Int) := by
  dsimp only
  decide +kernel
