import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17408 :
  let edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,7),(0,8),(1,2),(1,4),(1,9),(2,3),(2,9),(4,5),(5,6),(6,8),(7,9)]; let x : List Int := [1,-3,1,3,-2,-3,-2,2,3,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (36 : Int) ∧ d - a = (90 : Int) ∧ bh 3 = (426 : Int) := by
  decide +kernel
