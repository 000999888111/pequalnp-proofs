import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_12220 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,4),(0,6),(1,2),(1,3),(1,6),(1,8),(2,5),(2,6),(2,7),(2,8),(2,9),(3,4),(3,8),(3,9),(4,6),(4,7),(5,6),(5,9),(6,8),(6,9),(7,8),(7,9)]; let x : List Int := [-1,1,-3,-1,1,2,-2,1,-3,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (164 : Int) ∧ bh 2 = (258 : Int) := by
  decide +kernel
