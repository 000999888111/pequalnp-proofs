import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17470 :
    let edges : List (Nat × Nat) := [(0,3),(1,2),(1,4),(1,5),(1,7),(2,3),(2,9),(3,6),(4,6),(4,8),(6,7),(6,8),(7,9)]; let x : List Int := [-1,1,-2,1,2,1,-3,3,-2,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-24 : Int) ∧ d - a = (146 : Int) ∧ bh 3 = (538 : Int) := by
  decide +kernel
