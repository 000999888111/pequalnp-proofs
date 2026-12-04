import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13760 :
    let edges : List (Nat × Nat) := [(0,3),(0,5),(0,9),(1,3),(1,4),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,7),(3,8),(3,9),(4,7),(5,7),(5,8),(5,9),(6,7),(7,8)]; let x : List Int := [3,-2,-3,-3,1,1,3,3,-1,-2]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-46 : Int) ∧ d - a = (298 : Int) ∧ bh 2 = (512 : Int) := by
  decide +kernel
