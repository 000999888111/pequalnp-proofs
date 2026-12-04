import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13412 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(1,6),(1,7),(2,4),(2,5),(2,7),(3,4),(3,5),(4,5),(5,6),(5,9),(6,7),(6,8),(6,9),(7,9)]; let x : List Int := [-1,0,3,3,-3,-1,-2,-2,-1,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (193 : Int) ∧ bh 3 = (549 : Int) := by
  decide +kernel
