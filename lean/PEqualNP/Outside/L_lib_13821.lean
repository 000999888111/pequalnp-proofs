import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13821 :
    let edges : List (Nat × Nat) := [(0,2),(0,3),(0,4),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,7),(2,4),(2,7),(2,8),(3,4),(3,8),(4,6),(4,7),(5,6),(5,7),(5,8),(7,8)]; let x : List Int := [-1,1,-1,1,0,-2,0,3,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-22 : Int) ∧ d - a = (156 : Int) ∧ bh 3 = (408 : Int) := by
  decide +kernel
