import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13289 :
    let edges : List (Nat × Nat) := [(0,4),(0,6),(1,3),(1,4),(1,6),(2,4),(3,4),(3,5),(3,6),(4,5),(5,6),(6,7)]; let x : List Int := [0,-1,2,0,-2,-1,-1,1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (2 : Int) ∧ d - a = (34 : Int) ∧ bh 4 = (208 : Int) := by
  decide +kernel
