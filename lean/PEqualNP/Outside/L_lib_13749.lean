import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13749 :
    let edges : List (Nat × Nat) := [(0,2),(0,4),(0,5),(0,6),(0,9),(1,2),(1,3),(1,5),(1,6),(2,4),(2,7),(3,5),(3,6),(3,7),(3,8),(5,7),(5,8),(7,9)]; let x : List Int := [-1,2,3,-2,0,1,1,2,2,-3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (-8 : Int) ∧ d - a = (135 : Int) ∧ bh 3 = (447 : Int) := by
  decide +kernel
