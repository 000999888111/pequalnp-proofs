import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13447 :
    let edges : List (Nat × Nat) := [(0,5),(1,2),(1,3),(1,4),(1,6),(3,4),(3,7),(3,8),(5,9),(6,8),(6,9),(7,8)]; let x : List Int := [1,-3,1,1,-2,3,0,1,0,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (22 : Int) ∧ d - a = (66 : Int) ∧ bh 4 = (525 : Int) := by
  decide +kernel
