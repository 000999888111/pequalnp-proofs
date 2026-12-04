import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13067 :
    let edges : List (Nat × Nat) := [(0,1),(0,3),(0,5),(1,3),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(5,7),(6,7)]; let x : List Int := [3,3,1,2,1,3,0,3]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (128 : Int) ∧ d - a = (22 : Int) ∧ bh 3 = (102 : Int) := by
  decide +kernel
