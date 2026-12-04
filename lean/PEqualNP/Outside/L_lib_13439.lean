import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_13439 :
    let edges : List (Nat × Nat) := [(0,1),(0,4),(0,5),(1,6),(2,3),(2,4),(2,5),(2,7),(3,6),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(7,8)]; let x : List Int := [3,2,-2,-2,-2,1,2,-2,-1]; let val := fun (i : Nat) => x.getD i 0; let a := edges.foldl (fun (s : Int) e => s + 2 * val e.1 * val e.2) 0; let d := edges.foldl (fun (s : Int) e => s + val e.1 ^ 2 + val e.2 ^ 2) 0; let q := x.foldl (fun (s : Int) y => s + y ^ 2) 0; let bh := fun (r : Int) => (r ^ 2 - 1) * q + d - r * a; a = (20 : Int) ∧ d - a = (102 : Int) ∧ bh 4 = (567 : Int) := by
  decide +kernel
