import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_8501

end PEqualNP.Outside.L_lib_8501

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_8501 : let base := fun (a b : Fin 3) => ((List.range 729).filter (fun k => (5 : Nat).testBit b.val && (6 : Nat).testBit ((k / 3) % 3) && (a.val != b.val) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 243) % 3)) && (((k / 27) % 3) != ((k / 243) % 3)) && (((k / 81) % 3) != ((k / 243) % 3)))).length; let split := fun (a b : Fin 3) => ((List.range 2187).filter (fun k => (5 : Nat).testBit b.val && (6 : Nat).testBit ((k / 3) % 3) && (a.val != b.val) && (a.val != ((k / 27) % 3)) && (b.val != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 81) % 3)) && (((k / 9) % 3) != ((k / 243) % 3)) && (((k / 27) % 3) != ((k / 729) % 3)) && (((k / 81) % 3) != ((k / 243) % 3)) && (((k / 243) % 3) != ((k / 729) % 3)))).length; ∀ a b : Fin 3, base a b = ([0,0,11,21,0,10,21,0,0] : List Nat).getD (3*a.val+b.val) 0 ∧ split a b = ([0,0,21,43,0,22,43,0,0] : List Nat).getD (3*a.val+b.val) 0 := by
  intro base split
  simp only [base, split]
  decide +kernel
