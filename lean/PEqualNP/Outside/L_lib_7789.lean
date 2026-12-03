import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7789

end PEqualNP.Outside.L_lib_7789

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_7789 : let ways := fun (keep : Bool) (a b : Fin 3) => ((List.range 9).filter (fun code => (3 : Nat).testBit b.val && (3 : Nat).testBit ((code / 3) % 3) && (a.val != b.val) && (a.val != ((code / 3) % 3)) && (b.val != ((code / 1) % 3)) && (!keep || (((code / 1) % 3) != ((code / 3) % 3))))).length; ∀ a b : Fin 3, ways true a b = (([0, 2, 0, 2, 0, 0, 3, 3, 0] : List Nat).getD (3 * a.val + b.val) 0) ∧ ways false a b = (([0, 2, 0, 2, 0, 0, 4, 4, 0] : List Nat).getD (3 * a.val + b.val) 0) := by
  intro ways
  simp only [ways]
  decide +kernel
