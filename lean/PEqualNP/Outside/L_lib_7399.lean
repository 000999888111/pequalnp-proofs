import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7399

end PEqualNP.Outside.L_lib_7399

open PEqualNP.Outside.L_lib_7399 in
theorem PEqualNP.Outside.L_lib_7399 :
    let src4 (e : Fin 4) : Fin 4 :=
      if e.val = 0 then (0 : Fin 4)
      else if e.val = 1 then (2 : Fin 4)
      else if e.val = 2 then (2 : Fin 4)
      else (0 : Fin 4)
    let dst4 (e : Fin 4) : Fin 4 :=
      if e.val = 0 then (1 : Fin 4)
      else if e.val = 1 then (1 : Fin 4)
      else if e.val = 2 then (3 : Fin 4)
      else (3 : Fin 4)
    let z4 (e : Fin 4) : ℤ :=
      if e.val = 0 then (2 : ℤ)
      else if e.val = 1 then (1 : ℤ)
      else if e.val = 2 then (-1 : ℤ)
      else (1 : ℤ)
    ((∀ v : Fin 4, (3 : ℤ) ∣
        (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 =>
          (if src4 e = v then z4 e else (0 : ℤ)) - (if dst4 e = v then z4 e else (0 : ℤ)))) ∧
      ¬ ((2 : ℤ) ∣ (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 => z4 e)) ∧
      (Finset.univ : Finset (Fin 4)).sum (fun e : Fin 4 => z4 e * z4 e) = (7 : ℤ)) := by
  intro src4 dst4 z4
  decide
