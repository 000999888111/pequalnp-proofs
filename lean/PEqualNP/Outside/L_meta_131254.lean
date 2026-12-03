import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131254

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.Helpers.PermInputs

theorem rel_pad (x : Fin 6 → Bool) :
    Rel 6 8 (Fin.castAdd 2) (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_append _ _ _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem wires_pad (C : Circuit) (x : Fin 6 → Bool) :
    (C.wires (List.ofFn x)).getD C.output false =
      ((relabel 6 8 (Fin.castAdd 2) C).wires (List.ofFn x ++ [false, true])).getD
        (relabel 6 8 (Fin.castAdd 2) C).output false :=
  ((rel_fold 6 8 (Fin.castAdd 2) C.gates _ _ (rel_pad x)).2.2 C.output).symm

theorem fan_relabel (C : Circuit) (ok : PEqualNP.MetaComplexity.FanInTwo C) :
    PEqualNP.MetaComplexity.FanInTwo (relabel 6 8 (Fin.castAdd 2) C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩

theorem not_relabel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 (Fin.castAdd 2) C) = PEqualNP.NotBracket.notCount C := by
  simp only [PEqualNP.NotBracket.notCount, relabel, List.filter_map, Function.comp_def, relGate, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro g _
  exact decide_eq_decide.2 Iff.rfl

def x1 : Fin 6 → Bool := ![true, false, false, false, false, false]
def x2 : Fin 6 → Bool := ![true, false, true, false, false, false]
def x3 : Fin 6 → Bool := ![true, true, true, false, false, false]
def x4 : Fin 6 → Bool := ![true, true, true, true, false, false]

theorem le12 : x1 ≤ x2 := by intro i; fin_cases i <;> decide
theorem le23 : x2 ≤ x3 := by intro i; fin_cases i <;> decide
theorem le34 : x3 ≤ x4 := by intro i; fin_cases i <;> decide

theorem t1 : (17135916806524567947 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x1) = true := by decide
theorem t2 : (17135916806524567947 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x2) = false := by decide
theorem t3 : (17135916806524567947 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x3) = true := by decide
theorem t4 : (17135916806524567947 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x4) = false := by decide

end PEqualNP.Outside.L_meta_131254

theorem PEqualNP.Outside.L_meta_131254 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (17135916806524567947 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan hC
  open PEqualNP.Outside.L_meta_131254 PEqualNP.MetaComplexity.Helpers.PermInputs in
  obtain ⟨h, mono, lt, keep⟩ := PEqualNP.MarkedInversionRank.circuit_rank (n := 6)
    (relabel 6 8 (Fin.castAdd 2) C) (fan_relabel C fan)
  rw [not_relabel] at lt

  have out : ∀ x : Fin 6 → Bool,
      ((relabel 6 8 (Fin.castAdd 2) C).wires (List.ofFn x ++ [false, true])).getD
        (relabel 6 8 (Fin.castAdd 2) C).output false =
      (17135916806524567947 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
    intro x; rw [← wires_pad]; exact hC x

  have rise : ∀ x y : Fin 6 → Bool, x ≤ y →
      (17135916806524567947 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) = true →
      (17135916806524567947 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex y) = false → h x < h y := by
    intro x y xy hx hy
    rcases (mono xy).lt_or_eq with hlt | heq
    · exact hlt
    · have := keep x y xy heq _ ((out x).trans hx)
      rw [out y, hy] at this
      exact absurd this (by decide)
  have a := rise x1 x2 le12 t1 t2
  have b := mono le23
  have c := rise x3 x4 le34 t3 t4
  have d := lt x4
  by_contra hk
  have hk := Nat.lt_of_not_le hk
  interval_cases (PEqualNP.NotBracket.notCount C) <;> simp at d <;> omega
