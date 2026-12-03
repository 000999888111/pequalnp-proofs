import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

theorem PEqualNP.Outside.L_meta_131256 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (12804084742342705151 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan computes

  let bits (m : Nat) (i : Fin 4) : Bool := m.testBit i.val
  obtain ⟨rank, mono, bound, stable⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 4) C fan
  have rise (x y : Fin 4 → Bool) (xy : x ≤ y)
      (hx : C.eval (List.ofFn x ++ [false, true]) = true)
      (hy : C.eval (List.ofFn y ++ [false, true]) = false) : rank x < rank y := by
    apply lt_of_le_of_ne (mono xy)
    intro equal
    have kept := stable x y xy equal C.output hx
    change C.eval (List.ofFn y ++ [false, true]) = true at kept
    rw [hy] at kept
    contradiction
  have at0 : C.eval (List.ofFn (bits 0) ++ [false, true]) = true := by
    rw [show List.ofFn (bits 0) ++ [false, true] =
        List.ofFn (fun i : Fin 6 => (32 : Nat).testBit i.val) from by decide, computes]
    decide
  have at2 : C.eval (List.ofFn (bits 2) ++ [false, true]) = false := by
    rw [show List.ofFn (bits 2) ++ [false, true] =
        List.ofFn (fun i : Fin 6 => (34 : Nat).testBit i.val) from by decide, computes]
    decide
  have at3 : C.eval (List.ofFn (bits 3) ++ [false, true]) = true := by
    rw [show List.ofFn (bits 3) ++ [false, true] =
        List.ofFn (fun i : Fin 6 => (35 : Nat).testBit i.val) from by decide, computes]
    decide
  have at7 : C.eval (List.ofFn (bits 7) ++ [false, true]) = false := by
    rw [show List.ofFn (bits 7) ++ [false, true] =
        List.ofFn (fun i : Fin 6 => (39 : Nat).testBit i.val) from by decide, computes]
    decide
  have first := rise (bits 0) (bits 2) (by decide) at0 at2
  have middle : rank (bits 2) ≤ rank (bits 3) := mono (show bits 2 ≤ bits 3 by decide)
  have second := rise (bits 3) (bits 7) (by decide) at3 at7
  have lastBound := bound (bits 7)
  by_contra! small
  have cases' : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases cases' with h | h <;> simp [h] at lastBound <;> omega
