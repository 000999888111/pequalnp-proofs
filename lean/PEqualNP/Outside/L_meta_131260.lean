import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131260
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := fun i => ⟨i.1, by omega⟩

def pt (m : Nat) : Fin 6 → Bool := fun i => m.testBit i

theorem rel0 (x : Fin 6 → Bool) :
    Rel 6 8 emb (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_append _ _ _ _ (by simpa [emb] using hw)]
    rfl
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp <;> omega), List.getD_eq_default _ _ (by simp <;> omega)]

theorem wire_eq (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb C.output) false
      = C.eval (List.ofFn x) :=
  (rel_fold 6 8 emb C.gates _ _ (rel0 x)).2.2 C.output

theorem fan_rel (C : Circuit) (fan : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩

theorem not_rel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  simp [PEqualNP.NotBracket.notCount, relabel, List.filter_map, Function.comp_def, relGate]
  congr!

theorem idx (m : Nat) (hm : m < 64) : tableIndex (pt m) = m := by
  revert m
  decide

end PEqualNP.Outside.L_meta_131260

open PEqualNP.Outside.L_meta_131260
theorem PEqualNP.Outside.L_meta_131260 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (15384531076412100848 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan hev
  obtain ⟨h, hmono, hbound, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) _ (fan_rel C fan)
  rw [not_rel] at hbound
  have v4 : C.eval (List.ofFn (pt 4)) = true := by rw [hev, idx 4 (by omega)]; decide
  have v20 : C.eval (List.ofFn (pt 20)) = false := by rw [hev, idx 20 (by omega)]; decide
  have v28 : C.eval (List.ofFn (pt 28)) = true := by rw [hev, idx 28 (by omega)]; decide
  have v29 : C.eval (List.ofFn (pt 29)) = false := by rw [hev, idx 29 (by omega)]; decide
  have l1 : pt 4 ≤ pt 20 := by decide
  have l2 : pt 20 ≤ pt 28 := by decide
  have l3 : pt 28 ≤ pt 29 := by decide
  have m1 := hmono l1
  have m2 := hmono l2
  have m3 := hmono l3
  have s1 : h (pt 4) ≠ h (pt 20) := by
    intro e
    have := hstep _ _ l1 e (PEqualNP.MetaComplexity.Helpers.PermInputs.wmap 6 8 emb C.output)
    rw [wire_eq, wire_eq, v4, v20] at this
    exact absurd (this rfl) (by decide)
  have s2 : h (pt 28) ≠ h (pt 29) := by
    intro e
    have := hstep _ _ l3 e (PEqualNP.MetaComplexity.Helpers.PermInputs.wmap 6 8 emb C.output)
    rw [wire_eq, wire_eq, v28, v29] at this
    exact absurd (this rfl) (by decide)
  have b := hbound (pt 29)
  by_contra hc
  have : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases this with e | e <;> rw [e] at b <;> omega
