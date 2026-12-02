import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131285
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

end PEqualNP.Outside.L_meta_131285

open PEqualNP.Outside.L_meta_131285
theorem PEqualNP.Outside.L_meta_131285 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (3977582269610394624 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan hev
  obtain ⟨h, hmono, hbound, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) _ (fan_rel C fan)
  rw [not_rel] at hbound
  have v16 : C.eval (List.ofFn (pt 16)) = true := by rw [hev, idx 16 (by omega)]; decide
  have v17 : C.eval (List.ofFn (pt 17)) = false := by rw [hev, idx 17 (by omega)]; decide
  have v49 : C.eval (List.ofFn (pt 49)) = true := by rw [hev, idx 49 (by omega)]; decide
  have v51 : C.eval (List.ofFn (pt 51)) = false := by rw [hev, idx 51 (by omega)]; decide
  have l1 : pt 16 ≤ pt 17 := by decide
  have l2 : pt 17 ≤ pt 49 := by decide
  have l3 : pt 49 ≤ pt 51 := by decide
  have m1 := hmono l1
  have m2 := hmono l2
  have m3 := hmono l3
  have s1 : h (pt 16) ≠ h (pt 17) := by
    intro e
    have := hstep _ _ l1 e (PEqualNP.MetaComplexity.Helpers.PermInputs.wmap 6 8 emb C.output)
    rw [wire_eq, wire_eq, v16, v17] at this
    exact absurd (this rfl) (by decide)
  have s2 : h (pt 49) ≠ h (pt 51) := by
    intro e
    have := hstep _ _ l3 e (PEqualNP.MetaComplexity.Helpers.PermInputs.wmap 6 8 emb C.output)
    rw [wire_eq, wire_eq, v49, v51] at this
    exact absurd (this rfl) (by decide)
  have b := hbound (pt 51)
  by_contra hc
  have : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases this with e | e <;> rw [e] at b <;> omega
