import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_132200

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def pi6 : Fin 6 → Fin 8 := Fin.castAdd 2

def pad (x : Fin 6 → Bool) : Fin 8 → Bool := Fin.append x ![false, true]

theorem pad_comp (x : Fin 6 → Bool) : pad x ∘ pi6 = x := by
  funext i
  simp [pad, pi6, Fin.append_left]

theorem pad_ofFn (x : Fin 6 → Bool) : List.ofFn (pad x) = List.ofFn x ++ [false, true] := by
  unfold pad
  rw [List.ofFn_fin_append]
  rfl

theorem relabel_eval (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 pi6 C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 pi6 C.output) false
      = C.eval (List.ofFn x) := by
  have h := (rel_fold 6 8 pi6 C.gates _ _ (rel_init 6 8 pi6 (pad x))).2.2 C.output
  rw [pad_comp, pad_ofFn] at h
  exact h

theorem relabel_fan (C : Circuit) (hC : FanInTwo C) : FanInTwo (relabel 6 8 pi6 C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(hC g0 hg0).1, by simpa [relGate] using (hC g0 hg0).2⟩

theorem relabel_notCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 pi6 C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp only [List.filter_map]
  simp [Function.comp_def, relGate]
  rfl

def pa : Fin 6 → Bool := ![false, true, false, false, false, false]
def pb : Fin 6 → Bool := ![false, true, false, false, true, true]
def pc : Fin 6 → Bool := ![false, true, true, false, true, true]
def pd : Fin 6 → Bool := ![true, true, true, false, true, true]

theorem hab : pa ≤ pb := by decide
theorem hbc : pb ≤ pc := by decide
theorem hcd : pc ≤ pd := by decide

theorem ta : (18406471595270138980 : Nat).testBit (tableIndex pa) = true := by
  simp [tableIndex, pa, Fin.sum_univ_succ]
  decide
theorem tb : (18406471595270138980 : Nat).testBit (tableIndex pb) = false := by
  simp [tableIndex, pb, Fin.sum_univ_succ]
  decide
theorem tc : (18406471595270138980 : Nat).testBit (tableIndex pc) = true := by
  simp [tableIndex, pc, Fin.sum_univ_succ]
  decide
theorem td : (18406471595270138980 : Nat).testBit (tableIndex pd) = false := by
  simp [tableIndex, pd, Fin.sum_univ_succ]
  decide

end PEqualNP.Outside.L_meta_132200

theorem PEqualNP.Outside.L_meta_132200 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18406471595270138980 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C hfan hev
  open PEqualNP.Outside.L_meta_132200 PEqualNP.MetaComplexity.Helpers.PermInputs in
  obtain ⟨h, hmono, hbound, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 pi6 C) (relabel_fan C hfan)
  open PEqualNP.Outside.L_meta_132200 PEqualNP.MetaComplexity.Helpers.PermInputs in
  have key : ∀ x y : Fin 6 → Bool, x ≤ y → C.eval (List.ofFn x) = true →
      C.eval (List.ofFn y) = false → h x < h y := by
    intro x y xy ex ey
    rcases lt_or_eq_of_le (hmono xy) with lt | eq
    · exact lt
    · have := hstep x y xy eq (wmap 6 8 pi6 C.output) (by rw [relabel_eval]; exact ex)
      rw [relabel_eval, ey] at this
      exact absurd this (by decide)
  open PEqualNP.Outside.L_meta_132200 in
  have h1 := key pa pb hab (by rw [hev]; exact ta) (by rw [hev]; exact tb)
  open PEqualNP.Outside.L_meta_132200 in
  have h2 := key pc pd hcd (by rw [hev]; exact tc) (by rw [hev]; exact td)
  open PEqualNP.Outside.L_meta_132200 in
  have h3 := hmono hbc
  open PEqualNP.Outside.L_meta_132200 in
  have h4 := hbound pd
  rw [relabel_notCount] at h4
  by_contra hlt
  have hle : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    calc 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
      _ = 2 := by norm_num
  omega
