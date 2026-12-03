import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_136011_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def π6 : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩

def ext8 (x : Fin 6 → Bool) : Fin 8 → Bool :=
  fun i => if h : i.val < 6 then x ⟨i.val, h⟩ else decide (i.val = 7)

theorem ext8_comp (x : Fin 6 → Bool) : ext8 x ∘ π6 = x := by
  funext i; simp [ext8, π6, i.isLt]

theorem ofFn_ext8 (x : Fin 6 → Bool) : List.ofFn x ++ [false, true] = List.ofFn (ext8 x) := by
  simp [List.ofFn_succ, ext8, Fin.succ]

theorem notCount_relabel (C : Circuit) : PEqualNP.NotBracket.notCount (relabel 6 8 π6 C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp only [List.filter_map, List.length_map]
  rfl

theorem fan_relabel (C : Circuit) (hF : FanInTwo C) : FanInTwo (relabel 6 8 π6 C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(hF g0 hg0).1, by simpa [relGate] using (hF g0 hg0).2⟩

theorem out_relabel (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 π6 C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 π6 C.output) false = C.eval (List.ofFn x) := by
  have h := (rel_fold 6 8 π6 C.gates _ _ (rel_init 6 8 π6 (ext8 x))).2.2 C.output
  rw [ext8_comp] at h
  rw [ofFn_ext8]
  exact h

theorem main (T : ℕ) (C : Circuit) (hF : FanInTwo C)
    (hC : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (tableIndex x))
    (x1 x2 x3 x4 : Fin 6 → Bool) (l12 : x1 ≤ x2) (l23 : x2 ≤ x3) (l34 : x3 ≤ x4)
    (v1 : T.testBit (tableIndex x1) = true) (v2 : T.testBit (tableIndex x2) = false)
    (v3 : T.testBit (tableIndex x3) = true) (v4 : T.testBit (tableIndex x4) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hbound, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 π6 C) (fan_relabel C hF)
  rw [notCount_relabel] at hbound
  have val : ∀ x, ((relabel 6 8 π6 C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 π6 C.output) false =
      T.testBit (tableIndex x) := fun x => (out_relabel C x).trans (hC x)
  have rise : ∀ a b : Fin 6 → Bool, a ≤ b → T.testBit (tableIndex a) = true → T.testBit (tableIndex b) = false →
      h a < h b := by
    intro a b hab va vb
    rcases lt_or_eq_of_le (hmono hab) with hl | he
    · exact hl
    · exfalso
      have := hstep a b hab he _ ((val a).trans va)
      rw [val b, vb] at this
      exact Bool.false_ne_true this
  have r12 := rise x1 x2 l12 v1 v2
  have r34 := rise x3 x4 l34 v3 v4
  have m23 := hmono l23
  have b4 := hbound x4
  by_contra hlt
  push Not at hlt
  interval_cases hc : PEqualNP.NotBracket.notCount C <;> simp at b4 <;> omega

end PEqualNP.Outside.L_meta_136011_aux

theorem PEqualNP.Outside.L_meta_136011 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (13852860522128419370 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C hF hC
  exact PEqualNP.Outside.L_meta_136011_aux.main 13852860522128419370 C hF hC
    (fun i => (16 : ℕ).testBit i.val) (fun i => (24 : ℕ).testBit i.val)
    (fun i => (28 : ℕ).testBit i.val) (fun i => (29 : ℕ).testBit i.val)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
