import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_136069

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def castMap : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩

theorem rel_ok (C : Circuit) (fan : FanInTwo C) : FanInTwo (relabel 6 8 castMap C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩

theorem rel_not (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 castMap C) = PEqualNP.NotBracket.notCount C := by
  simp only [PEqualNP.NotBracket.notCount, relabel, List.filter_map, List.length_map]
  rfl

theorem rel_eval (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 castMap C).wires (List.ofFn x ++ [false, true])).getD (relabel 6 8 castMap C).output false
      = C.eval (List.ofFn x) := by
  have R : Rel 6 8 castMap (List.ofFn x) (List.ofFn x ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    unfold wmap
    split
    · rename_i hw
      have hlt : (castMap ⟨w, hw⟩ : ℕ) < (List.ofFn x).length := by simp [castMap, hw]
      rw [List.getD_append _ _ _ _ hlt]
      have : (castMap ⟨w, hw⟩ : ℕ) = w := rfl
      rw [this]
    · rename_i hw
      rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
  exact (rel_fold 6 8 castMap C.gates _ _ R).2.2 C.output

theorem two_not (T : ℕ) (a b c d : Fin 6 → Bool) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha : T.testBit (tableIndex a) = true) (hb : T.testBit (tableIndex b) = false)
    (hc : T.testBit (tableIndex c) = true) (hd : T.testBit (tableIndex d) = false)
    (C : Circuit) (fan : FanInTwo C)
    (comp : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hlt, hkeep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 castMap C) (rel_ok C fan)
  have key : ∀ x y : Fin 6 → Bool, x ≤ y → T.testBit (tableIndex x) = true →
      T.testBit (tableIndex y) = false → h x < h y := by
    intro x y xy tx ty
    have hle := hmono xy
    by_contra hnot
    have heq : h x = h y := le_antisymm hle (not_lt.1 hnot)
    have := hkeep x y xy heq (relabel 6 8 castMap C).output (by rw [rel_eval, comp, tx])
    rw [rel_eval, comp, ty] at this
    exact absurd this (by simp)
  have h1 := key a b hab ha hb
  have h2 := key c d hcd hc hd
  have h3 := hmono hbc
  have hl := hlt d
  rw [rel_not] at hl
  by_contra hk
  have hk2 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk2
  omega

def mk (m : ℕ) : Fin 6 → Bool := fun i => m.testBit i.val

end PEqualNP.Outside.L_meta_136069

theorem PEqualNP.Outside.L_meta_136069 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (16927623352381996885 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan comp
  exact PEqualNP.Outside.L_meta_136069.two_not 16927623352381996885 (PEqualNP.Outside.L_meta_136069.mk 0)
    (PEqualNP.Outside.L_meta_136069.mk 32) (PEqualNP.Outside.L_meta_136069.mk 40)
    (PEqualNP.Outside.L_meta_136069.mk 56) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) C fan comp
