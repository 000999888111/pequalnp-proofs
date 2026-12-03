import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_135399

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs (relabel relGate wmap rel_fold rel_init)

def emb6 : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩

def addConst (x : Fin 6 → Bool) : Fin 8 → Bool :=
  fun i => if h : i.val < 6 then x ⟨i.val, h⟩ else decide (i.val = 7)

theorem addConst_comp (x : Fin 6 → Bool) : addConst x ∘ emb6 = x := by
  funext i
  simp [addConst, emb6, i.isLt]

theorem fan_rel (C : Circuit) (hC : FanInTwo C) : FanInTwo (relabel 6 8 emb6 C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(hC g0 hg0).1, by simpa [relGate] using (hC g0 hg0).2⟩

theorem not_rel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb6 C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  rw [List.filter_map, List.length_map]
  rfl

theorem transfer (C : Circuit) (x : Fin 6 → Bool)
    (hy : List.ofFn (addConst x) = List.ofFn x ++ [false, true]) :
    ((relabel 6 8 emb6 C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb6 C.output) false =
      C.eval (List.ofFn x) := by
  have h := (rel_fold 6 8 emb6 C.gates _ _ (rel_init 6 8 emb6 (addConst x))).2.2 C.output
  rw [addConst_comp, hy] at h
  exact h

def pt0 : Fin 6 → Bool := fun i => Nat.testBit 1 i.val
def pt1 : Fin 6 → Bool := fun i => Nat.testBit 3 i.val
def pt2 : Fin 6 → Bool := fun i => Nat.testBit 27 i.val
def pt3 : Fin 6 → Bool := fun i => Nat.testBit 31 i.val

theorem le01 : pt0 ≤ pt1 := by intro i; fin_cases i <;> decide
theorem le12 : pt1 ≤ pt2 := by intro i; fin_cases i <;> decide
theorem le23 : pt2 ≤ pt3 := by intro i; fin_cases i <;> decide

theorem main (C : Circuit) (hfan : FanInTwo C)
    (heval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (11854881667339452467 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hlt, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 emb6 C) (fan_rel C hfan)
  have e0 : C.eval (List.ofFn pt0) = true := by rw [heval]; decide +kernel
  have e1 : C.eval (List.ofFn pt1) = false := by rw [heval]; decide +kernel
  have e2 : C.eval (List.ofFn pt2) = true := by rw [heval]; decide +kernel
  have e3 : C.eval (List.ofFn pt3) = false := by rw [heval]; decide +kernel
  have t0 := transfer C pt0 (by decide +kernel)
  have t1 := transfer C pt1 (by decide +kernel)
  have t2 := transfer C pt2 (by decide +kernel)
  have t3 := transfer C pt3 (by decide +kernel)
  have fall : ∀ x y : Fin 6 → Bool, x ≤ y →
      ((relabel 6 8 emb6 C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb6 C.output) false = true →
      ((relabel 6 8 emb6 C).wires (List.ofFn y ++ [false, true])).getD (wmap 6 8 emb6 C.output) false = false →
      h x < h y := by
    intro x y hxy tx ty
    rcases (hmono hxy).lt_or_eq with hl | he
    · exact hl
    · have hy := hstep x y hxy he _ tx
      rw [ty] at hy
      exact absurd hy (by decide)
  have a01 := fall pt0 pt1 le01 (t0.trans e0) (t1.trans e1)
  have a12 : h pt1 ≤ h pt2 := hmono le12
  have a23 := fall pt2 pt3 le23 (t2.trans e2) (t3.trans e3)
  have b3 := hlt pt3
  rw [not_rel] at b3
  by_contra hc
  have hc' : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hp : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    calc 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hc'
      _ = 2 := by norm_num
  generalize 2 ^ PEqualNP.NotBracket.notCount C = P at b3 hp
  omega

end PEqualNP.Outside.L_meta_135399

theorem PEqualNP.Outside.L_meta_135399 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (11854881667339452467 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) :=
  fun C hfan heval => PEqualNP.Outside.L_meta_135399.main C hfan heval
