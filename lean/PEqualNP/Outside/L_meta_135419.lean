import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

-- Rank bridge from lean/PEqualNP/Outside/L_meta_135137.lean at
-- fdd96939752d2ce3a635c14fc0ddd9c32c55e095, with a new table and chain.
namespace PEqualNP.Outside.L_meta_135419

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := fun i => ⟨i.val, by have := i.2; omega⟩

def ext (y : Fin 6 → Bool) : Fin 8 → Bool :=
  fun i => if h : i.val < 6 then y ⟨i.val, h⟩ else decide (i.val = 7)

theorem ext_comp (y : Fin 6 → Bool) : ext y ∘ emb = y := by
  funext i
  simp [ext, emb]

theorem ofFn_ext (y : Fin 6 → Bool) : List.ofFn (ext y) = List.ofFn y ++ [false, true] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, ext, List.getElem_append]
    by_cases h : i < 6
    · simp [h]
    · have h6 : i = 6 ∨ i = 7 := by simp at h1; omega
      rcases h6 with rfl | rfl <;> simp

theorem eval_wire (C : Circuit) (y : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn y ++ [false, true])).getD (relabel 6 8 emb C).output false
      = C.eval (List.ofFn y) := by
  rw [← ofFn_ext]
  have := (rel_fold 6 8 emb C.gates _ _ (rel_init 6 8 emb (ext y))).2.2 C.output
  rw [ext_comp] at this
  exact this

theorem fan_relabel (C : Circuit) (ok : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩

theorem not_relabel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  rw [List.filter_map, List.length_map]
  rfl

theorem two_not_floor (C : Circuit) (fan : FanInTwo C) (x0 x1 x2 x3 : Fin 6 → Bool)
    (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3)
    (v0 : C.eval (List.ofFn x0) = true) (v1 : C.eval (List.ofFn x1) = false)
    (v2 : C.eval (List.ofFn x2) = true) (v3 : C.eval (List.ofFn x3) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, hmono, hbound, hrank⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 emb C) (fan_relabel C fan)
  rw [not_relabel] at hbound
  have r01 : h x0 < h x1 := by
    by_contra hn
    have heq : h x0 = h x1 := le_antisymm (hmono h01) (not_lt.mp hn)
    have := hrank x0 x1 h01 heq _ ((eval_wire C x0).trans v0)
    have h2 := (eval_wire C x1).symm.trans this
    rw [v1] at h2
    exact Bool.false_ne_true h2
  have r23 : h x2 < h x3 := by
    by_contra hn
    have heq : h x2 = h x3 := le_antisymm (hmono h23) (not_lt.mp hn)
    have := hrank x2 x3 h23 heq _ ((eval_wire C x2).trans v2)
    have h2 := (eval_wire C x3).symm.trans this
    rw [v3] at h2
    exact Bool.false_ne_true h2
  have m12 := hmono h12
  have b3 := hbound x3
  by_contra hk
  have hk1 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
  omega

end PEqualNP.Outside.L_meta_135419

theorem PEqualNP.Outside.L_meta_135419 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (4587757248036011240 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan hf
  have e0 := hf (fun j => Nat.testBit 22 j.val)
  have e1 := hf (fun j => Nat.testBit 54 j.val)
  have e2 := hf (fun j => Nat.testBit 55 j.val)
  have e3 := hf (fun j => Nat.testBit 63 j.val)
  have t0 : (4587757248036011240 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fun j : Fin 6 => Nat.testBit 22 j.val)) = true := by decide +kernel
  have t1 : (4587757248036011240 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fun j : Fin 6 => Nat.testBit 54 j.val)) = false := by decide +kernel
  have t2 : (4587757248036011240 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fun j : Fin 6 => Nat.testBit 55 j.val)) = true := by decide +kernel
  have t3 : (4587757248036011240 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex (fun j : Fin 6 => Nat.testBit 63 j.val)) = false := by decide +kernel
  exact PEqualNP.Outside.L_meta_135419.two_not_floor C fan _ _ _ _
    (by decide) (by decide) (by decide) (e0.trans t0) (e1.trans t1) (e2.trans t2) (e3.trans t3)
