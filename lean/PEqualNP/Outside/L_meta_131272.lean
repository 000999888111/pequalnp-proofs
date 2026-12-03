import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131272

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := fun j => ⟨j.val, by omega⟩

def pad (x : Fin 6 → Bool) : Fin 8 → Bool :=
  fun j => if h : j.val < 6 then x ⟨j.val, h⟩ else decide (j.val = 7)

theorem pad_comp (x : Fin 6 → Bool) : pad x ∘ emb = x := by
  funext j
  simp [pad, emb, j.2]

theorem pad_list (x : Fin 6 → Bool) : List.ofFn (pad x) = List.ofFn x ++ [false, true] := by
  simp [List.ofFn_succ, pad]

theorem out_wire (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb C.output) false
      = C.eval (List.ofFn x) := by
  have key := (rel_fold 6 8 emb C.gates _ _ (rel_init 6 8 emb (pad x))).2.2 C.output
  rw [pad_comp, pad_list] at key
  exact key

theorem fan_relabel (C : Circuit) (fan : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩

theorem not_relabel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount
  simp only [relabel, List.filter_map]
  rw [List.length_map]
  rfl

theorem two_falls (C : Circuit) (fan : FanInTwo C) (a b c d : Fin 6 → Bool)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (ea : C.eval (List.ofFn a) = true) (eb : C.eval (List.ofFn b) = false)
    (ec : C.eval (List.ofFn c) = true) (ed : C.eval (List.ofFn d) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨h, mono, bound, eqv⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 emb C) (fan_relabel C fan)
  rw [not_relabel] at bound
  have fall : ∀ x y : Fin 6 → Bool, x ≤ y → C.eval (List.ofFn x) = true →
      C.eval (List.ofFn y) = false → h x < h y := by
    intro x y xy ex ey
    rcases (mono xy).lt_or_eq with lt | eq
    · exact lt
    · exfalso
      have := eqv x y xy eq (wmap 6 8 emb C.output) (by rw [out_wire]; exact ex)
      rw [out_wire, ey] at this
      exact Bool.false_ne_true this
  have h1 := fall a b ab ea eb
  have h2 := mono bc
  have h3 := fall c d cd ec ed
  have h4 := bound d
  rcases Nat.lt_or_ge (PEqualNP.NotBracket.notCount C) 2 with hk | hk
  · interval_cases hk' : PEqualNP.NotBracket.notCount C <;> simp at h4 <;> omega
  · exact hk

def ofMask (m : ℕ) : Fin 6 → Bool := fun i => m.testBit i

theorem chain_ok (T : ℕ) (C : Circuit) (fan : FanInTwo C)
    (hT : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (tableIndex x))
    (a b c d : ℕ)
    (ab : ofMask a ≤ ofMask b) (bc : ofMask b ≤ ofMask c) (cd : ofMask c ≤ ofMask d)
    (ia : tableIndex (ofMask a) = a) (ib : tableIndex (ofMask b) = b)
    (ic : tableIndex (ofMask c) = c) (id' : tableIndex (ofMask d) = d)
    (ta : T.testBit a = true) (tb : T.testBit b = false)
    (tc : T.testBit c = true) (td : T.testBit d = false) :
    2 ≤ PEqualNP.NotBracket.notCount C :=
  two_falls C fan _ _ _ _ ab bc cd (by rw [hT, ia, ta]) (by rw [hT, ib, tb])
    (by rw [hT, ic, tc]) (by rw [hT, id', td])

end PEqualNP.Outside.L_meta_131272

theorem PEqualNP.Outside.L_meta_131272 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (18413061152603915404 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) := by
  intro C fan hT
  exact L_meta_131272.chain_ok _ C fan hT 33 37 39 47
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (by intro i; fin_cases i <;> decide)
    (by simp [PEqualNP.MetaComplexity.tableIndex, L_meta_131272.ofMask, Fin.sum_univ_succ] <;> decide)
    (by simp [PEqualNP.MetaComplexity.tableIndex, L_meta_131272.ofMask, Fin.sum_univ_succ] <;> decide)
    (by simp [PEqualNP.MetaComplexity.tableIndex, L_meta_131272.ofMask, Fin.sum_univ_succ] <;> decide)
    (by simp [PEqualNP.MetaComplexity.tableIndex, L_meta_131272.ofMask, Fin.sum_univ_succ] <;> decide)
    (by decide) (by decide) (by decide) (by decide)
