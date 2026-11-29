import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_125

open PEqualNP.ProofComplexity

theorem memD {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

def chk {V : Type} [DecidableEq V] (ax : LinClause V → Bool) :
    List (LinClause V × Option (ℕ × ℕ × V)) → Bool
  | [] => true
  | (R, none) :: t => ax R && chk ax t
  | (R, some (i, j, v)) :: t =>
      decide (i < t.length) && decide (j < t.length) &&
      decide ((({v} : Finset V), false) ∈ (t.map Prod.fst).getD i ∅ ∧
        (({v} : Finset V), true) ∈ (t.map Prod.fst).getD j ∅ ∧
        R = ((t.map Prod.fst).getD i ∅).erase (({v} : Finset V), false) ∪
          ((t.map Prod.fst).getD j ∅).erase (({v} : Finset V), true)) &&
      chk ax t

theorem chk_sound {V : Type} [DecidableEq V] (F : Set (LinClause V)) (ax : LinClause V → Bool)
    (hax : ∀ C, ax C = true → C ∈ F) :
    ∀ l, chk ax l = true → IsLinDerivation F (l.map Prod.fst)
  | [], _ => IsLinDerivation.nil
  | (R, none) :: t, h => by
    simp only [chk, Bool.and_eq_true] at h
    exact IsLinDerivation.ax (chk_sound F ax hax t h.2) (hax R h.1)
  | (R, some (i, j, v)) :: t, h => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, hj⟩, h1, h2, h3⟩, ht⟩ := h
    exact IsLinDerivation.res (chk_sound F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (memD _ _ _ (by simpa using hj)) ⟨{v}, h1, h2, h3⟩

def axB (m n : ℕ) (R : LinClause (Fin m × Fin n)) : Bool :=
  decide (∃ i : Fin m, R = linOfClause (Finset.univ.image (fun j : Fin n => ((i, j), true)))) ||
  decide (∃ i : Fin m, ∃ i' : Fin m, ∃ j : Fin n, i ≠ i' ∧
    R = linOfClause ({((i, j), false), ((i', j), false)} : Clause (Fin m × Fin n)))

theorem axB_sound (m n : ℕ) :
    ∀ R, axB m n R = true → R ∈ (fun C => linOfClause C) '' PHP m n := by
  intro R h
  simp only [axB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨i, hi⟩ | ⟨i, i', j, hne, hR⟩
  · exact ⟨_, Or.inl ⟨i, rfl⟩, hi.symm⟩
  · exact ⟨_, Or.inr ⟨i, i', j, hne, rfl⟩, hR.symm⟩

-- 58 lines, newest first; a hint (i, j, v) names the two premises in the tail and the pivot variable
def cert : List (LinClause (Fin 4 × Fin 3) × Option (ℕ × ℕ × (Fin 4 × Fin 3))) := [
  (∅, some (0, 9, (0, 2))),
  ({({(0, 2)}, false)}, some (37, 0, (3, 2))),
  ({({(3, 2)}, true), ({(0, 2)}, false)}, some (38, 0, (1, 2))),
  ({({(1, 2)}, true), ({(3, 2)}, true), ({(0, 2)}, false)}, some (36, 0, (2, 2))),
  ({({(1, 2)}, true), ({(2, 2)}, true), ({(3, 2)}, true)}, some (3, 0, (3, 0))),
  ({({(1, 2)}, true), ({(2, 2)}, true), ({(3, 0)}, true), ({(3, 2)}, true)}, some (0, 48, (3, 1))),
  ({({(1, 2)}, true), ({(2, 2)}, true), ({(3, 1)}, false)}, some (35, 0, (2, 1))),
  ({({(1, 2)}, true), ({(2, 1)}, true), ({(2, 2)}, true), ({(3, 1)}, false)}, some (35, 22, (1, 1))),
  ({({(1, 2)}, true), ({(2, 2)}, true), ({(3, 0)}, false)}, some (40, 0, (1, 0))),
  ({({(1, 0)}, true), ({(1, 2)}, true), ({(2, 2)}, true), ({(3, 0)}, false)}, some (38, 9, (2, 0))),
  ({({(0, 2)}, true)}, some (12, 0, (0, 1))),
  ({({(0, 1)}, true), ({(0, 2)}, true)}, some (0, 45, (0, 0))),
  ({({(0, 0)}, false)}, some (38, 0, (3, 0))),
  ({({(3, 0)}, true), ({(0, 0)}, false)}, some (39, 0, (1, 0))),
  ({({(1, 0)}, true), ({(3, 0)}, true), ({(0, 0)}, false)}, some (37, 0, (2, 0))),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(3, 0)}, true)}, some (5, 0, (3, 1))),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(3, 0)}, true), ({(3, 1)}, true)}, some (0, 37, (3, 2))),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(3, 2)}, false)}, some (19, 0, (1, 2))),
  ({({(1, 0)}, true), ({(1, 2)}, true), ({(2, 0)}, true), ({(3, 2)}, false)}, some (17, 0, (2, 2))),
  ({({(1, 0)}, true), ({(1, 2)}, true), ({(2, 0)}, true), ({(2, 2)}, true)}, some (0, 35, (2, 1))),
  ({({(1, 0)}, true), ({(1, 2)}, true), ({(2, 1)}, false)}, some (23, 35, (1, 1))),
  ({({(1, 0)}, true), ({(2, 0)}, true), ({(3, 1)}, false)}, some (21, 0, (1, 1))),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, true), ({(3, 1)}, false)}, some (19, 11, (2, 1))),
  ({({(0, 1)}, false)}, some (23, 0, (1, 1))),
  ({({(1, 1)}, true), ({(0, 1)}, false)}, some (21, 0, (2, 1))),
  ({({(1, 1)}, true), ({(2, 1)}, true), ({(0, 1)}, false)}, some (19, 0, (3, 1))),
  ({({(1, 1)}, true), ({(2, 1)}, true), ({(3, 1)}, true)}, some (5, 0, (3, 0))),
  ({({(1, 1)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, true)}, some (0, 26, (3, 2))),
  ({({(1, 1)}, true), ({(2, 1)}, true), ({(3, 2)}, false)}, some (7, 0, (2, 2))),
  ({({(1, 1)}, true), ({(2, 1)}, true), ({(2, 2)}, true), ({(3, 2)}, false)}, some (7, 0, (1, 2))),
  ({({(1, 1)}, true), ({(1, 2)}, true), ({(2, 1)}, true), ({(2, 2)}, true)}, some (0, 25, (1, 0))),
  ({({(2, 1)}, true), ({(2, 2)}, true), ({(1, 0)}, false)}, some (18, 23, (2, 0))),
  ({({(1, 1)}, true), ({(2, 1)}, true), ({(3, 0)}, false)}, some (15, 0, (2, 0))),
  ({({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, false)}, some (15, 0, (1, 0))),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, some (0, 20, (2, 2))),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 2)}, false)}, some (2, 20, (1, 2))),
  ({({(2, 2)}, false), ({(3, 2)}, false)}, none),
  ({({(1, 2)}, false), ({(3, 2)}, false)}, none),
  ({({(1, 2)}, false), ({(2, 2)}, false)}, none),
  ({({(0, 2)}, false), ({(3, 2)}, false)}, none),
  ({({(0, 2)}, false), ({(2, 2)}, false)}, none),
  ({({(0, 2)}, false), ({(1, 2)}, false)}, none),
  ({({(2, 1)}, false), ({(3, 1)}, false)}, none),
  ({({(1, 1)}, false), ({(3, 1)}, false)}, none),
  ({({(1, 1)}, false), ({(2, 1)}, false)}, none),
  ({({(0, 1)}, false), ({(3, 1)}, false)}, none),
  ({({(0, 1)}, false), ({(2, 1)}, false)}, none),
  ({({(0, 1)}, false), ({(1, 1)}, false)}, none),
  ({({(2, 0)}, false), ({(3, 0)}, false)}, none),
  ({({(1, 0)}, false), ({(3, 0)}, false)}, none),
  ({({(1, 0)}, false), ({(2, 0)}, false)}, none),
  ({({(0, 0)}, false), ({(3, 0)}, false)}, none),
  ({({(0, 0)}, false), ({(2, 0)}, false)}, none),
  ({({(0, 0)}, false), ({(1, 0)}, false)}, none),
  ({({(3, 0)}, true), ({(3, 1)}, true), ({(3, 2)}, true)}, none),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(2, 2)}, true)}, none),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(1, 2)}, true)}, none),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(0, 2)}, true)}, none)]

set_option maxRecDepth 100000 in
theorem hc : chk (axB 4 3) cert = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hm : (∅ : LinClause (Fin 4 × Fin 3)) ∈ cert.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hl : (cert.map Prod.fst).length ≤ 63 := by decide +kernel

end PEqualNP.Outside.L_pcx_125

theorem PEqualNP.Outside.L_pcx_125 : ∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 4 × Fin 3)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.PHP 4 3) π ∧ π.length ≤ 63 := by
  exact ⟨PEqualNP.Outside.L_pcx_125.cert.map Prod.fst, ⟨PEqualNP.Outside.L_pcx_125.chk_sound _ (PEqualNP.Outside.L_pcx_125.axB 4 3) (PEqualNP.Outside.L_pcx_125.axB_sound 4 3) _ PEqualNP.Outside.L_pcx_125.hc, PEqualNP.Outside.L_pcx_125.hm⟩, PEqualNP.Outside.L_pcx_125.hl⟩
