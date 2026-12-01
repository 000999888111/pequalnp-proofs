import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_725
open PEqualNP.ProofComplexity

theorem memD {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

-- Res(lin): the assignment check of a weakening runs over the variables vs only
def ext {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) : V → Bool :=
  fun w => if w = v then b else a w

def allA {V : Type} [DecidableEq V] : List V → List (V → Bool)
  | [] => [fun _ => false]
  | v :: vs => (allA vs).flatMap (fun a => [ext a v false, ext a v true])

theorem allA_cover {V : Type} [DecidableEq V] :
    ∀ (vs : List V) (a : V → Bool), ∃ b ∈ allA vs, ∀ v ∈ vs, b v = a v
  | [], a => ⟨fun _ => false, by simp [allA], by simp⟩
  | v :: vs, a => by
    obtain ⟨b, hb, hba⟩ := allA_cover vs a
    refine ⟨ext b v (a v), ?_, ?_⟩
    · simp only [allA, List.mem_flatMap]
      exact ⟨b, hb, by cases a v <;> simp⟩
    · intro w hw
      simp only [ext]
      split_ifs with hwv
      · rw [hwv]
      · exact hba w (by simpa [hwv] using hw)

def satB {V : Type} (a : V → Bool) (C : LinClause V) : Bool :=
  decide (∃ q ∈ C, decide (Odd (q.1.filter (fun v => a v = true)).card) = q.2)

theorem satB_iff {V : Type} (a : V → Bool) (C : LinClause V) :
    satB a C = true ↔ LinClauseSat a C := by
  unfold satB LinClauseSat LinEqSat
  simp only [decide_eq_true_eq]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rcases q with ⟨f, b⟩
  cases b <;> simp

theorem sat_congr {V : Type} (a b : V → Bool) (C : LinClause V) (vs : List V)
    (hv : ∀ q ∈ C, ∀ v ∈ q.1, v ∈ vs) (hab : ∀ v ∈ vs, b v = a v) :
    LinClauseSat b C ↔ LinClauseSat a C := by
  unfold LinClauseSat LinEqSat
  refine exists_congr fun q => and_congr_right fun hq => ?_
  rw [Finset.filter_congr (fun v hv' => by rw [hab v (hv q hq v hv')])]

def wkB {V : Type} [DecidableEq V] (vs : List V) (C D : LinClause V) : Bool :=
  decide (∀ q ∈ C, ∀ v ∈ q.1, v ∈ vs) && decide (∀ q ∈ D, ∀ v ∈ q.1, v ∈ vs) &&
    (allA vs).all (fun a => !satB a C || satB a D)

theorem wkB_sound {V : Type} [DecidableEq V] (vs : List V) (C D : LinClause V)
    (h : wkB vs C D = true) : ∀ a : V → Bool, LinClauseSat a C → LinClauseSat a D := by
  simp only [wkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hC, hD⟩, hall⟩ := h
  intro a ha
  obtain ⟨b, hb, hba⟩ := allA_cover vs a
  have hh := hall b hb
  rw [← sat_congr a b D vs hD hba]
  rw [← sat_congr a b C vs hC hba, ← satB_iff] at ha
  rw [← satB_iff]
  simpa [ha] using hh

inductive Step (V : Type) where
  | ax : Clause V → Step V
  | rs : ℕ → ℕ → Finset V → Step V
  | wk : ℕ → List V → Step V

def chkL {V : Type} [DecidableEq V] (ax : Clause V → Bool) :
    List (LinClause V × Step V) → Bool
  | [] => true
  | (R, .ax C) :: t => ax C && decide (linOfClause C = R) && chkL ax t
  | (R, .rs i j f) :: t =>
      decide (i < t.length) && decide (j < t.length) &&
      decide ((f, false) ∈ (t.map Prod.fst).getD i ∅ ∧ (f, true) ∈ (t.map Prod.fst).getD j ∅ ∧
        R = ((t.map Prod.fst).getD i ∅).erase (f, false) ∪ ((t.map Prod.fst).getD j ∅).erase (f, true)) &&
      chkL ax t
  | (R, .wk i vs) :: t => decide (i < t.length) && wkB vs ((t.map Prod.fst).getD i ∅) R && chkL ax t

theorem chkL_sound {V : Type} [DecidableEq V] (F : Set (Clause V)) (ax : Clause V → Bool)
    (hax : ∀ C, ax C = true → C ∈ F) :
    ∀ l, chkL ax l = true → IsLinDerivation ((fun C => linOfClause C) '' F) (l.map Prod.fst)
  | [], _ => IsLinDerivation.nil
  | (R, .ax C) :: t, h => by
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, ht⟩ := h
    exact IsLinDerivation.ax (chkL_sound F ax hax t ht) ⟨C, hax C h1, h2⟩
  | (R, .rs i j f) :: t, h => by
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi, hj⟩, h1, h2, h3⟩, ht⟩ := h
    exact IsLinDerivation.res (chkL_sound F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (memD _ _ _ (by simpa using hj)) ⟨f, h1, h2, h3⟩
  | (R, .wk i vs) :: t, h => by
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, h1⟩, ht⟩ := h
    exact IsLinDerivation.weak (chkL_sound F ax hax t ht) (memD _ _ _ (by simpa using hi))
      (wkB_sound vs _ R h1)

def bitF (c0 c1 : Bool) : Fin 2 → Bool := fun b => if b.val = 0 then c0 else c1

def axBPHP (m : ℕ) (C : Clause (Fin m × Fin 2)) : Bool :=
  decide (∃ i : Fin m, ∃ i' : Fin m, ∃ c0 : Bool, ∃ c1 : Bool, i ≠ i' ∧
    C = Finset.univ.image (fun b : Fin 2 => ((i, b), !bitF c0 c1 b)) ∪
        Finset.univ.image (fun b : Fin 2 => ((i', b), !bitF c0 c1 b)))

theorem axBPHP_sound (m : ℕ) : ∀ C, axBPHP m C = true → C ∈ BPHP m 2 := by
  intro C h
  simp only [axBPHP, decide_eq_true_eq] at h
  obtain ⟨i, i', c0, c1, hne, hC⟩ := h
  exact ⟨i, i', bitF c0 c1, hne, hC⟩

def cert : List (LinClause (Fin 5 × Fin 2) × Step (Fin 5 × Fin 2)) := [
  (∅, .rs 0 28 {(1, 1)}),
  ({({(1, 1)}, false)}, .rs 0 8 {(2, 1)}),
  ({({(1, 1)}, false), ({(2, 1)}, false)}, .rs 0 3 {(2, 0)}),
  ({({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .rs 128 0 {(1, 0)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .rs 0 79 {(0, 1)}),
  ({({(0, 1)}, false), ({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .rs 138 143 {(0, 0)}),
  ({({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false)}, .rs 0 126 {(1, 0)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false)}, .rs 80 0 {(4, 1)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false), ({(4, 1)}, true)}, .rs 0 80 {(0, 1)}),
  ({({(0, 1)}, false), ({(1, 0)}, false), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false)}, .rs 138 135 {(0, 0)}),
  ({({(1, 1)}, false), ({(2, 1)}, true)}, .rs 0 85 {(0, 1)}),
  ({({(0, 1)}, false), ({(1, 1)}, false), ({(2, 1)}, true)}, .rs 4 0 {(4, 1)}),
  ({({(0, 1)}, false), ({(1, 1)}, false), ({(2, 1)}, true), ({(4, 1)}, true)}, .rs 0 8 {(2, 0)}),
  ({({(0, 1)}, false), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(4, 1)}, true)}, .rs 9 0 {(3, 1)}),
  ({({(2, 0)}, false), ({(2, 1)}, true), ({(3, 1)}, true), ({(4, 1)}, true)}, .rs 103 0 {(4, 0)}),
  ({({(2, 0)}, false), ({(2, 1)}, true), ({(3, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 106 99 {(3, 0)}),
  ({({(0, 1)}, false), ({(1, 1)}, false), ({(4, 1)}, false)}, .rs 2 0 {(4, 0)}),
  ({({(0, 1)}, false), ({(1, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 0 107 {(1, 0)}),
  ({({(0, 1)}, false), ({(1, 0)}, false), ({(1, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 129 118 {(0, 0)}),
  ({({(0, 1)}, false), ({(1, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 116 0 {(0, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 103 128 {(1, 0)}),
  ({({(0, 1)}, false), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 1)}, true)}, .rs 0 97 {(4, 0)}),
  ({({(0, 1)}, false), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 0 5 {(3, 1)}),
  ({({(0, 1)}, false), ({(1, 1)}, false), ({(3, 1)}, false)}, .rs 0 2 {(0, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 1)}, false), ({(3, 1)}, false)}, .rs 115 0 {(3, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, false)}, .rs 122 103 {(1, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 1)}, false), ({(3, 1)}, false)}, .rs 0 114 {(3, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, false)}, .rs 100 121 {(1, 0)}),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(3, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 85 94 {(3, 0)}),
  ({({(1, 1)}, true)}, .rs 9 0 {(2, 1)}),
  ({({(1, 1)}, true), ({(2, 1)}, true)}, .rs 0 5 {(2, 0)}),
  ({({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true)}, .rs 102 0 {(1, 0)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true)}, .rs 0 25 {(4, 1)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true), ({(4, 1)}, false)}, .rs 0 23 {(3, 1)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 1)}, false), ({(4, 1)}, false)}, .rs 27 0 {(0, 1)}),
  ({({(0, 1)}, true), ({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true)}, .rs 110 115 {(0, 0)}),
  ({({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 0 98 {(1, 0)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 21 0 {(0, 1)}),
  ({({(0, 1)}, true), ({(1, 0)}, false), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 111 108 {(0, 0)}),
  ({({(1, 1)}, true), ({(2, 1)}, false)}, .rs 28 0 {(0, 1)}),
  ({({(0, 1)}, true), ({(1, 1)}, true), ({(2, 1)}, false)}, .rs 0 11 {(4, 1)}),
  ({({(0, 1)}, true), ({(1, 1)}, true), ({(2, 1)}, false), ({(4, 1)}, false)}, .rs 0 4 {(3, 1)}),
  ({({(2, 1)}, false), ({(3, 1)}, false), ({(4, 1)}, false)}, .rs 2 0 {(2, 0)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(3, 1)}, false), ({(4, 1)}, false)}, .rs 0 73 {(4, 0)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(3, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 67 76 {(3, 0)}),
  ({({(2, 0)}, false), ({(2, 1)}, false), ({(3, 1)}, false), ({(4, 1)}, false)}, .rs 70 5 {(4, 0)}),
  ({({(0, 1)}, true), ({(1, 1)}, true), ({(3, 1)}, true)}, .rs 0 2 {(0, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 1)}, true), ({(3, 1)}, true)}, .rs 102 0 {(1, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, true), ({(1, 1)}, true), ({(3, 1)}, true)}, .rs 93 82 {(3, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 1)}, true), ({(3, 1)}, true)}, .rs 0 101 {(1, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, false), ({(1, 1)}, true), ({(3, 1)}, true)}, .rs 79 92 {(3, 0)}),
  ({({(2, 0)}, false), ({(2, 1)}, false), ({(3, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 68 61 {(3, 0)}),
  ({({(0, 1)}, true), ({(1, 1)}, true), ({(4, 1)}, true)}, .rs 0 2 {(4, 0)}),
  ({({(0, 1)}, true), ({(1, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 84 0 {(0, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 71 96 {(1, 0)}),
  ({({(0, 1)}, true), ({(1, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 0 71 {(1, 0)}),
  ({({(0, 1)}, true), ({(1, 0)}, false), ({(1, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 93 82 {(0, 0)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 1)}, true)}, .rs 64 73 {(3, 0)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true), ({(4, 1)}, true)}, .rs 59 68 {(4, 0)}),
  ({({(0, 1)}, false), ({(1, 0)}, false), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 0 7 {(4, 1)}),
  ({({(0, 1)}, false), ({(1, 0)}, false), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 1)}, false)}, .rs 1 0 {(3, 1)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(3, 1)}, true)}, .rs 68 61 {(3, 0)}),
  ({({(0, 1)}, false), ({(3, 1)}, false), ({(4, 1)}, false)}, .rs 2 0 {(4, 0)}),
  ({({(0, 1)}, false), ({(3, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 0 49 {(3, 0)}),
  ({({(0, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 75 72 {(0, 0)}),
  ({({(0, 1)}, false), ({(3, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 70 0 {(0, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(3, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 45 74 {(3, 0)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 1)}, true)}, .rs 58 51 {(4, 0)}),
  ({({(0, 1)}, false), ({(1, 1)}, true), ({(2, 1)}, false)}, .rs 0 5 {(2, 0)}),
  ({({(0, 1)}, false), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, false)}, .rs 74 0 {(0, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, false)}, .rs 2 0 {(4, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 1)}, true)}, .rs 0 5 {(3, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(3, 1)}, false)}, .rs 47 68 {(3, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 1)}, false)}, .rs 42 63 {(4, 0)}),
  ({({(0, 1)}, false), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, false)}, .rs 0 70 {(0, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, false)}, .rs 7 0 {(4, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, false), ({(4, 1)}, true)}, .rs 5 0 {(3, 1)}),
  ({({(1, 1)}, true), ({(3, 1)}, true), ({(4, 1)}, true)}, .rs 2 0 {(4, 0)}),
  ({({(1, 1)}, true), ({(3, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 0 36 {(3, 0)}),
  ({({(1, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 50 47 {(1, 0)}),
  ({({(1, 1)}, true), ({(3, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 33 0 {(3, 0)}),
  ({({(1, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 44 49 {(1, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 1)}, false)}, .rs 57 38 {(3, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false), ({(4, 1)}, false)}, .rs 52 33 {(4, 0)}),
  ({({(0, 1)}, true), ({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .rs 0 1 {(4, 1)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 1)}, false)}, .rs 30 39 {(4, 0)}),
  ({({(0, 1)}, true), ({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(4, 1)}, true)}, .rs 0 4 {(3, 1)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false), ({(3, 1)}, false)}, .rs 32 41 {(3, 0)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false), ({(4, 1)}, false)}, .rs 35 28 {(4, 0)}),
  ({({(0, 1)}, true), ({(1, 0)}, false), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false), ({(4, 1)}, true)}, .rs 0 1 {(3, 1)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false), ({(3, 1)}, false)}, .rs 37 30 {(3, 0)}),
  ({({(0, 1)}, true), ({(3, 1)}, true), ({(4, 1)}, true)}, .rs 0 2 {(4, 0)}),
  ({({(0, 1)}, true), ({(3, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 45 0 {(0, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(3, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .rs 20 49 {(3, 0)}),
  ({({(0, 1)}, true), ({(3, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 0 20 {(3, 0)}),
  ({({(0, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .rs 46 43 {(0, 0)}),
  ({({(0, 1)}, true), ({(1, 1)}, false), ({(2, 1)}, true)}, .rs 0 5 {(2, 0)}),
  ({({(0, 1)}, true), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true)}, .rs 48 0 {(0, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true)}, .rs 0 2 {(3, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 1)}, false)}, .rs 5 0 {(4, 1)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true), ({(4, 1)}, true)}, .rs 17 38 {(4, 0)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true), ({(3, 1)}, true)}, .rs 20 41 {(3, 0)}),
  ({({(0, 1)}, true), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 0 44 {(0, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, true)}, .rs 0 7 {(4, 1)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 1)}, false)}, .rs 0 5 {(3, 1)}),
  ({({(1, 1)}, false), ({(3, 1)}, false), ({(4, 1)}, false)}, .rs 2 0 {(4, 0)}),
  ({({(1, 1)}, false), ({(3, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 0 6 {(3, 0)}),
  ({({(1, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .rs 20 17 {(1, 0)}),
  ({({(1, 1)}, false), ({(3, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 3 0 {(3, 0)}),
  ({({(1, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .rs 14 19 {(1, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(3, 1)}, true)}, .rs 31 12 {(3, 0)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true), ({(4, 1)}, true)}, .rs 26 7 {(4, 0)}),
  ({({(3, 0)}, false), ({(3, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .ax {((3, 0), false), ((3, 1), false), ((4, 0), false), ((4, 1), false)}),
  ({({(3, 0)}, true), ({(3, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .ax {((3, 0), true), ((3, 1), false), ((4, 0), true), ((4, 1), false)}),
  ({({(3, 0)}, false), ({(3, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .ax {((3, 0), false), ((3, 1), true), ((4, 0), false), ((4, 1), true)}),
  ({({(3, 0)}, true), ({(3, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .ax {((3, 0), true), ((3, 1), true), ((4, 0), true), ((4, 1), true)}),
  ({({(2, 0)}, false), ({(2, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .ax {((2, 0), false), ((2, 1), false), ((4, 0), false), ((4, 1), false)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .ax {((2, 0), true), ((2, 1), false), ((4, 0), true), ((4, 1), false)}),
  ({({(2, 0)}, false), ({(2, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .ax {((2, 0), false), ((2, 1), true), ((4, 0), false), ((4, 1), true)}),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .ax {((2, 0), true), ((2, 1), true), ((4, 0), true), ((4, 1), true)}),
  ({({(2, 0)}, false), ({(2, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, false)}, .ax {((2, 0), false), ((2, 1), false), ((3, 0), false), ((3, 1), false)}),
  ({({(2, 0)}, true), ({(2, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, false)}, .ax {((2, 0), true), ((2, 1), false), ((3, 0), true), ((3, 1), false)}),
  ({({(2, 0)}, false), ({(2, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, true)}, .ax {((2, 0), false), ((2, 1), true), ((3, 0), false), ((3, 1), true)}),
  ({({(2, 0)}, true), ({(2, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, true)}, .ax {((2, 0), true), ((2, 1), true), ((3, 0), true), ((3, 1), true)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .ax {((1, 0), false), ((1, 1), false), ((4, 0), false), ((4, 1), false)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .ax {((1, 0), true), ((1, 1), false), ((4, 0), true), ((4, 1), false)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .ax {((1, 0), false), ((1, 1), true), ((4, 0), false), ((4, 1), true)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .ax {((1, 0), true), ((1, 1), true), ((4, 0), true), ((4, 1), true)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, false)}, .ax {((1, 0), false), ((1, 1), false), ((3, 0), false), ((3, 1), false)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, false)}, .ax {((1, 0), true), ((1, 1), false), ((3, 0), true), ((3, 1), false)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, true)}, .ax {((1, 0), false), ((1, 1), true), ((3, 0), false), ((3, 1), true)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, true)}, .ax {((1, 0), true), ((1, 1), true), ((3, 0), true), ((3, 1), true)}),
  ({({(1, 0)}, false), ({(1, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .ax {((1, 0), false), ((1, 1), false), ((2, 0), false), ((2, 1), false)}),
  ({({(1, 0)}, true), ({(1, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false)}, .ax {((1, 0), true), ((1, 1), false), ((2, 0), true), ((2, 1), false)}),
  ({({(1, 0)}, false), ({(1, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true)}, .ax {((1, 0), false), ((1, 1), true), ((2, 0), false), ((2, 1), true)}),
  ({({(1, 0)}, true), ({(1, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .ax {((1, 0), true), ((1, 1), true), ((2, 0), true), ((2, 1), true)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(4, 0)}, false), ({(4, 1)}, false)}, .ax {((0, 0), false), ((0, 1), false), ((4, 0), false), ((4, 1), false)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(4, 0)}, true), ({(4, 1)}, false)}, .ax {((0, 0), true), ((0, 1), false), ((4, 0), true), ((4, 1), false)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(4, 0)}, false), ({(4, 1)}, true)}, .ax {((0, 0), false), ((0, 1), true), ((4, 0), false), ((4, 1), true)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(4, 0)}, true), ({(4, 1)}, true)}, .ax {((0, 0), true), ((0, 1), true), ((4, 0), true), ((4, 1), true)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(3, 0)}, false), ({(3, 1)}, false)}, .ax {((0, 0), false), ((0, 1), false), ((3, 0), false), ((3, 1), false)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(3, 0)}, true), ({(3, 1)}, false)}, .ax {((0, 0), true), ((0, 1), false), ((3, 0), true), ((3, 1), false)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(3, 0)}, false), ({(3, 1)}, true)}, .ax {((0, 0), false), ((0, 1), true), ((3, 0), false), ((3, 1), true)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(3, 0)}, true), ({(3, 1)}, true)}, .ax {((0, 0), true), ((0, 1), true), ((3, 0), true), ((3, 1), true)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(2, 0)}, false), ({(2, 1)}, false)}, .ax {((0, 0), false), ((0, 1), false), ((2, 0), false), ((2, 1), false)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(2, 0)}, true), ({(2, 1)}, false)}, .ax {((0, 0), true), ((0, 1), false), ((2, 0), true), ((2, 1), false)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(2, 0)}, false), ({(2, 1)}, true)}, .ax {((0, 0), false), ((0, 1), true), ((2, 0), false), ((2, 1), true)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(2, 0)}, true), ({(2, 1)}, true)}, .ax {((0, 0), true), ((0, 1), true), ((2, 0), true), ((2, 1), true)}),
  ({({(0, 0)}, false), ({(0, 1)}, false), ({(1, 0)}, false), ({(1, 1)}, false)}, .ax {((0, 0), false), ((0, 1), false), ((1, 0), false), ((1, 1), false)}),
  ({({(0, 0)}, true), ({(0, 1)}, false), ({(1, 0)}, true), ({(1, 1)}, false)}, .ax {((0, 0), true), ((0, 1), false), ((1, 0), true), ((1, 1), false)}),
  ({({(0, 0)}, false), ({(0, 1)}, true), ({(1, 0)}, false), ({(1, 1)}, true)}, .ax {((0, 0), false), ((0, 1), true), ((1, 0), false), ((1, 1), true)}),
  ({({(0, 0)}, true), ({(0, 1)}, true), ({(1, 0)}, true), ({(1, 1)}, true)}, .ax {((0, 0), true), ((0, 1), true), ((1, 0), true), ((1, 1), true)})]

set_option maxRecDepth 100000 in
theorem hc : chkL (axBPHP 5) cert = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem he : (∅ : LinClause (Fin 5 × Fin 2)) ∈ cert.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hl : (cert.map Prod.fst).length ≤ 152 := by decide +kernel

theorem done : ∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 5 × Fin 2)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.BPHP 5 2) π ∧ π.length ≤ 152 := by
  exact ⟨cert.map Prod.fst, ⟨chkL_sound (BPHP 5 2) (axBPHP 5) (axBPHP_sound 5) _ hc, he⟩, hl⟩

end PEqualNP.Outside.L_pcx_725

theorem PEqualNP.Outside.L_pcx_725 :
    (∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 5 × Fin 2)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.BPHP 5 2) π ∧ π.length ≤ 152) := PEqualNP.Outside.L_pcx_725.done
