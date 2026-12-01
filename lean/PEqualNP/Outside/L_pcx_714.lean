import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_714

open PEqualNP.ProofComplexity

abbrev VV : Type := Fin 5 × Fin 4
abbrev LEqL : Type := List VV × Bool
abbrev LClL : Type := List LEqL

def toEq (e : LEqL) : LinEq VV := (e.1.toFinset, e.2)
def toCl (c : LClL) : LinClause VV := (c.map toEq).toFinset

def sameSet (s t : List VV) : Bool :=
  s.all (fun x => t.contains x) && t.all (fun x => s.contains x)

theorem sameSet_eq (s t : List VV) (h : sameSet s t = true) : s.toFinset = t.toFinset := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  ext x
  simp only [List.mem_toFinset]
  exact ⟨h.1 x, h.2 x⟩

def eqEq (e1 e2 : LEqL) : Bool :=
  sameSet e1.1 e2.1 && (e1.2 == e2.2)

theorem eqEq_eq (e1 e2 : LEqL) (h : eqEq e1 e2 = true) : toEq e1 = toEq e2 := by
  simp only [eqEq, Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext (sameSet_eq e1.1 e2.1 h.1) h.2

def memCl (e : LEqL) (c : LClL) : Bool :=
  c.any (fun x => eqEq e x)

theorem memCl_mem (e : LEqL) (c : LClL) (h : memCl e c = true) : toEq e ∈ toCl c := by
  simp only [memCl, List.any_eq_true] at h
  obtain ⟨x, hx, heq⟩ := h
  rw [eqEq_eq e x heq]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hx)

def sameCl (c1 c2 : LClL) : Bool :=
  c1.all (fun e => memCl e c2) && c2.all (fun e => memCl e c1)

theorem sameCl_eq (c1 c2 : LClL) (h : sameCl c1 c2 = true) : toCl c1 = toCl c2 := by
  simp only [sameCl, Bool.and_eq_true, List.all_eq_true] at h
  ext q
  constructor
  · intro hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact memCl_mem e c2 (h.1 e he)
  · intro hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact memCl_mem e c1 (h.2 e he)

def sdList (s t : List VV) : List VV :=
  s.filter (fun x => !t.contains x) ++ t.filter (fun x => !s.contains x)

theorem sdList_eq (s t : List VV) : (sdList s t).toFinset = symmDiff s.toFinset t.toFinset := by
  ext x
  simp only [sdList, List.mem_toFinset, List.mem_append, List.mem_filter, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, Finset.mem_symmDiff]

def par (a : VV → Bool) (f : Finset VV) : Prop :=
  Odd (f.filter (fun v => a v = true)).card

theorem card_sd (s t : Finset VV) : (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h1 := Finset.card_union_add_card_inter s t
  have h2 : s ∪ t = symmDiff s t ∪ (s ∩ t) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  have h3 : Disjoint (symmDiff s t) (s ∩ t) := by
    rw [Finset.disjoint_left]
    intro x
    simp only [Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  rw [h2, Finset.card_union_of_disjoint h3] at h1
  omega

theorem par_sd (a : VV → Bool) (s t : Finset VV) :
    par a (symmDiff s t) ↔ ¬ (par a s ↔ par a t) := by
  unfold par
  have hf : (symmDiff s t).filter (fun v => a v = true) =
      symmDiff (s.filter (fun v => a v = true)) (t.filter (fun v => a v = true)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hf]
  have := card_sd (s.filter (fun v => a v = true)) (t.filter (fun v => a v = true))
  simp only [Nat.odd_iff]
  omega

def sdlL : List LEqL → List VV
  | [] => []
  | e :: l => sdList e.1 (sdlL l)

def xblL : List LEqL → Bool
  | [] => false
  | e :: l => xor (!e.2) (xblL l)

theorem par_sdlL (a : VV → Bool) (L : List LEqL) (h : ∀ e ∈ L, ¬ LinEqSat a (toEq e)) :
    par a (sdlL L).toFinset ↔ xblL L = true := by
  induction L with
  | nil => simp [par, sdlL, xblL]
  | cons e l ih =>
    obtain ⟨f, b⟩ := e
    have he := h (f, b) (List.mem_cons_self ..)
    have hl := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have he2 : par a f.toFinset ↔ ¬ (b = true) := by
      unfold LinEqSat toEq at he
      unfold par
      simp only at he
      tauto
    simp only [sdlL, xblL, sdList_eq]
    rw [par_sd, hl, he2]
    cases b <;> cases xblL l <;> simp

def okBL (q : LEqL) (D : LClL) (L : List LEqL) : Bool :=
  L.all (fun e => memCl e D) && sameSet q.1 (sdlL L) && (q.2 == !(xblL L))

def wkCertBL (C D : LClL) (certs : List (List LEqL)) : Bool :=
  C.all (fun q => certs.any (fun L => okBL q D L))

theorem wkCertBL_sound (C D : LClL) (certs : List (List LEqL))
    (h : wkCertBL C D certs = true) :
    ∀ a : VV → Bool, LinClauseSat a (toCl C) → LinClauseSat a (toCl D) := by
  simp only [wkCertBL, List.all_eq_true, List.any_eq_true] at h
  intro a ⟨q, hq, hs⟩
  obtain ⟨ql, hql, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  obtain ⟨L, _, hok⟩ := h ql hql
  simp only [okBL, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hD, h1⟩, h2⟩ := hok
  by_contra hn
  have hn' : ∀ e ∈ L, ¬ LinEqSat a (toEq e) := fun e he hse => hn ⟨toEq e, memCl_mem e D (hD e he), hse⟩
  have hp := par_sdlL a L hn'
  unfold LinEqSat toEq at hs
  rw [sameSet_eq ql.1 (sdlL L) h1] at hs
  change par a (sdlL L).toFinset ↔ ql.2 = true at hs
  rw [hp, h2] at hs
  cases xblL L <;> simp at hs

def wkTautBL (D : LClL) (L : List LEqL) : Bool :=
  L.all (fun e => memCl e D) && (sdlL L).isEmpty && (xblL L == true)

theorem wkTautBL_sound (D : LClL) (L : List LEqL) (h : wkTautBL D L = true) :
    ∀ a : VV → Bool, LinClauseSat a (toCl D) := by
  simp only [wkTautBL, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨hD, h1⟩, h2⟩ := h
  intro a
  by_contra hn
  have hn' : ∀ e ∈ L, ¬ LinEqSat a (toEq e) := fun e he hse => hn ⟨toEq e, memCl_mem e D (hD e he), hse⟩
  have hp := par_sdlL a L hn'
  rw [h1, h2] at hp
  have h0 : ¬ par a ([] : List VV).toFinset := by simp [par]
  exact h0 (hp.mpr rfl)

def rowL (i : Fin 5) : LClL :=
  (List.finRange 4).map (fun j => ([(i, j)], true))

theorem rowL_eq (i : Fin 5) :
    toCl (rowL i) = linOfClause (Finset.univ.image (fun j : Fin 4 => ((i, j), true))) := by
  ext q
  simp only [toCl, rowL, toEq, linOfClause, List.mem_toFinset, List.mem_map, List.mem_finRange,
    true_and, Finset.mem_image, Finset.mem_univ]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨((i, j), true), ⟨j, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨([(i, j)], true), ⟨j, rfl⟩, by simp⟩

def colL (i i' : Fin 5) (j : Fin 4) : LClL :=
  [([(i, j)], false), ([(i', j)], false)]

theorem colL_eq (i i' : Fin 5) (j : Fin 4) :
    toCl (colL i i' j) = linOfClause ({((i, j), false), ((i', j), false)} : Clause VV) := by
  ext q
  simp [toCl, colL, toEq, linOfClause]

def eraseCl (c : LClL) (e : LEqL) : LClL :=
  c.filter (fun x => !eqEq x e)

theorem eraseCl_eq (c : LClL) (e : LEqL) : toCl (eraseCl c e) = (toCl c).erase (toEq e) := by
  ext q
  simp only [toCl, eraseCl, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.not_eq_true',
    Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
    refine ⟨?_, ⟨x, hx, rfl⟩⟩
    intro heq
    have h1 : eqEq x e = true := by
      have hfst : x.1.toFinset = e.1.toFinset := congrArg Prod.fst heq
      have hsnd : x.2 = e.2 := by simpa [toEq] using congrArg Prod.snd heq
      simp only [eqEq, sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
        decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, hsnd⟩
      · exact List.mem_toFinset.mp (hfst ▸ List.mem_toFinset.mpr hv)
      · exact List.mem_toFinset.mp (hfst.symm ▸ List.mem_toFinset.mpr hv)
    rw [h1] at hne
    contradiction
  · rintro ⟨hne, x, hx, rfl⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    by_contra h
    have h1 : eqEq x e = true := by cases h' : eqEq x e <;> simp_all
    exact hne (eqEq_eq x e h1)

theorem append_eq (c1 c2 : LClL) : toCl (c1 ++ c2) = toCl c1 ∪ toCl c2 := by
  ext q
  simp [toCl]

inductive LStep where
  | axRow : Fin 5 → LStep
  | axCol : Fin 5 → Fin 5 → Fin 4 → LStep
  | rs : ℕ → ℕ → List VV → LStep
  | wk : ℕ → List (List LEqL) → LStep
  | wkt : ℕ → List LEqL → LStep

def getLine (t : List (LClL × LStep)) (i : ℕ) : Option LClL :=
  (t[i]?).map Prod.fst

theorem getLine_mem (t : List (LClL × LStep)) (i : ℕ) (C : LClL)
    (h : getLine t i = some C) : toCl C ∈ t.map (fun p => toCl p.1) := by
  unfold getLine at h
  cases hget : t[i]? with
  | none => simp [hget] at h
  | some p =>
    simp [hget] at h
    subst h
    exact List.mem_map_of_mem (List.mem_of_getElem? hget)

def chkStep (t : List (LClL × LStep)) (R : LClL) : LStep → Bool
  | .axRow i => sameCl R (rowL i)
  | .axCol i i' j => decide (i ≠ i') && sameCl R (colL i i' j)
  | .rs i j f =>
      match getLine t i, getLine t j with
      | some C, some D =>
          memCl (f, false) C && memCl (f, true) D &&
            sameCl R (eraseCl C (f, false) ++ eraseCl D (f, true))
      | _, _ => false
  | .wk i certs =>
      match getLine t i with
      | some C => wkCertBL C R certs
      | none => false
  | .wkt i L =>
      match getLine t i with
      | some _ => wkTautBL R L
      | none => false

def chkL : List (LClL × LStep) → Bool
  | [] => true
  | (R, st) :: t => chkStep t R st && chkL t

theorem chkL_sound :
    ∀ l, chkL l = true → IsLinDerivation ((fun C => linOfClause C) '' PHP 5 4) (l.map (fun p => toCl p.1))
  | [], _ => IsLinDerivation.nil
  | (R, .axRow i) :: t, h => by
    simp only [chkL, chkStep, Bool.and_eq_true] at h
    have hR : toCl R = linOfClause (Finset.univ.image (fun j : Fin 4 => ((i, j), true))) :=
      (sameCl_eq R (rowL i) h.1).trans (rowL_eq i)
    exact IsLinDerivation.ax (chkL_sound t h.2) ⟨_, Or.inl ⟨i, rfl⟩, hR.symm⟩
  | (R, .axCol i i' j) :: t, h => by
    simp only [chkL, chkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    have hR : toCl R = linOfClause ({((i, j), false), ((i', j), false)} : Clause VV) :=
      (sameCl_eq R (colL i i' j) h.1.2).trans (colL_eq i i' j)
    exact IsLinDerivation.ax (chkL_sound t h.2) ⟨_, Or.inr ⟨i, i', j, h.1.1, rfl⟩, hR.symm⟩
  | (R, .rs i j f) :: t, h => by
    simp only [chkL, chkStep, Bool.and_eq_true] at h
    obtain ⟨hs, ht⟩ := h
    cases hi : getLine t i with
    | none => simp [hi] at hs
    | some C =>
      cases hj : getLine t j with
      | none => simp [hi, hj] at hs
      | some D =>
        simp only [hi, hj, Bool.and_eq_true] at hs
        have h1 : (f.toFinset, false) ∈ toCl C := memCl_mem (f, false) C hs.1.1
        have h2 : (f.toFinset, true) ∈ toCl D := memCl_mem (f, true) D hs.1.2
        have h3 : toCl R = (toCl C).erase (f.toFinset, false) ∪ (toCl D).erase (f.toFinset, true) := by
          rw [sameCl_eq _ _ hs.2, append_eq, eraseCl_eq, eraseCl_eq]
          rfl
        exact IsLinDerivation.res (chkL_sound t ht) (getLine_mem t i C hi) (getLine_mem t j D hj) ⟨f.toFinset, h1, h2, h3⟩
  | (R, .wk i certs) :: t, h => by
    simp only [chkL, chkStep, Bool.and_eq_true] at h
    obtain ⟨hs, ht⟩ := h
    cases hi : getLine t i with
    | none => simp [hi] at hs
    | some C =>
      simp only [hi] at hs
      exact IsLinDerivation.weak (chkL_sound t ht) (getLine_mem t i C hi) (wkCertBL_sound C R certs hs)
  | (R, .wkt i L) :: t, h => by
    simp only [chkL, chkStep, Bool.and_eq_true] at h
    obtain ⟨hs, ht⟩ := h
    cases hi : getLine t i with
    | none => simp [hi] at hs
    | some C =>
      simp only [hi] at hs
      exact IsLinDerivation.weak (chkL_sound t ht) (getLine_mem t i C hi) (fun a _ => wkTautBL_sound R L hs a)

def cert : List (LClL × LStep) := [
  ([], .rs 0 8 [(4, 3)]),
  ([([(4, 3)], false)], .rs 0 1 [(3, 3)]),
  ([([(3, 3)], false), ([(4, 3)], false)], .axCol 3 4 3),
  ([([(3, 3)], true), ([(4, 3)], false)], .rs 0 1 [(2, 3)]),
  ([([(2, 3)], false), ([(4, 3)], false)], .axCol 2 4 3),
  ([([(2, 3)], true), ([(3, 3)], true), ([(4, 3)], false)], .rs 0 1 [(1, 3)]),
  ([([(1, 3)], false), ([(4, 3)], false)], .axCol 1 4 3),
  ([([(1, 3)], true), ([(2, 3)], true), ([(3, 3)], true), ([(4, 3)], false)], .rs 0 28 [(0, 3)]),
  ([([(0, 3)], false), ([(4, 3)], false)], .axCol 0 4 3),
  ([([(4, 3)], true)], .rs 0 8 [(4, 2)]),
  ([([(4, 2)], false)], .rs 0 1 [(3, 2)]),
  ([([(3, 2)], false), ([(4, 2)], false)], .axCol 3 4 2),
  ([([(3, 2)], true), ([(4, 2)], false)], .rs 0 1 [(2, 2)]),
  ([([(2, 2)], false), ([(4, 2)], false)], .axCol 2 4 2),
  ([([(2, 2)], true), ([(3, 2)], true), ([(4, 2)], false)], .rs 0 1 [(1, 2)]),
  ([([(1, 2)], false), ([(4, 2)], false)], .axCol 1 4 2),
  ([([(1, 2)], true), ([(2, 2)], true), ([(3, 2)], true), ([(4, 2)], false)], .rs 0 31 [(0, 2)]),
  ([([(0, 2)], false), ([(4, 2)], false)], .axCol 0 4 2),
  ([([(4, 2)], true), ([(4, 3)], true)], .rs 0 8 [(4, 1)]),
  ([([(4, 1)], false)], .rs 0 1 [(3, 1)]),
  ([([(3, 1)], false), ([(4, 1)], false)], .axCol 3 4 1),
  ([([(3, 1)], true), ([(4, 1)], false)], .rs 0 1 [(2, 1)]),
  ([([(2, 1)], false), ([(4, 1)], false)], .axCol 2 4 1),
  ([([(2, 1)], true), ([(3, 1)], true), ([(4, 1)], false)], .rs 0 1 [(1, 1)]),
  ([([(1, 1)], false), ([(4, 1)], false)], .axCol 1 4 1),
  ([([(1, 1)], true), ([(2, 1)], true), ([(3, 1)], true), ([(4, 1)], false)], .rs 0 34 [(0, 1)]),
  ([([(0, 1)], false), ([(4, 1)], false)], .axCol 0 4 1),
  ([([(4, 1)], true), ([(4, 2)], true), ([(4, 3)], true)], .rs 0 123 [(4, 0)]),
  ([([(4, 0)], false)], .rs 0 1 [(3, 0)]),
  ([([(3, 0)], false), ([(4, 0)], false)], .axCol 3 4 0),
  ([([(3, 0)], true), ([(4, 0)], false)], .rs 0 1 [(2, 0)]),
  ([([(2, 0)], false), ([(4, 0)], false)], .axCol 2 4 0),
  ([([(2, 0)], true), ([(3, 0)], true), ([(4, 0)], false)], .rs 0 1 [(1, 0)]),
  ([([(1, 0)], false), ([(4, 0)], false)], .axCol 1 4 0),
  ([([(1, 0)], true), ([(2, 0)], true), ([(3, 0)], true), ([(4, 0)], false)], .rs 0 40 [(0, 0)]),
  ([([(0, 0)], false), ([(4, 0)], false)], .axCol 0 4 0),
  ([([(0, 3)], true), ([(1, 3)], true), ([(2, 3)], true), ([(3, 3)], true)], .rs 0 3 [(3, 2)]),
  ([([(0, 3)], true), ([(1, 3)], true), ([(2, 3)], true), ([(3, 2)], false)], .rs 46 0 [(2, 2)]),
  ([([(0, 3)], true), ([(1, 3)], true), ([(2, 2)], true), ([(2, 3)], true), ([(3, 2)], false)], .rs 47 0 [(1, 2)]),
  ([([(0, 3)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 2)], true), ([(2, 3)], true), ([(3, 2)], false)], .rs 48 56 [(0, 2)]),
  ([([(0, 3)], true), ([(1, 3)], true), ([(2, 3)], true), ([(3, 2)], true), ([(3, 3)], true)], .rs 0 3 [(3, 1)]),
  ([([(0, 3)], true), ([(1, 3)], true), ([(2, 3)], true), ([(3, 1)], false)], .rs 49 0 [(2, 1)]),
  ([([(0, 3)], true), ([(1, 3)], true), ([(2, 1)], true), ([(2, 3)], true), ([(3, 1)], false)], .rs 50 0 [(1, 1)]),
  ([([(0, 3)], true), ([(1, 1)], true), ([(1, 3)], true), ([(2, 1)], true), ([(2, 3)], true), ([(3, 1)], false)], .rs 51 57 [(0, 1)]),
  ([([(0, 3)], true), ([(1, 3)], true), ([(2, 3)], true), ([(3, 1)], true), ([(3, 2)], true), ([(3, 3)], true)], .rs 0 107 [(3, 0)]),
  ([([(0, 3)], true), ([(1, 3)], true), ([(2, 3)], true), ([(3, 0)], false)], .rs 24 0 [(2, 0)]),
  ([([(0, 3)], true), ([(1, 3)], true), ([(2, 0)], true), ([(2, 3)], true), ([(3, 0)], false)], .rs 25 0 [(1, 0)]),
  ([([(0, 3)], true), ([(1, 0)], true), ([(1, 3)], true), ([(2, 0)], true), ([(2, 3)], true), ([(3, 0)], false)], .rs 26 67 [(0, 0)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(2, 2)], true), ([(3, 2)], true)], .rs 0 3 [(3, 3)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(2, 2)], true), ([(3, 3)], false)], .rs 27 0 [(2, 3)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(2, 2)], true), ([(2, 3)], true), ([(3, 3)], false)], .rs 28 0 [(1, 3)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 2)], true), ([(2, 3)], true), ([(3, 3)], false)], .rs 29 44 [(0, 3)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(2, 2)], true), ([(3, 2)], true), ([(3, 3)], true)], .rs 0 3 [(3, 1)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(2, 2)], true), ([(3, 1)], false)], .rs 37 0 [(2, 1)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(2, 1)], true), ([(2, 2)], true), ([(3, 1)], false)], .rs 38 0 [(1, 1)]),
  ([([(0, 2)], true), ([(1, 1)], true), ([(1, 2)], true), ([(2, 1)], true), ([(2, 2)], true), ([(3, 1)], false)], .rs 39 50 [(0, 1)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(2, 2)], true), ([(3, 1)], true), ([(3, 2)], true), ([(3, 3)], true)], .rs 0 95 [(3, 0)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(2, 2)], true), ([(3, 0)], false)], .rs 12 0 [(2, 0)]),
  ([([(0, 2)], true), ([(1, 2)], true), ([(2, 0)], true), ([(2, 2)], true), ([(3, 0)], false)], .rs 13 0 [(1, 0)]),
  ([([(0, 2)], true), ([(1, 0)], true), ([(1, 2)], true), ([(2, 0)], true), ([(2, 2)], true), ([(3, 0)], false)], .rs 14 61 [(0, 0)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(2, 1)], true), ([(3, 1)], true)], .rs 0 3 [(3, 3)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(2, 1)], true), ([(3, 3)], false)], .rs 15 0 [(2, 3)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(2, 1)], true), ([(2, 3)], true), ([(3, 3)], false)], .rs 16 0 [(1, 3)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(1, 3)], true), ([(2, 1)], true), ([(2, 3)], true), ([(3, 3)], false)], .rs 17 37 [(0, 3)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(2, 1)], true), ([(3, 1)], true), ([(3, 3)], true)], .rs 0 3 [(3, 2)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(2, 1)], true), ([(3, 2)], false)], .rs 18 0 [(2, 2)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(2, 1)], true), ([(2, 2)], true), ([(3, 2)], false)], .rs 19 0 [(1, 2)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(1, 2)], true), ([(2, 1)], true), ([(2, 2)], true), ([(3, 2)], false)], .rs 20 38 [(0, 2)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(2, 1)], true), ([(3, 1)], true), ([(3, 2)], true), ([(3, 3)], true)], .rs 0 83 [(3, 0)]),
  ([([(0, 1)], true), ([(1, 1)], true), ([(2, 1)], true), ([(3, 0)], false)], .rs 0 1 [(2, 0)]),
  ([([(2, 0)], false), ([(3, 0)], false)], .axCol 2 3 0),
  ([([(0, 1)], true), ([(1, 1)], true), ([(2, 0)], true), ([(2, 1)], true), ([(3, 0)], false)], .rs 0 1 [(1, 0)]),
  ([([(1, 0)], false), ([(3, 0)], false)], .axCol 1 3 0),
  ([([(0, 1)], true), ([(1, 0)], true), ([(1, 1)], true), ([(2, 0)], true), ([(2, 1)], true), ([(3, 0)], false)], .rs 0 55 [(0, 0)]),
  ([([(0, 0)], false), ([(3, 0)], false)], .axCol 0 3 0),
  ([([(0, 0)], true), ([(1, 0)], true), ([(2, 0)], true), ([(3, 0)], true)], .rs 0 6 [(3, 3)]),
  ([([(0, 0)], true), ([(1, 0)], true), ([(2, 0)], true), ([(3, 3)], false)], .rs 0 1 [(2, 3)]),
  ([([(2, 3)], false), ([(3, 3)], false)], .axCol 2 3 3),
  ([([(0, 0)], true), ([(1, 0)], true), ([(2, 0)], true), ([(2, 3)], true), ([(3, 3)], false)], .rs 0 1 [(1, 3)]),
  ([([(1, 3)], false), ([(3, 3)], false)], .axCol 1 3 3),
  ([([(0, 0)], true), ([(1, 0)], true), ([(1, 3)], true), ([(2, 0)], true), ([(2, 3)], true), ([(3, 3)], false)], .rs 0 34 [(0, 3)]),
  ([([(0, 3)], false), ([(3, 3)], false)], .axCol 0 3 3),
  ([([(0, 0)], true), ([(1, 0)], true), ([(2, 0)], true), ([(3, 0)], true), ([(3, 3)], true)], .rs 0 6 [(3, 2)]),
  ([([(0, 0)], true), ([(1, 0)], true), ([(2, 0)], true), ([(3, 2)], false)], .rs 0 1 [(2, 2)]),
  ([([(2, 2)], false), ([(3, 2)], false)], .axCol 2 3 2),
  ([([(0, 0)], true), ([(1, 0)], true), ([(2, 0)], true), ([(2, 2)], true), ([(3, 2)], false)], .rs 0 1 [(1, 2)]),
  ([([(1, 2)], false), ([(3, 2)], false)], .axCol 1 3 2),
  ([([(0, 0)], true), ([(1, 0)], true), ([(1, 2)], true), ([(2, 0)], true), ([(2, 2)], true), ([(3, 2)], false)], .rs 0 33 [(0, 2)]),
  ([([(0, 2)], false), ([(3, 2)], false)], .axCol 0 3 2),
  ([([(0, 0)], true), ([(1, 0)], true), ([(2, 0)], true), ([(3, 0)], true), ([(3, 2)], true), ([(3, 3)], true)], .rs 0 62 [(3, 1)]),
  ([([(0, 0)], true), ([(1, 0)], true), ([(2, 0)], true), ([(3, 1)], false)], .rs 0 1 [(2, 1)]),
  ([([(2, 1)], false), ([(3, 1)], false)], .axCol 2 3 1),
  ([([(0, 0)], true), ([(1, 0)], true), ([(2, 0)], true), ([(2, 1)], true), ([(3, 1)], false)], .rs 0 1 [(1, 1)]),
  ([([(1, 1)], false), ([(3, 1)], false)], .axCol 1 3 1),
  ([([(0, 0)], true), ([(1, 0)], true), ([(1, 1)], true), ([(2, 0)], true), ([(2, 1)], true), ([(3, 1)], false)], .rs 0 34 [(0, 1)]),
  ([([(0, 1)], false), ([(3, 1)], false)], .axCol 0 3 1),
  ([([(0, 2)], true), ([(0, 3)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 0 2 [(2, 1)]),
  ([([(0, 2)], true), ([(0, 3)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 1)], false)], .rs 28 0 [(1, 1)]),
  ([([(0, 2)], true), ([(0, 3)], true), ([(1, 1)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 1)], false)], .rs 29 40 [(0, 1)]),
  ([([(0, 2)], true), ([(0, 3)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 1)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 10 0 [(1, 0)]),
  ([([(0, 2)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 1)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 12 41 [(0, 0)]),
  ([([(0, 1)], true), ([(0, 3)], true), ([(1, 1)], true), ([(1, 3)], true), ([(2, 1)], true), ([(2, 3)], true)], .rs 0 2 [(2, 2)]),
  ([([(0, 1)], true), ([(0, 3)], true), ([(1, 1)], true), ([(1, 3)], true), ([(2, 2)], false)], .rs 33 0 [(1, 2)]),
  ([([(0, 1)], true), ([(0, 3)], true), ([(1, 1)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 2)], false)], .rs 34 35 [(0, 2)]),
  ([([(0, 1)], true), ([(0, 3)], true), ([(1, 1)], true), ([(1, 3)], true), ([(2, 1)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 5 0 [(1, 0)]),
  ([([(0, 1)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 1)], true), ([(1, 3)], true), ([(2, 1)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 7 39 [(0, 0)]),
  ([([(0, 1)], true), ([(0, 2)], true), ([(1, 1)], true), ([(1, 2)], true), ([(2, 1)], true), ([(2, 2)], true)], .rs 0 2 [(2, 3)]),
  ([([(0, 1)], true), ([(0, 2)], true), ([(1, 1)], true), ([(1, 2)], true), ([(2, 3)], false)], .rs 23 0 [(1, 3)]),
  ([([(0, 1)], true), ([(0, 2)], true), ([(1, 1)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 3)], false)], .rs 24 30 [(0, 3)]),
  ([([(0, 1)], true), ([(0, 2)], true), ([(1, 1)], true), ([(1, 2)], true), ([(2, 1)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 0 2 [(1, 0)]),
  ([([(1, 0)], false), ([(2, 1)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 0 42 [(2, 0)]),
  ([([(1, 0)], false), ([(2, 0)], false)], .axCol 1 2 0),
  ([([(0, 1)], true), ([(0, 2)], true), ([(1, 0)], true), ([(1, 1)], true), ([(1, 2)], true), ([(2, 1)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 0 35 [(0, 0)]),
  ([([(0, 0)], false), ([(2, 1)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 0 39 [(2, 0)]),
  ([([(0, 0)], false), ([(2, 0)], false)], .axCol 0 2 0),
  ([([(0, 0)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 3)], true), ([(2, 0)], true), ([(2, 3)], true)], .rs 0 2 [(2, 2)]),
  ([([(0, 0)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 3)], true), ([(2, 2)], false)], .rs 19 0 [(1, 2)]),
  ([([(0, 0)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 2)], false)], .rs 20 24 [(0, 2)]),
  ([([(0, 0)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 3)], true), ([(2, 0)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 0 34 [(2, 1)]),
  ([([(0, 0)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 3)], true), ([(2, 1)], false)], .rs 6 0 [(1, 1)]),
  ([([(0, 0)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 1)], true), ([(1, 3)], true), ([(2, 1)], false)], .rs 7 24 [(0, 1)]),
  ([([(0, 0)], true), ([(0, 2)], true), ([(1, 0)], true), ([(1, 2)], true), ([(2, 0)], true), ([(2, 2)], true)], .rs 0 2 [(2, 3)]),
  ([([(0, 0)], true), ([(0, 2)], true), ([(1, 0)], true), ([(1, 2)], true), ([(2, 3)], false)], .rs 8 0 [(1, 3)]),
  ([([(0, 0)], true), ([(0, 2)], true), ([(1, 0)], true), ([(1, 2)], true), ([(1, 3)], true), ([(2, 3)], false)], .rs 9 18 [(0, 3)]),
  ([([(0, 0)], true), ([(0, 2)], true), ([(1, 0)], true), ([(1, 2)], true), ([(2, 0)], true), ([(2, 2)], true), ([(2, 3)], true)], .rs 0 28 [(2, 1)]),
  ([([(0, 0)], true), ([(0, 2)], true), ([(1, 0)], true), ([(1, 2)], true), ([(2, 1)], false)], .rs 0 1 [(1, 1)]),
  ([([(1, 1)], false), ([(2, 1)], false)], .axCol 1 2 1),
  ([([(0, 0)], true), ([(0, 2)], true), ([(1, 0)], true), ([(1, 1)], true), ([(1, 2)], true), ([(2, 1)], false)], .rs 0 20 [(0, 1)]),
  ([([(0, 1)], false), ([(2, 1)], false)], .axCol 0 2 1),
  ([([(0, 0)], true), ([(0, 1)], true), ([(1, 0)], true), ([(1, 1)], true), ([(2, 0)], true), ([(2, 1)], true)], .rs 0 4 [(2, 3)]),
  ([([(0, 0)], true), ([(0, 1)], true), ([(1, 0)], true), ([(1, 1)], true), ([(2, 3)], false)], .rs 0 1 [(1, 3)]),
  ([([(1, 3)], false), ([(2, 3)], false)], .axCol 1 2 3),
  ([([(0, 0)], true), ([(0, 1)], true), ([(1, 0)], true), ([(1, 1)], true), ([(1, 3)], true), ([(2, 3)], false)], .rs 0 12 [(0, 3)]),
  ([([(0, 3)], false), ([(2, 3)], false)], .axCol 0 2 3),
  ([([(0, 0)], true), ([(0, 1)], true), ([(1, 0)], true), ([(1, 1)], true), ([(2, 0)], true), ([(2, 1)], true), ([(2, 3)], true)], .rs 0 18 [(2, 2)]),
  ([([(0, 0)], true), ([(0, 1)], true), ([(1, 0)], true), ([(1, 1)], true), ([(2, 2)], false)], .rs 0 1 [(1, 2)]),
  ([([(1, 2)], false), ([(2, 2)], false)], .axCol 1 2 2),
  ([([(0, 0)], true), ([(0, 1)], true), ([(1, 0)], true), ([(1, 1)], true), ([(1, 2)], true), ([(2, 2)], false)], .rs 0 10 [(0, 2)]),
  ([([(0, 2)], false), ([(2, 2)], false)], .axCol 0 2 2),
  ([([(0, 1)], true), ([(0, 2)], true), ([(0, 3)], true), ([(1, 1)], true), ([(1, 2)], true), ([(1, 3)], true)], .rs 0 14 [(1, 0)]),
  ([([(0, 1)], true), ([(0, 2)], true), ([(0, 3)], true), ([(1, 0)], false)], .rs 0 14 [(0, 0)]),
  ([([(0, 0)], false), ([(1, 0)], false)], .axCol 0 1 0),
  ([([(0, 0)], true), ([(0, 2)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 2)], true), ([(1, 3)], true)], .rs 0 11 [(1, 1)]),
  ([([(0, 0)], true), ([(0, 2)], true), ([(0, 3)], true), ([(1, 1)], false)], .rs 0 11 [(0, 1)]),
  ([([(0, 1)], false), ([(1, 1)], false)], .axCol 0 1 1),
  ([([(0, 0)], true), ([(0, 1)], true), ([(0, 3)], true), ([(1, 0)], true), ([(1, 1)], true), ([(1, 3)], true)], .rs 0 8 [(1, 2)]),
  ([([(0, 0)], true), ([(0, 1)], true), ([(0, 3)], true), ([(1, 2)], false)], .rs 0 8 [(0, 2)]),
  ([([(0, 2)], false), ([(1, 2)], false)], .axCol 0 1 2),
  ([([(0, 0)], true), ([(0, 1)], true), ([(0, 2)], true), ([(1, 0)], true), ([(1, 1)], true), ([(1, 2)], true)], .rs 0 5 [(1, 3)]),
  ([([(0, 0)], true), ([(0, 1)], true), ([(0, 2)], true), ([(1, 3)], false)], .rs 0 5 [(0, 3)]),
  ([([(0, 3)], false), ([(1, 3)], false)], .axCol 0 1 3),
  ([([(4, 0)], true), ([(4, 1)], true), ([(4, 2)], true), ([(4, 3)], true)], .axRow 4),
  ([([(3, 0)], true), ([(3, 1)], true), ([(3, 2)], true), ([(3, 3)], true)], .axRow 3),
  ([([(2, 0)], true), ([(2, 1)], true), ([(2, 2)], true), ([(2, 3)], true)], .axRow 2),
  ([([(1, 0)], true), ([(1, 1)], true), ([(1, 2)], true), ([(1, 3)], true)], .axRow 1),
  ([([(0, 0)], true), ([(0, 1)], true), ([(0, 2)], true), ([(0, 3)], true)], .axRow 0)
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : chkL cert = true := by decide +kernel

theorem hm : (∅ : LinClause VV) ∈ cert.map (fun p => toCl p.1) := by
  exact List.mem_map.mpr ⟨([], (cert.head (by decide)).2), List.head_mem (by decide), by rfl⟩

set_option maxRecDepth 100000 in
theorem hl : (cert.map (fun p => toCl p.1)).length ≤ 156 := by
  simp only [List.length_map]
  decide

end PEqualNP.Outside.L_pcx_714

theorem PEqualNP.Outside.L_pcx_714 :
    (∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 5 × Fin 4)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.PHP 5 4) π ∧ π.length ≤ 156) := by
  exact ⟨PEqualNP.Outside.L_pcx_714.cert.map (fun p => PEqualNP.Outside.L_pcx_714.toCl p.1), ⟨PEqualNP.Outside.L_pcx_714.chkL_sound _ PEqualNP.Outside.L_pcx_714.hc, PEqualNP.Outside.L_pcx_714.hm⟩, PEqualNP.Outside.L_pcx_714.hl⟩
