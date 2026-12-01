import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115672_aux

open PEqualNP.ProofComplexity PEqualNP.Search

variable {V : Type} [DecidableEq V]

def replay (db : List (List (Literal V))) (fs : List (Literal V)) : List Nat → Bool
  | [] => false
  | i :: trail =>
    match db[i]? with
    | none => false
    | some d =>
      match d.filter (fun l => !fs.contains l) with
      | [] => true
      | [l] => replay db (negLit l :: fs) trail
      | _ => false

theorem replay_sound (db : List (List (Literal V))) (Γ : Set (Clause V))
    (A : Set (Literal V)) (hd : ∀ d ∈ db, d.toFinset ∈ Γ)
    (trail : List Nat) (fs : List (Literal V))
    (hf : ∀ l ∈ fs, UPForces Γ A (negLit l)) (h : replay db fs trail = true) :
    ∃ D ∈ Γ, ∀ l ∈ D, UPForces Γ A (negLit l) := by
  induction trail generalizing fs with
  | nil => simp [replay] at h
  | cons i trail ih =>
    simp only [replay] at h
    split at h
    · contradiction
    next d he =>
      have hm := hd d (List.mem_of_getElem? he)
      split at h
      next hnil =>
        refine ⟨d.toFinset, hm, ?_⟩
        intro l hl
        have hld : l ∈ d := List.mem_toFinset.mp hl
        apply hf
        by_contra hn
        have : l ∈ d.filter (fun l => !fs.contains l) := by simp [hld, hn]
        rw [hnil] at this
        exact List.not_mem_nil this
      next l hsingle =>
        have hld : l ∈ d.filter (fun v => !fs.contains v) := by
          rw [hsingle]
          exact List.mem_cons_self
        have hu : UPForces Γ A l := by
          apply UPForces.unit hm (List.mem_toFinset.mpr (List.mem_filter.mp hld).1)
          intro v hv hne
          apply hf
          by_contra hn
          have hvd : v ∈ d := List.mem_toFinset.mp hv
          have : v ∈ d.filter (fun x => !fs.contains x) := by simp [hvd, hn]
          rw [hsingle] at this
          exact hne (List.mem_singleton.mp this)
        apply ih (negLit l :: fs) _ h
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · simpa [negLit] using hu
        · exact hf v hv
      next => contradiction

def verify (db : List (List (Literal V))) :
    List (List (Literal V) × List Nat) → Bool
  | [] => true
  | (c, trail) :: steps => replay db c trail && verify (db ++ [c]) steps

def learned (s : List (List (Literal V) × List Nat)) (ρ : List (Clause V)) :=
  s.foldl (fun acc p => p.1.toFinset :: acc) ρ

theorem verify_sound (F : Set (Clause V)) (steps : List (List (Literal V) × List Nat))
    (db : List (List (Literal V))) (ρ : List (Clause V)) (hr : IsRUPRun F ρ)
    (hd : ∀ d ∈ db, d.toFinset ∈ F ∪ {D | D ∈ ρ}) (h : verify db steps = true) :
    IsRUPRun F (learned steps ρ) := by
  induction steps generalizing db ρ with
  | nil => exact hr
  | cons head steps ih =>
    obtain ⟨c, trail⟩ := head
    have ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp h
    have hc : IsRUP (F ∪ {D | D ∈ ρ}) c.toFinset := by
      apply replay_sound db _ _ hd trail c _ ht
      intro l hl
      exact UPForces.hyp ⟨l, List.mem_toFinset.mpr hl, rfl⟩
    apply ih (db ++ [c]) (c.toFinset :: ρ) (IsRUPRun.learn hr hc) _ hs
    intro d hmem
    rcases List.mem_append.mp hmem with hm | hm
    · rcases hd d hm with hF | hρ
      · exact Or.inl hF
      · exact Or.inr (List.mem_cons_of_mem _ hρ)
    · have he : d = c := by simpa using hm
      exact Or.inr (he ▸ List.mem_cons_self)

abbrev Board := Fin (4 + 1) × Fin 4

def row (p : Fin (4 + 1)) : List (Literal Board) :=
  (List.finRange 4).map (fun h => ((p, h), true))

def block (p q : Fin (4 + 1)) (h : Fin 4) : List (Literal Board) :=
  [((p, h), false), ((q, h), false)]

def input : List (List (Literal Board)) :=
  (List.finRange 5).map row ++ (List.finRange 4).flatMap (fun h =>
    (List.finRange 5).flatMap (fun p =>
      ((List.finRange 5).filter (fun q => p < q)).map (fun q => block p q h)))

theorem input_sound (d : List (Literal Board)) (hd : d ∈ input) :
    d.toFinset ∈ PHP (4 + 1) 4 := by
  rcases List.mem_append.mp hd with hr | hb
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    left
    refine ⟨p, ?_⟩
    ext l
    simp [row]
  · obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp hb
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hh
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    right
    exact ⟨p, q, h, ne_of_lt (of_decide_eq_true (List.mem_filter.mp hq).2), by simp [block]⟩

def readLiteral (k : Nat) : Literal Board :=
  ((Fin.ofNat 5 (k / 2 / 4), Fin.ofNat 4 (k / 2)), decide (k % 2 = 0))

def steps : List (List (Literal Board) × List Nat) :=
  ([
    ([2, 4, 17, 26], [6, 9, 12, 13, 0, 35, 36, 37, 38, 3, 30, 32, 34, 1, 4, 19, 21]),
    ([0, 4, 16, 27], [17, 20, 22, 24, 0, 35, 36, 37, 38, 2, 29, 32, 33, 1, 4, 10, 11]),
    ([4, 28, 33], [8, 11, 13, 14, 46, 3, 37, 40, 42, 44, 0, 15, 16, 18, 1, 2, 29]),
    ([4, 9, 28], [5, 9, 10, 11, 46, 3, 37, 40, 42, 44, 0, 15, 16, 18, 2, 4, 29, 33]),
    ([11, 28, 32, 36], [15, 19, 20, 21, 4, 38, 41, 43, 44, 3, 7, 10, 12, 0, 2, 25, 26]),
    ([21], [26, 29, 32, 33, 47, 48, 49, 1, 35, 39, 40, 41, 4, 18, 23, 24, 45, 0, 3, 7]),
    ([2, 4, 18, 26], [45, 50, 2, 36, 39, 42, 43, 0, 5, 7, 8, 3, 30, 34, 1, 4, 21]),
    ([11], [15, 19, 20, 21, 50, 51, 25, 27, 28, 49, 8, 11, 13, 14, 2, 3, 36, 39, 42]),
    ([12, 25], [7, 10, 12, 14, 50, 52, 1, 35, 39, 40, 41, 2, 16, 22, 23, 0, 4, 27, 28]),
    ([37], [28, 31, 33, 34, 47, 48, 52, 53, 1, 35, 39, 40, 41, 3, 17, 22, 24, 0, 2, 6]),
    ([35], [18, 21, 23, 24, 50, 51, 54, 25, 27, 53, 3, 37, 40, 42, 44, 1, 2, 5, 9]),
    ([17], [6, 9, 12, 13, 50, 52, 54, 55, 4, 38, 41, 43, 44, 1, 25, 30, 0, 3, 16, 17]),
    ([13], [25, 29, 30, 31, 47, 48, 49, 55, 56, 4, 38, 41, 43, 44, 2, 16, 22, 0, 3, 7]),
    ([8], [50, 52, 54, 55, 56, 57, 1, 35, 39, 40, 41, 53, 2, 4, 8, 16, 22, 0, 3, 27]),
    ([], [50, 52, 54, 55, 56, 57, 58, 5, 10, 11, 4, 38, 41, 43, 44, 2, 16, 22, 0, 3, 27])
  ] : List (List Nat × List Nat)).map (fun p => (p.1.map readLiteral, p.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem checked : verify input steps = true := by decide +kernel

theorem run : IsRUPRun (PHP (4 + 1) 4) (learned steps []) :=
  verify_sound _ _ _ _ IsRUPRun.nil (fun d hd => Or.inl (input_sound d hd)) checked

theorem containsEmpty : (∅ : Clause Board) ∈ learned steps [] := by decide +kernel

theorem count : (learned steps []).length = 15 := by decide +kernel

end PEqualNP.Outside.L_meta_115672_aux

theorem PEqualNP.Outside.L_meta_115672 : ∃ ρ : List (PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)), PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP (4 + 1) 4) ρ ∧ (∅ : PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)) ∈ ρ ∧ ρ.length ≤ 15 :=
  ⟨_, PEqualNP.Outside.L_meta_115672_aux.run, PEqualNP.Outside.L_meta_115672_aux.containsEmpty,
    PEqualNP.Outside.L_meta_115672_aux.count.le.trans (by decide)⟩
