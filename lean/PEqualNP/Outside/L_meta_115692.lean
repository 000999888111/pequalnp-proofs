import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115692_aux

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

abbrev Board := Fin 6 × Fin 5

def row (p : Fin 6) : List (Literal Board) :=
  (List.finRange 5).map (fun h => ((p, h), true))

def block (p q : Fin 6) (h : Fin 5) : List (Literal Board) :=
  [((p, h), false), ((q, h), false)]

def input : List (List (Literal Board)) :=
  (List.finRange 6).map row ++ (List.finRange 5).flatMap (fun h =>
    (List.finRange 6).flatMap (fun p =>
      ((List.finRange 6).filter (fun q => p < q)).map (fun q => block p q h)))

theorem input_sound (d : List (Literal Board)) (hd : d ∈ input) :
    d.toFinset ∈ PHP 6 5 := by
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
  ((Fin.ofNat 6 (k / 2 / 5), Fin.ofNat 5 (k / 2)), decide (k % 2 = 0))

def steps : List (List (Literal Board) × List Nat) := ([([7, 10, 14, 18, 20, 24, 28],[51, 1, 21, 26, 2, 27, 28, 29, 52]),([32, 36, 42, 46, 48, 51],[10, 14, 17, 19, 20, 4, 39, 43, 46, 48, 3, 50, 68, 72, 75, 79, 81, 0, 21, 1, 22, 2, 25, 56]),([0, 10, 20, 45, 50, 52, 56],[39, 43, 46, 48, 50, 5, 70, 74, 77, 79, 80, 81, 0, 21, 1, 22, 2, 23, 24, 56]),([31, 42, 46, 52, 56],[8, 12, 15, 18, 19, 83, 4, 69, 73, 76, 78, 80, 5, 40, 44, 47, 49, 81, 0, 21, 1, 22, 2, 23, 56]),([30, 34, 38, 40, 44, 48, 53],[25, 29, 32, 34, 3, 35, 4, 53, 57, 60, 63]),([15, 20, 22, 26, 30, 40, 50],[36, 41, 2, 42, 43, 44, 67, 71, 75, 76, 77, 85, 5, 55, 59, 64, 3, 23, 0, 6, 27, 33, 4, 65]),([5, 12, 16, 20, 22, 26],[36, 37, 2, 38, 39, 40, 67, 71, 1, 6, 12, 13, 14, 75, 76, 77, 85, 5, 55, 64, 3, 23, 33, 4, 65]),([4, 14, 24, 41, 52, 54, 56],[9, 13, 16, 18, 20, 5, 70, 74, 77, 79, 80, 81, 0, 21, 1, 22, 2, 23, 24, 56]),([2, 6, 11, 12, 16, 22, 26],[6, 11, 12, 13, 14, 86, 87, 0, 66, 67, 2, 45, 46, 47, 68, 69, 70, 85, 5, 64, 3, 33, 4, 65]),([35, 42, 46, 52, 56],[38, 42, 45, 48, 49, 84, 88, 4, 69, 73, 76, 78, 80, 5, 10, 14, 17, 81, 0, 21, 1, 22, 2, 23, 56]),([5, 12, 16, 22, 26],[36, 37, 38, 39, 40, 87, 7, 11, 1, 15, 16, 17, 66, 71, 72, 73, 74, 85, 5, 55, 64, 3, 23, 33, 4, 65]),([3, 36, 46, 56],[21, 22, 23, 24, 25, 84, 90, 3, 68, 72, 75, 78, 79, 82, 5, 40, 44, 47, 50, 4, 9, 13, 1, 16, 2, 51, 56]),([1, 12, 16, 22, 26],[6, 7, 8, 9, 10, 86, 1, 66, 71, 2, 37, 45, 46, 47, 72, 73, 74, 85, 5, 55, 64, 3, 23, 33, 4, 65]),([7, 32, 42, 52],[51, 52, 53, 54, 55, 84, 90, 3, 68, 72, 75, 78, 79, 82, 5, 40, 44, 47, 50, 4, 9, 13, 1, 16, 2, 21, 26]),([40, 42, 44, 48, 50, 54, 58],[4, 54, 58, 61, 63, 65, 5, 25, 29, 32, 34, 89, 91, 93, 0, 66, 1, 41, 42, 67, 2, 15, 3, 68]),([31, 44, 48, 54, 58],[8, 12, 15, 18, 19, 95, 24, 28, 31, 33, 35, 5, 55, 59, 62, 64, 65, 87, 0, 66, 1, 41, 2, 42, 67]),([33, 40, 44, 48],[23, 27, 30, 33, 4, 34, 54, 58, 61, 63, 65, 89, 91, 93, 0, 66, 1, 41, 42, 44, 67, 2, 15, 17, 5, 68, 70]),([30, 34, 38, 40, 44, 48],[85, 97, 3, 53, 57, 60, 63, 4, 24, 28, 31, 64, 89, 91, 93, 0, 66, 1, 41, 44, 67, 2, 17, 5, 70]),([33, 50, 54, 58],[23, 27, 30, 33, 34, 5, 55, 59, 62, 64, 65, 89, 91, 93, 0, 66, 1, 41, 42, 43, 67, 2, 15, 16, 4, 68, 69]),([19, 34, 44, 54],[66, 71, 72, 73, 74, 96, 98, 9, 13, 16, 20, 99, 3, 53, 57, 60, 63, 64, 5, 25, 0, 29, 32, 2, 35, 36, 37]),([29, 34, 44, 54],[67, 71, 75, 76, 77, 96, 98, 9, 13, 16, 20, 99, 3, 53, 57, 60, 63, 64, 5, 25, 0, 29, 1, 32, 35, 36]),([30, 38, 45, 50, 58],[39, 43, 46, 48, 50, 99, 3, 53, 57, 60, 63, 64, 5, 25, 29, 32, 35, 89, 1, 66, 0, 7, 2, 9, 71]),([30, 34, 49, 50, 54],[69, 73, 76, 78, 80, 99, 3, 53, 57, 60, 63, 64, 5, 25, 29, 32, 35, 89, 1, 36, 0, 7, 2, 9, 41]),([29, 30, 40, 50],[67, 71, 75, 76, 77, 102, 97, 98, 38, 42, 45, 49, 95, 24, 28, 31, 35, 5, 55, 0, 6, 1, 7, 56, 57, 58, 59]),([21, 38, 48, 58],[7, 11, 15, 16, 17, 102, 97, 98, 38, 42, 45, 49, 95, 24, 28, 31, 35, 5, 55, 0, 59, 1, 62, 64, 65, 66]),([1, 22, 26],[6, 7, 8, 9, 10, 86, 104, 2, 37, 45, 46, 47, 100, 103, 97, 98, 68, 79, 95, 24, 28, 1, 35, 5, 51, 57, 58, 59]),([5, 22, 26],[36, 37, 38, 39, 40, 100, 101, 2, 7, 11, 15, 16, 17, 103, 97, 98, 68, 79, 95, 24, 28, 1, 35, 5, 51, 57, 58, 59]),([2, 6, 22, 26],[106, 107, 0, 66, 67, 68, 69, 70, 105, 2, 41, 45, 46, 47, 96, 98, 13, 20, 99, 3, 57, 1, 28, 29, 5, 63, 64]),([17],[51, 56, 57, 58, 59, 92, 108, 26, 30, 31, 32, 84, 90, 3, 68, 72, 75, 78, 79, 82, 5, 40, 0, 6, 7, 9, 4, 43, 46, 50]),([13],[21, 26, 27, 28, 29, 94, 108, 56, 60, 61, 62, 84, 90, 3, 68, 72, 75, 78, 79, 82, 5, 40, 0, 6, 7, 9, 4, 43, 46, 50]),([9, 10],[66, 67, 68, 69, 70, 105, 109, 110, 1, 36, 41, 42, 43, 44, 96, 98, 9, 20, 99, 3, 53, 60, 2, 22, 31, 32, 5, 63, 64]),([0, 8, 23],[22, 26, 30, 31, 32, 94, 0, 36, 37, 38, 39, 40, 100, 101, 109, 1, 11, 12, 13, 14, 103, 4, 61, 63, 3, 65, 5, 79]),([0, 8, 25],[37, 41, 45, 46, 47, 100, 101, 109, 110, 1, 11, 12, 13, 14, 103, 97, 98, 79, 95, 24, 0, 31, 35, 5, 52, 53, 54, 55]),([0, 8, 20, 28],[109, 110, 112, 113, 2, 52, 60, 61, 62, 92, 0, 36, 38, 39, 40, 100, 1, 12, 13, 14, 103, 4, 33, 3, 35, 5, 79]),([11],[6, 11, 12, 13, 14, 104, 109, 110, 114, 66, 68, 69, 70, 102, 97, 98, 38, 42, 45, 49, 95, 24, 31, 2, 35, 5, 52, 60, 61, 62]),([19],[66, 71, 72, 73, 74, 105, 109, 110, 114, 6, 8, 9, 10, 102, 97, 98, 38, 42, 45, 49, 95, 24, 31, 2, 35, 5, 52, 60, 61, 62]),([0, 15],[36, 41, 42, 43, 44, 100, 101, 109, 110, 115, 111, 112, 114, 15, 16, 17, 103, 97, 98, 79, 95, 24, 0, 35, 5, 52, 53, 54, 55]),([],[109, 110, 115, 111, 116, 1, 36, 41, 42, 43, 44, 101, 117, 7, 8, 9, 10, 103, 97, 98, 79, 95, 24, 31, 2, 35, 5, 52, 60, 61, 62])] : List (List Nat × List Nat)).map (fun t => (t.1.map readLiteral,t.2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3200000 in
theorem result : ∃ ρ : List (Clause (Fin 6 × Fin 5)), IsRUPRun (PHP 6 5) ρ ∧
    (∅ : Clause (Fin 6 × Fin 5)) ∈ ρ ∧ ρ.length ≤ 38 := by
  refine ⟨learned steps [],verify_sound (PHP 6 5) steps input [] .nil
    (fun d hd => Or.inl (input_sound d hd)) ?_,?_,?_⟩
  all_goals decide +kernel
end PEqualNP.Outside.L_meta_115692_aux

theorem PEqualNP.Outside.L_meta_115692 :
    ∃ ρ : List (PEqualNP.ProofComplexity.Clause (Fin (5 + 1) × Fin 5)), PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP (5 + 1) 5) ρ ∧ (∅ : PEqualNP.ProofComplexity.Clause (Fin (5 + 1) × Fin 5)) ∈ ρ ∧ ρ.length ≤ 38 :=
  PEqualNP.Outside.L_meta_115692_aux.result
