import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17463_3
    (hFirstUnion :
      let x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ));
      ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (13 : ℕ))),
        (∀ (x5 x6 : Fin (13 : ℕ)), x1 x5 x6 → ∃ (x8 : Fin x2), x3 x8 = {x5} ∧ x4 x8 = {x6}) →
        (∀ (x6 x7 : Finset (Fin (13 : ℕ))), (∀ x8 ∈ x6, ∀ x10 ∈ x7, ¬x1 x8 x10) → (∀ (x9 : Fin (13 : ℕ)), {x10 ∈ x6 | x1 x10 x9}.card ≤ (2 : ℕ)) → (∀ (x10 : Fin (13 : ℕ)), {x11 ∈ x7 | x1 x10 x11}.card ≤ (2 : ℕ)) → ∃ (x11 : Fin x2), x3 x11 = x6 ∧ x4 x11 = x7) →
        have coord : Fin ((13 : ℕ) + (13 : ℕ)) → Set (Fin x2) := fun (x7 : Fin ((13 : ℕ) + (13 : ℕ))) => {x8 : Fin x2 | Fin.addCases (fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x3 x8)) (fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x4 x8)) x7 = Bool.true};
        have x7 : Set (Set (Fin x2)) := {∅, Set.univ} ∪ Set.range coord;
        ∀ (x8 : List (Set (Fin x2))) (i1 i2 : Fin ((13 : ℕ) + (13 : ℕ))),
          (1 : ℕ) ≤ x8.length →
          x8.length ≤ (63 : ℕ) →
          i1 < i2 →
          x8.getD (0 : ℕ) ∅ = coord i1 ∪ coord i2 →
          (∀ (x10 : Fin x8.length), x8.getD ↑x10 ∅ ∉ x7 ∪ {x11 : Set (Fin x2) | x11 ∈ List.take (↑x10) x8} ∧ ∃ x11 ∈ x7 ∪ {x12 : Set (Fin x2) | x12 ∈ List.take (↑x10) x8}, ∃ x12 ∈ x7 ∪ {x13 : Set (Fin x2) | x13 ∈ List.take (↑x10) x8}, x8.getD ↑x10 ∅ = x11 ∪ x12 ∨ x8.getD ↑x10 ∅ = x11 ∩ x12) →
          {x11 : Fin x2 | ∃ (x12 : Fin (13 : ℕ)) (x13 : Fin (13 : ℕ)), x1 x12 x13 ∧ x3 x11 = {x12} ∧ x4 x11 = {x13}} ∈ x8 →
          (51 : ℕ) ≤ {x12 : Fin x8.length | ¬∃ x13 ∈ x7 ∪ {x14 : Set (Fin x2) | x14 ∈ List.take (↑x12) x8}, ∃ x14 ∈ x7 ∪ {x15 : Set (Fin x2) | x15 ∈ List.take (↑x12) x8}, x8.getD ↑x12 ∅ = x13 ∩ x14}.ncard)
    (hFirstInter :
      let x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ));
      ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (13 : ℕ))),
        (∀ (x5 x6 : Fin (13 : ℕ)), x1 x5 x6 → ∃ (x8 : Fin x2), x3 x8 = {x5} ∧ x4 x8 = {x6}) →
        (∀ (x6 x7 : Finset (Fin (13 : ℕ))), (∀ x8 ∈ x6, ∀ x10 ∈ x7, ¬x1 x8 x10) → (∀ (x9 : Fin (13 : ℕ)), {x10 ∈ x6 | x1 x10 x9}.card ≤ (2 : ℕ)) → (∀ (x10 : Fin (13 : ℕ)), {x11 ∈ x7 | x1 x10 x11}.card ≤ (2 : ℕ)) → ∃ (x11 : Fin x2), x3 x11 = x6 ∧ x4 x11 = x7) →
        have coord : Fin ((13 : ℕ) + (13 : ℕ)) → Set (Fin x2) := fun (x7 : Fin ((13 : ℕ) + (13 : ℕ))) => {x8 : Fin x2 | Fin.addCases (fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x3 x8)) (fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x4 x8)) x7 = Bool.true};
        have x7 : Set (Set (Fin x2)) := {∅, Set.univ} ∪ Set.range coord;
        ∀ (x8 : List (Set (Fin x2))) (i1 i2 : Fin ((13 : ℕ) + (13 : ℕ))),
          (1 : ℕ) ≤ x8.length →
          x8.length ≤ (63 : ℕ) →
          i1 < i2 →
          x8.getD (0 : ℕ) ∅ = coord i1 ∩ coord i2 →
          (∀ (x10 : Fin x8.length), x8.getD ↑x10 ∅ ∉ x7 ∪ {x11 : Set (Fin x2) | x11 ∈ List.take (↑x10) x8} ∧ ∃ x11 ∈ x7 ∪ {x12 : Set (Fin x2) | x12 ∈ List.take (↑x10) x8}, ∃ x12 ∈ x7 ∪ {x13 : Set (Fin x2) | x13 ∈ List.take (↑x10) x8}, x8.getD ↑x10 ∅ = x11 ∪ x12 ∨ x8.getD ↑x10 ∅ = x11 ∩ x12) →
          {x11 : Fin x2 | ∃ (x12 : Fin (13 : ℕ)) (x13 : Fin (13 : ℕ)), x1 x12 x13 ∧ x3 x11 = {x12} ∧ x4 x11 = {x13}} ∈ x8 →
          (51 : ℕ) ≤ {x12 : Fin x8.length | ¬∃ x13 ∈ x7 ∪ {x14 : Set (Fin x2) | x14 ∈ List.take (↑x12) x8}, ∃ x14 ∈ x7 ∪ {x15 : Set (Fin x2) | x15 ∈ List.take (↑x12) x8}, x8.getD ↑x12 ∅ = x13 ∩ x14}.ncard) :
    let x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ)); ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (13 : ℕ))),   (∀ (x5 x6 : Fin (13 : ℕ)), x1 x5 x6 → ∃ (x8 : Fin x2), x3 x8 = {x5} ∧ x4 x8 = {x6}) →     (∀ (x6 x7 : Finset (Fin (13 : ℕ))), (∀ x8 ∈ x6, ∀ x10 ∈ x7, ¬x1 x8 x10) → (∀ (x9 : Fin (13 : ℕ)), {x10 ∈ x6 | x1 x10 x9}.card ≤ (2 : ℕ)) → (∀ (x10 : Fin (13 : ℕ)), {x11 ∈ x7 | x1 x10 x11}.card ≤ (2 : ℕ)) → ∃ (x11 : Fin x2), x3 x11 = x6 ∧ x4 x11 = x7) →       have x7 : Set (Set (Fin x2)) := {∅, Set.univ} ∪ Set.range fun (x7 : Fin ((13 : ℕ) + (13 : ℕ))) => {x8 : Fin x2 | Fin.addCases (fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x3 x8)) (fun (x9 : Fin (13 : ℕ)) => Decidable.decide (x9 ∈ x4 x8)) x7 = Bool.true};       ∀ (x8 : List (Set (Fin x2))), x8.length ≤ (63 : ℕ) → (∀ (x10 : Fin x8.length), x8.getD ↑x10 ∅ ∉ x7 ∪ {x11 : Set (Fin x2) | x11 ∈ List.take (↑x10) x8} ∧ ∃ x11 ∈ x7 ∪ {x12 : Set (Fin x2) | x12 ∈ List.take (↑x10) x8}, ∃ x12 ∈ x7 ∪ {x13 : Set (Fin x2) | x13 ∈ List.take (↑x10) x8}, x8.getD ↑x10 ∅ = x11 ∪ x12 ∨ x8.getD ↑x10 ∅ = x11 ∩ x12) → {x11 : Fin x2 | ∃ (x12 : Fin (13 : ℕ)) (x13 : Fin (13 : ℕ)), x1 x12 x13 ∧ x3 x11 = {x12} ∧ x4 x11 = {x13}} ∈ x7 ∪ {x11 : Set (Fin x2) | x11 ∈ x8} → (51 : ℕ) ≤ {x12 : Fin x8.length | ¬∃ x13 ∈ x7 ∪ {x14 : Set (Fin x2) | x14 ∈ List.take (↑x12) x8}, ∃ x14 ∈ x7 ∪ {x15 : Set (Fin x2) | x15 ∈ List.take (↑x12) x8}, x8.getD ↑x12 ∅ = x13 ∩ x14}.ncard := by
  intro x1 n P L hEdge hInd x7 xs hLen63 hStep hTin
  let coord : Fin (13 + 13) → Set (Fin n) := fun i =>
    {k : Fin n | Fin.addCases (fun p => Decidable.decide (p ∈ P k)) (fun l => Decidable.decide (l ∈ L k)) i = Bool.true}
  let T : Set (Fin n) := {k : Fin n | ∃ p l : Fin 13, x1 p l ∧ P k = {p} ∧ L k = {l}}
  have hAvoid : ∀ i : Fin (13 + 13), ∃ a : Fin 13, i ≠ Fin.castAdd 13 a ∧ i ≠ Fin.natAdd 13 a := by
    decide
  have hTnot7 : T ∉ x7 := by
    intro hMem
    rcases hMem with hConst | ⟨i, hiEq⟩
    · rcases hConst with hEmpty | hUniv
      · obtain ⟨k0, hP0, hL0⟩ := hEdge 0 0 (Or.inl rfl)
        have hk0 : k0 ∈ T := ⟨0, 0, Or.inl rfl, hP0, hL0⟩
        rw [hEmpty] at hk0
        exact hk0
      · have hUniv' : T = Set.univ := hUniv
        obtain ⟨ke, hPe, hLe⟩ := hInd ∅ ∅ (fun _ h => False.elim (Finset.notMem_empty _ h))
          (fun l => by rw [Finset.filter_empty, Finset.card_empty]; omega)
          (fun p => by rw [Finset.filter_empty, Finset.card_empty]; omega)
        have hke : ke ∈ T := by rw [hUniv']; trivial
        obtain ⟨p, _, _, hPp, _⟩ := hke
        rw [hPe] at hPp
        exact Finset.singleton_ne_empty p hPp.symm
    · obtain ⟨a, ha1, ha2⟩ := hAvoid i
      obtain ⟨ka, hPa, hLa⟩ := hEdge a a (Or.inl rfl)
      have hkaT : ka ∈ T := ⟨a, a, Or.inl rfl, hPa, hLa⟩
      have hiEq' : coord i = T := hiEq
      have hkaC : ka ∈ coord i := by rw [hiEq']; exact hkaT
      by_cases hi13 : i.val < 13
      · let p0 : Fin 13 := ⟨i.val, hi13⟩
        have hiCast : i = Fin.castAdd 13 p0 := Fin.ext rfl
        have hMemP : Fin.addCases (fun p => Decidable.decide (p ∈ P ka)) (fun l => Decidable.decide (l ∈ L ka)) (Fin.castAdd 13 p0) = true := by
          rw [← hiCast]
          exact hkaC
        rw [Fin.addCases_left] at hMemP
        have hpIn : p0 ∈ P ka := of_decide_eq_true hMemP
        rw [hPa] at hpIn
        have hpEq : p0 = a := Finset.mem_singleton.mp hpIn
        exact ha1 (hiCast.trans (congrArg (Fin.castAdd 13) hpEq))
      · let l0 : Fin 13 := ⟨i.val - 13, by omega⟩
        have hiNat : i = Fin.natAdd 13 l0 := Fin.ext (by change i.val = 13 + (i.val - 13); omega)
        have hMemL : Fin.addCases (fun p => Decidable.decide (p ∈ P ka)) (fun l => Decidable.decide (l ∈ L ka)) (Fin.natAdd 13 l0) = true := by
          rw [← hiNat]
          exact hkaC
        rw [Fin.addCases_right] at hMemL
        have hlIn : l0 ∈ L ka := of_decide_eq_true hMemL
        rw [hLa] at hlIn
        have hlEq : l0 = a := Finset.mem_singleton.mp hlIn
        exact ha2 (hiNat.trans (congrArg (Fin.natAdd 13) hlEq))
  have hTin8 : T ∈ xs := by
    rcases hTin with h7 | h8
    · exact False.elim (hTnot7 h7)
    · exact h8
  have hLenPos : 1 ≤ xs.length := by
    cases hx : xs with
    | nil => rw [hx] at hTin8; cases hTin8
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨hNot0, a, haMem, b, hbMem, habOp⟩ := hStep ⟨0, hLenPos⟩
  have hTake0 : {S : Set (Fin n) | S ∈ List.take 0 xs} = ∅ := by
    ext S
    change S ∈ ([] : List (Set (Fin n))) ↔ False
    exact ⟨(fun h => by cases h), False.elim⟩
  have hBase0 : x7 ∪ {S : Set (Fin n) | S ∈ List.take 0 xs} = x7 := by
    rw [hTake0, Set.union_empty]
  have hNot0' : xs.getD 0 ∅ ∉ x7 := by
    rw [← hBase0]
    exact hNot0
  have ha7 : a ∈ x7 := by rw [← hBase0]; exact haMem
  have hb7 : b ∈ x7 := by rw [← hBase0]; exact hbMem
  have hNotConst : ∀ s t : Set (Fin n), s ∈ x7 → t ∈ x7 →
      (xs.getD 0 ∅ = s ∪ t ∨ xs.getD 0 ∅ = s ∩ t) →
      s ≠ ∅ ∧ s ≠ Set.univ := by
    intro s t hs7 ht7 hop
    refine ⟨?_, ?_⟩
    · intro hse
      rcases hop with hu | hi
      · rw [hse, Set.empty_union] at hu
        exact hNot0' (by rw [hu]; exact ht7)
      · rw [hse, Set.empty_inter] at hi
        exact hNot0' (by rw [hi, ← hse]; exact hs7)
    · intro hsu
      rcases hop with hu | hi
      · rw [hsu, Set.univ_union] at hu
        exact hNot0' (by rw [hu, ← hsu]; exact hs7)
      · rw [hsu, Set.univ_inter] at hi
        exact hNot0' (by rw [hi]; exact ht7)
  have haNC := hNotConst a b ha7 hb7 habOp
  have hbNC := hNotConst b a hb7 ha7 (habOp.imp (fun h => h.trans (Set.union_comm a b)) (fun h => h.trans (Set.inter_comm a b)))
  have habNe : a ≠ b := by
    intro heq
    rw [heq] at habOp
    rcases habOp with hu | hi
    · rw [Set.union_self] at hu; exact hNot0' (hu ▸ hb7)
    · rw [Set.inter_self] at hi; exact hNot0' (hi ▸ hb7)
  have hExtract : ∀ s : Set (Fin n), s ∈ x7 → s ≠ ∅ → s ≠ Set.univ → ∃ i : Fin (13 + 13), coord i = s := by
    intro s hs7 hsE hsU
    rcases hs7 with hC | hR
    · rcases hC with h1 | h2
      · exact False.elim (hsE h1)
      · exact False.elim (hsU h2)
    · exact hR
  obtain ⟨i1, hi1⟩ := hExtract a ha7 haNC.1 haNC.2
  obtain ⟨i2, hi2⟩ := hExtract b hb7 hbNC.1 hbNC.2
  have hiNe : i1 ≠ i2 := fun h => habNe (hi1.symm.trans ((congrArg coord h).trans hi2))
  rw [← hi1, ← hi2] at habOp
  rcases habOp with hU | hI
  · rcases lt_or_gt_of_ne hiNe with hlt | hgt
    · exact hFirstUnion n P L hEdge hInd xs i1 i2 hLenPos hLen63 hlt hU hStep hTin8
    · exact hFirstUnion n P L hEdge hInd xs i2 i1 hLenPos hLen63 hgt (hU.trans (Set.union_comm _ _)) hStep hTin8
  · rcases lt_or_gt_of_ne hiNe with hlt | hgt
    · exact hFirstInter n P L hEdge hInd xs i1 i2 hLenPos hLen63 hlt hI hStep hTin8
    · exact hFirstInter n P L hEdge hInd xs i2 i1 hLenPos hLen63 hgt (hI.trans (Set.inter_comm _ _)) hStep hTin8
