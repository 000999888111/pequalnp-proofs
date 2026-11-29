import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8528_4
    (hSameGate :
      have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
      ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)) (x11 : Finset (Fin x2.size × Bool)),
        x2.WellFormed →
        x2.Computes x1 →
        x2.outVars = ∅ →
        (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) →
        (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) →
        x2.size = (20 : ℕ) →
        (∀ (x9 : Fin (42 : ℕ)), {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (4 : ℕ)) →
        (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 → {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨ x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (6 : ℕ)) →
        (∀ (u v : Fin (42 : ℕ)), x1.Adj u v → ∃ (j : Fin x2.size), (u ∈ x2.leftVars j ∧ v ∈ x2.rightVars j) ∨ (v ∈ x2.leftVars j ∧ u ∈ x2.rightVars j)) →
        (4 : ℕ) ≤ x11.card →
        (∀ x12 ∈ x11, ∃ (x14 : Fin (42 : ℕ)) (x15 : Fin (42 : ℕ)), x1.Adj x14 x15 ∧ (if x12.2 = Bool.true then x2.leftVars x12.1 else x2.rightVars x12.1) = {x14, x15}) →
        (∀ x12 ∈ x11, ∀ x14 ∈ x11, x12 ≠ x14 → Disjoint (if x12.2 = Bool.true then x2.leftVars x12.1 else x2.rightVars x12.1) (if x14.2 = Bool.true then x2.leftVars x14.1 else x2.rightVars x14.1)) →
        (∃ (g : Fin x2.size), (g, Bool.true) ∈ x11 ∧ (g, Bool.false) ∈ x11) →
        False)
    (hDistGates :
      have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
      ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)) (x11 : Finset (Fin x2.size × Bool)),
        x2.WellFormed →
        x2.Computes x1 →
        x2.outVars = ∅ →
        (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) →
        (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) →
        x2.size = (20 : ℕ) →
        (∀ (x9 : Fin (42 : ℕ)), {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (4 : ℕ)) →
        (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 → {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨ x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (6 : ℕ)) →
        (∀ (u v : Fin (42 : ℕ)), x1.Adj u v → ∃ (j : Fin x2.size), (u ∈ x2.leftVars j ∧ v ∈ x2.rightVars j) ∨ (v ∈ x2.leftVars j ∧ u ∈ x2.rightVars j)) →
        (4 : ℕ) ≤ x11.card →
        (∀ x12 ∈ x11, ∃ (x14 : Fin (42 : ℕ)) (x15 : Fin (42 : ℕ)), x1.Adj x14 x15 ∧ (if x12.2 = Bool.true then x2.leftVars x12.1 else x2.rightVars x12.1) = {x14, x15}) →
        (∀ x12 ∈ x11, ∀ x14 ∈ x11, x12 ≠ x14 → Disjoint (if x12.2 = Bool.true then x2.leftVars x12.1 else x2.rightVars x12.1) (if x14.2 = Bool.true then x2.leftVars x14.1 else x2.rightVars x14.1)) →
        (∀ a ∈ x11, ∀ b ∈ x11, a ≠ b → a.1 ≠ b.1) →
        False) :
    have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)), x2.WellFormed → x2.Computes x1 → x2.outVars = ∅ → (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) → (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) → x2.size = (20 : ℕ) → (∀ (x9 : Fin (42 : ℕ)), {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (4 : ℕ)) → (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 → {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨ x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (6 : ℕ)) → (∃ (x11 : Finset (Fin x2.size × Bool)), (4 : ℕ) ≤ x11.card ∧ (∀ x12 ∈ x11, ∃ (x14 : Fin (42 : ℕ)) (x15 : Fin (42 : ℕ)), x1.Adj x14 x15 ∧ (if x12.2 = Bool.true then x2.leftVars x12.1 else x2.rightVars x12.1) = {x14, x15}) ∧ ∀ x12 ∈ x11, ∀ x14 ∈ x11, x12 ≠ x14 → Disjoint (if x12.2 = Bool.true then x2.leftVars x12.1 else x2.rightVars x12.1) (if x14.2 = Bool.true then x2.leftVars x14.1 else x2.rightVars x14.1)) → False := by
  intro x1 x2 hWF hComp hOut hSing hDisj hSz hDeg hPair hEx
  have hFuelMono : ∀ (U : Finset (Fin (42 : ℕ))) (d : ℕ) (i : Fin x2.size),
      x2.gateValFuel U d i = true → x2.gateValFuel U (d + (1 : ℕ)) i = true := by
    intro U d
    induction d with
    | zero =>
      intro i hi
      change false = true at hi
      exact Bool.noConfusion hi
    | succ d ih =>
      intro i hi
      change (decide ((∃ v ∈ x2.leftVars i, v ∈ U) ∨ ∃ j ∈ x2.leftGates i, j < i ∧ x2.gateValFuel U d j = true) &&
        decide ((∃ v ∈ x2.rightVars i, v ∈ U) ∨ ∃ j ∈ x2.rightGates i, j < i ∧ x2.gateValFuel U d j = true)) = true at hi
      change (decide ((∃ v ∈ x2.leftVars i, v ∈ U) ∨ ∃ j ∈ x2.leftGates i, j < i ∧ x2.gateValFuel U (d + (1 : ℕ)) j = true) &&
        decide ((∃ v ∈ x2.rightVars i, v ∈ U) ∨ ∃ j ∈ x2.rightGates i, j < i ∧ x2.gateValFuel U (d + (1 : ℕ)) j = true)) = true
      rcases Bool.and_eq_true_iff.mp hi with ⟨hL, hR⟩
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · rcases of_decide_eq_true hL with hv | ⟨j', hj', hlt, hjv⟩
        · exact decide_eq_true (Or.inl hv)
        · exact decide_eq_true (Or.inr ⟨j', hj', hlt, ih j' hjv⟩)
      · rcases of_decide_eq_true hR with hv | ⟨j', hj', hlt, hjv⟩
        · exact decide_eq_true (Or.inl hv)
        · exact decide_eq_true (Or.inr ⟨j', hj', hlt, ih j' hjv⟩)
  have hEdgeCover : ∀ (u v : Fin (42 : ℕ)), x1.Adj u v →
      ∃ (j : Fin x2.size), (u ∈ x2.leftVars j ∧ v ∈ x2.rightVars j) ∨ (v ∈ x2.leftVars j ∧ u ∈ x2.rightVars j) := by
    intro u v huv
    let U : Finset (Fin (42 : ℕ)) := {u, v}
    have hEval : x2.eval U = true := (hComp U).mpr ⟨u, Finset.mem_insert_self u {v}, v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v), huv⟩
    change decide ((∃ w ∈ x2.outVars, w ∈ U) ∨ ∃ j ∈ x2.outGates, x2.gateVal U j = true) = true at hEval
    have hSomeGate : ∃ (k : ℕ), ∃ (hk : k < x2.size), x2.gateVal U ⟨k, hk⟩ = true := by
      rcases of_decide_eq_true hEval with ⟨w, hw, _⟩ | ⟨j0, _, hj0⟩
      · rw [hOut] at hw
        exact False.elim (Finset.notMem_empty w hw)
      · exact ⟨j0.val, j0.isLt, hj0⟩
    classical
    let k0 : ℕ := Nat.find hSomeGate
    have hk0Spec : ∃ (hk : k0 < x2.size), x2.gateVal U ⟨k0, hk⟩ = true := Nat.find_spec hSomeGate
    rcases hk0Spec with ⟨hk0Lt, hk0True⟩
    let j : Fin x2.size := ⟨k0, hk0Lt⟩
    have hjFuel : x2.gateValFuel U ((19 : ℕ) + (1 : ℕ)) j = true := by
      have htmp : x2.gateValFuel U x2.size j = true := hk0True
      rw [hSz] at htmp
      exact htmp
    change (decide ((∃ w ∈ x2.leftVars j, w ∈ U) ∨ ∃ j' ∈ x2.leftGates j, j' < j ∧ x2.gateValFuel U (19 : ℕ) j' = true) &&
      decide ((∃ w ∈ x2.rightVars j, w ∈ U) ∨ ∃ j' ∈ x2.rightGates j, j' < j ∧ x2.gateValFuel U (19 : ℕ) j' = true)) = true at hjFuel
    rcases Bool.and_eq_true_iff.mp hjFuel with ⟨hL, hR⟩
    have hLeftVar : ∃ w ∈ x2.leftVars j, w ∈ U := by
      rcases of_decide_eq_true hL with hw | ⟨j', _, hlt, hj'19⟩
      · exact hw
      · have hj'20 : x2.gateValFuel U ((19 : ℕ) + (1 : ℕ)) j' = true := hFuelMono U (19 : ℕ) j' hj'19
        have hj'Val : x2.gateVal U j' = true := by
          change x2.gateValFuel U x2.size j' = true
          rw [hSz]
          exact hj'20
        exact False.elim (Nat.find_min hSomeGate hlt ⟨j'.isLt, hj'Val⟩)
    have hRightVar : ∃ w ∈ x2.rightVars j, w ∈ U := by
      rcases of_decide_eq_true hR with hw | ⟨j', _, hlt, hj'19⟩
      · exact hw
      · have hj'20 : x2.gateValFuel U ((19 : ℕ) + (1 : ℕ)) j' = true := hFuelMono U (19 : ℕ) j' hj'19
        have hj'Val : x2.gateVal U j' = true := by
          change x2.gateValFuel U x2.size j' = true
          rw [hSz]
          exact hj'20
        exact False.elim (Nat.find_min hSomeGate hlt ⟨j'.isLt, hj'Val⟩)
    rcases hLeftVar with ⟨w1, hw1L, hw1U⟩
    rcases hRightVar with ⟨w2, hw2R, hw2U⟩
    have hw12 : w1 ≠ w2 := fun heq => Finset.disjoint_left.mp (hDisj j) hw1L (heq ▸ hw2R)
    rcases Finset.mem_insert.mp hw1U with h1u | h1v
    · rcases Finset.mem_insert.mp hw2U with h2u | h2v
      · exact False.elim (hw12 (h1u.trans h2u.symm))
      · have h2v' : w2 = v := Finset.mem_singleton.mp h2v
        exact ⟨j, Or.inl ⟨h1u ▸ hw1L, h2v' ▸ hw2R⟩⟩
    · have h1v' : w1 = v := Finset.mem_singleton.mp h1v
      rcases Finset.mem_insert.mp hw2U with h2u | h2v
      · exact ⟨j, Or.inr ⟨h1v' ▸ hw1L, h2u ▸ hw2R⟩⟩
      · have h2v' : w2 = v := Finset.mem_singleton.mp h2v
        exact False.elim (hw12 (h1v'.trans h2v'.symm))
  rcases hEx with ⟨x11, hCard, hEdges, hPairDisj⟩
  by_cases hSame : ∃ (g : Fin x2.size), (g, Bool.true) ∈ x11 ∧ (g, Bool.false) ∈ x11
  · exact hSameGate x2 x11 hWF hComp hOut hSing hDisj hSz hDeg hPair hEdgeCover hCard hEdges hPairDisj hSame
  · refine hDistGates x2 x11 hWF hComp hOut hSing hDisj hSz hDeg hPair hEdgeCover hCard hEdges hPairDisj ?_
    intro a ha b hb hab hEq1
    cases ha2 : a.2
    · cases hb2 : b.2
      · exact hab (Prod.ext hEq1 (ha2.trans hb2.symm))
      · have haF : (a.1, Bool.false) ∈ x11 := by
          have : (a.1, Bool.false) = a := Prod.ext rfl ha2.symm
          rw [this]; exact ha
        have hbT : (a.1, Bool.true) ∈ x11 := by
          have : (a.1, Bool.true) = b := Prod.ext hEq1 hb2.symm
          rw [this]; exact hb
        exact hSame ⟨a.1, hbT, haF⟩
    · cases hb2 : b.2
      · have haT : (a.1, Bool.true) ∈ x11 := by
          have : (a.1, Bool.true) = a := Prod.ext rfl ha2.symm
          rw [this]; exact ha
        have hbF : (a.1, Bool.false) ∈ x11 := by
          have : (a.1, Bool.false) = b := Prod.ext hEq1 hb2.symm
          rw [this]; exact hb
        exact hSame ⟨a.1, haT, hbF⟩
      · exact hab (Prod.ext hEq1 (ha2.trans hb2.symm))
