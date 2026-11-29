import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_8526_3
    (hOtherSmall :
      have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
      ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)) (g : Fin x2.size) (b : Bool) (u v : Fin (42 : ℕ)),
        x2.WellFormed →
        x2.Computes x1 →
        x2.outVars = ∅ →
        (∀ (a b' : Fin (42 : ℕ)), x1.Adj a b' → ∃ (j : Fin x2.size), (a ∈ x2.leftVars j ∧ b' ∈ x2.rightVars j) ∨ (b' ∈ x2.leftVars j ∧ a ∈ x2.rightVars j)) →
        (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) →
        (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) →
        x2.size = (20 : ℕ) →
        (∀ (x9 : Fin (42 : ℕ)), {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (4 : ℕ)) →
        (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 → {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨ x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (6 : ℕ)) →
        ↑u < (21 : ℕ) →
        (21 : ℕ) ≤ ↑v →
        ¬x1.Adj u v →
        (if b = Bool.true then x2.leftVars g else x2.rightVars g) = {u, v} →
        (if b = Bool.true then x2.rightVars g else x2.leftVars g).card ≤ (2 : ℕ) →
        False)
    (hOtherLarge :
      have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
      ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)) (g : Fin x2.size) (b : Bool) (u v : Fin (42 : ℕ)),
        x2.WellFormed →
        x2.Computes x1 →
        x2.outVars = ∅ →
        (∀ (a b' : Fin (42 : ℕ)), x1.Adj a b' → ∃ (j : Fin x2.size), (a ∈ x2.leftVars j ∧ b' ∈ x2.rightVars j) ∨ (b' ∈ x2.leftVars j ∧ a ∈ x2.rightVars j)) →
        (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) →
        (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) →
        x2.size = (20 : ℕ) →
        (∀ (x9 : Fin (42 : ℕ)), {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (4 : ℕ)) →
        (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 → {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨ x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (6 : ℕ)) →
        ↑u < (21 : ℕ) →
        (21 : ℕ) ≤ ↑v →
        ¬x1.Adj u v →
        (if b = Bool.true then x2.leftVars g else x2.rightVars g) = {u, v} →
        (3 : ℕ) ≤ (if b = Bool.true then x2.rightVars g else x2.leftVars g).card →
        False) :
    have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)), x2.WellFormed → x2.Computes x1 → x2.outVars = ∅ → (∀ (x6 : Fin x2.size) (x7 : Fin (42 : ℕ)), x2.gateVal {x7} x6 = Bool.false) → (∀ (x7 : Fin x2.size), Disjoint (x2.leftVars x7) (x2.rightVars x7)) → x2.size = (20 : ℕ) → (∀ (x9 : Fin (42 : ℕ)), {x10 : Fin x2.size | x9 ∈ x2.leftVars x10 ∨ x9 ∈ x2.rightVars x10}.ncard ≤ (4 : ℕ)) → (∀ (x10 x11 : Fin (42 : ℕ)), ↑x10 < (21 : ℕ) → (21 : ℕ) ≤ ↑x11 → ¬x1.Adj x10 x11 → {x15 : Fin x2.size | x10 ∈ x2.leftVars x15 ∨ x10 ∈ x2.rightVars x15 ∨ x11 ∈ x2.leftVars x15 ∨ x11 ∈ x2.rightVars x15}.ncard ≤ (6 : ℕ)) → (∃ (x11 : Fin x2.size × Bool) (x12 : Fin (42 : ℕ)) (x13 : Fin (42 : ℕ)), ↑x12 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x13 ∧ ¬x1.Adj x12 x13 ∧ (if x11.2 = Bool.true then x2.leftVars x11.1 else x2.rightVars x11.1) = {x12, x13}) → False := by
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
  have hEdgeCover : ∀ (a b' : Fin (42 : ℕ)), x1.Adj a b' →
      ∃ (j : Fin x2.size), (a ∈ x2.leftVars j ∧ b' ∈ x2.rightVars j) ∨ (b' ∈ x2.leftVars j ∧ a ∈ x2.rightVars j) := by
    intro a b' hab
    let U : Finset (Fin (42 : ℕ)) := {a, b'}
    have hEval : x2.eval U = true := (hComp U).mpr ⟨a, Finset.mem_insert_self a {b'}, b', Finset.mem_insert_of_mem (Finset.mem_singleton_self b'), hab⟩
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
    rcases Finset.mem_insert.mp hw1U with h1a | h1b
    · rcases Finset.mem_insert.mp hw2U with h2a | h2b
      · exact False.elim (hw12 (h1a.trans h2a.symm))
      · have h2b' : w2 = b' := Finset.mem_singleton.mp h2b
        exact ⟨j, Or.inl ⟨h1a ▸ hw1L, h2b' ▸ hw2R⟩⟩
    · have h1b' : w1 = b' := Finset.mem_singleton.mp h1b
      rcases Finset.mem_insert.mp hw2U with h2a | h2b
      · exact ⟨j, Or.inr ⟨h1b' ▸ hw1L, h2a ▸ hw2R⟩⟩
      · have h2b' : w2 = b' := Finset.mem_singleton.mp h2b
        exact False.elim (hw12 (h1b'.trans h2b'.symm))
  rcases hEx with ⟨⟨g, b⟩, u, v, hu, hv, hna, heq⟩
  by_cases hSmall : (if b = Bool.true then x2.rightVars g else x2.leftVars g).card ≤ (2 : ℕ)
  · exact hOtherSmall x2 g b u v hWF hComp hOut hEdgeCover hSing hDisj hSz hDeg hPair hu hv hna heq hSmall
  · exact hOtherLarge x2 g b u v hWF hComp hOut hEdgeCover hSing hDisj hSz hDeg hPair hu hv hna heq (by omega)
