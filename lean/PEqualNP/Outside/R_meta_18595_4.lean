import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18595_4
    (hHasCard2 :
      ∀ (x1 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)),
        x1.WellFormed →
        x1.Computes (SimpleGraph.fromRel fun (x3 x4 : Fin (42 : ℕ)) => ↑x3 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x4 ∧ (↑x4 + (21 : ℕ) - ↑x3) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) →
        x1.outVars = ∅ →
        (∀ (x4 : Fin x1.size), Disjoint (x1.leftVars x4) (x1.rightVars x4)) →
        x1.size ≤ (20 : ℕ) →
        (∀ (u v : Fin (42 : ℕ)), (SimpleGraph.fromRel fun (x3 x4 : Fin (42 : ℕ)) => ↑x3 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x4 ∧ (↑x4 + (21 : ℕ) - ↑x3) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]).Adj u v → ∃ (j : Fin x1.size), (u ∈ x1.leftVars j ∧ v ∈ x1.rightVars j) ∨ (v ∈ x1.leftVars j ∧ u ∈ x1.rightVars j)) →
        have x6 : Finset (Fin (21 : ℕ)) := {(0 : Fin (21 : ℕ)), (5 : Fin (21 : ℕ)), (7 : Fin (21 : ℕ)), (17 : Fin (21 : ℕ)), (20 : Fin (21 : ℕ))};
        have x7 : Fin (21 : ℕ) → Fin (21 : ℕ) → Finset (Fin (42 : ℕ)) := fun (x7 x8 : Fin (21 : ℕ)) => {Fin.castAdd (21 : ℕ) x8, Fin.natAdd (21 : ℕ) (x8 + x7)};
        have x8 : Fin x1.size → Fin (21 : ℕ) → Fin (21 : ℕ) → Prop := fun (x8 : Fin x1.size) (x9 x10 : Fin (21 : ℕ)) => (∃ x11 ∈ x1.leftVars x8, x11 ∈ x7 x9 x10) ∧ ∃ x11 ∈ x1.rightVars x8, x11 ∈ x7 x9 x10;
        have x9 : Fin x1.size → Fin (21 : ℕ) → Fin (21 : ℕ) → Prop := fun (x9 : Fin x1.size) (x10 x11 : Fin (21 : ℕ)) => x8 x9 x10 x11 ∧ ∀ x12 < x9, ¬x8 x12 x10 x11;
        have x10 : Fin x1.size → Fin (21 : ℕ) → Prop := fun (x10 : Fin x1.size) (x11 : Fin (21 : ℕ)) => ∃ (x12 : Fin (21 : ℕ)) (x13 : Fin (21 : ℕ)), x12 ≠ x13 ∧ x9 x10 x11 x12 ∧ x9 x10 x11 x13;
        ∀ (x11 : Fin x1.size),
          (2 : ℕ) ≤ (x1.leftVars x11).card ∧ (2 : ℕ) ≤ (x1.rightVars x11).card →
          (x1.leftVars x11).card = (2 : ℕ) ∨ (x1.rightVars x11).card = (2 : ℕ) →
          {x12 : Fin (21 : ℕ) | x12 ∈ x6 ∧ x10 x11 x12}.ncard ≤ (2 : ℕ))
    (hBothGe3 :
      ∀ (x1 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)),
        x1.WellFormed →
        x1.Computes (SimpleGraph.fromRel fun (x3 x4 : Fin (42 : ℕ)) => ↑x3 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x4 ∧ (↑x4 + (21 : ℕ) - ↑x3) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) →
        x1.outVars = ∅ →
        (∀ (x4 : Fin x1.size), Disjoint (x1.leftVars x4) (x1.rightVars x4)) →
        x1.size ≤ (20 : ℕ) →
        (∀ (u v : Fin (42 : ℕ)), (SimpleGraph.fromRel fun (x3 x4 : Fin (42 : ℕ)) => ↑x3 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x4 ∧ (↑x4 + (21 : ℕ) - ↑x3) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]).Adj u v → ∃ (j : Fin x1.size), (u ∈ x1.leftVars j ∧ v ∈ x1.rightVars j) ∨ (v ∈ x1.leftVars j ∧ u ∈ x1.rightVars j)) →
        have x6 : Finset (Fin (21 : ℕ)) := {(0 : Fin (21 : ℕ)), (5 : Fin (21 : ℕ)), (7 : Fin (21 : ℕ)), (17 : Fin (21 : ℕ)), (20 : Fin (21 : ℕ))};
        have x7 : Fin (21 : ℕ) → Fin (21 : ℕ) → Finset (Fin (42 : ℕ)) := fun (x7 x8 : Fin (21 : ℕ)) => {Fin.castAdd (21 : ℕ) x8, Fin.natAdd (21 : ℕ) (x8 + x7)};
        have x8 : Fin x1.size → Fin (21 : ℕ) → Fin (21 : ℕ) → Prop := fun (x8 : Fin x1.size) (x9 x10 : Fin (21 : ℕ)) => (∃ x11 ∈ x1.leftVars x8, x11 ∈ x7 x9 x10) ∧ ∃ x11 ∈ x1.rightVars x8, x11 ∈ x7 x9 x10;
        have x9 : Fin x1.size → Fin (21 : ℕ) → Fin (21 : ℕ) → Prop := fun (x9 : Fin x1.size) (x10 x11 : Fin (21 : ℕ)) => x8 x9 x10 x11 ∧ ∀ x12 < x9, ¬x8 x12 x10 x11;
        have x10 : Fin x1.size → Fin (21 : ℕ) → Prop := fun (x10 : Fin x1.size) (x11 : Fin (21 : ℕ)) => ∃ (x12 : Fin (21 : ℕ)) (x13 : Fin (21 : ℕ)), x12 ≠ x13 ∧ x9 x10 x11 x12 ∧ x9 x10 x11 x13;
        ∀ (x11 : Fin x1.size),
          (3 : ℕ) ≤ (x1.leftVars x11).card ∧ (3 : ℕ) ≤ (x1.rightVars x11).card →
          {x12 : Fin (21 : ℕ) | x12 ∈ x6 ∧ x10 x11 x12}.ncard ≤ (2 : ℕ)) :
    ∀ (x1 : PEqualNP.AndCount.AndCountCircuit (42 : ℕ)),   x1.WellFormed →     x1.Computes (SimpleGraph.fromRel fun (x3 x4 : Fin (42 : ℕ)) => ↑x3 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x4 ∧ (↑x4 + (21 : ℕ) - ↑x3) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) →       (∀ (x4 : Fin x1.size), Disjoint (x1.leftVars x4) (x1.rightVars x4)) →         x1.size ≤ (20 : ℕ) →           have x6 : Finset (Fin (21 : ℕ)) := {(0 : Fin (21 : ℕ)), (5 : Fin (21 : ℕ)), (7 : Fin (21 : ℕ)), (17 : Fin (21 : ℕ)), (20 : Fin (21 : ℕ))};           have x7 : Fin (21 : ℕ) → Fin (21 : ℕ) → Finset (Fin (42 : ℕ)) := fun (x7 x8 : Fin (21 : ℕ)) => {Fin.castAdd (21 : ℕ) x8, Fin.natAdd (21 : ℕ) (x8 + x7)};           have x8 : Fin x1.size → Fin (21 : ℕ) → Fin (21 : ℕ) → Prop := fun (x8 : Fin x1.size) (x9 x10 : Fin (21 : ℕ)) => (∃ x11 ∈ x1.leftVars x8, x11 ∈ x7 x9 x10) ∧ ∃ x11 ∈ x1.rightVars x8, x11 ∈ x7 x9 x10;           have x9 : Fin x1.size → Fin (21 : ℕ) → Fin (21 : ℕ) → Prop := fun (x9 : Fin x1.size) (x10 x11 : Fin (21 : ℕ)) => x8 x9 x10 x11 ∧ ∀ x12 < x9, ¬x8 x12 x10 x11;           have x10 : Fin x1.size → Fin (21 : ℕ) → Prop := fun (x10 : Fin x1.size) (x11 : Fin (21 : ℕ)) => ∃ (x12 : Fin (21 : ℕ)) (x13 : Fin (21 : ℕ)), x12 ≠ x13 ∧ x9 x10 x11 x12 ∧ x9 x10 x11 x13;           ∀ (x11 : Fin x1.size), {x12 : Fin (21 : ℕ) | x12 ∈ x6 ∧ x10 x11 x12}.ncard ≤ (2 : ℕ) := by
  intro x1 hWF hComp hDisj hSz x6 x7 x8 x9 x10 x11
  let G : SimpleGraph (Fin (42 : ℕ)) :=
    SimpleGraph.fromRel fun (x3 x4 : Fin (42 : ℕ)) =>
      ↑x3 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x4 ∧ (↑x4 + (21 : ℕ) - ↑x3) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]
  have hOut : x1.outVars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hEval : x1.eval {v} = true := by
      change decide ((∃ w ∈ x1.outVars, w ∈ ({v} : Finset (Fin (42 : ℕ)))) ∨ ∃ j ∈ x1.outGates, x1.gateVal {v} j = true) = true
      exact decide_eq_true (Or.inl ⟨v, hv, Finset.mem_singleton_self v⟩)
    rcases (hComp {v}).mp hEval with ⟨a, ha, c, hc, hadj⟩
    have hav : a = v := Finset.mem_singleton.mp ha
    have hcv : c = v := Finset.mem_singleton.mp hc
    rw [hav, hcv] at hadj
    exact G.loopless.irrefl v hadj
  have hFuelMono : ∀ (U : Finset (Fin (42 : ℕ))) (d : ℕ) (i : Fin x1.size),
      x1.gateValFuel U d i = true → x1.gateValFuel U (d + (1 : ℕ)) i = true := by
    intro U d
    induction d with
    | zero =>
      intro i hi
      change false = true at hi
      exact Bool.noConfusion hi
    | succ d ih =>
      intro i hi
      change (decide ((∃ v ∈ x1.leftVars i, v ∈ U) ∨ ∃ j ∈ x1.leftGates i, j < i ∧ x1.gateValFuel U d j = true) &&
        decide ((∃ v ∈ x1.rightVars i, v ∈ U) ∨ ∃ j ∈ x1.rightGates i, j < i ∧ x1.gateValFuel U d j = true)) = true at hi
      change (decide ((∃ v ∈ x1.leftVars i, v ∈ U) ∨ ∃ j ∈ x1.leftGates i, j < i ∧ x1.gateValFuel U (d + (1 : ℕ)) j = true) &&
        decide ((∃ v ∈ x1.rightVars i, v ∈ U) ∨ ∃ j ∈ x1.rightGates i, j < i ∧ x1.gateValFuel U (d + (1 : ℕ)) j = true)) = true
      rcases Bool.and_eq_true_iff.mp hi with ⟨hL, hR⟩
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · rcases of_decide_eq_true hL with hv | ⟨j', hj', hlt, hjv⟩
        · exact decide_eq_true (Or.inl hv)
        · exact decide_eq_true (Or.inr ⟨j', hj', hlt, ih j' hjv⟩)
      · rcases of_decide_eq_true hR with hv | ⟨j', hj', hlt, hjv⟩
        · exact decide_eq_true (Or.inl hv)
        · exact decide_eq_true (Or.inr ⟨j', hj', hlt, ih j' hjv⟩)
  have hEdgeCover : ∀ (u v : Fin (42 : ℕ)), G.Adj u v →
      ∃ (j : Fin x1.size), (u ∈ x1.leftVars j ∧ v ∈ x1.rightVars j) ∨ (v ∈ x1.leftVars j ∧ u ∈ x1.rightVars j) := by
    intro u v huv
    let U : Finset (Fin (42 : ℕ)) := {u, v}
    have hEval : x1.eval U = true :=
      (hComp U).mpr ⟨u, Finset.mem_insert_self u {v}, v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v), huv⟩
    change decide ((∃ w ∈ x1.outVars, w ∈ U) ∨ ∃ j ∈ x1.outGates, x1.gateVal U j = true) = true at hEval
    have hSomeGate : ∃ (k : ℕ), ∃ (hk : k < x1.size), x1.gateVal U ⟨k, hk⟩ = true := by
      rcases of_decide_eq_true hEval with ⟨w, hw, _⟩ | ⟨j0, _, hj0⟩
      · rw [hOut] at hw
        exact False.elim (Finset.notMem_empty w hw)
      · exact ⟨j0.val, j0.isLt, hj0⟩
    classical
    let k0 : ℕ := Nat.find hSomeGate
    have hk0Spec : ∃ (hk : k0 < x1.size), x1.gateVal U ⟨k0, hk⟩ = true := Nat.find_spec hSomeGate
    rcases hk0Spec with ⟨hk0Lt, hk0True⟩
    let j : Fin x1.size := ⟨k0, hk0Lt⟩
    let d : ℕ := x1.size - (1 : ℕ)
    have hdEq : x1.size = d + (1 : ℕ) := by dsimp only [d]; omega
    have hjFuel : x1.gateValFuel U (d + (1 : ℕ)) j = true := by
      have htmp : x1.gateValFuel U x1.size j = true := hk0True
      rw [hdEq] at htmp
      exact htmp
    change (decide ((∃ w ∈ x1.leftVars j, w ∈ U) ∨ ∃ j' ∈ x1.leftGates j, j' < j ∧ x1.gateValFuel U d j' = true) &&
      decide ((∃ w ∈ x1.rightVars j, w ∈ U) ∨ ∃ j' ∈ x1.rightGates j, j' < j ∧ x1.gateValFuel U d j' = true)) = true at hjFuel
    rcases Bool.and_eq_true_iff.mp hjFuel with ⟨hL, hR⟩
    have hLeftVar : ∃ w ∈ x1.leftVars j, w ∈ U := by
      rcases of_decide_eq_true hL with hw | ⟨j', _, hlt, hj'd⟩
      · exact hw
      · have hj's : x1.gateValFuel U (d + (1 : ℕ)) j' = true := hFuelMono U d j' hj'd
        have hj'Val : x1.gateVal U j' = true := by
          change x1.gateValFuel U x1.size j' = true
          rw [hdEq]
          exact hj's
        exact False.elim (Nat.find_min hSomeGate hlt ⟨j'.isLt, hj'Val⟩)
    have hRightVar : ∃ w ∈ x1.rightVars j, w ∈ U := by
      rcases of_decide_eq_true hR with hw | ⟨j', _, hlt, hj'd⟩
      · exact hw
      · have hj's : x1.gateValFuel U (d + (1 : ℕ)) j' = true := hFuelMono U d j' hj'd
        have hj'Val : x1.gateVal U j' = true := by
          change x1.gateValFuel U x1.size j' = true
          rw [hdEq]
          exact hj's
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
  have hDisjPair : ∀ (d a b : Fin (21 : ℕ)) (u1 u2 : Fin (42 : ℕ)),
      a ≠ b → u1 ∈ x7 d a → u2 ∈ x7 d b → u1 ≠ u2 := by
    intro d a b u1 u2 hab hu1 hu2 heq
    rcases Finset.mem_insert.mp hu1 with h1c | h1n
    · rcases Finset.mem_insert.mp hu2 with h2c | h2n
      · have hval : a.val = b.val := congrArg (Fin.val : Fin (42 : ℕ) → ℕ) (h1c.symm.trans (heq.trans h2c))
        exact hab (Fin.ext hval)
      · have h2n' : u2 = Fin.natAdd (21 : ℕ) (b + d) := Finset.mem_singleton.mp h2n
        have hval : a.val = (21 : ℕ) + (b + d).val := congrArg (Fin.val : Fin (42 : ℕ) → ℕ) (h1c.symm.trans (heq.trans h2n'))
        have halt : a.val < (21 : ℕ) := a.isLt
        omega
    · have h1n' : u1 = Fin.natAdd (21 : ℕ) (a + d) := Finset.mem_singleton.mp h1n
      rcases Finset.mem_insert.mp hu2 with h2c | h2n
      · have hval : (21 : ℕ) + (a + d).val = b.val := congrArg (Fin.val : Fin (42 : ℕ) → ℕ) (h1n'.symm.trans (heq.trans h2c))
        have hblt : b.val < (21 : ℕ) := b.isLt
        omega
      · have h2n' : u2 = Fin.natAdd (21 : ℕ) (b + d) := Finset.mem_singleton.mp h2n
        have hval : (21 : ℕ) + (a + d).val = (21 : ℕ) + (b + d).val :=
          congrArg (Fin.val : Fin (42 : ℕ) → ℕ) (h1n'.symm.trans (heq.trans h2n'))
        have hadEq : a + d = b + d := Fin.ext (by omega)
        exact hab (add_right_cancel hadEq)
  by_cases hGe2 : (2 : ℕ) ≤ (x1.leftVars x11).card ∧ (2 : ℕ) ≤ (x1.rightVars x11).card
  · by_cases hEq2 : (x1.leftVars x11).card = (2 : ℕ) ∨ (x1.rightVars x11).card = (2 : ℕ)
    · exact hHasCard2 x1 hWF hComp hOut hDisj hSz hEdgeCover x11 hGe2 hEq2
    · have hGe3 : (3 : ℕ) ≤ (x1.leftVars x11).card ∧ (3 : ℕ) ≤ (x1.rightVars x11).card := by
        have hLne : (x1.leftVars x11).card ≠ (2 : ℕ) := fun h => hEq2 (Or.inl h)
        have hRne : (x1.rightVars x11).card ≠ (2 : ℕ) := fun h => hEq2 (Or.inr h)
        exact ⟨by omega, by omega⟩
      exact hBothGe3 x1 hWF hComp hOut hDisj hSz hEdgeCover x11 hGe3
  · have hEmpty : {x12 : Fin (21 : ℕ) | x12 ∈ x6 ∧ x10 x11 x12} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      rcases hd.2 with ⟨a, b, hab, h9a, h9b⟩
      rcases h9a.1 with ⟨⟨u1, hu1L, hu1a⟩, ⟨v1, hv1R, hv1a⟩⟩
      rcases h9b.1 with ⟨⟨u2, hu2L, hu2b⟩, ⟨v2, hv2R, hv2b⟩⟩
      have huNe : u1 ≠ u2 := hDisjPair d a b u1 u2 hab hu1a hu2b
      have hvNe : v1 ≠ v2 := hDisjPair d a b v1 v2 hab hv1a hv2b
      have hLge2 : (2 : ℕ) ≤ (x1.leftVars x11).card := by
        have hsub : ({u1, u2} : Finset (Fin (42 : ℕ))) ⊆ x1.leftVars x11 := by
          intro w hw
          rcases Finset.mem_insert.mp hw with h1 | h2
          · exact h1 ▸ hu1L
          · exact (Finset.mem_singleton.mp h2) ▸ hu2L
        have hcp : ({u1, u2} : Finset (Fin (42 : ℕ))).card = (2 : ℕ) := Finset.card_pair huNe
        rw [← hcp]
        exact Finset.card_le_card hsub
      have hRge2 : (2 : ℕ) ≤ (x1.rightVars x11).card := by
        have hsub : ({v1, v2} : Finset (Fin (42 : ℕ))) ⊆ x1.rightVars x11 := by
          intro w hw
          rcases Finset.mem_insert.mp hw with h1 | h2
          · exact h1 ▸ hv1R
          · exact (Finset.mem_singleton.mp h2) ▸ hv2R
        have hcp : ({v1, v2} : Finset (Fin (42 : ℕ))).card = (2 : ℕ) := Finset.card_pair hvNe
        rw [← hcp]
        exact Finset.card_le_card hsub
      exact hGe2 ⟨hLge2, hRge2⟩
    rw [hEmpty, Set.ncard_empty]
    exact Nat.zero_le (2 : ℕ)
