import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_692 : ∀ (n r : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (Q : Finset ℕ), (∀ g ∈ C.gates, g.inputs.length = 2) → (∀ j ∈ Q, j < C.size) → (∀ j ∈ Q, j ≠ r → ∃ j' ∈ Q, j < j' ∧ ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[j']? = some g ∧ n + j ∈ g.inputs) → ∑ j ∈ Q, ((C.gates[j]?).map (fun g : PEqualNP.CircuitLowerBounds.Gate => (g.inputs.filter (fun w => decide (w ∉ Q.image (fun j' => n + j')))).length)).getD 0 ≤ Q.card + 1 := by
  intro n r C Q htwo hvalid hreads
  let wires := Q.image (n + ·)
  let inputs (j : ℕ) := ((C.gates[j]?).map (fun g => g.inputs)).getD []
  let inner (j : ℕ) := (inputs j).filter (fun w => decide (w ∈ wires))
  let outer (j : ℕ) := (inputs j).filter (fun w => decide (w ∉ wires))
  have hsplit : ∀ j ∈ Q, (inner j).length + (outer j).length = 2 := by
    intro j hj
    have hlt : j < C.gates.length := hvalid j hj
    have hlen : (inputs j).length = 2 := by
      simp only [inputs, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      exact htwo _ (List.getElem_mem _)
    rw [← hlen]
    simpa [inner, outer] using
      (List.length_eq_length_filter_add (l := inputs j) (fun w => decide (w ∈ wires))).symm
  have hsub : (Q.erase r).image (n + ·) ⊆ Q.biUnion (fun j => (inner j).toFinset) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hne, hjQ⟩ := Finset.mem_erase.mp hj
    obtain ⟨j', hj'Q, _, g, hg, hmem⟩ := hreads j hjQ hne
    apply Finset.mem_biUnion.mpr
    refine ⟨j', hj'Q, ?_⟩
    simp only [inner, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨by simpa [inputs, hg] using hmem, Finset.mem_image.mpr ⟨j, hjQ, rfl⟩⟩
  have hcard : (Q.erase r).card ≤ ∑ j ∈ Q, (inner j).length := by
    calc
      (Q.erase r).card = ((Q.erase r).image (n + ·)).card := by
        symm
        apply Finset.card_image_of_injective
        intro a b hab
        exact Nat.add_left_cancel hab
      _ ≤ (Q.biUnion (fun j => (inner j).toFinset)).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Q, (inner j).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Q, (inner j).length :=
        Finset.sum_le_sum (fun j _ => List.toFinset_card_le (inner j))
  have herase : Q.card ≤ (Q.erase r).card + 1 := by
    by_cases hr : r ∈ Q
    · rw [Finset.card_erase_of_mem hr]
      omega
    · simp [Finset.erase_eq_of_notMem hr]
  have hsum : (∑ j ∈ Q, (inner j).length) + (∑ j ∈ Q, (outer j).length) = Q.card * 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit]
    simp
  have hout : ∀ j ∈ Q,
      ((C.gates[j]?).map (fun g => (g.inputs.filter (fun w => decide (w ∉ wires))).length)).getD 0
        = (outer j).length := by
    intro j hj
    have hlt : j < C.gates.length := hvalid j hj
    simp [outer, inputs, List.getElem?_eq_getElem hlt]
  change (∑ j ∈ Q, ((C.gates[j]?).map
    (fun g => (g.inputs.filter (fun w => decide (w ∉ wires))).length)).getD 0) ≤ Q.card + 1
  rw [Finset.sum_congr rfl hout]
  omega
