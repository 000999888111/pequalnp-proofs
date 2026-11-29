import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_18757_3
    (hOutAnd :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate),
        (42 : ℕ) ≤ x1.output →
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (2 : ℕ) ≤ x1.size ∧ x1.size ≤ (124 : ℕ) →
        PEqualNP.ReadTwo.isAnd x1 (x1.output - (42 : ℕ)) →
        (∀ (x5 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x5) = Bool.true ↔ ∃ (x6 : Fin (42 : ℕ)) (x7 : Fin (42 : ℕ)), (↑x6 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x7 ∧ (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x5 x6 = Bool.true ∧ x5 x7 = Bool.true) →
        x1.gates[x6]? = Option.some x7 →
        x7.op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (42 : ℕ) + x6 ≠ x1.output →
        (x1.wires (List.ofFn fun (x8 : Fin (42 : ℕ)) => Decidable.decide (x8 = (0 : Fin (42 : ℕ)) ∨ x8 = (1 : Fin (42 : ℕ))))).getD ((42 : ℕ) + x6) Bool.false = Bool.true →
        False)
    (hOutOr :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate),
        (42 : ℕ) ≤ x1.output →
        PEqualNP.MetaComplexity.Monotone2 x1 →
        (2 : ℕ) ≤ x1.size ∧ x1.size ≤ (124 : ℕ) →
        PEqualNP.ReadTwo.isOr x1 (x1.output - (42 : ℕ)) →
        (∀ (x5 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x5) = Bool.true ↔ ∃ (x6 : Fin (42 : ℕ)) (x7 : Fin (42 : ℕ)), (↑x6 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x7 ∧ (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x5 x6 = Bool.true ∧ x5 x7 = Bool.true) →
        x1.gates[x6]? = Option.some x7 →
        x7.op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (42 : ℕ) + x6 ≠ x1.output →
        (x1.wires (List.ofFn fun (x8 : Fin (42 : ℕ)) => Decidable.decide (x8 = (0 : Fin (42 : ℕ)) ∨ x8 = (1 : Fin (42 : ℕ))))).getD ((42 : ℕ) + x6) Bool.false = Bool.true →
        False) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit), (42 : ℕ) ≤ x1.output → PEqualNP.MetaComplexity.Monotone2 x1 → x1.size ≤ (124 : ℕ) → (∀ (x5 : Fin (42 : ℕ) → Bool), x1.eval (List.ofFn x5) = Bool.true ↔ ∃ (x6 : Fin (42 : ℕ)) (x7 : Fin (42 : ℕ)), (↑x6 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x7 ∧ (↑x7 + (21 : ℕ) - ↑x6) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]) ∧ x5 x6 = Bool.true ∧ x5 x7 = Bool.true) → ¬∃ (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x6]? = Option.some x7 ∧ x7.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ (x1.wires (List.ofFn fun (x8 : Fin (42 : ℕ)) => Decidable.decide (x8 = (0 : Fin (42 : ℕ)) ∨ x8 = (1 : Fin (42 : ℕ))))).getD ((42 : ℕ) + x6) Bool.false = Bool.true := by
  intro C hOutGe hMono hSz hSpec hEx
  rcases hEx with ⟨g, gt, hget, hop, hfire⟩
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun ws x => ws ++ [x.op.eval (x.inputs.map fun i => ws.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
      (gs.foldl step s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; simp
    | append_singleton gs x ih =>
      intro s
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step, List.length_append, List.length_singleton]
      rw [ih s]
      omega
  have hTrue : C.eval (List.ofFn (fun (_ : Fin (42 : ℕ)) => true)) = true :=
    (hSpec (fun _ => true)).mpr ⟨(0 : Fin (42 : ℕ)), (21 : Fin (42 : ℕ)), by decide, rfl, rfl⟩
  have hOutLt : C.output < (42 : ℕ) + C.size := by
    by_contra hge
    have hge : (42 : ℕ) + C.size ≤ C.output := Nat.le_of_not_lt hge
    have hev : (C.gates.foldl step (List.ofFn (fun (_ : Fin (42 : ℕ)) => true))).getD C.output false = true := hTrue
    have hl : (C.gates.foldl step (List.ofFn (fun (_ : Fin (42 : ℕ)) => true))).length = (42 : ℕ) + C.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (C.gates.foldl step (List.ofFn (fun (_ : Fin (42 : ℕ)) => true))).getD C.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  let f01 : Fin (42 : ℕ) → Bool := fun i => decide (i = (0 : Fin (42 : ℕ)) ∨ i = (1 : Fin (42 : ℕ)))
  have hF01False : C.eval (List.ofFn f01) = false := by
    cases h : C.eval (List.ofFn f01)
    · rfl
    · rcases (hSpec f01).mp h with ⟨p, l, hinc, _, hl⟩
      have hlo : l = (0 : Fin (42 : ℕ)) ∨ l = (1 : Fin (42 : ℕ)) := of_decide_eq_true hl
      rcases hlo with rfl | rfl
      · exact False.elim (by exact (by decide : ¬((21 : ℕ) ≤ (↑(0 : Fin (42 : ℕ)) : ℕ))) hinc.2.1)
      · exact False.elim (by exact (by decide : ¬((21 : ℕ) ≤ (↑(1 : Fin (42 : ℕ)) : ℕ))) hinc.2.1)
  have hNeOut : (42 : ℕ) + g ≠ C.output := by
    intro heq
    have hfire' : (C.wires (List.ofFn f01)).getD C.output false = true := by
      rw [← heq]
      exact hfire
    change C.eval (List.ofFn f01) = true at hfire'
    rw [hF01False] at hfire'
    exact Bool.noConfusion hfire'
  have hgLt : g < C.gates.length := by
    rcases Nat.lt_or_ge g C.gates.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hget
      exact False.elim (Option.some_ne_none gt hget.symm)
  have hkLt : C.output - (42 : ℕ) < C.gates.length := by
    change C.output < (42 : ℕ) + C.gates.length at hOutLt
    omega
  have hGe2 : (2 : ℕ) ≤ C.size := by
    change (2 : ℕ) ≤ C.gates.length
    omega
  have hgaOut : PEqualNP.MetaComplexity.NestedCover.gateAt C (C.output - (42 : ℕ)) = C.gates[C.output - (42 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases (hMono (C.gates[C.output - (42 : ℕ)]'hkLt) (List.getElem_mem hkLt)).1 with hAnd | hOr
  · exact hOutAnd C g gt hOutGe hMono ⟨hGe2, hSz⟩ ⟨hkLt, by rw [hgaOut]; exact hAnd⟩ hSpec hget hop hNeOut hfire
  · exact hOutOr C g gt hOutGe hMono ⟨hGe2, hSz⟩ ⟨hkLt, by rw [hgaOut]; exact hOr⟩ hSpec hget hop hNeOut hfire
