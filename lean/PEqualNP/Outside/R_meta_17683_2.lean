import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17683_2
    (hX2And :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →
        (26 : ℕ) ≤ x2 ∧ x2 < (26 : ℕ) + x1.size →
        (26 : ℕ) ≤ x3 ∧ x3 < (26 : ℕ) + x1.size →
        x2 ≠ x3 →
        PEqualNP.ReadTwo.isAnd x1 (x2 - (26 : ℕ)) →
        have x8 : ℕ → Finset (Fin (13 : ℕ)) → Bool := fun (x8 : ℕ) (x9 : Finset (Fin (13 : ℕ))) => PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput x9 (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x9)) x8;
        have x9 : ℕ → Finset (Fin (13 : ℕ) × Fin (13 : ℕ)) := fun (x9 : ℕ) => {x10 : Fin (13 : ℕ) × Fin (13 : ℕ) | x10.1 ∉ PEqualNP.HeptadCover.singerLines3 x10.2 ∧ PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput {x10.1} {x10.2}) x9 = Bool.true};
        (x9 x2).card ≤ (12 : ℕ) →
        PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x2 : PEqualNP.CircuitLowerBounds.Circuit } →
        PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x3 : PEqualNP.CircuitLowerBounds.Circuit } →
        (∀ (x13 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x13 → x8 x2 x13 = Bool.false ∨ x8 x3 x13 = Bool.false) →
        (∃ (x14 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x14 ∧ x8 x2 x14 = Bool.false ∧ x8 x3 x14 = Bool.true) →
        (∃ (x15 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x15 ∧ x8 x3 x15 = Bool.false ∧ x8 x2 x15 = Bool.true) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size)
    (hX2Or :
      ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),
        PEqualNP.MetaComplexity.Monotone2 x1 →
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →
        (26 : ℕ) ≤ x2 ∧ x2 < (26 : ℕ) + x1.size →
        (26 : ℕ) ≤ x3 ∧ x3 < (26 : ℕ) + x1.size →
        x2 ≠ x3 →
        PEqualNP.ReadTwo.isOr x1 (x2 - (26 : ℕ)) →
        have x8 : ℕ → Finset (Fin (13 : ℕ)) → Bool := fun (x8 : ℕ) (x9 : Finset (Fin (13 : ℕ))) => PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput x9 (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x9)) x8;
        have x9 : ℕ → Finset (Fin (13 : ℕ) × Fin (13 : ℕ)) := fun (x9 : ℕ) => {x10 : Fin (13 : ℕ) × Fin (13 : ℕ) | x10.1 ∉ PEqualNP.HeptadCover.singerLines3 x10.2 ∧ PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput {x10.1} {x10.2}) x9 = Bool.true};
        (x9 x2).card ≤ (12 : ℕ) →
        PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x2 : PEqualNP.CircuitLowerBounds.Circuit } →
        PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x3 : PEqualNP.CircuitLowerBounds.Circuit } →
        (∀ (x13 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x13 → x8 x2 x13 = Bool.false ∨ x8 x3 x13 = Bool.false) →
        (∃ (x14 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x14 ∧ x8 x2 x14 = Bool.false ∧ x8 x3 x14 = Bool.true) →
        (∃ (x15 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x15 ∧ x8 x3 x15 = Bool.false ∧ x8 x2 x15 = Bool.true) →
        (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and →
        (63 : ℕ) ≤ x1.size) :
    ∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →       x2 < (26 : ℕ) + x1.size →         x3 < (26 : ℕ) + x1.size →           have x8 : ℕ → Finset (Fin (13 : ℕ)) → Bool := fun (x8 : ℕ) (x9 : Finset (Fin (13 : ℕ))) => PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput x9 (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x9)) x8;           have x9 : ℕ → Finset (Fin (13 : ℕ) × Fin (13 : ℕ)) := fun (x9 : ℕ) => {x10 : Fin (13 : ℕ) × Fin (13 : ℕ) | x10.1 ∉ PEqualNP.HeptadCover.singerLines3 x10.2 ∧ PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput {x10.1} {x10.2}) x9 = Bool.true};           (x9 x2).card ≤ (12 : ℕ) → PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x2 : PEqualNP.CircuitLowerBounds.Circuit } → PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x3 : PEqualNP.CircuitLowerBounds.Circuit } → (∀ (x13 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x13 → x8 x2 x13 = Bool.false ∨ x8 x3 x13 = Bool.false) → (∃ (x14 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x14 ∧ x8 x2 x14 = Bool.false ∧ x8 x3 x14 = Bool.true) → (∃ (x15 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x15 ∧ x8 x3 x15 = Bool.false ∧ x8 x2 x15 = Bool.true) → (PEqualNP.MetaComplexity.NestedCover.gateAt x1 (x1.size - (1 : ℕ))).op = PEqualNP.CircuitLowerBounds.GateOp.and → (63 : ℕ) ≤ x1.size := by
  intro C x2 x3 hMono hRB hx2Lt hx3Lt x8 x9 hCard hR2 hR3 hAll hEx14 hEx15 hLastAnd
  let step : List Bool → PEqualNP.CircuitLowerBounds.Gate → List Bool :=
    fun ws g => ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
  have hLen : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool),
      (gs.foldl step s).length = s.length + gs.length := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s; simp
    | append_singleton gs g ih =>
      intro s
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step, List.length_append, List.length_singleton]
      rw [ih s]
      omega
  have hPref : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate) (s : List Bool) (i : ℕ),
      i < s.length → (gs.foldl step s).getD i false = s.getD i false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro s i _; rfl
    | append_singleton gs g ih =>
      intro s i hi
      have hl : (gs.foldl step s).length = s.length + gs.length := hLen gs s
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((gs.foldl step s) ++ [_]).getD i false = s.getD i false
      rw [List.getD_append _ _ _ _ (by omega)]
      exact ih s i hi
  have hIncLen : ∀ (X Y : Finset (Fin (13 : ℕ))),
      (PEqualNP.GenericRejection.incidenceInput X Y).length = (26 : ℕ) := by
    intro X Y
    change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ X)) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ Y))).length = (26 : ℕ)
    rw [List.length_append, List.length_ofFn, List.length_ofFn]
  have hGe26 : ∀ (w : ℕ),
      PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := C.gates, output := w : PEqualNP.CircuitLowerBounds.Circuit } →
      (26 : ℕ) ≤ w := by
    intro w hR
    by_contra hlt
    have hlt : w < (26 : ℕ) := Nat.lt_of_not_ge hlt
    rcases Nat.lt_or_ge w (13 : ℕ) with hlo | hhi
    · let p0 : Fin (13 : ℕ) := ⟨(w + (1 : ℕ)) % (13 : ℕ), Nat.mod_lt _ (by omega)⟩
      have hpIn : p0 ∈ PEqualNP.HeptadCover.singerLines3 p0 :=
        (by decide : ∀ q : Fin (13 : ℕ), q ∈ PEqualNP.HeptadCover.singerLines3 q) p0
      have hev : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {p0} {p0})).getD w false = true :=
        hR p0 p0 hpIn
      rw [hPref C.gates (PEqualNP.GenericRejection.incidenceInput {p0} {p0}) w (by rw [hIncLen]; exact hlt)] at hev
      change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ ({p0} : Finset (Fin (13 : ℕ))))) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ ({p0} : Finset (Fin (13 : ℕ)))))).getD w false = true at hev
      rw [List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact hlo)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlo, ↓reduceDIte, Option.getD_some] at hev
      have hEq : (⟨w, hlo⟩ : Fin (13 : ℕ)) = p0 := Finset.mem_singleton.mp (of_decide_eq_true hev)
      have hVal : w = (w + (1 : ℕ)) % (13 : ℕ) := congrArg Fin.val hEq
      omega
    · let l0 : Fin (13 : ℕ) := ⟨(w - (13 : ℕ) + (1 : ℕ)) % (13 : ℕ), Nat.mod_lt _ (by omega)⟩
      have hlIn : l0 ∈ PEqualNP.HeptadCover.singerLines3 l0 :=
        (by decide : ∀ q : Fin (13 : ℕ), q ∈ PEqualNP.HeptadCover.singerLines3 q) l0
      have hev : (C.gates.foldl step (PEqualNP.GenericRejection.incidenceInput {l0} {l0})).getD w false = true :=
        hR l0 l0 hlIn
      rw [hPref C.gates (PEqualNP.GenericRejection.incidenceInput {l0} {l0}) w (by rw [hIncLen]; exact hlt)] at hev
      change (List.ofFn (fun p : Fin (13 : ℕ) => decide (p ∈ ({l0} : Finset (Fin (13 : ℕ))))) ++ List.ofFn (fun l : Fin (13 : ℕ) => decide (l ∈ ({l0} : Finset (Fin (13 : ℕ)))))).getD w false = true at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_ofFn]; exact hhi)] at hev
      rw [List.length_ofFn, List.getElem?_ofFn] at hev
      have hsubLt : w - (13 : ℕ) < (13 : ℕ) := by omega
      simp only [hsubLt, ↓reduceDIte, Option.getD_some] at hev
      have hEq : (⟨w - (13 : ℕ), hsubLt⟩ : Fin (13 : ℕ)) = l0 := Finset.mem_singleton.mp (of_decide_eq_true hev)
      have hVal : w - (13 : ℕ) = (w - (13 : ℕ) + (1 : ℕ)) % (13 : ℕ) := congrArg Fin.val hEq
      omega
  have hx2Ge : (26 : ℕ) ≤ x2 := hGe26 x2 hR2
  have hx3Ge : (26 : ℕ) ≤ x3 := hGe26 x3 hR3
  have hx23Ne : x2 ≠ x3 := by
    intro heq
    rcases hEx14 with ⟨q, _, hq2, hq3⟩
    rw [heq] at hq2
    rw [hq2] at hq3
    exact Bool.noConfusion hq3
  have hkLt : x2 - (26 : ℕ) < C.gates.length := by
    change x2 < (26 : ℕ) + C.gates.length at hx2Lt
    omega
  have hga : PEqualNP.MetaComplexity.NestedCover.gateAt C (x2 - (26 : ℕ)) = C.gates[x2 - (26 : ℕ)]'hkLt :=
    List.getD_eq_getElem _ _ hkLt
  rcases (hMono (C.gates[x2 - (26 : ℕ)]'hkLt) (List.getElem_mem hkLt)).1 with hAnd | hOr
  · exact hX2And C x2 x3 hMono hRB ⟨hx2Ge, hx2Lt⟩ ⟨hx3Ge, hx3Lt⟩ hx23Ne ⟨hkLt, by rw [hga]; exact hAnd⟩ hCard hR2 hR3 hAll hEx14 hEx15 hLastAnd
  · exact hX2Or C x2 x3 hMono hRB ⟨hx2Ge, hx2Lt⟩ ⟨hx3Ge, hx3Lt⟩ hx23Ne ⟨hkLt, by rw [hga]; exact hOr⟩ hCard hR2 hR3 hAll hEx14 hEx15 hLastAnd
