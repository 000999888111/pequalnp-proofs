import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Girth

theorem PEqualNP.Outside.R_meta_8191_1
    (hNot :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        let x6 : Type := Fin x1;
        have x7 : List PEqualNP.CircuitLowerBounds.Gate := x5.gates;
        have x8 : ℕ → PEqualNP.CircuitLowerBounds.Gate → Bool := fun (x8 : ℕ) (x9 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x9.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x9.inputs).contains x8;
        have x9 : x6 → List PEqualNP.CircuitLowerBounds.Gate := fun (x9 : x6) => List.filter (x8 ↑x9) x7;
        (∀ x10 ∉ x4, (x2.neighborSet x10).ncard = (3 : ℕ)) →
        (7 : ℕ∞) ≤ x2.egirth →
        (∀ (x12 x13 : Fin x1), x2.Adj x12 x13 → x12 ∉ x4) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        (∀ x15 ∉ x4, (x9 x15).length ≤ (3 : ℕ) ∧ ((x9 x15).length = (3 : ℕ) → ∀ x18 ∈ x9 x15, x18.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →
        ∀ (v0 : x6) (g0 : PEqualNP.CircuitLowerBounds.Gate),
          v0 ∉ x4 →
          x9 v0 = [g0] →
          g0.op = PEqualNP.CircuitLowerBounds.GateOp.not →
          x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
          ∃ x17 ∉ x4,
            have x18 : ℕ → (x6 → Bool) → Bool := fun (x18 : ℕ) (x19 : x6 → Bool) => PEqualNP.LowMerge.wireVal x5 (List.ofFn (Function.update x19 x17 Bool.false)) x18;
            have x19 : Set ℕ := {x19 : ℕ | x19 < x5.size ∧ ((∃ (x20 : Bool), ∀ (x21 : x6 → Bool), x18 (x1 + x19) x21 = x20) ∨ ∃ x20 < x1 + x19, x18 (x1 + x19) = x18 x20)};
            (4 : ℕ) ≤ x19.ncard)
    (hAndOr :
      ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),
        let x6 : Type := Fin x1;
        have x7 : List PEqualNP.CircuitLowerBounds.Gate := x5.gates;
        have x8 : ℕ → PEqualNP.CircuitLowerBounds.Gate → Bool := fun (x8 : ℕ) (x9 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x9.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x9.inputs).contains x8;
        have x9 : x6 → List PEqualNP.CircuitLowerBounds.Gate := fun (x9 : x6) => List.filter (x8 ↑x9) x7;
        (∀ x10 ∉ x4, (x2.neighborSet x10).ncard = (3 : ℕ)) →
        (7 : ℕ∞) ≤ x2.egirth →
        (∀ (x12 x13 : Fin x1), x2.Adj x12 x13 → x12 ∉ x4) →
        PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →
        PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →
        (∀ x15 ∉ x4, (x9 x15).length ≤ (3 : ℕ) ∧ ((x9 x15).length = (3 : ℕ) → ∀ x18 ∈ x9 x15, x18.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →
        ∀ (v0 : x6) (g0 : PEqualNP.CircuitLowerBounds.Gate),
          v0 ∉ x4 →
          x9 v0 = [g0] →
          (g0.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g0.op = PEqualNP.CircuitLowerBounds.GateOp.or) →
          (∀ (x19 : x6), x19 ≠ v0 → ¬g0.inputs.Perm [↑v0, ↑x19]) →
          x1 ≤ x5.output ∧ x5.output < x1 + x5.size →
          ∃ x17 ∉ x4,
            have x18 : ℕ → (x6 → Bool) → Bool := fun (x18 : ℕ) (x19 : x6 → Bool) => PEqualNP.LowMerge.wireVal x5 (List.ofFn (Function.update x19 x17 Bool.false)) x18;
            have x19 : Set ℕ := {x19 : ℕ | x19 < x5.size ∧ ((∃ (x20 : Bool), ∀ (x21 : x6 → Bool), x18 (x1 + x19) x21 = x20) ∨ ∃ x20 < x1 + x19, x18 (x1 + x19) = x18 x20)};
            (4 : ℕ) ≤ x19.ncard) :
    ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [DecidableRel x2.Adj] (x4 : Finset (Fin x1)) (x5 : PEqualNP.CircuitLowerBounds.Circuit),   let x6 : Type := Fin x1;   have x7 : List PEqualNP.CircuitLowerBounds.Gate := x5.gates;   have x8 : ℕ → PEqualNP.CircuitLowerBounds.Gate → Bool := fun (x8 : ℕ) (x9 : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif x9.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) x9.inputs).contains x8;   have x9 : x6 → List PEqualNP.CircuitLowerBounds.Gate := fun (x9 : x6) => List.filter (x8 ↑x9) x7;   (∀ x10 ∉ x4, (x2.neighborSet x10).ncard = (3 : ℕ)) →     (7 : ℕ∞) ≤ x2.egirth →       (∀ (x12 x13 : Fin x1), x2.Adj x12 x13 → x12 ∉ x4) →         PEqualNP.MetaComplexity.IsMinimalCircuit x1 x5 →           PEqualNP.MetaComplexity.circuitFun x1 x5 = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 →             (∀ x15 ∉ x4, (x9 x15).length ≤ (3 : ℕ) ∧ ((x9 x15).length = (3 : ℕ) → ∀ x18 ∈ x9 x15, x18.op = PEqualNP.CircuitLowerBounds.GateOp.or)) →               (∃ x16 ∉ x4, (x9 x16).length ≤ (1 : ℕ) ∧ ∀ x17 ∈ x9 x16, ∀ (x19 : x6), x19 ≠ x16 → x17.inputs.Perm [↑x16, ↑x19] → x17.op ≠ PEqualNP.CircuitLowerBounds.GateOp.and ∧ x17.op ≠ PEqualNP.CircuitLowerBounds.GateOp.or) →                 ∃ x17 ∉ x4,                   have x18 : ℕ → (x6 → Bool) → Bool := fun (x18 : ℕ) (x19 : x6 → Bool) => PEqualNP.LowMerge.wireVal x5 (List.ofFn (Function.update x19 x17 Bool.false)) x18;                   have x19 : Set ℕ := {x19 : ℕ | x19 < x5.size ∧ ((∃ (x20 : Bool), ∀ (x21 : x6 → Bool), x18 (x1 + x19) x21 = x20) ∨ ∃ x20 < x1 + x19, x18 (x1 + x19) = x18 x20)};                   (4 : ℕ) ≤ x19.ncard := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 hdeg hgirth hnoAdj hmin heq hle3 hex
  rcases hex with ⟨v0, hv0, hlen1, hnoBin⟩
  have hdegv0 : (x2.neighborSet v0).ncard = (3 : ℕ) := hdeg v0 hv0
  rcases Set.nonempty_of_ncard_ne_zero (s := x2.neighborSet v0) (by omega) with ⟨u0, hadj⟩
  have hu0 : u0 ∉ x4 := hnoAdj u0 v0 hadj.symm
  have heval : ∀ (f : Fin x1 → Bool), x5.eval (List.ofFn f) = PEqualNP.MetaComplexity.NestedCover.graphFun x2 x4 f :=
    fun f => congrFun heq f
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
  let f0 : Fin x1 → Bool := fun i => decide (i = u0)
  let f1 : Fin x1 → Bool := fun i => decide (i = u0 ∨ i = v0)
  have hf0 : x5.eval (List.ofFn f0) = false := by
    rw [heval f0]
    change (decide (∃ a ∈ x4, f0 a = true) ||
      decide (∃ u v : Fin x1, x2.Adj u v ∧ f0 u = true ∧ f0 v = true)) = false
    have h1 : decide (∃ a ∈ x4, f0 a = true) = false :=
      decide_eq_false (by
        rintro ⟨a, ha, hfa⟩
        have hau : a = u0 := of_decide_eq_true hfa
        rw [hau] at ha
        exact hu0 ha)
    have h2 : decide (∃ u v : Fin x1, x2.Adj u v ∧ f0 u = true ∧ f0 v = true) = false :=
      decide_eq_false (by
        rintro ⟨p, q, hpq, hp, hq⟩
        have hpu : p = u0 := of_decide_eq_true hp
        have hqu : q = u0 := of_decide_eq_true hq
        rw [hpu, hqu] at hpq
        exact x2.loopless.irrefl u0 hpq)
    rw [h1, h2]
    rfl
  have hf1 : x5.eval (List.ofFn f1) = true := by
    rw [heval f1]
    change (decide (∃ a ∈ x4, f1 a = true) ||
      decide (∃ u v : Fin x1, x2.Adj u v ∧ f1 u = true ∧ f1 v = true)) = true
    have h2 : decide (∃ u v : Fin x1, x2.Adj u v ∧ f1 u = true ∧ f1 v = true) = true :=
      decide_eq_true ⟨v0, u0, hadj, decide_eq_true (Or.inr rfl), decide_eq_true (Or.inl rfl)⟩
    rw [h2, Bool.or_true]
  have hOutLt : x5.output < x1 + x5.size := by
    by_contra hge
    have hge : x1 + x5.size ≤ x5.output := Nat.le_of_not_lt hge
    have hev : (x5.gates.foldl step (List.ofFn f1)).getD x5.output false = true := hf1
    have hl : (x5.gates.foldl step (List.ofFn f1)).length = x1 + x5.size := by
      rw [hLen, List.length_ofFn]
      rfl
    have hdf : (x5.gates.foldl step (List.ofFn f1)).getD x5.output false = false :=
      List.getD_eq_default _ _ (by omega)
    rw [hdf] at hev
    exact Bool.noConfusion hev
  have hOutGe : x1 ≤ x5.output := by
    by_contra hlt
    have hlt : x5.output < x1 := Nat.lt_of_not_ge hlt
    let w0 : Fin x1 := ⟨x5.output, hlt⟩
    rcases Classical.em (w0 ∈ x4) with hwIn | hwOut
    · have hev : (x5.gates.foldl step (List.ofFn f1)).getD x5.output false = true := hf1
      rw [hPref x5.gates (List.ofFn f1) x5.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      have hwf : f1 w0 = false := decide_eq_false (by
        rintro (h1 | h2)
        · rw [h1] at hwIn; exact hu0 hwIn
        · rw [h2] at hwIn; exact hv0 hwIn)
      rw [hwf] at hev
      exact Bool.noConfusion hev
    · let fS : Fin x1 → Bool := fun i => decide (i = w0)
      have hCfS : x5.eval (List.ofFn fS) = false := by
        rw [heval fS]
        change (decide (∃ a ∈ x4, fS a = true) ||
          decide (∃ u v : Fin x1, x2.Adj u v ∧ fS u = true ∧ fS v = true)) = false
        have h1 : decide (∃ a ∈ x4, fS a = true) = false :=
          decide_eq_false (by
            rintro ⟨a, ha, hfa⟩
            have haw : a = w0 := of_decide_eq_true hfa
            rw [haw] at ha
            exact hwOut ha)
        have h2 : decide (∃ u v : Fin x1, x2.Adj u v ∧ fS u = true ∧ fS v = true) = false :=
          decide_eq_false (by
            rintro ⟨p, q, hpq, hp, hq⟩
            have hpw : p = w0 := of_decide_eq_true hp
            have hqw : q = w0 := of_decide_eq_true hq
            rw [hpw, hqw] at hpq
            exact x2.loopless.irrefl w0 hpq)
        rw [h1, h2]
        rfl
      have hev : (x5.gates.foldl step (List.ofFn fS)).getD x5.output false = false := hCfS
      rw [hPref x5.gates (List.ofFn fS) x5.output (by rw [List.length_ofFn]; exact hlt)] at hev
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hev
      simp only [hlt, ↓reduceDIte, Option.getD_some] at hev
      change decide (w0 = w0) = false at hev
      rw [decide_eq_true rfl] at hev
      exact Bool.noConfusion hev
  have hNotMem : ∀ (l : List ℕ) (a : ℕ), l.contains a = false → ∀ i ∈ l, i ≠ a := by
    intro l a
    induction l with
    | nil => intro _ i hi; exact False.elim (List.not_mem_nil hi)
    | cons b bs ih =>
      intro hc i hi
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact hc.1.symm
      · exact ih hc.2 i hmem
  have hInd : ∀ (gs : List PEqualNP.CircuitLowerBounds.Gate),
      (∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and, PEqualNP.CircuitLowerBounds.GateOp.or, PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧ g.inputs.length ≤ (2 : ℕ)) →
      (∀ g ∈ gs, (List.take (bif g.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) g.inputs).contains (↑v0 : ℕ) = false) →
      ∀ (k : ℕ), k ≠ (↑v0 : ℕ) →
        (gs.foldl step (List.ofFn f0)).getD k false = (gs.foldl step (List.ofFn f1)).getD k false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _ _ k hk
      simp only [List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      rcases Nat.lt_or_ge k x1 with hlt | hge
      · simp only [hlt, ↓reduceDIte, Option.getD_some]
        change decide (⟨k, hlt⟩ = u0) = decide (⟨k, hlt⟩ = u0 ∨ ⟨k, hlt⟩ = v0)
        have hne : (⟨k, hlt⟩ : Fin x1) ≠ v0 := by
          intro heqFin
          exact hk (congrArg Fin.val heqFin)
        by_cases hu : (⟨k, hlt⟩ : Fin x1) = u0
        · rw [decide_eq_true hu, decide_eq_true (Or.inl hu)]
        · rw [decide_eq_false hu, decide_eq_false (by rintro (h1 | h2); exact hu h1; exact hne h2)]
      · have hn : ¬k < x1 := Nat.not_lt.mpr hge
        simp only [hn, ↓reduceDIte]
    | append_singleton gs g ih =>
      intro hgsfan hgsnr k hk
      have ih' : ∀ i : ℕ, i ≠ (↑v0 : ℕ) →
          (gs.foldl step (List.ofFn f0)).getD i false = (gs.foldl step (List.ofFn f1)).getD i false :=
        ih (fun x hx => hgsfan x (List.mem_append.mpr (Or.inl hx)))
          (fun x hx => hgsnr x (List.mem_append.mpr (Or.inl hx)))
      have hgfan := hgsfan g (List.mem_append.mpr (Or.inr List.mem_cons_self))
      have hgnr := hgsnr g (List.mem_append.mpr (Or.inr List.mem_cons_self))
      let w0 := gs.foldl step (List.ofFn f0)
      let w1 := gs.foldl step (List.ofFn f1)
      have hl0 : w0.length = x1 + gs.length := by
        dsimp only [w0]; rw [hLen, List.length_ofFn]
      have hl1 : w1.length = x1 + gs.length := by
        dsimp only [w1]; rw [hLen, List.length_ofFn]
      have hval : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) := by
        rcases hgfan.1 with hAnd | hOr | hNotOp
        · rw [hAnd] at hgnr ⊢
          have htake : List.take (2 : ℕ) g.inputs = g.inputs := List.take_of_length_le hgfan.2
          change (List.take (2 : ℕ) g.inputs).contains (↑v0 : ℕ) = false at hgnr
          rw [htake] at hgnr
          have hmap : g.inputs.map (fun i => w0.getD i false) = g.inputs.map (fun i => w1.getD i false) :=
            List.map_congr_left (fun i hi => ih' i (hNotMem g.inputs (↑v0 : ℕ) hgnr i hi))
          rw [hmap]
        · rw [hOr] at hgnr ⊢
          have htake : List.take (2 : ℕ) g.inputs = g.inputs := List.take_of_length_le hgfan.2
          change (List.take (2 : ℕ) g.inputs).contains (↑v0 : ℕ) = false at hgnr
          rw [htake] at hgnr
          have hmap : g.inputs.map (fun i => w0.getD i false) = g.inputs.map (fun i => w1.getD i false) :=
            List.map_congr_left (fun i hi => ih' i (hNotMem g.inputs (↑v0 : ℕ) hgnr i hi))
          rw [hmap]
        · rw [hNotOp] at hgnr ⊢
          change (List.take (1 : ℕ) g.inputs).contains (↑v0 : ℕ) = false at hgnr
          rcases hgi : g.inputs with _ | ⟨a, tl⟩
          · rfl
          · rw [hgi] at hgnr
            have hne : a ≠ (↑v0 : ℕ) := hNotMem [a] (↑v0 : ℕ) hgnr a List.mem_cons_self
            change (!(w0.getD a false)) = (!(w1.getD a false))
            rw [ih' a hne]
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (w0 ++ [g.op.eval (g.inputs.map fun i => w0.getD i false)]).getD k false =
        (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).getD k false
      rcases Nat.lt_or_ge k (x1 + gs.length) with hlt | hge
      · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        exact ih' k hk
      · rcases Nat.eq_or_lt_of_le hge with heqk | hgt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          have hs0 : k - w0.length = (0 : ℕ) := by omega
          have hs1 : k - w1.length = (0 : ℕ) := by omega
          rw [hs0, hs1, List.getElem?_cons_zero, List.getElem?_cons_zero, Option.getD_some, Option.getD_some]
          exact hval
        · rw [List.getD_eq_default _ _ (by rw [List.length_append, List.length_singleton]; omega),
            List.getD_eq_default _ _ (by rw [List.length_append, List.length_singleton]; omega)]
  rcases hlist : List.filter (fun (g : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif g.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) g.inputs).contains (↑v0 : ℕ)) x5.gates with _ | ⟨g0, r⟩
  · have hgnrAll : ∀ g ∈ x5.gates,
        (List.take (bif g.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) g.inputs).contains (↑v0 : ℕ) = false := by
      intro g hg
      cases hc : (List.take (bif g.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) g.inputs).contains (↑v0 : ℕ)
      · rfl
      · have hmem : g ∈ List.filter (fun (g : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif g.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) g.inputs).contains (↑v0 : ℕ)) x5.gates :=
          List.mem_filter.mpr ⟨hg, hc⟩
        rw [hlist] at hmem
        exact False.elim (List.not_mem_nil hmem)
    have hOutNe : x5.output ≠ (↑v0 : ℕ) := by
      have hvlt : (↑v0 : ℕ) < x1 := v0.isLt
      omega
    have hEqOut : x5.eval (List.ofFn f0) = x5.eval (List.ofFn f1) :=
      hInd x5.gates hmin.1 hgnrAll x5.output hOutNe
    rw [hf0, hf1] at hEqOut
    exact False.elim (Bool.noConfusion hEqOut)
  · rcases r with _ | ⟨g1, r'⟩
    · have hg0mem : g0 ∈ x5.gates := by
        have hm : g0 ∈ List.filter (fun (g : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif g.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) g.inputs).contains (↑v0 : ℕ)) x5.gates := by
          rw [hlist]
          exact List.mem_cons_self
        exact (List.mem_filter.mp hm).1
      have hg0in : g0 ∈ x9 v0 := by
        change g0 ∈ List.filter (fun (g : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif g.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) g.inputs).contains (↑v0 : ℕ)) x5.gates
        rw [hlist]
        exact List.mem_cons_self
      rcases (hmin.1 g0 hg0mem).1 with hAnd | hOr | hNotOp
      · have hnoPerm : ∀ (x19 : Fin x1), x19 ≠ v0 → ¬g0.inputs.Perm [(↑v0 : ℕ), ↑x19] := by
          intro x19 hne hp
          have hbad := hnoBin g0 hg0in x19 hne hp
          exact hbad.1 hAnd
        exact @hAndOr x1 x2 x3 x4 x5 hdeg hgirth hnoAdj hmin heq hle3 v0 g0 hv0 hlist (Or.inl hAnd) hnoPerm ⟨hOutGe, hOutLt⟩
      · have hnoPerm : ∀ (x19 : Fin x1), x19 ≠ v0 → ¬g0.inputs.Perm [(↑v0 : ℕ), ↑x19] := by
          intro x19 hne hp
          have hbad := hnoBin g0 hg0in x19 hne hp
          exact hbad.2 hOr
        exact @hAndOr x1 x2 x3 x4 x5 hdeg hgirth hnoAdj hmin heq hle3 v0 g0 hv0 hlist (Or.inr hOr) hnoPerm ⟨hOutGe, hOutLt⟩
      · exact @hNot x1 x2 x3 x4 x5 hdeg hgirth hnoAdj hmin heq hle3 v0 g0 hv0 hlist hNotOp ⟨hOutGe, hOutLt⟩
    · have hlen1' : (List.filter (fun (g : PEqualNP.CircuitLowerBounds.Gate) => (List.take (bif g.op.eval [Bool.false] then (1 : ℕ) else (2 : ℕ)) g.inputs).contains (↑v0 : ℕ)) x5.gates).length ≤ (1 : ℕ) := hlen1
      rw [hlist] at hlen1'
      simp only [List.length_cons] at hlen1'
      omega
