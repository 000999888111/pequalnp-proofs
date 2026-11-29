import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm
open PEqualNP.HeptadCover PEqualNP.LowMerge

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.R_meta_17211_69
    (hNormalize : let P := (PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3).image (fun e => PEqualNP.LowMerge.pointLineInput 13 13 e.1 e.2); let N := (PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3).image (fun Q => (List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++ List.ofFn fun l : Fin 13 => decide (l ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)); let V := fun (C : Circuit) (x : List Bool) (w : ℕ) => (C.wires x).getD w false; let Fits := fun (C : Circuit) (a b : ℕ) => (∀ x ∈ P, (V C x a || V C x b) = true) ∧ (∀ x ∈ N, (V C x a || V C x b) = false) ∧ (∃ x ∈ P, V C x a = true ∧ V C x b = false) ∧ (∃ x ∈ P, V C x b = true ∧ V C x a = false); ∀ (C : Circuit) (a b : ℕ), IsAO2 26 C → (∀ g ∈ C.gates, g.inputs.Nodup) → 26 ≤ a → 26 ≤ b → a ≠ b → a < 26+C.size → b < 26+C.size → Fits C a b → ∃ (E : Circuit) (u v : ℕ), IsAO2 26 E ∧ (∀ g ∈ E.gates, g.inputs.Nodup) ∧ E.size ≤ C.size ∧ 26 ≤ u ∧ u < v ∧ v+1 = 26+E.size ∧ (∀ g ∈ E.gates, u ∉ g.inputs ∧ v ∉ g.inputs) ∧ Fits E u v)
    (hSame : let P := (PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3).image (fun e => PEqualNP.LowMerge.pointLineInput 13 13 e.1 e.2); let N := (PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3).image (fun Q => (List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++ List.ofFn fun l : Fin 13 => decide (l ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)); ∀ (C : Circuit) (a b : ℕ), IsAO2 26 C → (∀ g ∈ C.gates, g.inputs.Nodup) → 26 ≤ a → a < b → b + 1 = 26 + C.size → (∀ g ∈ C.gates, a ∉ g.inputs ∧ b ∉ g.inputs) → (let xs := (gateAt C 0).inputs; (min (xs.getD 0 0) (xs.getD 1 0), max (xs.getD 0 0) (xs.getD 1 0)) ∈ [(0,1),(13,14)]) → (∀ x ∈ P, ((C.wires x).getD a false || (C.wires x).getD b false) = true) → (∀ x ∈ N, ((C.wires x).getD a false || (C.wires x).getD b false) = false) → (∃ x ∈ P, (C.wires x).getD a false = true ∧ (C.wires x).getD b false = false) → (∃ x ∈ P, (C.wires x).getD b false = true ∧ (C.wires x).getD a false = false) → 63 ≤ C.size)
    (hInc : let P := (PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3).image (fun e => PEqualNP.LowMerge.pointLineInput 13 13 e.1 e.2); let N := (PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3).image (fun Q => (List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++ List.ofFn fun l : Fin 13 => decide (l ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)); ∀ (C : Circuit) (a b : ℕ), IsAO2 26 C → (∀ g ∈ C.gates, g.inputs.Nodup) → 26 ≤ a → a < b → b + 1 = 26 + C.size → (∀ g ∈ C.gates, a ∉ g.inputs ∧ b ∉ g.inputs) → (let xs := (gateAt C 0).inputs; (min (xs.getD 0 0) (xs.getD 1 0), max (xs.getD 0 0) (xs.getD 1 0)) = (0, 13)) → (∀ x ∈ P, ((C.wires x).getD a false || (C.wires x).getD b false) = true) → (∀ x ∈ N, ((C.wires x).getD a false || (C.wires x).getD b false) = false) → (∃ x ∈ P, (C.wires x).getD a false = true ∧ (C.wires x).getD b false = false) → (∃ x ∈ P, (C.wires x).getD b false = true ∧ (C.wires x).getD a false = false) → 63 ≤ C.size)
    (hNon : let P := (PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3).image (fun e => PEqualNP.LowMerge.pointLineInput 13 13 e.1 e.2); let N := (PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3).image (fun Q => (List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++ List.ofFn fun l : Fin 13 => decide (l ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 Q)); ∀ (C : Circuit) (a b : ℕ), IsAO2 26 C → (∀ g ∈ C.gates, g.inputs.Nodup) → 26 ≤ a → a < b → b + 1 = 26 + C.size → (∀ g ∈ C.gates, a ∉ g.inputs ∧ b ∉ g.inputs) → (let xs := (gateAt C 0).inputs; (min (xs.getD 0 0) (xs.getD 1 0), max (xs.getD 0 0) (xs.getD 1 0)) = (0, 14)) → (∀ x ∈ P, ((C.wires x).getD a false || (C.wires x).getD b false) = true) → (∀ x ∈ N, ((C.wires x).getD a false || (C.wires x).getD b false) = false) → (∃ x ∈ P, (C.wires x).getD a false = true ∧ (C.wires x).getD b false = false) → (∃ x ∈ P, (C.wires x).getD b false = true ∧ (C.wires x).getD a false = false) → 63 ≤ C.size) : (have x1 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))}; have x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → List Bool := fun (x2 x3 : Fin (13 : ℕ)) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x2)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 = x3); have x3 : Finset (Fin (13 : ℕ)) → List Bool := fun (x3 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (x4 ∈ x3)) ++ List.ofFn fun (x4 : Fin (13 : ℕ)) => Decidable.decide (∀ x5 ∈ x3, x5 - x4 ∉ x1); ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit) (x5 x6 x7 : ℕ), PEqualNP.TopForm.IsAO2 (26 : ℕ) x4 → (∀ x9 ∈ x4.gates, x9.inputs.Nodup) → x4.output = (26 : ℕ) + x5 → x4.gates[x5]? = Option.some { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [x6, x7] : PEqualNP.CircuitLowerBounds.Gate } → (26 : ℕ) ≤ x6 → (26 : ℕ) ≤ x7 → (∀ (x14 x15 : Fin (13 : ℕ)), x4.eval (x2 x14 x15) = Decidable.decide (x14 - x15 ∈ x1)) → (∀ (x15 : Finset (Fin (13 : ℕ))), x15.card = (4 : ℕ) → (∀ (x17 : Fin (13 : ℕ)), {x18 ∈ x15 | x18 - x17 ∈ x1}.card ≤ (2 : ℕ)) → x4.eval (x3 x15) = Bool.false) → (∃ (x16 : Fin (13 : ℕ)) (x17 : Fin (13 : ℕ)), x16 - x17 ∈ x1 ∧ (x4.wires (x2 x16 x17)).getD x6 Bool.false = Bool.true ∧ (x4.wires (x2 x16 x17)).getD x7 Bool.false = Bool.false) → (∃ (x17 : Fin (13 : ℕ)) (x18 : Fin (13 : ℕ)), x17 - x18 ∈ x1 ∧ (x4.wires (x2 x17 x18)).getD x7 Bool.false = Bool.true ∧ (x4.wires (x2 x17 x18)).getD x6 Bool.false = Bool.false) → (64 : ℕ) ≤ x4.size) := by
  let D : Finset (Fin 13) := {0, 1, 3, 9}

  let good (Q : Finset (Fin 13)) : Prop :=
    Q.card = 4 ∧ ∀ l : Fin 13, (Q.filter fun p => p - l ∈ D).card ≤ 2

  let pairInput (p l : Fin 13) : List Bool :=
    (List.ofFn fun q : Fin 13 => decide (q = p)) ++ List.ofFn fun r : Fin 13 => decide (r = l)

  let quadInput (Q : Finset (Fin 13)) : List Bool :=
    (List.ofFn fun q : Fin 13 => decide (q ∈ Q)) ++
      List.ofFn fun r : Fin 13 => decide (∀ q ∈ Q, q - r ∉ D)


  let step (w : List Bool) (g : Gate) : List Bool :=
    w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

  let LocalGood (n : ℕ) (g : Gate) : Prop :=
    (g.op = .and ∨ g.op = .or) ∧
      ∃ a b, g.inputs = [a, b] ∧ a ≠ b ∧ a < n ∧ b < n

  let Ordered (n : ℕ) (gs : List Gate) : Prop :=
    ∀ j (hj : j < gs.length), LocalGood (n + j) gs[j]

  have existingBit_eq (w : List Bool) (gs : List Gate) (i : ℕ) (hi : i < w.length) :
      (gs.foldl step w).getD i false = w.getD i false := by
    induction gs generalizing w with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons, ih _ (by simp [step]; omega)]
      exact List.getD_append _ _ _ _ hi

  have foldLength (gs : List Gate) (x : List Bool) :
      (gs.foldl step x).length = x.length + gs.length := by
    induction gs generalizing x with
    | nil => simp
    | cons g gs ih =>
      rw [List.foldl_cons, ih]
      simp [step]
      omega

  let val (gs : List Gate) (x : List Bool) (i : ℕ) : Bool :=
    (gs.foldl step x).getD i false

  have ordered_prefix {n : ℕ} {pre tail : List Gate} (h : Ordered n (pre ++ tail)) :
      Ordered n pre := by
    intro i hi
    have ht := h i (by simp; omega)
    simpa only [List.getElem_append_left hi] using ht

  have ordered_mem {n : ℕ} {gs : List Gate} (h : Ordered n gs) {g : Gate} (hg : g ∈ gs) :
      ∃ i < gs.length, LocalGood (n + i) g := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ⟨i, hi, h i hi⟩

  have ordered_shape {n : ℕ} {gs : List Gate} (h : Ordered n gs) {g : Gate} (hg : g ∈ gs) :
      (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 := by
    obtain ⟨_, _, hop, _, _, heq, _⟩ := ordered_mem h hg
    exact ⟨hop, by simp [heq]⟩

  let Separates (Y N : List Bool → Prop) (gs : List Gate) (a b : ℕ) : Prop :=
    (∀ x, Y x → (val gs x a || val gs x b) = true) ∧
    (∀ x, N x → (val gs x a || val gs x b) = false) ∧
    (∃ x, Y x ∧ val gs x a = true ∧ val gs x b = false) ∧
    (∃ x, Y x ∧ val gs x a = false ∧ val gs x b = true)

  have val_prefix (pre tail : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + pre.length) :
      val (pre ++ tail) x i = val pre x i := by
    unfold val
    rw [List.foldl_append, existingBit_eq _ _ _ (by rwa [foldLength])]

  -- The gate evaluation lemma follows the induction in pull request 9417.

  have foldKeep (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
      (gs.foldl step x).getD i false = x.getD i false := existingBit_eq x gs i hi

  have foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
      (gs.foldl step w).getD (w.length + j) false =
        (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
          if i < w.length + j then (gs.foldl step w).getD i false else false) := by
    induction gs generalizing w j with
    | nil => simp at hj
    | cons g gs ih =>
      rw [List.foldl_cons]
      cases j with
      | zero =>
        have h1 : w.length < (step w g).length := by simp [step]
        rw [Nat.add_zero, foldKeep gs (step w g) w.length h1]
        simp only [List.getElem_cons_zero]
        have h2 : (step w g).getD w.length false =
            g.op.eval (g.inputs.map fun i => w.getD i false) := by
          simp [step, List.getD_eq_getElem?_getD]
        rw [h2]
        congr 1
        apply List.map_congr_left
        intro i _
        by_cases hi : i < w.length
        · rw [ite_eq_left hi, foldKeep gs (step w g) i (by simp [step]; omega)]
          simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        · rw [ite_eq_right hi]; exact List.getD_eq_default _ _ (by omega)
      | succ j =>
        have hj' : j < gs.length := by simpa using hj
        have key := ih (step w g) j hj'
        have hl : (step w g).length = w.length + 1 := by simp [step]
        rw [hl] at key
        have e : w.length + (j + 1) = w.length + 1 + j := by omega
        simp only [List.getElem_cons_succ]
        rw [e]
        exact key


  have ofAO {n : ℕ} {C : Circuit} (hC : PEqualNP.TopForm.IsAO2 n C)
      (hDistinct : ∀ g ∈ C.gates, g.inputs.Nodup) :
      Ordered n C.gates := by
    intro i hi
    let g := C.gates[i]
    have hmem : g ∈ C.gates := List.getElem_mem hi
    have hshape := hC.2.2 g hmem
    obtain ⟨u, v, hargs⟩ := List.length_eq_two.mp hshape
    have hback := hC.2.1 i hi
    have hget : gateAt C i = g := List.getD_eq_getElem _ _ hi
    rw [hget, hargs] at hback
    have hne := hDistinct g hmem
    rw [hargs] at hne
    exact ⟨hC.1 g hmem, u, v, hargs, by simpa using hne,
      hback u (by simp), hback v (by simp)⟩

  have outOr {n k a b : ℕ} {C : Circuit} (hC : Ordered n C.gates)
      (hout : C.output = n + k) (hgate : C.gates[k]? = some ⟨.or,[a,b]⟩)
      {x : List Bool} (hlen : x.length = n) :
      C.eval x = (val C.gates x a || val C.gates x b) := by
    obtain ⟨hk, hg⟩ := List.getElem?_eq_some_iff.mp hgate
    have hw := hC k hk
    rw [hg] at hw
    obtain ⟨_,u,v,hargs,_,hu,hv⟩ := hw
    have hp : a = u ∧ b = v := by simpa using hargs
    obtain ⟨rfl,rfl⟩ := hp
    change val C.gates x C.output = _
    rw [hout]
    have hs := foldl_getD_gate C.gates x k hk
    rw [hlen, hg] at hs
    have hbinar : GateOp.or.eval [val C.gates x a, val C.gates x b] =
        (val C.gates x a || val C.gates x b) := by
      change (val C.gates x a || (val C.gates x b || false)) = _
      rw [Bool.or_false]
    have hs' : val C.gates x (n + k) = GateOp.or.eval [val C.gates x a, val C.gates x b] := by
      simpa only [List.map_cons, List.map_nil, ite_eq_left hu, ite_eq_left hv, val] using hs
    exact hs'.trans hbinar

  have gateArgs {n k a b : ℕ} {C : Circuit} (hC : Ordered n C.gates)
      (hgate : C.gates[k]? = some ⟨.or,[a,b]⟩) :
      k < C.gates.length ∧ a ≠ b ∧ a < n+k ∧ b < n+k := by
    obtain ⟨hk, hg⟩ := List.getElem?_eq_some_iff.mp hgate
    have hw := hC k hk
    rw [hg] at hw
    obtain ⟨_,u,v,hargs,hd,hu,hv⟩ := hw
    have hp : a = u ∧ b = v := by simpa using hargs
    obtain ⟨rfl,rfl⟩ := hp
    exact ⟨hk, hd, hu, hv⟩

  let positive (x : List Bool) : Prop :=
    ∃ p l : Fin 13, p - l ∈ D ∧ x = pairInput p l

  let negative (x : List Bool) : Prop :=
    ∃ Q : Finset (Fin 13), good Q ∧ x = quadInput Q

  have test_length (x : List Bool) (hx : positive x ∨ negative x) : x.length = 26 := by
    rcases hx with ⟨p, l, _, rfl⟩ | ⟨Q, _, rfl⟩
    · simp [pairInput]
    · simp [quadInput]
  have firstGatePermutations :
      have x1 : Finset (List Bool) := Finset.image (fun (x1 : Fin (13 : ℕ) × Fin (13 : ℕ)) => PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) x1.1 x1.2) (PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3); have x2 : Finset (List Bool) := Finset.image (fun (x2 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x3 : Fin (13 : ℕ)) => Decidable.decide (x3 ∈ x2)) ++ List.ofFn fun (x3 : Fin (13 : ℕ)) => Decidable.decide (x3 ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x2)) (PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3); have x3 : ℕ → ℕ → Prop := fun (x3 x4 : ℕ) => (Min.min x3 x4, Max.max x3 x4) ∈ [((0 : ℕ), (1 : ℕ)), ((13 : ℕ), (14 : ℕ)), ((0 : ℕ), (13 : ℕ)), ((0 : ℕ), (14 : ℕ))]; ∀ (x4 x5 : Fin (26 : ℕ)),   x4 ≠ x5 →     ∃ (x7 : Fin (26 : ℕ) ≃ Fin (26 : ℕ)),       x3 ↑(x7 x4) ↑(x7 x5) ∧         have x8 : List Bool → List Bool := fun (x8 : List Bool) => List.ofFn fun (x9 : Fin (26 : ℕ)) => x8.getD (↑(x7 x9)) Bool.false;         Finset.image x8 x1 = x1 ∧ Finset.image x8 x2 = x2 := by
    -- Collineation witnesses and their verification from pull request 11945.


    let Coll :=
      {f : Equiv.Perm (Fin 13) × Equiv.Perm (Fin 13) //
        ∀ p l : Fin 13, f.1 p ∈ singerLines3 (f.2 l) ↔ p ∈ singerLines3 l}

    let collPoint (c : Coll) : Equiv.Perm (Fin 13) := c.val.1
    let collLine (c : Coll) : Equiv.Perm (Fin 13) := c.val.2

    have collPres (c : Coll) (p l : Fin 13) :
        (collPoint c) p ∈ singerLines3 ((collLine c) l) ↔ p ∈ singerLines3 l := c.property p l

    have collPresSymm (c : Coll) (p l : Fin 13) :
        (collPoint c).symm p ∈ singerLines3 ((collLine c).symm l) ↔ p ∈ singerLines3 l := by
      have h := (collPres c) ((collPoint c).symm p) ((collLine c).symm l)
      simpa using h.symm

    let collId : Coll := ⟨(Equiv.refl _, Equiv.refl _), fun _ _ => Iff.rfl⟩

    let collComp (c2 c1 : Coll) : Coll :=
      ⟨((collPoint c1).trans (collPoint c2), (collLine c1).trans (collLine c2)), fun p l =>
        ((collPres c2) ((collPoint c1) p) ((collLine c1) l)).trans ((collPres c1) p l)⟩

    have mem_singerLines3_add (a p l : Fin 13) :
        p + a ∈ singerLines3 (l + a) ↔ p ∈ singerLines3 l := by
      revert a p l; (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))

    have mem_singerLines3_neg (p l : Fin 13) :
        p ∈ singerLines3 l ↔ -l ∈ singerLines3 (-p) := by
      revert p l; (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))

    let collShift (a : Fin 13) : Coll :=
      ⟨(Equiv.addRight a, Equiv.addRight a), fun p l => mem_singerLines3_add a p l⟩

    let collDual (c : Coll) : Coll := by
      refine ⟨((Equiv.neg (Fin 13)).trans ((collLine c).trans (Equiv.neg (Fin 13))),
        (Equiv.neg (Fin 13)).trans ((collPoint c).trans (Equiv.neg (Fin 13)))), ?_⟩
      intro p l
      change -((collLine c) (-p)) ∈ singerLines3 (-((collPoint c) (-l))) ↔ p ∈ singerLines3 l
      rw [mem_singerLines3_neg, neg_neg, neg_neg, (collPres c), ← mem_singerLines3_neg]

    let invFn (f : Fin 13 → Fin 13) (y : Fin 13) : Fin 13 :=
      ((List.finRange 13).find? fun x => f x == y).getD 0

    let collOfFn (fp fl : Fin 13 → Fin 13)
        (hpl : ∀ x : Fin 13, invFn fp (fp x) = x)
        (hpr : ∀ y : Fin 13, fp (invFn fp y) = y)
        (hll : ∀ x : Fin 13, invFn fl (fl x) = x)
        (hlr : ∀ y : Fin 13, fl (invFn fl y) = y)
        (hpres : ∀ p l : Fin 13, fp p ∈ singerLines3 (fl l) ↔ p ∈ singerLines3 l) : Coll :=
      ⟨(⟨fp, invFn fp, hpl, hpr⟩, ⟨fl, invFn fl, hll, hlr⟩), hpres⟩

    let fnFrob (x : Fin 13) : Fin 13 := 3 * x

    let colFrob : Coll :=
      collOfFn fnFrob fnFrob (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel)))

    let colFrob2 : Coll := collComp colFrob colFrob

    let fnOfList (l : List ℕ) (x : Fin 13) : Fin 13 :=
      Fin.ofNat 13 (l.getD x.val 0)

    let colP2 : Coll :=
      collOfFn (fnOfList [0,2,1,12,4,7,6,5,9,8,10,11,3])
               (fnOfList [12,1,11,3,4,6,5,9,8,7,10,2,0])
               (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel)))

    let colP4 : Coll :=
      collOfFn (fnOfList [0,2,10,12,1,9,7,3,6,8,4,5,11])
               (fnOfList [12,1,9,11,0,6,7,3,5,8,4,2,10])
               (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel)))

    let colP7 : Coll :=
      collOfFn (fnOfList [0,2,6,12,9,3,5,1,11,8,7,4,10])
               (fnOfList [12,6,3,9,0,2,5,11,8,7,4,1,10])
               (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel)))

    let colL2 : Coll :=
      collOfFn (fnOfList [0,8,1,2,5,4,11,7,9,12,6,10,3])
               (fnOfList [12,5,1,2,4,8,11,6,9,3,10,7,0])
               (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel)))

    let colL7 : Coll :=
      collOfFn (fnOfList [0,8,3,2,7,5,6,4,1,12,10,11,9])
               (fnOfList [12,7,2,6,4,5,3,1,11,9,10,8,0])
               (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))) (by (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel)))

    have exists_pt_to_01 (d : Fin 13) (hd : d ≠ 0) :
        ∃ c : Coll, (collPoint c) 0 = 0 ∧ (collPoint c) d = 1 := by
      fin_cases d
      · exact absurd rfl hd
      · exact ⟨collId, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨colP2, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨colFrob2, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨colP4, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨collComp colP2 colFrob, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨collComp colP2 colFrob2, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨colP7, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨collComp colP7 colFrob2, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨colFrob, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨collComp colP4 colFrob, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨collComp colP7 colFrob, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩
      · exact ⟨collComp colP4 colFrob2, by change (0 : Fin 13) = 0; rfl, by change (1 : Fin 13) = 1; rfl⟩

    have exists_pt_ln (d : Fin 13) :
        ∃ c : Coll, (collPoint c) 0 = 0 ∧ ((collLine c) d = 0 ∨ (collLine c) d = 1) := by
      fin_cases d
      · exact ⟨collId, by change (0 : Fin 13) = 0; rfl, Or.inl (by change (0 : Fin 13) = 0; rfl)⟩
      · exact ⟨collId, by change (0 : Fin 13) = 0; rfl, Or.inr (by change (1 : Fin 13) = 1; rfl)⟩
      · exact ⟨colL2, by change (0 : Fin 13) = 0; rfl, Or.inr (by change (1 : Fin 13) = 1; rfl)⟩
      · exact ⟨colFrob2, by change (0 : Fin 13) = 0; rfl, Or.inr (by change (1 : Fin 13) = 1; rfl)⟩
      · exact ⟨colP4, by change (0 : Fin 13) = 0; rfl, Or.inl (by change (0 : Fin 13) = 0; rfl)⟩
      · exact ⟨collComp colL2 colFrob, by change (0 : Fin 13) = 0; rfl, Or.inr (by change (1 : Fin 13) = 1; rfl)⟩
      · exact ⟨collComp colL2 colFrob2, by change (0 : Fin 13) = 0; rfl, Or.inr (by change (1 : Fin 13) = 1; rfl)⟩
      · exact ⟨colL7, by change (0 : Fin 13) = 0; rfl, Or.inr (by change (1 : Fin 13) = 1; rfl)⟩
      · exact ⟨collComp colL7 colFrob2, by change (0 : Fin 13) = 0; rfl, Or.inr (by change (1 : Fin 13) = 1; rfl)⟩
      · exact ⟨colFrob, by change (0 : Fin 13) = 0; rfl, Or.inr (by change (1 : Fin 13) = 1; rfl)⟩
      · exact ⟨collComp colP4 colFrob, by change (0 : Fin 13) = 0; rfl, Or.inl (by change (0 : Fin 13) = 0; rfl)⟩
      · exact ⟨collComp colL7 colFrob, by change (0 : Fin 13) = 0; rfl, Or.inr (by change (1 : Fin 13) = 1; rfl)⟩
      · exact ⟨collComp colP4 colFrob2, by change (0 : Fin 13) = 0; rfl, Or.inl (by change (0 : Fin 13) = 0; rfl)⟩

    let collInputs (c : Coll) : Fin 26 ≃ Fin 26 :=
      (finSumFinEquiv (m := 13) (n := 13)).symm.trans
        ((Equiv.sumCongr (collPoint c) (collLine c)).trans (finSumFinEquiv (m := 13) (n := 13)))

    have collPointInput (c : Coll) (p : Fin 13) :
        (collInputs c) (Fin.castAdd 13 p) = Fin.castAdd 13 ((collPoint c) p) := by
      have h : (finSumFinEquiv (m := 13) (n := 13)).symm (Fin.castAdd 13 p) = Sum.inl p := by
        rw [Equiv.symm_apply_eq]; rfl
      change finSumFinEquiv (Sum.map (collPoint c) (collLine c) ((finSumFinEquiv (m := 13) (n := 13)).symm (Fin.castAdd 13 p))) =
        Fin.castAdd 13 ((collPoint c) p)
      rw [h]; rfl

    have collLineInput (c : Coll) (l : Fin 13) :
        (collInputs c) (Fin.natAdd 13 l) = Fin.natAdd 13 ((collLine c) l) := by
      have h : (finSumFinEquiv (m := 13) (n := 13)).symm (Fin.natAdd 13 l) = Sum.inr l := by
        rw [Equiv.symm_apply_eq]; rfl
      change finSumFinEquiv (Sum.map (collPoint c) (collLine c) ((finSumFinEquiv (m := 13) (n := 13)).symm (Fin.natAdd 13 l))) =
        Fin.natAdd 13 ((collLine c) l)
      rw [h]; rfl

    have map_ofFn_append (c : Coll) (f g : Fin 13 → Bool) :
        (List.ofFn fun i : Fin 26 => (List.ofFn f ++ List.ofFn g).getD ((collInputs c) i).val false) =
          List.ofFn (fun p : Fin 13 => f ((collPoint c) p)) ++ List.ofFn (fun l : Fin 13 => g ((collLine c) l)) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.length_ofFn] at h1
        simp only [List.getElem_ofFn]
        by_cases hi : i < 13
        · have hcast : (⟨i, h1⟩ : Fin 26) = Fin.castAdd 13 ⟨i, hi⟩ := rfl
          rw [hcast, (collPointInput c)]
          have hlt := ((collPoint c) ⟨i, hi⟩).isLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.getElem?_ofFn]
          simp only [Fin.val_castAdd, hlt, ↓reduceDIte, Option.getD_some]
          rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
        · have hi' : i - 13 < 13 := by omega
          have hnat : (⟨i, h1⟩ : Fin 26) = Fin.natAdd 13 ⟨i - 13, hi'⟩ := by
            ext; simp; omega
          rw [hnat, (collLineInput c)]
          have hlt := ((collLine c) ⟨i - 13, hi'⟩).isLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getElem?_ofFn]
          have hsub : 13 + ((collLine c) ⟨i - 13, hi'⟩).val - (List.ofFn f).length = ((collLine c) ⟨i - 13, hi'⟩).val := by simp
          simp only [Fin.val_natAdd, hsub, hlt, ↓reduceDIte, Option.getD_some]
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn]

    have map_pointLineInput (c : Coll) (p l : Fin 13) :
        (List.ofFn fun i : Fin 26 => (pointLineInput 13 13 p l).getD ((collInputs c) i).val false) =
          pointLineInput 13 13 ((collPoint c).symm p) ((collLine c).symm l) := by
      delta pointLineInput restrictInput
      rw [map_ofFn_append]
      congr 1
      · congr 1; funext q; simp [Equiv.eq_symm_apply]
      · congr 1; funext v; simp [Equiv.eq_symm_apply]

    have quad_image_mem (c : Coll) (Q : Finset (Fin 13)) :
        Q ∈ quadrangles singerLines3 → Q.image (collPoint c).symm ∈ quadrangles singerLines3 := by
      intro hQ
      delta quadrangles at hQ ⊢
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hQ ⊢
      refine ⟨by rw [Finset.card_image_of_injective _ (collPoint c).symm.injective, hQ.1], ?_⟩
      intro l
      have hcard : (Q.image (collPoint c).symm ∩ singerLines3 l).card = (Q ∩ singerLines3 ((collLine c) l)).card := by
        apply Finset.card_bij (fun p _ => (collPoint c) p)
        · intro p hp
          simp only [Finset.mem_inter, Finset.mem_image] at hp ⊢
          rcases hp with ⟨⟨q, hq, rfl⟩, hl⟩
          exact ⟨by simpa using hq, ((collPres c) _ _).mpr hl⟩
        · intro a _ b _ h; exact (collPoint c).injective h
        · intro q hq
          simp only [Finset.mem_inter] at hq
          refine ⟨(collPoint c).symm q, ?_, by simp⟩
          simp only [Finset.mem_inter, Finset.mem_image]
          exact ⟨⟨q, hq.1, rfl⟩, ((collPres c) ((collPoint c).symm q) l).mp (by simpa using hq.2)⟩
      rw [hcard]
      exact hQ.2 ((collLine c) l)

    have missLines_image (c : Coll) (Q : Finset (Fin 13)) (l : Fin 13) :
        (collLine c) l ∈ missLines singerLines3 Q ↔ l ∈ missLines singerLines3 (Q.image (collPoint c).symm) := by
      delta missLines
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left, Finset.mem_image]
      constructor
      · intro h p hp hmem
        have hp' : (collPoint c) p ∈ singerLines3 ((collLine c) l) := ((collPres c) p l).mpr hp
        apply Exists.elim hmem
        intro q hq
        have hqeq : (collPoint c) p = q := by rw [← hq.2]; simp
        exact h hp' (hqeq ▸ hq.1)
      · intro h q hq hqQ
        exact h (((collPres c) ((collPoint c).symm q) l).mp (by simpa using hq)) ⟨q, hqQ, rfl⟩

    have map_quadInput (c : Coll) (Q : Finset (Fin 13)) :
        (List.ofFn fun i : Fin 26 =>
          ((List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++
           List.ofFn fun l : Fin 13 => decide (l ∈ missLines singerLines3 Q)).getD ((collInputs c) i).val false) =
          (List.ofFn fun p : Fin 13 => decide (p ∈ Q.image (collPoint c).symm)) ++
          List.ofFn fun l : Fin 13 => decide (l ∈ missLines singerLines3 (Q.image (collPoint c).symm)) := by
      rw [map_ofFn_append]
      congr 1
      · congr 1; funext p
        simp only [Finset.mem_image]
        by_cases hp : (collPoint c) p ∈ Q
        · simp only [hp, decide_true]
          exact (decide_eq_true ⟨(collPoint c) p, hp, by simp⟩).symm
        · simp only [hp, decide_false]
          symm; apply decide_eq_false
          rintro ⟨q, hq, hqp⟩
          have : (collPoint c) p = q := by rw [← hqp]; simp
          exact hp (this ▸ hq)
      · congr 1; funext l
        simp only [missLines_image]

    have image_x1_eq (c : Coll) :
        let x1 := Finset.image (fun pl : Fin 13 × Fin 13 => pointLineInput 13 13 pl.1 pl.2) (incidences singerLines3)
        let x8 := fun (l : List Bool) => List.ofFn fun i : Fin 26 => l.getD ((collInputs c) i).val false
        Finset.image x8 x1 = x1 := by
      intro x1 x8
      ext v
      dsimp only [x1]
      delta incidences
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨⟨p, l⟩, hpl, rfl⟩, rfl⟩
        refine ⟨((collPoint c).symm p, (collLine c).symm l), ((collPresSymm c) p l).mpr hpl, ?_⟩
        exact (map_pointLineInput c p l).symm
      · rintro ⟨⟨p, l⟩, hpl, rfl⟩
        refine ⟨pointLineInput 13 13 ((collPoint c) p) ((collLine c) l),
          ⟨((collPoint c) p, (collLine c) l), ((collPres c) p l).mpr hpl, rfl⟩, ?_⟩
        dsimp only [x8]
        rw [map_pointLineInput]
        simp

    have image_x2_eq (c : Coll) :
        let x2 := Finset.image (fun Q : Finset (Fin 13) =>
          (List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++
          List.ofFn fun l : Fin 13 => decide (l ∈ missLines singerLines3 Q)) (quadrangles singerLines3)
        let x8 := fun (l : List Bool) => List.ofFn fun i : Fin 26 => l.getD ((collInputs c) i).val false
        Finset.image x8 x2 = x2 := by
      intro x2 x8
      ext v
      simp only [Finset.mem_image, x2]
      constructor
      · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
        exact ⟨Q.image (collPoint c).symm, quad_image_mem c Q hQ, (map_quadInput c Q).symm⟩
      · rintro ⟨Q, hQ, rfl⟩
        let cInv : Coll := ⟨((collPoint c).symm, (collLine c).symm), (collPresSymm c)⟩
        have hQ' : Q.image (collPoint c) ∈ quadrangles singerLines3 := by
          have := quad_image_mem cInv Q hQ
          simpa [cInv, collPoint] using this
        refine ⟨(List.ofFn fun p : Fin 13 => decide (p ∈ Q.image (collPoint c))) ++
          List.ofFn fun l : Fin 13 => decide (l ∈ missLines singerLines3 (Q.image (collPoint c))),
          ⟨Q.image (collPoint c), hQ', rfl⟩, ?_⟩
        dsimp only [x8]
        rw [map_quadInput]
        have hback : (Q.image (collPoint c)).image (collPoint c).symm = Q := by
          ext q; simp
        rw [hback]

    have main_proof :
        have x1 : Finset (List Bool) := Finset.image (fun (x1 : Fin (13 : ℕ) × Fin (13 : ℕ)) => PEqualNP.LowMerge.pointLineInput (13 : ℕ) (13 : ℕ) x1.1 x1.2) (PEqualNP.HeptadCover.incidences PEqualNP.HeptadCover.singerLines3);
        have x2 : Finset (List Bool) := Finset.image (fun (x2 : Finset (Fin (13 : ℕ))) => (List.ofFn fun (x3 : Fin (13 : ℕ)) => Decidable.decide (x3 ∈ x2)) ++ List.ofFn fun (x3 : Fin (13 : ℕ)) => Decidable.decide (x3 ∈ PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x2)) (PEqualNP.HeptadCover.quadrangles PEqualNP.HeptadCover.singerLines3);
        have x3 : ℕ → ℕ → Prop := fun (x3 x4 : ℕ) => (Min.min x3 x4, Max.max x3 x4) ∈ [((0 : ℕ), (1 : ℕ)), ((13 : ℕ), (14 : ℕ)), ((0 : ℕ), (13 : ℕ)), ((0 : ℕ), (14 : ℕ))];
        ∀ (x4 x5 : Fin (26 : ℕ)), x4 ≠ x5 →
          ∃ (x7 : Fin (26 : ℕ) ≃ Fin (26 : ℕ)), x3 ↑(x7 x4) ↑(x7 x5) ∧
            have x8 : List Bool → List Bool := fun (x8 : List Bool) => List.ofFn fun (x9 : Fin (26 : ℕ)) => x8.getD (↑(x7 x9)) Bool.false;
            Finset.image x8 x1 = x1 ∧ Finset.image x8 x2 = x2 := by
      intro x1 x2 x3 x4 x5 hne
      have hofColl : ∀ c : Coll, x3 ↑((collInputs c) x4) ↑((collInputs c) x5) →
          ∃ (x7 : Fin 26 ≃ Fin 26), x3 ↑(x7 x4) ↑(x7 x5) ∧
            have x8 : List Bool → List Bool := fun x8 => List.ofFn fun x9 : Fin 26 => x8.getD ↑(x7 x9) false;
            Finset.image x8 x1 = x1 ∧ Finset.image x8 x2 = x2 :=
        fun c hx3 => ⟨(collInputs c), hx3, image_x1_eq c, image_x2_eq c⟩
      by_cases h4 : x4.val < 13
      · let p4 : Fin 13 := ⟨x4.val, h4⟩
        have hx4 : x4 = Fin.castAdd 13 p4 := rfl
        by_cases h5 : x5.val < 13
        · let p5 : Fin 13 := ⟨x5.val, h5⟩
          have hx5 : x5 = Fin.castAdd 13 p5 := rfl
          have hdp : p5 - p4 ≠ 0 := by
            intro h; apply hne; ext
            have hpeq : p5 = p4 := sub_eq_zero.mp h
            exact (congrArg Fin.val hpeq).symm
          obtain ⟨c0, hc0, hc1⟩ := exists_pt_to_01 (p5 - p4) hdp
          let c := collComp c0 (collShift (-p4))
          apply hofColl c
          have hA : (collInputs c) x4 = Fin.castAdd 13 (0 : Fin 13) := by
            rw [hx4, (collPointInput c)]; congr 1
            change (collPoint c0) (p4 + -p4) = 0; simp [hc0]
          have hB : (collInputs c) x5 = Fin.castAdd 13 (1 : Fin 13) := by
            rw [hx5, (collPointInput c)]; congr 1
            change (collPoint c0) (p5 + -p4) = 1; rw [← sub_eq_add_neg]; exact hc1
          rw [hA, hB]; simp [x3]
        · let l5 : Fin 13 := ⟨x5.val - 13, by omega⟩
          have hx5 : x5 = Fin.natAdd 13 l5 := by ext; simp [l5]; omega
          obtain ⟨c0, hc0, hcl⟩ := exists_pt_ln (l5 - p4)
          let c := collComp c0 (collShift (-p4))
          apply hofColl c
          have hA : (collInputs c) x4 = Fin.castAdd 13 (0 : Fin 13) := by
            rw [hx4, (collPointInput c)]; congr 1
            change (collPoint c0) (p4 + -p4) = 0; simp [hc0]
          rcases hcl with h0 | h1
          · have hB : (collInputs c) x5 = Fin.natAdd 13 (0 : Fin 13) := by
              rw [hx5, (collLineInput c)]; congr 1
              change (collLine c0) (l5 + -p4) = 0; rw [← sub_eq_add_neg]; exact h0
            rw [hA, hB]; simp [x3]
          · have hB : (collInputs c) x5 = Fin.natAdd 13 (1 : Fin 13) := by
              rw [hx5, (collLineInput c)]; congr 1
              change (collLine c0) (l5 + -p4) = 1; rw [← sub_eq_add_neg]; exact h1
            rw [hA, hB]; simp [x3]
      · let l4 : Fin 13 := ⟨x4.val - 13, by omega⟩
        have hx4 : x4 = Fin.natAdd 13 l4 := by ext; simp [l4]; omega
        by_cases h5 : x5.val < 13
        · let p5 : Fin 13 := ⟨x5.val, h5⟩
          have hx5 : x5 = Fin.castAdd 13 p5 := rfl
          obtain ⟨c0, hc0, hcl⟩ := exists_pt_ln (l4 - p5)
          let c := collComp c0 (collShift (-p5))
          apply hofColl c
          have hB : (collInputs c) x5 = Fin.castAdd 13 (0 : Fin 13) := by
            rw [hx5, (collPointInput c)]; congr 1
            change (collPoint c0) (p5 + -p5) = 0; simp [hc0]
          rcases hcl with h0 | h1
          · have hA : (collInputs c) x4 = Fin.natAdd 13 (0 : Fin 13) := by
              rw [hx4, (collLineInput c)]; congr 1
              change (collLine c0) (l4 + -p5) = 0; rw [← sub_eq_add_neg]; exact h0
            rw [hA, hB]; simp [x3]
          · have hA : (collInputs c) x4 = Fin.natAdd 13 (1 : Fin 13) := by
              rw [hx4, (collLineInput c)]; congr 1
              change (collLine c0) (l4 + -p5) = 1; rw [← sub_eq_add_neg]; exact h1
            rw [hA, hB]; simp [x3]
        · let l5 : Fin 13 := ⟨x5.val - 13, by omega⟩
          have hx5 : x5 = Fin.natAdd 13 l5 := by ext; simp [l5]; omega
          have hdl : -(l5 - l4) ≠ 0 := by
            intro h; apply hne; ext
            have h1 : l5 - l4 = 0 := neg_eq_zero.mp h
            have h2 : l5 = l4 := sub_eq_zero.mp h1
            have h3 := congrArg Fin.val h2
            dsimp only [l4, l5] at h3; omega
          obtain ⟨c0, hc0, hc1⟩ := exists_pt_to_01 (-(l5 - l4)) hdl
          let c := collComp (collShift 1) (collComp (collDual c0) (collShift (-l4)))
          apply hofColl c
          have hA : (collInputs c) x4 = Fin.natAdd 13 (1 : Fin 13) := by
            rw [hx4, (collLineInput c)]; congr 1
            change -((collPoint c0) (-(l4 + -l4))) + 1 = 1
            simp [hc0]
          have hB : (collInputs c) x5 = Fin.natAdd 13 (0 : Fin 13) := by
            rw [hx5, (collLineInput c)]; congr 1
            change -((collPoint c0) (-(l5 + -l4))) + 1 = 0
            rw [← sub_eq_add_neg, hc1]; (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))
          rw [hA, hB]; simp [x3]
    exact main_proof
  let V := Fin 26

  -- Trace and model transport from pull request 22388.

  let rho (s : V → V) (i : Nat) := if h : i<26 then (s ⟨i,h⟩).val else i
  let gate (s : V → V) (g : Gate) : Gate := ⟨g.op,g.inputs.map (rho s)⟩
  let rename (s : V → V) (C : Circuit) : Circuit := ⟨C.gates.map (gate s),rho s C.output⟩

  have rho_raw (s : V → V) (v : V) : rho s v.val = (s v).val := by simp [rho]
  have rho_internal (s : V → V) {i : Nat} (h : 26 ≤ i) : rho s i = i := by simp [rho,show ¬i<26 by omega]

  let traceStep {α : Type} (node : GateOp → List α → α) (d : α) (w : List α) (g : Gate) :=
    w ++ [node g.op (g.inputs.map fun i => w.getD i d)]

  have trace_relabel {α : Type} (node : GateOp → List α → α) (d : α) (s : V → V)
      (C : Circuit) (x : V → α) (a : Nat) :
      ((rename s C).gates.foldl (traceStep node d) (List.ofFn x)).getD (rho s a) d =
        (C.gates.foldl (traceStep node d) (List.ofFn (x ∘ s))).getD a d := by
    have same (T : List α) (i : Nat) :
        (List.ofFn x ++ T).getD (rho s i) d = (List.ofFn (x ∘ s) ++ T).getD i d := by
      by_cases hi : i < 26
      · have hi' : rho s i < 26 := by simpa only [rho,dite_eq_left hi] using (s ⟨i,hi⟩).isLt
        rw [List.getD_append _ _ _ _ (by simpa using hi'),List.getD_append _ _ _ _ (by simpa using hi),
            List.getD_eq_getElem _ _ (by simpa using hi'),List.getD_eq_getElem _ _ (by simpa using hi),
            List.getElem_ofFn,List.getElem_ofFn]
        congr 1
        apply Fin.ext
        exact dite_eq_left hi
      · rw [rho_internal _ (by omega),List.getD_append_right _ _ _ _ (by simp; omega),
            List.getD_append_right _ _ _ _ (by simp; omega),List.length_ofFn,List.length_ofFn]
    have fold (gs : List Gate) (T : List α) : ∃ U : List α,
        (gs.map (gate s)).foldl (traceStep node d) (List.ofFn x ++ T) = List.ofFn x ++ U ∧
        gs.foldl (traceStep node d) (List.ofFn (x ∘ s) ++ T) = List.ofFn (x ∘ s) ++ U := by
      induction gs generalizing T with
      | nil => exact ⟨T,rfl,rfl⟩
      | cons g gs ih =>
        have val : ((g.inputs.map (rho s)).map (fun i => (List.ofFn x ++ T).getD i d)) =
            g.inputs.map (fun i => (List.ofFn (x ∘ s) ++ T).getD i d) := by
          rw [List.map_map];exact List.map_congr_left fun i _ => same T i
        obtain ⟨U,h₁,h₂⟩ := ih (T ++ [node g.op (g.inputs.map (fun i => (List.ofFn (x ∘ s) ++ T).getD i d))])
        exact ⟨U,by simpa only [List.map_cons,List.foldl_cons,traceStep,gate,val,List.append_assoc] using h₁,
          by simpa only [List.foldl_cons,traceStep,List.append_assoc] using h₂⟩
    obtain ⟨U,h₁,h₂⟩ := fold C.gates []
    simp only [List.append_nil] at h₁ h₂
    change ((C.gates.map (gate s)).foldl (traceStep node d) (List.ofFn x)).getD (rho s a) d = _
    rw [h₁,h₂]
    exact same U a

  have gate_at (s : Fin 26 → Fin 26) (C : Circuit) (i : Nat) :
      gateAt (rename s C) i = gate s (gateAt C i) := by
    delta gateAt
    dsimp only [rename]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases C.gates[i]? <;> rfl

  have rho_inj (s : Equiv.Perm (Fin 26)) : Function.Injective (rho s) := by
    have back (i : Nat) : rho s.symm (rho s i)=i := by
      by_cases h : i<26
      · change rho s.symm (if h : i < 26 then (s ⟨i,h⟩).val else i) = i
        rw [dite_eq_left h,rho_raw,s.symm_apply_apply]
      · have ge : 26 ≤ i := by omega
        rw [rho_internal s ge,rho_internal s.symm ge]
    exact Function.LeftInverse.injective back

  have preserve_model (s : Equiv.Perm (Fin 26)) (C : Circuit) (ao : IsAO2 26 C)
      (nodup : ∀ g ∈ C.gates, g.inputs.Nodup) :
      IsAO2 26 (rename s C) ∧ ∀ g ∈ (rename s C).gates, g.inputs.Nodup := by
    have raw (i j : Nat) (h : i<26+j) : rho s i<26+j := by
      by_cases hi : i<26
      · have : rho s i < 26 := by simpa only [rho,dite_eq_left hi] using (s ⟨i,hi⟩).isLt
        omega
      · rw [rho_internal _ (by omega)];exact h
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro g hg; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg; exact ao.1 q hq
    · intro j hj i hi
      rw [gate_at] at hi
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
      exact raw _ _ (ao.2.1 j (by simpa [rename] using hj) k hk)
    · intro g hg; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
      simpa [gate] using ao.2.2 q hq
    · intro g hg; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
      exact (nodup q hq).map (rho_inj s)


  let pullback (s : V ≃ V) (x : List Bool) : List Bool :=
    List.ofFn fun i : V => x.getD (s i).val false

  have ofFn_recover (x : List Bool) (hx : x.length = 26) :
      (List.ofFn fun i : V => x.getD i.val false) = x := by
    apply List.ext_getElem
    · simp [hx]
    · intro i hi hi'
      simp only [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ hi'

  have val_relabel (s : V ≃ V) (C : Circuit) (x : List Bool) (hx : x.length = 26)
      (a : ℕ) (ha : 26 ≤ a) :
      val (rename s C).gates x a = val C.gates (pullback s x) a := by
    have h := trace_relabel GateOp.eval false s C (fun i => x.getD i.val false) a
    rw [rho_internal _ ha, ofFn_recover x hx] at h
    exact h

  have avoid_relabel (s : V ≃ V) (C : Circuit) (a : ℕ) (ha : 26 ≤ a)
      (h : ∀ g ∈ C.gates, a ∉ g.inputs) :
      ∀ g ∈ (rename s C).gates, a ∉ g.inputs := by
    intro g hg hr
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    obtain ⟨u,hu,he⟩ := List.mem_map.mp hr
    have hh : rho s u = rho s a := he.trans (rho_internal s ha).symm
    exact h f hf (rho_inj s hh ▸ hu)


  let positives : Finset (List Bool) :=
    (incidences singerLines3).image (fun e => PEqualNP.LowMerge.pointLineInput 13 13 e.1 e.2)

  let negatives : Finset (List Bool) :=
    (quadrangles singerLines3).image (fun Q => (List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++
      (List.ofFn fun l : Fin 13 => decide (l ∈ missLines singerLines3 Q)))

  have incidence_eq : ∀ p l : Fin 13, p ∈ singerLines3 l ↔ p - l ∈ D := by
    (first | rfl | (first | (dsimp (config := { zetaDelta := true }) only; decide +kernel) | decide +kernel))

  have quadrangle_eq (Q : Finset (Fin 13)) :
      Q ∈ quadrangles singerLines3 ↔ good Q := by
    have hf (l : Fin 13) :
        Q ∩ singerLines3 l = Q.filter (fun p => p-l ∈ D) := by
      ext p
      simp [incidence_eq]
    delta quadrangles
    simp [hf, good]

  -- The two descriptions of the negative tests are related as in pull request 10238.

  have neg_input_eq (Q : Finset (Fin 13)) :
      ((List.ofFn fun p : Fin 13 => decide (p ∈ Q)) ++
        List.ofFn fun l : Fin 13 => decide (l ∈ missLines singerLines3 Q)) = quadInput Q := by
    have h :
        (fun l : Fin 13 => decide (l ∈ missLines singerLines3 Q)) =
          (fun l : Fin 13 => decide (∀ p ∈ Q, p-l ∉ D)) := by
      funext l
      apply decide_eq_decide.mpr
      delta missLines
      simp [Finset.disjoint_right, incidence_eq]
    unfold quadInput
    rw [h]

  have positive_eq (x : List Bool) : x ∈ positives ↔ positive x := by
    dsimp only [positives]
    delta incidences
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨p,l⟩,hp,rfl⟩
      exact ⟨p,l,(incidence_eq _ _).mp hp,rfl⟩
    · rintro ⟨p,l,h,rfl⟩
      exact ⟨(p,l),(incidence_eq _ _).mpr h,rfl⟩

  have negative_eq (x : List Bool) : x ∈ negatives ↔ negative x := by
    simp only [negatives, Finset.mem_image, neg_input_eq, quadrangle_eq]
    constructor
    · rintro ⟨Q,hQ,he⟩
      exact ⟨Q,hQ,he.symm⟩
    · rintro ⟨Q,hQ,he⟩
      exact ⟨Q,hQ,he.symm⟩

  let firstInputs (C : Circuit) : ℕ × ℕ :=
    let xs := (gateAt C 0).inputs
    (min (xs.getD 0 0) (xs.getD 1 0), max (xs.getD 0 0) (xs.getD 1 0))

  have first_ne {C : Circuit} (h : Ordered 26 C.gates) (size : 0 < C.size) :
      ∃ p q : V, p ≠ q ∧ (gateAt C 0).inputs = [p.val,q.val] := by
    have hz : 0 < C.gates.length := size
    have hh := h 0 hz
    obtain ⟨_,p,q,he,hd,hp,hq⟩ := hh
    have hp' : p < 26 := by omega
    have hq' : q < 26 := by omega
    refine ⟨⟨p,hp'⟩,⟨q,hq'⟩,fun h => hd (congrArg Fin.val h),?_⟩
    rw [show gateAt C 0 = C.gates[0] from List.getD_eq_getElem _ _ hz, he]

  have canonicalFirst (C : Circuit) (a b : ℕ) (hC : IsAO2 26 C)
      (hNodup : ∀ g ∈ C.gates, g.inputs.Nodup) (ha : 26 ≤ a) (hb : 26 ≤ b)
      (hUses : ∀ g ∈ C.gates, a ∉ g.inputs ∧ b ∉ g.inputs)
      (hFit : Separates positive negative C.gates a b) (hnonempty : 0 < C.size) :
      ∃ E : Circuit, IsAO2 26 E ∧ (∀ g ∈ E.gates, g.inputs.Nodup) ∧ E.size = C.size ∧
        (∀ g ∈ E.gates, a ∉ g.inputs ∧ b ∉ g.inputs) ∧ Separates positive negative E.gates a b ∧
        firstInputs E ∈ [(0,1),(13,14),(0,13),(0,14)] := by
    obtain ⟨p,q,hne,hreads⟩ := first_ne (ofAO hC hNodup) hnonempty
    have hperm : ∃ s : V ≃ V, (min (s p).val (s q).val,max (s p).val (s q).val) ∈
        [(0,1),(13,14),(0,13),(0,14)] ∧
          Finset.image (pullback s) positives = positives ∧
          Finset.image (pullback s) negatives = negatives :=
      firstGatePermutations p q hne
    obtain ⟨s,hfirst,hPos,hNeg⟩ := hperm
    let E := rename s C
    obtain ⟨hE,hED⟩ := preserve_model s C hC hNodup
    have len : E.size = C.size := List.length_map (gate s)
    have hnRe : ∀ g ∈ E.gates, a ∉ g.inputs ∧ b ∉ g.inputs :=
      fun g hg => ⟨avoid_relabel s C a ha (fun f hf => (hUses f hf).1) g hg,
        avoid_relabel s C b hb (fun f hf => (hUses f hf).2) g hg⟩
    have closureP (x : List Bool) (hx : positive x) : positive (pullback s x) :=
      (positive_eq _).mp (hPos ▸ Finset.mem_image_of_mem _ ((positive_eq _).mpr hx))
    have closureN (x : List Bool) (hx : negative x) : negative (pullback s x) :=
      (negative_eq _).mp (hNeg ▸ Finset.mem_image_of_mem _ ((negative_eq _).mpr hx))
    have ontoP (x : List Bool) (hx : positive x) : ∃ y, positive y ∧ pullback s y = x := by
      have hmem : x ∈ Finset.image (pullback s) positives := hPos.symm ▸ (positive_eq _).mpr hx
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hmem
      exact ⟨y,(positive_eq _).mp hy,he⟩
    have evals (x : List Bool) (hx : positive x ∨ negative x) :
        val E.gates x a = val C.gates (pullback s x) a ∧
        val E.gates x b = val C.gates (pullback s x) b :=
      ⟨val_relabel s C x (test_length x hx) a ha, val_relabel s C x (test_length x hx) b hb⟩
    have hfit' : Separates positive negative E.gates a b := by
      refine ⟨?_,?_,?_,?_⟩
      · intro x hx
        rw [(evals x (.inl hx)).1, (evals x (.inl hx)).2]
        exact hFit.1 _ (closureP x hx)
      · intro x hx
        rw [(evals x (.inr hx)).1, (evals x (.inr hx)).2]
        exact hFit.2.1 _ (closureN x hx)
      · obtain ⟨x,hx,ha,hb⟩ := hFit.2.2.1
        obtain ⟨y,hy,he⟩ := ontoP x hx
        have h := evals y (.inl hy)
        rw [he] at h
        exact ⟨y,hy,h.1.trans ha,h.2.trans hb⟩
      · obtain ⟨x,hx,ha,hb⟩ := hFit.2.2.2
        obtain ⟨y,hy,he⟩ := ontoP x hx
        have h := evals y (.inl hy)
        rw [he] at h
        exact ⟨y,hy,h.1.trans ha,h.2.trans hb⟩
    refine ⟨E,hE,hED,len,hnRe,hfit',?_⟩
    unfold firstInputs E
    rw [gate_at]
    simp only [gate, hreads, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, rho_raw]
    exact hfirst
  intro _ _ _ C k a b hC hND hOut hGate ha hb hPos hNeg hA hB
  have hord := ofAO hC hND
  obtain ⟨hk, hab, hak, hbk⟩ := gateArgs hord hGate
  let gs := C.gates.take k
  let post := C.gates.drop k
  have hlen : gs.length = k := by simp [gs, min_eq_left hk.le]
  have hsplit : gs ++ post = C.gates := List.take_append_drop _ _
  have hpre := ordered_prefix (hsplit.symm ▸ hord)
  let preC : Circuit := ⟨gs, b⟩
  have hshape : IsAO2 26 preC ∧ ∀ g ∈ preC.gates, g.inputs.Nodup := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro g hg
      exact (ordered_shape hpre hg).1
    · intro i hi w hw
      change i < gs.length at hi
      have he : gateAt preC i = gs[i] := List.getD_eq_getElem _ _ hi
      obtain ⟨_,r,s,hargs,_,hr,hs⟩ := hpre i hi
      rw [he, hargs] at hw
      simp at hw
      rcases hw with rfl | rfl <;> assumption
    · intro g hg
      exact (ordered_shape hpre hg).2
    · intro g hg
      obtain ⟨_,_,_,r,s,hargs,hd,_,_⟩ := ordered_mem hpre hg
      simpa [hargs] using hd
  have preSize : preC.size = k := hlen
  have hval (x : List Bool) (hx : positive x ∨ negative x) :
      val gs x a = val C.gates x a ∧ val gs x b = val C.gates x b := by
    rw [← hsplit]
    have h : x.length + gs.length = 26+k := by rw [test_length x hx, hlen]
    exact ⟨(val_prefix _ _ _ _ (by rwa [h])).symm, (val_prefix _ _ _ _ (by rwa [h])).symm⟩
  have prePos : ∀ x ∈ positives, ((preC.wires x).getD a false || (preC.wires x).getD b false) = true := by
    intro x hx
    have hp := (positive_eq x).mp hx
    change (val gs x a || val gs x b) = true
    rw [(hval _ (.inl hp)).1, (hval _ (.inl hp)).2, ← outOr hord hOut hGate (test_length _ (.inl hp))]
    obtain ⟨p,l,h,rfl⟩ := hp
    exact (hPos p l).trans (decide_eq_true h)
  have preNeg : ∀ x ∈ negatives, ((preC.wires x).getD a false || (preC.wires x).getD b false) = false := by
    intro x hx
    have hn := (negative_eq x).mp hx
    change (val gs x a || val gs x b) = false
    rw [(hval _ (.inr hn)).1, (hval _ (.inr hn)).2, ← outOr hord hOut hGate (test_length _ (.inr hn))]
    obtain ⟨Q,h,rfl⟩ := hn
    exact hNeg Q h.1 h.2
  have preA : ∃ x ∈ positives, (preC.wires x).getD a false = true ∧ (preC.wires x).getD b false = false := by
    obtain ⟨p,l,h,hA,hB⟩ := hA
    have hp : positive (pairInput p l) := ⟨p,l,h,rfl⟩
    refine ⟨pairInput p l,(positive_eq _).mpr hp,?_,?_⟩
    · exact (hval _ (.inl hp)).1.trans hA
    · exact (hval _ (.inl hp)).2.trans hB
  have preB : ∃ x ∈ positives, (preC.wires x).getD b false = true ∧ (preC.wires x).getD a false = false := by
    obtain ⟨p,l,h,hB,hA⟩ := hB
    have hp : positive (pairInput p l) := ⟨p,l,h,rfl⟩
    refine ⟨pairInput p l,(positive_eq _).mpr hp,?_,?_⟩
    · exact (hval _ (.inl hp)).2.trans hB
    · exact (hval _ (.inl hp)).1.trans hA
  obtain ⟨E,u,v,hE,hED,hcap,hu,huv,hv,hnoread,hFit⟩ :=
    hNormalize preC a b hshape.1 hshape.2 ha hb hab (by rwa [preSize]) (by rwa [preSize])
      ⟨prePos,preNeg,preA,preB⟩
  have hsep : Separates positive negative E.gates u v := by
    refine ⟨fun x hx => hFit.1 x ((positive_eq x).mpr hx),
      fun x hx => hFit.2.1 x ((negative_eq x).mpr hx), ?_, ?_⟩
    · obtain ⟨x,hx,hU,hV⟩ := hFit.2.2.1
      exact ⟨x,(positive_eq _).mp hx,hU,hV⟩
    · obtain ⟨x,hx,hV,hU⟩ := hFit.2.2.2
      exact ⟨x,(positive_eq _).mp hx,hU,hV⟩
  have hnonempty : 0 < E.size := by omega
  obtain ⟨F,hF,hFD,hsz,hRead,hFitF,hFirst⟩ :=
    canonicalFirst E u v hE hED hu (by omega) hnoread hsep hnonempty
  have hLast : v + 1 = 26 + F.size := by rw [hsz]; exact hv
  have pos : ∀ x ∈ positives, ((F.wires x).getD u false || (F.wires x).getD v false) = true :=
    fun x hx => hFitF.1 x ((positive_eq x).mp hx)
  have neg : ∀ x ∈ negatives, ((F.wires x).getD u false || (F.wires x).getD v false) = false :=
    fun x hx => hFitF.2.1 x ((negative_eq x).mp hx)
  have wA : ∃ x ∈ positives, (F.wires x).getD u false = true ∧ (F.wires x).getD v false = false := by
    obtain ⟨x,hx,hU,hV⟩ := hFitF.2.2.1
    exact ⟨x,(positive_eq x).mpr hx,hU,hV⟩
  have wB : ∃ x ∈ positives, (F.wires x).getD v false = true ∧ (F.wires x).getD u false = false := by
    obtain ⟨x,hx,hU,hV⟩ := hFitF.2.2.2
    exact ⟨x,(positive_eq x).mpr hx,hV,hU⟩
  have hlow : 63 ≤ F.size := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFirst
    rcases hFirst with h | h | h | h
    · refine hSame F u v hF hFD hu huv hLast hRead ?_ pos neg wA wB
      exact List.mem_cons.mpr (.inl h)
    · refine hSame F u v hF hFD hu huv hLast hRead ?_ pos neg wA wB
      exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr h))
    · exact hInc F u v hF hFD hu huv hLast hRead h pos neg wA wB
    · exact hNon F u v hF hFD hu huv hLast hRead h pos neg wA wB
  change k < C.size at hk
  omega
