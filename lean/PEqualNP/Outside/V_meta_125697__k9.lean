import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125697__k9

private abbrev hcs6Target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (18429010668079317135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

section hcuCert
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def hcuWords : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

private def hcuBit (r w : Nat) : Bool := w.testBit r

private def hcuTarget : (Fin 6 → Bool) → Bool := hcs6Target

private def hcuInputOk (x : Fin 6 → Bool) : Prop :=
  hcuBit (tableIndex x) 18446744073709551615 = true ∧
    hcuWords.map (hcuBit (tableIndex x)) = List.ofFn x ∧
    hcuBit (tableIndex x) 18429010668079317135 = hcuTarget x

private theorem hcuRows : ∀ a b c d e f : Bool, hcuInputOk ![a, b, c, d, e, f] := by
  unfold hcuInputOk
  decide +kernel

private theorem hcuAll (P : (Fin 6 → Bool) → Prop)
    (h : ∀ a b c d e f : Bool, P ![a, b, c, d, e, f]) (x : Fin 6 → Bool) : P x := by
  have he : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  exact he ▸ h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

private def hcuAllowed : GateOp → Bool
  | .and | .or => true
  | .not => true
  | _ => false

private def hcuLegal (g : Gate) : Bool :=
  hcuAllowed g.op && decide (g.inputs.length ≤ 2)

private theorem hcuBasis (C : Circuit) (ok : C.gates.all hcuLegal = true) : FanInTwo C := by
  intro g hg
  have ha := List.all_eq_true.mp ok g hg
  obtain ⟨op, js⟩ := g
  cases op <;> simp_all [hcuLegal, hcuAllowed]

private def hcuWordOp : GateOp → List Nat → Nat
  | .and, vs => vs.foldr (· &&& ·) 18446744073709551615
  | .or, vs => vs.foldr (· ||| ·) 0
  | .not, vs => vs.headD 0 ^^^ 18446744073709551615
  | _, _ => 0

private theorem hcuWordAt (r : Nat) (hr : hcuBit r 18446744073709551615 = true)
    (op : GateOp) (vs : List Nat) (h : hcuAllowed op = true) :
    hcuBit r (hcuWordOp op vs) = op.eval (vs.map (hcuBit r)) := by
  cases op with
  | and =>
    induction vs with
    | nil => exact hr
    | cons a t ih => exact (Nat.testBit_and _ _ _).trans (congrArg (fun b => hcuBit r a && b) ih)
  | or =>
    induction vs with
    | nil => exact Nat.zero_testBit r
    | cons a t ih => exact (Nat.testBit_or _ _ _).trans (congrArg (fun b => hcuBit r a || b) ih)
  | not =>
    change Nat.testBit 18446744073709551615 r = true at hr
    cases vs <;> simp [hcuWordOp, hcuBit, GateOp.eval, hr]
  | mod _ => cases h
  | maj => cases h

private theorem hcuGet (w : List Nat) (r i : Nat) :
    (w.map (hcuBit r)).getD i false = hcuBit r (w.getD i 0) := by
  simpa only [hcuBit, Nat.zero_testBit] using (List.getD_map w 0 (n := i) (hcuBit r))

private def hcuStep (w : List Nat) (g : Gate) : List Nat :=
  w ++ [hcuWordOp g.op (g.inputs.map fun i => w.getD i 0)]

private def hcuBoolStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem hcuStepAt (r : Nat) (hr : hcuBit r 18446744073709551615 = true) (w : List Nat)
    (g : Gate) (hg : hcuAllowed g.op = true) :
    (hcuStep w g).map (hcuBit r) = hcuBoolStep (w.map (hcuBit r)) g := by
  simp only [hcuStep, hcuBoolStep, List.map_append, List.map_cons, List.map_nil,
    hcuWordAt r hr g.op _ hg, List.map_map, Function.comp_def, hcuGet]

private theorem hcuRun (r : Nat) (hr : hcuBit r 18446744073709551615 = true) (gs : List Gate)
    (w : List Nat) (ok : gs.all hcuLegal = true) :
    (gs.foldl hcuStep w).map (hcuBit r) = gs.foldl hcuBoolStep (w.map (hcuBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have ⟨hg, hs⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.foldl_cons, List.foldl_cons, ih _ hs, hcuStepAt r hr _ _ (Bool.and_eq_true_iff.mp hg).1]

private def hcuCircuit : Circuit := ⟨[⟨.or, [3, 4]⟩,
   ⟨.or, [2, 6]⟩,
   ⟨.or, [0, 4]⟩,
   ⟨.not, [7]⟩,
   ⟨.and, [2, 8]⟩,
   ⟨.and, [1, 10]⟩,
   ⟨.or, [9, 11]⟩,
   ⟨.and, [3, 5]⟩,
   ⟨.or, [12, 13]⟩], 14⟩

private theorem hcuMask : (hcuCircuit.gates.foldl hcuStep hcuWords).getD hcuCircuit.output 0
    = 18429010668079317135 := by decide +kernel

lemma hcs6Upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (hcs6Target) 9 := by
  have ok : hcuCircuit.gates.all hcuLegal = true := by decide +kernel
  refine ⟨hcuCircuit, hcuBasis _ ok, by decide +kernel, ?_⟩
  intro x
  obtain ⟨hr, hin, ht⟩ := hcuAll hcuInputOk hcuRows x
  have h := hcuRun (tableIndex x) hr hcuCircuit.gates hcuWords ok
  change (hcuCircuit.gates.foldl hcuBoolStep (List.ofFn x)).getD hcuCircuit.output false = hcuTarget x
  calc
    _ = hcuBit (tableIndex x) 18429010668079317135 := by rw [← hin, ← h, hcuGet, hcuMask]
    _ = hcuTarget x := ht

end hcuCert

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def hcsStep (l : List Bool) (g : Gate) : List Bool :=
  l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]

private def hcsBits (u : Nat) (i : Fin 6) : Bool := u.testBit i

private theorem hcsKeep (a : List Bool) (v : Bool) (j : Nat) (hne : j ≠ a.length) :
    (a ++ [v]).getD j false = a.getD j false := by
  by_cases h : j < a.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]
  · have h₁ : a.length + 1 ≤ j := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa using h₁), List.getElem?_eq_none (by omega)]

private def hcsMoves {m : Nat} (W : List (BitVec m)) : List (BitVec m) :=
  ((W.flatMap fun a => (~~~a) :: W.flatMap (fun b => [a &&& b, a ||| b])).eraseDups).filter
    (fun c => !W.contains c)

private def hcsCan {m : Nat} (t : BitVec m) : Nat → List (BitVec m) → Bool
  | 0, W => W.contains t
  | d + 1, W => W.contains t || (hcsMoves W).any (fun c => hcsCan t d (c :: W))

private theorem hcsCanStep {m : Nat} (t : BitVec m) (d : Nat) (W : List (BitVec m)) :
    hcsCan t d W = true → hcsCan t (d + 1) W = true := by
  induction d generalizing W with
  | zero =>
    intro h
    simp only [hcsCan, Bool.or_eq_true] at *
    exact Or.inl h
  | succ d ih =>
    intro h
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨c, hc, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, ih _ h⟩

private theorem hcsCanLe {m : Nat} (t : BitVec m) (W : List (BitVec m)) {i j : Nat}
    (hi : i ≤ j) (h : hcsCan t i W = true) : hcsCan t j W = true := by
  induction hi with
  | refl => exact h
  | step h ih => exact hcsCanStep t _ _ ih

private def hcsModels {m : Nat} (W : List (BitVec m)) (a : Fin m → List Bool) : Prop :=
  ∀ j : Nat, ∃ v ∈ W, ∀ r : Fin m, v.getLsbD r = (a r).getD j false

private def hcsMade {m : Nat} (W : List (BitVec m)) (v : BitVec m) : Prop :=
  v ∈ W ∨ (∃ x ∈ W, v = ~~~x) ∨ ∃ x ∈ W, ∃ y ∈ W, v = x &&& y ∨ v = x ||| y

private theorem hcsMadeMove {m : Nat} (W : List (BitVec m)) (v : BitVec m)
    (made : hcsMade W v) (notmem : v ∉ W) : v ∈ hcsMoves W := by
  simp only [hcsMoves, List.mem_filter, List.mem_eraseDups, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨?_, notmem⟩
  rcases made with hm | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact False.elim (notmem hm)
  · exact ⟨x, hx, Or.inl rfl⟩
  · exact ⟨x, hx, Or.inr ⟨y, hy, hv⟩⟩

private theorem hcsMoveMade {m : Nat} (W : List (BitVec m)) (v : BitVec m)
    (h : v ∈ hcsMoves W) : hcsMade W v := by
  simp only [hcsMoves, List.mem_filter, List.mem_eraseDups, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at h
  obtain ⟨x, hx, hh⟩ := h.1
  rcases hh with hh | ⟨y, hy, hv⟩
  · exact Or.inr (Or.inl ⟨x, hx, hh⟩)
  · exact Or.inr (Or.inr ⟨x, hx, y, hy, hv⟩)

private theorem hcsGateColumn {m : Nat} (g : Gate) (W : List (BitVec m)) (z : 0 ∈ W)
    (a : Fin m → List Bool) (model : hcsModels W a)
    (allowed : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ c, hcsMade W c ∧ ∀ r : Fin m, c.getLsbD r =
      g.op.eval (g.inputs.map fun i => (a r).getD i false) := by
  have ho : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := allowed.1
  have l := allowed.2
  rcases g with ⟨o, I⟩
  change o = GateOp.and ∨ o = GateOp.or ∨ o = GateOp.not at ho
  cases I with
  | nil =>
    rcases ho with h | h | h
    · exact ⟨~~~(0 : BitVec m), Or.inr (Or.inl ⟨0, z, rfl⟩), fun r => by simp [h, r.isLt, GateOp.eval]⟩
    · exact ⟨0, Or.inl z, fun r => by simp [h, GateOp.eval]⟩
    · exact ⟨~~~(0 : BitVec m), Or.inr (Or.inl ⟨0, z, rfl⟩), fun r => by simp [h, r.isLt, GateOp.eval]⟩
  | cons i I =>
    obtain ⟨x, hx, ex⟩ := model i
    cases I with
    | nil =>
      rcases ho with h | h | h
      · exact ⟨x, Or.inl hx, fun r => by simpa [h, GateOp.eval] using ex r⟩
      · exact ⟨x, Or.inl hx, fun r => by simpa [h, GateOp.eval] using ex r⟩
      · exact ⟨~~~x, Or.inr (Or.inl ⟨x, hx, rfl⟩), fun r => by
          simp only [BitVec.getLsbD_not, decide_eq_true r.isLt, Bool.true_and, ex]
          simp [h, GateOp.eval]⟩
    | cons j J =>
      have he : J = [] := by simpa using l
      subst J
      obtain ⟨y, hy, ey⟩ := model j
      rcases ho with h | h | h
      · exact ⟨x &&& y, Or.inr (Or.inr ⟨x, hx, y, hy, Or.inl rfl⟩), fun r => by
          simp only [BitVec.getLsbD_and, ex, ey]
          simp [h, GateOp.eval]⟩
      · exact ⟨x ||| y, Or.inr (Or.inr ⟨x, hx, y, hy, Or.inr rfl⟩), fun r => by
          simp only [BitVec.getLsbD_or, ex, ey]
          simp [h, GateOp.eval]⟩
      · exact ⟨~~~x, Or.inr (Or.inl ⟨x, hx, rfl⟩), fun r => by
          simp only [BitVec.getLsbD_not, decide_eq_true r.isLt, Bool.true_and, ex]
          simp [h, GateOp.eval]⟩

private theorem hcsModelStep {m : Nat} (g : Gate) (n : Nat) (a : Fin m → List Bool)
    (hn : ∀ r, (a r).length = n) (W : List (BitVec m)) (model : hcsModels W a)
    (c : BitVec m) (ec : ∀ r : Fin m, c.getLsbD r = g.op.eval (g.inputs.map fun i => (a r).getD i false))
    (T : List (BitVec m)) (inc : ∀ x ∈ W, x ∈ T) (hc : c ∈ T) :
    hcsModels T (fun r => hcsStep (a r) g) := by
  intro j
  by_cases h : j = n
  · subst j
    exact ⟨c, hc, fun r => by simpa [hcsStep, ← hn r] using ec r⟩
  · obtain ⟨v, hv, he⟩ := model j
    exact ⟨v, inc v hv, fun r => by simpa only [hcsStep, hcsKeep _ _ _ (hn r ▸ h)] using he r⟩

private theorem hcsComplete {m : Nat} (t : BitVec m) (gs : List Gate) (o n : Nat)
    (a : Fin m → List Bool) (hn : ∀ r, (a r).length = n) (W : List (BitVec m))
    (hz : 0 ∈ W) (hm : hcsModels W a)
    (ha : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (ht : ∀ r : Fin m, t.getLsbD r = (gs.foldl hcsStep (a r)).getD o false) :
    hcsCan t gs.length W = true := by
  induction gs generalizing W a n with
  | nil =>
    obtain ⟨v, hv, he⟩ := hm o
    have eq : t = v := BitVec.eq_of_getLsbD_eq fun i hi => (ht ⟨i, hi⟩).trans (he ⟨i, hi⟩).symm
    simpa [eq, hcsCan] using hv
  | cons g gs ih =>
    obtain ⟨c, made, ec⟩ := hcsGateColumn g W hz a hm (ha g List.mem_cons_self)
    have hl : ∀ r, (hcsStep (a r) g).length = n + 1 := fun r => by simp [hcsStep, hn]
    have ha' := fun g' (hg : g' ∈ gs) => ha g' (List.mem_cons_of_mem _ hg)
    by_cases hc : c ∈ W
    · have h := ih (n + 1) _ hl W hz (hcsModelStep g n a hn W hm c ec W (fun _ => id) hc) ha' ht
      exact hcsCanStep t gs.length W h
    · have inW := fun x (hx : x ∈ W) => List.mem_cons_of_mem c hx
      have h := ih (n + 1) _ hl (c :: W) (inW _ hz)
        (hcsModelStep g n a hn W hm c ec _ inW List.mem_cons_self) ha' ht
      rw [List.length_cons, hcsCan, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨c, hcsMadeMove W c made hc, h⟩

private def hcsBound {m : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat) : Prop :=
  ∀ d, hcsCan t d W = true → k ≤ d

private theorem hcsNo {m : Nat} (t : BitVec m) (W : List (BitVec m)) (d : Nat)
    (none : hcsCan t d W = false) : hcsBound t W (d + 1) := by
  intro j hj
  by_contra! h
  rw [hcsCanLe t W (show j ≤ d by omega) hj] at none
  contradiction

private theorem hcsBridge {m : Nat} (t : BitVec m) (f : (Fin 6 → Bool) → Bool)
    (rows : Fin m → Nat) (cols : Fin 6 → BitVec m) (W : List (BitVec m))
    (hz : 0 ∈ W) (hc : ∀ j : Fin 6, cols j ∈ W)
    (ec : ∀ (j : Fin 6) (r : Fin m), (cols j).getLsbD r = hcsBits (rows r) j)
    (et : ∀ r : Fin m, t.getLsbD r = f (hcsBits (rows r)))
    (k : Nat) (bound : hcsBound t W k) :
    ∀ s, HasCircuitSize 6 f s → k ≤ s := by
  intro s ⟨C, fan, size, correct⟩
  let a := fun r : Fin m => List.ofFn (hcsBits (rows r))
  have hm : hcsModels W a := by
    intro j
    by_cases hj : j < 6
    · exact ⟨cols ⟨j, hj⟩, hc _, fun r => by
        simpa only [a, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj,
          Option.getD_some] using ec ⟨j, hj⟩ r⟩
    · exact ⟨0, hz, fun r => by
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_right hj,
          Option.getD_none]
        simp⟩
  have yes := hcsComplete t C.gates C.output 6 a (fun r => by simp [a]) W hz hm fan
    (fun r => (et r).trans (correct (hcsBits (rows r))).symm)
  exact (bound _ yes).trans size

private def hcsOne {m : Nat} (t : BitVec m) (W : List (BitVec m)) : Bool :=
  W.contains t || W.contains (~~~t) || W.any fun x =>
    ((x &&& t == t) && W.any (fun y => x &&& y == t)) ||
    ((x ||| t == t) && W.any (fun y => x ||| y == t))

private theorem hcsOneMade {m : Nat} (t : BitVec m) (W : List (BitVec m)) (h : hcsMade W t) :
    hcsOne t W = true := by
  simp only [hcsOne, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  rcases h with hw | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact Or.inl (Or.inl hw)
  · exact Or.inl (Or.inr (by simpa only [BitVec.not_not] using hx))
  · rcases hv with rfl | rfl
    · exact Or.inr ⟨x, hx, Or.inl ⟨by simp [← BitVec.and_assoc], y, hy, rfl⟩⟩
    · exact Or.inr ⟨x, hx, Or.inr ⟨by simp [← BitVec.or_assoc], y, hy, rfl⟩⟩

private def hcsPairs {m : Nat} : List (BitVec m) → List (BitVec m)
  | [] => []
  | x :: W => ~~~x :: ((W.flatMap (fun y => [x &&& y, x ||| y])) ++ hcsPairs W)

private theorem hcsPairsNot {m : Nat} (W : List (BitVec m)) (x : BitVec m)
    (h : x ∈ W) : ~~~x ∈ hcsPairs W := by
  induction W with
  | nil => simp at h
  | cons a W ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih h))

private theorem hcsPairsBin {m : Nat} (W : List (BitVec m)) (x y : BitVec m)
    (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) :
    x &&& y ∈ hcsPairs W ∧ x ||| y ∈ hcsPairs W := by
  induction W with
  | nil => simp at hx
  | cons a W ih =>
    have head (b : BitVec m) (hb : b ∈ W) : a &&& b ∈ hcsPairs (a :: W) ∧
        a ||| b ∈ hcsPairs (a :: W) := by
      constructor <;> apply List.mem_cons_of_mem <;> apply List.mem_append_left <;>
        apply List.mem_flatMap.mpr <;> exact ⟨b, hb, by simp⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · rcases List.mem_cons.mp hy with rfl | hyt
      · exact False.elim (hne rfl)
      · exact head y hyt
    · rcases List.mem_cons.mp hy with rfl | hyt
      · simpa only [BitVec.and_comm x y, BitVec.or_comm x y] using head x hxt
      · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (ih hxt hyt).1),
          List.mem_cons_of_mem _ (List.mem_append_right _ (ih hxt hyt).2)⟩

private def hcsQuick {m : Nat} (W : List (BitVec m)) : List (BitVec m) :=
  (hcsPairs W).filter fun c => !W.contains c

private theorem hcsQuickIn {m : Nat} (W : List (BitVec m)) (x : BitVec m)
    (hx : x ∈ hcsMoves W) : x ∈ hcsQuick W := by
  have no := (List.mem_filter.mp hx).2
  have notmem : x ∉ W := by simpa using no
  apply List.mem_filter.mpr
  refine ⟨?_, no⟩
  rcases hcsMoveMade W x hx with hm | ⟨v, hv, rfl⟩ | ⟨u, hu, v, hv, h⟩
  · exact False.elim (notmem hm)
  · exact hcsPairsNot _ _ hv
  · by_cases eq : u = v
    · subst v
      rcases h with rfl | rfl <;> simp [hu] at notmem
    · rcases h with rfl | rfl
      · exact (hcsPairsBin _ _ _ hu hv eq).1
      · exact (hcsPairsBin _ _ _ hu hv eq).2

private def hcsFast {m : Nat} (t : BitVec m) : Nat → List (BitVec m) → Bool
  | 0, W => W.contains t
  | 1, W => hcsOne t W
  | d + 2, W => W.contains t || (hcsQuick W).any (fun c => hcsFast t (d + 1) (c :: W))

private theorem hcsFaster {m : Nat} (t : BitVec m) (d : Nat) (W : List (BitVec m))
    (h : hcsCan t d W = true) : hcsFast t d W = true := by
  induction d generalizing W with
  | zero => exact h
  | succ d ih =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
    cases d with
    | zero =>
      apply hcsOneMade
      rcases h with hm | ⟨c, hc, h⟩
      · exact Or.inl (List.contains_iff_mem.mp hm)
      · have ht : t ∈ c :: W := List.contains_iff_mem.mp h
        rcases List.mem_cons.mp ht with rfl | hw
        · exact hcsMoveMade W t hc
        · exact Or.inl hw
    | succ d =>
      rw [hcsFast, Bool.or_eq_true, List.any_eq_true]
      exact h.elim Or.inl (fun ⟨x, hx, h⟩ => Or.inr ⟨x, hcsQuickIn W x hx, ih _ h⟩)

private theorem hcsNegative {m : Nat} (t : BitVec m) (W : List (BitVec m)) (d : Nat)
    (none : hcsFast t d W = false) : hcsBound t W (d + 1) := by
  intro j hj
  by_contra! h
  rw [hcsFaster _ _ _ (hcsCanLe t W (show j ≤ d by omega) hj)] at none
  contradiction


private def hcsProject (m e : Nat) := { p : BitVec m → BitVec e //
  (∀ x, p (~~~x) = ~~~(p x)) ∧ (∀ x y, p (x &&& y) = p x &&& p y) ∧
  (∀ x y, p (x ||| y) = p x ||| p y) }

private def hcsSlice {m : Nat} (start len : Nat) (fits : start + len ≤ m) : hcsProject m len :=
  ⟨(fun x => x.extractLsb' start len), (by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h : start + j < m := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, decide_eq_true hj,
      decide_eq_true h, Bool.true_and]), fun _ _ => BitVec.extractLsb'_and,
      fun _ _ => BitVec.extractLsb'_or⟩

private def hcsJoin {m a b : Nat} (hi : hcsProject m a) (lo : hcsProject m b) : hcsProject m (a + b) :=
  ⟨(fun x => hi.val x ++ lo.val x),
    (fun x => by simp only [hi.property.1, lo.property.1, BitVec.not_append]),
    (fun x y => by simp only [hi.property.2.1, lo.property.2.1, BitVec.and_append]),
    (fun x y => by simp only [hi.property.2.2, lo.property.2.2, BitVec.or_append])⟩

private def hcsPull {m e : Nat} (p : hcsProject m e) (v : BitVec m) : BitVec e := p.val v

private theorem hcsPullNot {m e : Nat} (p : hcsProject m e) (v : BitVec m) :
    hcsPull p (~~~v) = ~~~(hcsPull p v) := p.property.1 v

private theorem hcsPullAnd {m e : Nat} (p : hcsProject m e) (v w : BitVec m) :
    hcsPull p (v &&& w) = hcsPull p v &&& hcsPull p w := p.property.2.1 v w

private theorem hcsPullOr {m e : Nat} (p : hcsProject m e) (v w : BitVec m) :
    hcsPull p (v ||| w) = hcsPull p v ||| hcsPull p w := p.property.2.2 v w

private theorem hcsLiftMade {m e : Nat} (p : hcsProject m e) (W : List (BitVec m))
    (T : List (BitVec e)) (sub : ∀ x ∈ W, hcsPull p x ∈ T)
    (c : BitVec m) (h : hcsMade W c) : hcsMade T (hcsPull p c) := by
  rcases h with hw | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact Or.inl (sub _ hw)
  · exact Or.inr (Or.inl ⟨_, sub _ hx, hcsPullNot p x⟩)
  · exact Or.inr (Or.inr ⟨_, sub _ hx, _, sub _ hy,
      hv.elim (fun h => Or.inl (h ▸ hcsPullAnd p x y)) (fun h => Or.inr (h ▸ hcsPullOr p x y))⟩)

private theorem hcsMapCan {m e : Nat} (p : hcsProject m e) (t : BitVec m) (d : Nat)
    (W : List (BitVec m)) (T : List (BitVec e)) (sub : ∀ x ∈ W, hcsPull p x ∈ T)
    (h : hcsCan t d W = true) : hcsCan (hcsPull p t) d T = true := by
  induction d generalizing W T with
  | zero =>
    simp only [hcsCan, List.contains_iff_mem] at h ⊢
    exact sub t h
  | succ d ih =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with ht | ⟨c, hc, h⟩
    · exact Or.inl (List.contains_iff_mem.mpr (sub _ (List.contains_iff_mem.mp ht)))
    · have hmade := hcsLiftMade p W T sub c (hcsMoveMade W c hc)
      by_cases hmem : hcsPull p c ∈ T
      · have prog := ih (c :: W) T (by simpa using And.intro hmem sub) h
        have step := hcsCanStep (hcsPull p t) d T prog
        rwa [hcsCan, Bool.or_eq_true, List.any_eq_true] at step
      · apply Or.inr
        refine ⟨_, hcsMadeMove T _ hmade hmem, ih (c :: W) _ ?_ h⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub x hx)

private def hcsFlat {e : Nat} (v : BitVec e) : Prop := v = 0 ∨ v = BitVec.allOnes e

private theorem hcsFlatten {m e : Nat} (p : hcsProject m e) (a b : Fin m)
    (W : List (BitVec m)) (T : List (BitVec e)) (z : 0 ∈ T) (o : BitVec.allOnes e ∈ T)
    (sub : ∀ x ∈ W, hcsPull p x ∈ T)
    (flat : ∀ x ∈ W, x.getLsbD a ≠ x.getLsbD b → hcsFlat (hcsPull p x))
    (c : BitVec m) (made : hcsMade W c) (diff : c.getLsbD a ≠ c.getLsbD b) :
    hcsPull p c ∈ T := by
  rcases made with hw | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact sub c hw
  · have ne : x.getLsbD a ≠ x.getLsbD b := by
      intro he
      apply diff
      simp only [BitVec.getLsbD_not, decide_eq_true a.isLt, decide_eq_true b.isLt,
        Bool.true_and, he]
    rw [hcsPullNot]
    rcases flat x hx ne with h | h <;> simp [h] <;> first | exact z | exact o
  · have common : x.getLsbD a ≠ x.getLsbD b ∨ y.getLsbD a ≠ y.getLsbD b := by
      by_contra! h
      apply diff
      rcases hv with rfl | rfl <;> simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, h.1, h.2]
    have xmem := sub x hx
    have ymem := sub y hy
    rcases hv with rfl | rfl
    · rw [hcsPullAnd]
      rcases common with h | h
      · rcases flat x hx h with he | he <;> simp [he] <;> first | exact z | exact ymem
      · rcases flat y hy h with he | he <;> simp [he] <;> first | exact z | exact xmem
    · rw [hcsPullOr]
      rcases common with h | h
      · rcases flat x hx h with he | he <;> simp [he, o, ymem]
      · rcases flat y hy h with he | he <;> simp [he, o, xmem]

private theorem hcsDropCan {m e : Nat} (p : hcsProject m e) (a b : Fin m) (t : BitVec m)
    (diff : t.getLsbD a ≠ t.getLsbD b) (nc : ¬ hcsFlat (hcsPull p t))
    (d : Nat) (W : List (BitVec m)) (T : List (BitVec e)) (z : 0 ∈ T) (o : BitVec.allOnes e ∈ T)
    (sub : ∀ x ∈ W, hcsPull p x ∈ T)
    (flat : ∀ x ∈ W, x.getLsbD a ≠ x.getLsbD b → hcsFlat (hcsPull p x))
    (h : hcsCan t d W = true) : ∃ j < d, hcsCan (hcsPull p t) j T = true := by
  induction d generalizing W T with
  | zero =>
    have ht : t ∈ W := List.contains_iff_mem.mp h
    exact False.elim (nc (flat t ht diff))
  | succ d ih =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ht | ⟨c, hc, h⟩
    · exact False.elim (nc (flat t (List.contains_iff_mem.mp ht) diff))
    · have made := hcsMoveMade W c hc
      by_cases hm : hcsPull p c ∈ T
      · exact ⟨d, by omega, hcsMapCan p t d (c :: W) T (by simpa using And.intro hm sub) h⟩
      · have eq : c.getLsbD a = c.getLsbD b :=
          by_contra fun ne => hm (hcsFlatten p a b W T z o sub flat c made ne)
        have sub' : ∀ x ∈ c :: W, hcsPull p x ∈ hcsPull p c :: T := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (sub x hx)
        have flat' : ∀ x ∈ c :: W, x.getLsbD a ≠ x.getLsbD b → hcsFlat (hcsPull p x) := by
          intro x hx hne
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hne eq)
          · exact flat _ hx hne
        obtain ⟨j, hj, hjc⟩ := ih (c :: W) (hcsPull p c :: T) (List.mem_cons_of_mem _ z)
          (List.mem_cons_of_mem _ o) sub' flat' h
        refine ⟨j + 1, by omega, ?_⟩
        rw [hcsCan, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨_, hcsMadeMove T _ (hcsLiftMade p W T sub c made) hm, hjc⟩

private theorem hcsPeelBound {m e : Nat} (p : hcsProject m e) (a b : Fin m)
    (t : BitVec m) (W : List (BitVec m)) (u : BitVec e) (T : List (BitVec e)) (k : Nat)
    (low : hcsBound u T k)
    (check : hcsPull p t = u ∧ (t.getLsbD a ≠ t.getLsbD b ∧ u ≠ 0 ∧ u ≠ BitVec.allOnes e) ∧
      (0 ∈ T ∧ BitVec.allOnes e ∈ T) ∧ W.all (fun v =>
      let x := hcsPull p v
      T.contains x && (v.getLsbD a == v.getLsbD b || x == 0 || x == BitVec.allOnes e)) = true) :
    hcsBound t W (k + 1) := by
  obtain ⟨target, vals, bases, wires⟩ := check
  intro d h
  have nc : ¬ hcsFlat (hcsPull p t) := by
    rw [target]
    exact fun hh => hh.elim vals.2.1 vals.2.2
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true,
    beq_iff_eq] at wires
  obtain ⟨j, hj, hjc⟩ := hcsDropCan p a b t vals.1 nc d W T bases.1 bases.2
    (fun v hv => (wires v hv).1) (fun v hv ne => by
      rcases (wires v hv).2 with (he | hv) | hv
      · exact False.elim (ne he)
      · exact Or.inl hv
      · exact Or.inr hv) h
  rw [target] at hjc
  have := low j hjc
  omega

private def hcsChildren {m : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat) : List (BitVec m) → Prop
  | [] => True
  | c :: cs => hcsBound t (c :: W) k ∧ hcsChildren t W k cs

private theorem hcsChild {m : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat) (cs : List (BitVec m))
    (all : hcsChildren t W k cs) {c : BitVec m} (hc : c ∈ cs) : hcsBound t (c :: W) k := by
  induction cs with
  | nil => simp at hc
  | cons x xs ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact all.1
    · exact ih all.2 hc

private theorem hcsSplitBound {m : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat)
    (cs : List (BitVec m)) (check : t ∉ W ∧ hcsMoves W = cs)
    (all : hcsChildren t W k cs) : hcsBound t W (k + 1) := by
  obtain ⟨nt, rfl⟩ := check
  intro d h
  cases d with
  | zero => exact False.elim (nt (List.contains_iff_mem.mp h))
  | succ d =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with hm | ⟨c, hc, h⟩
    · exact False.elim (nt (List.contains_iff_mem.mp hm))
    · exact Nat.succ_le_succ (hcsChild t W k _ all hc d h)

private theorem hcsLookBound {m e : Nat} (p : hcsProject m e)
    (t : BitVec m) (W : List (BitVec m)) (u : BitVec e) (T : List (BitVec e)) (k : Nat)
    (low : hcsBound u T k)
    (check : hcsPull p t = u ∧ W.all (fun v => T.contains (hcsPull p v)) = true) : hcsBound t W k := by
  obtain ⟨target, wires⟩ := check
  intro d h
  rw [← target] at low
  exact low d (hcsMapCan p t d W T (fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp wires x hx)) h)

private theorem hcsOrderBound {m : Nat} (t : BitVec m) (W T : List (BitVec m)) (k : Nat)
    (wires : W.all T.contains = true) (low : hcsBound t T k) : hcsBound t W k := by
  let p : hcsProject m m := ⟨id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  exact hcsLookBound p t W t T k low ⟨rfl, wires⟩

private def hcsP0 : hcsProject 8 4 := (hcsJoin (hcsSlice (m := 8) 4 2 (by decide)) (hcsSlice (m := 8) 0 2 (by decide)))

private def hcsP1 : hcsProject 16 8 := (hcsSlice (m := 16) 0 8 (by decide))

private def hcsP2 : hcsProject 16 8 := (hcsSlice (m := 16) 8 8 (by decide))

private def hcsP3 : hcsProject 16 8 := (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 16) 14 1 (by decide)) (hcsSlice (m := 16) 12 1 (by decide))) (hcsJoin (hcsSlice (m := 16) 10 1 (by decide)) (hcsSlice (m := 16) 8 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 16) 6 1 (by decide)) (hcsSlice (m := 16) 4 1 (by decide))) (hcsJoin (hcsSlice (m := 16) 2 1 (by decide)) (hcsSlice (m := 16) 0 1 (by decide)))))

private def hcsP4 : hcsProject 16 8 := (hcsJoin (hcsSlice (m := 16) 8 4 (by decide)) (hcsSlice (m := 16) 0 4 (by decide)))

private def hcsP5 : hcsProject 32 16 := (hcsJoin (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 32) 31 1 (by decide)) (hcsSlice (m := 32) 29 1 (by decide))) (hcsJoin (hcsSlice (m := 32) 27 1 (by decide)) (hcsSlice (m := 32) 25 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 32) 23 1 (by decide)) (hcsSlice (m := 32) 21 1 (by decide))) (hcsJoin (hcsSlice (m := 32) 19 1 (by decide)) (hcsSlice (m := 32) 17 1 (by decide))))) (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 32) 15 1 (by decide)) (hcsSlice (m := 32) 13 1 (by decide))) (hcsJoin (hcsSlice (m := 32) 11 1 (by decide)) (hcsSlice (m := 32) 9 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 32) 7 1 (by decide)) (hcsSlice (m := 32) 5 1 (by decide))) (hcsJoin (hcsSlice (m := 32) 3 1 (by decide)) (hcsSlice (m := 32) 1 1 (by decide))))))

private def hcsP6 : hcsProject 64 32 := (hcsJoin (hcsJoin (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 64) 62 1 (by decide)) (hcsSlice (m := 64) 60 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 58 1 (by decide)) (hcsSlice (m := 64) 56 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 64) 54 1 (by decide)) (hcsSlice (m := 64) 52 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 50 1 (by decide)) (hcsSlice (m := 64) 48 1 (by decide))))) (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 64) 46 1 (by decide)) (hcsSlice (m := 64) 44 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 42 1 (by decide)) (hcsSlice (m := 64) 40 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 64) 38 1 (by decide)) (hcsSlice (m := 64) 36 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 34 1 (by decide)) (hcsSlice (m := 64) 32 1 (by decide)))))) (hcsJoin (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 64) 30 1 (by decide)) (hcsSlice (m := 64) 28 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 26 1 (by decide)) (hcsSlice (m := 64) 24 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 64) 22 1 (by decide)) (hcsSlice (m := 64) 20 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 18 1 (by decide)) (hcsSlice (m := 64) 16 1 (by decide))))) (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 64) 14 1 (by decide)) (hcsSlice (m := 64) 12 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 10 1 (by decide)) (hcsSlice (m := 64) 8 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 64) 6 1 (by decide)) (hcsSlice (m := 64) 4 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 2 1 (by decide)) (hcsSlice (m := 64) 0 1 (by decide)))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hcsLB83 : hcsBound (18429010668079317135 : BitVec 64) [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615] 9 :=
  let hcsLB1 : hcsBound (9 : BitVec 4) [0, 5, 10, 12, 15] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB2 : hcsBound (161 : BitVec 8) [0, 85, 170, 204, 240, 255] 5 :=
    hcsPeelBound hcsP0 0 2 161 [0, 85, 170, 204, 240, 255] 9 [0, 5, 10, 12, 15] 4 hcsLB1 (by decide +kernel)
  let hcsLB3 : hcsBound (60833 : BitVec 16) [21845, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [21845, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 85, 170, 204, 240, 255] 5 hcsLB2 (by decide +kernel)
  let hcsLB4 : hcsBound (9 : BitVec 4) [0, 10, 12, 15] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB5 : hcsBound (161 : BitVec 8) [0, 136, 170, 204, 240, 255] 5 :=
    hcsPeelBound hcsP0 0 2 161 [0, 136, 170, 204, 240, 255] 9 [0, 10, 12, 15] 4 hcsLB4 (by decide +kernel)
  let hcsLB6 : hcsBound (60833 : BitVec 16) [34952, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [34952, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 136, 170, 204, 240, 255] 5 hcsLB5 (by decide +kernel)
  let hcsLB7 : hcsBound (237 : BitVec 8) [0, 170, 204, 238, 240, 255] 5 :=
    hcsPeelBound hcsP0 1 3 237 [0, 170, 204, 238, 240, 255] 9 [0, 10, 12, 15] 4 hcsLB4 (by decide +kernel)
  let hcsLB8 : hcsBound (60833 : BitVec 16) [61166, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP2 2 10 60833 [61166, 0, 43690, 52428, 61680, 65280, 65535] 237 [0, 170, 204, 238, 240, 255] 5 hcsLB7 (by decide +kernel)
  let hcsLB9 : hcsBound (177 : BitVec 8) [0, 170, 204, 240, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB10 : hcsBound (60833 : BitVec 16) [24415, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [24415, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB11 : hcsBound (60833 : BitVec 16) [32896, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [32896, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB12 : hcsBound (60833 : BitVec 16) [60652, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [60652, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB13 : hcsBound (60833 : BitVec 16) [40960, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [40960, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB14 : hcsBound (60833 : BitVec 16) [65440, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [65440, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB15 : hcsBound (60833 : BitVec 16) [21845, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [21845, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB16 : hcsBound (60833 : BitVec 16) [34952, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [34952, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB17 : hcsBound (60833 : BitVec 16) [61166, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 6 7 60833 [61166, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB18 : hcsBound (60833 : BitVec 16) [64250, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [64250, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB19 : hcsBound (60833 : BitVec 16) [43520, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [43520, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB20 : hcsBound (60833 : BitVec 16) [65450, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 8 9 60833 [65450, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB21 : hcsBound (177 : BitVec 8) [0, 85, 170, 204, 240, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB22 : hcsBound (60833 : BitVec 16) [13107, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [13107, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 85, 170, 204, 240, 255] 4 hcsLB21 (by decide +kernel)
  let hcsLB23 : hcsBound (209 : BitVec 8) [0, 170, 204, 240, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB24 : hcsBound (60833 : BitVec 16) [49344, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 0 4 60833 [49344, 41120, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB25 : hcsBound (60833 : BitVec 16) [64764, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 3 7 60833 [64764, 41120, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB26 : hcsBound (161 : BitVec 8) [0, 160, 170, 204, 240, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB27 : hcsBound (60833 : BitVec 16) [52224, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP1 2 10 60833 [52224, 41120, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 160, 170, 204, 240, 255] 4 hcsLB26 (by decide +kernel)
  let hcsLB28 : hcsBound (177 : BitVec 8) [0, 170, 204, 240, 250, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB29 : hcsBound (60833 : BitVec 16) [65484, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [65484, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 250, 255] 4 hcsLB28 (by decide +kernel)
  let hcsLB30 : hcsBound (60833 : BitVec 16) [3855, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 0 4 60833 [3855, 41120, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB31 : hcsBound (60833 : BitVec 16) [61440, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 0 4 60833 [61440, 41120, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB32 : hcsBound (60833 : BitVec 16) [65520, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 8 12 60833 [65520, 41120, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB33 : hcsBound (177 : BitVec 8) [0, 15, 170, 204, 240, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB34 : hcsBound (60833 : BitVec 16) [255, 41120, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 0 1 60833 [255, 41120, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 15, 170, 204, 240, 255] 4 hcsLB33 (by decide +kernel)
  let hcsLB35 : hcsBound (60833 : BitVec 16) [41120, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsSplitBound _ _ 5 [24415, 32896, 60652, 40960, 65440, 21845, 34952, 61166, 64250, 43520, 65450, 13107, 49344, 64764, 52224, 65484, 3855, 61440, 65520, 255] (by decide +kernel)
      ⟨hcsLB10, hcsLB11, hcsLB12, hcsLB13, hcsLB14, hcsLB15, hcsLB16, hcsLB17, hcsLB18, hcsLB19, hcsLB20, hcsLB22, hcsLB24, hcsLB25, hcsLB27, hcsLB29, hcsLB30, hcsLB31, hcsLB32, hcsLB34, True.intro⟩
  let hcsLB36 : hcsBound (177 : BitVec 8) [0, 51, 170, 204, 240, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB37 : hcsBound (60833 : BitVec 16) [1285, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [1285, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 51, 170, 204, 240, 255] 4 hcsLB36 (by decide +kernel)
  let hcsLB38 : hcsBound (177 : BitVec 8) [0, 136, 170, 204, 240, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB39 : hcsBound (60833 : BitVec 16) [51400, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [51400, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 136, 170, 204, 240, 255] 4 hcsLB38 (by decide +kernel)
  let hcsLB40 : hcsBound (9 : BitVec 4) [0, 10, 12, 14, 15] 3 :=
    hcsNegative _ _ 2 (by decide +kernel)
  let hcsLB41 : hcsBound (237 : BitVec 8) [0, 170, 204, 240, 250, 254, 255] 4 :=
    hcsPeelBound hcsP0 1 3 237 [0, 170, 204, 240, 250, 254, 255] 9 [0, 10, 12, 14, 15] 3 hcsLB40 (by decide +kernel)
  let hcsLB42 : hcsBound (60833 : BitVec 16) [65278, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP2 2 10 60833 [65278, 64250, 0, 43690, 52428, 61680, 65280, 65535] 237 [0, 170, 204, 240, 250, 254, 255] 4 hcsLB41 (by decide +kernel)
  let hcsLB43 : hcsBound (177 : BitVec 8) [0, 170, 192, 204, 240, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB44 : hcsBound (60833 : BitVec 16) [64000, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [64000, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 192, 204, 240, 255] 4 hcsLB43 (by decide +kernel)
  let hcsLB45 : hcsBound (177 : BitVec 8) [0, 170, 204, 240, 252, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB46 : hcsBound (60833 : BitVec 16) [65530, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [65530, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 252, 255] 4 hcsLB45 (by decide +kernel)
  let hcsLB47 : hcsBound (60833 : BitVec 16) [21845, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [21845, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB48 : hcsBound (60833 : BitVec 16) [34952, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [34952, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB49 : hcsBound (60833 : BitVec 16) [61166, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 6 7 60833 [61166, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB50 : hcsBound (60833 : BitVec 16) [41120, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [41120, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB51 : hcsBound (60833 : BitVec 16) [43520, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [43520, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB52 : hcsBound (60833 : BitVec 16) [65450, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 12 13 60833 [65450, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 255] 4 hcsLB9 (by decide +kernel)
  let hcsLB53 : hcsBound (60833 : BitVec 16) [13107, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [13107, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 85, 170, 204, 240, 255] 4 hcsLB21 (by decide +kernel)
  let hcsLB54 : hcsBound (60833 : BitVec 16) [49344, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 1 5 60833 [49344, 64250, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB55 : hcsBound (60833 : BitVec 16) [64764, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 3 7 60833 [64764, 64250, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB56 : hcsBound (161 : BitVec 8) [0, 170, 204, 240, 250, 255] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB57 : hcsBound (60833 : BitVec 16) [52224, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP1 2 10 60833 [52224, 64250, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 170, 204, 240, 250, 255] 4 hcsLB56 (by decide +kernel)
  let hcsLB58 : hcsBound (60833 : BitVec 16) [65484, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [65484, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 170, 204, 240, 250, 255] 4 hcsLB28 (by decide +kernel)
  let hcsLB59 : hcsBound (60833 : BitVec 16) [3855, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 1 5 60833 [3855, 64250, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB60 : hcsBound (60833 : BitVec 16) [61440, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 1 5 60833 [61440, 64250, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB61 : hcsBound (60833 : BitVec 16) [65520, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP4 9 13 60833 [65520, 64250, 0, 43690, 52428, 61680, 65280, 65535] 209 [0, 170, 204, 240, 255] 4 hcsLB23 (by decide +kernel)
  let hcsLB62 : hcsBound (60833 : BitVec 16) [255, 64250, 0, 43690, 52428, 61680, 65280, 65535] 5 :=
    hcsPeelBound hcsP3 4 5 60833 [255, 64250, 0, 43690, 52428, 61680, 65280, 65535] 177 [0, 15, 170, 204, 240, 255] 4 hcsLB33 (by decide +kernel)
  let hcsLB63 : hcsBound (60833 : BitVec 16) [64250, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsSplitBound _ _ 5 [1285, 51400, 65278, 64000, 65530, 21845, 34952, 61166, 41120, 43520, 65450, 13107, 49344, 64764, 52224, 65484, 3855, 61440, 65520, 255] (by decide +kernel)
      ⟨hcsLB37, hcsLB39, hcsLB42, hcsLB44, hcsLB46, hcsLB47, hcsLB48, hcsLB49, hcsLB50, hcsLB51, hcsLB52, hcsLB53, hcsLB54, hcsLB55, hcsLB57, hcsLB58, hcsLB59, hcsLB60, hcsLB61, hcsLB62, True.intro⟩
  let hcsLB64 : hcsBound (161 : BitVec 8) [0, 170, 204, 240, 255] 5 :=
    hcsPeelBound hcsP0 0 2 161 [0, 170, 204, 240, 255] 9 [0, 10, 12, 15] 4 hcsLB4 (by decide +kernel)
  let hcsLB65 : hcsBound (60833 : BitVec 16) [43520, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [43520, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 170, 204, 240, 255] 5 hcsLB64 (by decide +kernel)
  let hcsLB66 : hcsBound (60833 : BitVec 16) [65450, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 3 11 60833 [65450, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 170, 204, 240, 255] 5 hcsLB64 (by decide +kernel)
  let hcsLB67 : hcsBound (161 : BitVec 8) [0, 51, 170, 204, 240, 255] 5 :=
    hcsPeelBound hcsP0 0 2 161 [0, 51, 170, 204, 240, 255] 9 [0, 10, 12, 15] 4 hcsLB4 (by decide +kernel)
  let hcsLB68 : hcsBound (60833 : BitVec 16) [13107, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [13107, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 51, 170, 204, 240, 255] 5 hcsLB67 (by decide +kernel)
  let hcsLB69 : hcsBound (161 : BitVec 8) [0, 170, 192, 204, 240, 255] 5 :=
    hcsPeelBound hcsP0 0 2 161 [0, 170, 192, 204, 240, 255] 9 [0, 10, 12, 15] 4 hcsLB4 (by decide +kernel)
  let hcsLB70 : hcsBound (60833 : BitVec 16) [49344, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [49344, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 170, 192, 204, 240, 255] 5 hcsLB69 (by decide +kernel)
  let hcsLB71 : hcsBound (237 : BitVec 8) [0, 170, 204, 240, 252, 255] 5 :=
    hcsPeelBound hcsP0 4 6 237 [0, 170, 204, 240, 252, 255] 9 [0, 10, 12, 15] 4 hcsLB4 (by decide +kernel)
  let hcsLB72 : hcsBound (60833 : BitVec 16) [64764, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP2 2 10 60833 [64764, 0, 43690, 52428, 61680, 65280, 65535] 237 [0, 170, 204, 240, 252, 255] 5 hcsLB71 (by decide +kernel)
  let hcsLB73 : hcsBound (60833 : BitVec 16) [52224, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [52224, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 170, 204, 240, 255] 5 hcsLB64 (by decide +kernel)
  let hcsLB74 : hcsBound (60833 : BitVec 16) [65484, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [65484, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 170, 204, 240, 255] 5 hcsLB64 (by decide +kernel)
  let hcsLB75 : hcsBound (9 : BitVec 4) [0, 3, 10, 12, 15] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB76 : hcsBound (161 : BitVec 8) [0, 15, 170, 204, 240, 255] 5 :=
    hcsPeelBound hcsP0 0 2 161 [0, 15, 170, 204, 240, 255] 9 [0, 3, 10, 12, 15] 4 hcsLB75 (by decide +kernel)
  let hcsLB77 : hcsBound (60833 : BitVec 16) [3855, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [3855, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 15, 170, 204, 240, 255] 5 hcsLB76 (by decide +kernel)
  let hcsLB78 : hcsBound (60833 : BitVec 16) [61440, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [61440, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 170, 204, 240, 255] 5 hcsLB64 (by decide +kernel)
  let hcsLB79 : hcsBound (60833 : BitVec 16) [65520, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 6 14 60833 [65520, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 170, 204, 240, 255] 5 hcsLB64 (by decide +kernel)
  let hcsLB80 : hcsBound (60833 : BitVec 16) [255, 0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 2 10 60833 [255, 0, 43690, 52428, 61680, 65280, 65535] 161 [0, 170, 204, 240, 255] 5 hcsLB64 (by decide +kernel)
  let hcsLB81 : hcsBound (60833 : BitVec 16) [0, 43690, 52428, 61680, 65280, 65535] 7 :=
    hcsSplitBound _ _ 6 [21845, 34952, 61166, 41120, 64250, 43520, 65450, 13107, 49344, 64764, 52224, 65484, 3855, 61440, 65520, 255] (by decide +kernel)
      ⟨hcsLB3, hcsLB6, hcsLB8, hcsLB35, hcsLB63, hcsLB65, hcsLB66, hcsLB68, hcsLB70, hcsLB72, hcsLB73, hcsLB74, hcsLB77, hcsLB78, hcsLB79, hcsLB80, True.intro⟩
  let hcsLB82 : hcsBound (4176709635 : BitVec 32) [0, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295] 8 :=
    hcsPeelBound hcsP5 10 11 4176709635 [0, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295] 60833 [0, 43690, 52428, 61680, 65280, 65535] 7 hcsLB81 (by decide +kernel)
  hcsPeelBound hcsP6 6 7 18429010668079317135 [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615] 4176709635 [0, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295] 8 hcsLB82 (by decide +kernel)

private def hcsRootCols : Fin 6 → BitVec 64 := fun i => ([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List (BitVec 64)).getD i 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem hcs6Lower : ∀ s : ℕ, HasCircuitSize 6 (hcs6Target) s → 9 ≤ s := by
  exact hcsBridge (18429010668079317135 : BitVec 64) (hcs6Target) (fun i => (i.val : Nat)) hcsRootCols
    [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 9 hcsLB83

end PEqualNP.Outside.V_meta_125697__k9

theorem PEqualNP.Outside.V_meta_125697__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010668079317135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010668079317135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_125697__k9.hcs6Upper, PEqualNP.Outside.V_meta_125697__k9.hcs6Lower⟩
