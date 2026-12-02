import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126142__k8.Donor
namespace Published

private abbrev hcs6Target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (10597919210079477599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))

section hcuCert
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def hcuWords : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

private def hcuBit (r w : Nat) : Bool := w.testBit r

private def hcuTarget : (Fin 6 → Bool) → Bool := hcs6Target

private def hcuInputOk (x : Fin 6 → Bool) : Prop :=
  hcuBit (tableIndex x) 18446744073709551615 = true ∧
    hcuWords.map (hcuBit (tableIndex x)) = List.ofFn x ∧
    hcuBit (tableIndex x) 10597919210079477599 = hcuTarget x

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

private def hcuCircuit : Circuit := ⟨[⟨.and, [0, 2]⟩,
   ⟨.and, [3, 5]⟩,
   ⟨.and, [6, 7]⟩,
   ⟨.and, [1, 4]⟩,
   ⟨.and, [8, 9]⟩,
   ⟨.or, [6, 9]⟩,
   ⟨.not, [11]⟩,
   ⟨.or, [10, 12]⟩], 13⟩

private theorem hcuMask : (hcuCircuit.gates.foldl hcuStep hcuWords).getD hcuCircuit.output 0
    = 10597919210079477599 := by decide +kernel

lemma hcs6Upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (hcs6Target) 8 := by
  have ok : hcuCircuit.gates.all hcuLegal = true := by decide +kernel
  refine ⟨hcuCircuit, hcuBasis _ ok, by decide +kernel, ?_⟩
  intro x
  obtain ⟨hr, hin, ht⟩ := hcuAll hcuInputOk hcuRows x
  have h := hcuRun (tableIndex x) hr hcuCircuit.gates hcuWords ok
  change (hcuCircuit.gates.foldl hcuBoolStep (List.ofFn x)).getD hcuCircuit.output false = hcuTarget x
  calc
    _ = hcuBit (tableIndex x) 10597919210079477599 := by rw [← hin, ← h, hcuGet, hcuMask]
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

private def hcsP0 : hcsProject 8 4 := (hcsJoin (hcsJoin (hcsSlice (m := 8) 7 1 (by decide)) (hcsSlice (m := 8) 5 1 (by decide))) (hcsJoin (hcsSlice (m := 8) 3 1 (by decide)) (hcsSlice (m := 8) 1 1 (by decide))))

private def hcsP1 : hcsProject 16 8 := (hcsSlice (m := 16) 8 8 (by decide))

private def hcsP2 : hcsProject 32 16 := (hcsJoin (hcsJoin (hcsSlice (m := 32) 28 4 (by decide)) (hcsSlice (m := 32) 20 4 (by decide))) (hcsJoin (hcsSlice (m := 32) 12 4 (by decide)) (hcsSlice (m := 32) 4 4 (by decide))))

private def hcsP3 : hcsProject 64 32 := (hcsJoin (hcsJoin (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 64) 63 1 (by decide)) (hcsSlice (m := 64) 61 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 59 1 (by decide)) (hcsSlice (m := 64) 57 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 64) 55 1 (by decide)) (hcsSlice (m := 64) 53 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 51 1 (by decide)) (hcsSlice (m := 64) 49 1 (by decide))))) (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 64) 47 1 (by decide)) (hcsSlice (m := 64) 45 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 43 1 (by decide)) (hcsSlice (m := 64) 41 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 64) 39 1 (by decide)) (hcsSlice (m := 64) 37 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 35 1 (by decide)) (hcsSlice (m := 64) 33 1 (by decide)))))) (hcsJoin (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 64) 31 1 (by decide)) (hcsSlice (m := 64) 29 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 27 1 (by decide)) (hcsSlice (m := 64) 25 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 64) 23 1 (by decide)) (hcsSlice (m := 64) 21 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 19 1 (by decide)) (hcsSlice (m := 64) 17 1 (by decide))))) (hcsJoin (hcsJoin (hcsJoin (hcsSlice (m := 64) 15 1 (by decide)) (hcsSlice (m := 64) 13 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 11 1 (by decide)) (hcsSlice (m := 64) 9 1 (by decide)))) (hcsJoin (hcsJoin (hcsSlice (m := 64) 7 1 (by decide)) (hcsSlice (m := 64) 5 1 (by decide))) (hcsJoin (hcsSlice (m := 64) 3 1 (by decide)) (hcsSlice (m := 64) 1 1 (by decide)))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hcsLB5 : hcsBound (10597919210079477599 : BitVec 64) [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615] 8 :=
  let hcsLB1 : hcsBound (9 : BitVec 4) [0, 10, 12, 15] 4 :=
    hcsNegative _ _ 3 (by decide +kernel)
  let hcsLB2 : hcsBound (147 : BitVec 8) [0, 170, 204, 240, 255] 5 :=
    hcsPeelBound hcsP0 4 5 147 [0, 170, 204, 240, 255] 9 [0, 10, 12, 15] 4 hcsLB1 (by decide +kernel)
  let hcsLB3 : hcsBound (37651 : BitVec 16) [0, 43690, 52428, 61680, 65280, 65535] 6 :=
    hcsPeelBound hcsP1 7 15 37651 [0, 43690, 52428, 61680, 65280, 65535] 147 [0, 170, 204, 240, 255] 5 hcsLB2 (by decide +kernel)
  let hcsLB4 : hcsBound (2436043059 : BitVec 32) [0, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295] 7 :=
    hcsPeelBound hcsP2 27 31 2436043059 [0, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295] 37651 [0, 43690, 52428, 61680, 65280, 65535] 6 hcsLB3 (by decide +kernel)
  hcsPeelBound hcsP3 4 5 10597919210079477599 [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615] 2436043059 [0, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295] 7 hcsLB4 (by decide +kernel)

private def hcsRootCols : Fin 6 → BitVec 64 := fun i => ([12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320] : List (BitVec 64)).getD i 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem hcs6Lower : ∀ s : ℕ, HasCircuitSize 6 (hcs6Target) s → 8 ≤ s := by
  exact hcsBridge (10597919210079477599 : BitVec 64) (hcs6Target) (fun i => (i.val : Nat)) hcsRootCols
    [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615] (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) 8 hcsLB5

end Published

theorem Published : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10597919210079477599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10597919210079477599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  exact ⟨Published.hcs6Upper, Published.hcs6Lower⟩

end PEqualNP.Outside.V_meta_126142__k8.Donor

namespace PEqualNP.Outside.V_meta_126142__k8.Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace ElevenGateFamily
def Exact (n : Nat) (f : (Fin n → Bool) → Bool) (k : Nat) : Prop :=
  HasCircuitSize n f k ∧ ∀ s, s < k → ¬HasCircuitSize n f s
end ElevenGateFamily
namespace FreshGate
def pin (useAnd a b : Bool) : Bool := if useAnd then a && b else a || b
end FreshGate
namespace InputWiring
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity ElevenGateFamily
variable {n m : ℕ}

private def wire (p : Fin n → Fin m) (i : ℕ) : ℕ :=
  if h : i < n then (p ⟨i,h⟩).val else m + (i - n)

private def renameGate (p : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wire p)⟩

private def renameCircuit (p : Fin n → Fin m) (c : Circuit) : Circuit :=
  ⟨c.gates.map (renameGate p), wire p c.output⟩

private theorem readWire (p : Fin n → Fin m) (x : Fin m → Bool)
    (tail : List Bool) (i : ℕ) :
    (List.ofFn x ++ tail).getD (wire p i) false =
    (List.ofFn (x ∘ p) ++ tail).getD i false := by
  by_cases h : i < n
  · simp only [wire, dite_eq_left h]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · simp only [wire, dite_eq_right h]
    rw [List.getD_append_right _ _ _ _ (by simp),
      List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp

private def step (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]

private theorem trace (p : Fin n → Fin m) (x : Fin m → Bool) (gs : List Gate)
    (tail : List Bool) : ∃ more : List Bool,
      (gs.map (renameGate p)).foldl step (List.ofFn x ++ tail) = List.ofFn x ++ more ∧
      gs.foldl step (List.ofFn (x ∘ p) ++ tail) = List.ofFn (x ∘ p) ++ more := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, rfl, rfl⟩
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    simp only [step, renameGate, List.map_map, Function.comp_def, readWire, List.append_assoc]
    exact ih _

theorem rewire_ops (q : Fin n → Fin m) (g : (Fin n → Bool) → Bool) (c : Circuit)
    (fit : FanInTwo c) (computes : ∀ x, c.eval (List.ofFn x) = g x) :
    ∃ d : Circuit, FanInTwo d ∧ d.size = c.size ∧ d.gates.map Gate.op = c.gates.map Gate.op ∧
      ∀ x, d.eval (List.ofFn x) = g (x ∘ q) := by
  refine ⟨renameCircuit q c, ?_, ?_, ?_, ?_⟩
  · intro gate hg
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    simpa [renameGate] using fit w hw
  · simp [Circuit.size, renameCircuit]
  · simp [renameCircuit,renameGate,List.map_map,Function.comp_def]
  · intro x
    obtain ⟨more, left, right⟩ := trace q x c.gates []
    simp only [List.append_nil] at left right
    change (renameCircuit q c).eval (List.ofFn x) = g (x ∘ q)
    rw [← computes (x ∘ q)]
    change ((c.gates.map (renameGate q)).foldl step (List.ofFn x)).getD (wire q c.output) false =
      (c.gates.foldl step (List.ofFn (x ∘ q))).getD c.output false
    rw [left, right, readWire]

theorem rewire_size (q : Fin n → Fin m) (g : (Fin n → Bool) → Bool) {s : ℕ}
    (h : HasCircuitSize n g s) : HasCircuitSize m (fun x => g (x ∘ q)) s := by
  obtain ⟨c,fit,size,computes⟩ := h
  obtain ⟨d,hd,sz,_,eq⟩ := rewire_ops q g c fit computes
  exact ⟨d,hd,sz.le.trans size,eq⟩

theorem embedding_size (q : Fin n → Fin m) (r : Fin m → Fin n) (inverse : Function.LeftInverse r q)
    (g : (Fin n → Bool) → Bool) (s : ℕ) :
    HasCircuitSize n g s ↔ HasCircuitSize m (fun x => g (x ∘ q)) s := by
  refine ⟨rewire_size q g, fun h => ?_⟩
  have hi (i : Fin n) : r (q i) = i := inverse i
  simpa [Function.comp_def, hi] using rewire_size r (fun x => g (x ∘ q)) h

end InputWiring

namespace PhysicalRestriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev St := Bool ⊕ ℕ

def sv (nv : ℕ → Bool) : St → Bool
  | .inl b => b
  | .inr j => nv j

def simpAnd : List St → St ⊕ Gate
  | [] => .inl (.inl true)
  | [s] => .inl s
  | [.inl b, s] => .inl (bif b then s else .inl false)
  | [.inr j, .inl b] => .inl (bif b then .inr j else .inl false)
  | [.inr j, .inr l] => .inr ⟨.and, [j, l]⟩
  | _ => .inl (.inl false)

def simpOr : List St → St ⊕ Gate
  | [] => .inl (.inl false)
  | [s] => .inl s
  | [.inl b, s] => .inl (bif b then .inl true else s)
  | [.inr j, .inl b] => .inl (bif b then .inl true else .inr j)
  | [.inr j, .inr l] => .inr ⟨.or, [j, l]⟩
  | _ => .inl (.inl false)

def simpNot : List St → St ⊕ Gate
  | [] => .inl (.inl true)
  | .inl b :: _ => .inl (.inl (!b))
  | .inr j :: _ => .inr ⟨.not, [j]⟩

def simpG (op : GateOp) (ins : List St) : St ⊕ Gate :=
  match op with
  | .and => simpAnd ins
  | .or => simpOr ins
  | .not => simpNot ins
  | _ => .inl (.inl false)

def okG (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

lemma simpG_inl (nv : ℕ → Bool) {op : GateOp} (hop : op = .and ∨ op = .or ∨ op = .not)
    (ins : List St) (hl : ins.length ≤ 2) (s : St) (h : simpG op ins = .inl s) :
    op.eval (ins.map (sv nv)) = sv nv s ∧ ∀ j, s = .inr j → .inr j ∈ ins := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;>
      simp [GateOp.eval, sv]
  · rcases a with (_ | _) | j <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;> simp [GateOp.eval, sv]
  · rcases a with (_ | _) | j <;> rcases b with (_ | _) | l <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;> simp [GateOp.eval, sv]
  · simp only [List.length_cons] at hl
    omega

lemma simpG_inr (nv val : ℕ → Bool) (st : ℕ → St) (hw : ∀ a j, st a = .inr j → val a = nv j)
    {op : GateOp} (hop : op = .and ∨ op = .or ∨ op = .not)
    (l : List ℕ) (hl : l.length ≤ 2) (g' : Gate) (h : simpG op (l.map st) = .inr g') :
    okG g' ∧ (∀ j ∈ g'.inputs, ∃ a, st a = .inr j) ∧
      op.eval (l.map val) = g'.op.eval (g'.inputs.map nv) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [simpG, simpAnd, simpOr, simpNot] at h
  · rcases hsa : st a with (_ | _) | j <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot, hsa] at h
    subst h
    refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa]⟩
    intro j' hj'
    rw [List.mem_singleton] at hj'
    exact ⟨a, hj' ▸ hsa⟩
  · rcases hop with rfl | rfl | rfl
    · rcases hsa : st a with (_ | _) | j <;> rcases hsb : st b with (_ | _) | k <;>
        simp [simpG, simpAnd, hsa, hsb] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa, hw b k hsb]⟩
      intro j' hj'
      rw [List.mem_cons, List.mem_singleton] at hj'
      rcases hj' with hj' | hj'
      · exact ⟨a, hj' ▸ hsa⟩
      · exact ⟨b, hj' ▸ hsb⟩
    · rcases hsa : st a with (_ | _) | j <;> rcases hsb : st b with (_ | _) | k <;>
        simp [simpG, simpOr, hsa, hsb] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa, hw b k hsb]⟩
      intro j' hj'
      rw [List.mem_cons, List.mem_singleton] at hj'
      rcases hj' with hj' | hj'
      · exact ⟨a, hj' ▸ hsa⟩
      · exact ⟨b, hj' ▸ hsb⟩
    · rcases hsa : st a with (_ | _) | j <;> simp [simpG, simpNot, hsa] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa]⟩
      intro j' hj'
      rw [List.mem_singleton] at hj'
      exact ⟨a, hj' ▸ hsa⟩
  · simp only [List.length_cons] at hl
    omega

def ostep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun a => w.getD a false)]

def sstep (m : ℕ) (acc : List St × List Gate) (g : Gate) : List St × List Gate :=
  match simpG g.op (g.inputs.map fun a => acc.1.getD a (.inl false)) with
  | .inl s => (acc.1 ++ [s], acc.2)
  | .inr g' => (acc.1 ++ [.inr (m + acc.2.length)], acc.2 ++ [g'])

lemma difP {α : Type} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬p → α) : dite p a b = a h := by
  simp [h]

lemma difN {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a : p → α) (b : ¬p → α) : dite p a b = b h := by
  simp [h]

lemma getD_big {α : Type} (l : List α) (d : α) (a : ℕ) (h : l.length ≤ a) : l.getD a d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma getD_snoc_lt {α : Type} (l : List α) (v d : α) (a : ℕ) (h : a < l.length) :
    (l ++ [v]).getD a d = l.getD a d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_snoc_eq {α : Type} (l : List α) (v d : α) (a : ℕ) (h : a = l.length) :
    (l ++ [v]).getD a d = v := by
  subst h
  simp [List.getD_eq_getElem?_getD]

lemma getD_snoc_gt {α : Type} (l : List α) (v d : α) (a : ℕ) (h : l.length < a) :
    (l ++ [v]).getD a d = d :=
  getD_big _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)

lemma getD_fn {α : Type} {m : ℕ} (F : Fin m → α) (d : α) (a : ℕ) :
    (List.ofFn F).getD a d = if h : a < m then F ⟨a, h⟩ else d := by
  by_cases h : a < m
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [difN h]
    exact getD_big _ _ _ (by simpa using h)

lemma ostep_len (G : List Gate) : ∀ Y : List Bool, (G.foldl ostep Y).length = Y.length + G.length := by
  induction G with
  | nil => intro Y; simp
  | cons g G ih =>
    intro Y
    simp only [List.foldl_cons, ih, ostep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma ostep_length (w : List Bool) (g : Gate) : (ostep w g).length = w.length + 1 := by
  simp [ostep]

lemma ostep_lt (w : List Bool) (g : Gate) (a : ℕ) (h : a < w.length) :
    (ostep w g).getD a false = w.getD a false := getD_snoc_lt _ _ _ _ h

lemma ostep_eq (w : List Bool) (g : Gate) (a : ℕ) (h : a = w.length) :
    (ostep w g).getD a false = g.op.eval (g.inputs.map fun a => w.getD a false) :=
  getD_snoc_eq _ _ _ _ h

lemma ostep_gt (w : List Bool) (g : Gate) (a : ℕ) (h : w.length < a) :
    (ostep w g).getD a false = false := getD_snoc_gt _ _ _ _ h

def Inv (c0 m : ℕ) (A : Prop) (Y w : List Bool) (S : List St) (G : List Gate) : Prop :=
  Y.length = m ∧ S.length = w.length ∧ c0 + G.length ≤ w.length ∧ (∀ g ∈ G, okG g) ∧
  (∀ a j, S.getD a (.inl false) = .inr j → j < m + G.length) ∧
  ((w.length = c0 + G.length ∨ A) → ∀ a j, S.getD a (.inl false) = .inr j →
      w.getD a false = (G.foldl ostep Y).getD j false) ∧
  (A → ∀ a b, S.getD a (.inl false) = .inl b → w.getD a false = b)

lemma inv_step {c0 m : ℕ} {A : Prop} {Y w : List Bool} {S : List St} {G : List Gate} (g : Gate)
    (hg : okG g) (h : Inv c0 m A Y w S G) :
    Inv c0 m A Y (ostep w g) (sstep m (S, G) g).1 (sstep m (S, G) g).2 := by
  obtain ⟨hY, hlen, hcnt, hok, hval, hw, hc⟩ := h
  have hnl : (G.foldl ostep Y).length = m + G.length := by rw [ostep_len, hY]
  have hol := ostep_length w g
  unfold sstep
  cases hs : simpG g.op (g.inputs.map fun a => S.getD a (.inl false)) with
  | inl s =>
    dsimp only
    have h1 := fun nv => simpG_inl nv hg.1 _ (by simpa using hg.2) s hs
    have hsj : ∀ j, s = .inr j → j < m + G.length := by
      intro j hj
      obtain ⟨a, _, ha⟩ := List.mem_map.1 ((h1 (fun _ => false)).2 j hj)
      exact hval a j ha
    have hA : A → (g.op.eval (g.inputs.map fun a => w.getD a false)) =
        sv (fun j => (G.foldl ostep Y).getD j false) s := by
      intro hA
      have hv : ∀ a, sv (fun j => (G.foldl ostep Y).getD j false) (S.getD a (.inl false)) =
          w.getD a false := by
        intro a
        rcases hsa : S.getD a (.inl false) with b | j
        · exact (hc hA a b hsa).symm
        · exact (hw (Or.inr hA) a j hsa).symm
      rw [← (h1 _).1, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact (hv a).symm
    refine ⟨hY, ?_, ?_, hok, ?_, ?_, ?_⟩
    · simp [ostep, hlen]
    · show c0 + G.length ≤ (ostep w g).length
      omega
    · intro a j ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        exact hval a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        exact hsj j ha
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hP a j ha
      have hA' : A := by
        rcases hP with hP | hP
        · exfalso
          have hP' : (ostep w g).length = c0 + G.length := hP
          omega
        · exact hP
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hw (Or.inr hA') a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        rw [ostep_eq w g a (by omega), hA hA', ha]
        rfl
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hA' a b ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hc hA' a b ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        rw [ostep_eq w g a (by omega), hA hA', ha]
        rfl
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        rw [ostep_gt w g a (by omega)]
        exact Sum.inl.inj ha
  | inr g' =>
    dsimp only
    obtain ⟨hg'ok, hg'in, _⟩ := simpG_inr (fun _ => false) (fun _ => false)
      (fun a => S.getD a (.inl false)) (fun _ _ _ => rfl) hg.1 g.inputs hg.2 g' hs
    refine ⟨hY, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ostep, hlen]
    · show c0 + (G ++ [g']).length ≤ (ostep w g).length
      rw [List.length_append, List.length_singleton]
      omega
    · intro g2 hg2
      rcases List.mem_append.1 hg2 with h2 | h2
      · exact hok g2 h2
      · rw [List.mem_singleton] at h2
        rw [h2]
        exact hg'ok
    · intro a j ha
      show j < m + (G ++ [g']).length
      rw [List.length_append, List.length_singleton]
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        have := hval a j ha
        omega
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        have := Sum.inr.inj ha
        omega
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hP a j ha
      have hP' : w.length = c0 + G.length ∨ A := by
        rcases hP with hP | hP
        · left
          have hP2 : (ostep w g).length = c0 + (G ++ [g']).length := hP
          rw [List.length_append, List.length_singleton] at hP2
          omega
        · exact Or.inr hP
      have hev := (simpG_inr (fun j => (G.foldl ostep Y).getD j false) (fun a => w.getD a false)
        (fun a => S.getD a (.inl false)) (hw hP') hg.1 g.inputs hg.2 g' hs).2.2
      show (ostep w g).getD a false = ((G ++ [g']).foldl ostep Y).getD j false
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        have := hval a j ha
        rw [ostep_lt w g a (by omega), ostep_lt (G.foldl ostep Y) g' j (by omega)]
        exact hw hP' a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        have := Sum.inr.inj ha
        rw [ostep_eq w g a (by omega), ostep_eq (G.foldl ostep Y) g' j (by omega)]
        exact hev
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hA' a b ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hc hA' a b ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        exact absurd ha (by simp)
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        rw [ostep_gt w g a (by omega)]
        exact Sum.inl.inj ha

lemma inv_run {c0 m : ℕ} {A : Prop} {Y : List Bool} : ∀ (gs : List Gate) (w : List Bool) (S : List St)
    (G : List Gate), (∀ g ∈ gs, okG g) → Inv c0 m A Y w S G →
    Inv c0 m A Y (gs.foldl ostep w) (gs.foldl (sstep m) (S, G)).1 (gs.foldl (sstep m) (S, G)).2
  | [], _, _, _, _, h => h
  | g :: gs, w, S, G, hg, h => by
    simp only [List.foldl_cons]
    exact inv_run gs _ _ _ (fun g' hg' => hg g' (by simp [hg'])) (inv_step g (hg g (by simp)) h)

def st0 (i : ℕ) (c : Bool) (a : ℕ) : St :=
  if a = i then .inl c else if a < i then .inr a else .inr (a - 1)

lemma st0_lt (i : ℕ) (c : Bool) (a : ℕ) (h : a < i) : st0 i c a = .inr a := by
  simp [st0, Nat.ne_of_lt h, h]

lemma st0_eq (i : ℕ) (c : Bool) : st0 i c i = .inl c := by
  simp [st0]

lemma st0_gt (i : ℕ) (c : Bool) (a : ℕ) (h : i < a) : st0 i c a = .inr (a - 1) := by
  simp [st0, Nat.ne_of_gt h, Nat.not_lt_of_gt h]

lemma succAbove_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold Fin.succAbove
  by_cases h : j.val < i.val
  · simp [Fin.lt_def, h]
  · simp [Fin.lt_def, h]

lemma inv_start {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin (n + 1) → Bool) :
    Inv (n + 1) n (x i = c) (List.ofFn fun j => x (i.succAbove j)) (List.ofFn x)
      (List.ofFn fun k : Fin (n + 1) => st0 i.val c k.val) [] := by
  have hi := i.isLt
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro a j ha
    rw [getD_fn] at ha
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inr j at ha
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        have := Sum.inr.inj ha
        simp only [List.length_nil]
        omega
      · rw [h2, st0_eq] at ha
        exact absurd ha (by simp)
      · rw [st0_gt _ _ _ h2] at ha
        have := Sum.inr.inj ha
        simp only [List.length_nil]
        omega
    · rw [difN h1] at ha
      exact absurd ha (by simp)
  · intro _ a j ha
    rw [getD_fn] at ha
    rw [List.foldl_nil, getD_fn, getD_fn]
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inr j at ha
      rw [difP h1]
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        have hj := Sum.inr.inj ha
        subst hj
        rw [difP (by omega)]
        congr 1
        apply Fin.ext
        rw [succAbove_val]
        simp [h2]
      · rw [h2, st0_eq] at ha
        exact absurd ha (by simp)
      · rw [st0_gt _ _ _ h2] at ha
        have hj := Sum.inr.inj ha
        subst hj
        rw [difP (by omega)]
        congr 1
        apply Fin.ext
        rw [succAbove_val]
        have h3 : ¬ (a - 1 < i.val) := by omega
        simp only [h3, ite_false]
        omega
    · rw [difN h1] at ha
      exact absurd ha (by simp)
  · intro hA a b ha
    rw [getD_fn] at ha
    rw [getD_fn]
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inl b at ha
      rw [difP h1]
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        exact absurd ha (by simp)
      · subst h2
        rw [st0_eq] at ha
        have hb := Sum.inl.inj ha
        rw [← hb, ← hA]
      · rw [st0_gt _ _ _ h2] at ha
        exact absurd ha (by simp)
    · rw [difN h1] at ha
      rw [difN h1]
      exact Sum.inl.inj ha

theorem elim_one {n : ℕ} (i : Fin (n + 1)) (c : Bool) {f : (Fin (n + 1) → Bool) → Bool} {t : ℕ}
    (h : HasCircuitSize (n + 1) f t)
    (yd : Fin n → Bool) (hdep : f (i.insertNth true yd) ≠ f (i.insertNth false yd))
    (y0 : Fin n → Bool) (hy0 : f (i.insertNth c y0) = false) :
    HasCircuitSize n (fun y => f (i.insertNth c y)) (t - 1) := by
  obtain ⟨C, hfan, hsize, hcomp⟩ := h
  have hok : ∀ g ∈ C.gates, okG g := by
    intro g hg
    have := hfan g hg
    simpa [okG] using this
  have hrem : ∀ (b : Bool) (y : Fin n → Bool),
      (fun j => (i.insertNth b y : Fin (n + 1) → Bool) (i.succAbove j)) = y := by
    intro b y
    funext j
    simp
  have hinv := fun x : Fin (n + 1) → Bool => inv_run C.gates _ _ _ hok (inv_start i c x)
  generalize hR : C.gates.foldl (sstep n) (List.ofFn fun k : Fin (n + 1) => st0 i.val c k.val, []) = res
    at hinv
  have hwl : ∀ x : Fin (n + 1) → Bool, (C.gates.foldl ostep (List.ofFn x)).length = n + 1 + C.gates.length := by
    intro x
    rw [ostep_len]
    simp
  have hev : ∀ x : Fin (n + 1) → Bool, (C.gates.foldl ostep (List.ofFn x)).getD C.output false = f x :=
    fun x => hcomp x
  change C.gates.length ≤ t at hsize
  rcases hst : res.1.getD C.output (.inl false) with b | j
  · have hconst : ∀ y : Fin n → Bool, f (i.insertNth c y) = b := by
      intro y
      obtain ⟨_, _, _, _, _, _, hc⟩ := hinv (i.insertNth c y)
      rw [← hev]
      exact hc (by simp) _ _ hst
    cases b
    · refine ⟨⟨[], n⟩, by simp [FanInTwo], by simp [Circuit.size], ?_⟩
      intro y
      show (List.ofFn y).getD n false = f (i.insertNth c y)
      rw [hconst y]
      exact getD_big _ _ _ (by simp)
    · rw [hconst y0] at hy0
      exact absurd hy0 (by simp)
  · have hlt : res.2.length < C.gates.length := by
      obtain ⟨_, _, hcnt, _, _, _, _⟩ := hinv (i.insertNth c y0)
      rw [hwl] at hcnt
      by_contra hge
      have heq : res.2.length = C.gates.length := by omega
      apply hdep
      obtain ⟨_, _, _, _, _, hw1, _⟩ := hinv (i.insertNth true yd)
      obtain ⟨_, _, _, _, _, hw0, _⟩ := hinv (i.insertNth false yd)
      rw [hwl] at hw1 hw0
      have e1 := hw1 (Or.inl (by omega)) _ _ hst
      have e0 := hw0 (Or.inl (by omega)) _ _ hst
      rw [hev, hrem] at e1 e0
      rw [e1, e0]
    refine ⟨⟨res.2, j⟩, ?_, by simp only [Circuit.size]; omega, ?_⟩
    · obtain ⟨_, _, _, hokr, _, _, _⟩ := hinv (i.insertNth c y0)
      intro g hg
      have := hokr g hg
      simpa [okG] using this
    · intro y
      obtain ⟨_, _, _, _, _, hw, _⟩ := hinv (i.insertNth c y)
      have e := hw (Or.inr (by simp)) _ _ hst
      rw [hev, hrem] at e
      exact e.symm

end PhysicalRestriction
namespace FreshInputExact
open ElevenGateFamily PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {n : ℕ}

def extend (f : (Fin n → Bool) → Bool) (i : Fin n) (op : Bool)
    (x : Fin (n+1) → Bool) : Bool :=
  f (Function.update (x ∘ Fin.castSucc) i (FreshGate.pin op (x i.castSucc) (x (Fin.last n))))

private theorem at_snoc (f : (Fin n → Bool) → Bool) (i : Fin n) (op b : Bool) (y : Fin n → Bool) :
    extend f i op (Fin.snoc y b) = f (Function.update y i (FreshGate.pin op (y i) b)) := by
  simp [extend, Fin.snoc_comp_castSucc]

private theorem neutral (f : (Fin n → Bool) → Bool) (i : Fin n) (op : Bool) (y : Fin n → Bool) :
    extend f i op (Fin.snoc y op) = f y := by
  rw [at_snoc]
  have e : FreshGate.pin op (y i) op = y i := by cases op <;> simp [FreshGate.pin]
  rw [e, Function.update_eq_self]

private theorem changed (f : (Fin n → Bool) → Bool) (i : Fin n) (op b : Bool) (x : Fin n → Bool) :
    extend f i op (Fin.snoc (Function.update x i op) b) = f (Function.update x i b) := by
  rw [at_snoc, Function.update_self, Function.update_idem]
  cases op <;> simp [FreshGate.pin]

private theorem genericRead {a : ℕ} (x : Fin a → Bool) (j : Fin a) :
    (List.ofFn x).getD j.val false = x j := by
  simp [List.getD_eq_getElem?_getD]

private theorem upper {f : (Fin n → Bool) → Bool} {k : ℕ} (h : HasCircuitSize n f k)
    (i : Fin n) (op : Bool) : HasCircuitSize (n+1) (extend f i op) (k+1) := by
  let route (l : Fin n) : Fin (n+1+1) := if l = i then Fin.last (n+1) else l.castSucc.castSucc
  obtain ⟨c, fit, size, computes⟩ := InputWiring.rewire_size route f h
  let first : Gate := ⟨if op then .and else .or, [i.val,n]⟩
  refine ⟨⟨first :: c.gates,c.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · cases op <;> simp [first]
    · exact fit g hg
  · simpa [Circuit.size] using Nat.succ_le_succ size
  · intro x
    let v := FreshGate.pin op (x i.castSucc) (x (Fin.last n))
    let y : Fin (n+1+1) → Bool := Fin.snoc x v
    have arr : List.ofFn y = List.ofFn x ++ [v] := by
      rw [List.ofFn_succ']; simp [y, List.concat_eq_append]
    have wire (j : Fin (n+1)) : (List.ofFn x).getD j.val false = x j := by
      exact genericRead x j
    have head : first.op.eval (first.inputs.map fun j => (List.ofFn x).getD j false) = v := by
      change (if op then GateOp.and else .or).eval
        [(List.ofFn x).getD i.castSucc.val false,(List.ofFn x).getD (Fin.last n).val false] = v
      rw [wire, wire]
      cases op <;> simp [GateOp.eval, v, FreshGate.pin]
    have eq : y ∘ route = Function.update (x ∘ Fin.castSucc) i v := by
      funext l
      by_cases e : l = i
      · subst l; simp [y, route]
      · simp [y, route, e, Function.update_of_ne]
    change _ = f (Function.update (x ∘ Fin.castSucc) i v)
    have computes_y : c.eval (List.ofFn y) = f (y ∘ route) := computes y
    rw [← eq, ← computes_y]
    unfold Circuit.eval Circuit.wires
    simp only [List.foldl_cons, arr, head]

private theorem zero_form {a : ℕ} {f : (Fin a → Bool) → Bool} (h : HasCircuitSize a f 0) :
    f = (fun _ => false) ∨ ∃ i : Fin a, f = (fun x => x i) := by
  obtain ⟨⟨gs,o⟩, _, sz, computes⟩ := h
  change gs.length ≤ 0 at sz
  have empty : gs = [] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  change ∀ x, (List.ofFn x).getD o false = f x at computes
  by_cases ho : o < a
  · exact Or.inr ⟨⟨o,ho⟩, funext fun x => (computes x).symm.trans (genericRead x ⟨o,ho⟩)⟩
  · exact Or.inl (funext fun x => (computes x).symm.trans
      (PhysicalRestriction.getD_big _ _ _ (by simpa using Nat.le_of_not_gt ho)))

private theorem extend_not_zero {f : (Fin n → Bool) → Bool} (i : Fin n) (op : Bool)
    (x : Fin n → Bool) (hx : f (Function.update x i false) ≠ f (Function.update x i true)) :
    ¬HasCircuitSize (n+1) (extend f i op) 0 := by
  intro small
  have dep : extend f i op (Fin.snoc (Function.update x i op) false) ≠
      extend f i op (Fin.snoc (Function.update x i op) true) := by
    simpa only [changed] using hx
  rcases zero_form small with eq | ⟨j,eq⟩
  · rw [eq] at dep
    exact dep rfl
  · refine Fin.lastCases ?_ (fun l => ?_) j eq
    · intro last
      have e (y : Fin n → Bool) : f y = op := by
        rw [← neutral f i op y, last]; exact Fin.snoc_last ..
      exact hx ((e _).trans (e _).symm)
    · intro old
      rw [old] at dep
      apply dep
      simp only [Fin.snoc_castSucc]

theorem contract_size {f : (Fin n → Bool) → Bool} (i : Fin n)
    (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) {s : ℕ} (small : HasCircuitSize (n+1) (extend f i op) s) :
    HasCircuitSize n f (s-1) := by
  obtain ⟨x,hx⟩ := depends
  obtain ⟨y,hy⟩ : ∃ y, f y = false := by
    cases h : f (Function.update x i false) with
    | false => exact ⟨_, h⟩
    | true =>
      refine ⟨Function.update x i true, ?_⟩
      cases e : f (Function.update x i true) <;> simp_all
  have restricted := PhysicalRestriction.elim_one (Fin.last n) op small (Function.update x i op)
    (by simpa only [Fin.insertNth_last', changed] using Ne.symm hx) y
    (by simpa only [Fin.insertNth_last', neutral] using hy)
  simpa only [Fin.insertNth_last', neutral] using restricted

theorem exact_extension {f : (Fin n → Bool) → Bool} {k : ℕ} (base : Exact n f k)
    (i : Fin n) (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Exact (n+1) (extend f i op) (k+1) := by
  refine ⟨upper base.1 i op, ?_⟩
  rintro s lt small
  obtain ⟨x,hx⟩ := depends
  have hs : s ≠ 0 := fun eq => extend_not_zero i op x hx (eq ▸ small)
  exact base.2 (s-1) (by omega) (contract_size i ⟨x,hx⟩ op small)

theorem exact_extension_iff {f : (Fin n → Bool) → Bool} {k : ℕ}
    (i : Fin n) (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Exact (n+1) (extend f i op) (k+1) ↔ Exact n f k := by
  refine ⟨fun extended => ⟨?_, ?_⟩, fun base => exact_extension base i depends op⟩
  · simpa using contract_size i depends op extended.1
  · intro s lt small
    exact extended.2 (s+1) (by omega) (upper small i op)

end FreshInputExact
namespace FreshOutput
open ElevenGateFamily PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PhysicalRestriction (ostep)
variable {n : Nat}

def attach (op : Bool) (f : (Fin n → Bool) → Bool) (x : Fin (n+1) → Bool) : Bool :=
  FreshGate.pin op (f (x ∘ Fin.castSucc)) (x (Fin.last n))

private theorem snoc (op b : Bool) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    attach op f (Fin.snoc x b) = FreshGate.pin op (f x) b := by
  simp [attach,Fin.snoc_comp_castSucc]

private theorem neutral (op : Bool) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    attach op f (Fin.snoc x op) = f x := by
  cases op <;> simp [snoc,FreshGate.pin]

private theorem preserved (gs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (gs.foldl ostep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.foldl_cons]
    rw [ih (ostep w g) (by rw [PhysicalRestriction.ostep_length]; omega)]
    exact PhysicalRestriction.ostep_lt w g i hi

private theorem upper (op : Bool) (f : (Fin n → Bool) → Bool) {k : Nat}
    (h : HasCircuitSize n f k) : HasCircuitSize (n+1) (attach op f) (k+1) := by
  obtain ⟨c,fit,sz,eq⟩ := InputWiring.rewire_size (Fin.castSucc : Fin n → Fin (n+1)) f h
  let g : Gate := ⟨if op then .and else .or,[c.output,n]⟩
  let out : Circuit := ⟨c.gates ++ [g], n+1+c.size⟩
  refine ⟨out,?_,?_,?_⟩
  · intro z hz
    change z ∈ c.gates ++ [g] at hz
    rcases List.mem_append.mp hz with old|new
    · exact fit z old
    · obtain rfl := List.mem_singleton.mp new
      cases op <;> simp [g]
  · simpa [out,Circuit.size] using Nat.succ_le_succ sz
  · intro x
    let w := c.gates.foldl ostep (List.ofFn x)
    have len : w.length = n+1+c.size := by simp [w,PhysicalRestriction.ostep_len,Circuit.size]
    have val : w.getD c.output false = f (x ∘ Fin.castSucc) := eq x
    have pin : w.getD n false = x (Fin.last n) := by
      rw [show w.getD n false = (List.ofFn x).getD n false from
        preserved c.gates _ _ (by simp)]
      rw [PhysicalRestriction.getD_fn, dite_eq_left (Nat.lt_succ_self n)]
      rfl
    change ((c.gates ++ [g]).foldl ostep (List.ofFn x)).getD (n+1+c.size) false = _
    rw [List.foldl_append]
    change (ostep w g).getD (n+1+c.size) false = _
    rw [PhysicalRestriction.ostep_eq _ _ _ len.symm]
    change (if op then GateOp.and else GateOp.or).eval [w.getD c.output false,w.getD n false] = _
    rw [val,pin]
    cases op <;> simp [attach,FreshGate.pin,GateOp.eval]

theorem contract (op : Bool) {f : (Fin n → Bool) → Bool} (zero : ∃ x, f x = false)
    (single : ∃ x, f x = op) {k : Nat} (h : HasCircuitSize (n+1) (attach op f) k) :
    HasCircuitSize n f (k-1) := by
  obtain ⟨y,hy⟩ := single
  obtain ⟨z,hz⟩ := zero
  have dep : attach op f ((Fin.last n).insertNth true y) ≠ attach op f ((Fin.last n).insertNth false y) := by
    rw [Fin.insertNth_last',Fin.insertNth_last',snoc,snoc,hy]
    cases op <;> decide
  have base : attach op f ((Fin.last n).insertNth op z) = false := by
    simpa only [Fin.insertNth_last',neutral] using hz
  simpa only [Fin.insertNth_last',neutral] using PhysicalRestriction.elim_one (Fin.last n) op h y dep z base

theorem exact_iff (op : Bool) {f : (Fin n → Bool) → Bool} {k : Nat} (positive : 0 < k)
    (zero : ∃ x, f x = false) (single : ∃ x, f x = op) :
    Exact (n+1) (attach op f) (k+1) ↔ Exact n f k := by
  constructor
  · intro h
    refine ⟨by simpa using contract op zero single h.1, ?_⟩
    intro j lt small
    exact h.2 (j+1) (by omega) (upper op f small)
  · intro h
    refine ⟨upper op f h.1, ?_⟩
    intro j lt small
    exact h.2 (j-1) (by omega) (contract op zero single small)
end FreshOutput

open ElevenGateFamily
def tab (n w : Nat) (x : Fin n → Bool) := w.testBit (tableIndex x)
theorem reindex {n m : Nat} (q : Fin n → Fin m) (r : Fin m → Fin n)
    (inv : Function.LeftInverse r q) (f : (Fin n → Bool) → Bool) (k : Nat) :
    Exact m (fun x => f (x ∘ q)) k ↔ Exact n f k := by
  have b := InputWiring.embedding_size q r inv f
  exact ⟨fun h => ⟨(b k).mpr h.1,fun s lt small => h.2 s lt ((b s).mp small)⟩,
    fun h => ⟨(b k).mp h.1,fun s lt small => h.2 s lt ((b s).mpr small)⟩⟩

namespace CircuitDuality
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def dual {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  !f (fun i => !x i)

theorem involution {n : ℕ} (f : (Fin n → Bool) → Bool) : dual (dual f) = f := by
  funext x
  simp [dual]

private def rd (w : List Bool) (i : ℕ) := w.getD i false

private theorem rd_in (w : List Bool) (i : ℕ) (h : i < w.length) :
    rd (w.map not) i = !rd w i := by simp [rd, List.getD_eq_getElem?_getD, h]

private theorem rd_out (w : List Bool) (i : ℕ) (h : ¬ i < w.length) :
    rd w i = false := by simp [rd, List.getD_eq_getElem?_getD, h]

private def dg (k : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => if g.inputs.all (· < k) then ⟨.or, g.inputs⟩ else ⟨.and, []⟩
  | .or => ⟨.and, g.inputs.filter (· < k)⟩
  | .not => match g.inputs with
    | i :: _ => if i < k then ⟨.not, [i]⟩ else ⟨.or, []⟩
    | [] => ⟨.or, []⟩
  | _ => ⟨.or, []⟩

private def admissible (g : Gate) := g.op = .and ∨ g.op = .or ∨ g.op = .not

private theorem and_eq (w : List Bool) (is : List ℕ) :
    (if is.all (· < w.length) then (is.map (rd (w.map not))).any id else true) =
    !(is.map (rd w)).all id := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases hi : i < w.length
    · simp only [List.all_cons, List.map_cons, List.any_cons, id_eq]
      rw [show decide (i < w.length) = true from decide_eq_true hi, Bool.true_and, rd_in w i hi]
      cases h : is.all (· < w.length) <;> rw [h] at ih <;>
        cases e : rd w i <;> simp_all
    · simp [hi, rd_out w i hi]

private theorem or_eq (w : List Bool) (is : List ℕ) :
    (((is.filter (· < w.length)).map (rd (w.map not))).all id) =
    !(is.map (rd w)).any id := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases hi : i < w.length
    · simp [hi, rd_in w i hi, ih]
    · simp [hi, rd_out w i hi, ih]

private theorem eval_dg (w : List Bool) (g : Gate) (hg : admissible g) :
    (dg w.length g).op.eval ((dg w.length g).inputs.map (rd (w.map not))) =
    !g.op.eval (g.inputs.map (rd w)) := by
  rcases g with ⟨op, is⟩
  rcases hg with h | h | h <;> change op = _ at h <;> subst op
  · have h := and_eq w is
    cases e : is.all (· < w.length) <;> simpa [dg, e, GateOp.eval] using h
  · simpa [dg, GateOp.eval] using or_eq w is
  · cases is with
    | nil => rfl
    | cons i is =>
      by_cases h : i < w.length
      · simp [dg, h, GateOp.eval, rd_in w i h]
      · simp [dg, h, GateOp.eval, rd_out w i h]

private theorem fit_dg (k : ℕ) (g : Gate) (hg : admissible g) (hlen : g.inputs.length ≤ 2) :
    admissible (dg k g) ∧ (dg k g).inputs.length ≤ 2 := by
  rcases g with ⟨op, is⟩
  rcases hg with h | h | h <;> change op = _ at h <;> subst op
  · simp only [dg]
    split <;> simp_all [admissible]
  · exact ⟨Or.inl rfl, (List.length_filter_le _ _).trans hlen⟩
  · cases is with
    | nil => simp [dg, admissible]
    | cons i is => by_cases h : i < k <;> simp [dg, h, admissible]

private def gates (k : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => dg k g :: gates (k+1) gs

private theorem length_gates (k : ℕ) (gs : List Gate) : (gates k gs).length = gs.length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih => simp [gates, ih]

private def step (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (rd w))]

private theorem run (gs : List Gate) (w : List Bool) (ok : ∀ g ∈ gs, admissible g) :
    (gates w.length gs).foldl step (w.map not) = (gs.foldl step w).map not := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have he : step (w.map not) (dg w.length g) = (step w g).map not := by
      simp [step, eval_dg w g (ok g (by simp))]
    have hl : (step w g).length = w.length + 1 := by simp [step]
    simp only [gates, List.foldl_cons, he]
    rw [← hl]
    exact ih _ (fun h hh => ok h (by simp [hh]))

private theorem fit_gates (k : ℕ) (gs : List Gate)
    (ok : ∀ g ∈ gs, admissible g ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ gates k gs, admissible g ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing k with
  | nil => simp [gates]
  | cons g gs ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact fit_dg _ _ (ok _ (by simp)).1 (ok _ (by simp)).2
    · exact ih (k+1) (fun a ha => ok a (by simp [ha])) _ hu

private theorem run_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, step, Nat.add_comm, Nat.add_left_comm]

theorem dual_size {n s : ℕ} {f : (Fin n → Bool) → Bool} (ht : ∃ x, f x = true)
    (h : HasCircuitSize n f s) : HasCircuitSize n (dual f) s := by
  obtain ⟨⟨gs, o⟩, hg, hs, hw⟩ := h
  have ok : ∀ g ∈ gs, admissible g ∧ g.inputs.length ≤ 2 := hg
  have valid : o < n + gs.length := by
    obtain ⟨x,hx⟩ := ht
    by_contra ho
    have hh := hw x
    change rd (gs.foldl step (List.ofFn x)) o = f x at hh
    rw [rd_out _ _ (by simpa [run_length] using ho), hx] at hh
    contradiction
  refine ⟨⟨gates n gs, o⟩, fit_gates _ _ ok, ?_, ?_⟩
  · simpa [Circuit.size, length_gates] using hs
  · intro x
    let w := List.ofFn (fun i => !x i)
    have hx : w.map not = List.ofFn x := by simp [w, List.map_ofFn, Function.comp_def]
    have hk : w.length = n := by simp [w]
    change rd ((gates n gs).foldl step (List.ofFn x)) o = _
    have hr := run gs w (fun g h => (ok g h).1)
    rw [hk] at hr
    rw [← hx, hr, rd_in _ _ (by simpa [run_length, hk] using valid)]
    exact congrArg not (hw (fun i => !x i))

theorem dual_budget {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ht : ∃ x, f x = true) (hf : ∃ x, f x = false) (s : ℕ) :
    HasCircuitSize n f s ↔ HasCircuitSize n (dual f) s := by
  refine ⟨dual_size ht, fun h => ?_⟩
  obtain ⟨x, hx⟩ := hf
  have htd : ∃ y, dual f y = true := ⟨fun i => !x i, by simp [dual, hx]⟩
  simpa [involution] using dual_size htd h

end CircuitDuality

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem sourceStep0 : Exact 6 (tab 6 10597919210079477599) 8 ↔ Exact 5 (tab 5 2438271317) 7 := by
  let q : Fin 6 → Fin 6 := (![0,1,3,4,5,2])
  let r : Fin 6 → Fin 6 := (![0,1,5,2,3,4])
  have eq : tab 6 10597919210079477599 = (fun x => (FreshInputExact.extend (tab 5 2438271317) 0 true) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  exact FreshInputExact.exact_extension_iff 0 (by decide +kernel : ∃ x : Fin 5 → Bool, tab 5 2438271317 (Function.update x 0 false) ≠ tab 5 2438271317 (Function.update x 0 true)) true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem sourceStep1 : Exact 5 (tab 5 2438271317) 7 ↔ Exact 4 (tab 4 37137) 6 := by
  let q : Fin 5 → Fin 5 := (![0,1,2,4,3])
  let r : Fin 5 → Fin 5 := (![0,1,2,4,3])
  have eq : tab 5 2438271317 = (fun x => (FreshInputExact.extend (tab 4 37137) 1 true) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  exact FreshInputExact.exact_extension_iff 1 (by decide +kernel : ∃ x : Fin 4 → Bool, tab 4 37137 (Function.update x 1 false) ≠ tab 4 37137 (Function.update x 1 true)) true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem sourceStep2 : Exact 4 (tab 4 37137) 6 ↔ Exact 3 (tab 3 145) 5 := by
  let q : Fin 4 → Fin 4 := (![0,1,2,3])
  let r : Fin 4 → Fin 4 := (![0,1,2,3])
  have eq : tab 4 37137 = (fun x => (FreshInputExact.extend (tab 3 145) 2 true) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  exact FreshInputExact.exact_extension_iff 2 (by decide +kernel : ∃ x : Fin 3 → Bool, tab 3 145 (Function.update x 2 false) ≠ tab 3 145 (Function.update x 2 true)) true

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem targetStep0 : Exact 6 (tab 6 14758239696782884862) 8 ↔ Exact 5 (tab 5 50529278) 7 := by
  let q : Fin 6 → Fin 6 := (![0,2,3,4,5,1])
  let r : Fin 6 → Fin 6 := (![0,5,1,2,3,4])
  have eq : tab 6 14758239696782884862 = (fun x => (FreshOutput.attach false (tab 5 50529278)) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  exact FreshOutput.exact_iff false (by decide : 0 < 7) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem targetStep1 : Exact 5 (tab 5 50529278) 7 ↔ Exact 4 (tab 4 13118) 6 := by
  let q : Fin 5 → Fin 5 := (![0,1,3,4,2])
  let r : Fin 5 → Fin 5 := (![0,1,4,2,3])
  have eq : tab 5 50529278 = (fun x => (FreshInputExact.extend (tab 4 13118) 1 false) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  exact FreshInputExact.exact_extension_iff 1 (by decide +kernel : ∃ x : Fin 4 → Bool, tab 4 13118 (Function.update x 1 false) ≠ tab 4 13118 (Function.update x 1 true)) false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem targetStep2 : Exact 4 (tab 4 13118) 6 ↔ Exact 3 (tab 3 62) 5 := by
  let q : Fin 4 → Fin 4 := (![0,1,2,3])
  let r : Fin 4 → Fin 4 := (![0,1,2,3])
  have eq : tab 4 13118 = (fun x => (FreshInputExact.extend (tab 3 62) 2 false) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  exact FreshInputExact.exact_extension_iff 2 (by decide +kernel : ∃ x : Fin 3 → Bool, tab 3 62 (Function.update x 2 false) ≠ tab 3 62 (Function.update x 2 true)) false

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem cores : Exact 3 (tab 3 62) 5 ↔ Exact 3 (tab 3 145) 5 := by
  let q : Fin 3 → Fin 3 := (![1,2,0])
  let r : Fin 3 → Fin 3 := (![2,0,1])
  have eq : tab 3 62 = (fun x => (CircuitDuality.dual (tab 3 145)) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  have dual := CircuitDuality.dual_budget (tab 3 145) (by decide +kernel) (by decide +kernel)
  exact ⟨fun h => ⟨(dual 5).mpr h.1,fun s lt small => h.2 s lt ((dual s).mp small)⟩,
    fun h => ⟨(dual 5).mp h.1,fun s lt small => h.2 s lt ((dual s).mpr small)⟩⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem result : Exact 6 (tab 6 14758239696782884862) 8 := by
  have src := PEqualNP.Outside.V_meta_126142__k8.Donor.Published
  have h : Exact 6 (tab 6 10597919210079477599) 8 := ⟨src.1,fun j lt small => (Nat.not_le_of_lt lt) (src.2 j small)⟩
  exact (targetStep0.mpr (targetStep1.mpr (targetStep2.mpr (cores.mpr (sourceStep2.mp (sourceStep1.mp (sourceStep0.mp h)))))))
end PEqualNP.Outside.V_meta_126142__k8.Transfer

theorem PEqualNP.Outside.V_meta_126142__k8 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758239696782884862 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758239696782884862 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t := by
  have h := PEqualNP.Outside.V_meta_126142__k8.Transfer.result
  exact ⟨h.1, fun s small => Nat.le_of_not_gt (fun lt => h.2 s lt small)⟩
