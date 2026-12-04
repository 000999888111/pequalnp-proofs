import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137641_aux
open PEqualNP.AndCount AndCountCircuit

private theorem agreeSide {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (f g : Fin k → Bool) (h : ∀ j, j < i → f j = g j) :
    sideTrue U B F i f = sideTrue U B F i g := by
  unfold sideTrue
  apply decide_eq_decide.mpr
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨j, hj, lt, v⟩
    exact ⟨j, hj, lt, (h j lt).symm.trans v⟩
  · rintro ⟨j, hj, lt, v⟩
    exact ⟨j, hj, lt, (h j lt).trans v⟩

private theorem stableFuel {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (a b : ℕ) (i : Fin C.size) (ha : i.val < a) (hb : i.val < b) :
    C.gateValFuel U a i = C.gateValFuel U b i := by
  induction a generalizing b i with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have earlier (j : Fin C.size) (h : j < i) :
          C.gateValFuel U a j = C.gateValFuel U b j :=
        ih b j (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ ha))
          (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hb))
      simp only [gateValFuel]
      rw [agreeSide U (C.leftVars i) (C.leftGates i) i _ _ earlier,
        agreeSide U (C.rightVars i) (C.rightGates i) i _ _ earlier]

private theorem gateRule {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) :
    C.gateVal U i = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
      sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  calc
    C.gateVal U i = C.gateValFuel U (C.size + 1) i :=
      stableFuel C U C.size (C.size + 1) i i.isLt (Nat.lt_succ_of_lt i.isLt)
    _ = _ := rfl

private def lhs {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) : Bool :=
  sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)

private def rhs {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (i : Fin C.size) : Bool :=
  sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)

private def label (l r d : Bool) := if l = r then d else l

private def signature {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) (d : Fin C.size → Bool)
    (i : Fin C.size) := label (lhs C U i) (rhs C U i) (d i)

private theorem combine : ∀ l r l' r' d e : Bool,
    label l r d = label l' r' e → (l = true ∨ l' = true) → (r = true ∨ r' = true) →
    ((l && r) = true ∨ (l' && r') = true) := by decide

private theorem splitSide {n k : ℕ} (U V W B : Finset (Fin n)) (F : Finset (Fin k))
    (i : Fin k) (f g h : Fin k → Bool) (covers : ∀ v ∈ U, v ∈ V ∨ v ∈ W)
    (earlier : ∀ j, j < i → f j = true → g j = true ∨ h j = true) :
    sideTrue U B F i f = true →
      sideTrue V B F i g = true ∨ sideTrue W B F i h = true := by
  simp only [sideTrue, decide_eq_true_eq]
  rintro (⟨v, vb, vu⟩ | ⟨j, jf, ji, v⟩)
  · rcases covers v vu with a | b
    · exact Or.inl (Or.inl ⟨v, vb, a⟩)
    · exact Or.inr (Or.inl ⟨v, vb, b⟩)
  · rcases earlier j ji v with a | b
    · exact Or.inl (Or.inr ⟨j, jf, ji, a⟩)
    · exact Or.inr (Or.inr ⟨j, jf, ji, b⟩)

private theorem splitEval {n : ℕ} (C : AndCountCircuit n) (U V W : Finset (Fin n))
    (d e : Fin C.size → Bool) (covers : ∀ v ∈ U, v ∈ V ∨ v ∈ W) (eqs : signature C V d = signature C W e) :
    C.eval U = true → C.eval V = true ∨ C.eval W = true := by
  have gates (t : ℕ) : ∀ i : Fin C.size, i.val < t →
      C.gateVal U i = true → C.gateVal V i = true ∨ C.gateVal W i = true := by
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi gate
      have earlier (j : Fin C.size) (lt : j < i) := ih j (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hi))
      rw [gateRule, Bool.and_eq_true] at gate
      have left := splitSide U V W (C.leftVars i) (C.leftGates i) i _ _ _ covers earlier gate.1
      have right := splitSide U V W (C.rightVars i) (C.rightGates i) i _ _ _ covers earlier gate.2
      rcases combine _ _ _ _ (d i) (e i) (congrFun eqs i) left right with a | b
      · exact Or.inl ((gateRule C V i).trans a)
      · exact Or.inr ((gateRule C W i).trans b)
  simp only [eval, decide_eq_true_eq]
  rintro (⟨v, hv, vu⟩ | ⟨i, hi, val⟩)
  · rcases covers v vu with a | b
    · exact Or.inl (Or.inl ⟨v, hv, a⟩)
    · exact Or.inr (Or.inl ⟨v, hv, b⟩)
  · rcases gates C.size i i.isLt val with a | b
    · exact Or.inl (Or.inr ⟨i, hi, a⟩)
    · exact Or.inr (Or.inr ⟨i, hi, b⟩)

private abbrev Mask := BitVec 7
private abbrev Row := Fin 7
private def readBit (m : Mask) (a : Row) := m[a.val]'a.isLt
private def pack (p : Row → Bool) : Mask :=
  BitVec.ofBoolListLE [p 0, p 1, p 2, p 3, p 4, p 5, p 6]

@[simp] private theorem read_pack (p : Row → Bool) (a : Row) : readBit (pack p) a = p a := by
  fin_cases a <;> simp [readBit, pack, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofBoolListLE]

private theorem mask_ext {x y : Mask} (h : ∀ a : Row, readBit x a = readBit y a) : x = y :=
  BitVec.eq_of_getElem_eq (fun i hi => h ⟨i,hi⟩)

@[simp] private theorem read_or (x y : Mask) (a : Row) :
    readBit (x ||| y) a = (readBit x a || readBit y a) := BitVec.getElem_or _
@[simp] private theorem read_and (x y : Mask) (a : Row) :
    readBit (x &&& y) a = (readBit x a && readBit y a) := BitVec.getElem_and _
@[simp] private theorem read_not (x : Mask) (a : Row) :
    readBit (~~~x) a = !readBit x a := BitVec.getElem_not _
@[simp] private theorem read_zero (a : Row) : readBit 0 a = false := by simp [readBit]

private def rawMask (s : Row → Finset (Fin 8)) (B : Finset (Fin 8)) : Mask :=
  pack fun a => decide (∃ v ∈ B, v ∈ s a)
private def pin (s : Row → Finset (Fin 8)) (B : Finset (Fin 8)) (F : Finset (Fin 3))
    (i : Fin 3) (val : Row → Fin 3 → Bool) : Mask :=
  pack fun a => sideTrue (s a) B F i (val a)
private def wire (val : Row → Fin 3 → Bool) (i : Fin 3) : Mask := pack fun a => val a i
private def addWire (pool : List Mask) (v : Mask) :=
  if v = 0 then pool else (pool ++ pool.map (· ||| v)).eraseDups
private theorem optWire (pool : List Mask) (v b : Mask) (hb : b ∈ pool) (d : Bool) :
    b ||| (if d then v else 0) ∈ addWire pool v := by
  by_cases h : v = 0
  · subst v; cases d <;> simpa [addWire] using hb
  · simp only [addWire, h, ite_false, List.mem_eraseDups, List.mem_append, List.mem_map]
    cases d
    · exact Or.inl (by simpa using hb)
    · exact Or.inr ⟨b,hb,rfl⟩
private theorem atZero (s : Row → Finset (Fin 8)) (B : Finset (Fin 8)) (F : Finset (Fin 3))
    (val : Row → Fin 3 → Bool) :
    pin s B F 0 val = rawMask s B := by
  apply mask_ext
  intro a
  simp [pin, rawMask, sideTrue]
private theorem atOne (s : Row → Finset (Fin 8)) (B : Finset (Fin 8)) (F : Finset (Fin 3))
    (val : Row → Fin 3 → Bool) :
    pin s B F 1 val = rawMask s B ||| (if (0 : Fin 3) ∈ F then wire val 0 else 0) := by
  apply mask_ext
  intro a
  have h (j : Fin 3) : j < 1 ↔ j = 0 := by fin_cases j <;> decide
  by_cases hj : (0 : Fin 3) ∈ F <;> simp [pin, rawMask, wire, sideTrue, h, hj]
private theorem atTwo (s : Row → Finset (Fin 8)) (B : Finset (Fin 8)) (F : Finset (Fin 3))
    (val : Row → Fin 3 → Bool) :
    pin s B F 2 val = rawMask s B ||| (if (0 : Fin 3) ∈ F then wire val 0 else 0)
       ||| (if (1 : Fin 3) ∈ F then wire val 1 else 0) := by
  apply mask_ext
  intro a
  have prev : (∃ j ∈ F, j < (2 : Fin 3) ∧ val a j = true) ↔
      (0 ∈ F ∧ val a 0 = true) ∨ (1 ∈ F ∧ val a 1 = true) := by
    constructor
    · rintro ⟨j,hj,lt,hv⟩
      fin_cases j
      · exact Or.inl ⟨hj,hv⟩
      · exact Or.inr ⟨hj,hv⟩
      · exact (lt_irrefl _ lt).elim
    · rintro (⟨hj,hv⟩ | ⟨hj,hv⟩)
      · exact ⟨0,hj,by decide,hv⟩
      · exact ⟨1,hj,by decide,hv⟩
  by_cases h0 : (0 : Fin 3) ∈ F <;> by_cases h1 : (1 : Fin 3) ∈ F <;>
    simp [pin, rawMask, wire, sideTrue, prev, h0, h1, Bool.or_assoc]

private def may (l r : Mask) (b : Bool) : Mask :=
  if b then l ||| ~~~r else r ||| ~~~l
private def code (L R : Fin 3 → Mask) (d : Fin 3 → Bool) (a : Row) (i : Fin 3) : Bool :=
  label (readBit (L i) a) (readBit (R i) a) (d i)

private theorem may_label (l r : Mask) (a : Row) (d : Bool)
    (h : readBit (may l r d) a = true) : label (readBit l a) (readBit r a) d = d := by
  cases d <;> simp only [may, Bool.false_eq_true, ite_false, ite_true, read_or, read_not] at h <;>
    cases hl : readBit l a <;> cases hr : readBit r a <;> simp_all [label]

private theorem capacity (m : Mask) (f : Row → Fin 3 → Bool) (inj : Function.Injective f)
    (P : (Fin 3 → Bool) → Prop) [DecidablePred P]
    (preserve : ∀ a, readBit m a = true → P (f a)) :
    Fintype.card {a : Row // readBit m a = true} ≤ Fintype.card {v : Fin 3 → Bool // P v} := by
  let embed (x : {a : Row // readBit m a = true}) : {v : Fin 3 → Bool // P v} :=
    ⟨f x.val, preserve x.val x.property⟩
  exact Fintype.card_le_of_injective embed (fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)))

private def clearLowest (n : Nat) : Nat := n &&& (n - 1)

private def small1 (m : Mask) : Bool := clearLowest (clearLowest (clearLowest (clearLowest m.toNat))) == 0
private theorem enough1 : ∀ m : Mask, Fintype.card {a : Row // readBit m a = true} ≤ 4 → small1 m = true := by decide +kernel
private def group1 (l0 r0 : Mask) (b0 : Bool) : Mask := (may l0 r0 b0)
private theorem necessary1 (L R : Fin 3 → Mask) (inj : ∀ d, Function.Injective (code L R d))
    (b0 : Bool) : small1 (group1 (L 0) (R 0) b0) = true := by
  let d : Fin 3 → Bool := ![b0, false, false]
  let P (v : Fin 3 → Bool) := v 0 = b0
  have hcard : Fintype.card {v : Fin 3 → Bool // P v} = 4 := by
    cases b0 <;> decide +kernel
  apply enough1
  apply le_trans ?_ hcard.le
  apply capacity _ (code L R d) (inj d) P
  intro a ha
  change readBit (may (L 0) (R 0) b0) a = true at ha
  exact may_label (L 0) (R 0) a b0 ha

private def small2 (m : Mask) : Bool := clearLowest (clearLowest m.toNat) == 0
private theorem enough2 : ∀ m : Mask, Fintype.card {a : Row // readBit m a = true} ≤ 2 → small2 m = true := by decide +kernel
private def group2 (l0 r0 l1 r1 : Mask) (b0 b1 : Bool) : Mask := (may l0 r0 b0) &&& (may l1 r1 b1)
private theorem necessary2 (L R : Fin 3 → Mask) (inj : ∀ d, Function.Injective (code L R d))
    (b0 : Bool) (b1 : Bool) : small2 (group2 (L 0) (R 0) (L 1) (R 1) b0 b1) = true := by
  let d : Fin 3 → Bool := ![b0, b1, false]
  let P (v : Fin 3 → Bool) := v 0 = b0 ∧ v 1 = b1
  have hcard : Fintype.card {v : Fin 3 → Bool // P v} = 2 := by
    cases b0 <;> cases b1 <;> decide +kernel
  apply enough2
  apply le_trans ?_ hcard.le
  apply capacity _ (code L R d) (inj d) P
  intro a ha
  simp only [group2, read_and, Bool.and_eq_true] at ha
  exact ⟨may_label (L 0) (R 0) a b0 ha.1, may_label (L 1) (R 1) a b1 ha.2⟩

private def small3 (m : Mask) : Bool := clearLowest m.toNat == 0
private theorem enough3 : ∀ m : Mask, Fintype.card {a : Row // readBit m a = true} ≤ 1 → small3 m = true := by decide +kernel
private def group3 (l0 r0 l1 r1 l2 r2 : Mask) (b0 b1 b2 : Bool) : Mask := (may l0 r0 b0) &&& (may l1 r1 b1) &&& (may l2 r2 b2)
private theorem necessary3 (L R : Fin 3 → Mask) (inj : ∀ d, Function.Injective (code L R d))
    (b0 : Bool) (b1 : Bool) (b2 : Bool) : small3 (group3 (L 0) (R 0) (L 1) (R 1) (L 2) (R 2) b0 b1 b2) = true := by
  let d : Fin 3 → Bool := ![b0, b1, b2]
  let P (v : Fin 3 → Bool) := v 0 = b0 ∧ v 1 = b1 ∧ v 2 = b2
  have hcard : Fintype.card {v : Fin 3 → Bool // P v} = 1 := by
    cases b0 <;> cases b1 <;> cases b2 <;> decide +kernel
  apply enough3
  apply le_trans ?_ hcard.le
  apply capacity _ (code L R d) (inj d) P
  intro a ha
  simp only [group3, read_and, Bool.and_eq_true] at ha
  exact ⟨may_label (L 0) (R 0) a b0 ha.1.1, may_label (L 1) (R 1) a b1 ha.1.2, may_label (L 2) (R 2) a b2 ha.2⟩

private def fits1 (l0 r0 : Mask) :=
  small1 (group1 l0 r0 false) && (small1 (group1 l0 r0 true))
private theorem fits1_of (L R : Fin 3 → Mask) (inj : ∀ d, Function.Injective (code L R d)) :
    fits1 (L 0) (R 0) = true := by
  simp only [fits1, Bool.and_eq_true]
  exact ⟨necessary1 L R inj false,
    necessary1 L R inj true⟩

private def fits2 (l0 r0 l1 r1 : Mask) :=
  small2 (group2 l0 r0 l1 r1 false false) && (small2 (group2 l0 r0 l1 r1 false true) && (small2 (group2 l0 r0 l1 r1 true false) && (small2 (group2 l0 r0 l1 r1 true true))))
private theorem fits2_of (L R : Fin 3 → Mask) (inj : ∀ d, Function.Injective (code L R d)) :
    fits2 (L 0) (R 0) (L 1) (R 1) = true := by
  simp only [fits2, Bool.and_eq_true]
  exact ⟨necessary2 L R inj false false,
    necessary2 L R inj false true,
    necessary2 L R inj true false,
    necessary2 L R inj true true⟩

private def fits3 (l0 r0 l1 r1 l2 r2 : Mask) :=
  small3 (group3 l0 r0 l1 r1 l2 r2 false false false) && (small3 (group3 l0 r0 l1 r1 l2 r2 false false true) && (small3 (group3 l0 r0 l1 r1 l2 r2 false true false) && (small3 (group3 l0 r0 l1 r1 l2 r2 false true true) && (small3 (group3 l0 r0 l1 r1 l2 r2 true false false) && (small3 (group3 l0 r0 l1 r1 l2 r2 true false true) && (small3 (group3 l0 r0 l1 r1 l2 r2 true true false) && (small3 (group3 l0 r0 l1 r1 l2 r2 true true true))))))))
private theorem fits3_of (L R : Fin 3 → Mask) (inj : ∀ d, Function.Injective (code L R d)) :
    fits3 (L 0) (R 0) (L 1) (R 1) (L 2) (R 2) = true := by
  simp only [fits3, Bool.and_eq_true]
  exact ⟨necessary3 L R inj false false false,
    necessary3 L R inj false false true,
    necessary3 L R inj false true false,
    necessary3 L R inj false true true,
    necessary3 L R inj true false false,
    necessary3 L R inj true false true,
    necessary3 L R inj true true false,
    necessary3 L R inj true true true⟩


private def lastGate (pool : List Mask) (l0 r0 l1 r1 : Mask) : Bool :=
  pool.any fun l2 => pool.any fun r2 => fits3 l0 r0 l1 r1 l2 r2
private def middleGate (pool : List Mask) (l0 r0 : Mask) : Bool :=
  pool.any fun l1 => pool.any fun r1 =>
    fits2 l0 r0 l1 r1 && lastGate (addWire pool (l1 &&& r1)) l0 r0 l1 r1
private def search (pool : List Mask) : Bool :=
  pool.any fun l0 => pool.any fun r0 =>
    fits1 l0 r0 && middleGate (addWire pool (l0 &&& r0)) l0 r0

private def samples : Row → Finset (Fin 8) := ![{0, 1, 2}, {1, 2, 3}, {3, 4}, {0, 4, 5}, {0, 2, 6}, {0, 5, 6}, {1, 7}]
private def raw : List Mask := [0, 6, 12, 14, 19, 23, 31, 40, 44, 46, 48, 51, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 67, 70, 71, 76, 78, 79, 83, 87, 95, 104, 107, 108, 110, 111, 112, 115, 118, 119, 120, 121, 123, 124, 125, 126, 127]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem allRaw : ∀ B : Finset (Fin 8), rawMask samples B ∈ raw := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem exhausted : search raw = false := by decide +kernel

set_option maxHeartbeats 0 in
private theorem impossible (C : AndCountCircuit 8) (three : C.size = 3)
    (inj : ∀ d : Fin C.size → Bool, Function.Injective (fun a : Row => signature C (samples a) d)) :
    False := by
  rcases C with ⟨n, lv, lg, rv, rg, ov, og⟩
  change n = 3 at three
  subst n
  let C : AndCountCircuit 8 := ⟨3, lv, lg, rv, rg, ov, og⟩
  let val (a : Row) (i : Fin 3) := C.gateVal (samples a) i
  let L (i : Fin 3) := pin samples (lv i) (lg i) i val
  let R (i : Fin 3) := pin samples (rv i) (rg i) i val
  have wires (i : Fin 3) : wire val i = L i &&& R i := by
    apply mask_ext
    intro a
    simp only [wire, L, R, pin, read_and, read_pack]
    exact gateRule C (samples a) i
  have cinj (d : Fin 3 → Bool) : Function.Injective (code L R d) := by
    intro a b h
    apply inj d
    funext i
    simpa only [code, L, R, pin, read_pack, signature, lhs, rhs, val, C] using congrFun h i
  have allowed (V : Fin 3 → Finset (Fin 8)) (G : Fin 3 → Finset (Fin 3)) :
      pin samples (V 0) (G 0) 0 val ∈ raw ∧
      pin samples (V 1) (G 1) 1 val ∈ addWire raw (wire val 0) ∧
      pin samples (V 2) (G 2) 2 val ∈ addWire (addWire raw (wire val 0)) (wire val 1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [atZero]; exact allRaw (V 0)
    · rw [atOne]
      simpa only [decide_eq_true_eq] using
        optWire raw (wire val 0) _ (allRaw (V 1)) (decide ((0 : Fin 3) ∈ G 1))
    · rw [atTwo]
      have first := optWire raw (wire val 0) _ (allRaw (V 2)) (decide ((0 : Fin 3) ∈ G 2))
      simpa only [decide_eq_true_eq] using
        optWire _ (wire val 1) _ first (decide ((1 : Fin 3) ∈ G 2))
  have hL := allowed lv lg
  have hR := allowed rv rg
  rw [wires 0, wires 1] at hL hR
  have yes : search raw = true := by
    simp only [search, middleGate, lastGate, List.any_eq_true, Bool.and_eq_true]
    exact ⟨L 0, hL.1, R 0, hR.1, fits1_of L R cinj,
      L 1, hL.2.1, R 1, hR.2.1, fits2_of L R cinj,
      L 2, hL.2.2, R 2, hR.2.2, fits3_of L R cinj⟩
  rw [exhausted] at yes
  contradiction

end PEqualNP.Outside.L_meta_137641_aux

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
open PEqualNP.Outside.L_meta_137641_aux in
theorem PEqualNP.Outside.L_meta_137641 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  intro h
  rcases h with ⟨C, _, size, test⟩
  have rows : ∀ i : Row, C.eval (samples i) = false ∧
      ∀ u : Fin 8, u ∉ samples i → C.eval (insert u (samples i)) = true := by
    intro i
    apply test
    fin_cases i <;> decide +kernel
  have different : ∀ a b : Row, a ≠ b → ∃ u : Fin 8, u ∈ samples b ∧ u ∉ samples a := by
    decide +kernel
  have inj (d : Fin C.size → Bool) : Function.Injective (fun a : Row => signature C (samples a) d) := by
    intro a b same
    by_contra distinct
    obtain ⟨u, ub, ua⟩ := different a b distinct
    have covers : ∀ v ∈ insert u (samples a), v ∈ samples a ∨ v ∈ samples b := by
      intro v hv
      rcases Finset.mem_insert.mp hv with eq | mem
      · exact Or.inr (eq ▸ ub)
      · exact Or.inl mem
    rcases splitEval C _ _ _ d d covers same ((rows a).2 u ua) with l | r
    · rw [(rows a).1] at l
      contradiction
    · rw [(rows b).1] at r
      contradiction
  have card := Fintype.card_le_of_injective _ (inj (fun _ => false))
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at card
  have three : C.size = 3 := by
    by_contra h
    have small : C.size ≤ 2 := by omega
    have upper : 2 ^ C.size ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) small
    omega
  exact impossible C three inj
