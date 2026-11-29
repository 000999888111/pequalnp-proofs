import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_670

open PEqualNP.CircuitLowerBounds

private theorem testBit_false_of_ge {a k j : Nat} (ha : a < 2 ^ k) (hj : k ≤ j) :
    a.testBit j = false := by
  have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  have hlt : a < 2 ^ j := Nat.lt_of_lt_of_le ha hpow
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]
  rfl

private theorem testBit_two_mul_add_bool (h : Nat) (c : Bool) (r : Nat) :
    (2 * h + c.toNat).testBit r = if r = 0 then c else h.testBit (r - 1) := by
  cases r with
  | zero =>
    rw [Nat.testBit_zero]
    cases c <;> simp
  | succ r =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.testBit_succ]
    have hdiv : (2 * h + c.toNat) / 2 = h := by
      cases c <;> (simp only [Bool.toNat_false, Bool.toNat_true]; omega)
    rw [hdiv]

private def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def evalW (x : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl stepWire x

private def wireVal (x : List Bool) (gs : List Gate) (idx : Nat) : Bool :=
  (evalW x gs).getD idx false

private def GoodGates (inputs : Nat) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < inputs + j)

private def Extends (gs gs' : List Gate) : Prop :=
  ∃ ext, gs' = gs ++ ext

private theorem Extends_refl (gs : List Gate) : Extends gs gs :=
  ⟨[], by simp⟩

private theorem Extends_trans {a b c : List Gate} (h1 : Extends a b) (h2 : Extends b c) :
    Extends a c := by
  rcases h1 with ⟨e1, rfl⟩
  rcases h2 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩

private theorem Extends_len {a b : List Gate} (h : Extends a b) : a.length ≤ b.length := by
  rcases h with ⟨e, rfl⟩
  simp

private theorem evalW_len (x : List Bool) (gs : List Gate) :
    (evalW x gs).length = x.length + gs.length := by
  unfold evalW
  induction gs generalizing x with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (stepWire x g)]
    simp [stepWire]
    omega

private theorem evalW_append (x : List Bool) (gs1 gs2 : List Gate) :
    evalW x (gs1 ++ gs2) = evalW (evalW x gs1) gs2 := by
  unfold evalW
  rw [List.foldl_append]

private theorem stepWire_getD_lt (w : List Bool) (g : Gate) {i : Nat} (hi : i < w.length) :
    (stepWire w g).getD i false = w.getD i false := by
  simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem stepWire_getD_self (w : List Bool) (g : Gate) :
    (stepWire w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [stepWire, List.getD_eq_getElem?_getD]

private theorem wireVal_extends {x : List Bool} {gs1 gs2 : List Gate} {idx : Nat}
    (hext : Extends gs1 gs2) (hidx : idx < x.length + gs1.length) :
    wireVal x gs2 idx = wireVal x gs1 idx := by
  rcases hext with ⟨ext, rfl⟩
  unfold wireVal
  rw [evalW_append]
  have hlen : idx < (evalW x gs1).length := by rw [evalW_len]; exact hidx
  generalize evalW x gs1 = w at hlen ⊢
  unfold evalW
  induction ext generalizing w with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.foldl_cons]
    have hlen' : idx < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlen', stepWire_getD_lt w g hlen]

private theorem wireVal_snoc_self (x : List Bool) (gs : List Gate) (g : Gate) :
    wireVal x (gs ++ [g]) (x.length + gs.length) =
      g.op.eval (g.inputs.map (wireVal x gs)) := by
  unfold wireVal
  rw [evalW_append]
  unfold evalW
  simp only [List.foldl_cons, List.foldl_nil]
  have hlen : x.length + gs.length = (gs.foldl stepWire x).length := (evalW_len x gs).symm
  rw [hlen, stepWire_getD_self]

private theorem GoodGates_nil (inputs : Nat) : GoodGates inputs [] :=
  ⟨fun _ h => (by cases h), fun _ h => (by simp at h)⟩

private theorem GoodGates_snoc {inputs : Nat} {gs : List Gate} {g : Gate}
    (hg : GoodGates inputs gs)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2)
    (hback : ∀ i ∈ g.inputs, i < inputs + gs.length) :
    GoodGates inputs (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h2
    · exact hg.1 g' h1
    · rw [List.mem_singleton.mp h2]
      exact ⟨hop, hlen⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hget : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget] at hi
      exact hg.2 j hlt i hi
    · have heq : j = gs.length := by omega
      subst heq
      have hget : (gs ++ [g]).getD gs.length ⟨GateOp.or, []⟩ = g := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget] at hi
      exact hback i hi

private def addAnd (inputs : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨.and, [a, b]⟩], inputs + gs.length)

private def addOr (inputs : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  (gs ++ [⟨.or, [a, b]⟩], inputs + gs.length)

private def addNot (inputs : Nat) (gs : List Gate) (a : Nat) : List Gate × Nat :=
  (gs ++ [⟨.not, [a]⟩], inputs + gs.length)

private theorem addAnd_spec {inputs : Nat} {gs : List Gate} {a b : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let r := addAnd inputs gs a b
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs a && wireVal x gs b) := by
  refine ⟨⟨[⟨.and, [a, b]⟩], rfl⟩, by simp [addAnd],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> omega),
    by simp [addAnd], ?_⟩
  intro x hx
  dsimp only [addAnd]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

private theorem addOr_spec {inputs : Nat} {gs : List Gate} {a b : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let r := addOr inputs gs a b
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs a || wireVal x gs b) := by
  refine ⟨⟨[⟨.or, [a, b]⟩], rfl⟩, by simp [addOr],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> omega),
    by simp [addOr], ?_⟩
  intro x hx
  dsimp only [addOr]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

private theorem addNot_spec {inputs : Nat} {gs : List Gate} {a : Nat}
    (hg : GoodGates inputs gs) (ha : a < inputs + gs.length) :
    let r := addNot inputs gs a
    Extends gs r.1 ∧ r.1.length = gs.length + 1 ∧ GoodGates inputs r.1 ∧ r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = !(wireVal x gs a) := by
  refine ⟨⟨[⟨.not, [a]⟩], rfl⟩, by simp [addNot],
    GoodGates_snoc hg (by simp) (by simp) (fun i hi => by simp at hi; subst hi; exact ha),
    by simp [addNot], ?_⟩
  intro x hx
  dsimp only [addNot]
  rw [← hx, wireVal_snoc_self]
  simp [GateOp.eval]

private def addFullAdder (inputs : Nat) (gs : List Gate) (a b cin : Nat) :
    List Gate × Nat × Nat :=
  let p := inputs + gs.length
  let g1 := gs ++ [⟨.or, [a, b]⟩]
  let g2 := g1 ++ [⟨.and, [a, b]⟩]
  let g3 := g2 ++ [⟨.not, [p + 1]⟩]
  let g4 := g3 ++ [⟨.and, [p, p + 2]⟩]
  let g5 := g4 ++ [⟨.or, [p + 3, cin]⟩]
  let g6 := g5 ++ [⟨.and, [p + 3, cin]⟩]
  let g7 := g6 ++ [⟨.not, [p + 5]⟩]
  let g8 := g7 ++ [⟨.and, [p + 4, p + 6]⟩]
  let g9 := g8 ++ [⟨.or, [p + 1, p + 5]⟩]
  (g9, p + 7, p + 8)

private theorem fullAdder_bool (a b c : Bool) :
    let s1 := (a || b) && !(a && b)
    let sum := (s1 || c) && !(s1 && c)
    let cout := (a && b) || (s1 && c)
    a.toNat + b.toNat + c.toNat = sum.toNat + 2 * cout.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem addFullAdder_spec {inputs : Nat} {gs : List Gate} {a b cin : Nat}
    (hg : GoodGates inputs gs)
    (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) (hc : cin < inputs + gs.length) :
    let r := addFullAdder inputs gs a b cin
    Extends gs r.1 ∧ r.1.length = gs.length + 9 ∧ GoodGates inputs r.1 ∧
    r.2.1 < inputs + r.1.length ∧ r.2.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      (wireVal x gs a).toNat + (wireVal x gs b).toNat + (wireVal x gs cin).toNat =
        (wireVal x r.1 r.2.1).toNat + 2 * (wireVal x r.1 r.2.2).toNat := by
  unfold addFullAdder
  set p := inputs + gs.length
  set g1 := gs ++ [⟨.or, [a, b]⟩]
  set g2 := g1 ++ [⟨.and, [a, b]⟩]
  set g3 := g2 ++ [⟨.not, [p + 1]⟩]
  set g4 := g3 ++ [⟨.and, [p, p + 2]⟩]
  set g5 := g4 ++ [⟨.or, [p + 3, cin]⟩]
  set g6 := g5 ++ [⟨.and, [p + 3, cin]⟩]
  set g7 := g6 ++ [⟨.not, [p + 5]⟩]
  set g8 := g7 ++ [⟨.and, [p + 4, p + 6]⟩]
  set g9 := g8 ++ [⟨.or, [p + 1, p + 5]⟩]
  have hl1 : g1.length = gs.length + 1 := by simp [g1]
  have hl2 : g2.length = gs.length + 2 := by simp [g2, hl1]
  have hl3 : g3.length = gs.length + 3 := by simp [g3, hl2]
  have hl4 : g4.length = gs.length + 4 := by simp [g4, hl3]
  have hl5 : g5.length = gs.length + 5 := by simp [g5, hl4]
  have hl6 : g6.length = gs.length + 6 := by simp [g6, hl5]
  have hl7 : g7.length = gs.length + 7 := by simp [g7, hl6]
  have hl8 : g8.length = gs.length + 8 := by simp [g8, hl7]
  have hl9 : g9.length = gs.length + 9 := by simp [g9, hl8]
  have he1 : Extends gs g1 := ⟨_, rfl⟩
  have he2 : Extends g1 g2 := ⟨_, rfl⟩
  have he3 : Extends g2 g3 := ⟨_, rfl⟩
  have he4 : Extends g3 g4 := ⟨_, rfl⟩
  have he5 : Extends g4 g5 := ⟨_, rfl⟩
  have he6 : Extends g5 g6 := ⟨_, rfl⟩
  have he7 : Extends g6 g7 := ⟨_, rfl⟩
  have he8 : Extends g7 g8 := ⟨_, rfl⟩
  have he9 : Extends g8 g9 := ⟨_, rfl⟩
  have hg1 : GoodGates inputs g1 := GoodGates_snoc hg (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg2 : GoodGates inputs g2 := GoodGates_snoc hg1 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg3 : GoodGates inputs g3 := GoodGates_snoc hg2 (by simp) (by simp) (by intro i hi; simp at hi; subst hi; omega)
  have hg4 : GoodGates inputs g4 := GoodGates_snoc hg3 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg5 : GoodGates inputs g5 := GoodGates_snoc hg4 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg6 : GoodGates inputs g6 := GoodGates_snoc hg5 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg7 : GoodGates inputs g7 := GoodGates_snoc hg6 (by simp) (by simp) (by intro i hi; simp at hi; subst hi; omega)
  have hg8 : GoodGates inputs g8 := GoodGates_snoc hg7 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  have hg9 : GoodGates inputs g9 := GoodGates_snoc hg8 (by simp) (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> omega)
  refine ⟨Extends_trans he1 (Extends_trans he2 (Extends_trans he3 (Extends_trans he4
      (Extends_trans he5 (Extends_trans he6 (Extends_trans he7 (Extends_trans he8 he9))))))),
    hl9, hg9, by dsimp [p]; rw [hl9]; omega, by dsimp [p]; rw [hl9]; omega, ?_⟩
  intro x hx
  set va := wireVal x gs a
  set vb := wireVal x gs b
  set vc := wireVal x gs cin
  have w0 : wireVal x g1 p = (va || vb) := by
    have hq : x.length + gs.length = p := by omega
    rw [← hq]; change wireVal x (gs ++ [⟨.or, [a, b]⟩]) (x.length + gs.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    rfl
  have w1 : wireVal x g2 (p + 1) = (va && vb) := by
    have hq : x.length + g1.length = p + 1 := by omega
    rw [← hq]; change wireVal x (g1 ++ [⟨.and, [a, b]⟩]) (x.length + g1.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [wireVal_extends he1 (by omega), wireVal_extends he1 (by omega)]
  have w2 : wireVal x g3 (p + 2) = !(va && vb) := by
    have hq : x.length + g2.length = p + 2 := by omega
    rw [← hq]; change wireVal x (g2 ++ [⟨.not, [p + 1]⟩]) (x.length + g2.length) = _
    rw [wireVal_snoc_self]; simp [GateOp.eval, w1]
  have w3 : wireVal x g4 (p + 3) = ((va || vb) && !(va && vb)) := by
    have hq : x.length + g3.length = p + 3 := by omega
    rw [← hq]; change wireVal x (g3 ++ [⟨.and, [p, p + 2]⟩]) (x.length + g3.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [wireVal_extends (Extends_trans he2 he3) (by omega), w0, w2]
  have w4 : wireVal x g5 (p + 4) = (((va || vb) && !(va && vb)) || vc) := by
    have hq : x.length + g4.length = p + 4 := by omega
    rw [← hq]; change wireVal x (g4 ++ [⟨.or, [p + 3, cin]⟩]) (x.length + g4.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    rw [w3, wireVal_extends (Extends_trans he1 (Extends_trans he2 (Extends_trans he3 he4))) (by omega)]
  have w5 : wireVal x g6 (p + 5) = (((va || vb) && !(va && vb)) && vc) := by
    have hq : x.length + g5.length = p + 5 := by omega
    rw [← hq]; change wireVal x (g5 ++ [⟨.and, [p + 3, cin]⟩]) (x.length + g5.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [wireVal_extends he5 (by omega), w3,
        wireVal_extends (Extends_trans he1 (Extends_trans he2 (Extends_trans he3 (Extends_trans he4 he5)))) (by omega)]
  have w6 : wireVal x g7 (p + 6) = !(((va || vb) && !(va && vb)) && vc) := by
    have hq : x.length + g6.length = p + 6 := by omega
    rw [← hq]; change wireVal x (g6 ++ [⟨.not, [p + 5]⟩]) (x.length + g6.length) = _
    rw [wireVal_snoc_self]; simp [GateOp.eval, w5]
  have w7 : wireVal x g8 (p + 7) =
      ((((va || vb) && !(va && vb)) || vc) && !(((va || vb) && !(va && vb)) && vc)) := by
    have hq : x.length + g7.length = p + 7 := by omega
    rw [← hq]; change wireVal x (g7 ++ [⟨.and, [p + 4, p + 6]⟩]) (x.length + g7.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [wireVal_extends (Extends_trans he6 he7) (by omega), w4, w6]
  have w8 : wireVal x g9 (p + 8) = ((va && vb) || (((va || vb) && !(va && vb)) && vc)) := by
    have hq : x.length + g8.length = p + 8 := by omega
    rw [← hq]; change wireVal x (g8 ++ [⟨.or, [p + 1, p + 5]⟩]) (x.length + g8.length) = _
    rw [wireVal_snoc_self]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
    rw [wireVal_extends (Extends_trans he3 (Extends_trans he4 (Extends_trans he5 (Extends_trans he6 (Extends_trans he7 he8))))) (by omega),
        w1, wireVal_extends (Extends_trans he7 he8) (by omega), w5]
  have w7' : wireVal x g9 (p + 7) =
      ((((va || vb) && !(va && vb)) || vc) && !(((va || vb) && !(va && vb)) && vc)) := by
    rw [wireVal_extends he9 (by omega), w7]
  rw [w7', w8]
  exact fullAdder_bool va vb vc

private def decodeNum (x : List Bool) (gs : List Gate) : List Nat → Nat
  | [] => 0
  | w :: ws => (wireVal x gs w).toNat + 2 * decodeNum x gs ws

private theorem decodeNum_extends {x : List Bool} {gs1 gs2 : List Gate} {ws : List Nat}
    (hext : Extends gs1 gs2) (hws : ∀ w ∈ ws, w < x.length + gs1.length) :
    decodeNum x gs2 ws = decodeNum x gs1 ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    simp only [decodeNum]
    rw [wireVal_extends hext (hws w (List.mem_cons_self ..)),
        ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))]

private theorem decodeNum_testBit (x : List Bool) (gs : List Gate) (ws : List Nat) (b : Nat) :
    (decodeNum x gs ws).testBit b = if b < ws.length then wireVal x gs (ws.getD b 0) else false := by
  induction ws generalizing b with
  | nil => simp [decodeNum]
  | cons w tl ih =>
    simp only [decodeNum, List.length_cons]
    have hcomm : (wireVal x gs w).toNat + 2 * decodeNum x gs tl =
        2 * decodeNum x gs tl + (wireVal x gs w).toNat := by omega
    rw [hcomm, testBit_two_mul_add_bool]
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih b]
      have hiff : (b + 1 < tl.length + 1) ↔ (b < tl.length) := by omega
      simp [hiff]

private theorem decodeNum_replicate_false {x : List Bool} {gs : List Gate} {wFalse : Nat}
    (hf : wireVal x gs wFalse = false) (len : Nat) :
    decodeNum x gs (List.replicate len wFalse) = 0 := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp [List.replicate_succ, decodeNum, hf, ih]

private def emitAndList (inputs : Nat) (gs : List Gate) (acc : Nat) : List Nat → List Gate × Nat
  | [] => (gs, acc)
  | w :: ws =>
    let r := addAnd inputs gs acc w
    emitAndList inputs r.1 r.2 ws

private theorem emitAndList_spec {inputs : Nat} {gs : List Gate} {acc : Nat} {ws : List Nat}
    (hg : GoodGates inputs gs) (hacc : acc < inputs + gs.length)
    (hws : ∀ w ∈ ws, w < inputs + gs.length) :
    let r := emitAndList inputs gs acc ws
    Extends gs r.1 ∧ r.1.length = gs.length + ws.length ∧ GoodGates inputs r.1 ∧
    r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs acc && ws.all (wireVal x gs)) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨Extends_refl gs, by simp [emitAndList], hg, hacc, fun x _ => by simp [emitAndList]⟩
  | cons w tl ih =>
    simp only [emitAndList]
    have h1 := addAnd_spec hg hacc (hws w (List.mem_cons_self ..))
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    have htl : ∀ u ∈ tl, u < inputs + (addAnd inputs gs acc w).1.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem _ hu); omega
    have h2 := ih hg1 hw1 htl
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp [hl2, hl1]; omega, hg2, hw2, ?_⟩
    intro x hx
    rw [hv2 x hx, hv1 x hx]
    have hall : tl.all (wireVal x (addAnd inputs gs acc w).1) = tl.all (wireVal x gs) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      exact ⟨fun h u hu => by
          have hu_lt := hws u (List.mem_cons_of_mem _ hu)
          rw [← wireVal_extends he1 (by omega)]; exact h u hu,
        fun h u hu => by
          have hu_lt := hws u (List.mem_cons_of_mem _ hu)
          rw [wireVal_extends he1 (by omega)]; exact h u hu⟩
    rw [hall, List.all_cons, Bool.and_assoc]

private def emitOrList (inputs : Nat) (gs : List Gate) (acc : Nat) : List Nat → List Gate × Nat
  | [] => (gs, acc)
  | w :: ws =>
    let r := addOr inputs gs acc w
    emitOrList inputs r.1 r.2 ws

private theorem emitOrList_spec {inputs : Nat} {gs : List Gate} {acc : Nat} {ws : List Nat}
    (hg : GoodGates inputs gs) (hacc : acc < inputs + gs.length)
    (hws : ∀ w ∈ ws, w < inputs + gs.length) :
    let r := emitOrList inputs gs acc ws
    Extends gs r.1 ∧ r.1.length = gs.length + ws.length ∧ GoodGates inputs r.1 ∧
    r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x r.1 r.2 = (wireVal x gs acc || ws.any (wireVal x gs)) := by
  induction ws generalizing gs acc with
  | nil =>
    refine ⟨Extends_refl gs, by simp [emitOrList], hg, hacc, fun x _ => by simp [emitOrList]⟩
  | cons w tl ih =>
    simp only [emitOrList]
    have h1 := addOr_spec hg hacc (hws w (List.mem_cons_self ..))
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    have htl : ∀ u ∈ tl, u < inputs + (addOr inputs gs acc w).1.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem _ hu); omega
    have h2 := ih hg1 hw1 htl
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp [hl2, hl1]; omega, hg2, hw2, ?_⟩
    intro x hx
    rw [hv2 x hx, hv1 x hx]
    have hany : tl.any (wireVal x (addOr inputs gs acc w).1) = tl.any (wireVal x gs) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true]
      exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, by
          have hu_lt := hws u (List.mem_cons_of_mem _ hu)
          rwa [← wireVal_extends he1 (by omega)]⟩,
        fun ⟨u, hu, h⟩ => ⟨u, hu, by
          have hu_lt := hws u (List.mem_cons_of_mem _ hu)
          rwa [wireVal_extends he1 (by omega)]⟩⟩
    rw [hany, List.any_cons, Bool.or_assoc]

private def emitWeightedOr (inputs : Nat) (gs : List Gate) (wFalse : Nat) :
    List (Nat × Nat) → List Gate × Nat
  | [] => (gs, wFalse)
  | (a, b) :: rest =>
    let r1 := addAnd inputs gs a b
    let r2 := emitWeightedOr inputs r1.1 wFalse rest
    addOr inputs r2.1 r1.2 r2.2

private theorem emitWeightedOr_spec {inputs : Nat} {gs : List Gate} {wFalse : Nat}
    {ps : List (Nat × Nat)} (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (hps : ∀ p ∈ ps, p.1 < inputs + gs.length ∧ p.2 < inputs + gs.length) :
    let r := emitWeightedOr inputs gs wFalse ps
    Extends gs r.1 ∧ r.1.length = gs.length + 2 * ps.length ∧ GoodGates inputs r.1 ∧
    r.2 < inputs + r.1.length ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      wireVal x r.1 r.2 = ps.any (fun p => wireVal x gs p.1 && wireVal x gs p.2) := by
  induction ps generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [emitWeightedOr], hg, hwf, fun x _ hwf_v => by
      simp [emitWeightedOr, hwf_v]⟩
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [emitWeightedOr]
    have hp := hps (a, b) (List.mem_cons_self ..)
    have h1 := addAnd_spec (a := a) (b := b) hg hp.1 hp.2
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addAnd inputs gs a b
    have htl : ∀ q ∈ tl, q.1 < inputs + r1.1.length ∧ q.2 < inputs + r1.1.length := fun q hq => by
      have := hps q (List.mem_cons_of_mem _ hq); omega
    have h2 := ih hg1 (by omega) htl
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    set r2 := emitWeightedOr inputs r1.1 wFalse tl
    have hlen2 : r1.2 < inputs + r2.1.length := by have := Extends_len he2; omega
    have h3 := addOr_spec (a := r1.2) (b := r2.2) hg2 hlen2 hw2
    rcases h3 with ⟨he3, hl3, hg3, hw3, hv3⟩
    refine ⟨Extends_trans he1 (Extends_trans he2 he3), by simp only [List.length_cons]; rw [hl3, hl2, hl1]; omega, hg3, hw3, ?_⟩
    intro x hx hwf_v
    have hwf1 : wireVal x r1.1 wFalse = false := by
      rw [wireVal_extends he1 (by rw [hx]; exact hwf), hwf_v]
    rw [hv3 x hx, wireVal_extends he2 (by rw [hx]; exact hw1), hv1 x hx, hv2 x hx hwf1]
    have hany : tl.any (fun q => wireVal x r1.1 q.1 && wireVal x r1.1 q.2) =
        tl.any (fun q => wireVal x gs q.1 && wireVal x gs q.2) := by
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true]
      exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, by
          have := hps q (List.mem_cons_of_mem _ hq)
          rwa [← wireVal_extends he1 (by omega), ← wireVal_extends he1 (by omega)]⟩,
        fun ⟨q, hq, h⟩ => ⟨q, hq, by
          have := hps q (List.mem_cons_of_mem _ hq)
          rwa [wireVal_extends he1 (by omega), wireVal_extends he1 (by omega)]⟩⟩
    rw [hany, List.any_cons]

private def emitMask (inputs : Nat) (gs : List Gate) (flag : Nat) : List Nat → List Gate × List Nat
  | [] => (gs, [])
  | w :: ws =>
    let r1 := addAnd inputs gs flag w
    let r2 := emitMask inputs r1.1 flag ws
    (r2.1, r1.2 :: r2.2)

private theorem emitMask_spec {inputs : Nat} {gs : List Gate} {flag : Nat} {ws : List Nat}
    (hg : GoodGates inputs gs) (hflag : flag < inputs + gs.length)
    (hws : ∀ w ∈ ws, w < inputs + gs.length) :
    let r := emitMask inputs gs flag ws
    Extends gs r.1 ∧ r.1.length = gs.length + ws.length ∧ GoodGates inputs r.1 ∧
    r.2.length = ws.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs →
      decodeNum x r.1 r.2 = if wireVal x gs flag then decodeNum x gs ws else 0 := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [emitMask], hg, by simp [emitMask],
      fun _ h => by simp [emitMask] at h, fun x _ => by simp [emitMask, decodeNum]⟩
  | cons w tl ih =>
    simp only [emitMask]
    have h1 := addAnd_spec hg hflag (hws w (List.mem_cons_self ..))
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    have htl : ∀ u ∈ tl, u < inputs + (addAnd inputs gs flag w).1.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem _ hu); omega
    have h2 := ih hg1 (by omega) htl
    rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp [hl2, hl1]; omega, hg2, by simp [hlen2], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu2
      · have := Extends_len he2; omega
      · exact hws2 u hu2
    · intro x hx
      simp only [decodeNum]
      rw [wireVal_extends he2 (by omega), hv1 x hx, hv2 x hx,
          wireVal_extends he1 (by omega),
          decodeNum_extends he1 (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega)]
      cases wireVal x gs flag <;> simp

private def emitAddAux (inputs : Nat) (gs : List Gate) (cin : Nat) :
    List Nat → List Nat → List Gate × List Nat
  | [], _ => (gs, [])
  | _, [] => (gs, [])
  | a :: as, b :: bs =>
    let r1 := addFullAdder inputs gs a b cin
    let r2 := emitAddAux inputs r1.1 r1.2.2 as bs
    (r2.1, r1.2.1 :: r2.2)

private theorem emitAddAux_spec {inputs : Nat} {gs : List Gate} {cin : Nat} {as bs : List Nat}
    (hg : GoodGates inputs gs) (hcin : cin < inputs + gs.length)
    (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < inputs + gs.length) (hbs : ∀ w ∈ bs, w < inputs + gs.length) :
    let r := emitAddAux inputs gs cin as bs
    Extends gs r.1 ∧ r.1.length = gs.length + 9 * as.length ∧ GoodGates inputs r.1 ∧
    r.2.length = as.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs →
      decodeNum x r.1 r.2 =
        (decodeNum x gs as + decodeNum x gs bs + (wireVal x gs cin).toNat) % 2 ^ as.length := by
  induction as generalizing gs cin bs with
  | nil =>
    cases bs with
    | nil =>
      refine ⟨Extends_refl gs, by simp [emitAddAux], hg, by simp [emitAddAux],
        fun _ h => by simp [emitAddAux] at h, fun x _ => by simp [emitAddAux, decodeNum, Nat.mod_one]⟩
    | cons _ _ => simp at hlen
  | cons a atl ih =>
    cases bs with
    | nil => simp at hlen
    | cons b btl =>
      simp only [List.length_cons] at hlen
      simp only [emitAddAux]
      have h1 := addFullAdder_spec hg (has a (List.mem_cons_self ..)) (hbs b (List.mem_cons_self ..)) hcin
      rcases h1 with ⟨he1, hl1, hg1, hws1, hwc1, hv1⟩
      have has1 : ∀ u ∈ atl, u < inputs + (addFullAdder inputs gs a b cin).1.length := fun u hu => by
        have := has u (List.mem_cons_of_mem _ hu); omega
      have hbs1 : ∀ u ∈ btl, u < inputs + (addFullAdder inputs gs a b cin).1.length := fun u hu => by
        have := hbs u (List.mem_cons_of_mem _ hu); omega
      have h2 := ih hg1 hwc1 (by omega) has1 hbs1
      rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
      refine ⟨Extends_trans he1 he2, by simp; omega, hg2, by simp [hlen2], ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu2
        · have := Extends_len he2; omega
        · exact hws2 u hu2
      · intro x hx
        simp only [decodeNum, List.length_cons]
        rw [wireVal_extends he2 (by omega), hv2 x hx,
            decodeNum_extends he1 (fun u hu => by have := has u (List.mem_cons_of_mem _ hu); omega),
            decodeNum_extends he1 (fun u hu => by have := hbs u (List.mem_cons_of_mem _ hu); omega)]
        have hfa := hv1 x hx
        set sv := (wireVal x (addFullAdder inputs gs a b cin).1 (addFullAdder inputs gs a b cin).2.1).toNat
        set cv := (wireVal x (addFullAdder inputs gs a b cin).1 (addFullAdder inputs gs a b cin).2.2).toNat
        set da := decodeNum x gs atl
        set db := decodeNum x gs btl
        have hsv : sv < 2 := by
          dsimp only [sv]
          cases wireVal x (addFullAdder inputs gs a b cin).1 (addFullAdder inputs gs a b cin).2.1 <;> decide
        have htot : (wireVal x gs a).toNat + 2 * da + ((wireVal x gs b).toNat + 2 * db) +
            (wireVal x gs cin).toNat = sv + 2 * (da + db + cv) := by omega
        rw [htot, Nat.pow_succ', mul_comm 2 (2 ^ atl.length)]
        have hmod : (sv + 2 * (da + db + cv)) % (2 ^ atl.length * 2) =
            sv + 2 * ((da + db + cv) % 2 ^ atl.length) := by
          set q := (da + db + cv) / 2 ^ atl.length
          set rem := (da + db + cv) % 2 ^ atl.length
          have hdiv := Nat.div_add_mod (da + db + cv) (2 ^ atl.length)
          have hrem : rem < 2 ^ atl.length := Nat.mod_lt _ (Nat.two_pow_pos _)
          have heq : sv + 2 * (da + db + cv) = (sv + 2 * rem) + (2 ^ atl.length * 2) * q := by
            have : da + db + cv = 2 ^ atl.length * q + rem := hdiv.symm
            nlinarith
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact hmod.symm

private def emitAdd (inputs : Nat) (gs : List Gate) (wFalse : Nat) (as bs : List Nat) :
    List Gate × List Nat :=
  emitAddAux inputs gs wFalse as bs

private theorem emitAdd_spec {inputs : Nat} {gs : List Gate} {wFalse : Nat} {as bs : List Nat}
    (hg : GoodGates inputs gs) (hf : wFalse < inputs + gs.length)
    (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < inputs + gs.length) (hbs : ∀ w ∈ bs, w < inputs + gs.length) :
    let r := emitAdd inputs gs wFalse as bs
    Extends gs r.1 ∧ r.1.length = gs.length + 9 * as.length ∧ GoodGates inputs r.1 ∧
    r.2.length = as.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      decodeNum x r.1 r.2 = (decodeNum x gs as + decodeNum x gs bs) % 2 ^ as.length := by
  unfold emitAdd
  have h := emitAddAux_spec hg hf hlen has hbs
  rcases h with ⟨he, hl, hgg, hrl, hws, hv⟩
  refine ⟨he, hl, hgg, hrl, hws, fun x hx hwf => by simpa [hwf] using hv x hx⟩

private def emitMaskAdd (inputs : Nat) (gs : List Gate) (wFalse f0 : Nat) (a : List Nat)
    (f1 : Nat) (b : List Nat) : List Gate × List Nat :=
  let r1 := emitMask inputs gs f0 a
  let r2 := emitMask inputs r1.1 f1 b
  emitAdd inputs r2.1 wFalse r1.2 r2.2

private theorem emitMaskAdd_spec {inputs : Nat} {gs : List Gate} {wFalse f0 f1 : Nat} {a b : List Nat}
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (hf0 : f0 < inputs + gs.length) (hf1 : f1 < inputs + gs.length)
    (hlen : a.length = b.length)
    (ha : ∀ w ∈ a, w < inputs + gs.length) (hb : ∀ w ∈ b, w < inputs + gs.length) :
    let r := emitMaskAdd inputs gs wFalse f0 a f1 b
    Extends gs r.1 ∧ r.1.length = gs.length + 11 * a.length ∧ GoodGates inputs r.1 ∧
    r.2.length = a.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      decodeNum x r.1 r.2 =
        ((if wireVal x gs f0 then decodeNum x gs a else 0) +
         (if wireVal x gs f1 then decodeNum x gs b else 0)) % 2 ^ a.length := by
  unfold emitMaskAdd
  have h1 := emitMask_spec hg hf0 ha
  rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
  have hb1 : ∀ w ∈ b, w < inputs + (emitMask inputs gs f0 a).1.length := fun w hw => by
    have := hb w hw; omega
  have h2 := emitMask_spec (flag := f1) hg1 (by have := Extends_len he1; omega) hb1
  rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
  have hws1' : ∀ w ∈ (emitMask inputs gs f0 a).2,
      w < inputs + (emitMask inputs (emitMask inputs gs f0 a).1 f1 b).1.length :=
    fun w hw => by have := hws1 w hw; have := Extends_len he2; omega
  have h3 := emitAdd_spec (wFalse := wFalse) hg2 (by have := Extends_len he1; have := Extends_len he2; omega)
    (by rw [hlen1, hlen2, hlen]) hws1' hws2
  rcases h3 with ⟨he3, hl3, hg3, hlen3, hws3, hv3⟩
  refine ⟨Extends_trans he1 (Extends_trans he2 he3), by rw [hl3, hl2, hl1, hlen1, hlen]; omega,
    hg3, by rw [hlen3, hlen1], hws3, ?_⟩
  intro x hx hwf_val
  have hwf2 : wireVal x (emitMask inputs (emitMask inputs gs f0 a).1 f1 b).1 wFalse = false := by
    rw [wireVal_extends (Extends_trans he1 he2) (by omega), hwf_val]
  rw [hv3 x hx hwf2, hlen1,
      decodeNum_extends he2 (fun w hw => by have := hws1 w hw; omega),
      hv1 x hx, hv2 x hx,
      wireVal_extends he1 (by omega),
      decodeNum_extends he1 (fun w hw => by have := hb w hw; omega)]

private def emitSumList (inputs bits : Nat) (gs : List Gate) (wFalse : Nat) :
    List (List Nat) → List Gate × List Nat
  | [] => (gs, List.replicate bits wFalse)
  | num :: rest =>
    let r1 := emitSumList inputs bits gs wFalse rest
    emitAdd inputs r1.1 wFalse num r1.2

private theorem emitSumList_spec {inputs bits : Nat} {gs : List Gate} {wFalse : Nat}
    {nums : List (List Nat)}
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (hnums : ∀ num ∈ nums, num.length = bits ∧ ∀ w ∈ num, w < inputs + gs.length) :
    let r := emitSumList inputs bits gs wFalse nums
    Extends gs r.1 ∧ r.1.length = gs.length + 9 * bits * nums.length ∧ GoodGates inputs r.1 ∧
    r.2.length = bits ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      decodeNum x r.1 r.2 = (nums.map (decodeNum x gs)).sum % 2 ^ bits := by
  induction nums generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [emitSumList], hg, by simp [emitSumList],
      fun w hw => by simp [emitSumList] at hw; exact hw.2 ▸ hwf,
      fun x _ hwf_v => by simp [emitSumList, decodeNum_replicate_false hwf_v]⟩
  | cons num rest ih =>
    simp only [emitSumList]
    have hrest : ∀ u ∈ rest, u.length = bits ∧ ∀ w ∈ u, w < inputs + gs.length :=
      fun u hu => hnums u (List.mem_cons_of_mem _ hu)
    have h1 := ih hg hwf hrest
    rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
    have hnum := hnums num (List.mem_cons_self ..)
    have hnum1 : ∀ w ∈ num, w < inputs + (emitSumList inputs bits gs wFalse rest).1.length :=
      fun w hw => by have := hnum.2 w hw; have := Extends_len he1; omega
    have h2 := emitAdd_spec (wFalse := wFalse) hg1 (by have := Extends_len he1; omega)
      (by rw [hnum.1, hlen1]) hnum1 hws1
    rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp only [List.length_cons]; rw [hl2, hl1, hnum.1]; ring,
      hg2, by omega, hws2, ?_⟩
    intro x hx hwf_v
    have hwf1 : wireVal x (emitSumList inputs bits gs wFalse rest).1 wFalse = false := by
      rw [wireVal_extends he1 (by omega), hwf_v]
    rw [hv2 x hx hwf1, hnum.1, hv1 x hx hwf_v,
        decodeNum_extends he1 (fun w hw => by have := hnum.2 w hw; omega)]
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private def emitMuxAux (inputs : Nat) (gs : List Gate) (sel notSel : Nat) :
    List Nat → List Nat → List Gate × List Nat
  | [], _ => (gs, [])
  | _, [] => (gs, [])
  | a :: as, b :: bs =>
    let r1 := addAnd inputs gs sel a
    let r2 := addAnd inputs r1.1 notSel b
    let r3 := addOr inputs r2.1 r1.2 r2.2
    let r4 := emitMuxAux inputs r3.1 sel notSel as bs
    (r4.1, r3.2 :: r4.2)

private theorem emitMuxAux_spec {inputs : Nat} {gs : List Gate} {sel notSel : Nat} {as bs : List Nat}
    (hg : GoodGates inputs gs) (hsel : sel < inputs + gs.length) (hnsel : notSel < inputs + gs.length)
    (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < inputs + gs.length) (hbs : ∀ w ∈ bs, w < inputs + gs.length) :
    let r := emitMuxAux inputs gs sel notSel as bs
    Extends gs r.1 ∧ r.1.length = gs.length + 3 * as.length ∧ GoodGates inputs r.1 ∧
    r.2.length = as.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs notSel = !(wireVal x gs sel) →
      decodeNum x r.1 r.2 = if wireVal x gs sel then decodeNum x gs as else decodeNum x gs bs := by
  induction as generalizing gs bs with
  | nil =>
    cases bs with
    | nil =>
      refine ⟨Extends_refl gs, by simp [emitMuxAux], hg, by simp [emitMuxAux],
        fun _ h => by simp [emitMuxAux] at h, fun x _ _ => by simp [emitMuxAux, decodeNum]⟩
    | cons _ _ => simp at hlen
  | cons a atl ih =>
    cases bs with
    | nil => simp at hlen
    | cons b btl =>
      simp only [List.length_cons] at hlen
      simp only [emitMuxAux]
      have h1 := addAnd_spec (a := sel) (b := a) hg hsel (has a (List.mem_cons_self ..))
      rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
      set r1 := addAnd inputs gs sel a
      have h2 := addAnd_spec (a := notSel) (b := b) hg1 (by omega) (by have := hbs b (List.mem_cons_self ..); omega)
      rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
      set r2 := addAnd inputs r1.1 notSel b
      have h3 := addOr_spec (a := r1.2) (b := r2.2) hg2 (by omega) hw2
      rcases h3 with ⟨he3, hl3, hg3, hw3, hv3⟩
      set r3 := addOr inputs r2.1 r1.2 r2.2
      have has3 : ∀ u ∈ atl, u < inputs + r3.1.length :=
        fun u hu => by have := has u (List.mem_cons_of_mem _ hu); omega
      have hbs3 : ∀ u ∈ btl, u < inputs + r3.1.length :=
        fun u hu => by have := hbs u (List.mem_cons_of_mem _ hu); omega
      have h4 := ih hg3 (by omega) (by omega) (by omega) has3 hbs3
      rcases h4 with ⟨he4, hl4, hg4, hlen4, hws4, hv4⟩
      refine ⟨Extends_trans he1 (Extends_trans he2 (Extends_trans he3 he4)),
        by simp only [List.length_cons]; rw [hl4, hl3, hl2, hl1]; omega, hg4, by simp [hlen4], ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu4
        · have := Extends_len he4; omega
        · exact hws4 u hu4
      · intro x hx hns
        simp only [decodeNum]
        have he13 := Extends_trans he1 (Extends_trans he2 he3)
        have hns3 : wireVal x r3.1 notSel = !(wireVal x r3.1 sel) := by
          rw [wireVal_extends he13 (by rw [hx]; omega), wireVal_extends he13 (by rw [hx]; omega), hns]
        rw [wireVal_extends he4 (by rw [hx]; exact hw3), hv3 x hx,
            wireVal_extends he2 (by rw [hx]; exact hw1),
            hv1 x hx, hv2 x hx,
            wireVal_extends he1 (by rw [hx]; exact hnsel),
            wireVal_extends he1 (by rw [hx]; exact hbs b (List.mem_cons_self ..)),
            hv4 x hx hns3,
            wireVal_extends he13 (by rw [hx]; exact hsel),
            decodeNum_extends he13 (fun u hu => by have := has u (List.mem_cons_of_mem _ hu); rw [hx]; omega),
            decodeNum_extends he13 (fun u hu => by have := hbs u (List.mem_cons_of_mem _ hu); rw [hx]; omega),
            hns]
        cases wireVal x gs sel <;> simp

private def emitMuxList (inputs : Nat) (gs : List Gate) (sel : Nat) (as bs : List Nat) :
    List Gate × List Nat :=
  let r0 := addNot inputs gs sel
  emitMuxAux inputs r0.1 sel r0.2 as bs

private theorem emitMuxList_spec {inputs : Nat} {gs : List Gate} {sel : Nat} {as bs : List Nat}
    (hg : GoodGates inputs gs) (hsel : sel < inputs + gs.length)
    (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < inputs + gs.length) (hbs : ∀ w ∈ bs, w < inputs + gs.length) :
    let r := emitMuxList inputs gs sel as bs
    Extends gs r.1 ∧ r.1.length = gs.length + 1 + 3 * as.length ∧ GoodGates inputs r.1 ∧
    r.2.length = as.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ x : List Bool, x.length = inputs →
      decodeNum x r.1 r.2 = if wireVal x gs sel then decodeNum x gs as else decodeNum x gs bs := by
  unfold emitMuxList
  have h0 := addNot_spec (a := sel) hg hsel
  rcases h0 with ⟨he0, hl0, hg0, hw0, hv0⟩
  set r0 := addNot inputs gs sel
  have has0 : ∀ w ∈ as, w < inputs + r0.1.length := fun w hw => by
    have := has w hw; omega
  have hbs0 : ∀ w ∈ bs, w < inputs + r0.1.length := fun w hw => by
    have := hbs w hw; omega
  have h1 := emitMuxAux_spec (sel := sel) (notSel := r0.2) hg0 (by omega) hw0 hlen has0 hbs0
  rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
  refine ⟨Extends_trans he0 he1, by rw [hl1, hl0], hg1, hlen1, hws1, ?_⟩
  intro x hx
  have hns : wireVal x r0.1 r0.2 = !(wireVal x r0.1 sel) := by
    rw [hv0 x hx, wireVal_extends he0 (by rw [hx]; exact hsel)]
  rw [hv1 x hx hns, wireVal_extends he0 (by rw [hx]; exact hsel),
      decodeNum_extends he0 (fun w hw => by rw [hx]; exact has w hw),
      decodeNum_extends he0 (fun w hw => by rw [hx]; exact hbs w hw)]

private def countUnaryAux (inputs : Nat) (gs : List Gate) (flg notFlg prev : Nat) :
    List Nat → List Gate × List Nat
  | [] => (gs, [])
  | c :: cs =>
    let r1 := addAnd inputs gs flg prev
    let r2 := addAnd inputs r1.1 notFlg c
    let r3 := addOr inputs r2.1 r1.2 r2.2
    let r4 := countUnaryAux inputs r3.1 flg notFlg c cs
    (r4.1, r3.2 :: r4.2)

private theorem countUnaryAux_spec {inputs : Nat} {gs : List Gate} {flg notFlg prev : Nat}
    {cnt : List Nat} (hg : GoodGates inputs gs)
    (hflg : flg < inputs + gs.length) (hnsel : notFlg < inputs + gs.length)
    (hprev : prev < inputs + gs.length) (hcnt : ∀ w ∈ cnt, w < inputs + gs.length) :
    let r := countUnaryAux inputs gs flg notFlg prev cnt
    Extends gs r.1 ∧ r.1.length = gs.length + 3 * cnt.length ∧ GoodGates inputs r.1 ∧
    r.2.length = cnt.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ (x : List Bool), x.length = inputs → wireVal x gs notFlg = !(wireVal x gs flg) →
      ∀ p < cnt.length, wireVal x r.1 (r.2.getD p 0) =
        if wireVal x gs flg then wireVal x gs ((prev :: cnt).getD p 0)
        else wireVal x gs (cnt.getD p 0) := by
  induction cnt generalizing gs prev with
  | nil =>
    refine ⟨Extends_refl gs, by simp [countUnaryAux], hg, by simp [countUnaryAux],
      fun _ h => by simp [countUnaryAux] at h, fun _ _ _ p hp => by simp at hp⟩
  | cons c cs ih =>
    simp only [countUnaryAux]
    have h1 := addAnd_spec (a := flg) (b := prev) hg hflg hprev
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addAnd inputs gs flg prev
    have h2 := addAnd_spec (a := notFlg) (b := c) hg1 (by omega) (by have := hcnt c (List.mem_cons_self ..); omega)
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    set r2 := addAnd inputs r1.1 notFlg c
    have h3 := addOr_spec (a := r1.2) (b := r2.2) hg2 (by omega) hw2
    rcases h3 with ⟨he3, hl3, hg3, hw3, hv3⟩
    set r3 := addOr inputs r2.1 r1.2 r2.2
    have he13 := Extends_trans he1 (Extends_trans he2 he3)
    have hcs3 : ∀ w ∈ cs, w < inputs + r3.1.length :=
      fun w hw => by have := hcnt w (List.mem_cons_of_mem _ hw); omega
    have hc3 : c < inputs + r3.1.length :=
      by have := hcnt c (List.mem_cons_self ..); omega
    have h4 := ih hg3 (by omega) (by omega) hc3 hcs3
    rcases h4 with ⟨he4, hl4, hg4, hlen4, hws4, hv4⟩
    refine ⟨Extends_trans he13 he4, by simp only [List.length_cons]; rw [hl4, hl3, hl2, hl1]; omega, hg4, by simp [hlen4], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu4
      · have := Extends_len he4; omega
      · exact hws4 u hu4
    · intro x hx hns p hp
      have hns3 : wireVal x r3.1 notFlg = !(wireVal x r3.1 flg) := by
        rw [wireVal_extends he13 (by rw [hx]; exact hnsel), wireVal_extends he13 (by rw [hx]; exact hflg), hns]
      cases p with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [wireVal_extends he4 (by rw [hx]; exact hw3), hv3 x hx,
            wireVal_extends he2 (by rw [hx]; exact hw1),
            hv1 x hx, hv2 x hx,
            wireVal_extends he1 (by rw [hx]; exact hnsel),
            wireVal_extends he1 (by rw [hx]; exact hcnt c (List.mem_cons_self ..)), hns]
        cases wireVal x gs flg <;> simp
      | succ p =>
        simp only [List.length_cons] at hp
        simp only [List.getD_cons_succ]
        rw [hv4 x hx hns3 p (by omega), wireVal_extends he13 (by rw [hx]; exact hflg)]
        cases p with
        | zero =>
          simp only [List.getD_cons_zero]
          rw [wireVal_extends he13 (by rw [hx]; exact hcnt c (List.mem_cons_self ..))]
          by_cases hcs0 : 0 < cs.length
          · have hm : cs.getD 0 0 ∈ cs := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcs0]
            rw [wireVal_extends he13 (by rw [hx]; exact hcnt _ (List.mem_cons_of_mem _ hm))]
          · have hnil : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil; simp at hp
        | succ p' =>
          simp only [List.getD_cons_succ]
          have hp1 : p' < cs.length := by omega
          have hp2 : p' + 1 < cs.length := by omega
          have hm1 : cs.getD p' 0 ∈ cs := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1]
          have hm2 : cs.getD (p' + 1) 0 ∈ cs := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2]
          rw [wireVal_extends he13 (by rw [hx]; exact hcnt _ (List.mem_cons_of_mem _ hm1)),
              wireVal_extends he13 (by rw [hx]; exact hcnt _ (List.mem_cons_of_mem _ hm2))]

private def countUnaryLoop (inputs : Nat) (gs : List Gate) (wFalse : Nat) :
    List Nat → List Nat → List Gate × List Nat
  | [], cnt => (gs, cnt)
  | flg :: rest, cnt =>
    let r0 := addNot inputs gs flg
    let r1 := countUnaryAux inputs r0.1 flg r0.2 wFalse cnt
    countUnaryLoop inputs r1.1 wFalse rest r1.2

private theorem countUnaryLoop_spec {inputs : Nat} {gs : List Gate} {wFalse : Nat}
    {flags cnt : List Nat} (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (hflags : ∀ f ∈ flags, f < inputs + gs.length)
    (hcnt : ∀ w ∈ cnt, w < inputs + gs.length) :
    let r := countUnaryLoop inputs gs wFalse flags cnt
    Extends gs r.1 ∧ r.1.length = gs.length + flags.length * (1 + 3 * cnt.length) ∧
    GoodGates inputs r.1 ∧ r.2.length = cnt.length ∧ (∀ w ∈ r.2, w < inputs + r.1.length) ∧
    ∀ (x : List Bool) (base : List Bool), x.length = inputs → wireVal x gs wFalse = false →
      (∀ p < cnt.length, wireVal x gs (cnt.getD p 0) = decide (base.count true = p)) →
      ∀ p < cnt.length, wireVal x r.1 (r.2.getD p 0) =
        decide (base.count true + (flags.map (wireVal x gs)).count true = p) := by
  induction flags generalizing gs cnt with
  | nil =>
    refine ⟨Extends_refl gs, by simp [countUnaryLoop], hg, rfl, hcnt, ?_⟩
    intro x base _ _ hbase p hp
    simpa [countUnaryLoop] using hbase p hp
  | cons flg rest ih =>
    simp only [countUnaryLoop]
    have hflg := hflags flg (List.mem_cons_self ..)
    have h0 := addNot_spec (a := flg) hg hflg
    rcases h0 with ⟨he0, hl0, hg0, hw0, hv0⟩
    set r0 := addNot inputs gs flg
    have hcnt0 : ∀ w ∈ cnt, w < inputs + r0.1.length := fun w hw => by
      have := hcnt w hw; omega
    have h1 := countUnaryAux_spec (flg := flg) (notFlg := r0.2) (prev := wFalse) hg0 (by omega) hw0 (by omega) hcnt0
    rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
    set r1 := countUnaryAux inputs r0.1 flg r0.2 wFalse cnt
    have he01 := Extends_trans he0 he1
    have hrest1 : ∀ f ∈ rest, f < inputs + r1.1.length :=
      fun f hf => by have := hflags f (List.mem_cons_of_mem _ hf); have := Extends_len he01; omega
    have h2 := ih hg1 (by have := Extends_len he01; omega) hrest1 hws1
    rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
    refine ⟨Extends_trans he01 he2, by simp only [List.length_cons]; rw [hl2, hl1, hl0, hlen1]; ring, hg2, by omega, hws2, ?_⟩
    intro x base hx hwf_v hbase p hp
    have hwf01 : wireVal x r1.1 wFalse = false := by
      rw [wireVal_extends he01 (by rw [hx]; exact hwf), hwf_v]
    have hwf0 : wireVal x r0.1 wFalse = false := by
      rw [wireVal_extends he0 (by rw [hx]; exact hwf), hwf_v]
    have hns0 : wireVal x r0.1 r0.2 = !(wireVal x r0.1 flg) := by
      rw [hv0 x hx, wireVal_extends he0 (by rw [hx]; exact hflg)]
    have hbase' : ∀ q < r1.2.length,
        wireVal x r1.1 (r1.2.getD q 0) = decide ((wireVal x gs flg :: base).count true = q) := by
      intro q hq
      rw [hv1 x hx hns0 q (by omega)]
      rw [wireVal_extends he0 (by rw [hx]; exact hflg)]
      cases hfv : wireVal x gs flg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hm : cnt.getD q 0 ∈ cnt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : q < cnt.length), Option.getD_some]
          exact List.getElem_mem (by omega : q < cnt.length)
        rw [wireVal_extends he0 (by rw [hx]; exact hcnt _ hm), hbase q (by omega)]
        simp [List.count_cons, hfv]
      · cases q with
        | zero => simp [hwf0, List.count_cons, hfv]
        | succ q' =>
          simp only [↓reduceIte, List.getD_cons_succ]
          have hm : cnt.getD q' 0 ∈ cnt := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : q' < cnt.length)]
          rw [wireVal_extends he0 (by rw [hx]; exact hcnt _ hm), hbase q' (by omega)]
          simp [List.count_cons, hfv, Nat.add_comm]
    have hfin := hv2 x (wireVal x gs flg :: base) hx hwf01 hbase' p (by omega)
    rw [hfin]
    have hmap : rest.map (wireVal x r1.1) = rest.map (wireVal x gs) := by
      rw [List.map_congr_left]
      intro f hf
      exact wireVal_extends he01 (by rw [hx]; exact hflags f (List.mem_cons_of_mem _ hf))
    rw [hmap]
    simp only [List.map_cons, List.count_cons]
    cases hfv : wireVal x gs flg <;> simp <;> omega

private def adjGraph {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) : SimpleGraph (Fin r) where
  Adj u v := adj u v = true
  symm := ⟨fun {u v} h => by rw [← hsym u v]; exact h⟩
  loopless := ⟨fun u h => by rw [hirr u] at h; exact Bool.noConfusion h⟩

private def walkParity (r : Nat) : Nat → (Fin r → Fin r → Bool) → Bool → Fin r → Fin r → Bool
  | 0, _, false, u, v => decide (u = v)
  | 0, _, true, _, _ => false
  | t + 1, adj, b, u, v =>
      walkParity r t adj b u v ||
      (List.finRange r).any (fun w => walkParity r t adj (!b) u w && adj w v)

private theorem walkParity_iff {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (t : Nat) (b : Bool) (u v : Fin r) :
    walkParity r t adj b u v = true ↔
      ∃ p : (adjGraph adj hsym hirr).Walk u v, p.length ≤ t ∧ decide (p.length % 2 = 1) = b := by
  induction t generalizing b u v with
  | zero =>
    cases b
    · simp only [walkParity, decide_eq_true_eq]
      constructor
      · intro h; subst h; exact ⟨.nil, le_rfl, rfl⟩
      · rintro ⟨p, hp, _⟩
        have h0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
        exact SimpleGraph.Walk.eq_of_length_eq_zero h0
    · simp only [walkParity, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro p hp
      have h0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
      simp [h0]
  | succ t ih =>
    simp only [walkParity, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    constructor
    · rintro (h | ⟨w, hw, hadj⟩)
      · obtain ⟨p, hp1, hp2⟩ := (ih b u v).mp h
        exact ⟨p, Nat.le_succ_of_le hp1, hp2⟩
      · obtain ⟨p, hp1, hp2⟩ := (ih (!b) u w).mp hw
        refine ⟨p.concat (show (adjGraph adj hsym hirr).Adj w v from hadj), by rw [SimpleGraph.Walk.length_concat]; omega, ?_⟩
        rw [SimpleGraph.Walk.length_concat]
        cases b <;> simp at hp2 ⊢ <;> omega
    · rintro ⟨p, hp1, hp2⟩
      by_cases hle : p.length ≤ t
      · exact Or.inl ((ih b u v).mpr ⟨p, hle, hp2⟩)
      · have hlen : p.length = t + 1 := by omega
        have hrev_len : p.reverse.length = t + 1 := by simp [hlen]
        cases hpr : p.reverse with
        | nil => simp [hpr] at hrev_len
        | @cons _ w _ hadj q =>
          have hq_len : q.length = t := by
            have := congrArg SimpleGraph.Walk.length hpr
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            omega
          have hpar : decide (q.reverse.length % 2 = 1) = !b := by
            rw [SimpleGraph.Walk.length_reverse, hq_len]
            rw [hlen] at hp2
            cases b <;> simp at hp2 ⊢ <;> omega
          exact Or.inr ⟨w, (ih (!b) u w).mpr ⟨q.reverse, by simp [hq_len], hpar⟩, hadj.symm⟩

private theorem not_isPath_split {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : ¬ p.IsPath) :
    ∃ (z : V) (c : G.Walk z z) (q : G.Walk u v), 0 < c.length ∧ c.length + q.length = p.length := by
  induction p with
  | nil => exact absurd .nil hp
  | @cons u x v hadj p' ih =>
    by_cases hmem : u ∈ p'.support
    · refine ⟨u, .cons hadj (p'.takeUntil u hmem), p'.dropUntil u hmem, by simp, ?_⟩
      have hsp := congrArg SimpleGraph.Walk.length (p'.take_spec hmem)
      rw [SimpleGraph.Walk.length_append] at hsp
      simp only [SimpleGraph.Walk.length_cons]
      omega
    · have hnp : ¬ p'.IsPath := fun h => hp ((SimpleGraph.Walk.cons_isPath_iff hadj p').mpr ⟨h, hmem⟩)
      obtain ⟨z, c, q', hc, hlen⟩ := ih hnp
      exact ⟨z, c, .cons hadj q', hc, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

private theorem bip_iff_no_short_odd_loop {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    (∀ w : Fin r, walkParity r r adj true w w = false) ↔
      (adjGraph adj hsym hirr).IsBipartite := by
  let G := adjGraph adj hsym hirr
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
  constructor
  · intro hnone v p
    by_contra hnot
    have hodd : Odd p.length := Nat.not_even_iff_odd.mp hnot
    let P : Nat → Prop := fun L => ∃ w : Fin r, ∃ c : G.Walk w w, c.length = L ∧ Odd c.length
    have hex : ∃ L, P L := ⟨p.length, v, p, rfl, hodd⟩
    classical
    let Lmin := Nat.find hex
    obtain ⟨w, c, hc_len, hc_odd⟩ := Nat.find_spec hex
    have hpos : 0 < c.length := by
      rcases hc_odd with ⟨k, hk⟩; omega
    cases hc : c with
    | nil => simp [hc] at hpos
    | @cons _ y _ hadj q =>
      have hq_len : c.length = q.length + 1 := by simp [hc]
      by_cases hpath : q.IsPath
      · have hlt : q.length < r := by
          have := hpath.length_lt
          simpa [Fintype.card_fin] using this
        have hle : c.length ≤ r := by omega
        have hpar : decide (c.length % 2 = 1) = true := by
          rcases hc_odd with ⟨k, hk⟩
          simp [hk]
        have htrue : walkParity r r adj true w w = true :=
          (walkParity_iff adj hsym hirr r true w w).mpr ⟨c, hle, hpar⟩
        have hfalse := hnone w
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      · obtain ⟨z, c1, q1, hc1_pos, hsum⟩ := not_isPath_split hpath
        let c2 : G.Walk w w := .cons hadj q1
        have hsum2 : c1.length + c2.length = Lmin := by
          simp [c2, ← hc_len, hq_len, hsum]; omega
        have hc1_lt : c1.length < Lmin := by
          have hc2_pos : 0 < c2.length := by simp [c2]
          omega
        have hc2_lt : c2.length < Lmin := by omega
        dsimp only [Lmin] at hsum2
        have hc_odd' : Odd (c1.length + c2.length) := by rw [hsum2, ← hc_len]; exact hc_odd
        by_cases ho1 : Odd c1.length
        · exact Nat.find_min hex hc1_lt ⟨z, c1, rfl, ho1⟩
        · have ho2 : Odd c2.length := by
            rcases hc_odd' with ⟨k, hk⟩
            have he1 : Even c1.length := Nat.not_odd_iff_even.mp ho1
            rcases he1 with ⟨k1, hk1⟩
            exact ⟨k - k1, by omega⟩
          exact Nat.find_min hex hc2_lt ⟨w, c2, rfl, ho2⟩
  · intro heven w
    by_contra hne
    have htrue : walkParity r r adj true w w = true := Bool.eq_true_of_not_eq_false hne
    obtain ⟨p, -, hp⟩ := (walkParity_iff adj hsym hirr r true w w).mp htrue
    have he := heven w p
    rcases he with ⟨k, hk⟩
    simp [hk] at hp
    omega

private def evenP (r : Nat) (adj : Fin r → Fin r → Bool) (u v : Fin r) : Bool :=
  walkParity r r adj false u v

private def oddP (r : Nat) (adj : Fin r → Fin r → Bool) (u v : Fin r) : Bool :=
  walkParity r r adj true u v

private def reachP (r : Nat) (adj : Fin r → Fin r → Bool) (u v : Fin r) : Bool :=
  evenP r adj u v || oddP r adj u v

private def isRootP (r : Nat) (adj : Fin r → Fin r → Bool) (i : Fin r) : Bool :=
  !(List.finRange r).any (fun j => decide (j.val < i.val) && reachP r adj j i)

private def orientAP (r : Nat) (adj : Fin r → Fin r → Bool) (aT aF : Fin r → Bool) (i : Fin r) : Bool :=
  (List.finRange r).all (fun j => (!evenP r adj i j || aT j) && (!oddP r adj i j || aF j))

private def orientBP (r : Nat) (adj : Fin r → Fin r → Bool) (aT aF : Fin r → Bool) (i : Fin r) : Bool :=
  (List.finRange r).all (fun j => (!evenP r adj i j || aF j) && (!oddP r adj i j || aT j))

private theorem evenP_self {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (u : Fin r) :
    evenP r adj u u = true := by
  exact (walkParity_iff adj hsym hirr r false u u).mpr ⟨.nil, Nat.zero_le _, rfl⟩

private theorem reachP_iff {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) (u v : Fin r) :
    reachP r adj u v = true ↔ (adjGraph adj hsym hirr).Reachable u v := by
  simp only [reachP, evenP, oddP, Bool.or_eq_true, walkParity_iff adj hsym hirr]
  constructor
  · rintro (⟨p, _⟩ | ⟨p, _⟩) <;> exact ⟨p⟩
  · rintro ⟨p⟩
    let q := p.toPath
    have hlt : q.1.length < r := by simpa [Fintype.card_fin] using q.2.length_lt
    by_cases hpar : q.1.length % 2 = 1
    · exact Or.inr ⟨q.1, le_of_lt hlt, by simp [hpar]⟩
    · exact Or.inl ⟨q.1, le_of_lt hlt, by simp [hpar]⟩

private theorem not_even_and_odd_of_bip {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (hbip : (adjGraph adj hsym hirr).IsBipartite) (u v : Fin r) :
    ¬ (evenP r adj u v = true ∧ oddP r adj u v = true) := by
  rintro ⟨he, ho⟩
  obtain ⟨pe, -, hpe⟩ := (walkParity_iff adj hsym hirr r false u v).mp he
  obtain ⟨po, -, hpo⟩ := (walkParity_iff adj hsym hirr r true u v).mp ho
  have heven := (SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hbip) u (pe.append po.reverse)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at heven
  rcases heven with ⟨k, hk⟩
  simp at hpe hpo
  omega

private theorem parity_adj_of_bip {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (hbip : (adjGraph adj hsym hirr).IsBipartite) {w u v : Fin r}
    (hadj : adj u v = true) (hru : reachP r adj w u = true) :
    evenP r adj w v = oddP r adj w u ∧ oddP r adj w v = evenP r adj w u := by
  have h1 : (adjGraph adj hsym hirr).Reachable w u := (reachP_iff adj hsym hirr w u).mp hru
  have h2 : (adjGraph adj hsym hirr).Reachable w v := h1.trans ⟨SimpleGraph.Walk.cons hadj .nil⟩
  have hrv : reachP r adj w v = true := (reachP_iff adj hsym hirr w v).mpr h2
  have heven := SimpleGraph.isBipartite_iff_forall_walk_even_length.mp hbip
  have hno_u := not_even_and_odd_of_bip adj hsym hirr hbip w u
  have hno_v := not_even_and_odd_of_bip adj hsym hirr hbip w v
  have hadjG : (adjGraph adj hsym hirr).Adj u v := hadj
  have hE : ∀ a b, evenP r adj a b = true ↔ ∃ p : (adjGraph adj hsym hirr).Walk a b, Even p.length := by
    intro a b
    constructor
    · intro h
      obtain ⟨p, -, hp⟩ := (walkParity_iff adj hsym hirr r false a b).mp h
      simp at hp
      exact ⟨p, Nat.even_iff.mpr (by omega)⟩
    · rintro ⟨p, hp⟩
      have hru' : reachP r adj a b = true := (reachP_iff adj hsym hirr a b).mpr ⟨p⟩
      rcases (by simpa [reachP] using hru' : evenP r adj a b = true ∨ oddP r adj a b = true) with he' | ho'
      · exact he'
      · obtain ⟨q, -, hq⟩ := (walkParity_iff adj hsym hirr r true a b).mp ho'
        have hcl := heven a (p.append q.reverse)
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hcl
        rcases hp with ⟨k1, hk1⟩; rcases hcl with ⟨k2, hk2⟩; simp at hq; omega
  have hO : ∀ a b, oddP r adj a b = true ↔ ∃ p : (adjGraph adj hsym hirr).Walk a b, Odd p.length := by
    intro a b
    constructor
    · intro h
      obtain ⟨p, -, hp⟩ := (walkParity_iff adj hsym hirr r true a b).mp h
      simp at hp
      exact ⟨p, Nat.odd_iff.mpr (by omega)⟩
    · rintro ⟨p, hp⟩
      have hru' : reachP r adj a b = true := (reachP_iff adj hsym hirr a b).mpr ⟨p⟩
      rcases (by simpa [reachP] using hru' : evenP r adj a b = true ∨ oddP r adj a b = true) with he' | ho'
      · obtain ⟨q, -, hq⟩ := (walkParity_iff adj hsym hirr r false a b).mp he'
        have hcl := heven a (p.append q.reverse)
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hcl
        rcases hp with ⟨k1, hk1⟩; rcases hcl with ⟨k2, hk2⟩; simp at hq; omega
      · exact ho'
  have hEvOu : evenP r adj w v = oddP r adj w u := by
    rw [Bool.eq_iff_iff, hE, hO]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p.concat hadjG.symm, ?_⟩
      simp only [SimpleGraph.Walk.length_concat]; exact hp.add_one
    · rintro ⟨p, hp⟩
      refine ⟨p.concat hadjG, ?_⟩
      simp only [SimpleGraph.Walk.length_concat]; exact hp.add_one
  have hOvEu : oddP r adj w v = evenP r adj w u := by
    rw [Bool.eq_iff_iff, hO, hE]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p.concat hadjG.symm, ?_⟩
      simp only [SimpleGraph.Walk.length_concat]; exact hp.add_one
    · rintro ⟨p, hp⟩
      refine ⟨p.concat hadjG, ?_⟩
      simp only [SimpleGraph.Walk.length_concat]; exact hp.add_one
  exact ⟨hEvOu, hOvEu⟩

private theorem walkParity_sound {r : Nat} (adj : Fin r → Fin r → Bool)
    (U' : Finset (Fin r)) (g : Fin r → Bool)
    (hclosed : ∀ u ∈ U', ∀ v, adj u v = true → v ∈ U')
    (hvalid : ∀ u ∈ U', ∀ v ∈ U', adj u v = true → g u ≠ g v)
    (t : Nat) (b : Bool) (u v : Fin r) (hu : u ∈ U')
    (hw : walkParity r t adj b u v = true) :
    v ∈ U' ∧ (if b then g u ≠ g v else g u = g v) := by
  induction t generalizing b u v with
  | zero =>
    cases b
    · simp only [walkParity, decide_eq_true_eq] at hw
      subst hw; exact ⟨hu, rfl⟩
    · simp [walkParity] at hw
  | succ t ih =>
    simp only [walkParity, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true] at hw
    rcases hw with h | ⟨w, hw', hadj⟩
    · exact ih b u v hu h
    · obtain ⟨hwU, hgw⟩ := ih (!b) u w hu hw'
      have hvU := hclosed w hwU v hadj
      have hne := hvalid w hwU v hvU hadj
      refine ⟨hvU, ?_⟩
      cases hb : b
      · subst hb; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hgw ⊢
        cases hgu : g u <;> cases hgw' : g w <;> cases hgv : g v <;> simp_all
      · subst hb; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgw ⊢
        cases hgu : g u <;> cases hgw' : g w <;> cases hgv : g v <;> simp_all

private def Covered (r : Nat) (adj : Fin r → Fin r → Bool) (k : Nat) : Finset (Fin r) :=
  Finset.univ.filter (fun j => ∃ i : Fin r, i.val < k ∧ isRootP r adj i = true ∧ reachP r adj i j = true)

private def validOn (r : Nat) (adj : Fin r → Fin r → Bool) (aT aF : Fin r → Bool)
    (U' : Finset (Fin r)) (g : Fin r → Bool) : Prop :=
  (∀ j ∈ U', cond (g j) (aT j) (aF j) = true) ∧
  (∀ u ∈ U', ∀ v ∈ U', adj u v = true → g u ≠ g v) ∧
  (∀ j, j ∉ U' → g j = false)

private noncomputable def countDP (r : Nat) (adj : Fin r → Fin r → Bool) (aT aF : Fin r → Bool)
    (k s : Nat) : Nat :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.univ.filter (fun g : Fin r → Bool =>
    validOn r adj aT aF (Covered r adj k) g ∧ (Finset.univ.filter (fun j => g j = true)).card = s)).card

private theorem Covered_zero (r : Nat) (adj : Fin r → Fin r → Bool) :
    Covered r adj 0 = ∅ := by
  ext j
  simp [Covered]

private theorem Covered_full {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    Covered r adj r = Finset.univ := by
  ext j
  simp only [Covered, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  let P : Nat → Prop := fun k => ∃ i : Fin r, i.val = k ∧ reachP r adj i j = true
  have hex : ∃ k, P k := ⟨j.val, j, rfl, by simp [reachP, evenP_self adj hsym hirr]⟩
  classical
  let kmin := Nat.find hex
  obtain ⟨i, hi_val, hi_reach⟩ := Nat.find_spec hex
  refine ⟨i, i.isLt, ?_, hi_reach⟩
  simp only [isRootP, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and]
  intro i' hlt hr'
  have h1 := (reachP_iff adj hsym hirr i' i).mp hr'
  have h2 := (reachP_iff adj hsym hirr i j).mp hi_reach
  have h3 := (reachP_iff adj hsym hirr i' j).mpr (h1.trans h2)
  exact Nat.find_min hex (by omega : i'.val < kmin) ⟨i', rfl, h3⟩

private theorem countDP_zero (r : Nat) (adj : Fin r → Fin r → Bool) (aT aF : Fin r → Bool) (s : Nat) :
    countDP r adj aT aF 0 s = if s = 0 then 1 else 0 := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  unfold countDP
  simp_rw [Covered_zero]
  by_cases hs : s = 0
  · subst hs; simp only [↓reduceIte]
    have hset : (Finset.univ.filter (fun g : Fin r → Bool =>
        validOn r adj aT aF ∅ g ∧ (Finset.univ.filter (fun j => g j = true)).card = 0)) =
        {fun _ => false} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, validOn,
        Finset.notMem_empty, false_implies, implies_true, true_and, not_false_eq_true]
      constructor
      · rintro ⟨hg, -⟩; ext j; exact hg j (by simp)
      · rintro rfl; exact ⟨fun _ _ => rfl, by simp⟩
    rw [hset, Finset.card_singleton]
  · simp only [hs, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro g _ hcond
    rcases hcond with ⟨⟨-, -, hg⟩, hcard⟩
    have h0 : g = fun _ => false := by ext j; exact hg j (by simp)
    subst h0
    simp at hcard
    exact hs hcard.symm

private theorem countDP_step {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (hbip : (adjGraph adj hsym hirr).IsBipartite) (aT aF : Fin r → Bool)
    (k : Nat) (hk : k < r) (s : Nat) :
    let i : Fin r := ⟨k, hk⟩
    let P := Finset.univ.filter (fun j => evenP r adj i j = true)
    let Q := Finset.univ.filter (fun j => oddP r adj i j = true)
    countDP r adj aT aF (k + 1) s =
      if isRootP r adj i = false then countDP r adj aT aF k s
      else
        (if orientAP r adj aT aF i = true ∧ P.card ≤ s then countDP r adj aT aF k (s - P.card) else 0) +
        (if orientBP r adj aT aF i = true ∧ Q.card ≤ s then countDP r adj aT aF k (s - Q.card) else 0) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro i P Q
  by_cases hroot : isRootP r adj i = false
  · simp only [hroot, ↓reduceIte]
    unfold countDP
    congr 2
    ext g
    have hcov : Covered r adj (k + 1) = Covered r adj k := by
      ext j
      simp only [Covered, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i', hi', hir, hr⟩
        by_cases hlt : i'.val < k
        · exact ⟨i', hlt, hir, hr⟩
        · have heq : i' = i := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi') (Nat.not_lt.mp hlt))
          subst heq
          rw [hir] at hroot
          exact Bool.noConfusion hroot
      · rintro ⟨i', hi', hir, hr⟩
        exact ⟨i', Nat.lt_succ_of_lt hi', hir, hr⟩
    rw [hcov]
  · have hrootT : isRootP r adj i = true := Bool.eq_true_of_not_eq_false hroot
    rw [if_neg hroot]
    let U0 := Covered r adj k
    let C := Finset.univ.filter (fun j => reachP r adj i j = true)
    have hdisj : Disjoint U0 C := by
      rw [Finset.disjoint_left]
      intro j hj0 hjC
      simp only [U0, Covered, Finset.mem_filter, Finset.mem_univ, true_and] at hj0
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hjC
      rcases hj0 with ⟨i', hi', hir', hr'⟩
      have h1 := (reachP_iff adj hsym hirr i' j).mp hr'
      have h2 := (reachP_iff adj hsym hirr i j).mp hjC
      have h3 := (reachP_iff adj hsym hirr i' i).mpr (h1.trans h2.symm)
      simp only [isRootP, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
        List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and] at hrootT
      exact hrootT i' hi' h3
    have hcov : Covered r adj (k + 1) = U0 ∪ C := by
      ext j
      simp only [Covered, U0, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i', hi', hir, hr⟩
        by_cases hlt : i'.val < k
        · exact Or.inl ⟨i', hlt, hir, hr⟩
        · have heq : i' = i := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi') (Nat.not_lt.mp hlt))
          subst heq; exact Or.inr hr
      · rintro (⟨i', hi', hir, hr⟩ | hr)
        · exact ⟨i', Nat.lt_succ_of_lt hi', hir, hr⟩
        · exact ⟨i, Nat.lt_succ_self k, hrootT, hr⟩
    have hnoedge : ∀ u ∈ U0, ∀ v ∈ C, adj u v = false := by
      intro u hu0 v hvC
      by_contra hadj
      have hadjT : adj u v = true := Bool.eq_true_of_not_eq_false hadj
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hvC
      have h1 := (reachP_iff adj hsym hirr i v).mp hvC
      have h2 : (adjGraph adj hsym hirr).Reachable u v := ⟨SimpleGraph.Walk.cons hadjT .nil⟩
      have huC : u ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (reachP_iff adj hsym hirr i u).mpr (h1.trans h2.symm)
      exact Finset.disjoint_left.mp hdisj hu0 huC
    have hCclosed : ∀ u ∈ C, ∀ v, adj u v = true → v ∈ C := by
      intro u huC v hadj
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at huC ⊢
      have h1 := (reachP_iff adj hsym hirr i u).mp huC
      exact (reachP_iff adj hsym hirr i v).mpr (h1.trans ⟨SimpleGraph.Walk.cons hadj .nil⟩)
    have hPQ_disj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro j hjP hjQ
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hjP hjQ
      exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨hjP, hjQ⟩
    have hCPQ : C = P ∪ Q := by
      ext j
      simp only [C, P, Q, reachP, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.or_eq_true]
    have hiC : i ∈ C := by
      dsimp only [C]
      simp [reachP, evenP_self adj hsym hirr]
    have hEi : evenP r adj i i = true := evenP_self adj hsym hirr i
    have hOi : oddP r adj i i = false := by
      by_contra h
      have hT := Bool.eq_true_of_not_eq_false h
      exact not_even_and_odd_of_bip adj hsym hirr hbip i i ⟨hEi, hT⟩
    have hoA_iff : orientAP r adj aT aF i = true ↔
        ∀ j ∈ C, cond (evenP r adj i j) (aT j) (aF j) = true := by
      simp only [orientAP, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', C, Finset.mem_filter, Finset.mem_univ, true_and, reachP]
      constructor
      · intro h j hj
        rcases h j with ⟨h1, h2⟩
        by_cases hE : evenP r adj i j = true
        · simp only [hE, ↓reduceIte]
          rcases h1 with h1' | h1'
          · rw [hE] at h1'; exact Bool.noConfusion h1'
          · exact h1'
        · have hO : oddP r adj i j = true := by
            rcases (by simpa using hj : evenP r adj i j = true ∨ oddP r adj i j = true) with h' | h'
            · exact absurd h' hE
            · exact h'
          simp only [hE, Bool.false_eq_true, ↓reduceIte]
          rcases h2 with h2' | h2'
          · rw [hO] at h2'; exact Bool.noConfusion h2'
          · exact h2'
      · intro h j
        constructor
        · by_cases hE : evenP r adj i j = true
          · right
            have hjC : evenP r adj i j = true ∨ oddP r adj i j = true := Or.inl hE
            simpa [hE] using h j hjC
          · left; exact Bool.eq_false_iff.mpr hE
        · by_cases hO : oddP r adj i j = true
          · right
            have hE : evenP r adj i j = false := by
              by_contra hE'
              exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨Bool.eq_true_of_not_eq_false hE', hO⟩
            have hjC : evenP r adj i j = true ∨ oddP r adj i j = true := Or.inr hO
            simpa [hE] using h j hjC
          · left; exact Bool.eq_false_iff.mpr hO
    have hoB_iff : orientBP r adj aT aF i = true ↔
        ∀ j ∈ C, cond (oddP r adj i j) (aT j) (aF j) = true := by
      simp only [orientBP, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', C, Finset.mem_filter, Finset.mem_univ, true_and, reachP]
      constructor
      · intro h j hj
        rcases h j with ⟨h1, h2⟩
        by_cases hO : oddP r adj i j = true
        · simp only [hO, ↓reduceIte]
          rcases h2 with h2' | h2'
          · rw [hO] at h2'; exact Bool.noConfusion h2'
          · exact h2'
        · have hE : evenP r adj i j = true := by
            rcases (by simpa using hj : evenP r adj i j = true ∨ oddP r adj i j = true) with h' | h'
            · exact h'
            · exact absurd h' hO
          simp only [hO, Bool.false_eq_true, ↓reduceIte]
          rcases h1 with h1' | h1'
          · rw [hE] at h1'; exact Bool.noConfusion h1'
          · exact h1'
      · intro h j
        constructor
        · by_cases hE : evenP r adj i j = true
          · right
            have hO : oddP r adj i j = false := by
              by_contra hO'
              exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨hE, Bool.eq_true_of_not_eq_false hO'⟩
            have hjC : evenP r adj i j = true ∨ oddP r adj i j = true := Or.inl hE
            simpa [hO] using h j hjC
          · left; exact Bool.eq_false_iff.mpr hE
        · by_cases hO : oddP r adj i j = true
          · right
            have hjC : evenP r adj i j = true ∨ oddP r adj i j = true := Or.inr hO
            simpa [hO] using h j hjC
          · left; exact Bool.eq_false_iff.mpr hO
    let S := Finset.univ.filter (fun g : Fin r → Bool =>
      validOn r adj aT aF (Covered r adj (k + 1)) g ∧ (Finset.univ.filter (fun j => g j = true)).card = s)
    change S.card = _
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun g => g i = true)]
    congr 1
    · by_cases hcond : orientAP r adj aT aF i = true ∧ P.card ≤ s
      · simp only [hcond, and_self, ↓reduceIte]
        unfold countDP
        refine Finset.card_bij (i := fun g _ => fun j => if j ∈ U0 then g j else false) ?_ ?_ ?_
        · intro g hg
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hcov] at hg
          obtain ⟨⟨hval, hcard⟩, hgi⟩ := hg
          obtain ⟨ha, hadj, hout⟩ := hval
          have hgC : ∀ j ∈ C, g j = evenP r adj i j := by
            intro j hjC
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, reachP, Bool.or_eq_true] at hjC
            rcases hjC with hE | hO
            · have h1 := (walkParity_sound adj C g hCclosed (fun u hu v hv => hadj u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r false i j hiC hE).2
              simp only [Bool.false_eq_true, ↓reduceIte] at h1
              rw [← h1, hgi, hE]
            · have h1 := (walkParity_sound adj C g hCclosed (fun u hu v hv => hadj u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r true i j hiC hO).2
              simp only [↓reduceIte] at h1
              have hE_f : evenP r adj i j = false := by
                by_contra hE'
                exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨Bool.eq_true_of_not_eq_false hE', hO⟩
              rw [hE_f]
              cases hgj : g j
              · rfl
              · rw [hgi, hgj] at h1; exact absurd rfl h1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
          · intro j hj; change j ∈ U0 at hj; change (bif (if j ∈ U0 then g j else false) then aT j else aF j) = true; rw [if_pos hj]; exact ha j (Finset.mem_union_left _ hj)
          · intro u hu v hv huv; change u ∈ U0 at hu; change v ∈ U0 at hv; change (if u ∈ U0 then g u else false) ≠ (if v ∈ U0 then g v else false); rw [if_pos hu, if_pos hv]; exact hadj u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv) huv
          · intro j hj; change j ∉ U0 at hj; exact if_neg hj
          · have hsplit : Finset.univ.filter (fun j => g j = true) =
                Finset.univ.filter (fun j => (if j ∈ U0 then g j else false) = true) ∪ P := by
              ext j
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hj0 : j ∈ U0
              · simp only [hj0, ↓reduceIte]
                exact ⟨Or.inl, fun h => h.elim id (fun hjP => absurd (by rw [hCPQ]; exact Finset.mem_union_left _ hjP) (Finset.disjoint_left.mp hdisj hj0))⟩
              · by_cases hjC : j ∈ C
                · simp only [hj0, ↓reduceIte, Bool.false_eq_true, false_or, P, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hgC j hjC]
                · simp only [hj0, ↓reduceIte, Bool.false_eq_true, false_or, P, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun hgt => absurd hgt (by rw [hout j (by simp [hj0, hjC])]; exact (fun h => Bool.noConfusion h)),
                    fun hE => absurd (by rw [hCPQ]; exact Finset.mem_union_left _ (by simp [P, hE])) hjC⟩
            have hdisj_p : Disjoint (Finset.univ.filter (fun j => (if j ∈ U0 then g j else false) = true)) P := by
              rw [Finset.disjoint_left]
              intro j hj1 hjP
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
              by_cases hj0 : j ∈ U0
              · exact Finset.disjoint_left.mp hdisj hj0 (by rw [hCPQ]; exact Finset.mem_union_left _ hjP)
              · simp only [hj0, ↓reduceIte] at hj1; exact Bool.noConfusion hj1
            have hcard_u : (Finset.univ.filter (fun j => (if j ∈ U0 then g j else false) = true) ∪ P).card = s := by
              rw [← hsplit]; exact hcard
            rw [Finset.card_union_of_disjoint hdisj_p] at hcard_u
            exact Nat.eq_sub_of_add_eq hcard_u
        · intro g1 hg1 g2 hg2 heq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hcov] at hg1 hg2
          have hgC1 : ∀ j ∈ C, g1 j = evenP r adj i j := by
            intro j hjC
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, reachP, Bool.or_eq_true] at hjC
            rcases hjC with hE | hO
            · have h1 := (walkParity_sound adj C g1 hCclosed (fun u hu v hv => hg1.1.1.2.1 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r false i j hiC hE).2
              simp at h1; rw [← h1, hg1.2, hE]
            · have h1 := (walkParity_sound adj C g1 hCclosed (fun u hu v hv => hg1.1.1.2.1 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r true i j hiC hO).2
              simp at h1
              have hE_f : evenP r adj i j = false := by
                by_contra hE'; exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨Bool.eq_true_of_not_eq_false hE', hO⟩
              rw [hE_f]; cases hj : g1 j; rfl; rw [hg1.2, hj] at h1; exact absurd rfl h1
          have hgC2 : ∀ j ∈ C, g2 j = evenP r adj i j := by
            intro j hjC
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, reachP, Bool.or_eq_true] at hjC
            rcases hjC with hE | hO
            · have h1 := (walkParity_sound adj C g2 hCclosed (fun u hu v hv => hg2.1.1.2.1 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r false i j hiC hE).2
              simp at h1; rw [← h1, hg2.2, hE]
            · have h1 := (walkParity_sound adj C g2 hCclosed (fun u hu v hv => hg2.1.1.2.1 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r true i j hiC hO).2
              simp at h1
              have hE_f : evenP r adj i j = false := by
                by_contra hE'; exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨Bool.eq_true_of_not_eq_false hE', hO⟩
              rw [hE_f]; cases hj : g2 j; rfl; rw [hg2.2, hj] at h1; exact absurd rfl h1
          ext j
          by_cases hj0 : j ∈ U0
          · have := congrFun heq j; simpa [hj0] using this
          · by_cases hjC : j ∈ C
            · rw [hgC1 j hjC, hgC2 j hjC]
            · rw [hg1.1.1.2.2 j (by simp [hj0, hjC]), hg2.1.1.2.2 j (by simp [hj0, hjC])]
        · intro g' hg'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
          rcases hg' with ⟨⟨ha', hadj', hout'⟩, hcard'⟩
          let g : Fin r → Bool := fun j => if j ∈ U0 then g' j else if j ∈ C then evenP r adj i j else false
          refine ⟨g, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hcov]
            refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
            · intro j hj
              rcases Finset.mem_union.mp hj with hj0 | hjC
              · have hj0' : j ∈ Covered r adj k := hj0; simpa [g, hj0] using ha' j hj0'
              · have hdisj_j : j ∉ U0 := fun h => Finset.disjoint_left.mp hdisj h hjC
                simpa [g, hdisj_j, hjC] using hoA_iff.mp hcond.1 j hjC
            · intro u hu v hv huv
              rcases Finset.mem_union.mp hu with hu0 | huC <;> rcases Finset.mem_union.mp hv with hv0 | hvC
              · change u ∈ U0 at hu0; change v ∈ U0 at hv0; simpa [g, hu0, hv0] using hadj' u hu0 v hv0 huv
              · change u ∈ U0 at hu0; exact absurd (by rw [hnoedge u hu0 v hvC] at huv; exact huv) Bool.noConfusion
              · exact absurd (by rw [hsym u v, hnoedge v hv0 u huC] at huv; exact huv) Bool.noConfusion
              · have hu0' : u ∉ U0 := fun h => Finset.disjoint_left.mp hdisj h huC
                have hv0' : v ∉ U0 := fun h => Finset.disjoint_left.mp hdisj h hvC
                simp only [g, hu0', hv0', huC, hvC, ↓reduceIte]
                have hru : reachP r adj i u = true := by simpa [C] using huC
                have hpadj := parity_adj_of_bip adj hsym hirr hbip huv hru
                have hno := not_even_and_odd_of_bip adj hsym hirr hbip i u
                have hru' : evenP r adj i u = true ∨ oddP r adj i u = true := by simpa [reachP] using hru
                rw [hpadj.1]
                rcases hru' with hE | hO
                · have hOf : oddP r adj i u = false := by
                    by_contra hO'; exact hno ⟨hE, Bool.eq_true_of_not_eq_false hO'⟩
                  rw [hE, hOf]; exact Bool.noConfusion
                · have hEf : evenP r adj i u = false := by
                    by_contra hE'; exact hno ⟨Bool.eq_true_of_not_eq_false hE', hO⟩
                  rw [hEf, hO]; exact Bool.noConfusion
            · intro j hj
              simp only [Finset.mem_union, not_or] at hj
              simp [g, hj.1, hj.2]
            · have hsplit : Finset.univ.filter (fun j => g j = true) =
                  Finset.univ.filter (fun j => g' j = true) ∪ P := by
                ext j
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hj0 : j ∈ U0
                · simp only [g, hj0, ↓reduceIte]
                  constructor
                  · intro h; exact Or.inl h
                  · rintro (h | hP)
                    · exact h
                    · exfalso; exact Finset.disjoint_left.mp hdisj hj0 (by rw [hCPQ]; exact Finset.mem_union_left _ hP)
                · by_cases hjC : j ∈ C
                  · simp [g, hj0, hjC, hout' j hj0, P]
                  · simp only [g, hj0, hjC, hout' j hj0, ↓reduceIte, Bool.false_eq_true, P, Finset.mem_filter, Finset.mem_univ, true_and, false_or, false_iff]
                    intro hE; exact hjC (by rw [hCPQ]; exact Finset.mem_union_left _ (by simp [P, hE]))
              have hdisj_p : Disjoint (Finset.univ.filter (fun j => g' j = true)) P := by
                rw [Finset.disjoint_left]
                intro j hj1 hjP
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
                by_cases hj0 : j ∈ U0
                · exact Finset.disjoint_left.mp hdisj hj0 (by rw [hCPQ]; exact Finset.mem_union_left _ hjP)
                · rw [hout' j hj0] at hj1; exact Bool.noConfusion hj1
              rw [hsplit, Finset.card_union_of_disjoint hdisj_p, hcard']
              exact Nat.sub_add_cancel hcond.2
            · have hi0 : i ∉ U0 := fun h => Finset.disjoint_left.mp hdisj h hiC
              simp [g, hi0, hiC, hEi]
          · ext j
            by_cases hj0 : j ∈ U0
            · simp [g, hj0]
            · simp [g, hj0, hout' j hj0]
      · simp only [hcond, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g hg hgi
        have hmem := Finset.mem_filter.mp hg
        have hval := hmem.2.1
        have hcard := hmem.2.2
        rw [hcov] at hval
        have ha := hval.1
        have hadj := hval.2.1
        have hgC : ∀ j ∈ C, g j = evenP r adj i j := by
          intro j hjC
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, reachP, Bool.or_eq_true] at hjC
          rcases hjC with hE | hO
          · have h1 := (walkParity_sound adj C g hCclosed (fun u hu v hv => hadj u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r false i j hiC hE).2
            simp at h1; rw [← h1, hgi, hE]
          · have h1 := (walkParity_sound adj C g hCclosed (fun u hu v hv => hadj u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r true i j hiC hO).2
            simp at h1
            have hE_f : evenP r adj i j = false := by
              by_contra hE'; exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨Bool.eq_true_of_not_eq_false hE', hO⟩
            rw [hE_f]; cases hj : g j; rfl; rw [hgi, hj] at h1; exact absurd rfl h1
        apply hcond
        refine ⟨hoA_iff.mpr (fun j hjC => ?_), ?_⟩
        · have := ha j (Finset.mem_union_right _ hjC)
          rwa [hgC j hjC] at this
        · have hsub : P ⊆ Finset.univ.filter (fun j => g j = true) := by
            intro j hjP
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hjP ⊢
            have hjC : j ∈ C := by rw [hCPQ]; exact Finset.mem_union_left _ (by simp [P, hjP])
            rw [hgC j hjC, hjP]
          rw [← hcard]
          exact Finset.card_le_card hsub
    · by_cases hcond : orientBP r adj aT aF i = true ∧ Q.card ≤ s
      · simp only [hcond, and_self, ↓reduceIte]
        unfold countDP
        refine Finset.card_bij (i := fun g _ => fun j => if j ∈ U0 then g j else false) ?_ ?_ ?_
        · intro g hg
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hcov] at hg
          obtain ⟨⟨hval, hcard⟩, hgi⟩ := hg
          obtain ⟨ha, hadj, hout⟩ := hval
          have hgiF : g i = false := Bool.eq_false_iff.mpr hgi
          have hgC : ∀ j ∈ C, g j = oddP r adj i j := by
            intro j hjC
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, reachP, Bool.or_eq_true] at hjC
            rcases hjC with hE | hO
            · have h1 := (walkParity_sound adj C g hCclosed (fun u hu v hv => hadj u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r false i j hiC hE).2
              simp at h1
              have hO_f : oddP r adj i j = false := by
                by_contra hO'; exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨hE, Bool.eq_true_of_not_eq_false hO'⟩
              rw [hO_f, ← h1, hgiF]
            · have h1 := (walkParity_sound adj C g hCclosed (fun u hu v hv => hadj u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r true i j hiC hO).2
              simp at h1; rw [hO]
              cases hgj : g j
              · rw [hgiF, hgj] at h1; exact absurd rfl h1
              · rfl
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
          · intro j hj; change j ∈ U0 at hj; change (bif (if j ∈ U0 then g j else false) then aT j else aF j) = true; rw [if_pos hj]; exact ha j (Finset.mem_union_left _ hj)
          · intro u hu v hv huv; change u ∈ U0 at hu; change v ∈ U0 at hv; change (if u ∈ U0 then g u else false) ≠ (if v ∈ U0 then g v else false); rw [if_pos hu, if_pos hv]; exact hadj u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv) huv
          · intro j hj; change j ∉ U0 at hj; exact if_neg hj
          · have hsplit : Finset.univ.filter (fun j => g j = true) =
                Finset.univ.filter (fun j => (if j ∈ U0 then g j else false) = true) ∪ Q := by
              ext j
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hj0 : j ∈ U0
              · simp only [hj0, ↓reduceIte]
                exact ⟨Or.inl, fun h => h.elim id (fun hjQ => absurd (by rw [hCPQ]; exact Finset.mem_union_right _ hjQ) (Finset.disjoint_left.mp hdisj hj0))⟩
              · by_cases hjC : j ∈ C
                · simp only [hj0, ↓reduceIte, Bool.false_eq_true, false_or, Q, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hgC j hjC]
                · simp only [hj0, ↓reduceIte, Bool.false_eq_true, false_or, Q, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun hgt => absurd hgt (by rw [hout j (by simp [hj0, hjC])]; exact (fun h => Bool.noConfusion h)),
                    fun hO => absurd (by rw [hCPQ]; exact Finset.mem_union_right _ (by simp [Q, hO])) hjC⟩
            have hdisj_q : Disjoint (Finset.univ.filter (fun j => (if j ∈ U0 then g j else false) = true)) Q := by
              rw [Finset.disjoint_left]
              intro j hj1 hjQ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
              by_cases hj0 : j ∈ U0
              · exact Finset.disjoint_left.mp hdisj hj0 (by rw [hCPQ]; exact Finset.mem_union_right _ hjQ)
              · simp only [hj0, ↓reduceIte] at hj1; exact Bool.noConfusion hj1
            have hcard_u : (Finset.univ.filter (fun j => (if j ∈ U0 then g j else false) = true) ∪ Q).card = s := by
              rw [← hsplit]; exact hcard
            rw [Finset.card_union_of_disjoint hdisj_q] at hcard_u
            exact Nat.eq_sub_of_add_eq hcard_u
        · intro g1 hg1 g2 hg2 heq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hcov] at hg1 hg2
          have hg1F : g1 i = false := Bool.eq_false_iff.mpr hg1.2
          have hg2F : g2 i = false := Bool.eq_false_iff.mpr hg2.2
          have hgC1 : ∀ j ∈ C, g1 j = oddP r adj i j := by
            intro j hjC
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, reachP, Bool.or_eq_true] at hjC
            rcases hjC with hE | hO
            · have h1 := (walkParity_sound adj C g1 hCclosed (fun u hu v hv => hg1.1.1.2.1 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r false i j hiC hE).2
              simp at h1
              have hO_f : oddP r adj i j = false := by
                by_contra hO'; exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨hE, Bool.eq_true_of_not_eq_false hO'⟩
              rw [hO_f, ← h1, hg1F]
            · have h1 := (walkParity_sound adj C g1 hCclosed (fun u hu v hv => hg1.1.1.2.1 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r true i j hiC hO).2
              simp at h1; rw [hO]; cases hj : g1 j; rw [hg1F, hj] at h1; exact absurd rfl h1; rfl
          have hgC2 : ∀ j ∈ C, g2 j = oddP r adj i j := by
            intro j hjC
            simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, reachP, Bool.or_eq_true] at hjC
            rcases hjC with hE | hO
            · have h1 := (walkParity_sound adj C g2 hCclosed (fun u hu v hv => hg2.1.1.2.1 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r false i j hiC hE).2
              simp at h1
              have hO_f : oddP r adj i j = false := by
                by_contra hO'; exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨hE, Bool.eq_true_of_not_eq_false hO'⟩
              rw [hO_f, ← h1, hg2F]
            · have h1 := (walkParity_sound adj C g2 hCclosed (fun u hu v hv => hg2.1.1.2.1 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r true i j hiC hO).2
              simp at h1; rw [hO]; cases hj : g2 j; rw [hg2F, hj] at h1; exact absurd rfl h1; rfl
          ext j
          by_cases hj0 : j ∈ U0
          · have := congrFun heq j; simpa [hj0] using this
          · by_cases hjC : j ∈ C
            · rw [hgC1 j hjC, hgC2 j hjC]
            · rw [hg1.1.1.2.2 j (by simp [hj0, hjC]), hg2.1.1.2.2 j (by simp [hj0, hjC])]
        · intro g' hg'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
          rcases hg' with ⟨⟨ha', hadj', hout'⟩, hcard'⟩
          let g : Fin r → Bool := fun j => if j ∈ U0 then g' j else if j ∈ C then oddP r adj i j else false
          refine ⟨g, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hcov]
            refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
            · intro j hj
              rcases Finset.mem_union.mp hj with hj0 | hjC
              · have hj0' : j ∈ Covered r adj k := hj0; simpa [g, hj0] using ha' j hj0'
              · have hdisj_j : j ∉ U0 := fun h => Finset.disjoint_left.mp hdisj h hjC
                simpa [g, hdisj_j, hjC] using hoB_iff.mp hcond.1 j hjC
            · intro u hu v hv huv
              rcases Finset.mem_union.mp hu with hu0 | huC <;> rcases Finset.mem_union.mp hv with hv0 | hvC
              · change u ∈ U0 at hu0; change v ∈ U0 at hv0; simpa [g, hu0, hv0] using hadj' u hu0 v hv0 huv
              · change u ∈ U0 at hu0; exact absurd (by rw [hnoedge u hu0 v hvC] at huv; exact huv) Bool.noConfusion
              · exact absurd (by rw [hsym u v, hnoedge v hv0 u huC] at huv; exact huv) Bool.noConfusion
              · have hu0' : u ∉ U0 := fun h => Finset.disjoint_left.mp hdisj h huC
                have hv0' : v ∉ U0 := fun h => Finset.disjoint_left.mp hdisj h hvC
                simp only [g, hu0', hv0', huC, hvC, ↓reduceIte]
                have hru : reachP r adj i u = true := by simpa [C] using huC
                have hpadj := parity_adj_of_bip adj hsym hirr hbip huv hru
                have hno := not_even_and_odd_of_bip adj hsym hirr hbip i u
                have hru' : evenP r adj i u = true ∨ oddP r adj i u = true := by simpa [reachP] using hru
                rw [hpadj.2]
                rcases hru' with hE | hO
                · have hOf : oddP r adj i u = false := by
                    by_contra hO'; exact hno ⟨hE, Bool.eq_true_of_not_eq_false hO'⟩
                  rw [hE, hOf]; exact Bool.noConfusion
                · have hEf : evenP r adj i u = false := by
                    by_contra hE'; exact hno ⟨Bool.eq_true_of_not_eq_false hE', hO⟩
                  rw [hEf, hO]; exact Bool.noConfusion
            · intro j hj
              simp only [Finset.mem_union, not_or] at hj
              simp [g, hj.1, hj.2]
            · have hsplit : Finset.univ.filter (fun j => g j = true) =
                  Finset.univ.filter (fun j => g' j = true) ∪ Q := by
                ext j
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hj0 : j ∈ U0
                · simp only [g, hj0, ↓reduceIte]
                  constructor
                  · intro h; exact Or.inl h
                  · rintro (h | hQ)
                    · exact h
                    · exfalso; exact Finset.disjoint_left.mp hdisj hj0 (by rw [hCPQ]; exact Finset.mem_union_right _ hQ)
                · by_cases hjC : j ∈ C
                  · simp [g, hj0, hjC, hout' j hj0, Q]
                  · simp only [g, hj0, hjC, hout' j hj0, ↓reduceIte, Bool.false_eq_true, Q, Finset.mem_filter, Finset.mem_univ, true_and, false_or, false_iff]
                    intro hO; exact hjC (by rw [hCPQ]; exact Finset.mem_union_right _ (by simp [Q, hO]))
              have hdisj_q : Disjoint (Finset.univ.filter (fun j => g' j = true)) Q := by
                rw [Finset.disjoint_left]
                intro j hj1 hjQ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
                by_cases hj0 : j ∈ U0
                · exact Finset.disjoint_left.mp hdisj hj0 (by rw [hCPQ]; exact Finset.mem_union_right _ hjQ)
                · rw [hout' j hj0] at hj1; exact Bool.noConfusion hj1
              rw [hsplit, Finset.card_union_of_disjoint hdisj_q, hcard']
              exact Nat.sub_add_cancel hcond.2
            · have hi0 : i ∉ U0 := fun h => Finset.disjoint_left.mp hdisj h hiC
              simp [g, hi0, hiC, hOi]
          · ext j
            by_cases hj0 : j ∈ U0
            · simp [g, hj0]
            · simp [g, hj0, hout' j hj0]
      · simp only [hcond, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g hg
        by_contra hgi
        have hmem := Finset.mem_filter.mp hg
        have hval := hmem.2.1
        have hcard := hmem.2.2
        rw [hcov] at hval
        have ha := hval.1
        have hadj := hval.2.1
        have hgiF : g i = false := Bool.eq_false_iff.mpr hgi
        have hgC : ∀ j ∈ C, g j = oddP r adj i j := by
          intro j hjC
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, reachP, Bool.or_eq_true] at hjC
          rcases hjC with hE | hO
          · have h1 := (walkParity_sound adj C g hCclosed (fun u hu v hv => hadj u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r false i j hiC hE).2
            simp at h1
            have hO_f : oddP r adj i j = false := by
              by_contra hO'; exact not_even_and_odd_of_bip adj hsym hirr hbip i j ⟨hE, Bool.eq_true_of_not_eq_false hO'⟩
            rw [hO_f, ← h1, hgiF]
          · have h1 := (walkParity_sound adj C g hCclosed (fun u hu v hv => hadj u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)) r true i j hiC hO).2
            simp at h1; rw [hO]; cases hj : g j; rw [hgiF, hj] at h1; exact absurd rfl h1; rfl
        apply hcond
        refine ⟨hoB_iff.mpr (fun j hjC => ?_), ?_⟩
        · have := ha j (Finset.mem_union_right _ hjC)
          rwa [hgC j hjC] at this
        · have hsub : Q ⊆ Finset.univ.filter (fun j => g j = true) := by
            intro j hjQ
            simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hjQ ⊢
            have hjC : j ∈ C := by rw [hCPQ]; exact Finset.mem_union_right _ (by simp [Q, hjQ])
            rw [hgC j hjC, hjQ]
          rw [← hcard]
          exact Finset.card_le_card hsub

private def allFinPairs (r : Nat) : List (Fin r × Fin r) :=
  (List.finRange r).flatMap (fun u => (List.finRange r).map (fun v => (u, v)))

private theorem allFinPairs_length (r : Nat) : (allFinPairs r).length = r * r := by
  simp [allFinPairs, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

private theorem mem_allFinPairs {r : Nat} (a b : Fin r) : (a, b) ∈ allFinPairs r := by
  simp [allFinPairs]

private def buildParityPairs (inputs r : Nat) (gs : List Gate) (wFalse : Nat)
    (adjW evenOld oddOld : Fin r → Fin r → Nat) :
    List (Fin r × Fin r) → List Gate × (Fin r → Fin r → Nat) × (Fin r → Fin r → Nat)
  | [] => (gs, evenOld, oddOld)
  | (u, v) :: rest =>
    let psE := (List.finRange r).map (fun w => (oddOld u w, adjW w v))
    let rE1 := emitWeightedOr inputs gs wFalse psE
    let rE2 := addOr inputs rE1.1 (evenOld u v) rE1.2
    let psO := (List.finRange r).map (fun w => (evenOld u w, adjW w v))
    let rO1 := emitWeightedOr inputs rE2.1 wFalse psO
    let rO2 := addOr inputs rO1.1 (oddOld u v) rO1.2
    let rRest := buildParityPairs inputs r rO2.1 wFalse adjW evenOld oddOld rest
    (rRest.1,
     (fun a b => if a = u ∧ b = v then rE2.2 else rRest.2.1 a b),
     (fun a b => if a = u ∧ b = v then rO2.2 else rRest.2.2 a b))

private theorem buildParityPairs_spec {inputs r : Nat} {gs : List Gate} {wFalse : Nat}
    {adjW evenOld oddOld : Fin r → Fin r → Nat} (ps : List (Fin r × Fin r))
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (hadj : ∀ u v, adjW u v < inputs + gs.length)
    (heven : ∀ u v, evenOld u v < inputs + gs.length)
    (hodd : ∀ u v, oddOld u v < inputs + gs.length) :
    let res := buildParityPairs inputs r gs wFalse adjW evenOld oddOld ps
    Extends gs res.1 ∧ res.1.length = gs.length + ps.length * (4 * r + 2) ∧
    GoodGates inputs res.1 ∧
    (∀ a b, res.2.1 a b < inputs + res.1.length ∧ res.2.2 a b < inputs + res.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      ∀ a b, (a, b) ∈ ps →
        wireVal x res.1 (res.2.1 a b) =
          (wireVal x gs (evenOld a b) || (List.finRange r).any (fun w => wireVal x gs (oddOld a w) && wireVal x gs (adjW w b))) ∧
        wireVal x res.1 (res.2.2 a b) =
          (wireVal x gs (oddOld a b) || (List.finRange r).any (fun w => wireVal x gs (evenOld a w) && wireVal x gs (adjW w b))) := by
  induction ps generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildParityPairs], hg,
      fun a b => ⟨heven a b, hodd a b⟩, fun _ _ _ a b h => by simp at h⟩
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [buildParityPairs]
    set psE := (List.finRange r).map (fun w => (oddOld u w, adjW w v))
    have hpsE : ∀ q ∈ psE, q.1 < inputs + gs.length ∧ q.2 < inputs + gs.length := by
      intro q hq; simp only [psE, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨w, rfl⟩; exact ⟨hodd u w, hadj w v⟩
    have hE1 := emitWeightedOr_spec hg hwf hpsE
    rcases hE1 with ⟨heE1, hlE1, hgE1, hwE1, hvE1⟩
    set rE1 := emitWeightedOr inputs gs wFalse psE
    have hE2 := addOr_spec (a := evenOld u v) (b := rE1.2) hgE1 (by have := heven u v; omega) hwE1
    rcases hE2 with ⟨heE2, hlE2, hgE2, hwE2, hvE2⟩
    set rE2 := addOr inputs rE1.1 (evenOld u v) rE1.2
    have heE := Extends_trans heE1 heE2
    set psO := (List.finRange r).map (fun w => (evenOld u w, adjW w v))
    have hpsO : ∀ q ∈ psO, q.1 < inputs + rE2.1.length ∧ q.2 < inputs + rE2.1.length := by
      intro q hq; simp only [psO, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with ⟨w, rfl⟩; exact ⟨by have := heven u w; omega, by have := hadj w v; omega⟩
    have hO1 := emitWeightedOr_spec (wFalse := wFalse) hgE2 (by omega) hpsO
    rcases hO1 with ⟨heO1, hlO1, hgO1, hwO1, hvO1⟩
    set rO1 := emitWeightedOr inputs rE2.1 wFalse psO
    have hO2 := addOr_spec (a := oddOld u v) (b := rO1.2) hgO1 (by have := hodd u v; omega) hwO1
    rcases hO2 with ⟨heO2, hlO2, hgO2, hwO2, hvO2⟩
    set rO2 := addOr inputs rO1.1 (oddOld u v) rO1.2
    have heEO := Extends_trans heE (Extends_trans heO1 heO2)
    have hlenEO : rO2.1.length = gs.length + (4 * r + 2) := by
      have hpsEl : psE.length = r := by simp [psE]
      have hpsOl : psO.length = r := by simp [psO]
      omega
    have hih := ih hgO2 (by omega) (fun a b => by have := hadj a b; omega)
      (fun a b => by have := heven a b; omega) (fun a b => by have := hodd a b; omega)
    rcases hih with ⟨heR, hlR, hgR, hwsR, hvR⟩
    set rRest := buildParityPairs inputs r rO2.1 wFalse adjW evenOld oddOld rest
    refine ⟨Extends_trans heEO heR, by simp only [List.length_cons]; rw [hlR, hlenEO]; ring, hgR,
      fun a b => ?_, fun x hx hwf_v a b hab => ?_⟩
    · split_ifs
      · have := Extends_len heR; exact ⟨by omega, by omega⟩
      · exact hwsR a b
    · have hwfE2 : wireVal x rE2.1 wFalse = false := by
        rw [wireVal_extends heE (by rw [hx]; exact hwf), hwf_v]
      have hwfO2 : wireVal x rO2.1 wFalse = false := by
        rw [wireVal_extends heEO (by rw [hx]; exact hwf), hwf_v]
      have hvE_val : wireVal x rE2.1 rE2.2 =
          (wireVal x gs (evenOld u v) || (List.finRange r).any (fun w => wireVal x gs (oddOld u w) && wireVal x gs (adjW w v))) := by
        rw [hvE2 x hx, wireVal_extends heE1 (by rw [hx]; exact heven u v), hvE1 x hx hwf_v]
        simp [psE, List.any_map]
        rfl
      have hvO_val : wireVal x rO2.1 rO2.2 =
          (wireVal x gs (oddOld u v) || (List.finRange r).any (fun w => wireVal x gs (evenOld u w) && wireVal x gs (adjW w v))) := by
        rw [hvO2 x hx, wireVal_extends heO1 (by rw [hx]; exact by have := hodd u v; omega),
            wireVal_extends heE (by rw [hx]; exact hodd u v), hvO1 x hx hwfE2]
        have hmapO : (List.finRange r).any (fun w => wireVal x rE2.1 (evenOld u w) && wireVal x rE2.1 (adjW w v)) =
            (List.finRange r).any (fun w => wireVal x gs (evenOld u w) && wireVal x gs (adjW w v)) := by
          rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
          exact ⟨fun ⟨w, hw1, hw2⟩ => ⟨w, by rwa [← wireVal_extends heE (by rw [hx]; exact heven u w)],
              by rwa [← wireVal_extends heE (by rw [hx]; exact hadj w v)]⟩,
            fun ⟨w, hw1, hw2⟩ => ⟨w, by rwa [wireVal_extends heE (by rw [hx]; exact heven u w)],
              by rwa [wireVal_extends heE (by rw [hx]; exact hadj w v)]⟩⟩
        simp only [psO, List.any_map]
        exact congrArg _ hmapO
      by_cases hmatch : a = u ∧ b = v
      · rcases hmatch with ⟨rfl, rfl⟩
        simp only [eq_self_iff_true, and_self, ↓reduceIte]
        have heO12 : Extends rE2.1 rRest.1 := Extends_trans (Extends_trans heO1 heO2) heR
        have hlenE2 : rE2.2 < inputs + rE2.1.length := hwE2
        rw [wireVal_extends heO12 (by rw [hx]; exact hlenE2),
            wireVal_extends heR (by rw [hx]; exact hwO2), hvE_val, hvO_val]
        exact ⟨rfl, rfl⟩
      · simp only [hmatch, ↓reduceIte]
        have hab' : (a, b) ∈ rest := by
          rcases List.mem_cons.mp hab with heq | hmem
          · exfalso; apply hmatch; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          · exact hmem
        have hv := hvR x hx hwfO2 a b hab'
        have he_ev := wireVal_extends heEO (by rw [hx]; exact heven a b)
        have he_od := wireVal_extends heEO (by rw [hx]; exact hodd a b)
        have hany1 : (List.finRange r).any (fun w => wireVal x rO2.1 (oddOld a w) && wireVal x rO2.1 (adjW w b)) =
            (List.finRange r).any (fun w => wireVal x gs (oddOld a w) && wireVal x gs (adjW w b)) := by
          rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
          exact ⟨fun ⟨w, hw1, hw2⟩ => ⟨w, by rwa [← wireVal_extends heEO (by rw [hx]; exact hodd a w)],
              by rwa [← wireVal_extends heEO (by rw [hx]; exact hadj w b)]⟩,
            fun ⟨w, hw1, hw2⟩ => ⟨w, by rwa [wireVal_extends heEO (by rw [hx]; exact hodd a w)],
              by rwa [wireVal_extends heEO (by rw [hx]; exact hadj w b)]⟩⟩
        have hany2 : (List.finRange r).any (fun w => wireVal x rO2.1 (evenOld a w) && wireVal x rO2.1 (adjW w b)) =
            (List.finRange r).any (fun w => wireVal x gs (evenOld a w) && wireVal x gs (adjW w b)) := by
          rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
          exact ⟨fun ⟨w, hw1, hw2⟩ => ⟨w, by rwa [← wireVal_extends heEO (by rw [hx]; exact heven a w)],
              by rwa [← wireVal_extends heEO (by rw [hx]; exact hadj w b)]⟩,
            fun ⟨w, hw1, hw2⟩ => ⟨w, by rwa [wireVal_extends heEO (by rw [hx]; exact heven a w)],
              by rwa [wireVal_extends heEO (by rw [hx]; exact hadj w b)]⟩⟩
        rw [he_ev, he_od, hany1, hany2] at hv
        exact hv

private def buildParityLoop (inputs r : Nat) (gs : List Gate) (wFalse : Nat)
    (adjW even0 odd0 : Fin r → Fin r → Nat) :
    Nat → List Gate × (Fin r → Fin r → Nat) × (Fin r → Fin r → Nat)
  | 0 => (gs, even0, odd0)
  | t + 1 =>
    let prev := buildParityLoop inputs r gs wFalse adjW even0 odd0 t
    buildParityPairs inputs r prev.1 wFalse adjW prev.2.1 prev.2.2 (allFinPairs r)

private theorem buildParityLoop_spec {inputs r : Nat} {gs : List Gate} {wFalse wTrue : Nat}
    {adjW : Fin r → Fin r → Nat} (t : Nat)
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length) (hwt : wTrue < inputs + gs.length)
    (hadj : ∀ u v, adjW u v < inputs + gs.length) :
    let even0 : Fin r → Fin r → Nat := fun u v => if u = v then wTrue else wFalse
    let odd0 : Fin r → Fin r → Nat := fun _ _ => wFalse
    let res := buildParityLoop inputs r gs wFalse adjW even0 odd0 t
    Extends gs res.1 ∧ res.1.length = gs.length + t * (r * r * (4 * r + 2)) ∧
    GoodGates inputs res.1 ∧
    (∀ u v, res.2.1 u v < inputs + res.1.length ∧ res.2.2 u v < inputs + res.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false → wireVal x gs wTrue = true →
      ∀ (adj : Fin r → Fin r → Bool), (∀ u v, wireVal x gs (adjW u v) = adj u v) →
      ∀ u v, wireVal x res.1 (res.2.1 u v) = walkParity r t adj false u v ∧
             wireVal x res.1 (res.2.2 u v) = walkParity r t adj true u v := by
  intro even0 odd0
  induction t with
  | zero =>
    refine ⟨Extends_refl gs, by simp [buildParityLoop], hg, fun u v => ⟨by simp [buildParityLoop, even0]; split_ifs <;> assumption, by simp [buildParityLoop, odd0, hwf]⟩,
      fun x hx hwf_v hwt_v adj _ u v => ?_⟩
    simp only [buildParityLoop, walkParity]
    constructor
    · by_cases h : u = v <;> simp [even0, h, hwt_v, hwf_v]
    · simp [odd0, hwf_v]
  | succ t ih =>
    rcases ih with ⟨heP, hlP, hgP, hwsP, hvP⟩
    set prev := buildParityLoop inputs r gs wFalse adjW even0 odd0 t
    have hlP' : prev.1.length = gs.length + t * (r * r * (4 * r + 2)) := hlP
    have heP_len : gs.length ≤ prev.1.length := Extends_len heP
    have hstep := buildParityPairs_spec (gs := prev.1) (wFalse := wFalse) (adjW := adjW)
      (evenOld := prev.2.1) (oddOld := prev.2.2) (allFinPairs r) hgP (by omega)
      (fun u v => by have := hadj u v; omega)
      (fun u v => (hwsP u v).1) (fun u v => (hwsP u v).2)
    rcases hstep with ⟨heS, hlS, hgS, hwsS, hvS⟩
    refine ⟨Extends_trans heP heS, by simp only [buildParityLoop]; rw [hlS, allFinPairs_length, hlP]; ring,
      hgS, hwsS, fun x hx hwf_v hwt_v adj hadj_v u v => ?_⟩
    have hwfP : wireVal x prev.1 wFalse = false := by rw [wireVal_extends heP (by rw [hx]; exact hwf), hwf_v]
    have hv := hvS x hx hwfP u v (mem_allFinPairs u v)
    have hprev := hvP x hx hwf_v hwt_v adj hadj_v
    have hadjP : ∀ a b, wireVal x prev.1 (adjW a b) = adj a b := fun a b => by
      rw [wireVal_extends heP (by rw [hx]; exact hadj a b), hadj_v a b]
    simp only [buildParityLoop]
    rw [hv.1, hv.2]
    simp only [walkParity, Bool.not_false, Bool.not_true]
    constructor
    · congr 1
      · exact (hprev u v).1
      · rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
        constructor <;> rintro ⟨w, h1, h2⟩ <;> refine ⟨w, ?_, ?_⟩
        · rwa [(hprev u w).2] at h1
        · rwa [hadjP w v] at h2
        · rwa [(hprev u w).2]
        · rwa [hadjP w v]
    · congr 1
      · exact (hprev u v).2
      · rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
        constructor <;> rintro ⟨w, h1, h2⟩ <;> refine ⟨w, ?_, ?_⟩
        · rwa [(hprev u w).1] at h1
        · rwa [hadjP w v] at h2
        · rwa [(hprev u w).1]
        · rwa [hadjP w v]

private def buildNotDiag {r : Nat} (inputs : Nat) (gs : List Gate) (oddW : Fin r → Fin r → Nat) :
    List (Fin r) → List Gate × List Nat
  | [] => (gs, [])
  | w :: ws =>
    let r1 := addNot inputs gs (oddW w w)
    let r2 := buildNotDiag inputs r1.1 oddW ws
    (r2.1, r1.2 :: r2.2)

private theorem buildNotDiag_spec {r : Nat} {inputs : Nat} {gs : List Gate}
    {oddW : Fin r → Fin r → Nat} (ws : List (Fin r))
    (hg : GoodGates inputs gs) (hodd : ∀ w, oddW w w < inputs + gs.length) :
    let res := buildNotDiag inputs gs oddW ws
    Extends gs res.1 ∧ res.1.length = gs.length + ws.length ∧ GoodGates inputs res.1 ∧
    res.2.length = ws.length ∧ (∀ u ∈ res.2, u < inputs + res.1.length) ∧
    ∀ x : List Bool, x.length = inputs →
      res.2.all (wireVal x res.1) = ws.all (fun w => !(wireVal x gs (oddW w w))) := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildNotDiag], hg, by simp [buildNotDiag],
      fun _ h => by simp [buildNotDiag] at h, fun _ _ => by simp [buildNotDiag]⟩
  | cons w tl ih =>
    simp only [buildNotDiag]
    have h1 := addNot_spec (a := oddW w w) hg (hodd w)
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addNot inputs gs (oddW w w)
    have h2 := ih hg1 (fun u => by have := hodd u; omega)
    rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp [hl2, hl1]; omega, hg2, by simp [hlen2], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu2
      · have := Extends_len he2; omega
      · exact hws2 u hu2
    · intro x hx
      simp only [List.all_cons]
      rw [wireVal_extends he2 (by rw [hx]; exact hw1), hv1 x hx, hv2 x hx]
      congr 1
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
      constructor <;> intro h u hu <;> have := h u hu
      · rwa [wireVal_extends he1 (by rw [hx]; exact hodd u)] at this
      · rwa [wireVal_extends he1 (by rw [hx]; exact hodd u)]

private def buildBipOK (inputs r : Nat) (gs : List Gate) (wTrue : Nat)
    (oddW : Fin r → Fin r → Nat) : List Gate × Nat :=
  let r1 := buildNotDiag inputs gs oddW (List.finRange r)
  emitAndList inputs r1.1 wTrue r1.2

private theorem buildBipOK_spec {inputs r : Nat} {gs : List Gate} {wTrue : Nat}
    {oddW : Fin r → Fin r → Nat} (hg : GoodGates inputs gs)
    (hwt : wTrue < inputs + gs.length) (hodd : ∀ w, oddW w w < inputs + gs.length) :
    let res := buildBipOK inputs r gs wTrue oddW
    Extends gs res.1 ∧ res.1.length = gs.length + 2 * r ∧ GoodGates inputs res.1 ∧
    res.2 < inputs + res.1.length ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wTrue = true →
      wireVal x res.1 res.2 = (List.finRange r).all (fun w => !(wireVal x gs (oddW w w))) := by
  unfold buildBipOK
  have h1 := buildNotDiag_spec (List.finRange r) hg hodd
  rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
  set r1 := buildNotDiag inputs gs oddW (List.finRange r)
  have h2 := emitAndList_spec (acc := wTrue) hg1 (by omega) hws1
  rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
  refine ⟨Extends_trans he1 he2, by rw [hl2, hl1, hlen1]; simp; omega, hg2, hw2, ?_⟩
  intro x hx hwt_v
  rw [hv2 x hx, wireVal_extends he1 (by rw [hx]; exact hwt), hwt_v, Bool.true_and, hv1 x hx]

private def buildReachList {r : Nat} (inputs : Nat) (gs : List Gate)
    (evenW oddW : Fin r → Fin r → Nat) (i : Fin r) : List (Fin r) → List Gate × List Nat
  | [] => (gs, [])
  | j :: js =>
    let r1 := addOr inputs gs (evenW j i) (oddW j i)
    let r2 := buildReachList inputs r1.1 evenW oddW i js
    (r2.1, r1.2 :: r2.2)

private theorem buildReachList_spec {r : Nat} {inputs : Nat} {gs : List Gate}
    {evenW oddW : Fin r → Fin r → Nat} {i : Fin r} (js : List (Fin r))
    (hg : GoodGates inputs gs)
    (heven : ∀ u v, evenW u v < inputs + gs.length)
    (hodd : ∀ u v, oddW u v < inputs + gs.length) :
    let res := buildReachList inputs gs evenW oddW i js
    Extends gs res.1 ∧ res.1.length = gs.length + js.length ∧ GoodGates inputs res.1 ∧
    res.2.length = js.length ∧ (∀ u ∈ res.2, u < inputs + res.1.length) ∧
    ∀ x : List Bool, x.length = inputs →
      res.2.any (wireVal x res.1) = js.any (fun j => wireVal x gs (evenW j i) || wireVal x gs (oddW j i)) := by
  induction js generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildReachList], hg, by simp [buildReachList],
      fun _ h => by simp [buildReachList] at h, fun _ _ => by simp [buildReachList]⟩
  | cons j tl ih =>
    simp only [buildReachList]
    have h1 := addOr_spec (a := evenW j i) (b := oddW j i) hg (heven j i) (hodd j i)
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addOr inputs gs (evenW j i) (oddW j i)
    have h2 := ih hg1 (fun u v => by have := heven u v; omega) (fun u v => by have := hodd u v; omega)
    rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp [hl2, hl1]; omega, hg2, by simp [hlen2], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu2
      · have := Extends_len he2; omega
      · exact hws2 u hu2
    · intro x hx
      simp only [List.any_cons]
      rw [wireVal_extends he2 (by rw [hx]; exact hw1), hv1 x hx, hv2 x hx]
      congr 1
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
      exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, by
          rwa [wireVal_extends he1 (by rw [hx]; exact heven u i),
               wireVal_extends he1 (by rw [hx]; exact hodd u i)] at h⟩,
        fun ⟨u, hu, h⟩ => ⟨u, hu, by
          rwa [wireVal_extends he1 (by rw [hx]; exact heven u i),
               wireVal_extends he1 (by rw [hx]; exact hodd u i)]⟩⟩

private def buildIsRoot {r : Nat} (inputs : Nat) (gs : List Gate) (wFalse : Nat)
    (evenW oddW : Fin r → Fin r → Nat) (i : Fin r) : List Gate × Nat :=
  let js := (List.finRange r).filter (fun j => decide (j.val < i.val))
  let r1 := buildReachList inputs gs evenW oddW i js
  let r2 := emitOrList inputs r1.1 wFalse r1.2
  addNot inputs r2.1 r2.2

private theorem buildIsRoot_spec {r : Nat} {inputs : Nat} {gs : List Gate} {wFalse : Nat}
    {evenW oddW : Fin r → Fin r → Nat} {i : Fin r}
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (heven : ∀ u v, evenW u v < inputs + gs.length)
    (hodd : ∀ u v, oddW u v < inputs + gs.length) :
    let res := buildIsRoot inputs gs wFalse evenW oddW i
    Extends gs res.1 ∧ res.1.length ≤ gs.length + 2 * r + 1 ∧ GoodGates inputs res.1 ∧
    res.2 < inputs + res.1.length ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      wireVal x res.1 res.2 =
        !(List.finRange r).any (fun j => decide (j.val < i.val) &&
          (wireVal x gs (evenW j i) || wireVal x gs (oddW j i))) := by
  unfold buildIsRoot
  set js := (List.finRange r).filter (fun j => decide (j.val < i.val))
  have hjs : js.length ≤ r := by
    have := List.length_filter_le (fun j : Fin r => decide (j.val < i.val)) (List.finRange r)
    simpa [js] using this
  have h1 := buildReachList_spec (i := i) js hg heven hodd
  rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
  set r1 := buildReachList inputs gs evenW oddW i js
  have h2 := emitOrList_spec (acc := wFalse) hg1 (by omega) hws1
  rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
  set r2 := emitOrList inputs r1.1 wFalse r1.2
  have h3 := addNot_spec (a := r2.2) hg2 hw2
  rcases h3 with ⟨he3, hl3, hg3, hw3, hv3⟩
  refine ⟨Extends_trans he1 (Extends_trans he2 he3), ?_, hg3, hw3, ?_⟩
  · dsimp only [r2, r1] at hl3 hl2
    calc (addNot inputs r2.1 r2.2).1.length
        = r2.1.length + 1 := hl3
      _ = r1.1.length + js.length + 1 := by rw [hl2, hlen1]
      _ = gs.length + js.length + js.length + 1 := by rw [hl1]
      _ ≤ gs.length + 2 * r + 1 := by omega
  intro x hx hwf_v
  rw [hv3 x hx, hv2 x hx, wireVal_extends he1 (by rw [hx]; exact hwf), hwf_v, Bool.false_or, hv1 x hx]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [js, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]

private def buildOrientAux {r : Nat} (inputs : Nat) (gs : List Gate) (acc : Nat)
    (E_row O_row a1W a2W : Fin r → Nat) : List (Fin r) → List Gate × Nat
  | [] => (gs, acc)
  | j :: js =>
    let r1 := addNot inputs gs (E_row j)
    let r2 := addOr inputs r1.1 r1.2 (a1W j)
    let r3 := addNot inputs r2.1 (O_row j)
    let r4 := addOr inputs r3.1 r3.2 (a2W j)
    let r5 := addAnd inputs r4.1 r2.2 r4.2
    let r6 := addAnd inputs r5.1 acc r5.2
    buildOrientAux inputs r6.1 r6.2 E_row O_row a1W a2W js

private theorem buildOrientAux_spec {r : Nat} {inputs : Nat} {gs : List Gate} {acc : Nat}
    {E_row O_row a1W a2W : Fin r → Nat} (js : List (Fin r))
    (hg : GoodGates inputs gs) (hacc : acc < inputs + gs.length)
    (hE : ∀ j, E_row j < inputs + gs.length) (hO : ∀ j, O_row j < inputs + gs.length)
    (ha1 : ∀ j, a1W j < inputs + gs.length) (ha2 : ∀ j, a2W j < inputs + gs.length) :
    let res := buildOrientAux inputs gs acc E_row O_row a1W a2W js
    Extends gs res.1 ∧ res.1.length = gs.length + 6 * js.length ∧ GoodGates inputs res.1 ∧
    res.2 < inputs + res.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x res.1 res.2 =
        (wireVal x gs acc && js.all (fun j =>
          (!(wireVal x gs (E_row j)) || wireVal x gs (a1W j)) &&
          (!(wireVal x gs (O_row j)) || wireVal x gs (a2W j)))) := by
  induction js generalizing gs acc with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildOrientAux], hg, hacc, fun _ _ => by simp [buildOrientAux]⟩
  | cons j tl ih =>
    simp only [buildOrientAux]
    have h1 := addNot_spec (a := E_row j) hg (hE j)
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addNot inputs gs (E_row j)
    have h2 := addOr_spec (a := r1.2) (b := a1W j) hg1 hw1 (by have := ha1 j; omega)
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    set r2 := addOr inputs r1.1 r1.2 (a1W j)
    have h3 := addNot_spec (a := O_row j) hg2 (by have := hO j; omega)
    rcases h3 with ⟨he3, hl3, hg3, hw3, hv3⟩
    set r3 := addNot inputs r2.1 (O_row j)
    have h4 := addOr_spec (a := r3.2) (b := a2W j) hg3 hw3 (by have := ha2 j; omega)
    rcases h4 with ⟨he4, hl4, hg4, hw4, hv4⟩
    set r4 := addOr inputs r3.1 r3.2 (a2W j)
    have h5 := addAnd_spec (a := r2.2) (b := r4.2) hg4 (by omega) hw4
    rcases h5 with ⟨he5, hl5, hg5, hw5, hv5⟩
    set r5 := addAnd inputs r4.1 r2.2 r4.2
    have h6 := addAnd_spec (a := acc) (b := r5.2) hg5 (by omega) hw5
    rcases h6 with ⟨he6, hl6, hg6, hw6, hv6⟩
    set r6 := addAnd inputs r5.1 acc r5.2
    have he16 := Extends_trans he1 (Extends_trans he2 (Extends_trans he3 (Extends_trans he4 (Extends_trans he5 he6))))
    have hlen16 : r6.1.length = gs.length + 6 := by rw [hl6, hl5, hl4, hl3, hl2, hl1]
    have hih := ih hg6 hw6 (fun u => by have := hE u; omega) (fun u => by have := hO u; omega)
      (fun u => by have := ha1 u; omega) (fun u => by have := ha2 u; omega)
    rcases hih with ⟨he7, hl7, hg7, hw7, hv7⟩
    refine ⟨Extends_trans he16 he7, by simp only [List.length_cons]; rw [hl7, hlen16]; ring, hg7, hw7, ?_⟩
    intro x hx
    have he12 := Extends_trans he1 he2
    have he13 := Extends_trans he12 he3
    have he15 := Extends_trans he13 (Extends_trans he4 he5)
    rw [hv7 x hx, hv6 x hx, wireVal_extends he15 (by rw [hx]; exact hacc),
        hv5 x hx, wireVal_extends (Extends_trans he3 he4) (by rw [hx]; exact hw2),
        hv4 x hx, wireVal_extends (idx := a2W j) he13 (by rw [hx]; exact ha2 j),
        hv3 x hx, wireVal_extends (idx := O_row j) he12 (by rw [hx]; exact hO j),
        hv2 x hx, wireVal_extends (idx := a1W j) he1 (by rw [hx]; exact ha1 j), hv1 x hx]
    have hall : tl.all (fun u => (!(wireVal x r6.1 (E_row u)) || wireVal x r6.1 (a1W u)) &&
        (!(wireVal x r6.1 (O_row u)) || wireVal x r6.1 (a2W u))) =
        tl.all (fun u => (!(wireVal x gs (E_row u)) || wireVal x gs (a1W u)) &&
        (!(wireVal x gs (O_row u)) || wireVal x gs (a2W u))) := by
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
      constructor <;> intro h u hu <;> have := h u hu
      · rwa [wireVal_extends he16 (by rw [hx]; exact hE u), wireVal_extends he16 (by rw [hx]; exact ha1 u),
             wireVal_extends he16 (by rw [hx]; exact hO u), wireVal_extends he16 (by rw [hx]; exact ha2 u)] at this
      · rwa [wireVal_extends he16 (by rw [hx]; exact hE u), wireVal_extends he16 (by rw [hx]; exact ha1 u),
             wireVal_extends he16 (by rw [hx]; exact hO u), wireVal_extends he16 (by rw [hx]; exact ha2 u)]
    rw [hall, List.all_cons, Bool.and_assoc]

private def buildShiftBits (inputs : Nat) (gs : List Gate) (wFalse : Nat)
    (eqW : List Nat) (dp : List (List Nat)) (s : Nat) : List Nat → List Gate × List Nat
  | [] => (gs, [])
  | b :: bs =>
    let ps := (List.range (s + 1)).map (fun p => (eqW.getD p wFalse, (dp.getD (s - p) []).getD b wFalse))
    let r1 := emitWeightedOr inputs gs wFalse ps
    let r2 := buildShiftBits inputs r1.1 wFalse eqW dp s bs
    (r2.1, r1.2 :: r2.2)

private theorem buildShiftBits_spec {inputs : Nat} {gs : List Gate} {wFalse : Nat}
    {eqW : List Nat} {dp : List (List Nat)} {s : Nat} (bs : List Nat)
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (heqW : ∀ w ∈ eqW, w < inputs + gs.length)
    (hdp : ∀ v ∈ dp, ∀ w ∈ v, w < inputs + gs.length) :
    let res := buildShiftBits inputs gs wFalse eqW dp s bs
    Extends gs res.1 ∧ res.1.length = gs.length + bs.length * (2 * (s + 1)) ∧
    GoodGates inputs res.1 ∧ res.2.length = bs.length ∧
    (∀ w ∈ res.2, w < inputs + res.1.length) ∧
    ∀ x : List Bool, x.length = inputs → wireVal x gs wFalse = false →
      ∀ k < bs.length,
        wireVal x res.1 (res.2.getD k 0) =
          (List.range (s + 1)).any (fun p =>
            wireVal x gs (eqW.getD p wFalse) &&
            wireVal x gs ((dp.getD (s - p) []).getD (bs.getD k 0) wFalse)) := by
  induction bs generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildShiftBits], hg, by simp [buildShiftBits],
      fun _ h => by simp [buildShiftBits] at h, fun _ _ _ k hk => by simp at hk⟩
  | cons b tl ih =>
    have hget_eq : ∀ p, eqW.getD p wFalse < inputs + gs.length := fun p => by
      by_cases hp : p < eqW.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
        exact heqW _ (List.getElem_mem hp)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hp), Option.getD_none]
        exact hwf
    have hget_dp : ∀ q b', (dp.getD q []).getD b' wFalse < inputs + gs.length := fun q b' => by
      by_cases hq : q < dp.length
      · have hmv : dp.getD q [] ∈ dp := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
          exact List.getElem_mem hq
        by_cases hb : b' < (dp.getD q []).length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
          exact hdp _ hmv _ (List.getElem_mem hb)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hb), Option.getD_none]
          exact hwf
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hq)]
        exact hwf
    simp only [buildShiftBits]
    set ps := (List.range (s + 1)).map (fun p => (eqW.getD p wFalse, (dp.getD (s - p) []).getD b wFalse))
    have hps : ∀ q ∈ ps, q.1 < inputs + gs.length ∧ q.2 < inputs + gs.length := by
      intro q hq; simp only [ps, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨p, _, rfl⟩; exact ⟨hget_eq p, hget_dp (s - p) b⟩
    have h1 := emitWeightedOr_spec (wFalse := wFalse) hg hwf hps
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := emitWeightedOr inputs gs wFalse ps
    have hps_len : ps.length = s + 1 := by simp [ps]
    have h2 := ih hg1 (by omega) (fun w hw => by have := heqW w hw; omega)
      (fun v hv w hw => by have := hdp v hv w hw; omega)
    rcases h2 with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp only [List.length_cons]; rw [hl2, hl1, hps_len]; ring,
      hg2, by simp [hlen2], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu2
      · have := Extends_len he2; omega
      · exact hws2 u hu2
    · intro x hx hwf_v k hk
      cases k with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [wireVal_extends he2 (by rw [hx]; exact hw1), hv1 x hx hwf_v]
        simp [ps, List.any_map]
        rfl
      | succ k' =>
        simp only [List.length_cons] at hk
        simp only [List.getD_cons_succ]
        have hwf1 : wireVal x r1.1 wFalse = false := by
          rw [wireVal_extends he1 (by rw [hx]; exact hwf), hwf_v]
        rw [hv2 x hx hwf1 k' (by omega)]
        rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
        constructor
        · rintro ⟨p, hp, h1', h2'⟩
          refine ⟨p, hp, ?_, ?_⟩
          · rwa [← wireVal_extends he1 (by rw [hx]; exact hget_eq p)]
          · rwa [← wireVal_extends he1 (by rw [hx]; exact hget_dp (s - p) (tl.getD k' 0))]
        · rintro ⟨p, hp, h1', h2'⟩
          refine ⟨p, hp, ?_, ?_⟩
          · rwa [wireVal_extends he1 (by rw [hx]; exact hget_eq p)]
          · rwa [wireVal_extends he1 (by rw [hx]; exact hget_dp (s - p) (tl.getD k' 0))]

private def buildShift (inputs bits : Nat) (gs : List Gate) (wFalse : Nat)
    (eqW : List Nat) (dp : List (List Nat)) (s : Nat) : List Gate × List Nat :=
  buildShiftBits inputs gs wFalse eqW dp s (List.range bits)

private theorem buildShift_spec {inputs r bits : Nat} {gs : List Gate} {wFalse : Nat}
    {eqW : List Nat} {dp : List (List Nat)} {s : Nat}
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (heqW : eqW.length = r + 1 ∧ ∀ w ∈ eqW, w < inputs + gs.length)
    (hdp : dp.length = r + 1 ∧ ∀ v ∈ dp, v.length = bits ∧ ∀ w ∈ v, w < inputs + gs.length)
    (hs : s ≤ r) :
    let res := buildShift inputs bits gs wFalse eqW dp s
    Extends gs res.1 ∧ res.1.length = gs.length + bits * (2 * (s + 1)) ∧
    GoodGates inputs res.1 ∧ res.2.length = bits ∧
    (∀ w ∈ res.2, w < inputs + res.1.length) ∧
    ∀ (x : List Bool) (countVal : Nat), x.length = inputs → wireVal x gs wFalse = false →
      (∀ p ≤ r, wireVal x gs (eqW.getD p wFalse) = decide (countVal = p)) →
      decodeNum x res.1 res.2 = if countVal ≤ s then decodeNum x gs (dp.getD (s - countVal) []) else 0 := by
  unfold buildShift
  have h1 := buildShiftBits_spec (s := s) (List.range bits) hg hwf heqW.2 (fun v hv w hw => (hdp.2 v hv).2 w hw)
  rcases h1 with ⟨he, hl, hg', hlen, hws, hv⟩
  refine ⟨he, by simpa using hl, hg', by simpa using hlen, hws, ?_⟩
  intro x countVal hx hwf_v hcnt
  apply Nat.eq_of_testBit_eq
  intro b
  rw [decodeNum_testBit]
  by_cases hb : b < bits
  · have hb_len : b < (buildShiftBits inputs gs wFalse eqW dp s (List.range bits)).2.length := by
      rw [hlen, List.length_range]; exact hb
    simp only [hb_len, ↓reduceIte]
    rw [hv x hx hwf_v b (by rw [List.length_range]; exact hb)]
    have hget_b : (List.range bits).getD b 0 = b := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_range]; exact hb),
          Option.getD_some, List.getElem_range]
    rw [hget_b]
    by_cases hcs : countVal ≤ s
    · simp only [hcs, ↓reduceIte]
      have hsc_lt : s - countVal < dp.length := by rw [hdp.1]; omega
      have hsc_mem : dp.getD (s - countVal) [] ∈ dp := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_lt, Option.getD_some]
        exact List.getElem_mem hsc_lt
      have hsc_len : (dp.getD (s - countVal) []).length = bits := (hdp.2 _ hsc_mem).1
      rw [decodeNum_testBit]
      split_ifs with hif
      swap
      · exfalso; rw [hsc_len] at hif; exact hif hb
      have hlen_lt : b < (dp[s - countVal]?.getD []).length := by
        rw [← List.getD_eq_getElem?_getD, hsc_len]; exact hb
      have hw_eq : ((dp.getD (s - countVal) []).getD b wFalse) = (dp.getD (s - countVal) []).getD b 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_lt, Option.getD_some]
      rw [← hw_eq]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
      constructor
      · rintro ⟨p, hp, hp1, hp2⟩
        rw [hcnt p (by omega), decide_eq_true_eq] at hp1
        subst hp1; exact hp2
      · intro h
        exact ⟨countVal, by omega, by rw [hcnt countVal (by omega), decide_eq_true_eq], h⟩
    · simp only [hcs, ↓reduceIte, Nat.zero_testBit]
      rw [Bool.eq_false_iff]; simp only [ne_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        not_exists, not_and]
      intro p hp hp1 _
      rw [hcnt p (by omega), decide_eq_true_eq] at hp1
      omega
  · have hb_len : ¬ b < (buildShiftBits inputs gs wFalse eqW dp s (List.range bits)).2.length := by
      rw [hlen, List.length_range]; exact hb
    simp only [hb_len, ↓reduceIte]
    by_cases hcs : countVal ≤ s
    · simp only [hcs, ↓reduceIte]
      have hsc_lt : s - countVal < dp.length := by rw [hdp.1]; omega
      have hsc_mem : dp.getD (s - countVal) [] ∈ dp := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsc_lt, Option.getD_some]
        exact List.getElem_mem hsc_lt
      have hsc_len : (dp.getD (s - countVal) []).length = bits := (hdp.2 _ hsc_mem).1
      rw [decodeNum_testBit]
      split_ifs with hif
      · exfalso; simp only [List.getD_eq_getElem?_getD] at hsc_len; exact hb (by rw [← hsc_len]; exact hif)
      · simp
    · simp [hcs]

private def buildDPStepS (inputs bits : Nat) (gs : List Gate) (wFalse isRootW orientAW orientBW : Nat)
    (pEqW qEqW : List Nat) (dp : List (List Nat)) : List Nat → List Gate × List (List Nat)
  | [] => (gs, [])
  | s :: ss =>
    let rA := buildShift inputs bits gs wFalse pEqW dp s
    let rB := buildShift inputs bits rA.1 wFalse qEqW dp s
    let rC := emitMaskAdd inputs rB.1 wFalse orientAW rA.2 orientBW rB.2
    let rM := emitMuxList inputs rC.1 isRootW rC.2 (dp.getD s [])
    let rRest := buildDPStepS inputs bits rM.1 wFalse isRootW orientAW orientBW pEqW qEqW dp ss
    (rRest.1, rM.2 :: rRest.2)

private theorem buildDPStepS_spec {inputs r bits : Nat} {gs : List Gate}
    {wFalse isRootW orientAW orientBW : Nat} {pEqW qEqW : List Nat} {dp : List (List Nat)}
    (ss : List Nat) (hss : ∀ s ∈ ss, s ≤ r)
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length)
    (hroot : isRootW < inputs + gs.length)
    (hoA : orientAW < inputs + gs.length) (hoB : orientBW < inputs + gs.length)
    (hpEq : pEqW.length = r + 1 ∧ ∀ w ∈ pEqW, w < inputs + gs.length)
    (hqEq : qEqW.length = r + 1 ∧ ∀ w ∈ qEqW, w < inputs + gs.length)
    (hdp : dp.length = r + 1 ∧ ∀ v ∈ dp, v.length = bits ∧ ∀ w ∈ v, w < inputs + gs.length) :
    let res := buildDPStepS inputs bits gs wFalse isRootW orientAW orientBW pEqW qEqW dp ss
    Extends gs res.1 ∧
    res.1.length ≤ gs.length + ss.length * (4 * bits * (r + 1) + 14 * bits + 1) ∧
    GoodGates inputs res.1 ∧ res.2.length = ss.length ∧
    (∀ v ∈ res.2, v.length = bits ∧ ∀ w ∈ v, w < inputs + res.1.length) ∧
    ∀ (x : List Bool) (pCard qCard : Nat), x.length = inputs → wireVal x gs wFalse = false →
      (∀ p ≤ r, wireVal x gs (pEqW.getD p wFalse) = decide (pCard = p)) →
      (∀ q ≤ r, wireVal x gs (qEqW.getD q wFalse) = decide (qCard = q)) →
      ∀ k < ss.length,
        decodeNum x res.1 (res.2.getD k []) =
          if wireVal x gs isRootW = false then decodeNum x gs (dp.getD (ss.getD k 0) [])
          else ((if wireVal x gs orientAW = true ∧ pCard ≤ ss.getD k 0 then
                  decodeNum x gs (dp.getD (ss.getD k 0 - pCard) []) else 0) +
                (if wireVal x gs orientBW = true ∧ qCard ≤ ss.getD k 0 then
                  decodeNum x gs (dp.getD (ss.getD k 0 - qCard) []) else 0)) % 2 ^ bits := by
  induction ss generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildDPStepS], hg, by simp [buildDPStepS],
      fun _ h => by simp [buildDPStepS] at h, fun _ _ _ _ _ _ _ k hk => by simp at hk⟩
  | cons s tl ih =>
    simp only [buildDPStepS]
    have hs := hss s (List.mem_cons_self ..)
    set rA := buildShift inputs bits gs wFalse pEqW dp s
    have hA := buildShift_spec hg hwf hpEq hdp hs
    rcases hA with ⟨heA, hlA, hgA, hlenA, hwsA, hvA⟩
    have hA_len : gs.length ≤ rA.1.length := Extends_len heA
    set rB := buildShift inputs bits rA.1 wFalse qEqW dp s
    have hB := buildShift_spec (r := r) (gs := rA.1) (wFalse := wFalse) (eqW := qEqW) (dp := dp) hgA
      (by omega) ⟨hqEq.1, fun w hw => by have := hqEq.2 w hw; omega⟩
      ⟨hdp.1, fun v hv => ⟨(hdp.2 v hv).1, fun w hw => by have := (hdp.2 v hv).2 w hw; omega⟩⟩ hs
    rcases hB with ⟨heB, hlB, hgB, hlenB, hwsB, hvB⟩
    have heAB := Extends_trans heA heB
    set rC := emitMaskAdd inputs rB.1 wFalse orientAW rA.2 orientBW rB.2
    have hC := emitMaskAdd_spec hgB (wFalse := wFalse) (f0 := orientAW) (f1 := orientBW)
      (a := rA.2) (b := rB.2) (by have := Extends_len heAB; omega) (by have := Extends_len heAB; omega)
      (by have := Extends_len heAB; omega) (by rw [hlenA, hlenB])
      (fun w hw => by have := hwsA w hw; rw [hlB]; omega) hwsB
    rcases hC with ⟨heC, hlC, hgC, hlenC, hwsC, hvC⟩
    have heABC := Extends_trans heAB heC
    have hdps_lt : s < dp.length := by rw [hdp.1]; omega
    have hdps_mem : dp.getD s [] ∈ dp := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdps_lt, Option.getD_some]
      exact List.getElem_mem hdps_lt
    have hdps_spec := hdp.2 (dp.getD s []) hdps_mem
    have hM := emitMuxList_spec (sel := isRootW) (as := rC.2) (bs := dp.getD s []) hgC
      (by have := Extends_len heABC; omega) (by rw [hlenC, hlenA, hdps_spec.1])
      hwsC (fun w hw => by have := hdps_spec.2 w hw; have := Extends_len heABC; omega)
    rcases hM with ⟨heM, hlM, hgM, hlenM, hwsM, hvM⟩
    set rM := emitMuxList inputs rC.1 isRootW rC.2 (dp.getD s [])
    have heABCM := Extends_trans heABC heM
    have heABCM_len : gs.length ≤ rM.1.length := Extends_len heABCM
    have hlen_step : rM.1.length ≤ gs.length + (4 * bits * (r + 1) + 14 * bits + 1) := by
      dsimp only [rM, rC, rB, rA] at hlM hlC hlB hlA ⊢
      have h4 : 2 * bits * (s + 1) + 2 * bits * (s + 1) = 4 * bits * (s + 1) := by ring
      have hle_s : 4 * bits * (s + 1) ≤ 4 * bits * (r + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [hlM, hlenC, hlenA, hlC, hlenA, hlB, hlA]
      have heq : bits * (2 * (s + 1)) + bits * (2 * (s + 1)) = 4 * bits * (s + 1) := by ring
      have hle : bits * (2 * (s + 1)) + bits * (2 * (s + 1)) ≤ 4 * bits * (r + 1) := by
        rw [heq]; exact hle_s
      omega
    have hih := ih (gs := rM.1) (fun u hu => hss u (List.mem_cons_of_mem _ hu)) hgM
      (by omega) (by omega) (by omega) (by omega)
      ⟨hpEq.1, fun w hw => by have := hpEq.2 w hw; omega⟩
      ⟨hqEq.1, fun w hw => by have := hqEq.2 w hw; omega⟩
      ⟨hdp.1, fun v hv => ⟨(hdp.2 v hv).1, fun w hw => by have := (hdp.2 v hv).2 w hw; omega⟩⟩
    rcases hih with ⟨heR, hlR, hgR, hlenR, hwsR, hvR⟩
    set rRest := buildDPStepS inputs bits rM.1 wFalse isRootW orientAW orientBW pEqW qEqW dp tl
    refine ⟨Extends_trans heABCM heR, ?_, hgR, by change (rM.2 :: rRest.2).length = _; simp [hlenR], ?_, ?_⟩
    · calc rRest.1.length
          ≤ rM.1.length + tl.length * (4 * bits * (r + 1) + 14 * bits + 1) := hlR
        _ ≤ gs.length + (4 * bits * (r + 1) + 14 * bits + 1) + tl.length * (4 * bits * (r + 1) + 14 * bits + 1) :=
            Nat.add_le_add_right hlen_step _
        _ = gs.length + (s :: tl).length * (4 * bits * (r + 1) + 14 * bits + 1) := by
            simp only [List.length_cons]; ring
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv2
      · exact ⟨by rw [hlenM, hlenC, hlenA], fun w hw => by have := hwsM w hw; have := Extends_len heR; omega⟩
      · exact hwsR v hv2
    · intro x pCard qCard hx hwf_v hpC hqC k hk
      cases k with
      | zero =>
        simp only [List.getD_cons_zero]
        have hlen_m : rM.2.length = bits := by rw [hlenM, hlenC, hlenA]
        rw [decodeNum_extends heR (fun w hw => by rw [hx]; exact hwsM w hw), hvM x hx]
        have hwfB : wireVal x rB.1 wFalse = false := by
          rw [wireVal_extends heAB (by rw [hx]; exact hwf), hwf_v]
        have hwfA : wireVal x rA.1 wFalse = false := by
          rw [wireVal_extends heA (by rw [hx]; exact hwf), hwf_v]
        have hqC_A : ∀ q ≤ r, wireVal x rA.1 (qEqW.getD q wFalse) = decide (qCard = q) := fun q hq => by
          have hm : qEqW.getD q wFalse ∈ qEqW := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hqEq.1]; omega), Option.getD_some]
            exact List.getElem_mem (by rw [hqEq.1]; omega)
          rw [wireVal_extends heA (by rw [hx]; exact hqEq.2 _ hm), hqC q hq]
        rw [hvC x hx hwfB, hlenA]
        rw [wireVal_extends heABC (by rw [hx]; exact hroot),
            wireVal_extends heAB (by rw [hx]; exact hoA),
            wireVal_extends heAB (by rw [hx]; exact hoB)]
        have hrA_val : decodeNum x rB.1 rA.2 = if pCard ≤ s then decodeNum x gs (dp.getD (s - pCard) []) else 0 := by
          rw [decodeNum_extends heB (fun w hw => by rw [hx]; exact hwsA w hw), hvA x pCard hx hwf_v hpC]
        have hrB_val : decodeNum x rB.1 rB.2 = if qCard ≤ s then decodeNum x gs (dp.getD (s - qCard) []) else 0 := by
          rw [hvB x qCard hx hwfA hqC_A]
          by_cases hqs : qCard ≤ s
          · simp only [hqs, ↓reduceIte]
            have hlt : s - qCard < dp.length := by rw [hdp.1]; omega
            have hm : dp.getD (s - qCard) [] ∈ dp := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              exact List.getElem_mem hlt
            exact decodeNum_extends heA (fun w hw => by rw [hx]; exact (hdp.2 _ hm).2 w hw)
          · simp [hqs]
        rw [hrA_val, hrB_val,
            decodeNum_extends heABC (fun w hw => by rw [hx]; exact hdps_spec.2 w hw)]
        by_cases hrf : wireVal x gs isRootW = false
        · simp [hrf]
        · have hrt : wireVal x gs isRootW = true := Bool.eq_true_of_not_eq_false hrf
          simp only [hrt, Bool.true_eq_false, ↓reduceIte]
          congr 2
          · by_cases hA1 : wireVal x gs orientAW = true <;> by_cases hA2 : pCard ≤ s <;> simp [hA1, hA2]
          · by_cases hB1 : wireVal x gs orientBW = true <;> by_cases hB2 : qCard ≤ s <;> simp [hB1, hB2]
      | succ k' =>
        simp only [List.length_cons] at hk
        simp only [List.getD_cons_succ]
        have hwfM : wireVal x rM.1 wFalse = false := by
          rw [wireVal_extends heABCM (by rw [hx]; exact hwf), hwf_v]
        have hpM : ∀ p ≤ r, wireVal x rM.1 (pEqW.getD p wFalse) = decide (pCard = p) := fun p hp => by
          have hm : pEqW.getD p wFalse ∈ pEqW := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hpEq.1]; omega), Option.getD_some]
            exact List.getElem_mem (by rw [hpEq.1]; omega)
          rw [wireVal_extends heABCM (by rw [hx]; exact hpEq.2 _ hm), hpC p hp]
        have hqM : ∀ q ≤ r, wireVal x rM.1 (qEqW.getD q wFalse) = decide (qCard = q) := fun q hq => by
          have hm : qEqW.getD q wFalse ∈ qEqW := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hqEq.1]; omega), Option.getD_some]
            exact List.getElem_mem (by rw [hqEq.1]; omega)
          rw [wireVal_extends heABCM (by rw [hx]; exact hqEq.2 _ hm), hqC q hq]
        rw [hvR x pCard qCard hx hwfM hpM hqM k' (by omega)]
        rw [wireVal_extends heABCM (by rw [hx]; exact hroot)]
        have hlt_tl : tl.getD k' 0 ≤ r := by
          have hm : tl.getD k' 0 ∈ tl := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k' < tl.length), Option.getD_some]
            exact List.getElem_mem (by omega : k' < tl.length)
          exact hss _ (List.mem_cons_of_mem _ hm)
        have hd1 : decodeNum x rM.1 (dp.getD (tl.getD k' 0) []) = decodeNum x gs (dp.getD (tl.getD k' 0) []) := by
          have hlt : tl.getD k' 0 < dp.length := by rw [hdp.1]; omega
          have hm : dp.getD (tl.getD k' 0) [] ∈ dp := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          exact decodeNum_extends heABCM (fun w hw => by rw [hx]; exact (hdp.2 _ hm).2 w hw)
        have hd2 : decodeNum x rM.1 (dp.getD (tl.getD k' 0 - pCard) []) = decodeNum x gs (dp.getD (tl.getD k' 0 - pCard) []) := by
          have hlt : tl.getD k' 0 - pCard < dp.length := by rw [hdp.1]; omega
          have hm : dp.getD (tl.getD k' 0 - pCard) [] ∈ dp := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          exact decodeNum_extends heABCM (fun w hw => by rw [hx]; exact (hdp.2 _ hm).2 w hw)
        have hd3 : decodeNum x rM.1 (dp.getD (tl.getD k' 0 - qCard) []) = decodeNum x gs (dp.getD (tl.getD k' 0 - qCard) []) := by
          have hlt : tl.getD k' 0 - qCard < dp.length := by rw [hdp.1]; omega
          have hm : dp.getD (tl.getD k' 0 - qCard) [] ∈ dp := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            exact List.getElem_mem hlt
          exact decodeNum_extends heABCM (fun w hw => by rw [hx]; exact (hdp.2 _ hm).2 w hw)
        rw [hd1, hd2, hd3, wireVal_extends heABCM (by rw [hx]; exact hoA), wireVal_extends heABCM (by rw [hx]; exact hoB)]

private theorem fin_filter_card_eq_count {r : Nat} (p : Fin r → Bool) :
    (Finset.univ.filter (fun j => p j = true)).card = ((List.finRange r).map p).count true := by
  have h1 : (Finset.univ.filter (fun j => p j = true)) =
      ((List.finRange r).filter (fun j => p j)).toFinset := by
    ext j; simp
  rw [h1, List.toFinset_card_of_nodup ((List.nodup_finRange r).filter _)]
  rw [List.count_eq_length_filter, List.filter_map]
  simp [Function.comp_def]

private def buildDPStep (inputs r bits : Nat) (gs : List Gate) (wFalse wTrue : Nat)
    (evenW oddW : Fin r → Fin r → Nat) (aTW aFW : Fin r → Nat)
    (i : Fin r) (dp : List (List Nat)) : List Gate × List (List Nat) :=
  let rRoot := buildIsRoot inputs gs wFalse evenW oddW i
  let rOA := buildOrientAux inputs rRoot.1 wTrue (evenW i) (oddW i) aTW aFW (List.finRange r)
  let rOB := buildOrientAux inputs rOA.1 wTrue (evenW i) (oddW i) aFW aTW (List.finRange r)
  let initCnt := wTrue :: List.replicate r wFalse
  let rPE := countUnaryLoop inputs rOB.1 wFalse ((List.finRange r).map (evenW i)) initCnt
  let rQE := countUnaryLoop inputs rPE.1 wFalse ((List.finRange r).map (oddW i)) initCnt
  buildDPStepS inputs bits rQE.1 wFalse rRoot.2 rOA.2 rOB.2 rPE.2 rQE.2 dp (List.range (r + 1))

private theorem buildDPStep_spec {inputs r bits : Nat} {gs : List Gate} {wFalse wTrue : Nat}
    {evenW oddW : Fin r → Fin r → Nat} {aTW aFW : Fin r → Nat} {i : Fin r} {dp : List (List Nat)}
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length) (hwt : wTrue < inputs + gs.length)
    (heven : ∀ u v, evenW u v < inputs + gs.length) (hodd : ∀ u v, oddW u v < inputs + gs.length)
    (haT : ∀ u, aTW u < inputs + gs.length) (haF : ∀ u, aFW u < inputs + gs.length)
    (hdp : dp.length = r + 1 ∧ ∀ v ∈ dp, v.length = bits ∧ ∀ w ∈ v, w < inputs + gs.length) :
    let res := buildDPStep inputs r bits gs wFalse wTrue evenW oddW aTW aFW i dp
    Extends gs res.1 ∧
    res.1.length ≤ gs.length + (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1)) +
      (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) ∧
    GoodGates inputs res.1 ∧ res.2.length = r + 1 ∧
    (∀ v ∈ res.2, v.length = bits ∧ ∀ w ∈ v, w < inputs + res.1.length) ∧
    ∀ (x : List Bool) (adj : Fin r → Fin r → Bool) (hsym : ∀ u v, adj u v = adj v u)
      (hirr : ∀ u, adj u u = false) (aT aF : Fin r → Bool),
      x.length = inputs → wireVal x gs wFalse = false → wireVal x gs wTrue = true →
      (adjGraph adj hsym hirr).IsBipartite →
      (∀ u v, wireVal x gs (evenW u v) = evenP r adj u v) →
      (∀ u v, wireVal x gs (oddW u v) = oddP r adj u v) →
      (∀ u, wireVal x gs (aTW u) = aT u) →
      (∀ u, wireVal x gs (aFW u) = aF u) →
      (∀ s ≤ r, decodeNum x gs (dp.getD s []) = countDP r adj aT aF i.val s) →
      (∀ s ≤ r, countDP r adj aT aF (i.val + 1) s < 2 ^ bits) →
      ∀ s ≤ r, decodeNum x res.1 (res.2.getD s []) = countDP r adj aT aF (i.val + 1) s := by
  unfold buildDPStep
  set rRoot := buildIsRoot inputs gs wFalse evenW oddW i
  have hR := buildIsRoot_spec (i := i) hg hwf heven hodd
  rcases hR with ⟨heR, hlR, hgR, hwR, hvR⟩
  have heR_len : gs.length ≤ rRoot.1.length := Extends_len heR
  have hwR' : rRoot.2 < inputs + rRoot.1.length := hwR
  set rOA := buildOrientAux inputs rRoot.1 wTrue (evenW i) (oddW i) aTW aFW (List.finRange r)
  have hOA := buildOrientAux_spec (gs := rRoot.1) (acc := wTrue) (E_row := evenW i) (O_row := oddW i) (a1W := aTW) (a2W := aFW) (List.finRange r) hgR (by omega)
    (fun j => by have := heven i j; omega)
    (fun j => by have := hodd i j; omega)
    (fun j => by have := haT j; omega)
    (fun j => by have := haF j; omega)
  rcases hOA with ⟨heOA, hlOA, hgOA, hwOA, hvOA⟩
  have heROA := Extends_trans heR heOA
  have heROA_len : gs.length ≤ rOA.1.length := Extends_len heROA
  have heOA_len : rRoot.1.length ≤ rOA.1.length := Extends_len heOA
  have hwOA' : rOA.2 < inputs + rOA.1.length := hwOA
  set rOB := buildOrientAux inputs rOA.1 wTrue (evenW i) (oddW i) aFW aTW (List.finRange r)
  have hOB := buildOrientAux_spec (gs := rOA.1) (acc := wTrue) (E_row := evenW i) (O_row := oddW i) (a1W := aFW) (a2W := aTW) (List.finRange r) hgOA (by omega)
    (fun j => by have := heven i j; omega)
    (fun j => by have := hodd i j; omega)
    (fun j => by have := haF j; omega)
    (fun j => by have := haT j; omega)
  rcases hOB with ⟨heOB, hlOB, hgOB, hwOB, hvOB⟩
  have heROAB := Extends_trans heROA heOB
  have heROAB_len : gs.length ≤ rOB.1.length := Extends_len heROAB
  have heOB_len : rOA.1.length ≤ rOB.1.length := Extends_len heOB
  have hwOB' : rOB.2 < inputs + rOB.1.length := hwOB
  set initCnt := wTrue :: List.replicate r wFalse
  have hinit_mem : ∀ w ∈ initCnt, w < inputs + rOB.1.length := fun w hw => by
    simp only [initCnt, List.mem_cons, List.mem_replicate] at hw
    rcases hw with rfl | ⟨_, rfl⟩ <;> omega
  set rPE := countUnaryLoop inputs rOB.1 wFalse ((List.finRange r).map (evenW i)) initCnt
  have hPE := countUnaryLoop_spec (gs := rOB.1) (wFalse := wFalse) (flags := (List.finRange r).map (evenW i)) (cnt := initCnt)
    hgOB (by omega)
    (fun f hf => by rcases List.mem_map.mp hf with ⟨j, _, rfl⟩; have := heven i j; omega)
    hinit_mem
  rcases hPE with ⟨hePE, hlPE, hgPE, hlenPE, hwsPE, hvPE⟩
  have heROABP := Extends_trans heROAB hePE
  have heROABP_len : gs.length ≤ rPE.1.length := Extends_len heROABP
  have hePE_len : rOB.1.length ≤ rPE.1.length := Extends_len hePE
  have hinit_mem2 : ∀ w ∈ initCnt, w < inputs + rPE.1.length := fun w hw => by
    have := hinit_mem w hw; omega
  set rQE := countUnaryLoop inputs rPE.1 wFalse ((List.finRange r).map (oddW i)) initCnt
  have hQE := countUnaryLoop_spec (gs := rPE.1) (wFalse := wFalse) (flags := (List.finRange r).map (oddW i)) (cnt := initCnt)
    hgPE (by omega)
    (fun f hf => by rcases List.mem_map.mp hf with ⟨j, _, rfl⟩; have := hodd i j; omega)
    hinit_mem2
  rcases hQE with ⟨heQE, hlQE, hgQE, hlenQE, hwsQE, hvQE⟩
  have heAll := Extends_trans heROABP heQE
  have heAll_len : gs.length ≤ rQE.1.length := Extends_len heAll
  have heQE_len : rPE.1.length ≤ rQE.1.length := Extends_len heQE
  have hinit_len : initCnt.length = r + 1 := by simp [initCnt]
  have hwsPE' : ∀ w ∈ rPE.2, w < inputs + rPE.1.length := hwsPE
  have hlenPE' : rPE.2.length = initCnt.length := hlenPE
  have hlenQE' : rQE.2.length = initCnt.length := hlenQE
  have hwsQE' : ∀ w ∈ rQE.2, w < inputs + rQE.1.length := hwsQE
  have hS := buildDPStepS_spec (r := r) (bits := bits) (gs := rQE.1) (wFalse := wFalse)
    (isRootW := rRoot.2) (orientAW := rOA.2) (orientBW := rOB.2) (pEqW := rPE.2) (qEqW := rQE.2)
    (dp := dp) (List.range (r + 1)) (fun s hs => by simp at hs; omega) hgQE
    (by omega) (by omega) (by omega) (by omega)
    ⟨by rw [hlenPE', hinit_len], fun w hw => by have := hwsPE' w hw; omega⟩
    ⟨by rw [hlenQE', hinit_len], hwsQE'⟩
    ⟨hdp.1, fun v hv => ⟨(hdp.2 v hv).1, fun w hw => by have := (hdp.2 v hv).2 w hw; omega⟩⟩
  rcases hS with ⟨heS, hlS, hgS, hlenS, hwsS, hvS⟩
  refine ⟨Extends_trans heAll heS, ?_, hgS, by simpa using hlenS, hwsS, ?_⟩
  · dsimp only [rRoot, rOA, rOB, rPE, rQE, initCnt] at hlR hlOA hlOB hlPE hlQE hlS ⊢
    have hl_fin : (List.finRange r).length = r := List.length_finRange
    have hl_rng : (List.range (r + 1)).length = r + 1 := List.length_range
    have hl_me : ((List.finRange r).map (evenW i)).length = r := by simp
    have hl_mo : ((List.finRange r).map (oddW i)).length = r := by simp
    rw [hlOA, hl_fin] at hlOB
    rw [hlOB] at hlPE
    rw [hlPE, hl_me] at hlQE
    rw [hlQE, hl_mo, hl_rng] at hlS
    simp only [List.length_cons, List.length_replicate] at hlS hlR ⊢
    have h2r : r * (1 + 3 * (r + 1)) + r * (1 + 3 * (r + 1)) = 2 * r * (1 + 3 * (r + 1)) := by ring
    omega
  · intro x adj hsym hirr aT aF hx hwf_v hwt_v hbip hEv hOd haTv haFv hdp_v hlt_pow s hs
    have hwfAll : wireVal x rQE.1 wFalse = false := by
      rw [wireVal_extends heAll (by rw [hx]; exact hwf), hwf_v]
    let P := Finset.univ.filter (fun j => evenP r adj i j = true)
    let Q := Finset.univ.filter (fun j => oddP r adj i j = true)
    have hPcard : P.card = ((List.finRange r).map (fun j => evenP r adj i j)).count true :=
      fin_filter_card_eq_count _
    have hQcard : Q.card = ((List.finRange r).map (fun j => oddP r adj i j)).count true :=
      fin_filter_card_eq_count _
    have hpC : ∀ p ≤ r, wireVal x rQE.1 (rPE.2.getD p wFalse) = decide (P.card = p) := by
      intro p hp
      have hm : rPE.2.getD p wFalse ∈ rPE.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlenPE, hinit_len]; omega), Option.getD_some]
        exact List.getElem_mem (by rw [hlenPE, hinit_len]; omega)
      have hw0 : rPE.2.getD p wFalse = rPE.2.getD p 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hlenPE, hinit_len]; omega)]
        rfl
      rw [wireVal_extends heQE (by rw [hx]; exact hwsPE _ hm), hw0]
      have hwfOB : wireVal x rOB.1 wFalse = false := by
        rw [wireVal_extends heROAB (by rw [hx]; exact hwf), hwf_v]
      have hbasePE : ∀ q < initCnt.length,
          wireVal x rOB.1 (initCnt.getD q 0) = decide (([] : List Bool).count true = q) := by
        intro q hq
        cases q with
        | zero =>
          simp only [initCnt, List.getD_cons_zero, List.count_nil, decide_eq_true_eq]
          rw [wireVal_extends heROAB (by rw [hx]; exact hwt), hwt_v]; rfl
        | succ q' =>
          simp only [initCnt, List.getD_cons_succ, List.count_nil]
          have hlt_r : q' < r := by rw [hinit_len] at hq; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt_r), Option.getD_some, List.getElem_replicate]
          rw [hwfOB]; simp
      rw [hvPE x [] hx hwfOB hbasePE p (by rw [hinit_len]; omega)]
      have hmap : ((List.finRange r).map (evenW i)).map (wireVal x rOB.1) = (List.finRange r).map (evenP r adj i) := by
        rw [List.map_map]; apply List.map_congr_left; intro j _
        exact (wireVal_extends heROAB (by rw [hx]; exact heven i j)).trans (hEv i j)
      rw [hmap, hPcard]; simp
    have hqC : ∀ q ≤ r, wireVal x rQE.1 (rQE.2.getD q wFalse) = decide (Q.card = q) := by
      intro q hq
      have hw0 : rQE.2.getD q wFalse = rQE.2.getD q 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hlenQE, hinit_len]; omega)]
        rfl
      rw [hw0]
      have hwfPE : wireVal x rPE.1 wFalse = false := by
        rw [wireVal_extends heROABP (by rw [hx]; exact hwf), hwf_v]
      have hbaseQE : ∀ q' < initCnt.length,
          wireVal x rPE.1 (initCnt.getD q' 0) = decide (([] : List Bool).count true = q') := by
        intro q' hq'
        cases q' with
        | zero =>
          simp only [initCnt, List.getD_cons_zero, List.count_nil]
          rw [wireVal_extends heROABP (by rw [hx]; exact hwt), hwt_v]; rfl
        | succ q'' =>
          simp only [initCnt, List.getD_cons_succ, List.count_nil]
          have hlt_r : q'' < r := by rw [hinit_len] at hq'; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hlt_r), Option.getD_some, List.getElem_replicate]
          rw [hwfPE]; simp
      rw [hvQE x [] hx hwfPE hbaseQE q (by rw [hinit_len]; omega)]
      have hmap : ((List.finRange r).map (oddW i)).map (wireVal x rPE.1) = (List.finRange r).map (oddP r adj i) := by
        rw [List.map_map]; apply List.map_congr_left; intro j _
        exact (wireVal_extends heROABP (by rw [hx]; exact hodd i j)).trans (hOd i j)
      rw [hmap, hQcard]; simp
    have hvs := hvS x P.card Q.card hx hwfAll hpC hqC s (by rw [List.length_range]; exact Nat.lt_succ_of_le hs)
    have hrng : (List.range (r + 1)).getD s 0 = s := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_range]; exact Nat.lt_succ_of_le hs),
          Option.getD_some, List.getElem_range]
    rw [hrng] at hvs
    rw [hvs]
    have hroot_val : wireVal x rQE.1 rRoot.2 = isRootP r adj i := by
      have heO := Extends_trans heOA (Extends_trans heOB (Extends_trans hePE heQE))
      rw [wireVal_extends heO (by rw [hx]; exact hwR), hvR x hx hwf_v]
      simp only [isRootP]
      congr 1; rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      constructor <;> rintro ⟨j, hj1, hj2⟩ <;> refine ⟨j, hj1, ?_⟩
      · simpa [reachP, hEv j i, hOd j i] using hj2
      · simpa [reachP, hEv j i, hOd j i] using hj2
    have hoA_val : wireVal x rQE.1 rOA.2 = orientAP r adj aT aF i := by
      have heO := Extends_trans heOB (Extends_trans hePE heQE)
      have heR' : Extends gs rRoot.1 := heR
      rw [wireVal_extends heO (by rw [hx]; exact hwOA), hvOA x hx]
      rw [wireVal_extends heR' (by rw [hx]; exact hwt), hwt_v, Bool.true_and]
      simp only [orientAP]
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_finRange, true_implies]
      constructor <;> intro h j <;> have := h j
      · simpa [wireVal_extends heR' (by rw [hx]; exact heven i j), wireVal_extends heR' (by rw [hx]; exact hodd i j),
               wireVal_extends heR' (by rw [hx]; exact haT j), wireVal_extends heR' (by rw [hx]; exact haF j),
               hEv i j, hOd i j, haTv j, haFv j] using this
      · simpa [wireVal_extends heR' (by rw [hx]; exact heven i j), wireVal_extends heR' (by rw [hx]; exact hodd i j),
               wireVal_extends heR' (by rw [hx]; exact haT j), wireVal_extends heR' (by rw [hx]; exact haF j),
               hEv i j, hOd i j, haTv j, haFv j] using this
    have hoB_val : wireVal x rQE.1 rOB.2 = orientBP r adj aT aF i := by
      have heO := Extends_trans hePE heQE
      have heROA' : Extends gs rOA.1 := heROA
      rw [wireVal_extends heO (by rw [hx]; exact hwOB), hvOB x hx]
      rw [wireVal_extends heROA' (by rw [hx]; exact hwt), hwt_v, Bool.true_and]
      simp only [orientBP]
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_finRange, true_implies]
      constructor <;> intro h j <;> have := h j
      · simpa [wireVal_extends heROA' (by rw [hx]; exact heven i j), wireVal_extends heROA' (by rw [hx]; exact hodd i j),
               wireVal_extends heROA' (by rw [hx]; exact haT j), wireVal_extends heROA' (by rw [hx]; exact haF j),
               hEv i j, hOd i j, haTv j, haFv j] using this
      · simpa [wireVal_extends heROA' (by rw [hx]; exact heven i j), wireVal_extends heROA' (by rw [hx]; exact hodd i j),
               wireVal_extends heROA' (by rw [hx]; exact haT j), wireVal_extends heROA' (by rw [hx]; exact haF j),
               hEv i j, hOd i j, haTv j, haFv j] using this
    have hdp_q : ∀ s' ≤ r, decodeNum x rQE.1 (dp.getD s' []) = countDP r adj aT aF i.val s' := fun s' hs' => by
      have hlt : s' < dp.length := by rw [hdp.1]; omega
      have hm : dp.getD s' [] ∈ dp := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      rw [decodeNum_extends heAll (fun w hw => by rw [hx]; exact (hdp.2 _ hm).2 w hw), hdp_v s' hs']
    rw [hroot_val, hoA_val, hoB_val]
    have hstep_eq := countDP_step adj hsym hirr hbip aT aF i.val i.isLt s
    dsimp only at hstep_eq
    rw [hstep_eq]
    by_cases hrf : isRootP r adj i = false
    · simp only [hrf, ↓reduceIte]; exact hdp_q s hs
    · simp only [hrf, ↓reduceIte]
      have h1 : (if orientAP r adj aT aF i = true ∧ P.card ≤ s then decodeNum x rQE.1 (dp.getD (s - P.card) []) else 0) =
          (if orientAP r adj aT aF i = true ∧ P.card ≤ s then countDP r adj aT aF i.val (s - P.card) else 0) := by
        split_ifs with h
        · exact hdp_q (s - P.card) (by omega)
        · rfl
      have h2 : (if orientBP r adj aT aF i = true ∧ Q.card ≤ s then decodeNum x rQE.1 (dp.getD (s - Q.card) []) else 0) =
          (if orientBP r adj aT aF i = true ∧ Q.card ≤ s then countDP r adj aT aF i.val (s - Q.card) else 0) := by
        split_ifs with h
        · exact hdp_q (s - Q.card) (by omega)
        · rfl
      rw [h1, h2]
      have hmod_lt : (if orientAP r adj aT aF i = true ∧ P.card ≤ s then countDP r adj aT aF i.val (s - P.card) else 0) +
          (if orientBP r adj aT aF i = true ∧ Q.card ≤ s then countDP r adj aT aF i.val (s - Q.card) else 0) < 2 ^ bits := by
        have := hlt_pow s hs
        rw [hstep_eq] at this
        simpa [hrf] using this
      exact Nat.mod_eq_of_lt hmod_lt

private def buildDPPrefix (inputs r bits : Nat) (gs : List Gate) (wFalse wTrue : Nat)
    (evenW oddW : Fin r → Fin r → Nat) (aTW aFW : Fin r → Nat) : Nat → List Gate × List (List Nat)
  | 0 => (gs, (wTrue :: List.replicate (bits - 1) wFalse) :: List.replicate r (List.replicate bits wFalse))
  | k + 1 =>
    let prev := buildDPPrefix inputs r bits gs wFalse wTrue evenW oddW aTW aFW k
    if hk : k < r then
      buildDPStep inputs r bits prev.1 wFalse wTrue evenW oddW aTW aFW ⟨k, hk⟩ prev.2
    else prev

private theorem countDP_lt_pow {r bits : Nat} (adj : Fin r → Fin r → Bool) (aT aF : Fin r → Bool)
    (k s : Nat) (hbits : r < bits) : countDP r adj aT aF k s < 2 ^ bits := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  unfold countDP
  have h1 : (Finset.univ.filter (fun g : Fin r → Bool =>
      validOn r adj aT aF (Covered r adj k) g ∧ (Finset.univ.filter (fun j => g j = true)).card = s)).card ≤
      (Finset.univ : Finset (Fin r → Bool)).card := Finset.card_filter_le _ _
  have h2 : (Finset.univ : Finset (Fin r → Bool)).card = 2 ^ r := by simp
  have hpow : 2 ^ r < 2 ^ bits := Nat.pow_lt_pow_right Nat.one_lt_two hbits
  exact lt_of_le_of_lt (h1.trans_eq h2) hpow

private theorem buildDPPrefix_spec {inputs r bits : Nat} {gs : List Gate} {wFalse wTrue : Nat}
    {evenW oddW : Fin r → Fin r → Nat} {aTW aFW : Fin r → Nat} (k : Nat) (hk : k ≤ r)
    (hbits : r < bits)
    (hg : GoodGates inputs gs) (hwf : wFalse < inputs + gs.length) (hwt : wTrue < inputs + gs.length)
    (heven : ∀ u v, evenW u v < inputs + gs.length) (hodd : ∀ u v, oddW u v < inputs + gs.length)
    (haT : ∀ u, aTW u < inputs + gs.length) (haF : ∀ u, aFW u < inputs + gs.length) :
    let res := buildDPPrefix inputs r bits gs wFalse wTrue evenW oddW aTW aFW k
    Extends gs res.1 ∧
    res.1.length ≤ gs.length + k * (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1)) +
      (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) ∧
    GoodGates inputs res.1 ∧ res.2.length = r + 1 ∧
    (∀ v ∈ res.2, v.length = bits ∧ ∀ w ∈ v, w < inputs + res.1.length) ∧
    ∀ (x : List Bool) (adj : Fin r → Fin r → Bool) (hsym : ∀ u v, adj u v = adj v u)
      (hirr : ∀ u, adj u u = false) (aT aF : Fin r → Bool),
      x.length = inputs → wireVal x gs wFalse = false → wireVal x gs wTrue = true →
      (adjGraph adj hsym hirr).IsBipartite →
      (∀ u v, wireVal x gs (evenW u v) = evenP r adj u v) →
      (∀ u v, wireVal x gs (oddW u v) = oddP r adj u v) →
      (∀ u, wireVal x gs (aTW u) = aT u) →
      (∀ u, wireVal x gs (aFW u) = aF u) →
      ∀ s ≤ r, decodeNum x res.1 (res.2.getD s []) = countDP r adj aT aF k s := by
  induction k with
  | zero =>
    refine ⟨Extends_refl gs, by simp [buildDPPrefix], hg, by simp [buildDPPrefix], ?_, ?_⟩
    · intro v hv
      simp only [buildDPPrefix, List.mem_cons, List.mem_replicate] at hv
      rcases hv with rfl | ⟨_, rfl⟩
      · refine ⟨by simp; omega, fun w hw => ?_⟩
        simp only [List.mem_cons, List.mem_replicate] at hw
        rcases hw with rfl | ⟨_, rfl⟩ <;> assumption
      · refine ⟨by simp, fun w hw => ?_⟩
        simp only [List.mem_replicate] at hw; rcases hw with ⟨_, rfl⟩; exact hwf
    · intro x adj hsym hirr aT aF hx hwf_v hwt_v _ _ _ _ _ s hs
      rw [countDP_zero]
      cases s with
      | zero =>
        simp only [buildDPPrefix, List.getD_cons_zero, decodeNum, ↓reduceIte]
        rw [hwt_v, decodeNum_replicate_false hwf_v]; rfl
      | succ s' =>
        simp only [buildDPPrefix, List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
            List.getElem_replicate, decodeNum_replicate_false hwf_v]
  | succ k ih =>
    set prev := buildDPPrefix inputs r bits gs wFalse wTrue evenW oddW aTW aFW k
    rcases ih (by omega) with ⟨heP, hlP, hgP, hlenP, hwsP, hvP⟩
    have heP_len : gs.length ≤ prev.1.length := Extends_len heP
    have hlP_le : prev.1.length ≤ gs.length + k * (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1)) +
      (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) := hlP
    simp only [buildDPPrefix, dif_pos (by omega : k < r)]
    have hstep := buildDPStep_spec (r := r) (bits := bits) (gs := prev.1) (wFalse := wFalse) (wTrue := wTrue)
      (evenW := evenW) (oddW := oddW) (aTW := aTW) (aFW := aFW) (i := ⟨k, by omega⟩) (dp := prev.2)
      hgP (by omega) (by omega)
      (fun u v => by have := heven u v; omega)
      (fun u v => by have := hodd u v; omega)
      (fun u => by have := haT u; omega)
      (fun u => by have := haF u; omega)
      ⟨hlenP, hwsP⟩
    rcases hstep with ⟨heS, hlS, hgS, hlenS, hwsS, hvS⟩
    refine ⟨Extends_trans heP heS, ?_, hgS, hlenS, hwsS, ?_⟩
    · dsimp only [prev] at hlS ⊢
      calc (buildDPStep inputs r bits (buildDPPrefix inputs r bits gs wFalse wTrue evenW oddW aTW aFW k).1
              wFalse wTrue evenW oddW aTW aFW ⟨k, by omega⟩
              (buildDPPrefix inputs r bits gs wFalse wTrue evenW oddW aTW aFW k).2).1.length
          ≤ (buildDPPrefix inputs r bits gs wFalse wTrue evenW oddW aTW aFW k).1.length +
              (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1)) +
                (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) := hlS
        _ ≤ gs.length + k * (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1)) +
                (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) +
              (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1)) +
                (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) :=
            Nat.add_le_add_right hlP _
        _ = gs.length + (k + 1) * (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1)) +
                (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) := by ring
    · intro x adj hsym hirr aT aF hx hwf_v hwt_v hbip hEv hOd haTv haFv s hs
      have hwfP : wireVal x prev.1 wFalse = false := by rw [wireVal_extends heP (by rw [hx]; exact hwf), hwf_v]
      have hwtP : wireVal x prev.1 wTrue = true := by rw [wireVal_extends heP (by rw [hx]; exact hwt), hwt_v]
      have hEvP : ∀ u v, wireVal x prev.1 (evenW u v) = evenP r adj u v := fun u v => by
        rw [wireVal_extends heP (by rw [hx]; exact heven u v), hEv u v]
      have hOdP : ∀ u v, wireVal x prev.1 (oddW u v) = oddP r adj u v := fun u v => by
        rw [wireVal_extends heP (by rw [hx]; exact hodd u v), hOd u v]
      have haTP : ∀ u, wireVal x prev.1 (aTW u) = aT u := fun u => by
        rw [wireVal_extends heP (by rw [hx]; exact haT u), haTv u]
      have haFP : ∀ u, wireVal x prev.1 (aFW u) = aF u := fun u => by
        rw [wireVal_extends heP (by rw [hx]; exact haF u), haFv u]
      have hprev := hvP x adj hsym hirr aT aF hx hwf_v hwt_v hbip hEv hOd haTv haFv
      have hlt_pow : ∀ s' ≤ r, countDP r adj aT aF (k + 1) s' < 2 ^ bits :=
        fun s' _ => countDP_lt_pow adj aT aF (k + 1) s' hbits
      exact hvS x adj hsym hirr aT aF hx hwfP hwtP hbip hEvP hOdP haTP haFP hprev hlt_pow s hs

private def maskDPList (inputs : Nat) (gs : List Gate) (flag : Nat) :
    List (List Nat) → List Gate × List (List Nat)
  | [] => (gs, [])
  | v :: vs =>
    let r1 := emitMask inputs gs flag v
    let r2 := maskDPList inputs r1.1 flag vs
    (r2.1, r1.2 :: r2.2)

private theorem maskDPList_spec {inputs bits : Nat} {gs : List Gate} {flag : Nat} {dp : List (List Nat)}
    (hg : GoodGates inputs gs) (hflag : flag < inputs + gs.length)
    (hdp : ∀ v ∈ dp, v.length = bits ∧ ∀ w ∈ v, w < inputs + gs.length) :
    let res := maskDPList inputs gs flag dp
    Extends gs res.1 ∧ res.1.length = gs.length + dp.length * bits ∧
    GoodGates inputs res.1 ∧ res.2.length = dp.length ∧
    (∀ v ∈ res.2, v.length = bits ∧ ∀ w ∈ v, w < inputs + res.1.length) ∧
    ∀ x : List Bool, x.length = inputs → ∀ k < dp.length,
      decodeNum x res.1 (res.2.getD k []) =
        if wireVal x gs flag then decodeNum x gs (dp.getD k []) else 0 := by
  induction dp generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [maskDPList], hg, by simp [maskDPList],
      fun _ h => by simp [maskDPList] at h, fun _ _ k hk => by simp at hk⟩
  | cons v tl ih =>
    simp only [maskDPList]
    have hv := hdp v (List.mem_cons_self ..)
    have h1 := emitMask_spec hg hflag hv.2
    rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
    set r1 := emitMask inputs gs flag v
    have hih := ih hg1 (by omega) (fun u hu => ⟨(hdp u (List.mem_cons_of_mem _ hu)).1,
      fun w hw => by have := (hdp u (List.mem_cons_of_mem _ hu)).2 w hw; omega⟩)
    rcases hih with ⟨he2, hl2, hg2, hlen2, hws2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp only [List.length_cons]; rw [hl2, hl1, hv.1]; ring,
      hg2, by simp [hlen2], ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu2
      · exact ⟨by rw [hlen1, hv.1], fun w hw => by have := hws1 w hw; have := Extends_len he2; omega⟩
      · exact hws2 u hu2
    · intro x hx k hk
      cases k with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [decodeNum_extends he2 (fun w hw => by rw [hx]; exact hws1 w hw), hv1 x hx]
      | succ k' =>
        simp only [List.length_cons] at hk
        simp only [List.getD_cons_succ]
        rw [hv2 x hx k' (by omega), wireVal_extends he1 (by rw [hx]; exact hflag)]
        have hm : tl.getD k' [] ∈ tl := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k' < tl.length), Option.getD_some]
          exact List.getElem_mem (by omega : k' < tl.length)
        rw [decodeNum_extends he1 (fun w hw => by rw [hx]; exact (hdp _ (List.mem_cons_of_mem _ hm)).2 w hw)]

private def buildResidual (inputs r bits : Nat) (gs : List Gate) (wFalse wTrue extCondW : Nat)
    (adjW : Fin r → Fin r → Nat) (aTW aFW : Fin r → Nat) : List Gate × List (List Nat) :=
  let rPar := buildParityLoop inputs r gs wFalse adjW
    (fun u v => if u = v then wTrue else wFalse) (fun _ _ => wFalse) r
  let rBip := buildBipOK inputs r rPar.1 wTrue rPar.2.2
  let rCond := addAnd inputs rBip.1 extCondW rBip.2
  let rDP := buildDPPrefix inputs r bits rCond.1 wFalse wTrue rPar.2.1 rPar.2.2 aTW aFW r
  maskDPList inputs rDP.1 rCond.2 rDP.2

private theorem bip_of_coloring {r : Nat} (adj : Fin r → Fin r → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false)
    (g : Fin r → Bool) (hadj_g : ∀ u v, adj u v = true → g u ≠ g v) :
    (adjGraph adj hsym hirr).IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_forall_walk_even_length]
  intro v p
  have hpar : ∀ {u w : Fin r} (q : (adjGraph adj hsym hirr).Walk u w),
      (q.length % 2 = 1 → g u ≠ g w) ∧ (q.length % 2 = 0 → g u = g w) := by
    intro u w q
    induction q with
    | nil =>
      refine ⟨fun h => absurd h (by simp), fun _ => rfl⟩
    | @cons a b c hab q' ih =>
      have hne : g a ≠ g b := hadj_g a b hab
      dsimp only [SimpleGraph.Walk.length_cons]
      refine ⟨fun h1 => ?_, fun h0 => ?_⟩
      · have hbc := ih.2 (by omega)
        exact fun hac => hne (hac.trans hbc.symm)
      · have hbc := ih.1 (by omega)
        cases hga : g a <;> cases hgb : g b <;> cases hgc : g c <;>
          simp only [hga, hgb, hgc, ne_eq, Bool.false_eq_true, Bool.true_eq_false,
            not_false_eq_true, not_true_eq_false] at hne hbc <;> first | contradiction | rfl
  by_contra hodd_p
  have hodd' : Odd p.length := Nat.not_even_iff_odd.mp hodd_p
  rcases hodd' with ⟨k, hk⟩
  exact ((hpar p).1 (by omega)) rfl

private theorem buildResidual_spec {inputs r bits : Nat} {gs : List Gate}
    {wFalse wTrue extCondW : Nat} {adjW : Fin r → Fin r → Nat} {aTW aFW : Fin r → Nat}
    (hbits : r < bits) (hg : GoodGates inputs gs)
    (hwf : wFalse < inputs + gs.length) (hwt : wTrue < inputs + gs.length)
    (hext : extCondW < inputs + gs.length)
    (hadj : ∀ u v, adjW u v < inputs + gs.length)
    (haT : ∀ u, aTW u < inputs + gs.length) (haF : ∀ u, aFW u < inputs + gs.length) :
    let res := buildResidual inputs r bits gs wFalse wTrue extCondW adjW aTW aFW
    Extends gs res.1 ∧
    res.1.length ≤ gs.length + 100 * (r + 1) ^ 4 + 30 * (r + 1) ^ 3 * bits ∧
    GoodGates inputs res.1 ∧ res.2.length = r + 1 ∧
    (∀ v ∈ res.2, v.length = bits ∧ ∀ w ∈ v, w < inputs + res.1.length) ∧
    ∀ (x : List Bool) (adj : Fin r → Fin r → Bool) (hsym : ∀ u v, adj u v = adj v u)
      (hirr : ∀ u, adj u u = false) (aT aF : Fin r → Bool),
      x.length = inputs → wireVal x gs wFalse = false → wireVal x gs wTrue = true →
      (∀ u v, wireVal x gs (adjW u v) = adj u v) →
      (∀ u, wireVal x gs (aTW u) = aT u) →
      (∀ u, wireVal x gs (aFW u) = aF u) →
      ∀ s ≤ r, decodeNum x res.1 (res.2.getD s []) =
        if wireVal x gs extCondW = true then
          letI : ∀ p : Prop, Decidable p := Classical.propDecidable
          (Finset.univ.filter (fun g : Fin r → Bool =>
            (∀ j, (if g j then aT j else aF j) = true) ∧
            (∀ u v, adj u v = true → g u ≠ g v) ∧
            (Finset.univ.filter (fun j => g j = true)).card = s)).card
        else 0 := by
  unfold buildResidual
  set rPar := buildParityLoop inputs r gs wFalse adjW
    (fun u v => if u = v then wTrue else wFalse) (fun _ _ => wFalse) r
  have hPar := buildParityLoop_spec r hg hwf hwt hadj
  rcases hPar with ⟨hePar, hlPar, hgPar, hwsPar, hvPar⟩
  have hePar_len : gs.length ≤ rPar.1.length := Extends_len hePar
  set rBip := buildBipOK inputs r rPar.1 wTrue rPar.2.2
  have hBip := buildBipOK_spec (gs := rPar.1) (wTrue := wTrue) (oddW := rPar.2.2) hgPar
    (by omega) (fun w => (hwsPar w w).2)
  rcases hBip with ⟨heBip, hlBip, hgBip, hwBip, hvBip⟩
  have hePB := Extends_trans hePar heBip
  have hePB_len : gs.length ≤ rBip.1.length := Extends_len hePB
  set rCond := addAnd inputs rBip.1 extCondW rBip.2
  have hCond := addAnd_spec (gs := rBip.1) (a := extCondW) (b := rBip.2) hgBip (by omega) hwBip
  rcases hCond with ⟨heCond, hlCond, hgCond, hwCond, hvCond⟩
  have hePBC := Extends_trans hePB heCond
  have hePBC_len : gs.length ≤ rCond.1.length := Extends_len hePBC
  have heBC_len : rPar.1.length ≤ rCond.1.length := Extends_len (Extends_trans heBip heCond)
  have hwCond' : rCond.2 < inputs + rCond.1.length := hwCond
  have hwsPar1 : ∀ u v, rPar.2.1 u v < inputs + rPar.1.length := fun u v => (hwsPar u v).1
  have hwsPar2 : ∀ u v, rPar.2.2 u v < inputs + rPar.1.length := fun u v => (hwsPar u v).2
  set rDP := buildDPPrefix inputs r bits rCond.1 wFalse wTrue rPar.2.1 rPar.2.2 aTW aFW r
  have hDP := buildDPPrefix_spec (r := r) (bits := bits) (gs := rCond.1) (wFalse := wFalse) (wTrue := wTrue)
    (evenW := rPar.2.1) (oddW := rPar.2.2) (aTW := aTW) (aFW := aFW) r le_rfl hbits hgCond
    (by omega) (by omega)
    (fun u v => by have := hwsPar1 u v; omega)
    (fun u v => by have := hwsPar2 u v; omega)
    (fun u => by have := haT u; omega)
    (fun u => by have := haF u; omega)
  rcases hDP with ⟨heDP, hlDP, hgDP, hlenDP, hwsDP, hvDP⟩
  have heDP_len : rCond.1.length ≤ rDP.1.length := Extends_len heDP
  have hwsDP' : ∀ v ∈ rDP.2, v.length = bits ∧ ∀ w ∈ v, w < inputs + rDP.1.length := hwsDP
  have hMask := maskDPList_spec (gs := rDP.1) (flag := rCond.2) (dp := rDP.2) hgDP (by omega) hwsDP'
  rcases hMask with ⟨heMask, hlMask, hgMask, hlenMask, hwsMask, hvMask⟩
  refine ⟨Extends_trans hePBC (Extends_trans heDP heMask), ?_, hgMask, by rw [hlenMask, hlenDP], hwsMask, ?_⟩
  · have hr1 : r ≤ r + 1 := Nat.le_succ r
    have h4r2 : 4 * r + 2 ≤ 6 * (r + 1) := by omega
    have h1 : r * (r * r * (4 * r + 2)) ≤ 6 * (r + 1) ^ 4 := by
      calc r * (r * r * (4 * r + 2))
          ≤ (r + 1) * ((r + 1) * (r + 1) * (6 * (r + 1))) :=
            Nat.mul_le_mul hr1 (Nat.mul_le_mul (Nat.mul_le_mul hr1 hr1) h4r2)
        _ = 6 * (r + 1) ^ 4 := by ring
    have h2 : 2 * r ≤ 2 * (r + 1) ^ 4 := by
      calc 2 * r ≤ 2 * (r + 1) := by omega
        _ = 2 * (r + 1) * 1 := by ring
        _ ≤ 2 * (r + 1) * (r + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
        _ = 2 * (r + 1) ^ 4 := by ring
    have hlin : 2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1)) ≤ 30 * (r + 1) ^ 3 := by
      have ha : 2 * r + 1 + 12 * r ≤ 14 * (r + 1) := by omega
      have hb : 14 * (r + 1) ≤ 14 * (r + 1) ^ 3 := by
        calc 14 * (r + 1) = 14 * (r + 1) * 1 := by ring
          _ ≤ 14 * (r + 1) * (r + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
          _ = 14 * (r + 1) ^ 3 := by ring
      have hc : 2 * r * (1 + 3 * (r + 1)) ≤ 8 * (r + 1) ^ 3 := by
        have h13 : 1 + 3 * (r + 1) ≤ 4 * (r + 1) := by omega
        calc 2 * r * (1 + 3 * (r + 1)) ≤ 2 * (r + 1) * (4 * (r + 1)) := Nat.mul_le_mul (by omega) h13
          _ = 8 * (r + 1) ^ 2 * 1 := by ring
          _ ≤ 8 * (r + 1) ^ 2 * (r + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = 8 * (r + 1) ^ 3 := by ring
      omega
    have h3 : r * (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1))) ≤ 30 * (r + 1) ^ 4 := by
      calc r * _ ≤ (r + 1) * (30 * (r + 1) ^ 3) := Nat.mul_le_mul hr1 hlin
        _ = 30 * (r + 1) ^ 4 := by ring
    have h4a : 4 * bits * (r + 1) + 14 * bits + 1 ≤ 18 * (r + 1) * bits + 1 := by
      have h14 : 14 * bits ≤ 14 * (r + 1) * bits := by
        calc 14 * bits = 14 * 1 * bits := by ring
          _ ≤ 14 * (r + 1) * bits := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      calc 4 * bits * (r + 1) + 14 * bits + 1
          ≤ 4 * bits * (r + 1) + 14 * (r + 1) * bits + 1 := Nat.add_le_add_right (Nat.add_le_add_left h14 _) 1
        _ = 18 * (r + 1) * bits + 1 := by ring
    have h4b : (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1) ≤ 18 * (r + 1) ^ 2 * bits + (r + 1) := by
      calc (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)
          ≤ (r + 1) * (18 * (r + 1) * bits + 1) := Nat.mul_le_mul_left _ h4a
        _ = 18 * (r + 1) ^ 2 * bits + (r + 1) := by ring
    have h4 : r * ((r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) ≤ 18 * (r + 1) ^ 3 * bits + (r + 1) ^ 2 := by
      calc r * _ ≤ (r + 1) * (18 * (r + 1) ^ 2 * bits + (r + 1)) := Nat.mul_le_mul hr1 h4b
        _ = 18 * (r + 1) ^ 3 * bits + (r + 1) ^ 2 := by ring
    have h5 : (r + 1) * bits ≤ (r + 1) ^ 3 * bits := by
      calc (r + 1) * bits = (r + 1) * 1 * bits := by ring
        _ ≤ (r + 1) * (r + 1) ^ 2 * bits := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_pos (by omega)))
        _ = (r + 1) ^ 3 * bits := by ring
    have h6 : (r + 1) ^ 2 ≤ (r + 1) ^ 4 := by
      calc (r + 1) ^ 2 = (r + 1) ^ 2 * 1 := by ring
        _ ≤ (r + 1) ^ 2 * (r + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
        _ = (r + 1) ^ 4 := by ring
    have hpow4_pos : 1 ≤ (r + 1) ^ 4 := Nat.pow_pos (by omega)
    have hbits_sum : 18 * (r + 1) ^ 3 * bits + (r + 1) ^ 3 * bits ≤ 30 * (r + 1) ^ 3 * bits := by
      calc 18 * (r + 1) ^ 3 * bits + (r + 1) ^ 3 * bits = 19 * ((r + 1) ^ 3 * bits) := by ring
        _ ≤ 30 * ((r + 1) ^ 3 * bits) := Nat.mul_le_mul_right _ (by omega)
        _ = 30 * (r + 1) ^ 3 * bits := by ring
    dsimp only [rDP, rCond, rBip, rPar] at hlMask hlenDP hlDP hlCond hlBip hlPar ⊢
    calc (maskDPList inputs (buildDPPrefix inputs r bits (addAnd inputs (buildBipOK inputs r (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).1 wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2).1 extCondW (buildBipOK inputs r (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).1 wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2).2).1 wFalse wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.1 (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2 aTW aFW r).1 (addAnd inputs (buildBipOK inputs r (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).1 wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2).1 extCondW (buildBipOK inputs r (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).1 wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2).2).2 (buildDPPrefix inputs r bits (addAnd inputs (buildBipOK inputs r (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).1 wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2).1 extCondW (buildBipOK inputs r (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).1 wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2).2).1 wFalse wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.1 (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2 aTW aFW r).2).1.length
        ≤ gs.length + r * (r * r * (4 * r + 2)) + 2 * r + 1 +
            (r * (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1))) +
             r * ((r + 1) * (4 * bits * (r + 1) + 14 * bits + 1))) + (r + 1) * bits := by
            rw [hlMask, hlenDP]
            have hdp_split : (addAnd inputs (buildBipOK inputs r (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).1 wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2).1 extCondW (buildBipOK inputs r (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).1 wTrue (buildParityLoop inputs r gs wFalse adjW (fun u v => if u = v then wTrue else wFalse) (fun x x_1 => wFalse) r).2.2).2).1.length = gs.length + r * (r * r * (4 * r + 2)) + 2 * r + 1 := by
              rw [hlCond, hlBip, hlPar]
            have hlDP' : _ := hlDP
            rw [hdp_split] at hlDP'
            have hmul : r * (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1)) +
                (r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) =
                r * (2 * r + 1 + 12 * r + 2 * r * (1 + 3 * (r + 1))) +
                r * ((r + 1) * (4 * bits * (r + 1) + 14 * bits + 1)) := Nat.mul_add _ _ _
            omega
      _ ≤ gs.length + 100 * (r + 1) ^ 4 + 30 * (r + 1) ^ 3 * bits := by omega
  · intro x adj hsym hirr aT aF hx hwf_v hwt_v hadj_v haTv haFv s hs
    have hcond_lt : s < rDP.2.length := by rw [hlenDP]; omega
    rw [hvMask x hx s hcond_lt]
    have hwfC : wireVal x rCond.1 wFalse = false := by rw [wireVal_extends hePBC (by rw [hx]; exact hwf), hwf_v]
    have hwtC : wireVal x rCond.1 wTrue = true := by rw [wireVal_extends hePBC (by rw [hx]; exact hwt), hwt_v]
    have hwtP : wireVal x rPar.1 wTrue = true := by rw [wireVal_extends hePar (by rw [hx]; exact hwt), hwt_v]
    have hcond_val : wireVal x rDP.1 rCond.2 = (wireVal x gs extCondW && (List.finRange r).all (fun w => !(oddP r adj w w))) := by
      rw [wireVal_extends heDP (by rw [hx]; exact hwCond), hvCond x hx,
          wireVal_extends hePB (by rw [hx]; exact hext), hvBip x hx hwtP]
      congr 1; rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_finRange, true_implies]
      constructor <;> intro h w <;> have := h w
      · have hpar := (hvPar x hx hwf_v hwt_v adj hadj_v w w).2
        change wireVal x rPar.1 (rPar.2.2 w w) = oddP r adj w w at hpar
        rwa [hpar] at this
      · have hpar := (hvPar x hx hwf_v hwt_v adj hadj_v w w).2
        change wireVal x rPar.1 (rPar.2.2 w w) = oddP r adj w w at hpar
        rwa [hpar]
    rw [hcond_val]
    by_cases hext_t : wireVal x gs extCondW = true
    · simp only [hext_t, Bool.true_and, ↓reduceIte]
      by_cases hbip_b : (List.finRange r).all (fun w => !(oddP r adj w w)) = true
      · simp only [hbip_b, ↓reduceIte]
        have hnone : ∀ w : Fin r, oddP r adj w w = false := fun w => by
          have := List.all_eq_true.mp hbip_b w (List.mem_finRange w)
          simpa using this
        have hbip : (adjGraph adj hsym hirr).IsBipartite := (bip_iff_no_short_odd_loop adj hsym hirr).mp hnone
        have hEvC : ∀ u v, wireVal x rCond.1 (rPar.2.1 u v) = evenP r adj u v := fun u v => by
          rw [wireVal_extends (Extends_trans heBip heCond) (by rw [hx]; exact (hwsPar u v).1)]
          exact (hvPar x hx hwf_v hwt_v adj hadj_v u v).1
        have hOdC : ∀ u v, wireVal x rCond.1 (rPar.2.2 u v) = oddP r adj u v := fun u v => by
          rw [wireVal_extends (Extends_trans heBip heCond) (by rw [hx]; exact (hwsPar u v).2)]
          exact (hvPar x hx hwf_v hwt_v adj hadj_v u v).2
        have haTC : ∀ u, wireVal x rCond.1 (aTW u) = aT u := fun u => by
          rw [wireVal_extends hePBC (by rw [hx]; exact haT u), haTv u]
        have haFC : ∀ u, wireVal x rCond.1 (aFW u) = aF u := fun u => by
          rw [wireVal_extends hePBC (by rw [hx]; exact haF u), haFv u]
        rw [hvDP x adj hsym hirr aT aF hx hwfC hwtC hbip hEvC hOdC haTC haFC s hs]
        letI : ∀ p : Prop, Decidable p := Classical.propDecidable
        unfold countDP
        rw [Covered_full adj hsym hirr]
        congr 2; ext g
        have hceq : ∀ j : Fin r, ((bif g j then aT j else aF j) = true) ↔ ((if g j = true then aT j else aF j) = true) :=
          fun j => by cases g j <;> simp
        simp only [validOn, Finset.mem_univ, forall_true_left, not_true_eq_false, IsEmpty.forall_iff,
          implies_true, and_true, hceq, and_assoc]
      · simp only [hbip_b, Bool.false_eq_true, ↓reduceIte]
        have hex_odd : ∃ w : Fin r, oddP r adj w w = true := by
          by_contra hno
          push_neg at hno
          have hnone : ∀ w : Fin r, oddP r adj w w = false := fun w => Bool.eq_false_iff.mpr (hno w)
          have hbip : (List.finRange r).all (fun w => !(oddP r adj w w)) = true := by
            rw [List.all_eq_true]; intro w _; simp [hnone w]
          exact hbip_b hbip
        have hnotbip : ¬ (adjGraph adj hsym hirr).IsBipartite := by
          intro hbip
          obtain ⟨w, hw⟩ := hex_odd
          have hfalse := (bip_iff_no_short_odd_loop adj hsym hirr).mpr hbip w
          change oddP r adj w w = false at hfalse
          rw [hw] at hfalse; exact Bool.noConfusion hfalse
        symm
        letI : ∀ p : Prop, Decidable p := Classical.propDecidable
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _ ⟨_, hadj_g, _⟩
        exact hnotbip (bip_of_coloring adj hsym hirr g hadj_g)
    · simp [hext_t]

private theorem choose_ratio_aux {m k : Nat} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (m - k) * (m - 1).choose (k - 1) = k * (m - 1).choose k := by
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hsub : m - 1 - (k - 1) = m - k := by omega
  have h := Nat.choose_succ_right_eq (m - 1) (k - 1)
  rw [hk1, hsub] at h
  linarith

private theorem choose_sum_le_three_mul_B (m : Nat) :
    let k := m / 3
    let B := if k = 0 then 1 else
      (Finset.range k).sum (fun j => m.choose j) +
      (if m % 3 = 0 then (m - 1).choose (k - 1)
       else if m % 3 = 1 then (m - 1).choose k else m.choose k)
    (Finset.range (k + 1)).sum (fun j => m.choose j) ≤ 3 * B := by
  intro k B
  by_cases hk0 : k = 0
  · dsimp only [B]
    rw [hk0]
    simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hsum : (Finset.range (k + 1)).sum (fun j => m.choose j) =
        (Finset.range k).sum (fun j => m.choose j) + m.choose k := Finset.sum_range_succ _ k
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
    have hpasc : m.choose k = (m - 1).choose (k - 1) + (m - 1).choose k := by
      have h := Nat.choose_succ_left (m - 1) k hk1
      rwa [hm1] at h
    have hratio := choose_ratio_aux hk1 (by omega : k ≤ m)
    dsimp only [B]
    simp only [hk0, ↓reduceIte]
    by_cases h0 : m % 3 = 0
    · simp only [h0, ↓reduceIte]
      have hmk : m - k = 2 * k := by omega
      rw [hmk] at hratio
      have hmul : k * (2 * (m - 1).choose (k - 1)) = k * (m - 1).choose k := by linarith
      have hch : (m - 1).choose k = 2 * (m - 1).choose (k - 1) :=
        (Nat.mul_left_cancel hk1 hmul).symm
      rw [hsum, hpasc, hch]
      omega
    · simp only [h0, ↓reduceIte]
      by_cases h1 : m % 3 = 1
      · simp only [h1, ↓reduceIte]
        have hmk : m - k = 2 * k + 1 := by omega
        rw [hmk] at hratio
        have hle_mul : k * (m - 1).choose (k - 1) ≤ k * (m - 1).choose k := by
          calc k * (m - 1).choose (k - 1) ≤ (2 * k + 1) * (m - 1).choose (k - 1) :=
                Nat.mul_le_mul_right _ (by omega)
            _ = k * (m - 1).choose k := hratio
        have hle_ch : (m - 1).choose (k - 1) ≤ (m - 1).choose k :=
          Nat.le_of_mul_le_mul_left hle_mul hk1
        rw [hsum, hpasc]
        omega
      · simp only [h1, ↓reduceIte]
        rw [hsum]
        omega

private theorem B_pos (m : Nat) :
    1 ≤ (let k := m / 3
      if k = 0 then 1 else
        (Finset.range k).sum (fun j => m.choose j) +
        (if m % 3 = 0 then (m - 1).choose (k - 1)
         else if m % 3 = 1 then (m - 1).choose k else m.choose k)) := by
  dsimp only
  by_cases hk : m / 3 = 0
  · simp [hk]
  · have hpos : 0 < m / 3 := Nat.pos_of_ne_zero hk
    have h1 : m.choose 0 ≤ (Finset.range (m / 3)).sum (fun j => m.choose j) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hpos)
    simp only [Nat.choose_zero_right] at h1
    simp only [hk, ↓reduceIte]
    split_ifs <;> omega

private theorem three_pow_lt_two_pow (m : Nat) : 3 ^ m < 2 ^ (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      _ < 3 * 2 ^ (2 * m + 1) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ 4 * 2 ^ (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (2 * (m + 1) + 1) := by ring

private def minCol (h : Fin 3 → Nat) : Fin 3 :=
  if h 0 ≤ h 1 ∧ h 0 ≤ h 2 then 0 else if h 1 ≤ h 2 then 1 else 2

private theorem minCol_le (h : Fin 3 → Nat) (i : Fin 3) : h (minCol h) ≤ h i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl <;> dsimp only [minCol] <;> split_ifs <;> omega

private theorem minCol_le_div_three {h : Fin 3 → Nat} {m : Nat}
    (hsum : h 0 + h 1 + h 2 = m) : h (minCol h) ≤ m / 3 := by
  have h0 := minCol_le h 0
  have h1 := minCol_le h 1
  have h2 := minCol_le h 2
  omega

private def UOf (n t : Nat) (pins : Fin t ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∀ z : Fin t, pins z ≠ v)

private theorem UOf_mem {n t : Nat} {pins : Fin t ↪ Fin n} {v : Fin n} :
    v ∈ UOf n t pins → ∀ z : Fin t, pins z ≠ v :=
  fun h => (Finset.mem_filter.mp h).2

private theorem UOf_card {n t : Nat} (_ht : t ≤ n) (pins : Fin t ↪ Fin n) :
    (UOf n t pins).card = n - t := by
  have heq : UOf n t pins = Finset.univ \ Finset.univ.map pins := by
    ext v
    simp [UOf, eq_comm]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

private def edgeB {n M : Nat} (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M)
    (x : Fin M → Bool) (u v : Fin n) : Bool :=
  if h : u < v then x (port ⟨(u, v), h⟩)
  else if h' : v < u then x (port ⟨(v, u), h'⟩)
  else false

private theorem edgeB_symm {n M : Nat} (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M)
    (x : Fin M → Bool) (u v : Fin n) : edgeB port x u v = edgeB port x v u := by
  unfold edgeB
  by_cases h1 : u < v <;> by_cases h2 : v < u
  · exact absurd h2 (lt_asymm h1)
  all_goals simp [h1, h2]

private theorem edgeB_self {n M : Nat} (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M)
    (x : Fin M → Bool) (u : Fin n) : edgeB port x u u = false := by
  simp [edgeB]

private theorem ok_iff_edgeB {n M t : Nat} (pins : Fin t ↪ Fin n)
    (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M) (x : Fin M → Bool) (q : Fin t → Fin 3)
    (f : Fin n → Fin 3) :
    ((∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
     ∀ i, f (pins i) = q i) ↔
    ((∀ u v : Fin n, edgeB port x u v = true → f u ≠ f v) ∧ ∀ i, f (pins i) = q i) := by
  constructor
  · rintro ⟨he, hq⟩
    refine ⟨fun u v huv => ?_, hq⟩
    unfold edgeB at huv
    split_ifs at huv with h1 h2
    · exact he ⟨(u, v), h1⟩ huv
    · exact fun heq => he ⟨(v, u), h2⟩ huv heq.symm
  · rintro ⟨he, hq⟩
    refine ⟨fun e he_t => ?_, hq⟩
    have huv : edgeB port x e.val.1 e.val.2 = true := by
      unfold edgeB
      rw [dif_pos e.property]
      exact he_t
    exact he e.val.1 e.val.2 huv

private def allowPinB {n M t : Nat} (pins : Fin t ↪ Fin n)
    (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M) (x : Fin M → Bool) (q : Fin t → Fin 3)
    (v : Fin n) (d : Fin 3) : Bool :=
  (List.finRange t).all (fun z => !(edgeB port x v (pins z) && decide (q z = d)))

private theorem allowPinB_iff {n M t : Nat} (pins : Fin t ↪ Fin n)
    (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M) (x : Fin M → Bool) (q : Fin t → Fin 3)
    (v : Fin n) (d : Fin 3) :
    allowPinB pins port x q v d = true ↔ ∀ z : Fin t, edgeB port x v (pins z) = true → q z ≠ d := by
  simp only [allowPinB, List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · intro h z he
    rcases h z with h1 | h2
    · rw [he] at h1; exact Bool.noConfusion h1
    · exact h2
  · intro h z
    by_cases he : edgeB port x v (pins z) = true
    · exact Or.inr (h z he)
    · exact Or.inl (Bool.eq_false_iff.mpr he)

private theorem fin3_cases_c (c x : Fin 3) (hne : x ≠ c) : x = c + 1 ∨ x = c + 2 := by
  fin_cases c <;> fin_cases x <;> simp_all

private theorem fin3_ne_add_one (c : Fin 3) : c + 1 ≠ c := by
  fin_cases c <;> decide

private theorem fin3_ne_add_two (c : Fin 3) : c + 2 ≠ c := by
  fin_cases c <;> decide

private theorem fin3_add_one_ne_add_two (c : Fin 3) : c + 1 ≠ c + 2 := by
  fin_cases c <;> decide

private theorem fin3_sum_rot (g : Fin 3 → Nat) (c : Fin 3) :
    g c + g (c + 1) + g (c + 2) = g 0 + g 1 + g 2 := by
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide
  rcases hc with rfl | rfl | rfl
  · rfl
  · change g 1 + g 2 + g 0 = g 0 + g 1 + g 2; ring
  · change g 2 + g 0 + g 1 = g 0 + g 1 + g 2; ring

private theorem fin3_eq_cases (c i : Fin 3) : i = c ∨ i = c + 1 ∨ i = c + 2 := by
  fin_cases c <;> fin_cases i <;> decide

private theorem profile_eq_of_split {n : Nat} (U : Finset (Fin n)) (m : Nat) (hU : U.card = m)
    (h : Fin 3 → Fin (m + 1)) (hsum : (h 0).val + (h 1).val + (h 2).val = m)
    (c : Fin 3) (f : Fin n → Fin 3)
    (hc0 : (U.filter (fun v => f v = c)).card = (h c).val)
    (hc1 : (U.filter (fun v => f v = c + 1)).card = (h (c + 1)).val) :
    ∀ i : Fin 3, (U.filter (fun v => f v = i)).card = (h i).val := by
  have hfib : U.card = ∑ i : Fin 3, (U.filter (fun v => f v = i)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [hU, Fin.sum_univ_three] at hfib
  have hsum_c : (h c).val + (h (c + 1)).val + (h (c + 2)).val = m := by
    fin_cases c
    · change (h 0).val + (h 1).val + (h 2).val = m; omega
    · change (h 1).val + (h 2).val + (h 0).val = m; omega
    · change (h 2).val + (h 0).val + (h 1).val = m; omega
  have hfib_c : (U.filter (fun v => f v = c)).card +
      (U.filter (fun v => f v = c + 1)).card +
      (U.filter (fun v => f v = c + 2)).card = m := by
    fin_cases c
    · change (U.filter (fun v => f v = 0)).card + (U.filter (fun v => f v = 1)).card +
        (U.filter (fun v => f v = 2)).card = m; omega
    · change (U.filter (fun v => f v = 1)).card + (U.filter (fun v => f v = 2)).card +
        (U.filter (fun v => f v = 0)).card = m; omega
    · change (U.filter (fun v => f v = 2)).card + (U.filter (fun v => f v = 0)).card +
        (U.filter (fun v => f v = 1)).card = m; omega
  have hc2 : (U.filter (fun v => f v = c + 2)).card = (h (c + 2)).val := by omega
  intro i
  fin_cases c <;> fin_cases i <;> simp only [Fin.isValue] at hc0 hc1 hc2 ⊢ <;> first
    | exact hc0 | exact hc1 | exact hc2 | (try rw [show (1 + 1 : Fin 3) = 2 from rfl] at hc1; exact hc1)
    | (try rw [show (1 + 2 : Fin 3) = 0 from rfl] at hc2; exact hc2)
    | (try rw [show (2 + 1 : Fin 3) = 0 from rfl] at hc1; exact hc1)
    | (try rw [show (2 + 2 : Fin 3) = 1 from rfl] at hc2; exact hc2)

private theorem residual_bij_count {n M t : Nat} (pins : Fin t ↪ Fin n)
    (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M) (x : Fin M → Bool) (q : Fin t → Fin 3)
    (c : Fin 3) (S : Finset (Fin n)) (hSU : S ⊆ UOf n t pins) (s : Nat) :
    let U := UOf n t pins
    let R := U \ S
    let rList := R.toList
    let rVec : Fin rList.length → Fin n := fun j => rList[j.val]'j.isLt
    let adj : Fin rList.length → Fin rList.length → Bool := fun a b => edgeB port x (rVec a) (rVec b)
    let ok := fun f : Fin n → Fin 3 =>
      (∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
      ∀ i, f (pins i) = q i
    let pinOK_p := ∀ z1 z2 : Fin t, z1 < z2 → edgeB port x (pins z1) (pins z2) = true → q z1 ≠ q z2
    let sOK_p := pinOK_p ∧ (∀ u ∈ S, allowPinB pins port x q u c = true) ∧
      (∀ u ∈ S, ∀ v ∈ S, edgeB port x u v = false)
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    (Finset.univ.filter (fun f : Fin n → Fin 3 =>
      ok f ∧ U.filter (fun v => f v = c) = S ∧
      (U.filter (fun v => f v = c + 1)).card = s)).card =
    if sOK_p then
      (Finset.univ.filter (fun g : Fin rList.length → Bool =>
        (∀ j, (if g j = true then allowPinB pins port x q (rVec j) (c + 1)
               else allowPinB pins port x q (rVec j) (c + 2)) = true) ∧
        (∀ a b, adj a b = true → g a ≠ g b) ∧
        (Finset.univ.filter (fun j => g j = true)).card = s)).card
    else 0 := by
  intro U R rList rVec adj ok pinOK_p sOK_p
  have hrVec_mem : ∀ j : Fin rList.length, rVec j ∈ R := fun j =>
    Finset.mem_toList.mp (List.getElem_mem j.isLt)
  have hrVec_inj : Function.Injective rVec := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff (Finset.nodup_toList R)).mp hab)
  have hrVec_surj : ∀ v ∈ R, ∃ j : Fin rList.length, rVec j = v := by
    intro v hv
    rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hv) with ⟨idx, hidx, hget⟩
    exact ⟨⟨idx, hidx⟩, hget⟩
  have hrVec_U : ∀ j, rVec j ∈ U := fun j => (Finset.mem_sdiff.mp (hrVec_mem j)).1
  have hrVec_notS : ∀ j, rVec j ∉ S := fun j => (Finset.mem_sdiff.mp (hrVec_mem j)).2
  have mk_memR : ∀ {v}, v ∈ U ∧ v ∉ S → v ∈ R := fun h => Finset.mem_sdiff.mpr h
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  by_cases hsok : sOK_p
  · simp only [hsok, ↓reduceIte]
    refine Finset.card_bij (i := fun f _ j => decide (f (rVec j) = c + 1)) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨hfok, hfc, hfc1⟩
      dsimp only [ok] at hfok
      rw [ok_iff_edgeB] at hfok
      rcases hfok with ⟨hedg, hpin⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro j
        have hnotc : f (rVec j) ≠ c := by
          intro heqc
          have hmem : rVec j ∈ U.filter (fun v => f v = c) :=
            Finset.mem_filter.mpr ⟨hrVec_U j, heqc⟩
          rw [hfc] at hmem
          exact hrVec_notS j hmem
        rcases fin3_cases_c c (f (rVec j)) hnotc with h1 | h2
        · simp only [h1, decide_true, ↓reduceIte]
          rw [allowPinB_iff]
          intro z hez
          rw [← hpin z, ← h1]
          exact fun heq => hedg (rVec j) (pins z) hez heq.symm
        · have hne1 : f (rVec j) ≠ c + 1 := by rw [h2]; exact (fin3_add_one_ne_add_two c).symm
          simp only [hne1, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [allowPinB_iff]
          intro z hez
          rw [← hpin z, ← h2]
          exact fun heq => hedg (rVec j) (pins z) hez heq.symm
      · intro a b hab
        have hne : f (rVec a) ≠ f (rVec b) := hedg (rVec a) (rVec b) hab
        intro heqd
        by_cases ha : f (rVec a) = c + 1
        · have hb : f (rVec b) = c + 1 := by
            have := heqd
            dsimp only at this
            have htr : decide (c + 1 = c + 1) = true := decide_eq_true rfl
            rw [ha, htr] at this
            exact of_decide_eq_true this.symm
          exact hne (ha.trans hb.symm)
        · have hb : f (rVec b) ≠ c + 1 := by
            intro hb1
            have := heqd
            simp only [hb1, decide_true, decide_eq_true_eq] at this
            exact ha this
          have hanotc : f (rVec a) ≠ c := fun hac =>
            hrVec_notS a (hfc ▸ Finset.mem_filter.mpr ⟨hrVec_U a, hac⟩)
          have hbnotc : f (rVec b) ≠ c := fun hbc =>
            hrVec_notS b (hfc ▸ Finset.mem_filter.mpr ⟨hrVec_U b, hbc⟩)
          have ha2 : f (rVec a) = c + 2 := (fin3_cases_c c _ hanotc).resolve_left ha
          have hb2 : f (rVec b) = c + 2 := (fin3_cases_c c _ hbnotc).resolve_left hb
          exact hne (ha2.trans hb2.symm)
      · rw [← hfc1]
        refine Finset.card_bij (i := fun j _ => rVec j) ?_ (fun a _ b _ h => hrVec_inj h) ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
          exact Finset.mem_filter.mpr ⟨hrVec_U j, hj⟩
        · intro v hv
          simp only [Finset.mem_filter] at hv
          have hvnotS : v ∉ S := fun hvS => by
            have hvc : v ∈ U.filter (fun w => f w = c) := hfc.symm ▸ hvS
            have hfeqc := (Finset.mem_filter.mp hvc).2
            rw [hv.2] at hfeqc
            exact fin3_ne_add_one c hfeqc
          rcases hrVec_surj v (mk_memR ⟨hv.1, hvnotS⟩) with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hv.2⟩, rfl⟩
    · intro f1 hf1 f2 hf2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
      funext v
      by_cases hvU : v ∈ U
      · by_cases hvS : v ∈ S
        · have hv1 : v ∈ U.filter (fun w => f1 w = c) := hf1.2.1.symm ▸ hvS
          have hv2 : v ∈ U.filter (fun w => f2 w = c) := hf2.2.1.symm ▸ hvS
          exact (Finset.mem_filter.mp hv1).2.trans (Finset.mem_filter.mp hv2).2.symm
        · rcases hrVec_surj v (mk_memR ⟨hvU, hvS⟩) with ⟨j, rfl⟩
          have hj := congrFun heq j
          have hnc1 : f1 (rVec j) ≠ c := fun hc1 => hvS (hf1.2.1 ▸ Finset.mem_filter.mpr ⟨hvU, hc1⟩)
          have hnc2 : f2 (rVec j) ≠ c := fun hc2 => hvS (hf2.2.1 ▸ Finset.mem_filter.mpr ⟨hvU, hc2⟩)
          by_cases h1 : f1 (rVec j) = c + 1
          · have h2 : f2 (rVec j) = c + 1 := by
              have htr : decide (c + 1 = c + 1) = true := decide_eq_true rfl
              rw [h1, htr] at hj
              exact of_decide_eq_true hj.symm
            exact h1.trans h2.symm
          · have h2 : f2 (rVec j) ≠ c + 1 := by
              intro h2'
              simp only [h2', decide_true, decide_eq_true_eq] at hj
              exact h1 hj
            exact ((fin3_cases_c c _ hnc1).resolve_left h1).trans
              ((fin3_cases_c c _ hnc2).resolve_left h2).symm
      · simp only [U, UOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hvU
        rcases hvU with ⟨z, rfl⟩
        exact (hf1.1.2 z).trans (hf2.1.2 z).symm
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rcases hg with ⟨hg_allow, hg_adj, hg_card⟩
      let f : Fin n → Fin 3 := fun v =>
        if hp : ∃ z : Fin t, pins z = v then q (Classical.choose hp)
        else if _ : v ∈ S then c
        else if hr : ∃ j : Fin rList.length, rVec j = v then
          if g (Classical.choose hr) = true then c + 1 else c + 2
        else c
      have hf_pin : ∀ z : Fin t, f (pins z) = q z := fun z => by
        have hp : ∃ z' : Fin t, pins z' = pins z := ⟨z, rfl⟩
        dsimp only [f]
        rw [dif_pos hp]
        have hz := pins.injective (Classical.choose_spec hp)
        rw [hz]
      have hf_S : ∀ v ∈ S, f v = c := fun v hvS => by
        have hvU : v ∈ U := hSU hvS
        have hnp : ¬ ∃ z : Fin t, pins z = v := fun ⟨z, hz⟩ => UOf_mem hvU z hz
        dsimp only [f]
        rw [dif_neg hnp, dif_pos hvS]
      have hf_R : ∀ j : Fin rList.length, f (rVec j) = if g j = true then c + 1 else c + 2 := fun j => by
        have hnp : ¬ ∃ z : Fin t, pins z = rVec j := fun ⟨z, hz⟩ => UOf_mem (hrVec_U j) z hz
        have hr : ∃ j' : Fin rList.length, rVec j' = rVec j := ⟨j, rfl⟩
        dsimp only [f]
        rw [dif_neg hnp, dif_neg (hrVec_notS j), dif_pos hr]
        have hj := hrVec_inj (Classical.choose_spec hr)
        rw [hj]
      have hf_ok : ok f := by
        dsimp only [ok]
        rw [ok_iff_edgeB]
        refine ⟨fun u v huv => ?_, hf_pin⟩
        by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
        · by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
          · have hno := hsok.2.2 u huS v hvS
            rw [huv] at hno; exact Bool.noConfusion hno
          · rcases hrVec_surj v (mk_memR ⟨hvU, hvS⟩) with ⟨j, rfl⟩
            rw [hf_S u huS, hf_R j]
            cases g j <;> simp [fin3_ne_add_two c |>.symm, fin3_ne_add_one c |>.symm]
          · rcases hrVec_surj u (mk_memR ⟨huU, huS⟩) with ⟨j, rfl⟩
            rw [hf_R j, hf_S v hvS]
            cases g j <;> simp [fin3_ne_add_two c, fin3_ne_add_one c]
          · rcases hrVec_surj u (mk_memR ⟨huU, huS⟩) with ⟨a, rfl⟩
            rcases hrVec_surj v (mk_memR ⟨hvU, hvS⟩) with ⟨b, rfl⟩
            have hne := hg_adj a b huv
            rw [hf_R a, hf_R b]
            cases ha : g a <;> cases hb : g b <;> simp_all [fin3_add_one_ne_add_two c, (fin3_add_one_ne_add_two c).symm]
        · simp only [U, UOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hvU
          rcases hvU with ⟨z, rfl⟩
          rw [hf_pin z]
          by_cases huS : u ∈ S
          · rw [hf_S u huS]
            exact ((allowPinB_iff pins port x q u c).mp (hsok.2.1 u huS) z huv).symm
          · rcases hrVec_surj u (mk_memR ⟨huU, huS⟩) with ⟨j, rfl⟩
            rw [hf_R j]
            have hal := hg_allow j
            cases hgj : g j
            · simp only [hgj, Bool.false_eq_true, ↓reduceIte] at hal ⊢
              exact ((allowPinB_iff pins port x q (rVec j) (c + 2)).mp hal z huv).symm
            · simp only [hgj, ↓reduceIte] at hal ⊢
              exact ((allowPinB_iff pins port x q (rVec j) (c + 1)).mp hal z huv).symm
        · simp only [U, UOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at huU
          rcases huU with ⟨z, rfl⟩
          rw [hf_pin z]
          have huv' : edgeB port x v (pins z) = true := by rw [edgeB_symm]; exact huv
          by_cases hvS : v ∈ S
          · rw [hf_S v hvS]
            exact (allowPinB_iff pins port x q v c).mp (hsok.2.1 v hvS) z huv'
          · rcases hrVec_surj v (mk_memR ⟨hvU, hvS⟩) with ⟨j, rfl⟩
            rw [hf_R j]
            have hal := hg_allow j
            cases hgj : g j
            · simp only [hgj, Bool.false_eq_true, ↓reduceIte] at hal ⊢
              exact (allowPinB_iff pins port x q (rVec j) (c + 2)).mp hal z huv'
            · simp only [hgj, ↓reduceIte] at hal ⊢
              exact (allowPinB_iff pins port x q (rVec j) (c + 1)).mp hal z huv'
        · simp only [U, UOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at huU hvU
          rcases huU with ⟨z1, rfl⟩
          rcases hvU with ⟨z2, rfl⟩
          rw [hf_pin z1, hf_pin z2]
          rcases lt_trichotomy z1 z2 with hlt | rfl | hgt
          · exact hsok.1 z1 z2 hlt huv
          · rw [edgeB_self] at huv; exact Bool.noConfusion huv
          · have huv' : edgeB port x (pins z2) (pins z1) = true := by rw [edgeB_symm]; exact huv
            exact (hsok.1 z2 z1 hgt huv').symm
      have hf_fc : U.filter (fun v => f v = c) = S := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hvU, hfv⟩
          by_contra hvS
          rcases hrVec_surj v (mk_memR ⟨hvU, hvS⟩) with ⟨j, rfl⟩
          rw [hf_R j] at hfv
          cases hgj : g j
          · simp only [hgj, Bool.false_eq_true, ↓reduceIte] at hfv; exact fin3_ne_add_two c hfv
          · simp only [hgj, ↓reduceIte] at hfv; exact fin3_ne_add_one c hfv
        · intro hvS
          exact ⟨hSU hvS, hf_S v hvS⟩
      have hf_fc1 : (U.filter (fun v => f v = c + 1)).card = s := by
        rw [← hg_card]
        refine Finset.card_bij (i := fun v hv =>
            Classical.choose (hrVec_surj v (mk_memR
              ⟨(Finset.mem_filter.mp hv).1, fun hvS =>
                fin3_ne_add_one c ((Finset.mem_filter.mp hv).2.symm.trans (hf_S v hvS))⟩))) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter] at hv
          set j := Classical.choose (hrVec_surj v (mk_memR
              ⟨hv.1, fun hvS => fin3_ne_add_one c (hv.2.symm.trans (hf_S v hvS))⟩))
          have hj_eq : rVec j = v := Classical.choose_spec (hrVec_surj v (mk_memR
              ⟨hv.1, fun hvS => fin3_ne_add_one c (hv.2.symm.trans (hf_S v hvS))⟩))
          have hfj := hf_R j
          rw [hj_eq, hv.2] at hfj
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases hgj : g j
          · simp only [hgj, Bool.false_eq_true, ↓reduceIte] at hfj
            exact absurd hfj (fin3_add_one_ne_add_two c)
          · rfl
        · intro v1 hv1 v2 hv2 heq
          have h1 := Classical.choose_spec (hrVec_surj v1 (mk_memR
              ⟨(Finset.mem_filter.mp hv1).1, fun hvS =>
                fin3_ne_add_one c ((Finset.mem_filter.mp hv1).2.symm.trans (hf_S v1 hvS))⟩))
          have h2 := Classical.choose_spec (hrVec_surj v2 (mk_memR
              ⟨(Finset.mem_filter.mp hv2).1, fun hvS =>
                fin3_ne_add_one c ((Finset.mem_filter.mp hv2).2.symm.trans (hf_S v2 hvS))⟩))
          rw [← h1, ← h2, heq]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hmem : rVec j ∈ U.filter (fun v => f v = c + 1) := by
            refine Finset.mem_filter.mpr ⟨hrVec_U j, ?_⟩
            rw [hf_R j, hj]; simp
          refine ⟨rVec j, hmem, ?_⟩
          exact hrVec_inj (Classical.choose_spec (hrVec_surj (rVec j) (mk_memR ⟨hrVec_U j, hrVec_notS j⟩)))
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ok, hf_fc, hf_fc1⟩, ?_⟩
      funext j
      rw [hf_R j]
      cases hgj : g j <;> simp [hgj, fin3_add_one_ne_add_two c |>.symm]
  · simp only [hsok, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ ⟨hfok, hfc, _⟩
    dsimp only [ok] at hfok
    rw [ok_iff_edgeB] at hfok
    rcases hfok with ⟨hedg, hpin⟩
    apply hsok
    refine ⟨?_, ?_, ?_⟩
    · intro z1 z2 _ he
      rw [← hpin z1, ← hpin z2]
      exact hedg (pins z1) (pins z2) he
    · intro u huS
      rw [allowPinB_iff]
      intro z he
      have hmu : u ∈ U.filter (fun v => f v = c) := hfc ▸ huS
      have hfu : f u = c := (Finset.mem_filter.mp hmu).2
      rw [← hpin z, ← hfu]
      exact fun heq => hedg u (pins z) he heq.symm
    · intro u huS v hvS
      have hmu : u ∈ U.filter (fun w => f w = c) := hfc ▸ huS
      have hmv : v ∈ U.filter (fun w => f w = c) := hfc ▸ hvS
      have hfu : f u = c := (Finset.mem_filter.mp hmu).2
      have hfv : f v = c := (Finset.mem_filter.mp hmv).2
      by_contra hne
      have he : edgeB port x u v = true := Bool.eq_true_of_not_eq_false hne
      exact hedg u v he (hfu.trans hfv.symm)


private theorem exists_testBit_true {a : Nat} (ha : a ≠ 0) : ∃ b, a.testBit b = true := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h0 : a.testBit 0 = true
    · exact ⟨0, h0⟩
    · have hmod : a % 2 = 0 := by
        simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
        omega
      have hpos : a / 2 ≠ 0 := by omega
      have hlt : a / 2 < a := by omega
      obtain ⟨b, hb⟩ := ih (a / 2) hlt hpos
      exact ⟨b + 1, by simpa [Nat.testBit_succ] using hb⟩

private theorem getD_append_left {α : Type _} (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type _} (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_ofFn {m : Nat} (f : Fin m → Bool) (i : Fin m) :
    (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

private def edgeWire {n M : Nat} (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M)
    (wFalse : Nat) (u v : Fin n) : Nat :=
  if h : u < v then (port ⟨(u, v), h⟩).val
  else if h' : v < u then (port ⟨(v, u), h'⟩).val
  else wFalse

private theorem edgeWire_lt {n M t : Nat} (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M)
    (u v : Fin n) : edgeWire port (M + t + t) u v < M + t + t + 2 := by
  unfold edgeWire
  split_ifs with h1 h2
  · exact Nat.lt_of_lt_of_le (port ⟨(u, v), h1⟩).isLt (by omega)
  · exact Nat.lt_of_lt_of_le (port ⟨(v, u), h2⟩).isLt (by omega)
  · omega

private theorem word_props {n t M : Nat} (pins : Fin t ↪ Fin n)
    (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M) (x : Fin M → Bool) (q : Fin t → Fin 3) :
    let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
      List.ofFn (fun i => decide (q i = 1)) ++ [false, true]
    word.length = M + t + t + 2 ∧
    wireVal word [] (M + t + t) = false ∧
    wireVal word [] (M + t + t + 1) = true ∧
    (∀ z : Fin t, wireVal word [] (M + z.val) = decide (q z = 0)) ∧
    (∀ z : Fin t, wireVal word [] (M + t + z.val) = decide (q z = 1)) ∧
    (∀ u v : Fin n, wireVal word [] (edgeWire port (M + t + t) u v) = edgeB port x u v) := by
  intro word
  have hl1 : (List.ofFn x).length = M := by simp
  have hl2 : (List.ofFn (fun i => decide (q i = 0))).length = t := by simp
  have hl3 : (List.ofFn (fun i => decide (q i = 1))).length = t := by simp
  have hlen : word.length = M + t + t + 2 := by
    dsimp only [word]; simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  have hw0 : wireVal word [] (M + t + t) = false := by
    change word.getD (M + t + t) false = false
    dsimp only [word]
    have hle : ((List.ofFn x ++ List.ofFn (fun i => decide (q i = 0))) ++
        List.ofFn (fun i => decide (q i = 1))).length ≤ M + t + t := by simp; omega
    have hsub0 : M + t + t - ((List.ofFn x ++ List.ofFn (fun i => decide (q i = 0))) ++
        List.ofFn (fun i => decide (q i = 1))).length = 0 := by simp; omega
    rw [getD_append_right _ [false, true] (M + t + t) false hle, hsub0]; rfl
  have hw1 : wireVal word [] (M + t + t + 1) = true := by
    change word.getD (M + t + t + 1) false = true
    dsimp only [word]
    rw [getD_append_right _ [false, true] (M + t + t + 1) false (by simp; omega)]
    have hsub : M + t + t + 1 -
        ((List.ofFn x ++ List.ofFn (fun i => decide (q i = 0))) ++
          List.ofFn (fun i => decide (q i = 1))).length = 1 := by
      simp; omega
    rw [hsub]; rfl
  refine ⟨hlen, hw0, hw1, ?_, ?_, ?_⟩
  · intro z
    change word.getD (M + z.val) false = decide (q z = 0)
    dsimp only [word]
    rw [getD_append_left _ [false, true] (M + z.val) false (by simp; omega),
        getD_append_left _ (List.ofFn (fun i => decide (q i = 1))) (M + z.val) false (by simp),
        getD_append_right (List.ofFn x) _ (M + z.val) false (by simp),
        hl1, Nat.add_sub_cancel_left]
    exact getD_ofFn (fun i => decide (q i = 0)) z
  · intro z
    change word.getD (M + t + z.val) false = decide (q z = 1)
    dsimp only [word]
    rw [getD_append_left _ [false, true] (M + t + z.val) false (by simp; omega),
        getD_append_right (List.ofFn x ++ List.ofFn (fun i => decide (q i = 0))) _
          (M + t + z.val) false (by simp)]
    have hsub : M + t + z.val - (List.ofFn x ++ List.ofFn (fun i => decide (q i = 0))).length = z.val := by
      simp
    rw [hsub]
    exact getD_ofFn (fun i => decide (q i = 1)) z
  · intro u v
    unfold edgeWire edgeB
    split_ifs with h1 h2
    · change word.getD (port ⟨(u, v), h1⟩).val false = x (port ⟨(u, v), h1⟩)
      dsimp only [word]
      have hlt := (port ⟨(u, v), h1⟩).isLt
      rw [getD_append_left _ [false, true] _ false (by simp; omega),
          getD_append_left _ (List.ofFn (fun i => decide (q i = 1))) _ false (by simp; omega),
          getD_append_left (List.ofFn x) _ _ false (by simp [hlt])]
      exact getD_ofFn x (port ⟨(u, v), h1⟩)
    · change word.getD (port ⟨(v, u), h2⟩).val false = x (port ⟨(v, u), h2⟩)
      dsimp only [word]
      have hlt := (port ⟨(v, u), h2⟩).isLt
      rw [getD_append_left _ [false, true] _ false (by simp; omega),
          getD_append_left _ (List.ofFn (fun i => decide (q i = 1))) _ false (by simp; omega),
          getD_append_left (List.ofFn x) _ _ false (by simp [hlt])]
      exact getD_ofFn x (port ⟨(v, u), h2⟩)
    · exact hw0

private def buildQ2 (inputs t : Nat) (gs : List Gate) (q0W q1W : Fin t → Nat) :
    List (Fin t) → List Gate × (Fin t → Nat)
  | [] => (gs, fun _ => 0)
  | z :: zs =>
    let r1 := addOr inputs gs (q0W z) (q1W z)
    let r2 := addNot inputs r1.1 r1.2
    let rRest := buildQ2 inputs t r2.1 q0W q1W zs
    (rRest.1, fun z' => if z' = z then r2.2 else rRest.2 z')

private theorem buildQ2_spec {inputs t : Nat} {gs : List Gate} {q0W q1W : Fin t → Nat}
    (zs : List (Fin t)) (hg : GoodGates inputs gs)
    (hq0 : ∀ z, q0W z < inputs + gs.length) (hq1 : ∀ z, q1W z < inputs + gs.length) :
    let res := buildQ2 inputs t gs q0W q1W zs
    Extends gs res.1 ∧ res.1.length = gs.length + 2 * zs.length ∧
    GoodGates inputs res.1 ∧ (∀ z ∈ zs, res.2 z < inputs + res.1.length) ∧
    ∀ (x : List Bool) (q : Fin t → Fin 3), x.length = inputs →
      (∀ z, wireVal x gs (q0W z) = decide (q z = 0)) →
      (∀ z, wireVal x gs (q1W z) = decide (q z = 1)) →
      ∀ z ∈ zs, wireVal x res.1 (res.2 z) = decide (q z = 2) := by
  induction zs generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildQ2], hg, fun _ h => by simp at h,
      fun _ _ _ _ _ _ h => by simp at h⟩
  | cons z tl ih =>
    simp only [buildQ2]
    have h1 := addOr_spec (a := q0W z) (b := q1W z) hg (hq0 z) (hq1 z)
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addOr inputs gs (q0W z) (q1W z)
    have h2 := addNot_spec (a := r1.2) hg1 hw1
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    set r2 := addNot inputs r1.1 r1.2
    have he12 := Extends_trans he1 he2
    have he12_len : gs.length ≤ r2.1.length := Extends_len he12
    have hih := ih (gs := r2.1) hg2 (fun u => by have := hq0 u; omega) (fun u => by have := hq1 u; omega)
    rcases hih with ⟨he3, hl3, hg3, hws3, hv3⟩
    set rRest := buildQ2 inputs t r2.1 q0W q1W tl
    refine ⟨Extends_trans he12 he3, ?_, hg3, ?_, ?_⟩
    · simp only [List.length_cons]; rw [hl3, hl2, hl1]; ring
    · intro z' hz'
      by_cases heqz : z' = z
      · simp only [heqz, ↓reduceIte]
        have := Extends_len he3; omega
      · simp only [heqz, ↓reduceIte]
        rcases List.mem_cons.mp hz' with rfl | hmem
        · exact absurd rfl heqz
        · exact hws3 z' hmem
    · intro x q hx h0 h1 z' hz'
      by_cases heqz : z' = z
      · subst heqz
        simp only [↓reduceIte]
        rw [wireVal_extends he3 (by rw [hx]; exact hw2), hv2 x hx, hv1 x hx, h0 z', h1 z']
        generalize hqz : q z' = qz; fin_cases qz <;> simp
      · simp only [heqz, ↓reduceIte]
        rcases List.mem_cons.mp hz' with rfl | hmem
        · exact absurd rfl heqz
        · exact hv3 x q hx
            (fun u => by rw [wireVal_extends he12 (by rw [hx]; exact hq0 u), h0 u])
            (fun u => by rw [wireVal_extends he12 (by rw [hx]; exact hq1 u), h1 u]) z' hmem

private def qColW {t : Nat} (q0W q1W q2W : Fin t → Nat) (z : Fin t) (c : Fin 3) : Nat :=
  if c = 0 then q0W z else if c = 1 then q1W z else q2W z

private theorem qColW_lt {t I : Nat} {q0W q1W q2W : Fin t → Nat}
    (h0 : ∀ z, q0W z < I) (h1 : ∀ z, q1W z < I) (h2 : ∀ z, q2W z < I) (z : Fin t) (c : Fin 3) :
    qColW q0W q1W q2W z c < I := by
  fin_cases c <;> simp [qColW, h0 z, h1 z, h2 z]

private theorem qColW_val {t : Nat} {x : List Bool} {gs : List Gate}
    {q0W q1W q2W : Fin t → Nat} {q : Fin t → Fin 3}
    (h0 : ∀ z, wireVal x gs (q0W z) = decide (q z = 0))
    (h1 : ∀ z, wireVal x gs (q1W z) = decide (q z = 1))
    (h2 : ∀ z, wireVal x gs (q2W z) = decide (q z = 2))
    (z : Fin t) (c : Fin 3) :
    wireVal x gs (qColW q0W q1W q2W z c) = decide (q z = c) := by
  fin_cases c
  · simp [qColW, h0 z]
  · simp [qColW, h1 z]
  · simp [qColW, h2 z]

private def pinPairs (t : Nat) : List (Fin t × Fin t) :=
  ((List.finRange t).product (List.finRange t)).filter (fun p => decide (p.1 < p.2))

private theorem mem_pinPairs {t : Nat} (z1 z2 : Fin t) :
    (z1, z2) ∈ pinPairs t ↔ z1 < z2 := by
  simp [pinPairs]

private theorem list_product_length {α β : Type _} (l1 : List α) (l2 : List β) :
    (l1.product l2).length = l1.length * l2.length := by
  induction l1 with
  | nil => simp [List.product]
  | cons a tl ih =>
    change (List.map (fun b => (a, b)) l2 ++ tl.product l2).length = (tl.length + 1) * l2.length
    simp [ih, Nat.add_mul, Nat.add_comm]

private theorem mem_list_product {α β : Type _} (l1 : List α) (l2 : List β) (a : α) (b : β) :
    (a, b) ∈ l1.product l2 ↔ a ∈ l1 ∧ b ∈ l2 := by
  induction l1 with
  | nil => simp [List.product]
  | cons x tl ih =>
    change (a, b) ∈ List.map (fun y => (x, y)) l2 ++ tl.product l2 ↔ a ∈ x :: tl ∧ b ∈ l2
    simp [ih, eq_comm, or_and_right, and_comm]

private theorem pinPairs_length_le (t : Nat) : (pinPairs t).length ≤ t * t := by
  calc (pinPairs t).length ≤ ((List.finRange t).product (List.finRange t)).length :=
        List.length_filter_le _ _
    _ = t * t := by rw [list_product_length, List.length_finRange]

private def buildPinOKAux {n t : Nat} (inputs : Nat) (gs : List Gate) (acc : Nat)
    (pins : Fin t ↪ Fin n) (edgeW : Fin n → Fin n → Nat) (qCol : Fin t → Fin 3 → Nat) :
    List (Fin t × Fin t) → List Gate × Nat
  | [] => (gs, acc)
  | (z1, z2) :: rest =>
    let r0 := addAnd inputs gs (qCol z1 0) (qCol z2 0)
    let r1 := addAnd inputs r0.1 (qCol z1 1) (qCol z2 1)
    let r2 := addAnd inputs r1.1 (qCol z1 2) (qCol z2 2)
    let r01 := addOr inputs r2.1 r0.2 r1.2
    let rsame := addOr inputs r01.1 r01.2 r2.2
    let re := addAnd inputs rsame.1 (edgeW (pins z1) (pins z2)) rsame.2
    let rn := addNot inputs re.1 re.2
    let racc := addAnd inputs rn.1 acc rn.2
    buildPinOKAux inputs racc.1 racc.2 pins edgeW qCol rest

private theorem buildPinOKAux_spec {n t inputs : Nat} {gs : List Gate} {acc : Nat}
    {pins : Fin t ↪ Fin n} {edgeW : Fin n → Fin n → Nat} {qCol : Fin t → Fin 3 → Nat}
    (ps : List (Fin t × Fin t))
    (hg : GoodGates inputs gs) (hacc : acc < inputs + gs.length)
    (hedge : ∀ u v, edgeW u v < inputs + gs.length)
    (hq : ∀ z c, qCol z c < inputs + gs.length) :
    let res := buildPinOKAux inputs gs acc pins edgeW qCol ps
    Extends gs res.1 ∧ res.1.length = gs.length + 8 * ps.length ∧
    GoodGates inputs res.1 ∧ res.2 < inputs + res.1.length ∧
    ∀ (x : List Bool) (eb : Fin n → Fin n → Bool) (q : Fin t → Fin 3),
      x.length = inputs →
      (∀ u v, wireVal x gs (edgeW u v) = eb u v) →
      (∀ z c, wireVal x gs (qCol z c) = decide (q z = c)) →
      wireVal x res.1 res.2 =
        (wireVal x gs acc && ps.all (fun p => !(eb (pins p.1) (pins p.2) && decide (q p.1 = q p.2)))) := by
  induction ps generalizing gs acc with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildPinOKAux], hg, hacc, fun _ _ _ _ _ _ => by simp [buildPinOKAux]⟩
  | cons p tl ih =>
    rcases p with ⟨z1, z2⟩
    simp only [buildPinOKAux]
    have h0 := addAnd_spec (a := qCol z1 0) (b := qCol z2 0) hg (hq z1 0) (hq z2 0)
    rcases h0 with ⟨he0, hl0, hg0, hw0, hv0⟩
    set r0 := addAnd inputs gs (qCol z1 0) (qCol z2 0)
    have h1 := addAnd_spec (a := qCol z1 1) (b := qCol z2 1) hg0 (by have := hq z1 1; omega) (by have := hq z2 1; omega)
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addAnd inputs r0.1 (qCol z1 1) (qCol z2 1)
    have h2 := addAnd_spec (a := qCol z1 2) (b := qCol z2 2) hg1 (by have := hq z1 2; omega) (by have := hq z2 2; omega)
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    set r2 := addAnd inputs r1.1 (qCol z1 2) (qCol z2 2)
    have h01 := addOr_spec (a := r0.2) (b := r1.2) hg2 (by have := Extends_len (Extends_trans he1 he2); omega) (by have := Extends_len he2; omega)
    rcases h01 with ⟨he01, hl01, hg01, hw01, hv01⟩
    set r01 := addOr inputs r2.1 r0.2 r1.2
    have hsame := addOr_spec (a := r01.2) (b := r2.2) hg01 hw01 (by omega)
    rcases hsame with ⟨hes, hls, hgs, hws, hvs⟩
    set rsame := addOr inputs r01.1 r01.2 r2.2
    have he_to_s := Extends_trans he0 (Extends_trans he1 (Extends_trans he2 (Extends_trans he01 hes)))
    have he_to_s_len : gs.length ≤ rsame.1.length := Extends_len he_to_s
    have hed := addAnd_spec (a := edgeW (pins z1) (pins z2)) (b := rsame.2) hgs
      (by have := hedge (pins z1) (pins z2); omega) hws
    rcases hed with ⟨heed, hled, hged, hwed, hved⟩
    set re := addAnd inputs rsame.1 (edgeW (pins z1) (pins z2)) rsame.2
    have hn := addNot_spec (a := re.2) hged hwed
    rcases hn with ⟨hen, hln, hgn, hwn, hvn⟩
    set rn := addNot inputs re.1 re.2
    have he_to_n := Extends_trans he_to_s (Extends_trans heed hen)
    have he_to_n_len : gs.length ≤ rn.1.length := Extends_len he_to_n
    have ha := addAnd_spec (a := acc) (b := rn.2) hgn (by omega) hwn
    rcases ha with ⟨hea, hla, hga, hwa, hva⟩
    set racc := addAnd inputs rn.1 acc rn.2
    have heAll := Extends_trans he_to_n hea
    have hlenAll : racc.1.length = gs.length + 8 := by
      dsimp only [racc, rn, re, rsame, r01, r2, r1, r0] at hla hln hled hls hl01 hl2 hl1 hl0 ⊢
      omega
    have hih := ih (gs := racc.1) (acc := racc.2) hga hwa
      (fun u v => by have := hedge u v; omega) (fun z c => by have := hq z c; omega)
    rcases hih with ⟨heR, hlR, hgR, hwR, hvR⟩
    refine ⟨Extends_trans heAll heR, ?_, hgR, hwR, ?_⟩
    · simp only [List.length_cons]; rw [hlR, hlenAll]; ring
    · intro x eb q hx heb hqv
      have he_r1 : Extends gs r1.1 := Extends_trans he0 he1
      have he_r2 : Extends gs r2.1 := Extends_trans he_r1 he2
      have he_r01 : Extends gs r01.1 := Extends_trans he_r2 he01
      have heb_acc : ∀ u v, wireVal x racc.1 (edgeW u v) = eb u v := fun u v => by
        rw [wireVal_extends heAll (by rw [hx]; exact hedge u v), heb u v]
      have hqv_acc : ∀ z c, wireVal x racc.1 (qCol z c) = decide (q z = c) := fun z c => by
        rw [wireVal_extends heAll (by rw [hx]; exact hq z c), hqv z c]
      rw [hvR x eb q hx heb_acc hqv_acc]
      have hva_eq : wireVal x racc.1 racc.2 =
          (wireVal x gs acc && !(eb (pins z1) (pins z2) && decide (q z1 = q z2))) := by
        rw [hva x hx, wireVal_extends he_to_n (by rw [hx]; exact hacc),
            hvn x hx, hved x hx,
            wireVal_extends he_to_s (by rw [hx]; exact hedge (pins z1) (pins z2)), heb (pins z1) (pins z2),
            hvs x hx, hv01 x hx,
            wireVal_extends (idx := r0.2) (Extends_trans he1 he2) (by rw [hx]; exact hw0),
            wireVal_extends (idx := r1.2) he2 (by rw [hx]; exact hw1),
            wireVal_extends (idx := r2.2) he01 (by rw [hx]; exact hw2),
            hv0 x hx, hv1 x hx, hv2 x hx,
            wireVal_extends he0 (by rw [hx]; exact hq z1 1), wireVal_extends he0 (by rw [hx]; exact hq z2 1),
            wireVal_extends he_r1 (by rw [hx]; exact hq z1 2), wireVal_extends he_r1 (by rw [hx]; exact hq z2 2),
            hqv z1 0, hqv z2 0, hqv z1 1, hqv z2 1, hqv z1 2, hqv z2 2]
        generalize hqz1 : q z1 = qz1; generalize hqz2 : q z2 = qz2; fin_cases qz1 <;> fin_cases qz2 <;> simp
      rw [hva_eq, List.all_cons, Bool.and_assoc]

private def buildAllowPinLoop {n t : Nat} (inputs : Nat) (gs : List Gate) (acc : Nat)
    (edgeW : Fin n → Fin n → Nat) (qCol : Fin t → Fin 3 → Nat) (pins : Fin t ↪ Fin n)
    (v : Fin n) (c : Fin 3) : List (Fin t) → List Gate × Nat
  | [] => (gs, acc)
  | z :: zs =>
    let r1 := addAnd inputs gs (edgeW v (pins z)) (qCol z c)
    let r2 := addNot inputs r1.1 r1.2
    let r3 := addAnd inputs r2.1 acc r2.2
    buildAllowPinLoop inputs r3.1 r3.2 edgeW qCol pins v c zs

private theorem buildAllowPinLoop_spec {n t inputs : Nat} {gs : List Gate} {acc : Nat}
    {edgeW : Fin n → Fin n → Nat} {qCol : Fin t → Fin 3 → Nat} {pins : Fin t ↪ Fin n}
    {v : Fin n} {c : Fin 3} (zs : List (Fin t))
    (hg : GoodGates inputs gs) (hacc : acc < inputs + gs.length)
    (hedge : ∀ a b, edgeW a b < inputs + gs.length) (hq : ∀ z d, qCol z d < inputs + gs.length) :
    let res := buildAllowPinLoop inputs gs acc edgeW qCol pins v c zs
    Extends gs res.1 ∧ res.1.length = gs.length + 3 * zs.length ∧
    GoodGates inputs res.1 ∧ res.2 < inputs + res.1.length ∧
    ∀ (x : List Bool) (eb : Fin n → Fin n → Bool) (q : Fin t → Fin 3),
      x.length = inputs →
      (∀ a b, wireVal x gs (edgeW a b) = eb a b) →
      (∀ z d, wireVal x gs (qCol z d) = decide (q z = d)) →
      wireVal x res.1 res.2 =
        (wireVal x gs acc && zs.all (fun z => !(eb v (pins z) && decide (q z = c)))) := by
  induction zs generalizing gs acc with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildAllowPinLoop], hg, hacc, fun _ _ _ _ _ _ => by simp [buildAllowPinLoop]⟩
  | cons z tl ih =>
    simp only [buildAllowPinLoop]
    have h1 := addAnd_spec (a := edgeW v (pins z)) (b := qCol z c) hg (hedge v (pins z)) (hq z c)
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addAnd inputs gs (edgeW v (pins z)) (qCol z c)
    have h2 := addNot_spec (a := r1.2) hg1 hw1
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    set r2 := addNot inputs r1.1 r1.2
    have he12 := Extends_trans he1 he2
    have he12_len : gs.length ≤ r2.1.length := Extends_len he12
    have h3 := addAnd_spec (a := acc) (b := r2.2) hg2 (by omega) hw2
    rcases h3 with ⟨he3, hl3, hg3, hw3, hv3⟩
    set r3 := addAnd inputs r2.1 acc r2.2
    have he123 := Extends_trans he12 he3
    have he123_len : gs.length ≤ r3.1.length := Extends_len he123
    have hih := ih (gs := r3.1) (acc := r3.2) hg3 hw3
      (fun a b => by have := hedge a b; omega) (fun z' d => by have := hq z' d; omega)
    rcases hih with ⟨heR, hlR, hgR, hwR, hvR⟩
    refine ⟨Extends_trans he123 heR, ?_, hgR, hwR, ?_⟩
    · simp only [List.length_cons]
      dsimp only [r3, r2, r1] at hlR hl3 hl2 hl1 ⊢
      omega
    · intro x eb q hx heb hqv
      rw [hvR x eb q hx
          (fun a b => by rw [wireVal_extends he123 (by rw [hx]; exact hedge a b), heb a b])
          (fun z' d => by rw [wireVal_extends he123 (by rw [hx]; exact hq z' d), hqv z' d]),
          hv3 x hx, wireVal_extends he12 (by rw [hx]; exact hacc),
          hv2 x hx, hv1 x hx, heb v (pins z), hqv z c, List.all_cons, Bool.and_assoc]

private def buildAllowPinAll {n t : Nat} (inputs : Nat) (gs : List Gate) (wTrue : Nat)
    (edgeW : Fin n → Fin n → Nat) (qCol : Fin t → Fin 3 → Nat) (pins : Fin t ↪ Fin n) :
    List (Fin n × Fin 3) → List Gate × (Fin n → Fin 3 → Nat)
  | [] => (gs, fun _ _ => wTrue)
  | (v, c) :: rest =>
    let r1 := buildAllowPinLoop inputs gs wTrue edgeW qCol pins v c (List.finRange t)
    let rRest := buildAllowPinAll inputs r1.1 wTrue edgeW qCol pins rest
    (rRest.1, fun u d => if u = v ∧ d = c then r1.2 else rRest.2 u d)

private theorem buildAllowPinAll_spec {n t inputs : Nat} {gs : List Gate} {wTrue : Nat}
    {edgeW : Fin n → Fin n → Nat} {qCol : Fin t → Fin 3 → Nat} {pins : Fin t ↪ Fin n}
    (ps : List (Fin n × Fin 3))
    (hg : GoodGates inputs gs) (hwt : wTrue < inputs + gs.length)
    (hedge : ∀ a b, edgeW a b < inputs + gs.length) (hq : ∀ z d, qCol z d < inputs + gs.length) :
    let res := buildAllowPinAll inputs gs wTrue edgeW qCol pins ps
    Extends gs res.1 ∧ res.1.length = gs.length + 3 * t * ps.length ∧
    GoodGates inputs res.1 ∧ (∀ v c, res.2 v c < inputs + res.1.length) ∧
    ∀ (x : List Bool) (eb : Fin n → Fin n → Bool) (q : Fin t → Fin 3),
      x.length = inputs → wireVal x gs wTrue = true →
      (∀ a b, wireVal x gs (edgeW a b) = eb a b) →
      (∀ z d, wireVal x gs (qCol z d) = decide (q z = d)) →
      ∀ v c, (v, c) ∈ ps →
        wireVal x res.1 (res.2 v c) = (List.finRange t).all (fun z => !(eb v (pins z) && decide (q z = c))) := by
  induction ps generalizing gs with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildAllowPinAll], hg, fun _ _ => hwt, fun _ _ _ _ _ _ _ _ _ h => by simp at h⟩
  | cons p tl ih =>
    rcases p with ⟨v, c⟩
    simp only [buildAllowPinAll]
    have h1 := buildAllowPinLoop_spec (pins := pins) (gs := gs) (acc := wTrue) (v := v) (c := c) (List.finRange t)
      hg hwt hedge hq
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := buildAllowPinLoop inputs gs wTrue edgeW qCol pins v c (List.finRange t)
    have he1_len : gs.length ≤ r1.1.length := Extends_len he1
    have hih := ih (gs := r1.1) hg1 (by omega)
      (fun a b => by have := hedge a b; omega) (fun z d => by have := hq z d; omega)
    rcases hih with ⟨heR, hlR, hgR, hwsR, hvR⟩
    set rRest := buildAllowPinAll inputs r1.1 wTrue edgeW qCol pins tl
    refine ⟨Extends_trans he1 heR, ?_, hgR, ?_, ?_⟩
    · simp only [List.length_cons]
      have hl_fr : (List.finRange t).length = t := List.length_finRange
      rw [hlR, hl1, hl_fr]; ring
    · intro u d
      split_ifs
      · have := Extends_len heR; omega
      · exact hwsR u d
    · intro x eb q hx hwt_v heb hqv u d hud
      by_cases hmatch : u = v ∧ d = c
      · rcases hmatch with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [wireVal_extends heR (by rw [hx]; exact hw1),
            hv1 x eb q hx heb hqv,
            hwt_v, Bool.true_and]
      · simp only [hmatch, ↓reduceIte]
        have hud' : (u, d) ∈ tl := by
          rcases List.mem_cons.mp hud with heq | hmem
          · exfalso; apply hmatch; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          · exact hmem
        exact hvR x eb q hx (by rw [wireVal_extends he1 (by rw [hx]; exact hwt), hwt_v])
          (fun a b => by rw [wireVal_extends he1 (by rw [hx]; exact hedge a b), heb a b])
          (fun z d' => by rw [wireVal_extends he1 (by rw [hx]; exact hq z d'), hqv z d']) u d hud'

private def buildShared {n t M : Nat} (ht : t ≤ n) (pins : Fin t ↪ Fin n)
    (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M) :
    List Gate × Nat × (Fin n → Fin 3 → Nat) :=
  let inputs := M + t + t + 2
  let q0W : Fin t → Nat := fun z => M + z.val
  let q1W : Fin t → Nat := fun z => M + t + z.val
  let wFalse := M + t + t
  let wTrue := M + t + t + 1
  let eW := edgeWire port wFalse
  let rQ2 := buildQ2 inputs t [] q0W q1W (List.finRange t)
  let qCol := qColW q0W q1W rQ2.2
  let rPin := buildPinOKAux inputs rQ2.1 wTrue pins eW qCol (pinPairs t)
  let rAll := buildAllowPinAll inputs rPin.1 wTrue eW qCol pins ((List.finRange n).product (List.finRange 3))
  (rAll.1, rPin.2, rAll.2)

private theorem buildShared_spec {n t M : Nat} (ht : t ≤ n) (pins : Fin t ↪ Fin n)
    (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M) :
    let inputs := M + t + t + 2
    let res := buildShared ht pins port
    res.1.length ≤ 20 * (n + 1) ^ 2 ∧ GoodGates inputs res.1 ∧
    res.2.1 < inputs + res.1.length ∧
    (∀ v c, res.2.2 v c < inputs + res.1.length) ∧
    ∀ (x : Fin M → Bool) (q : Fin t → Fin 3),
      let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
        List.ofFn (fun i => decide (q i = 1)) ++ [false, true]
      (wireVal word res.1 res.2.1 = true ↔
        ∀ z1 z2 : Fin t, z1 < z2 → edgeB port x (pins z1) (pins z2) = true → q z1 ≠ q z2) ∧
      (∀ v c, wireVal word res.1 (res.2.2 v c) = allowPinB pins port x q v c) := by
  intro inputs res
  have hg0 : GoodGates inputs [] := ⟨fun _ h => by simp at h, fun j hj => by simp at hj⟩
  have hq0 : ∀ z : Fin t, M + z.val < inputs + ([] : List Gate).length := fun z => by
    simp [inputs]; omega
  have hq1 : ∀ z : Fin t, M + t + z.val < inputs + ([] : List Gate).length := fun z => by
    simp [inputs]; omega
  have hQ2 := buildQ2_spec (List.finRange t) hg0 hq0 hq1
  rcases hQ2 with ⟨heQ2, hlQ2, hgQ2, hwsQ2, hvQ2⟩
  set rQ2 := buildQ2 inputs t [] (fun z => M + z.val) (fun z => M + t + z.val) (List.finRange t)
  have hqCol_lt : ∀ z c, qColW (fun z => M + z.val) (fun z => M + t + z.val) rQ2.2 z c < inputs + rQ2.1.length :=
    fun z c => qColW_lt (fun z' => by have := hq0 z'; omega) (fun z' => by have := hq1 z'; omega)
      (fun z' => hwsQ2 z' (List.mem_finRange z')) z c
  have heW_lt : ∀ u v, edgeWire port (M + t + t) u v < inputs + rQ2.1.length := fun u v => by
    have := edgeWire_lt port (t := t) u v; omega
  have hwt_lt1 : M + t + t + 1 < inputs + rQ2.1.length := by simp [inputs]; omega
  have hPin := buildPinOKAux_spec (pins := pins) (pinPairs t) hgQ2 hwt_lt1 heW_lt hqCol_lt
  rcases hPin with ⟨hePin, hlPin, hgPin, hwPin, hvPin⟩
  set rPin := buildPinOKAux inputs rQ2.1 (M + t + t + 1) pins (edgeWire port (M + t + t))
    (qColW (fun z => M + z.val) (fun z => M + t + z.val) rQ2.2) (pinPairs t)
  have hePin_len : rQ2.1.length ≤ rPin.1.length := Extends_len hePin
  have hAll := buildAllowPinAll_spec (wTrue := M + t + t + 1) (pins := pins) (edgeW := edgeWire port (M + t + t)) (qCol := qColW (fun z => M + z.val) (fun z => M + t + z.val) rQ2.2) ((List.finRange n).product (List.finRange 3)) hgPin
    (by omega) (fun a b => by have := heW_lt a b; omega) (fun z d => by have := hqCol_lt z d; omega)
  rcases hAll with ⟨heAll, hlAll, hgAll, hwsAll, hvAll⟩
  set rAll := buildAllowPinAll inputs rPin.1 (M + t + t + 1) (edgeWire port (M + t + t))
    (qColW (fun z => M + z.val) (fun z => M + t + z.val) rQ2.2) pins ((List.finRange n).product (List.finRange 3))
  refine ⟨?_, hgAll, (by dsimp only [res, buildShared]; change rPin.2 < inputs + rAll.1.length; exact Nat.lt_of_lt_of_le hwPin (Nat.add_le_add_left (Extends_len heAll) _)), hwsAll, ?_⟩
  · have hpp := pinPairs_length_le t
    have hprod : ((List.finRange n).product (List.finRange 3)).length = 3 * n := by
      rw [list_product_length, List.length_finRange, List.length_finRange]; ring
    have hfrt : (List.finRange t).length = t := List.length_finRange
    have h8 : 8 * (pinPairs t).length ≤ 8 * (n + 1) ^ 2 := by
      calc 8 * (pinPairs t).length ≤ 8 * (t * t) := Nat.mul_le_mul_left _ hpp
        _ ≤ 8 * ((n + 1) * (n + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = 8 * (n + 1) ^ 2 := by ring
    have h9 : 3 * t * ((List.finRange n).product (List.finRange 3)).length ≤ 9 * (n + 1) ^ 2 := by
      rw [hprod]
      calc 3 * t * (3 * n) = 9 * (t * n) := by ring
        _ ≤ 9 * ((n + 1) * (n + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = 9 * (n + 1) ^ 2 := by ring
    have h2t : 2 * t ≤ 2 * (n + 1) ^ 2 := by
      calc 2 * t ≤ 2 * (n + 1) := by omega
        _ = 2 * (n + 1) * 1 := by ring
        _ ≤ 2 * (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (n + 1) ^ 2 := by ring
    dsimp only [res, buildShared]
    dsimp only [rAll, rPin, rQ2] at hlAll hlPin hlQ2
    rw [hlAll, hlPin, hlQ2, hfrt]
    simp only [List.length_nil, Nat.zero_add]
    omega
  · intro x q word
    have ⟨hw_len, _, hwt_v, hq0_v, hq1_v, hedge_v⟩ :
        word.length = inputs ∧ wireVal word [] (M + t + t) = false ∧
        wireVal word [] (M + t + t + 1) = true ∧
        (∀ z : Fin t, wireVal word [] (M + z.val) = decide (q z = 0)) ∧
        (∀ z : Fin t, wireVal word [] (M + t + z.val) = decide (q z = 1)) ∧
        (∀ u v : Fin n, wireVal word [] (edgeWire port (M + t + t) u v) = edgeB port x u v) :=
      word_props pins port x q
    have hq2_v : ∀ z, wireVal word rQ2.1 (rQ2.2 z) = decide (q z = 2) := fun z =>
      hvQ2 word q hw_len hq0_v hq1_v z (List.mem_finRange z)
    have hqCol_v : ∀ z c, wireVal word rQ2.1 (qColW (fun z => M + z.val) (fun z => M + t + z.val) rQ2.2 z c) =
        decide (q z = c) := fun z c =>
      qColW_val (fun z' => by rw [wireVal_extends heQ2 (by rw [hw_len]; exact hq0 z'), hq0_v z'])
        (fun z' => by rw [wireVal_extends heQ2 (by rw [hw_len]; exact hq1 z'), hq1_v z'])
        hq2_v z c
    have heW_v : ∀ u v, wireVal word rQ2.1 (edgeWire port (M + t + t) u v) = edgeB port x u v := fun u v => by
      rw [wireVal_extends heQ2 (by rw [hw_len]; exact by have := edgeWire_lt port (t := t) u v; omega),
          hedge_v u v]
    have hwt_Q2 : wireVal word rQ2.1 (M + t + t + 1) = true := by
      rw [wireVal_extends heQ2 (by rw [hw_len]; simp [inputs]), hwt_v]
    have hwt_Pin : wireVal word rPin.1 (M + t + t + 1) = true := by
      rw [wireVal_extends hePin (by rw [hw_len]; exact hwt_lt1), hwt_Q2]
    have heW_Pin : ∀ u v, wireVal word rPin.1 (edgeWire port (M + t + t) u v) = edgeB port x u v := fun u v => by
      rw [wireVal_extends hePin (by rw [hw_len]; exact heW_lt u v), heW_v u v]
    have hqCol_Pin : ∀ z c, wireVal word rPin.1 (qColW (fun z => M + z.val) (fun z => M + t + z.val) rQ2.2 z c) =
        decide (q z = c) := fun z c => by
      rw [wireVal_extends hePin (by rw [hw_len]; exact hqCol_lt z c), hqCol_v z c]
    dsimp only [res, buildShared]
    constructor
    · rw [wireVal_extends heAll (by rw [hw_len]; exact hwPin),
          hvPin word (edgeB port x) q hw_len heW_v hqCol_v, hwt_Q2, Bool.true_and,
          List.all_eq_true]
      simp only [mem_pinPairs, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Prod.forall]
      constructor
      · intro h z1 z2 hz heq
        rcases h z1 z2 hz with hbad | hne
        · rw [heq] at hbad; exact Bool.noConfusion hbad
        · exact hne
      · intro h z1 z2 hz
        by_cases heq : edgeB port x (pins z1) (pins z2) = true
        · exact Or.inr (h z1 z2 hz heq)
        · exact Or.inl (Bool.eq_false_iff.mpr heq)
    · intro v c
      exact hvAll word (edgeB port x) q hw_len hwt_Pin heW_Pin hqCol_Pin v c
        (List.mem_product.mpr ⟨List.mem_finRange v, List.mem_finRange c⟩)

private def buildSAllow {n : Nat} (inputs : Nat) (gs : List Gate) (acc : Nat)
    (allowW : Fin n → Fin 3 → Nat) (c : Fin 3) : List (Fin n) → List Gate × Nat
  | [] => (gs, acc)
  | u :: us =>
    let r1 := addAnd inputs gs acc (allowW u c)
    buildSAllow inputs r1.1 r1.2 allowW c us

private theorem buildSAllow_spec {n inputs : Nat} {gs : List Gate} {acc : Nat}
    {allowW : Fin n → Fin 3 → Nat} {c : Fin 3} (us : List (Fin n))
    (hg : GoodGates inputs gs) (hacc : acc < inputs + gs.length)
    (hal : ∀ u, allowW u c < inputs + gs.length) :
    let res := buildSAllow inputs gs acc allowW c us
    Extends gs res.1 ∧ res.1.length = gs.length + us.length ∧
    GoodGates inputs res.1 ∧ res.2 < inputs + res.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x res.1 res.2 = (wireVal x gs acc && us.all (fun u => wireVal x gs (allowW u c))) := by
  induction us generalizing gs acc with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildSAllow], hg, hacc, fun _ _ => by simp [buildSAllow]⟩
  | cons u tl ih =>
    simp only [buildSAllow]
    have h1 := addAnd_spec (a := acc) (b := allowW u c) hg hacc (hal u)
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addAnd inputs gs acc (allowW u c)
    have hih := ih (gs := r1.1) (acc := r1.2) hg1 hw1 (fun v => by have := hal v; omega)
    rcases hih with ⟨he2, hl2, hg2, hw2, hv2⟩
    refine ⟨Extends_trans he1 he2, by simp only [List.length_cons]; rw [hl2, hl1]; omega, hg2, hw2, ?_⟩
    intro x hx
    rw [hv2 x hx, hv1 x hx,
        (by rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]; constructor <;> intro h v hv <;>
          have := h v hv <;> [rwa [wireVal_extends he1 (by rw [hx]; exact hal v)] at this;
          rwa [wireVal_extends he1 (by rw [hx]; exact hal v)]] :
          tl.all (fun v => wireVal x r1.1 (allowW v c)) = tl.all (fun v => wireVal x gs (allowW v c))),
        List.all_cons, Bool.and_assoc]

private def buildSIndep {n : Nat} (inputs : Nat) (gs : List Gate) (acc : Nat)
    (edgeW : Fin n → Fin n → Nat) : List (Fin n × Fin n) → List Gate × Nat
  | [] => (gs, acc)
  | (u, v) :: ps =>
    let r1 := addNot inputs gs (edgeW u v)
    let r2 := addAnd inputs r1.1 acc r1.2
    buildSIndep inputs r2.1 r2.2 edgeW ps

private theorem buildSIndep_spec {n inputs : Nat} {gs : List Gate} {acc : Nat}
    {edgeW : Fin n → Fin n → Nat} (ps : List (Fin n × Fin n))
    (hg : GoodGates inputs gs) (hacc : acc < inputs + gs.length)
    (hedge : ∀ u v, edgeW u v < inputs + gs.length) :
    let res := buildSIndep inputs gs acc edgeW ps
    Extends gs res.1 ∧ res.1.length = gs.length + 2 * ps.length ∧
    GoodGates inputs res.1 ∧ res.2 < inputs + res.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      wireVal x res.1 res.2 = (wireVal x gs acc && ps.all (fun p => !(wireVal x gs (edgeW p.1 p.2)))) := by
  induction ps generalizing gs acc with
  | nil =>
    refine ⟨Extends_refl gs, by simp [buildSIndep], hg, hacc, fun _ _ => by simp [buildSIndep]⟩
  | cons p tl ih =>
    rcases p with ⟨u, v⟩
    simp only [buildSIndep]
    have h1 := addNot_spec (a := edgeW u v) hg (hedge u v)
    rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
    set r1 := addNot inputs gs (edgeW u v)
    have h2 := addAnd_spec (a := acc) (b := r1.2) hg1 (by omega) hw1
    rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
    set r2 := addAnd inputs r1.1 acc r1.2
    have he12 := Extends_trans he1 he2
    have he12_len : gs.length ≤ r2.1.length := Extends_len he12
    have hih := ih (gs := r2.1) (acc := r2.2) hg2 hw2 (fun a b => by have := hedge a b; omega)
    rcases hih with ⟨he3, hl3, hg3, hw3, hv3⟩
    refine ⟨Extends_trans he12 he3, ?_, hg3, hw3, ?_⟩
    · simp only [List.length_cons]
      dsimp only [r2, r1] at hl3 hl2 hl1 ⊢
      omega
    · intro x hx
      rw [hv3 x hx, hv2 x hx, wireVal_extends he1 (by rw [hx]; exact hacc), hv1 x hx,
          (by rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]; constructor <;> intro h q hq <;>
            have := h q hq <;> [rwa [wireVal_extends he12 (by rw [hx]; exact hedge q.1 q.2)] at this;
            rwa [wireVal_extends he12 (by rw [hx]; exact hedge q.1 q.2)]] :
            tl.all (fun q => !(wireVal x r2.1 (edgeW q.1 q.2))) =
            tl.all (fun q => !(wireVal x gs (edgeW q.1 q.2)))),
          List.all_cons, Bool.and_assoc]

private noncomputable def buildOnePair {n : Nat} (m : Nat) (inputs : Nat) (gs : List Gate) (wFalse wTrue pinOK : Nat)
    (edgeW : Fin n → Fin n → Nat) (allowW : Fin n → Fin 3 → Nat)
    (U : Finset (Fin n)) (c : Fin 3) (S : Finset (Fin n)) : List Gate × List (List Nat) :=
  let sList := S.toList
  let r1 := buildSAllow inputs gs pinOK allowW c sList
  let r2 := buildSIndep inputs r1.1 r1.2 edgeW (sList.product sList)
  let rList := (U \ S).toList
  let rVec : Fin rList.length → Fin n := fun j => rList[j.val]'j.isLt
  buildResidual inputs rList.length (2 * m + 1) r2.1 wFalse wTrue r2.2
    (fun a b => edgeW (rVec a) (rVec b))
    (fun a => allowW (rVec a) (c + 1))
    (fun a => allowW (rVec a) (c + 2))

private theorem buildOnePair_spec {n m t M : Nat} (ht : t ≤ n) (hm : m ≤ n)
    (pins : Fin t ↪ Fin n) (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M)
    {gs : List Gate} {wFalse wTrue pinOK : Nat} {edgeW : Fin n → Fin n → Nat}
    {allowW : Fin n → Fin 3 → Nat} (c : Fin 3) (S : Finset (Fin n))
    (hUm : (UOf n t pins).card ≤ m)
    (hg : GoodGates (M + t + t + 2) gs)
    (hwf : wFalse < M + t + t + 2 + gs.length)
    (hwt : wTrue < M + t + t + 2 + gs.length)
    (hpin : pinOK < M + t + t + 2 + gs.length)
    (hedge : ∀ u v, edgeW u v < M + t + t + 2 + gs.length)
    (hal : ∀ v d, allowW v d < M + t + t + 2 + gs.length) :
    let inputs := M + t + t + 2
    let U := UOf n t pins
    let res := buildOnePair m inputs gs wFalse wTrue pinOK edgeW allowW U c S
    Extends gs res.1 ∧ res.1.length ≤ gs.length + 170 * (n + 1) ^ 4 ∧
    GoodGates inputs res.1 ∧ res.2.length = (U \ S).card + 1 ∧
    (∀ v ∈ res.2, v.length = 2 * m + 1 ∧ ∀ w ∈ v, w < inputs + res.1.length) ∧
    ∀ (x : Fin M → Bool) (q : Fin t → Fin 3),
      let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
        List.ofFn (fun i => decide (q i = 1)) ++ [false, true]
      let ok := fun f : Fin n → Fin 3 =>
        (∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
        ∀ i, f (pins i) = q i
      wireVal word gs wFalse = false → wireVal word gs wTrue = true →
      (wireVal word gs pinOK = true ↔
        ∀ z1 z2 : Fin t, z1 < z2 → edgeB port x (pins z1) (pins z2) = true → q z1 ≠ q z2) →
      (∀ u v, wireVal word gs (edgeW u v) = edgeB port x u v) →
      (∀ v d, wireVal word gs (allowW v d) = allowPinB pins port x q v d) →
      S ⊆ U → ∀ s ≤ (U \ S).card,
      decodeNum word res.1 (res.2.getD s []) =
        letI : ∀ p : Prop, Decidable p := Classical.propDecidable
        (Finset.univ.filter (fun f : Fin n → Fin 3 =>
          ok f ∧ U.filter (fun v => f v = c) = S ∧
          (U.filter (fun v => f v = c + 1)).card = s)).card := by
  intro inputs U res
  have h1 := buildSAllow_spec (allowW := allowW) S.toList hg hpin (fun u => hal u c)
  rcases h1 with ⟨he1, hl1, hg1, hw1, hv1⟩
  set r1 := buildSAllow inputs gs pinOK allowW c S.toList
  have h2 := buildSIndep_spec (edgeW := edgeW) (S.toList.product S.toList) hg1 hw1 (fun u v => by have := hedge u v; omega)
  rcases h2 with ⟨he2, hl2, hg2, hw2, hv2⟩
  set r2 := buildSIndep inputs r1.1 r1.2 edgeW (S.toList.product S.toList)
  have he12 := Extends_trans he1 he2
  have he12_len : gs.length ≤ r2.1.length := Extends_len he12
  have hrLen : (U \ S).toList.length = (U \ S).card := Finset.length_toList (U \ S)
  have hr_le_m : (U \ S).toList.length ≤ m := by
    rw [hrLen]
    exact le_trans (Finset.card_le_card Finset.sdiff_subset) hUm
  have hbits : (U \ S).toList.length < 2 * m + 1 := by omega
  have hRes := buildResidual_spec (bits := 2 * m + 1) (gs := r2.1) (wFalse := wFalse) (wTrue := wTrue) (extCondW := r2.2)
    (adjW := fun (a b : Fin (U \ S).toList.length) => edgeW ((U \ S).toList[a.val]'a.isLt) ((U \ S).toList[b.val]'b.isLt))
    (aTW := fun (a : Fin (U \ S).toList.length) => allowW ((U \ S).toList[a.val]'a.isLt) (c + 1))
    (aFW := fun (a : Fin (U \ S).toList.length) => allowW ((U \ S).toList[a.val]'a.isLt) (c + 2))
    hbits hg2 (by omega) (by omega) hw2
    (fun a b => by have := hedge ((U \ S).toList[a.val]'a.isLt) ((U \ S).toList[b.val]'b.isLt); omega)
    (fun a => by have := hal ((U \ S).toList[a.val]'a.isLt) (c + 1); omega)
    (fun a => by have := hal ((U \ S).toList[a.val]'a.isLt) (c + 2); omega)
  rcases hRes with ⟨heRes, hlRes, hgRes, hlenRes, hwsRes, hvRes⟩
  refine ⟨Extends_trans he12 heRes, ?_, hgRes, (by dsimp only [res, buildOnePair]; rw [hlenRes, hrLen]), hwsRes, ?_⟩
  · have hSc : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hsL : S.toList.length = S.card := Finset.length_toList S
    have hprodL : (S.toList.product S.toList).length = S.card * S.card := by
      rw [list_product_length, hsL]
    have hS1 : S.toList.length ≤ (n + 1) ^ 4 := by
      calc S.toList.length = S.card := hsL
        _ ≤ n + 1 := by omega
        _ = (n + 1) * 1 := by ring
        _ ≤ (n + 1) * (n + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
        _ = (n + 1) ^ 4 := by ring
    have hS2 : 2 * (S.toList.product S.toList).length ≤ 2 * (n + 1) ^ 4 := by
      rw [hprodL]
      calc 2 * (S.card * S.card) ≤ 2 * ((n + 1) * (n + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
        _ = 2 * (n + 1) ^ 2 * 1 := by ring
        _ ≤ 2 * (n + 1) ^ 2 * (n + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
        _ = 2 * (n + 1) ^ 4 := by ring
    have hr_le_n : (U \ S).toList.length ≤ n := le_trans hr_le_m hm
    have h100 : 100 * ((U \ S).toList.length + 1) ^ 4 ≤ 100 * (n + 1) ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
    have h30 : 30 * ((U \ S).toList.length + 1) ^ 3 * (2 * m + 1) ≤ 60 * (n + 1) ^ 4 := by
      calc 30 * ((U \ S).toList.length + 1) ^ 3 * (2 * m + 1)
          ≤ 30 * (n + 1) ^ 3 * (2 * (n + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)) (by omega)
        _ = 60 * (n + 1) ^ 4 := by ring
    dsimp only [res, buildOnePair]
    calc (buildResidual inputs (U \ S).toList.length (2 * m + 1) r2.1 wFalse wTrue r2.2
          (fun (a b : Fin (U \ S).toList.length) => edgeW ((U \ S).toList[a.val]'a.isLt) ((U \ S).toList[b.val]'b.isLt))
          (fun a => allowW ((U \ S).toList[a.val]'a.isLt) (c + 1))
          (fun a => allowW ((U \ S).toList[a.val]'a.isLt) (c + 2))).1.length
        ≤ r2.1.length + 100 * ((U \ S).toList.length + 1) ^ 4 +
            30 * ((U \ S).toList.length + 1) ^ 3 * (2 * m + 1) := hlRes
      _ ≤ r1.1.length + 2 * (S.toList.product S.toList).length + 100 * (n + 1) ^ 4 + 60 * (n + 1) ^ 4 := by
            omega
      _ ≤ gs.length + S.toList.length + 2 * (n + 1) ^ 4 + 100 * (n + 1) ^ 4 + 60 * (n + 1) ^ 4 := by
            omega
      _ ≤ gs.length + 170 * (n + 1) ^ 4 := by omega
  · intro x q
    try dsimp only
    let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
      List.ofFn (fun i => decide (q i = 1)) ++ [false, true]
    let ok := fun f : Fin n → Fin 3 =>
      (∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
      ∀ i, f (pins i) = q i
    intro hwf_v hwt_v hpin_v hedge_v hal_v hSU s hs
    have hword_len : word.length = inputs := (word_props pins port x q).1
    have hwf2 : wireVal word r2.1 wFalse = false := by
      rw [wireVal_extends he12 (by rw [hword_len]; exact hwf), hwf_v]
    have hwt2 : wireVal word r2.1 wTrue = true := by
      rw [wireVal_extends he12 (by rw [hword_len]; exact hwt), hwt_v]
    have hadj2 : ∀ (a b : Fin (U \ S).toList.length),
        wireVal word r2.1 (edgeW ((U \ S).toList[a.val]'a.isLt) ((U \ S).toList[b.val]'b.isLt)) =
        edgeB port x ((U \ S).toList[a.val]'a.isLt) ((U \ S).toList[b.val]'b.isLt) := fun a b => by
      rw [wireVal_extends he12 (by rw [hword_len]; exact hedge _ _), hedge_v _ _]
    have haT2 : ∀ (a : Fin (U \ S).toList.length),
        wireVal word r2.1 (allowW ((U \ S).toList[a.val]'a.isLt) (c + 1)) =
        allowPinB pins port x q ((U \ S).toList[a.val]'a.isLt) (c + 1) := fun a => by
      rw [wireVal_extends he12 (by rw [hword_len]; exact hal _ _), hal_v _ _]
    have haF2 : ∀ (a : Fin (U \ S).toList.length),
        wireVal word r2.1 (allowW ((U \ S).toList[a.val]'a.isLt) (c + 2)) =
        allowPinB pins port x q ((U \ S).toList[a.val]'a.isLt) (c + 2) := fun a => by
      rw [wireVal_extends he12 (by rw [hword_len]; exact hal _ _), hal_v _ _]
    have hs_len : s ≤ (U \ S).toList.length := by rw [hrLen]; exact hs
    have hres_eq := hvRes word (fun a b => edgeB port x ((U \ S).toList[a.val]'a.isLt) ((U \ S).toList[b.val]'b.isLt))
      (fun a b => edgeB_symm port x _ _) (fun a => edgeB_self port x _)
      (fun a => allowPinB pins port x q ((U \ S).toList[a.val]'a.isLt) (c + 1))
      (fun a => allowPinB pins port x q ((U \ S).toList[a.val]'a.isLt) (c + 2))
      hword_len hwf2 hwt2 hadj2 haT2 haF2 s hs_len
    dsimp only [res, buildOnePair]
    rw [hres_eq]
    have hext_iff : wireVal word r2.1 r2.2 = true ↔
        (∀ z1 z2 : Fin t, z1 < z2 → edgeB port x (pins z1) (pins z2) = true → q z1 ≠ q z2) ∧
        (∀ u ∈ S, allowPinB pins port x q u c = true) ∧
        (∀ u ∈ S, ∀ v ∈ S, edgeB port x u v = false) := by
      rw [hv2 word hword_len, hv1 word hword_len]
      have hpin_v' : wireVal word gs pinOK = true ↔
          ∀ z1 z2 : Fin t, z1 < z2 → edgeB port x (pins z1) (pins z2) = true → q z1 ≠ q z2 := by
        exact hpin_v
      simp only [Bool.and_eq_true, List.all_eq_true, Finset.mem_toList, mem_list_product,
        Bool.not_eq_true', Prod.forall, and_imp, hpin_v']
      constructor
      · rintro ⟨⟨hp1, hp2⟩, hp3⟩
        refine ⟨hp1, fun u hu => ?_, fun u hu v hv => ?_⟩
        · have := hp2 u hu
          rwa [show wireVal word gs (allowW u c) = allowPinB pins port x q u c from hal_v u c] at this
        · have := hp3 u v hu hv
          rwa [wireVal_extends he1 (by rw [hword_len]; exact hedge u v),
            show wireVal word gs (edgeW u v) = edgeB port x u v from hedge_v u v] at this
      · rintro ⟨hp1, hp2, hp3⟩
        refine ⟨⟨hp1, fun u hu => ?_⟩, fun u v hu hv => ?_⟩
        · rw [show wireVal word gs (allowW u c) = allowPinB pins port x q u c from hal_v u c]; exact hp2 u hu
        · rw [wireVal_extends he1 (by rw [hword_len]; exact hedge u v),
            show wireVal word gs (edgeW u v) = edgeB port x u v from hedge_v u v]; exact hp3 u hu v hv
    have hbij := residual_bij_count pins port x q c S hSU s
    dsimp only [U] at hres_eq ⊢
    rw [hbij]
    by_cases hext : wireVal word r2.1 r2.2 = true
    · have hsok := hext_iff.mp hext
      rw [if_pos hext, if_pos hsok]
    · have hnsok : ¬ ((∀ z1 z2 : Fin t, z1 < z2 → edgeB port x (pins z1) (pins z2) = true → q z1 ≠ q z2) ∧
          (∀ u ∈ S, allowPinB pins port x q u c = true) ∧
          (∀ u ∈ S, ∀ v ∈ S, edgeB port x u v = false)) := fun h => hext (hext_iff.mpr h)
      rw [if_neg hext, if_neg hnsok]

private noncomputable def smallSubsets {n : Nat} (U : Finset (Fin n)) (k : Nat) : List (Finset (Fin n)) :=
  (List.range (k + 1)).flatMap (fun j => (U.powersetCard j).toList)

private noncomputable def allCSPairs {n : Nat} (U : Finset (Fin n)) (k : Nat) : List (Fin 3 × Finset (Fin n)) :=
  (List.finRange 3).flatMap (fun c => (smallSubsets U k).map (fun S => (c, S)))

private theorem mem_smallSubsets_iff {n : Nat} {U : Finset (Fin n)} {k : Nat} {S : Finset (Fin n)} :
    S ∈ smallSubsets U k ↔ S ⊆ U ∧ S.card ≤ k := by
  simp only [smallSubsets, List.mem_flatMap, List.mem_range, Finset.mem_toList, Finset.mem_powersetCard]
  constructor
  · rintro ⟨j, hj, hSU, rfl⟩; exact ⟨hSU, by omega⟩
  · rintro ⟨hSU, hle⟩; exact ⟨S.card, by omega, hSU, rfl⟩

private theorem mem_allCSPairs_iff {n : Nat} {U : Finset (Fin n)} {k : Nat}
    {c : Fin 3} {S : Finset (Fin n)} :
    (c, S) ∈ allCSPairs U k ↔ S ⊆ U ∧ S.card ≤ k := by
  simp only [allCSPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Prod.mk.injEq, mem_smallSubsets_iff]
  constructor
  · rintro ⟨_, ⟨S', hS', rfl, rfl⟩⟩; exact hS'
  · intro h; exact ⟨c, S, h, rfl, rfl⟩

private theorem smallSubsets_length {n : Nat} {U : Finset (Fin n)} {m : Nat} (k : Nat)
    (hU : U.card = m) :
    (smallSubsets U k).length = (Finset.range (k + 1)).sum (fun j => m.choose j) := by
  unfold smallSubsets
  rw [List.length_flatMap]
  have hmap : List.map (fun j => (U.powersetCard j).toList.length) (List.range (k + 1)) =
      List.map (fun j => m.choose j) (List.range (k + 1)) := by
    apply List.map_congr_left
    intro j _
    rw [Finset.length_toList, Finset.card_powersetCard, hU]
  rw [hmap, ← List.sum_toFinset (fun j => m.choose j) List.nodup_range]
  congr 1; ext j; simp

private theorem allCSPairs_length {n : Nat} {U : Finset (Fin n)} {m : Nat} (k : Nat)
    (hU : U.card = m) :
    (allCSPairs U k).length = 3 * (Finset.range (k + 1)).sum (fun j => m.choose j) := by
  unfold allCSPairs
  rw [List.length_flatMap]
  have hmap : List.map (fun c => ((smallSubsets U k).map (fun S => (c, S))).length) (List.finRange 3) =
      List.replicate 3 (Finset.range (k + 1) |>.sum (fun j => m.choose j)) := by
    rw [← List.length_finRange (n := 3)]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [smallSubsets_length k hU]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private noncomputable def buildAllPairs {n : Nat} (m : Nat) (inputs : Nat) (gs : List Gate) (wFalse wTrue pinOK : Nat)
    (edgeW : Fin n → Fin n → Nat) (allowW : Fin n → Fin 3 → Nat) (U : Finset (Fin n)) :
    List (Fin 3 × Finset (Fin n)) → List Gate × (Fin 3 → Finset (Fin n) → List (List Nat))
  | [] => (gs, fun _ _ => [])
  | (c, S) :: rest =>
    let r1 := buildOnePair m inputs gs wFalse wTrue pinOK edgeW allowW U c S
    let r2 := buildAllPairs m inputs r1.1 wFalse wTrue pinOK edgeW allowW U rest
    (r2.1, fun c' S' => if c' = c ∧ S' = S then r1.2 else r2.2 c' S')

private theorem buildAllPairs_spec {n m t M : Nat} (ht : t ≤ n) (hm : m ≤ n)
    (pins : Fin t ↪ Fin n) (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M)
    {gs : List Gate} {wFalse wTrue pinOK : Nat} {edgeW : Fin n → Fin n → Nat}
    {allowW : Fin n → Fin 3 → Nat} (ps : List (Fin 3 × Finset (Fin n)))
    (hUm : (UOf n t pins).card ≤ m)
    (hg : GoodGates (M + t + t + 2) gs)
    (hwf : wFalse < M + t + t + 2 + gs.length)
    (hwt : wTrue < M + t + t + 2 + gs.length)
    (hpin : pinOK < M + t + t + 2 + gs.length)
    (hedge : ∀ u v, edgeW u v < M + t + t + 2 + gs.length)
    (hal : ∀ v d, allowW v d < M + t + t + 2 + gs.length) :
    let inputs := M + t + t + 2
    let U := UOf n t pins
    let res := buildAllPairs m inputs gs wFalse wTrue pinOK edgeW allowW U ps
    Extends gs res.1 ∧ res.1.length ≤ gs.length + ps.length * (170 * (n + 1) ^ 4) ∧
    GoodGates inputs res.1 ∧
    (∀ p ∈ ps, (res.2 p.1 p.2).length = (U \ p.2).card + 1 ∧
      ∀ v ∈ res.2 p.1 p.2, v.length = 2 * m + 1 ∧ ∀ w ∈ v, w < inputs + res.1.length) ∧
    ∀ (x : Fin M → Bool) (q : Fin t → Fin 3),
      let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
        List.ofFn (fun i => decide (q i = 1)) ++ [false, true]
      let ok := fun f : Fin n → Fin 3 =>
        (∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
        ∀ i, f (pins i) = q i
      wireVal word gs wFalse = false → wireVal word gs wTrue = true →
      (wireVal word gs pinOK = true ↔
        ∀ z1 z2 : Fin t, z1 < z2 → edgeB port x (pins z1) (pins z2) = true → q z1 ≠ q z2) →
      (∀ u v, wireVal word gs (edgeW u v) = edgeB port x u v) →
      (∀ v d, wireVal word gs (allowW v d) = allowPinB pins port x q v d) →
      ∀ c S, (c, S) ∈ ps → S ⊆ U → ∀ s ≤ (U \ S).card,
      decodeNum word res.1 ((res.2 c S).getD s []) =
        letI : ∀ p : Prop, Decidable p := Classical.propDecidable
        (Finset.univ.filter (fun f : Fin n → Fin 3 =>
          ok f ∧ U.filter (fun v => f v = c) = S ∧
          (U.filter (fun v => f v = c + 1)).card = s)).card := by
  intro inputs U res
  induction ps generalizing gs with
  | nil =>
    dsimp only [res, buildAllPairs]
    refine ⟨Extends_refl gs, (by simp), hg, fun _ h => by simp at h,
      fun _ _ _ _ _ _ _ _ _ h => by simp at h⟩
  | cons p tl ih =>
    rcases p with ⟨c0, S0⟩
    dsimp only [res]
    simp only [buildAllPairs]
    have h1 := buildOnePair_spec (m := m) ht hm pins port c0 S0 hUm hg hwf hwt hpin hedge hal
    rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
    set r1 := buildOnePair m inputs gs wFalse wTrue pinOK edgeW allowW U c0 S0
    have he1_len : gs.length ≤ r1.1.length := Extends_len he1
    have hih := ih (gs := r1.1) hg1 (by omega) (by omega) (by omega)
      (fun u v => by have := hedge u v; omega) (fun v d => by have := hal v d; omega)
    rcases hih with ⟨he2, hl2, hg2, hws2, hv2⟩
    set r2 := buildAllPairs m inputs r1.1 wFalse wTrue pinOK edgeW allowW U tl
    refine ⟨Extends_trans he1 he2, ?_, hg2, ?_, ?_⟩
    · calc r2.1.length ≤ r1.1.length + tl.length * (170 * (n + 1) ^ 4) := hl2
        _ ≤ gs.length + 170 * (n + 1) ^ 4 + tl.length * (170 * (n + 1) ^ 4) := Nat.add_le_add_right hl1 _
        _ = gs.length + ((c0, S0) :: tl).length * (170 * (n + 1) ^ 4) := by simp; ring
    · intro p hp
      by_cases hmatch : p.1 = c0 ∧ p.2 = S0
      · simp only [hmatch, and_self, ↓reduceIte]
        refine ⟨hlen1, fun v hv => ⟨(hws1 v hv).1, fun w hw => ?_⟩⟩
        have := (hws1 v hv).2 w hw
        have := Extends_len he2
        omega
      · simp only [hmatch, ↓reduceIte]
        rcases List.mem_cons.mp hp with heq | hmem
        · exfalso; apply hmatch; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
        · exact hws2 p hmem
    · intro x q
      try dsimp only
      let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
        List.ofFn (fun i => decide (q i = 1)) ++ [false, true]
      let ok := fun f : Fin n → Fin 3 =>
        (∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
        ∀ i, f (pins i) = q i
      intro hwf_v hwt_v hpin_v hedge_v hal_v c S hcS hSU s hs
      have hword_len : word.length = inputs := (word_props pins port x q).1
      by_cases hmatch : c = c0 ∧ S = S0
      · rcases hmatch with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hs_lt : s < r1.2.length := by rw [hlen1]; exact Nat.lt_succ_of_le hs
        have hs_mem : r1.2.getD s [] ∈ r1.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs_lt, Option.getD_some]
          exact List.getElem_mem hs_lt
        rw [decodeNum_extends he2 (fun w hw => by rw [hword_len]; exact (hws1 _ hs_mem).2 w hw)]
        exact hv1 x q hwf_v hwt_v hpin_v hedge_v hal_v hSU s hs
      · simp only [hmatch, ↓reduceIte]
        have hcS' : (c, S) ∈ tl := by
          rcases List.mem_cons.mp hcS with heq | hmem
          · exfalso; apply hmatch; exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          · exact hmem
        exact hv2 x q
          (by rw [wireVal_extends he1 (by rw [hword_len]; exact hwf), hwf_v])
          (by rw [wireVal_extends he1 (by rw [hword_len]; exact hwt), hwt_v])
          (by rw [wireVal_extends he1 (by rw [hword_len]; exact hpin), hpin_v])
          (fun u v => by rw [wireVal_extends he1 (by rw [hword_len]; exact hedge u v), hedge_v u v])
          (fun v d => by rw [wireVal_extends he1 (by rw [hword_len]; exact hal v d), hal_v v d])
          c S hcS' hSU s hs

private def validProfFinset (m : Nat) : Finset (Fin 3 → Fin (m + 1)) :=
  Finset.univ.filter (fun h => (h 0).val + (h 1).val + (h 2).val = m)

private theorem validProf_card_le (m : Nat) : (validProfFinset m).card ≤ (m + 1) ^ 2 := by
  have h := Finset.card_le_card_of_injOn (s := validProfFinset m) (t := Finset.univ)
    (fun h : Fin 3 → Fin (m + 1) => (h 0, h 1))
    (fun _ _ => Finset.mem_univ _)
    (fun h1 hh1 h2 hh2 heq => by
      have hh1' : (h1 0).val + (h1 1).val + (h1 2).val = m :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hh1)).2
      have hh2' : (h2 0).val + (h2 1).val + (h2 2).val = m :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hh2)).2
      have h0 : h1 0 = h2 0 := congrArg Prod.fst heq
      have h1_ : h1 1 = h2 1 := congrArg Prod.snd heq
      have h2_ : h1 2 = h2 2 := Fin.ext (by
        have ha := congrArg Fin.val h0
        have hb := congrArg Fin.val h1_
        omega)
      funext i; fin_cases i <;> assumption)
  simpa [Fintype.card_fin, sq] using h

private theorem validProf_choose_sum_le (m : Nat) :
    ((validProfFinset m).toList.map (fun h => m.choose (h (minCol (fun i => (h i).val))).val)).sum ≤
      9 * (m + 1) * (let k := m / 3
        if k = 0 then 1 else
          (Finset.range k).sum (fun j => m.choose j) +
          (if m % 3 = 0 then (m - 1).choose (k - 1)
           else if m % 3 = 1 then (m - 1).choose k else m.choose k)) := by
  let f : (Fin 3 → Fin (m + 1)) → Nat := fun h => m.choose (h (minCol (fun i => (h i).val))).val
  have hsum_list : ((validProfFinset m).toList.map f).sum = ∑ h ∈ validProfFinset m, f h := by
    rw [← List.sum_toFinset f (Finset.nodup_toList (validProfFinset m))]
    congr 1; ext x; simp
  rw [hsum_list]
  let k := m / 3
  let φ : (Fin 3 → Fin (m + 1)) → Fin 3 × Fin (k + 1) × Fin (m + 1) := fun h =>
    let c := minCol (fun i => (h i).val)
    (c, ⟨(h c).val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩, h (c + 1))
  have hinj : Set.InjOn φ ↑(validProfFinset m) := by
    intro h1 hh1 h2 hh2 heq
    simp only [Finset.mem_coe, validProfFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hh1 hh2
    have hc : minCol (fun i => (h1 i).val) = minCol (fun i => (h2 i).val) := congrArg Prod.fst heq
    set c := minCol (fun i => (h1 i).val)
    have hle1 : (h1 c).val ≤ k := minCol_le_div_three (h := fun i => (h1 i).val) hh1
    have hle2 : (h2 c).val ≤ k := by
      have := minCol_le_div_three (h := fun i => (h2 i).val) hh2
      rw [← hc] at this; exact this
    have hcval : (h1 c).val % (k + 1) = (h2 c).val % (k + 1) := by
      have h21 := congrArg (fun p : Fin 3 × Fin (k + 1) × Fin (m + 1) => p.2.1.val) heq
      simpa [φ, c, hc] using h21
    have h_c : h1 c = h2 c := by
      apply Fin.ext
      rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle1), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle2)] at hcval
      exact hcval
    have h_c1 : h1 (c + 1) = h2 (c + 1) := by
      have h22 := congrArg (fun p : Fin 3 × Fin (k + 1) × Fin (m + 1) => p.2.2) heq
      dsimp only [φ] at h22
      rw [← hc] at h22
      exact h22
    have h_c2 : h1 (c + 2) = h2 (c + 2) := by
      apply Fin.ext
      have hs1 : (h1 c).val + (h1 (c + 1)).val + (h1 (c + 2)).val = m :=
        (fin3_sum_rot (fun i => (h1 i).val) c).trans hh1
      have hs2 : (h2 c).val + (h2 (c + 1)).val + (h2 (c + 2)).val = m :=
        (fin3_sum_rot (fun i => (h2 i).val) c).trans hh2
      have ha := congrArg Fin.val h_c
      have hb := congrArg Fin.val h_c1
      omega
    funext i
    rcases fin3_eq_cases c i with rfl | rfl | rfl
    · exact h_c
    · exact h_c1
    · exact h_c2
  let g : Fin 3 × Fin (k + 1) × Fin (m + 1) → Nat := fun p => m.choose p.2.1.val
  have heq_f : ∀ h ∈ validProfFinset m, f h = g (φ h) := fun h hh => by
    simp only [validProfFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    have hle : (h (minCol (fun i => (h i).val))).val ≤ k := minCol_le_div_three (h := fun i => (h i).val) hh
    simp only [f, g, φ, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)]
  have hsum_eq : ∑ h ∈ validProfFinset m, f h = ∑ h ∈ validProfFinset m, g (φ h) :=
    Finset.sum_congr rfl heq_f
  rw [hsum_eq, ← Finset.sum_image hinj]
  have hle_univ : ∑ p ∈ (validProfFinset m).image φ, g p ≤
      ∑ p : Fin 3 × Fin (k + 1) × Fin (m + 1), g p :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hprod : ∑ p : Fin 3 × Fin (k + 1) × Fin (m + 1), g p =
      3 * (m + 1) * (Finset.range (k + 1)).sum (fun j => m.choose j) := by
    rw [Fintype.sum_prod_type]
    simp only [g, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => m.choose j) (k + 1)]
    ring
  have hB := choose_sum_le_three_mul_B m
  calc ∑ p ∈ (validProfFinset m).image φ, g p
      ≤ 3 * (m + 1) * (Finset.range (k + 1)).sum (fun j => m.choose j) := hle_univ.trans_eq hprod
    _ ≤ 3 * (m + 1) * (3 * _) := Nat.mul_le_mul_left _ hB
    _ = 9 * (m + 1) * _ := by ring

private noncomputable def buildOutTable {n : Nat} (m : Nat) (inputs : Nat) (gs : List Gate) (wFalse : Nat)
    (U : Finset (Fin n)) (pairTbl : Fin 3 → Finset (Fin n) → List (List Nat)) :
    List (Fin 3 → Fin (m + 1)) → List Gate × ((Fin 3 → Fin (m + 1)) → List Nat)
  | [] => (gs, fun _ => List.replicate (2 * m + 1) wFalse)
  | h :: hs =>
    let c := minCol (fun i => (h i).val)
    let subs := (U.powersetCard (h c).val).toList
    let nums := subs.map (fun S => (pairTbl c S).getD (h (c + 1)).val (List.replicate (2 * m + 1) wFalse))
    let r1 := emitSumList inputs (2 * m + 1) gs wFalse nums
    let r2 := buildOutTable m inputs r1.1 wFalse U pairTbl hs
    (r2.1, fun h' => if h' = h then r1.2 else r2.2 h')

private theorem buildOutTable_spec {n m t M : Nat}
    (pins : Fin t ↪ Fin n) (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M)
    {gs : List Gate} {wFalse : Nat}
    {pairTbl : Fin 3 → Finset (Fin n) → List (List Nat)}
    (hs : List (Fin 3 → Fin (m + 1)))
    (hUm : (UOf n t pins).card = m)
    (hhs : ∀ h ∈ hs, (h 0).val + (h 1).val + (h 2).val = m)
    (hg : GoodGates (M + t + t + 2) gs)
    (hwf : wFalse < M + t + t + 2 + gs.length)
    (htbl_ws : ∀ c S, S ⊆ UOf n t pins → S.card ≤ m / 3 →
      (pairTbl c S).length = (UOf n t pins \ S).card + 1 ∧
      ∀ v ∈ pairTbl c S, v.length = 2 * m + 1 ∧ ∀ w ∈ v, w < M + t + t + 2 + gs.length) :
    let inputs := M + t + t + 2
    let U := UOf n t pins
    let res := buildOutTable m inputs gs wFalse U pairTbl hs
    Extends gs res.1 ∧
    res.1.length ≤ gs.length + 9 * (2 * m + 1) * (hs.map (fun h => m.choose (h (minCol (fun i => (h i).val))).val)).sum ∧
    GoodGates inputs res.1 ∧
    (∀ h, (res.2 h).length = 2 * m + 1 ∧ ∀ w ∈ res.2 h, w < inputs + res.1.length) ∧
    ∀ (x : Fin M → Bool) (q : Fin t → Fin 3),
      let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
        List.ofFn (fun i => decide (q i = 1)) ++ [false, true]
      let ok := fun f : Fin n → Fin 3 =>
        (∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
        ∀ i, f (pins i) = q i
      wireVal word gs wFalse = false →
      (∀ c S s, S ⊆ U → S.card ≤ m / 3 → s ≤ (U \ S).card →
        decodeNum word gs ((pairTbl c S).getD s []) =
          letI : ∀ p : Prop, Decidable p := Classical.propDecidable
          (Finset.univ.filter (fun f : Fin n → Fin 3 =>
            ok f ∧ U.filter (fun v => f v = c) = S ∧
            (U.filter (fun v => f v = c + 1)).card = s)).card) →
      ∀ h,
        (h ∈ hs →
          decodeNum word res.1 (res.2 h) =
            letI : ∀ p : Prop, Decidable p := Classical.propDecidable
            (Finset.univ.filter (fun f : Fin n → Fin 3 =>
              ok f ∧ ∀ i : Fin 3, (U.filter (fun v => f v = i)).card = (h i).val)).card) ∧
        (h ∉ hs → res.2 h = List.replicate (2 * m + 1) wFalse) := by
  intro inputs U res
  induction hs generalizing gs with
  | nil =>
    dsimp only [res, buildOutTable]
    refine ⟨Extends_refl gs, le_rfl, hg, fun _ => ?_, fun x q hwf_v _ h => ?_⟩
    · simp only [List.length_replicate, true_and]
      intro w hw; simp only [List.mem_replicate] at hw; rcases hw with ⟨_, rfl⟩; exact hwf
    · exact ⟨fun hh => by simp at hh, fun _ => rfl⟩
  | cons h tl ih =>
    dsimp only [res]
    simp only [buildOutTable]
    have hh_sum := hhs h (List.mem_cons_self ..)
    set c := minCol (fun i => (h i).val)
    have hck : (h c).val ≤ m / 3 := minCol_le_div_three (h := fun i => (h i).val) hh_sum
    set subs := (U.powersetCard (h c).val).toList
    set nums := subs.map (fun S => (pairTbl c S).getD (h (c + 1)).val (List.replicate (2 * m + 1) wFalse))
    have hnums_ws : ∀ num ∈ nums, num.length = 2 * m + 1 ∧ ∀ w ∈ num, w < inputs + gs.length := by
      intro num hnum
      simp only [nums, List.mem_map, subs, Finset.mem_toList, Finset.mem_powersetCard] at hnum
      rcases hnum with ⟨S, ⟨hSU, hSc⟩, rfl⟩
      have hSc_k : S.card ≤ m / 3 := by omega
      have htbl := htbl_ws c S hSU hSc_k
      have hcardR : (UOf n t pins \ S).card = m - S.card := by
        rw [Finset.card_sdiff_of_subset hSU, hUm]
      have hc1_le : (h (c + 1)).val ≤ (UOf n t pins \ S).card := by
        have hs_c : (h c).val + (h (c + 1)).val + (h (c + 2)).val = m :=
          (fin3_sum_rot (fun i => (h i).val) c).trans hh_sum
        omega
      have hlt : (h (c + 1)).val < (pairTbl c S).length := by rw [htbl.1]; omega
      have hmem : (pairTbl c S).getD (h (c + 1)).val (List.replicate (2 * m + 1) wFalse) ∈ pairTbl c S := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      exact htbl.2 _ hmem
    have h1 := emitSumList_spec (bits := 2 * m + 1) hg hwf hnums_ws
    rcases h1 with ⟨he1, hl1, hg1, hlen1, hws1, hv1⟩
    set r1 := emitSumList inputs (2 * m + 1) gs wFalse nums
    have he1_len : gs.length ≤ r1.1.length := Extends_len he1
    have hih := ih (gs := r1.1) (fun h' hh' => hhs h' (List.mem_cons_of_mem _ hh')) hg1 (by omega)
      (fun c' S' hSU' hSk' => ⟨(htbl_ws c' S' hSU' hSk').1, fun v hv =>
        ⟨((htbl_ws c' S' hSU' hSk').2 v hv).1, fun w hw => by
          have := ((htbl_ws c' S' hSU' hSk').2 v hv).2 w hw; omega⟩⟩)
    rcases hih with ⟨he2, hl2, hg2, hws2, hv2⟩
    set r2 := buildOutTable m inputs r1.1 wFalse U pairTbl tl
    refine ⟨Extends_trans he1 he2, ?_, hg2, ?_, ?_⟩
    · have hsubs_len : subs.length = m.choose (h c).val := by
        dsimp only [subs, U]
        rw [Finset.length_toList, Finset.card_powersetCard, hUm]
      have hnums_len : nums.length = m.choose (h c).val := by
        simp [nums, hsubs_len]
      calc r2.1.length ≤ r1.1.length + 9 * (2 * m + 1) * (tl.map (fun h' => m.choose (h' (minCol (fun i => (h' i).val))).val)).sum := hl2
        _ = gs.length + 9 * (2 * m + 1) * m.choose (h c).val +
              9 * (2 * m + 1) * (tl.map (fun h' => m.choose (h' (minCol (fun i => (h' i).val))).val)).sum := by
            rw [hl1, hnums_len]
        _ = gs.length + 9 * (2 * m + 1) * ((h :: tl).map (fun h' => m.choose (h' (minCol (fun i => (h' i).val))).val)).sum := by
            simp only [List.map_cons, List.sum_cons, c]; ring
    · intro h'
      by_cases heqh : h' = h
      · simp only [heqh, ↓reduceIte]
        exact ⟨hlen1, fun w hw => by have := hws1 w hw; have := Extends_len he2; omega⟩
      · simp only [heqh, ↓reduceIte]
        exact hws2 h'
    · intro x q
      try dsimp only
      let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
        List.ofFn (fun i => decide (q i = 1)) ++ [false, true]
      let ok := fun f : Fin n → Fin 3 =>
        (∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
        ∀ i, f (pins i) = q i
      intro hwf_v htbl_v h'
      have hword_len : word.length = inputs := (word_props pins port x q).1
      by_cases heqh : h' = h
      · subst heqh
        simp only [↓reduceIte]
        refine ⟨fun _ => ?_, fun hnot => absurd (List.mem_cons_self ..) hnot⟩
        have hc1_le_m : (h' (c + 1)).val ≤ m - (h' c).val := by
          have hs_c : (h' c).val + (h' (c + 1)).val + (h' (c + 2)).val = m :=
            (fin3_sum_rot (fun i => (h' i).val) c).trans hh_sum
          omega
        have hc1_le_sdiff : ∀ S : Finset (Fin n), S ⊆ UOf n t pins → S.card = (h' c).val →
            (h' (c + 1)).val ≤ (UOf n t pins \ S).card := fun S hSU hSc => by
          have hcardR : (UOf n t pins \ S).card = m - S.card := by
            rw [Finset.card_sdiff_of_subset hSU, hUm]
          omega
        rw [decodeNum_extends he2 (fun w hw => by rw [hword_len]; exact hws1 w hw),
            hv1 word hword_len hwf_v]
        letI : ∀ p : Prop, Decidable p := Classical.propDecidable
        let sol := Finset.univ.filter (fun f : Fin n → Fin 3 =>
          ok f ∧ ∀ i : Fin 3, (U.filter (fun v => f v = i)).card = (h' i).val)
        have hfib : sol.card = ∑ S ∈ U.powersetCard (h' c).val,
            (sol.filter (fun f => U.filter (fun v => f v = c) = S)).card := by
          apply Finset.card_eq_sum_card_fiberwise
          intro f hf
          have hmem := (Finset.mem_filter.mp hf).2.2 c
          exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hmem⟩
        have hsol_lt : sol.card < 2 ^ (2 * m + 1) := by
          have hinj_U : Set.InjOn (fun f : Fin n → Fin 3 => fun v : U => f v.1) ↑sol := by
            intro f1 hf1 f2 hf2 heqU
            have hok1 := (Finset.mem_filter.mp hf1).2.1
            have hok2 := (Finset.mem_filter.mp hf2).2.1
            funext v
            by_cases hvU : v ∈ U
            · exact congrFun heqU ⟨v, hvU⟩
            · simp only [U, UOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hvU
              rcases hvU with ⟨z, rfl⟩
              exact (hok1.2 z).trans (hok2.2 z).symm
          have hcard_le := Finset.card_le_card_of_injOn (fun f : Fin n → Fin 3 => fun v : U => f v.1)
            (fun _ _ => Finset.mem_univ _) hinj_U
          have hcard_U : (Finset.univ : Finset (U → Fin 3)).card = 3 ^ m := by
            simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
            dsimp only [U]
            rw [hUm]
          exact lt_of_le_of_lt (hcard_le.trans_eq hcard_U) (three_pow_lt_two_pow m)
        have hsum_eq : (nums.map (decodeNum word gs)).sum = sol.card := by
          rw [hfib]
          have hmap : nums.map (decodeNum word gs) =
              subs.map (fun S => (sol.filter (fun f => U.filter (fun v => f v = c) = S)).card) := by
            simp only [nums, List.map_map]
            apply List.map_congr_left
            intro S hS
            simp only [subs, Finset.mem_toList, Finset.mem_powersetCard] at hS
            have hSc_k : S.card ≤ m / 3 := hS.2.symm ▸ hck
            have hc1_le := hc1_le_sdiff S hS.1 hS.2
            have htbl := htbl_ws c S hS.1 hSc_k
            have hlt : (h' (c + 1)).val < (pairTbl c S).length := by
              rw [htbl.1]; exact Nat.lt_succ_of_le hc1_le
            have hgetD_eq : (pairTbl c S).getD (h' (c + 1)).val (List.replicate (2 * m + 1) wFalse) =
                (pairTbl c S).getD (h' (c + 1)).val [] := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some]
            dsimp only [Function.comp_def]
            rw [hgetD_eq, htbl_v c S (h' (c + 1)).val hS.1 hSc_k hc1_le]
            congr 1; ext f
            simp only [sol, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hfok, hfc, hfc1⟩
              refine ⟨⟨hfok, fun i => ?_⟩, hfc⟩
              have hprof := profile_eq_of_split U m hUm h' hh_sum c f
                (by rw [← hS.2]; apply congrArg Finset.card; rw [← hfc]; ext v; simp only [Finset.mem_filter])
                (by rw [← hfc1]; apply congrArg Finset.card; ext v; simp only [Finset.mem_filter]) i
              rw [← hprof]
              apply congrArg Finset.card
              ext v; simp only [Finset.mem_filter]
            · rintro ⟨⟨hfok, hprof⟩, hfc⟩
              exact ⟨hfok, hfc, hprof (c + 1)⟩
          rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList _)]
          congr 1; ext S; simp [subs]
        rw [hsum_eq, Nat.mod_eq_of_lt hsol_lt]
      · simp only [heqh, ↓reduceIte]
        have htl_res := hv2 x q
          (by rw [wireVal_extends he1 (by rw [hword_len]; exact hwf), hwf_v])
          (fun c' S' s' hSU' hSk' hs' => by
            have htbl := htbl_ws c' S' hSU' hSk'
            have hlt : s' < (pairTbl c' S').length := by rw [htbl.1]; exact Nat.lt_succ_of_le hs'
            have hmem : (pairTbl c' S').getD s' [] ∈ pairTbl c' S' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              exact List.getElem_mem hlt
            rw [decodeNum_extends he1 (fun w hw => by rw [hword_len]; exact (htbl.2 _ hmem).2 w hw)]
            exact htbl_v c' S' s' hSU' hSk' hs')
          h'
        refine ⟨fun hh => htl_res.1 (by rcases List.mem_cons.mp hh with rfl | hm; exact absurd rfl heqh; exact hm),
          fun hh => htl_res.2 (fun hm => hh (List.mem_cons_of_mem _ hm))⟩


private theorem L_pcx_670_main (n t M : ℕ) (ht : t ≤ n) (pins : Fin t ↪ Fin n)
    (port : {p : Fin n × Fin n // p.1 < p.2} ≃ Fin M) :
    let m := n - t
    let k := m / 3
    let B := if k = 0 then 1 else
      (Finset.range k).sum (fun j => m.choose j) +
      (if m % 3 = 0 then (m - 1).choose (k - 1)
       else if m % 3 = 1 then (m - 1).choose k else m.choose k)
    let I := M + t + t + 2
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧ C.output < I + C.size ∧
      (∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
        g.inputs.length ≤ 2) ∧ C.size ≤ 4096 * (n + 1) ^ 5 * B ∧
      ∃ out : (Fin 3 → Fin (m + 1)) → Fin (2 * m + 1) → Fin (I + C.size),
        letI : ∀ p : Prop, Decidable p := Classical.propDecidable
        ∀ (x : Fin M → Bool) (q : Fin t → Fin 3),
          let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
            List.ofFn (fun i => decide (q i = 1)) ++ [false, true]
          let ok := fun f : Fin n → Fin 3 =>
            (∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
            ∀ i, f (pins i) = q i
          (C.eval word = true ↔ ∃ f, ok f) ∧
          ∀ h j, ((C.wires word).getD (out h j).val false =
            (Finset.univ.filter (fun f : Fin n → Fin 3 => ok f ∧ ∀ i : Fin 3,
              (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f v = i)).card =
                (h i).val)).card.testBit j.val) := by
  intro m k B I
  have hUm : (UOf n t pins).card = m := UOf_card ht pins
  have hmn : m ≤ n := Nat.sub_le n t
  have hSh := buildShared_spec ht pins port
  rcases hSh with ⟨hlSh, hgSh, hpinSh, halSh, hvSh⟩
  set rSh := buildShared ht pins port
  have hwfSh : M + t + t < I + rSh.1.length := by simp [I]; omega
  have hwtSh : M + t + t + 1 < I + rSh.1.length := by simp [I]; omega
  have heWSh : ∀ u v, edgeWire port (M + t + t) u v < I + rSh.1.length := fun u v => by
    have := edgeWire_lt port (t := t) u v; simp [I]; omega
  have hPairs := buildAllPairs_spec (m := m) ht hmn pins port (allCSPairs (UOf n t pins) k)
    (le_of_eq hUm) hgSh hwfSh hwtSh hpinSh heWSh halSh
  rcases hPairs with ⟨heP, hlP, hgP, hwsP, hvP⟩
  set rP := buildAllPairs m I rSh.1 (M + t + t) (M + t + t + 1) rSh.2.1 (edgeWire port (M + t + t))
    rSh.2.2 (UOf n t pins) (allCSPairs (UOf n t pins) k)
  have heP_len : rSh.1.length ≤ rP.1.length := Extends_len heP
  have htbl_ws : ∀ c S, S ⊆ UOf n t pins → S.card ≤ k →
      (rP.2 c S).length = (UOf n t pins \ S).card + 1 ∧
      ∀ v ∈ rP.2 c S, v.length = 2 * m + 1 ∧ ∀ w ∈ v, w < I + rP.1.length := fun c S hSU hSk =>
    hwsP (c, S) (mem_allCSPairs_iff.mpr ⟨hSU, hSk⟩)
  set hs := (validProfFinset m).toList
  have hhs : ∀ h ∈ hs, (h 0).val + (h 1).val + (h 2).val = m := fun h hh => by
    simpa [hs, validProfFinset] using hh
  have hOut := buildOutTable_spec (wFalse := M + t + t) pins port hs hUm hhs hgP (by have := Extends_len heP; simp [I] at hwfSh; omega) htbl_ws
  rcases hOut with ⟨heOut, hlOut, hgOut, hwsOut, hvOut⟩
  set rOut := buildOutTable m I rP.1 (M + t + t) (UOf n t pins) rP.2 hs
  have heOut_len : rP.1.length ≤ rOut.1.length := Extends_len heOut
  let outWires : List Nat := hs.flatMap rOut.2
  have houtWires_lt : ∀ w ∈ outWires, w < I + rOut.1.length := fun w hw => by
    rcases List.mem_flatMap.mp hw with ⟨h, _, hw_h⟩
    exact (hwsOut h).2 w hw_h
  have hTop := emitOrList_spec (acc := M + t + t) hgOut (by omega) houtWires_lt
  rcases hTop with ⟨heTop, hlTop, hgTop, hwTop, hvTop⟩
  set rTop := emitOrList I rOut.1 (M + t + t) outWires
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨rTop.1, rTop.2⟩
  refine ⟨C, hgTop.2, hwTop, ?_, ?_, ?_⟩
  · intro g hgmem
    rcases hgTop.1 g hgmem with ⟨hop, hin⟩
    refine ⟨?_, hin⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hop
  · have hB_pos : 1 ≤ B := B_pos m
    have hCS_len : (allCSPairs (UOf n t pins) k).length ≤ 3 * (3 * B) := by
      rw [allCSPairs_length k hUm]
      exact Nat.mul_le_mul_left 3 (choose_sum_le_three_mul_B m)
    have hPairs_add : (allCSPairs (UOf n t pins) k).length * (170 * (n + 1) ^ 4) ≤ 1530 * (n + 1) ^ 4 * B := by
      calc (allCSPairs (UOf n t pins) k).length * (170 * (n + 1) ^ 4)
          ≤ (9 * B) * (170 * (n + 1) ^ 4) := Nat.mul_le_mul_right _ (by omega)
        _ = 1530 * (n + 1) ^ 4 * B := by ring
    have hOut_sum : (hs.map (fun h => m.choose (h (minCol (fun i => (h i).val))).val)).sum ≤ 9 * (m + 1) * B := by
      simpa [hs, B, k] using validProf_choose_sum_le m
    have hOut_add : 9 * (2 * m + 1) * (hs.map (fun h => m.choose (h (minCol (fun i => (h i).val))).val)).sum ≤
        162 * (n + 1) ^ 2 * B := by
      calc 9 * (2 * m + 1) * (hs.map (fun h => m.choose (h (minCol (fun i => (h i).val))).val)).sum
          ≤ 9 * (2 * (n + 1)) * (9 * (m + 1) * B) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hOut_sum
        _ = 18 * (n + 1) * (9 * (m + 1) * B) := by ring
        _ ≤ 18 * (n + 1) * (9 * (n + 1) * B) := 
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
        _ = 162 * (n + 1) ^ 2 * B := by ring
    have houtWires_len : outWires.length ≤ 2 * (n + 1) ^ 3 := by
      have hmap_len : (hs.map (fun h => (rOut.2 h).length)).sum = hs.length * (2 * m + 1) := by
        have : hs.map (fun h => (rOut.2 h).length) = List.replicate hs.length (2 * m + 1) := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2; simp [(hwsOut _).1]
        rw [List.length_flatMap] at *
        rw [this, List.sum_replicate, smul_eq_mul]
      rw [List.length_flatMap]
      calc (hs.map (fun h => (rOut.2 h).length)).sum = hs.length * (2 * m + 1) := hmap_len
        _ = (validProfFinset m).card * (2 * m + 1) := by simp [hs, Finset.length_toList]
        _ ≤ (m + 1) ^ 2 * (2 * (n + 1)) := Nat.mul_le_mul (validProf_card_le m) (by omega)
        _ ≤ (n + 1) ^ 2 * (2 * (n + 1)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
        _ = 2 * (n + 1) ^ 3 := by ring
    have hn1_pos : 1 ≤ n + 1 := by omega
    have hpow4_le_5 : (n + 1) ^ 4 ≤ (n + 1) ^ 5 * B := by
      calc (n + 1) ^ 4 = (n + 1) ^ 4 * 1 * 1 := by ring
        _ ≤ (n + 1) ^ 4 * (n + 1) * B := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn1_pos) hB_pos
        _ = (n + 1) ^ 5 * B := by ring
    have hpow2_le_5 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 * B := by
      calc (n + 1) ^ 2 = (n + 1) ^ 2 * 1 * 1 := by ring
        _ ≤ (n + 1) ^ 2 * (n + 1) ^ 3 * B := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_pos hn1_pos)) hB_pos
        _ = (n + 1) ^ 5 * B := by ring
    have hpow3_le_5 : (n + 1) ^ 3 ≤ (n + 1) ^ 5 * B := by
      calc (n + 1) ^ 3 = (n + 1) ^ 3 * 1 * 1 := by ring
        _ ≤ (n + 1) ^ 3 * (n + 1) ^ 2 * B := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_pos hn1_pos)) hB_pos
        _ = (n + 1) ^ 5 * B := by ring
    have hpow2B_le_5 : (n + 1) ^ 2 * B ≤ (n + 1) ^ 5 * B :=
      Nat.mul_le_mul_right B (by calc (n + 1) ^ 2 = (n + 1) ^ 2 * 1 := by ring
        _ ≤ (n + 1) ^ 2 * (n + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos hn1_pos)
        _ = (n + 1) ^ 5 := by ring)
    have hpow4B_le_5 : (n + 1) ^ 4 * B ≤ (n + 1) ^ 5 * B :=
      Nat.mul_le_mul_right B (by calc (n + 1) ^ 4 = (n + 1) ^ 4 * 1 := by ring
        _ ≤ (n + 1) ^ 4 * (n + 1) := Nat.mul_le_mul_left _ hn1_pos
        _ = (n + 1) ^ 5 := by ring)
    change rTop.1.length ≤ 4096 * (n + 1) ^ 5 * B
    have h20 : 20 * (n + 1) ^ 2 ≤ 20 * ((n + 1) ^ 5 * B) := Nat.mul_le_mul_left 20 hpow2_le_5
    have h1530 : 1530 * (n + 1) ^ 4 * B ≤ 1530 * ((n + 1) ^ 5 * B) := by
      calc 1530 * (n + 1) ^ 4 * B = 1530 * ((n + 1) ^ 4 * B) := by ring
        _ ≤ 1530 * ((n + 1) ^ 5 * B) := Nat.mul_le_mul_left 1530 hpow4B_le_5
    have h162 : 162 * (n + 1) ^ 2 * B ≤ 162 * ((n + 1) ^ 5 * B) := by
      calc 162 * (n + 1) ^ 2 * B = 162 * ((n + 1) ^ 2 * B) := by ring
        _ ≤ 162 * ((n + 1) ^ 5 * B) := Nat.mul_le_mul_left 162 hpow2B_le_5
    have h2_3 : 2 * (n + 1) ^ 3 ≤ 2 * ((n + 1) ^ 5 * B) := Nat.mul_le_mul_left 2 hpow3_le_5
    calc rTop.1.length = rOut.1.length + outWires.length := hlTop
      _ ≤ rP.1.length + 9 * (2 * m + 1) * (hs.map (fun h => m.choose (h (minCol (fun i => (h i).val))).val)).sum +
            outWires.length := Nat.add_le_add_right hlOut _
      _ ≤ rSh.1.length + (allCSPairs (UOf n t pins) k).length * (170 * (n + 1) ^ 4) +
            162 * (n + 1) ^ 2 * B + 2 * (n + 1) ^ 3 :=
          Nat.add_le_add (Nat.add_le_add hlP hOut_add) houtWires_len
      _ ≤ 20 * (n + 1) ^ 2 + 1530 * (n + 1) ^ 4 * B + 162 * (n + 1) ^ 2 * B + 2 * (n + 1) ^ 3 := by
          omega
      _ ≤ 20 * ((n + 1) ^ 5 * B) + 1530 * ((n + 1) ^ 5 * B) + 162 * ((n + 1) ^ 5 * B) + 2 * ((n + 1) ^ 5 * B) := by
          omega
      _ = 1714 * ((n + 1) ^ 5 * B) := by ring
      _ ≤ 4096 * (n + 1) ^ 5 * B := by
          calc 1714 * ((n + 1) ^ 5 * B) ≤ 4096 * ((n + 1) ^ 5 * B) := Nat.mul_le_mul_right _ (by omega)
            _ = 4096 * (n + 1) ^ 5 * B := by ring
  · have he_all := Extends_trans heP (Extends_trans heOut heTop)
    have heOutTop := Extends_trans heOut heTop
    have hout_w : ∀ h (j : Fin (2 * m + 1)), (rOut.2 h).getD j.val 0 < I + rTop.1.length := fun h j => by
      have hj_lt : j.val < (rOut.2 h).length := by rw [(hwsOut h).1]; exact j.isLt
      have hmem : (rOut.2 h).getD j.val 0 ∈ rOut.2 h := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        exact List.getElem_mem hj_lt
      have hlt1 := (hwsOut h).2 _ hmem
      have := Extends_len heTop
      omega
    have hwf_lt0 : M + t + t < I + ([] : List Gate).length := by simp [I]
    have hwt_lt0 : M + t + t + 1 < I + ([] : List Gate).length := by simp [I]
    refine ⟨fun h j => ⟨(rOut.2 h).getD j.val 0, hout_w h j⟩, ?_⟩
    intro x q
    try dsimp only
    let d0 : List Bool := List.ofFn (fun i => decide (q i = 0))
    let d1 : List Bool := List.ofFn (fun i => decide (q i = 1))
    let word0 := List.ofFn x ++ d0 ++ d1 ++ [false, true]
    have hwp := word_props pins port x q
    have hword_len0 : word0.length = M + t + t + 2 := hwp.1
    have hwf_w0 : wireVal word0 [] (M + t + t) = false := hwp.2.1
    have hwt_w0 : wireVal word0 [] (M + t + t + 1) = true := hwp.2.2.1
    have heW_w0 : ∀ u v, wireVal word0 [] (edgeWire port (M + t + t) u v) = edgeB port x u v := hwp.2.2.2.2.2
    have hsh := hvSh x q
    have hpin_sh0 : wireVal word0 rSh.1 rSh.2.1 = true ↔
        ∀ z1 z2 : Fin t, z1 < z2 → edgeB port x (pins z1) (pins z2) = true → q z1 ≠ q z2 := hsh.1
    have hal_sh0 : ∀ v c, wireVal word0 rSh.1 (rSh.2.2 v c) = allowPinB pins port x q v c := hsh.2
    have he_nil : Extends [] rSh.1 := ⟨rSh.1, by simp⟩
    have hwf_sh0 : wireVal word0 rSh.1 (M + t + t) = false := by
      rw [wireVal_extends he_nil (by rw [hword_len0]; exact hwf_lt0), hwf_w0]
    have hwt_sh0 : wireVal word0 rSh.1 (M + t + t + 1) = true := by
      rw [wireVal_extends he_nil (by rw [hword_len0]; exact hwt_lt0), hwt_w0]
    have heW_sh0 : ∀ u v, wireVal word0 rSh.1 (edgeWire port (M + t + t) u v) = edgeB port x u v := fun u v => by
      rw [wireVal_extends he_nil (by rw [hword_len0]; exact edgeWire_lt port (t := t) u v), heW_w0 u v]
    have htbl_val0 : ∀ c S s, S ⊆ UOf n t pins → S.card ≤ k → s ≤ (UOf n t pins \ S).card →
        decodeNum word0 rP.1 ((rP.2 c S).getD s []) =
          letI : ∀ p : Prop, Decidable p := Classical.propDecidable
          (Finset.univ.filter (fun f : Fin n → Fin 3 =>
            ((∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
              ∀ i, f (pins i) = q i) ∧ (UOf n t pins).filter (fun v => f v = c) = S ∧
            ((UOf n t pins).filter (fun v => f v = c + 1)).card = s)).card :=
      fun c S s hSU hSk hs_le =>
        hvP x q hwf_sh0 hwt_sh0 hpin_sh0 heW_sh0 hal_sh0 c S
          (mem_allCSPairs_iff.mpr ⟨hSU, hSk⟩) hSU s hs_le
    have hwf_P0 : wireVal word0 rP.1 (M + t + t) = false := by
      rw [wireVal_extends heP (by rw [hword_len0]; exact hwfSh), hwf_sh0]
    have hout_res0 := hvOut x q hwf_P0 htbl_val0
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let d0' : List Bool := List.ofFn (fun i => decide (q i = 0))
    let d1' : List Bool := List.ofFn (fun i => decide (q i = 1))
    let word := List.ofFn x ++ d0' ++ d1' ++ [false, true]
    let ok := fun f : Fin n → Fin 3 =>
      (∀ e : {p : Fin n × Fin n // p.1 < p.2}, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
      ∀ i, f (pins i) = q i
    have hd0 : d0 = d0' := by
      dsimp only [d0, d0']; congr 1; funext i; by_cases hq : q i = 0 <;> simp [hq]
    have hd1 : d1 = d1' := by
      dsimp only [d1, d1']; congr 1; funext i; by_cases hq : q i = 1 <;> simp [hq]
    have hword_eq : word0 = word := by dsimp only [word0, word]; rw [hd0, hd1]
    have hword_len : word.length = M + t + t + 2 := hword_eq ▸ hword_len0
    have hwf_sh : wireVal word rSh.1 (M + t + t) = false := hword_eq ▸ hwf_sh0
    have hU_filt : ∀ (f : Fin n → Fin 3) (i : Fin 3),
        (UOf n t pins).filter (fun v => f v = i) =
          Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f v = i) := fun f i => by
      ext v; simp [UOf]
    have hout_res : ∀ h,
        (h ∈ hs →
          decodeNum word rOut.1 (rOut.2 h) =
            (Finset.univ.filter (fun f : Fin n → Fin 3 =>
              ok f ∧ ∀ i : Fin 3, ((UOf n t pins).filter (fun v => f v = i)).card = (h i).val)).card) ∧
        (h ∉ hs → rOut.2 h = List.replicate (2 * m + 1) (M + t + t)) := fun h => by
      have h0 := hout_res0 h
      constructor
      · intro hh
        rw [← hword_eq, h0.1 hh]
      · exact h0.2
    have hout_eq : ∀ h (j : Fin (2 * m + 1)),
        (C.wires word).getD ((rOut.2 h).getD j.val 0) false =
          (Finset.univ.filter (fun f : Fin n → Fin 3 => ok f ∧ ∀ i : Fin 3,
            (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f v = i)).card = (h i).val)).card.testBit j.val := by
      intro h j
      have hj_lt : j.val < (rOut.2 h).length := by rw [(hwsOut h).1]; exact j.isLt
      have hmem : (rOut.2 h).getD j.val 0 ∈ rOut.2 h := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        exact List.getElem_mem hj_lt
      change wireVal word rTop.1 ((rOut.2 h).getD j.val 0) = _
      rw [wireVal_extends heTop (by rw [hword_len]; exact (hwsOut h).2 _ hmem)]
      have htb := decodeNum_testBit word rOut.1 (rOut.2 h) j.val
      rw [if_pos hj_lt] at htb
      rw [← htb]
      by_cases hh : h ∈ hs
      · rw [(hout_res h).1 hh]
        refine congrArg (fun n0 => n0.testBit j.val) (congrArg Finset.card (Finset.ext fun f => ?_))
        simp only [Finset.mem_filter, hU_filt]
      · have hsum_ne : (h 0).val + (h 1).val + (h 2).val ≠ m := by
          intro hsm
          exact hh (by simpa [hs, validProfFinset] using hsm)
        rw [(hout_res h).2 hh, decodeNum_replicate_false (by rw [wireVal_extends (Extends_trans heP heOut) (by rw [hword_len]; exact hwfSh), hwf_sh]) (2 * m + 1)]
        have hempty : (Finset.univ.filter (fun f : Fin n → Fin 3 => ok f ∧ ∀ i : Fin 3,
            (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f v = i)).card = (h i).val)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro f _ ⟨_, hprof⟩
          have hfib : (UOf n t pins).card = ∑ i : Fin 3, ((UOf n t pins).filter (fun v => f v = i)).card :=
            Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
          rw [hUm, Fin.sum_univ_three] at hfib
          have h0 := hprof 0
          have h1 := hprof 1
          have h2 := hprof 2
          have hf0 : (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f v = 0)) = (UOf n t pins).filter (fun v => f v = 0) := by
            ext v; simp [UOf]
          have hf1 : (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f v = 1)) = (UOf n t pins).filter (fun v => f v = 1) := by
            ext v; simp [UOf]
          have hf2 : (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f v = 2)) = (UOf n t pins).filter (fun v => f v = 2) := by
            ext v; simp [UOf]
          rw [hf0] at h0; rw [hf1] at h1; rw [hf2] at h2
          exact hsum_ne (by rw [← h0, ← h1, ← h2, hfib])
        rw [hempty, Finset.card_empty]
    refine ⟨?_, hout_eq⟩
    change wireVal word rTop.1 rTop.2 = true ↔ ∃ f, ok f
    have hwf_out : wireVal word rOut.1 (M + t + t) = false := by
      rw [wireVal_extends (Extends_trans heP heOut) (by rw [hword_len]; exact hwfSh), hwf_sh]
    rw [hvTop word hword_len, hwf_out, Bool.false_or, List.any_eq_true]
    constructor
    · rintro ⟨w, hw, hwt⟩
      rcases List.mem_flatMap.mp hw with ⟨h, hh, hwh⟩
      rcases List.mem_iff_getElem.mp hwh with ⟨j, hj, rfl⟩
      have hj_m : j < 2 * m + 1 := by rw [(hwsOut h).1] at hj; exact hj
      have hj_get : (rOut.2 h)[j]'hj = (rOut.2 h).getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hcw := hout_eq h ⟨j, hj_m⟩
      change wireVal word rTop.1 ((rOut.2 h).getD j 0) = _ at hcw
      rw [← hj_get,
          wireVal_extends heTop (by rw [hword_len]; exact (hwsOut h).2 _ (List.getElem_mem hj)),
          hwt] at hcw
      have hne0 : (Finset.univ.filter (fun f : Fin n → Fin 3 => ok f ∧ ∀ i : Fin 3,
          (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f v = i)).card = (h i).val)).card ≠ 0 := by
        intro hz
        rw [hz, Nat.zero_testBit] at hcw
        exact Bool.noConfusion hcw.symm
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      exact ⟨f, (Finset.mem_filter.mp hf).2.1⟩
    · rintro ⟨f, hfok⟩
      let prof : Fin 3 → Fin (m + 1) := fun i =>
        ⟨((UOf n t pins).filter (fun v => f v = i)).card,
          Nat.lt_succ_of_le (by rw [← hUm]; exact Finset.card_filter_le _ _)⟩
      have hfib : (UOf n t pins).card = ∑ i : Fin 3, ((UOf n t pins).filter (fun v => f v = i)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      rw [hUm, Fin.sum_univ_three] at hfib
      have hprof_mem : prof ∈ hs := by
        simp only [hs, Finset.mem_toList, validProfFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hfib.symm
      have hf_in : f ∈ Finset.univ.filter (fun f' : Fin n → Fin 3 => ok f' ∧ ∀ i : Fin 3,
          (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f' v = i)).card = (prof i).val) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfok, fun i => ?_⟩
        dsimp only [prof]; rw [← hU_filt]
      have hpos : (Finset.univ.filter (fun f' : Fin n → Fin 3 => ok f' ∧ ∀ i : Fin 3,
          (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f' v = i)).card = (prof i).val)).card ≠ 0 :=
        Nat.ne_of_gt (Finset.card_pos.mpr ⟨f, hf_in⟩)
      obtain ⟨j, hj⟩ := exists_testBit_true hpos
      have hcard_lt : (Finset.univ.filter (fun f' : Fin n → Fin 3 => ok f' ∧ ∀ i : Fin 3,
          (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f' v = i)).card = (prof i).val)).card <
          2 ^ (2 * m + 1) := by
        have hinj_U : Set.InjOn (fun f' : Fin n → Fin 3 => fun v : UOf n t pins => f' v.1)
            ↑(Finset.univ.filter (fun f' : Fin n → Fin 3 => ok f' ∧ ∀ i : Fin 3,
              (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f' v = i)).card = (prof i).val)) := by
          intro f1 hf1 f2 hf2 heqU
          have h1 := (Finset.mem_filter.mp hf1).2.1
          have h2 := (Finset.mem_filter.mp hf2).2.1
          funext v
          by_cases hvU : v ∈ UOf n t pins
          · exact congrFun heqU ⟨v, hvU⟩
          · simp only [UOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hvU
            rcases hvU with ⟨z, rfl⟩
            exact (h1.2 z).trans (h2.2 z).symm
        have hcle := Finset.card_le_card_of_injOn (fun f' : Fin n → Fin 3 => fun v : UOf n t pins => f' v.1)
          (fun _ _ => Finset.mem_univ _) hinj_U
        have hcu : (Finset.univ : Finset (UOf n t pins → Fin 3)).card = 3 ^ m := by
          simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
          rw [hUm]
        exact lt_of_le_of_lt (hcle.trans_eq hcu) (three_pow_lt_two_pow m)
      have hj_lt : j < 2 * m + 1 := by
        by_contra hge
        have hle : 2 * m + 1 ≤ j := Nat.le_of_not_lt hge
        have hf_ := testBit_false_of_ge hcard_lt hle
        rw [hf_] at hj; exact Bool.noConfusion hj
      have hj_len : j < (rOut.2 prof).length := by rw [(hwsOut prof).1]; exact hj_lt
      have hcw := hout_eq prof ⟨j, hj_lt⟩
      change wireVal word rTop.1 ((rOut.2 prof).getD j 0) = _ at hcw
      rw [wireVal_extends heTop (by rw [hword_len]; exact (hwsOut prof).2 _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len, Option.getD_some]
          exact List.getElem_mem hj_len))] at hcw
      refine ⟨(rOut.2 prof).getD j 0, List.mem_flatMap.mpr ⟨prof, hprof_mem, ?_⟩, hcw.trans hj⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len, Option.getD_some]
      exact List.getElem_mem hj_len



end PEqualNP.Outside.L_pcx_670

theorem PEqualNP.Outside.L_pcx_670 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n t : ℕ, t ≤ n → ∀ pins : Fin t ↪ Fin n,
  let m := n-t
  let k := m/3
  let B := if k = 0 then 1 else
    (Finset.range k).sum (fun j => m.choose j) +
    (if m % 3 = 0 then (m-1).choose (k-1)
     else if m % 3 = 1 then (m-1).choose k else m.choose k)
  let E := {p : Fin n × Fin n // p.1 < p.2}
  let M := Fintype.card E
  let I := M + t + t + 2
  ∀ port : E ≃ Fin M, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧ C.output < I+C.size ∧
    (∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
      g.inputs.length ≤ 2) ∧ C.size ≤ 4096*(n+1)^5*B ∧
    ∃ out : (Fin 3 → Fin (m+1)) → Fin (2*m+1) → Fin (I+C.size),
      ∀ (x : Fin M → Bool) (q : Fin t → Fin 3),
        let word := List.ofFn x ++ List.ofFn (fun i => decide (q i = 0)) ++
          List.ofFn (fun i => decide (q i = 1)) ++ [false,true]
        let ok := fun f : Fin n → Fin 3 =>
          (∀ e : E, x (port e) = true → f e.val.1 ≠ f e.val.2) ∧
          ∀ i, f (pins i) = q i
        (C.eval word = true ↔ ∃ f, ok f) ∧
        ∀ h j, ((C.wires word).getD (out h j).val false =
          (Finset.univ.filter (fun f : Fin n → Fin 3 => ok f ∧ ∀ i : Fin 3,
            (Finset.univ.filter (fun v => (∀ z, pins z ≠ v) ∧ f v = i)).card =
              (h i).val)).card.testBit j.val)) := by
  intro n t ht pins m k B E M I port
  simpa [m, k, B, E, M, I] using PEqualNP.Outside.L_pcx_670.L_pcx_670_main n t M ht pins port
