import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1655_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def rawInput (d a : Nat) : List Bool :=
  List.ofFn (fun j : Fin d => a.testBit j.val) ++ [false, true]

def isLegalC (d : Nat) (C : Circuit) : Prop :=
  FanInTwo C ∧ ReadsBack (d + 2) C

noncomputable def priceOf (d m : Nat) (f : Fin m → Bool) : Nat :=
  sInf {v : Nat | ∃ C : Circuit, isLegalC d C ∧ C.size = v ∧
    ∃ i : Fin (d + 2 + C.size), ∀ a : Fin m, (C.wires (rawInput d a.val)).getD i.val false = f a}

def guardedOf (b k : Nat) (h : Fin (2 ^ b) → Bool) (a : Fin k) : Bool :=
  (a.val.testBit b && a.val.testBit (b + 1)) &&
    h ⟨a.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩

def evalFold (gs : List Gate) (init : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) init

def wireVal (d : Nat) (gs : List Gate) (a w : Nat) : Bool :=
  (Circuit.wires ⟨gs, 0⟩ (rawInput d a)).getD w false

theorem evalFold_length (gs : List Gate) (init : List Bool) :
    (evalFold gs init).length = init.length + gs.length := by
  induction gs generalizing init with
  | nil => simp [evalFold]
  | cons g tl ih =>
    simp only [evalFold, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

theorem evalFold_append (gs1 gs2 : List Gate) (init : List Bool) :
    evalFold (gs1 ++ gs2) init = evalFold gs2 (evalFold gs1 init) := by
  simp [evalFold, List.foldl_append]

theorem evalFold_getD_lt (gs : List Gate) (init : List Bool) (i : Nat) (hi : i < init.length) :
    (evalFold gs init).getD i false = init.getD i false := by
  induction gs generalizing init with
  | nil => simp [evalFold]
  | cons g tl ih =>
    simp only [evalFold, List.foldl_cons] at ih ⊢
    have hi' : i < (init ++ [g.op.eval (g.inputs.map fun k => init.getD k false)]).length := by
      simp
      omega
    rw [ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wireVal_eq_circuit (d : Nat) (C : Circuit) (a w : Nat) :
    (C.wires (rawInput d a)).getD w false = wireVal d C.gates a w := rfl

theorem wireVal_input (d : Nat) (gs : List Gate) (a w : Nat) (hw : w < d) :
    wireVal d gs a w = a.testBit w := by
  unfold wireVal Circuit.wires
  change (evalFold gs (rawInput d a)).getD w false = a.testBit w
  have hlen : w < (rawInput d a).length := by
    simp [rawInput]
    omega
  rw [evalFold_getD_lt gs (rawInput d a) w hlen]
  have hw' : w < (List.ofFn (fun j : Fin d => a.testBit j.val)).length := by simp [hw]
  simp only [rawInput, List.getD_eq_getElem?_getD, List.getElem?_append_left hw', List.getElem?_ofFn]
  simp [hw]

theorem wireVal_false (d : Nat) (gs : List Gate) (a : Nat) :
    wireVal d gs a d = false := by
  unfold wireVal Circuit.wires
  change (evalFold gs (rawInput d a)).getD d false = false
  have hlen : d < (rawInput d a).length := by simp [rawInput]
  rw [evalFold_getD_lt gs (rawInput d a) d hlen]
  simp [rawInput, List.getD_eq_getElem?_getD]

theorem wireVal_true (d : Nat) (gs : List Gate) (a : Nat) :
    wireVal d gs a (d + 1) = true := by
  unfold wireVal Circuit.wires
  change (evalFold gs (rawInput d a)).getD (d + 1) false = true
  have hlen : d + 1 < (rawInput d a).length := by simp [rawInput]
  rw [evalFold_getD_lt gs (rawInput d a) (d + 1) hlen]
  simp [rawInput, List.getD_eq_getElem?_getD]

theorem wireVal_append_left (d : Nat) (gs1 gs2 : List Gate) (a w : Nat)
    (hw : w < d + 2 + gs1.length) :
    wireVal d (gs1 ++ gs2) a w = wireVal d gs1 a w := by
  unfold wireVal Circuit.wires
  change (evalFold (gs1 ++ gs2) (rawInput d a)).getD w false =
    (evalFold gs1 (rawInput d a)).getD w false
  rw [evalFold_append]
  have hlen : w < (evalFold gs1 (rawInput d a)).length := by
    rw [evalFold_length]
    simp [rawInput]
    omega
  exact evalFold_getD_lt gs2 (evalFold gs1 (rawInput d a)) w hlen

theorem gateAt_eq_getElem (C : Circuit) (j : Nat) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  unfold gateAt
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hj]
  rfl

theorem wireVal_gate (d : Nat) (gs : List Gate) (hR : ReadsBack (d + 2) ⟨gs, 0⟩)
    (a j : Nat) (hj : j < gs.length) :
    wireVal d gs a (d + 2 + j) = (gs[j]).op.eval ((gs[j]).inputs.map (wireVal d gs a)) := by
  have hsplit : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    have h1 := List.take_append_drop j gs
    have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    simp at h1 ⊢
  set w0 := evalFold (gs.take j) (rawInput d a)
  have hw0len : w0.length = d + 2 + j := by
    rw [evalFold_length]
    have htake : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
    simp [rawInput, htake]
  set g := gs[j]
  set w1 := evalFold [g] w0
  have hw1eq : w1 = w0 ++ [g.op.eval (g.inputs.map fun i => w0.getD i false)] := by
    simp [w1, evalFold]
  have hw1len : d + 2 + j < w1.length := by rw [hw1eq]; simp [hw0len]
  have hall : evalFold gs (rawInput d a) = evalFold (gs.drop (j + 1)) w1 := by
    conv_lhs => rw [hsplit]
    rw [evalFold_append, evalFold_append]
  have hlt_eq : ∀ i < d + 2 + j, wireVal d gs a i = w0.getD i false := by
    intro i hi
    unfold wireVal Circuit.wires
    change (evalFold gs (rawInput d a)).getD i false = w0.getD i false
    rw [hall, evalFold_getD_lt _ _ i (by omega), hw1eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < w0.length)]
  have hj_eq : wireVal d gs a (d + 2 + j) = g.op.eval (g.inputs.map fun i => w0.getD i false) := by
    unfold wireVal Circuit.wires
    change (evalFold gs (rawInput d a)).getD (d + 2 + j) false = _
    rw [hall, evalFold_getD_lt _ _ (d + 2 + j) hw1len, hw1eq]
    have hle : w0.length ≤ d + 2 + j := by omega
    have hsub : d + 2 + j - w0.length = 0 := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hsub]
  rw [hj_eq]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < d + 2 + j := by
    have hr := hR j hj i
    rw [gateAt_eq_getElem ⟨gs, 0⟩ j hj] at hr
    exact hr hi
  exact (hlt_eq i hilt).symm

theorem wireVal_snoc_last (d : Nat) (gs : List Gate) (g : Gate)
    (hg : ∀ i ∈ g.inputs, i < d + 2 + gs.length) (a : Nat) :
    wireVal d (gs ++ [g]) a (d + 2 + gs.length) = g.op.eval (g.inputs.map (wireVal d gs a)) := by
  unfold wireVal Circuit.wires
  change (evalFold (gs ++ [g]) (rawInput d a)).getD (d + 2 + gs.length) false = _
  rw [evalFold_append]
  set w0 := evalFold gs (rawInput d a)
  have hw0len : w0.length = d + 2 + gs.length := by
    rw [evalFold_length]
    simp [rawInput]
  simp only [evalFold, List.foldl_cons, List.foldl_nil]
  have hle : w0.length ≤ d + 2 + gs.length := by omega
  have hsub : d + 2 + gs.length - w0.length = 0 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hsub,
    List.getElem?_cons_zero, Option.getD_some]
  congr 1

def Good (d : Nat) (gs : List Gate) : Prop :=
  isLegalC d ⟨gs, 0⟩

def Extends (d : Nat) (gs1 gs2 : List Gate) : Prop :=
  Good d gs2 ∧ ∃ rest : List Gate, gs2 = gs1 ++ rest

theorem extends_refl (d : Nat) (gs : List Gate) (h : Good d gs) : Extends d gs gs :=
  ⟨h, [], by simp⟩

theorem extends_trans {d : Nat} {gs1 gs2 gs3 : List Gate}
    (h12 : Extends d gs1 gs2) (h23 : Extends d gs2 gs3) : Extends d gs1 gs3 := by
  rcases h12 with ⟨_, r1, rfl⟩
  rcases h23 with ⟨hg3, r2, rfl⟩
  exact ⟨hg3, r1 ++ r2, by simp [List.append_assoc]⟩

theorem extends_length_le {d : Nat} {gs1 gs2 : List Gate} (h : Extends d gs1 gs2) :
    gs1.length ≤ gs2.length := by
  rcases h with ⟨_, rest, rfl⟩
  simp

theorem extends_eval {d : Nat} {gs1 gs2 : List Gate} (h : Extends d gs1 gs2)
    (a w : Nat) (hw : w < d + 2 + gs1.length) :
    wireVal d gs2 a w = wireVal d gs1 a w := by
  rcases h with ⟨_, rest, rfl⟩
  exact wireVal_append_left d gs1 rest a w hw

theorem good_nil (d : Nat) : Good d [] := by
  refine ⟨?_, ?_⟩
  · intro g hg; cases hg
  · intro j hj; simp at hj

theorem good_append_batch (d : Nat) (gs rest : List Gate) (hg : Good d gs)
    (hfan : ∀ g ∈ rest, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (hrb : ∀ k < rest.length, ∀ i ∈ (rest.getD k ⟨.or, []⟩).inputs, i < d + 2 + gs.length + k) :
    Good d (gs ++ rest) := by
  refine ⟨?_, ?_⟩
  · intro g hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hg.1 g h1
    · rcases hfan g h2 with ⟨hop, hlen⟩
      exact ⟨by simpa using hop, hlen⟩
  · intro j hj i hi
    simp only [List.length_append] at hj
    by_cases hj1 : j < gs.length
    · have hge : gateAt ⟨gs ++ rest, 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        unfold gateAt
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj1]
      rw [hge] at hi
      exact hg.2 j hj1 i hi
    · have hk : j - gs.length < rest.length := by omega
      have hge : gateAt ⟨gs ++ rest, 0⟩ j = rest.getD (j - gs.length) ⟨.or, []⟩ := by
        unfold gateAt
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj1)]
      rw [hge] at hi
      have := hrb (j - gs.length) hk i hi
      omega

theorem good_snoc (d : Nat) (gs : List Gate) (g : Gate) (hg : Good d gs)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (hlen : g.inputs.length ≤ 2)
    (hrb : ∀ i ∈ g.inputs, i < d + 2 + gs.length) :
    Good d (gs ++ [g]) := by
  apply good_append_batch d gs [g] hg
  · intro g' hg'
    have heq : g' = g := List.mem_singleton.mp hg'
    subst heq
    exact ⟨hop, hlen⟩
  · intro k hk i hi
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [List.getD_cons_zero] at hi
    have := hrb i hi
    omega

theorem testBit_add_two_pow_of_lt {x m k : Nat} (hx : x < 2 ^ m) :
    (x + 2 ^ m).testBit k = if k = m then true else x.testBit k := by
  by_cases hkm : k = m
  · subst hkm
    rw [if_pos rfl, Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hx]
    simp
  · rw [if_neg hkm]
    by_cases hlt : k < m
    · have hdvd : 2 ^ k ∣ 2 ^ m := Nat.pow_dvd_pow 2 (Nat.le_of_lt hlt)
      have hq : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
      have heven : 2 ∣ 2 ^ (m - k) := by
        have hm1 : 1 ≤ m - k := by omega
        exact dvd_pow_self 2 (by omega)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      rw [hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
      rcases heven with ⟨q, hq2⟩
      rw [hq2, Nat.add_mul_mod_self_left]
    · have hgt : m < k := by omega
      have h1 : x < 2 ^ k := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : x + 2 ^ m < 2 ^ k := by
        have hpow : 2 ^ m + 2 ^ m ≤ 2 ^ k := by
          have : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_succ] at this
          omega
        omega
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

theorem testBit_pack3 {b x : Nat} (hx : x < 2 ^ b) (u v : Bool) :
    let a := x + (if u then 2 ^ b else 0) + (if v then 2 ^ (b + 1) else 0)
    a < 2 ^ (b + 2) ∧
    a % 2 ^ b = x ∧
    (∀ j < b, a.testBit j = x.testBit j) ∧
    a.testBit b = u ∧
    a.testBit (b + 1) = v ∧
    a.testBit (b + 2) = false := by
  intro a
  have h2b1 : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
  have h2b2 : 2 ^ (b + 2) = 2 ^ (b + 1) + 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
  have ha1_lt : x + (if u then 2 ^ b else 0) < 2 ^ (b + 1) := by
    cases u <;> simp <;> omega
  have ha_lt : a < 2 ^ (b + 2) := by
    dsimp only [a]
    cases v <;> simp <;> omega
  have hmod : a % 2 ^ b = x := by
    dsimp only [a]
    have hmul : (if u then 2 ^ b else 0) + (if v then 2 ^ (b + 1) else 0) =
        2 ^ b * ((if u then 1 else 0) + (if v then 2 else 0)) := by
      cases u <;> cases v <;> simp [h2b1] <;> ring
    rw [Nat.add_assoc, hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hbit : ∀ k : Nat, a.testBit k =
      if k = b + 1 then v else if k = b then u else x.testBit k := by
    intro k
    dsimp only [a]
    cases v
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hk1 : k = b + 1
      · subst hk1
        rw [if_pos rfl, Nat.testBit_lt_two_pow ha1_lt]
      · rw [if_neg hk1]
        cases u
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases hk0 : k = b
          · subst hk0; rw [if_pos rfl, Nat.testBit_lt_two_pow hx]
          · rw [if_neg hk0]
        · simp only [↓reduceIte]
          exact testBit_add_two_pow_of_lt hx
    · simp only [↓reduceIte]
      rw [testBit_add_two_pow_of_lt ha1_lt]
      by_cases hk1 : k = b + 1
      · simp [hk1]
      · simp only [hk1, ↓reduceIte]
        cases u
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases hk0 : k = b
          · subst hk0; rw [if_pos rfl, Nat.testBit_lt_two_pow hx]
          · rw [if_neg hk0]
        · simp only [↓reduceIte]
          exact testBit_add_two_pow_of_lt hx
  refine ⟨ha_lt, hmod, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hbit j]
    have h1 : j ≠ b + 1 := by omega
    have h2 : j ≠ b := by omega
    simp [h1, h2]
  · rw [hbit b]
    have h1 : b ≠ b + 1 := by omega
    simp [h1]
  · rw [hbit (b + 1)]
    simp
  · rw [Nat.testBit_lt_two_pow ha_lt]

theorem guarded_injective (b k : Nat) (hk : 2 ^ (b + 2) < k) :
    Function.Injective (guardedOf b k) := by
  intro h1 h2 heq
  funext x
  have hpack := testBit_pack3 x.isLt true true
  set aval := x.val + 2 ^ b + 2 ^ (b + 1)
  have halt : aval < k := lt_trans (by simpa [aval] using hpack.1) hk
  have h := congrFun heq ⟨aval, halt⟩
  simp only [guardedOf] at h
  have hmod : aval % 2 ^ b = x.val := by simpa [aval] using hpack.2.1
  have hb0 : aval.testBit b = true := by simpa [aval] using hpack.2.2.2.1
  have hb1 : aval.testBit (b + 1) = true := by simpa [aval] using hpack.2.2.2.2.1
  simp only [hb0, hb1, Bool.and_self, Bool.true_and] at h
  have hfin : (⟨aval % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ : Fin (2 ^ b)) = x := by
    ext; exact hmod
  rwa [hfin] at h

def remapGate (f : Nat → Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map f⟩

def operandsOf (g : Gate) : List Nat :=
  match g.op with
  | GateOp.not => g.inputs.take 1
  | _ => g.inputs

theorem gate_eval_eq_of_operands {g : Gate} (hF : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {v1 v2 : Nat → Bool} (h : ∀ i ∈ operandsOf g, v1 i = v2 i) :
    g.op.eval (g.inputs.map v1) = g.op.eval (g.inputs.map v2) := by
  rcases hF with hop | hop | hop
  · rw [hop]
    simp only [GateOp.eval]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact h i (by simpa [operandsOf, hop] using hi)
  · rw [hop]
    simp only [GateOp.eval]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact h i (by simpa [operandsOf, hop] using hi)
  · rw [hop]
    cases hins : g.inputs with
    | nil => simp [GateOp.eval]
    | cons a tl =>
      simp only [List.map_cons, GateOp.eval, List.headD_cons]
      have ha : a ∈ operandsOf g := by simp [operandsOf, hop, hins]
      rw [h a ha]

def dropWire (d : Nat) (c : Bool) (w : Nat) : Nat :=
  if w < d then w else if w = d then (if c then d + 1 else d) else w - 1

theorem dropWire_lt (d : Nat) (c : Bool) (j w : Nat) (hw : w < d + 3 + j) :
    dropWire d c w < d + 2 + j := by
  unfold dropWire
  split_ifs <;> omega

theorem pin_high_bit_circuit (d k : Nat) (hk : 2 ^ d < k) (C : Circuit) (hL : isLegalC (d + 1) C)
    (out : Fin (d + 3 + C.size)) :
    ∃ (C' : Circuit) (out' : Fin (d + 2 + C'.size)),
      isLegalC d C' ∧ C'.size = C.size ∧
      ∀ a : Fin (2 ^ d),
        (C'.wires (rawInput d a.val)).getD out'.val false =
          (C.wires (rawInput (d + 1) a.val)).getD out.val false := by
  let f : Nat → Nat := dropWire d false
  let C' : Circuit := ⟨C.gates.map (remapGate f), 0⟩
  have hsz : C'.size = C.size := by simp [C', Circuit.size]
  have hL' : isLegalC d C' := by
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
      have h0 := hL.1 g0 hg0
      exact ⟨h0.1, by simp [remapGate, h0.2]⟩
    · intro j hj i hi
      have hj' : j < C.gates.length := by simpa [C'] using hj
      rw [gateAt_eq_getElem C' j hj] at hi
      simp only [C', List.getElem_map, remapGate, List.mem_map] at hi
      rcases hi with ⟨i0, hi0, rfl⟩
      have hi0lt : i0 < d + 3 + j := by
        have hr := hL.2 j hj' i0
        rw [gateAt_eq_getElem C j hj'] at hr
        exact hr hi0
      exact dropWire_lt d false j i0 hi0lt
  have heval : ∀ (a : Fin (2 ^ d)) (w : Nat), w < d + 3 + C.size →
      wireVal d C'.gates a.val (f w) = wireVal (d + 1) C.gates a.val w := by
    intro a w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases h1 : w < d
      · have hfw : f w = w := by simp [f, dropWire, h1]
        rw [hfw, wireVal_input d _ a.val w h1, wireVal_input (d + 1) _ a.val w (by omega)]
      · by_cases h2 : w = d
        · rw [h2]
          have hfd : f d = d := by simp [f, dropWire]
          rw [hfd, wireVal_false, wireVal_input (d + 1) _ a.val d (by omega),
              Nat.testBit_lt_two_pow a.isLt]
        · by_cases h3 : w = d + 1
          · rw [h3]
            have hf1 : f (d + 1) = d := by
              have hne1 : ¬ d + 1 < d := by omega
              have hne2 : d + 1 ≠ d := by omega
              simp [f, dropWire, hne1, hne2]
            rw [hf1, wireVal_false, wireVal_false]
          · by_cases h4 : w = d + 2
            · rw [h4]
              have hf2 : f (d + 2) = d + 1 := by
                have hne1 : ¬ d + 2 < d := by omega
                have hne2 : d + 2 ≠ d := by omega
                simp [f, dropWire, hne1, hne2]
              rw [hf2, wireVal_true, wireVal_true]
            · set j := w - (d + 3)
              have hj : j < C.gates.length := by simp [Circuit.size] at hw; omega
              have hweq : w = d + 3 + j := by omega
              have hfw : f w = d + 2 + j := by
                have hne1 : ¬ w < d := by omega
                have hne2 : w ≠ d := by omega
                simp [f, dropWire, hne1, hne2]
                omega
              have hj' : j < C'.gates.length := by simp [C', hj]
              rw [hfw, hweq, wireVal_gate d C'.gates hL'.2 a.val j hj',
                  wireVal_gate (d + 1) C.gates hL.2 a.val j hj]
              simp only [C', List.getElem_map, remapGate, List.map_map]
              congr 1
              apply List.map_congr_left
              intro i hi
              have hilt : i < d + 3 + j := by
                have hr := hL.2 j hj i
                rw [gateAt_eq_getElem C j hj] at hr
                exact hr hi
              exact ih i (by omega) (by simp [Circuit.size]; omega)
  refine ⟨C', ⟨f out.val, by rw [hsz]; exact dropWire_lt d false C.size out.val out.isLt⟩,
    hL', hsz, fun a => heval a out.val out.isLt⟩

theorem pin_last_var_saves_one (d : Nat) (c : Bool) (C : Circuit) (hL : isLegalC (d + 1) C)
    (out : Fin (d + 3 + C.size))
    (hdep : ∃ x : Fin (2 ^ d),
      (C.wires (rawInput (d + 1) x.val)).getD out.val false ≠
      (C.wires (rawInput (d + 1) (x.val + 2 ^ d))).getD out.val false)
    (hnonconst : ∃ x1 x2 : Fin (2 ^ d),
      (C.wires (rawInput (d + 1) (x1.val + if c then 2 ^ d else 0))).getD out.val false ≠
      (C.wires (rawInput (d + 1) (x2.val + if c then 2 ^ d else 0))).getD out.val false) :
    ∃ (C' : Circuit) (out' : Fin (d + 2 + C'.size)),
      isLegalC d C' ∧ C'.size + 1 ≤ C.size ∧
      ∀ x : Fin (2 ^ d),
        (C'.wires (rawInput d x.val)).getD out'.val false =
          (C.wires (rawInput (d + 1) (x.val + if c then 2 ^ d else 0))).getD out.val false := by
  have hreaders : ∃ j0, ∃ hj0 : j0 < C.gates.length, d ∈ operandsOf (C.gates[j0]'hj0) := by
    by_contra hnone
    push Not at hnone
    have hno_dep : ∀ (x : Fin (2 ^ d)) (w : Nat), w < d + 3 + C.size → w ≠ d →
        wireVal (d + 1) C.gates x.val w = wireVal (d + 1) C.gates (x.val + 2 ^ d) w := by
      intro x w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hw hwne
        by_cases h1 : w < d
        · rw [wireVal_input (d + 1) _ x.val w (by omega),
              wireVal_input (d + 1) _ (x.val + 2 ^ d) w (by omega),
              testBit_add_two_pow_of_lt x.isLt]
          have hne : w ≠ d := by omega
          simp [hne]
        · by_cases h2 : w = d + 1
          · rw [h2, wireVal_false, wireVal_false]
          · by_cases h3 : w = d + 2
            · rw [h3, wireVal_true, wireVal_true]
            · set j := w - (d + 3)
              have hj : j < C.gates.length := by simp [Circuit.size] at hw; omega
              have hweq : w = d + 3 + j := by omega
              rw [hweq, wireVal_gate (d + 1) C.gates hL.2 x.val j hj,
                  wireVal_gate (d + 1) C.gates hL.2 (x.val + 2 ^ d) j hj]
              have hft : (C.gates[j]).op = .and ∨ (C.gates[j]).op = .or ∨ (C.gates[j]).op = .not := by
                simpa using (hL.1 C.gates[j] (List.getElem_mem hj)).1
              apply gate_eval_eq_of_operands hft
              intro i hi
              have hine : i ≠ d := fun heq => hnone j hj (heq ▸ hi)
              have himem : i ∈ (C.gates[j]).inputs := by
                unfold operandsOf at hi
                cases hop : (C.gates[j]).op <;> simp [hop] at hi
                · exact hi
                · exact hi
                · exact List.mem_of_mem_take hi
                · exact hi
                · exact hi
              have hilt : i < d + 3 + j := by
                have hr := hL.2 j hj i
                rw [gateAt_eq_getElem C j hj] at hr
                exact hr himem
              exact ih i (by omega) (by simp [Circuit.size]; omega) hine
    have hout_eq_d : out.val = d := by
      by_contra hne
      rcases hdep with ⟨x, hx⟩
      exact hx (hno_dep x out.val out.isLt hne)
    rcases hnonconst with ⟨x1, x2, hne⟩
    apply hne
    change wireVal (d + 1) C.gates (x1.val + if c then 2 ^ d else 0) out.val =
      wireVal (d + 1) C.gates (x2.val + if c then 2 ^ d else 0) out.val
    rw [hout_eq_d, wireVal_input (d + 1) _ _ d (by omega),
        wireVal_input (d + 1) _ _ d (by omega)]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [Nat.testBit_lt_two_pow x1.isLt, Nat.testBit_lt_two_pow x2.isLt]
    · simp only [↓reduceIte]
      rw [testBit_add_two_pow_of_lt x1.isLt, testBit_add_two_pow_of_lt x2.isLt]
      simp
  rcases hreaders with ⟨j0, hj0, hd_in⟩
  set g0 := C.gates[j0]
  have hg0_ft := hL.1 g0 (List.getElem_mem hj0)
  have hg0_op : g0.op = .and ∨ g0.op = .or ∨ g0.op = .not := by simpa using hg0_ft.1
  have hg0_len : g0.inputs.length ≤ 2 := hg0_ft.2
  have hg0_rb : ∀ i ∈ g0.inputs, i < d + 3 + j0 := by
    intro i hi
    have hr := hL.2 j0 hj0 i
    rw [gateAt_eq_getElem C j0 hj0] at hr
    exact hr hi
  have hrepl_ex : ∃ repl : Nat, repl < d + 2 + j0 ∧
      ∀ (x : Fin (2 ^ d)) (vC : Nat → Bool) (vNew : Nat → Bool),
        (∀ w < d + 3 + j0, vNew (dropWire d c w) = vC w) →
        vC d = c → vNew d = false → vNew (d + 1) = true →
        vNew repl = g0.op.eval (g0.inputs.map vC) := by
    rcases hg0_op with hop | hop | hop
    · have hdin : d ∈ g0.inputs := by simpa [operandsOf, hop] using hd_in
      cases hins : g0.inputs with
      | nil => simp [hins] at hdin
      | cons a tl =>
        cases tl with
        | nil =>
          have had : a = d := by simp [hins] at hdin; exact hdin.symm
          refine ⟨if c then d + 1 else d, by split_ifs <;> omega, fun x vC vNew _ hvd hvf hvt => ?_⟩
          rw [hop, had]
          cases c <;> simp [GateOp.eval, hvd, hvf, hvt]
        | cons b tl2 =>
          cases tl2 with
          | nil =>
            have hab : d = a ∨ d = b := by simpa [hins] using hdin
            have ha_lt : a < d + 3 + j0 := hg0_rb a (by simp [hins])
            have hb_lt : b < d + 3 + j0 := hg0_rb b (by simp [hins])
            rcases hab with rfl | rfl
            · cases c
              · refine ⟨d, by omega, fun x vC vNew _ hvd hvf _ => ?_⟩
                rw [hop]
                simp [GateOp.eval, hvd, hvf]
              · refine ⟨dropWire d true b, dropWire_lt d true j0 b hb_lt, fun x vC vNew hagr hvd _ _ => ?_⟩
                rw [hop, hagr b hb_lt]
                simp [GateOp.eval, hvd]
            · cases c
              · refine ⟨d, by omega, fun x vC vNew _ hvd hvf _ => ?_⟩
                rw [hop]
                simp [GateOp.eval, hvd, hvf]
              · refine ⟨dropWire d true a, dropWire_lt d true j0 a ha_lt, fun x vC vNew hagr hvd _ _ => ?_⟩
                rw [hop, hagr a ha_lt]
                simp [GateOp.eval, hvd]
          | cons _ _ => simp [hins] at hg0_len
    · have hdin : d ∈ g0.inputs := by simpa [operandsOf, hop] using hd_in
      cases hins : g0.inputs with
      | nil => simp [hins] at hdin
      | cons a tl =>
        cases tl with
        | nil =>
          have had : a = d := by simp [hins] at hdin; exact hdin.symm
          refine ⟨if c then d + 1 else d, by split_ifs <;> omega, fun x vC vNew _ hvd hvf hvt => ?_⟩
          rw [hop, had]
          cases c <;> simp [GateOp.eval, hvd, hvf, hvt]
        | cons b tl2 =>
          cases tl2 with
          | nil =>
            have hab : d = a ∨ d = b := by simpa [hins] using hdin
            have ha_lt : a < d + 3 + j0 := hg0_rb a (by simp [hins])
            have hb_lt : b < d + 3 + j0 := hg0_rb b (by simp [hins])
            rcases hab with rfl | rfl
            · cases c
              · refine ⟨dropWire d false b, dropWire_lt d false j0 b hb_lt, fun x vC vNew hagr hvd _ _ => ?_⟩
                rw [hop, hagr b hb_lt]
                simp [GateOp.eval, hvd]
              · refine ⟨d + 1, by omega, fun x vC vNew _ hvd _ hvt => ?_⟩
                rw [hop]
                simp [GateOp.eval, hvd, hvt]
            · cases c
              · refine ⟨dropWire d false a, dropWire_lt d false j0 a ha_lt, fun x vC vNew hagr hvd _ _ => ?_⟩
                rw [hop, hagr a ha_lt]
                simp [GateOp.eval, hvd]
              · refine ⟨d + 1, by omega, fun x vC vNew _ hvd _ hvt => ?_⟩
                rw [hop]
                simp [GateOp.eval, hvd, hvt]
          | cons _ _ => simp [hins] at hg0_len
    · have htake : d ∈ g0.inputs.take 1 := by simpa [operandsOf, hop] using hd_in
      cases hins : g0.inputs with
      | nil => simp [hins] at htake
      | cons a tl =>
        have had : a = d := by simp [hins] at htake; exact htake.symm
        refine ⟨if !c then d + 1 else d, by split_ifs <;> omega, fun x vC vNew _ hvd hvf hvt => ?_⟩
        rw [hop, had]
        cases c <;> simp [GateOp.eval, hvd, hvf, hvt]
  rcases hrepl_ex with ⟨repl, hrepl_lt, hrepl_spec⟩
  let remap : Nat → Nat := fun w =>
    if w < d + 3 + j0 then dropWire d c w
    else if w = d + 3 + j0 then repl
    else w - 2
  let gs' : List Gate := (C.gates.take j0 ++ C.gates.drop (j0 + 1)).map (remapGate remap)
  let C' : Circuit := ⟨gs', 0⟩
  have hsz' : C'.size = C.size - 1 := by
    simp only [C', gs', Circuit.size, List.length_map, List.length_append, List.length_take,
      List.length_drop]
    have : min j0 C.gates.length = j0 := Nat.min_eq_left (Nat.le_of_lt hj0)
    omega
  have hL' : isLegalC d C' := by
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases List.mem_map.mp hg with ⟨g1, hg1, rfl⟩
      have hmem : g1 ∈ C.gates := by
        rcases List.mem_append.mp hg1 with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      have h0 := hL.1 g1 hmem
      exact ⟨h0.1, by simp [remapGate, h0.2]⟩
    · intro j hj i hi
      have hjlen : j < (C.gates.take j0 ++ C.gates.drop (j0 + 1)).length := by
        simpa [C', gs'] using hj
      rw [gateAt_eq_getElem C' j hj] at hi
      simp only [C', gs', List.getElem_map, remapGate, List.mem_map] at hi
      rcases hi with ⟨i0, hi0, rfl⟩
      have htake_len : (C.gates.take j0).length = j0 := List.length_take_of_le (Nat.le_of_lt hj0)
      by_cases hlt : j < j0
      · have hg_eq : (C.gates.take j0 ++ C.gates.drop (j0 + 1))[j] = C.gates[j] := by
          rw [List.getElem_append_left (by omega : j < (C.gates.take j0).length),
              List.getElem_take]
        rw [hg_eq] at hi0
        have hi0lt : i0 < d + 3 + j := by
          have hr := hL.2 j (by omega) i0
          rw [gateAt_eq_getElem C j (by omega)] at hr
          exact hr hi0
        have hi0lt0 : i0 < d + 3 + j0 := by omega
        dsimp only [remap]
        rw [if_pos hi0lt0]
        exact dropWire_lt d c j i0 hi0lt
      · have hj1 : j + 1 < C.gates.length := by
          simp only [List.length_append, htake_len, List.length_drop] at hjlen
          omega
        have hg_eq : (C.gates.take j0 ++ C.gates.drop (j0 + 1))[j] = C.gates[j + 1] := by
          have hge : (C.gates.take j0).length ≤ j := by omega
          rw [List.getElem_append_right hge, List.getElem_drop]
          congr 1
          omega
        rw [hg_eq] at hi0
        have hi0lt : i0 < d + 3 + (j + 1) := by
          have hr := hL.2 (j + 1) hj1 i0
          rw [gateAt_eq_getElem C (j + 1) hj1] at hr
          exact hr hi0
        dsimp only [remap]
        split_ifs with h1 h2
        · have := dropWire_lt d c j0 i0 h1
          omega
        · omega
        · omega
  have heval : ∀ (x : Fin (2 ^ d)) (w : Nat), w < d + 3 + C.size →
      wireVal d C'.gates x.val (remap w) =
        wireVal (d + 1) C.gates (x.val + if c then 2 ^ d else 0) w := by
    intro x w
    set a := x.val + if c then 2 ^ d else 0
    have hbit_lt : ∀ k < d, a.testBit k = x.val.testBit k := by
      intro k hk
      dsimp only [a]
      cases c
      · simp
      · simp only [↓reduceIte, testBit_add_two_pow_of_lt x.isLt]
        have hne : k ≠ d := by omega
        simp [hne]
    have hbit_d : a.testBit d = c := by
      dsimp only [a]
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.testBit_lt_two_pow x.isLt
      · simp only [↓reduceIte, testBit_add_two_pow_of_lt x.isLt, ↓reduceIte]
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases h1 : w < d
      · have hrm : remap w = w := by simp [remap, dropWire, h1, show w < d + 3 + j0 by omega]
        rw [hrm, wireVal_input d _ x.val w h1, wireVal_input (d + 1) _ a w (by omega), hbit_lt w h1]
      · by_cases h2 : w = d
        · rw [h2]
          have hrm : remap d = if c then d + 1 else d := by
            simp [remap, dropWire, show d < d + 3 + j0 by omega]
          rw [hrm, wireVal_input (d + 1) _ a d (by omega), hbit_d]
          cases c
          · simp [wireVal_false]
          · simp [wireVal_true]
        · by_cases h3 : w = d + 1
          · rw [h3]
            have hrm : remap (d + 1) = d := by
              have ha1 : d + 1 < d + 3 + j0 := by omega
              have ha2 : ¬ d + 1 < d := by omega
              have ha3 : d + 1 ≠ d := by omega
              simp [remap, dropWire, ha1, ha2, ha3]
            rw [hrm, wireVal_false, wireVal_false]
          · by_cases h4 : w = d + 2
            · rw [h4]
              have hrm : remap (d + 2) = d + 1 := by
                have ha1 : d + 2 < d + 3 + j0 := by omega
                have ha2 : ¬ d + 2 < d := by omega
                have ha3 : d + 2 ≠ d := by omega
                simp [remap, dropWire, ha1, ha2, ha3]
              rw [hrm, wireVal_true, wireVal_true]
            · set j := w - (d + 3)
              have hj : j < C.gates.length := by simp [Circuit.size] at hw; omega
              have hweq : w = d + 3 + j := by omega
              have htake_len : (C.gates.take j0).length = j0 := List.length_take_of_le (Nat.le_of_lt hj0)
              by_cases hlt : j < j0
              · have hrm : remap w = d + 2 + j := by
                  have ha1 : w < d + 3 + j0 := by omega
                  have ha2 : ¬ w < d := by omega
                  have ha3 : w ≠ d := by omega
                  simp [remap, dropWire, ha1, ha2, ha3]
                  omega
                have hj' : j < C'.gates.length := by
                  have : C'.gates.length = C.gates.length - 1 := hsz'
                  omega
                rw [hrm, hweq, wireVal_gate d C'.gates hL'.2 x.val j hj',
                    wireVal_gate (d + 1) C.gates hL.2 a j hj]
                have hg_eq : C'.gates[j] = remapGate remap C.gates[j] := by
                  simp only [C', gs', List.getElem_map]
                  congr 1
                  rw [List.getElem_append_left (by omega : j < (C.gates.take j0).length),
                      List.getElem_take]
                rw [hg_eq]
                simp only [remapGate, List.map_map]
                congr 1
                apply List.map_congr_left
                intro i hi
                have hilt : i < d + 3 + j := by
                  have hr := hL.2 j hj i
                  rw [gateAt_eq_getElem C j hj] at hr
                  exact hr hi
                exact ih i (by omega) (by simp [Circuit.size]; omega)
              · by_cases heq0 : j = j0
                · subst heq0
                  have hrm : remap w = repl := by
                    have ha1 : ¬ w < d + 3 + j := by omega
                    simp [remap, ha1, hweq]
                  rw [hrm, hweq, wireVal_gate (d + 1) C.gates hL.2 a j hj]
                  apply hrepl_spec x (wireVal (d + 1) C.gates a) (wireVal d C'.gates x.val)
                  · intro u hu
                    have hru : remap u = dropWire d c u := by simp [remap, hu]
                    rw [← hru]
                    exact ih u (by omega) (by simp [Circuit.size]; omega)
                  · rw [wireVal_input (d + 1) _ a d (by omega), hbit_d]
                  · exact wireVal_false d C'.gates x.val
                  · exact wireVal_true d C'.gates x.val
                · have hgt : j0 < j := by omega
                  have hrm : remap w = d + 2 + (j - 1) := by
                    have ha1 : ¬ w < d + 3 + j0 := by omega
                    have ha2 : w ≠ d + 3 + j0 := by omega
                    simp [remap, ha1, ha2]
                    omega
                  have hj' : j - 1 < C'.gates.length := by
                    have : C'.gates.length = C.gates.length - 1 := hsz'
                    omega
                  rw [hrm, hweq, wireVal_gate d C'.gates hL'.2 x.val (j - 1) hj',
                      wireVal_gate (d + 1) C.gates hL.2 a j hj]
                  have hg_eq : C'.gates[j - 1] = remapGate remap C.gates[j] := by
                    simp only [C', gs', List.getElem_map]
                    congr 1
                    rw [List.getElem_append_right (by omega : (C.gates.take j0).length ≤ j - 1),
                        List.getElem_drop]
                    congr 1
                    omega
                  rw [hg_eq]
                  simp only [remapGate, List.map_map]
                  congr 1
                  apply List.map_congr_left
                  intro i hi
                  have hilt : i < d + 3 + j := by
                    have hr := hL.2 j hj i
                    rw [gateAt_eq_getElem C j hj] at hr
                    exact hr hi
                  exact ih i (by omega) (by simp [Circuit.size]; omega)
  have hout'_lt : remap out.val < d + 2 + C'.size := by
    rw [hsz']
    have hlt := out.isLt
    dsimp only [remap]
    split_ifs with h1 h2
    · have := dropWire_lt d c j0 out.val h1
      have : j0 ≤ C.size - 1 := by simp [Circuit.size]; omega
      omega
    · have : j0 ≤ C.size - 1 := by simp [Circuit.size]; omega
      omega
    · omega
  refine ⟨C', ⟨remap out.val, hout'_lt⟩, hL', by
      have hpos : 0 < C.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hj0
      omega,
    fun x => heval x out.val out.isLt⟩

def liftWire1 (b w : Nat) : Nat :=
  if w < b then w else w + 3

def liftWire2 (b s1 w : Nat) : Nat :=
  if w < b then w else if w < b + 2 then w + 3 else w + 3 + s1

theorem liftWire1_lt (b j w : Nat) (hw : w < b + 2 + j) :
    liftWire1 b w < b + 5 + j := by
  unfold liftWire1
  split_ifs <;> omega

theorem liftWire2_lt (b s1 j w : Nat) (hw : w < b + 2 + j) :
    liftWire2 b s1 w < b + 5 + s1 + j := by
  unfold liftWire2
  split_ifs <;> omega

theorem lift_single_guarded (b t k : Nat) (ht : t = b + 3)
    (h : Fin (2 ^ b) → Bool) (C0 : Circuit) (hL0 : isLegalC b C0)
    (out0 : Fin (b + 2 + C0.size))
    (hcomp : ∀ x : Fin (2 ^ b), (C0.wires (rawInput b x.val)).getD out0.val false = h x) :
    ∃ (C : Circuit) (out : Fin (t + 2 + C.size)),
      isLegalC t C ∧ C.size = C0.size + 2 ∧
      ∀ a : Fin k, (C.wires (rawInput t a.val)).getD out.val false = guardedOf b k h a := by
  subst ht
  let s := C0.size
  let gs1 : List Gate := C0.gates.map (remapGate (liftWire1 b))
  have hgs1_len : gs1.length = s := by simp [gs1, s, Circuit.size]
  have hgs1_good : Good (b + 3) gs1 := by
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
      have h0 := hL0.1 g0 hg0
      exact ⟨h0.1, by simp [remapGate, h0.2]⟩
    · intro j hj i hi
      have hj0 : j < C0.gates.length := by simpa [gs1] using hj
      rw [gateAt_eq_getElem ⟨gs1, 0⟩ j hj] at hi
      simp only [gs1, List.getElem_map, remapGate, List.mem_map] at hi
      rcases hi with ⟨i0, hi0, rfl⟩
      have hi0lt : i0 < b + 2 + j := by
        have hr := hL0.2 j hj0 i0
        rw [gateAt_eq_getElem C0 j hj0] at hr
        exact hr hi0
      have := liftWire1_lt b j i0 hi0lt
      omega
  have hgs1_eval : ∀ (a : Nat) (w : Nat), w < b + 2 + s →
      wireVal (b + 3) gs1 a (liftWire1 b w) = wireVal b C0.gates (a % 2 ^ b) w := by
    intro a w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases h1 : w < b
      · have hlw : liftWire1 b w = w := by simp [liftWire1, h1]
        rw [hlw, wireVal_input (b + 3) _ a w (by omega), wireVal_input b _ (a % 2 ^ b) w h1,
            Nat.testBit_mod_two_pow]
        simp [h1]
      · by_cases h2 : w = b
        · rw [h2]
          have hlw : liftWire1 b b = b + 3 := by simp [liftWire1]
          rw [hlw, wireVal_false, wireVal_false]
        · by_cases h3 : w = b + 1
          · rw [h3]
            have hlw : liftWire1 b (b + 1) = b + 4 := by
              have : ¬ b + 1 < b := by omega
              simp [liftWire1, this]
            rw [hlw, wireVal_true, wireVal_true]
          · set j := w - (b + 2)
            have hj : j < C0.gates.length := by simp [s, Circuit.size] at hw; omega
            have hweq : w = b + 2 + j := by omega
            have hlw : liftWire1 b w = b + 3 + 2 + j := by
              have : ¬ w < b := by omega
              simp [liftWire1, this]
              omega
            have hj1 : j < gs1.length := by simp [gs1, hj]
            rw [hlw, hweq, wireVal_gate (b + 3) gs1 hgs1_good.2 a j hj1,
                wireVal_gate b C0.gates hL0.2 (a % 2 ^ b) j hj]
            simp only [gs1, List.getElem_map, remapGate, List.map_map]
            congr 1
            apply List.map_congr_left
            intro i hi
            have hilt : i < b + 2 + j := by
              have hr := hL0.2 j hj i
              rw [gateAt_eq_getElem C0 j hj] at hr
              exact hr hi
            exact ih i (by omega) (by simp [s, Circuit.size]; omega)
  let gGuard : Gate := ⟨.and, [b, b + 1]⟩
  let gs2 : List Gate := gs1 ++ [gGuard]
  have hgs2_good : Good (b + 3) gs2 := by
    apply good_snoc (b + 3) gs1 gGuard hgs1_good (Or.inl rfl) (by simp [gGuard])
    intro i hi
    simp only [gGuard, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  let wGuard : Nat := b + 3 + 2 + s
  let wOut0 : Nat := liftWire1 b out0.val
  have hwOut0_lt : wOut0 < b + 3 + 2 + gs2.length := by
    have := liftWire1_lt b s out0.val out0.isLt
    simp only [gs2, List.length_append, List.length_cons, List.length_nil, hgs1_len]
    omega
  let gFinal : Gate := ⟨.and, [wGuard, wOut0]⟩
  let gs3 : List Gate := gs2 ++ [gFinal]
  have hgs3_good : Good (b + 3) gs3 := by
    apply good_snoc (b + 3) gs2 gFinal hgs2_good (Or.inl rfl) (by simp [gFinal])
    intro i hi
    simp only [gFinal, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp only [gs2, List.length_append, List.length_cons, List.length_nil, hgs1_len, wGuard]
      omega
    · exact hwOut0_lt
  let C : Circuit := ⟨gs3, 0⟩
  have hCsz : C.size = s + 2 := by
    simp [C, gs3, gs2, hgs1_len, Circuit.size]
  refine ⟨C, ⟨b + 3 + 2 + (s + 1), by rw [hCsz]; omega⟩, hgs3_good, hCsz, ?_⟩
  intro a
  rw [wireVal_eq_circuit]
  dsimp only
  have hidx3 : b + 3 + 2 + (s + 1) = b + 3 + 2 + gs2.length := by
    simp [gs2, hgs1_len]
  rw [hidx3]
  change wireVal (b + 3) (gs2 ++ [gFinal]) a.val (b + 3 + 2 + gs2.length) = guardedOf b k h a
  rw [wireVal_snoc_last (b + 3) gs2 gFinal (by
    intro i hi
    simp only [gFinal, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp only [gs2, List.length_append, List.length_cons, List.length_nil, hgs1_len, wGuard]; omega
    · exact hwOut0_lt)]
  simp only [gFinal, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    id_eq, Bool.and_true]
  have h1 : wireVal (b + 3) gs2 a.val wGuard = (a.val.testBit b && a.val.testBit (b + 1)) := by
    have hidx2 : wGuard = b + 3 + 2 + gs1.length := by simp [wGuard, hgs1_len]
    rw [hidx2]
    change wireVal (b + 3) (gs1 ++ [gGuard]) a.val (b + 3 + 2 + gs1.length) = _
    rw [wireVal_snoc_last (b + 3) gs1 gGuard (by
      intro i hi
      simp only [gGuard, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega)]
    simp only [gGuard, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    rw [wireVal_input (b + 3) _ a.val b (by omega),
        wireVal_input (b + 3) _ a.val (b + 1) (by omega)]
  have h2 : wireVal (b + 3) gs2 a.val wOut0 = h ⟨a.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ := by
    have hlt1 : wOut0 < b + 3 + 2 + gs1.length := by
      have := liftWire1_lt b s out0.val out0.isLt
      omega
    rw [wireVal_append_left (b + 3) gs1 [gGuard] a.val wOut0 hlt1, hgs1_eval a.val out0.val out0.isLt]
    exact hcomp ⟨a.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
  rw [h1, h2]
  rfl

theorem joint_guarded_circuit (b t k : Nat) (ht : t = b + 3)
    (h g : Fin (2 ^ b) → Bool)
    (Ch Cg : Circuit) (hLh : isLegalC b Ch) (hLg : isLegalC b Cg)
    (oh : Fin (b + 2 + Ch.size)) (og : Fin (b + 2 + Cg.size))
    (hch : ∀ x : Fin (2 ^ b), (Ch.wires (rawInput b x.val)).getD oh.val false = h x)
    (hcg : ∀ x : Fin (2 ^ b), (Cg.wires (rawInput b x.val)).getD og.val false = g x) :
    ∃ (C : Circuit), isLegalC t C ∧ C.size = Ch.size + Cg.size + 3 ∧
      ∃ (ih ig : Fin (t + 2 + C.size)), ∀ a : Fin k,
        (C.wires (rawInput t a.val)).getD ih.val false = guardedOf b k h a ∧
        (C.wires (rawInput t a.val)).getD ig.val false = guardedOf b k g a := by
  subst ht
  let sh := Ch.size
  let sg := Cg.size
  let gs1 : List Gate := Ch.gates.map (remapGate (liftWire1 b))
  let gs2 : List Gate := Cg.gates.map (remapGate (liftWire2 b sh))
  have hgs1_len : gs1.length = sh := by simp [gs1, sh, Circuit.size]
  have hgs2_len : gs2.length = sg := by simp [gs2, sg, Circuit.size]
  have hgs1_good : Good (b + 3) gs1 := by
    refine ⟨?_, ?_⟩
    · intro gr hgr
      rcases List.mem_map.mp hgr with ⟨g0, hg0, rfl⟩
      have h0 := hLh.1 g0 hg0
      exact ⟨h0.1, by simp [remapGate, h0.2]⟩
    · intro j hj i hi
      have hj0 : j < Ch.gates.length := by simpa [gs1] using hj
      rw [gateAt_eq_getElem ⟨gs1, 0⟩ j hj] at hi
      simp only [gs1, List.getElem_map, remapGate, List.mem_map] at hi
      rcases hi with ⟨i0, hi0, rfl⟩
      have hi0lt : i0 < b + 2 + j := by
        have hr := hLh.2 j hj0 i0
        rw [gateAt_eq_getElem Ch j hj0] at hr
        exact hr hi0
      have := liftWire1_lt b j i0 hi0lt
      omega
  have hgs12_good : Good (b + 3) (gs1 ++ gs2) := by
    apply good_append_batch (b + 3) gs1 gs2 hgs1_good
    · intro gr hgr
      rcases List.mem_map.mp hgr with ⟨g0, hg0, rfl⟩
      have h0 := hLg.1 g0 hg0
      exact ⟨by simpa [remapGate] using h0.1, by simp [remapGate, h0.2]⟩
    · intro j hj i hi
      have hj0 : j < Cg.gates.length := by simpa [gs2] using hj
      have hge : gs2.getD j ⟨.or, []⟩ = gs2[j] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      rw [hge] at hi
      simp only [gs2, List.getElem_map, remapGate, List.mem_map] at hi
      rcases hi with ⟨i0, hi0, rfl⟩
      have hi0lt : i0 < b + 2 + j := by
        have hr := hLg.2 j hj0 i0
        rw [gateAt_eq_getElem Cg j hj0] at hr
        exact hr hi0
      have := liftWire2_lt b sh j i0 hi0lt
      omega
  have hgs1_eval : ∀ (a w : Nat), w < b + 2 + sh →
      wireVal (b + 3) (gs1 ++ gs2) a (liftWire1 b w) = wireVal b Ch.gates (a % 2 ^ b) w := by
    intro a w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases h1 : w < b
      · have hlw : liftWire1 b w = w := by simp [liftWire1, h1]
        rw [hlw, wireVal_input (b + 3) _ a w (by omega), wireVal_input b _ (a % 2 ^ b) w h1,
            Nat.testBit_mod_two_pow]
        simp [h1]
      · by_cases h2 : w = b
        · rw [h2]
          have hlw : liftWire1 b b = b + 3 := by simp [liftWire1]
          rw [hlw, wireVal_false, wireVal_false]
        · by_cases h3 : w = b + 1
          · rw [h3]
            have hlw : liftWire1 b (b + 1) = b + 4 := by
              have : ¬ b + 1 < b := by omega
              simp [liftWire1, this]
            rw [hlw, wireVal_true, wireVal_true]
          · set j := w - (b + 2)
            have hj : j < Ch.gates.length := by simp [sh, Circuit.size] at hw; omega
            have hweq : w = b + 2 + j := by omega
            have hlw : liftWire1 b w = b + 3 + 2 + j := by
              have : ¬ w < b := by omega
              simp [liftWire1, this]
              omega
            have hj12 : j < (gs1 ++ gs2).length := by simp [hgs1_len, sh, Circuit.size]; omega
            rw [hlw, hweq, wireVal_gate (b + 3) (gs1 ++ gs2) hgs12_good.2 a j hj12,
                wireVal_gate b Ch.gates hLh.2 (a % 2 ^ b) j hj]
            have hge : (gs1 ++ gs2)[j] = remapGate (liftWire1 b) Ch.gates[j] := by
              rw [List.getElem_append_left (by simp [gs1, hj])]
              simp [gs1]
            rw [hge]
            simp only [remapGate, List.map_map]
            congr 1
            apply List.map_congr_left
            intro i hi
            have hilt : i < b + 2 + j := by
              have hr := hLh.2 j hj i
              rw [gateAt_eq_getElem Ch j hj] at hr
              exact hr hi
            exact ih i (by omega) (by simp [sh, Circuit.size]; omega)
  have hgs2_eval : ∀ (a w : Nat), w < b + 2 + sg →
      wireVal (b + 3) (gs1 ++ gs2) a (liftWire2 b sh w) = wireVal b Cg.gates (a % 2 ^ b) w := by
    intro a w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases h1 : w < b
      · have hlw : liftWire2 b sh w = w := by simp [liftWire2, h1]
        rw [hlw, wireVal_input (b + 3) _ a w (by omega), wireVal_input b _ (a % 2 ^ b) w h1,
            Nat.testBit_mod_two_pow]
        simp [h1]
      · by_cases h2 : w = b
        · rw [h2]
          have hlw : liftWire2 b sh b = b + 3 := by
            have : b < b + 2 := by omega
            simp [liftWire2, this]
          rw [hlw, wireVal_false, wireVal_false]
        · by_cases h3 : w = b + 1
          · rw [h3]
            have hlw : liftWire2 b sh (b + 1) = b + 4 := by
              have hne : ¬ b + 1 < b := by omega
              have hlt : b + 1 < b + 2 := by omega
              simp [liftWire2, hne, hlt]
            rw [hlw, wireVal_true, wireVal_true]
          · set j := w - (b + 2)
            have hj : j < Cg.gates.length := by simp [sg, Circuit.size] at hw; omega
            have hweq : w = b + 2 + j := by omega
            have hlw : liftWire2 b sh w = b + 3 + 2 + (sh + j) := by
              have hne1 : ¬ w < b := by omega
              have hne2 : ¬ w < b + 2 := by omega
              simp [liftWire2, hne1, hne2]
              omega
            have hj12 : sh + j < (gs1 ++ gs2).length := by
              simp [hgs1_len, hgs2_len, sg, Circuit.size]; omega
            rw [hlw, hweq, wireVal_gate (b + 3) (gs1 ++ gs2) hgs12_good.2 a (sh + j) hj12,
                wireVal_gate b Cg.gates hLg.2 (a % 2 ^ b) j hj]
            have hge : (gs1 ++ gs2)[sh + j] = remapGate (liftWire2 b sh) Cg.gates[j] := by
              rw [List.getElem_append_right (by omega : gs1.length ≤ sh + j)]
              have hsub : sh + j - gs1.length = j := by omega
              simp [gs2, hsub]
            rw [hge]
            simp only [remapGate, List.map_map]
            congr 1
            apply List.map_congr_left
            intro i hi
            have hilt : i < b + 2 + j := by
              have hr := hLg.2 j hj i
              rw [gateAt_eq_getElem Cg j hj] at hr
              exact hr hi
            exact ih i (by omega) (by simp [sg, Circuit.size]; omega)
  let gs12 := gs1 ++ gs2
  have hgs12_len : gs12.length = sh + sg := by simp [gs12, hgs1_len, hgs2_len]
  let gGuard : Gate := ⟨.and, [b, b + 1]⟩
  let gs3 : List Gate := gs12 ++ [gGuard]
  have hgs3_good : Good (b + 3) gs3 := by
    apply good_snoc (b + 3) gs12 gGuard hgs12_good (Or.inl rfl) (by simp [gGuard])
    intro i hi
    simp only [gGuard, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  let wGuard := b + 3 + 2 + (sh + sg)
  let wOh := liftWire1 b oh.val
  let wOg := liftWire2 b sh og.val
  have hwOh_lt : wOh < b + 3 + 2 + gs12.length := by
    have := liftWire1_lt b sh oh.val oh.isLt
    omega
  have hwOg_lt : wOg < b + 3 + 2 + gs12.length := by
    have := liftWire2_lt b sh sg og.val og.isLt
    omega
  let gOutH : Gate := ⟨.and, [wGuard, wOh]⟩
  let gs4 : List Gate := gs3 ++ [gOutH]
  have hgs4_good : Good (b + 3) gs4 := by
    apply good_snoc (b + 3) gs3 gOutH hgs3_good (Or.inl rfl) (by simp [gOutH])
    intro i hi
    simp only [gOutH, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp only [gs3, List.length_append, List.length_cons, List.length_nil, hgs12_len, wGuard]; omega
    · simp only [gs3, List.length_append, List.length_cons, List.length_nil]; omega
  let gOutG : Gate := ⟨.and, [wGuard, wOg]⟩
  let gs5 : List Gate := gs4 ++ [gOutG]
  have hgs5_good : Good (b + 3) gs5 := by
    apply good_snoc (b + 3) gs4 gOutG hgs4_good (Or.inl rfl) (by simp [gOutG])
    intro i hi
    simp only [gOutG, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · simp only [gs4, gs3, List.length_append, List.length_cons, List.length_nil, hgs12_len, wGuard]; omega
    · simp only [gs4, gs3, List.length_append, List.length_cons, List.length_nil]; omega
  let C : Circuit := ⟨gs5, 0⟩
  have hCsz : C.size = sh + sg + 3 := by
    simp [C, gs5, gs4, gs3, hgs12_len, Circuit.size]
  refine ⟨C, hgs5_good, hCsz,
    ⟨b + 3 + 2 + (sh + sg + 1), by rw [hCsz]; omega⟩,
    ⟨b + 3 + 2 + (sh + sg + 2), by rw [hCsz]; omega⟩, ?_⟩
  intro a
  have hGval : wireVal (b + 3) gs3 a.val wGuard = (a.val.testBit b && a.val.testBit (b + 1)) := by
    have hidx : wGuard = b + 3 + 2 + gs12.length := by simp [wGuard, hgs12_len]
    rw [hidx]
    change wireVal (b + 3) (gs12 ++ [gGuard]) a.val (b + 3 + 2 + gs12.length) = _
    rw [wireVal_snoc_last (b + 3) gs12 gGuard (by
      intro i hi
      simp only [gGuard, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega)]
    simp only [gGuard, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    rw [wireVal_input (b + 3) _ a.val b (by omega),
        wireVal_input (b + 3) _ a.val (b + 1) (by omega)]
  have hOhval : wireVal (b + 3) gs3 a.val wOh = h ⟨a.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ := by
    rw [wireVal_append_left (b + 3) gs12 [gGuard] a.val wOh hwOh_lt,
        hgs1_eval a.val oh.val oh.isLt]
    exact hch ⟨a.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
  have hOgval : wireVal (b + 3) gs3 a.val wOg = g ⟨a.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ := by
    rw [wireVal_append_left (b + 3) gs12 [gGuard] a.val wOg hwOg_lt,
        hgs2_eval a.val og.val og.isLt]
    exact hcg ⟨a.val % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
  constructor
  · rw [wireVal_eq_circuit]
    have hlt4 : b + 3 + 2 + (sh + sg + 1) < b + 3 + 2 + gs4.length := by
      simp [gs4, gs3, hgs12_len]
    change wireVal (b + 3) (gs4 ++ [gOutG]) a.val (b + 3 + 2 + (sh + sg + 1)) = guardedOf b k h a
    rw [wireVal_append_left (b + 3) gs4 [gOutG] a.val _ hlt4]
    have hidx4 : b + 3 + 2 + (sh + sg + 1) = b + 3 + 2 + gs3.length := by
      simp [gs3, hgs12_len]
    rw [hidx4]
    change wireVal (b + 3) (gs3 ++ [gOutH]) a.val (b + 3 + 2 + gs3.length) = _
    rw [wireVal_snoc_last (b + 3) gs3 gOutH (by
      intro i hi
      simp only [gOutH, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp only [gs3, List.length_append, List.length_cons, List.length_nil, hgs12_len, wGuard]; omega
      · simp only [gs3, List.length_append, List.length_cons, List.length_nil]; omega)]
    simp only [gOutH, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true, hGval, hOhval]
    rfl
  · rw [wireVal_eq_circuit]
    dsimp only
    have hidx5 : b + 3 + 2 + (sh + sg + 2) = b + 3 + 2 + gs4.length := by
      simp [gs4, gs3, hgs12_len]
    rw [hidx5]
    change wireVal (b + 3) (gs4 ++ [gOutG]) a.val (b + 3 + 2 + gs4.length) = guardedOf b k g a
    rw [wireVal_snoc_last (b + 3) gs4 gOutG (by
      intro i hi
      simp only [gOutG, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp only [gs4, gs3, List.length_append, List.length_cons, List.length_nil, hgs12_len, wGuard]; omega
      · simp only [gs4, gs3, List.length_append, List.length_cons, List.length_nil]; omega)]
    simp only [gOutG, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      id_eq, Bool.and_true]
    have hltG : wGuard < b + 3 + 2 + gs3.length := by
      simp [gs3, hgs12_len, wGuard]
    have hltOg : wOg < b + 3 + 2 + gs3.length := by
      simp only [gs3, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [wireVal_append_left (b + 3) gs3 [gOutH] a.val wGuard hltG,
        wireVal_append_left (b + 3) gs3 [gOutH] a.val wOg hltOg, hGval, hOgval]
    rfl

def buildNegs (b : Nat) : List Gate :=
  List.ofFn (fun j : Fin b => ⟨GateOp.not, [j.val]⟩)

theorem buildNegs_spec (b : Nat) :
    Good b (buildNegs b) ∧ (buildNegs b).length = b ∧
    ∀ (j : Fin b) (a : Nat), wireVal b (buildNegs b) a (b + 2 + j.val) = !(a.testBit j.val) := by
  have hlen : (buildNegs b).length = b := by simp [buildNegs]
  have hgood : Good b (buildNegs b) := by
    have := good_append_batch b [] (buildNegs b) (good_nil b)
      (by
        intro g hg
        simp only [buildNegs, List.mem_ofFn] at hg
        rcases hg with ⟨j, rfl⟩
        exact ⟨Or.inr (Or.inr rfl), by simp⟩)
      (by
        intro k hk i hi
        have hkb : k < b := by simpa [buildNegs] using hk
        have hge : (buildNegs b).getD k ⟨.or, []⟩ = ⟨GateOp.not, [k]⟩ := by
          simp [buildNegs, List.getD_eq_getElem?_getD, hkb]
        rw [hge] at hi
        have hik : i = k := List.mem_singleton.mp hi
        omega)
    simpa using this
  refine ⟨hgood, hlen, ?_⟩
  intro j a
  have hj : j.val < (buildNegs b).length := by rw [hlen]; exact j.isLt
  rw [wireVal_gate b (buildNegs b) hgood.2 a j.val hj]
  simp only [buildNegs, List.getElem_ofFn, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
  rw [wireVal_input b _ a j.val j.isLt]

theorem buildMinterms (b off : Nat) (gs0 : List Gate) (hext0 : Extends b (buildNegs b) gs0) :
    ∀ m : Nat, off + m ≤ b →
      ∃ (gs : List Gate) (w : Fin (2 ^ m) → Nat),
        Extends b gs0 gs ∧
        gs.length ≤ gs0.length + 2 * 2 ^ m ∧
        (∀ y : Fin (2 ^ m), w y < b + 2 + gs.length) ∧
        (∀ (y : Fin (2 ^ m)) (a : Nat),
          wireVal b gs a (w y) = decide (∀ j : Fin m, a.testBit (off + j.val) = y.val.testBit j.val)) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨gs0, fun _ => b + 1, extends_refl b gs0 hext0.1, by omega, ?_, ?_⟩
    · intro _; dsimp only; omega
    · intro y a
      rw [wireVal_true]
      symm
      simp
  | succ m ih =>
    intro hm
    rcases ih (by omega) with ⟨gs1, w1, hext1, hlen1, hw1_lt, hw1_eval⟩
    have hext_neg : Extends b (buildNegs b) gs1 := extends_trans hext0 hext1
    let litW : Bool → Nat := fun bit => if bit then off + m else b + 2 + (off + m)
    have hlit_lt : ∀ bit : Bool, litW bit < b + 2 + gs1.length := by
      intro bit
      have hblen : b ≤ gs1.length := by
        have := extends_length_le hext_neg
        rw [(buildNegs_spec b).2.1] at this
        exact this
      cases bit <;> simp [litW] <;> omega
    have hlit_eval : ∀ (bit : Bool) (a : Nat),
        wireVal b gs1 a (litW bit) = decide (a.testBit (off + m) = bit) := by
      intro bit a
      cases bit
      · simp only [litW, Bool.false_eq_true, ↓reduceIte]
        have hlt_neg : b + 2 + (off + m) < b + 2 + (buildNegs b).length := by
          rw [(buildNegs_spec b).2.1]; omega
        rw [extends_eval hext_neg a _ hlt_neg,
            (buildNegs_spec b).2.2 ⟨off + m, by omega⟩ a]
        cases a.testBit (off + m) <;> rfl
      · simp only [litW, ↓reduceIte]
        rw [wireVal_input b _ a (off + m) (by omega)]
        cases a.testBit (off + m) <;> rfl
    let layer : List Gate := List.ofFn (fun y : Fin (2 ^ (m + 1)) =>
      ⟨GateOp.and, [w1 ⟨y.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
        litW (y.val.testBit m)]⟩)
    let gs2 : List Gate := gs1 ++ layer
    have hgood2 : Good b gs2 := by
      apply good_append_batch b gs1 layer hext1.1
      · intro g hg
        simp only [layer, List.mem_ofFn] at hg
        rcases hg with ⟨y, rfl⟩
        exact ⟨Or.inl rfl, by simp⟩
      · intro k hk i hi
        have hklt : k < 2 ^ (m + 1) := by simpa [layer] using hk
        have hge : layer.getD k ⟨.or, []⟩ =
            ⟨GateOp.and, [w1 ⟨k % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
              litW (k.testBit m)]⟩ := by
          simp [layer, List.getD_eq_getElem?_getD, hklt]
        rw [hge] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · have := hw1_lt ⟨k % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩; omega
        · have := hlit_lt (k.testBit m); omega
    have hlen2 : gs2.length ≤ gs0.length + 2 * 2 ^ (m + 1) := by
      simp only [gs2, layer, List.length_append, List.length_ofFn]
      rw [Nat.pow_succ]
      omega
    refine ⟨gs2, fun y => b + 2 + gs1.length + y.val,
      extends_trans hext1 ⟨hgood2, layer, rfl⟩, hlen2, ?_, ?_⟩
    · intro y
      simp only [gs2, layer, List.length_append, List.length_ofFn]
      have := y.isLt
      omega
    · intro y a
      have hyidx : gs1.length + y.val < gs2.length := by
        simp only [gs2, layer, List.length_append, List.length_ofFn]
        have := y.isLt
        omega
      have hidx_eq : b + 2 + gs1.length + y.val = b + 2 + (gs1.length + y.val) := by omega
      dsimp only
      rw [hidx_eq, wireVal_gate b gs2 hgood2.2 a (gs1.length + y.val) hyidx]
      have hge : gs2[gs1.length + y.val] =
          ⟨GateOp.and, [w1 ⟨y.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩,
            litW (y.val.testBit m)]⟩ := by
        simp only [gs2]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        have hsub : gs1.length + y.val - gs1.length = y.val := by omega
        simp [layer, hsub]
      rw [hge]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        id_eq, Bool.and_true]
      rw [wireVal_append_left b gs1 layer a _ (hw1_lt _),
          wireVal_append_left b gs1 layer a _ (hlit_lt _),
          hw1_eval, hlit_eval]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hlo, hhi⟩ j
        by_cases hjm : j.val < m
        · have := hlo ⟨j.val, hjm⟩
          rw [Nat.testBit_mod_two_pow] at this
          simpa [hjm] using this
        · have hjeq : j.val = m := by have := j.isLt; omega
          rw [hjeq]
          exact hhi
      · intro hall
        refine ⟨fun j => ?_, hall ⟨m, by omega⟩⟩
        rw [Nat.testBit_mod_two_pow]
        simp only [j.isLt, decide_true, Bool.true_and]
        exact hall ⟨j.val, by omega⟩

theorem buildSubORs (b s : Nat) (gs0 : List Gate) (hg0 : Good b gs0)
    (colW : Fin s → Nat) (hcol_lt : ∀ m : Fin s, colW m < b + 2 + gs0.length) :
    ∀ k : Nat, ∀ hk : k ≤ s,
      ∃ (gs : List Gate) (subW : Fin (2 ^ k) → Nat),
        Extends b gs0 gs ∧
        gs.length ≤ gs0.length + 2 ^ k ∧
        (∀ mask : Fin (2 ^ k), subW mask < b + 2 + gs.length) ∧
        (∀ (mask : Fin (2 ^ k)) (a : Nat),
          wireVal b gs a (subW mask) =
            decide (∃ j : Fin k, mask.val.testBit j.val = true ∧
              wireVal b gs0 a (colW ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) = true)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨gs0, fun _ => b, extends_refl b gs0 hg0, by omega, ?_, ?_⟩
    · intro _; dsimp only; omega
    · intro mask a
      rw [wireVal_false]
      symm
      simp
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨gs1, w1, hext1, hlen1, hw1_lt, hw1_eval⟩
    let colK : Nat := colW ⟨k, by omega⟩
    have hcolK_lt : colK < b + 2 + gs1.length := by
      have := hcol_lt ⟨k, by omega⟩
      have := extends_length_le hext1
      omega
    let layer : List Gate := List.ofFn (fun u : Fin (2 ^ k) => ⟨GateOp.or, [w1 u, colK]⟩)
    let gs2 : List Gate := gs1 ++ layer
    have hgood2 : Good b gs2 := by
      apply good_append_batch b gs1 layer hext1.1
      · intro g hg
        simp only [layer, List.mem_ofFn] at hg
        rcases hg with ⟨u, rfl⟩
        exact ⟨Or.inr (Or.inl rfl), by simp⟩
      · intro j hj i hi
        have hjlt : j < 2 ^ k := by simpa [layer] using hj
        have hge : layer.getD j ⟨.or, []⟩ = ⟨GateOp.or, [w1 ⟨j, hjlt⟩, colK]⟩ := by
          simp [layer, List.getD_eq_getElem?_getD, hjlt]
        rw [hge] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · have := hw1_lt ⟨j, hjlt⟩; omega
        · omega
    have hlen2 : gs2.length ≤ gs0.length + 2 ^ (k + 1) := by
      simp only [gs2, layer, List.length_append, List.length_ofFn]
      rw [Nat.pow_succ]
      omega
    let w2 : Fin (2 ^ (k + 1)) → Nat := fun mask =>
      if h : mask.val < 2 ^ k then w1 ⟨mask.val, h⟩
      else b + 2 + gs1.length + (mask.val - 2 ^ k)
    refine ⟨gs2, w2, extends_trans hext1 ⟨hgood2, layer, rfl⟩, hlen2, ?_, ?_⟩
    · intro mask
      dsimp only [w2]
      split_ifs with h
      · have := hw1_lt ⟨mask.val, h⟩
        simp only [gs2, List.length_append]
        omega
      · simp only [gs2, layer, List.length_append, List.length_ofFn]
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        have hmlt : mask.val < 2 ^ (k + 1) := mask.isLt
        omega
    · intro mask a
      dsimp only [w2]
      by_cases hlt : mask.val < 2 ^ k
      · simp only [hlt, ↓reduceDIte]
        rw [wireVal_append_left b gs1 layer a _ (hw1_lt ⟨mask.val, hlt⟩), hw1_eval]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨j, hbit, hcol⟩
          exact ⟨⟨j.val, by omega⟩, hbit, hcol⟩
        · rintro ⟨j, hbit, hcol⟩
          by_cases hjk : j.val < k
          · exact ⟨⟨j.val, hjk⟩, hbit, hcol⟩
          · have hjeq : j.val = k := by have := j.isLt; omega
            rw [hjeq, Nat.testBit_lt_two_pow hlt] at hbit
            cases hbit
      · simp only [hlt, ↓reduceDIte]
        set u := mask.val - 2 ^ k
        have hult : u < 2 ^ k := by
          have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
          have hmlt : mask.val < 2 ^ (k + 1) := mask.isLt
          omega
        have hmask_eq : mask.val = u + 2 ^ k := by omega
        have hyidx : gs1.length + u < gs2.length := by
          simp only [gs2, layer, List.length_append, List.length_ofFn]
          omega
        have hidx_eq : b + 2 + gs1.length + u = b + 2 + (gs1.length + u) := by omega
        rw [hidx_eq, wireVal_gate b gs2 hgood2.2 a (gs1.length + u) hyidx]
        have hge : gs2[gs1.length + u] = ⟨GateOp.or, [w1 ⟨u, hult⟩, colK]⟩ := by
          simp only [gs2]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          have hsub : gs1.length + u - gs1.length = u := by omega
          simp [layer, hsub]
        rw [hge]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
          id_eq, Bool.or_false]
        rw [wireVal_append_left b gs1 layer a _ (hw1_lt ⟨u, hult⟩),
            wireVal_append_left b gs1 layer a _ hcolK_lt,
            hw1_eval, extends_eval hext1 a colK (hcol_lt ⟨k, by omega⟩)]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨j, hbit, hcol⟩ | hcolk)
          · refine ⟨⟨j.val, by omega⟩, ?_, hcol⟩
            rw [hmask_eq, testBit_add_two_pow_of_lt hult]
            have hne : j.val ≠ k := by omega
            simp [hne, hbit]
          · refine ⟨⟨k, by omega⟩, ?_, hcolk⟩
            rw [hmask_eq, testBit_add_two_pow_of_lt hult]
            simp
        · rintro ⟨j, hbit, hcol⟩
          by_cases hjk : j.val < k
          · left
            refine ⟨⟨j.val, hjk⟩, ?_, hcol⟩
            rw [hmask_eq, testBit_add_two_pow_of_lt hult] at hbit
            have hne : j.val ≠ k := by omega
            simpa [hne] using hbit
          · right
            have hjeq : j.val = k := by have := j.isLt; omega
            have hfin : (⟨j.val, by omega⟩ : Fin s) = ⟨k, by omega⟩ := by ext; exact hjeq
            rwa [hfin] at hcol

theorem buildAllBlockSubORs (b s B : Nat) (gs0 : List Gate) (hg0 : Good b gs0)
    (colW : Fin B → Fin s → Nat) (hcol_lt : ∀ p m, colW p m < b + 2 + gs0.length) :
    ∀ nB : Nat, ∀ hnB : nB ≤ B,
      ∃ (gs : List Gate) (subW : Fin nB → Fin (2 ^ s) → Nat),
        Extends b gs0 gs ∧
        gs.length ≤ gs0.length + nB * 2 ^ s ∧
        (∀ p mask, subW p mask < b + 2 + gs.length) ∧
        (∀ p mask a,
          wireVal b gs a (subW p mask) =
            decide (∃ j : Fin s, mask.val.testBit j.val = true ∧
              wireVal b gs0 a (colW ⟨p.val, lt_of_lt_of_le p.isLt hnB⟩ j) = true)) := by
  intro nB
  induction nB with
  | zero =>
    intro _
    refine ⟨gs0, fun p => Fin.elim0 p, extends_refl b gs0 hg0, by omega,
      fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
  | succ nB ih =>
    intro hnB
    rcases ih (by omega) with ⟨gs1, sub1, hext1, hlen1, hlt1, heval1⟩
    have hcol_lt1 : ∀ m : Fin s, colW ⟨nB, by omega⟩ m < b + 2 + gs1.length := by
      intro m
      have := hcol_lt ⟨nB, by omega⟩ m
      have := extends_length_le hext1
      omega
    rcases buildSubORs b s gs1 hext1.1 (colW ⟨nB, by omega⟩) hcol_lt1 s (le_refl s) with
      ⟨gs2, subLast, hext2, hlen2, hltLast, hevalLast⟩
    have hext12 : Extends b gs0 gs2 := extends_trans hext1 hext2
    let sub2 : Fin (nB + 1) → Fin (2 ^ s) → Nat := fun p mask =>
      if h : p.val < nB then sub1 ⟨p.val, h⟩ mask else subLast mask
    refine ⟨gs2, sub2, hext12, ?_, ?_, ?_⟩
    · have : (nB + 1) * 2 ^ s = nB * 2 ^ s + 2 ^ s := by rw [Nat.add_mul, one_mul]
      omega
    · intro p mask
      dsimp only [sub2]
      split_ifs with h
      · have := hlt1 ⟨p.val, h⟩ mask
        have := extends_length_le hext2
        omega
      · exact hltLast mask
    · intro p mask a
      dsimp only [sub2]
      by_cases h : p.val < nB
      · simp only [h, ↓reduceDIte]
        rw [extends_eval hext2 a _ (hlt1 ⟨p.val, h⟩ mask), heval1 ⟨p.val, h⟩ mask a]
      · simp only [h, ↓reduceDIte]
        have hp : p.val = nB := by have := p.isLt; omega
        rw [hevalLast mask a]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨j, hbit, hval⟩
          refine ⟨j, hbit, ?_⟩
          have hfin : (⟨nB, by omega⟩ : Fin B) = ⟨p.val, by omega⟩ := by ext; exact hp.symm
          rw [← hfin, ← extends_eval hext1 a _ (hcol_lt ⟨nB, by omega⟩ j)]
          exact hval
        · rintro ⟨j, hbit, hval⟩
          refine ⟨j, hbit, ?_⟩
          have hfin : (⟨nB, by omega⟩ : Fin B) = ⟨p.val, by omega⟩ := by ext; exact hp.symm
          rw [extends_eval hext1 a _ (hcol_lt ⟨nB, by omega⟩ j), hfin]
          exact hval

theorem buildOrChain (b B : Nat) (gs0 : List Gate) (hg0 : Good b gs0)
    (ws : Fin B → Nat) (hws_lt : ∀ p : Fin B, ws p < b + 2 + gs0.length) :
    ∀ nB : Nat, ∀ hnB : nB ≤ B,
      ∃ (gs : List Gate) (outW : Nat),
        Extends b gs0 gs ∧
        gs.length ≤ gs0.length + nB ∧
        outW < b + 2 + gs.length ∧
        (∀ a : Nat,
          wireVal b gs a outW =
            decide (∃ p : Fin nB, wireVal b gs0 a (ws ⟨p.val, lt_of_lt_of_le p.isLt hnB⟩) = true)) := by
  intro nB
  induction nB with
  | zero =>
    intro _
    refine ⟨gs0, b, extends_refl b gs0 hg0, by omega, by omega, fun a => ?_⟩
    rw [wireVal_false]
    symm
    simp
  | succ nB ih =>
    intro hnB
    rcases ih (by omega) with ⟨gs1, acc, hext1, hlen1, hacc_lt, hacc_eval⟩
    have hws1 : ws ⟨nB, by omega⟩ < b + 2 + gs1.length := by
      have := hws_lt ⟨nB, by omega⟩
      have := extends_length_le hext1
      omega
    let gOr : Gate := ⟨.or, [acc, ws ⟨nB, by omega⟩]⟩
    let gs2 := gs1 ++ [gOr]
    have hgood2 : Good b gs2 := by
      apply good_snoc b gs1 gOr hext1.1 (Or.inr (Or.inl rfl)) (by simp [gOr])
      intro i hi
      simp only [gOr, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hacc_lt
      · exact hws1
    refine ⟨gs2, b + 2 + gs1.length, extends_trans hext1 ⟨hgood2, [gOr], rfl⟩,
      by simp [gs2]; omega, by simp [gs2], fun a => ?_⟩
    rw [wireVal_snoc_last b gs1 gOr (by
      intro i hi
      simp only [gOr, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hacc_lt
      · exact hws1)]
    simp only [gOr, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
      id_eq, Bool.or_false]
    rw [hacc_eval a, extends_eval hext1 a _ (hws_lt ⟨nB, by omega⟩)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨p, hp⟩ | hlast)
      · exact ⟨⟨p.val, by omega⟩, hp⟩
      · exact ⟨⟨nB, by omega⟩, hlast⟩
    · rintro ⟨p, hp⟩
      by_cases hlt : p.val < nB
      · exact Or.inl ⟨⟨p.val, hlt⟩, hp⟩
      · right
        have hpeq : p.val = nB := by have := p.isLt; omega
        have hfin : (⟨p.val, by omega⟩ : Fin B) = ⟨nB, by omega⟩ := by ext; exact hpeq
        rwa [← hfin]

theorem buildAllRowFuns (b B R : Nat) (gs0 : List Gate) (hg0 : Good b gs0)
    (ws : Fin R → Fin B → Nat) (hws_lt : ∀ x p, ws x p < b + 2 + gs0.length) :
    ∀ nR : Nat, ∀ hnR : nR ≤ R,
      ∃ (gs : List Gate) (rowW : Fin nR → Nat),
        Extends b gs0 gs ∧
        gs.length ≤ gs0.length + nR * B ∧
        (∀ x : Fin nR, rowW x < b + 2 + gs.length) ∧
        (∀ (x : Fin nR) (a : Nat),
          wireVal b gs a (rowW x) =
            decide (∃ p : Fin B, wireVal b gs0 a (ws ⟨x.val, lt_of_lt_of_le x.isLt hnR⟩ p) = true)) := by
  intro nR
  induction nR with
  | zero =>
    intro _
    refine ⟨gs0, fun x => Fin.elim0 x, extends_refl b gs0 hg0, by omega,
      fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩
  | succ nR ih =>
    intro hnR
    rcases ih (by omega) with ⟨gs1, row1, hext1, hlen1, hlt1, heval1⟩
    have hws1 : ∀ p : Fin B, ws ⟨nR, by omega⟩ p < b + 2 + gs1.length := by
      intro p
      have := hws_lt ⟨nR, by omega⟩ p
      have := extends_length_le hext1
      omega
    rcases buildOrChain b B gs1 hext1.1 (ws ⟨nR, by omega⟩) hws1 B (le_refl B) with
      ⟨gs2, wLast, hext2, hlen2, hltLast, hevalLast⟩
    have hext12 : Extends b gs0 gs2 := extends_trans hext1 hext2
    let row2 : Fin (nR + 1) → Nat := fun x =>
      if h : x.val < nR then row1 ⟨x.val, h⟩ else wLast
    refine ⟨gs2, row2, hext12, ?_, ?_, ?_⟩
    · have : (nR + 1) * B = nR * B + B := by rw [Nat.add_mul, one_mul]
      omega
    · intro x
      dsimp only [row2]
      split_ifs with h
      · have := hlt1 ⟨x.val, h⟩
        have := extends_length_le hext2
        omega
      · exact hltLast
    · intro x a
      dsimp only [row2]
      by_cases h : x.val < nR
      · simp only [h, ↓reduceDIte]
        rw [extends_eval hext2 a _ (hlt1 ⟨x.val, h⟩), heval1 ⟨x.val, h⟩ a]
      · simp only [h, ↓reduceDIte]
        have hx : x.val = nR := by have := x.isLt; omega
        rw [hevalLast a]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨p, hp⟩
          refine ⟨p, ?_⟩
          have hfin : (⟨nR, by omega⟩ : Fin R) = ⟨x.val, by omega⟩ := by ext; exact hx.symm
          rw [← hfin, ← extends_eval hext1 a _ (hws_lt ⟨nR, by omega⟩ p)]
          exact hp
        · rintro ⟨p, hp⟩
          refine ⟨p, ?_⟩
          have hfin : (⟨nR, by omega⟩ : Fin R) = ⟨x.val, by omega⟩ := by ext; exact hx.symm
          rw [extends_eval hext1 a _ (hws_lt ⟨nR, by omega⟩ p), hfin]
          exact hp

theorem combineRows (b R : Nat) (gs0 : List Gate) (hg0 : Good b gs0)
    (rowM rowF : Fin R → Nat)
    (hm_lt : ∀ x, rowM x < b + 2 + gs0.length)
    (hf_lt : ∀ x, rowF x < b + 2 + gs0.length) :
    ∀ nR : Nat, ∀ hnR : nR ≤ R,
      ∃ (gs : List Gate) (outW : Nat),
        Extends b gs0 gs ∧
        gs.length ≤ gs0.length + 2 * nR ∧
        outW < b + 2 + gs.length ∧
        (∀ a : Nat,
          wireVal b gs a outW =
            decide (∃ x : Fin nR,
              wireVal b gs0 a (rowM ⟨x.val, lt_of_lt_of_le x.isLt hnR⟩) = true ∧
              wireVal b gs0 a (rowF ⟨x.val, lt_of_lt_of_le x.isLt hnR⟩) = true)) := by
  intro nR
  induction nR with
  | zero =>
    intro _
    refine ⟨gs0, b, extends_refl b gs0 hg0, by omega, by omega, fun a => ?_⟩
    rw [wireVal_false]
    symm
    simp
  | succ nR ih =>
    intro hnR
    rcases ih (by omega) with ⟨gs1, acc, hext1, hlen1, hacc_lt, hacc_eval⟩
    have hm1 : rowM ⟨nR, by omega⟩ < b + 2 + gs1.length := by
      have := hm_lt ⟨nR, by omega⟩
      have := extends_length_le hext1
      omega
    have hf1 : rowF ⟨nR, by omega⟩ < b + 2 + gs1.length := by
      have := hf_lt ⟨nR, by omega⟩
      have := extends_length_le hext1
      omega
    let gAnd : Gate := ⟨.and, [rowM ⟨nR, by omega⟩, rowF ⟨nR, by omega⟩]⟩
    let gs2 := gs1 ++ [gAnd]
    have hgood2 : Good b gs2 := by
      apply good_snoc b gs1 gAnd hext1.1 (Or.inl rfl) (by simp [gAnd])
      intro i hi
      simp only [gAnd, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hm1
      · exact hf1
    let wAnd := b + 2 + gs1.length
    let gOr : Gate := ⟨.or, [acc, wAnd]⟩
    let gs3 := gs2 ++ [gOr]
    have hgood3 : Good b gs3 := by
      apply good_snoc b gs2 gOr hgood2 (Or.inr (Or.inl rfl)) (by simp [gOr])
      intro i hi
      simp only [gOr, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp only [gs2, List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [gs2, List.length_append, List.length_cons, List.length_nil, wAnd]; omega
    refine ⟨gs3, b + 2 + gs2.length,
      extends_trans hext1 (extends_trans ⟨hgood2, [gAnd], rfl⟩ ⟨hgood3, [gOr], rfl⟩),
      by simp [gs3, gs2]; omega, by simp [gs3], fun a => ?_⟩
    rw [wireVal_snoc_last b gs2 gOr (by
      intro i hi
      simp only [gOr, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simp only [gs2, List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [gs2, List.length_append, List.length_cons, List.length_nil, wAnd]; omega)]
    simp only [gOr, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
      id_eq, Bool.or_false]
    rw [wireVal_append_left b gs1 [gAnd] a acc hacc_lt, hacc_eval a]
    have hAndVal : wireVal b gs2 a wAnd =
        (wireVal b gs0 a (rowM ⟨nR, by omega⟩) && wireVal b gs0 a (rowF ⟨nR, by omega⟩)) := by
      change wireVal b (gs1 ++ [gAnd]) a (b + 2 + gs1.length) = _
      rw [wireVal_snoc_last b gs1 gAnd (by
        intro i hi
        simp only [gAnd, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact hm1
        · exact hf1)]
      simp only [gAnd, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, extends_eval hext1 a _ (hm_lt _), extends_eval hext1 a _ (hf_lt _)]
    rw [hAndVal]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨x, hxm, hxf⟩ | ⟨hrm, hrf⟩)
      · exact ⟨⟨x.val, by omega⟩, hxm, hxf⟩
      · exact ⟨⟨nR, by omega⟩, hrm, hrf⟩
    · rintro ⟨x, hxm, hxf⟩
      by_cases hlt : x.val < nR
      · exact Or.inl ⟨⟨x.val, hlt⟩, hxm, hxf⟩
      · right
        have hxeq : x.val = nR := by have := x.isLt; omega
        have hfin : (⟨x.val, by omega⟩ : Fin R) = ⟨nR, by omega⟩ := by ext; exact hxeq
        rw [← hfin]
        exact ⟨hxm, hxf⟩

def maskOfFun (s : Nat) (p : Fin s → Bool) : Fin (2 ^ s) :=
  ⟨∑ j : Fin s, if p j then 2 ^ j.val else 0, by
    have hsum : ∀ n : Nat, ∀ q : Fin n → Bool, (∑ j : Fin n, if q j then 2 ^ j.val else 0) < 2 ^ n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro q
        rw [Fin.sum_univ_castSucc]
        have h1 := ih (fun j => q j.castSucc)
        simp only [Fin.coe_castSucc, Fin.val_last]
        rw [Nat.pow_succ]
        cases q (Fin.last n) <;> simp <;> omega
    exact hsum s p⟩

theorem maskOfFun_testBit (s : Nat) (p : Fin s → Bool) (j : Fin s) :
    (maskOfFun s p).val.testBit j.val = p j := by
  have hgen : ∀ n : Nat, ∀ q : Fin n → Bool, ∀ i : Fin n,
      (∑ k : Fin n, if q k then 2 ^ k.val else 0).testBit i.val = q i := by
    intro n
    induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ n ih =>
      intro q i
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      have hlt : (∑ k : Fin n, if q k.castSucc then 2 ^ k.val else 0) < 2 ^ n := by
        exact (maskOfFun n (fun k => q k.castSucc)).isLt
      by_cases hin : i.val < n
      · have hi_eq : i = (⟨i.val, hin⟩ : Fin n).castSucc := by ext; rfl
        rw [hi_eq]
        simp only [Fin.coe_castSucc]
        cases hlast : q (Fin.last n)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih (fun k => q k.castSucc) ⟨i.val, hin⟩
        · simp only [↓reduceIte, testBit_add_two_pow_of_lt hlt]
          have hne : i.val ≠ n := by omega
          simp only [hne, ↓reduceIte]
          exact ih (fun k => q k.castSucc) ⟨i.val, hin⟩
      · have hjeq : i.val = n := by have := i.isLt; omega
        have hi_eq : i = Fin.last n := by ext; exact hjeq
        rw [hi_eq]
        simp only [Fin.val_last]
        cases hlast : q (Fin.last n)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact Nat.testBit_lt_two_pow hlt
        · simp only [↓reduceIte, testBit_add_two_pow_of_lt hlt, ↓reduceIte]
  exact hgen s p j

theorem lupanov_upper (b : Nat) (hb : 2 ≤ b) (h : Fin (2 ^ b) → Bool) :
    let c := b / 4
    let r := b - c
    let s := b / 2
    let B := (2 ^ c + s - 1) / s
    ∃ (C : Circuit) (out : Fin (b + 2 + C.size)),
      isLegalC b C ∧
      C.size ≤ b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s + 2 ^ r * B ∧
      ∀ a : Fin (2 ^ b), (C.wires (rawInput b a.val)).getD out.val false = h a := by
  intro c r s B
  have hs_pos : 0 < s := by omega
  have hcr : c + r = b := by omega
  have hpow_cr : 2 ^ c * 2 ^ r = 2 ^ b := by rw [← Nat.pow_add, hcr]
  have hBs : 2 ^ c ≤ B * s := by
    have h1 : 2 ^ c + s - 1 < (B + 1) * s := by
      have hdiv := Nat.div_add_mod (2 ^ c + s - 1) s
      have hmod := Nat.mod_lt (2 ^ c + s - 1) hs_pos
      have hmul : (B + 1) * s = s * B + s := by rw [Nat.add_mul, one_mul, Nat.mul_comm]
      dsimp only [B] at hmul ⊢
      omega
    have hmul : (B + 1) * s = B * s + s := by rw [Nat.add_mul, one_mul]
    omega
  rcases buildNegs_spec b with ⟨hneg_good, hneg_len, _⟩
  rcases buildMinterms b 0 (buildNegs b) (extends_refl b _ hneg_good) c (by omega) with
    ⟨gsC, colW, hextC, hlenC, hcol_lt, hcol_eval⟩
  rcases buildMinterms b c gsC hextC r (by omega) with
    ⟨gsR, rowW, hextR, hlenR, hrow_lt, hrow_eval⟩
  have hextCR : Extends b (buildNegs b) gsR := extends_trans hextC hextR
  let blkColW : Fin B → Fin s → Nat := fun p m =>
    if hlt : p.val * s + m.val < 2 ^ c then colW ⟨p.val * s + m.val, hlt⟩ else b
  have hblk_lt : ∀ p m, blkColW p m < b + 2 + gsR.length := by
    intro p m
    dsimp only [blkColW]
    split_ifs with hlt
    · have := hcol_lt ⟨p.val * s + m.val, hlt⟩
      have := extends_length_le hextR
      omega
    · omega
  rcases buildAllBlockSubORs b s B gsR hextR.1 blkColW hblk_lt B (le_refl B) with
    ⟨gsS, subW, hextS, hlenS, hsub_lt, hsub_eval⟩
  let rowMask : Fin (2 ^ r) → Fin B → Fin (2 ^ s) := fun x p =>
    maskOfFun s (fun m =>
      if hlt : p.val * s + m.val < 2 ^ c then
        h ⟨x.val * 2 ^ c + (p.val * s + m.val), by
          have h1 : x.val + 1 ≤ 2 ^ r := x.isLt
          have h2 : (x.val + 1) * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h1
          have h3 : (x.val + 1) * 2 ^ c = x.val * 2 ^ c + 2 ^ c := by rw [Nat.add_mul, one_mul]
          rw [Nat.mul_comm] at hpow_cr
          omega⟩
      else false)
  let rowBlkW : Fin (2 ^ r) → Fin B → Nat := fun x p => subW p (rowMask x p)
  rcases buildAllRowFuns b B (2 ^ r) gsS hextS.1 rowBlkW (fun x p => hsub_lt p (rowMask x p))
      (2 ^ r) (le_refl _) with
    ⟨gsF, rowFW, hextF, hlenF, hrowF_lt, hrowF_eval⟩
  have hrowW_ltF : ∀ x : Fin (2 ^ r), rowW x < b + 2 + gsF.length := by
    intro x
    have := hrow_lt x
    have := extends_length_le (extends_trans hextS hextF)
    omega
  rcases combineRows b (2 ^ r) gsF hextF.1 rowW rowFW hrowW_ltF hrowF_lt (2 ^ r) (le_refl _) with
    ⟨gsOut, outW, hextOut, hlenOut, hout_lt, hout_eval⟩
  let C : Circuit := ⟨gsOut, 0⟩
  have hsz : C.size ≤ b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s + 2 ^ r * B := by
    change gsOut.length ≤ _
    omega
  refine ⟨C, ⟨outW, hout_lt⟩, hextOut.1, hsz, ?_⟩
  intro a
  rw [wireVal_eq_circuit]
  change wireVal b gsOut a.val outW = h a
  rw [hout_eval a.val]
  set yVal := a.val % 2 ^ c
  set xVal := a.val / 2 ^ c
  have hy_lt : yVal < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos c)
  have hx_lt : xVal < 2 ^ r := by
    have : a.val < 2 ^ c * 2 ^ r := by rw [hpow_cr]; exact a.isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos c)).mpr (by rw [Nat.mul_comm]; exact this)
  have hxy_eq : xVal * 2 ^ c + yVal = a.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod a.val (2 ^ c)
  have hcol_iff : ∀ y : Fin (2 ^ c),
      wireVal b gsR a.val (colW y) = true ↔ y.val = yVal := by
    intro y
    rw [extends_eval hextR a.val _ (hcol_lt y), hcol_eval y a.val]
    simp only [Nat.zero_add, decide_eq_true_eq]
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hkc : k < c
      · have h1 := hall ⟨k, hkc⟩
        rw [Nat.testBit_mod_two_pow]
        simpa [hkc] using h1.symm
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hy_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
    · intro hy j
      rw [hy, Nat.testBit_mod_two_pow]
      simp [j.isLt]
  have hrow_iff : ∀ x : Fin (2 ^ r),
      wireVal b gsF a.val (rowW x) = true ↔ x.val = xVal := by
    intro x
    rw [extends_eval (extends_trans hextS hextF) a.val _ (hrow_lt x), hrow_eval x a.val]
    simp only [decide_eq_true_eq]
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hkr : k < r
      · have h1 := hall ⟨k, hkr⟩
        have hdiv : xVal.testBit k = a.val.testBit (c + k) := by
          dsimp only [xVal]
          rw [Nat.testBit_div_two_pow, Nat.add_comm]
        rw [hdiv]
        exact h1.symm
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
    · intro hx j
      rw [hx]
      dsimp only [xVal]
      rw [Nat.testBit_div_two_pow, Nat.add_comm]
  have hrowF_iff : ∀ x : Fin (2 ^ r),
      wireVal b gsF a.val (rowFW x) = true ↔
        h ⟨x.val * 2 ^ c + yVal, by
          have h1 : x.val + 1 ≤ 2 ^ r := x.isLt
          have h2 : (x.val + 1) * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h1
          have h3 : (x.val + 1) * 2 ^ c = x.val * 2 ^ c + 2 ^ c := by rw [Nat.add_mul, one_mul]
          rw [Nat.mul_comm] at hpow_cr
          omega⟩ = true := by
    intro x
    rw [hrowF_eval x a.val]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨p, hp⟩
      dsimp only [rowBlkW] at hp
      rw [hsub_eval p (rowMask x p) a.val] at hp
      simp only [decide_eq_true_eq] at hp
      rcases hp with ⟨m, hm_bit, hm_col⟩
      rw [maskOfFun_testBit] at hm_bit
      dsimp only [blkColW] at hm_col
      by_cases hlt : p.val * s + m.val < 2 ^ c
      · simp only [hlt, ↓reduceDIte] at hm_bit hm_col
        have heq_y : p.val * s + m.val = yVal := (hcol_iff ⟨p.val * s + m.val, hlt⟩).mp hm_col
        have hfin : (⟨x.val * 2 ^ c + (p.val * s + m.val), by
            have h1 : x.val + 1 ≤ 2 ^ r := x.isLt
            have h2 : (x.val + 1) * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h1
            have h3 : (x.val + 1) * 2 ^ c = x.val * 2 ^ c + 2 ^ c := by rw [Nat.add_mul, one_mul]
            rw [Nat.mul_comm] at hpow_cr
            omega⟩ : Fin (2 ^ b)) =
          ⟨x.val * 2 ^ c + yVal, by
            have h1 : x.val + 1 ≤ 2 ^ r := x.isLt
            have h2 : (x.val + 1) * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h1
            have h3 : (x.val + 1) * 2 ^ c = x.val * 2 ^ c + 2 ^ c := by rw [Nat.add_mul, one_mul]
            rw [Nat.mul_comm] at hpow_cr
            omega⟩ := by ext; simp [heq_y]
        rwa [← hfin]
      · simp only [hlt, ↓reduceDIte] at hm_bit
        cases hm_bit
    · intro hh
      have hp_lt : yVal / s < B := (Nat.div_lt_iff_lt_mul hs_pos).mpr (lt_of_lt_of_le hy_lt hBs)
      refine ⟨⟨yVal / s, hp_lt⟩, ?_⟩
      dsimp only [rowBlkW]
      rw [hsub_eval ⟨yVal / s, hp_lt⟩ (rowMask x ⟨yVal / s, hp_lt⟩) a.val]
      simp only [decide_eq_true_eq]
      refine ⟨⟨yVal % s, Nat.mod_lt yVal hs_pos⟩, ?_, ?_⟩
      · rw [maskOfFun_testBit]
        have hpm : yVal / s * s + yVal % s = yVal := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod yVal s
        have hlt : yVal / s * s + yVal % s < 2 ^ c := by rw [hpm]; exact hy_lt
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨x.val * 2 ^ c + (yVal / s * s + yVal % s), by
            have h1 : x.val + 1 ≤ 2 ^ r := x.isLt
            have h2 : (x.val + 1) * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h1
            have h3 : (x.val + 1) * 2 ^ c = x.val * 2 ^ c + 2 ^ c := by rw [Nat.add_mul, one_mul]
            rw [Nat.mul_comm] at hpow_cr
            omega⟩ : Fin (2 ^ b)) =
          ⟨x.val * 2 ^ c + yVal, by
            have h1 : x.val + 1 ≤ 2 ^ r := x.isLt
            have h2 : (x.val + 1) * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h1
            have h3 : (x.val + 1) * 2 ^ c = x.val * 2 ^ c + 2 ^ c := by rw [Nat.add_mul, one_mul]
            rw [Nat.mul_comm] at hpow_cr
            omega⟩ := by ext; simp [hpm]
        rwa [hfin]
      · dsimp only [blkColW]
        have hpm : yVal / s * s + yVal % s = yVal := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod yVal s
        have hlt : yVal / s * s + yVal % s < 2 ^ c := by rw [hpm]; exact hy_lt
        simp only [hlt, ↓reduceDIte]
        exact (hcol_iff ⟨yVal / s * s + yVal % s, hlt⟩).mpr hpm
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨x, hxm, hxf⟩
    have hx_eq : x.val = xVal := (hrow_iff x).mp hxm
    have hh := (hrowF_iff x).mp hxf
    have hfin : (⟨x.val * 2 ^ c + yVal, by
        have h1 : x.val + 1 ≤ 2 ^ r := x.isLt
        have h2 : (x.val + 1) * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h1
        have h3 : (x.val + 1) * 2 ^ c = x.val * 2 ^ c + 2 ^ c := by rw [Nat.add_mul, one_mul]
        rw [Nat.mul_comm] at hpow_cr
        omega⟩ : Fin (2 ^ b)) = a := by
      ext
      simp only [hx_eq, hxy_eq]
    rwa [hfin] at hh
  · intro ha
    refine ⟨⟨xVal, hx_lt⟩, (hrow_iff ⟨xVal, hx_lt⟩).mpr rfl, (hrowF_iff ⟨xVal, hx_lt⟩).mpr ?_⟩
    have hfin : (⟨xVal * 2 ^ c + yVal, by
        have h1 : xVal + 1 ≤ 2 ^ r := hx_lt
        have h2 : (xVal + 1) * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ h1
        have h3 : (xVal + 1) * 2 ^ c = xVal * 2 ^ c + 2 ^ c := by rw [Nat.add_mul, one_mul]
        rw [Nat.mul_comm] at hpow_cr
        omega⟩ : Fin (2 ^ b)) = a := by
      ext
      exact hxy_eq
    rwa [hfin]

theorem lin_le_two_pow (m : Nat) (hm : 16 ≤ m) : 256 * (m + 1) ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h16 : m < 16
    · have hm15 : m = 15 := by omega
      subst hm15
      norm_num
    · have hih := ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem lupanov_fits_budget (k t : Nat) (hk : 2 ^ 67 ≤ k) (hkt1 : 2 ^ (t - 1) < k) (hkt2 : k ≤ 2 ^ t) :
    let b := t - 3
    let c := b / 4
    let r := b - c
    let s := b / 2
    let B := (2 ^ c + s - 1) / s
    2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s + 2 ^ r * B) + 3 ≤ 3 * k / (2 * t) := by
  intro b c r s B
  have ht67 : 67 ≤ t := by
    by_contra hlt
    have hle : 2 ^ t ≤ 2 ^ 66 := Nat.pow_le_pow_right (by omega) (by omega)
    have h66 : 2 ^ 66 < 2 ^ 67 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hb64 : 64 ≤ b := by omega
  have ht_eq : t = b + 3 := by omega
  have hcr : c + r = b := by omega
  have hpow_cr : 2 ^ c * 2 ^ r = 2 ^ b := by rw [← Nat.pow_add, hcr]
  have hc16 : 16 ≤ c := by omega
  have hlin : 64 * b ≤ 2 ^ c := by
    have h1 := lin_le_two_pow c hc16
    have hb_le : b ≤ 4 * (c + 1) := by omega
    have h2 : 64 * b ≤ 256 * (c + 1) := by omega
    omega
  have hcr_le : c ≤ r := by omega
  have h2c_le_2r : 2 ^ c ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hcr_le
  have hcs_le_r : c + s ≤ r := by omega
  have hs_pos : 0 < s := by omega
  have hB_le_2c : B ≤ 2 ^ c := by
    have : 2 ^ c + s - 1 < (2 ^ c + 1) * s := by
      have h1 : (2 ^ c + 1) * s = 2 ^ c * s + s := by rw [Nat.add_mul, one_mul]
      have h2 : 2 ^ c ≤ 2 ^ c * s := Nat.le_mul_of_pos_right _ hs_pos
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs_pos).mpr this)
  have hB2s_le_2r : B * 2 ^ s ≤ 2 ^ r := by
    calc B * 2 ^ s ≤ 2 ^ c * 2 ^ s := Nat.mul_le_mul_right _ hB_le_2c
      _ = 2 ^ (c + s) := (Nat.pow_add 2 c s).symm
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hcs_le_r
  have hBs_le : B * s ≤ 2 ^ c + s := by
    have hdiv := Nat.div_mul_le_self (2 ^ c + s - 1) s
    dsimp only [B]
    omega
  have hdom : 2 * (2 ^ r * B) * (b + 3) ≤ 5 * 2 ^ b := by
    have h1 : 5 * (b + 3) ≤ 6 * (b - 1) := by omega
    have h2 : b - 1 ≤ 2 * s := by omega
    have hmul : 10 * (2 ^ r * B) * (b + 3) ≤ 25 * 2 ^ b := by
      calc 10 * (2 ^ r * B) * (b + 3)
          = 2 * (2 ^ r * B) * (5 * (b + 3)) := by ring
        _ ≤ 2 * (2 ^ r * B) * (6 * (b - 1)) := Nat.mul_le_mul_left _ h1
        _ ≤ 2 * (2 ^ r * B) * (6 * (2 * s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = 24 * 2 ^ r * (B * s) := by ring
        _ ≤ 24 * 2 ^ r * (2 ^ c + s) := Nat.mul_le_mul_left _ hBs_le
        _ = 24 * (2 ^ c * 2 ^ r) + 24 * s * 2 ^ r := by ring
        _ = 24 * 2 ^ b + 24 * s * 2 ^ r := by rw [hpow_cr]
        _ ≤ 24 * 2 ^ b + 2 ^ c * 2 ^ r := by
            have hs_le : 24 * s ≤ 2 ^ c := by omega
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs_le) _
        _ = 25 * 2 ^ b := by rw [hpow_cr]; ring
    have h5 : 10 * (2 ^ r * B) * (b + 3) = 5 * (2 * (2 ^ r * B) * (b + 3)) := by ring
    omega
  have hlow : (2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s) + 3) * (b + 3) ≤ 2 ^ b := by
    have hb_le_2r : b ≤ 2 ^ r := by omega
    have h3_le_2r : 3 ≤ 2 ^ r := by omega
    have hsum_le : 2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s) + 3 ≤ 17 * 2 ^ r := by omega
    have h17_le : 17 * (b + 3) ≤ 2 ^ c := by omega
    calc (2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s) + 3) * (b + 3)
        ≤ (17 * 2 ^ r) * (b + 3) := Nat.mul_le_mul_right _ hsum_le
      _ = (17 * (b + 3)) * 2 ^ r := by ring
      _ ≤ 2 ^ c * 2 ^ r := Nat.mul_le_mul_right _ h17_le
      _ = 2 ^ b := hpow_cr
  have htot : (2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s + 2 ^ r * B) + 3) * (b + 3) ≤ 6 * 2 ^ b := by
    have hsplit : (2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s + 2 ^ r * B) + 3) * (b + 3) =
        2 * (2 ^ r * B) * (b + 3) + (2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s) + 3) * (b + 3) := by
      ring
    omega
  have hk4 : 4 * 2 ^ b ≤ k := by
    have htm1 : t - 1 = b + 2 := by omega
    rw [htm1, Nat.pow_succ, Nat.pow_succ] at hkt1
    omega
  have hmul_k : (2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s + 2 ^ r * B) + 3) * (2 * t) ≤ 3 * k := by
    rw [ht_eq]
    calc (2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s + 2 ^ r * B) + 3) * (2 * (b + 3))
        = 2 * ((2 * (b + 2 * 2 ^ c + 4 * 2 ^ r + B * 2 ^ s + 2 ^ r * B) + 3) * (b + 3)) := by ring
      _ ≤ 2 * (6 * 2 ^ b) := Nat.mul_le_mul_left 2 htot
      _ = 3 * (4 * 2 ^ b) := by ring
      _ ≤ 3 * k := Nat.mul_le_mul_left 3 hk4
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * t)).mpr hmul_k

theorem price_spec_b (b : Nat) (hb : 2 ≤ b) (h : Fin (2 ^ b) → Bool) :
    ∃ (C : Circuit) (out : Fin (b + 2 + C.size)),
      isLegalC b C ∧ C.size = priceOf b (2 ^ b) h ∧
      ∀ x : Fin (2 ^ b), (C.wires (rawInput b x.val)).getD out.val false = h x := by
  have hne : {v : Nat | ∃ C : Circuit, isLegalC b C ∧ C.size = v ∧
      ∃ i : Fin (b + 2 + C.size), ∀ a : Fin (2 ^ b), (C.wires (rawInput b a.val)).getD i.val false = h a}.Nonempty := by
    rcases lupanov_upper b hb h with ⟨C, out, hL, _, hcomp⟩
    exact ⟨C.size, C, hL, rfl, out, hcomp⟩
  rcases Nat.sInf_mem hne with ⟨C, hL, hsz, out, hcomp⟩
  exact ⟨C, out, hL, hsz, hcomp⟩

theorem price_guarded_eq (b t k : Nat) (hb : 2 ≤ b) (ht : t = b + 3) (hk : 2 ^ (b + 2) < k)
    (h : Fin (2 ^ b) → Bool) (hnc : ∃ i j : Fin (2 ^ b), h i ≠ h j) :
    priceOf t k (guardedOf b k h) = priceOf b (2 ^ b) h + 2 := by
  have hupper : priceOf t k (guardedOf b k h) ≤ priceOf b (2 ^ b) h + 2 := by
    rcases price_spec_b b hb h with ⟨C0, out0, hL0, hsz0, hcomp0⟩
    rcases lift_single_guarded b t k ht h C0 hL0 out0 hcomp0 with ⟨C, out, hL, hsz, hcomp⟩
    apply Nat.sInf_le
    exact ⟨C, hL, by omega, out, hcomp⟩
  have hne_g : {v : Nat | ∃ C : Circuit, isLegalC t C ∧ C.size = v ∧
      ∃ i : Fin (t + 2 + C.size), ∀ a : Fin k,
        (C.wires (rawInput t a.val)).getD i.val false = guardedOf b k h a}.Nonempty := by
    rcases price_spec_b b hb h with ⟨C0, out0, hL0, _, hcomp0⟩
    rcases lift_single_guarded b t k ht h C0 hL0 out0 hcomp0 with ⟨C, out, hL, _, hcomp⟩
    exact ⟨C.size, C, hL, rfl, out, hcomp⟩
  have hlower : priceOf b (2 ^ b) h + 2 ≤ priceOf t k (guardedOf b k h) := by
    rcases Nat.sInf_mem hne_g with ⟨C, hL, hsz, out, hcomp⟩
    subst ht
    rcases pin_high_bit_circuit (b + 2) k hk C hL out with ⟨C1, out1, hL1, hsz1, hcomp1⟩
    rcases hnc with ⟨x1, x2, hxne⟩
    have hex_true : ∃ xt : Fin (2 ^ b), h xt = true := by
      cases h1 : h x1
      · cases h2 : h x2
        · rw [h1, h2] at hxne; exact False.elim (hxne rfl)
        · exact ⟨x2, h2⟩
      · exact ⟨x1, h1⟩
    have hex_false : ∃ xf : Fin (2 ^ b), h xf = false := by
      cases h1 : h x1
      · exact ⟨x1, h1⟩
      · cases h2 : h x2
        · exact ⟨x2, h2⟩
        · rw [h1, h2] at hxne; exact False.elim (hxne rfl)
    rcases hex_true with ⟨xt, hxt⟩
    rcases hex_false with ⟨xf, hxf⟩
    have hval1 : ∀ (x : Fin (2 ^ b)) (u v : Bool),
        let a := x.val + (if u then 2 ^ b else 0) + (if v then 2 ^ (b + 1) else 0)
        (C1.wires (rawInput (b + 2) a)).getD out1.val false = ((u && v) && h x) := by
      intro x u v a
      have hpack := testBit_pack3 x.isLt u v
      have halt : a < 2 ^ (b + 2) := hpack.1
      have hak : a < k := lt_trans halt hk
      have hb1 : a.testBit b = u := hpack.2.2.2.1
      have hb2 : a.testBit (b + 1) = v := hpack.2.2.2.2.1
      rw [hcomp1 ⟨a, halt⟩, hcomp ⟨a, hak⟩]
      simp only [guardedOf, hb1, hb2]
      have hfin : (⟨a % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩ : Fin (2 ^ b)) = x := by
        ext; exact hpack.2.1
      rw [hfin]
    have hdep1 : ∃ y : Fin (2 ^ (b + 1)),
        (C1.wires (rawInput (b + 2) y.val)).getD out1.val false ≠
        (C1.wires (rawInput (b + 2) (y.val + 2 ^ (b + 1)))).getD out1.val false := by
      have hylt : xt.val + 2 ^ b < 2 ^ (b + 1) := by
        have := xt.isLt; rw [Nat.pow_succ]; omega
      refine ⟨⟨xt.val + 2 ^ b, hylt⟩, ?_⟩
      have h0 := hval1 xt true false
      have h1 := hval1 xt true true
      simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Bool.and_false, Bool.false_and,
        Bool.and_true, Bool.true_and, hxt] at h0 h1
      rw [h0, h1]
      decide
    have hnc1 : ∃ y1 y2 : Fin (2 ^ (b + 1)),
        (C1.wires (rawInput (b + 2) (y1.val + 2 ^ (b + 1)))).getD out1.val false ≠
        (C1.wires (rawInput (b + 2) (y2.val + 2 ^ (b + 1)))).getD out1.val false := by
      have hy1lt : xt.val + 2 ^ b < 2 ^ (b + 1) := by
        have := xt.isLt; rw [Nat.pow_succ]; omega
      have hy2lt : xf.val + 2 ^ b < 2 ^ (b + 1) := by
        have := xf.isLt; rw [Nat.pow_succ]; omega
      refine ⟨⟨xt.val + 2 ^ b, hy1lt⟩, ⟨xf.val + 2 ^ b, hy2lt⟩, ?_⟩
      have ht1 := hval1 xt true true
      have hf1 := hval1 xf true true
      simp only [↓reduceIte, Bool.and_true, Bool.true_and, hxt, hxf] at ht1 hf1
      rw [ht1, hf1]
      decide
    rcases pin_last_var_saves_one (b + 1) true C1 hL1 out1 hdep1 (by simpa using hnc1) with
      ⟨C2, out2, hL2, hsz2, hcomp2⟩
    have hval2 : ∀ (x : Fin (2 ^ b)) (u : Bool),
        let a := x.val + if u then 2 ^ b else 0
        (C2.wires (rawInput (b + 1) a)).getD out2.val false = (u && h x) := by
      intro x u a
      have halt : a < 2 ^ (b + 1) := by
        dsimp only [a]; have := x.isLt; rw [Nat.pow_succ]; cases u <;> simp <;> omega
      rw [hcomp2 ⟨a, halt⟩]
      have h1 := hval1 x u true
      simpa [a] using h1
    have hdep2 : ∃ x : Fin (2 ^ b),
        (C2.wires (rawInput (b + 1) x.val)).getD out2.val false ≠
        (C2.wires (rawInput (b + 1) (x.val + 2 ^ b))).getD out2.val false := by
      refine ⟨xt, ?_⟩
      have h0 := hval2 xt false
      have h1 := hval2 xt true
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.false_and,
        Bool.true_and, hxt] at h0 h1
      rw [h0, h1]
      decide
    have hnc2 : ∃ y1 y2 : Fin (2 ^ b),
        (C2.wires (rawInput (b + 1) (y1.val + 2 ^ b))).getD out2.val false ≠
        (C2.wires (rawInput (b + 1) (y2.val + 2 ^ b))).getD out2.val false := by
      refine ⟨xt, xf, ?_⟩
      have ht2 := hval2 xt true
      have hf2 := hval2 xf true
      simp only [↓reduceIte, Bool.true_and, hxt, hxf] at ht2 hf2
      rw [ht2, hf2]
      decide
    rcases pin_last_var_saves_one b true C2 hL2 out2 hdep2 (by simpa using hnc2) with
      ⟨C3, out3, hL3, hsz3, hcomp3⟩
    have hcomp3' : ∀ x : Fin (2 ^ b), (C3.wires (rawInput b x.val)).getD out3.val false = h x := by
      intro x
      rw [hcomp3 x]
      have h1 := hval2 x true
      simpa using h1
    have hprice_le : priceOf b (2 ^ b) h ≤ C3.size :=
      Nat.sInf_le ⟨C3, hL3, rfl, out3, hcomp3'⟩
    have hcsz : C.size = priceOf (b + 3) k (guardedOf b k h) := hsz
    omega
  omega

theorem main_core :
    ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2 ^ (t - 1) < k → k ≤ 2 ^ t →
      let b := t - 3
      Function.Injective (guardedOf b k) ∧
        (∀ h, (∃ i j, h i ≠ h j) → priceOf t k (guardedOf b k h) = priceOf b (2 ^ b) h + 2) ∧
        ∀ h g, (∃ i j, h i ≠ h j) → (∃ i j, g i ≠ g j) → h ≠ g →
          ∃ C : Circuit, isLegalC t C ∧ C.size ≤ 3 * k / (2 * t) ∧
            C.size + 1 ≤ priceOf t k (guardedOf b k h) + priceOf t k (guardedOf b k g) ∧
            ∃ i j : Fin (t + 2 + C.size), ∀ a : Fin k,
              (C.wires (rawInput t a.val)).getD i.val false = guardedOf b k h a ∧
              (C.wires (rawInput t a.val)).getD j.val false = guardedOf b k g a := by
  refine ⟨2 ^ 67, ?_⟩
  intro k t hk hkt1 hkt2
  dsimp only
  set b := t - 3
  have ht67 : 67 ≤ t := by
    by_contra hlt
    have hle : 2 ^ t ≤ 2 ^ 66 := Nat.pow_le_pow_right (by omega) (by omega)
    have h66 : 2 ^ 66 < 2 ^ 67 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hb2 : 2 ≤ b := by omega
  have ht_eq : t = b + 3 := by omega
  have hk_cube : 2 ^ (b + 2) < k := by
    have : t - 1 = b + 2 := by omega
    rwa [← this]
  refine ⟨guarded_injective b k hk_cube, ?_, ?_⟩
  · intro h hnc
    exact price_guarded_eq b t k hb2 ht_eq hk_cube h hnc
  · intro h g hnch hncg _
    rcases price_spec_b b hb2 h with ⟨Ch, oh, hLh, hszh, hch⟩
    rcases price_spec_b b hb2 g with ⟨Cg, og, hLg, hszg, hcg⟩
    rcases joint_guarded_circuit b t k ht_eq h g Ch Cg hLh hLg oh og hch hcg with
      ⟨C, hLC, hszC, ih, ig, hcomp⟩
    have hph : priceOf t k (guardedOf b k h) = priceOf b (2 ^ b) h + 2 :=
      price_guarded_eq b t k hb2 ht_eq hk_cube h hnch
    have hpg : priceOf t k (guardedOf b k g) = priceOf b (2 ^ b) g + 2 :=
      price_guarded_eq b t k hb2 ht_eq hk_cube g hncg
    have hle_lup_h : priceOf b (2 ^ b) h ≤
        b + 2 * 2 ^ (b / 4) + 4 * 2 ^ (b - b / 4) +
          ((2 ^ (b / 4) + b / 2 - 1) / (b / 2)) * 2 ^ (b / 2) +
          2 ^ (b - b / 4) * ((2 ^ (b / 4) + b / 2 - 1) / (b / 2)) := by
      rcases lupanov_upper b hb2 h with ⟨Cl, outl, hLl, hszl, hcl⟩
      have h1 : priceOf b (2 ^ b) h ≤ Cl.size := Nat.sInf_le ⟨Cl, hLl, rfl, outl, hcl⟩
      omega
    have hle_lup_g : priceOf b (2 ^ b) g ≤
        b + 2 * 2 ^ (b / 4) + 4 * 2 ^ (b - b / 4) +
          ((2 ^ (b / 4) + b / 2 - 1) / (b / 2)) * 2 ^ (b / 2) +
          2 ^ (b - b / 4) * ((2 ^ (b / 4) + b / 2 - 1) / (b / 2)) := by
      rcases lupanov_upper b hb2 g with ⟨Cl, outl, hLl, hszl, hcl⟩
      have h1 : priceOf b (2 ^ b) g ≤ Cl.size := Nat.sInf_le ⟨Cl, hLl, rfl, outl, hcl⟩
      omega
    have hbudget := lupanov_fits_budget k t hk hkt1 hkt2
    dsimp only at hbudget
    change 2 * (b + 2 * 2 ^ (b / 4) + 4 * 2 ^ (b - b / 4) +
        ((2 ^ (b / 4) + b / 2 - 1) / (b / 2)) * 2 ^ (b / 2) +
        2 ^ (b - b / 4) * ((2 ^ (b / 4) + b / 2 - 1) / (b / 2))) + 3 ≤ 3 * k / (2 * t) at hbudget
    refine ⟨C, hLC, by omega, by omega, ih, ig, hcomp⟩

theorem main :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
      let b := t-3
      let raw := fun (d : Nat) (a : Nat) => List.ofFn (fun j : Fin d => a.testBit j.val) ++ [false,true]
      let legal := fun (d : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
        PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (d+2) C
      let price := fun (d m : Nat) (f : Fin m → Bool) => sInf {v : Nat |
        ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal d C ∧ C.size = v ∧
          ∃ i : Fin (d+2+C.size), ∀ a : Fin m, (C.wires (raw d a.val)).getD i.val false = f a}
      let guarded := fun (h : Fin (2^b) → Bool) (a : Fin k) =>
        (a.val.testBit b && a.val.testBit (b+1)) && h ⟨a.val % (2^b), Nat.mod_lt _ (Nat.two_pow_pos b)⟩
      Function.Injective guarded ∧
        (∀ h, (∃ i j, h i ≠ h j) → price t k (guarded h) = price b (2^b) h + 2) ∧
        ∀ h g, (∃ i j, h i ≠ h j) → (∃ i j, g i ≠ g j) → h ≠ g →
          ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal t C ∧ C.size ≤ 3*k/(2*t) ∧
            C.size + 1 ≤ price t k (guarded h) + price t k (guarded g) ∧
            ∃ i j : Fin (t+2+C.size), ∀ a : Fin k,
              (C.wires (raw t a.val)).getD i.val false = guarded h a ∧
              (C.wires (raw t a.val)).getD j.val false = guarded g a :=
  main_core

end PEqualNP.Outside.L_lib_1655_aux

theorem PEqualNP.Outside.L_lib_1655 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let b := t-3
  let raw := fun (d : Nat) (a : Nat) => List.ofFn (fun j : Fin d => a.testBit j.val) ++ [false,true]
  let legal := fun (d : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (d+2) C
  let price := fun (d m : Nat) (f : Fin m → Bool) => sInf {v : Nat |
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal d C ∧ C.size = v ∧
      ∃ i : Fin (d+2+C.size), ∀ a : Fin m, (C.wires (raw d a.val)).getD i.val false = f a}
  let guarded := fun (h : Fin (2^b) → Bool) (a : Fin k) =>
    (a.val.testBit b && a.val.testBit (b+1)) && h ⟨a.val % (2^b), Nat.mod_lt _ (Nat.two_pow_pos b)⟩
  Function.Injective guarded ∧
    (∀ h, (∃ i j, h i ≠ h j) → price t k (guarded h) = price b (2^b) h + 2) ∧
    ∀ h g, (∃ i j, h i ≠ h j) → (∃ i j, g i ≠ g j) → h ≠ g →
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal t C ∧ C.size ≤ 3*k/(2*t) ∧
        C.size + 1 ≤ price t k (guarded h) + price t k (guarded g) ∧
        ∃ i j : Fin (t+2+C.size), ∀ a : Fin k,
          (C.wires (raw t a.val)).getD i.val false = guarded h a ∧
          (C.wires (raw t a.val)).getD j.val false = guarded g a := by
  exact PEqualNP.Outside.L_lib_1655_aux.main
