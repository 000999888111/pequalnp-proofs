import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1973_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

section CircuitPrimitives

def stepGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def evalGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepGate x

lemma wires_eq_evalGates (C : Circuit) (x : List Bool) :
    C.wires x = evalGates C.gates x := rfl

lemma evalGates_nil (x : List Bool) : evalGates [] x = x := rfl

lemma evalGates_append (gs1 gs2 : List Gate) (x : List Bool) :
    evalGates (gs1 ++ gs2) x = evalGates gs2 (evalGates gs1 x) := by
  simp [evalGates, List.foldl_append]

lemma evalGates_singleton (g : Gate) (x : List Bool) :
    evalGates [g] x = stepGate x g := rfl

lemma evalGates_length (gs : List Gate) (x : List Bool) :
    (evalGates gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalGates]
  | cons g rest ih =>
    simp only [evalGates, List.foldl_cons, List.length_cons]
    rw [show rest.foldl stepGate (stepGate x g) = evalGates rest (stepGate x g) from rfl, ih]
    simp [stepGate]
    omega

lemma evalGates_prefix (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (evalGates gs x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g rest ih =>
    change (evalGates rest (stepGate x g)).getD i false = x.getD i false
    have hi' : i < (stepGate x g).length := by simp [stepGate]; omega
    rw [ih (stepGate x g) hi']
    simp only [stepGate, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma evalGates_getD_append_left (gs1 gs2 : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs1.length) :
    (evalGates (gs1 ++ gs2) x).getD i false = (evalGates gs1 x).getD i false := by
  rw [evalGates_append]
  exact evalGates_prefix gs2 (evalGates gs1 x) i (by rw [evalGates_length]; exact hi)

lemma evalGates_getD_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    (evalGates (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (evalGates gs x).getD i false) := by
  rw [evalGates_append, evalGates_singleton]
  simp only [stepGate, List.getD_eq_getElem?_getD]
  have hlen : (evalGates gs x).length = x.length + gs.length := evalGates_length gs x
  rw [← hlen, List.getElem?_append_right (le_refl _), Nat.sub_self]
  simp

lemma evalGates_gate_eval (n : ℕ) (C : Circuit) (hback : ReadsBack n C)
    (x : List Bool) (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (n + j) false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i => (C.wires x).getD i false) := by
  have hsplit : C.gates = C.gates.take j ++ [C.gates[j]] ++ C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) :=
      List.drop_eq_getElem_cons hj
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  have htk : (C.gates.take j).length = j := List.length_take_of_le (le_of_lt hj)
  rw [wires_eq_evalGates]
  conv_lhs => rw [hsplit]
  rw [evalGates_getD_append_left (C.gates.take j ++ [C.gates[j]]) (C.gates.drop (j + 1)) x (n + j)
    (by rw [hx, List.length_append, htk]; simp)]
  have hsnoc := evalGates_getD_snoc (C.gates.take j) C.gates[j] x
  rw [hx, htk] at hsnoc
  rw [hsnoc]
  congr 1
  apply List.map_congr_left
  intro u hu
  have hu_lt : u < n + j := by
    have hrb := hback j hj u
    have hgat : gateAt C j = C.gates[j] := by
      simp [gateAt, hj]
    rw [hgat] at hrb
    exact hrb hu
  conv_rhs => rw [hsplit, List.append_assoc]
  rw [evalGates_getD_append_left (C.gates.take j) ([C.gates[j]] ++ C.gates.drop (j + 1)) x u
    (by rw [hx, htk]; exact hu_lt)]

def Valid (n : ℕ) (gs : List Gate) : Prop :=
  FanInTwo ⟨gs, 0⟩ ∧ ReadsBack n ⟨gs, 0⟩

lemma valid_nil (n : ℕ) : Valid n [] := by
  refine ⟨fun g hg => by simp at hg, fun j hj => by simp at hj⟩

lemma valid_snoc {n : ℕ} {gs : List Gate} (hv : Valid n gs) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2)
    (hin : ∀ i ∈ g.inputs, i < n + gs.length) :
    Valid n (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    simp only [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with h1 | rfl
    · exact hv.1 g' h1
    · exact ⟨hop, hlen⟩
  · intro j hj u hu
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hgat : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        simp [gateAt, List.getElem?_append_left hlt]
      rw [hgat] at hu
      exact hv.2 j hlt u hu
    · have hj_eq : j = gs.length := by omega
      subst hj_eq
      have hgat : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
        simp [gateAt]
      rw [hgat] at hu
      exact hin u hu

lemma valid_append {n : ℕ} {gs1 gs2 : List Gate} (h1 : Valid n gs1)
    (h2 : Valid (n + gs1.length) gs2) : Valid n (gs1 ++ gs2) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with ha | hb
    · exact h1.1 g ha
    · exact h2.1 g hb
  · intro j hj u hu
    simp only [List.length_append] at hj
    by_cases hlt : j < gs1.length
    · have hgat : gateAt ⟨gs1 ++ gs2, 0⟩ j = gateAt ⟨gs1, 0⟩ j := by
        simp [gateAt, List.getElem?_append_left hlt]
      rw [hgat] at hu
      exact h1.2 j hlt u hu
    · have hlt2 : j - gs1.length < gs2.length := by omega
      have hgat : gateAt ⟨gs1 ++ gs2, 0⟩ j = gateAt ⟨gs2, 0⟩ (j - gs1.length) := by
        simp [gateAt, List.getElem?_append_right (Nat.le_of_not_lt hlt)]
      rw [hgat] at hu
      have := h2.2 (j - gs1.length) hlt2 u hu
      omega

def buildOrList (wFalse : ℕ) : List ℕ → List Gate → List Gate × ℕ
  | [], gs => (gs, wFalse)
  | [w], gs => (gs, w)
  | w :: rest, gs =>
    let res := buildOrList wFalse rest gs
    let gs1 := res.1
    let w1 := res.2
    (gs1 ++ [⟨.or, [w, w1]⟩], gs1.length)

def buildOrListW (n wFalse : ℕ) : List ℕ → List Gate → List Gate × ℕ
  | [], gs => (gs, wFalse)
  | [w], gs => (gs, w)
  | w :: rest, gs =>
    let res := buildOrListW n wFalse rest gs
    let gs1 := res.1
    let w1 := res.2
    (gs1 ++ [⟨.or, [w, w1]⟩], n + gs1.length)

lemma buildOrListW_spec (n wFalse : ℕ) (hwF : wFalse < n) (ws : List ℕ) (gs : List Gate)
    (hv : Valid n gs) (hws : ∀ w ∈ ws, w < n + gs.length) :
    let res := buildOrListW n wFalse ws gs
    ∃ ext : List Gate, res.1 = gs ++ ext ∧ ext.length ≤ ws.length ∧
      Valid n res.1 ∧ res.2 < n + res.1.length ∧
      ∀ x : List Bool, x.length = n → x.getD wFalse false = false →
        (evalGates res.1 x).getD res.2 false = ws.any (fun w => (evalGates gs x).getD w false) := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨[], by simp [buildOrListW], by simp, hv, by simp [buildOrListW]; omega, ?_⟩
    intro x hx hF
    change (evalGates gs x).getD wFalse false = false
    rw [evalGates_prefix gs x wFalse (by omega), hF]
  | cons w rest ih =>
    cases rest with
    | nil =>
      refine ⟨[], by simp [buildOrListW], by simp, hv, ?_, ?_⟩
      · simpa [buildOrListW] using hws w (by simp)
      · intro x hx _; simp [buildOrListW]
    | cons w2 rest2 =>
      have hrest : ∀ u ∈ w2 :: rest2, u < n + gs.length := fun u hu => hws u (by simp [hu])
      obtain ⟨ext1, heq1, hlen1, hv1, hw1, hev1⟩ := ih gs hv hrest
      set res1 := buildOrListW n wFalse (w2 :: rest2) gs
      have hw_lt : w < n + res1.1.length := by
        have := hws w (by simp)
        rw [heq1, List.length_append]; omega
      have hvalid_new : Valid n (res1.1 ++ [⟨.or, [w, res1.2]⟩]) :=
        valid_snoc hv1 ⟨.or, [w, res1.2]⟩ (by simp) (by simp) (by
          intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption)
      refine ⟨ext1 ++ [⟨.or, [w, res1.2]⟩], ?_, ?_, hvalid_new, ?_, ?_⟩
      · simp [buildOrListW, res1, heq1, List.append_assoc]
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen1 ⊢
        omega
      · simp [buildOrListW, res1]
      · intro x hx hF
        change (evalGates (res1.1 ++ [⟨.or, [w, res1.2]⟩]) x).getD (n + res1.1.length) false = _
        rw [← hx, evalGates_getD_snoc]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
          Bool.or_false]
        have hw_eval : (evalGates res1.1 x).getD w false = (evalGates gs x).getD w false := by
          rw [heq1]
          exact evalGates_getD_append_left gs ext1 x w (by rw [hx]; exact hws w (by simp))
        rw [hw_eval, hev1 x hx hF]
        rfl

def buildMinterms (n wTrue : ℕ) : (bits : List ℕ) → List Gate → List Gate × (Fin (2 ^ bits.length) → ℕ)
  | [], gs => (gs, fun _ => wTrue)
  | b :: rest, gs =>
    let res := buildMinterms n wTrue rest gs
    let gs1 := res.1
    let out1 := res.2
    let wNot := n + gs1.length
    let gs2 := gs1 ++ [⟨.not, [b]⟩]
    let m := 2 ^ rest.length
    let newGates := (List.finRange m).map (fun i => ⟨.and, [wNot, out1 i]⟩) ++
                    (List.finRange m).map (fun i => ⟨.and, [b, out1 i]⟩)
    let base := n + gs2.length
    let out2 : Fin (2 ^ (b :: rest).length) → ℕ := fun idx =>
      if idx.val % 2 = 0 then base + idx.val / 2
      else base + m + idx.val / 2
    (gs2 ++ newGates, out2)

lemma buildMinterms_spec (n wTrue : ℕ) (hwT : wTrue < n) (bits : List ℕ) (gs : List Gate)
    (hv : Valid n gs) (hbits : ∀ b ∈ bits, b < n) :
    let res := buildMinterms n wTrue bits gs
    ∃ ext : List Gate, res.1 = gs ++ ext ∧ ext.length ≤ 3 * 2 ^ bits.length ∧
      Valid n res.1 ∧ (∀ idx, res.2 idx < n + res.1.length) ∧
      ∀ x : List Bool, x.length = n → x.getD wTrue false = true →
        ∀ idx : Fin (2 ^ bits.length),
          (evalGates res.1 x).getD (res.2 idx) false =
            decide (∀ j : Fin bits.length, x.getD (bits[j.val]) false = idx.val.testBit j.val) := by
  induction bits generalizing gs with
  | nil =>
    refine ⟨[], by simp [buildMinterms], by simp, hv, fun _ => by simp [buildMinterms]; omega, ?_⟩
    intro x hx hT idx
    change (evalGates gs x).getD wTrue false = _
    rw [evalGates_prefix gs x wTrue (by omega), hT]
    simp
  | cons b rest ih =>
    have hrest : ∀ u ∈ rest, u < n := fun u hu => hbits u (by simp [hu])
    have hb : b < n := hbits b (by simp)
    obtain ⟨ext1, heq1, hlen1, hv1, hout1, hev1⟩ := ih gs hv hrest
    dsimp only [buildMinterms]
    generalize hres1 : buildMinterms n wTrue rest gs = res1 at heq1 hv1 hout1 hev1 ⊢
    rcases res1 with ⟨gs1, out1⟩
    dsimp only at heq1 hv1 hout1 hev1 ⊢
    let wNot := n + gs1.length
    let gs2 := gs1 ++ [⟨.not, [b]⟩]
    let m := 2 ^ rest.length
    let newGates : List Gate := (List.finRange m).map (fun i => ⟨.and, [wNot, out1 i]⟩) ++
                                (List.finRange m).map (fun i => ⟨.and, [b, out1 i]⟩)
    have hv2 : Valid n gs2 := valid_snoc hv1 ⟨.not, [b]⟩ (by simp) (by simp) (by
      intro u hu; simp at hu; subst hu; omega)
    have hlen_ng : newGates.length = 2 * m := by simp [newGates]; omega
    have hv_ng : Valid (n + gs2.length) newGates := by
      refine ⟨?_, ?_⟩
      · intro g hg
        simp only [newGates, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hg
        rcases hg with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact ⟨by simp, by simp⟩
      · intro j hj u hu
        have hj_ng : j < 2 * m := by simpa [hlen_ng] using hj
        have hgat : gateAt ⟨newGates, 0⟩ j = newGates[j] := by simp [gateAt, hj]
        rw [hgat] at hu
        by_cases hj1 : j < m
        · have : newGates[j] = ⟨.and, [wNot, out1 ⟨j, hj1⟩]⟩ := by
            simp [newGates, List.getElem_append_left (show j < ((List.finRange m).map _).length by simp; exact hj1)]
          rw [this] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · simp [wNot, gs2]; omega
          · have := hout1 ⟨j, hj1⟩; simp [gs2]; omega
        · have hj2 : j - m < m := by omega
          have : newGates[j] = ⟨.and, [b, out1 ⟨j - m, hj2⟩]⟩ := by
            simp [newGates, List.getElem_append_right (show ((List.finRange m).map _).length ≤ j by simp; omega)]
          rw [this] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · omega
          · have := hout1 ⟨j - m, hj2⟩; simp [gs2]; omega
    have hv3 : Valid n (gs2 ++ newGates) := valid_append hv2 hv_ng
    refine ⟨ext1 ++ [⟨.not, [b]⟩] ++ newGates, ?_, ?_, hv3, ?_, ?_⟩
    · dsimp only [gs2, wNot, newGates, m]; rw [heq1]; simp [List.append_assoc]
    · simp only [List.length_append, List.length_singleton, hlen_ng, List.length_cons, List.length_nil]
      have hm1 : 1 ≤ m := Nat.one_le_two_pow
      have hp : 2 ^ (rest.length + 1) = 2 * m := by dsimp only [m]; rw [pow_succ]; ring
      change ext1.length ≤ 3 * m at hlen1
      rw [hp]
      linarith only [hlen1, hm1]
    · intro idx
      change (if idx.val % 2 = 0 then n + gs2.length + idx.val / 2 else n + gs2.length + m + idx.val / 2) <
        n + (gs2 ++ newGates).length
      have hdiv : idx.val / 2 < m := by
        have hlt := idx.isLt
        simp only [List.length_cons, pow_succ] at hlt
        dsimp only [m]; omega
      simp only [List.length_append, List.length_singleton, hlen_ng, gs2]
      split_ifs <;> omega
    · intro x hx hT idx
      have hdiv : idx.val / 2 < m := by
        have hlt := idx.isLt
        simp only [List.length_cons, pow_succ] at hlt
        dsimp only [m]; omega
      have hwNot_eval : (evalGates (gs2 ++ newGates) x).getD wNot false = !(x.getD b false) := by
        rw [evalGates_getD_append_left gs2 newGates x wNot (by simp [wNot, gs2, hx])]
        dsimp only [gs2, wNot]
        rw [← hx, evalGates_getD_snoc]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.headD_cons,
          evalGates_prefix gs1 x b (by omega)]
      have hb_eval : (evalGates (gs2 ++ newGates) x).getD b false = x.getD b false :=
        evalGates_prefix (gs2 ++ newGates) x b (by omega)
      have hout1_eval : (evalGates (gs2 ++ newGates) x).getD (out1 ⟨idx.val / 2, hdiv⟩) false =
          decide (∀ j : Fin rest.length, x.getD (rest[j.val]) false = (idx.val / 2).testBit j.val) := by
        rw [evalGates_getD_append_left gs2 newGates x _ (by
          have := hout1 ⟨idx.val / 2, hdiv⟩; simp [gs2, hx]; omega)]
        rw [evalGates_getD_append_left gs1 [⟨.not, [b]⟩] x _ (by rw [hx]; exact hout1 _)]
        exact hev1 x hx hT ⟨idx.val / 2, hdiv⟩
      have hgate_ev : ∀ (pos : ℕ) (hpos : pos < newGates.length),
          (evalGates (gs2 ++ newGates) x).getD (n + gs2.length + pos) false =
            (newGates[pos]).op.eval ((newGates[pos]).inputs.map fun i => (evalGates (gs2 ++ newGates) x).getD i false) := by
        intro pos hpos
        have h1 := evalGates_gate_eval n ⟨gs2 ++ newGates, 0⟩ hv3.2 x hx (gs2.length + pos)
          (by dsimp only [gs2]; simp only [List.length_append, List.length_singleton]; omega)
        simp only [wires_eq_evalGates, List.getElem_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left] at h1
        simpa [Nat.add_assoc] using h1
      have hbit0 : idx.val.testBit 0 = decide (idx.val % 2 = 1) := by simp [Nat.testBit_zero]
      have hbit_succ : ∀ j : ℕ, idx.val.testBit (j + 1) = (idx.val / 2).testBit j := by
        intro j; rw [Nat.testBit_succ]
      change (evalGates (gs2 ++ newGates) x).getD
        (if idx.val % 2 = 0 then n + gs2.length + idx.val / 2 else n + gs2.length + m + idx.val / 2) false = _
      by_cases hmod : idx.val % 2 = 0
      · simp only [hmod, ↓reduceIte]
        rw [hgate_ev (idx.val / 2) (by rw [hlen_ng]; omega)]
        have hget : newGates[idx.val / 2]'(by rw [hlen_ng]; omega) = ⟨.and, [wNot, out1 ⟨idx.val / 2, hdiv⟩]⟩ := by
          simp [newGates, List.getElem_append_left (show idx.val / 2 < ((List.finRange m).map _).length by simp; exact hdiv)]
        rw [hget]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
          Bool.and_true, hwNot_eval, hout1_eval]
        by_cases hxb : x.getD b false = false
        · simp only [hxb, Bool.not_false, Bool.true_and]
          apply decide_eq_decide.mpr
          constructor
          · intro hall j
            cases j using Fin.cases with
            | zero =>
              have hne1 : idx.val % 2 ≠ 1 := by omega
              simp only [Fin.val_zero, List.getElem_cons_zero, hxb, hbit0, hne1, decide_false]
            | succ j' => simpa [hbit_succ] using hall j'
          · intro hall j'
            simpa [hbit_succ] using hall j'.succ
        · have hxb' : x.getD b false = true := Bool.eq_true_of_not_eq_false hxb
          simp only [hxb', Bool.not_true, Bool.false_and]
          symm; rw [decide_eq_false_iff_not]
          intro hall
          have h0 := hall ⟨0, by simp⟩
          have hne1 : idx.val % 2 ≠ 1 := by omega
          simp only [List.getElem_cons_zero, hxb', hbit0, hne1, decide_false] at h0
          exact Bool.noConfusion h0
      · simp only [hmod, ↓reduceIte]
        have hmod1 : idx.val % 2 = 1 := by omega
        rw [Nat.add_assoc (n + gs2.length) m, hgate_ev (m + idx.val / 2) (by rw [hlen_ng]; omega)]
        have hget : newGates[m + idx.val / 2]'(by rw [hlen_ng]; omega) = ⟨.and, [b, out1 ⟨idx.val / 2, hdiv⟩]⟩ := by
          simp [newGates, List.getElem_append_right (show ((List.finRange m).map _).length ≤ m + idx.val / 2 by simp)]
        rw [hget]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
          Bool.and_true, hb_eval, hout1_eval]
        by_cases hxb : x.getD b false = true
        · simp only [hxb, Bool.true_and]
          apply decide_eq_decide.mpr
          constructor
          · intro hall j
            cases j using Fin.cases with
            | zero => simp only [Fin.val_zero, List.getElem_cons_zero, hxb, hbit0, hmod1, decide_true]
            | succ j' => simpa [hbit_succ] using hall j'
          · intro hall j'
            simpa [hbit_succ] using hall j'.succ
        · have hxb' : x.getD b false = false := Bool.eq_false_of_not_eq_true hxb
          simp only [hxb', Bool.false_and]
          symm; rw [decide_eq_false_iff_not]
          intro hall
          have h0 := hall ⟨0, by simp⟩
          simp only [List.getElem_cons_zero, hxb', hbit0, hmod1, decide_true] at h0
          exact Bool.noConfusion h0

def buildSubsetsOr (n wFalse : ℕ) : (ws : List ℕ) → List Gate → List Gate × (Fin (2 ^ ws.length) → ℕ)
  | [], gs => (gs, fun _ => wFalse)
  | w :: rest, gs =>
    let res := buildSubsetsOr n wFalse rest gs
    let gs1 := res.1
    let out1 := res.2
    let m := 2 ^ rest.length
    let newGates := (List.finRange m).map (fun i => ⟨.or, [w, out1 i]⟩)
    let base := n + gs1.length
    let out2 : Fin (2 ^ (w :: rest).length) → ℕ := fun idx =>
      if idx.val % 2 = 0 then out1 ⟨idx.val / 2, by
        have hlt := idx.isLt; simp only [List.length_cons, pow_succ] at hlt; omega⟩
      else base + idx.val / 2
    (gs1 ++ newGates, out2)

lemma buildSubsetsOr_spec (n wFalse : ℕ) (hwF : wFalse < n) (ws : List ℕ) (gs : List Gate)
    (hv : Valid n gs) (hws : ∀ w ∈ ws, w < n + gs.length) :
    let res := buildSubsetsOr n wFalse ws gs
    ∃ ext : List Gate, res.1 = gs ++ ext ∧ ext.length ≤ 2 ^ ws.length ∧
      Valid n res.1 ∧ (∀ idx, res.2 idx < n + res.1.length) ∧
      ∀ x : List Bool, x.length = n → x.getD wFalse false = false →
        ∀ idx : Fin (2 ^ ws.length),
          (evalGates res.1 x).getD (res.2 idx) false =
            decide (∃ j : Fin ws.length, idx.val.testBit j.val = true ∧ (evalGates gs x).getD (ws[j.val]) false = true) := by
  induction ws generalizing gs with
  | nil =>
    refine ⟨[], by simp [buildSubsetsOr], by simp, hv, fun _ => by simp [buildSubsetsOr]; omega, ?_⟩
    intro x hx hF idx
    change (evalGates gs x).getD wFalse false = _
    rw [evalGates_prefix gs x wFalse (by omega), hF]
    simp
  | cons w rest ih =>
    have hrest : ∀ u ∈ rest, u < n + gs.length := fun u hu => hws u (by simp [hu])
    have hw : w < n + gs.length := hws w (by simp)
    obtain ⟨ext1, heq1, hlen1, hv1, hout1, hev1⟩ := ih gs hv hrest
    dsimp only [buildSubsetsOr]
    generalize hres1 : buildSubsetsOr n wFalse rest gs = res1 at heq1 hv1 hout1 hev1 ⊢
    rcases res1 with ⟨gs1, out1⟩
    dsimp only at heq1 hv1 hout1 hev1 ⊢
    let m := 2 ^ rest.length
    let newGates : List Gate := (List.finRange m).map (fun i => ⟨.or, [w, out1 i]⟩)
    have hlen_ng : newGates.length = m := by simp [newGates]
    have hv_ng : Valid (n + gs1.length) newGates := by
      refine ⟨?_, ?_⟩
      · intro g hg
        simp only [newGates, List.mem_map, List.mem_finRange, true_and] at hg
        rcases hg with ⟨i, rfl⟩
        exact ⟨by simp, by simp⟩
      · intro j hj u hu
        have hjm : j < m := by simpa [hlen_ng] using hj
        have hgat : gateAt ⟨newGates, 0⟩ j = newGates[j] := by simp [gateAt, hj]
        rw [hgat] at hu
        have hget : newGates[j] = ⟨.or, [w, out1 ⟨j, hjm⟩]⟩ := by simp [newGates]
        rw [hget] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · rw [heq1, List.length_append]; omega
        · have := hout1 ⟨j, hjm⟩; omega
    have hv2 : Valid n (gs1 ++ newGates) := valid_append hv1 hv_ng
    refine ⟨ext1 ++ newGates, ?_, ?_, hv2, ?_, ?_⟩
    · dsimp only [newGates]; rw [heq1, List.append_assoc]
    · simp only [List.length_append, hlen_ng, List.length_cons]
      dsimp only [m] at *
      rw [pow_succ]
      omega
    · intro idx
      have hdiv : idx.val / 2 < m := by
        have hlt := idx.isLt; simp only [List.length_cons, pow_succ] at hlt; dsimp only [m]; omega
      change (if idx.val % 2 = 0 then out1 ⟨idx.val / 2, hdiv⟩ else n + gs1.length + idx.val / 2) <
        n + (gs1 ++ newGates).length
      rw [List.length_append, hlen_ng]
      split_ifs
      · have := hout1 ⟨idx.val / 2, hdiv⟩; omega
      · omega
    · intro x hx hF idx
      have hdiv : idx.val / 2 < m := by
        have hlt := idx.isLt; simp only [List.length_cons, pow_succ] at hlt; dsimp only [m]; omega
      have hw_eval : (evalGates (gs1 ++ newGates) x).getD w false = (evalGates gs x).getD w false := by
        rw [heq1, List.append_assoc]
        exact evalGates_getD_append_left gs (ext1 ++ newGates) x w (by rw [hx]; exact hw)
      have hout1_eval : (evalGates (gs1 ++ newGates) x).getD (out1 ⟨idx.val / 2, hdiv⟩) false =
          decide (∃ j : Fin rest.length, (idx.val / 2).testBit j.val = true ∧ (evalGates gs x).getD (rest[j.val]) false = true) := by
        rw [evalGates_getD_append_left gs1 newGates x _ (by rw [hx]; exact hout1 _)]
        exact hev1 x hx hF ⟨idx.val / 2, hdiv⟩
      have hbit0 : idx.val.testBit 0 = decide (idx.val % 2 = 1) := by simp [Nat.testBit_zero]
      have hbit_succ : ∀ j : ℕ, idx.val.testBit (j + 1) = (idx.val / 2).testBit j := fun j => Nat.testBit_succ _ _
      change (evalGates (gs1 ++ newGates) x).getD
        (if idx.val % 2 = 0 then out1 ⟨idx.val / 2, hdiv⟩ else n + gs1.length + idx.val / 2) false = _
      by_cases hmod : idx.val % 2 = 0
      · simp only [hmod, ↓reduceIte, hout1_eval]
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨j, hj1, hj2⟩
          exact ⟨j.succ, by simpa [hbit_succ] using hj1, hj2⟩
        · rintro ⟨j, hj1, hj2⟩
          cases j using Fin.cases with
          | zero => simp [hbit0, hmod] at hj1
          | succ j' => exact ⟨j', by simpa [hbit_succ] using hj1, hj2⟩
      · simp only [hmod, ↓reduceIte]
        have hmod1 : idx.val % 2 = 1 := by omega
        have h1 := evalGates_gate_eval n ⟨gs1 ++ newGates, 0⟩ hv2.2 x hx (gs1.length + idx.val / 2)
          (by rw [List.length_append, hlen_ng]; omega)
        simp only [wires_eq_evalGates, List.getElem_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left] at h1
        have hget : newGates[idx.val / 2]'(by rw [hlen_ng]; exact hdiv) = ⟨.or, [w, out1 ⟨idx.val / 2, hdiv⟩]⟩ := by
          simp [newGates]
        rw [← Nat.add_assoc] at h1
        rw [h1, hget]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
          Bool.or_false, hw_eval, hout1_eval]
        by_cases hwx : (evalGates gs x).getD w false = true
        · simp only [hwx, Bool.true_or]
          symm; rw [decide_eq_true_eq]
          exact ⟨⟨0, by simp⟩, by simp [hbit0, hmod1], hwx⟩
        · have hwx' : (evalGates gs x).getD w false = false := by cases h : (evalGates gs x).getD w false <;> simp_all
          simp only [hwx', Bool.false_or]
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨j, hj1, hj2⟩
            exact ⟨j.succ, by simpa [hbit_succ] using hj1, hj2⟩
          · rintro ⟨j, hj1, hj2⟩
            cases j using Fin.cases with
            | zero => simp only [Fin.val_zero, List.getElem_cons_zero] at hj2; rw [hwx'] at hj2; cases hj2
            | succ j' => exact ⟨j', by simpa [hbit_succ] using hj1, hj2⟩

end CircuitPrimitives

section Lupanov

lemma lupanov_interval {k t n : ℕ} (ht : k ≤ 2 ^ t) (hn : t + 2 ≤ n)
    (input : Fin k → List Bool)
    (hinput_len : ∀ i : Fin k, (input i).length = n)
    (hinput_bit : ∀ (i : Fin k) (j : Fin t), (input i).getD j.val false = i.val.testBit j.val)
    (hinput_false : ∀ i : Fin k, (input i).getD t false = false)
    (hinput_true : ∀ i : Fin k, (input i).getD (t + 1) false = true)
    (q sL lo hi : ℕ) (hq : q < t) (hsL : 0 < sL) (hlo : lo ≤ hi) (hhi : hi ≤ k)
    (f : Fin k → Bool)
    (hsupp : ∀ i : Fin k, ¬ (lo ≤ i.val ∧ i.val < hi) → f i = false) :
    let p := (2 ^ q + sL - 1) / sL
    let A := hi / 2 ^ q - lo / 2 ^ q + 1
    ∃ (C : Circuit) (wOut : Fin (n + C.size)),
      FanInTwo C ∧ ReadsBack n C ∧
      C.size ≤ 3 * 2 ^ q + 3 * 2 ^ (t - q) + p * 2 ^ sL + A * (p + 2) ∧
      ∀ i : Fin k, (C.wires (input i)).getD wOut.val false = f i := by
  intro p A
  let lowBits : List ℕ := List.range q
  let highBits : List ℕ := (List.range (t - q)).map (fun j => q + j)
  have hlow_lt : ∀ b ∈ lowBits, b < n := by intro b hb; simp [lowBits] at hb; omega
  have hhigh_lt : ∀ b ∈ highBits, b < n := by intro b hb; simp [highBits] at hb; rcases hb with ⟨j, hj, rfl⟩; omega
  have hlow_len : lowBits.length = q := List.length_range
  have hhigh_len : highBits.length = t - q := by simp [highBits]
  obtain ⟨ext1, heq1, hlen1, hv1, hout1, hev1⟩ :=
    buildMinterms_spec n (t + 1) (by omega) lowBits [] (valid_nil n) hlow_lt
  set gs1 := (buildMinterms n (t + 1) lowBits []).1
  set lowM := (buildMinterms n (t + 1) lowBits []).2
  obtain ⟨ext2, heq2, hlen2, hv2, hout2, hev2⟩ :=
    buildMinterms_spec n (t + 1) (by omega) highBits gs1 hv1 hhigh_lt
  set gs2 := (buildMinterms n (t + 1) highBits gs1).1
  set highM := (buildMinterms n (t + 1) highBits gs1).2
  have hgs2_len : gs2.length ≤ 3 * 2 ^ q + 3 * 2 ^ (t - q) := by
    rw [heq2, heq1]; simp only [List.nil_append, List.length_append]
    rw [hlow_len] at hlen1; rw [hhigh_len] at hlen2; omega
  have hlowM_ev : ∀ (i : Fin k) (idx : Fin (2 ^ lowBits.length)),
      (evalGates gs2 (input i)).getD (lowM idx) false = decide (i.val % 2 ^ q = idx.val) := by
    intro i idx
    rw [heq2, evalGates_getD_append_left gs1 ext2 (input i) (lowM idx) (by rw [hinput_len]; exact hout1 idx)]
    rw [hev1 (input i) (hinput_len i) (hinput_true i) idx]
    apply decide_eq_decide.mpr
    have hidx_lt : idx.val < 2 ^ q := by rw [← hlow_len]; exact idx.isLt
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < q
      · have hj' : j < lowBits.length := by rw [hlow_len]; exact hj
        have h0 := hall ⟨j, hj'⟩
        have hget : lowBits[j]'hj' = j := by simp [lowBits]
        rw [hget, hinput_bit i ⟨j, by omega⟩] at h0
        rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, h0]
      · have h1 : (i.val % 2 ^ q).testBit j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity)))
            (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))
        have h2 : idx.val.testBit j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hidx_lt (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))
        rw [h1, h2]
    · intro heq j
      have hj : j.val < q := by rw [← hlow_len]; exact j.isLt
      have hget : lowBits[j.val] = j.val := by simp [lowBits]
      rw [hget, hinput_bit i ⟨j.val, by omega⟩, ← heq, Nat.testBit_mod_two_pow,
        decide_eq_true hj, Bool.true_and]
  have hhighM_ev : ∀ (i : Fin k) (idx : Fin (2 ^ highBits.length)),
      (evalGates gs2 (input i)).getD (highM idx) false = decide (i.val / 2 ^ q = idx.val) := by
    intro i idx
    rw [hev2 (input i) (hinput_len i) (hinput_true i) idx]
    apply decide_eq_decide.mpr
    have hidx_lt : idx.val < 2 ^ (t - q) := by rw [← hhigh_len]; exact idx.isLt
    have hdiv_lt : i.val / 2 ^ q < 2 ^ (t - q) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by positivity))]
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hq)]
      exact lt_of_lt_of_le i.isLt ht
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < t - q
      · have hj' : j < highBits.length := by rw [hhigh_len]; exact hj
        have h0 := hall ⟨j, hj'⟩
        have hget : highBits[j]'hj' = q + j := by simp [highBits]
        rw [hget, hinput_bit i ⟨q + j, by omega⟩] at h0
        rw [Nat.testBit_div_two_pow, add_comm, h0]
      · have h1 : (i.val / 2 ^ q).testBit j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hdiv_lt (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))
        have h2 : idx.val.testBit j = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hidx_lt (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)))
        rw [h1, h2]
    · intro heq j
      have hj : j.val < t - q := by rw [← hhigh_len]; exact j.isLt
      have hget : highBits[j.val] = q + j.val := by simp [highBits]
      rw [hget, hinput_bit i ⟨q + j.val, by omega⟩, ← heq, Nat.testBit_div_two_pow]
      simp only [Fin.val_mk]; congr 1; omega
  let stripList : ℕ → List ℕ := fun j =>
    (List.range sL).filterMap (fun r =>
      if h : j * sL + r < 2 ^ lowBits.length then some (lowM ⟨j * sL + r, h⟩) else none)
  have hstrip_len : ∀ j, (stripList j).length ≤ sL := fun j => by
    calc (stripList j).length ≤ (List.range sL).length := List.length_filterMap_le _ _
      _ = sL := List.length_range
  have hstrip_lt : ∀ j w, w ∈ stripList j → w < n + gs2.length := by
    intro j w hw
    simp only [stripList, List.mem_filterMap, List.mem_range] at hw
    rcases hw with ⟨r, _, hsome⟩
    split_ifs at hsome with hlt
    · simp only [Option.some.injEq] at hsome; subst hsome
      have h1 := hout1 ⟨j * sL + r, hlt⟩
      have h2 := congrArg List.length heq2
      rw [List.length_append] at h2; omega
  have hbuildStrips : ∀ m : ℕ, ∃ (gs3 : List Gate) (ext3 : List Gate)
      (sout : ∀ j < m, Fin (2 ^ (stripList j).length) → ℕ),
      gs3 = gs2 ++ ext3 ∧ ext3.length ≤ m * 2 ^ sL ∧ Valid n gs3 ∧
      (∀ j (hj : j < m) idx, sout j hj idx < n + gs3.length) ∧
      (∀ j (hj : j < m) idx (i : Fin k),
        (evalGates gs3 (input i)).getD (sout j hj idx) false =
          decide (∃ r : Fin (stripList j).length, idx.val.testBit r.val = true ∧
            (evalGates gs2 (input i)).getD ((stripList j)[r.val]) false = true)) := by
    intro m
    induction m with
    | zero =>
      exact ⟨gs2, [], fun _ hj => absurd hj (Nat.not_lt_zero _), by simp, by simp, hv2,
        fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ s ih =>
      obtain ⟨gs_s, ext_s, sout_s, heq_s, hlen_s, hv_s, hout_s, hev_s⟩ := ih
      have hws_s : ∀ w ∈ stripList s, w < n + gs_s.length := by
        intro w hw; have := hstrip_lt s w hw; rw [heq_s, List.length_append]; omega
      obtain ⟨ext_new, heq_new, hlen_new, hv_new, hout_new, hev_new⟩ :=
        buildSubsetsOr_spec n t (by omega) (stripList s) gs_s hv_s hws_s
      set res_new := buildSubsetsOr n t (stripList s) gs_s
      refine ⟨res_new.1, ext_s ++ ext_new,
        fun j hj => if hjs : j < s then sout_s j hjs else
          (show j = s by omega) ▸ res_new.2,
        ?_, ?_, hv_new, ?_, ?_⟩
      · rw [heq_new, heq_s, List.append_assoc]
      · rw [List.length_append]
        have h2le : 2 ^ (stripList s).length ≤ 2 ^ sL := Nat.pow_le_pow_right (by norm_num : 0 < 2) (hstrip_len s)
        have hmul : (s + 1) * 2 ^ sL = s * 2 ^ sL + 2 ^ sL := by ring
        omega
      · intro j hj idx
        dsimp only
        split_ifs with hjs
        · have := hout_s j hjs idx; rw [heq_new, List.length_append]; omega
        · have hjeq : j = s := by omega
          subst hjeq
          exact hout_new idx
      · intro j hj idx i
        dsimp only
        split_ifs with hjs
        · rw [heq_new, evalGates_getD_append_left gs_s ext_new (input i) _ (by rw [hinput_len]; exact hout_s j hjs idx)]
          exact hev_s j hjs idx i
        · have hjeq : j = s := by omega
          subst hjeq
          have h0 := hev_new (input i) (hinput_len i) (hinput_false i) idx
          rw [h0]
          apply decide_eq_decide.mpr
          constructor <;> (rintro ⟨r, hr1, hr2⟩; refine ⟨r, hr1, ?_⟩)
          · rw [heq_s, evalGates_getD_append_left gs2 ext_s (input i) _ (by rw [hinput_len]; exact hstrip_lt j _ (List.getElem_mem _))] at hr2
            exact hr2
          · rw [heq_s, evalGates_getD_append_left gs2 ext_s (input i) _ (by rw [hinput_len]; exact hstrip_lt j _ (List.getElem_mem _))]
            exact hr2
  obtain ⟨gs3, ext3, sout, heq3, hlen3, hv3, hout3, hev3⟩ := hbuildStrips p
  have hstrip_exact : ∀ (j : ℕ) (r : ℕ) (hjr : j * sL + r < 2 ^ q) (hr : r < sL),
      ∃ r' : Fin (stripList j).length, (stripList j)[r'.val] = lowM ⟨j * sL + r, by rw [hlow_len]; exact hjr⟩ := by
    intro j r hjr hr
    have hmem : lowM ⟨j * sL + r, by rw [hlow_len]; exact hjr⟩ ∈ stripList j := by
      simp only [stripList, List.mem_filterMap, List.mem_range]
      refine ⟨r, hr, ?_⟩
      simp [show j * sL + r < 2 ^ lowBits.length by rw [hlow_len]; exact hjr]
    obtain ⟨idx, hlt, hidx⟩ := List.getElem_of_mem hmem
    exact ⟨⟨idx, hlt⟩, hidx⟩
  have hstrip_mem_val : ∀ (j : ℕ) (r' : Fin (stripList j).length),
      ∃ b : Fin (2 ^ lowBits.length), (stripList j)[r'.val] = lowM b := by
    intro j r'
    have hmem : (stripList j)[r'.val] ∈ stripList j := List.getElem_mem _
    simp only [stripList, List.mem_filterMap, List.mem_range] at hmem
    rcases hmem with ⟨r, _, hsome⟩
    split_ifs at hsome with hlt
    · simp only [Option.some.injEq] at hsome
      exact ⟨⟨j * sL + r, hlt⟩, hsome.symm⟩
  have hbuildBlocks : ∀ (m : ℕ), ∃ (gs4 : List Gate) (ext4 : List Gate) (blkW : List ℕ),
      gs4 = gs3 ++ ext4 ∧ ext4.length ≤ m * (p + 1) ∧ blkW.length ≤ m ∧ Valid n gs4 ∧
      (∀ w ∈ blkW, w < n + gs4.length) ∧
      (∀ i : Fin k, blkW.any (fun w => (evalGates gs4 (input i)).getD w false) =
        decide (lo / 2 ^ q ≤ i.val / 2 ^ q ∧ i.val / 2 ^ q < lo / 2 ^ q + m ∧ f i = true)) := by
    intro m
    induction m with
    | zero =>
      exact ⟨gs3, [], [], by simp, by simp, by simp, hv3, fun _ h => by simp at h, fun i => by simp; omega⟩
    | succ s ih =>
      obtain ⟨gs_s, ext_s, blkW_s, heq_s, hlen_s, hblen_s, hv_s, hbw_s, hev_s⟩ := ih
      let a := lo / 2 ^ q + s
      by_cases ha : a < 2 ^ highBits.length
      · let maskPred : ∀ (j : ℕ), Fin (stripList j).length → Bool := fun j r =>
          decide (∃ (r0 : ℕ) (_ : r0 < sL) (h2 : j * sL + r0 < 2 ^ q),
            (stripList j)[r.val] = lowM ⟨j * sL + r0, by rw [hlow_len]; exact h2⟩ ∧
            ∃ hk : a * 2 ^ q + (j * sL + r0) < k, f ⟨a * 2 ^ q + (j * sL + r0), hk⟩ = true)
        let maskOf : ∀ j (hj : j < p), Fin (2 ^ (stripList j).length) := fun j _ =>
          let val : ℕ := ∑ r : Fin (stripList j).length, if maskPred j r then 2 ^ r.val else 0
          ⟨val, by
            have hle : val ≤ ∑ r : Fin (stripList j).length, 2 ^ r.val := by
              apply Finset.sum_le_sum; intro r _; split_ifs <;> simp
            have hsum2 : ∀ d : ℕ, (∑ r ∈ Finset.range d, 2 ^ r) + 1 = 2 ^ d := by
              intro d; induction d with
              | zero => simp
              | succ d' ihd => rw [Finset.sum_range_succ, pow_succ]; omega
            have hfin : (∑ r : Fin (stripList j).length, 2 ^ r.val) = ∑ r ∈ Finset.range (stripList j).length, 2 ^ r :=
              Fin.sum_univ_eq_sum_range (fun r => 2 ^ r) _
            have := hsum2 (stripList j).length
            omega⟩
        have hmask_bit : ∀ (j : ℕ) (hj : j < p) (r : Fin (stripList j).length),
            (maskOf j hj).val.testBit r.val = maskPred j r := by
          intro j hj r
          have hbit_sum : ∀ (d : ℕ) (P : ℕ → Bool) (idx : ℕ),
              (∑ u ∈ Finset.range d, if P u then 2 ^ u else 0).testBit idx =
                if idx < d then P idx else false := by
            intro d P idx
            induction d with
            | zero => simp
            | succ d' ihd =>
              rw [Finset.sum_range_succ]
              have hlt_s : (∑ u ∈ Finset.range d', if P u then 2 ^ u else 0) < 2 ^ d' := by
                have h1 : (∑ u ∈ Finset.range d', if P u then 2 ^ u else 0) ≤ ∑ u ∈ Finset.range d', 2 ^ u := by
                  apply Finset.sum_le_sum; intro u _; split_ifs <;> simp
                have hsum2 : ∀ e, (∑ u ∈ Finset.range e, 2 ^ u) + 1 = 2 ^ e := by
                  intro e; induction e with | zero => simp | succ e' ihe => rw [Finset.sum_range_succ, pow_succ]; omega
                have := hsum2 d'; omega
              by_cases hPd : P d' = true
              · simp only [hPd, ↓reduceIte]
                by_cases hidx : idx = d'
                · subst hidx
                  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.pos_of_ne_zero (by positivity)),
                    Nat.div_eq_of_lt hlt_s]; simp [hPd]
                · by_cases hlt' : idx < d'
                  · have h2d : 2 ^ d' = 2 ^ (d' - idx) * 2 ^ idx := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
                    have hdiv : ((∑ u ∈ Finset.range d', if P u then 2 ^ u else 0) + 2 ^ d') / 2 ^ idx =
                        (∑ u ∈ Finset.range d', if P u then 2 ^ u else 0) / 2 ^ idx + 2 ^ (d' - idx) := by
                      rw [h2d, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by positivity))]
                    have hev : 2 ∣ 2 ^ (d' - idx) := dvd_pow_self 2 (by omega)
                    rcases hev with ⟨c, hc⟩
                    have htb : ((∑ u ∈ Finset.range d', if P u then 2 ^ u else 0) + 2 ^ d').testBit idx =
                        (∑ u ∈ Finset.range d', if P u then 2 ^ u else 0).testBit idx := by
                      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
                        hdiv, hc, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
                        Nat.add_mul_mod_self_left]
                    rw [htb, ihd]; simp [hlt', show idx < d' + 1 by omega]
                  · have h1 : ((∑ u ∈ Finset.range d', if P u then 2 ^ u else 0) + 2 ^ d').testBit idx = false :=
                      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by rw [pow_succ]; omega)
                        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show d' + 1 ≤ idx by omega)))
                    rw [h1]; simp [show ¬ idx < d' + 1 by omega]
              · simp only [hPd, Bool.false_eq_true, ↓reduceIte, add_zero, ihd]
                by_cases hlt' : idx < d'
                · simp [hlt', show idx < d' + 1 by omega]
                · by_cases hidx : idx = d'
                  · subst hidx; simp [hPd]
                  · simp [hlt', show ¬ idx < d' + 1 by omega]
          let P : ℕ → Bool := fun u =>
            if hu : u < (stripList j).length then maskPred j ⟨u, hu⟩ else false
          have hval_eq : (maskOf j hj).val = ∑ u ∈ Finset.range (stripList j).length, if P u then 2 ^ u else 0 := by
            change (∑ u : Fin (stripList j).length, if maskPred j u then 2 ^ u.val else 0) = _
            have h1 : (∑ u : Fin (stripList j).length, if maskPred j u then 2 ^ u.val else 0) =
                ∑ u : Fin (stripList j).length, if P u.val then 2 ^ u.val else 0 := by
              apply Finset.sum_congr rfl; intro u _; simp [P, u.isLt]
            rw [h1, Fin.sum_univ_eq_sum_range (fun u => if P u then 2 ^ u else 0)]
          rw [hval_eq, hbit_sum (stripList j).length P r.val]
          simp [P, r.isLt]
        let stripWires : List ℕ := (List.finRange p).map (fun j => sout j.val j.isLt (maskOf j.val j.isLt))
        have hsw_len : stripWires.length = p := by simp [stripWires]
        have hsw_lt : ∀ w ∈ stripWires, w < n + gs_s.length := by
          intro w hw
          simp only [stripWires, List.mem_map, List.mem_finRange, true_and] at hw
          rcases hw with ⟨j, rfl⟩
          have := hout3 j.val j.isLt (maskOf j.val j.isLt)
          rw [heq_s, List.length_append]; omega
        obtain ⟨ext_or, heq_or, hlen_or, hv_or, hw_or, hev_or⟩ :=
          buildOrListW_spec n t (by omega) stripWires gs_s hv_s hsw_lt
        set res_or := buildOrListW n t stripWires gs_s
        have hhigh_lt' : highM ⟨a, ha⟩ < n + res_or.1.length := by
          have := hout2 ⟨a, ha⟩
          rw [heq_or, heq_s, heq3, List.length_append, List.length_append, List.length_append]; omega
        let wBlk := n + res_or.1.length
        let gs_new := res_or.1 ++ [⟨.and, [highM ⟨a, ha⟩, res_or.2]⟩]
        have hv_new : Valid n gs_new := valid_snoc hv_or ⟨.and, [highM ⟨a, ha⟩, res_or.2]⟩
          (by simp) (by simp) (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption)
        refine ⟨gs_new, ext_s ++ ext_or ++ [⟨.and, [highM ⟨a, ha⟩, res_or.2]⟩], wBlk :: blkW_s,
          ?_, ?_, ?_, hv_new, ?_, ?_⟩
        · dsimp only [gs_new]; rw [heq_or, heq_s]; simp [List.append_assoc]
        · simp only [List.length_append, List.length_singleton]
          rw [hsw_len] at hlen_or
          have : (s + 1) * (p + 1) = s * (p + 1) + (p + 1) := by ring
          omega
        · simp; omega
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hmem
          · simp [wBlk, gs_new]
          · have := hbw_s w hmem
            simp only [gs_new, res_or, heq_or, List.length_append, List.length_singleton]; omega
        · intro i
          simp only [List.any_cons]
          have hprev : blkW_s.any (fun w => (evalGates gs_new (input i)).getD w false) =
              blkW_s.any (fun w => (evalGates gs_s (input i)).getD w false) := by
            have hany_congr : ∀ (l : List ℕ), (∀ w ∈ l, (evalGates gs_new (input i)).getD w false =
                (evalGates gs_s (input i)).getD w false) →
                l.any (fun w => (evalGates gs_new (input i)).getD w false) =
                l.any (fun w => (evalGates gs_s (input i)).getD w false) := by
              intro l hl; induction l with
              | nil => rfl
              | cons u t iht =>
                simp only [List.any_cons, hl u (by simp), iht (fun w hw => hl w (by simp [hw]))]
            apply hany_congr; intro w hw
            have hlt := hbw_s w hw
            dsimp only [gs_new]
            rw [heq_or, List.append_assoc]
            exact evalGates_getD_append_left gs_s (ext_or ++ [⟨.and, [highM ⟨a, ha⟩, res_or.2]⟩]) (input i) w
              (by rw [hinput_len]; exact hlt)
          rw [hprev, hev_s i]
          have hwBlk_eval : (evalGates gs_new (input i)).getD wBlk false =
              decide (i.val / 2 ^ q = a ∧ f i = true) := by
            dsimp only [gs_new, wBlk]
            rw [← hinput_len i, evalGates_getD_snoc]
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
              Bool.and_true]
            have hhi_ev : (evalGates res_or.1 (input i)).getD (highM ⟨a, ha⟩) false =
                decide (i.val / 2 ^ q = a) := by
              rw [heq_or, heq_s, heq3, List.append_assoc, List.append_assoc,
                evalGates_getD_append_left gs2 (ext3 ++ (ext_s ++ ext_or)) (input i) _ (by rw [hinput_len]; exact hout2 _)]
              exact hhighM_ev i ⟨a, ha⟩
            rw [hhi_ev, hev_or (input i) (hinput_len i) (hinput_false i)]
            by_cases hia : i.val / 2 ^ q = a
            · simp only [hia, decide_true, Bool.true_and, true_and]
              have hsw_ev : stripWires.any (fun w => (evalGates gs_s (input i)).getD w false) = f i := by
                have hiff : (stripWires.any (fun w => (evalGates gs_s (input i)).getD w false) = true) ↔ f i = true := by
                  simp only [stripWires, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
                    Function.comp_apply]
                  constructor
                  · rintro ⟨j, hj_ev⟩
                    rw [heq_s, evalGates_getD_append_left gs3 ext_s (input i) _ (by rw [hinput_len]; exact hout3 j.val j.isLt _)] at hj_ev
                    rw [hev3 j.val j.isLt (maskOf j.val j.isLt) i, decide_eq_true_eq] at hj_ev
                    rcases hj_ev with ⟨r, hr_bit, hr_ev⟩
                    rw [hmask_bit j.val j.isLt r] at hr_bit
                    dsimp only [maskPred] at hr_bit
                    rw [decide_eq_true_eq] at hr_bit
                    rcases hr_bit with ⟨r0, _, hr0_lt, hget_eq, hk_lt, hf_true⟩
                    rw [hget_eq, hlowM_ev i, decide_eq_true_eq] at hr_ev
                    have hieq : i = ⟨a * 2 ^ q + (j.val * sL + r0), hk_lt⟩ := by
                      apply Fin.ext
                      have hdm := Nat.div_add_mod i.val (2 ^ q)
                      rw [hia, hr_ev] at hdm
                      linarith
                    rwa [hieq]
                  · intro hf_true
                    let b0 := i.val % 2 ^ q
                    have hb0_lt : b0 < 2 ^ q := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
                    let j0 := b0 / sL
                    let r0 := b0 % sL
                    have hj0_lt : j0 < p := by
                      dsimp only [j0, p]
                      have h1 : b0 + sL ≤ 2 ^ q + sL - 1 := by omega
                      have h2 : b0 / sL + 1 = (b0 + sL) / sL := (Nat.add_div_right b0 hsL).symm
                      have h3 : (b0 + sL) / sL ≤ (2 ^ q + sL - 1) / sL := Nat.div_le_div_right h1
                      omega
                    have hr0_lt : r0 < sL := Nat.mod_lt _ hsL
                    have hjr_eq : j0 * sL + r0 = b0 := by
                      have := Nat.div_add_mod b0 sL; dsimp only [j0, r0]; linarith
                    refine ⟨⟨j0, hj0_lt⟩, ?_⟩
                    rw [heq_s, evalGates_getD_append_left gs3 ext_s (input i) _ (by rw [hinput_len]; exact hout3 j0 hj0_lt _)]
                    rw [hev3 j0 hj0_lt (maskOf j0 hj0_lt) i, decide_eq_true_eq]
                    obtain ⟨r', hr'⟩ := hstrip_exact j0 r0 (by rw [hjr_eq]; exact hb0_lt) hr0_lt
                    refine ⟨r', ?_, ?_⟩
                    · rw [hmask_bit j0 hj0_lt r']
                      dsimp only [maskPred]
                      rw [decide_eq_true_eq]
                      have hidx_eq : a * 2 ^ q + (j0 * sL + r0) = i.val := by
                        have hdm := Nat.div_add_mod i.val (2 ^ q)
                        rw [hia] at hdm; rw [hjr_eq]; dsimp only [b0]; linarith
                      refine ⟨r0, hr0_lt, by rw [hjr_eq]; exact hb0_lt, hr', by rw [hidx_eq]; exact i.isLt, ?_⟩
                      exact (congrArg f (Fin.ext hidx_eq)).trans hf_true
                    · rw [hr', hlowM_ev i, decide_eq_true_eq]
                      exact hjr_eq.symm
                exact Bool.eq_iff_iff.mpr hiff
              rw [hsw_ev]; cases f i <;> rfl
            · simp [hia]
          rw [hwBlk_eval]
          cases h1 : decide (i.val / 2 ^ q = a ∧ f i = true) <;>
            cases h2 : decide (lo / 2 ^ q ≤ i.val / 2 ^ q ∧ i.val / 2 ^ q < lo / 2 ^ q + s ∧ f i = true)
          · simp only [Bool.false_or]; symm; rw [decide_eq_false_iff_not]
            simp only [decide_eq_false_iff_not] at h1 h2
            rintro ⟨hge, hlt, hf⟩
            by_cases heq : i.val / 2 ^ q = a
            · exact h1 ⟨heq, hf⟩
            · exact h2 ⟨hge, by omega, hf⟩
          · simp only [Bool.false_or]; symm; rw [decide_eq_true_eq]
            simp only [decide_eq_true_eq] at h2
            exact ⟨h2.1, by omega, h2.2.2⟩
          · simp only [Bool.true_or]; symm; rw [decide_eq_true_eq]
            simp only [decide_eq_true_eq] at h1
            exact ⟨by omega, by omega, h1.2⟩
          · simp only [Bool.true_or]; symm; rw [decide_eq_true_eq]
            simp only [decide_eq_true_eq] at h1
            exact ⟨by omega, by omega, h1.2⟩
      · refine ⟨gs_s, ext_s, blkW_s, heq_s, by have : s * (p + 1) ≤ (s + 1) * (p + 1) := Nat.mul_le_mul_right _ (by omega); omega,
          by omega, hv_s, hbw_s, ?_⟩
        intro i
        rw [hev_s i]
        apply decide_eq_decide.mpr
        have hdiv_lt : i.val / 2 ^ q < 2 ^ highBits.length := by
          rw [hhigh_len, Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by positivity)),
            ← pow_add, Nat.sub_add_cancel (le_of_lt hq)]
          exact lt_of_lt_of_le i.isLt ht
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
  obtain ⟨gs4, ext4, blkW, heq4, hlen4, hblen4, hv4, hbw4, hev4⟩ := hbuildBlocks A
  obtain ⟨ext5, heq5, hlen5, hv5, hw5, hev5⟩ :=
    buildOrListW_spec n t (by omega) blkW gs4 hv4 hbw4
  set res5 := buildOrListW n t blkW gs4
  refine ⟨⟨res5.1, 0⟩, ⟨res5.2, hw5⟩, hv5.1, hv5.2, ?_, ?_⟩
  · change res5.1.length ≤ _
    rw [heq5, heq4, heq3]
    simp only [List.length_append]
    have hmul : A * (p + 1) + A = A * (p + 2) := by ring
    omega
  · intro i
    rw [wires_eq_evalGates, hev5 (input i) (hinput_len i) (hinput_false i), hev4 i]
    by_cases hf : f i = true
    · have hsupp_i : lo ≤ i.val ∧ i.val < hi := by
        by_contra hnot
        have := hsupp i hnot
        rw [this] at hf; simp at hf
      have hge : lo / 2 ^ q ≤ i.val / 2 ^ q := Nat.div_le_div_right hsupp_i.1
      have hlt : i.val / 2 ^ q < lo / 2 ^ q + A := by
        have hle : i.val / 2 ^ q ≤ hi / 2 ^ q := Nat.div_le_div_right (le_of_lt hsupp_i.2)
        have hlo_le : lo / 2 ^ q ≤ hi / 2 ^ q := Nat.div_le_div_right hlo
        dsimp only [A]; omega
      simp [hf, hge, hlt]
    · have hf' : f i = false := by cases h : f i <;> simp_all
      simp [hf']

end Lupanov

section TraversalCount

def encodeOp (g : Gate) : Fin 9 :=
  let opIdx : ℕ := match g.op with | .and => 0 | .or => 1 | .not => 2 | _ => 0
  let ar : ℕ := min g.inputs.length 2
  ⟨3 * opIdx + ar, by
    have h1 : opIdx ≤ 2 := by dsimp only [opIdx]; cases g.op <;> norm_num
    have h2 : ar ≤ 2 := Nat.min_le_right _ _
    omega⟩

def decodeGateOp (code : Fin 9) : GateOp :=
  match code.val / 3 with
  | 0 => .and
  | 1 => .or
  | _ => .not

def decodeArity (code : Fin 9) : ℕ := code.val % 3

lemma decode_encodeOp (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) :
    decodeGateOp (encodeOp g) = g.op ∧ decodeArity (encodeOp g) = g.inputs.length := by
  cases g with
  | mk op ins =>
    dsimp only at hop hlen
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have h0 : ins.length = 0 ∨ ins.length = 1 ∨ ins.length = 2 := by omega
    rcases hop with rfl | rfl | rfl <;> rcases h0 with h | h | h <;>
      simp [encodeOp, decodeGateOp, decodeArity, h]

def encWire (n : ℕ) (C : Circuit) (w : ℕ) (nextId : ℕ) (vmap : ℕ → Option ℕ) :
    ℕ × (ℕ → Option ℕ) × List Bool × List (Fin 9) × List ℕ :=
  if w < n then
    (nextId, vmap, [false], [], [w])
  else if hgate : w - n < C.gates.length then
    match vmap (w - n) with
    | some id => (nextId, vmap, [false], [], [n + id])
    | none =>
      let g := C.gates[w - n]
      let res := match g.inputs with
        | [] => (nextId, vmap, ([] : List Bool), ([] : List (Fin 9)), ([] : List ℕ))
        | [u] =>
          if _ : u < w then encWire n C u nextId vmap
          else (nextId, vmap, [], [], [])
        | [u, v] =>
          let r1 := if _ : u < w then encWire n C u nextId vmap else (nextId, vmap, [], [], [])
          let r2 := if _ : v < w then encWire n C v r1.1 r1.2.1 else (r1.1, r1.2.1, [], [], [])
          (r2.1, r2.2.1, r1.2.2.1 ++ r2.2.2.1, r1.2.2.2.1 ++ r2.2.2.2.1, r1.2.2.2.2 ++ r2.2.2.2.2)
        | _ => (nextId, vmap, [], [], [])
      (res.1 + 1,
       fun j => if j = w - n then some res.1 else res.2.1 j,
       true :: res.2.2.1,
       encodeOp g :: res.2.2.2.1,
       res.2.2.2.2)
  else (nextId, vmap, [], [], [])
termination_by w

def decWire (fuel : ℕ) (x : List Bool) (flags : List Bool) (ops : List (Fin 9))
    (olds : List ℕ) (vals : List Bool) :
    Bool × List Bool × List (Fin 9) × List ℕ × List Bool :=
  match fuel with
  | 0 => (false, flags, ops, olds, vals)
  | f + 1 =>
    match flags with
    | [] => (false, [], ops, olds, vals)
    | false :: flags' =>
      match olds with
      | [] => (false, flags', ops, [], vals)
      | id :: olds' => ((x ++ vals).getD id false, flags', ops, olds', vals)
    | true :: flags' =>
      match ops with
      | [] => (false, flags', [], olds, vals)
      | code :: ops' =>
        let op := decodeGateOp code
        match decodeArity code with
        | 0 =>
          let v := op.eval []
          (v, flags', ops', olds, vals ++ [v])
        | 1 =>
          let r1 := decWire f x flags' ops' olds vals
          let v := op.eval [r1.1]
          (v, r1.2.1, r1.2.2.1, r1.2.2.2.1, r1.2.2.2.2 ++ [v])
        | _ =>
          let r1 := decWire f x flags' ops' olds vals
          let r2 := decWire f x r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2
          let v := op.eval [r1.1, r2.1]
          (v, r2.2.1, r2.2.2.1, r2.2.2.2.1, r2.2.2.2.2 ++ [v])

def MapInv (C : Circuit) (nextId : ℕ) (vmap : ℕ → Option ℕ) : Prop :=
  (∀ j id, vmap j = some id → j < C.gates.length ∧ id < nextId) ∧
  ((Finset.univ.filter (fun j : Fin C.gates.length => (vmap j.val).isSome)).card = nextId)

def ValInv (n : ℕ) (C : Circuit) (x : List Bool) (nextId : ℕ) (vmap : ℕ → Option ℕ) (vals : List Bool) : Prop :=
  vals.length = nextId ∧
  ∀ j id, vmap j = some id → vals.getD id false = (C.wires x).getD (n + j) false

lemma encWire_pres_none (n : ℕ) (C : Circuit) (target : ℕ) :
    ∀ (u : ℕ), u < n + target → ∀ (nextId : ℕ) (vmap : ℕ → Option ℕ),
      vmap target = none → (encWire n C u nextId vmap).2.1 target = none := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ihu =>
    intro hu nextId vmap hnone
    rw [encWire]
    by_cases hun : u < n
    · simp [hun, hnone]
    · by_cases hgu : u - n < C.gates.length
      · simp only [hun, ↓reduceIte, hgu, ↓reduceDIte]
        cases hvu : vmap (u - n) with
        | some id => simp [hvu, hnone]
        | none =>
          have hne : target ≠ u - n := by omega
          simp only [hvu, hne, ↓reduceIte]
          cases hgi : (C.gates[u - n]).inputs with
          | nil => simp [hgi, hnone]
          | cons a t1 =>
            cases t1 with
            | nil =>
              by_cases hau : a < u
              · simp only [hgi, hau, ↓reduceDIte]
                exact ihu a hau (lt_trans hau hu) nextId vmap hnone
              · simp only [hgi, hau, ↓reduceDIte]; exact hnone
            | cons b t2 =>
              cases t2 with
              | nil =>
                by_cases hau : a < u
                · by_cases hbu : b < u
                  · simp only [hgi, hau, hbu, ↓reduceDIte]
                    exact ihu b hbu (lt_trans hbu hu) _ _ (ihu a hau (lt_trans hau hu) nextId vmap hnone)
                  · simp only [hgi, hau, hbu, ↓reduceDIte]
                    exact ihu a hau (lt_trans hau hu) nextId vmap hnone
                · by_cases hbu : b < u
                  · simp only [hgi, hau, hbu, ↓reduceDIte]
                    exact ihu b hbu (lt_trans hbu hu) nextId vmap hnone
                  · simp only [hgi, hau, hbu, ↓reduceDIte]; exact hnone
              | cons _ _ => simp [hgi, hnone]
      · simp [hun, hgu, hnone]

lemma encWire_spec (n : ℕ) (C : Circuit) (hfan : FanInTwo C) (hback : ReadsBack n C) :
    ∀ (w : ℕ), w < n + C.gates.length → ∀ (nextId : ℕ) (vmap : ℕ → Option ℕ), MapInv C nextId vmap →
      let res := encWire n C w nextId vmap
      let nextId' := res.1
      let vmap' := res.2.1
      let df := res.2.2.1
      let do_ := res.2.2.2.1
      let dl := res.2.2.2.2
      MapInv C nextId' vmap' ∧
      nextId ≤ nextId' ∧
      do_.length = nextId' - nextId ∧
      df.length = do_.length + dl.length ∧
      df.length ≤ 1 + 2 * (nextId' - nextId) ∧
      (∀ u ∈ dl, u < n + nextId') ∧
      (∀ j id, vmap j = some id → vmap' j = some id) ∧
      (∀ (x : List Bool), x.length = n → ∀ (vals : List Bool), ValInv n C x nextId vmap vals →
        ∀ (tf : List Bool) (to_ : List (Fin 9)) (tl : List ℕ) (fuel : ℕ),
          df.length ≤ fuel →
          ∃ dvals : List Bool,
            decWire fuel x (df ++ tf) (do_ ++ to_) (dl ++ tl) vals =
              ((C.wires x).getD w false, tf, to_, tl, vals ++ dvals) ∧
            ValInv n C x nextId' vmap' (vals ++ dvals)) := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw nextId vmap ⟨hvmap, hcard⟩
    rw [encWire]
    by_cases hwn : w < n
    · simp only [hwn, ↓reduceIte]
      refine ⟨⟨hvmap, hcard⟩, le_refl _, by simp, by simp, by simp,
        fun u hu => by simp at hu; omega, fun _ _ h => h, ?_⟩
      intro x hx vals ⟨hvlen, hvval⟩ tf to_ tl fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        refine ⟨[], ?_, by simpa using ⟨hvlen, hvval⟩⟩
        simp only [List.cons_append, List.nil_append, decWire, List.append_nil]
        congr 1
        rw [wires_eq_evalGates, evalGates_prefix C.gates x w (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : w < x.length)]
    · have hgate : w - n < C.gates.length := by omega
      simp only [hwn, ↓reduceIte, hgate, ↓reduceDIte]
      cases hvm : vmap (w - n) with
      | some id =>
        simp only [hvm]
        have hid_lt : id < nextId := (hvmap (w - n) id hvm).2
        refine ⟨⟨hvmap, hcard⟩, le_refl _, by simp, by simp, by simp,
          fun u hu => by simp only [List.mem_singleton] at hu; rw [hu]; omega, fun _ _ h => h, ?_⟩
        intro x hx vals ⟨hvlen, hvval⟩ tf to_ tl fuel hfuel
        cases fuel with
        | zero => simp at hfuel
        | succ f =>
          refine ⟨[], ?_, by simpa using ⟨hvlen, hvval⟩⟩
          simp only [List.cons_append, List.nil_append, decWire, List.append_nil]
          congr 1
          have h1 : (x ++ vals).getD (n + id) false = vals.getD id false := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : x.length ≤ n + id),
              hx, Nat.add_sub_cancel_left]
          rw [h1, hvval (w - n) id hvm, Nat.add_sub_cancel' (Nat.le_of_not_lt hwn)]
      | none =>
        simp only [hvm]
        let g := C.gates[w - n]
        have hg_mem : g ∈ C.gates := List.getElem_mem hgate
        obtain ⟨hg_op, hg_len⟩ := hfan g hg_mem
        obtain ⟨hdec_op, hdec_ar⟩ := decode_encodeOp g hg_op hg_len
        have hg_in : ∀ u ∈ g.inputs, u < w := by
          intro u hu
          have hrb := hback (w - n) hgate u
          have hgat : gateAt C (w - n) = g := by
            simp [gateAt, hgate, g]
          rw [hgat] at hrb
          have := hrb hu; omega
        have hw_eval : ∀ x : List Bool, x.length = n →
            (C.wires x).getD w false = g.op.eval (g.inputs.map fun i => (C.wires x).getD i false) := by
          intro x hx
          have h1 := evalGates_gate_eval n C hback x hx (w - n) hgate
          rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hwn)] at h1
          exact h1
        have hstep_map : ∀ (id1 : ℕ) (vm1 : ℕ → Option ℕ),
            MapInv C id1 vm1 → vm1 (w - n) = none →
            MapInv C (id1 + 1) (fun j => if j = w - n then some id1 else vm1 j) := by
          intro id1 vm1 ⟨hvm1, hcard1⟩ hnone1
          refine ⟨?_, ?_⟩
          · intro j id hjm
            by_cases hjeq : j = w - n
            · subst hjeq; simp at hjm; subst hjm; exact ⟨hgate, Nat.lt_succ_self _⟩
            · simp only [hjeq, ↓reduceIte] at hjm
              have := hvm1 j id hjm; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
          · have hfilt : Finset.univ.filter (fun j : Fin C.gates.length =>
                (if j.val = w - n then some id1 else vm1 j.val).isSome) =
              insert ⟨w - n, hgate⟩ (Finset.univ.filter (fun j : Fin C.gates.length => (vm1 j.val).isSome)) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
              by_cases hjeq : j.val = w - n <;> simp [hjeq]
            rw [hfilt, Finset.card_insert_of_notMem, hcard1]; simp [hnone1]
        have hstep_val : ∀ (id1 : ℕ) (vm1 : ℕ → Option ℕ) (x : List Bool) (vals1 : List Bool),
            MapInv C id1 vm1 → ValInv n C x id1 vm1 vals1 →
            ValInv n C x (id1 + 1) (fun j => if j = w - n then some id1 else vm1 j)
              (vals1 ++ [(C.wires x).getD w false]) := by
          intro id1 vm1 x vals1 ⟨hvm1, _⟩ ⟨hl1, hv1⟩
          refine ⟨by simp [hl1], ?_⟩
          intro j id hjm
          by_cases hjeq : j = w - n
          · subst hjeq; simp only [↓reduceIte, Option.some.injEq] at hjm; subst hjm
            simp only [List.getD_eq_getElem?_getD, ← hl1, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
              Nat.add_sub_cancel' (Nat.le_of_not_lt hwn)]
          · simp only [hjeq, ↓reduceIte] at hjm
            have hid : id < vals1.length := by rw [hl1]; exact (hvm1 j id hjm).2
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hid]
            exact hv1 j id hjm
        cases hgi : g.inputs with
        | nil =>
          have har0 : decodeArity (encodeOp g) = 0 := by rw [hdec_ar, hgi]; rfl
          simp only [hgi]
          refine ⟨hstep_map nextId vmap ⟨hvmap, hcard⟩ hvm, by omega, by simp, by simp, by simp,
            fun _ h => by simp at h, ?_, ?_⟩
          · intro j id hjm
            have hne : j ≠ w - n := by intro h; subst h; rw [hvm] at hjm; simp at hjm
            simp [hne, hjm]
          · intro x hx vals hval tf to_ tl fuel hfuel
            cases fuel with
            | zero => simp at hfuel
            | succ f =>
              refine ⟨[(C.wires x).getD w false], ?_, hstep_val nextId vmap x vals ⟨hvmap, hcard⟩ hval⟩
              have hev : g.op.eval [] = (C.wires x).getD w false := by
                rw [hw_eval x hx, hgi]; rfl
              simp only [List.cons_append, List.nil_append]
              rw [decWire]
              dsimp only [g] at hdec_op har0 hev
              simp only [hdec_op, har0]
              rw [hev]
        | cons u t1 =>
          cases t1 with
          | nil =>
            have huw : u < w := hg_in u (by simp [hgi])
            have har1 : decodeArity (encodeOp g) = 1 := by rw [hdec_ar, hgi]; rfl
            obtain ⟨hinv1, hle1, hdo1, hdf1, hlen1, hdl1, hmono1, hdec1⟩ :=
              ih u huw (lt_trans huw hw) nextId vmap ⟨hvmap, hcard⟩
            have hnone1 : (encWire n C u nextId vmap).2.1 (w - n) = none :=
              encWire_pres_none n C (w - n) u (by omega) nextId vmap hvm
            simp only [hgi, huw, ↓reduceDIte]
            generalize hr1 : encWire n C u nextId vmap = r1 at *
            refine ⟨hstep_map r1.1 r1.2.1 hinv1 hnone1, by omega,
              by simp only [List.length_cons, hdo1]; omega,
              by simp only [List.length_cons, hdf1]; omega,
              by simp only [List.length_cons]; omega,
              fun z hz => by have := hdl1 z hz; omega,
              ?_, ?_⟩
            · intro j id hjm
              have hne : j ≠ w - n := by intro h; subst h; rw [hvm] at hjm; simp at hjm
              simp [hne, hmono1 j id hjm]
            · intro x hx vals hval tf to_ tl fuel hfuel
              cases fuel with
              | zero => simp at hfuel
              | succ f =>
                simp only [List.length_cons, Nat.succ_le_succ_iff] at hfuel
                obtain ⟨dvals1, hd1, hv1⟩ := hdec1 x hx vals hval tf to_ tl f hfuel
                refine ⟨dvals1 ++ [(C.wires x).getD w false], ?_, ?_⟩
                · have hev : g.op.eval [(C.wires x).getD u false] = (C.wires x).getD w false := by
                    rw [hw_eval x hx, hgi]; rfl
                  simp only [List.cons_append]
                  rw [decWire]
                  dsimp only [g] at hdec_op har1 hev
                  simp only [hdec_op, har1, hd1, List.append_assoc]
                  rw [hev]
                · rw [← List.append_assoc]
                  exact hstep_val r1.1 r1.2.1 x (vals ++ dvals1) hinv1 hv1
          | cons v t2 =>
            cases t2 with
            | nil =>
              have huw : u < w := hg_in u (by simp [hgi])
              have hvw : v < w := hg_in v (by simp [hgi])
              have har2 : decodeArity (encodeOp g) = 2 := by rw [hdec_ar, hgi]; rfl
              obtain ⟨hinv1, hle1, hdo1, hdf1, hlen1, hdl1, hmono1, hdec1⟩ :=
                ih u huw (lt_trans huw hw) nextId vmap ⟨hvmap, hcard⟩
              obtain ⟨hinv2, hle2, hdo2, hdf2, hlen2, hdl2, hmono2, hdec2⟩ :=
                ih v hvw (lt_trans hvw hw) (encWire n C u nextId vmap).1 (encWire n C u nextId vmap).2.1 hinv1
              have hnone1 : (encWire n C u nextId vmap).2.1 (w - n) = none :=
                encWire_pres_none n C (w - n) u (by omega) nextId vmap hvm
              have hnone2 : (encWire n C v (encWire n C u nextId vmap).1 (encWire n C u nextId vmap).2.1).2.1 (w - n) = none :=
                encWire_pres_none n C (w - n) v (by omega) (encWire n C u nextId vmap).1 (encWire n C u nextId vmap).2.1 hnone1
              simp only [hgi, huw, hvw, ↓reduceDIte]
              generalize hr1 : encWire n C u nextId vmap = r1 at *
              generalize hr2 : encWire n C v r1.1 r1.2.1 = r2 at *
              refine ⟨hstep_map r2.1 r2.2.1 hinv2 hnone2, by omega,
                by simp only [List.length_cons, List.length_append, hdo1, hdo2]; omega,
                by simp only [List.length_cons, List.length_append, hdf1, hdf2]; omega,
                by simp only [List.length_cons, List.length_append]; omega,
                fun z hz => by
                  simp only [List.mem_append] at hz
                  rcases hz with h1 | h2
                  · have := hdl1 z h1; omega
                  · have := hdl2 z h2; omega,
                ?_, ?_⟩
              · intro j id hjm
                have hne : j ≠ w - n := by intro h; subst h; rw [hvm] at hjm; simp at hjm
                simp [hne, hmono2 j id (hmono1 j id hjm)]
              · intro x hx vals hval tf to_ tl fuel hfuel
                cases fuel with
                | zero => simp at hfuel
                | succ f =>
                  simp only [List.length_cons, List.length_append, Nat.succ_le_succ_iff] at hfuel
                  obtain ⟨dvals1, hd1, hv1⟩ :=
                    hdec1 x hx vals hval (r2.2.2.1 ++ tf) (r2.2.2.2.1 ++ to_) (r2.2.2.2.2 ++ tl) f (by omega)
                  obtain ⟨dvals2, hd2, hv2⟩ :=
                    hdec2 x hx (vals ++ dvals1) hv1 tf to_ tl f (by omega)
                  refine ⟨dvals1 ++ dvals2 ++ [(C.wires x).getD w false], ?_, ?_⟩
                  · have hev : g.op.eval [(C.wires x).getD u false, (C.wires x).getD v false] =
                        (C.wires x).getD w false := by
                      rw [hw_eval x hx, hgi]; rfl
                    simp only [List.cons_append, List.append_assoc]
                    rw [decWire]
                    dsimp only [g] at hdec_op har2 hev
                    simp only [hdec_op, har2, hd1, hd2, List.append_assoc]
                    rw [hev]
                  · rw [← List.append_assoc, ← List.append_assoc]
                    exact hstep_val r2.1 r2.2.1 x ((vals ++ dvals1) ++ dvals2) hinv2 (by simpa [List.append_assoc] using hv2)
            | cons _ _ =>
              simp [hgi] at hg_len

def encTaps (n : ℕ) (C : Circuit) : List ℕ → ℕ → (ℕ → Option ℕ) →
    ℕ × (ℕ → Option ℕ) × List Bool × List (Fin 9) × List ℕ
  | [], nextId, vmap => (nextId, vmap, [], [], [])
  | w :: ws, nextId, vmap =>
    let r1 := encWire n C w nextId vmap
    let r2 := encTaps n C ws r1.1 r1.2.1
    (r2.1, r2.2.1, r1.2.2.1 ++ r2.2.2.1, r1.2.2.2.1 ++ r2.2.2.2.1, r1.2.2.2.2 ++ r2.2.2.2.2)

def decTaps (m fuel : ℕ) (x : List Bool) (flags : List Bool) (ops : List (Fin 9))
    (olds : List ℕ) (vals : List Bool) : List Bool :=
  match m with
  | 0 => []
  | m' + 1 =>
    let r1 := decWire fuel x flags ops olds vals
    r1.1 :: decTaps m' fuel x r1.2.1 r1.2.2.1 r1.2.2.2.1 r1.2.2.2.2

lemma encTaps_spec (n : ℕ) (C : Circuit) (hfan : FanInTwo C) (hback : ReadsBack n C) :
    ∀ (ws : List ℕ), (∀ w ∈ ws, w < n + C.gates.length) →
      ∀ (nextId : ℕ) (vmap : ℕ → Option ℕ), MapInv C nextId vmap →
      let res := encTaps n C ws nextId vmap
      MapInv C res.1 res.2.1 ∧
      nextId ≤ res.1 ∧
      res.2.2.2.1.length = res.1 - nextId ∧
      res.2.2.1.length = res.2.2.2.1.length + res.2.2.2.2.length ∧
      res.2.2.1.length ≤ ws.length + 2 * (res.1 - nextId) ∧
      (∀ u ∈ res.2.2.2.2, u < n + res.1) ∧
      (∀ (x : List Bool), x.length = n → ∀ (vals : List Bool), ValInv n C x nextId vmap vals →
        ∀ (tf : List Bool) (to_ : List (Fin 9)) (tl : List ℕ) (fuel : ℕ),
          res.2.2.1.length ≤ fuel →
          decTaps ws.length fuel x (res.2.2.1 ++ tf) (res.2.2.2.1 ++ to_) (res.2.2.2.2 ++ tl) vals =
            ws.map (fun w => (C.wires x).getD w false)) := by
  intro ws
  induction ws with
  | nil =>
    intro _ nextId vmap hinv
    refine ⟨hinv, le_refl _, by simp [encTaps], by simp [encTaps], by simp [encTaps],
      fun _ h => by simp [encTaps] at h, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons w rest ih =>
    intro hws nextId vmap hinv
    have hw : w < n + C.gates.length := hws w (by simp)
    have hrest : ∀ u ∈ rest, u < n + C.gates.length := fun u hu => hws u (by simp [hu])
    obtain ⟨hinv1, hle1, hdo1, hdf1, hlen1, hdl1, _, hdec1⟩ :=
      encWire_spec n C hfan hback w hw nextId vmap hinv
    dsimp only [encTaps]
    generalize hr1 : encWire n C w nextId vmap = r1 at hinv1 hle1 hdo1 hdf1 hlen1 hdl1 hdec1 ⊢
    obtain ⟨hinv2, hle2, hdo2, hdf2, hlen2, hdl2, hdec2⟩ := ih hrest r1.1 r1.2.1 hinv1
    generalize hr2 : encTaps n C rest r1.1 r1.2.1 = r2 at hinv2 hle2 hdo2 hdf2 hlen2 hdl2 hdec2 ⊢
    refine ⟨hinv2, le_trans hle1 hle2,
      by change (r1.2.2.2.1 ++ r2.2.2.2.1).length = r2.1 - nextId; rw [List.length_append, hdo1, hdo2]; omega,
      by change (r1.2.2.1 ++ r2.2.2.1).length = (r1.2.2.2.1 ++ r2.2.2.2.1).length + (r1.2.2.2.2 ++ r2.2.2.2.2).length
         rw [List.length_append, List.length_append, List.length_append, hdf1, hdf2]; omega,
      by change (r1.2.2.1 ++ r2.2.2.1).length ≤ (w :: rest).length + 2 * (r2.1 - nextId)
         rw [List.length_append, List.length_cons]; omega,
      fun u hu => by
        change u ∈ r1.2.2.2.2 ++ r2.2.2.2.2 at hu
        simp only [List.mem_append] at hu
        rcases hu with h1 | h2
        · have := hdl1 u h1; omega
        · exact hdl2 u h2,
      ?_⟩
    intro x hx vals hval tf to_ tl fuel hfuel
    change (r1.2.2.1 ++ r2.2.2.1).length ≤ fuel at hfuel
    rw [List.length_append] at hfuel
    obtain ⟨dvals1, hd1, hv1⟩ :=
      hdec1 x hx vals hval (r2.2.2.1 ++ tf) (r2.2.2.2.1 ++ to_) (r2.2.2.2.2 ++ tl) fuel (by omega)
    have hd2 := hdec2 x hx (vals ++ dvals1) hv1 tf to_ tl fuel (by omega)
    change decTaps (rest.length + 1) fuel x
      ((r1.2.2.1 ++ r2.2.2.1) ++ tf) ((r1.2.2.2.1 ++ r2.2.2.2.1) ++ to_) ((r1.2.2.2.2 ++ r2.2.2.2.2) ++ tl) vals = _
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    dsimp only [decTaps]
    rw [hd1, hd2, List.map_cons]

abbrev Trace (n b m : ℕ) :=
  (Fin (2 * b + m) → Bool) × (Fin b → Fin 9) × (Fin (b + m) → Fin (n + b))

open Classical in
lemma card_cheap_tuples_le {k n b m : ℕ} (hn : 0 < n + b)
    (input : Fin k → List Bool) (hinput_len : ∀ i : Fin k, (input i).length = n) :
    let cheap : Finset (Fin m → Fin k → Bool) :=
      Finset.univ.filter (fun tup =>
        ∃ C : Circuit, FanInTwo C ∧ ReadsBack n C ∧ C.size ≤ b ∧
          ∀ j : Fin m, ∃ w : Fin (n + C.size), ∀ i : Fin k, (C.wires (input i)).getD w.val false = tup j i)
    cheap.card ≤ 2 ^ (2 * b + m) * 9 ^ b * (n + b) ^ (b + m) := by
  intro cheap
  let evalTr : Trace n b m → (Fin m → Fin k → Bool) := fun tr j i =>
    (decTaps m (2 * b + m) (input i) (List.ofFn tr.1) (List.ofFn tr.2.1)
      (List.ofFn (fun p => (tr.2.2 p).val)) []).getD j.val false
  have hsub : cheap ⊆ Finset.univ.image evalTr := by
    intro tup htup
    simp only [cheap, Finset.mem_filter, Finset.mem_univ, true_and] at htup
    rcases htup with ⟨C, hfan, hback, hsize, htaps⟩
    choose taps htaps_eq using htaps
    let ws : List ℕ := List.ofFn (fun j : Fin m => (taps j).val)
    have hws_len : ws.length = m := by simp [ws]
    have hws_lt : ∀ w ∈ ws, w < n + C.gates.length := by
      intro w hw; simp only [ws, List.mem_ofFn] at hw
      rcases hw with ⟨j, rfl⟩; exact (taps j).isLt
    have hinv0 : MapInv C 0 (fun _ => none) := ⟨fun _ _ h => by simp at h, by simp⟩
    obtain ⟨hinv1, _, hdo, hdf, hflen, hdl, hdec⟩ := encTaps_spec n C hfan hback ws hws_lt 0 (fun _ => none) hinv0
    generalize hres : encTaps n C ws 0 (fun _ => none) = res at hinv1 hdo hdf hflen hdl hdec
    have hres_le : res.1 ≤ C.gates.length := by
      have hcard := hinv1.2
      calc res.1
          = (Finset.univ.filter (fun j : Fin C.gates.length => (res.2.1 j.val).isSome)).card := hcard.symm
        _ ≤ (Finset.univ : Finset (Fin C.gates.length)).card := Finset.card_filter_le _ _
        _ = C.gates.length := Fintype.card_fin _
    have hres_b : res.1 ≤ b := le_trans hres_le hsize
    have hfl_b : res.2.2.1.length ≤ 2 * b + m := by rw [hws_len] at hflen; omega
    have hdo_b : res.2.2.2.1.length ≤ b := by omega
    have hdl_b : res.2.2.2.2.length ≤ b + m := by omega
    let tr : Trace n b m :=
      (fun p => res.2.2.1.getD p.val false,
       fun p => res.2.2.2.1.getD p.val ⟨0, by omega⟩,
       fun p => if h : p.val < res.2.2.2.2.length then
         ⟨res.2.2.2.2[p.val], lt_of_lt_of_le (hdl _ (List.getElem_mem h)) (by omega)⟩
       else ⟨0, hn⟩)
    refine Finset.mem_image.mpr ⟨tr, Finset.mem_univ _, ?_⟩
    funext j i
    have hof1 : List.ofFn tr.1 = res.2.2.1 ++ (List.ofFn tr.1).drop res.2.2.1.length := by
      apply List.ext_getElem
      · simp [hfl_b]
      · intro idx h1 h2
        by_cases hlt : idx < res.2.2.1.length
        · simp [tr, hlt, List.getElem_append_left]
        · simp [tr, hlt, List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hof2 : List.ofFn tr.2.1 = res.2.2.2.1 ++ (List.ofFn tr.2.1).drop res.2.2.2.1.length := by
      apply List.ext_getElem
      · simp [hdo_b]
      · intro idx h1 h2
        by_cases hlt : idx < res.2.2.2.1.length
        · simp [tr, hlt, List.getElem_append_left]
        · simp [tr, hlt, List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hof3 : List.ofFn (fun p => (tr.2.2 p).val) =
        res.2.2.2.2 ++ (List.ofFn (fun p => (tr.2.2 p).val)).drop res.2.2.2.2.length := by
      apply List.ext_getElem
      · simp [hdl_b]
      · intro idx h1 h2
        by_cases hlt : idx < res.2.2.2.2.length
        · simp [tr, hlt, List.getElem_append_left]
        · simp [tr, hlt, List.getElem_append_right (Nat.le_of_not_lt hlt)]
    dsimp only [evalTr]
    rw [hof1, hof2, hof3]
    have hval0 : ValInv n C (input i) 0 (fun _ => none) [] := ⟨rfl, fun _ _ h => by simp at h⟩
    have hd := hdec (input i) (hinput_len i) [] hval0
      ((List.ofFn tr.1).drop res.2.2.1.length)
      ((List.ofFn tr.2.1).drop res.2.2.2.1.length)
      ((List.ofFn (fun p => (tr.2.2 p).val)).drop res.2.2.2.2.length)
      (2 * b + m) hfl_b
    rw [hws_len] at hd
    rw [hd]
    simp only [ws, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
      Option.getD_some, Function.comp_apply]
    exact htaps_eq j i
  calc cheap.card
      ≤ (Finset.univ.image evalTr).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Trace n b m)).card := Finset.card_image_le
    _ = 2 ^ (2 * b + m) * 9 ^ b * (n + b) ^ (b + m) := by
        simp [Trace, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin, mul_assoc]

end TraversalCount

section ProbabilisticFamily

lemma exists_good_family {α : Type} [DecidableEq α]
    (B : Finset α) (x : α) (hx : x ∈ B) (r L : ℕ) (hL : 1 ≤ L)
    (badR1 : Finset (Fin (r + 1) → α))
    (badR : Finset (Fin r → α))
    (hcol : L * L * 3 < B.card)
    (h1 : 3 * L ^ (r + 1) * badR1.card < B.card ^ (r + 1))
    (h2 : 3 * L ^ r * badR.card < B.card ^ r) :
    ∃ F : Finset α, x ∈ F ∧ F ⊆ B ∧ F.card = L ∧
      (∀ f : Fin (r + 1) → α, Function.Injective f → (∀ i, f i ∈ F) → (∀ i, f i ≠ x) → f ∉ badR1) ∧
      (∀ g : Fin r → α, Function.Injective g → (∀ j, g j ∈ F) → (∀ j, g j ≠ x) → g ∉ badR) := by
  classical
  let m := L - 1
  have hmL : m + 1 = L := by omega
  let Ω := Fin m → ↥B
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hΩcard : Fintype.card Ω = B.card ^ m := by
    simp [Ω, Fintype.card_pi, Fintype.card_coe]
  let collX : Finset Ω := Finset.univ.filter (fun ω => ∃ i : Fin m, (ω i).val = x)
  let collPair : Finset Ω := Finset.univ.filter (fun ω => ∃ i j : Fin m, i ≠ j ∧ ω i = ω j)
  let hit1 : Finset Ω := Finset.univ.filter (fun ω =>
    ∃ (idx : Fin (r + 1) → Fin m), Function.Injective idx ∧ (fun t => (ω (idx t)).val) ∈ badR1)
  let hit2 : Finset Ω := Finset.univ.filter (fun ω =>
    ∃ (idx : Fin r → Fin m), Function.Injective idx ∧ (fun t => (ω (idx t)).val) ∈ badR)
  have hfix : ∀ (S : Finset (Fin m)) (g : ∀ i ∈ S, ↥B),
      (Finset.univ.filter (fun ω : Ω => ∀ i (hi : i ∈ S), ω i = g i hi)).card = B.card ^ (m - S.card) := by
    intro S g
    let rest := (Finset.univ : Finset (Fin m)) \ S
    have hrcard : rest.card = m - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    let e : (↥rest → ↥B) → Ω := fun f i =>
      if hi : i ∈ S then g i hi else f ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have himg : Finset.univ.filter (fun ω : Ω => ∀ i (hi : i ∈ S), ω i = g i hi) =
        Finset.univ.image e := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hω
        refine ⟨fun r => ω r.val, ?_⟩
        funext i
        dsimp only [e]
        by_cases hi : i ∈ S
        · simp [hi, hω i hi]
        · simp [hi]
      · rintro ⟨f, rfl⟩ i hi
        simp [e, hi]
    have he_inj : Function.Injective e := by
      intro f1 f2 heq
      funext ⟨i, hi⟩
      have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have h1 := congrFun heq i
      simpa [e, hni] using h1
    rw [himg, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Fintype.card_coe, Finset.card_univ, Fintype.card_coe, hrcard]
  have hcollX : collX.card * B.card ≤ m * B.card ^ m := by
    have hsub : collX ⊆ (Finset.univ : Finset (Fin m)).biUnion (fun i =>
        Finset.univ.filter (fun ω : Ω => ω i = ⟨x, hx⟩)) := by
      intro ω hω
      simp only [collX, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rcases hω with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hi⟩⟩
    have hle1 : collX.card ≤ ∑ i : Fin m, (Finset.univ.filter (fun ω : Ω => ω i = ⟨x, hx⟩)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have heach : ∀ i : Fin m, (Finset.univ.filter (fun ω : Ω => ω i = ⟨x, hx⟩)).card * B.card = B.card ^ m := by
      intro i
      have heq : Finset.univ.filter (fun ω : Ω => ω i = ⟨x, hx⟩) =
          Finset.univ.filter (fun ω : Ω => ∀ j (hj : j ∈ ({i} : Finset (Fin m))), ω j = ⟨x, hx⟩) := by
        ext ω; simp
      rw [heq, hfix {i} (fun _ _ => ⟨x, hx⟩), Finset.card_singleton]
      have hm1 : 1 ≤ m := by have := i.isLt; omega
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    calc collX.card * B.card
        ≤ (∑ i : Fin m, (Finset.univ.filter (fun ω : Ω => ω i = ⟨x, hx⟩)).card) * B.card :=
          Nat.mul_le_mul_right _ hle1
      _ = ∑ i : Fin m, (Finset.univ.filter (fun ω : Ω => ω i = ⟨x, hx⟩)).card * B.card := Finset.sum_mul _ _ _
      _ = ∑ _i : Fin m, B.card ^ m := Finset.sum_congr rfl (fun i _ => heach i)
      _ = m * B.card ^ m := by simp
  have hcollPair : collPair.card * B.card ≤ m * m * B.card ^ m := by
    have hsub : collPair ⊆ ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)).biUnion
        (fun p => Finset.univ.filter (fun ω : Ω => ω p.1 = ω p.2)) := by
      intro ω hω
      simp only [collPair, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rcases hω with ⟨i, j, hij, heq⟩
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    have hle1 : collPair.card ≤ ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2),
        (Finset.univ.filter (fun ω : Ω => ω p.1 = ω p.2)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have heach : ∀ p : Fin m × Fin m, p.1 ≠ p.2 →
        (Finset.univ.filter (fun ω : Ω => ω p.1 = ω p.2)).card * B.card = B.card ^ m := by
      intro ⟨i, j⟩ hij
      have hpart : Finset.univ.filter (fun ω : Ω => ω i = ω j) =
          (Finset.univ : Finset ↥B).biUnion (fun b =>
            Finset.univ.filter (fun ω : Ω => ∀ k (hk : k ∈ ({i, j} : Finset (Fin m))), ω k = b)) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro heq; refine ⟨ω i, ?_⟩; intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · rfl
          · exact heq.symm
        · rintro ⟨b, hb⟩
          rw [hb i (by simp), hb j (by simp)]
      have hpw : ((Finset.univ : Finset ↥B) : Set ↥B).PairwiseDisjoint (fun b =>
          Finset.univ.filter (fun ω : Ω => ∀ k (hk : k ∈ ({i, j} : Finset (Fin m))), ω k = b)) := by
        intro b1 _ b2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ω h1 h2
        have e1 := (Finset.mem_filter.mp h1).2 i (by simp)
        have e2 := (Finset.mem_filter.mp h2).2 i (by simp)
        exact hne (e1.symm.trans e2)
      rw [hpart, Finset.card_biUnion hpw]
      have h2 : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hij
      have hm2 : 2 ≤ m := by
        have h1 : ({i, j} : Finset (Fin m)).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        simp only [h2, Finset.card_univ, Fintype.card_fin] at h1; exact h1
      have hsum : (∑ b : ↥B, (Finset.univ.filter (fun ω : Ω => ∀ k (hk : k ∈ ({i, j} : Finset (Fin m))), ω k = b)).card) =
          B.card * B.card ^ (m - 2) := by
        have hcongr : (∑ b : ↥B, (Finset.univ.filter (fun ω : Ω => ∀ k (hk : k ∈ ({i, j} : Finset (Fin m))), ω k = b)).card) =
            ∑ _b : ↥B, B.card ^ (m - 2) :=
          Finset.sum_congr rfl (fun b _ => by rw [hfix {i, j} (fun _ _ => b), h2])
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      rw [hsum]
      calc B.card * B.card ^ (m - 2) * B.card = B.card ^ (m - 2 + 2) := by ring
        _ = B.card ^ m := by rw [Nat.sub_add_cancel hm2]
    calc collPair.card * B.card
        ≤ (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2),
            (Finset.univ.filter (fun ω : Ω => ω p.1 = ω p.2)).card) * B.card :=
          Nat.mul_le_mul_right _ hle1
      _ = ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2),
            (Finset.univ.filter (fun ω : Ω => ω p.1 = ω p.2)).card * B.card := Finset.sum_mul _ _ _
      _ = ∑ _p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2), B.card ^ m :=
          Finset.sum_congr rfl (fun p hp => heach p (Finset.mem_filter.mp hp).2)
      _ ≤ (Finset.univ : Finset (Fin m × Fin m)).card * B.card ^ m := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = m * m * B.card ^ m := by simp
  have hhit_gen : ∀ (d : ℕ) (badD : Finset (Fin d → α)),
      (Finset.univ.filter (fun ω : Ω =>
        ∃ (idx : Fin d → Fin m), Function.Injective idx ∧ (fun t => (ω (idx t)).val) ∈ badD)).card * B.card ^ d ≤
      m ^ d * badD.card * B.card ^ m := by
    intro d badD
    let H := Finset.univ.filter (fun ω : Ω =>
      ∃ (idx : Fin d → Fin m), Function.Injective idx ∧ (fun t => (ω (idx t)).val) ∈ badD)
    let Idxs := (Finset.univ : Finset (Fin d → Fin m)).filter Function.Injective
    have hsub : H ⊆ Idxs.biUnion (fun idx =>
        badD.biUnion (fun tup =>
          Finset.univ.filter (fun ω : Ω => ∀ t : Fin d, (ω (idx t)).val = tup t))) := by
      intro ω hω
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rcases hω with ⟨idx, hinj, hmem⟩
      refine Finset.mem_biUnion.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨fun t => (ω (idx t)).val, hmem, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
    have heach : ∀ idx ∈ Idxs, ∀ tup ∈ badD,
        (Finset.univ.filter (fun ω : Ω => ∀ t : Fin d, (ω (idx t)).val = tup t)).card * B.card ^ d ≤ B.card ^ m := by
      intro idx hidx tup _
      have hinj : Function.Injective idx := (Finset.mem_filter.mp hidx).2
      by_cases hmemB : ∀ t : Fin d, tup t ∈ B
      · let S : Finset (Fin m) := Finset.univ.image idx
        have hScard : S.card = d := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have hdm : d ≤ m := by
          have := Finset.card_le_card (Finset.subset_univ S)
          rw [hScard, Finset.card_univ, Fintype.card_fin] at this; exact this
        let g : ∀ i ∈ S, ↥B := fun i hi =>
          let t := Classical.choose (Finset.mem_image.mp hi)
          ⟨tup t, hmemB t⟩
        have hflt_eq : Finset.univ.filter (fun ω : Ω => ∀ t : Fin d, (ω (idx t)).val = tup t) =
            Finset.univ.filter (fun ω : Ω => ∀ i (hi : i ∈ S), ω i = g i hi) := by
          ext ω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hω i hi
            have hspec := Classical.choose_spec (Finset.mem_image.mp hi)
            apply Subtype.ext
            dsimp only [g]
            have h1 := hω (Classical.choose (Finset.mem_image.mp hi))
            rw [hspec.2] at h1
            exact h1
          · intro hω t
            have hi : idx t ∈ S := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
            have hspec := Classical.choose_spec (Finset.mem_image.mp hi)
            have ht : Classical.choose (Finset.mem_image.mp hi) = t := hinj hspec.2
            have := congrArg Subtype.val (hω (idx t) hi)
            dsimp only [g] at this
            rwa [ht] at this
        rw [hflt_eq, hfix S g, hScard, ← pow_add, Nat.sub_add_cancel hdm]
      · have hempty : Finset.univ.filter (fun ω : Ω => ∀ t : Fin d, (ω (idx t)).val = tup t) = ∅ := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hω; apply hmemB; intro t; rw [← hω t]; exact (ω (idx t)).2
        rw [hempty]; simp
    have hle1 : H.card ≤ ∑ idx ∈ Idxs, ∑ tup ∈ badD,
        (Finset.univ.filter (fun ω : Ω => ∀ t : Fin d, (ω (idx t)).val = tup t)).card := by
      calc H.card ≤ ∑ idx ∈ Idxs, (badD.biUnion (fun tup =>
            Finset.univ.filter (fun ω : Ω => ∀ t : Fin d, (ω (idx t)).val = tup t))).card :=
            le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ ≤ ∑ idx ∈ Idxs, ∑ tup ∈ badD,
            (Finset.univ.filter (fun ω : Ω => ∀ t : Fin d, (ω (idx t)).val = tup t)).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    calc H.card * B.card ^ d
        ≤ (∑ idx ∈ Idxs, ∑ tup ∈ badD,
            (Finset.univ.filter (fun ω : Ω => ∀ t : Fin d, (ω (idx t)).val = tup t)).card) * B.card ^ d :=
          Nat.mul_le_mul_right _ hle1
      _ = ∑ idx ∈ Idxs, ∑ tup ∈ badD,
            (Finset.univ.filter (fun ω : Ω => ∀ t : Fin d, (ω (idx t)).val = tup t)).card * B.card ^ d := by
          simp_rw [Finset.sum_mul]
      _ ≤ ∑ _idx ∈ Idxs, ∑ _tup ∈ badD, B.card ^ m :=
          Finset.sum_le_sum (fun idx hidx => Finset.sum_le_sum (fun tup htup => heach idx hidx tup htup))
      _ = Idxs.card * badD.card * B.card ^ m := by simp [mul_assoc]
      _ ≤ m ^ d * badD.card * B.card ^ m := by
          have hIdxs : Idxs.card ≤ m ^ d := by
            calc Idxs.card ≤ (Finset.univ : Finset (Fin d → Fin m)).card := Finset.card_filter_le _ _
              _ = m ^ d := by simp [Fintype.card_pi]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hIdxs)
  have h1' : hit1.card * 3 < B.card ^ m := by
    have hh := hhit_gen (r + 1) badR1
    have hml : m ^ (r + 1) ≤ L ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
    have hlt : 3 * (hit1.card * B.card ^ (r + 1)) < B.card ^ m * B.card ^ (r + 1) := by
      calc 3 * (hit1.card * B.card ^ (r + 1))
          ≤ 3 * (m ^ (r + 1) * badR1.card * B.card ^ m) := Nat.mul_le_mul_left 3 hh
        _ ≤ 3 * (L ^ (r + 1) * badR1.card * B.card ^ m) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hml))
        _ = (3 * L ^ (r + 1) * badR1.card) * B.card ^ m := by ring
        _ < B.card ^ (r + 1) * B.card ^ m := Nat.mul_lt_mul_of_pos_right h1 (pow_pos hBpos m)
        _ = B.card ^ m * B.card ^ (r + 1) := mul_comm _ _
    have hlt' : (hit1.card * 3) * B.card ^ (r + 1) < B.card ^ m * B.card ^ (r + 1) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hlt
    exact Nat.lt_of_mul_lt_mul_right hlt'
  have h2' : hit2.card * 3 < B.card ^ m := by
    have hh := hhit_gen r badR
    have hml : m ^ r ≤ L ^ r := Nat.pow_le_pow_left (by omega) _
    have hlt : 3 * (hit2.card * B.card ^ r) < B.card ^ m * B.card ^ r := by
      calc 3 * (hit2.card * B.card ^ r)
          ≤ 3 * (m ^ r * badR.card * B.card ^ m) := Nat.mul_le_mul_left 3 hh
        _ ≤ 3 * (L ^ r * badR.card * B.card ^ m) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hml))
        _ = (3 * L ^ r * badR.card) * B.card ^ m := by ring
        _ < B.card ^ r * B.card ^ m := Nat.mul_lt_mul_of_pos_right h2 (pow_pos hBpos m)
        _ = B.card ^ m * B.card ^ r := mul_comm _ _
    have hlt' : (hit2.card * 3) * B.card ^ r < B.card ^ m * B.card ^ r := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hlt
    exact Nat.lt_of_mul_lt_mul_right hlt'
  have hcol' : (collX.card + collPair.card) * 3 < B.card ^ m := by
    have hsum : (collX.card + collPair.card) * B.card ≤ (m + m * m) * B.card ^ m := by
      rw [add_mul, add_mul]; exact add_le_add hcollX hcollPair
    have hmm : (m + m * m) * 3 ≤ L * L * 3 := by
      have : m + m * m ≤ L * L := by nlinarith
      omega
    have hlt : ((collX.card + collPair.card) * 3) * B.card < B.card ^ m * B.card := by
      calc ((collX.card + collPair.card) * 3) * B.card
          = 3 * ((collX.card + collPair.card) * B.card) := by ring
        _ ≤ 3 * ((m + m * m) * B.card ^ m) := Nat.mul_le_mul_left 3 hsum
        _ = ((m + m * m) * 3) * B.card ^ m := by ring
        _ ≤ (L * L * 3) * B.card ^ m := Nat.mul_le_mul_right _ hmm
        _ < B.card * B.card ^ m := Nat.mul_lt_mul_of_pos_right hcol (pow_pos hBpos m)
        _ = B.card ^ m * B.card := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hlt
  have htot : (collX ∪ collPair ∪ hit1 ∪ hit2).card < (Finset.univ : Finset Ω).card := by
    have hle : (collX ∪ collPair ∪ hit1 ∪ hit2).card ≤ collX.card + collPair.card + hit1.card + hit2.card := by
      calc (collX ∪ collPair ∪ hit1 ∪ hit2).card
          ≤ (collX ∪ collPair ∪ hit1).card + hit2.card := Finset.card_union_le _ _
        _ ≤ (collX ∪ collPair).card + hit1.card + hit2.card := by gcongr; exact Finset.card_union_le _ _
        _ ≤ collX.card + collPair.card + hit1.card + hit2.card := by gcongr; exact Finset.card_union_le _ _
    rw [Finset.card_univ, hΩcard]
    omega
  have hex : ∃ ω : Ω, ω ∉ collX ∪ collPair ∪ hit1 ∪ hit2 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset Ω) ⊆ collX ∪ collPair ∪ hit1 ∪ hit2 := fun ω _ => hall ω
    have := Finset.card_le_card hsub
    omega
  rcases hex with ⟨ω, hω⟩
  simp only [Finset.mem_union, not_or] at hω
  rcases hω with ⟨⟨⟨hncX, hncP⟩, hnh1⟩, hnh2⟩
  have hω_ne_x : ∀ i : Fin m, (ω i).val ≠ x := fun i heq =>
    hncX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, heq⟩⟩)
  have hω_inj : Function.Injective (fun i : Fin m => (ω i).val) := by
    intro i j heq
    by_contra hne
    exact hncP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, j, hne, Subtype.ext heq⟩⟩)
  let F : Finset α := insert x (Finset.univ.image (fun i : Fin m => (ω i).val))
  have hx_not_img : x ∉ Finset.univ.image (fun i : Fin m => (ω i).val) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact hω_ne_x i hi
  refine ⟨F, Finset.mem_insert_self _ _, ?_, ?_, ?_, ?_⟩
  · intro y hy
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact hx
    · exact (ω i).2
  · rw [Finset.card_insert_of_notMem hx_not_img, Finset.card_image_of_injective _ hω_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  · intro f hfinj hfF hfnx hfbad
    have hpick : ∀ t : Fin (r + 1), ∃ i : Fin m, (ω i).val = f t := by
      intro t
      have hmem := hfF t
      simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h1 | h2
      · exact absurd h1 (hfnx t)
      · exact h2
    choose idx hidx using hpick
    have hidx_inj : Function.Injective idx := by
      intro t1 t2 heq
      apply hfinj
      rw [← hidx t1, ← hidx t2, heq]
    have hf_eq : (fun t => (ω (idx t)).val) = f := funext hidx
    exact hnh1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨idx, hidx_inj, hf_eq.symm ▸ hfbad⟩⟩)
  · intro g hginj hgF hgnx hgbad
    have hpick : ∀ j : Fin r, ∃ i : Fin m, (ω i).val = g j := by
      intro j
      have hmem := hgF j
      simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with h1 | h2
      · exact absurd h1 (hgnx j)
      · exact h2
    choose idx hidx using hpick
    have hidx_inj : Function.Injective idx := by
      intro j1 j2 heq
      apply hginj
      rw [← hidx j1, ← hidx j2, heq]
    have hg_eq : (fun j => (ω (idx j)).val) = g := funext hidx
    exact hnh2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨idx, hidx_inj, hg_eq.symm ▸ hgbad⟩⟩)

lemma pow_two_gt_cube (m : ℕ) (hm : 10 ≤ m) : m ^ 3 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n < 10
    · have : n = 9 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have h1 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
        have h10 : 10 ≤ n := by omega
        have hn2 : 10 * n ≤ n ^ 2 := by nlinarith
        have hn3 : 10 * n ^ 2 ≤ n ^ 3 := by nlinarith
        nlinarith
      calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := h1
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left hih (by norm_num)
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

lemma pow_two_gt_fifth (m : ℕ) (hm : 23 ≤ m) : m ^ 5 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n < 23
    · have : n = 22 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have h1 : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
        have h23 : 23 ≤ n := by omega
        have h2 : 23 * n ≤ n ^ 2 := by nlinarith
        have h3 : 23 * n ^ 2 ≤ n ^ 3 := by nlinarith
        have h4 : 23 * n ^ 3 ≤ n ^ 4 := by nlinarith
        have h5 : 23 * n ^ 4 ≤ n ^ 5 := by nlinarith
        nlinarith
      calc (n + 1) ^ 5 ≤ 2 * n ^ 5 := h1
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left hih (by norm_num)
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

end ProbabilisticFamily

theorem lupanov_bound_aux {r k t : ℕ}
    (hr : 2 ≤ r) (ht_ge : 2 ^ 18 * r ^ 4 ≤ t) (htk1 : 2 ^ (t - 1) < k) (htk2 : k ≤ 2 ^ t)
    (hk_gt_t5 : 100000 * r ^ 2 * t ^ 4 < k)
    (n : ℕ) (hn : t + 2 ≤ n) (input : Fin k → List Bool)
    (hilen : ∀ i, (input i).length = n)
    (hibit : ∀ (i : Fin k) (j : Fin t), (input i).getD j.val false = i.val.testBit j.val)
    (hif : ∀ i, (input i).getD t false = false)
    (hit : ∀ i, (input i).getD (t + 1) false = true)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ k)
    (f : Fin k → Bool) (hsupp : ∀ i : Fin k, ¬ (lo ≤ i.val ∧ i.val < hi) → f i = false) :
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (wOut : Fin (n + C.size)),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧
      C.size ≤ (hi - lo) / t + k / (64 * r ^ 2 * t) ∧
      ∀ i : Fin k, (C.wires (input i)).getD wOut.val false = f i := by
  have hr2 : 4 ≤ r ^ 2 := by nlinarith only [hr]
  have hr4 : 16 ≤ r ^ 4 := by nlinarith only [hr2]
  have ht_big : 2 ^ 20 ≤ t := by
    have : 2 ^ 20 ≤ 2 ^ 18 * 16 := by norm_num
    nlinarith only [ht_ge, hr4, this]
  let Llog : ℕ := Nat.log 2 t + 1
  have hLlog_gt : t < 2 ^ Llog := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t
  have hLlog_le : 2 ^ Llog ≤ 2 * t := by
    have h1 := Nat.pow_log_le_self 2 (by omega : t ≠ 0)
    dsimp only [Llog]; rw [pow_succ]; omega
  have hLlog_small : 2000 * r ^ 2 * Llog ≤ t := by
    let c := 2000 * r ^ 2
    let d := t / c
    have hd_ge : 64 * r ^ 2 ≤ d := by
      dsimp only [d, c]
      apply Nat.le_div_iff_mul_le (by positivity) |>.mpr
      have : 64 * r ^ 2 * (2000 * r ^ 2) = 128000 * r ^ 4 := by ring
      have : 128000 ≤ 2 ^ 18 := by norm_num
      nlinarith only [ht_ge, hr4, this]
    have hd10 : 10 ≤ d := by nlinarith only [hd_ge, hr2]
    have htd3 : t < d ^ 3 := by
      have ht_le : t ≤ (d + 1) * c := by
        have hlt := Nat.lt_div_mul_add (a := t) (by positivity : 0 < c)
        dsimp only [d]; nlinarith only [hlt]
      have hc_le : 2 * c ≤ d ^ 2 := by
        dsimp only [c]
        have ha : 64 * 64 * r ^ 4 ≤ d ^ 2 := by nlinarith only [hd_ge]
        have hb : 2 * (2000 * r ^ 2) ≤ 4096 * r ^ 4 := by nlinarith only [hr2]
        omega
      nlinarith only [ht_le, hc_le, hd10]
    have hlt2 : t < 2 ^ d := lt_trans htd3 (pow_two_gt_cube d hd10)
    have hlog_lt : Nat.log 2 t < d := (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 2) (by omega : t ≠ 0)).mpr hlt2
    have hL_le : Llog ≤ d := hlog_lt
    have hdm : d * c ≤ t := Nat.div_mul_le_self t c
    calc 2000 * r ^ 2 * Llog = Llog * c := mul_comm _ _
      _ ≤ d * c := Nat.mul_le_mul_right c hL_le
      _ ≤ t := hdm
  let q : ℕ := 3 * Llog
  let sL : ℕ := t - 5 * Llog
  have h10L : 10 * Llog ≤ t := by nlinarith
  have hq_lt : q < t := by dsimp only [q]; omega
  have hsL_pos : 0 < sL := by dsimp only [sL]; omega
  have hsL_ge : t ≤ 2 * sL := by dsimp only [sL]; omega
  have h2q_gt : t ^ 3 < 2 ^ q := by
    calc t ^ 3 < (2 ^ Llog) ^ 3 := Nat.pow_lt_pow_left hLlog_gt (by norm_num)
      _ = 2 ^ q := by dsimp only [q]; rw [← pow_mul, mul_comm]
  have h2q_le : 2 ^ q ≤ 8 * t ^ 3 := by
    dsimp only [q]; rw [pow_mul]
    calc (2 ^ 3) ^ Llog = (2 ^ Llog) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 * t) ^ 3 := Nat.pow_le_pow_left hLlog_le 3
      _ = 8 * t ^ 3 := by ring
  have h2tq_le : 2 ^ (t - q) ≤ 2 * k / t ^ 3 := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have h1 : 2 ^ (t - q) * t ^ 3 ≤ 2 ^ (t - q) * 2 ^ q := Nat.mul_le_mul_left _ (le_of_lt h2q_gt)
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hq_lt)] at h1
    have h2 : 2 ^ t ≤ 2 * k := by
      have : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    omega
  let p : ℕ := (2 ^ q + sL - 1) / sL
  have hp_le : p ≤ 2 ^ q / sL + 1 := by
    dsimp only [p]
    have h1 : 2 ^ q + sL - 1 ≤ 2 ^ q + sL := by omega
    calc (2 ^ q + sL - 1) / sL ≤ (2 ^ q + sL) / sL := Nat.div_le_div_right h1
      _ = 2 ^ q / sL + 1 := Nat.add_div_right _ hsL_pos
  have hp2sL_le : p * 2 ^ sL ≤ 2 * k / t ^ 2 := by
    have hp_q : p ≤ 2 ^ q := by
      have : 2 ^ q / sL + 1 ≤ 2 ^ q := by
        have h2q2 : 2 ≤ 2 ^ q := by
          have ht2 : 2 ≤ t := by omega
          have h8 : 8 ≤ t ^ 3 := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ t ^ 3 := Nat.pow_le_pow_left ht2 3
          omega
        have : 2 ^ q / sL ≤ 2 ^ q / 2 := Nat.div_le_div_left (by omega) (by norm_num)
        omega
      omega
    have hprod : 2 ^ q * 2 ^ sL = 2 ^ (t - 2 * Llog) := by
      rw [← pow_add]; congr 1; dsimp only [q, sL]; omega
    have h2l : t ^ 2 ≤ 2 ^ (2 * Llog) := by
      have : t ^ 2 ≤ (2 ^ Llog) ^ 2 := Nat.pow_le_pow_left (le_of_lt hLlog_gt) 2
      simpa [← pow_mul, mul_comm] using this
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc p * 2 ^ sL * t ^ 2
        ≤ (2 ^ q * 2 ^ sL) * 2 ^ (2 * Llog) := by
          calc p * 2 ^ sL * t ^ 2 ≤ (2 ^ q * 2 ^ sL) * t ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp_q)
            _ ≤ (2 ^ q * 2 ^ sL) * 2 ^ (2 * Llog) := Nat.mul_le_mul_left _ h2l
      _ = 2 ^ (t - 2 * Llog) * 2 ^ (2 * Llog) := by rw [hprod]
      _ = 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel (by nlinarith)]
      _ ≤ 2 * k := by
          have : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          omega
  obtain ⟨C, wOut, hfan, hback, hsize, hev⟩ :=
    lupanov_interval htk2 hn input hilen hibit hif hit q sL lo hi hq_lt hsL_pos hlo hhi f hsupp
  refine ⟨C, wOut, hfan, hback, le_trans hsize ?_, hev⟩
  let A := hi / 2 ^ q - lo / 2 ^ q + 1
  have hA_le : A ≤ (hi - lo) / 2 ^ q + 2 := by
    dsimp only [A]
    have h1 : hi / 2 ^ q ≤ lo / 2 ^ q + (hi - lo) / 2 ^ q + 1 := by
      have hpos : 0 < 2 ^ q := by positivity
      have hdm1 := Nat.div_mul_le_self hi (2 ^ q)
      have hdm2 := Nat.lt_div_mul_add (a := lo) hpos
      have hdm3 := Nat.lt_div_mul_add (a := hi - lo) hpos
      have : hi / 2 ^ q * 2 ^ q < (lo / 2 ^ q + (hi - lo) / 2 ^ q + 2) * 2 ^ q := by
        have hhi_eq : hi = lo + (hi - lo) := by omega
        nlinarith only [hdm1, hdm2, hdm3, hhi_eq]
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
    have h2 : hi / 2 ^ q - lo / 2 ^ q ≤ (hi - lo) / 2 ^ q + 1 :=
      Nat.sub_le_of_le_add (by linarith only [h1])
    exact Nat.add_le_add_right h2 1
  have hAp_le : A * (p + 2) ≤ (hi - lo) / sL + 3 * k / 2 ^ q + 2 * 2 ^ q + 10 := by
    have h2q_pos : 0 < 2 ^ q := by positivity
    have hm1 : (hi - lo) / 2 ^ q * (2 ^ q / sL) ≤ (hi - lo) / sL := by
      apply (Nat.le_div_iff_mul_le hsL_pos).mpr
      calc (hi - lo) / 2 ^ q * (2 ^ q / sL) * sL
          = (hi - lo) / 2 ^ q * (2 ^ q / sL * sL) := by ring
        _ ≤ (hi - lo) / 2 ^ q * 2 ^ q := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ hi - lo := Nat.div_mul_le_self _ _
    have hm2 : (hi - lo) / 2 ^ q ≤ k / 2 ^ q := Nat.div_le_div_right (by omega)
    have hm3 : 2 ^ q / sL ≤ 2 ^ q := Nat.div_le_self _ _
    calc A * (p + 2)
        ≤ ((hi - lo) / 2 ^ q + 2) * (2 ^ q / sL + 3) := Nat.mul_le_mul hA_le (by omega)
      _ = (hi - lo) / 2 ^ q * (2 ^ q / sL) + 3 * ((hi - lo) / 2 ^ q) + 2 * (2 ^ q / sL) + 6 := by ring
      _ ≤ (hi - lo) / sL + 3 * (k / 2 ^ q) + 2 * 2 ^ q + 6 := by omega
      _ ≤ (hi - lo) / sL + 3 * k / 2 ^ q + 2 * 2 ^ q + 10 := by
          have : 3 * (k / 2 ^ q) ≤ 3 * k / 2 ^ q := by
            apply (Nat.le_div_iff_mul_le h2q_pos).mpr
            calc 3 * (k / 2 ^ q) * 2 ^ q = 3 * (k / 2 ^ q * 2 ^ q) := by ring
              _ ≤ 3 * k := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self _ _)
          omega
  have hmsL_le : (hi - lo) / sL ≤ (hi - lo) / t + k / (100 * r ^ 2 * t) + 1 := by
    have h1 : (hi - lo) / sL * (sL * t) ≤ (hi - lo) * t := by
      calc (hi - lo) / sL * (sL * t) = ((hi - lo) / sL * sL) * t := by ring
        _ ≤ (hi - lo) * t := Nat.mul_le_mul_right t (Nat.div_mul_le_self _ _)
    have h2 : (hi - lo) * t = (hi - lo) * sL + (hi - lo) * (5 * Llog) := by
      have : t = sL + 5 * Llog := by dsimp only [sL]; omega
      rw [this]; ring
    have h3 : (hi - lo) * sL ≤ ((hi - lo) / t + 1) * (sL * t) := by
      have hlt := Nat.lt_div_mul_add (a := hi - lo) (by omega : 0 < t)
      nlinarith only [hlt]
    have h4 : (hi - lo) * (5 * Llog) ≤ (k / (100 * r ^ 2 * t)) * (sL * t) := by
      have h5l' : 200 * r ^ 2 * (5 * Llog) ≤ sL := by
        dsimp only [sL]
        have h5 : 5 * Llog ≤ 1000 * r ^ 2 * Llog := by nlinarith only [hr2]
        have h1000 : 1000 * r ^ 2 * Llog + 5 * Llog ≤ t := by linarith only [hLlog_small, h5]
        have heq : 200 * r ^ 2 * (5 * Llog) = 1000 * r ^ 2 * Llog := by ring
        omega
      have hbig_k : 200 * r ^ 2 * t ≤ k := by
        have ht3 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ (by omega)
        nlinarith only [hk_gt_t5, ht3]
      have hle_k : hi - lo ≤ k := by omega
      have hdiv_ge : k / (100 * r ^ 2 * t) * (200 * r ^ 2 * t) ≥ k := by
        have h1' : k / (100 * r ^ 2 * t) ≥ 1 := Nat.div_pos (by linarith only [hbig_k]) (by positivity)
        have h2' := Nat.lt_div_mul_add (a := k) (by positivity : 0 < 100 * r ^ 2 * t)
        nlinarith only [h1', h2']
      calc (hi - lo) * (5 * Llog) ≤ k * (5 * Llog) := Nat.mul_le_mul_right _ hle_k
        _ ≤ (k / (100 * r ^ 2 * t) * (200 * r ^ 2 * t)) * (5 * Llog) := Nat.mul_le_mul_right _ hdiv_ge
        _ = k / (100 * r ^ 2 * t) * ((200 * r ^ 2 * (5 * Llog)) * t) := by ring
        _ ≤ k / (100 * r ^ 2 * t) * (sL * t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t h5l')
    have htot : (hi - lo) / sL * (sL * t) ≤ ((hi - lo) / t + k / (100 * r ^ 2 * t) + 1) * (sL * t) := by
      linarith only [h1, h2, h3, h4]
    exact Nat.le_of_mul_le_mul_right htot (by positivity)
  have hrem_le : 3 * 2 ^ q + 3 * 2 ^ (t - q) + p * 2 ^ sL + 3 * k / 2 ^ q + 2 * 2 ^ q + 11 ≤
      k / (200 * r ^ 2 * t) := by
    have hterm1 : 5 * 2 ^ q + 11 ≤ k / (1000 * r ^ 2 * t) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have h1 : 5 * 2 ^ q + 11 ≤ 41 * t ^ 3 := by
        have ht3 : 11 ≤ t ^ 3 := by
          have : 11 ≤ t := by omega
          calc 11 ≤ t := this
            _ ≤ t * (t * t) := Nat.le_mul_of_pos_right _ (by positivity)
            _ = t ^ 3 := by ring
        omega
      calc (5 * 2 ^ q + 11) * (1000 * r ^ 2 * t)
          ≤ (41 * t ^ 3) * (1000 * r ^ 2 * t) := Nat.mul_le_mul_right _ h1
        _ = 41000 * r ^ 2 * t ^ 4 := by ring
        _ ≤ k := by linarith only [hk_gt_t5]
    have hterm2 : 3 * 2 ^ (t - q) ≤ k / (1000 * r ^ 2 * t) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have h1 : 2 ^ (t - q) * t ^ 3 ≤ 2 * k := by
        calc 2 ^ (t - q) * t ^ 3 ≤ (2 * k / t ^ 3) * t ^ 3 := Nat.mul_le_mul_right _ h2tq_le
          _ ≤ 2 * k := Nat.div_mul_le_self _ _
      have h2 : 6000 * r ^ 2 * t ≤ t ^ 3 := by
        have ha : 6000 * r ^ 2 ≤ t := by nlinarith only [ht_ge, hr2]
        have hb : 6000 * r ^ 2 * t ≤ t * t := Nat.mul_le_mul_right t ha
        calc 6000 * r ^ 2 * t ≤ t * t := hb
          _ ≤ t * t * t := Nat.le_mul_of_pos_right _ (by omega)
          _ = t ^ 3 := by ring
      calc 3 * 2 ^ (t - q) * (1000 * r ^ 2 * t)
          = 2 ^ (t - q) * (3000 * r ^ 2 * t) := by ring
        _ ≤ 2 ^ (t - q) * (t ^ 3 / 2) :=
            Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith only [h2]))
        _ ≤ 2 ^ (t - q) * t ^ 3 / 2 := by
            apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
            calc 2 ^ (t - q) * (t ^ 3 / 2) * 2 = 2 ^ (t - q) * (t ^ 3 / 2 * 2) := by ring
              _ ≤ 2 ^ (t - q) * t ^ 3 := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ (2 * k) / 2 := Nat.div_le_div_right h1
        _ = k := by omega
    have hterm3 : p * 2 ^ sL ≤ k / (1000 * r ^ 2 * t) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have h1 : p * 2 ^ sL * t ^ 2 ≤ 2 * k := by
        calc p * 2 ^ sL * t ^ 2 ≤ (2 * k / t ^ 2) * t ^ 2 := Nat.mul_le_mul_right _ hp2sL_le
          _ ≤ 2 * k := Nat.div_mul_le_self _ _
      have h2 : 2000 * r ^ 2 * t ≤ t ^ 2 := by
        have ha : 2000 * r ^ 2 ≤ t := by nlinarith only [ht_ge, hr2]
        calc 2000 * r ^ 2 * t ≤ t * t := Nat.mul_le_mul_right t ha
          _ = t ^ 2 := by ring
      calc p * 2 ^ sL * (1000 * r ^ 2 * t)
          ≤ p * 2 ^ sL * (t ^ 2 / 2) :=
            Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith only [h2]))
        _ ≤ p * 2 ^ sL * t ^ 2 / 2 := by
            apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
            calc p * 2 ^ sL * (t ^ 2 / 2) * 2 = p * 2 ^ sL * (t ^ 2 / 2 * 2) := by ring
              _ ≤ p * 2 ^ sL * t ^ 2 := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ (2 * k) / 2 := Nat.div_le_div_right h1
        _ = k := by omega
    have hterm4 : 3 * k / 2 ^ q ≤ k / (1000 * r ^ 2 * t) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have h1 : 3000 * r ^ 2 * t ≤ t ^ 3 := by
        have ha : 3000 * r ^ 2 ≤ t := by nlinarith only [ht_ge, hr2]
        calc 3000 * r ^ 2 * t ≤ t * t := Nat.mul_le_mul_right t ha
          _ ≤ t * t * t := Nat.le_mul_of_pos_right _ (by omega)
          _ = t ^ 3 := by ring
      have h2 : 3000 * r ^ 2 * t ≤ 2 ^ q := le_trans h1 (le_of_lt h2q_gt)
      calc (3 * k / 2 ^ q) * (1000 * r ^ 2 * t)
          ≤ (3 * k / 2 ^ q) * (2 ^ q / 3) :=
            Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith only [h2]))
        _ ≤ (3 * k / 2 ^ q) * 2 ^ q / 3 := by
            apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
            calc (3 * k / 2 ^ q) * (2 ^ q / 3) * 3 = (3 * k / 2 ^ q) * (2 ^ q / 3 * 3) := by ring
              _ ≤ (3 * k / 2 ^ q) * 2 ^ q := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        _ ≤ 3 * k / 3 := Nat.div_le_div_right (Nat.div_mul_le_self _ _)
        _ = k := by omega
    have hsum4 : 4 * (k / (1000 * r ^ 2 * t)) ≤ k / (200 * r ^ 2 * t) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have h1 : 4 * (k / (1000 * r ^ 2 * t)) * (200 * r ^ 2 * t) ≤
          (k / (1000 * r ^ 2 * t)) * (1000 * r ^ 2 * t) := by
        calc 4 * (k / (1000 * r ^ 2 * t)) * (200 * r ^ 2 * t)
            = (k / (1000 * r ^ 2 * t)) * (800 * r ^ 2 * t) := by ring
          _ ≤ (k / (1000 * r ^ 2 * t)) * (1000 * r ^ 2 * t) :=
              Nat.mul_le_mul_left _ (by
                calc 800 * r ^ 2 * t = 800 * (r ^ 2 * t) := by ring
                  _ ≤ 1000 * (r ^ 2 * t) := Nat.mul_le_mul_right _ (by norm_num)
                  _ = 1000 * r ^ 2 * t := by ring)
      exact le_trans h1 (Nat.div_mul_le_self _ _)
    omega
  have hcomb : k / (100 * r ^ 2 * t) + k / (200 * r ^ 2 * t) ≤ k / (64 * r ^ 2 * t) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have h1 := Nat.div_mul_le_self k (100 * r ^ 2 * t)
    have h2 := Nat.div_mul_le_self k (200 * r ^ 2 * t)
    have h3 : (k / (100 * r ^ 2 * t)) * (64 * r ^ 2 * t) * 200 ≤ k * 128 := by nlinarith only [h1]
    have h4 : (k / (200 * r ^ 2 * t)) * (64 * r ^ 2 * t) * 200 ≤ k * 64 := by nlinarith only [h2]
    nlinarith only [h3, h4]
  dsimp only [A, p] at hAp_le hrem_le
  linarith only [hAp_le, hmsL_le, hrem_le, hcomb]

theorem cheap_card_bound_aux {r k t : ℕ}
    (hr : 2 ≤ r) (ht_ge : 2 ^ 18 * r ^ 4 ≤ t) (htk2 : k ≤ 2 ^ t)
    (hk_gt_t5 : 100000 * r ^ 2 * t ^ 4 < k)
    (raw : Fin k → List Bool) (hraw_len : ∀ i, (raw i).length = t + 2) :
    (@Finset.filter (Fin (r + 1) → (Fin k → Bool)) (fun tup =>
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (t + 2) C ∧
        C.size ≤ 3 * k / (2 * t) + k / (16 * r * t) ∧
        ∀ j : Fin (r + 1), ∃ w : Fin (t + 2 + C.size),
          ∀ i, (C.wires (raw i)).getD w.val false = tup j i) (Classical.decPred _) Finset.univ).card ≤
      2 ^ (k + r * (k / (2 * r - 1)) - k / (6 * r)) := by
  have hr2 : 4 ≤ r ^ 2 := by nlinarith only [hr]
  have hr4 : 16 ≤ r ^ 4 := by nlinarith only [hr2]
  have ht_big : 2 ^ 20 ≤ t := by
    have : 2 ^ 20 ≤ 2 ^ 18 * 16 := by norm_num
    nlinarith only [ht_ge, hr4, this]
  let M : ℕ := k / (2 * r - 1)
  let s : ℕ := 3 * k / (2 * t)
  let e : ℕ := k / (16 * r * t)
  have hk1 : 1 ≤ k := by
    have : 0 < 100000 * r ^ 2 * t ^ 4 := by positivity
    omega
  have hraw_cnt := card_cheap_tuples_le (k := k) (n := t + 2) (b := s + e) (m := r + 1)
    (Nat.add_pos_left (Nat.add_pos_right t (by norm_num)) _) raw hraw_len
  have h9 : 9 ^ (s + e) ≤ 2 ^ (4 * (s + e)) := by
    calc 9 ^ (s + e) ≤ (2 ^ 4) ^ (s + e) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (4 * (s + e)) := by rw [← pow_mul]
  have hbase : t + 2 + (s + e) ≤ 2 ^ (t - 15) := by
    have hse : s + e ≤ 2 * k / t := by
      dsimp only [s, e]
      have h2 : k / (16 * r * t) ≤ k / (2 * t) := Nat.div_le_div_left (by nlinarith only [hr, ht_big]) (by positivity)
      have h3 : 3 * k / (2 * t) + k / (2 * t) ≤ 4 * k / (2 * t) := by
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        have a1 := Nat.div_mul_le_self (3 * k) (2 * t)
        have a2 := Nat.div_mul_le_self k (2 * t)
        nlinarith only [a1, a2]
      have h4 : 4 * k / (2 * t) = 2 * k / t := by
        rw [show 4 * k = 2 * (2 * k) by ring, Nat.mul_div_mul_left _ _ (by norm_num)]
      omega
    have ht2 : t + 2 ≤ k / t := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      have ht2_le : (t + 2) * t ≤ t ^ 4 := by
        have ht10 : 10 ≤ t := by omega
        have ha : (t + 2) * t ≤ 2 * t ^ 2 := by nlinarith only [ht10]
        have hb : 2 * t ^ 2 ≤ t ^ 3 := by nlinarith only [ht10]
        nlinarith only [ha, hb, ht10]
      nlinarith only [hk_gt_t5, hr2, ht2_le]
    have htot : t + 2 + (s + e) ≤ 3 * k / t := by
      have : k / t + 2 * k / t ≤ 3 * k / t := by
        apply (Nat.le_div_iff_mul_le (by omega)).mpr
        have a1 := Nat.div_mul_le_self k t
        have a2 := Nat.div_mul_le_self (2 * k) t
        nlinarith only [a1, a2]
      omega
    have h3k : 3 * k / t ≤ 2 ^ (t - 15) := by
      apply (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr
      have h3t : 3 * 2 ^ 15 ≤ t := by
        have : 3 * 2 ^ 15 = 98304 := by norm_num
        omega
      calc 3 * k ≤ 3 * 2 ^ t := Nat.mul_le_mul_left 3 htk2
        _ = 3 * (2 ^ 15 * 2 ^ (t - 15)) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        _ = 3 * 2 ^ 15 * 2 ^ (t - 15) := by ring
        _ ≤ t * 2 ^ (t - 15) := Nat.mul_le_mul_right _ h3t
        _ ≤ t * 2 ^ (t - 15) + (t - 1) := Nat.le_add_right _ _
    exact le_trans htot h3k
  have hpow_base : (t + 2 + (s + e)) ^ (s + e + (r + 1)) ≤ 2 ^ ((t - 15) * (s + e + (r + 1))) := by
    calc (t + 2 + (s + e)) ^ (s + e + (r + 1))
        ≤ (2 ^ (t - 15)) ^ (s + e + (r + 1)) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((t - 15) * (s + e + (r + 1))) := by rw [← pow_mul]
  have hbound1 : (@Finset.filter (Fin (r + 1) → (Fin k → Bool)) (fun tup =>
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (t + 2) C ∧ C.size ≤ s + e ∧
        ∀ j : Fin (r + 1), ∃ w : Fin (t + 2 + C.size),
          ∀ i, (C.wires (raw i)).getD w.val false = tup j i) (Classical.decPred _) Finset.univ).card ≤
      2 ^ (6 * (s + e) + (r + 1) + (t - 15) * (s + e + (r + 1))) := by
    have hfilt_eq : (@Finset.filter (Fin (r + 1) → (Fin k → Bool)) (fun tup =>
        ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack (t + 2) C ∧ C.size ≤ s + e ∧
          ∀ j : Fin (r + 1), ∃ w : Fin (t + 2 + C.size),
            ∀ i, (C.wires (raw i)).getD w.val false = tup j i) (Classical.decPred _) Finset.univ).card ≤
        2 ^ (2 * (s + e) + (r + 1)) * 9 ^ (s + e) * (t + 2 + (s + e)) ^ (s + e + (r + 1)) := by
      refine le_trans (le_of_eq ?_) hraw_cnt
      congr 1
    calc _
        ≤ 2 ^ (2 * (s + e) + (r + 1)) * 9 ^ (s + e) * (t + 2 + (s + e)) ^ (s + e + (r + 1)) := hfilt_eq
      _ ≤ 2 ^ (2 * (s + e) + (r + 1)) * 2 ^ (4 * (s + e)) * 2 ^ ((t - 15) * (s + e + (r + 1))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h9) hpow_base
      _ = 2 ^ (6 * (s + e) + (r + 1) + (t - 15) * (s + e + (r + 1))) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
  refine le_trans hbound1 (Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_)
  have hst : s * t ≤ 3 * k / 2 := by
    dsimp only [s]
    have h1 := Nat.div_mul_le_self (3 * k) (2 * t)
    have : 3 * k / (2 * t) * (2 * t) = 2 * (3 * k / (2 * t) * t) := by ring
    omega
  have het : e * t ≤ k / (16 * r) := by
    dsimp only [e]
    have h1 := Nat.div_mul_le_self k (16 * r * t)
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc k / (16 * r * t) * t * (16 * r) = k / (16 * r * t) * (16 * r * t) := by ring
      _ ≤ k := h1
  have hs_ge : k / t ≤ s := by
    dsimp only [s]
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have h1 := Nat.div_mul_le_self k t
    nlinarith only [h1]
  have h9s_gt : (r + 1) * t ≤ 9 * (s + e) := by
    have h1 : (r + 1) * t ^ 2 ≤ k := by
      have ha : r + 1 ≤ r ^ 2 := by nlinarith only [hr]
      have hb : t ^ 2 ≤ t ^ 4 := by
        have ht1 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith only [ht1]
      have hc : (r + 1) * t ^ 2 ≤ r ^ 2 * t ^ 4 := Nat.mul_le_mul ha hb
      linarith only [hc, hk_gt_t5]
    have h2 : (r + 1) * t ≤ k / t := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [h1])
    linarith only [h2, hs_ge]
  have hM_lb : k + r * M ≥ 3 * k / 2 + k / (4 * r) - r := by
    have h1 := Nat.lt_div_mul_add (a := k) (by omega : 0 < 2 * r - 1)
    have h2 : (2 * r - 1) * M + (2 * r - 1) > k := by dsimp only [M]; nlinarith only [h1]
    have h3 : (2 * r - 1) * (2 * r * M) + 2 * r * (2 * r - 1) ≥ 2 * r * k := by
      have heq : (2 * r - 1) * (2 * r * M) + 2 * r * (2 * r - 1) = 2 * r * ((2 * r - 1) * M + (2 * r - 1)) := by ring
      rw [heq]
      exact Nat.mul_le_mul_left (2 * r) (le_of_lt h2)
    have h4 : 2 * (2 * r - 1) * (k + r * M + r) ≥ (3 * (2 * r - 1) + 1) * k := by
      have ha : 2 * (2 * r - 1) * (k + r * M + r) = 2 * (2 * r - 1) * k + ((2 * r - 1) * (2 * r * M) + 2 * r * (2 * r - 1)) := by ring
      have hb : (3 * (2 * r - 1) + 1) * k = 2 * (2 * r - 1) * k + 2 * r * k := by
        have : 2 * r - 1 + 1 = 2 * r := by omega
        nlinarith only [this]
      omega
    have h5 : k / (4 * r) * (2 * (2 * r - 1)) ≤ k := by
      have hdiv := Nat.div_mul_le_self k (4 * r)
      have hle : 2 * (2 * r - 1) ≤ 4 * r := by omega
      exact le_trans (Nat.mul_le_mul_left _ hle) hdiv
    have h6 : (3 * k / 2) * (2 * (2 * r - 1)) ≤ 3 * (2 * r - 1) * k := by
      have hdiv := Nat.div_mul_le_self (3 * k) 2
      nlinarith only [hdiv, hr]
    have h7 : 2 * (2 * r - 1) * (3 * k / 2 + k / (4 * r)) ≤ 2 * (2 * r - 1) * (k + r * M + r) := by
      linarith only [h4, h5, h6]
    have h8 : 3 * k / 2 + k / (4 * r) ≤ k + r * M + r :=
      Nat.le_of_mul_le_mul_left h7 (by omega)
    omega
  have hgap : k / (16 * r) + k / (6 * r) + r ≤ k / (4 * r) := by
    have h1 := Nat.div_mul_le_self k (16 * r)
    have h2 := Nat.div_mul_le_self k (6 * r)
    have h3 := Nat.lt_div_mul_add (a := k) (by positivity : 0 < 4 * r)
    have h4 : 100 * r ^ 2 ≤ k := by
      have ht4 : 1 ≤ t ^ 4 := Nat.one_le_pow _ _ (by omega)
      nlinarith only [hk_gt_t5, ht4]
    nlinarith only [h1, h2, h3, h4, hr]
  have hexp : 6 * (s + e) + (r + 1) + (t - 15) * (s + e + (r + 1)) ≤ (s + e) * t := by
    have hsub : (t - 15) * (s + e + (r + 1)) + 15 * (s + e + (r + 1)) = t * (s + e + (r + 1)) := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith only [hsub, h9s_gt, ht_big]
  have hse_t : (s + e) * t ≤ 3 * k / 2 + k / (16 * r) := by nlinarith only [hst, het]
  dsimp only [M] at hM_lb
  omega

theorem huv_bound_aux {r k t : ℕ} (hr : 2 ≤ r) (ht_big : 2 ^ 20 ≤ t)
    (hk_ge_2000r2t : 20000 * r ^ 2 * t ≤ k) :
    let M := k / (2 * r - 1)
    ((k - M) / t + k / (64 * r ^ 2 * t)) + r * (M / t + k / (64 * r ^ 2 * t) + 1) ≤
      3 * k / (2 * t) - k / (16 * r * t) := by
  intro M
  have h1 : (k - M) / t * t ≤ k - M := Nat.div_mul_le_self _ _
  have h2 : M / t * t ≤ M := Nat.div_mul_le_self _ _
  have h3 : k / (64 * r ^ 2 * t) * (64 * r ^ 2 * t) ≤ k := Nat.div_mul_le_self _ _
  have h4 : (2 * r - 1) * M ≤ k := by dsimp only [M]; exact Nat.mul_div_le k (2 * r - 1)
  have hM_le : M ≤ k := Nat.div_le_self _ _
  have h5 : (2 * r - 1) * (k - M + r * M) ≤ (3 * r - 2) * k := by
    have hrM : r * M = M + (r - 1) * M := by
      calc r * M = (1 + (r - 1)) * M := by rw [Nat.add_sub_cancel' (by omega)]
        _ = M + (r - 1) * M := by ring
    have hkm : k - M + r * M = k + (r - 1) * M := by omega
    rw [hkm]
    have heq : (2 * r - 1) * (k + (r - 1) * M) = (2 * r - 1) * k + (r - 1) * ((2 * r - 1) * M) := by ring
    have hle : (r - 1) * ((2 * r - 1) * M) ≤ (r - 1) * k := Nat.mul_le_mul_left _ h4
    have hsum : (2 * r - 1) * k + (r - 1) * k = (3 * r - 2) * k := by
      have : (2 * r - 1) + (r - 1) = 3 * r - 2 := by omega
      rw [← add_mul, this]
    omega
  have h6 : 2 * (2 * r - 1) * ((k - M) / t + r * (M / t)) * t ≤ (6 * r - 4) * k := by
    have ha : ((k - M) / t + r * (M / t)) * t ≤ k - M + r * M := by nlinarith only [h1, h2]
    have hb : 2 * (2 * r - 1) * (((k - M) / t + r * (M / t)) * t) ≤ 2 * (2 * r - 1) * (k - M + r * M) :=
      Nat.mul_le_mul_left _ ha
    have hc : 2 * ((2 * r - 1) * (k - M + r * M)) ≤ 2 * ((3 * r - 2) * k) := Nat.mul_le_mul_left 2 h5
    have hd : 2 * ((3 * r - 2) * k) = (6 * r - 4) * k := by
      have : 2 * (3 * r - 2) = 6 * r - 4 := by omega
      rw [← mul_assoc, this]
    nlinarith only [hb, hc, hd]
  have h7 : 3 * k / (2 * t) * (2 * t) + (2 * t) > 3 * k := Nat.lt_div_mul_add (by positivity)
  have h8 : k / (16 * r * t) * (16 * r * t) ≤ k := Nat.div_mul_le_self _ _
  have h2r_le : 2 * r - 1 ≤ 2 * r := by omega
  have h9 : (((k - M) / t + k / (64 * r ^ 2 * t)) + r * (M / t + k / (64 * r ^ 2 * t) + 1) + k / (16 * r * t)) *
      (32 * r * (2 * r - 1) * t) ≤
      (3 * k / (2 * t)) * (32 * r * (2 * r - 1) * t) := by
    have hA : ((k - M) / t + r * (M / t)) * (32 * r * (2 * r - 1) * t) ≤ 16 * r * (6 * r - 4) * k := by
      have : ((k - M) / t + r * (M / t)) * (32 * r * (2 * r - 1) * t) =
          16 * r * (2 * (2 * r - 1) * ((k - M) / t + r * (M / t)) * t) := by ring
      rw [this]
      have := Nat.mul_le_mul_left (16 * r) h6
      linarith only [this]
    have h32_le : 32 * r * (2 * r - 1) * t ≤ 64 * r ^ 2 * t := by
      calc 32 * r * (2 * r - 1) * t = (32 * r * t) * (2 * r - 1) := by ring
        _ ≤ (32 * r * t) * (2 * r) := Nat.mul_le_mul_left _ h2r_le
        _ = 64 * r ^ 2 * t := by ring
    have hB : (r + 1) * (k / (64 * r ^ 2 * t)) * (32 * r * (2 * r - 1) * t) ≤ (r + 1) * k := by
      have h1' := Nat.mul_le_mul_left (k / (64 * r ^ 2 * t)) h32_le
      have h2' := Nat.mul_le_mul_left (r + 1) h1'
      have h3' : (r + 1) * (k / (64 * r ^ 2 * t)) * (32 * r * (2 * r - 1) * t) ≤
          (r + 1) * (k / (64 * r ^ 2 * t) * (64 * r ^ 2 * t)) := by linarith only [h2']
      exact le_trans h3' (Nat.mul_le_mul_left (r + 1) h3)
    have hC : k / (16 * r * t) * (32 * r * (2 * r - 1) * t) ≤ 2 * (2 * r - 1) * k := by
      have : k / (16 * r * t) * (32 * r * (2 * r - 1) * t) =
          2 * (2 * r - 1) * (k / (16 * r * t) * (16 * r * t)) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ h8
    have hD : r * (32 * r * (2 * r - 1) * t) + 16 * r * (2 * r - 1) * (2 * t) ≤ 2 * r * k := by
      have hfac : r * (32 * r * (2 * r - 1) * t) + 16 * r * (2 * r - 1) * (2 * t) =
          r * (32 * r * (2 * r - 1) * t + 32 * (2 * r - 1) * t) := by ring
      rw [hfac]
      have hinner : 32 * r * (2 * r - 1) * t + 32 * (2 * r - 1) * t ≤ 2 * k := by
        have hb : 32 * (2 * r - 1) * t ≤ 32 * r * (2 * r - 1) * t := by
          calc 32 * (2 * r - 1) * t = 32 * ((2 * r - 1) * t) := by ring
            _ ≤ (32 * r) * ((2 * r - 1) * t) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 32 (by omega))
            _ = 32 * r * (2 * r - 1) * t := by ring
        linarith only [h32_le, hb, hk_ge_2000r2t]
      have := Nat.mul_le_mul_left r hinner
      linarith only [this]
    have hRHS : (3 * k / (2 * t)) * (32 * r * (2 * r - 1) * t) + 16 * r * (2 * r - 1) * (2 * t) ≥
        48 * r * (2 * r - 1) * k := by
      have : (3 * k / (2 * t)) * (32 * r * (2 * r - 1) * t) + 16 * r * (2 * r - 1) * (2 * t) =
          16 * r * (2 * r - 1) * (3 * k / (2 * t) * (2 * t) + 2 * t) := by ring
      rw [this]
      have := Nat.mul_le_mul_left (16 * r * (2 * r - 1)) (le_of_lt h7)
      linarith only [this]
    have hcoeff : 16 * r * (6 * r - 4) + (r + 1) + 2 * (2 * r - 1) + 2 * r ≤ 48 * r * (2 * r - 1) := by
      have h2r1 : 2 * r - 1 + 1 = 2 * r := by omega
      have h6r4 : 6 * r - 4 + 4 = 6 * r := by omega
      nlinarith only [hr, h2r1, h6r4]
    have hsum_k : (16 * r * (6 * r - 4) + (r + 1) + 2 * (2 * r - 1) + 2 * r) * k ≤ 48 * r * (2 * r - 1) * k :=
      Nat.mul_le_mul_right k hcoeff
    have hsplit : ((k - M) / t + k / (64 * r ^ 2 * t) + r * (M / t + k / (64 * r ^ 2 * t) + 1) + k / (16 * r * t)) *
        (32 * r * (2 * r - 1) * t) =
        ((k - M) / t + r * (M / t)) * (32 * r * (2 * r - 1) * t) +
        (r + 1) * (k / (64 * r ^ 2 * t)) * (32 * r * (2 * r - 1) * t) +
        k / (16 * r * t) * (32 * r * (2 * r - 1) * t) +
        r * (32 * r * (2 * r - 1) * t) := by ring
    linarith only [hsplit, hA, hB, hC, hD, hRHS, hsum_k]
  have hpos9 : 0 < 32 * r * (2 * r - 1) * t := by
    have : 0 < 2 * r - 1 := by omega
    positivity
  have h10 := Nat.le_of_mul_le_mul_right h9 hpos9
  omega

end PEqualNP.Outside.L_lib_1973_aux

theorem PEqualNP.Outside.L_lib_1973 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ r : Nat, 2 ≤ r → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let name := Fin k → Bool
  let raw := fun i : Fin k => List.ofFn (fun j : Fin t => i.val.testBit j.val) ++ [false,true]
  let bank := fun (n : Nat) (input : Fin k → List Bool) (S : Finset name) (b : Nat) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧ C.size ≤ b ∧
      ∀ f ∈ S, ∃ w : Fin (n+C.size), ∀ i, (C.wires (input i)).getD w.val false = f i
  let price := fun (f : name) => sInf {b : Nat | bank (t+2) raw {f} b}
  let s := 3*k/(2*t)
  let e := k/(16*r*t)
  let names : Finset name := Finset.univ
  let good := names.filter (fun x => ∃ F : Finset name, x ∈ F ∧
    2^(k/(128*r^2)) ≤ F.card ∧ (∀ y ∈ F, price y = price x) ∧
    (∃ (h : name) (u v : Nat), u+r*v ≤ s-e ∧ bank (t+2) raw {h} u ∧
      ∀ y ∈ F, bank (t+3) (fun i => raw i ++ [h i]) {y} v) ∧
    ∀ S : Finset name, S ⊆ F → r < S.card → ¬ bank (t+2) raw S (s+e))
  2^k ≤ good.card + 2^(k-k/(256*r^2))) := by
  open PEqualNP.Outside.L_lib_1973_aux in
  intro r hr
  let T0 : ℕ := 2 ^ 18 * r ^ 4
  refine ⟨2 ^ T0, ?_⟩
  intro k t hkK htk1 htk2
  intro name raw bank price s e names good
  classical
  have ht_ge : T0 ≤ t := by
    by_contra hlt
    have h1 : 2 ^ t < 2 ^ T0 := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega)
    omega
  have hr2 : 4 ≤ r ^ 2 := by nlinarith only [hr]
  have hr4 : 16 ≤ r ^ 4 := by nlinarith only [hr2]
  have ht_big : 2 ^ 20 ≤ t := by
    dsimp only [T0] at ht_ge
    have : 2 ^ 20 ≤ 2 ^ 18 * 16 := by norm_num
    nlinarith only [ht_ge, hr4, this]
  have hk_gt_t5 : 100000 * r ^ 2 * t ^ 4 < k := by
    have ht1 : 23 ≤ t - 1 := by omega
    have h5 := pow_two_gt_fifth (t - 1) ht1
    have h1 : 100000 * r ^ 2 * t ^ 4 ≤ (t - 1) ^ 5 := by
      have hrt : 100000 * r ^ 2 * 2 ≤ t - 1 := by
        dsimp only [T0] at ht_ge
        have : 2 ^ 18 * r ^ 4 = 2 ^ 18 * r ^ 2 * r ^ 2 := by ring
        have h1 : 100000 * r ^ 2 * 2 + 1 ≤ t := by nlinarith only [ht_ge, hr2, this]
        omega
      have ht_le : t ^ 4 ≤ 2 * (t - 1) ^ 4 := by
        have htm : 2 ^ 19 ≤ t - 1 := by omega
        have h2 : t ≤ (t - 1) + 1 := by omega
        have : ((t - 1) + 1) ^ 4 ≤ 2 * (t - 1) ^ 4 := by
          have a1 : 10 ≤ t - 1 := by omega
          have a2 : 10 * (t - 1) ≤ (t - 1) ^ 2 := by nlinarith only [a1]
          have a3 : 10 * (t - 1) ^ 2 ≤ (t - 1) ^ 3 := by nlinarith only [a1, a2]
          have a4 : 10 * (t - 1) ^ 3 ≤ (t - 1) ^ 4 := by nlinarith only [a1, a3]
          nlinarith only [a1, a2, a3, a4]
        exact le_trans (Nat.pow_le_pow_left h2 4) this
      calc 100000 * r ^ 2 * t ^ 4
          ≤ 100000 * r ^ 2 * (2 * (t - 1) ^ 4) := Nat.mul_le_mul_left _ ht_le
        _ = (100000 * r ^ 2 * 2) * (t - 1) ^ 4 := by ring
        _ ≤ (t - 1) * (t - 1) ^ 4 := Nat.mul_le_mul_right _ hrt
        _ = (t - 1) ^ 5 := by ring
    omega
  have hraw_len : ∀ i : Fin k, (raw i).length = t + 2 := by
    intro i; simp [raw]
  have hraw_bit : ∀ (i : Fin k) (j : Fin t), (raw i).getD j.val false = i.val.testBit j.val := by
    intro i j
    simp [raw, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show j.val < (List.ofFn (fun j : Fin t => i.val.testBit j.val)).length by simp)]
  have hraw_false : ∀ i : Fin k, (raw i).getD t false = false := by
    intro i
    simp [raw, List.getD_eq_getElem?_getD]
  have hraw_true : ∀ i : Fin k, (raw i).getD (t + 1) false = true := by
    intro i
    simp [raw, List.getD_eq_getElem?_getD]
  let M : ℕ := k / (2 * r - 1)
  have hM_le : M ≤ k := Nat.div_le_self k (2 * r - 1)
  have hlup_size : ∀ (n : ℕ) (hn : t + 2 ≤ n) (input : Fin k → List Bool)
      (hilen : ∀ i, (input i).length = n)
      (hibit : ∀ (i : Fin k) (j : Fin t), (input i).getD j.val false = i.val.testBit j.val)
      (hif : ∀ i, (input i).getD t false = false)
      (hit : ∀ i, (input i).getD (t + 1) false = true)
      (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ k)
      (f : Fin k → Bool) (hsupp : ∀ i : Fin k, ¬ (lo ≤ i.val ∧ i.val < hi) → f i = false),
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (wOut : Fin (n + C.size)),
        PEqualNP.MetaComplexity.FanInTwo C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack n C ∧
        C.size ≤ (hi - lo) / t + k / (64 * r ^ 2 * t) ∧
        ∀ i : Fin k, (C.wires (input i)).getD wOut.val false = f i :=
    lupanov_bound_aux hr ht_ge htk1 htk2 hk_gt_t5
  have hprice_le : ∀ f : name, price f ≤ 2 * k := by
    intro f
    obtain ⟨C, wOut, hfan, hback, hsize, hev⟩ :=
      hlup_size (t + 2) (le_refl _) raw hraw_len hraw_bit hraw_false hraw_true 0 k (Nat.zero_le _) (le_refl _) f
        (fun i hi => absurd ⟨Nat.zero_le _, i.isLt⟩ hi)
    have hbank : bank (t + 2) raw {f} C.size :=
      ⟨C, hfan, hback, le_refl _, fun g hg => by rw [Finset.mem_singleton.mp hg]; exact ⟨wOut, hev⟩⟩
    have hle : price f ≤ C.size := Nat.sInf_le hbank
    have hsz : C.size ≤ 2 * k := by
      have h1 : (k - 0) / t ≤ k := Nat.div_le_self _ _
      have h2 : k / (64 * r ^ 2 * t) ≤ k := Nat.div_le_self _ _
      omega
    exact le_trans hle hsz
  let suff : name → (Fin (k - M) → Bool) := fun f j => f ⟨M + j.val, by omega⟩
  let pref : name → (Fin M → Bool) := fun f j => f ⟨j.val, by omega⟩
  let B : (Fin (k - M) → Bool) → ℕ → Finset name := fun z pv =>
    names.filter (fun y => suff y = z ∧ price y = pv)
  have hB_card_le : ∀ z pv, (B z pv).card ≤ 2 ^ M := by
    intro z pv
    have hinj : Set.InjOn pref (B z pv : Set name) := by
      intro x hx y hy hxy
      simp only [B, names, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      funext i
      by_cases hi : i.val < M
      · exact congrFun hxy ⟨i.val, hi⟩
      · have hi_lt := i.isLt
        have h1 := congrFun (hx.1.trans hy.1.symm) ⟨i.val - M, by omega⟩
        have hieq : (⟨M + (i.val - M), by omega⟩ : Fin k) = i :=
          Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
        simpa [suff, hieq] using h1
    calc (B z pv).card = ((B z pv).image pref).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin M → Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ M := by simp [Fintype.card_pi]
  let cheapAll : Finset (Fin (r + 1) → name) :=
    @Finset.filter (Fin (r + 1) → name) (fun tup =>
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (t + 2) C ∧ C.size ≤ s + e ∧
        ∀ j : Fin (r + 1), ∃ w : Fin (t + 2 + C.size), ∀ i, (C.wires (raw i)).getD w.val false = tup j i)
      (Classical.decPred _) Finset.univ
  have hcheap_card : cheapAll.card ≤ 2 ^ (k + r * M - k / (6 * r)) :=
    cheap_card_bound_aux hr ht_ge htk2 hk_gt_t5 raw hraw_len
  let smallPairs : Finset ((Fin (k - M) → Bool) × Fin (2 * k + 1)) :=
    Finset.univ.filter (fun zp => (B zp.1 zp.2.val).card < 2 ^ (M - k / (200 * r ^ 2)))
  let inSmall : Finset name := smallPairs.biUnion (fun zp => B zp.1 zp.2.val)
  let badR1Of : (Fin (k - M) → Bool) → ℕ → Finset (Fin (r + 1) → name) := fun z pv =>
    cheapAll.filter (fun tup => ∀ j : Fin (r + 1), tup j ∈ B z pv)
  let dirtyPairs : Finset ((Fin (k - M) → Bool) × Fin (2 * k + 1)) :=
    Finset.univ.filter (fun zp => 2 ^ ((r + 1) * M - k / (12 * r)) ≤ (badR1Of zp.1 zp.2.val).card)
  let inDirty : Finset name := dirtyPairs.biUnion (fun zp => B zp.1 zp.2.val)
  let badROf : name → Finset (Fin r → name) := fun x =>
    Finset.univ.filter (fun g =>
      (∀ j : Fin r, g j ∈ B (suff x) (price x)) ∧
      Fin.cons x g ∈ cheapAll)
  let heavy : Finset name := names.filter (fun x => 2 ^ (r * M - k / (12 * r)) ≤ (badROf x).card)
  have hM_ge : k / (2 * r) ≤ M := by
    dsimp only [M]
    exact Nat.div_le_div_left (by omega) (by omega)
  have hM_big : k / (10 * r) ≤ M := by
    exact le_trans (Nat.div_le_div_left (by omega) (by positivity)) hM_ge
  have hk_div_big : 2000 * r ^ 2 ≤ k / (256 * r ^ 2) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have ha : 256 * r ^ 2 ≤ t := by
      dsimp only [T0] at ht_ge
      nlinarith only [ht_ge, hr2]
    have hb : t ≤ t ^ 4 := by
      have ht3 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ (by omega)
      calc t = t * 1 := by ring
        _ ≤ t * t ^ 3 := Nat.mul_le_mul_left t ht3
        _ = t ^ 4 := by ring
    have hc : 256 * r ^ 2 ≤ t ^ 4 := le_trans ha hb
    have hd : 2000 * r ^ 2 * (256 * r ^ 2) ≤ 100000 * r ^ 2 * t ^ 4 := by
      calc 2000 * r ^ 2 * (256 * r ^ 2) ≤ 100000 * r ^ 2 * (256 * r ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
        _ ≤ 100000 * r ^ 2 * t ^ 4 := Nat.mul_le_mul_left _ hc
    omega
  have hk_ge_2000r2t : 20000 * r ^ 2 * t ≤ k := by
    have ht3 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc 20000 * r ^ 2 * t ≤ 100000 * r ^ 2 * t * 1 := by
          rw [mul_one]; exact Nat.mul_le_mul_right t (Nat.mul_le_mul_right (r ^ 2) (by norm_num))
      _ ≤ 100000 * r ^ 2 * t * t ^ 3 := Nat.mul_le_mul_left _ ht3
      _ = 100000 * r ^ 2 * t ^ 4 := by ring
      _ ≤ k := le_of_lt hk_gt_t5
  have hk_ge_20000r2 : 20000 * r ^ 2 ≤ k := by
    calc 20000 * r ^ 2 ≤ 20000 * r ^ 2 * t := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ k := hk_ge_2000r2t
  have h2k_pow : 2 * k + 1 ≤ 2 ^ (k / (200 * r ^ 2) - k / (256 * r ^ 2) - 2) := by
    have hdiff : 2 * t ≤ k / (200 * r ^ 2) - k / (256 * r ^ 2) - 2 := by
      have h2 := Nat.div_mul_le_self k (256 * r ^ 2)
      have h3 : (k / (256 * r ^ 2) + 2 * t + 2) * (200 * r ^ 2) < k := by
        have ha : (k / (256 * r ^ 2)) * (200 * r ^ 2) * 256 ≤ 200 * k := by nlinarith only [h2]
        have hb : (2 * t + 2) * (200 * r ^ 2) * 256 ≤ 55 * k := by
          have hc : 2 * t + 2 ≤ 3 * t := by omega
          have hd : (2 * t + 2) * (200 * r ^ 2) * 256 ≤ 153600 * r ^ 2 * t := by nlinarith only [hc]
          have he : 153600 * r ^ 2 * t ≤ 8 * (20000 * r ^ 2 * t) := by
            calc 153600 * r ^ 2 * t = 153600 * (r ^ 2 * t) := by ring
              _ ≤ 160000 * (r ^ 2 * t) := Nat.mul_le_mul_right _ (by norm_num)
              _ = 8 * (20000 * r ^ 2 * t) := by ring
          linarith only [hd, he, hk_ge_2000r2t]
        nlinarith only [ha, hb, hk_ge_2000r2t, hr2, ht_big]
      have h4 : k / (256 * r ^ 2) + 2 * t + 2 ≤ k / (200 * r ^ 2) :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (le_of_lt h3)
      omega
    calc 2 * k + 1 ≤ 2 ^ (t + 2) := by
          have : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [pow_add]; ring
          have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
          omega
      _ ≤ 2 ^ (k / (200 * r ^ 2) - k / (256 * r ^ 2) - 2) :=
          Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
  have hsmall_card : inSmall.card ≤ 2 ^ (k - k / (256 * r ^ 2) - 2) := by
    have h1 : inSmall.card ≤ smallPairs.card * 2 ^ (M - k / (200 * r ^ 2)) := by
      calc inSmall.card
          ≤ ∑ zp ∈ smallPairs, (B zp.1 zp.2.val).card := Finset.card_biUnion_le
        _ ≤ ∑ _zp ∈ smallPairs, 2 ^ (M - k / (200 * r ^ 2)) :=
            Finset.sum_le_sum (fun zp hzp => le_of_lt (Finset.mem_filter.mp hzp).2)
        _ = smallPairs.card * 2 ^ (M - k / (200 * r ^ 2)) := by simp
    have h2 : smallPairs.card ≤ 2 ^ (k - M) * (2 * k + 1) := by
      calc smallPairs.card ≤ (Finset.univ : Finset ((Fin (k - M) → Bool) × Fin (2 * k + 1))).card :=
            Finset.card_filter_le _ _
        _ = 2 ^ (k - M) * (2 * k + 1) := by simp [Fintype.card_prod, Fintype.card_pi]
    have hsub_le : k / (200 * r ^ 2) ≤ M := by
      have : k / (200 * r ^ 2) ≤ k / (10 * r) := Nat.div_le_div_left (by nlinarith only [hr]) (by positivity)
      omega
    calc inSmall.card
        ≤ 2 ^ (k - M) * (2 * k + 1) * 2 ^ (M - k / (200 * r ^ 2)) :=
          le_trans h1 (Nat.mul_le_mul_right _ h2)
      _ ≤ 2 ^ (k - M) * 2 ^ (k / (200 * r ^ 2) - k / (256 * r ^ 2) - 2) * 2 ^ (M - k / (200 * r ^ 2)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2k_pow)
      _ = 2 ^ ((k - M) + (k / (200 * r ^ 2) - k / (256 * r ^ 2) - 2) + (M - k / (200 * r ^ 2))) := by
          rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (k - k / (256 * r ^ 2) - 2) := by
          apply Nat.pow_le_pow_right (by norm_num : 0 < 2)
          have hle2 : k / (256 * r ^ 2) + 2 ≤ k / (200 * r ^ 2) := by
            have h2 := Nat.div_mul_le_self k (256 * r ^ 2)
            have h3 : (k / (256 * r ^ 2) + 2) * (200 * r ^ 2) ≤ k := by
              have ha : (k / (256 * r ^ 2)) * (200 * r ^ 2) * 256 ≤ 200 * k := by nlinarith only [h2]
              have hb : 2 * (200 * r ^ 2) * 256 ≤ 56 * k := by linarith only [hk_ge_20000r2]
              nlinarith only [ha, hb]
            exact (Nat.le_div_iff_mul_le (by positivity)).mpr h3
          omega
  have hdirty_card : inDirty.card ≤ 2 ^ (k - k / (256 * r ^ 2) - 2) := by
    have hdisj : (dirtyPairs : Set ((Fin (k - M) → Bool) × Fin (2 * k + 1))).PairwiseDisjoint
        (fun zp => badR1Of zp.1 zp.2.val) := by
      intro zp1 _ zp2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro tup h1 h2
      have m1 := (Finset.mem_filter.mp h1).2 ⟨0, by omega⟩
      have m2 := (Finset.mem_filter.mp h2).2 ⟨0, by omega⟩
      simp only [B, names, Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
      apply hne
      exact Prod.ext (m1.1.symm.trans m2.1) (Fin.ext (m1.2.symm.trans m2.2))
    have hsub_ch : dirtyPairs.biUnion (fun zp => badR1Of zp.1 zp.2.val) ⊆ cheapAll := by
      intro tup htup
      rcases Finset.mem_biUnion.mp htup with ⟨zp, _, hmem⟩
      exact (Finset.mem_filter.mp hmem).1
    have hsum_dirty : dirtyPairs.card * 2 ^ ((r + 1) * M - k / (12 * r)) ≤ cheapAll.card := by
      calc dirtyPairs.card * 2 ^ ((r + 1) * M - k / (12 * r))
          = ∑ _zp ∈ dirtyPairs, 2 ^ ((r + 1) * M - k / (12 * r)) := by simp
        _ ≤ ∑ zp ∈ dirtyPairs, (badR1Of zp.1 zp.2.val).card :=
            Finset.sum_le_sum (fun zp hzp => (Finset.mem_filter.mp hzp).2)
        _ = (dirtyPairs.biUnion (fun zp => badR1Of zp.1 zp.2.val)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ cheapAll.card := Finset.card_le_card hsub_ch
    have hdp_le : dirtyPairs.card ≤ 2 ^ (k - M - k / (12 * r)) := by
      have hpos : 0 < 2 ^ ((r + 1) * M - k / (12 * r)) := by positivity
      have hexp : k + r * M - k / (6 * r) ≤ (k - M - k / (12 * r)) + ((r + 1) * M - k / (12 * r)) := by
        have h1 : k / (12 * r) ≤ r * M := by
          have : k / (12 * r) ≤ k / (10 * r) := Nat.div_le_div_left (by omega) (by positivity)
          nlinarith
        have h2 : k / (12 * r) + k / (12 * r) ≤ k / (6 * r) := by
          have a1 := Nat.div_mul_le_self k (12 * r)
          have a2 := Nat.lt_div_mul_add (a := k) (by positivity : 0 < 6 * r)
          nlinarith
        have h3 : (r + 1) * M = r * M + M := by ring
        have h4 : k / (12 * r) + M ≤ k := by
          have : M ≤ k / 3 := by dsimp only [M]; exact Nat.div_le_div_left (by omega) (by norm_num)
          have : k / (12 * r) ≤ k / 3 := Nat.div_le_div_left (by omega) (by norm_num)
          omega
        omega
      have hmul : dirtyPairs.card * 2 ^ ((r + 1) * M - k / (12 * r)) ≤
          2 ^ (k - M - k / (12 * r)) * 2 ^ ((r + 1) * M - k / (12 * r)) := by
        rw [← pow_add]
        exact le_trans hsum_dirty (le_trans hcheap_card (Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp))
      exact Nat.le_of_mul_le_mul_right hmul hpos
    calc inDirty.card
        ≤ ∑ zp ∈ dirtyPairs, (B zp.1 zp.2.val).card := Finset.card_biUnion_le
      _ ≤ ∑ _zp ∈ dirtyPairs, 2 ^ M := Finset.sum_le_sum (fun zp _ => hB_card_le zp.1 zp.2.val)
      _ = dirtyPairs.card * 2 ^ M := by simp
      _ ≤ 2 ^ (k - M - k / (12 * r)) * 2 ^ M := Nat.mul_le_mul_right _ hdp_le
      _ = 2 ^ ((k - M - k / (12 * r)) + M) := by rw [← pow_add]
      _ ≤ 2 ^ (k - k / (256 * r ^ 2) - 2) := by
          apply Nat.pow_le_pow_right (by norm_num : 0 < 2)
          have h1 : k / (256 * r ^ 2) + 2 ≤ k / (12 * r) := by
            have a1 := Nat.div_mul_le_self k (256 * r ^ 2)
            have a2 := Nat.lt_div_mul_add (a := k) (by positivity : 0 < 12 * r)
            nlinarith only [a1, a2, hk_ge_20000r2, hr]
          have h2 : M + k / (12 * r) ≤ k := by
            have : M ≤ k / 3 := by dsimp only [M]; exact Nat.div_le_div_left (by omega) (by norm_num)
            have : k / (12 * r) ≤ k / 3 := Nat.div_le_div_left (by omega) (by norm_num)
            omega
          omega
  have hheavy_card : heavy.card ≤ 2 ^ (k - k / (256 * r ^ 2) - 2) := by
    let consX : name → (Fin r → name) → (Fin (r + 1) → name) := fun x g => Fin.cons x g
    have hdisj : (heavy : Set name).PairwiseDisjoint (fun x => (badROf x).image (consX x)) := by
      intro x1 _ x2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro tup h1 h2
      rcases Finset.mem_image.mp h1 with ⟨g1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨g2, _, heq⟩
      exact hne (by simpa [consX] using (congrFun heq 0).symm)
    have hsub_ch : heavy.biUnion (fun x => (badROf x).image (consX x)) ⊆ cheapAll := by
      intro tup htup
      rcases Finset.mem_biUnion.mp htup with ⟨x, _, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨g, hg, rfl⟩
      exact (Finset.mem_filter.mp hg).2.2
    have hcons_inj : ∀ x : name, Function.Injective (consX x) := by
      intro x g1 g2 heq; funext j; simpa [consX] using congrFun heq j.succ
    have hsum_h : heavy.card * 2 ^ (r * M - k / (12 * r)) ≤ cheapAll.card := by
      calc heavy.card * 2 ^ (r * M - k / (12 * r))
          = ∑ _x ∈ heavy, 2 ^ (r * M - k / (12 * r)) := by simp
        _ ≤ ∑ x ∈ heavy, (badROf x).card :=
            Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = ∑ x ∈ heavy, ((badROf x).image (consX x)).card :=
            Finset.sum_congr rfl (fun x _ => (Finset.card_image_of_injective _ (hcons_inj x)).symm)
        _ = (heavy.biUnion (fun x => (badROf x).image (consX x))).card := (Finset.card_biUnion hdisj).symm
        _ ≤ cheapAll.card := Finset.card_le_card hsub_ch
    have hle : heavy.card ≤ 2 ^ (k - k / (12 * r)) := by
      have hpos : 0 < 2 ^ (r * M - k / (12 * r)) := by positivity
      have hexp : k + r * M - k / (6 * r) ≤ (k - k / (12 * r)) + (r * M - k / (12 * r)) := by
        have h1 : k / (12 * r) ≤ r * M := by
          have ha : k / (12 * r) ≤ k / (10 * r) := Nat.div_le_div_left (by omega) (by positivity)
          nlinarith only [ha, hM_big, hr]
        have h2 : k / (12 * r) + k / (12 * r) ≤ k / (6 * r) := by
          have a1 := Nat.div_mul_le_self k (12 * r)
          have a2 := Nat.lt_div_mul_add (a := k) (by positivity : 0 < 6 * r)
          nlinarith only [a1, a2, hr]
        have h3 : k / (12 * r) ≤ k := Nat.div_le_self _ _
        omega
      have hmul : heavy.card * 2 ^ (r * M - k / (12 * r)) ≤
          2 ^ (k - k / (12 * r)) * 2 ^ (r * M - k / (12 * r)) := by
        rw [← pow_add]
        exact le_trans hsum_h (le_trans hcheap_card (Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp))
      exact Nat.le_of_mul_le_mul_right hmul hpos
    refine le_trans hle (Nat.pow_le_pow_right (by norm_num : 0 < 2) ?_)
    have hlt : k / (256 * r ^ 2) + 2 ≤ k / (12 * r) := by
      have a1 := Nat.div_mul_le_self k (256 * r ^ 2)
      have a2 := Nat.lt_div_mul_add (a := k) (by positivity : 0 < 12 * r)
      nlinarith only [a1, a2, hk_ge_20000r2, hr]
    omega
  have hgood_of : ∀ x : name, x ∉ inSmall ∪ inDirty ∪ heavy → x ∈ good := by
    intro x hxn
    simp only [Finset.mem_union, not_or] at hxn
    rcases hxn with ⟨⟨hxns, hxnd⟩, hxnh⟩
    have hx_pr : price x < 2 * k + 1 := Nat.lt_succ_of_le (hprice_le x)
    let zp : (Fin (k - M) → Bool) × Fin (2 * k + 1) := (suff x, ⟨price x, hx_pr⟩)
    have hxB : x ∈ B zp.1 zp.2.val := Finset.mem_filter.mpr ⟨by simp [names], rfl, rfl⟩
    have hB_ge : 2 ^ (M - k / (200 * r ^ 2)) ≤ (B zp.1 zp.2.val).card := by
      by_contra hlt
      apply hxns
      exact Finset.mem_biUnion.mpr ⟨zp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hxB⟩
    have hbad1_lt : (badR1Of zp.1 zp.2.val).card < 2 ^ ((r + 1) * M - k / (12 * r)) := by
      by_contra hge
      apply hxnd
      exact Finset.mem_biUnion.mpr ⟨zp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hxB⟩
    have hbad2_lt : (badROf x).card < 2 ^ (r * M - k / (12 * r)) := by
      by_contra hge
      apply hxnh
      exact Finset.mem_filter.mpr ⟨by simp [names], by omega⟩
    let L : ℕ := 2 ^ (k / (128 * r ^ 2))
    have hL1 : 1 ≤ L := Nat.one_le_two_pow
    have hcol : L * L * 3 < (B zp.1 zp.2.val).card := by
      have hexp : 2 * (k / (128 * r ^ 2)) + 2 < M - k / (200 * r ^ 2) := by
        have h128 : k / (128 * r ^ 2) ≤ k / (128 * r) := Nat.div_le_div_left (by nlinarith only [hr]) (by positivity)
        have h200 : k / (200 * r ^ 2) ≤ k / (200 * r) := Nat.div_le_div_left (by nlinarith only [hr]) (by positivity)
        have a1 := Nat.div_mul_le_self k (128 * r)
        have a2 := Nat.div_mul_le_self k (200 * r)
        have a3 := Nat.lt_div_mul_add (a := k) (by positivity : 0 < 10 * r)
        have hlt : 2 * (k / (128 * r)) + k / (200 * r) + 2 < k / (10 * r) := by
          nlinarith only [a1, a2, a3, hk_ge_20000r2, hr]
        omega
      calc L * L * 3 < 2 ^ (2 * (k / (128 * r ^ 2)) + 2) := by
            dsimp only [L]
            rw [← pow_add, show k / (128 * r ^ 2) + k / (128 * r ^ 2) = 2 * (k / (128 * r ^ 2)) by ring, pow_add]
            norm_num
        _ ≤ 2 ^ (M - k / (200 * r ^ 2)) := Nat.pow_le_pow_right (by norm_num : 0 < 2) (le_of_lt hexp)
        _ ≤ (B zp.1 zp.2.val).card := hB_ge
    have h1_cond : 3 * L ^ (r + 1) * (badR1Of zp.1 zp.2.val).card < (B zp.1 zp.2.val).card ^ (r + 1) := by
      have hexp : 2 + (r + 1) * (k / (128 * r ^ 2)) + ((r + 1) * M - k / (12 * r)) ≤
          (r + 1) * (M - k / (200 * r ^ 2)) := by
        have hsub : k / (200 * r ^ 2) ≤ M := by
          have : k / (200 * r ^ 2) ≤ k / (10 * r) := Nat.div_le_div_left (by nlinarith only [hr]) (by positivity)
          omega
        have hsub2 : k / (12 * r) ≤ (r + 1) * M := by
          have ha : k / (12 * r) ≤ k / (10 * r) := Nat.div_le_div_left (by omega) (by positivity)
          nlinarith only [ha, hM_big, hr]
        have hmul_sub : (r + 1) * (M - k / (200 * r ^ 2)) + (r + 1) * (k / (200 * r ^ 2)) = (r + 1) * M := by
          rw [← mul_add, Nat.sub_add_cancel hsub]
        have hcomb : 2 + (r + 1) * (k / (128 * r ^ 2)) + (r + 1) * (k / (200 * r ^ 2)) ≤ k / (12 * r) := by
          have a1 := Nat.div_mul_le_self k (128 * r ^ 2)
          have a2 := Nat.div_mul_le_self k (200 * r ^ 2)
          have a3 := Nat.lt_div_mul_add (a := k) (by positivity : 0 < 12 * r)
          have h128 : (r + 1) * (k / (128 * r ^ 2)) * (128 * r ^ 2) ≤ (r + 1) * k := by nlinarith only [a1]
          have h200 : (r + 1) * (k / (200 * r ^ 2)) * (200 * r ^ 2) ≤ (r + 1) * k := by nlinarith only [a2]
          have hrr : 2 * (r + 1) ≤ 3 * r := by omega
          nlinarith only [h128, h200, a3, hk_ge_20000r2, hrr, hr]
        omega
      calc 3 * L ^ (r + 1) * (badR1Of zp.1 zp.2.val).card
          < 2 ^ 2 * (2 ^ (k / (128 * r ^ 2))) ^ (r + 1) * 2 ^ ((r + 1) * M - k / (12 * r)) := by
            have h34 : 3 * L ^ (r + 1) ≤ 2 ^ 2 * L ^ (r + 1) := Nat.mul_le_mul_right _ (by norm_num)
            have hpos : 0 < 2 ^ 2 * L ^ (r + 1) := by positivity
            calc 3 * L ^ (r + 1) * (badR1Of zp.1 zp.2.val).card
                ≤ 2 ^ 2 * L ^ (r + 1) * (badR1Of zp.1 zp.2.val).card := Nat.mul_le_mul_right _ h34
              _ < 2 ^ 2 * L ^ (r + 1) * 2 ^ ((r + 1) * M - k / (12 * r)) := Nat.mul_lt_mul_of_pos_left hbad1_lt hpos
        _ = 2 ^ (2 + (r + 1) * (k / (128 * r ^ 2)) + ((r + 1) * M - k / (12 * r))) := by
            rw [← pow_mul, mul_comm (k / (128 * r ^ 2)), ← pow_add, ← pow_add]
        _ ≤ 2 ^ ((r + 1) * (M - k / (200 * r ^ 2))) := Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
        _ = (2 ^ (M - k / (200 * r ^ 2))) ^ (r + 1) := by rw [← pow_mul, mul_comm]
        _ ≤ (B zp.1 zp.2.val).card ^ (r + 1) := Nat.pow_le_pow_left hB_ge _
    have h2_cond : 3 * L ^ r * (badROf x).card < (B zp.1 zp.2.val).card ^ r := by
      have hexp : 2 + r * (k / (128 * r ^ 2)) + (r * M - k / (12 * r)) ≤
          r * (M - k / (200 * r ^ 2)) := by
        have hsub : k / (200 * r ^ 2) ≤ M := by
          have : k / (200 * r ^ 2) ≤ k / (10 * r) := Nat.div_le_div_left (by nlinarith only [hr]) (by positivity)
          omega
        have hsub2 : k / (12 * r) ≤ r * M := by
          have ha : k / (12 * r) ≤ k / (10 * r) := Nat.div_le_div_left (by omega) (by positivity)
          nlinarith only [ha, hM_big, hr]
        have hmul_sub : r * (M - k / (200 * r ^ 2)) + r * (k / (200 * r ^ 2)) = r * M := by
          rw [← mul_add, Nat.sub_add_cancel hsub]
        have hcomb : 2 + r * (k / (128 * r ^ 2)) + r * (k / (200 * r ^ 2)) ≤ k / (12 * r) := by
          have a1 := Nat.div_mul_le_self k (128 * r ^ 2)
          have a2 := Nat.div_mul_le_self k (200 * r ^ 2)
          have a3 := Nat.lt_div_mul_add (a := k) (by positivity : 0 < 12 * r)
          have h128 : r * (k / (128 * r ^ 2)) * (128 * r ^ 2) ≤ r * k := by nlinarith only [a1]
          have h200 : r * (k / (200 * r ^ 2)) * (200 * r ^ 2) ≤ r * k := by nlinarith only [a2]
          nlinarith only [h128, h200, a3, hk_ge_20000r2, hr]
        omega
      calc 3 * L ^ r * (badROf x).card
          < 2 ^ 2 * (2 ^ (k / (128 * r ^ 2))) ^ r * 2 ^ (r * M - k / (12 * r)) := by
            have h34 : 3 * L ^ r ≤ 2 ^ 2 * L ^ r := Nat.mul_le_mul_right _ (by norm_num)
            have hpos : 0 < 2 ^ 2 * L ^ r := by positivity
            calc 3 * L ^ r * (badROf x).card
                ≤ 2 ^ 2 * L ^ r * (badROf x).card := Nat.mul_le_mul_right _ h34
              _ < 2 ^ 2 * L ^ r * 2 ^ (r * M - k / (12 * r)) := Nat.mul_lt_mul_of_pos_left hbad2_lt hpos
        _ = 2 ^ (2 + r * (k / (128 * r ^ 2)) + (r * M - k / (12 * r))) := by
            rw [← pow_mul, mul_comm (k / (128 * r ^ 2)), ← pow_add, ← pow_add]
        _ ≤ 2 ^ (r * (M - k / (200 * r ^ 2))) := Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp
        _ = (2 ^ (M - k / (200 * r ^ 2))) ^ r := by rw [← pow_mul, mul_comm]
        _ ≤ (B zp.1 zp.2.val).card ^ r := Nat.pow_le_pow_left hB_ge _
    obtain ⟨F, hxF, hFB, hFcard, hnoR1, hnoR⟩ :=
      exists_good_family (B zp.1 zp.2.val) x hxB r L hL1 (badR1Of zp.1 zp.2.val) (badROf x) hcol h1_cond h2_cond
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨by simp [names], F, hxF, le_of_eq hFcard.symm, ?_, ?_, ?_⟩
    · intro y hy
      exact (Finset.mem_filter.mp (hFB hy)).2.2
    · let h : name := fun i => if M ≤ i.val then x i else false
      let u : ℕ := (k - M) / t + k / (64 * r ^ 2 * t)
      let v : ℕ := M / t + k / (64 * r ^ 2 * t) + 1
      have huv : u + r * v ≤ s - e := huv_bound_aux hr ht_big hk_ge_2000r2t
      refine ⟨h, u, v, huv, ?_, ?_⟩
      · obtain ⟨C, wOut, hfan, hback, hsize, hev⟩ :=
          hlup_size (t + 2) (le_refl _) raw hraw_len hraw_bit hraw_false hraw_true M k hM_le (le_refl _) h
            (fun i hi => by
              have hlt : i.val < M := by have := i.isLt; omega
              simp [h, show ¬ M ≤ i.val by omega])
        exact ⟨C, hfan, hback, hsize, fun g hg => by rw [Finset.mem_singleton.mp hg]; exact ⟨wOut, hev⟩⟩
      · intro y hy
        let py : name := fun i => if i.val < M then y i else false
        let rawH : Fin k → List Bool := fun i => raw i ++ [h i]
        have hrawH_len : ∀ i, (rawH i).length = t + 3 := fun i => by simp [rawH, hraw_len i]
        have hrawH_bit : ∀ (i : Fin k) (j : Fin t), (rawH i).getD j.val false = i.val.testBit j.val := fun i j => by
          simp only [rawH, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show j.val < (raw i).length by rw [hraw_len i]; omega)]
          exact hraw_bit i j
        have hrawH_false : ∀ i, (rawH i).getD t false = false := fun i => by
          simp only [rawH, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show t < (raw i).length by rw [hraw_len i]; omega)]
          exact hraw_false i
        have hrawH_true : ∀ i, (rawH i).getD (t + 1) false = true := fun i => by
          simp only [rawH, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show t + 1 < (raw i).length by rw [hraw_len i]; omega)]
          exact hraw_true i
        obtain ⟨Cp, wP, hfanP, hbackP, hsizeP, hevP⟩ :=
          hlup_size (t + 3) (by omega) rawH hrawH_len hrawH_bit hrawH_false hrawH_true 0 M (Nat.zero_le _) hM_le py
            (fun i hi => by simp [py, show ¬ i.val < M by omega])
        let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨Cp.gates ++ [⟨.or, [wP.val, t + 2]⟩], 0⟩
        have hvC : Valid (t + 3) C.gates :=
          valid_snoc ⟨hfanP, hbackP⟩ ⟨.or, [wP.val, t + 2]⟩ (by simp) (by simp) (by
            intro w hw; simp at hw; rcases hw with rfl | rfl
            · exact wP.isLt
            · omega)
        have hCsz : C.size = Cp.gates.length + 1 := by simp [C, PEqualNP.CircuitLowerBounds.Circuit.size]
        have hCp_sz : Cp.gates.length ≤ M / t + k / (64 * r ^ 2 * t) := by
          simpa [PEqualNP.CircuitLowerBounds.Circuit.size] using hsizeP
        refine ⟨C, hvC.1, hvC.2, by rw [hCsz]; dsimp only [v]; omega, ?_⟩
        intro g hg
        rw [Finset.mem_singleton.mp hg]
        refine ⟨⟨t + 3 + Cp.gates.length, by rw [hCsz]; omega⟩, ?_⟩
        intro i
        change (evalGates (Cp.gates ++ [⟨.or, [wP.val, t + 2]⟩]) (rawH i)).getD (t + 3 + Cp.gates.length) false = y i
        have hlen_eq : (rawH i).length + Cp.gates.length = t + 3 + Cp.gates.length := by rw [hrawH_len i]
        rw [← hlen_eq, evalGates_getD_snoc]
        simp only [PEqualNP.CircuitLowerBounds.GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        have h1 : (evalGates Cp.gates (rawH i)).getD wP.val false = py i := hevP i
        have h2 : (evalGates Cp.gates (rawH i)).getD (t + 2) false = h i := by
          rw [evalGates_prefix Cp.gates (rawH i) (t + 2) (by rw [hrawH_len i]; omega)]
          simp [rawH, List.getD_eq_getElem?_getD, hraw_len i]
        rw [h1, h2]
        by_cases hiM : i.val < M
        · simp [py, h, hiM, show ¬ M ≤ i.val by omega]
        · have hgeM : M ≤ i.val := by omega
          have hsuff_eq : suff y = suff x := (Finset.mem_filter.mp (hFB hy)).2.1
          have hyx : y i = x i := by
            have hi_lt := i.isLt
            have h0 := congrFun hsuff_eq ⟨i.val - M, by omega⟩
            have hieq : (⟨M + (i.val - M), by omega⟩ : Fin k) = i :=
              Fin.ext (Nat.add_sub_of_le hgeM)
            simpa [suff, hieq] using h0
          simp [py, h, hiM, hgeM, hyx]
    · intro S hSF hScard hbankS
      obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hScard)
      have hbankS' : bank (t + 2) raw S' (s + e) := by
        rcases hbankS with ⟨C, hfan, hback, hsize, htaps⟩
        exact ⟨C, hfan, hback, hsize, fun f hf => htaps f (hS'S hf)⟩
      by_cases hxS' : x ∈ S'
      · let T := S'.erase x
        have hTcard : T.card = r := by rw [Finset.card_erase_of_mem hxS', hS'card]; omega
        let eT : Fin r ≃ ↥T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hTcard)).symm
        let g : Fin r → name := fun j => (eT j).val
        have hginj : Function.Injective g := fun j1 j2 heq => eT.injective (Subtype.ext heq)
        have hgF : ∀ j, g j ∈ F := fun j => hSF (hS'S (Finset.mem_of_mem_erase (eT j).2))
        have hgnx : ∀ j, g j ≠ x := fun j => (Finset.mem_erase.mp (eT j).2).1
        apply hnoR g hginj hgF hgnx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => hFB (hgF j), ?_⟩
        rcases hbankS' with ⟨C, hfan, hback, hsize, htaps⟩
        refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, C, hfan, hback, hsize, ?_⟩
        intro j
        cases j using Fin.cases with
        | zero => exact htaps x hxS'
        | succ j' => exact htaps (g j') (Finset.mem_of_mem_erase (eT j').2)
      · let eS : Fin (r + 1) ≃ ↥S' := (Fintype.equivFinOfCardEq ((Fintype.card_coe S').trans hS'card)).symm
        let f : Fin (r + 1) → name := fun j => (eS j).val
        have hfinj : Function.Injective f := fun j1 j2 heq => eS.injective (Subtype.ext heq)
        have hfF : ∀ j, f j ∈ F := fun j => hSF (hS'S (eS j).2)
        have hfnx : ∀ j, f j ≠ x := fun j heq => hxS' (heq ▸ (eS j).2)
        apply hnoR1 f hfinj hfF hfnx
        refine Finset.mem_filter.mpr ⟨?_, fun j => hFB (hfF j)⟩
        rcases hbankS' with ⟨C, hfan, hback, hsize, htaps⟩
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, C, hfan, hback, hsize, fun j => htaps (f j) (eS j).2⟩
  have hbad_sub : names \ good ⊆ inSmall ∪ inDirty ∪ heavy := by
    intro x hx
    by_contra hnot
    exact (Finset.mem_sdiff.mp hx).2 (hgood_of x hnot)
  have hbad_le : (names \ good).card ≤ 2 ^ (k - k / (256 * r ^ 2)) := by
    calc (names \ good).card
        ≤ (inSmall ∪ inDirty ∪ heavy).card := Finset.card_le_card hbad_sub
      _ ≤ inSmall.card + inDirty.card + heavy.card := by
          calc (inSmall ∪ inDirty ∪ heavy).card
              ≤ (inSmall ∪ inDirty).card + heavy.card := Finset.card_union_le _ _
            _ ≤ inSmall.card + inDirty.card + heavy.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ 3 * 2 ^ (k - k / (256 * r ^ 2) - 2) := by omega
      _ ≤ 4 * 2 ^ (k - k / (256 * r ^ 2) - 2) := by omega
      _ = 2 ^ (k - k / (256 * r ^ 2)) := by
          have hge2 : 2 ≤ k - k / (256 * r ^ 2) := by
            have : k / (256 * r ^ 2) ≤ k / 2 := Nat.div_le_div_left (by nlinarith only [hr]) (by norm_num)
            have : 10 ≤ k := by linarith only [hk_ge_20000r2, hr2]
            omega
          calc 4 * 2 ^ (k - k / (256 * r ^ 2) - 2)
              = 2 ^ 2 * 2 ^ (k - k / (256 * r ^ 2) - 2) := by norm_num
            _ = 2 ^ (2 + (k - k / (256 * r ^ 2) - 2)) := by rw [← pow_add]
            _ = 2 ^ (k - k / (256 * r ^ 2)) := by congr 1; omega
  have hnames_card : names.card = 2 ^ k := by simp [names, name, Fintype.card_pi]
  have hgood_sub : good ⊆ names := @Finset.filter_subset _ _ (fun _ => Classical.propDecidable _) names
  have hsdiff : (names \ good).card = names.card - good.card := Finset.card_sdiff_of_subset hgood_sub
  have hgle : good.card ≤ names.card := Finset.card_le_card hgood_sub
  omega



