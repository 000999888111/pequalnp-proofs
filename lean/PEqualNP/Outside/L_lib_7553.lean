import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7553_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The canonical-circuit normalization and four- and five-gate elimination arguments
-- are adapted from lean/PEqualNP/Outside/L_lib_7503.lean at
-- 48979b4c08e6df68590504ec4433ad55a3e623c1. The six-gate corner is treated separately.

private local instance : Inhabited Gate := ⟨{ op := GateOp.and, inputs := [] }⟩

private def wiresStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem foldl_wires_len (gs : List Gate) (acc : List Bool) :
    (gs.foldl wiresStep acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, wiresStep, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem foldl_wires_getD_lt (gs : List Gate) (acc : List Bool) {i : Nat}
    (hi : i < acc.length) :
    (gs.foldl wiresStep acc).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hi1 : i < (wiresStep acc g).length := by
      simp [wiresStep]
      omega
    rw [ih _ hi1]
    simp only [wiresStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl wiresStep x := rfl

private theorem wires_len (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length :=
  foldl_wires_len C.gates x

private theorem wires_getD_input (C : Circuit) (x : List Bool) {i : Nat} (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  foldl_wires_getD_lt C.gates x hi

private theorem wires_getD_gate_take (C : Circuit) (x : List Bool) {j : Nat}
    (hj : j < C.gates.length) :
    let w1 := (C.gates.take j).foldl wiresStep x
    (C.wires x).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => w1.getD i false) := by
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := (List.take_append_drop j C.gates).symm
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    exact h1
  set w1 : List Bool := (C.gates.take j).foldl wiresStep x
  have hw1_len : w1.length = x.length + j := by
    have h := foldl_wires_len (C.gates.take j) x
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at h
    exact h
  have hw_eq : C.wires x = (C.gates.drop (j + 1)).foldl wiresStep (wiresStep w1 C.gates[j]) := by
    rw [wires_eq_foldl]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hidx_lt : x.length + j < (wiresStep w1 C.gates[j]).length := by
    simp only [wiresStep, List.length_append, List.length_singleton, hw1_len]
    omega
  rw [hw_eq, foldl_wires_getD_lt _ _ hidx_lt]
  simp only [wiresStep, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega : w1.length ≤ x.length + j)]
  simp [hw1_len]

private theorem wires_getD_take_eq (C : Circuit) (x : List Bool) {j i : Nat}
    (hj : j < C.gates.length) (hi : i < x.length + j) :
    ((C.gates.take j).foldl wiresStep x).getD i false = (C.wires x).getD i false := by
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  have hw_eq : C.wires x = (C.gates.drop j).foldl wiresStep ((C.gates.take j).foldl wiresStep x) := by
    rw [wires_eq_foldl]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
  have hlen : ((C.gates.take j).foldl wiresStep x).length = x.length + j := by
    have h := foldl_wires_len (C.gates.take j) x
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at h
    exact h
  rw [hw_eq, foldl_wires_getD_lt (C.gates.drop j) ((C.gates.take j).foldl wiresStep x) (by omega)]

private theorem wires_getD_gate_back (C : Circuit) (x : List Bool) {j : Nat}
    (hj : j < C.gates.length) (hback : ∀ u ∈ C.gates[j].inputs, u < x.length + j) :
    (C.wires x).getD (x.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => (C.wires x).getD i false) := by
  rw [wires_getD_gate_take C x hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact wires_getD_take_eq C x hj (hback i hi)

private theorem wires_getD_gate_ofFn {n : Nat} (C : Circuit) (x : Fin n → Bool) {j : Nat}
    (hj : j < C.gates.length) (hback : ∀ u ∈ C.gates[j].inputs, u < n + j) :
    (C.wires (List.ofFn x)).getD (n + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => (C.wires (List.ofFn x)).getD i false) := by
  have h := wires_getD_gate_back C (List.ofFn x) hj (by simpa using hback)
  simpa only [List.length_ofFn] using h

private inductive Sym where
  | const (b : Bool)
  | wire (w : Nat)
deriving DecidableEq

private def Sym.isConst : Sym → Bool
  | .const _ => true
  | .wire _ => false

private def evalSym (w : List Bool) : Sym → Bool
  | .const b => b
  | .wire i => w.getD i false

private def simpGate (nextW : Nat) : GateOp → List Sym → Sym × Option Gate
  | .not, [] => (.const true, none)
  | .not, .const b :: _ => (.const (!b), none)
  | .not, .wire u :: _ => (.wire nextW, some { op := .not, inputs := [u] })
  | .and, [] => (.const true, none)
  | .and, [s] => (s, none)
  | .and, [.const false, _] => (.const false, none)
  | .and, [.const true, .const b] => (.const b, none)
  | .and, [.const true, .wire v] => (.wire v, none)
  | .and, [.wire _, .const false] => (.const false, none)
  | .and, [.wire u, .const true] => (.wire u, none)
  | .and, [.wire u, .wire v] =>
      if u = v then (.wire u, none)
      else (.wire nextW, some { op := .and, inputs := [u, v] })
  | .and, _ => (.const false, none)
  | .or, [] => (.const false, none)
  | .or, [s] => (s, none)
  | .or, [.const true, _] => (.const true, none)
  | .or, [.const false, .const b] => (.const b, none)
  | .or, [.const false, .wire v] => (.wire v, none)
  | .or, [.wire _, .const true] => (.const true, none)
  | .or, [.wire u, .const false] => (.wire u, none)
  | .or, [.wire u, .wire v] =>
      if u = v then (.wire u, none)
      else (.wire nextW, some { op := .or, inputs := [u, v] })
  | .or, _ => (.const false, none)
  | _, _ => (.const false, none)

private def isFanInTwoGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def isCanonGate (limit : Nat) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ u < limit, g.inputs = [u]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    ∃ u v, u < limit ∧ v < limit ∧ u ≠ v ∧ g.inputs = [u, v])

private theorem isCanonGate_fanInTwo {limit : Nat} {g : Gate} (h : isCanonGate limit g) :
    isFanInTwoGate g := by
  rcases h with ⟨hop, u, _, hin⟩ | ⟨hop, u, v, _, _, _, hin⟩
  · exact ⟨by simp [hop], by simp [hin]⟩
  · rcases hop with hop | hop
    · exact ⟨by simp [hop], by simp [hin]⟩
    · exact ⟨by simp [hop], by simp [hin]⟩

private theorem isCanonGate_inputs_lt {limit : Nat} {g : Gate} (h : isCanonGate limit g)
    {u : Nat} (hu : u ∈ g.inputs) : u < limit := by
  rcases h with ⟨_, u0, hu0, hin⟩ | ⟨_, u0, v0, hu0, hv0, _, hin⟩
  · rw [hin] at hu
    simp only [List.mem_singleton] at hu
    omega
  · rw [hin] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> omega

private theorem simpGate_sound (w : List Bool) (op : GateOp) (ins : List Sym)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : ins.length ≤ 2) :
    let res := simpGate w.length op ins
    match res.2 with
    | none => evalSym w res.1 = op.eval (ins.map (evalSym w))
    | some g =>
        evalSym (wiresStep w g) res.1 = op.eval (ins.map (evalSym w)) := by
  have hop' : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hop
  rcases hop' with rfl | rfl | rfl
  · match ins with
    | [] => simp [simpGate, evalSym, GateOp.eval]
    | [s] => simp [simpGate, evalSym, GateOp.eval]
    | [.const false, s] => simp [simpGate, evalSym, GateOp.eval]
    | [.const true, .const b] => simp [simpGate, evalSym, GateOp.eval]
    | [.const true, .wire v] => simp [simpGate, evalSym, GateOp.eval]
    | [.wire u, .const false] => simp [simpGate, evalSym, GateOp.eval]
    | [.wire u, .const true] => simp [simpGate, evalSym, GateOp.eval]
    | [.wire u, .wire v] =>
      by_cases huv : u = v
      · subst huv
        simp [simpGate, evalSym, GateOp.eval]
      · simp only [simpGate, huv, ite_false, wiresStep, evalSym, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl w.length), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil,
          GateOp.eval, List.all_cons, List.all_nil, id_eq]
    | _ :: _ :: _ :: _ => simp at hlen
  · match ins with
    | [] => simp [simpGate, evalSym, GateOp.eval]
    | [s] => simp [simpGate, evalSym, GateOp.eval]
    | [.const true, s] => simp [simpGate, evalSym, GateOp.eval]
    | [.const false, .const b] => simp [simpGate, evalSym, GateOp.eval]
    | [.const false, .wire v] => simp [simpGate, evalSym, GateOp.eval]
    | [.wire u, .const true] => simp [simpGate, evalSym, GateOp.eval]
    | [.wire u, .const false] => simp [simpGate, evalSym, GateOp.eval]
    | [.wire u, .wire v] =>
      by_cases huv : u = v
      · subst huv
        simp [simpGate, evalSym, GateOp.eval]
      · simp only [simpGate, huv, ite_false, wiresStep, evalSym, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl w.length), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil,
          GateOp.eval, List.any_cons, List.any_nil, id_eq]
    | _ :: _ :: _ :: _ => simp at hlen
  · match ins with
    | [] => simp [simpGate, evalSym, GateOp.eval]
    | .const b :: _ => simp [simpGate, evalSym, GateOp.eval]
    | .wire u :: _ =>
      simp only [simpGate, wiresStep, evalSym, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_refl w.length), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil,
        GateOp.eval, List.headD_cons]

private theorem simpGate_wf (nextW : Nat) (op : GateOp) (ins : List Sym)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : ins.length ≤ 2)
    (hins : ∀ s ∈ ins, ∀ u, s = .wire u → u < nextW) :
    let res := simpGate nextW op ins
    match res.2 with
    | none => ∀ u, res.1 = .wire u → u < nextW
    | some g => isCanonGate nextW g ∧ (∀ u, res.1 = .wire u → u < nextW + 1) := by
  have hop' : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hop
  rcases hop' with rfl | rfl | rfl
  · match ins with
    | [] => simp [simpGate]
    | [s] =>
      simp only [simpGate]
      intro u hu
      exact hins s (by simp) u hu
    | [.const false, _] => simp [simpGate]
    | [.const true, .const _] => simp [simpGate]
    | [.const true, .wire v0] =>
      simp only [simpGate]
      intro u hu
      exact hins (.wire v0) (by simp) u hu
    | [.wire _, .const false] => simp [simpGate]
    | [.wire u0, .const true] =>
      simp only [simpGate]
      intro u hu
      exact hins (.wire u0) (by simp) u hu
    | [.wire u0, .wire v0] =>
      by_cases huv : u0 = v0
      · simp only [simpGate, huv, ite_true]
        intro u hu
        exact hins (.wire v0) (by simp) u hu
      · simp only [simpGate, huv, ite_false]
        refine ⟨Or.inr ⟨Or.inl rfl, u0, v0, hins (.wire u0) (by simp) u0 rfl,
          hins (.wire v0) (by simp) v0 rfl, huv, rfl⟩, ?_⟩
        intro u hu
        cases hu
        omega
    | _ :: _ :: _ :: _ => simp at hlen
  · match ins with
    | [] => simp [simpGate]
    | [s] =>
      simp only [simpGate]
      intro u hu
      exact hins s (by simp) u hu
    | [.const true, _] => simp [simpGate]
    | [.const false, .const _] => simp [simpGate]
    | [.const false, .wire v0] =>
      simp only [simpGate]
      intro u hu
      exact hins (.wire v0) (by simp) u hu
    | [.wire _, .const true] => simp [simpGate]
    | [.wire u0, .const false] =>
      simp only [simpGate]
      intro u hu
      exact hins (.wire u0) (by simp) u hu
    | [.wire u0, .wire v0] =>
      by_cases huv : u0 = v0
      · simp only [simpGate, huv, ite_true]
        intro u hu
        exact hins (.wire v0) (by simp) u hu
      · simp only [simpGate, huv, ite_false]
        refine ⟨Or.inr ⟨Or.inr rfl, u0, v0, hins (.wire u0) (by simp) u0 rfl,
          hins (.wire v0) (by simp) v0 rfl, huv, rfl⟩, ?_⟩
        intro u hu
        cases hu
        omega
    | _ :: _ :: _ :: _ => simp at hlen
  · match ins with
    | [] => simp [simpGate]
    | .const _ :: _ => simp [simpGate]
    | .wire u0 :: _ =>
      simp only [simpGate]
      refine ⟨Or.inl ⟨rfl, u0, hins (.wire u0) (by simp) u0 rfl, rfl⟩, ?_⟩
      intro u hu
      cases hu
      omega

private def simpRun (n : Nat) (override : Nat → List Sym → Option Sym)
    (j : Nat) (env : List Sym) (out : List Gate) (emitted : List Bool) :
    List Gate → List Sym × List Gate × List Bool
  | [] => (env, out, emitted)
  | g :: gs =>
      match override j env with
      | some s =>
          simpRun n override (j + 1) (env ++ [s]) out (emitted ++ [false]) gs
      | none =>
          let ins := g.inputs.map (fun idx => env.getD idx (.const false))
          let res := simpGate (n + out.length) g.op ins
          match res.2 with
          | none =>
              simpRun n override (j + 1) (env ++ [res.1]) out (emitted ++ [false]) gs
          | some g1 =>
              simpRun n override (j + 1) (env ++ [res.1]) (out ++ [g1]) (emitted ++ [true]) gs

private theorem simpRun_props (n : Nat) (override : Nat → List Sym → Option Sym)
    (gs : List Gate) (j : Nat) (env : List Sym) (out : List Gate) (emitted : List Bool)
    (hfit : ∀ g ∈ gs, isFanInTwoGate g)
    (hcanonOut : ∀ k g1, out[k]? = some g1 → isCanonGate (n + k) g1)
    (henvWf : ∀ s ∈ env, ∀ u, s = .wire u → u < n + out.length)
    (hovMono : ∀ k e s L, override k e = some s →
      (∀ t ∈ e, ∀ u, t = .wire u → u < L) →
      ∀ u, s = .wire u → u < L)
    (houtLen : out.length = emitted.count true) :
    let r := simpRun n override j env out emitted gs
    r.1.length = env.length + gs.length ∧
    r.2.2.length = emitted.length + gs.length ∧
    r.2.1.length = r.2.2.count true ∧
    (∀ k g1, r.2.1[k]? = some g1 → isCanonGate (n + k) g1) ∧
    (∀ s ∈ r.1, ∀ u, s = .wire u → u < n + r.2.1.length) ∧
    (∀ i < env.length, r.1.getD i (.const false) = env.getD i (.const false)) ∧
    (∀ i < emitted.length, r.2.2.getD i false = emitted.getD i false) := by
  induction gs generalizing j env out emitted with
  | nil =>
    dsimp only [simpRun]
    exact ⟨by simp, by simp, houtLen, hcanonOut, henvWf, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
    have hg : isFanInTwoGate g := hfit g (by simp)
    have hgs : ∀ g1 ∈ gs, isFanInTwoGate g1 := fun g1 hg1 => hfit g1 (by simp [hg1])
    dsimp only [simpRun]
    cases hov : override j env with
    | some s =>
      have hsWf : ∀ u, s = .wire u → u < n + out.length := hovMono j env s (n + out.length) hov henvWf
      have henv1 : ∀ t ∈ env ++ [s], ∀ u, t = .wire u → u < n + out.length := by
        intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact henvWf t ht
        · exact hsWf
      have hout1 : out.length = (emitted ++ [false]).count true := by
        simp [List.count_append, houtLen]
      have hrec := ih (j + 1) (env ++ [s]) out (emitted ++ [false]) hgs hcanonOut henv1 hout1
      rcases hrec with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨by simp [List.length_append] at h1 ⊢; omega,
        by simp [List.length_append] at h2 ⊢; omega, h3, h4, h5, ?_, ?_⟩
      · intro i hi
        have hi1 : i < (env ++ [s]).length := by simp; omega
        rw [h6 i hi1]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · intro i hi
        have hi1 : i < (emitted ++ [false]).length := by simp; omega
        rw [h7 i hi1]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    | none =>
      set ins := g.inputs.map (fun idx => env.getD idx (.const false))
      have hinsLen : ins.length ≤ 2 := by simp [ins, hg.2]
      have hinsWf : ∀ s ∈ ins, ∀ u, s = .wire u → u < n + out.length := by
        intro s hs u hu
        simp only [ins, List.mem_map] at hs
        rcases hs with ⟨idx, _, rfl⟩
        by_cases hidx : idx < env.length
        · have hmem : env[idx] ∈ env := List.getElem_mem hidx
          have hget : env.getD idx (.const false) = env[idx] := by
            simp [List.getD_eq_getElem?_getD, hidx]
          rw [hget] at hu
          exact henvWf env[idx] hmem u hu
        · have hget : env.getD idx (.const false) = .const false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx)]; rfl
          rw [hget] at hu
          cases hu
      have hwf := simpGate_wf (n + out.length) g.op ins hg.1 hinsLen hinsWf
      dsimp only at hwf
      cases hres : (simpGate (n + out.length) g.op ins).2 with
      | none =>
        rw [hres] at hwf
        have henv1 : ∀ t ∈ env ++ [(simpGate (n + out.length) g.op ins).1],
            ∀ u, t = .wire u → u < n + out.length := by
          intro t ht
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · exact henvWf t ht
          · exact hwf
        have hout1 : out.length = (emitted ++ [false]).count true := by
          simp [List.count_append, houtLen]
        have hrec := ih (j + 1) (env ++ [(simpGate (n + out.length) g.op ins).1]) out
          (emitted ++ [false]) hgs hcanonOut henv1 hout1
        rcases hrec with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        refine ⟨by simp [List.length_append] at h1 ⊢; omega,
          by simp [List.length_append] at h2 ⊢; omega, h3, h4, h5, ?_, ?_⟩
        · intro i hi
          have hi1 : i < (env ++ [(simpGate (n + out.length) g.op ins).1]).length := by simp; omega
          rw [h6 i hi1]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        · intro i hi
          have hi1 : i < (emitted ++ [false]).length := by simp; omega
          rw [h7 i hi1]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      | some g1 =>
        rw [hres] at hwf
        have hcanon1 : ∀ k g2, (out ++ [g1])[k]? = some g2 → isCanonGate (n + k) g2 := by
          intro k g2 hk
          by_cases hklt : k < out.length
          · rw [List.getElem?_append_left hklt] at hk
            exact hcanonOut k g2 hk
          · by_cases hkeq : k = out.length
            · subst hkeq
              rw [List.getElem?_append_right (Nat.le_refl out.length)] at hk
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
              subst hk
              exact hwf.1
            · rw [List.getElem?_eq_none (by simp; omega)] at hk
              cases hk
        have henv1 : ∀ t ∈ env ++ [(simpGate (n + out.length) g.op ins).1],
            ∀ u, t = .wire u → u < n + (out ++ [g1]).length := by
          intro t ht u hu
          simp only [List.mem_append, List.mem_singleton] at ht
          simp only [List.length_append, List.length_singleton]
          rcases ht with ht | rfl
          · have := henvWf t ht u hu; omega
          · have := hwf.2 u hu; omega
        have hout1 : (out ++ [g1]).length = (emitted ++ [true]).count true := by
          simp [List.count_append, houtLen]
        have hrec := ih (j + 1) (env ++ [(simpGate (n + out.length) g.op ins).1]) (out ++ [g1])
          (emitted ++ [true]) hgs hcanon1 henv1 hout1
        rcases hrec with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        refine ⟨by simp [List.length_append] at h1 ⊢; omega,
          by simp [List.length_append] at h2 ⊢; omega, h3, h4, h5, ?_, ?_⟩
        · intro i hi
          have hi1 : i < (env ++ [(simpGate (n + out.length) g.op ins).1]).length := by simp; omega
          rw [h6 i hi1]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        · intro i hi
          have hi1 : i < (emitted ++ [true]).length := by simp; omega
          rw [h7 i hi1]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem simpRun_out_prefix (n : Nat) (override : Nat → List Sym → Option Sym)
    (gs : List Gate) (j : Nat) (env : List Sym) (out : List Gate) (emitted : List Bool) :
    ∃ tail, (simpRun n override j env out emitted gs).2.1 = out ++ tail := by
  induction gs generalizing j env out emitted with
  | nil => exact ⟨[], by simp [simpRun]⟩
  | cons g gs ih =>
    simp only [simpRun]
    cases override j env with
    | some _ => exact ih _ _ _ _
    | none =>
      cases (simpGate (n + out.length) g.op _).2 with
      | none => exact ih _ _ _ _
      | some g1 =>
        rcases ih (j + 1) _ (out ++ [g1]) (emitted ++ [true]) with ⟨t, ht⟩
        exact ⟨g1 :: t, by simpa [List.append_assoc] using ht⟩

private theorem simpRun_sound_skip (n : Nat) (skip : Option Nat)
    (override : Nat → List Sym → Option Sym)
    (gs : List Gate) (j : Nat) (env : List Sym) (out : List Gate) (emitted : List Bool)
    (wOld wNew : List Bool)
    (hfit : ∀ g ∈ gs, isFanInTwoGate g)
    (hwOld : wOld.length = env.length)
    (hwNew : wNew.length = n + out.length)
    (henvWf : ∀ s ∈ env, ∀ u, s = .wire u → u < n + out.length)
    (hovMono : ∀ k e s L, override k e = some s →
      (∀ t ∈ e, ∀ u, t = .wire u → u < L) →
      ∀ u, s = .wire u → u < L)
    (hmatch : ∀ idx < env.length, some idx ≠ skip →
      evalSym wNew (env.getD idx (.const false)) = wOld.getD idx false)
    (hnoSkip : ∀ k (hk : k < gs.length), ∀ u ∈ gs[k].inputs, some u ≠ skip)
    (hovSound : ∀ k (hk : k < gs.length) e s wN,
      override (j + k) e = some s →
      (∀ idx < env.length + k, some idx ≠ skip →
        evalSym wN (e.getD idx (.const false)) = ((gs.take k).foldl wiresStep wOld).getD idx false) →
      some (env.length + k) ≠ skip →
      evalSym wN s = gs[k].op.eval (gs[k].inputs.map fun idx => ((gs.take k).foldl wiresStep wOld).getD idx false)) :
    let r := simpRun n override j env out emitted gs
    let wOldEnd := gs.foldl wiresStep wOld
    let wNewEnd := (r.2.1.drop out.length).foldl wiresStep wNew
    ∀ idx < r.1.length, some idx ≠ skip →
      evalSym wNewEnd (r.1.getD idx (.const false)) = wOldEnd.getD idx false := by
  induction gs generalizing j env out emitted wOld wNew with
  | nil =>
    simp only [simpRun, List.drop_length, List.foldl_nil]
    exact hmatch
  | cons g gs ih =>
    have hg : isFanInTwoGate g := hfit g (by simp)
    have hgs : ∀ g1 ∈ gs, isFanInTwoGate g1 := fun g1 hg1 => hfit g1 (by simp [hg1])
    have hgNoSkip : ∀ u ∈ g.inputs, some u ≠ skip := hnoSkip 0 (by simp)
    have hgsNoSkip : ∀ k (hk : k < gs.length), ∀ u ∈ gs[k].inputs, some u ≠ skip := by
      intro k hk u hu
      exact hnoSkip (k + 1) (by simp; omega) u hu
    simp only [simpRun, List.foldl_cons]
    set wOld1 := wiresStep wOld g
    have hovSoundStep : ∀ (s0 : Sym),
        ∀ k (hk : k < gs.length) e s1 wN,
          override (j + 1 + k) e = some s1 →
          (∀ idx < (env ++ [s0]).length + k, some idx ≠ skip →
            evalSym wN (e.getD idx (.const false)) = ((gs.take k).foldl wiresStep wOld1).getD idx false) →
          some ((env ++ [s0]).length + k) ≠ skip →
          evalSym wN s1 = gs[k].op.eval (gs[k].inputs.map fun idx => ((gs.take k).foldl wiresStep wOld1).getD idx false) := by
      intro s0 k hk e s1 wN h1 h3 h4
      have h1' : override (j + (k + 1)) e = some s1 := by
        have : j + (k + 1) = j + 1 + k := by omega
        rw [this]; exact h1
      have h3' : ∀ idx < env.length + (k + 1), some idx ≠ skip →
          evalSym wN (e.getD idx (.const false)) =
            (((g :: gs).take (k + 1)).foldl wiresStep wOld).getD idx false := by
        intro idx hi hne
        simp only [List.take_succ_cons, List.foldl_cons]
        exact h3 idx (by simp; omega) hne
      have h4' : some (env.length + (k + 1)) ≠ skip := by
        have : env.length + (k + 1) = (env ++ [s0]).length + k := by simp; omega
        rw [this]; exact h4
      have hres := hovSound (k + 1) (by simp; omega) e s1 wN h1' h3' h4'
      simpa only [List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ] using hres
    cases hov : override j env with
    | some s =>
      have hsWf : ∀ u, s = .wire u → u < n + out.length :=
        hovMono j env s (n + out.length) hov henvWf
      have henv1 : ∀ t ∈ env ++ [s], ∀ u, t = .wire u → u < n + out.length := by
        intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact henvWf t ht
        · exact hsWf
      have hmatch1 : ∀ idx < (env ++ [s]).length, some idx ≠ skip →
          evalSym wNew ((env ++ [s]).getD idx (.const false)) = wOld1.getD idx false := by
        intro idx hidx hneq
        by_cases hlt : idx < env.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          have hltO : idx < wOld.length := by omega
          simp only [wOld1, wiresStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hltO]
          exact hmatch idx hlt hneq
        · have heq : idx = env.length := by simp at hidx; omega
          subst heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl env.length),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          simp only [wOld1, wiresStep, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : wOld.length ≤ env.length), hwOld,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hovSound 0 (by simp) env s wNew (by simpa using hov)
            (by simpa [List.take_zero] using hmatch) (by simpa using hneq)
      exact ih (j + 1) (env ++ [s]) out (emitted ++ [false]) wOld1 wNew hgs
        (by simp [wOld1, wiresStep, hwOld]) hwNew henv1 hmatch1 hgsNoSkip (hovSoundStep s)
    | none =>
      set ins := g.inputs.map (fun idx => env.getD idx (.const false))
      have hinsLen : ins.length ≤ 2 := by simp [ins, hg.2]
      have hinsWf : ∀ s ∈ ins, ∀ u, s = .wire u → u < n + out.length := by
        intro s hs u hu
        simp only [ins, List.mem_map] at hs
        rcases hs with ⟨idx, _, rfl⟩
        by_cases hidx : idx < env.length
        · have hmem : env[idx] ∈ env := List.getElem_mem hidx
          have hget : env.getD idx (.const false) = env[idx] := by
            simp [List.getD_eq_getElem?_getD, hidx]
          rw [hget] at hu
          exact henvWf env[idx] hmem u hu
        · have hget : env.getD idx (.const false) = .const false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx)]; rfl
          rw [hget] at hu
          cases hu
      have hinsEval : ins.map (evalSym wNew) = g.inputs.map (fun idx => wOld.getD idx false) := by
        simp only [ins, List.map_map]
        apply List.map_congr_left
        intro idx hidx
        simp only [Function.comp_apply]
        by_cases hlt : idx < env.length
        · exact hmatch idx hlt (hgNoSkip idx hidx)
        · have h1 : env.getD idx (.const false) = .const false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; rfl
          have h2 : wOld.getD idx false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [h1, h2]; rfl
      have hwf := simpGate_wf (n + out.length) g.op ins hg.1 hinsLen hinsWf
      have hsnd := simpGate_sound wNew g.op ins hg.1 hinsLen
      dsimp only at hwf hsnd
      rw [hwNew] at hsnd
      cases hres : (simpGate (n + out.length) g.op ins).2 with
      | none =>
        rw [hres] at hwf hsnd
        have henv1 : ∀ t ∈ env ++ [(simpGate (n + out.length) g.op ins).1],
            ∀ u, t = .wire u → u < n + out.length := by
          intro t ht
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · exact henvWf t ht
          · exact hwf
        have hmatch1 : ∀ idx < (env ++ [(simpGate (n + out.length) g.op ins).1]).length,
            some idx ≠ skip →
            evalSym wNew ((env ++ [(simpGate (n + out.length) g.op ins).1]).getD idx (.const false)) =
              wOld1.getD idx false := by
          intro idx hidx hneq
          by_cases hlt : idx < env.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            have hltO : idx < wOld.length := by omega
            simp only [wOld1, wiresStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hltO]
            exact hmatch idx hlt hneq
          · have heq : idx = env.length := by
              rw [List.length_append, List.length_singleton] at hidx; omega
            subst heq
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl env.length),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            simp only [wOld1, wiresStep, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : wOld.length ≤ env.length), hwOld,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hsnd, hinsEval]
            simp [List.getD_eq_getElem?_getD]
        exact ih (j + 1) (env ++ [(simpGate (n + out.length) g.op ins).1]) out
          (emitted ++ [false]) wOld1 wNew hgs
          (by simp [wOld1, wiresStep, hwOld]) hwNew henv1 hmatch1 hgsNoSkip
          (hovSoundStep (simpGate (n + out.length) g.op ins).1)
      | some g1 =>
        rw [hres] at hwf hsnd
        set wNew1 := wiresStep wNew g1
        have hwNew1 : wNew1.length = n + (out ++ [g1]).length := by
          simp [wNew1, wiresStep, hwNew]; omega
        have henv1 : ∀ t ∈ env ++ [(simpGate (n + out.length) g.op ins).1],
            ∀ u, t = .wire u → u < n + (out ++ [g1]).length := by
          intro t ht u hu
          simp only [List.mem_append, List.mem_singleton] at ht
          simp only [List.length_append, List.length_singleton]
          rcases ht with ht | rfl
          · have := henvWf t ht u hu; omega
          · have := hwf.2 u hu; omega
        have hmatch1 : ∀ idx < (env ++ [(simpGate (n + out.length) g.op ins).1]).length,
            some idx ≠ skip →
            evalSym wNew1 ((env ++ [(simpGate (n + out.length) g.op ins).1]).getD idx (.const false)) =
              wOld1.getD idx false := by
          intro idx hidx hneq
          by_cases hlt : idx < env.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
            have hltO : idx < wOld.length := by omega
            simp only [wOld1, wiresStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hltO]
            have hmem : env[idx] ∈ env := List.getElem_mem hlt
            have hget : (env[idx]?).getD (.const false) = env[idx] := by simp [hlt]
            rw [hget]
            cases hsym : env[idx] with
            | const b =>
              have hm := hmatch idx hlt hneq
              simp only [List.getD_eq_getElem?_getD, hget, hsym] at hm
              exact hm
            | wire u =>
              have hu : u < wNew.length := by
                have := henvWf env[idx] hmem u hsym; omega
              have hm := hmatch idx hlt hneq
              simp only [List.getD_eq_getElem?_getD, hget, hsym, evalSym] at hm
              simp only [evalSym, wNew1, wiresStep, List.getD_eq_getElem?_getD,
                List.getElem?_append_left hu]
              exact hm
          · have heq : idx = env.length := by
              rw [List.length_append, List.length_singleton] at hidx; omega
            subst heq
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl env.length),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            simp only [wOld1, wiresStep, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : wOld.length ≤ env.length), hwOld,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hsnd, hinsEval]
            simp [List.getD_eq_getElem?_getD]
        have hrec := ih (j + 1) (env ++ [(simpGate (n + out.length) g.op ins).1]) (out ++ [g1])
          (emitted ++ [true]) wOld1 wNew1 hgs
          (by simp [wOld1, wiresStep, hwOld]) hwNew1 henv1 hmatch1 hgsNoSkip
          (hovSoundStep (simpGate (n + out.length) g.op ins).1)
        rcases simpRun_out_prefix n override gs (j + 1)
          (env ++ [(simpGate (n + out.length) g.op ins).1]) (out ++ [g1])
          (emitted ++ [true]) with ⟨tail, htail⟩
        have hdropEq : (simpRun n override (j + 1)
            (env ++ [(simpGate (n + out.length) g.op ins).1]) (out ++ [g1])
            (emitted ++ [true]) gs).2.1.drop out.length =
            g1 :: (simpRun n override (j + 1)
            (env ++ [(simpGate (n + out.length) g.op ins).1]) (out ++ [g1])
            (emitted ++ [true]) gs).2.1.drop (out ++ [g1]).length := by
          rw [htail]
          simp [List.append_assoc]
        rw [hdropEq, List.foldl_cons]
        exact hrec

private theorem const_false_size (n : Nat) :
    HasCircuitSize n (fun _ => false) 0 := by
  refine ⟨{ gates := [], output := n }, ?_, by simp [Circuit.size], ?_⟩
  · intro g hg; cases hg
  · intro x
    simp [Circuit.eval, Circuit.wires, List.getD_eq_getElem?_getD]

private theorem const_true_size (n : Nat) :
    HasCircuitSize n (fun _ => true) 1 := by
  refine ⟨{ gates := [{ op := .and, inputs := [] }], output := n }, ?_, by simp [Circuit.size], ?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact ⟨by simp, by simp⟩
  · intro x
    simp [Circuit.eval, Circuit.wires, GateOp.eval, List.getD_eq_getElem?_getD]

private theorem hasCircuitSize_mono {n s₁ s₂ : Nat} {f : (Fin n → Bool) → Bool}
    (h : HasCircuitSize n f s₁) (hle : s₁ ≤ s₂) : HasCircuitSize n f s₂ := by
  rcases h with ⟨C, hf, hs, he⟩
  exact ⟨C, hf, le_trans hs hle, he⟩

private theorem const_size_one (n : Nat) (b : Bool) :
    HasCircuitSize n (fun _ => b) 1 := by
  cases b with
  | false => exact hasCircuitSize_mono (const_false_size n) (by omega)
  | true => exact const_true_size n

private theorem count_true_add_false (l : List Bool) :
    l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b <;> simp <;> omega

private theorem card_filter_false_le_count (l : List Bool) (A : Finset Nat)
    (hA : ∀ g ∈ A, g < l.length ∧ l.getD g false = false) :
    A.card ≤ l.count false := by
  have hsub : A ⊆ (Finset.range l.length).filter (fun g => l.getD g false = false) := by
    intro g hg
    rcases hA g hg with ⟨hlt, hval⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, hval⟩
  have hcard : ∀ xs : List Bool,
      ((Finset.range xs.length).filter (fun g => xs.getD g false = false)).card = xs.count false := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => simp
    | append_singleton xs b ih =>
      rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
      have hcongr : (Finset.range xs.length).filter (fun g => (xs ++ [b]).getD g false = false) =
          (Finset.range xs.length).filter (fun g => xs.getD g false = false) := by
        apply Finset.filter_congr
        intro g hg
        have hlt : g < xs.length := Finset.mem_range.mp hg
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      have hlast : (xs ++ [b]).getD xs.length false = b := by
        simp [List.getD_eq_getElem?_getD]
      rw [hcongr, hlast, List.count_append]
      cases b with
      | false =>
        have hnm : xs.length ∉ (Finset.range xs.length).filter (fun g => xs.getD g false = false) := by
          simp
        simp only [ite_true]; rw [ Finset.card_insert_of_notMem hnm, ih]
        simp
      | true =>
        simp only [Bool.true_eq_false, ite_false]; rw [ ih]
        simp
  exact le_trans (Finset.card_le_card hsub) (le_of_eq (hcard l))

private theorem pairFull_not_const {n : Nat} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    (c : Bool) : ¬ (∀ x, f x = c) := by
  intro hc
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i < j := by show (0 : Nat) < 1; omega
  have heq : (fun x : Fin n → Bool => f (Function.update (Function.update x i false) j false)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i true) j false)) := by
    funext x
    rw [hc, hc]
  have h := hpf i j hij false false true false heq
  exact Bool.false_ne_true h.1

private theorem pairFull_depends_on {n : Nat} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    (r : Fin n) :
    ∃ x : Fin n → Bool, f (Function.update x r false) ≠ f (Function.update x r true) := by
  by_contra h
  push Not at h
  have hother : ∃ q : Fin n, q ≠ r := by
    by_cases hr : r.val = 0
    · exact ⟨⟨1, by omega⟩, fun heq => by have h1 : (1 : Nat) = r.val := congrArg Fin.val heq; omega⟩
    · exact ⟨⟨0, by omega⟩, fun heq => by have h1 : (0 : Nat) = r.val := congrArg Fin.val heq; omega⟩
  rcases hother with ⟨q, hqr⟩
  rcases lt_or_gt_of_ne hqr with hlt | hgt
  · have heq : (fun x : Fin n → Bool => f (Function.update (Function.update x q false) r false)) =
        (fun x : Fin n → Bool => f (Function.update (Function.update x q false) r true)) := by
      funext x
      exact h (Function.update x q false)
    have hcontra := hpf q r hlt false false false true heq
    exact Bool.false_ne_true hcontra.2
  · have heq : (fun x : Fin n → Bool => f (Function.update (Function.update x r false) q false)) =
        (fun x : Fin n → Bool => f (Function.update (Function.update x r true) q false)) := by
      funext x
      rw [Function.update_comm (Ne.symm hqr) false false x,
        Function.update_comm (Ne.symm hqr) true false x]
      exact h (Function.update x q false)
    have hcontra := hpf r q hgt false false true false heq
    exact Bool.false_ne_true hcontra.1

private def noOverride : Nat → List Sym → Option Sym := fun _ _ => none

private def idEnv (n : Nat) : List Sym := List.ofFn (fun r : Fin n => Sym.wire r.val)

private def subEnv (n : Nat) (i j : Fin n) (a b : Bool) : List Sym :=
  List.ofFn (fun r : Fin n => if r = i then Sym.const a else if r = j then Sym.const b else Sym.wire r.val)

private theorem idEnv_wf (n : Nat) :
    ∀ s ∈ idEnv n, ∀ u, s = .wire u → u < n + ([] : List Gate).length := by
  intro s hs u hu
  simp only [idEnv, List.mem_ofFn] at hs
  rcases hs with ⟨idx, rfl⟩
  cases hu
  simp [idx.isLt]

private theorem subEnv_wf (n : Nat) (i j : Fin n) (a b : Bool) :
    ∀ s ∈ subEnv n i j a b, ∀ u, s = .wire u → u < n + ([] : List Gate).length := by
  intro s hs u hu
  simp only [subEnv, List.mem_ofFn] at hs
  rcases hs with ⟨idx, rfl⟩
  by_cases h1 : idx = i
  · rw [if_pos h1] at hu; cases hu
  · by_cases h2 : idx = j
    · rw [if_neg h1, if_pos h2] at hu; cases hu
    · rw [if_neg h1, if_neg h2] at hu; cases hu; simp [idx.isLt]

private theorem subEnv_eval (n : Nat) (i j : Fin n) (hij : i < j) (a b : Bool)
    (x : Fin n → Bool) (r : Nat) (hr : r < n) :
    evalSym (List.ofFn x) ((subEnv n i j a b).getD r (.const false)) =
      (List.ofFn (Function.update (Function.update x i a) j b)).getD r false := by
  have hne : i ≠ j := ne_of_lt hij
  simp only [subEnv, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr, dite_true,
    Option.getD_some]
  by_cases hri : (⟨r, hr⟩ : Fin n) = i
  · rw [if_pos hri, hri]
    simp [evalSym, Function.update_of_ne hne]
  · by_cases hrj : (⟨r, hr⟩ : Fin n) = j
    · rw [if_neg hri, if_pos hrj, hrj]
      simp [evalSym]
    · rw [if_neg hri, if_neg hrj]
      simp [evalSym, hri, hrj, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr]

private theorem idEnv_eval (n : Nat) (x : Fin n → Bool) (r : Nat) (hr : r < n) :
    evalSym (List.ofFn x) ((idEnv n).getD r (.const false)) = (List.ofFn x).getD r false := by
  simp [idEnv, evalSym, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr]

private theorem simpRun_step_getD (n : Nat) (override : Nat → List Sym → Option Sym)
    (gs : List Gate) (j : Nat) (env : List Sym) (out : List Gate) (emitted : List Bool)
    (k : Nat) (hk : k < gs.length) :
    let r := simpRun n override j env out emitted gs
    let pre := simpRun n override j env out emitted (gs.take k)
    let g := gs[k]
    match override (j + k) pre.1 with
    | some s =>
        r.1.getD (env.length + k) (.const false) = s ∧
        r.2.2.getD (emitted.length + k) false = false
    | none =>
        let ins := g.inputs.map (fun idx => pre.1.getD idx (.const false))
        let res := simpGate (n + pre.2.1.length) g.op ins
        r.1.getD (env.length + k) (.const false) = res.1 ∧
        r.2.2.getD (emitted.length + k) false = res.2.isSome := by
  induction gs generalizing j env out emitted k with
  | nil => simp at hk
  | cons g gs ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, simpRun, Nat.add_zero, List.getElem_cons_zero]
      have hlenE : ∀ gs2 j2 e2 o2 em2 i, i < e2.length →
          (simpRun n override j2 e2 o2 em2 gs2).1.getD i (.const false) = e2.getD i (.const false) := by
        intro gs2
        induction gs2 with
        | nil => intro _ _ _ _ _ _; rfl
        | cons g2 gs2 ih2 =>
          intro j2 e2 o2 em2 i hi
          simp only [simpRun]
          cases override j2 e2 with
          | some _ =>
            rw [ih2 _ _ _ _ i (by simp; omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
          | none =>
            cases (simpGate (n + o2.length) g2.op _).2 with
            | none =>
              rw [ih2 _ _ _ _ i (by simp; omega)]
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
            | some _ =>
              rw [ih2 _ _ _ _ i (by simp; omega)]
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hlenEm : ∀ gs2 j2 e2 o2 em2 i, i < em2.length →
          (simpRun n override j2 e2 o2 em2 gs2).2.2.getD i false = em2.getD i false := by
        intro gs2
        induction gs2 with
        | nil => intro _ _ _ _ _ _; rfl
        | cons g2 gs2 ih2 =>
          intro j2 e2 o2 em2 i hi
          simp only [simpRun]
          cases override j2 e2 with
          | some _ =>
            rw [ih2 _ _ _ _ i (by simp; omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
          | none =>
            cases (simpGate (n + o2.length) g2.op _).2 with
            | none =>
              rw [ih2 _ _ _ _ i (by simp; omega)]
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
            | some _ =>
              rw [ih2 _ _ _ _ i (by simp; omega)]
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      cases hov : override j env with
      | some s =>
        simp only []
        refine ⟨?_, ?_⟩
        · rw [hlenE gs _ _ _ _ env.length (by simp)]
          simp [List.getD_eq_getElem?_getD]
        · rw [hlenEm gs _ _ _ _ emitted.length (by simp)]
          simp [List.getD_eq_getElem?_getD]
      | none =>
        simp only []
        cases hres : (simpGate (n + out.length) g.op (g.inputs.map fun idx => env.getD idx (.const false))).2 with
        | none =>
          refine ⟨?_, ?_⟩
          · rw [hlenE gs _ _ _ _ env.length (by simp)]
            simp [List.getD_eq_getElem?_getD]
          · rw [hlenEm gs _ _ _ _ emitted.length (by simp)]
            simp [List.getD_eq_getElem?_getD]
        | some g1 =>
          refine ⟨?_, ?_⟩
          · rw [hlenE gs _ _ _ _ env.length (by simp)]
            simp [List.getD_eq_getElem?_getD]
          · rw [hlenEm gs _ _ _ _ emitted.length (by simp)]
            simp [List.getD_eq_getElem?_getD]
    | succ k =>
      have hk1 : k < gs.length := by simp at hk; omega
      simp only [List.take_succ_cons, simpRun, List.getElem_cons_succ]
      cases hov : override j env with
      | some s =>
        have hrec := ih (j + 1) (env ++ [s]) out (emitted ++ [false]) k hk1
        have hadd1 : j + 1 + k = j + (k + 1) := by omega
        have hadd2 : (env ++ [s]).length + k = env.length + (k + 1) := by simp; omega
        have hadd3 : (emitted ++ [false]).length + k = emitted.length + (k + 1) := by simp; omega
        rw [hadd1, hadd2, hadd3] at hrec
        exact hrec
      | none =>
        set ins0 := g.inputs.map (fun idx => env.getD idx (.const false))
        set s0 := (simpGate (n + out.length) g.op ins0).1
        cases hres : (simpGate (n + out.length) g.op ins0).2 with
        | none =>
          have hrec := ih (j + 1) (env ++ [s0]) out (emitted ++ [false]) k hk1
          have hadd1 : j + 1 + k = j + (k + 1) := by omega
          have hadd2 : (env ++ [s0]).length + k = env.length + (k + 1) := by simp; omega
          have hadd3 : (emitted ++ [false]).length + k = emitted.length + (k + 1) := by simp; omega
          rw [hadd1, hadd2, hadd3] at hrec
          exact hrec
        | some g1 =>
          have hrec := ih (j + 1) (env ++ [s0]) (out ++ [g1]) (emitted ++ [true]) k hk1
          have hadd1 : j + 1 + k = j + (k + 1) := by omega
          have hadd2 : (env ++ [s0]).length + k = env.length + (k + 1) := by simp; omega
          have hadd3 : (emitted ++ [true]).length + k = emitted.length + (k + 1) := by simp; omega
          rw [hadd1, hadd2, hadd3] at hrec
          exact hrec

private theorem simpRun_prefix_eq (n : Nat) (override : Nat → List Sym → Option Sym)
    (gs : List Gate) (env : List Sym) (k : Nat) (hk : k < gs.length) (idx : Nat)
    (hidx : idx < env.length + k) :
    (simpRun n override 0 env [] [] gs).1.getD idx (.const false) =
      (simpRun n override 0 env [] [] (gs.take k)).1.getD idx (.const false) := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have hcomp : ∀ (gs1 gs2 : List Gate) (j : Nat) (e : List Sym) (o : List Gate) (em : List Bool),
      simpRun n override j e o em (gs1 ++ gs2) =
        let p := simpRun n override j e o em gs1
        simpRun n override (j + gs1.length) p.1 p.2.1 p.2.2 gs2 := by
    intro gs1
    induction gs1 with
    | nil => intro _ _ _ _ _; simp [simpRun]
    | cons g1 gs1 ih1 =>
      intro gs2 j e o em
      simp only [List.cons_append, simpRun, List.length_cons]
      cases override j e with
      | some s =>
        dsimp only
        rw [ih1]
        have : j + 1 + gs1.length = j + (gs1.length + 1) := by omega
        rw [this]
      | none =>
        dsimp only
        cases (simpGate (n + o.length) g1.op (g1.inputs.map fun idx => e.getD idx (.const false))).2 with
        | none =>
          dsimp only
          rw [ih1]
          have : j + 1 + gs1.length = j + (gs1.length + 1) := by omega
          rw [this]
        | some g2 =>
          dsimp only
          rw [ih1]
          have : j + 1 + gs1.length = j + (gs1.length + 1) := by omega
          rw [this]
  have hlenPre : ∀ (gs1 : List Gate) (j : Nat) (e : List Sym) (o : List Gate) (em : List Bool),
      (simpRun n override j e o em gs1).1.length = e.length + gs1.length := by
    intro gs1
    induction gs1 with
    | nil => intro _ _ _ _; simp [simpRun]
    | cons g1 gs1 ih1 =>
      intro j e o em
      simp only [simpRun, List.length_cons]
      cases override j e with
      | some _ => rw [ih1]; simp; omega
      | none =>
        cases (simpGate (n + o.length) g1.op _).2 with
        | none => rw [ih1]; simp; omega
        | some _ => rw [ih1]; simp; omega
  have hkeep : ∀ (gs2 : List Gate) (j : Nat) (e : List Sym) (o : List Gate) (em : List Bool) (i : Nat),
      i < e.length → (simpRun n override j e o em gs2).1.getD i (.const false) = e.getD i (.const false) := by
    intro gs2
    induction gs2 with
    | nil => intro _ _ _ _ _ _; rfl
    | cons g2 gs2 ih2 =>
      intro j e o em i hi
      simp only [simpRun]
      cases override j e with
      | some _ =>
        rw [ih2 _ _ _ _ i (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      | none =>
        cases (simpGate (n + o.length) g2.op _).2 with
        | none =>
          rw [ih2 _ _ _ _ i (by simp; omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        | some _ =>
          rw [ih2 _ _ _ _ i (by simp; omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  conv_lhs => rw [hsplit]
  rw [hcomp]
  apply hkeep
  rw [hlenPre, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  exact hidx

private def isMinimalCanon (n : Nat) (f : (Fin n → Bool) → Bool) (C : Circuit) : Prop :=
  (∀ g ∈ C.gates, isFanInTwoGate g) ∧
  (∀ j (hj : j < C.gates.length), isCanonGate (n + j) C.gates[j]) ∧
  C.output < n + C.gates.length ∧
  (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) ∧
  (∀ s, HasCircuitSize n f s → C.gates.length ≤ s)

private theorem exists_minimalCanon {n : Nat} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    {S0 : Nat} (hS0 : HasCircuitSize n f S0) :
    ∃ C : Circuit, isMinimalCanon n f C ∧ C.gates.length ≤ S0 := by
  classical
  let sMin := Nat.find (⟨S0, hS0⟩ : ∃ s, HasCircuitSize n f s)
  have hsMin : HasCircuitSize n f sMin := Nat.find_spec (⟨S0, hS0⟩ : ∃ s, HasCircuitSize n f s)
  have hsMinLe : sMin ≤ S0 := Nat.find_min' (⟨S0, hS0⟩ : ∃ s, HasCircuitSize n f s) hS0
  have hmin : ∀ s, HasCircuitSize n f s → sMin ≤ s := fun s hs =>
    Nat.find_min' (⟨S0, hS0⟩ : ∃ s, HasCircuitSize n f s) hs
  rcases hsMin with ⟨C0, hfit0, hsz0, heval0⟩
  set r := simpRun n noOverride 0 (idEnv n) [] [] C0.gates
  have hprops := simpRun_props n noOverride C0.gates 0 (idEnv n) [] [] hfit0
    (by intro k g1 hk; simp at hk) (idEnv_wf n) (by intro _ _ _ _ h; cases h) rfl
  rcases hprops with ⟨hlenEnv, hlenEm, hlenOut, hcanonOutOpt, henvOutWf, _, _⟩
  change r.1.length = (idEnv n).length + C0.gates.length at hlenEnv
  change r.2.2.length = ([] : List Bool).length + C0.gates.length at hlenEm
  change r.2.1.length = r.2.2.count true at hlenOut
  have hcanonOut : ∀ k (hk : k < r.2.1.length), isCanonGate (n + k) r.2.1[k] :=
    fun k hk => hcanonOutOpt k r.2.1[k] (List.getElem?_eq_getElem hk)
  have hlenEnv' : r.1.length = n + C0.gates.length := by
    have hid : (idEnv n).length = n := by simp [idEnv]
    omega
  have hlenOutLe : r.2.1.length ≤ C0.gates.length := by
    have h1 := count_true_add_false r.2.2
    simp only [List.length_nil, Nat.zero_add] at hlenEm
    omega
  have hsound : ∀ x : Fin n → Bool, ∀ idx < r.1.length,
      evalSym (Circuit.wires { gates := r.2.1, output := 0 } (List.ofFn x)) (r.1.getD idx (.const false)) =
        (C0.wires (List.ofFn x)).getD idx false := by
    intro x
    have h := simpRun_sound_skip n none noOverride C0.gates 0 (idEnv n) [] []
      (List.ofFn x) (List.ofFn x) hfit0
      (by simp [idEnv]) (by simp) (idEnv_wf n) (by intro _ _ _ _ h; cases h)
      (by intro idx hidx _; exact idEnv_eval n x idx (by simpa [idEnv] using hidx))
      (by intro _ _ _ _; simp)
      (by intro _ _ _ _ _ h; cases h)
    intro idx hidx
    exact h idx hidx (by simp)
  have houtInRange : C0.output < r.1.length := by
    by_contra hge
    have hconst : ∀ x : Fin n → Bool, f x = false := by
      intro x
      rw [← heval0 x]
      unfold Circuit.eval
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none]
      · rfl
      · rw [wires_len, List.length_ofFn]; omega
    exact pairFull_not_const hn hpf false hconst
  cases houtSym : r.1.getD C0.output (.const false) with
  | const b =>
    exfalso
    apply pairFull_not_const hn hpf b
    intro x
    have hs := hsound x C0.output houtInRange
    rw [houtSym] at hs
    simp only [evalSym] at hs
    rw [← heval0 x]
    exact hs.symm
  | wire w =>
    have hwLt : w < n + r.2.1.length := by
      have hmem : r.1[C0.output] ∈ r.1 := List.getElem_mem houtInRange
      have hget : r.1.getD C0.output (.const false) = r.1[C0.output] := by
        simp [List.getD_eq_getElem?_getD, houtInRange]
      rw [hget] at houtSym
      exact henvOutWf r.1[C0.output] hmem w houtSym
    let C : Circuit := { gates := r.2.1, output := w }
    have hfitC : ∀ g ∈ C.gates, isFanInTwoGate g := by
      intro g hg
      rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩
      exact isCanonGate_fanInTwo (hcanonOut k hk)
    have hevalC : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
      intro x
      have hs := hsound x C0.output houtInRange
      rw [houtSym] at hs
      simp only [evalSym] at hs
      rw [← heval0 x]
      exact hs
    have hszC_eq : C.gates.length = sMin := by
      have hle : C.gates.length ≤ sMin := le_trans hlenOutLe hsz0
      have hge : sMin ≤ C.gates.length := hmin C.gates.length ⟨C, hfitC, le_refl _, hevalC⟩
      omega
    refine ⟨C, ⟨hfitC, hcanonOut, hwLt, hevalC, ?_⟩, by omega⟩
    intro s hs
    rw [hszC_eq]
    exact hmin s hs

private theorem minimal_no_const_gate {n : Nat} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    {C : Circuit} (hC : isMinimalCanon n f C)
    (g0 : Nat) (hg0 : g0 < C.gates.length) (c : Bool) :
    ¬ (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + g0) false = c) := by
  intro hconst
  rcases hC with ⟨hfit, _, houtLt, heval, hmin⟩
  let ov : Nat → List Sym → Option Sym := fun j _ => if j = g0 then some (.const c) else none
  set r := simpRun n ov 0 (idEnv n) [] [] C.gates
  have hovMono : ∀ k e s L, ov k e = some s →
      (∀ t ∈ e, ∀ u, t = .wire u → u < L) → ∀ u, s = .wire u → u < L := by
    intro k e s L h _ u hu
    simp only [ov] at h
    split_ifs at h with hk
    cases h
    cases hu
  have hprops := simpRun_props n ov C.gates 0 (idEnv n) [] [] hfit
    (by intro k g1 hk; simp at hk) (idEnv_wf n) hovMono rfl
  rcases hprops with ⟨hlenEnv, hlenEm, hlenOut, hcanonOutOpt, _, _, _⟩
  change r.1.length = (idEnv n).length + C.gates.length at hlenEnv
  change r.2.2.length = ([] : List Bool).length + C.gates.length at hlenEm
  change r.2.1.length = r.2.2.count true at hlenOut
  have hcanonOut : ∀ k (hk : k < r.2.1.length), isCanonGate (n + k) r.2.1[k] :=
    fun k hk => hcanonOutOpt k r.2.1[k] (List.getElem?_eq_getElem hk)
  have hstep := simpRun_step_getD n ov C.gates 0 (idEnv n) [] [] g0 hg0
  simp only [Nat.zero_add, ov, ite_true, List.length_nil] at hstep
  have hcntFalse : 1 ≤ r.2.2.count false := by
    have := card_filter_false_le_count r.2.2 {g0} (by
      intro g hg
      simp only [Finset.mem_singleton] at hg
      subst hg
      exact ⟨by rw [hlenEm]; simp [hg0], hstep.2⟩)
    simpa using this
  have hszLt : r.2.1.length < C.gates.length := by
    have h1 := count_true_add_false r.2.2
    simp only [List.length_nil, Nat.zero_add] at hlenEm
    omega
  have hsound : ∀ x : Fin n → Bool,
      evalSym (Circuit.wires { gates := r.2.1, output := 0 } (List.ofFn x)) (r.1.getD C.output (.const false)) = f x := by
    intro x
    have hs := simpRun_sound_skip n none ov C.gates 0 (idEnv n) [] []
      (List.ofFn x) (List.ofFn x) hfit
      (by simp [idEnv]) (by simp) (idEnv_wf n) hovMono
      (by intro idx hidx _; exact idEnv_eval n x idx (by simpa [idEnv] using hidx))
      (by intro _ _ _ _; simp)
      (by
        intro k hk e s wN hovk _ _
        simp only [ov, Nat.zero_add] at hovk
        split_ifs at hovk with hkeq
        subst hkeq
        cases hovk
        simp only [evalSym]
        have h1 := hconst x
        have h2 := wires_getD_gate_take C (List.ofFn x) hk
        simp only [List.length_ofFn] at h2
        rw [← h2, h1])
    rw [← heval x]
    exact hs C.output (by rw [hlenEnv]; simpa [idEnv] using houtLt) (by simp)
  cases houtSym : r.1.getD C.output (.const false) with
  | const b =>
    apply pairFull_not_const hn hpf b
    intro x
    have := hsound x
    rw [houtSym] at this
    exact this.symm
  | wire w =>
    have hfitNew : FanInTwo { gates := r.2.1, output := w } := by
      intro g hg
      rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩
      exact isCanonGate_fanInTwo (hcanonOut k hk)
    have hle := hmin r.2.1.length ⟨{ gates := r.2.1, output := w }, hfitNew, le_refl _, fun x => by
      have := hsound x; rw [houtSym] at this; exact this⟩
    omega

private theorem minimal_no_redundant_wire {n : Nat} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    {C : Circuit} (hC : isMinimalCanon n f C)
    (g0 : Nat) (hg0 : g0 < C.gates.length) (w0 : Nat) (hw0 : w0 < n + g0) :
    ¬ (∀ x : Fin n → Bool,
        (C.wires (List.ofFn x)).getD (n + g0) false = (C.wires (List.ofFn x)).getD w0 false) := by
  intro heqW
  rcases hC with ⟨hfit, _, houtLt, heval, hmin⟩
  let ov : Nat → List Sym → Option Sym :=
    fun j e => if j = g0 then some (e.getD w0 (.const false)) else none
  set r := simpRun n ov 0 (idEnv n) [] [] C.gates
  have hovMono : ∀ k e s L, ov k e = some s →
      (∀ t ∈ e, ∀ u, t = .wire u → u < L) → ∀ u, s = .wire u → u < L := by
    intro k e s L h he u hu
    simp only [ov] at h
    split_ifs at h with hk
    cases h
    by_cases hlt : w0 < e.length
    · have hmem : e[w0] ∈ e := List.getElem_mem hlt
      have hget : e.getD w0 (.const false) = e[w0] := by simp [List.getD_eq_getElem?_getD, hlt]
      rw [hget] at hu
      exact he e[w0] hmem u hu
    · have hget : e.getD w0 (.const false) = .const false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; rfl
      rw [hget] at hu
      cases hu
  have hprops := simpRun_props n ov C.gates 0 (idEnv n) [] [] hfit
    (by intro k g1 hk; simp at hk) (idEnv_wf n) hovMono rfl
  rcases hprops with ⟨hlenEnv, hlenEm, hlenOut, hcanonOutOpt, _, _, _⟩
  change r.1.length = (idEnv n).length + C.gates.length at hlenEnv
  change r.2.2.length = ([] : List Bool).length + C.gates.length at hlenEm
  change r.2.1.length = r.2.2.count true at hlenOut
  have hcanonOut : ∀ k (hk : k < r.2.1.length), isCanonGate (n + k) r.2.1[k] :=
    fun k hk => hcanonOutOpt k r.2.1[k] (List.getElem?_eq_getElem hk)
  have hstep := simpRun_step_getD n ov C.gates 0 (idEnv n) [] [] g0 hg0
  simp only [Nat.zero_add, ov, ite_true, List.length_nil] at hstep
  have hcntFalse : 1 ≤ r.2.2.count false := by
    have := card_filter_false_le_count r.2.2 {g0} (by
      intro g hg
      simp only [Finset.mem_singleton] at hg
      subst hg
      exact ⟨by rw [hlenEm]; simp [hg0], hstep.2⟩)
    simpa using this
  have hszLt : r.2.1.length < C.gates.length := by
    have h1 := count_true_add_false r.2.2
    simp only [List.length_nil, Nat.zero_add] at hlenEm
    omega
  have hsound : ∀ x : Fin n → Bool,
      evalSym (Circuit.wires { gates := r.2.1, output := 0 } (List.ofFn x)) (r.1.getD C.output (.const false)) = f x := by
    intro x
    have hs := simpRun_sound_skip n none ov C.gates 0 (idEnv n) [] []
      (List.ofFn x) (List.ofFn x) hfit
      (by simp [idEnv]) (by simp) (idEnv_wf n) hovMono
      (by intro idx hidx _; exact idEnv_eval n x idx (by simpa [idEnv] using hidx))
      (by intro _ _ _ _; simp)
      (by
        intro k hk e s wN hovk hmatchK _
        simp only [ov, Nat.zero_add] at hovk
        split_ifs at hovk with hkeq
        subst hkeq
        cases hovk
        have h1 := hmatchK w0 (by simp [idEnv]; omega) (by simp)
        have h2 := wires_getD_take_eq C (List.ofFn x) hk (by simp; omega)
        have h3 := wires_getD_gate_take C (List.ofFn x) hk
        simp only [List.length_ofFn] at h3
        rw [h1, h2, ← heqW x, h3])
    rw [← heval x]
    exact hs C.output (by rw [hlenEnv]; simpa [idEnv] using houtLt) (by simp)
  cases houtSym : r.1.getD C.output (.const false) with
  | const b =>
    apply pairFull_not_const hn hpf b
    intro x
    have := hsound x
    rw [houtSym] at this
    exact this.symm
  | wire w =>
    have hfitNew : FanInTwo { gates := r.2.1, output := w } := by
      intro g hg
      rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩
      exact isCanonGate_fanInTwo (hcanonOut k hk)
    have hle := hmin r.2.1.length ⟨{ gates := r.2.1, output := w }, hfitNew, le_refl _, fun x => by
      have := hsound x; rw [houtSym] at this; exact this⟩
    omega

private theorem minimal_every_gate_used {n : Nat} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    {C : Circuit} (hC : isMinimalCanon n f C)
    (g0 : Nat) (hg0 : g0 < C.gates.length) :
    C.output = n + g0 ∨ ∃ (d : Nat) (hd : d < C.gates.length), g0 < d ∧ (n + g0) ∈ C.gates[d].inputs := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨houtNe, hnoReader⟩
  rcases hC with ⟨hfit, hcanon, houtLt, heval, hmin⟩
  have hnoAny : ∀ k (hk : k < C.gates.length), ∀ u ∈ C.gates[k].inputs, some u ≠ some (n + g0) := by
    intro k hk u hu heq
    have huEq : u = n + g0 := Option.some.inj heq
    subst huEq
    have hlt := isCanonGate_inputs_lt (hcanon k hk) hu
    exact hnoReader k hk (by omega) hu
  let ov : Nat → List Sym → Option Sym := fun j _ => if j = g0 then some (.const false) else none
  set r := simpRun n ov 0 (idEnv n) [] [] C.gates
  have hovMono : ∀ k e s L, ov k e = some s →
      (∀ t ∈ e, ∀ u, t = .wire u → u < L) → ∀ u, s = .wire u → u < L := by
    intro k e s L h _ u hu
    simp only [ov] at h
    split_ifs at h with hk
    cases h
    cases hu
  have hprops := simpRun_props n ov C.gates 0 (idEnv n) [] [] hfit
    (by intro k g1 hk; simp at hk) (idEnv_wf n) hovMono rfl
  rcases hprops with ⟨hlenEnv, hlenEm, hlenOut, hcanonOutOpt, _, _, _⟩
  change r.1.length = (idEnv n).length + C.gates.length at hlenEnv
  change r.2.2.length = ([] : List Bool).length + C.gates.length at hlenEm
  change r.2.1.length = r.2.2.count true at hlenOut
  have hcanonOut : ∀ k (hk : k < r.2.1.length), isCanonGate (n + k) r.2.1[k] :=
    fun k hk => hcanonOutOpt k r.2.1[k] (List.getElem?_eq_getElem hk)
  have hstep := simpRun_step_getD n ov C.gates 0 (idEnv n) [] [] g0 hg0
  simp only [Nat.zero_add, ov, ite_true, List.length_nil] at hstep
  have hcntFalse : 1 ≤ r.2.2.count false := by
    have := card_filter_false_le_count r.2.2 {g0} (by
      intro g hg
      simp only [Finset.mem_singleton] at hg
      subst hg
      exact ⟨by rw [hlenEm]; simp [hg0], hstep.2⟩)
    simpa using this
  have hszLt : r.2.1.length < C.gates.length := by
    have h1 := count_true_add_false r.2.2
    simp only [List.length_nil, Nat.zero_add] at hlenEm
    omega
  have hsound : ∀ x : Fin n → Bool,
      evalSym (Circuit.wires { gates := r.2.1, output := 0 } (List.ofFn x)) (r.1.getD C.output (.const false)) = f x := by
    intro x
    have hs := simpRun_sound_skip n (some (n + g0)) ov C.gates 0 (idEnv n) [] []
      (List.ofFn x) (List.ofFn x) hfit
      (by simp [idEnv]) (by simp) (idEnv_wf n) hovMono
      (by intro idx hidx _; exact idEnv_eval n x idx (by simpa [idEnv] using hidx))
      hnoAny
      (by
        intro k hk e s wN hovk _ hneSkip
        simp only [ov, Nat.zero_add] at hovk
        split_ifs at hovk with hkeq
        subst hkeq
        exfalso
        apply hneSkip
        simp [idEnv])
    rw [← heval x]
    exact hs C.output (by rw [hlenEnv]; simpa [idEnv] using houtLt) (fun h => houtNe (Option.some.inj h))
  cases houtSym : r.1.getD C.output (.const false) with
  | const b =>
    apply pairFull_not_const hn hpf b
    intro x
    have := hsound x
    rw [houtSym] at this
    exact this.symm
  | wire w =>
    have hfitNew : FanInTwo { gates := r.2.1, output := w } := by
      intro g hg
      rcases List.mem_iff_getElem.mp hg with ⟨k, hk, rfl⟩
      exact isCanonGate_fanInTwo (hcanonOut k hk)
    have hle := hmin r.2.1.length ⟨{ gates := r.2.1, output := w }, hfitNew, le_refl _, fun x => by
      have := hsound x; rw [houtSym] at this; exact this⟩
    omega

private theorem minimal_exists_binary {n : Nat} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    {C : Circuit} (hC : isMinimalCanon n f C) :
    ∃ (j : Nat) (hj : j < C.gates.length), C.gates[j].op ≠ GateOp.not := by
  by_contra hnot
  push Not at hnot
  have hsingle : ∀ w, w < n + C.gates.length →
      ∃ (r : Fin n) (fl : Bool), ∀ x : Fin n → Bool,
        (C.wires (List.ofFn x)).getD w false = xor (x r) fl := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hlt : w < n
      · refine ⟨⟨w, hlt⟩, false, fun x => ?_⟩
        rw [wires_getD_input C (List.ofFn x) (by simp [hlt])]
        simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt]
      · let j := w - n
        have hj : j < C.gates.length := by omega
        have hwEq : w = n + j := by omega
        have hop := hnot j hj
        rcases hC.2.1 j hj with ⟨_, u, hu, hin⟩ | ⟨hop2, _⟩
        · rcases ih u (by omega) (by omega) with ⟨r, fl, hr⟩
          refine ⟨r, !fl, fun x => ?_⟩
          have hgb := wires_getD_gate_back C (List.ofFn x) hj (by
            intro u1 hu1
            simp only [List.length_ofFn]
            exact isCanonGate_inputs_lt (hC.2.1 j hj) hu1)
          simp only [List.length_ofFn] at hgb
          rw [hwEq, hgb]
          simp only [hop, hin, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons, hr x]
          cases x r <;> cases fl <;> rfl
        · rcases hop2 with h1 | h1 <;> rw [hop] at h1 <;> cases h1
  rcases hsingle C.output hC.2.2.1 with ⟨r, fl, hrf⟩
  have hother : ∃ q : Fin n, q ≠ r := by
    by_cases hr0 : r.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have h1 : (1 : Nat) = r.val := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have h1 : (0 : Nat) = r.val := congrArg Fin.val h; omega⟩
  rcases hother with ⟨q, hqr⟩
  rcases pairFull_depends_on hn hpf q with ⟨x, hneq⟩
  apply hneq
  rw [← hC.2.2.2.1 (Function.update x q false), ← hC.2.2.2.1 (Function.update x q true)]
  unfold Circuit.eval
  rw [hrf, hrf, Function.update_of_ne (Ne.symm hqr), Function.update_of_ne (Ne.symm hqr)]

private def ctrlVal : GateOp → Bool
  | .and => false
  | .or => true
  | _ => false

private def pairFlags (n : Nat) (i j : Fin n) (gs : List Gate) : List Bool :=
  gs.foldl (fun pf g => pf ++ [g.inputs.all (fun u => pf.getD u false)])
    (List.ofFn (fun r : Fin n => decide (r = i ∨ r = j)))

private theorem pairFlags_step_len (gs : List Gate) (acc : List Bool) :
    (gs.foldl (fun pf g => pf ++ [g.inputs.all (fun u => pf.getD u false)]) acc).length =
      acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem pairFlags_step_getD_lt (gs : List Gate) (acc : List Bool) {w : Nat}
    (hw : w < acc.length) :
    (gs.foldl (fun pf g => pf ++ [g.inputs.all (fun u => pf.getD u false)]) acc).getD w false =
      acc.getD w false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hw1 : w < (acc ++ [g.inputs.all (fun u => acc.getD u false)]).length := by simp; omega
    rw [ih _ hw1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

private theorem pairFlags_len (n : Nat) (i j : Fin n) (gs : List Gate) :
    (pairFlags n i j gs).length = n + gs.length := by
  unfold pairFlags
  rw [pairFlags_step_len, List.length_ofFn]

private theorem pairFlags_input (n : Nat) (i j : Fin n) (gs : List Gate) {r : Nat} (hr : r < n) :
    (pairFlags n i j gs).getD r false = decide (r = i.val ∨ r = j.val) := by
  unfold pairFlags
  rw [pairFlags_step_getD_lt gs _ (by simp [hr])]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr, dite_true, Option.getD_some]
  congr 1
  simp [Fin.ext_iff]

private theorem pairFlags_gate (n : Nat) (i j : Fin n) (gs : List Gate) {g : Nat}
    (hg : g < gs.length) (hback : ∀ u ∈ gs[g].inputs, u < n + g) :
    (pairFlags n i j gs).getD (n + g) false =
      gs[g].inputs.all (fun u => (pairFlags n i j gs).getD u false) := by
  have hsplit : gs = gs.take g ++ gs[g] :: gs.drop (g + 1) := by
    have h1 := (List.take_append_drop g gs).symm
    have h2 : gs.drop g = gs[g] :: gs.drop (g + 1) := List.drop_eq_getElem_cons hg
    rw [h2] at h1
    exact h1
  set step : List Bool → Gate → List Bool :=
    fun pf gt => pf ++ [gt.inputs.all (fun u => pf.getD u false)]
  set pf0 := List.ofFn (fun r : Fin n => decide (r = i ∨ r = j))
  set pf1 := (gs.take g).foldl step pf0
  have hpf1Len : pf1.length = n + g := by
    have h := pairFlags_step_len (gs.take g) pf0
    simp only [pf0, List.length_ofFn, List.length_take, Nat.min_eq_left (Nat.le_of_lt hg)] at h
    exact h
  have hpfEq : pairFlags n i j gs = (gs.drop (g + 1)).foldl step (step pf1 gs[g]) := by
    unfold pairFlags
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hidxLt : n + g < (step pf1 gs[g]).length := by
    simp only [step, List.length_append, List.length_singleton, hpf1Len]; omega
  have h1 : (pairFlags n i j gs).getD (n + g) false =
      gs[g].inputs.all (fun u => pf1.getD u false) := by
    rw [hpfEq, pairFlags_step_getD_lt _ _ hidxLt]
    simp only [step, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega : pf1.length ≤ n + g), hpf1Len,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [h1]
  have hcongr : ∀ l : List Nat, (∀ u ∈ l, u < n + g) →
      l.all (fun u => pf1.getD u false) = l.all (fun u => (pairFlags n i j gs).getD u false) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons u us ih =>
      simp only [List.all_cons]
      have hu : u < n + g := hl u (by simp)
      have heqU : (pairFlags n i j gs).getD u false = pf1.getD u false := by
        rw [hpfEq, pairFlags_step_getD_lt _ _ (by simp [step, hpf1Len]; omega)]
        simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : u < pf1.length)]
      rw [heqU, ih (fun v hv => hl v (by simp [hv]))]
  exact hcongr gs[g].inputs hback

private theorem unbalanced_no_inj_two (h1 h2 : Bool → Bool → Bool)
    (h1_unbal : ∃ c : Bool,
      ((Finset.univ : Finset (Bool × Bool)).filter (fun p => h1 p.1 p.2 = c)).card ≥ 3) :
    ∃ a1 b1 a2 b2 : Bool, (a1 ≠ a2 ∨ b1 ≠ b2) ∧
      h1 a1 b1 = h1 a2 b2 ∧ h2 a1 b1 = h2 a2 b2 := by
  rcases h1_unbal with ⟨c, hc⟩
  set A := (Finset.univ : Finset (Bool × Bool)).filter (fun p => h1 p.1 p.2 = c)
  have hlt : (Finset.univ : Finset Bool).card < A.card := by
    have : (Finset.univ : Finset Bool).card = 2 := by decide
    omega
  have hpig := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun p : Bool × Bool => h2 p.1 p.2) (fun _ _ => Finset.mem_univ _)
  rcases hpig with ⟨⟨a1, b1⟩, hmem1, ⟨a2, b2⟩, hmem2, hne, heq2⟩
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2
  have hne' : a1 ≠ a2 ∨ b1 ≠ b2 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  exact ⟨a1, b1, a2, b2, hne', by rw [hmem1, hmem2], heq2⟩

private theorem pairOp_unbalanced (op : GateOp) (hop : op = .and ∨ op = .or) (fl1 fl2 : Bool) :
    ∃ c : Bool,
      ((Finset.univ : Finset (Bool × Bool)).filter
        (fun p => op.eval [xor p.1 fl1, xor p.2 fl2] = c)).card ≥ 3 := by
  rcases hop with rfl | rfl
  · refine ⟨false, ?_⟩
    cases fl1 <;> cases fl2 <;> decide
  · refine ⟨true, ?_⟩
    cases fl1 <;> cases fl2 <;> decide

private theorem pairOp_unbalanced_swap (op : GateOp) (hop : op = .and ∨ op = .or) (fl1 fl2 : Bool) :
    ∃ c : Bool,
      ((Finset.univ : Finset (Bool × Bool)).filter
        (fun p => op.eval [xor p.2 fl1, xor p.1 fl2] = c)).card ≥ 3 := by
  rcases hop with rfl | rfl
  · refine ⟨false, ?_⟩
    cases fl1 <;> cases fl2 <;> decide
  · refine ⟨true, ?_⟩
    cases fl1 <;> cases fl2 <;> decide

private theorem not_unbalanced (h : Bool → Bool → Bool)
    (hu : ∃ c : Bool, ((Finset.univ : Finset (Bool × Bool)).filter (fun p => h p.1 p.2 = c)).card ≥ 3) :
    ∃ c : Bool, ((Finset.univ : Finset (Bool × Bool)).filter (fun p => !(h p.1 p.2) = c)).card ≥ 3 := by
  rcases hu with ⟨c, hc⟩
  refine ⟨!c, ?_⟩
  have hEq : (Finset.univ : Finset (Bool × Bool)).filter (fun p => !(h p.1 p.2) = !c) =
      (Finset.univ : Finset (Bool × Bool)).filter (fun p => h p.1 p.2 = c) := by
    apply Finset.filter_congr
    intro p _
    cases h p.1 p.2 <;> cases c <;> decide
  rw [hEq]
  exact hc

-- Exit labels 0 and 1 read the corresponding primary inputs; label 2 reads g0.
-- A Boolean specifying AND/OR is its controlling value (false/true respectively).
private def fourGateSelector (g0ctrl a b : Bool) (e : Fin 3) : Bool :=
  if e = 0 then a else if e = 1 then b else if g0ctrl then a || b else a && b

private def fourGateTraceAux (next : Fin 3 → Option (Fin 3))
    (controls : Fin 3 → Bool) (g0ctrl a b : Bool) : Nat → Fin 3 → Bool ⊕ Fin 3
  | 0, e => .inr e
  | fuel + 1, e =>
      if fourGateSelector g0ctrl a b e = controls e then .inl (controls e)
      else match next e with
        | none => .inr e
        | some d => fourGateTraceAux next controls g0ctrl a b fuel d

private def fourGateTrace (next : Fin 3 → Option (Fin 3))
    (controls : Fin 3 → Bool) (g0ctrl a b : Bool) (e : Fin 3) : Bool ⊕ Fin 3 :=
  fourGateTraceAux next controls g0ctrl a b 3 e

private theorem fourGateTrace_step (next : Fin 3 → Option (Fin 3))
    (controls : Fin 3 → Bool) (g0ctrl a b : Bool) (e : Fin 3)
    (hpaths : ∀ e, ((next e).bind next).bind next = none) :
    fourGateTrace next controls g0ctrl a b e =
      if fourGateSelector g0ctrl a b e = controls e then .inl (controls e)
      else match next e with
        | none => .inr e
        | some d => fourGateTrace next controls g0ctrl a b d := by
  change
    (if fourGateSelector g0ctrl a b e = controls e then (Sum.inl (controls e) : Bool ⊕ Fin 3)
      else match next e with
        | none => Sum.inr e
        | some d => fourGateTraceAux next controls g0ctrl a b 2 d) =
    (if fourGateSelector g0ctrl a b e = controls e then (Sum.inl (controls e) : Bool ⊕ Fin 3)
      else match next e with
        | none => Sum.inr e
        | some d => fourGateTraceAux next controls g0ctrl a b 3 d)
  by_cases hc : fourGateSelector g0ctrl a b e = controls e
  · simp [hc]
  · simp only [hc, if_false]
    cases he : next e with
    | none => rfl
    | some d =>
      have hdpath : (next d).bind next = none := by
        simpa [he, Option.bind] using hpaths e
      cases hd : next d with
      | none => simp [fourGateTraceAux, hd]
      | some r =>
        have hr : next r = none := by simpa [hd, Option.bind] using hdpath
        simp [fourGateTraceAux, hd, hr]

private theorem fourGateTrace_control (next : Fin 3 → Option (Fin 3))
    (controls : Fin 3 → Bool) (g0ctrl a b : Bool) (e : Fin 3)
    (h : fourGateSelector g0ctrl a b e = controls e) :
    fourGateTrace next controls g0ctrl a b e = .inl (controls e) := by
  simp [fourGateTrace, fourGateTraceAux, h]

private def fourGateVisibleTrace (next : Fin 3 → Option (Fin 3))
    (controls : Fin 3 → Bool) (g0ctrl : Bool) (visible : Fin 3 → Bool)
    (p : Bool × Bool) (e : Fin 3) : Option (Bool ⊕ Fin 3) :=
  if visible e = true then some (fourGateTrace next controls g0ctrl p.1 p.2 e) else none

private theorem fourGateVisibleTrace_congr (next : Fin 3 → Option (Fin 3))
    (controls : Fin 3 → Bool) (g0ctrl : Bool) (visible : Fin 3 → Bool) (p q : Bool × Bool)
    (h : ∀ e, visible e = true →
      fourGateTrace next controls g0ctrl p.1 p.2 e = fourGateTrace next controls g0ctrl q.1 q.2 e) :
    fourGateVisibleTrace next controls g0ctrl visible p =
      fourGateVisibleTrace next controls g0ctrl visible q := by
  funext e
  by_cases he : visible e = true
  · simp [fourGateVisibleTrace, he, h e he]
  · simp [fourGateVisibleTrace, he]

private def fourGateRootAux (next : Fin 3 → Option (Fin 3)) : Nat → Fin 3 → Fin 3
  | 0, e => e
  | fuel + 1, e => match next e with
    | none => e
    | some d => fourGateRootAux next fuel d

private theorem fourGateTraceAux_alias (next : Fin 3 → Option (Fin 3))
    (controls : Fin 3 → Bool) (g0ctrl a b : Bool) (fuel : Nat) (e r : Fin 3)
    (h : fourGateTraceAux next controls g0ctrl a b fuel e = .inr r) :
    r = fourGateRootAux next fuel e := by
  induction fuel generalizing e r with
  | zero => simpa [fourGateTraceAux, fourGateRootAux] using h.symm
  | succ fuel ih =>
    by_cases hc : fourGateSelector g0ctrl a b e = controls e
    · simp [fourGateTraceAux, hc] at h
    · cases he : next e with
      | none => simpa [fourGateTraceAux, fourGateRootAux, hc, he] using h.symm
      | some d =>
        simpa [fourGateRootAux, he] using
          (ih d r (by simpa [fourGateTraceAux, hc, he] using h))

private def fourGateKind : Bool ⊕ Fin 3 → Option Bool
  | .inl c => some c
  | .inr _ => none

private theorem fourGateKind_eq_none (t : Bool ⊕ Fin 3) (h : ∀ c, t ≠ .inl c) :
    fourGateKind t = none := by
  cases t with
  | inl c => exact False.elim (h c rfl)
  | inr _ => rfl

private theorem fourGateTrace_kind_eq (next : Fin 3 → Option (Fin 3))
    (controls : Fin 3 → Bool) (g0ctrl : Bool) (p q : Bool × Bool) (e : Fin 3)
    (h : fourGateKind (fourGateTrace next controls g0ctrl p.1 p.2 e) =
      fourGateKind (fourGateTrace next controls g0ctrl q.1 q.2 e)) :
    fourGateTrace next controls g0ctrl p.1 p.2 e = fourGateTrace next controls g0ctrl q.1 q.2 e := by
  cases hp : fourGateTrace next controls g0ctrl p.1 p.2 e with
  | inl c =>
    cases hq : fourGateTrace next controls g0ctrl q.1 q.2 e with
    | inl d =>
      have heq : c = d := by simpa [hp, hq, fourGateKind] using h
      exact congrArg Sum.inl heq
    | inr d => simp [hp, hq, fourGateKind] at h
  | inr r =>
    cases hq : fourGateTrace next controls g0ctrl q.1 q.2 e with
    | inl c => simp [hp, hq, fourGateKind] at h
    | inr s =>
      have hr := fourGateTraceAux_alias next controls g0ctrl p.1 p.2 3 e r hp
      have hs := fourGateTraceAux_alias next controls g0ctrl q.1 q.2 3 e s hq
      exact congrArg Sum.inr (hr.trans hs.symm)

-- A nonconstant exit follows a fixed chain of aliases, independent of the corner.
-- If a raw exit is visible, its control line has two corners on which its trace
-- is identical. Without overlapping visible constants, the only other possible
-- visible exit on that line aliases the same root on both corners as well.
private theorem fourGateTwoVisibleConst (next : Fin 3 → Option (Fin 3))
    (controls : Fin 3 → Bool) (g0ctrl : Bool) (visible : Fin 3 → Bool)
    (hinj : Function.Injective (fourGateVisibleTrace next controls g0ctrl visible)) :
    ∃ (a b : Bool) (e d : Fin 3) (c c' : Bool),
      e ≠ d ∧ visible e = true ∧ visible d = true ∧
      fourGateTrace next controls g0ctrl a b e = .inl c ∧
      fourGateTrace next controls g0ctrl a b d = .inl c' := by
  classical
  by_contra hno
  have hall : ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 := by decide
  have hother (p : Bool × Bool) (e d : Fin 3) (c : Bool)
      (hed : e ≠ d) (he : visible e = true) (hd : visible d = true)
      (hc : fourGateTrace next controls g0ctrl p.1 p.2 e = .inl c) :
      ∀ c', fourGateTrace next controls g0ctrl p.1 p.2 d ≠ .inl c' := by
    intro c' hc'
    exact hno ⟨p.1, p.2, e, d, c, c', hed, he, hd, hc, hc'⟩
  have hline (p q : Bool × Bool) (e d : Fin 3) (hpq : p ≠ q)
      (hcover : ∀ u : Fin 3, u = e ∨ u = d ∨ u = 2)
      (he : visible e = true) (hd : visible d ≠ true) (he2 : e ≠ 2)
      (hp : fourGateSelector g0ctrl p.1 p.2 e = controls e)
      (hq : fourGateSelector g0ctrl q.1 q.2 e = controls e) : False := by
    have hpc := fourGateTrace_control next controls g0ctrl p.1 p.2 e hp
    have hqc := fourGateTrace_control next controls g0ctrl q.1 q.2 e hq
    apply hpq
    apply hinj
    apply fourGateVisibleTrace_congr
    intro u hu
    rcases hcover u with rfl | rfl | rfl
    · exact hpc.trans hqc.symm
    · exact False.elim (hd hu)
    · apply fourGateTrace_kind_eq
      exact (fourGateKind_eq_none _ (hother p e 2 (controls e) he2 he hu hpc)).trans
        (fourGateKind_eq_none _ (hother q e 2 (controls e) he2 he hu hqc)).symm
  by_cases h0 : visible 0 = true
  · by_cases h1 : visible 1 = true
    · exact hno ⟨controls 0, controls 1, 0, 1, controls 0, controls 1, by decide, h0, h1,
        fourGateTrace_control next controls g0ctrl _ _ 0 (by simp [fourGateSelector]),
        fourGateTrace_control next controls g0ctrl _ _ 1 (by simp [fourGateSelector])⟩
    · exact hline (controls 0, false) (controls 0, true) 0 1 (by simp) hall h0 h1 (by decide)
        (by simp [fourGateSelector]) (by simp [fourGateSelector])
  · by_cases h1 : visible 1 = true
    · exact hline (false, controls 1) (true, controls 1) 1 0 (by simp)
        (fun u => by rcases hall u with rfl | rfl | rfl <;> simp) h1 h0 (by decide)
        (by simp [fourGateSelector]) (by simp [fourGateSelector])
    · have hlt : (Finset.univ : Finset (Option Bool)).card <
          (Finset.univ : Finset (Bool × Bool)).card := by decide
      obtain ⟨p, _, q, _, hpq, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
        (f := fun p => fourGateKind (fourGateTrace next controls g0ctrl p.1 p.2 2))
        (fun _ _ => Finset.mem_univ _)
      apply hpq
      apply hinj
      apply fourGateVisibleTrace_congr
      intro e he
      rcases hall e with rfl | rfl | rfl
      · exact False.elim (h0 he)
      · exact False.elim (h1 he)
      · exact fourGateTrace_kind_eq next controls g0ctrl p q 2 heq

set_option maxHeartbeats 12000000 in
private theorem solve_7553 (n : Nat) (f : (Fin n → Bool) → Bool) (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    (k : Nat) (hk1 : 1 ≤ k) (hsize : HasCircuitSize n f (k + 6)) :
    ∃ (i j : Fin n), i < j ∧
      (∀ (a b : Bool), HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) (k + 2)) ∧
      (∃ (a₀ b₀ : Bool), ∀ (a b : Bool), (a ≠ a₀ ∨ b ≠ b₀) →
        HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) (k + 1)) ∧
      (∃ (a₁ b₁ : Bool), HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) k) := by
  classical
  rcases exists_minimalCanon hn hpf hsize with ⟨C, hC, hCszLe⟩
  let s := C.gates.length
  have hbang : ∀ idx (h : idx < s), C.gates[idx]! = C.gates[idx] :=
    fun idx h => getElem!_pos C.gates idx h
  have hfit := hC.1
  have hcanon := hC.2.1
  have houtLt := hC.2.2.1
  have heval := hC.2.2.2.1
  have hbackAll : ∀ g (hg : g < s), ∀ u ∈ C.gates[g].inputs, u < n + g :=
    fun g hg _ hu => isCanonGate_inputs_lt (hcanon g hg) hu
  have hexBin := minimal_exists_binary hn hpf hC
  let g0 := Nat.find hexBin
  have hg0Spec : ∃ (hg : g0 < s), C.gates[g0].op ≠ GateOp.not := Nat.find_spec hexBin
  rcases hg0Spec with ⟨hg0Lt, hg0NotNeg⟩
  have hltG0_lit : ∀ j (hj : j < g0), ∃ r : Fin n, (C.gates[j]'(lt_trans hj hg0Lt)).op = GateOp.not ∧ (C.gates[j]'(lt_trans hj hg0Lt)).inputs = [r.val] := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hjLt : j < s := lt_trans hj hg0Lt
      have hop : C.gates[j].op = GateOp.not := by
        have h := Nat.find_min hexBin hj
        push Not at h
        exact h hjLt
      rcases hcanon j hjLt with ⟨_, u, hu, hin⟩ | ⟨hop2, _⟩
      · by_cases huN : u < n
        · exact ⟨⟨u, huN⟩, hop, hin⟩
        · exfalso
          let j1 := u - n
          have hj1 : j1 < j := by omega
          rcases ih j1 hj1 (lt_trans hj1 hj) with ⟨r1, hop1, hin1⟩
          have hj1Lt : j1 < s := lt_trans (lt_trans hj1 hj) hg0Lt
          apply minimal_no_redundant_wire hn hpf hC j hjLt r1.val (by omega)
          intro x
          rw [wires_getD_gate_ofFn C x hjLt (hbackAll j hjLt)]
          simp only [hop, hin, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
          have huEq : u = n + j1 := by omega
          rw [huEq, wires_getD_gate_ofFn C x hj1Lt (hbackAll j1 hj1Lt)]
          simp only [hop1, hin1, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons, Bool.not_not]
      · rcases hop2 with h1 | h1 <;> rw [hop] at h1 <;> cases h1
  have hwireLtG0 : ∀ w, w < n + g0 →
      ∃ (r : Fin n) (fl : Bool),
        (fl = false ∧ w = r.val) ∨ (fl = true ∧ ∃ j < g0, w = n + j ∧ C.gates[j]!.op = .not ∧ C.gates[j]!.inputs = [r.val]) := by
    intro w hw
    by_cases hwN : w < n
    · exact ⟨⟨w, hwN⟩, false, Or.inl ⟨rfl, rfl⟩⟩
    · let j := w - n
      have hj : j < g0 := by omega
      have hjLt : j < s := lt_trans hj hg0Lt
      rcases hltG0_lit j hj with ⟨r, hop, hin⟩
      refine ⟨r, true, Or.inr ⟨rfl, j, hj, by omega, ?_, ?_⟩⟩
      · rw [hbang j hjLt]; exact hop
      · rw [hbang j hjLt]; exact hin
  have hwireLtG0_eval : ∀ w (r : Fin n) (fl : Bool),
      ((fl = false ∧ w = r.val) ∨ (fl = true ∧ ∃ j < g0, w = n + j ∧ C.gates[j]!.op = .not ∧ C.gates[j]!.inputs = [r.val])) →
      ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD w false = xor (x r) fl := by
    intro w r fl hdesc x
    rcases hdesc with ⟨rfl, rfl⟩ | ⟨rfl, j, hj, rfl, hop, hin⟩
    · rw [wires_getD_input C (List.ofFn x) (by simp [r.isLt])]
      simp [List.getD_eq_getElem?_getD, r.isLt]
    · have hjLt : j < s := lt_trans hj hg0Lt
      rw [wires_getD_gate_ofFn C x hjLt (hbackAll j hjLt)]
      rw [hbang j hjLt] at hop hin
      rw [hop, hin]
      simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
      rw [wires_getD_input C (List.ofFn x) (by simp [r.isLt])]
      simp [List.getD_eq_getElem?_getD, r.isLt]
  have hg0Bin : (C.gates[g0].op = GateOp.and ∨ C.gates[g0].op = GateOp.or) ∧
      ∃ u0 v0, u0 < n + g0 ∧ v0 < n + g0 ∧ u0 ≠ v0 ∧ C.gates[g0].inputs = [u0, v0] := by
    rcases hcanon g0 hg0Lt with ⟨hop, _⟩ | hbin
    · exact absurd hop hg0NotNeg
    · exact hbin
  rcases hg0Bin with ⟨hg0Op, u0, v0, hu0Lt, hv0Lt, hu0v0Ne, hg0Ins⟩
  rcases hwireLtG0 u0 hu0Lt with ⟨r1, fl1, hr1Desc⟩
  rcases hwireLtG0 v0 hv0Lt with ⟨r2, fl2, hr2Desc⟩
  have hr1r2Ne : r1 ≠ r2 := by
    intro heqR
    subst heqR
    by_cases hfl : fl1 = fl2
    · subst hfl
      rcases lt_or_gt_of_ne hu0v0Ne with huv | hvu
      · apply minimal_no_redundant_wire hn hpf hC (v0 - n) (by omega) u0 (by
          rcases hr2Desc with ⟨hf2, rfl⟩ | ⟨_, j2, _, hv0Eq, _, _⟩
          · rcases hr1Desc with ⟨_, rfl⟩ | ⟨hf1, _, _, _, _, _⟩
            · exact absurd rfl hu0v0Ne
            · rw [hf2] at hf1; cases hf1
          · omega)
        intro x
        have hv0N : n ≤ v0 := by
          rcases hr2Desc with ⟨hf2, rfl⟩ | ⟨_, j2, _, hv0Eq, _, _⟩
          · rcases hr1Desc with ⟨_, rfl⟩ | ⟨hf1, _, _, _, _, _⟩
            · exact absurd rfl hu0v0Ne
            · rw [hf2] at hf1; cases hf1
          · omega
        have heq1 := hwireLtG0_eval u0 r1 fl1 hr1Desc x
        have heq2 := hwireLtG0_eval v0 r1 fl1 hr2Desc x
        have : n + (v0 - n) = v0 := by omega
        rw [this, heq2, heq1]
      · apply minimal_no_redundant_wire hn hpf hC (u0 - n) (by omega) v0 (by
          rcases hr1Desc with ⟨hf1, rfl⟩ | ⟨_, j1, _, hu0Eq, _, _⟩
          · rcases hr2Desc with ⟨_, rfl⟩ | ⟨hf2, _, _, _, _, _⟩
            · exact absurd rfl hu0v0Ne
            · rw [hf1] at hf2; cases hf2
          · omega)
        intro x
        have hu0N : n ≤ u0 := by
          rcases hr1Desc with ⟨hf1, rfl⟩ | ⟨_, j1, _, hu0Eq, _, _⟩
          · rcases hr2Desc with ⟨_, rfl⟩ | ⟨hf2, _, _, _, _, _⟩
            · exact absurd rfl hu0v0Ne
            · rw [hf1] at hf2; cases hf2
          · omega
        have heq1 := hwireLtG0_eval u0 r1 fl1 hr1Desc x
        have heq2 := hwireLtG0_eval v0 r1 fl1 hr2Desc x
        have : n + (u0 - n) = u0 := by omega
        rw [this, heq1, heq2]
    · have hc : ∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + g0) false = c := by
        rcases hg0Op with hop | hop
        · refine ⟨false, fun x => ?_⟩
          rw [wires_getD_gate_ofFn C x hg0Lt (hbackAll g0 hg0Lt)]
          rw [hop, hg0Ins]
          simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq,
            hwireLtG0_eval u0 r1 fl1 hr1Desc x, hwireLtG0_eval v0 r1 fl2 hr2Desc x]
          cases x r1 <;> cases fl1 <;> cases fl2 <;> first | rfl | exact absurd rfl hfl
        · refine ⟨true, fun x => ?_⟩
          rw [wires_getD_gate_ofFn C x hg0Lt (hbackAll g0 hg0Lt)]
          rw [hop, hg0Ins]
          simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq,
            hwireLtG0_eval u0 r1 fl1 hr1Desc x, hwireLtG0_eval v0 r1 fl2 hr2Desc x]
          cases x r1 <;> cases fl1 <;> cases fl2 <;> first | rfl | exact absurd rfl hfl
      rcases hc with ⟨c, hc⟩
      exact minimal_no_const_gate hn hpf hC g0 hg0Lt c hc
  let i : Fin n := if r1 < r2 then r1 else r2
  let j : Fin n := if r1 < r2 then r2 else r1
  have hij : i < j := by
    simp only [i, j]
    rcases lt_or_gt_of_ne hr1r2Ne with hlt | hgt
    · simp [hlt]
    · simp [not_lt.mpr (le_of_lt hgt), hgt]
  have hr1ij : r1 = i ∨ r1 = j := by
    simp only [i, j]; split_ifs <;> simp
  have hr2ij : r2 = i ∨ r2 = j := by
    simp only [i, j]; split_ifs <;> simp
  let pf := pairFlags n i j C.gates
  have hpfLen : pf.length = n + s := pairFlags_len n i j C.gates
  have hpfIn : ∀ r < n, pf.getD r false = decide (r = i.val ∨ r = j.val) :=
    fun r hr => pairFlags_input n i j C.gates hr
  have hpfGate : ∀ g (hg : g < s), pf.getD (n + g) false =
      C.gates[g].inputs.all (fun u => pf.getD u false) :=
    fun g hg => pairFlags_gate n i j C.gates hg (hbackAll g hg)
  have hu0Pair : pf.getD u0 false = true := by
    rcases hr1Desc with ⟨_, rfl⟩ | ⟨_, j1, hj1, rfl, _, hin1⟩
    · rw [hpfIn r1.val r1.isLt]
      rcases hr1ij with h | h <;> simp [h]
    · have hj1Lt : j1 < s := lt_trans hj1 hg0Lt
      rw [hpfGate j1 hj1Lt]
      rw [hbang _ hj1Lt] at hin1
      rw [hin1]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [hpfIn r1.val r1.isLt]
      rcases hr1ij with h | h <;> simp [h]
  have hv0Pair : pf.getD v0 false = true := by
    rcases hr2Desc with ⟨_, rfl⟩ | ⟨_, j2, hj2, rfl, _, hin2⟩
    · rw [hpfIn r2.val r2.isLt]
      rcases hr2ij with h | h <;> simp [h]
    · have hj2Lt : j2 < s := lt_trans hj2 hg0Lt
      rw [hpfGate j2 hj2Lt]
      rw [hbang _ hj2Lt] at hin2
      rw [hin2]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [hpfIn r2.val r2.isLt]
      rcases hr2ij with h | h <;> simp [h]
  have hg0Pair : pf.getD (n + g0) false = true := by
    rw [hpfGate g0 hg0Lt, hg0Ins]
    simp only [List.all_cons, List.all_nil, Bool.and_true, hu0Pair, hv0Pair, Bool.and_self]
  let Sset : Finset Nat := (Finset.range s).filter (fun g => pf.getD (n + g) false = true)
  let Eset : Finset Nat := (Finset.range s).filter (fun g =>
    pf.getD (n + g) false = false ∧ (C.gates.getD g { op := .and, inputs := [] }).inputs.any (fun u => pf.getD u false))
  have hg0MemS : g0 ∈ Sset := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hg0Lt, hg0Pair⟩
  have hSpos : 1 ≤ Sset.card := Finset.one_le_card.mpr ⟨g0, hg0MemS⟩
  have hDisjSE : Disjoint Sset Eset := by
    rw [Finset.disjoint_left]
    intro g hgS hgE
    simp only [Sset, Eset, Finset.mem_filter] at hgS hgE
    rw [hgS.2] at hgE
    exact (by decide : true ≠ false) hgE.2.1
  have hE_struct : ∀ e ∈ Eset,
      ∃ (he : e < s), (C.gates[e].op = GateOp.and ∨ C.gates[e].op = GateOp.or) ∧
        ∃ p q, p < n + e ∧ q < n + e ∧
          pf.getD p false = true ∧ pf.getD q false = false ∧
          (C.gates[e].inputs = [p, q] ∨ C.gates[e].inputs = [q, p]) := by
    intro e heE
    simp only [Eset, Finset.mem_filter, Finset.mem_range] at heE
    rcases heE with ⟨heLt, hnotP, hany⟩
    have hgetE : C.gates.getD e { op := .and, inputs := [] } = C.gates[e] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem heLt]; rfl
    rw [hgetE] at hany
    rcases hcanon e heLt with ⟨_, u, hu, hin⟩ | ⟨hop, u, v, hu, hv, _, hin⟩
    · rw [hin] at hany
      simp only [List.any_cons, List.any_nil, Bool.or_false] at hany
      have hP : pf.getD (n + e) false = true := by
        rw [hpfGate e heLt, hin]
        simp only [List.all_cons, List.all_nil, Bool.and_true, hany]
      rw [hP] at hnotP
      exact absurd hnotP (by decide)
    · rw [hin] at hany
      simp only [List.any_cons, List.any_nil, Bool.or_false] at hany
      have hnotBoth : ¬ (pf.getD u false = true ∧ pf.getD v false = true) := by
        intro ⟨huP, hvP⟩
        have hP : pf.getD (n + e) false = true := by
          rw [hpfGate e heLt, hin]
          simp only [List.all_cons, List.all_nil, Bool.and_true, huP, hvP, Bool.and_self]
        rw [hP] at hnotP
        exact absurd hnotP (by decide)
      cases huP : pf.getD u false <;> cases hvP : pf.getD v false
      · rw [huP, hvP] at hany; cases hany
      · exact ⟨heLt, hop, v, u, hv, hu, hvP, huP, Or.inr hin⟩
      · exact ⟨heLt, hop, u, v, hu, hv, huP, hvP, Or.inl hin⟩
      · exact absurd ⟨huP, hvP⟩ hnotBoth
  let valP : Nat → Bool → Bool → Bool := fun w a b =>
    (C.wires (List.ofFn (Function.update (Function.update (fun _ => false) i a) j b))).getD w false
  have hSubRun : ∀ (a b : Bool),
      let r := simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates
      r.1.length = n + s ∧
      r.2.2.length = s ∧
      r.2.1.length = r.2.2.count true ∧
      (∀ k (hk : k < r.2.1.length), isCanonGate (n + k) r.2.1[k]) ∧
      (∀ x : Fin n → Bool, ∀ w < n + s,
        evalSym (Circuit.wires { gates := r.2.1, output := 0 } (List.ofFn x)) (r.1.getD w (.const false)) =
          (C.wires (List.ofFn (Function.update (Function.update x i a) j b))).getD w false) := by
    intro a b
    have hprops := simpRun_props n noOverride C.gates 0 (subEnv n i j a b) [] [] hfit
      (by intro k g1 hk; simp at hk) (subEnv_wf n i j a b) (by intro _ _ _ _ h; cases h) rfl
    rcases hprops with ⟨hlenEnv, hlenEm, hlenOut, hcanonOutOpt, _, _, _⟩
    have hcanonOut : ∀ k (hk : k < (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).2.1.length),
        isCanonGate (n + k) (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).2.1[k] :=
      fun k hk => hcanonOutOpt k _ (List.getElem?_eq_getElem hk)
    have hlenEnv' : (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.length = n + s := by
      simpa [subEnv, List.length_ofFn] using hlenEnv
    have hlenEm' : (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).2.2.length = s := by
      simpa using hlenEm
    refine ⟨hlenEnv', hlenEm', hlenOut, hcanonOut, ?_⟩
    intro x w hw
    have hs := simpRun_sound_skip n none noOverride C.gates 0 (subEnv n i j a b) [] []
      (List.ofFn (Function.update (Function.update x i a) j b)) (List.ofFn x) hfit
      (by simp [subEnv]) (by simp) (subEnv_wf n i j a b) (by intro _ _ _ _ h; cases h)
      (by intro idx hidx _; exact subEnv_eval n i j hij a b x idx (by simpa [subEnv] using hidx))
      (by intro _ _ _ _; simp)
      (by intro _ _ _ _ _ h; cases h)
    exact hs w (by omega) (by simp)
  have hSubConstP : ∀ (a b : Bool) (w : Nat), w < n + s → pf.getD w false = true →
      (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD w (.const false) =
        .const (valP w a b) := by
    intro a b w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw hpw
      rcases hSubRun a b with ⟨hlenEnv, _, _, _, hsound⟩
      set r := simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates
      have hvalEq : ∀ c : Bool, r.1.getD w (.const false) = .const c → c = valP w a b := by
        intro c hc
        have hs := hsound (fun _ => false) w hw
        rw [hc] at hs
        exact hs
      by_cases hwN : w < n
      · have hprops := simpRun_props n noOverride C.gates 0 (subEnv n i j a b) [] [] hfit
          (by intro k g1 hk; simp at hk) (subEnv_wf n i j a b) (by intro _ _ _ _ h; cases h) rfl
        have hkeep := hprops.2.2.2.2.2.1 w (by simp [subEnv, hwN])
        have hget : (subEnv n i j a b).getD w (.const false) =
            if (⟨w, hwN⟩ : Fin n) = i then .const a else if (⟨w, hwN⟩ : Fin n) = j then .const b else .wire w := by
          simp [subEnv, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hwN]
        rw [hpfIn w hwN] at hpw
        simp only [decide_eq_true_eq] at hpw
        have hconst : ∃ c, r.1.getD w (.const false) = .const c := by
          rcases hpw with heq | heq
          · have hfi : (⟨w, hwN⟩ : Fin n) = i := Fin.ext heq
            exact ⟨a, by rw [hkeep, hget, if_pos hfi]⟩
          · have hfj : (⟨w, hwN⟩ : Fin n) = j := Fin.ext heq
            have hne : (⟨w, hwN⟩ : Fin n) ≠ i := by rw [hfj]; exact ne_of_gt hij
            exact ⟨b, by rw [hkeep, hget, if_neg hne, if_pos hfj]⟩
        rcases hconst with ⟨c, hc⟩
        rw [hc, hvalEq c hc]
      · let g := w - n
        have hg : g < s := by omega
        have hwEq : w = n + g := by omega
        have hstep := simpRun_step_getD n noOverride C.gates 0 (subEnv n i j a b) [] [] g hg
        have hsubLen : (subEnv n i j a b).length = n := by simp [subEnv]
        simp only [noOverride, hsubLen, List.length_nil, Nat.zero_add] at hstep
        have hpreEq : ∀ u ∈ C.gates[g].inputs,
            (simpRun n noOverride 0 (subEnv n i j a b) [] [] (C.gates.take g)).1.getD u (.const false) =
              .const (valP u a b) := by
          intro u hu
          have huLt := hbackAll g hg u hu
          have huP : pf.getD u false = true := by
            rw [hwEq, hpfGate g hg] at hpw
            exact List.all_eq_true.mp hpw u hu
          have hpeq := simpRun_prefix_eq n noOverride C.gates (subEnv n i j a b) g hg u (by simp [subEnv]; omega)
          rw [← hpeq]
          exact ih u (by omega) (by omega) huP
        have hconst : ∃ c, r.1.getD w (.const false) = .const c := by
          rw [hwEq, hstep.1]
          rcases hcanon g hg with ⟨hop, u, hu, hin⟩ | ⟨hop, u, v, hu, hv, _, hin⟩
          · rw [hop, hin]
            simp only [List.map_cons, List.map_nil, hpreEq u (by simp [hin]), simpGate]
            exact ⟨!(valP u a b), rfl⟩
          · rcases hop with hop | hop
            · rw [hop, hin]
              simp only [List.map_cons, List.map_nil, hpreEq u (by simp [hin]), hpreEq v (by simp [hin])]
              cases valP u a b <;> cases valP v a b <;> exact ⟨_, rfl⟩
            · rw [hop, hin]
              simp only [List.map_cons, List.map_nil, hpreEq u (by simp [hin]), hpreEq v (by simp [hin])]
              cases valP u a b <;> cases valP v a b <;> exact ⟨_, rfl⟩
        rcases hconst with ⟨c, hc⟩
        rw [hc, hvalEq c hc]
  have hSubElimConstIn : ∀ (a b : Bool) (d : Nat) (hd : d < s),
      (∃ u ∈ C.gates[d].inputs,
        ((simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD u (.const false)).isConst = true) →
      (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).2.2.getD d false = false := by
    intro a b d hd ⟨u, huMem, huConst⟩
    have hstep := simpRun_step_getD n noOverride C.gates 0 (subEnv n i j a b) [] [] d hd
    have hsubLen : (subEnv n i j a b).length = n := by simp [subEnv]
    simp only [noOverride, hsubLen, List.length_nil, Nat.zero_add] at hstep
    rw [hstep.2]
    have hpre : ∀ v ∈ C.gates[d].inputs,
        (simpRun n noOverride 0 (subEnv n i j a b) [] [] (C.gates.take d)).1.getD v (.const false) =
          (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD v (.const false) := by
      intro v hv
      exact (simpRun_prefix_eq n noOverride C.gates (subEnv n i j a b) d hd v
        (by simp [subEnv]; exact hbackAll d hd v hv)).symm
    rcases hcanon d hd with ⟨hop, u1, _, hin⟩ | ⟨hop, u1, v1, _, _, _, hin⟩
    · rw [hin] at huMem
      simp only [List.mem_singleton] at huMem
      subst huMem
      rw [hop, hin]
      simp only [List.map_cons, List.map_nil, hpre u (by simp [hin])]
      cases hc : (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD u (.const false) with
      | const _ => simp [simpGate]
      | wire _ => rw [hc] at huConst; cases huConst
    · rw [hin] at huMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at huMem
      rcases hop with hop | hop <;> rw [hop, hin] <;>
        simp only [List.map_cons, List.map_nil, hpre u1 (by simp [hin]), hpre v1 (by simp [hin])]
      · rcases huMem with rfl | rfl
        · cases hc : (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD u (.const false) with
          | const b1 =>
            cases b1 <;>
              cases (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD v1 (.const false) <;>
              simp [simpGate]
          | wire _ => rw [hc] at huConst; cases huConst
        · cases hc : (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD u (.const false) with
          | const b1 =>
            cases (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD u1 (.const false) with
            | const b2 => cases b1 <;> cases b2 <;> simp [simpGate]
            | wire _ => cases b1 <;> simp [simpGate]
          | wire _ => rw [hc] at huConst; cases huConst
      · rcases huMem with rfl | rfl
        · cases hc : (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD u (.const false) with
          | const b1 =>
            cases b1 <;>
              cases (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD v1 (.const false) <;>
              simp [simpGate]
          | wire _ => rw [hc] at huConst; cases huConst
        · cases hc : (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD u (.const false) with
          | const b1 =>
            cases (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD u1 (.const false) with
            | const b2 => cases b1 <;> cases b2 <;> simp [simpGate]
            | wire _ => cases b1 <;> simp [simpGate]
          | wire _ => rw [hc] at huConst; cases huConst
  have hSubElimS : ∀ (a b : Bool) (g : Nat), g ∈ Sset →
      (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).2.2.getD g false = false := by
    intro a b g hgS
    simp only [Sset, Finset.mem_filter, Finset.mem_range] at hgS
    rcases hgS with ⟨hgLt, hgP⟩
    apply hSubElimConstIn a b g hgLt
    rcases hcanon g hgLt with ⟨_, u, hu, hin⟩ | ⟨_, u, v, hu, hv, _, hin⟩
    · refine ⟨u, by simp [hin], ?_⟩
      have huP : pf.getD u false = true := by
        rw [hpfGate g hgLt, hin] at hgP; simpa using hgP
      rw [hSubConstP a b u (by omega) huP]; rfl
    · refine ⟨u, by simp [hin], ?_⟩
      have huP : pf.getD u false = true := by
        rw [hpfGate g hgLt, hin] at hgP
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hgP
        exact hgP.1
      rw [hSubConstP a b u (by omega) huP]; rfl
  have hSubElimE : ∀ (a b : Bool) (e : Nat), e ∈ Eset →
      (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).2.2.getD e false = false := by
    intro a b e heE
    rcases hE_struct e heE with ⟨heLt, _, p, q, hpLt, _, hpP, _, hins⟩
    apply hSubElimConstIn a b e heLt
    refine ⟨p, by rcases hins with h1 | h1 <;> simp [h1], ?_⟩
    rw [hSubConstP a b p (by omega) hpP]; rfl
  have hSubConstCtrl : ∀ (a b : Bool) (e : Nat) (heE : e ∈ Eset) (heLt : e < s)
      (p : Nat) (hpMem : p ∈ C.gates[e].inputs) (hpP : pf.getD p false = true),
      valP p a b = ctrlVal C.gates[e].op →
      ((simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD (n + e) (.const false)).isConst = true := by
    intro a b e heE heLt p hpMem hpP hctrl
    have hstep := simpRun_step_getD n noOverride C.gates 0 (subEnv n i j a b) [] [] e heLt
    have hsubLen : (subEnv n i j a b).length = n := by simp [subEnv]
    simp only [noOverride, hsubLen, List.length_nil, Nat.zero_add] at hstep
    rw [hstep.1]
    have hpre : ∀ v ∈ C.gates[e].inputs,
        (simpRun n noOverride 0 (subEnv n i j a b) [] [] (C.gates.take e)).1.getD v (.const false) =
          (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD v (.const false) :=
      fun v hv => (simpRun_prefix_eq n noOverride C.gates (subEnv n i j a b) e heLt v
        (by simp [subEnv]; exact hbackAll e heLt v hv)).symm
    rcases hE_struct e heE with ⟨_, hop, p1, q1, hp1Lt, hq1Lt, hp1P, hq1P, hins⟩
    have hpEq : p = p1 := by
      rcases hins with h1 | h1 <;> rw [h1] at hpMem <;>
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hpMem <;>
        rcases hpMem with rfl | rfl
      · rfl
      · rw [hq1P] at hpP; exact absurd hpP (by decide)
      · rw [hq1P] at hpP; exact absurd hpP (by decide)
      · rfl
    subst hpEq
    rcases hop with hop | hop
    · rw [hop] at hctrl
      simp only [ctrlVal] at hctrl
      rcases hins with hins | hins <;> rw [hop, hins] <;>
        simp only [List.map_cons, List.map_nil, hpre p (by simp [hins]), hpre q1 (by simp [hins]),
          hSubConstP a b p (by omega) hp1P, hctrl]
      · simp [simpGate, Sym.isConst]
      · cases (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD q1 (.const false) with
        | const b2 => cases b2 <;> simp [simpGate, Sym.isConst]
        | wire _ => simp [simpGate, Sym.isConst]
    · rw [hop] at hctrl
      simp only [ctrlVal] at hctrl
      rcases hins with hins | hins <;> rw [hop, hins] <;>
        simp only [List.map_cons, List.map_nil, hpre p (by simp [hins]), hpre q1 (by simp [hins]),
          hSubConstP a b p (by omega) hp1P, hctrl]
      · simp [simpGate, Sym.isConst]
      · cases (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD q1 (.const false) with
        | const b2 => cases b2 <;> simp [simpGate, Sym.isConst]
        | wire _ => simp [simpGate, Sym.isConst]
  have hSubConstBothE : ∀ (a b : Bool) (d : Nat) (hdE : d ∈ Eset) (hdLt : d < s)
      (q : Nat) (hqMem : q ∈ C.gates[d].inputs) (hqNotP : pf.getD q false = false),
      ((simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD q (.const false)).isConst = true →
      ((simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD (n + d) (.const false)).isConst = true := by
    intro a b d hdE hdLt q hqMem hqNotP hqConst
    have hstep := simpRun_step_getD n noOverride C.gates 0 (subEnv n i j a b) [] [] d hdLt
    have hsubLen : (subEnv n i j a b).length = n := by simp [subEnv]
    simp only [noOverride, hsubLen, List.length_nil, Nat.zero_add] at hstep
    rw [hstep.1]
    have hpre : ∀ v ∈ C.gates[d].inputs,
        (simpRun n noOverride 0 (subEnv n i j a b) [] [] (C.gates.take d)).1.getD v (.const false) =
          (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD v (.const false) :=
      fun v hv => (simpRun_prefix_eq n noOverride C.gates (subEnv n i j a b) d hdLt v
        (by simp [subEnv]; exact hbackAll d hdLt v hv)).symm
    rcases hE_struct d hdE with ⟨_, hop, p1, q1, hp1Lt, _, hp1P, hq1P, hins⟩
    have hqEq : q = q1 := by
      rcases hins with h1 | h1 <;> rw [h1] at hqMem <;>
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hqMem <;>
        rcases hqMem with rfl | rfl
      · rw [hp1P] at hqNotP; exact absurd hqNotP (by decide)
      · rfl
      · rfl
      · rw [hp1P] at hqNotP; exact absurd hqNotP (by decide)
    subst hqEq
    cases hqSym : (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD q (.const false) with
    | wire _ => rw [hqSym] at hqConst; cases hqConst
    | const cq =>
      rcases hop with hop | hop <;> rcases hins with hins | hins <;> rw [hop, hins] <;>
        simp only [List.map_cons, List.map_nil, hpre p1 (by simp [hins]), hpre q (by simp [hins]),
          hSubConstP a b p1 (by omega) hp1P, hqSym] <;>
        cases valP p1 a b <;> cases cq <;> simp [simpGate, Sym.isConst]
  have hSubSizeOfElim : ∀ (a b : Bool) (A : Finset Nat),
      (∀ g ∈ A, g < s ∧ (simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).2.2.getD g false = false) →
      HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b))
        (max 1 (s - A.card)) := by
    intro a b A hA
    rcases hSubRun a b with ⟨hlenEnv, hlenEm, hlenOut, hcanonOut, hsound⟩
    set r := simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates
    cases houtS : r.1.getD C.output (.const false) with
    | const c =>
      have hfun : (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) =
          (fun _ => c) := by
        funext x
        rw [← heval (Function.update (Function.update x i a) j b)]
        have hs := hsound x C.output houtLt
        rw [houtS] at hs
        exact hs.symm
      rw [hfun]
      exact hasCircuitSize_mono (const_size_one n c) (le_max_left 1 _)
    | wire w =>
      have hcntFalse := card_filter_false_le_count r.2.2 A (by
        intro g hg
        rcases hA g hg with ⟨hlt, hval⟩
        exact ⟨by omega, hval⟩)
      have hcntSum := count_true_add_false r.2.2
      have hszLe : r.2.1.length ≤ s - A.card := by omega
      have hfitNew : FanInTwo { gates := r.2.1, output := w } := by
        intro g hg
        rcases List.mem_iff_getElem.mp hg with ⟨idx, hidx, rfl⟩
        exact isCanonGate_fanInTwo (hcanonOut idx hidx)
      refine ⟨{ gates := r.2.1, output := w }, hfitNew, le_trans hszLe (le_max_right 1 _), ?_⟩
      intro x
      dsimp only
      rw [← heval (Function.update (Function.update x i a) j b)]
      have hs := hsound x C.output houtLt
      rw [houtS] at hs
      exact hs
  have hValP_indep : ∀ (a b : Bool) (x : Fin n → Bool) (w : Nat), w < n + s → pf.getD w false = true →
      (C.wires (List.ofFn (Function.update (Function.update x i a) j b))).getD w false = valP w a b := by
    intro a b x w hw hpw
    rcases hSubRun a b with ⟨_, _, _, _, hsound⟩
    have hs := hsound x w hw
    rw [hSubConstP a b w hw hpw] at hs
    exact hs.symm
  have houtNotP : pf.getD C.output false = false := by
    by_contra hnotF
    have houtP : pf.getD C.output false = true := by
      cases hp : pf.getD C.output false
      · exact absurd hp hnotF
      · rfl
    have hexQ : ∃ q : Fin n, q ≠ i ∧ q ≠ j := by
      have hsub : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        have h1 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        have h2 : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
        omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hsub with ⟨q, _, hqNot⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqNot
      exact ⟨q, hqNot.1, hqNot.2⟩
    rcases hexQ with ⟨q, hqi, hqj⟩
    rcases pairFull_depends_on hn hpf q with ⟨x, hneq⟩
    apply hneq
    have hfix : ∀ (c : Bool),
        Function.update (Function.update (Function.update x q c) i (x i)) j (x j) =
          Function.update x q c := by
      intro c
      funext r
      by_cases hrj : r = j
      · subst hrj; simp [Ne.symm hqj]
      · by_cases hri : r = i
        · subst hri; simp [hrj, Ne.symm hqi]
        · simp [hrj, hri]
    rw [← heval (Function.update x q false), ← heval (Function.update x q true)]
    unfold Circuit.eval
    rw [← hfix false, ← hfix true]
    rw [hValP_indep (x i) (x j) (Function.update x q false) C.output houtLt houtP]
    rw [hValP_indep (x i) (x j) (Function.update x q true) C.output houtLt houtP]
  have hPhiInj : ∀ (a1 b1 a2 b2 : Bool),
      (∀ e ∈ Eset, ∀ p ∈ C.gates[e]!.inputs, pf.getD p false = true → valP p a1 b1 = valP p a2 b2) →
      a1 = a2 ∧ b1 = b2 := by
    intro a1 b1 a2 b2 hagree
    apply hpf i j hij a1 b1 a2 b2
    funext x
    rw [← heval (Function.update (Function.update x i a1) j b1),
      ← heval (Function.update (Function.update x i a2) j b2)]
    unfold Circuit.eval
    have hnonP : ∀ w, w < n + s → pf.getD w false = false →
        (C.wires (List.ofFn (Function.update (Function.update x i a1) j b1))).getD w false =
        (C.wires (List.ofFn (Function.update (Function.update x i a2) j b2))).getD w false := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hw hnotP
        by_cases hwN : w < n
        · rw [hpfIn w hwN] at hnotP
          simp only [decide_eq_false_iff_not, not_or] at hnotP
          rw [wires_getD_input C _ (by simp [hwN]), wires_getD_input C _ (by simp [hwN])]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hwN, dite_true, Option.getD_some]
          have hneI : (⟨w, hwN⟩ : Fin n) ≠ i := fun h => hnotP.1 (congrArg Fin.val h)
          have hneJ : (⟨w, hwN⟩ : Fin n) ≠ j := fun h => hnotP.2 (congrArg Fin.val h)
          simp [hneI, hneJ]
        · let g := w - n
          have hg : g < s := by omega
          have hwEq : w = n + g := by omega
          rw [hwEq, wires_getD_gate_ofFn C _ hg (hbackAll g hg),
            wires_getD_gate_ofFn C _ hg (hbackAll g hg)]
          congr 1
          apply List.map_congr_left
          intro u hu
          have huLt := hbackAll g hg u hu
          cases hup : pf.getD u false with
          | false => exact ih u (by omega) (by omega) hup
          | true =>
            have hgE : g ∈ Eset := by
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨hg, by rwa [← hwEq], ?_⟩
              have hgetG : C.gates.getD g { op := .and, inputs := [] } = C.gates[g] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]; rfl
              rw [hgetG]
              exact List.any_eq_true.mpr ⟨u, hu, hup⟩
            rw [hValP_indep a1 b1 x u (by omega) hup, hValP_indep a2 b2 x u (by omega) hup]
            apply hagree g hgE u
            · rw [hbang g hg]; exact hu
            · exact hup
    exact hnonP C.output houtLt houtNotP
  have hEge2 : 2 ≤ Eset.card := by
    by_contra hlt2
    have hle1 : Eset.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hEmpty : Eset = ∅ := Finset.card_eq_zero.mp h0
      have h := hPhiInj false false true false (by intro e he; rw [hEmpty] at he; cases he)
      exact Bool.false_ne_true h.1
    · rcases Finset.card_eq_one.mp h1 with ⟨e, heEq⟩
      rcases hE_struct e (by rw [heEq]; simp) with ⟨heLt, _, p, q, _, _, hpP, hqP, hins⟩
      have hpUniq : ∀ u ∈ C.gates[e]!.inputs, pf.getD u false = true → u = p := by
        intro u hu huP
        rw [hbang _ heLt] at hu
        rcases hins with h2 | h2 <;> rw [h2] at hu <;>
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu <;>
          rcases hu with rfl | rfl
        · rfl
        · rw [hqP] at huP; exact absurd huP (by decide)
        · rw [hqP] at huP; exact absurd huP (by decide)
        · rfl
      have hcol : ∃ a1 b1 a2 b2 : Bool, (a1 ≠ a2 ∨ b1 ≠ b2) ∧ valP p a1 b1 = valP p a2 b2 := by
        cases h1 : valP p false false <;> cases h2 : valP p false true <;> cases h3 : valP p true false
        · exact ⟨false, false, false, true, Or.inr (by decide), by rw [h1, h2]⟩
        · exact ⟨false, false, false, true, Or.inr (by decide), by rw [h1, h2]⟩
        · exact ⟨false, false, true, false, Or.inl (by decide), by rw [h1, h3]⟩
        · exact ⟨false, true, true, false, Or.inl (by decide), by rw [h2, h3]⟩
        · exact ⟨false, true, true, false, Or.inl (by decide), by rw [h2, h3]⟩
        · exact ⟨false, false, true, false, Or.inl (by decide), by rw [h1, h3]⟩
        · exact ⟨false, false, false, true, Or.inr (by decide), by rw [h1, h2]⟩
        · exact ⟨false, false, false, true, Or.inr (by decide), by rw [h1, h2]⟩
      rcases hcol with ⟨a1, b1, a2, b2, hne, heqP⟩
      have h := hPhiInj a1 b1 a2 b2 (by
        intro e1 he1 u hu huP
        rw [heEq, Finset.mem_singleton] at he1
        subst he1
        rw [hpUniq u hu huP]
        exact heqP)
      rcases hne with hne | hne
      · exact hne h.1
      · exact hne h.2
  have hE2_no_unbal : Eset.card = 2 →
      ∀ e1 ∈ Eset, ∀ p1 ∈ C.gates[e1]!.inputs, pf.getD p1 false = true →
      ¬ (∃ c : Bool, ((Finset.univ : Finset (Bool × Bool)).filter (fun p => valP p1 p.1 p.2 = c)).card ≥ 3) := by
    intro hE2 e1 he1 p1 hp1 hp1P hunbal
    rcases Finset.card_eq_two.mp hE2 with ⟨x1, x2, hne12, hEeq⟩
    have hexOther : ∃ e2 ∈ Eset, e2 ≠ e1 ∧ Eset = {e1, e2} := by
      have hmem : e1 ∈ ({x1, x2} : Finset Nat) := by rw [← hEeq]; exact he1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨x2, by rw [hEeq]; simp, Ne.symm hne12, hEeq⟩
      · exact ⟨x1, by rw [hEeq]; simp, hne12, by rw [hEeq, Finset.pair_comm]⟩
    rcases hexOther with ⟨e2, he2, _, hEpair⟩
    rcases hE_struct e1 he1 with ⟨he1Lt, _, p1', q1', _, _, hp1'P, hq1'P, hins1⟩
    rcases hE_struct e2 he2 with ⟨he2Lt, _, p2, q2, _, _, hp2P, hq2P, hins2⟩
    have hp1Eq : p1 = p1' := by
      rw [hbang _ he1Lt] at hp1
      rcases hins1 with h | h <;> rw [h] at hp1 <;>
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp1 <;>
        rcases hp1 with rfl | rfl
      · rfl
      · rw [hq1'P] at hp1P; exact absurd hp1P (by decide)
      · rw [hq1'P] at hp1P; exact absurd hp1P (by decide)
      · rfl
    subst hp1Eq
    rcases unbalanced_no_inj_two (valP p1) (valP p2) hunbal with ⟨a1, b1, a2, b2, hne, heq1, heq2⟩
    have h := hPhiInj a1 b1 a2 b2 (by
      intro e he u hu huP
      rw [hEpair, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · rw [hbang _ he1Lt] at hu
        have huEq : u = p1 := by
          rcases hins1 with h | h <;> rw [h] at hu <;>
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu <;>
            rcases hu with rfl | rfl
          · rfl
          · rw [hq1'P] at huP; exact absurd huP (by decide)
          · rw [hq1'P] at huP; exact absurd huP (by decide)
          · rfl
        rw [huEq]; exact heq1
      · rw [hbang _ he2Lt] at hu
        have huEq : u = p2 := by
          rcases hins2 with h | h <;> rw [h] at hu <;>
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu <;>
            rcases hu with rfl | rfl
          · rfl
          · rw [hq2P] at huP; exact absurd huP (by decide)
          · rw [hq2P] at huP; exact absurd huP (by decide)
          · rfl
        rw [huEq]; exact heq2)
    rcases hne with hne | hne
    · exact hne h.1
    · exact hne h.2
  have hg0_unbal : ∃ c : Bool,
      ((Finset.univ : Finset (Bool × Bool)).filter (fun p => valP (n + g0) p.1 p.2 = c)).card ≥ 3 := by
    have hvalG0 : ∀ a b : Bool,
        valP (n + g0) a b = C.gates[g0].op.eval
          [xor ((Function.update (Function.update (fun _ => false) i a) j b) r1) fl1,
           xor ((Function.update (Function.update (fun _ => false) i a) j b) r2) fl2] := by
      intro a b
      dsimp only [valP]
      rw [wires_getD_gate_ofFn C _ hg0Lt (hbackAll g0 hg0Lt)]
      rw [hg0Ins]
      simp only [List.map_cons, List.map_nil, hwireLtG0_eval u0 r1 fl1 hr1Desc, hwireLtG0_eval v0 r2 fl2 hr2Desc]
    have hneIJ : i ≠ j := ne_of_lt hij
    by_cases hr12 : r1 < r2
    · have hiEq : i = r1 := by simp [i, hr12]
      have hjEq : j = r2 := by simp [j, hr12]
      have hsimpl : ∀ a b : Bool, valP (n + g0) a b = C.gates[g0].op.eval [xor a fl1, xor b fl2] := by
        intro a b
        rw [hvalG0, ← hiEq, ← hjEq, Function.update_of_ne hneIJ, Function.update_self, Function.update_self]
      have h := pairOp_unbalanced C.gates[g0].op hg0Op fl1 fl2
      simpa only [hsimpl] using h
    · have hgt : r2 < r1 := lt_of_le_of_ne (not_lt.mp hr12) (Ne.symm hr1r2Ne)
      have hiEq : i = r2 := by simp [i, hr12]
      have hjEq : j = r1 := by simp [j, hr12]
      have hsimpl : ∀ a b : Bool, valP (n + g0) a b = C.gates[g0].op.eval [xor b fl1, xor a fl2] := by
        intro a b
        rw [hvalG0, ← hiEq, ← hjEq, Function.update_of_ne hneIJ, Function.update_self, Function.update_self]
      have h := pairOp_unbalanced_swap C.gates[g0].op hg0Op fl1 fl2
      simpa only [hsimpl] using h
  have hGateUsedOutS : ∀ g ∈ Sset, (∀ g2 ∈ Sset, (n + g) ∉ C.gates[g2]!.inputs) →
      ∃ e ∈ Eset, (n + g) ∈ C.gates[e]!.inputs := by
    intro g hgS hnoS
    have hgLt : g < s := (Finset.mem_range.mp (Finset.mem_filter.mp hgS).1)
    have hgP : pf.getD (n + g) false = true := (Finset.mem_filter.mp hgS).2
    rcases minimal_every_gate_used hn hpf hC g hgLt with houtEq | ⟨d, hdLt, _, hdIn⟩
    · rw [houtEq, hgP] at houtNotP
      exact absurd houtNotP (by decide)
    · cases hdP : pf.getD (n + d) false with
      | true =>
        have hdS : d ∈ Sset := by
          rw [Finset.mem_filter, Finset.mem_range]; exact ⟨hdLt, hdP⟩
        exact absurd (by rw [hbang d hdLt]; exact hdIn) (hnoS d hdS)
      | false =>
        have hdE : d ∈ Eset := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨hdLt, hdP, ?_⟩
          have hgetD : C.gates.getD d { op := .and, inputs := [] } = C.gates[d] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdLt]; rfl
          rw [hgetD]
          exact List.any_eq_true.mpr ⟨n + g, hdIn, hgP⟩
        exact ⟨d, hdE, by rw [hbang d hdLt]; exact hdIn⟩
  have hNot_S1_E2 : ¬ (Sset.card = 1 ∧ Eset.card = 2) := by
    intro ⟨hS1, hE2⟩
    have hSeq : Sset = {g0} := by
      rcases Finset.card_eq_one.mp hS1 with ⟨x, hx⟩
      have : g0 = x := Finset.mem_singleton.mp (by rw [← hx]; exact hg0MemS)
      rw [hx, this]
    have hnoS : ∀ g2 ∈ Sset, (n + g0) ∉ C.gates[g2]!.inputs := by
      intro g2 hg2
      rw [hSeq, Finset.mem_singleton] at hg2
      subst hg2
      intro hmem
      rw [hbang _ hg0Lt] at hmem
      have hlt := hbackAll g0 hg0Lt (n + g0) hmem
      omega
    rcases hGateUsedOutS g0 hg0MemS hnoS with ⟨e, heE, heIn⟩
    exact hE2_no_unbal hE2 e heE (n + g0) heIn hg0Pair hg0_unbal
  have hNot_S2_E2 : ¬ (Sset.card = 2 ∧ Eset.card = 2) := by
    intro ⟨hS2, hE2⟩
    rcases Finset.card_eq_two.mp hS2 with ⟨x1, x2, hne12, hSeq2⟩
    have hexG1 : ∃ g1 ∈ Sset, g1 ≠ g0 ∧ Sset = {g0, g1} := by
      have hm : g0 ∈ ({x1, x2} : Finset Nat) := by rw [← hSeq2]; exact hg0MemS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ⟨x2, by rw [hSeq2]; simp, Ne.symm hne12, hSeq2⟩
      · exact ⟨x1, by rw [hSeq2]; simp, hne12, by rw [hSeq2, Finset.pair_comm]⟩
    rcases hexG1 with ⟨g1, hg1S, hg1Ne, hSpair⟩
    have hg1Lt : g1 < s := Finset.mem_range.mp (Finset.mem_filter.mp hg1S).1
    have hg1P : pf.getD (n + g1) false = true := (Finset.mem_filter.mp hg1S).2
    rcases lt_or_gt_of_ne hg1Ne with hlt | hgt
    · have hnoS : ∀ g2 ∈ Sset, (n + g0) ∉ C.gates[g2]!.inputs := by
        intro g2 hg2 hmem
        rw [hSpair, Finset.mem_insert, Finset.mem_singleton] at hg2
        rcases hg2 with h2 | h2
        · rw [h2, hbang _ hg0Lt] at hmem
          have := hbackAll g0 hg0Lt (n + g0) hmem; omega
        · rw [h2, hbang _ hg1Lt] at hmem
          have := hbackAll g1 hg1Lt (n + g0) hmem; omega
      rcases hGateUsedOutS g0 hg0MemS hnoS with ⟨e, heE, heIn⟩
      exact hE2_no_unbal hE2 e heE (n + g0) heIn hg0Pair hg0_unbal
    · have hnoSg1 : ∀ g2 ∈ Sset, (n + g1) ∉ C.gates[g2]!.inputs := by
        intro g2 hg2 hmem
        rw [hSpair, Finset.mem_insert, Finset.mem_singleton] at hg2
        rcases hg2 with h2 | h2
        · rw [h2, hbang _ hg0Lt] at hmem
          have := hbackAll g0 hg0Lt (n + g1) hmem; omega
        · rw [h2, hbang _ hg1Lt] at hmem
          have := hbackAll g1 hg1Lt (n + g1) hmem; omega
      rcases hGateUsedOutS g1 hg1S hnoSg1 with ⟨e1, he1E, he1In⟩
      have hpairLtG1 : ∀ u, u < n + g1 → pf.getD u false = true →
          u = i.val ∨ u = j.val ∨ u = n + g0 := by
        intro u huLt huP
        by_cases huN : u < n
        · rw [hpfIn u huN] at huP
          simp only [decide_eq_true_eq] at huP
          rcases huP with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · let g2 := u - n
          have hg2Lt : g2 < s := by omega
          have hg2S : g2 ∈ Sset := by
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨hg2Lt, (congrArg (fun t => pf.getD t false) (by omega : n + g2 = u)).trans huP⟩
          rw [hSpair, Finset.mem_insert, Finset.mem_singleton] at hg2S
          rcases hg2S with h | h
          · exact Or.inr (Or.inr (by omega))
          · omega
      have hg0Raw : (u0 = i.val ∧ v0 = j.val) ∨ (u0 = j.val ∧ v0 = i.val) := by
        have hnoPbelow : ∀ w, w < n + g0 → pf.getD w false = true → w = i.val ∨ w = j.val := by
          intro w hwLt hwP
          rcases hpairLtG1 w (by omega) hwP with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · omega
        rcases hnoPbelow u0 hu0Lt hu0Pair with hu0Eq | hu0Eq <;>
          rcases hnoPbelow v0 hv0Lt hv0Pair with hv0Eq | hv0Eq
        · exact absurd (by rw [hu0Eq, hv0Eq]) hu0v0Ne
        · exact Or.inl ⟨hu0Eq, hv0Eq⟩
        · exact Or.inr ⟨hu0Eq, hv0Eq⟩
        · exact absurd (by rw [hu0Eq, hv0Eq]) hu0v0Ne
      have hg0ValX : ∀ x : Fin n → Bool,
          (C.wires (List.ofFn x)).getD (n + g0) false =
            C.gates[g0].op.eval [x i, x j] := by
        intro x
        rw [wires_getD_gate_ofFn C x hg0Lt (hbackAll g0 hg0Lt)]
        rw [hg0Ins]
        simp only [List.map_cons, List.map_nil]
        rcases hg0Raw with ⟨hu0Eq, hv0Eq⟩ | ⟨hu0Eq, hv0Eq⟩
        · rw [hu0Eq, hv0Eq, wires_getD_input C _ (by simp [i.isLt]), wires_getD_input C _ (by simp [j.isLt])]
          simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt]
        · rw [hu0Eq, hv0Eq, wires_getD_input C _ (by simp [i.isLt]), wires_getD_input C _ (by simp [j.isLt])]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt, dite_true, Option.getD_some]
          rcases hg0Op with hop | hop <;> rw [hop] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
      have hneIJ : i ≠ j := ne_of_lt hij
      rcases hcanon g1 hg1Lt with ⟨hop1, u1, hu1Lt, hin1⟩ | ⟨hop1, u1, v1, hu1Lt, hv1Lt, huv1Ne, hin1⟩
      · have hu1P : pf.getD u1 false = true := by
          rw [hpfGate g1 hg1Lt, hin1] at hg1P; simpa using hg1P
        rcases hpairLtG1 u1 hu1Lt hu1P with hu1Eq | hu1Eq | hu1Eq
        · have hnoSg0 : ∀ g2 ∈ Sset, (n + g0) ∉ C.gates[g2]!.inputs := by
            intro g2 hg2 hmem
            rw [hSpair, Finset.mem_insert, Finset.mem_singleton] at hg2
            rcases hg2 with rfl | rfl
            · rw [hbang _ hg0Lt] at hmem
              have := hbackAll g0 hg0Lt (n + g0) hmem; omega
            · rw [hbang _ hg1Lt] at hmem
              rw [hin1, hu1Eq] at hmem
              simp only [List.mem_singleton] at hmem
              have := i.isLt; omega
          rcases hGateUsedOutS g0 hg0MemS hnoSg0 with ⟨e0, he0E, he0In⟩
          exact hE2_no_unbal hE2 e0 he0E (n + g0) he0In hg0Pair hg0_unbal
        · have hnoSg0 : ∀ g2 ∈ Sset, (n + g0) ∉ C.gates[g2]!.inputs := by
            intro g2 hg2 hmem
            rw [hSpair, Finset.mem_insert, Finset.mem_singleton] at hg2
            rcases hg2 with rfl | rfl
            · rw [hbang _ hg0Lt] at hmem
              have := hbackAll g0 hg0Lt (n + g0) hmem; omega
            · rw [hbang _ hg1Lt] at hmem
              rw [hin1, hu1Eq] at hmem
              simp only [List.mem_singleton] at hmem
              have := j.isLt; omega
          rcases hGateUsedOutS g0 hg0MemS hnoSg0 with ⟨e0, he0E, he0In⟩
          exact hE2_no_unbal hE2 e0 he0E (n + g0) he0In hg0Pair hg0_unbal
        · have hg1Val : ∀ a b : Bool, valP (n + g1) a b = !(valP (n + g0) a b) := by
            intro a b
            dsimp only [valP]
            rw [wires_getD_gate_ofFn C _ hg1Lt (hbackAll g1 hg1Lt)]
            rw [hop1, hin1, hu1Eq]
            simp [GateOp.eval]
          have hg1Unbal : ∃ c : Bool,
              ((Finset.univ : Finset (Bool × Bool)).filter (fun p => valP (n + g1) p.1 p.2 = c)).card ≥ 3 := by
            rcases not_unbalanced (valP (n + g0)) hg0_unbal with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hfc : (Finset.univ : Finset (Bool × Bool)).filter (fun p => valP (n + g1) p.1 p.2 = c) =
                (Finset.univ : Finset (Bool × Bool)).filter (fun p => !(valP (n + g0) p.1 p.2) = c) := by
              apply Finset.filter_congr
              intro p _
              rw [hg1Val p.1 p.2]
              cases valP (n + g0) p.1 p.2 <;> cases c <;> decide
            rw [hfc]
            exact hc
          exact hE2_no_unbal hE2 e1 he1E (n + g1) he1In hg1P hg1Unbal
      · have hu1P : pf.getD u1 false = true := by
          rw [hpfGate g1 hg1Lt, hin1] at hg1P
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg1P
          exact hg1P.1
        have hv1P : pf.getD v1 false = true := by
          rw [hpfGate g1 hg1Lt, hin1] at hg1P
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hg1P
          exact hg1P.2
        have hwireValX : ∀ w, (w = i.val ∨ w = j.val ∨ w = n + g0) → ∀ x : Fin n → Bool,
            (C.wires (List.ofFn x)).getD w false =
              if w = i.val then x i else if w = j.val then x j else C.gates[g0].op.eval [x i, x j] := by
          intro w hw x
          rcases hw with rfl | rfl | rfl
          · rw [wires_getD_input C _ (by simp [i.isLt])]
            simp [List.getD_eq_getElem?_getD, i.isLt]
          · rw [wires_getD_input C _ (by simp [j.isLt])]
            have hne : j.val ≠ i.val := fun h => hneIJ (Fin.ext h.symm)
            simp [hne, List.getD_eq_getElem?_getD, j.isLt]
          · have h1 : n + g0 ≠ i.val := by have := i.isLt; omega
            have h2 : n + g0 ≠ j.val := by have := j.isLt; omega
            rw [hg0ValX x]
            simp only [h1, h2, ite_false]
        have hu1C := hpairLtG1 u1 hu1Lt hu1P
        have hv1C := hpairLtG1 v1 hv1Lt hv1P
        have hneJI : j.val ≠ i.val := fun h => hneIJ (Fin.ext h.symm)
        have hg1Case : (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + g1) false = (C.wires (List.ofFn x)).getD i.val false) ∨
            (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + g1) false = (C.wires (List.ofFn x)).getD j.val false) ∨
            (∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + g1) false = (C.wires (List.ofFn x)).getD (n + g0) false) ∨
            (∃ c : Bool, ((Finset.univ : Finset (Bool × Bool)).filter (fun p => valP (n + g1) p.1 p.2 = c)).card ≥ 3) := by
          have hg1X : ∀ x : Fin n → Bool, (C.wires (List.ofFn x)).getD (n + g1) false =
              C.gates[g1].op.eval [(C.wires (List.ofFn x)).getD u1 false, (C.wires (List.ofFn x)).getD v1 false] := by
            intro x
            rw [wires_getD_gate_ofFn C x hg1Lt (hbackAll g1 hg1Lt), hin1]
            simp
          rcases hu1C with rfl | rfl | rfl <;> rcases hv1C with rfl | rfl | rfl
          · exact absurd rfl huv1Ne
          · refine Or.inr (Or.inr (Or.inr ?_))
            have hval : ∀ a b : Bool, valP (n + g1) a b = C.gates[g1].op.eval [a, b] := by
              intro a b
              dsimp only [valP]
              rw [hg1X, hwireValX i.val (Or.inl rfl), hwireValX j.val (Or.inr (Or.inl rfl))]
              simp only [hneJI, ite_true, ite_false, Function.update_of_ne hneIJ, Function.update_self]
            rcases pairOp_unbalanced C.gates[g1].op hop1 false false with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hfc : (Finset.univ : Finset (Bool × Bool)).filter (fun p => valP (n + g1) p.1 p.2 = c) =
                (Finset.univ : Finset (Bool × Bool)).filter (fun p => C.gates[g1].op.eval [xor p.1 false, xor p.2 false] = c) := by
              apply Finset.filter_congr; intro p _; rw [hval, Bool.xor_false, Bool.xor_false]
            rw [hfc]; exact hc
          · rcases hg0Op with h0 | h0 <;> rcases hop1 with h1 | h1
            · refine Or.inr (Or.inr (Or.inl fun x => ?_))
              rw [hg1X, hwireValX i.val (Or.inl rfl), hg0ValX, h0, h1]
              simp only [ite_true, GateOp.eval, List.all_cons, List.all_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inl fun x => ?_
              rw [hg1X, hwireValX i.val (Or.inl rfl), hg0ValX, h0, h1]
              simp only [ite_true, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inl fun x => ?_
              rw [hg1X, hwireValX i.val (Or.inl rfl), hg0ValX, h0, h1]
              simp only [ite_true, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inr (Or.inr (Or.inl fun x => ?_))
              rw [hg1X, hwireValX i.val (Or.inl rfl), hg0ValX, h0, h1]
              simp only [ite_true, GateOp.eval, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
          · refine Or.inr (Or.inr (Or.inr ?_))
            have hval : ∀ a b : Bool, valP (n + g1) a b = C.gates[g1].op.eval [b, a] := by
              intro a b
              dsimp only [valP]
              rw [hg1X, hwireValX i.val (Or.inl rfl), hwireValX j.val (Or.inr (Or.inl rfl))]
              simp only [hneJI, ite_true, ite_false, Function.update_of_ne hneIJ, Function.update_self]
            rcases pairOp_unbalanced_swap C.gates[g1].op hop1 false false with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hfc : (Finset.univ : Finset (Bool × Bool)).filter (fun p => valP (n + g1) p.1 p.2 = c) =
                (Finset.univ : Finset (Bool × Bool)).filter (fun p => C.gates[g1].op.eval [xor p.2 false, xor p.1 false] = c) := by
              apply Finset.filter_congr; intro p _; rw [hval, Bool.xor_false, Bool.xor_false]
            rw [hfc]; exact hc
          · exact absurd rfl huv1Ne
          · rcases hg0Op with h0 | h0 <;> rcases hop1 with h1 | h1
            · refine Or.inr (Or.inr (Or.inl fun x => ?_))
              rw [hg1X, hwireValX j.val (Or.inr (Or.inl rfl)), hg0ValX, h0, h1]
              simp only [hneJI, ite_true, ite_false, GateOp.eval, List.all_cons, List.all_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inr (Or.inl fun x => ?_)
              rw [hg1X, hwireValX j.val (Or.inr (Or.inl rfl)), hg0ValX, h0, h1]
              simp only [hneJI, ite_true, ite_false, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inr (Or.inl fun x => ?_)
              rw [hg1X, hwireValX j.val (Or.inr (Or.inl rfl)), hg0ValX, h0, h1]
              simp only [hneJI, ite_true, ite_false, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inr (Or.inr (Or.inl fun x => ?_))
              rw [hg1X, hwireValX j.val (Or.inr (Or.inl rfl)), hg0ValX, h0, h1]
              simp only [hneJI, ite_true, ite_false, GateOp.eval, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
          · rcases hg0Op with h0 | h0 <;> rcases hop1 with h1 | h1
            · refine Or.inr (Or.inr (Or.inl fun x => ?_))
              rw [hg1X, hwireValX i.val (Or.inl rfl), hg0ValX, h0, h1]
              simp only [ite_true, GateOp.eval, List.all_cons, List.all_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inl fun x => ?_
              rw [hg1X, hwireValX i.val (Or.inl rfl), hg0ValX, h0, h1]
              simp only [ite_true, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inl fun x => ?_
              rw [hg1X, hwireValX i.val (Or.inl rfl), hg0ValX, h0, h1]
              simp only [ite_true, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inr (Or.inr (Or.inl fun x => ?_))
              rw [hg1X, hwireValX i.val (Or.inl rfl), hg0ValX, h0, h1]
              simp only [ite_true, GateOp.eval, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
          · rcases hg0Op with h0 | h0 <;> rcases hop1 with h1 | h1
            · refine Or.inr (Or.inr (Or.inl fun x => ?_))
              rw [hg1X, hwireValX j.val (Or.inr (Or.inl rfl)), hg0ValX, h0, h1]
              simp only [hneJI, ite_true, ite_false, GateOp.eval, List.all_cons, List.all_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inr (Or.inl fun x => ?_)
              rw [hg1X, hwireValX j.val (Or.inr (Or.inl rfl)), hg0ValX, h0, h1]
              simp only [hneJI, ite_true, ite_false, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inr (Or.inl fun x => ?_)
              rw [hg1X, hwireValX j.val (Or.inr (Or.inl rfl)), hg0ValX, h0, h1]
              simp only [hneJI, ite_true, ite_false, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
            · refine Or.inr (Or.inr (Or.inl fun x => ?_))
              rw [hg1X, hwireValX j.val (Or.inr (Or.inl rfl)), hg0ValX, h0, h1]
              simp only [hneJI, ite_true, ite_false, GateOp.eval, List.any_cons, List.any_nil, id_eq]
              cases x i <;> cases x j <;> rfl
          · exact absurd rfl huv1Ne
        rcases hg1Case with hEqI | hEqJ | hEqG0 | hUnbal
        · exact minimal_no_redundant_wire hn hpf hC g1 hg1Lt i.val (by have := i.isLt; omega) hEqI
        · exact minimal_no_redundant_wire hn hpf hC g1 hg1Lt j.val (by have := j.isLt; omega) hEqJ
        · exact minimal_no_redundant_wire hn hpf hC g1 hg1Lt (n + g0) (by omega) hEqG0
        · exact hE2_no_unbal hE2 e1 he1E (n + g1) he1In hg1P hUnbal
  have hExtraDrop : ∀ (a b : Bool) (m : Nat), 1 ≤ m →
      s ≤ m + (Sset ∪ Eset).card + 1 →
      (Eset.filter (fun e =>
        ((simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD
          (n + e) (.const false)).isConst = true)).Nonempty →
      HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) m := by
    intro a b m hm hbudget hSome
    set r := simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates
    let Econst := Eset.filter (fun e => (r.1.getD (n + e) (.const false)).isConst = true)
    have hEconstNE : Econst.Nonempty := hSome
    let eMax := Econst.max' hEconstNE
    have heMaxMem : eMax ∈ Econst := Finset.max'_mem Econst hEconstNE
    have heMaxE : eMax ∈ Eset := (Finset.mem_filter.mp heMaxMem).1
    have heMaxConst : (r.1.getD (n + eMax) (.const false)).isConst = true :=
      (Finset.mem_filter.mp heMaxMem).2
    have heMaxLt : eMax < s := Finset.mem_range.mp (Finset.mem_filter.mp heMaxE).1
    have heMaxNotP : pf.getD (n + eMax) false = false := (Finset.mem_filter.mp heMaxE).2.1
    rcases minimal_every_gate_used hn hpf hC eMax heMaxLt with houtEq | ⟨d, hdLt, heMaxLtD, hdIn⟩
    · rcases hSubRun a b with ⟨_, _, _, _, hsound⟩
      cases hsym : r.1.getD C.output (.const false) with
      | wire _ =>
        have h1 := heMaxConst
        rw [← houtEq, hsym] at h1
        cases h1
      | const c =>
        have hfun : (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) =
            (fun _ => c) := by
          funext x
          rw [← heval (Function.update (Function.update x i a) j b)]
          have hs := hsound x C.output houtLt
          rw [hsym] at hs
          exact hs.symm
        rw [hfun]
        exact hasCircuitSize_mono (const_size_one n c) hm
    · have hdNotS : d ∉ Sset := by
        intro hdS
        have hdP : pf.getD (n + d) false = true := (Finset.mem_filter.mp hdS).2
        rw [hpfGate d hdLt] at hdP
        have h1 := List.all_eq_true.mp hdP (n + eMax) hdIn
        rw [heMaxNotP] at h1
        exact Bool.false_ne_true h1
      have hdNotE : d ∉ Eset := by
        intro hdE
        have hdConst := hSubConstBothE a b d hdE hdLt (n + eMax) hdIn heMaxNotP heMaxConst
        have hdEC : d ∈ Econst := Finset.mem_filter.mpr ⟨hdE, hdConst⟩
        have hle := Finset.le_max' Econst d hdEC
        omega
      have hdNotSE : d ∉ Sset ∪ Eset := by
        simp [Finset.mem_union, hdNotS, hdNotE]
      have hdElim : r.2.2.getD d false = false :=
        hSubElimConstIn a b d hdLt ⟨n + eMax, hdIn, heMaxConst⟩
      have hcard : (insert d (Sset ∪ Eset)).card = (Sset ∪ Eset).card + 1 :=
        Finset.card_insert_of_notMem hdNotSE
      have h := hSubSizeOfElim a b (insert d (Sset ∪ Eset)) (by
        intro g hg
        rw [Finset.mem_insert, Finset.mem_union] at hg
        rcases hg with rfl | hgS | hgE
        · exact ⟨hdLt, hdElim⟩
        · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hgS).1, hSubElimS a b g hgS⟩
        · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hgE).1, hSubElimE a b g hgE⟩)
      exact hasCircuitSize_mono h (by omega)
  have hFiveGateCorner : (Sset ∪ Eset).card = 5 →
      ∃ a b : Bool,
        HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) k := by
    intro hSEeq5
    have hSome : ∃ a b : Bool, (Eset.filter (fun e =>
        ((simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD
          (n + e) (.const false)).isConst = true)).Nonempty := by
      by_contra hNone
      have hNotCtrl (v c : Bool) (hne : v ≠ c) : v = !c := by
        cases v <;> cases c <;> simp at hne ⊢
      have hAgree := hPhiInj false false true false (by
        intro e he p hp hpP
        have heLt : e < s := Finset.mem_range.mp (Finset.mem_filter.mp he).1
        rw [hbang e heLt] at hp
        have hAvoid : ∀ a b : Bool, valP p a b ≠ ctrlVal C.gates[e].op := by
          intro a b heq
          apply hNone
          exact ⟨a, b, e, Finset.mem_filter.mpr
            ⟨he, hSubConstCtrl a b e he heLt p hp hpP heq⟩⟩
        exact (hNotCtrl _ _ (hAvoid false false)).trans (hNotCtrl _ _ (hAvoid true false)).symm)
      exact Bool.false_ne_true hAgree.1
    rcases hSome with ⟨a, b, hExit⟩
    have hs : s ≤ k + 6 := hCszLe
    exact ⟨a, b, hExtraDrop a b k hk1 (by omega) hExit⟩
  have hTwoExposedDrop : ∀ (a b : Bool) (m e₁ e₂ : Nat),
      let r := simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates
      let IsConst := fun w : Nat => (r.1.getD w (.const false)).isConst = true
      let Exposed := fun e : Nat => C.output = n + e ∨
        ∃ (d : Nat) (hd : d < s), d ∉ Eset ∧ n + e ∈ C.gates[d].inputs
      1 ≤ m → s ≤ m + (Sset ∪ Eset).card + 2 → e₁ ≠ e₂ →
      e₁ ∈ Eset → e₂ ∈ Eset → IsConst (n + e₁) → IsConst (n + e₂) →
      Exposed e₁ → Exposed e₂ →
      HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) m := by
    intro a b m e₁ e₂ r IsConst Exposed hm hbudget hne he₁ he₂ hc₁ hc₂ hEx₁ hEx₂
    have hOutput (hc : IsConst C.output) :
        HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) m := by
      rcases hSubRun a b with ⟨_, _, _, _, hsound⟩
      change (r.1.getD C.output (.const false)).isConst = true at hc
      cases hsym : r.1.getD C.output (.const false) with
      | wire _ => rw [hsym] at hc; cases hc
      | const c =>
        have hfun : (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) =
            (fun _ => c) := by
          funext x
          rw [← heval (Function.update (Function.update x i a) j b)]
          have hs := hsound x C.output houtLt
          rw [hsym] at hs
          exact hs.symm
        rw [hfun]
        exact hasCircuitSize_mono (const_size_one n c) hm
    have hNotS (d : Nat) (hd : d < s) (w : Nat) (hw : w ∈ C.gates[d].inputs)
        (hwp : pf.getD w false = false) : d ∉ Sset := by
      intro hdS
      have hdP : pf.getD (n + d) false = true := (Finset.mem_filter.mp hdS).2
      rw [hpfGate d hd] at hdP
      have h := List.all_eq_true.mp hdP w hw
      rw [hwp] at h
      exact Bool.false_ne_true h
    have hTwoElim (d t : Nat) (hd : d < s) (ht : t < s) (hdt : d ≠ t)
        (hdSE : d ∉ Sset ∪ Eset) (htSE : t ∉ Sset ∪ Eset)
        (hdElim : r.2.2.getD d false = false) (htElim : r.2.2.getD t false = false) :
        HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) m := by
      have hdFresh : d ∉ insert t (Sset ∪ Eset) := by simp [hdt, hdSE]
      have hcard : (insert d (insert t (Sset ∪ Eset))).card = (Sset ∪ Eset).card + 2 := by
        rw [Finset.card_insert_of_notMem hdFresh, Finset.card_insert_of_notMem htSE] <;> omega
      have h := hSubSizeOfElim a b (insert d (insert t (Sset ∪ Eset))) (by
        intro g hg
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_union] at hg
        rcases hg with rfl | rfl | hgS | hgE
        · exact ⟨hd, hdElim⟩
        · exact ⟨ht, htElim⟩
        · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hgS).1, hSubElimS a b g hgS⟩
        · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hgE).1, hSubElimE a b g hgE⟩)
      exact hasCircuitSize_mono h (by omega)
    have hConstTwoInputs (d : Nat) (hd : d < s) (u v : Nat) (huv : u ≠ v)
        (hu : u ∈ C.gates[d].inputs) (hv : v ∈ C.gates[d].inputs)
        (hcu : IsConst u) (hcv : IsConst v) : IsConst (n + d) := by
      rcases hcanon d hd with ⟨_, w, _, hin⟩ | ⟨hop, p, q, _, _, _, hin⟩
      · rw [hin, List.mem_singleton] at hu hv
        exact False.elim (huv (hu.trans hv.symm))
      · have hBoth : IsConst p ∧ IsConst q := by
          rw [hin] at hu hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact False.elim (huv rfl)
          · exact ⟨hcu, hcv⟩
          · exact ⟨hcv, hcu⟩
          · exact False.elim (huv rfl)
        have hstep := simpRun_step_getD n noOverride C.gates 0 (subEnv n i j a b) [] [] d hd
        have hsubLen : (subEnv n i j a b).length = n := by simp [subEnv]
        simp only [noOverride, hsubLen, List.length_nil, Nat.zero_add] at hstep
        change ((simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD
          (n + d) (.const false)).isConst = true
        rw [hstep.1]
        have hpre : ∀ w ∈ C.gates[d].inputs,
            (simpRun n noOverride 0 (subEnv n i j a b) [] [] (C.gates.take d)).1.getD w (.const false) =
              r.1.getD w (.const false) := by
          intro w hw
          exact (simpRun_prefix_eq n noOverride C.gates (subEnv n i j a b) d hd w
            (by simp [subEnv]; exact hbackAll d hd w hw)).symm
        rcases hBoth with ⟨hcp, hcq⟩
        change (r.1.getD p (.const false)).isConst = true at hcp
        change (r.1.getD q (.const false)).isConst = true at hcq
        rcases hop with hop | hop <;> rw [hop, hin] <;>
          simp only [List.map_cons, List.map_nil, hpre p (by simp [hin]), hpre q (by simp [hin])] <;>
          cases hp : r.1.getD p (.const false) with
          | wire _ => rw [hp] at hcp; cases hcp
          | const c =>
            cases hq : r.1.getD q (.const false) with
            | wire _ => rw [hq] at hcq; cases hcq
            | const c' => cases c <;> cases c' <;> rfl
    dsimp only [Exposed] at hEx₁ hEx₂
    rcases hEx₁ with ho₁ | ⟨d₁, hd₁, hd₁E, hin₁⟩
    · exact hOutput (by rw [ho₁]; exact hc₁)
    rcases hEx₂ with ho₂ | ⟨d₂, hd₂, hd₂E, hin₂⟩
    · exact hOutput (by rw [ho₂]; exact hc₂)
    have hnP₁ : pf.getD (n + e₁) false = false := (Finset.mem_filter.mp he₁).2.1
    have hnP₂ : pf.getD (n + e₂) false = false := (Finset.mem_filter.mp he₂).2.1
    have hd₁SE : d₁ ∉ Sset ∪ Eset := by
      simp [Finset.mem_union, hd₁E, hNotS d₁ hd₁ (n + e₁) hin₁ hnP₁]
    have hd₂SE : d₂ ∉ Sset ∪ Eset := by
      simp [Finset.mem_union, hd₂E, hNotS d₂ hd₂ (n + e₂) hin₂ hnP₂]
    have hel₁ : r.2.2.getD d₁ false = false := hSubElimConstIn a b d₁ hd₁ ⟨_, hin₁, hc₁⟩
    have hel₂ : r.2.2.getD d₂ false = false := hSubElimConstIn a b d₂ hd₂ ⟨_, hin₂, hc₂⟩
    by_cases heq : d₁ = d₂
    · subst d₂
      have hdConst : IsConst (n + d₁) :=
        hConstTwoInputs d₁ hd₁ _ _ (by omega) hin₁ hin₂ hc₁ hc₂
      let EC := insert d₁ (Eset.filter (fun e => IsConst (n + e)))
      have hdMem : d₁ ∈ EC := by simp [EC]
      let dMax := EC.max' ⟨d₁, hdMem⟩
      have hdMaxMem : dMax ∈ EC := Finset.max'_mem EC ⟨d₁, hdMem⟩
      have hle : d₁ ≤ dMax := Finset.le_max' EC d₁ hdMem
      have hMax : dMax < s ∧ IsConst (n + dMax) ∧ pf.getD (n + dMax) false = false := by
        change dMax ∈ insert d₁ (Eset.filter (fun e => IsConst (n + e))) at hdMaxMem
        rcases Finset.mem_insert.mp hdMaxMem with heq | he
        · rw [heq]
          have hp : pf.getD (n + d₁) false = false := by
            cases hh : pf.getD (n + d₁) false with
            | false => rfl
            | true =>
              exfalso
              apply hd₁SE
              exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd₁, hh⟩))
          exact ⟨hd₁, hdConst, hp⟩
        · have heE := (Finset.mem_filter.mp he).1
          exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp heE).1,
            (Finset.mem_filter.mp he).2, (Finset.mem_filter.mp heE).2.1⟩
      rcases hMax with ⟨hMaxLt, hMaxConst, hMaxP⟩
      rcases minimal_every_gate_used hn hpf hC dMax hMaxLt with hout | ⟨t, ht, hMaxT, htIn⟩
      · exact hOutput (by rw [hout]; exact hMaxConst)
      · have htNotE : t ∉ Eset := by
          intro htE
          have htConst : IsConst (n + t) :=
            hSubConstBothE a b t htE ht (n + dMax) htIn hMaxP hMaxConst
          have htMem : t ∈ EC := Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨htE, htConst⟩))
          have htLe := Finset.le_max' EC t htMem
          omega
        have htNotSE : t ∉ Sset ∪ Eset := by
          simp [Finset.mem_union, htNotE, hNotS t ht (n + dMax) htIn hMaxP]
        exact hTwoElim d₁ t hd₁ ht (by omega) hd₁SE htNotSE hel₁
          (hSubElimConstIn a b t ht ⟨_, htIn, hMaxConst⟩)
    · exact hTwoElim d₁ d₂ hd₁ hd₂ heq hd₁SE hd₂SE hel₁ hel₂
  have hSEge4 : 4 ≤ (Sset ∪ Eset).card := by
    rw [Finset.card_union_of_disjoint hDisjSE]
    by_contra hlt4
    have : (Sset.card = 1 ∧ Eset.card = 2) ∨ (Sset.card = 2 ∧ Eset.card = 2) := by omega
    rcases this with h | h
    · exact hNot_S1_E2 h
    · exact hNot_S2_E2 h
  let corner := fun a b : Bool => fun x : Fin n → Bool =>
    f (Function.update (Function.update x i a) j b)
  have hBaseDrop (a b : Bool) :
      HasCircuitSize n (corner a b) (max 1 (s - (Sset ∪ Eset).card)) :=
    hSubSizeOfElim a b (Sset ∪ Eset) (by
      intro g hg
      rcases Finset.mem_union.mp hg with hgS | hgE
      · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hgS).1, hSubElimS a b g hgS⟩
      · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hgE).1, hSubElimE a b g hgE⟩)
  have hs : s ≤ k + 6 := hCszLe
  refine ⟨i, j, hij, fun a b => hasCircuitSize_mono (hBaseDrop a b) (by omega), ?_⟩
  by_cases hSEge5 : 5 ≤ (Sset ∪ Eset).card
  · refine ⟨⟨false, false, fun a b _ => hasCircuitSize_mono (hBaseDrop a b) (by omega)⟩, ?_⟩
    by_cases hSEge6 : 6 ≤ (Sset ∪ Eset).card
    · exact ⟨false, false, hasCircuitSize_mono (hBaseDrop false false) (by omega)⟩
    · exact hFiveGateCorner (by omega)
  · have hSEeq4 : (Sset ∪ Eset).card = 4 := by omega
    have hSumEq4 : Sset.card + Eset.card = 4 := by
      rwa [Finset.card_union_of_disjoint hDisjSE] at hSEeq4
    have hS1 : Sset.card = 1 := by
      by_contra hne
      have : Sset.card = 2 ∧ Eset.card = 2 := by omega
      exact hNot_S2_E2 this
    have hSeq : Sset = {g0} := by
      rcases Finset.card_eq_one.mp hS1 with ⟨x, hx⟩
      have : g0 = x := Finset.mem_singleton.mp (by rw [← hx]; exact hg0MemS)
      rw [hx, this]
    have hPairOnly : ∀ w, w < n + s → pf.getD w false = true →
        w = i.val ∨ w = j.val ∨ w = n + g0 := by
      intro w hwLt hwP
      by_cases hwN : w < n
      · rw [hpfIn w hwN] at hwP
        simp only [decide_eq_true_eq] at hwP
        rcases hwP with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · let g2 := w - n
        have hg2S : g2 ∈ Sset := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, (congrArg (fun t => pf.getD t false) (by omega : n + g2 = w)).trans hwP⟩
        rw [hSeq, Finset.mem_singleton] at hg2S
        exact Or.inr (Or.inr (by omega))
    have hg0Raw : (u0 = i.val ∧ v0 = j.val) ∨ (u0 = j.val ∧ v0 = i.val) := by
      have hbelow : ∀ w, w < n + g0 → pf.getD w false = true → w = i.val ∨ w = j.val := by
        intro w hwLt hwP
        rcases hPairOnly w (by omega) hwP with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · omega
      rcases hbelow u0 hu0Lt hu0Pair with hu | hu <;> rcases hbelow v0 hv0Lt hv0Pair with hv | hv
      · exact absurd (by rw [hu, hv]) hu0v0Ne
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact absurd (by rw [hu, hv]) hu0v0Ne
    have hneIJ : i ≠ j := ne_of_lt hij
    have hValI : ∀ a b : Bool, valP i.val a b = a := by
      intro a b
      dsimp only [valP]
      rw [wires_getD_input C _ (by simp [i.isLt])]
      simp [List.getD_eq_getElem?_getD, i.isLt, Function.update_of_ne hneIJ]
    have hValJ : ∀ a b : Bool, valP j.val a b = b := by
      intro a b
      dsimp only [valP]
      rw [wires_getD_input C _ (by simp [j.isLt])]
      simp [List.getD_eq_getElem?_getD, j.isLt]
    have hValG0 : ∀ a b : Bool, valP (n + g0) a b = C.gates[g0].op.eval [a, b] := by
      intro a b
      dsimp only [valP]
      rw [wires_getD_gate_ofFn C _ hg0Lt (hbackAll g0 hg0Lt), hg0Ins]
      simp only [List.map_cons, List.map_nil]
      have hvi : (C.wires (List.ofFn (Function.update (Function.update (fun _ => false) i a) j b))).getD i.val false = a := hValI a b
      have hvj : (C.wires (List.ofFn (Function.update (Function.update (fun _ => false) i a) j b))).getD j.val false = b := hValJ a b
      rcases hg0Raw with ⟨hu0Eq, hv0Eq⟩ | ⟨hu0Eq, hv0Eq⟩
      · rw [hu0Eq, hv0Eq, hvi, hvj]
      · rw [hu0Eq, hv0Eq, hvi, hvj]
        rcases hg0Op with hop | hop <;> rw [hop] <;> simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
    have hexEi : ∃ e ∈ Eset, i.val ∈ C.gates[e]!.inputs := by
      by_contra hno
      push Not at hno
      rcases hg0Op with hop | hop
      · have h := hPhiInj false false true false (by
          intro e he p hp hpP
          have heLt : e < s := Finset.mem_range.mp (Finset.mem_filter.mp he).1
          rw [hbang _ heLt] at hp
          have hpLt := hbackAll e heLt p hp
          rcases hPairOnly p (by omega) hpP with rfl | rfl | rfl
          · exact absurd (by rw [hbang e heLt]; exact hp) (hno e he)
          · simp [hValJ]
          · simp [hValG0, hop, GateOp.eval])
        exact Bool.false_ne_true h.1
      · have h := hPhiInj false true true true (by
          intro e he p hp hpP
          have heLt : e < s := Finset.mem_range.mp (Finset.mem_filter.mp he).1
          rw [hbang _ heLt] at hp
          have hpLt := hbackAll e heLt p hp
          rcases hPairOnly p (by omega) hpP with rfl | rfl | rfl
          · exact absurd (by rw [hbang e heLt]; exact hp) (hno e he)
          · simp [hValJ]
          · simp [hValG0, hop, GateOp.eval])
        exact Bool.false_ne_true h.1
    have hexEj : ∃ e ∈ Eset, j.val ∈ C.gates[e]!.inputs := by
      by_contra hno
      push Not at hno
      rcases hg0Op with hop | hop
      · have h := hPhiInj false false false true (by
          intro e he p hp hpP
          have heLt : e < s := Finset.mem_range.mp (Finset.mem_filter.mp he).1
          rw [hbang _ heLt] at hp
          have hpLt := hbackAll e heLt p hp
          rcases hPairOnly p (by omega) hpP with rfl | rfl | rfl
          · simp [hValI]
          · exact absurd (by rw [hbang e heLt]; exact hp) (hno e he)
          · simp [hValG0, hop, GateOp.eval])
        exact Bool.false_ne_true h.2
      · have h := hPhiInj true false true true (by
          intro e he p hp hpP
          have heLt : e < s := Finset.mem_range.mp (Finset.mem_filter.mp he).1
          rw [hbang _ heLt] at hp
          have hpLt := hbackAll e heLt p hp
          rcases hPairOnly p (by omega) hpP with rfl | rfl | rfl
          · simp [hValI]
          · exact absurd (by rw [hbang e heLt]; exact hp) (hno e he)
          · simp [hValG0, hop, GateOp.eval])
        exact Bool.false_ne_true h.2
    rcases hexEi with ⟨ei, heiE, heiIn⟩
    rcases hexEj with ⟨ej, hejE, hejIn⟩
    have heiLt : ei < s := Finset.mem_range.mp (Finset.mem_filter.mp heiE).1
    have hejLt : ej < s := Finset.mem_range.mp (Finset.mem_filter.mp hejE).1
    let a0 := !(ctrlVal C.gates[ei].op)
    let b0 := !(ctrlVal C.gates[ej].op)
    refine ⟨⟨a0, b0, fun a b hab => ?_⟩, ?_⟩
    set r := simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates
    let Econst := Eset.filter (fun e => (r.1.getD (n + e) (.const false)).isConst = true)
    have hEconstNE : Econst.Nonempty := by
      rcases hab with ha | hb
      · have haEq : a = ctrlVal C.gates[ei].op := by
          dsimp only [a0] at ha
          cases hc : ctrlVal C.gates[ei].op <;> cases a <;> simp [hc] at ha ⊢
        refine ⟨ei, Finset.mem_filter.mpr ⟨heiE, ?_⟩⟩
        apply hSubConstCtrl a b ei heiE heiLt i.val (by rw [hbang ei heiLt] at heiIn; exact heiIn)
          (by rw [hpfIn i.val i.isLt]; simp)
        rw [hValI, haEq]
      · have hbEq : b = ctrlVal C.gates[ej].op := by
          dsimp only [b0] at hb
          cases hc : ctrlVal C.gates[ej].op <;> cases b <;> simp [hc] at hb ⊢
        refine ⟨ej, Finset.mem_filter.mpr ⟨hejE, ?_⟩⟩
        apply hSubConstCtrl a b ej hejE hejLt j.val (by rw [hbang ej hejLt] at hejIn; exact hejIn)
          (by rw [hpfIn j.val j.isLt]; simp)
        rw [hValJ, hbEq]
    exact hExtraDrop a b (k + 1) (by omega) (by omega) hEconstNE
    -- Name the three exits by which of the two inputs or the first gate they read.
    have hGOutside : ∀ d ∈ Sset, n + g0 ∉ C.gates[d]!.inputs := by
      intro d hd
      rw [hSeq, Finset.mem_singleton] at hd
      subst d
      rw [hbang g0 hg0Lt]
      intro hin
      have := hbackAll g0 hg0Lt (n + g0) hin
      omega
    rcases hGateUsedOutS g0 hg0MemS hGOutside with ⟨eg, hegE, hegIn⟩
    have hE3 : Eset.card = 3 := by omega
    have hPairUnique (e : Nat) (he : e ∈ Eset) (p₁ p₂ : Nat)
        (h₁ : p₁ ∈ C.gates[e]!.inputs) (h₂ : p₂ ∈ C.gates[e]!.inputs)
        (hp₁ : pf.getD p₁ false = true) (hp₂ : pf.getD p₂ false = true) : p₁ = p₂ := by
      rcases hE_struct e he with ⟨hlt, _, p, q, _, _, _, hpq, hin⟩
      have heq (u : Nat) (hu : u ∈ C.gates[e]!.inputs) (hpu : pf.getD u false = true) : u = p := by
        rw [hbang e hlt] at hu
        rcases hin with hin | hin <;> rw [hin] at hu <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
          rcases hu with rfl | rfl <;> first | rfl | exact False.elim (Bool.false_ne_true (hpq.symm.trans hpu))
      exact (heq p₁ h₁ hp₁).trans (heq p₂ h₂ hp₂).symm
    have hiP : pf.getD i.val false = true := by rw [hpfIn i.val i.isLt]; simp
    have hjP : pf.getD j.val false = true := by rw [hpfIn j.val j.isLt]; simp
    have hiNEj : ei ≠ ej := by
      intro h
      rw [← h] at hejIn
      exact hneIJ (Fin.ext (hPairUnique ei heiE i.val j.val heiIn hejIn hiP hjP))
    have hiNEg : ei ≠ eg := by
      intro h
      rw [← h] at hegIn
      have hbad := hPairUnique ei heiE i.val (n + g0) heiIn hegIn hiP hg0Pair
      have := i.isLt
      omega
    have hjNEg : ej ≠ eg := by
      intro h
      rw [← h] at hegIn
      have hbad := hPairUnique ej hejE j.val (n + g0) hejIn hegIn hjP hg0Pair
      have := j.isLt
      omega
    let idE := fun t : Fin 3 => if t = 0 then ei else if t = 1 then ej else eg
    let pairWire := fun t : Fin 3 => if t = 0 then i.val else if t = 1 then j.val else n + g0
    have hLabels : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    have hidMem (t : Fin 3) : idE t ∈ Eset := by
      rcases hLabels t with rfl | rfl | rfl <;> first | exact heiE | exact hejE | exact hegE
    have hidInj : Function.Injective idE := by
      intro u v h
      rcases hLabels u with rfl | rfl | rfl <;> rcases hLabels v with rfl | rfl | rfl <;>
        first | rfl | exact False.elim (hiNEj h) | exact False.elim (hiNEj h.symm) |
          exact False.elim (hiNEg h) | exact False.elim (hiNEg h.symm) |
          exact False.elim (hjNEg h) | exact False.elim (hjNEg h.symm)
    have hAllIds (g : Nat) : g ∈ Eset ↔ ∃ t : Fin 3, idE t = g := by
      have hsub : Finset.univ.image idE ⊆ Eset := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨t, _, rfl⟩
        exact hidMem t
      have hEq : Finset.univ.image idE = Eset :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ hidInj, hE3]; decide)
      rw [← hEq, Finset.mem_image]
      simp
    have hBoth (t : Fin 3) : pairWire t ∈ C.gates[idE t]!.inputs ∧ pf.getD (pairWire t) false = true := by
      rcases hLabels t with rfl | rfl | rfl
      · exact ⟨heiIn, hiP⟩
      · exact ⟨hejIn, hjP⟩
      · exact ⟨hegIn, hg0Pair⟩
    have hData (t : Fin 3) : ∃ (ht : idE t < s) (q : Nat),
        (C.gates[idE t].op = .and ∨ C.gates[idE t].op = .or) ∧
        pairWire t < n + idE t ∧ q < n + idE t ∧ pf.getD q false = false ∧
        (C.gates[idE t].inputs = [pairWire t, q] ∨ C.gates[idE t].inputs = [q, pairWire t]) := by
      rcases hE_struct (idE t) (hidMem t) with ⟨ht, hop, p, q, hp, hq, hpp, hqp, hin⟩
      have hpm : p ∈ C.gates[idE t]!.inputs := by
        rw [hbang (idE t) ht]
        rcases hin with hin | hin <;> simp [hin]
      have heq := hPairUnique (idE t) (hidMem t) p (pairWire t) hpm (hBoth t).1 hpp (hBoth t).2
      subst p
      exact ⟨ht, q, hop, hp, hq, hqp, hin⟩
    choose hELt q hOps hpLt hqLt hqP hIns using hData
    let controls := fun t : Fin 3 => ctrlVal (C.gates[idE t]'(hELt t)).op
    let g0ctrl := ctrlVal C.gates[g0].op
    have hSel (a b : Bool) (t : Fin 3) :
        valP (pairWire t) a b = fourGateSelector g0ctrl a b t := by
      rcases hLabels t with rfl | rfl | rfl
      · change valP i.val a b = a
        exact hValI a b
      · change valP j.val a b = b
        exact hValJ a b
      · change valP (n + g0) a b = (if g0ctrl then a || b else a && b)
        rw [hValG0]
        rcases hg0Op with h | h <;> simp [g0ctrl, h, ctrlVal, GateOp.eval]
    let Exposed := fun e : Nat => C.output = n + e ∨
      ∃ (d : Nat) (hd : d < s), d ∉ Eset ∧ n + e ∈ C.gates[d].inputs
    let visible := fun t : Fin 3 => decide (Exposed (idE t))
    let next := fun t : Fin 3 =>
      if h : ∃ d : Fin 3, q t = n + idE d then some (Classical.choose h) else none
    have hNextSome (t d : Fin 3) : next t = some d ↔ q t = n + idE d := by
      change (if h : ∃ u : Fin 3, q t = n + idE u then some (Classical.choose h) else none) = some d ↔ _
      split
      · rename_i h
        constructor
        · intro hEq
          rw [← Option.some.inj hEq]
          exact Classical.choose_spec h
        · intro heq
          have hz := Classical.choose_spec h
          congr 1
          apply hidInj
          omega
      · rename_i h
        constructor
        · intro heq
          cases heq
        · intro heq
          exact False.elim (h ⟨d, heq⟩)
    have hNextLt (t d : Fin 3) (h : next t = some d) : idE d < idE t := by
      have hq := (hNextSome t d).mp h
      have := hqLt t
      omega
    have hPaths (t : Fin 3) : ((next t).bind next).bind next = none := by
      cases hu : next t with
      | none => rfl
      | some u =>
        change (next u).bind next = none
        cases hv : next u with
        | none => rfl
        | some v =>
          change next v = none
          cases hw : next v with
          | none => rfl
          | some w =>
            exfalso
            have h₁ := hNextLt t u hu
            have h₂ := hNextLt u v hv
            have h₃ := hNextLt v w hw
            have hFour : ∀ t u v w : Fin 3,
                t = u ∨ t = v ∨ t = w ∨ u = v ∨ u = w ∨ v = w := by decide
            rcases hFour t u v w with h | h | h | h | h | h <;>
              have heq := congrArg idE h <;> omega
    let Trace := fourGateTrace next controls g0ctrl
    have hStep (a b : Bool) (t : Fin 3) : Trace a b t =
        if fourGateSelector g0ctrl a b t = controls t then .inl (controls t)
        else match next t with | none => .inr t | some d => Trace a b d :=
      fourGateTrace_step next controls g0ctrl a b t hPaths
    have hTraceRoot (a b : Bool) : ∀ m (t : Fin 3), idE t = m → ∀ d : Fin 3,
        Trace a b t = .inr d → q d < n + m ∧ ∀ v : Fin 3, q d ≠ n + idE v := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro t ht d hd
        rw [hStep] at hd
        split at hd
        · cases hd
        · cases hnt : next t with
          | none =>
            rw [hnt] at hd
            have hdt : t = d := Sum.inr.inj hd
            subst d
            refine ⟨by simpa [ht] using hqLt t, ?_⟩
            intro v hv
            have hh := (hNextSome t v).mpr hv
            rw [hnt] at hh
            cases hh
          | some u =>
            rw [hnt] at hd
            have hlt := hNextLt t u hnt
            obtain ⟨hbound, hroot⟩ := ih (idE u) (by omega) u rfl d hd
            exact ⟨by omega, hroot⟩
    let wire := fun (a b : Bool) (x : Fin n → Bool) (w : Nat) =>
      (C.wires (List.ofFn (Function.update (Function.update x i a) j b))).getD w false
    have hWireStep (a b : Bool) (x : Fin n → Bool) (t : Fin 3) :
        wire a b x (n + idE t) =
          if fourGateSelector g0ctrl a b t = controls t then controls t else wire a b x (q t) := by
      have he : wire a b x (n + idE t) =
          (C.gates[idE t]'(hELt t)).op.eval ((C.gates[idE t]'(hELt t)).inputs.map (wire a b x)) :=
        wires_getD_gate_ofFn C _ (hELt t) (hbackAll (idE t) (hELt t))
      have hp : wire a b x (pairWire t) = fourGateSelector g0ctrl a b t :=
        (hValP_indep a b x _ (by have := hpLt t; have := hELt t; omega) (hBoth t).2).trans (hSel a b t)
      rw [he]
      change _ = if fourGateSelector g0ctrl a b t = ctrlVal (C.gates[idE t]'(hELt t)).op
        then ctrlVal (C.gates[idE t]'(hELt t)).op else wire a b x (q t)
      rcases hOps t with hop | hop <;> rcases hIns t with hin | hin <;> rw [hin, hop] <;>
        simp only [List.map_cons, List.map_nil, hp, ctrlVal] <;>
        cases fourGateSelector g0ctrl a b t <;> cases wire a b x (q t) <;> rfl
    have hWireTrace (a b : Bool) (x : Fin n → Bool) : ∀ m (t : Fin 3), idE t = m →
        wire a b x (n + idE t) = (Trace a b t).elim id (fun u => wire a b x (q u)) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro t ht
        rw [hWireStep, hStep]
        split
        · rfl
        · cases hnt : next t with
          | none => rfl
          | some u =>
            have hlt := hNextLt t u hnt
            have hq := (hNextSome t u).mp hnt
            rw [hq]
            exact ih (idE u) (by omega) u rfl
    -- The visible traces determine the restricted function: nonconstant traces
    -- alias earlier nonexit wires, and all inputs of a nonexit gate are visible.
    have hTraceInj : Function.Injective (fourGateVisibleTrace next controls g0ctrl visible) := by
      intro p₁ p₂ htr
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      have hOnVisible (t : Fin 3) (ht : visible t = true) : Trace a₁ b₁ t = Trace a₂ b₂ t := by
        have hv := congrFun htr t
        change (if visible t = true then some (Trace a₁ b₁ t) else none) =
          (if visible t = true then some (Trace a₂ b₂ t) else none) at hv
        simpa only [ht, ite_true, Option.some.injEq] using hv
      suffices h : a₁ = a₂ ∧ b₁ = b₂ from Prod.ext h.1 h.2
      apply hpf i j hij a₁ b₁ a₂ b₂
      funext x
      rw [← heval (Function.update (Function.update x i a₁) j b₁),
        ← heval (Function.update (Function.update x i a₂) j b₂)]
      change wire a₁ b₁ x C.output = wire a₂ b₂ x C.output
      have hAll (w : Nat) : w < n + s → pf.getD w false = false →
          (∀ t : Fin 3, w = n + idE t → visible t = true) → wire a₁ b₁ x w = wire a₂ b₂ x w := by
        induction w using Nat.strong_induction_on with
        | ind w ih =>
          intro hw hwp hvis
          by_cases hex : ∃ t : Fin 3, w = n + idE t
          · obtain ⟨t, ht⟩ := hex
            have he := hOnVisible t (hvis t ht)
            rw [ht, hWireTrace a₁ b₁ x _ t rfl, hWireTrace a₂ b₂ x _ t rfl, ← he]
            cases hTrace : Trace a₁ b₁ t with
            | inl c => rfl
            | inr d =>
              obtain ⟨hlt, hroot⟩ := hTraceRoot a₁ b₁ (idE t) t rfl d hTrace
              exact ih (q d) (by omega) (by omega) (hqP d) (fun u hu => False.elim (hroot u hu))
          · by_cases hwn : w < n
            · rw [hpfIn w hwn] at hwp
              simp only [decide_eq_false_iff_not, not_or] at hwp
              have hni : (⟨w, hwn⟩ : Fin n) ≠ i := fun h => hwp.1 (congrArg Fin.val h)
              have hnj : (⟨w, hwn⟩ : Fin n) ≠ j := fun h => hwp.2 (congrArg Fin.val h)
              dsimp only [wire]
              rw [wires_getD_input C _ (by simp [hwn]), wires_getD_input C _ (by simp [hwn])]
              simp [List.getD_eq_getElem?_getD, hwn, hni, hnj]
            · let g := w - n
              have hg : g < s := by omega
              have hgw : w = n + g := by omega
              have hgn : g ∉ Eset := by
                intro h
                rcases (hAllIds g).mp h with ⟨t, ht⟩
                exact hex ⟨t, by omega⟩
              dsimp only [wire]
              rw [hgw, wires_getD_gate_ofFn C _ hg (hbackAll g hg),
                wires_getD_gate_ofFn C _ hg (hbackAll g hg)]
              congr 1
              apply List.map_congr_left
              intro u hu
              have huLt := hbackAll g hg u hu
              have huP : pf.getD u false = false := by
                cases hp : pf.getD u false with
                | false => rfl
                | true =>
                  exfalso
                  apply hgn
                  have hGet : C.gates.getD g { op := .and, inputs := [] } = C.gates[g] := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]; rfl
                  rw [Finset.mem_filter, Finset.mem_range, hGet]
                  exact ⟨hg, hgw ▸ hwp, List.any_eq_true.mpr ⟨u, hu, hp⟩⟩
              apply ih u (by omega) (by omega) huP
              intro t ht
              apply decide_eq_true
              exact Or.inr ⟨g, hg, hgn, ht ▸ hu⟩
      exact hAll C.output houtLt houtNotP (fun t h => decide_eq_true (Or.inl h))
    have hTraceConst (a b : Bool) : ∀ m (t : Fin 3), idE t = m → ∀ c : Bool,
        Trace a b t = .inl c →
        ((simpRun n noOverride 0 (subEnv n i j a b) [] [] C.gates).1.getD
          (n + idE t) (.const false)).isConst = true := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro t ht c hc
        rw [hStep] at hc
        split at hc
        · rename_i hctrl
          exact hSubConstCtrl a b (idE t) (hidMem t) (hELt t) (pairWire t)
            (by rw [← hbang (idE t) (hELt t)]; exact (hBoth t).1)
            (hBoth t).2 ((hSel a b t).trans hctrl)
        · cases hnt : next t with
          | none => rw [hnt] at hc; cases hc
          | some u =>
            rw [hnt] at hc
            have hlt := hNextLt t u hnt
            have hq := (hNextSome t u).mp hnt
            have hroot := ih (idE u) (by omega) u rfl c hc
            apply hSubConstBothE a b (idE t) (hidMem t) (hELt t) (q t)
            · rcases hIns t with hin | hin <;> simp [hin]
            · exact hqP t
            · rwa [hq]
    obtain ⟨a, b, t, u, c, c', hne, ht, hu, hct, hcu⟩ :=
      fourGateTwoVisibleConst next controls g0ctrl visible hTraceInj
    refine ⟨a, b, hTwoExposedDrop a b k (idE t) (idE u) hk1 (by omega)
      (fun h => hne (hidInj h)) (hidMem t) (hidMem u)
      (hTraceConst a b _ t rfl c hct) (hTraceConst a b _ u rfl c' hcu)
      (of_decide_eq_true ht) (of_decide_eq_true hu)⟩

end PEqualNP.Outside.L_lib_7553_aux

theorem PEqualNP.Outside.L_lib_7553 :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 4 ≤ n → (∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool), (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) = (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) → a₁ = a₂ ∧ b₁ = b₂) → ∀ k : ℕ, 1 ≤ k → PEqualNP.MetaComplexity.HasCircuitSize n f (k + 6) → ∃ (i j : Fin n), i < j ∧ (∀ (a b : Bool), PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) (k + 2)) ∧ (∃ (a₀ b₀ : Bool), ∀ (a b : Bool), (a ≠ a₀ ∨ b ≠ b₀) → PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) (k + 1)) ∧ (∃ (a₁ b₁ : Bool), PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) k) :=
  PEqualNP.Outside.L_lib_7553_aux.solve_7553
