import PEqualNP.Defs
/- Adapted from lean/PEqualNP/Outside/L_lib_7503.lean at
   18070ea1f4b222e61f3849a16886e2dc1d86416e. -/

namespace PEqualNP.Outside.L_lib_7554_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

private theorem wires_agree_outside {n : Nat} (C : Circuit) (x y : Fin n → Bool)
    (D : Nat → Prop) (hback : ∀ g (hg : g < C.gates.length), ∀ w ∈ C.gates[g].inputs, w < n + g)
    (hin : ∀ i : Fin n, ¬ D i.val → x i = y i)
    (hgate : ∀ g (hg : g < C.gates.length), ¬ D (n + g) →
      ∀ w ∈ C.gates[g].inputs, D w →
        (C.wires (List.ofFn x)).getD w false = (C.wires (List.ofFn y)).getD w false)
    (w : Nat) (hw : w < n + C.gates.length) (hD : ¬ D w) :
    (C.wires (List.ofFn x)).getD w false = (C.wires (List.ofFn y)).getD w false := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hn : w < n
    · rw [wires_getD_input C _ (by simpa using hn), wires_getD_input C _ (by simpa using hn)]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hn, dite_true, Option.getD_some]
        using hin ⟨w, hn⟩ hD
    · let g := w - n
      have he : w = n + g := by omega
      have hg : g < C.gates.length := by omega
      rw [he, wires_getD_gate_ofFn C x hg (hback g hg), wires_getD_gate_ofFn C y hg (hback g hg)]
      congr 1
      apply List.map_congr_left
      intro u hu
      by_cases hdu : D u
      · exact hgate g hg (he ▸ hD) u hu hdu
      · have hlu := hback g hg u hu
        exact ih u (by omega) (by omega) hdu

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

private theorem canonical_two_inputs {g : Gate} {lim p q : Nat}
    (hc : isCanonGate lim g) (hp : p ∈ g.inputs) (hq : q ∈ g.inputs) (hn : p ≠ q) :
    (g.op = .and ∨ g.op = .or) ∧ (g.inputs = [p,q] ∨ g.inputs = [q,p]) := by
  rcases hc with ⟨_, u, _, hins⟩ | ⟨hop, u, v, _, _, _, hins⟩
  · simp only [hins, List.mem_singleton] at hp hq
    exact False.elim (hn (hp.trans hq.symm))
  · simp only [hins, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact False.elim (hn rfl)
    · exact ⟨hop, Or.inl hins⟩
    · exact ⟨hop, Or.inr hins⟩
    · exact False.elim (hn rfl)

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

private theorem subEnv_eval_diagonal (n : Nat) (i : Fin n) (a : Bool)
    (x : Fin n → Bool) (r : Nat) (hr : r < n) :
    evalSym (List.ofFn x) ((subEnv n i i a a).getD r (.const false)) =
      (List.ofFn (Function.update x i a)).getD r false := by
  simp only [subEnv, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr, dite_true,
    Option.getD_some]
  by_cases hri : (⟨r, hr⟩ : Fin n) = i
  · rw [if_pos hri, hri]
    simp [evalSym]
  · simp [hri, evalSym, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hr]

private abbrev restricted (C : Circuit) (n : Nat) (env : List Sym) :=
  simpRun n noOverride 0 env [] [] C.gates

private theorem restricted_gate (C : Circuit) (n : Nat) (env : List Sym)
    (hlen : env.length = n) {d : Nat} (hd : d < C.gates.length)
    (hback : ∀ u ∈ C.gates[d].inputs, u < n + d) :
    ∃ w, (restricted C n env).1.getD (n + d) (.const false) =
          (simpGate w C.gates[d].op
            (C.gates[d].inputs.map fun u => (restricted C n env).1.getD u (.const false))).1 ∧
        (restricted C n env).2.2.getD d false =
          (simpGate w C.gates[d].op
            (C.gates[d].inputs.map fun u => (restricted C n env).1.getD u (.const false))).2.isSome := by
  have h := simpRun_step_getD n noOverride C.gates 0 env [] [] d hd
  simp only [noOverride, hlen, List.length_nil, Nat.zero_add] at h
  have hm :
      C.gates[d].inputs.map
        (fun u => (restricted C n env).1.getD u (.const false)) =
      C.gates[d].inputs.map
        (fun u => (simpRun n noOverride 0 env [] [] (C.gates.take d)).1.getD u (.const false)) := by
    apply List.map_congr_left
    intro u hu
    exact simpRun_prefix_eq n noOverride C.gates env d hd u (by rw [hlen]; exact hback u hu)
  rw [hm]
  exact ⟨_, h⟩

private theorem simpGate_hasConst (w : Nat) (g : Gate) (lim : Nat)
    (hc : isCanonGate lim g) (read : Nat → Sym)
    {u : Nat} (hu : u ∈ g.inputs) (hv : (read u).isConst = true) :
    (simpGate w g.op (g.inputs.map read)).2.isSome = false := by
  rcases hc with ⟨ho, p, _, hi⟩ | ⟨ho, p, q, _, _, _, hi⟩
  · rw [hi] at hu
    simp only [List.mem_singleton] at hu
    subst u
    cases hp : read p with
    | const b => simp [ho, hi, hp, simpGate]
    | wire _ => simp [hp, Sym.isConst] at hv
  · rw [hi] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with hu | hu <;> subst u
    · have hx : ∃ b, read p = .const b := by
        cases h : read p with
        | const b => exact ⟨b, rfl⟩
        | wire j => rw [h] at hv; cases hv
      obtain ⟨b, hb⟩ := hx
      rw [hi]
      simp only [List.map_cons, List.map_nil, hb]
      rcases ho with ho | ho <;> rw [ho] <;> cases b <;> cases read q <;> rfl
    · have hx : ∃ b, read q = .const b := by
        cases h : read q with
        | const b => exact ⟨b, rfl⟩
        | wire j => rw [h] at hv; cases hv
      obtain ⟨b, hb⟩ := hx
      rw [hi]
      simp only [List.map_cons, List.map_nil, hb]
      rcases ho with ho | ho <;> rw [ho] <;> cases b <;>
        cases read p with
        | const c => cases c <;> rfl
        | wire v => rfl

private theorem restricted_elim {n : Nat} {C : Circuit} {env : List Sym}
    (hlen : env.length = n) {d : Nat} (hd : d < C.gates.length)
    (hc : isCanonGate (n + d) C.gates[d]) {u : Nat} (hu : u ∈ C.gates[d].inputs)
    (hv : ((restricted C n env).1.getD u (.const false)).isConst = true) :
    (restricted C n env).2.2.getD d false = false := by
  obtain ⟨w, _, he⟩ :=
    restricted_gate C n env hlen hd (fun _ h => isCanonGate_inputs_lt hc h)
  exact he.trans (simpGate_hasConst w _ _ hc _ hu hv)

private theorem restricted_input {C : Circuit} {n : Nat} (i : Fin n) (a : Bool) :
    (restricted C n (subEnv n i i a a)).1.getD i.val (.const false) = .const a := by
  cases hg : C.gates with
  | nil =>
    simp [restricted, hg, simpRun, subEnv, List.getD_eq_getElem?_getD, i.isLt]
  | cons g gs =>
    have h0 : 0 < C.gates.length := by simp [hg]
    have h := simpRun_prefix_eq n noOverride C.gates (subEnv n i i a a) 0 h0 i.val
      (by simpa [subEnv] using i.isLt)
    rw [h]
    simp [simpRun, subEnv, List.getD_eq_getElem?_getD, i.isLt]

private theorem restricted_bothConst {n : Nat} {C : Circuit} {env : List Sym}
    (hlen : env.length = n) {d : Nat} (hd : d < C.gates.length)
    (hc : isCanonGate (n + d) C.gates[d])
    (h : ∀ u ∈ C.gates[d].inputs,
      ((restricted C n env).1.getD u (.const false)).isConst = true) :
    ((restricted C n env).1.getD (n + d) (.const false)).isConst = true := by
  obtain ⟨w, hv, _⟩ :=
    restricted_gate C n env hlen hd (fun _ hu => isCanonGate_inputs_lt hc hu)
  rw [hv]
  rcases hc with ⟨ho, p, _, hi⟩ | ⟨ho, p, q, _, _, _, hi⟩
  · have hp := h p (by simp [hi])
    cases hr : (restricted C n env).1.getD p (.const false) with
    | const b =>
      rw [ho, hi]
      simp only [List.map_cons, List.map_nil, hr]
      rfl
    | wire j => rw [hr] at hp; cases hp
  · have hp := h p (by simp [hi])
    have hq := h q (by simp [hi])
    cases hr : (restricted C n env).1.getD p (.const false) with
    | wire j => rw [hr] at hp; cases hp
    | const a =>
      cases hs : (restricted C n env).1.getD q (.const false) with
      | wire j => rw [hs] at hq; cases hq
      | const b =>
        rw [hi]
        simp only [List.map_cons, List.map_nil, hr, hs]
        rcases ho with ho | ho <;> rw [ho] <;> cases a <;> cases b <;> rfl

private theorem restricted_size {n : Nat} {f : (Fin n → Bool) → Bool}
    {C : Circuit} (hC : isMinimalCanon n f C)
    (env : List Sym) (t : (Fin n → Bool) → (Fin n → Bool))
    (hlen : env.length = n)
    (hwf : ∀ s ∈ env, ∀ u, s = .wire u → u < n + ([] : List Gate).length)
    (he : ∀ (x : Fin n → Bool) (u : Nat), u < n →
      evalSym (List.ofFn x) (env.getD u (.const false)) = (List.ofFn (t x)).getD u false)
    (A : Finset Nat)
    (hA : ∀ d ∈ A, d < C.gates.length ∧ (restricted C n env).2.2.getD d false = false) :
    HasCircuitSize n (fun x => f (t x))
      (if ((restricted C n env).1.getD C.output (.const false)).isConst
       then 1 else max 1 (C.gates.length - A.card)) := by
  let r := restricted C n env
  obtain ⟨hfit, _, hout, hf, _⟩ := hC
  have hprops := simpRun_props n noOverride C.gates 0 env [] [] hfit
    (by intro k g hk; simp at hk) hwf (by intro _ _ _ _ h; cases h) rfl
  rcases hprops with ⟨hlenEnv, hlenEm, hlenOut, hcanonOut, _, _, _⟩
  have hsound (x : Fin n → Bool) :
      evalSym (Circuit.wires {gates := r.2.1, output := 0} (List.ofFn x))
        (r.1.getD C.output (.const false)) = f (t x) := by
    rw [← hf (t x)]
    have hs := simpRun_sound_skip n none noOverride C.gates 0 env [] []
      (List.ofFn (t x)) (List.ofFn x) hfit
      (by simp [hlen]) (by simp) hwf (by intro _ _ _ _ h; cases h)
      (by intro u hu _; exact he x u (by rwa [hlen] at hu))
      (by intro _ _ _ _; simp) (by intro _ _ _ _ _ h; cases h)
    exact hs C.output (by rw [hlenEnv, hlen]; exact hout) (by simp)
  change HasCircuitSize n (fun x => f (t x))
    (if (r.1.getD C.output (.const false)).isConst then 1 else max 1 (C.gates.length - A.card))
  cases hs : r.1.getD C.output (.const false) with
  | const b =>
    have hfun : (fun x => f (t x)) = fun _ => b := by
      funext x
      have hx := hsound x
      rw [hs] at hx
      exact hx.symm
    rw [hfun]
    exact const_size_one n b
  | wire w =>
    have hcnt := card_filter_false_le_count r.2.2 A (by
      intro d hd
      rcases hA d hd with ⟨h₁, h₂⟩
      exact ⟨by simpa [r] using (show d < (restricted C n env).2.2.length by
        rw [hlenEm]; simpa using h₁), h₂⟩)
    have hadd := count_true_add_false r.2.2
    have hem : r.2.2.length = C.gates.length := by simpa [r] using hlenEm
    have heq : r.2.1.length = r.2.2.count true := hlenOut
    have hsz : r.2.1.length ≤ C.gates.length - A.card := by omega
    simp only [Sym.isConst, Bool.false_eq_true, if_false]
    refine ⟨{gates := r.2.1, output := w}, ?_, le_trans hsz (le_max_right _ _), ?_⟩
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
      exact isCanonGate_fanInTwo (hcanonOut k _ (List.getElem?_eq_getElem hk))
    · intro x
      have hx := hsound x
      rw [hs] at hx
      exact hx

private theorem single_drop {n k : Nat} {f : (Fin n → Bool) → Bool} {C : Circuit}
    (hC : isMinimalCanon n f C) (hs : C.gates.length ≤ k + 7)
    (i : Fin n) (a : Bool) (A : Finset Nat) (hA : 4 ≤ A.card)
    (hElim : ∀ d ∈ A, d < C.gates.length ∧
      (restricted C n (subEnv n i i a a)).2.2.getD d false = false) :
    HasCircuitSize n (fun x => f (Function.update x i a)) (k + 3) :=
  hasCircuitSize_mono
    (restricted_size hC (subEnv n i i a a) (fun x => Function.update x i a)
      (by simp [subEnv]) (subEnv_wf n i i a a) (subEnv_eval_diagonal n i a) A hElim)
    (by split <;> omega)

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

private theorem single_drop_extra {n k : Nat} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    {C : Circuit} (hC : isMinimalCanon n f C) (hs : C.gates.length ≤ k + 7)
    (i : Fin n) (a : Bool) (A : Finset Nat) (hA : 3 ≤ A.card)
    (hElim : ∀ d ∈ A, d < C.gates.length ∧
      (restricted C n (subEnv n i i a a)).2.2.getD d false = false)
    (floor : Nat)
    (hK : ∃ d ∈ A, floor < d ∧
      ((restricted C n (subEnv n i i a a)).1.getD (n + d) (.const false)).isConst = true)
    (hClosed : ∀ d ∈ A, floor < d → ∀ (e : Nat) (he : e < C.gates.length), e ∈ A →
      (n + d) ∈ C.gates[e].inputs →
      ((restricted C n (subEnv n i i a a)).1.getD (n + d) (.const false)).isConst = true →
      ((restricted C n (subEnv n i i a a)).1.getD (n + e) (.const false)).isConst = true) :
    HasCircuitSize n (fun x => f (Function.update x i a)) (k + 3) := by
  let env := subEnv n i i a a
  let r := restricted C n env
  let K := A.filter fun d => floor < d ∧ (r.1.getD (n + d) (.const false)).isConst = true
  have hKne : K.Nonempty := by
    rcases hK with ⟨d, hd, hfloor, hconst⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hfloor, hconst⟩⟩
  let d := K.max' hKne
  have hdK : d ∈ K := Finset.max'_mem _ _
  obtain ⟨hdA, hdfloor, hdConst⟩ := Finset.mem_filter.mp hdK
  have hdLt := (hElim d hdA).1
  rcases minimal_every_gate_used hn hpf hC d hdLt with he | ⟨e, heLt, hde, hIn⟩
  · have hOut : (r.1.getD C.output (.const false)).isConst = true := he ▸ hdConst
    have h := restricted_size hC env (fun x => Function.update x i a)
      (by simp [env, subEnv]) (subEnv_wf n i i a a) (subEnv_eval_diagonal n i a) A hElim
    change HasCircuitSize n _ (if (r.1.getD C.output (.const false)).isConst then 1
      else max 1 (C.gates.length - A.card)) at h
    rw [if_pos hOut] at h
    exact hasCircuitSize_mono h (by omega)
  · have hNot : e ∉ A := by
      intro he
      have hh := hClosed d hdA hdfloor e heLt he hIn hdConst
      have hle := Finset.le_max' K e (Finset.mem_filter.mpr ⟨he, lt_trans hdfloor hde, hh⟩)
      omega
    apply single_drop hC hs i a (insert e A) (by rw [Finset.card_insert_of_notMem hNot]; omega)
    intro z hz
    rcases Finset.mem_insert.mp hz with hz | hz
    · subst z
      exact ⟨heLt, restricted_elim (by simp [subEnv]) heLt (hC.2.1 e heLt) hIn hdConst⟩
    · exact hElim z hz

private def redirect (dst src : Nat) (g : Gate) : Gate :=
  {g with inputs := g.inputs.map fun u => if u = dst then src else u}

private theorem minimal_no_redirect {n : Nat} {f : (Fin n → Bool) → Bool} (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    {C : Circuit} (hC : isMinimalCanon n f C) {d src : Nat} (hd : d < C.gates.length)
    (hsrc : src ≠ n + d) (hout : C.output ≠ n + d)
    (hcanon : ∀ k (hk : k < C.gates.length), isCanonGate (n + k) (redirect (n + d) src C.gates[k]))
    (hlocal : ∀ (x : Fin n → Bool) k (hk : k < C.gates.length),
      let read := fun u => (C.wires (List.ofFn x)).getD u false
      let g := C.gates[k]
      g.op.eval ((redirect (n + d) src g).inputs.map read) = g.op.eval (g.inputs.map read)) :
    False := by
  let D : Circuit := { C with gates := C.gates.map (redirect (n + d) src) }
  have hs : D.gates.length = C.gates.length := by simp [D]
  have hgate (k : Nat) (hk : k < D.gates.length) :
      D.gates[k] = redirect (n + d) src (C.gates[k]'(by rwa [hs] at hk)) := by simp [D]
  have hcd (k : Nat) (hk : k < D.gates.length) : isCanonGate (n + k) D.gates[k] := by
    rw [hgate]
    exact hcanon k _
  have hagree (x : Fin n → Bool) (w : Nat) (hw : w < n + C.gates.length) :
      (D.wires (List.ofFn x)).getD w false = (C.wires (List.ofFn x)).getD w false := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      by_cases hi : w < n
      · rw [wires_getD_input D _ (by simpa using hi), wires_getD_input C _ (by simpa using hi)]
      · let k := w - n
        have he : w = n + k := by omega
        have hk : k < C.gates.length := by omega
        have hk' : k < D.gates.length := by rwa [hs]
        rw [he, wires_getD_gate_ofFn D x hk' (fun _ hu => isCanonGate_inputs_lt (hcd k hk') hu),
          wires_getD_gate_ofFn C x hk (fun _ hu => isCanonGate_inputs_lt (hC.2.1 k hk) hu)]
        have hm : D.gates[k].inputs.map (fun u => (D.wires (List.ofFn x)).getD u false) =
            D.gates[k].inputs.map (fun u => (C.wires (List.ofFn x)).getD u false) := by
          apply List.map_congr_left
          intro u hu
          have hlt := isCanonGate_inputs_lt (hcd k hk') hu
          exact ih u (by omega) (by omega)
        rw [hm, hgate]
        exact hlocal x k hk
  have hD : isMinimalCanon n f D := by
    refine ⟨?_, hcd, ?_, ?_, ?_⟩
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
      exact isCanonGate_fanInTwo (hcd k hk)
    · simpa [hs, D] using hC.2.2.1
    · intro x
      change (D.wires (List.ofFn x)).getD C.output false = f x
      rw [hagree x C.output hC.2.2.1]
      exact hC.2.2.2.1 x
    · rw [hs]
      exact hC.2.2.2.2
  rcases minimal_every_gate_used hn hpf hD d (by rwa [hs]) with he | ⟨k, hk, _, hm⟩
  · exact hout he
  · rw [hgate] at hm
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hm
    split_ifs at hu <;> contradiction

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

private theorem restricted_ctrl {n : Nat} {C : Circuit} {env : List Sym}
    (hlen : env.length = n) {d p q : Nat} (hd : d < C.gates.length)
    (hc : isCanonGate (n + d) C.gates[d])
    (ho : C.gates[d].op = .and ∨ C.gates[d].op = .or)
    (hi : C.gates[d].inputs = [p, q] ∨ C.gates[d].inputs = [q, p])
    (hp : (restricted C n env).1.getD p (.const false) = .const (ctrlVal C.gates[d].op)) :
    (restricted C n env).1.getD (n + d) (.const false) = .const (ctrlVal C.gates[d].op) := by
  obtain ⟨w, hw, _⟩ := restricted_gate C n env hlen hd
    (fun _ hu => isCanonGate_inputs_lt hc hu)
  rw [hw]
  rcases hi with hi | hi <;>
    rw [hi] <;>
    simp only [List.map_cons, List.map_nil, hp] <;>
    rcases ho with ho | ho <;> rw [ho] <;>
    cases (restricted C n env).1.getD q (.const false) with
    | const b => cases b <;> rfl
    | wire v => rfl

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

private abbrev PairTruth := Bool × Bool × Bool × Bool

private def truth (f : Bool → Bool → Bool) : PairTruth :=
  (f false false, f false true, f true false, f true true)

private def pairUnary (f : Bool → Bool) : PairTruth → PairTruth
  | (a,b,c,d) => (f a, f b, f c, f d)

private def pairBinary (f : Bool → Bool → Bool) : PairTruth → PairTruth → PairTruth
  | (a,b,c,d), (e,g,h,i) => (f a e, f b g, f c h, f d i)

private def balanced : PairTruth → Bool
  | (a,b,c,d) => decide (a.toNat + b.toNat + c.toNat + d.toNat = 2)

private def pairStart : List PairTruth := [(false,false,true,true), (false,true,false,true)]

private abbrev PairStep := PairTruth × List PairTruth

private def pairSteps (W : List PairTruth) : List PairStep :=
  ((W.map fun u => (pairUnary Bool.not u, [u])) ++
    W.flatMap (fun u => W.flatMap (fun v =>
      [(pairBinary Bool.and u v, [u,v]), (pairBinary Bool.or u v, [u,v])]))).filter
    (fun step => !(W.contains step.1) && step.1 != (false,false,false,false) &&
      step.1 != (true,true,true,true))

private def pairGood (step : PairStep) : Bool :=
  !balanced step.1 || step.2.all balanced

private theorem pair_three_computation :
    (pairSteps pairStart).all (fun h₁ => pairGood h₁ &&
      (pairSteps (h₁.1 :: pairStart)).all (fun h₂ => pairGood h₂ &&
        (pairSteps (h₂.1 :: h₁.1 :: pairStart)).all pairGood)) = true := by
  decide

private theorem pair_three_balanced
    (p q r : PairStep)
    (hp : p ∈ pairSteps pairStart)
    (hq : q ∈ pairSteps (p.1 :: pairStart))
    (hr : r ∈ pairSteps (q.1 :: p.1 :: pairStart)) :
    pairGood p = true ∧ pairGood q = true ∧ pairGood r = true := by
  have hp' := List.all_eq_true.mp pair_three_computation p hp
  simp only [Bool.and_eq_true] at hp'
  have hq' := List.all_eq_true.mp hp'.2 q hq
  simp only [Bool.and_eq_true] at hq'
  exact ⟨hp'.1, hq'.1, List.all_eq_true.mp hq'.2 r hr⟩

private theorem truth_eq_iff {f g : Bool → Bool → Bool} :
    truth f = truth g ↔ ∀ a b, f a b = g a b := by
  constructor
  · intro h a b
    simp only [truth, Prod.mk.injEq] at h
    cases a <;> cases b <;> tauto
  · intro h
    simp [truth, h]

private theorem truth_unbalanced {f : Bool → Bool → Bool} :
    balanced (truth f) = false ↔
    ∃ c : Bool, ((Finset.univ : Finset (Bool × Bool)).filter
      (fun p => f p.1 p.2 = c)).card ≥ 3 := by
  generalize hT : truth f = tab
  obtain ⟨a, b, c, d⟩ := tab
  let f' := fun x y : Bool => if x then if y then d else c else if y then b else a
  have hff : f = f' := by
    funext x y
    exact (truth_eq_iff (g := f')).mp (by rw [hT]; rfl) x y
  rw [hff]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem pairSteps_of_gate (W : List PairTruth) (g : Gate) (lim : Nat)
    (hcan : isCanonGate lim g) (v : Nat → Bool → Bool → Bool) (f : Bool → Bool → Bool)
    (heval : ∀ a b, f a b = g.op.eval (g.inputs.map fun u => v u a b))
    (hin : ∀ u ∈ g.inputs, truth (v u) ∈ W)
    (hnovel : truth f ∉ W)
    (hzero : truth f ≠ (false,false,false,false))
    (hone : truth f ≠ (true,true,true,true)) :
    (truth f, g.inputs.map fun u => truth (v u)) ∈ pairSteps W := by
  have hn : W.contains (truth f) = false := by simpa using hnovel
  apply List.mem_filter.mpr
  refine ⟨?_, by simp [hnovel, hzero, hone]⟩
  rcases hcan with ⟨hop, u, _, hins⟩ | ⟨hop, u, w, _, _, _, hins⟩
  · have hf : truth f = pairUnary Bool.not (truth (v u)) := by
      simp [truth, pairUnary, heval, hop, hins, GateOp.eval]
    rw [hins]
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨truth (v u), hin u (by simp [hins]), by simp [hf]⟩
  · rw [hins]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨truth (v u), hin u (by simp [hins]), List.mem_flatMap.mpr ?_⟩
    refine ⟨truth (v w), hin w (by simp [hins]), ?_⟩
    rcases hop with hop | hop
    · have hf : truth f = pairBinary Bool.and (truth (v u)) (truth (v w)) := by
        simp [truth, pairBinary, heval, hop, hins, GateOp.eval]
      simp [hf]
    · have hf : truth f = pairBinary Bool.or (truth (v u)) (truth (v w)) := by
        simp [truth, pairBinary, heval, hop, hins, GateOp.eval]
      simp [hf]

private theorem three_exit_relay
    (E R : Finset Nat) (K : Nat → Prop) (edge : Nat → Nat → Prop)
    (hE : E.card = 3) (hR : R.card ≤ 2) (hdisj : Disjoint E R)
    (hback : ∀ {a b}, edge a b → a < b)
    (hin : ∀ {z a b c}, edge a z → edge b z → edge c z →
      a = b ∨ a = c ∨ b = c)
    (hEK : ∀ e ∈ E, K e)
    (hjoin : ∀ {z a b}, a ≠ b → K a → K b → edge a z → edge b z → K z)
    (hused : ∀ z, K z → (z ∈ E ∨ z ∈ R) → ∃ u, edge z u)
    (hclass : ∀ {a z}, K a → (a ∈ E ∨ a ∈ R) → edge a z → z ∈ E ∨ z ∈ R)
    (hEsc : ∀ e ∈ E, ∃ z ∈ R, edge e z) :
    ∃ a b c d h : Nat, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ E = {a,b,c} ∧ R = {d,h} ∧
      d ≠ h ∧ edge a d ∧ edge b d ∧ edge d c ∧ edge c h ∧
      (∀ {u v}, (u ∈ E ∨ u = d) → (v ∉ E ∧ v ≠ d) → edge u v → u = c ∧ v = h) := by
  classical
  let target (e : Nat) : Nat := if he : e ∈ E then (hEsc e he).choose else 0
  have ht (e : Nat) (he : e ∈ E) : target e ∈ R ∧ edge e (target e) := by
    simp only [target, dif_pos he]
    exact (hEsc e he).choose_spec
  obtain ⟨a, ha, b, hb, hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by omega : R.card < E.card)
      (f := target) (fun e he => (ht e he).1)
  let d := target a
  have haD : edge a d := (ht a ha).2
  have hbD : edge b d := by
    change edge b (target a)
    rw [heq]
    exact (ht b hb).2
  have hdR : d ∈ R := (ht a ha).1
  have hTwo : ({a,b} : Finset Nat) ⊆ E := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hTwoCard : ({a,b} : Finset Nat).card = 2 := by simp [hab]
  obtain ⟨c, hc, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by omega : ({a,b} : Finset Nat).card < E.card)
  have hac : a ≠ c := by intro he; subst c; exact hcn (by simp)
  have hbc : b ≠ c := by intro he; subst c; exact hcn (by simp)
  have hEE : E = {a,b,c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    · simp [hE, hab, hac, hbc]
  let h := target c
  have hcH : edge c h := (ht c hc).2
  have hhR : h ∈ R := (ht c hc).1
  have hdh : d ≠ h := by
    intro he
    have hcD : edge c d := by rw [he]; exact hcH
    rcases hin haD hbD hcD with h | h | h <;> contradiction
  have hRR : R = {d,h} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · simpa [hdh] using hR
  have hdK := hjoin hab (hEK a ha) (hEK b hb) haD hbD
  obtain ⟨u, hu⟩ := hused d hdK (Or.inr hdR)
  have hu' := hclass hdK (Or.inr hdR) hu
  simp only [hEE, hRR, Finset.mem_insert, Finset.mem_singleton] at hu'
  have hdFact : edge d c ∨ edge d h := by
    rcases hu' with (rfl | rfl | rfl) | (he | rfl)
    · have := hback haD; have := hback hu; omega
    · have := hback hbD; have := hback hu; omega
    · exact Or.inl hu
    · have := hback hu; omega
    · exact Or.inr hu
  have hdhLt : d < h :=
    hdFact.elim (fun he => lt_trans (hback he) (hback hcH)) (fun he => hback he)
  have hhK : ¬ K h := by
    intro hhK
    obtain ⟨z, hz⟩ := hused h hhK (Or.inr hhR)
    have hzz := hclass hhK (Or.inr hhR) hz
    simp only [hEE, hRR, Finset.mem_insert, Finset.mem_singleton] at hzz
    have hza := hback haD
    have hzb := hback hbD
    have hzc := hback hcH
    have hzh := hback hz
    rcases hzz with (he | he | he) | (he | he) <;> omega
  have hcNeD : c ≠ d := fun he => Finset.disjoint_left.mp hdisj hc (he ▸ hdR)
  have hdC : edge d c := hdFact.resolve_right
    (fun he => hhK (hjoin hcNeD (hEK c hc) hdK hcH he))
  refine ⟨a,b,c,d,h,hab,hac,hbc,hEE,hRR,hdh,haD,hbD,hdC,hcH,?_⟩
  intro u v hu hv he
  have huK : K u := hu.elim (hEK u) (fun h => h ▸ hdK)
  have hu' : u ∈ E ∨ u ∈ R := by
    rcases hu with he | rfl
    · exact Or.inl he
    · exact Or.inr hdR
  have hvR := (hclass huK hu' he).resolve_left hv.1
  have hvH : v = h := by
    simpa [hRR, hv.2] using hvR
  subst v
  refine ⟨?_, rfl⟩
  by_contra hcNe
  exact hhK (hjoin hcNe huK (hEK c hc) he hcH)

set_option maxHeartbeats 2000000 in
private theorem solve_7554 (n : Nat) (f : (Fin n → Bool) → Bool) (hn : 4 ≤ n)
    (hpf : ∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool),
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) =
      (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) →
      a₁ = a₂ ∧ b₁ = b₂)
    (k : Nat) (hk1 : 1 ≤ k) (hsize : HasCircuitSize n f (k + 7)) :
    (∃ (i : Fin n) (a : Bool), HasCircuitSize n (fun x => f (Function.update x i a)) (k + 3)) ∨
    (∃ (i j : Fin n) (a b : Bool), i < j ∧ HasCircuitSize n
      (fun x => f (Function.update (Function.update x i a) j b)) k) := by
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
  have hNot_S3_E2 : ¬ (Sset.card = 3 ∧ Eset.card = 2) := by
    rintro ⟨hS3, hE2⟩
    let u := Sset.min' ⟨g0, hg0MemS⟩
    have hu : u ∈ Sset := Finset.min'_mem _ _
    have hB : (Sset.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hS3]
    obtain ⟨v₁, w₁, hne, hEq⟩ := Finset.card_eq_two.mp hB
    let v := min v₁ w₁
    let w := max v₁ w₁
    have hVW : ({v,w} : Finset Nat) = {v₁,w₁} := by
      rcases le_total v₁ w₁ with h | h
      · simp [v, w, min_eq_left h, max_eq_right h]
      · simp [v, w, min_eq_right h, max_eq_left h, Finset.pair_comm]
    have hEF : Sset.erase u = {v,w} := hEq.trans hVW.symm
    have hv : v ∈ Sset.erase u := by simp [hEF]
    have hw : w ∈ Sset.erase u := by simp [hEF]
    have huv : u < v := lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hv))
      (Ne.symm (Finset.ne_of_mem_erase hv))
    have hvw : v < w := by dsimp [v, w]; omega
    have hS : Sset = {u,v,w} := by rw [← Finset.insert_erase hu, hEF]
    let wt := fun p => truth (valP p)
    have hpair (p : Nat) (h : p < n + s) (hp : pf.getD p false = true) (x : Fin n → Bool) :
        (C.wires (List.ofFn x)).getD p false = valP p (x i) (x j) := by
      simpa only [Function.update_eq_self] using hValP_indep (x i) (x j) x p h hp
    have hstartI : wt i.val = (false,false,true,true) := by
      have hh (a b : Bool) : valP i.val a b = a := by
        unfold valP
        rw [wires_getD_input C _ (by simp [i.isLt])]
        simp [List.getD_eq_getElem?_getD, i.isLt, Function.update_of_ne (ne_of_lt hij)]
      simp [wt, truth, hh]
    have hstartJ : wt j.val = (false,true,false,true) := by
      have hh (a b : Bool) : valP j.val a b = b := by
        unfold valP
        rw [wires_getD_input C _ (by simp [j.isLt])]
        simp [List.getD_eq_getElem?_getD, j.isLt]
      simp [wt, truth, hh]
    have huLt : u < s := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    have hvLt : v < s := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).1
    have hwLt : w < s := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).1
    let desc (d : Nat) (hd : d < s) : PairStep :=
      (wt (n + d), C.gates[d].inputs.map wt)
    have hpClass (d : Nat) (hd : d < s) (hdS : d ∈ Sset) (p : Nat)
        (h : p ∈ C.gates[d].inputs) :
        p = i.val ∨ p = j.val ∨ ∃ g ∈ Sset, g < d ∧ p = n + g := by
      have hP := (Finset.mem_filter.mp hdS).2
      rw [hpfGate d hd] at hP
      have hp := List.all_eq_true.mp hP p h
      have hlt := hbackAll d hd p h
      by_cases hh : p < n
      · rw [hpfIn p hh, decide_eq_true_eq] at hp
        exact hp.elim Or.inl (Or.inr ∘ Or.inl)
      · let g := p - n
        have hg : p = n + g := by omega
        have hgs : g < s := by omega
        refine Or.inr (Or.inr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgs, ?_⟩, by omega, hg⟩)
        rwa [← hg]
    have hstep (d : Nat) (hd : d < s) (hdS : d ∈ Sset) (L : List Nat)
        (hL : ∀ g ∈ L, g ∈ Sset ∧ g < d)
        (hprior : ∀ g ∈ Sset, g < d → g ∈ L) :
        desc d hd ∈ pairSteps ((L.map fun g => wt (n + g)) ++ pairStart) := by
      have hdP := (Finset.mem_filter.mp hdS).2
      apply pairSteps_of_gate _ _ (n + d) (hcanon d hd) valP
      · intro a b
        exact wires_getD_gate_ofFn C _ hd (hbackAll d hd)
      · intro p hp
        rcases hpClass d hd hdS p hp with rfl | rfl | ⟨g, hg, hgd, rfl⟩
        · change wt i.val ∈ _
          exact List.mem_append_right _ (by simp [pairStart, hstartI])
        · change wt j.val ∈ _
          exact List.mem_append_right _ (by simp [pairStart, hstartJ])
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hprior g hg hgd, rfl⟩)
      · intro hm
        have hNo (p : Nat) (hp : p < n + d) (hpP : pf.getD p false = true)
            (he : wt p = wt (n + d)) : False := by
          apply minimal_no_redundant_wire hn hpf hC d hd p hp
          intro x
          rw [hpair _ (by omega) hdP, hpair _ (by omega) hpP]
          exact (truth_eq_iff.mp he _ _).symm
        rcases List.mem_append.mp hm with hh | hh
        · obtain ⟨g, hg, hgEq⟩ := List.mem_map.mp hh
          obtain ⟨hgS, hgLt⟩ := hL g hg
          exact hNo (n + g) (by omega) (Finset.mem_filter.mp hgS).2 hgEq
        · simp only [pairStart, List.mem_cons, List.mem_nil_iff, or_false] at hh
          rcases hh with hh | hh
          · exact hNo i.val (by have := i.isLt; omega) (by rw [hpfIn i.val i.isLt]; simp)
              (hstartI.trans hh.symm)
          · exact hNo j.val (by have := j.isLt; omega) (by rw [hpfIn j.val j.isLt]; simp)
              (hstartJ.trans hh.symm)
      · intro he
        apply minimal_no_const_gate hn hpf hC d hd false
        intro x
        rw [hpair _ (by omega) hdP]
        exact (truth_eq_iff (g := fun _ _ => false)).mp he _ _
      · intro he
        apply minimal_no_const_gate hn hpf hC d hd true
        intro x
        rw [hpair _ (by omega) hdP]
        exact (truth_eq_iff (g := fun _ _ => true)).mp he _ _
    have huStep : desc u huLt ∈ pairSteps pairStart := by
      exact hstep u huLt hu [] (by simp) (by
        intro g hg hlt
        have h := Finset.min'_le Sset g hg
        omega)
    have hvStep : desc v hvLt ∈ pairSteps (wt (n + u) :: pairStart) := by
      exact hstep v hvLt (Finset.mem_of_mem_erase hv) [u] (by simpa using ⟨hu, huv⟩) (by
        intro g hg hlt
        simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl
        · simp
        · omega
        · omega)
    have hwStep : desc w hwLt ∈ pairSteps (wt (n + v) :: wt (n + u) :: pairStart) := by
      exact hstep w hwLt (Finset.mem_of_mem_erase hw) [v,u] (by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨Finset.mem_of_mem_erase hv, hvw⟩
        · exact ⟨hu, lt_trans huv hvw⟩) (by
        intro g hg hlt
        simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl | rfl
        · simp
        · simp
        · omega)
    obtain ⟨huGood, hvGood, hwGood⟩ :=
      pair_three_balanced _ _ _ huStep hvStep hwStep
    have hGood (d : Nat) (hd : d < s) (hdS : d ∈ Sset) : pairGood (desc d hd) = true := by
      simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hdS
      rcases hdS with rfl | rfl | rfl <;> assumption
    let U := Sset.filter fun g => balanced (wt (n + g)) = false
    have hU : U.Nonempty := ⟨g0, Finset.mem_filter.mpr ⟨hg0MemS, truth_unbalanced.mpr hg0_unbal⟩⟩
    let d := U.max' hU
    have hdU := Finset.max'_mem U hU
    have ⟨hdS, hdub⟩ := Finset.mem_filter.mp hdU
    have hdP := (Finset.mem_filter.mp hdS).2
    have hnouse (z : Nat) (hzS : z ∈ Sset) : n + d ∉ C.gates[z]!.inputs := by
      intro he
      have hzLt : z < s := Finset.mem_range.mp (Finset.mem_filter.mp hzS).1
      rw [hbang z hzLt] at he
      have hdz : d < z := by have := hbackAll z hzLt (n + d) he; omega
      have hzGood := hGood z hzLt hzS
      have hzBal : balanced (wt (n + z)) = true := by
        cases hb : balanced (wt (n + z))
        · exact False.elim ((not_le_of_gt hdz) (Finset.le_max' U z (Finset.mem_filter.mpr ⟨hzS, hb⟩)))
        · rfl
      simp only [pairGood, desc, hzBal, Bool.not_true, Bool.false_or] at hzGood
      have h := List.all_eq_true.mp hzGood _ (List.mem_map.mpr ⟨n + d, he, rfl⟩)
      rw [hdub] at h
      cases h
    obtain ⟨e, heE, heIn⟩ := hGateUsedOutS d hdS hnouse
    exact hE2_no_unbal hE2 e heE (n + d) heIn hdP (truth_unbalanced.mp hdub)
  have hSEge4 : 4 ≤ (Sset ∪ Eset).card := by
    rw [Finset.card_union_of_disjoint hDisjSE]
    by_contra hlt4
    have : (Sset.card = 1 ∧ Eset.card = 2) ∨ (Sset.card = 2 ∧ Eset.card = 2) := by omega
    rcases this with h | h
    · exact hNot_S1_E2 h
    · exact hNot_S2_E2 h
  have hSomeExtra : ∃ a b,
      HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b))
        (max 1 (s - ((Sset ∪ Eset).card + 1))) := by
    have hNE : Eset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hNE
    obtain ⟨heLt, _, p, q, hpLt, _, hpP, _, hins⟩ := hE_struct e he
    have hpIn : p ∈ C.gates[e].inputs := by rcases hins with hh | hh <;> simp [hh]
    have hv : ∃ a b, valP p a b = ctrlVal C.gates[e].op := by
      by_contra! h
      let c := Bool.not (ctrlVal C.gates[e].op)
      have hConst (x : Fin n → Bool) : (C.wires (List.ofFn x)).getD p false = c := by
        have hsame : Function.update (Function.update x i (x i)) j (x j) = x := by simp
        rw [← hsame, hValP_indep (x i) (x j) x p (by omega) hpP]
        have hh := h (x i) (x j)
        change valP p (x i) (x j) = Bool.not (ctrlVal C.gates[e].op)
        cases h₁ : valP p (x i) (x j) <;> cases h₂ : ctrlVal C.gates[e].op <;>
          simp [h₁, h₂] at hh <;> rfl
      by_cases hpn : p < n
      · have h0 := hConst (fun _ => Bool.not c)
        rw [wires_getD_input C _ (by simpa using hpn)] at h0
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hpn, dite_true,
          Option.getD_some] at h0
        cases hc : c <;> simp [hc] at h0
      · let g := p - n
        have hg : g < s := by omega
        have hgEq : n + g = p := by omega
        exact minimal_no_const_gate hn hpf hC g hg c (fun x => by rw [hgEq]; exact hConst x)
    obtain ⟨a, b, hab⟩ := hv
    let r := restricted C n (subEnv n i j a b)
    let K := Eset.filter (fun d => (r.1.getD (n + d) (.const false)).isConst = true)
    have hK : K.Nonempty :=
      ⟨e, Finset.mem_filter.mpr ⟨he, hSubConstCtrl a b e he heLt p hpIn hpP hab⟩⟩
    let d := K.max' hK
    have hdK : d ∈ K := Finset.max'_mem K hK
    have ⟨hdE, hdConst⟩ := Finset.mem_filter.mp hdK
    have hdLt : d < s := Finset.mem_range.mp (Finset.mem_filter.mp hdE).1
    have hdNotP := (Finset.mem_filter.mp hdE).2.1
    refine ⟨a, b, ?_⟩
    rcases minimal_every_gate_used hn hpf hC d hdLt with houtEq | ⟨z, hzLt, hdz, hzIn⟩
    · rcases hSubRun a b with ⟨_, _, _, _, hsound⟩
      cases houtSym : r.1.getD C.output (.const false) with
      | const v =>
        have hh : (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) =
            (fun _ => v) := by
          funext x
          rw [← heval (Function.update (Function.update x i a) j b)]
          have hx := hsound x C.output houtLt
          change evalSym _ (r.1.getD C.output (.const false)) = _ at hx
          rw [houtSym] at hx
          exact hx.symm
        rw [hh]
        exact hasCircuitSize_mono (const_size_one n v) (le_max_left _ _)
      | wire v =>
        rw [← houtEq, houtSym] at hdConst
        cases hdConst
    · have hzS : z ∉ Sset := by
        intro hz
        have hP := (Finset.mem_filter.mp hz).2
        rw [hpfGate z hzLt] at hP
        have hb := List.all_eq_true.mp hP (n + d) hzIn
        rw [hdNotP] at hb
        cases hb
      have hzE : z ∉ Eset := by
        intro hz
        have hb := hSubConstBothE a b z hz hzLt (n + d) hzIn hdNotP hdConst
        exact (not_le_of_gt hdz) (Finset.le_max' K z (Finset.mem_filter.mpr ⟨hz, hb⟩))
      have hzSE : z ∉ Sset ∪ Eset := by simp [hzS, hzE]
      have hh := hSubSizeOfElim a b (insert z (Sset ∪ Eset)) (by
        intro t ht
        rw [Finset.mem_insert, Finset.mem_union] at ht
        rcases ht with ht | ht | ht
        · subst t
          exact ⟨hzLt, hSubElimConstIn a b z hzLt ⟨n + d, hzIn, hdConst⟩⟩
        · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp ht).1, hSubElimS a b t ht⟩
        · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp ht).1, hSubElimE a b t ht⟩)
      simpa only [Finset.card_insert_of_notMem hzSE] using hh
  have hS2E3 (hS2 : Sset.card = 2) (_hE3 : Eset.card = 3) :
      ∃ t a, HasCircuitSize n (fun x => f (Function.update x t a)) (k + 3) := by
    obtain ⟨x₁, x₂, hx, hS⟩ := Finset.card_eq_two.mp hS2
    have hexG1 : ∃ g1 ∈ Sset, g1 ≠ g0 ∧ Sset = {g0, g1} := by
      have hm : g0 ∈ ({x₁, x₂} : Finset Nat) := by rw [← hS]; exact hg0MemS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ⟨x₂, by rw [hS]; simp, Ne.symm hx, hS⟩
      · exact ⟨x₁, by rw [hS]; simp, hx, by rw [hS, Finset.pair_comm]⟩
    obtain ⟨g1, hg1S, hg1Ne, hSpair⟩ := hexG1
    have hg1Lt : g1 < s := Finset.mem_range.mp (Finset.mem_filter.mp hg1S).1
    have hg1P : pf.getD (n + g1) false = true := (Finset.mem_filter.mp hg1S).2
    have hClass (p : Nat) (hp : p < n + s) (hpP : pf.getD p false = true) :
        p = i.val ∨ p = j.val ∨ p = n + g0 ∨ p = n + g1 := by
      by_cases hn' : p < n
      · rw [hpfIn p hn', decide_eq_true_eq] at hpP
        exact hpP.elim Or.inl (Or.inr ∘ Or.inl)
      · let d := p - n
        have hd : n + d = p := by omega
        have hm : d ∈ Sset := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by rwa [hd]⟩
        rw [hSpair, Finset.mem_insert, Finset.mem_singleton] at hm
        exact Or.inr (Or.inr (hm.imp (by intro h; omega) (by intro h; omega)))
    have hExit (e : Nat) (he : e ∈ Eset) :
        ∃ p ∈ C.gates[e]!.inputs, pf.getD p false = true := by
      obtain ⟨heLt, _, p, q, _, _, hp, _, hi⟩ := hE_struct e he
      exact ⟨p, by rw [hbang e heLt]; rcases hi with hi | hi <;> simp [hi], hp⟩
    have hExitUnique (e : Nat) (he : e ∈ Eset) (p q : Nat)
        (hp : p ∈ C.gates[e]!.inputs) (hq : q ∈ C.gates[e]!.inputs)
        (hpP : pf.getD p false = true) (hqP : pf.getD q false = true) : p = q := by
      obtain ⟨heLt, _, u, v, _, _, _, hv, hi⟩ := hE_struct e he
      have hUnique (w : Nat) (hw : w ∈ C.gates[e]!.inputs)
          (hwP : pf.getD w false = true) : w = u := by
        rw [hbang e heLt] at hw
        have hh : w = u ∨ w = v := by
          rcases hi with hh | hh
          · simpa only [hh, List.mem_cons, List.not_mem_nil, or_false] using hw
          · simp only [hh, List.mem_cons, List.not_mem_nil, or_false] at hw
            exact hw.symm
        rcases hh with rfl | rfl
        · rfl
        · rw [hv] at hwP
          cases hwP
      exact (hUnique p hp hpP).trans (hUnique q hq hqP).symm
    have hExitClass (e : Nat) (he : e ∈ Eset) (p : Nat)
        (hp : p ∈ C.gates[e]!.inputs) (hpP : pf.getD p false = true) :
        p = i.val ∨ p = j.val ∨ p = n + g0 ∨ p = n + g1 := by
      have heLt : e < s := Finset.mem_range.mp (Finset.mem_filter.mp he).1
      rw [hbang e heLt] at hp
      have hh := hbackAll e heLt p hp
      exact hClass p (by omega) hpP
    have hOut0 (hno : n + g0 ∉ C.gates[g1].inputs) :
        ∃ e ∈ Eset, n + g0 ∈ C.gates[e]!.inputs := by
      apply hGateUsedOutS g0 hg0MemS
      intro d hd
      rw [hSpair, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · rw [hbang _ hg0Lt]
        exact fun hm => (Nat.lt_irrefl _) (hbackAll _ hg0Lt _ hm)
      · rwa [hbang _ hg1Lt]
    have hOut1 (hlt : g0 < g1) : ∃ e ∈ Eset, n + g1 ∈ C.gates[e]!.inputs := by
      apply hGateUsedOutS g1 hg1S
      intro d hd hm
      rw [hSpair, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · rw [hbang _ hg0Lt] at hm
        have hh := hbackAll _ hg0Lt _ hm
        omega
      · rw [hbang _ hg1Lt] at hm
        exact (Nat.lt_irrefl _) (hbackAll _ hg1Lt _ hm)
    let R (t : Fin n) (a : Bool) (w : Nat) : Sym :=
      (restricted C n (subEnv n t t a a)).1.getD w (.const false)
    have hInput (t : Fin n) (a : Bool) : R t a t.val = .const a := restricted_input t a
    have hNotSym (t : Fin n) (a : Bool) (d p : Nat) (hd : d < s)
        (hop : C.gates[d].op = .not) (hi : C.gates[d].inputs = [p]) (b : Bool)
        (hp : R t a p = .const b) : R t a (n + d) = .const (!b) := by
      obtain ⟨w, hw, _⟩ := restricted_gate C n (subEnv n t t a a)
        (by simp [subEnv]) hd (hbackAll d hd)
      change R t a (n + d) = (simpGate w C.gates[d].op (C.gates[d].inputs.map (R t a))).1 at hw
      rw [hw, hop, hi, List.map_cons, List.map_nil, hp]
      rfl
    have hCtrl (t : Fin n) (a : Bool) (d p q : Nat) (hd : d < s)
        (hop : C.gates[d].op = .and ∨ C.gates[d].op = .or)
        (hi : C.gates[d].inputs = [p,q] ∨ C.gates[d].inputs = [q,p])
        (hp : R t a p = .const (ctrlVal C.gates[d].op)) :
        R t a (n + d) = .const (ctrlVal C.gates[d].op) :=
      restricted_ctrl (by simp [subEnv]) hd (hcanon d hd) hop hi hp
    let K (t : Fin n) (a : Bool) := Eset.filter fun e =>
      ∃ p ∈ C.gates[e]!.inputs, (R t a p).isConst = true
    have hMemK (t : Fin n) (a : Bool) (e p : Nat) (he : e ∈ Eset)
        (hp : p ∈ C.gates[e]!.inputs) (hc : (R t a p).isConst = true) : e ∈ K t a :=
      Finset.mem_filter.mpr ⟨he, p, hp, hc⟩
    have hTwoK (t : Fin n) (a : Bool) (e d : Nat) (hne : e ≠ d)
        (he : e ∈ K t a) (hd : d ∈ K t a) : 2 ≤ (K t a).card := by
      have hle : ({e,d} : Finset Nat).card ≤ (K t a).card := Finset.card_le_card (by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
      simpa [hne] using hle
    have hKill (t : Fin n) (a : Bool)
        (h0 : ∃ p ∈ C.gates[g0].inputs, (R t a p).isConst = true)
        (h1 : ∃ p ∈ C.gates[g1].inputs, (R t a p).isConst = true)
        (hK : 2 ≤ (K t a).card) :
        ∃ t a, HasCircuitSize n (fun x => f (Function.update x t a)) (k + 3) := by
      have hDis : Disjoint Sset (K t a) := Finset.disjoint_left.mpr fun _ hz hw =>
        Finset.disjoint_left.mp hDisjSE hz (Finset.mem_filter.mp hw).1
      refine ⟨t, a, single_drop hC (by have := hCszLe; omega) t a (Sset ∪ K t a) ?_ ?_⟩
      · rw [Finset.card_union_of_disjoint hDis, hS2]
        omega
      · intro d hd
        rcases Finset.mem_union.mp hd with hd | hd
        · rw [hSpair, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · obtain ⟨p, hp, hc⟩ := h0
            exact ⟨hg0Lt, restricted_elim (by simp [subEnv]) hg0Lt (hcanon _ _) hp hc⟩
          · obtain ⟨p, hp, hc⟩ := h1
            exact ⟨hg1Lt, restricted_elim (by simp [subEnv]) hg1Lt (hcanon _ _) hp hc⟩
        · obtain ⟨he, p, hp, hc⟩ := Finset.mem_filter.mp hd
          have hdLt : d < s := Finset.mem_range.mp (Finset.mem_filter.mp he).1
          rw [hbang d hdLt] at hp
          exact ⟨hdLt, restricted_elim (by simp [subEnv]) hdLt (hcanon _ _) hp hc⟩
    have hCtrl0 (t : Fin n) (ht : t = i ∨ t = j) : ∃ a,
        (∃ p ∈ C.gates[g0].inputs, (R t a p).isConst = true) ∧
        (R t a (n + g0)).isConst = true := by
      let c := ctrlVal C.gates[g0].op
      have hLit (p : Nat) (fl : Bool)
          (hdesc : (fl = false ∧ p = t.val) ∨ (fl = true ∧ ∃ d < g0,
            p = n + d ∧ C.gates[d]!.op = .not ∧ C.gates[d]!.inputs = [t.val])) :
          R t (xor c fl) p = .const c := by
        rcases hdesc with ⟨rfl, rfl⟩ | ⟨rfl, d, hd, rfl, hop, hi⟩
        · simpa only [Bool.xor_false] using hInput t c
        · have hdLt := lt_trans hd hg0Lt
          rw [hbang d hdLt] at hop hi
          rw [hNotSym t (xor c true) d t.val hdLt hop hi _ (hInput t (xor c true))]
          cases c <;> rfl
      have htR : t = r1 ∨ t = r2 := by
        rcases hr1ij with h1 | h1 <;> rcases hr2ij with h2 | h2
        · exact False.elim (hr1r2Ne (h1.trans h2.symm))
        · exact ht.imp (fun h => h.trans h1.symm) (fun h => h.trans h2.symm)
        · exact (ht.imp (fun h => h.trans h2.symm) (fun h => h.trans h1.symm)).symm
        · exact False.elim (hr1r2Ne (h1.trans h2.symm))
      rcases htR with h | h
      · have hp := hLit u0 fl1 (by rw [h]; exact hr1Desc)
        refine ⟨xor c fl1, ⟨u0, by simp [hg0Ins], by rw [hp]; rfl⟩, ?_⟩
        rw [hCtrl t _ g0 u0 v0 hg0Lt hg0Op (Or.inl hg0Ins) hp]
        rfl
      · have hp := hLit v0 fl2 (by rw [h]; exact hr2Desc)
        refine ⟨xor c fl2, ⟨v0, by simp [hg0Ins], by rw [hp]; rfl⟩, ?_⟩
        rw [hCtrl t _ g0 v0 u0 hg0Lt hg0Op (Or.inr hg0Ins) hp]
        rfl
    -- An exposed unbalanced core wire requires a second exit not sourced by
    -- the sole unfixed raw input, if the whole core becomes constant.
    have hUnbalK (t q : Fin n) (a : Bool)
        (htq : (t = i ∧ q = j) ∨ (t = j ∧ q = i))
        (h0 : (R t a (n + g0)).isConst = true) (h1 : (R t a (n + g1)).isConst = true)
        (e p : Nat) (he : e ∈ Eset) (hp : p ∈ C.gates[e]!.inputs)
        (hpP : pf.getD p false = true) (hpC : (R t a p).isConst = true)
        (hu : ∃ c : Bool, ((Finset.univ : Finset (Bool × Bool)).filter
          (fun z => valP p z.1 z.2 = c)).card ≥ 3) : 2 ≤ (K t a).card := by
      by_contra hlt
      have heK := hMemK t a e p he hp hpC
      obtain ⟨a₁, b₁, a₂, b₂, hne, hpEq, hqEq⟩ :=
        unbalanced_no_inj_two (valP p) (valP q.val) hu
      have hh := hPhiInj a₁ b₁ a₂ b₂ (by
        intro d hd u huIn huP
        by_cases hde : d = e
        · subst d
          rw [hExitUnique e he u p huIn hp huP hpP]
          exact hpEq
        · have huC : (R t a u).isConst = true → False := fun hc =>
            hlt (hTwoK t a d e hde (hMemK t a d u hd huIn hc) heK)
          have htC : (R t a t.val).isConst = true := by rw [hInput]; rfl
          rcases hExitClass d hd u huIn huP with rfl | rfl | rfl | rfl
          · rcases htq with ⟨ht, _⟩ | ⟨_, hq⟩
            · exact False.elim (huC (by simpa only [ht] using htC))
            · simpa only [hq] using hqEq
          · rcases htq with ⟨_, hq⟩ | ⟨ht, _⟩
            · simpa only [hq] using hqEq
            · exact False.elim (huC (by simpa only [ht] using htC))
          · exact False.elim (huC h0)
          · exact False.elim (huC h1))
      exact hne.elim (fun h => h hh.1) (fun h => h hh.2)
    let W (x : Fin n → Bool) (p : Nat) := (C.wires (List.ofFn x)).getD p false
    have hRaw (t : Fin n) (x : Fin n → Bool) : W x t.val = x t := by
      dsimp only [W]
      rw [wires_getD_input C _ (by simp [t.isLt])]
      simp [List.getD_eq_getElem?_getD, t.isLt]
    have hEvalBin (d p q : Nat) (hd : d < s)
        (hop : C.gates[d].op = .and ∨ C.gates[d].op = .or)
        (hi : C.gates[d].inputs = [p,q] ∨ C.gates[d].inputs = [q,p])
        (x : Fin n → Bool) : W x (n + d) = C.gates[d].op.eval [W x p, W x q] := by
      dsimp only [W]
      rw [wires_getD_gate_ofFn C x hd (hbackAll d hd)]
      rcases hi with hi | hi
      · rw [hi, List.map_cons, List.map_cons, List.map_nil]
      · rw [hi, List.map_cons, List.map_cons, List.map_nil]
        rcases hop with h | h <;> rw [h] <;>
          simp [GateOp.eval, Bool.and_comm, Bool.or_comm]
    have hiVal (a b : Bool) : valP i.val a b = a := by
      dsimp only [valP]
      change W _ i.val = a
      rw [hRaw]
      simp [Function.update_of_ne (ne_of_lt hij)]
    have hjVal (a b : Bool) : valP j.val a b = b := by
      dsimp only [valP]
      change W _ j.val = b
      rw [hRaw]
      simp
    rcases hcanon g1 hg1Lt with ⟨hop1, u1, hu1Lt, hin1⟩ |
      ⟨hop1, u1, v1, hu1Lt, hv1Lt, huv1Ne, hin1⟩
    · have hu1P : pf.getD u1 false = true := by
        have h := hg1P
        rw [hpfGate g1 hg1Lt, hin1] at h
        simpa using h
      have hNotRaw (t q : Fin n) (htq : (t = i ∧ q = j) ∨ (t = j ∧ q = i))
          (hi : C.gates[g1].inputs = [t.val]) :
          ∃ t a, HasCircuitSize n (fun x => f (Function.update x t a)) (k + 3) := by
        obtain ⟨a, h0, hc0⟩ := hCtrl0 t (htq.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
        have hc1 : (R t a (n + g1)).isConst = true := by
          rw [hNotSym t a g1 t.val hg1Lt hop1 hi a (hInput t a)]
          rfl
        obtain ⟨e, he, hp⟩ := hOut0 (by
          rw [hi, List.mem_singleton]
          have ht := t.isLt
          omega)
        apply hKill t a h0 ⟨t.val, by simp [hi], by rw [hInput]; rfl⟩
        exact hUnbalK t q a htq hc0 hc1 e (n + g0) he hp hg0Pair hc0 hg0_unbal
      rcases hClass u1 (by omega) hu1P with hu | hu | hu | hu
      · exact hNotRaw i j (Or.inl ⟨rfl,rfl⟩) (by simpa only [hu] using hin1)
      · exact hNotRaw j i (Or.inr ⟨rfl,rfl⟩) (by simpa only [hu] using hin1)
      · rw [hu] at hin1
        obtain ⟨e, he, hp⟩ := hOut1 (by omega)
        obtain ⟨a, h0, hc0⟩ := hCtrl0 i (Or.inl rfl)
        have hc1 : (R i a (n + g1)).isConst = true :=
          restricted_bothConst (by simp [subEnv]) hg1Lt (hcanon _ _) (by
            intro w hw
            rw [hin1, List.mem_singleton] at hw
            subst w
            exact hc0)
        have hVal1 (a b : Bool) : valP (n + g1) a b = !(valP (n + g0) a b) := by
          dsimp only [valP]
          rw [wires_getD_gate_ofFn C _ hg1Lt (hbackAll g1 hg1Lt), hop1, hin1]
          simp [GateOp.eval]
        have hu1 : ∃ c : Bool, ((Finset.univ : Finset (Bool × Bool)).filter
            (fun z => valP (n + g1) z.1 z.2 = c)).card ≥ 3 := by
          obtain ⟨b, hb⟩ := hg0_unbal
          refine ⟨Bool.not b, ?_⟩
          have hEq : ((Finset.univ : Finset (Bool × Bool)).filter
              (fun z => valP (n + g1) z.1 z.2 = Bool.not b)) =
              ((Finset.univ : Finset (Bool × Bool)).filter
              (fun z => valP (n + g0) z.1 z.2 = b)) := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hVal1]
            cases valP (n + g0) z.1 z.2 <;> cases b <;> decide
          rwa [hEq]
        apply hKill i a h0 ⟨n + g0, by simp [hin1], hc0⟩
        exact hUnbalK i j a (Or.inl ⟨rfl,rfl⟩) hc0 hc1 e (n + g1) he hp hg1P hc1 hu1
      · omega
    · have hlt : g0 < g1 := by
        by_contra h
        have hbefore : g1 < g0 := by omega
        obtain ⟨_, hn', _⟩ := hltG0_lit g1 hbefore
        rcases hop1 with hh | hh <;> rw [hh] at hn' <;> cases hn'
      have hBelow (p : Nat) (hp : p < n + g0) (hpP : pf.getD p false = true) :
          p = i.val ∨ p = j.val := by
        rcases hClass p (by omega) hpP with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · omega
        · omega
      have h0Raw : C.gates[g0].inputs = [i.val,j.val] ∨ C.gates[g0].inputs = [j.val,i.val] := by
        rcases hBelow u0 hu0Lt hu0Pair with hu | hu <;>
          rcases hBelow v0 hv0Lt hv0Pair with hv | hv
        · exact False.elim (hu0v0Ne (hu.trans hv.symm))
        · exact Or.inl (by rw [hg0Ins, hu, hv])
        · exact Or.inr (by rw [hg0Ins, hu, hv])
        · exact False.elim (hu0v0Ne (hu.trans hv.symm))
      have hAbsorb (t q : Fin n) (htq : (t = i ∧ q = j) ∨ (t = j ∧ q = i))
          (hi : C.gates[g1].inputs = [t.val,n + g0] ∨
                C.gates[g1].inputs = [n + g0,t.val]) : False := by
        have h0Ins : C.gates[g0].inputs = [t.val,q.val] ∨ C.gates[g0].inputs = [q.val,t.val] := by
          rcases htq with ⟨ht,hq⟩ | ⟨ht,hq⟩
          · simpa only [ht,hq] using h0Raw
          · simpa only [ht,hq] using h0Raw.symm
        have h0X (x : Fin n → Bool) : W x (n + g0) = C.gates[g0].op.eval [x t,x q] := by
          rw [hEvalBin g0 t.val q.val hg0Lt hg0Op h0Ins, hRaw, hRaw]
        have h1X (x : Fin n → Bool) : W x (n + g1) = C.gates[g1].op.eval [x t,W x (n + g0)] := by
          rw [hEvalBin g1 t.val (n + g0) hg1Lt hop1 hi, hRaw]
        have hOld (w : Nat) (hw : w < n + g1) (he : ∀ x, W x (n + g1) = W x w) : False :=
          minimal_no_redundant_wire hn hpf hC g1 hg1Lt w hw he
        rcases hg0Op with h0 | h0 <;> rcases hop1 with h1 | h1
        all_goals first
          | apply hOld (n + g0) (by omega)
            intro x
            rw [h1X, h0X, h0, h1]
            cases x t <;> cases x q <;> rfl
          | apply hOld t.val (by have := t.isLt; omega)
            intro x
            rw [h1X, h0X, hRaw, h0, h1]
            cases x t <;> cases x q <;> rfl
      have hInClass (p : Nat) (hp : p ∈ C.gates[g1].inputs) :
          p = i.val ∨ p = j.val ∨ p = n + g0 := by
        have h := hg1P
        rw [hpfGate g1 hg1Lt] at h
        have hpP := List.all_eq_true.mp h p hp
        have hpLt := hbackAll g1 hg1Lt p hp
        rcases hClass p (by omega) hpP with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · omega
      have h1Raw : C.gates[g1].inputs = [i.val,j.val] ∨ C.gates[g1].inputs = [j.val,i.val] := by
        rcases hInClass u1 (by simp [hin1]) with hu | hu | hu <;>
          rcases hInClass v1 (by simp [hin1]) with hv | hv | hv
        · exact False.elim (huv1Ne (hu.trans hv.symm))
        · exact Or.inl (by rw [hin1, hu, hv])
        · exact False.elim (hAbsorb i j (Or.inl ⟨rfl,rfl⟩) (Or.inl (by rw [hin1, hu, hv])))
        · exact Or.inr (by rw [hin1, hu, hv])
        · exact False.elim (huv1Ne (hu.trans hv.symm))
        · exact False.elim (hAbsorb j i (Or.inr ⟨rfl,rfl⟩) (Or.inl (by rw [hin1, hu, hv])))
        · exact False.elim (hAbsorb i j (Or.inl ⟨rfl,rfl⟩) (Or.inr (by rw [hin1, hu, hv])))
        · exact False.elim (hAbsorb j i (Or.inr ⟨rfl,rfl⟩) (Or.inr (by rw [hin1, hu, hv])))
        · exact False.elim (huv1Ne (hu.trans hv.symm))
      have hOpp : C.gates[g0].op ≠ C.gates[g1].op := by
        intro he
        apply minimal_no_redundant_wire hn hpf hC g1 hg1Lt (n + g0) (by omega)
        intro x
        change W x (n + g1) = W x (n + g0)
        rw [hEvalBin g1 i.val j.val hg1Lt hop1 h1Raw,
          hEvalBin g0 i.val j.val hg0Lt hg0Op h0Raw, he]
      have hSame01 (d : Nat) (hd : d < s)
          (hop : C.gates[d].op = .and ∨ C.gates[d].op = .or)
          (hi : C.gates[d].inputs = [i.val,j.val] ∨ C.gates[d].inputs = [j.val,i.val]) :
          valP (n + d) false true = valP (n + d) true false := by
        dsimp only [valP]
        change W _ (n + d) = W _ (n + d)
        rw [hEvalBin d i.val j.val hd hop hi, hEvalBin d i.val j.val hd hop hi]
        change C.gates[d].op.eval [valP i.val false true,valP j.val false true] =
          C.gates[d].op.eval [valP i.val true false,valP j.val true false]
        rw [hiVal, hjVal, hiVal, hjVal]
        rcases hop with h | h <;> rw [h] <;> rfl
      have hRawExit : ∃ (t : Fin n) (e : Nat), (t = i ∨ t = j) ∧ e ∈ Eset ∧
          t.val ∈ C.gates[e]!.inputs := by
        by_contra hno
        have hh := hPhiInj false true true false (by
          intro e he p hp hpP
          rcases hExitClass e he p hp hpP with rfl | rfl | rfl | rfl
          · exact False.elim (hno ⟨i,e,Or.inl rfl,he,hp⟩)
          · exact False.elim (hno ⟨j,e,Or.inr rfl,he,hp⟩)
          · exact hSame01 g0 hg0Lt hg0Op h0Raw
          · exact hSame01 g1 hg1Lt hop1 h1Raw)
        exact Bool.false_ne_true hh.1
      obtain ⟨t, e, ht, he, heIn⟩ := hRawExit
      obtain ⟨e₀, he₀, he₀In⟩ := hOut0 (by
        rcases h1Raw with hi | hi <;> rw [hi] <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
          have hi := i.isLt <;> have hj := j.isLt <;> omega)
      have htP : pf.getD t.val false = true := by
        rw [hpfIn t.val t.isLt, decide_eq_true_eq]
        exact ht.imp (congrArg Fin.val) (congrArg Fin.val)
      have heNe : e ≠ e₀ := by
        intro h
        subst e
        have hh := hExitUnique e₀ he₀ t.val (n + g0) heIn he₀In htP hg0Pair
        have htN := t.isLt
        omega
      let a := ctrlVal C.gates[g0].op
      have hElim0 : ∃ p ∈ C.gates[g0].inputs, (R t a p).isConst = true := by
        refine ⟨t.val, ?_, by rw [hInput]; rfl⟩
        rcases ht with h | h <;> rcases h0Raw with hi | hi <;> simp [h, hi]
      have hElim1 : ∃ p ∈ C.gates[g1].inputs, (R t a p).isConst = true := by
        refine ⟨t.val, ?_, by rw [hInput]; rfl⟩
        rcases ht with h | h <;> rcases h1Raw with hi | hi <;> simp [h, hi]
      have hc0 : (R t a (n + g0)).isConst = true := by
        rcases ht with h | h
        · have hh : R t a i.val = .const a := by simpa only [h] using hInput t a
          rw [hCtrl t a g0 i.val j.val hg0Lt hg0Op h0Raw hh]
          rfl
        · have hh : R t a j.val = .const a := by simpa only [h] using hInput t a
          rw [hCtrl t a g0 j.val i.val hg0Lt hg0Op h0Raw.symm hh]
          rfl
      apply hKill t a hElim0 hElim1
      exact hTwoK t a e e₀ heNe
        (hMemK t a e t.val he heIn (by rw [hInput]; rfl))
        (hMemK t a e₀ (n + g0) he₀ he₀In hc0)
  have hS1E4 (hSeq : Sset = {g0}) (hE4 : 4 ≤ Eset.card) :
      ∃ t a, HasCircuitSize n (fun x => f (Function.update x t a)) (k + 3) := by
    let c := ctrlVal C.gates[g0].op
    have hPairOnly (p : Nat) (hp : p < n + s) (hP : pf.getD p false = true) :
        p = i.val ∨ p = j.val ∨ p = n + g0 := by
      by_cases h : p < n
      · rw [hpfIn p h, decide_eq_true_eq] at hP
        exact hP.elim Or.inl (Or.inr ∘ Or.inl)
      · let g := p - n
        have hpg : p = n + g := by omega
        have hg : g ∈ Sset := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by rwa [← hpg]⟩
        rw [hSeq, Finset.mem_singleton] at hg
        exact Or.inr (Or.inr (by omega))
    have hg0Ins' : C.gates[g0].inputs = [i.val,j.val] ∨ C.gates[g0].inputs = [j.val,i.val] := by
      have hb (p : Nat) (hp : p < n + g0) (hP : pf.getD p false = true) :
          p = i.val ∨ p = j.val := by
        rcases hPairOnly p (by omega) hP with he | he | he
        · exact Or.inl he
        · exact Or.inr he
        · omega
      rcases hb u0 hu0Lt hu0Pair with h | h <;> rcases hb v0 hv0Lt hv0Pair with h' | h'
      · exact False.elim (hu0v0Ne (h.trans h'.symm))
      · rw [hg0Ins, h, h']; exact Or.inl rfl
      · rw [hg0Ins, h, h']; exact Or.inr rfl
      · exact False.elim (hu0v0Ne (h.trans h'.symm))
    have hNoS (e : Nat) (he : e ∈ Sset) : n + g0 ∉ C.gates[e]!.inputs := by
      rw [hSeq, Finset.mem_singleton] at he
      subst e
      rw [hbang _ hg0Lt]
      exact fun hi => (Nat.lt_irrefl _) (hbackAll _ hg0Lt _ hi)
    obtain ⟨e₀, he₀E, he₀In⟩ := hGateUsedOutS g0 hg0MemS hNoS
    let R (t : Fin n) := Eset.filter fun e => t.val ∈ C.gates[e]!.inputs
    have hInP (e : Nat) (he : e ∈ Eset) (p q : Nat)
        (hp : p ∈ C.gates[e]!.inputs) (hq : q ∈ C.gates[e]!.inputs)
        (hpP : pf.getD p false = true) (hqP : pf.getD q false = true) : p = q := by
      obtain ⟨heLt, _, v, w, _, _, _, hw, hins⟩ := hE_struct e he
      have hUnique (u : Nat) (hu : u ∈ C.gates[e]!.inputs)
          (huP : pf.getD u false = true) : u = v := by
        rw [hbang _ heLt] at hu
        have hh : u = v ∨ u = w := by
          rcases hins with h | h
          · simpa only [h, List.mem_cons, List.not_mem_nil, or_false] using hu
          · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hu
            exact hu.symm
        rcases hh with hh | hh
        · exact hh
        · rw [hh, hw] at huP
          cases huP
      exact (hUnique p hp hpP).trans (hUnique q hq hqP).symm
    have hiP : pf.getD i.val false = true := by rw [hpfIn i.val i.isLt]; simp
    have hjP : pf.getD j.val false = true := by rw [hpfIn j.val j.isLt]; simp
    have hdisj : Disjoint (R i) (R j) := by
      apply Finset.disjoint_left.mpr
      intro e hi hj
      have he := hInP e (Finset.mem_filter.mp hi).1 i.val j.val
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hiP hjP
      exact (ne_of_lt hij) (Fin.ext he)
    have he₀R (t : Fin n) (ht : t = i ∨ t = j) : e₀ ∉ R t := by
      intro he
      have hTP : pf.getD t.val false = true := ht.elim (fun h => h ▸ hiP) (fun h => h ▸ hjP)
      have hh := hInP e₀ he₀E _ _ he₀In (Finset.mem_filter.mp he).2 hg0Pair hTP
      have htN := t.isLt
      omega
    have hSize : (R i).card + (R j).card < Eset.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro e he
        exact (Finset.mem_union.mp he).elim (fun h => (Finset.mem_filter.mp h).1)
          (fun h => (Finset.mem_filter.mp h).1)
      · intro hh
        have hm := Finset.mem_union.mp (hh ▸ he₀E : e₀ ∈ R i ∪ R j)
        exact hm.elim (he₀R i (Or.inl rfl)) (he₀R j (Or.inr rfl))
    have hRun (t q : Fin n) (htq : (t = i ∧ q = j) ∨ (t = j ∧ q = i))
        (hCount : (R q).card + 3 ≤ Eset.card) :
        HasCircuitSize n (fun x => f (Function.update x t c)) (k + 3) := by
      let env := subEnv n t t c c
      let rr := restricted C n env
      have hlen : env.length = n := by simp [env, subEnv]
      have hIns : C.gates[g0].inputs = [t.val,q.val] ∨ C.gates[g0].inputs = [q.val,t.val] := by
        rcases htq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hg0Ins'
        · exact hg0Ins'.symm
      have htIn : t.val ∈ C.gates[g0].inputs := hIns.elim (fun h => by simp [h]) (fun h => by simp [h])
      have hCst : rr.1.getD (n + g0) (.const false) = .const c :=
        restricted_ctrl hlen hg0Lt (hcanon g0 hg0Lt) hg0Op hIns (restricted_input t c)
      have hwFlag (p : Nat) (hp : p < n + s) (hP : pf.getD p false = true) :
          p = t.val ∨ p = q.val ∨ p = n + g0 := by
        rcases htq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hPairOnly p hp hP
        · rcases hPairOnly p hp hP with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      have hNE : g0 ∉ Eset := (Finset.disjoint_left.mp hDisjSE hg0MemS)
      let A := insert g0 (Eset \ R q)
      have hRsub : R q ⊆ Eset := fun _ h => (Finset.mem_filter.mp h).1
      have hCard : 4 ≤ A.card := by
        rw [Finset.card_insert_of_notMem (by exact fun hm => hNE (Finset.mem_sdiff.mp hm).1),
          Finset.card_sdiff_of_subset hRsub]
        omega
      apply single_drop hC (by omega) t c A hCard
      intro d hd
      rcases Finset.mem_insert.mp hd with hd | hd
      · subst d
        exact ⟨hg0Lt, restricted_elim hlen hg0Lt (hcanon _ _) htIn (by rw [restricted_input]; rfl)⟩
      · obtain ⟨hdE, hdR⟩ := Finset.mem_sdiff.mp hd
        obtain ⟨dLt, _, p, w, hpLt, _, hpP, _, hIns⟩ := hE_struct d hdE
        have hpIn : p ∈ C.gates[d].inputs := hIns.elim (fun h => by simp [h]) (fun h => by simp [h])
        refine ⟨dLt, restricted_elim hlen dLt (hcanon d dLt) hpIn ?_⟩
        rcases hwFlag p (by omega) hpP with rfl | rfl | rfl
        · rw [restricted_input]; rfl
        · exact False.elim (hdR (Finset.mem_filter.mpr ⟨hdE, by rwa [hbang _ dLt]⟩))
        · change (rr.1.getD (n + g0) (.const false)).isConst = true
          rw [hCst]; rfl
    by_cases h : (R i).card + 3 ≤ Eset.card
    · exact ⟨j,c,hRun j i (Or.inr ⟨rfl,rfl⟩) h⟩
    · exact ⟨i,c,hRun i j (Or.inl ⟨rfl,rfl⟩) (by omega)⟩
  by_cases hLarge : 6 ≤ (Sset ∪ Eset).card
  · obtain ⟨a, b, h⟩ := hSomeExtra
    exact Or.inr ⟨i, j, a, b, hij, hasCircuitSize_mono h (by omega)⟩
  · have hSum : Sset.card + Eset.card < 6 := by
      rwa [Finset.card_union_of_disjoint hDisjSE, not_le] at hLarge
    by_cases hS2 : Sset.card = 2
    · have hE3 : Eset.card = 3 := by
        by_contra hne
        exact hNot_S2_E2 ⟨hS2, by omega⟩
      exact Or.inl (hS2E3 hS2 hE3)
    have hS1 : Sset.card = 1 := by
      by_contra hne
      exact hNot_S3_E2 ⟨by omega, by omega⟩
    have hSeq : Sset = {g0} := by
      rcases Finset.card_eq_one.mp hS1 with ⟨x, hx⟩
      have : g0 = x := Finset.mem_singleton.mp (by rw [← hx]; exact hg0MemS)
      rw [hx, this]
    by_cases hE4 : 4 ≤ Eset.card
    · exact Or.inl (hS1E4 hSeq hE4)
    have hSumEq4 : Sset.card + Eset.card = 4 := by
      rw [Finset.card_union_of_disjoint hDisjSE] at hSEge4
      omega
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
    have hiP : pf.getD i.val false = true := by rw [hpfIn i.val i.isLt]; simp
    have hjP : pf.getD j.val false = true := by rw [hpfIn j.val j.isLt]; simp
    have hLabel (e : Nat) (he : e ∈ Eset) (p : Nat) (hp : p ∈ C.gates[e]!.inputs)
        (hpP : pf.getD p false = true) :
        ∃ (heLt : e < s), (C.gates[e].op = .and ∨ C.gates[e].op = .or) ∧
          ∃ q, q < n + e ∧ pf.getD q false = false ∧
            (C.gates[e].inputs = [p,q] ∨ C.gates[e].inputs = [q,p]) := by
      obtain ⟨heLt, hop, v, q, _, hqLt, _, hq, hins⟩ := hE_struct e he
      rw [hbang _ heLt] at hp
      have hh : p = v ∨ p = q := by
        rcases hins with h | h
        · simpa only [h, List.mem_cons, List.not_mem_nil, or_false] using hp
        · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hp
          exact hp.symm
      rcases hh with rfl | rfl
      · exact ⟨heLt, hop, q, hqLt, hq, hins⟩
      · rw [hq] at hpP; cases hpP
    have hUniqueLabel (e : Nat) (he : e ∈ Eset) (p q : Nat)
        (hp : p ∈ C.gates[e]!.inputs) (hq : q ∈ C.gates[e]!.inputs)
        (hpP : pf.getD p false = true) (hqP : pf.getD q false = true) : p = q := by
      obtain ⟨heLt, _, v, _, hv, hins⟩ := hLabel e he p hp hpP
      rw [hbang _ heLt] at hq
      have hh : q = p ∨ q = v := by
        rcases hins with h | h
        · simpa only [h, List.mem_cons, List.not_mem_nil, or_false] using hq
        · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hq
          exact hq.symm
      rcases hh with rfl | rfl
      · rfl
      · rw [hv] at hqP; cases hqP
    have hg0NoS (d : Nat) (hd : d ∈ Sset) : n + g0 ∉ C.gates[d]!.inputs := by
      rw [hSeq, Finset.mem_singleton] at hd
      subst d
      rw [hbang _ hg0Lt]
      exact fun hh => (Nat.lt_irrefl _) (hbackAll _ hg0Lt _ hh)
    obtain ⟨et, hetE, hetIn⟩ := hGateUsedOutS g0 hg0MemS hg0NoS
    have hetLt : et < s := Finset.mem_range.mp (Finset.mem_filter.mp hetE).1
    have hijE : ei ≠ ej := by
      intro he
      subst ej
      exact (ne_of_lt hij) (Fin.ext (hUniqueLabel ei heiE _ _ heiIn hejIn hiP hjP))
    have hitE : ei ≠ et := by
      intro he
      subst et
      have h := hUniqueLabel ei heiE _ _ heiIn hetIn hiP hg0Pair
      have hi := i.isLt
      omega
    have hjtE : ej ≠ et := by
      intro he
      subst et
      have h := hUniqueLabel ej hejE _ _ hejIn hetIn hjP hg0Pair
      have hj := j.isLt
      omega
    have hEeq : Eset = {ei,ej,et} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      · have hE3 : Eset.card = 3 := by omega
        simp [hE3, hijE, hitE, hjtE]
    have hEAfter (e : Nat) (he : e ∈ Eset) : g0 < e := by
      obtain ⟨heLt, hop, _, _, _, _, _, _, _⟩ := hE_struct e he
      have hge : g0 ≤ e := Nat.find_min' hexBin ⟨heLt, hop.elim (fun h => by rw [h]; intro hh; cases hh)
        (fun h => by rw [h]; intro hh; cases hh)⟩
      have hne : g0 ≠ e := fun h => (Finset.disjoint_left.mp hDisjSE hg0MemS) (h ▸ he)
      exact lt_of_le_of_ne hge hne
    let c := ctrlVal C.gates[g0].op
    have hMatching
        (t q : Fin n) (e : Nat) (he : e ∈ Eset) (heIn : t.val ∈ C.gates[e]!.inputs)
        (hTP : pf.getD t.val false = true) (henet : e ≠ et)
        (htq : (t = i ∧ q = j) ∨ (t = j ∧ q = i))
        (hm : ctrlVal C.gates[e]!.op = c ∨ ctrlVal C.gates[et]!.op = c) :
        HasCircuitSize n (fun x => f (Function.update x t c)) (k + 3) := by
      let env := subEnv n t t c c
      let rr := restricted C n env
      have hlen : env.length = n := by simp [env, subEnv]
      have hgRaw : C.gates[g0].inputs = [t.val,q.val] ∨ C.gates[g0].inputs = [q.val,t.val] := by
        rcases htq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hg0Raw with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
          rw [hg0Ins, h, h'] <;> first | exact Or.inl rfl | exact Or.inr rfl
      have hFix : rr.1.getD t.val (.const false) = .const c := restricted_input t c
      have hGC : rr.1.getD (n + g0) (.const false) = .const c :=
        restricted_ctrl hlen hg0Lt (hcanon _ _) hg0Op hgRaw hFix
      obtain ⟨heLt, heOp, x, _, _, heRaw⟩ := hLabel e he t.val heIn hTP
      obtain ⟨hetLt, hetOp, y, _, _, hetRaw⟩ := hLabel et hetE (n + g0) hetIn hg0Pair
      have hGpu : t.val ∈ C.gates[g0].inputs := hgRaw.elim (fun h => by simp [h]) (fun h => by simp [h])
      have hepu : t.val ∈ C.gates[e].inputs := by rwa [hbang _ heLt] at heIn
      have htpu : n + g0 ∈ C.gates[et].inputs := by rwa [hbang _ hetLt] at hetIn
      let A : Finset Nat := {g0,e,et}
      have heg := hEAfter e he
      have htg := hEAfter et hetE
      have hCard : 3 ≤ A.card := by simp [A, ne_of_lt heg, ne_of_lt htg, henet]
      refine single_drop_extra hn hpf hC (by omega) t c A hCard ?_ g0 ?_ ?_
      · intro d hd
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨hg0Lt, restricted_elim hlen hg0Lt (hcanon _ _) hGpu (by rw [hFix]; rfl)⟩
        · exact ⟨heLt, restricted_elim hlen heLt (hcanon _ _) hepu (by rw [hFix]; rfl)⟩
        · exact ⟨hetLt, restricted_elim hlen hetLt (hcanon _ _) htpu (by rw [hGC]; rfl)⟩
      · rcases hm with hm | hm
        · refine ⟨e, by simp [A], heg, ?_⟩
          rw [hbang _ heLt] at hm
          have heConst := restricted_ctrl hlen heLt (hcanon _ _) heOp heRaw (by rw [hm]; exact hFix)
          rw [heConst]; rfl
        · refine ⟨et, by simp [A], htg, ?_⟩
          rw [hbang _ hetLt] at hm
          have heConst := restricted_ctrl hlen hetLt (hcanon _ _) hetOp hetRaw (by rw [hm]; exact hGC)
          rw [heConst]; rfl
      · intro d hd hdf z hzLt hz hdIn hdConst
        have hdz : d < z := by have := hbackAll z hzLt (n+d) hdIn; omega
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
        have hprop (p u : Nat) (hins : C.gates[z].inputs = [p,u] ∨ C.gates[z].inputs = [u,p])
            (hpn : p ≤ n + g0) (hp : rr.1.getD p (.const false) = .const c) :
            (rr.1.getD (n + z) (.const false)).isConst = true := by
          have hpu : n+d = u := by
            rcases hins with h | h <;>
              simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hdIn <;>
              rcases hdIn with hh | hh <;> omega
          apply restricted_bothConst hlen hzLt (hcanon _ _)
          intro v hv
          have hv' : v = p ∨ v = u := by
            rcases hins with h | h
            · simpa only [h, List.mem_cons, List.not_mem_nil, or_false] using hv
            · simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hv
              exact hv.symm
          rcases hv' with rfl | rfl
          · rw [hp]; rfl
          · rw [← hpu]; exact hdConst
        rcases hz with rfl | rfl | rfl
        · omega
        · exact hprop _ _ heRaw (by have := t.isLt; omega) hFix
        · exact hprop _ _ hetRaw (by omega) hGC
    let edge (d z : Nat) := ∃ hz : z < s, n+d ∈ C.gates[z].inputs
    have hNeutralCount
        (hNeutral : ∀ e ∈ Eset, ctrlVal C.gates[e]!.op = Bool.not c)
        (hEsc : ∀ e ∈ Eset, C.output ≠ n+e → ∃ z, edge e z ∧ z ∉ Sset ∧ z ∉ Eset)
        (hRelayFalse : ∀ {u v w d h : Nat}, u ≠ v → u ≠ w → v ≠ w →
          Eset = {u,v,w} → edge u d → edge v d → edge d w → edge w h →
          C.output ≠ n+d → (∀ e ∈ Eset, C.output ≠ n+e) →
          (∀ {b z}, (b ∈ Eset ∨ b = d) → (z ∉ Eset ∧ z ≠ d) →
            edge b z → b = w ∧ z = h) → False) :
        HasCircuitSize n
          (fun x : Fin n → Bool => f (Function.update (Function.update x i (Bool.not c)) j (Bool.not c)))
          k := by
      let a := Bool.not c
      let env := subEnv n i j a a
      let rr := restricted C n env
      have hlen : env.length = n := by simp [env, subEnv]
      let K (z : Nat) := (rr.1.getD (n+z) (.const false)).isConst = true
      have hEK (e : Nat) (he : e ∈ Eset) : K e := by
        obtain ⟨heLt, _, p, _, hpLt, _, hpP, _, hins⟩ := hE_struct e he
        have hpIn : p ∈ C.gates[e].inputs := hins.elim (fun h => by simp [h]) (fun h => by simp [h])
        have hm := hNeutral e he
        rw [hbang _ heLt] at hm
        apply hSubConstCtrl a a e he heLt p hpIn hpP
        rw [hm]
        change valP p a a = a
        rcases hPairOnly p (by omega) hpP with rfl | rfl | rfl
        · exact hValI a a
        · exact hValJ a a
        · rw [hValG0]
          rcases hg0Op with hop | hop <;> rw [hop] <;> cases a <;> rfl
      let R := (Finset.range s).filter fun z => z ∉ Sset ∧ z ∉ Eset ∧
        ∃ u ∈ C.gates[z]!.inputs, (rr.1.getD u (.const false)).isConst = true
      by_cases houtConst : (rr.1.getD C.output (.const false)).isConst = true
      · have h := restricted_size hC env
          (fun x => Function.update (Function.update x i a) j a) hlen (subEnv_wf n i j a a)
          (subEnv_eval n i j hij a a) ∅ (by simp)
        change HasCircuitSize n _ (if (rr.1.getD C.output (.const false)).isConst
          then 1 else max 1 (s - (∅ : Finset Nat).card)) at h
        rw [if_pos houtConst] at h
        exact hasCircuitSize_mono h hk1
      have hOutK (z : Nat) (hzK : K z) : C.output ≠ n+z := by
        intro he
        exact houtConst (he ▸ hzK)
      have hEdgeBack {b z : Nat} (he : edge b z) : b < z := by
        obtain ⟨hz, hi⟩ := he
        have hh := hbackAll z hz (n+b) hi
        omega
      have hRDef {z : Nat} (hz : z ∈ R) :
          z < s ∧ z ∉ Sset ∧ z ∉ Eset ∧
            ∃ u ∈ C.gates[z]!.inputs, (rr.1.getD u (.const false)).isConst = true := by
        simpa only [R, Finset.mem_filter, Finset.mem_range, and_assoc] using hz
      have hRIn {b z : Nat} (hb : K b) (he : edge b z) (hzS : z ∉ Sset) (hzE : z ∉ Eset) :
          z ∈ R := by
        obtain ⟨hz, hi⟩ := he
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hz, hzS, hzE, n+b, by rwa [hbang z hz], hb⟩
      have hRDis : Disjoint Eset R := Finset.disjoint_left.mpr
        (fun _ hE hR => (hRDef hR).2.2.1 hE)
      have hSE_R : Disjoint (Sset ∪ Eset) R := Finset.disjoint_left.mpr (by
        intro z hz hR
        exact (Finset.mem_union.mp hz).elim (hRDef hR).2.1 (hRDef hR).2.2.1)
      have hR3 : 3 ≤ R.card := by
        by_contra hNot
        have hR2 : R.card ≤ 2 := by omega
        have hE3 : Eset.card = 3 := by omega
        have hin {z b d e : Nat} (hb : edge b z) (hd : edge d z) (he : edge e z) :
            b = d ∨ b = e ∨ d = e := by
          by_cases hbd : b = d
          · exact Or.inl hbd
          obtain ⟨hz, hb⟩ := hb
          obtain ⟨_, hd⟩ := hd
          obtain ⟨_, he⟩ := he
          have heq := (canonical_two_inputs (hcanon z hz) hb hd (by omega)).2
          rcases heq with hh | hh <;>
            simp only [hh, List.mem_cons, List.not_mem_nil, or_false] at he <;>
            rcases he with he | he <;> omega
        have hJoin {z b d : Nat} (hbd : b ≠ d) (hbK : K b) (hdK : K d)
            (hb : edge b z) (hd : edge d z) : K z := by
          obtain ⟨hz, hb⟩ := hb
          obtain ⟨_, hd⟩ := hd
          have heq := (canonical_two_inputs (hcanon z hz) hb hd (by omega)).2
          apply restricted_bothConst hlen hz (hcanon _ _)
          intro p hp
          have hh : p = n+b ∨ p = n+d := by
            rcases heq with hh | hh
            · simpa only [hh, List.mem_cons, List.not_mem_nil, or_false] using hp
            · simp only [hh, List.mem_cons, List.not_mem_nil, or_false] at hp
              exact hp.symm
          exact hh.elim (fun h => h ▸ hbK) (fun h => h ▸ hdK)
        have hUsed (b : Nat) (hbK : K b) (hb : b ∈ Eset ∨ b ∈ R) : ∃ z, edge b z := by
          have hbLt : b < s := hb.elim (fun hh => Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
            (fun hh => (hRDef hh).1)
          rcases minimal_every_gate_used hn hpf hC b hbLt with hh | ⟨z,hz,_,hin⟩
          · exact False.elim (hOutK b hbK hh)
          · exact ⟨z,hz,hin⟩
        have hClass {b z : Nat} (hbK : K b) (_ : b ∈ Eset ∨ b ∈ R)
            (he : edge b z) : z ∈ Eset ∨ z ∈ R := by
          by_cases heE : z ∈ Eset
          · exact Or.inl heE
          have hzS : z ∉ Sset := by
            intro hz
            rw [hSeq, Finset.mem_singleton] at hz
            subst z
            obtain ⟨_, hm⟩ := he
            have hi := i.isLt
            have hj := j.isLt
            rcases hg0Raw with ⟨h,h'⟩ | ⟨h,h'⟩ <;>
              simp only [hg0Ins, h, h', List.mem_cons, List.not_mem_nil, or_false] at hm <;> omega
          exact Or.inr (hRIn hbK he hzS heE)
        have hEsc' (e : Nat) (he : e ∈ Eset) : ∃ z ∈ R, edge e z := by
          obtain ⟨z, hez, hzS, hzE⟩ := hEsc e he (hOutK e (hEK e he))
          exact ⟨z, hRIn (hEK e he) hez hzS hzE, hez⟩
        obtain ⟨u,v,w,d,h,huv,huw,hvw,heEq,_,_,huD,hvD,hdW,hwH,hCut⟩ :=
          three_exit_relay Eset R K edge hE3 hR2 hRDis hEdgeBack hin hEK hJoin hUsed hClass hEsc'
        have huE : u ∈ Eset := by simp [heEq]
        have hvE : v ∈ Eset := by simp [heEq]
        have hdK := hJoin huv (hEK u huE) (hEK v hvE) huD hvD
        exact hRelayFalse huv huw hvw heEq huD hvD hdW hwH (hOutK d hdK)
          (fun e he => hOutK e (hEK e he)) hCut
      have hCard : 7 ≤ ((Sset ∪ Eset) ∪ R).card := by
        rw [Finset.card_union_of_disjoint hSE_R]
        omega
      have hs7 := hSubSizeOfElim a a ((Sset ∪ Eset) ∪ R) (by
        intro z hz
        rw [Finset.mem_union, Finset.mem_union] at hz
        rcases hz with (hz | hz) | hz
        · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hz).1, hSubElimS a a z hz⟩
        · exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hz).1, hSubElimE a a z hz⟩
        · obtain ⟨hzLt, _, _, p, hpIn, hpK⟩ := hRDef hz
          rw [hbang _ hzLt] at hpIn
          exact ⟨hzLt, hSubElimConstIn a a z hzLt ⟨p, hpIn, hpK⟩⟩)
      exact hasCircuitSize_mono hs7 (by omega)
    by_cases hiMatch : ctrlVal C.gates[ei]!.op = c
    · exact Or.inl ⟨i, c, hMatching i j ei heiE heiIn hiP hitE (Or.inl ⟨rfl,rfl⟩) (Or.inl hiMatch)⟩
    by_cases hjMatch : ctrlVal C.gates[ej]!.op = c
    · exact Or.inl ⟨j, c, hMatching j i ej hejE hejIn hjP hjtE (Or.inr ⟨rfl,rfl⟩) (Or.inl hjMatch)⟩
    by_cases htMatch : ctrlVal C.gates[et]!.op = c
    · exact Or.inl ⟨i, c, hMatching i j ei heiE heiIn hiP hitE (Or.inl ⟨rfl,rfl⟩) (Or.inr htMatch)⟩
    have hNeutral (e : Nat) (he : e ∈ Eset) : ctrlVal C.gates[e]!.op = Bool.not c := by
      have hn' : ctrlVal C.gates[e]!.op ≠ c := by
        simp only [hEeq, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
      have hh (x y : Bool) (h : x ≠ y) : x = Bool.not y := by
        cases x <;> cases y <;> simp at h ⊢
      exact hh _ _ hn'
    /- Insert after the donor's singleton bindings through `c` and `edge`, in the branch
       with `hNeutral : ∀ e ∈ Eset, ctrlVal C.gates[e]!.op = Bool.not c`.
       Uses hValI/hValJ/hValG0, hSeq, and the three distinct labelled exits ei, ej, et
       with hEeq, hEAfter, hLabel, and their donor membership/flag hypotheses.
       Main results, with signatures matching hNeutralCount: hEsc and hRelayFalse.
       In hEsc, a raw exit without an outside user could only feed the other raw
       exit, making the off-diagonal restrictions coincide. The g0 exit can instead
       be redirected to its non-pair input at every exit consumer.
       In hRelayFalse, a final raw exit blocks all boundary variation with its raw
       input fixed to its controlling value. If the final exit is et, it is redundant
       with d: whenever g0 controls et, both inputs of d already have that value. -/
    let nc := c
    let nb := !nc
    let nmerge (a b : Bool) := if a = nb then nb else b
    let nread (x : Fin n → Bool) (w : Nat) := (C.wires (List.ofFn x)).getD w false
    let nset (x : Fin n → Bool) (a b : Bool) := Function.update (Function.update x i a) j b
    have hNeutralOpp : nc ≠ nb := by
      cases h : nc <;> simp [nb, h]
    have hNeutralEqNc (a : Bool) (ha : a ≠ nb) : a = nc := by
      cases h : nc <;> cases a <;> simp [nb, h] at ha ⊢
    have hNeutralSetI (x : Fin n → Bool) (a b : Bool) : nset x a b i = a := by
      simp [nset, Function.update_of_ne hneIJ]
    have hNeutralSetJ (x : Fin n → Bool) (a b : Bool) : nset x a b j = b := by simp [nset]
    have hNeutralOp (op : GateOp) (hop : op = .and ∨ op = .or)
        (hc : ctrlVal op = nb) (a b : Bool) :
        op.eval [a, b] = nmerge a b ∧ op.eval [b, a] = nmerge a b := by
      rcases hop with rfl | rfl
      · have hb : nb = false := hc.symm
        cases a <;> cases b <;> simp [nmerge, hb, GateOp.eval]
      · have hb : nb = true := hc.symm
        cases a <;> cases b <;> simp [nmerge, hb, GateOp.eval]
    have hNeutralG0 (a b : Bool) (h : a = nc ∨ b = nc) : valP (n + g0) a b = nc := by
      rw [hValG0]
      rcases hg0Op with hop | hop <;> cases a <;> cases b <;>
        simp [nc, c, hop, ctrlVal, GateOp.eval] at h ⊢
    have hNeutralG0Implies (a b : Bool) (h : valP (n + g0) a b = nb) :
        a = nb ∧ b = nb := by
      constructor
      · by_contra ha
        exact hNeutralOpp ((hNeutralG0 a b (Or.inl (hNeutralEqNc a ha))).symm.trans h)
      · by_contra hb
        exact hNeutralOpp ((hNeutralG0 a b (Or.inr (hNeutralEqNc b hb))).symm.trans h)
    have hNeutralOtherEq {e p q w : Nat} (he : e < s)
        (hi : C.gates[e].inputs = [p, q] ∨ C.gates[e].inputs = [q, p])
        (hw : w ∈ C.gates[e].inputs) (hne : w ≠ p) : w = q := by
      rcases hi with hi | hi
      · simp only [hi, List.mem_cons, List.not_mem_nil, or_false] at hw
        exact hw.resolve_left hne
      · simp only [hi, List.mem_cons, List.not_mem_nil, or_false] at hw
        exact hw.resolve_right hne
    have hNeutralPairEq {e p q w : Nat} (he : e < s)
        (hi : C.gates[e].inputs = [p, q] ∨ C.gates[e].inputs = [q, p])
        (hq : pf.getD q false = false) (hw : w ∈ C.gates[e].inputs)
        (hwP : pf.getD w false = true) : w = p := by
      by_contra hne
      rw [hNeutralOtherEq he hi hw hne, hq] at hwP
      cases hwP
    have hNeutralControls (e : Nat) (he : e < s) (heE : e ∈ Eset) :
        ctrlVal C.gates[e].op = nb := by
      have h := hNeutral e heE
      rw [hbang _ he] at h
      exact h
    obtain ⟨hneiLt, hniOp, ni, _, _, hniInputs⟩ := hLabel ei heiE i.val heiIn hiP
    obtain ⟨hnejLt, hnjOp, nj, _, _, hnjInputs⟩ := hLabel ej hejE j.val hejIn hjP
    obtain ⟨hnetLt, hntOp, nt, hntLt, hntNotP, hntInputs⟩ := hLabel et hetE (n + g0) hetIn hg0Pair
    have hNeutralReadP (x : Fin n → Bool) (w : Nat) (hw : w < n + s)
        (hwP : pf.getD w false = true) : nread x w = valP w (x i) (x j) := by
      simpa only [Function.update_eq_self] using hValP_indep (x i) (x j) x w hw hwP
    have hNeutralReadI (x : Fin n → Bool) : nread x i.val = x i :=
      (hNeutralReadP x i.val (by have := i.isLt; omega) hiP).trans (hValI _ _)
    have hNeutralReadJ (x : Fin n → Bool) : nread x j.val = x j :=
      (hNeutralReadP x j.val (by have := j.isLt; omega) hjP).trans (hValJ _ _)
    have hNeutralReadT (x : Fin n → Bool) : nread x (n + g0) = valP (n + g0) (x i) (x j) :=
      hNeutralReadP x (n + g0) (by omega) hg0Pair
    have hNeutralReadGate (x : Fin n → Bool) {e p q : Nat} (he : e < s) (heE : e ∈ Eset)
        (hop : C.gates[e].op = .and ∨ C.gates[e].op = .or)
        (hi : C.gates[e].inputs = [p, q] ∨ C.gates[e].inputs = [q, p]) :
        nread x (n + e) = nmerge (nread x p) (nread x q) := by
      have h := hNeutralOp C.gates[e].op hop (hNeutralControls e he heE) (nread x p) (nread x q)
      change (C.wires (List.ofFn x)).getD (n + e) false = _
      rw [wires_getD_gate_ofFn C x he (hbackAll e he)]
      rcases hi with hi | hi
      · rw [hi]
        exact h.1
      · rw [hi]
        exact h.2
    have hNeutralEi (x : Fin n → Bool) : nread x (n + ei) = nmerge (x i) (nread x ni) := by
      rw [hNeutralReadGate x hneiLt heiE hniOp hniInputs, hNeutralReadI]
    have hNeutralEj (x : Fin n → Bool) : nread x (n + ej) = nmerge (x j) (nread x nj) := by
      rw [hNeutralReadGate x hnejLt hejE hnjOp hnjInputs, hNeutralReadJ]
    have hNeutralEt (x : Fin n → Bool) :
        nread x (n + et) = nmerge (valP (n + g0) (x i) (x j)) (nread x nt) := by
      rw [hNeutralReadGate x hnetLt hetE hntOp hntInputs, hNeutralReadT]
    have hNeutralEiBlock (x : Fin n → Bool) (b : Bool) : nread (nset x nb b) (n + ei) = nb := by
      rw [hNeutralEi, hNeutralSetI]
      simp [nmerge]
    have hNeutralEjBlock (x : Fin n → Bool) (a : Bool) : nread (nset x a nb) (n + ej) = nb := by
      rw [hNeutralEj, hNeutralSetJ]
      simp [nmerge]
    have hNeutralRawNotOutput (e : Nat) (he : e = ei ∨ e = ej) : C.output ≠ n + e := by
      intro hout
      rcases he with rfl | rfl
      · have h := hpf i j hij nb nc nb nb (by
          funext x
          change f (nset x nb nc) = f (nset x nb nb)
          rw [← heval (nset x nb nc), ← heval (nset x nb nb)]
          change nread (nset x nb nc) C.output = nread (nset x nb nb) C.output
          rw [hout, hNeutralEiBlock, hNeutralEiBlock])
        exact hNeutralOpp h.2
      · have h := hpf i j hij nc nb nb nb (by
          funext x
          change f (nset x nc nb) = f (nset x nb nb)
          rw [← heval (nset x nc nb), ← heval (nset x nb nb)]
          change nread (nset x nc nb) C.output = nread (nset x nb nb) C.output
          rw [hout, hNeutralEjBlock, hNeutralEjBlock])
        exact hNeutralOpp h.1
    have hNeutralCut (A : Finset Nat) (a b a' b' : Bool)
        (houtA : ∀ e ∈ A, C.output ≠ n + e)
        (hPairBoundary : ∀ e ∈ Eset, e ∉ A → ∀ p ∈ C.gates[e]!.inputs,
          pf.getD p false = true → valP p a b = valP p a' b')
        (hGateBoundary : ∀ e ∈ A, ∀ z (hz : z < s), z ∉ A → n + e ∈ C.gates[z].inputs →
          ∀ x : Fin n → Bool, nread (nset x a b) (n + e) = nread (nset x a' b') (n + e)) :
        a = a' ∧ b = b' := by
      apply hpf i j hij a b a' b'
      funext x
      let D (w : Nat) : Prop := pf.getD w false = true ∨ ∃ e ∈ A, w = n + e
      have hin (p : Fin n) (hp : ¬D p.val) : nset x a b p = nset x a' b' p := by
        have hi : p ≠ i := fun h => hp (Or.inl (h ▸ hiP))
        have hj : p ≠ j := fun h => hp (Or.inl (h ▸ hjP))
        simp [nset, hi, hj]
      have hgate (z : Nat) (hz : z < s) (hzD : ¬D (n + z)) (p : Nat)
          (hpIn : p ∈ C.gates[z].inputs) (hpD : D p) :
          nread (nset x a b) p = nread (nset x a' b') p := by
        have hzA : z ∉ A := fun h => hzD (Or.inr ⟨z, h, rfl⟩)
        rcases hpD with hpP | ⟨e, he, rfl⟩
        · have hzNotP : pf.getD (n + z) false = false := by
            cases h : pf.getD (n + z) false
            · rfl
            · exact False.elim (hzD (Or.inl h))
          have hzE : z ∈ Eset := by
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨hz, hzNotP, ?_⟩
            have hg : C.gates.getD z { op := .and, inputs := [] } = C.gates[z] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz]; rfl
            rw [hg]
            exact List.any_eq_true.mpr ⟨p, hpIn, hpP⟩
          have hpLt := hbackAll z hz p hpIn
          change (C.wires (List.ofFn (nset x a b))).getD p false =
            (C.wires (List.ofFn (nset x a' b'))).getD p false
          rw [hValP_indep a b x p (by omega) hpP, hValP_indep a' b' x p (by omega) hpP]
          exact hPairBoundary z hzE hzA p (by rwa [hbang z hz]) hpP
        · exact hGateBoundary e he z hz hzA hpIn x
      have houtD : ¬D C.output := by
        rintro (h | ⟨e, he, h⟩)
        · rw [houtNotP] at h
          cases h
        · exact houtA e he h
      rw [← heval (nset x a b), ← heval (nset x a' b')]
      exact wires_agree_outside C (nset x a b) (nset x a' b') D hbackAll hin hgate C.output houtLt houtD
    have hNeutralRawOnlyOther (e z : Nat) (hraw : (e = ei ∧ z = ej) ∨ (e = ej ∧ z = ei))
        (hUsers : ∀ d (hd : d < s), n + e ∈ C.gates[d].inputs → d = z) : False := by
      let A : Finset Nat := {ei, ej}
      have heLt : e < s := by rcases hraw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have houtE : C.output ≠ n + e := hNeutralRawNotOutput e (hraw.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left))
      have hzLt : z < s := by rcases hraw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hEdge : n + e ∈ C.gates[z].inputs := by
        rcases minimal_every_gate_used hn hpf hC e heLt with h | ⟨d, hd, _, hin⟩
        · exact False.elim (houtE h)
        · have hdEq := hUsers d hd hin
          subst d
          exact hin
      have h := hNeutralCut A nc nb nb nc (by
        intro d hd
        apply hNeutralRawNotOutput
        simpa only [A, Finset.mem_insert, Finset.mem_singleton] using hd) (by
        intro d hdE hdA p hp hpP
        have hdT : d = et := by
          simp only [hEeq, Finset.mem_insert, Finset.mem_singleton] at hdE
          rcases hdE with rfl | rfl | h
          · exact False.elim (hdA (by simp [A]))
          · exact False.elim (hdA (by simp [A]))
          · exact h
        subst d
        rw [hbang et hnetLt] at hp
        rw [hNeutralPairEq hnetLt hntInputs hntNotP hp hpP,
          hNeutralG0 nc nb (Or.inl rfl), hNeutralG0 nb nc (Or.inr rfl)]) (by
        intro u hu v hv hvA huv x
        have hu' : u = ei ∨ u = ej := by
          simpa only [A, Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hraw with ⟨heq, hzq⟩ | ⟨heq, hzq⟩
        · subst e
          subst z
          have hnj : nj = n + ei := (hNeutralOtherEq hnejLt hnjInputs hEdge
              (by have := j.isLt; omega)).symm
          rcases hu' with rfl | rfl
          · exact False.elim (hvA (by rw [hUsers v hv huv]; simp [A]))
          · rw [hNeutralEjBlock x nc, hNeutralEj (nset x nb nc), hnj, hNeutralEiBlock x nc]
            simp [nmerge]
        · subst e
          subst z
          have hni : ni = n + ej := (hNeutralOtherEq hneiLt hniInputs hEdge
              (by have := i.isLt; omega)).symm
          rcases hu' with rfl | rfl
          · rw [hNeutralEi (nset x nc nb), hNeutralEiBlock x nc, hni, hNeutralEjBlock x nc]
            simp [nmerge]
          · exact False.elim (hvA (by rw [hUsers v hv huv]; simp [A])))
      exact hNeutralOpp h.1
    have hNeutralRelayLastRaw (d c : Nat) (hraw : c = ei ∨ c = ej)
        (houtD : C.output ≠ n + d) (houtE : ∀ e ∈ Eset, C.output ≠ n + e)
        (hboundary : ∀ u v (hv : v < s), (u ∈ Eset ∨ u = d) → v ∉ Eset → v ≠ d →
          n + u ∈ C.gates[v].inputs → u = c) : False := by
      have hcut (a b a' b' : Bool)
          (hc : ∀ x : Fin n → Bool, nread (nset x a b) (n + c) = nread (nset x a' b') (n + c)) :=
        hNeutralCut (insert d Eset) a b a' b' (by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | he
          · exact houtD
          · exact houtE e he) (by
          intro e he hnot _ _ _
          exact False.elim (hnot (Finset.mem_insert_of_mem he))) (by
          intro u hu v hv hvA huv x
          have hu' := (Finset.mem_insert.mp hu).symm
          have hvE : v ∉ Eset := fun h => hvA (Finset.mem_insert_of_mem h)
          have hne : v ≠ d := fun h => hvA (Finset.mem_insert.mpr (Or.inl h))
          rw [hboundary u v hv hu' hvE hne huv]
          exact hc x)
      rcases hraw with rfl | rfl
      · exact hNeutralOpp (hcut nb nc nb nb (fun x =>
          (hNeutralEiBlock x nc).trans (hNeutralEiBlock x nb).symm)).2
      · exact hNeutralOpp (hcut nc nb nb nb (fun x =>
          (hNeutralEjBlock x nc).trans (hNeutralEjBlock x nb).symm)).1
    have hNeutralRawNoT (e : Nat) (he : e = ei ∨ e = ej) : n + e ∉ C.gates[et].inputs := by
      intro hin
      have heE : e ∈ Eset := he.elim (fun h => h ▸ heiE) (fun h => h ▸ hejE)
      have hne : n + e ≠ n + g0 := by
        intro h
        have h' : e = g0 := by omega
        exact (Finset.disjoint_left.mp hDisjSE hg0MemS) (h' ▸ heE)
      have hnt : nt = n + e := (hNeutralOtherEq hnetLt hntInputs hin hne).symm
      apply minimal_no_redundant_wire hn hpf hC et hnetLt (n + e) (hbackAll et hnetLt _ hin)
      intro x
      change nread x (n + et) = nread x (n + e)
      rw [hNeutralEt, hnt]
      by_cases h : valP (n + g0) (x i) (x j) = nb
      · obtain ⟨hi, hj⟩ := hNeutralG0Implies _ _ h
        rcases he with rfl | rfl
        · rw [hNeutralEi x, hi]
          simp [nmerge, h]
        · rw [hNeutralEj x, hj]
          simp [nmerge, h]
      · simp [nmerge, h]
    have hNeutralTOnlyExits (houtT : C.output ≠ n + et)
        (hUsers : ∀ e (he : e < s), n + et ∈ C.gates[e].inputs → e ∈ Eset) : False := by
      have hAbsorb (x : Fin n → Bool) (p : Nat) (hp : p = i.val ∨ p = j.val) :
          nmerge (nread x p) (nread x (n + et)) = nmerge (nread x p) (nread x nt) := by
        rw [hNeutralEt]
        by_cases h : valP (n + g0) (x i) (x j) = nb
        · obtain ⟨hi, hj⟩ := hNeutralG0Implies _ _ h
          have hpB : nread x p = nb := hp.elim (fun h => h ▸ (hNeutralReadI x).trans hi)
            (fun h => h ▸ (hNeutralReadJ x).trans hj)
          simp [nmerge, hpB]
        · simp [nmerge, h]
      have hReplace (e : Nat) (he : e < s) :
          isCanonGate (n + e) (redirect (n + et) nt C.gates[e]) ∧
          ∀ x : Fin n → Bool,
            C.gates[e].op.eval ((redirect (n + et) nt C.gates[e]).inputs.map (nread x)) =
              C.gates[e].op.eval (C.gates[e].inputs.map (nread x)) := by
        by_cases hin : n + et ∈ C.gates[e].inputs
        · have heE := hUsers e he hin
          have hpSpec : ∃ p, (p = i.val ∨ p = j.val) ∧
              (C.gates[e].op = .and ∨ C.gates[e].op = .or) ∧
              (C.gates[e].inputs = [p, n + et] ∨ C.gates[e].inputs = [n + et, p]) := by
            have hh : e = ei ∨ e = ej ∨ e = et := by
              simpa only [hEeq, Finset.mem_insert, Finset.mem_singleton] using heE
            rcases hh with rfl | rfl | rfl
            · have hnj : n + et = ni := hNeutralOtherEq hneiLt hniInputs hin
                (by have := i.isLt; omega)
              exact ⟨i.val, Or.inl rfl, hniOp, hnj.symm ▸ hniInputs⟩
            · have hnj : n + et = nj := hNeutralOtherEq hnejLt hnjInputs hin
                (by have := j.isLt; omega)
              exact ⟨j.val, Or.inr rfl, hnjOp, hnj.symm ▸ hnjInputs⟩
            · exact False.elim ((Nat.lt_irrefl _) (hbackAll _ he _ hin))
          obtain ⟨p, hp, hop, hi⟩ := hpSpec
          have hpN : p < n := by
            rcases hp with rfl | rfl
            · exact i.isLt
            · exact j.isLt
          have hpEt : p ≠ n + et := by omega
          have hpLt : p < n + e := by omega
          have hetLtE := hbackAll e he _ hin
          have hntLtE : nt < n + e := by omega
          have hpNt : p ≠ nt := by
            intro hh
            have hP : pf.getD p false = true := hp.elim (fun h => h ▸ hiP) (fun h => h ▸ hjP)
            rw [hh, hntNotP] at hP
            cases hP
          have hctrl := hNeutralControls e he heE
          rcases hi with hi | hi
          · have hr : (redirect (n + et) nt C.gates[e]).inputs = [p, nt] := by
              simp [redirect, hi, hpEt]
            refine ⟨Or.inr ⟨hop, p, nt, hpLt, hntLtE, hpNt, hr⟩, ?_⟩
            intro x
            rw [hr, hi]
            simp only [List.map_cons, List.map_nil]
            rw [(hNeutralOp _ hop hctrl _ _).1, (hNeutralOp _ hop hctrl _ _).1, hAbsorb x p hp]
          · have hr : (redirect (n + et) nt C.gates[e]).inputs = [nt, p] := by
              simp [redirect, hi, hpEt]
            refine ⟨Or.inr ⟨hop, nt, p, hntLtE, hpLt, hpNt.symm, hr⟩, ?_⟩
            intro x
            rw [hr, hi]
            simp only [List.map_cons, List.map_nil]
            rw [(hNeutralOp _ hop hctrl _ _).2, (hNeutralOp _ hop hctrl _ _).2, hAbsorb x p hp]
        · have hm : C.gates[e].inputs.map (fun u => if u = n + et then nt else u) =
              C.gates[e].inputs := by
            calc
              _ = C.gates[e].inputs.map id := by
                apply List.map_congr_left
                intro u hu
                have hne : u ≠ n + et := fun h => hin (h ▸ hu)
                simp [hne]
              _ = _ := List.map_id _
          have hr : redirect (n + et) nt C.gates[e] = C.gates[e] := by
            unfold redirect
            rw [hm]
          exact ⟨hr.symm ▸ hcanon e he, fun x => by rw [hr]⟩
      exact minimal_no_redirect hn hpf hC hnetLt (by omega) houtT
        (fun e he => (hReplace e he).1) (fun x e he => (hReplace e he).2 x)
    have hEsc : ∀ e ∈ Eset, C.output ≠ n + e → ∃ z, edge e z ∧ z ∉ Sset ∧ z ∉ Eset := by
      intro e he hout
      by_contra hno
      have hUsers (z : Nat) (hz : z < s) (hin : n + e ∈ C.gates[z].inputs) : z ∈ Eset := by
        have hez : e < z := by have := hbackAll z hz _ hin; omega
        have hge := hEAfter e he
        have hzS : z ∉ Sset := by
          rw [hSeq, Finset.mem_singleton]
          omega
        by_contra hzE
        exact hno ⟨z, ⟨hz, hin⟩, hzS, hzE⟩
      have he' : e = ei ∨ e = ej ∨ e = et := by
        simpa only [hEeq, Finset.mem_insert, Finset.mem_singleton] using he
      rcases he' with hh | hh | hh
      · subst e
        apply hNeutralRawOnlyOther ei ej (Or.inl ⟨rfl, rfl⟩)
        intro z hz hin
        have hz' := hUsers z hz hin
        simp only [hEeq, Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | h | rfl
        · exact False.elim ((Nat.lt_irrefl _) (hbackAll _ hz _ hin))
        · exact h
        · exact False.elim (hNeutralRawNoT ei (Or.inl rfl) hin)
      · subst e
        apply hNeutralRawOnlyOther ej ei (Or.inr ⟨rfl, rfl⟩)
        intro z hz hin
        have hz' := hUsers z hz hin
        simp only [hEeq, Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with h | rfl | rfl
        · exact h
        · exact False.elim ((Nat.lt_irrefl _) (hbackAll _ hz _ hin))
        · exact False.elim (hNeutralRawNoT ej (Or.inr rfl) hin)
      · subst e
        exact hNeutralTOnlyExits hout hUsers
    have hNeutralJoinIdem (d : Nat) (hid : edge ei d) (hjd : edge ej d)
        (x : Fin n → Bool) (b : Bool)
        (hi : nread x (n + ei) = b) (hj : nread x (n + ej) = b) : nread x (n + d) = b := by
      obtain ⟨hd, hid⟩ := hid
      obtain ⟨_, hjd⟩ := hjd
      have hne : n + ei ≠ n + ej := by omega
      rcases hcanon d hd with ⟨_, p, _, hins⟩ | ⟨hop, p, q, _, _, _, hins⟩
      · rw [hins] at hid hjd
        simp only [List.mem_singleton] at hid hjd
        exact False.elim (hne (hid.trans hjd.symm))
      · rw [hins] at hid hjd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hid hjd
        have hpq : (p = n + ei ∧ q = n + ej) ∨ (p = n + ej ∧ q = n + ei) := by
          rcases hid with hI | hI <;> rcases hjd with hJ | hJ
          · exact False.elim (hne (hI.trans hJ.symm))
          · exact Or.inl ⟨hI.symm, hJ.symm⟩
          · exact Or.inr ⟨hJ.symm, hI.symm⟩
          · exact False.elim (hne (hI.trans hJ.symm))
        have hval (w : Nat) (hw : w = n + ei ∨ w = n + ej) : nread x w = b := by
          rcases hw with rfl | rfl <;> assumption
        have hp := hval p (hpq.elim (Or.inl ∘ And.left) (Or.inr ∘ And.left))
        have hq := hval q (hpq.elim (Or.inr ∘ And.right) (Or.inl ∘ And.right))
        change (C.wires (List.ofFn x)).getD (n + d) false = b
        rw [wires_getD_gate_ofFn C x hd (hbackAll d hd), hins]
        change C.gates[d].op.eval [nread x p, nread x q] = b
        rw [hp, hq]
        rcases hop with ho | ho <;> cases b <;> simp [ho, GateOp.eval]
    have hRelayFalse : ∀ {u v w d h : Nat}, u ≠ v → u ≠ w → v ≠ w →
        Eset = {u, v, w} → edge u d → edge v d → edge d w → edge w h →
        C.output ≠ n + d → (∀ e ∈ Eset, C.output ≠ n + e) →
        (∀ {b z}, (b ∈ Eset ∨ b = d) → (z ∉ Eset ∧ z ≠ d) →
          edge b z → b = w ∧ z = h) → False := by
      intro u v w d h huv huw hvw hE hud hvd hdw _ houtD houtE hboundary
      have hwE : w ∈ Eset := by rw [hE]; simp
      have hw' : w = ei ∨ w = ej ∨ w = et := by
        simpa only [hEeq, Finset.mem_insert, Finset.mem_singleton] using hwE
      have hRaw (hw : w = ei ∨ w = ej) : False :=
        hNeutralRelayLastRaw d w hw houtD houtE (fun b z hz hb hzE hzd hin =>
          (hboundary hb ⟨hzE, hzd⟩ ⟨hz, hin⟩).1)
      rcases hw' with hw | hw | hw
      · exact hRaw (Or.inl hw)
      · exact hRaw (Or.inr hw)
      · subst w
        have hraw (z : Nat) (hz : z ∈ Eset) (hnt : z ≠ et) : z = ei ∨ z = ej := by
          simp only [hEeq, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz
          · exact Or.inl hz
          · exact Or.inr hz
          · exact False.elim (hnt hz)
        have huE : u ∈ Eset := by rw [hE]; simp
        have hvE : v ∈ Eset := by rw [hE]; simp
        have hEdges : edge ei d ∧ edge ej d := by
          rcases hraw u huE huw with hU | hU <;> rcases hraw v hvE hvw with hV | hV
          · exact False.elim (huv (hU.trans hV.symm))
          · exact ⟨hU ▸ hud, hV ▸ hvd⟩
          · exact ⟨hV ▸ hvd, hU ▸ hud⟩
          · exact False.elim (huv (hU.trans hV.symm))
        obtain ⟨hid, hjd⟩ := hEdges
        have hgd : g0 < d := by
          obtain ⟨hd, hin⟩ := hid
          have hh := hbackAll d hd _ hin
          have hge := hEAfter ei heiE
          omega
        obtain ⟨_, hdw⟩ := hdw
        have hsrc : nt = n + d :=
          (hNeutralOtherEq hnetLt hntInputs hdw (by omega)).symm
        apply minimal_no_redundant_wire hn hpf hC et hnetLt (n + d) (hbackAll et hnetLt _ hdw)
        intro x
        change nread x (n + et) = nread x (n + d)
        rw [hNeutralEt, hsrc]
        by_cases hh : valP (n + g0) (x i) (x j) = nb
        · obtain ⟨hi, hj⟩ := hNeutralG0Implies _ _ hh
          have hdi := hNeutralJoinIdem d hid hjd x nb
            (by rw [hNeutralEi x, hi]; simp [nmerge])
            (by rw [hNeutralEj x, hj]; simp [nmerge])
          simp [nmerge, hh, hdi]
        · simp [nmerge, hh]
    exact Or.inr ⟨i, j, Bool.not c, Bool.not c, hij, hNeutralCount hNeutral hEsc hRelayFalse⟩

end PEqualNP.Outside.L_lib_7554_aux

theorem PEqualNP.Outside.L_lib_7554 :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 4 ≤ n → (∀ (i j : Fin n), i < j → ∀ (a₁ b₁ a₂ b₂ : Bool), (fun x : Fin n → Bool => f (Function.update (Function.update x i a₁) j b₁)) = (fun x : Fin n → Bool => f (Function.update (Function.update x i a₂) j b₂)) → a₁ = a₂ ∧ b₁ = b₂) → ∀ k : ℕ, 1 ≤ k → PEqualNP.MetaComplexity.HasCircuitSize n f (k + 7) → (∃ (i : Fin n) (a : Bool), PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => f (Function.update x i a)) (k + 3)) ∨ (∃ (i j : Fin n) (a b : Bool), i < j ∧ PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => f (Function.update (Function.update x i a) j b)) k) :=
  PEqualNP.Outside.L_lib_7554_aux.solve_7554
