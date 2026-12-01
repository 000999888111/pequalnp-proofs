import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97551__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282366920938463463372629380277207040 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18446744073691658752 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4294961888 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (60128 : ℕ).testBit (tableIndex x)

def rowVec (n r : Nat) : Fin n → Bool :=
  fun j => r.testBit j.val

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else x ⟨j.val - 1, by omega⟩

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def SVal.eval (ws : List Bool) : SVal → Bool
  | SVal.c b => b
  | SVal.w idx => ws.getD idx false

def svGet (mp : List SVal) (k : Nat) : SVal :=
  mp.getD k (SVal.c false)

def initMap (n : Nat) (i : Fin (n + 1)) (b : Bool) : List SVal :=
  List.ofFn fun j : Fin (n + 1) =>
    if j.val < i.val then SVal.w j.val
    else if j.val = i.val then SVal.c b
    else SVal.w (j.val - 1)

def stepAnd2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c false, _ => (SVal.c false, none)
  | _, SVal.c false => (SVal.c false, none)
  | SVal.c true, v => (v, none)
  | v, SVal.c true => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.and, [i1, i2]⟩)

def stepOr2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c true, _ => (SVal.c true, none)
  | _, SVal.c true => (SVal.c true, none)
  | SVal.c false, v => (v, none)
  | v, SVal.c false => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.or, [i1, i2]⟩)

def stepNot1 (a1 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1 with
  | SVal.c v => (SVal.c (!v), none)
  | SVal.w i1 => (SVal.w nextW, some ⟨GateOp.not, [i1]⟩)

def stepGate (g : Gate) (mp : List SVal) (nextW : Nat) : SVal × Option Gate :=
  match g.op, g.inputs with
  | GateOp.and, [] => (SVal.c true, none)
  | GateOp.and, [k1] => (svGet mp k1, none)
  | GateOp.and, [k1, k2] => stepAnd2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.or, [] => (SVal.c false, none)
  | GateOp.or, [k1] => (svGet mp k1, none)
  | GateOp.or, [k1, k2] => stepOr2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.not, [] => (SVal.c true, none)
  | GateOp.not, k1 :: _ => stepNot1 (svGet mp k1) nextW
  | _, _ => (SVal.c false, none)

def reduceGates : Nat → List Gate → List SVal → List SVal × List Gate
  | _, [], mp => (mp, [])
  | nextW, g :: gs, mp =>
    let res := stepGate g mp nextW
    match res.2 with
    | none => reduceGates nextW gs (mp ++ [res.1])
    | some g' =>
      let recRes := reduceGates (nextW + 1) gs (mp ++ [res.1])
      (recRes.1, g' :: recRes.2)

def foldWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem getD_append_lt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : k < xs.length) :
    (xs ++ [y]).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem getD_append_eq {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem getD_append_gt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : xs.length < k) :
    (xs ++ [y]).getD k d = d := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem svGet_append_lt (mp : List SVal) (sv : SVal) (k : Nat) (hk : k < mp.length) :
    svGet (mp ++ [sv]) k = svGet mp k := getD_append_lt mp sv (SVal.c false) k hk

private theorem svGet_append_eq (mp : List SVal) (sv : SVal) :
    svGet (mp ++ [sv]) mp.length = sv := getD_append_eq mp sv (SVal.c false)

private theorem svGet_append_gt (mp : List SVal) (sv : SVal) (k : Nat) (hk : mp.length < k) :
    svGet (mp ++ [sv]) k = SVal.c false := getD_append_gt mp sv (SVal.c false) k hk

private theorem eval_sval_append (ws : List Bool) (v : Bool) (sv : SVal)
    (hlt : ∀ idx, sv = SVal.w idx → idx < ws.length) :
    SVal.eval (ws ++ [v]) sv = SVal.eval ws sv := by
  cases sv with
  | c b => rfl
  | w idx => exact getD_append_lt ws v false idx (hlt idx rfl)

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : n ≤ k) :
    (List.ofFn f).getD k d = d := by
  rw [List.getD_eq_default]
  simpa using hk

private theorem stepAnd2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepAnd2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 && SVal.eval wSmall a2) = SVal.eval wSmall (stepAnd2 a1 a2 nextW).1 ∧
              (∀ idx, (stepAnd2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepAnd2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 && SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | false => simp [stepAnd2, SVal.eval]
    | true =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepAnd2, SVal.eval]
      | w i2 => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | false => simp [stepAnd2, SVal.eval]
      | true => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepAnd2, SVal.eval, GateOp.eval]

private theorem stepOr2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepOr2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 || SVal.eval wSmall a2) = SVal.eval wSmall (stepOr2 a1 a2 nextW).1 ∧
              (∀ idx, (stepOr2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepOr2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 || SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | true => simp [stepOr2, SVal.eval]
    | false =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepOr2, SVal.eval]
      | w i2 => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | true => simp [stepOr2, SVal.eval]
      | false => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepOr2, SVal.eval, GateOp.eval]

private theorem stepNot1_spec (a1 : SVal) (nextW : Nat) (wSmall : List Bool) :
    match (stepNot1 a1 nextW).2 with
    | none => (!(SVal.eval wSmall a1)) = SVal.eval wSmall (stepNot1 a1 nextW).1 ∧
              (∀ idx, (stepNot1 a1 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepNot1 a1 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (!(SVal.eval wSmall a1)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 => simp [stepNot1, SVal.eval]
  | w i1 => simp [stepNot1, SVal.eval, GateOp.eval]

private theorem stepGate_spec (g : Gate) (mp : List SVal) (nextW : Nat) (wBig wSmall : List Bool)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (match (stepGate g mp nextW).2 with
    | none =>
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = SVal.eval wSmall (stepGate g mp nextW).1 ∧
      (∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW)
    | some g' =>
      (stepGate g mp nextW).1 = SVal.w nextW ∧
      (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)) := by
  have hlt_svGet : ∀ k idx, svGet mp k = SVal.w idx → idx < nextW := by
    intro k idx hk
    unfold svGet at hk
    by_cases hkl : k < mp.length
    · rw [List.getD_eq_getElem _ _ hkl] at hk
      exact hlt _ (List.getElem_mem hkl) idx hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)] at hk
      cases hk
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      rw [hmap k1, hmap k2]
      exact stepAnd2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      rw [hmap k1, hmap k2]
      exact stepOr2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · change (match (stepNot1 (svGet mp k1) nextW).2 with
        | none => (!(wBig.getD k1 false)) = SVal.eval wSmall (stepNot1 (svGet mp k1) nextW).1 ∧
                  ∀ (idx : ℕ), (stepNot1 (svGet mp k1) nextW).1 = SVal.w idx → idx < nextW
        | some g' => (stepNot1 (svGet mp k1) nextW).1 = SVal.w nextW ∧
                  (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                  (!(wBig.getD k1 false)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false))
      rw [hmap k1]
      exact stepNot1_spec (svGet mp k1) nextW wSmall

private theorem reduceGates_inv (gs : List Gate) (nextW : Nat) (mp : List SVal) (wBig wSmall : List Bool)
    (hwB : wBig.length = mp.length)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let res := reduceGates nextW gs mp
    res.2.length ≤ gs.length ∧
    (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (∀ k, (foldWires gs wBig).getD k false = SVal.eval (foldWires res.2 wSmall) (svGet res.1 k)) := by
  induction gs generalizing nextW mp wBig wSmall with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), hmap⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    have hspec := stepGate_spec g mp nextW wBig wSmall hwS hlt hmap hg
    set vBig := g.op.eval (g.inputs.map fun i => wBig.getD i false)
    have hwB' : (wBig ++ [vBig]).length = (mp ++ [(stepGate g mp nextW).1]).length := by
      simp [hwB]
    simp only [reduceGates, foldWires, List.foldl_cons]
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      rw [hopt] at hspec
      have hres1 : ∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW := hspec.2
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact hlt sv h idx hidx
        · simp only [List.mem_singleton] at h
          subst h
          exact hres1 idx hidx
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval wSmall (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq]
            exact hspec.1
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih nextW (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) wSmall hwB' hwS hlt' hmap' hgs
      refine ⟨Nat.le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2⟩
    | some g' =>
      rw [hopt] at hspec
      have hres1 : (stepGate g mp nextW).1 = SVal.w nextW := hspec.1
      have hg' : g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 := hspec.2.1
      have hev : vBig = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := hspec.2.2
      set vSmall := g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)
      have hwS' : (wSmall ++ [vSmall]).length = nextW + 1 := by simp [hwS]
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW + 1 := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact Nat.lt_trans (hlt sv h idx hidx) (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h
          rw [h, hres1] at hidx
          injection hidx with heq
          omega
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval (wSmall ++ [vSmall]) (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          have hsub : ∀ idx, svGet mp k = SVal.w idx → idx < wSmall.length := by
            intro idx hidx
            unfold svGet at hidx
            rw [List.getD_eq_getElem _ _ hk1m] at hidx
            exact hwS ▸ hlt _ (List.getElem_mem hk1m) idx hidx
          rw [eval_sval_append wSmall vSmall (svGet mp k) hsub]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq, hres1, SVal.eval, ← hwS, getD_append_eq]
            exact hev
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) (wSmall ++ [vSmall]) hwB' hwS' hlt' hmap' hgs
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_cons.mp hg0 with rfl | hmem
        · exact hg'
        · exact hrec.2.1 g0 hmem
      · intro k
        have hk_eq := hrec.2.2 k
        simp only [foldWires, List.foldl_cons, vBig, vSmall] at hk_eq ⊢
        exact hk_eq

private theorem stepGate_eq_indep (g : Gate) (mp : List SVal) (nextW : Nat) (w0 w1 : List Bool) (g' : Gate)
    (hsome : (stepGate g mp nextW).2 = some g')
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | false => simp [stepAnd2, hsv1] at hsome
        | true => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
          | w i2 => simp [stepAnd2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | true => simp [stepOr2, hsv1] at hsome
        | false => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
          | w i2 => simp [stepOr2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 => simp [stepNot1, hsv1] at hsome
      | w i1 =>
        have e1 := heq k1 ⟨i1, hsv1⟩
        change (!(w0.getD k1 false)) = (!(w1.getD k1 false))
        rw [e1]

private theorem reduceGates_len_le (nextW : Nat) (gs : List Gate) (mp : List SVal) :
    (reduceGates nextW gs mp).2.length ≤ gs.length := by
  induction gs generalizing nextW mp with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [reduceGates]
    cases (stepGate g mp nextW).2 with
    | none => exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih _ _)

private theorem reduceGates_eq_len_indep (gs : List Gate) (nextW : Nat) (mp : List SVal) (w0 w1 : List Bool)
    (hlen : (reduceGates nextW gs mp).2.length = gs.length)
    (hw0 : w0.length = mp.length)
    (hw1 : w1.length = mp.length)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    (∀ k, (∃ idx, svGet (reduceGates nextW gs mp).1 k = SVal.w idx) →
      (foldWires gs w0).getD k false = (foldWires gs w1).getD k false) := by
  induction gs generalizing nextW mp w0 w1 with
  | nil => exact heq
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    simp only [reduceGates] at hlen ⊢
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      exfalso
      simp only [hopt] at hlen
      have hle := reduceGates_len_le nextW gs (mp ++ [(stepGate g mp nextW).1])
      simp only [List.length_cons] at hlen
      omega
    | some g' =>
      simp only [hopt, List.length_cons, Nat.succ.injEq] at hlen
      have hv : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) :=
        stepGate_eq_indep g mp nextW w0 w1 g' hopt hg heq
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      have hw0' : (w0 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw0]
      have hw1' : (w1 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw1]
      have heq' : ∀ k, (∃ idx, svGet (mp ++ [(stepGate g mp nextW).1]) k = SVal.w idx) →
          (w0 ++ [v0]).getD k false = (w1 ++ [v0]).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk1 : k < mp.length
        · have hk10 : k < w0.length := hw0 ▸ hk1
          have hk11 : k < w1.length := hw1 ▸ hk1
          rw [svGet_append_lt mp _ k hk1] at hidx
          rw [getD_append_lt w0 v0 false k hk10, getD_append_lt w1 v0 false k hk11]
          exact heq k ⟨idx, hidx⟩
        · by_cases hk2 : k = mp.length
          · subst hk2
            rw [← hw0, getD_append_eq, hw0, ← hw1, getD_append_eq]
          · have hkgt : mp.length < k := by omega
            rw [svGet_append_gt mp _ k hkgt] at hidx
            cases hidx
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (w0 ++ [v0]) (w1 ++ [v0]) hlen hw0' hw1' hgs heq'
      intro k hk
      have hk_eq := hrec k hk
      simp only [foldWires, List.foldl_cons, v0, hv] at hk_eq ⊢
      exact hk_eq

theorem essential_drop {n : Nat} (i : Fin (n + 1)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y1 : Fin n → Bool) (h_nc : g y0 ≠ g y1)
    (m : Nat) (h_sub : ∀ t : Nat, HasCircuitSize n g t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  set res := reduceGates n C.gates (initMap n i b)
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  have hinv : ∀ x : Fin n → Bool,
      res.2.length ≤ C.gates.length ∧
      (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires res.2 (List.ofFn x)) (svGet res.1 k)) :=
    fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan
  cases hsvOut : svGet res.1 C.output with
  | c bv =>
    exfalso
    have hy0 : g y0 = bv := by
      have h0 := (hinv y0).2.2 C.output
      rw [hsvOut, SVal.eval] at h0
      rw [← h_eq y0, ← hev (insertBit i b y0)]
      exact h0
    have hy1 : g y1 = bv := by
      have h1 := (hinv y1).2.2 C.output
      rw [hsvOut, SVal.eval] at h1
      rw [← h_eq y1, ← hev (insertBit i b y1)]
      exact h1
    exact h_nc (hy0.trans hy1.symm)
  | w outIdx =>
    have hlt_len : res.2.length < C.gates.length := by
      by_contra hnot
      have hle := (hinv y0).1
      have heq_len : res.2.length = C.gates.length := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      have heq01 : ∀ k, (∃ idx, svGet (initMap n i b) k = SVal.w idx) →
          (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk : k < n + 1
        · rw [getD_ofFn x0 false k hk, getD_ofFn x1 false k hk]
          have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ i := by
            intro heq_fin
            have hki : k = i.val := congrArg Fin.val heq_fin
            unfold svGet initMap at hidx
            rw [getD_ofFn _ (SVal.c false) k hk] at hidx
            dsimp only at hidx
            by_cases h1 : k < i.val <;> simp_all
          exact h_diff ⟨k, hk⟩ hne
        · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
          rw [getD_ofFn_ge x0 false k hkge, getD_ofFn_ge x1 false k hkge]
      have h_eq_out := reduceGates_eq_len_indep C.gates n (initMap n i b) (List.ofFn x0) (List.ofFn x1)
        heq_len (by simp [initMap]) (by simp [initMap]) hfan heq01 C.output ⟨outIdx, hsvOut⟩
      have hf0 : f x0 = (foldWires C.gates (List.ofFn x0)).getD C.output false := (hev x0).symm
      have hf1 : f x1 = (foldWires C.gates (List.ofFn x1)).getD C.output false := (hev x1).symm
      exact h_ess (hf0.trans (h_eq_out.trans hf1.symm))
    let C' : Circuit := ⟨res.2, outIdx⟩
    have hC' : FanInTwo C' := (hinv y0).2.1
    have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
      intro x
      change SVal.eval (foldWires res.2 (List.ofFn x)) (SVal.w outIdx) = g x
      rw [← hsvOut, ← (hinv x).2.2 C.output, ← h_eq x]
      exact hev (insertBit i b x)
    have hm : m ≤ res.2.length := h_sub res.2.length ⟨C', hC', Nat.le_refl _, hev'⟩
    have hszC : C.gates.length ≤ t := hsz
    omega

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn3) rows

def c_Kw_0 : List Nat := [
0x400000000000000000000748270136000000000000000000000001d000000000001ce00000000000000000000000000000000000000000000000000000e601100000000e507201bc0000e3000000000000000000000000000000000000000000000000000000000c000009a0710264130017006803c0160040038004006006,
0x414002302a83cc00000000003c800000000000000000000000000000000000000000000007881c4066000078000006405400a83bc00000000000000a60000000000000000000000000009f0000000000000000027800000007703b400000007600c400000000002741d6070075000000000000000000000000000000000000,
0x40e6000000000000000000000001ee0a900000000000a800000000000a701a0000000000000029800000005281c81ec0a4051828814200000000000000000000000000000000000000000000000000000000000000000000000000000000007a80000000000000000000000000000000000000000001e80000000000000000,
0x400000000000000000000000000000000000000000000000000d41600000000000000000057800015c05600003f0000000000000000002400002b40000000000000000000000000000000000000000000ac000000003000000000001f600005580001f400c07c80001f0000000000000001b00000001540000000000000000,
0x4000075000000000000000000000000000000408000000080800007010001b800000000007f800000000000000001fc00000000000e805700000000000360000098000000000000000000000000001fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000094000000,
0x400000003c81e004e11803b845c00011608a800022800008980002240000000444220000000000000010f08702c800000000000000000000000000000000000000000010d000000021810b0850424000108000041c00000000000000000000000418000000000000020a00000000000000b108201d8000000000040c000000,
0x400007b00000000000000000000000000000000000000000000000000ba000000000000005c8000000000000000000000000000000000b80000000000000090800000012000000000000b705b01e800011f08f000016a11d08e016016811b00000002340b30000000000000000000000000000000000000000000000232000,
0x400000000004a000000000002f4000000000000000000000000000000000000000000000000000000000000c800000000000000001780000000024000000093800024c00000000e400000000000000000000000000176000000000000000000000000000590000000000000000000000000001404942481230000000000122,
0x400000000004ac00000000004a80b6000000000000007c01d0000000000000000025200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be0000000000000000000000000000000000000000000000000000000016800000000000000000000000000000010,
0x4000139000000007800000004e00001370000000000000000000026c000000000000000003f000000000000000000000000000000000000000000026a00000004d000000000004cc07607d0000000264131098000002200000004bc0000000970000000000000000000000000004b400000000000000000000000000258000,
0x40000000a105040000000a00000000000061830800013f000030418000000000000ba000000000000007f01e800000000000004f827a000000000000013c0000000000000000000000000005f800000000000000000000000000000000000000000000005c000000000000009d8000000000000000000013a0000000000000,
0x429c00000000000000000000000000000000000000014d0000000106000000000000014c00000001040000a5800029402b00000000000000a48520000000000000000000000000000000000000000102000000000028e146000000007e03e00000001000000a280000540290a200000000000a181780000000000000000000,
0x4000000000000010e01d0430000000000000000000015206305440000000000540000000030017c000000000000018a00000000700820c4000000000000e020000010a08400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029e000,
0x4000000000000000000000000000000000ab81082ac0000000000000000000000000000000000000000cc00000001960ca04400000000630000000192000000000002c06200000000000000aa807c2a8000000000000000000000000000000000000190000000031c000000000004c03c06100000002a6000000000002400a,
0x400000000000002b4000000000000000006900000000000000344000000000000000000000000000000d000000000000000250224000000024800019e00000001202b200000000000000ce000000008e0cd000000008c02c022811008615800000000000000000000000000000000000000000000000000000000000000000,
0x4000169048023c0d208e0b4059c1b20d804681400d008c045835c000000000000000016604503581aa0000338198000065032059409e0d401705902c6162027034c05a161000000009a1600af85780000000260050010005000000009615d00005700000000000000000000000000000000000000002b60000000000000000,
0x40000510000000000000000000000000000005dc00000000000002ec0000ba80000000000ba037c000000000037800017304b81b80000000b905c412c02000000000da0dd00d00082e00000000000000000000000005e09504a024c12416f04881b00d606a0b700002da16c06e00002d60db0b503680000000000000000000,
0x10bc83840a4000000000000000000000002f00000000000000000000000000000000000000000e001080000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x40005ad0fb07e00d017a00504d41461330b904c412c12f0368e1801a06c000019c02245909307f002c13902708042c813701687fc1a62c804404ec058203069177c09806b01f8afc0564be02112ec08625a01c801809457a02692f408828c01e00e00964c102492d408c4b302292e40904b70238000b5a1f60fc01a03f4179,
0x408828c01e00e00964c102492d408c4b302292e40904b70238000b5a0690bc80282660a2098825825e06d1c300340d8000033805426a16c230849c3f417909c813826e02d168034427602c2ef81300d603f15f80ac97c04225d810c4b40390030128af404d25e811051803c01c012c98204925a811896604525c812096e047,
0x497604312d00e400c04a2bd013497a04414600f007004b03485e498204925a811896604525c812096e04700016b43ec17b00504d415813305484c414e12f0528e5c03c38f00e0e2c0bc38902004e409c1370168b041982c30668b1c19c2cf06804ec0585df02601ac07e2bf01592f80844bb021896807200602515e809a4bd,
0x427602c2ef81300d603f165033c57e02b25f010897604312d00e497a04409b80b400c04a14600f027204e2bd013407004b25b811c972048259811496a04626081240005ad0bd00282620a109781b470c00d03600000ce01109a85ac26616a22c84943f017a09c813826e02d164022027602c2ef81300d603f15f80ac97c042,
0x40002c10c180ac97c17e0000afc3040d22ef85f40002030c080b0bbe17d00004ec3001602ef85f400006b0bf8570bbe17d00012f82fc1612d685e80005df0be857cb5a17a000073c2f815e2d685e80001070bd8574b5a17a00000e42f200d1c382800d800009700280ce01209a836c2660da09883648b60bb0fb05ec0d2179,
0x457e18203585fc27618016506205821832ef85f40001f70bf056c97c17e0000b7031a15a25f05f80002d70c6056497c17e0000b4c3160d125f05f80002d00c5034097c17e0000b3c3120cf25f05f80002ca0c4022097c17e0000b2030e0ce25f05f80002c70c3056097c17e0000b1430a0cd25f05f80002c30c2033097c17e,
0x42fe2d00c50b1c30c2bf0c10000266190000019c01206902f01b412c39107b8e2814e06b0bf8b2030e2c30c200003f01310c780000ce01d03481000da06d1c983e87100a503585fc594188160860c3ee17e00004bc31c00d1c382800d800009700280ce012034806c27216e09b85b426a0db09983682620d922d82ec8a0121,
0x484e07621002c420e17b01c85e4b5a17a0000a5c52028e0e2071c3260c001d03586ac03007e000c20a08d081835c20206707f8228b5a17a08385ec00028f0e2864800006900f019c01206d0068e5815839107c0e1c14606b0bf8b3c3122c80c38afc30400009a864400006703081a403806d0068e641f638e0548e1c14406b,
0x46bc0ef14b00204c800b09b00288b00111c8002427202e03300000da19409d8600266190097863826a191164061cbbe17d03585fc00020108280ec3fc06809806540141390b984dc1ba13b0c004cc32012f0c704d432200001d87f826006d0ca03ac1fc0031ab02fc1fa01f01d000806a02901b830820a068081836020204f,
0x420a18f0ca87fc24406900d914004e28e05f8d5c1d825d0c78b043061310cb000040210501d865c0661360050e2408013901701a032a06d0ca07fc2464510920a3c18035607684ec3001310cb04cc32012f0c704d43222c10c1977c2fa000100841407625d0c785a40da00d0fc063c70e0a12ef85f457e18200004c432c03d,
0x44ca25e139064832a19902d8cec134008002832800c00309900142520d106a033c0ca0cd0320fdc2003ec012801c0080d30038000af425c13389c83261980070664216197085065421219308400003344080cb800c20617108085c01fe09507e807c20e17b00007283901c60e204100761950cb80e82d05ad0bd000039a201,
0x433000e00380101a60070cd804c00057a13289884d41920ca0658336006067839c19a0dc065806466c138004001400613500284b41a20891fe84087e40fe00380101a600700015e84da2620c906504dc1970cd001819a09b065806467405b004001400601000284ac1a20d506781987ea0361f7015800e004069801c00057a,
0x40da0621cc02b43fa06b0fc81a43f606a08385ec07217916386185a018a165062059018703585fcbbe17d0fb85f840618100015e832e1cd09b89b44dc19d02c8a8010446304390c016c39a01a0b4c3160000e6880406e13703389bc338006068838819e06c066837019601919504b801000500281f40060101fd01d07ea037,
0x432e1cd09b89b433c00308080881fa03208180c41fe0141b300a86c003e1af00a006800201b850852a03814f003c53001814b00208ae08523000548b401222c00440cc00001d86540d201c0e2844871c01a212045439607913106688620b50c980947da0350ca81587de0730e382cc39205721702d020a18f10000583fe090,
0x439602621301e053c00f14c006052c008132002c06e19c23000548b401222c0044720009033000038a11d03483248600b61cd00d04dc19d082863c4000160ff82400da0620e4815c38e0b31cc02b485c0b40fc81a43f606a0fe81ac20e17b01c85e45a018a165062059018703585fc5a618b10186043ee17e2ef85f400057a,
0x42f22d00c50b3c3122c70c30b043062030c087dc2fc06b0bf977c2fa2d30c58000af41970e684dc33e13000200144ca0f9004837872206003600000d20c900184dc7340341fa03fc7fe103164061c0d617f169862c0000060cb84dc0cc26f0ce800c20202207e80c820603107f80506cc02a1b000f86bc02801a0008076195,
0x406010101103fc0a83650a38d5c0b836604080d800403b0ca87242260350a4909422829e0078a7417826300d0a3c04e1050c7918019045f0aa0e3c03845100d880002c06800007fc12006d065871c23c39b05790c416a26f0ce819c0c21cb08d871423439902a90bc23826d0cf07f40d61fb03507e40d2007002041c2f6039,
0x413e0fd0790d8428a35f0a20d9c2941070bd800052c29814f041006e1a0006072c11e1c9047071c0d01040b7871432428e0530e2018806c017080002c1ff04a07f41261f904887ec124138005073c2f85ad0bd04d432212f0c704cc3201310cb04ec3002c10c1977c2fa1f70bf080c3020002bd04d839819e001840c1e20fd,
0x406800201b868020a18f0e6067853e0ae14c82ac52e0aa14602900761941cc81887260c71c8818070c00d03600b84000160ff82503fa0930fd82483f209109c002820e17b01c85e42621961680628594188164061c57e1822ef85f44061810fb85f8276180099864025e18e09a864400057a09b06840060ff03804040a6103,
0x4194006067808019a0501b080c800e004069801c40000109c86781a20890c980947da0350e6867c26c1a1165062058218303585fc0721792d685e800057a0cb84100d803607e868805c20000b01b41ba1ff04a07e40d21fb03507f40d65df0be880c3021f70bf000026e1390cf000c20609c08083a81fe06f07e83a46a813c,
0x410806800009bc33a00700208000021390cf04d83421930128fb406a19502b0fbc0e63550378d9c0a82d00c500e42f22c70c30afc30406b0bf96b42f40002bd065c0d803607f819834600500180e800a05a133005c4ba0331c9031871204003400000ce01222d806053203e01a000807601f0e285d4012019197808464802f,
0x40d617f168062839e17c2d685e8072179000080439806c01b04040741a300100ec1000350140a60030296004116802445800881983463600380d7c02820000084e433c1360d080e42f22ca0c40b2030e5ad0bd0000af419703600d81fe1a4007918019029f0150e640aa03400109b433403b03f098c03428d03d0e3c03844f,
0x42fe2bf0c10b403145ad0bd073c2f800010087300d81030d180000d20ca03380448c405922c802054014c14b80f40741a31b483cc6bc05303585fc5a618b164061c0002010e601b006c1010d285588cc0bd034000054814d03380548680b7230803c39400c14f80a839208c01a00086ce0221b603d038a0670e3813c5ae18c,
0x403232f0108c9005e28e02e032800c0360d1033c0400cd0280d58060007002034c00e20000084e433c0d1044864c04a3ed01a873433e1360d08b043062ca0c401ac2fe5ad0bd0000af419708201b01fa1a600001a410806700a91380f44610078a300fc29f0a580e82ce1ca00607242cc1c706c07141ae36604f8d5413806b,
0x484c07f14f003c52c00823000548b0011033000038e08b034817c07613f22901605200c101b069038a08a1b381506be0141ac027440000109c867839a19f09b068439e17c168062859018703585fcb5a17a161861000057a0cb81b01fe1a200280140b400301d097406626600b8e2418639200e819800006900d914004e009,
0x410a39803090c00f20660000728018069043072411845601c00ec28629402e80d834a1c702787140ce35c02904000060ff0d103f434c1030d188000021390cf064c04a3ed01a86540ac3ef039873433e1360d08b4c3162c70c30b4031406b0bf873c2f85ad0bd041c2f60002bd065c20806c0d200303920570e5809885c081,
0x439a18f0e5823c39208e0e381a038a08d0e785f0b5a17a000080420a19a006072c11e1c9047071c0d01c5046841034806d0cd073433e5ad0bd073c2f80002bd04dc32e19d0ce89b815e0670048e68196391030001c0081360d08b2030e2d30c58000af4197036866806839b04389b833446202c898c03426c02a8a8010438f,
0x434408001d022c6c00702d685e80001c714c83fc31e07e01d022c6aa06f07f000c1fa18f01b83085260ba148816051a07a22a85448a605f227821020a19a21002c484410f080813cb5a17a08385ec58a185161861057e18200008042041c40e381a433e00201a850007601f1ad0278072179000071084629201b03f431e00c,
0x40080050c9818c00603a00481f0332176197808465806e06500181a2051067808019a05007e000c1fe18f14c00604cc017132002c8b40121c9007472000903300000d219f080813c00e004069801c3360130cb867420a19a081868c40000109c867826c1a108385ec594188164061c0d617f2d685e800057a03607303881c7,
0x406626600b89900163890618e4803a390004819800006900d914004e28e02e0cbc04232c0370c9005e036001032800c03501f00ec03e0d1028833c0400cd0280d84064356018001c0080d3003841433420000084e433c1360d08b043062ca0c40b2030e06b0bf80e42f25ad0bd0000af406c0e607105320fd0c785d032800e,
0x453219f00380101a600708286682061a3100000427219e09b068485011816506205ae18c160860c20e17b03585fcb5a17a00015e80d81cc0e207241fc1a404000e811836007804000060fd0c784143341030d188000021390cf04d83425ad0bd041c2f60002bd01b03981c40e483f853219f00280140b400301d00240f825d,
0x459e189163861858618415f86080d617f00015e80d80ce06811603321990ca066c32e19d09b068400057a12f09884d4272132864833e00500180e800a05a004806465e02119200bc32619806500184cc01713980904ba033068814419e02006681407240c61cf810471204007e000c0d000008086940ce01201b85188b6018,
0x41fc1a4217815c20a19a100000427219e09b068438e1a203585fc5a018a16186100721792d685e800057a03607303881c90d301ec010063191825c194006066819032419f132002c4e6024135808c4c601a12f82a04b60711c8054873e0411cb807871e01c1c5817870e08303400000ce011069801c26c1a1164061c5ae18c,
0x406e07f01a80a452c00822c0664076095068838019e0df1af805020a19a100000427219e09b068484e0260e500303921a60e386880721790e785f0b5a17a00015e80d81cc0e203fc34800003380540d205f230803c8a405814f82045200c101b000806a02814b00208b019901d82541a20e0067837c6ce0541af80506b009d,
0x438e1a207f869058e18608385ec59e189169862c5ae18c165062059018703585fc39e17c2d685e800057a03607303880d006706602540080318c9005e0ca00309703300cd032034c00e0002bd034019c267139064c35001f07e000c074002080869420a19a081868c20e17b01c85e400020103607303880fe01a00d834e002,
0x41fa18f135808c4de0341398090530018133005c4c800b1cb854c7360871cf85548b40121c9007472000903300000d20ca22f02f08cc0bd2310164538148152053854008201b069c06a02914b00208b019900380101a60070cb867420a19a081868c40000109c867826c1a121380988580b221801e48680b70e500303921a6,
0x432606500380103360130cb867420a19a081868c40000109c867826c1a10e500303921a60e386881fe1a4164061c0d617f163861820e17b0e785f0b5a17a00015e80d81cc0e2033c316006066826c19601919d016c01000500280ec0060101ff01d47ea0360ca066c3261a8131806871e08522b00e052805d1ae0148200003,
0x40021390cf04d83425ad0bd041c2f60002bd01b039818b00184042f00fd02883403300cf0c583fc3481050cd040c34620000084e433c1360d0841c2f65ad0bd0000af406c0e6071031e009033000072200b03482184ca01022b00e000400514a017400a17701b06946b80521fa80dc2000030cc00381fa02000481b032a066,
0x42fe2ca0c40afc3040002bd01b01a00ce004866000006700481a40823910058e7804826503e09c80b60080318cec13432c037032800c0cd032034c00e1360d081ac2fe2c80c38b5c3180002bd01b01a00ce0c9863c01029701e916033203a06b03440a20cf0100d781dc0fc00184040ce0ff045071031e1030d18414334200,
0x40b827301209ac04626300d097c15028f0138e7c08239700f0e3c03838b02f114403620000084e433c1360d080e42f22d70c60b3c3122c70c30b0c3082c10c196b42f40002bd073452e1921ab80e80d219b000019c03a0690418e4c02e386038899c26825a03d8cb81ca32304c033000c0cb00c834c00e1360d0864c31e06b,
0x4030264005916802439000481980000690cd80ec03e3610190d6813c356018001c00819b00988000021390cf065c33a1360d087303162c50c280e42f22ca0c40b2030e06b0bf96b42f40002bd01b052e19200407101fa1a2002800c0200050960fd406c3f007e800000c008132898032a19f014909c0ee034001099433e037,
0x44ce133033000065e02103480781940061cb008c19a0e313501f465813100200140060101fd01d07ee1011fa80dc00e004069801c26c1a1004866059418803585fc59e18900015e80d80d0067099433219b00280140760030080ff81603f501b866001c1950cf89840e438d0a8115017426f0ce0a4828203600100d407c298,
0x400429e00780dc33846000a819800026e01d81a418a0040028e300e4003008098033e3fe03a8fd406c1940070664336007002066c0261970ce87303161930c7802433036701100ec07a35e0298a580104580cc88000021390cf04d83420390bc8b4031406b0bf8b1430a5ad0bd0000af406c06803382022650d1805c72401d,
0x42f22cf0c48b0c3082c10c181ac2fe2c80c396b42f40002bd01b052e19200404004c818601c115c10c29402e81a0000036001019c0120350148e4401642703b899434603b01e8d780a635c0290730316296004116033220000084e433c1360d08b1c30c06b0bf80e42f22c80c396b42f40002bd01b01a00ce0808690054034,
0x426c1a10e6062c20e17b01c85e40d617f1628614b5a17a00015e80d80d0067064c00610301883fc02835e03f80d800403b0ca872c16442d08c871c32626b0118a440b028f0138e5c03c45302f914403606800003f434406700480d40521c908b871422c391005909c0ee1050cd08000021390cf04d83421cc0c5841c2f6039,
0x420603107f80506bc02801a000807619507e868838a0b801b86708700b903300004dc03b13b02f83921100348314008005211044471807200180404c019f20304187fc0751fa80d832800e0e5809838e0760cc866c84c07813206182021a4004866032618f14b00208b019900380103360130cb867420a19a100000427219e,
0x404643209010e017226e01d89a80fa27009c89d817c004002872c04c1c703b000c02042603c001c0081050cd08000021390cf07303160090360fd406e3fa03a0ff8160400082101820e19800706540cc1970ce84d8342193032866c0261070bd80e42f22d00c50b2030e06b0bf8b3c3125ad0bd0000af406c067899430a003,
0x400a067004801425e391005899430a402082866001c00903606540cc1930328ce81d032c072001c00819b009865c33a1360d08b5c31806b0bf8b2030e0002bd01b019e17a001840404410301883fc0283660150d780500fd0d100d000429e0078a580100370ce118002a458008819800003b0ca81a403c1c908f8714170396,
0x40120de1d2855c70c00d03605ec26c1a1204065c336013069801c00e00416e063457e18200015e82f400003381840d20831cc815470c07113684d84b407b004059433000e0ca83543260d419a0398646099068064c19e17a0cd804c32e19d09b06840d617f168062857e18200015e80d817b0120e7c08227209d01a0000002,
0x40001fd0c48248bbe17d09c05e80001fb0c28244bbe17d09c05e80001f90c0002826a1910978638266190098865827618009b86140001380bd034caf417a00007fc30c02d2bd05e80001370c2858caf417a00007342fe1622bd05e80001050bd80181a2099067838419a098065825c644128001001400a13b13c83f04b40f5,
0x45a018a03605f80003990c2031c59418803605f80003930c1818059018703605f80003910c1053c58618403605f800038a0c0831058218303605f80003880c0003457e18203605f80003860be80b827017a2ef85f440018b00001b02fc0160fd86143f21800fb85f84061810ff86183fa18900008003160932ef85f427017a,
0x42f61a014b860453e18308285ec53218200000dc2fa19214705f40001c50bd02b827017a1cc861000029f0c182ac27017a1c9860c0002990c102a827017a1c886080002970c083d827017a1c506040002900c0029827017a1c4060000028e0be829027017a1c305f400028c0bf06503fe18609886580d817e00000ec30a062,
0x40181cf0be07142f41c70bc87342fe1cb0bf07242f60000be843083817d000071c2f210e21005e40001cb0bf043484017900007242f613d14605f806817b00010702fa13e148060006817b00010802f200201d861407217901b85f4000034]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨4, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 0) (rowVec 5 16) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 16) (rowVec 6 18) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 5) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 18) (rowVec 7 19) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 9) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [0, 1], Gate.mk GateOp.or [2, 7], Gate.mk GateOp.or [3, 7], Gate.mk GateOp.and [4, 9], Gate.mk GateOp.and [5, 8], Gate.mk GateOp.or [6, 10], Gate.mk GateOp.or [11, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97551__k7

theorem PEqualNP.Outside.V_meta_97551__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463372629380277207040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463372629380277207040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97551__k7.upper, PEqualNP.Outside.V_meta_97551__k7.lower_0⟩
