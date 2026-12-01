import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100061__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282366920006367433939989916786098176 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18446725308728999936 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4289380352 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (64192 : ℕ).testBit (tableIndex x)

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
0x4000000000000000000000001dc18200000000000000000000000000076000000000007506000000000000000000000000000000017e04d00000000e80be03980000000bd00001c800000003880000000000000000178070000000000004c000000000000000001bc0000bb01d80e805a06e00c80e4002008005800c00e005,
0x40fc03202b000000000000001f40000000000000000000000000000007c000031400005503d81e80620000000000000054000031000000000000000a6000000000000000000000000f20c300000000000000000148000000000000000000000001e000000006101440a004f027000000000000000000000000000000000000,
0x404600000000000000000000000000057000000000000d000000000000004080000000000000030000000064005804402000f807803a00006380000000000000000000000000000000000000000000000000000000000000000000000000000002000fe0000000000000000000000000000000003180000000000000000000,
0x4000000000000000000000000000000000000000000000000016000000000000000000000668000000017000021810a0000000000000084000003c0000000000000198000065808400000000000000000ca0000324012083000000010400000000000480000000000000000000000000002a000000001c0000000000000000,
0x40000880000000000000000000000000000000000000000000000000000000033c000000043800000000000000000000000000000000000000000000000000000000000000000000000000067000000003c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000,
0x4114000000000000000000000000000d6000000000000000000001aa000000000000000000000000000000000000000000000000000000000000000000d4000034c1a40d1068000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002240000000000000000000,
0x400002b0000000000000000000000000000000001c20e006f8378000000000000000000000000000000000000000000000000037411e000000023800000000000000000000000000000000000023400000000000001b808c000036c00000000000000000da0000000000000000036400000000000000000d806b822c000000,
0x400000000003a41d00000000168000000000039c00000000000000000910000000000000000000000000000880000000e600000001ca00001f8000000000000000000000000000f800000000000001c8000000000007a000000000000000000000000000590000000000000000038c000000048000000000000000000000e2,
0x400000000000000000000000000124000000000000002e00c0000000000000000004a00000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000198000000000000000000000000000000000000000000000000000016c0000000000000000000000000000001a,
0x4000000000000013609a00000000000000000000000000000000000005f000000000000004c80000000000000260000000000000012e000000000012c00000000000000eb000000012a00000000000000ea02f0000000000000000000000004a024c000000000000000000000000000ba0000000000000000000000000005c,
0x40000f00310000000000000000000000000001840000000000000000000000000013a000000000000006007780001dc00000003b41d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013800000000000000000000000000000,
0x400006402100000000000000000000000000000000000000000001440f900000000000f8000000000000007b8000142030000000000000007b028000000000003d400000000000001e8000079800013e00000000000000f2000027805e000000000000000002080000000000000000000000078818c0000000000000000000,
0x4000000000000014e01403280000000000000000000000022010c0000000000000000000053004c14a000000000000000000002900240fe000000000000407e80001460fc01a00000000fb00000000000fa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000036000000000000001480000000000000000000000000000000000000000000000000330000000101000000008e00000000000500270000000000000055805415400000002a4000000080000000000007f809815000000000d4000000000007003600000000000000000230114000000,
0x400000000000000001140000000000000000044c000000000000022400000000000001110000000000110087800000010e00004340000000000000218000000042c21400000000000001090000000210107000000020c0ac082841020610200000000000000000000092048000000000000000000000000000000000000000,
0x400003803581a80d206805b82d816a0b403382cc164000000000000000000000000000b105802bc15c000000000000000009184880960ad001000000012101b848023e11e000000023a11c08d846800000008c812800c02c000000023011700004580000000000000000000000000000000000000000001150000000000000,
0x40000b90000000000000000000000000000000000000000000000000000000000000000009c04dc00000000004d800013505c01b000000009a04cc264131000000000000000004c00000000000000000000000000001412f09704b425812b09500000000000000000252128093800024c12500004900000000000000000000,
0x109d84e82720000000000000000000000000000000000000000000000000000000000000000006d05d00000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42104be09e000058614208312f827800016085041564be09e000057e14008f977c27600010184fc23c5df09d800027613e08e977c27600003584f422c5df09d800097c13c08192e820425a00b92f420800608b8a301dc4bf05595e806c03808c0af81f85ac09001a82384b308292d420e4b708512e421a4c10878000bbe13b,
0x4af403615f85000d613d09d84f85941461608504bbe13b00016b43ee13c08a92f827800016e05302284be09e00005ac14b08992f827800016985282244be09e00005a014908892f827800016785202204be09e000059814708712f827800016505182184be09e000059214508592f827800016385102124be09e000058a143,
0x458e1442ef84ec0005ad0fd853800013100e84bc0d638600181b000406701381a414a13509384cc24a46107391481c413902504dc00257a01b07dc27813b09f0afc28006b09e8b402922c30a1177c2760002d687e429a0031c380700d800209700000ce01b034828c26a126099849026212322d83908a00e109c812826e001,
0x40ce01b22f03988b60e50fe01b43f614e0fc85343ee13c0ff82b026e001100848427204a2bd00d827613e15f85000d613d167852059414610184fc0005ad0a7800026601e09882dc25e06b1c3000c0d8002033809c0d20a609a84a08c20e822b038c27204a09b8004af40360fb84f03f214d09d84f857e14003584f45a0149,
0x429c1070a6800051a03a01a85440301cb07007241be1c706f07141ba1cf0a7000039843a09f81b43fe12e0fe84b43f612c0fc84ac3ee12a09c04bc40613f2ef84ecb5a14f00008002a011b2d6853c0001cf0a70468b5a14f000041c29a1192d6853c00003909e000026a01f09984d02620b709781ac70c00303600080d20aa,
0x46c20f101b001806a151155833453e0cc14d832c5320c901d84dc74a1011cc840072a0a81c9829c5180c70360024b5a14f083853407213c16e05305a0149166051c5941462ef84ec4001500000e1c27215201b8730030104003872c1a41c9068871c1a01c5067840c0a010102783fc09c0fd02690701d835407596b429e1cf,
0x41141c504490701a642e06d90d01b842806b841c29a03909e00004b628c1338a644da29f13989e45561cd0a9801c20613308084c81fe13107e84c020e14d00007103941c60e4041007615107d00e806e37206316b429e00013c8aac39a10509f80dc2080070e604fc20607d07e81ec20207a07f81e48760f91b383d86c60f3,
0x40dc32301600d800c0ca00500d405c0d109c033c1720cd05c0d8406035603b801c0560d300295ec00229800811680362680100e5004a2c10a088002a003909e0b3028e2ca0a3000026e25b033873020803a07e84fc00e10101883fc0aa10302a03f40603660178d8005c03400300ec2a210509f80dc1da1c906d071c11a1cb,
0x400602419401bc64602c12d008400e02b2bd800426c000099807826201d09a807c25e01c09c854827613e0000e1c4c000806585540140cd05f032c09800006903381a03300aa002819604c06682f466209719782540000d213389a419c0d0004854410025c0488e241fa004002114011e00904b800c04828e04e0cc0098324,
0x44b402114680a889e033133002072401a14c00408b401b136005873002614f00648c0027139003c73c02813c00ec26c000099807826201d09a807c25e01c09c854874804715500fc8d8048161850858a143100054007213c16e053027613e16b052c5a0149165051857e140166051c00038703384100740ff0ab001000a05c,
0x400213600004cc03c13100e84d403e12f00e04e42a413b09f000070e26e00403342aa004002816c006024193012c646039066002819615500485444be05613080887160a41c681088a405822a00f0520060149018406c00601a80bc1a213906781b06ce0551ad01e06b005100380ac1a60052bd80044d00201ca009439a153,
0x427c2d60a58b402922ca0a30afc2802cc0a3800070e06708200e820215500200140ba0030120cb00e232301603280140cd0aa80242a225a010801c0560d300295ec00213600004cc03c13100e84d403e12f00e04e42a413b09f000070e26713483404c826e067055c00800504c800c04833603a8c8c07225a010801c05657b,
0x406235e0298d700a400701595ec0022680100e5004a1cd0a9896804228d015113c0662660040e48034298008116803626c00b0e6004c29e00c918004e2720078e7805027801d84d800013300f04c403a13500f84bc0381390a90e9008e2aa01f91b00902d30a50b1c2882c90a288002a003909e073c29c5ad0a78b7029813b,
0x420e14d16e053040015009d84f85ac14b168052459414615f85000003870338410074157002002412a005049000c04832e0398ca80e032301d03382ae26f02b898c0522650118e6c0ca38f0320e4408846202d115807a45801f0a801422940310a5808043004600d800c1ca00c00d405e0d109d07240cc1c70590714162367,
0x457e1401000540000387033841027e0180e582d83920b50e382d038a0b3081001c20215507f85581fa13f0e6854c4b402114680a889e033133002072401a14c00408b401b136005873002614f00648c0027139003c73c02813c00ec26c000099807826201d09a807c25e01c09c854874804715500fc8d80480e78538b5a14f,
0x40903a40238e780504600138e6004c45a00d8e4803444f019819800406d09a896804213600004e42a406907d84d403e13300f04c403a12f00e073c29c5ad0a788002a02dc0a60b582962d00a48b2828c2bf0a001ac27a13b09f00003fc3870aa801c206050080813c1fe04e07e81346a805f01d055c51a02a22780cc20e14d,
0x400036104f04cc10a1310420a6002013504104bc102398013116803639200d00e806e1cc00c07140ce1c703407240d21cb03504ec27c2000a80b402922ca0a316b429e1cf0a7000027010503384fc0301cb03507240d21c703407140ce10409f87342a62aa01f89e00762720078a7803226c00b0a600202660040a3405446c,
0x427e01512d030426c0001aa017c26a00e099803426200c097802c51a02a1cb805071e0131c5804871201122782880d000203384fc0740370e6006039606a0e481a438e0680e2819c272009036800c27613e100054059e1481638510586142160850457e14003584f4b5a14f0e78538bbe13b0000e1820a14c004099c188136,
0x44b426d131033c27e00708181f41fa07b08081e81fe0791b383dc6c60f41b0827853c01914d0240530010230009c8b80fe22d006c0cc002034828889c02a146017c0da0031aa84fc20a14c0838534400150168052459814716505180d613d15f850000038601d854c00e103028040409e0ff02703f409a1070a68000208355,
0x433003800480b432e0af0ca82b83260ad19182e83360490000968af40d10ac002819a0bb06581c465205c19681740080040018558012151000099c4d227300303484c026406703402ae00a06681d819607219d026c65c094000099c4e60d20670340006156002000c0bc005049002405a33503a0ca80e032301d001c02e000,
0x400a05d00480b466a07419602f064603a067055c4ca02313080887220441c681088b003e22a00f052c04014901846bc0c31ad03084cc0081c900684d00201ca00944d80161cc00984e400f1cf00a000e01706980141a21582bd8004592145162850c40015016b052c5a0149166051c594146000019c26e25a01b83f42b20b0,
0x40ae26b0418e6c0ca39705491880b445e02c8a801f029c04f8da018a36403e066c0920090a8834c00a57b000899801039200d09a00403940128b4c2942cf0a408002a02cc0a38b2828c00003384dc1a0037067001432c1030ad80f45280f022b81908480d51c700a4400150163851000006709b873406e2630ad001000605e,
0x4598147165051800010403384dc4b41cd01b85740140cb037833409632902e0c9c0b6261011097c0ac38d0210e2c14845401e11480b02920308a400c035a03c0d600a20d300295ec0022c50a18b0c2842000a800000ce13706800dc19c00507f85702440ca005064807019504403340ea1990438ffc13433704c8fec13026f,
0x48aa04214903bc71802221103504c0157132808c72204422c00f852c0401af014c20000707f857020615b0cb82187e60930020010006156004854419e13f13185681fa159133002072401a13400807280251360058730026139003c73c028003805c1a60050688560af6001100054058a143164851420e14d16b052c5a0149,
0x404a2720078e780500d300295ec0022d60a58b3028e2ca0a3000020806709b80181a00370e603fc2bc0180e582d83920b50e382d038a0b30e78538b5a14f00000e83981030ad801c20203107f815420605407e80c06cc02f1b000b853001022d006c53c019230009c20e14d1680524400150165051800010403380d42b403c,
0x426c000099821426208409a820825e0811cf00a07300261ca009472401a09c80240da0030828530076153169852859e1481000540592145163851039e14e2d6853c20e14d01c84f027613e16b052c5a0149166051c59414615f8500bbe13b0000e180ce15c002000c2ac0090a880142b80cf036099801039200d09a0040394,
0x472e0a906784fc8c405a22f01644ca02313180a45400a114e03d47220441c7819086008c21603648b003e22b00f439401814b01005280620e4819838e0b20e282c46bc0531ae014820000707f857820615b0e685741fa15901b001806a15a0688560336049069801400e017139003c4d801613400804cc0082bd80044b6015,
0x40c43590300d5c1381050a60a3c11e4510518a440b04530528a5407a4570530a740b245f05501a000406d001819c2b81070a681ac27a2bf0a00b3c2902000a80b1c2882c30a10b042820001c300dc2940380c9833832e0860ca82203320871fa83a47e60931ff82687f609800200104de057135820c0061560048544736065,
0x40121350070e5c02812f0058e240221310060e2c02439e01a81a000406d001819c2b84670190a9408203400300ec2a60370a50db40fc03909e08002a006b09e8afc2802d60a58b0c2842c10a08b3c2905df09d8b1c28813b09f0b2828c2c90a28b142860001c303f4398151003840c0f810102903fc0a20fd03b8d9413e35d,
0x427a2bf0a00b0c2842c10a08b3c2905df09d8b1c28813b09f000070c1cd1340558008009016801412c32301609a42ae0030ab0cc02a80ca005033c1720cd05c04142982610110e340862650118e4408a00700b834c00a0d10ac096c02a57b000899801039201a116c0202990170d8406027200784d80001330068e3c026139,
0x45ac14b165051807213c03584f457e14016185085821411678520bbe13b163851027613e164851458a1430000e181fa1590480a6c1e445c07f90ac1b039501004d80001330068e3c02613900484d401c39700a04bc01638900884c401838b00901a000406d001819c2b803400300ec2a60370a508002a02cc0a380e427806b,
0x4398151139003c4cc0081cf00d472403423380c88b6010152810453202e1b681f86c2030130808871a04313180a44ca0231c8811400e01706980141a215812d8054af600109b000026600d1c7804c27200909a803872e014097802c712011098803071601203400080da003033857006800601d854c06e14a10005405a0149,
0x485e08b1cc805826c000099803471e01309c802426a00e1cb805025e00b1c4804426200c1c580480d0002036800c0ce15c01a001807615301b8528400150168052407213c03584f457e14016185085821411678520bbe13b163851027613e0000e1839a26c0a8806453e0a0230011885e08b1cc80584da13f067055c4d0156,
0x402e0d300283442b025b00a95ec00213600004cc01a38f00984e40121350070e5c02812f0058e240221310060e2c02406800101b40060670ae00d000c03b0a980dc2942000a80b582962ca0a300e427806b09e8afc2802c30a10b042822cf0a4177c2762c70a204ec27c2c90a28b142860001c3040c2b401914f82808c0046,
0x400406d001819c2b803400300ec2a60370a508002a02d60a580e427806b09e8afc2802c30a10b042822cf0a4177c2762c70a204ec27c0001c307344e415b019119806a2a50318e7c01e43504709cc2ae0cf09f89b02a22660040e4806845b00809a02ac29901707302b636102a098404438d021898c0522650118e4408a007,
0x4712011098803071601203400080da003033857006800601d854c06e14a100054059414601c84f00d613d15f8500586142160850459e1482ef84ec58e14409d84f8592145162850c0003860e6857406446601a8a940c639f00790d411c13600004cc01a38f00984e40121350070e5c02812f0058e240221310060e2c024068,
0x406e14a07e856420615a0e6857438a0890e58228b5a14f0e7853820e14d01c84f00003862148a9428601022d00d053209d1c980208520d6133855c4e415b06784fc4d815113405584c20221c6810c4c6029132808c722045003805c1a600506885604b60152bd800426c000099803471e01309c802426a00e1cb805025e00b,
0x41960c006980141a215812d8054af600109b000026600d1c7804c27200909a803872e014097802c712011098803071601203400080da00303385700d613d15f8500586142160850459e1482ef84ec400150163851027613e0000e1819c33b0a28198390018080001c38e08d07f81fc8680631b6010420a14c01a0018076153,
0x4400150163851027613e0000e1819c0020a7801000a09100480b464806e19180b04ba080003805c4b601509b000026600d1c7804c27200909a803872e014097802c712011098803071601203400080da00303385700d613d15f8500586142160850459e1482ef84ec400150163851027613e0000e180040cb0a7002819a076,
0x42842c10a08b3c2905df09d8b1c28813b09f000070c0ce0a7001000a05b00480b464c04b19180e419800a06585384be056003805c1a600506885604b60152bd800426c000099803471e01309c802426a00e1cb805025e00b1c4804426200c1c580480d0002036800c0ce15c03584f457e14016185085821411678520bbe13b,
0x428636c0208a9006446601a8e7c01e27304d800829e33b0a284142980d300283442b025b00a95ec00213600004cc01a38f00984e40121350070e5c02812f0058e240221310060e2c02406800101b40060670ae00d000c03b0a980dc2940fd0ac840c2b42d00a488002a02ca0a3041c29a2d60a580e427806b09e8afc2802c3,
0x402838f0098e2c02438900881a00040670ae00ec2a61050a604e401206d00188002a02d00a4841c29a03909e04ec27c2cf0a40b1c2882c30a10b0428206b09e977c2762bf0a0000070c14305f8cd00bc0cc00509b002c0cb0390e6008c32e04a11840322660040a7c05e39201a0d9c06245b008040000e29904e83fc0fe429,
0x42860000ff05082a43860a1800027214100f8e1828600009a850003c3860a1800026613f00e8e1828600009884f40383860a1800025e13c00c8a7c05e4600230d9c06239900b040000e26d09f83fc0d80ce0a707342ba1030ad03f42b203400300dc29426301495ec00225b00a84d800013500704cc01a13100604bc016397,
0x472a1430538b2828c06c09f000072614202495ec2780000cd850400a57b09e00001a614001595ec27800000384fc26c06c09f04d828800000484ec2521fe0a1177c2761360a200000d813e0108e182861360a200004b413d05607f82840002bd84f000013b09f04cc27e1390a084d428012f09e04c427a00009b05102aa386,
0x415a57b09e034027c0000c984f40140cd01c832c058322012000800800504b0cc02a80cf0a1834c28025a09e802427600709f89a428400006804f8008005075000c04832e0398c8c07400909d801c27e26709f096827a000067850c1941360a20e5428600013485081901360a20e4c28400013384f81502cc0a381b027c000,
0x80e03361410c984f432a13f0cc850832e14000004ec16000909d95ec2780d009f000033214205795ec2780d009f000032e14005715ec2780d009f000032a13f]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 12) (rowVec 5 14) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 6) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 32) (rowVec 6 33) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 14) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 26) (rowVec 7 27) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 28) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 5], Gate.mk GateOp.or [1, 2], Gate.mk GateOp.and [3, 4], Gate.mk GateOp.or [5, 8], Gate.mk GateOp.and [7, 9], Gate.mk GateOp.or [6, 11], Gate.mk GateOp.and [10, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100061__k7

theorem PEqualNP.Outside.V_meta_100061__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920006367433939989916786098176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920006367433939989916786098176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100061__k7.upper, PEqualNP.Outside.V_meta_100061__k7.lower_0⟩
