import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96768__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (22695876830976327195743637099236513119 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (1377841035184396127 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (320017239 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (4951 : ℕ).testBit (tableIndex x)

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

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn3) rows

def c_Kw_0 : List Nat := [
0x40000000000000000000000000000000000000000000c4000016400000000000001860000b9000000000000000000000000000000000171061000000000000001602e0000000027000000008101dc056101080000000000002b8000000000000000018200006002fc17c09b05e826802603500280100100100010004012012,
0x4192000000000007c0000c20000000000000000000018300000000000000c1060419010c000000018e10b08500b030000008480002fe05b0bf05f400017c0bd813406e10806300000f217a00005e406c00000001e000010708305e00b40000bb800020a10408183140001760ba85d02e600000000000000000000000000000,
0x41a00cf06700000000000270454324114066844c0000000c8817032018f089033013a0000c700000f618d088844019610f000063000018b0c5062421c00000000000000000000000000000000000000000000000000000000c4061c0001860000000000000000000000000000001e80000ca0c280e00000000000434000000,
0x400000000000000000000000000000000000000033804f08d066c0000a100000000000d3000066800000000000000000000cc80001a41980cb8658000000000000000000000000000000000000000232000000000032a000000000000019402f80002300a0000000000000002f000000009f08b84580000000c983440ba09e,
0x404001605106ac23c00f00706a835200001700001ac0390d4069c000000006800000003f000035405a11d0d3000000000000600002380000d280541a811b0d2068c3441a100000000001a0030067c33c00000000000000000000000000000000000000000000000000000000000000000000000000033a0000000000000000,
0x4000042013818c2441b50da0000000000000036400012100000000000000000000000000031000024007d00006cc000000000000000000000006c8000000000000000000000000001b000008f86c40000000000000000000000000004c04103e06c035e0000d7000000000002000001ae0610d686b00000000000000000000,
0x400000000001f81b41bc0dd80000000000930000000000000000037400009284903721b800000000a003a00006dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002460000db00000000000000000000000000000000000000000000000000000000000000,
0x40001cd000000000000000007302520000000000000000000036c3961ca0e487200001c70e307143880000000000000000000000000000000000003860000000000000000000000000000000004a00001c200000000000000e0800038000000000000000000000000000000000000037e00000006f80001bd0000000000127,
0x400000000000000000000000000000000000077c0000000000000000000000000000000000007783ba1dc0000000000000000000000000000000000000000ed876800000000000000000000ec80000000000ec04b000000000000000001d70eb075400000000000003a81d30000748000000000074425612a0e8073c39c000,
0x400000006e00000000000000000000000000000010200000000000001ee000000025e00000000000001ed000000000012e04007b00001eb0f5000000000003207a400000000000003d000000001fc3ce0000000000000000000000025a1e6000079400000000000000001e4000078c3c41e10f000000000000000000000000,
0x41ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000f8800000000000000000000000000000000000000000000000000000003e00a5000000000000000000000000a40000000000000000000000000005180000000000f7800000000000000000000000000000000000,
0x43ec00000007d40000000000000000000000020c3e81f30000000000000000000000000009d02080001390000000000000000000000002809c04dc000000000000000000000000000000510000000000000000000000000000004d808600009a8000000000000000000000009a00840001f2000000026613209884c0000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002904f0276000000000000000000000000001f800000003ee0000000000000000000000000008400000000000000000000000000000000000000000000000000000000000000000,
0x400000010283900000000000000000141071881000000000005001c40000000000406087070880840213f000021810a0e0000000000013e06f800000000010000003fe0000ff04f4000000000000008800006f00000000000fe829c0000a6000000000000000007f03f61fa0fc800000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000020b00000000000000000000000000000000000000000000002860000000000000000073022000000000000004140e500000000002090000000000208000000000000000000000000000000000000000000081c0000000000818284000,
0x400000010e000000000010d800029821a056800000021910c011800014b10b8858000000033019442a00010a0528292000000000000004510988484220ac00002ac15403c108000041e000044800000000001d83a0000148107051c00000000008341ce00010600000000000a300bc152000054000028a0000a20000000000,
0x444403d07500000000000a7823015c0000000000000000000000000000000000000000000000000000000000000000000011080000002200a70000000000000000000000000000000000000000000060000000000000021f0a6819c000000000000000008b000000000008a000000043c21d07480000000000000000000000,
0x400000000002cc46423100003c40000000000000000000000000000000000000000001561180554000000000055000015300003c000008d037054845e00000003bc0da15100003b845c0ed11688b045606c11501ac0a60ec000000000006a03488a44500b2075889c00000005881a044c2250580540448000000088c15e000,
0x400000000003e00de048000000011e000000000005201100008e000000000003dc0000f604700000000000000000000000000000000000000000000000000000000000000000000000023700008d80000000000000000000000000000000000000001ea00007a08d41e600011a011c00000000000002b02330790000000157,
0x400000004a00000000000000000000000000012400000007d80000000000ad03e8000000000000000023b00000000000930000000000000000000000023a000006400000004900c4000000000008800000007c80000000000ac82d800000311c80000e20180488000000006000000016a00000000001680700038000000090,
0x40002440000000000000000000000024300000000000000000000484241000000000024011f88f847a23c000015000000003901282b8000000000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000016000000025404615b,
0x400000000000000000000000000000000127800000000000000000000000000000000000000093800000000000000000001268000000000000000000024c0000000000000000000049600000000000000000000000494000000000000000012480000000000000000000248000000000000000000002ba2471230914000000,
0x42ce1660b285904ca2640b183f4174263000000000000000009884c226012f89780000000b100002c216005c857c03415e01a000000025d12e025c0ea25b03a012c4b425912c000000025712b09544a8000000094c054033019000000025205c02dc12c00000001cc4a2250000000000000000000000000000000000000000,
0x450428100000000000000000000000000000009002828013f89f84fa27c00000000000000000000000000000000000000013d89e84f200013c09dc0002760000000000000000000000000000b83f82d41690b409d44e827313909c44e026f13709b44d826b13509a44d02671330000000000000000000001f00f007403801b,
0x400000000000002de0000000000000000000000000000000000000000000000000000000000000000016e00000000000000000000000000000000000000000000000000000000000000000005009400016d143026000000002a800050a16c07f82f00000bb0b5800000000000000000000000000a105060000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x413207602b013000000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x450e0001d60a30480628143800075428b12c9eec50c00015a8a284b07bb143000036228912b9eec50c0000518a204a07bb1430000c502871221888476314070189448a0060390d204246271231c7809403a1288df04586290ae1d480e606e1290ec047078612d02884ac61b11e187447a61f11f188447e62b1208000f76286,
0x4e3c04a3a901cc56a28a0001e1cba028712798a050e0001e48a5c49c628143800078429612698a050e0001df8a54498628143800077829412598a050e0001dd0a4c494628143800077229212498a050e0001db0a44490628143800076a29012398a050e0001d90a3c2b8628143800076228e12198a050e0001d70a34484628,
0x43622891d70a341462881d50a2cf762861e48a5c0007871548a6400c4b000582900021a2002027c0501a913c069c4ec1a513a96cc25e1af05c06b40321ab0199c7809475203982840e25d01438eb05180a314406c45123aa1459eec50c3c914b8000f0e2a714c02f055a1fb15587e85521f915387e056615f158857855e15d,
0x41764b4001029000209f01406a44f45b309886bc1701ad00c86ac06671e0251d480e60a1038974050e2a714c0aa45321b11448ec451c0a31440ea85167bb1430f2452e0003c38aac5340040d280303460bb259801414800104f80a03522790d389dcb661300d782e035a0190d580cce3c04a3a901cc1420712e80a1c54e298,
0x44a878714d80002f62981299e1c5360000378a1c0081a9007069c2d61a507f068c1764b4001029000209f01416cc2642ac05e0aac5342a914c8a9c5300a1038974050e2af0ae86ac0662b10af06b403271e0250acc2be1af05c1d480e61b11448ec451c0a31440ea85162b51450f2452e0003c38a6c0081a700686941fc1a3,
0x450e7bb1430ac85343b21478ec451c0000d789dc53800003582300da0692c487b4b041e703880246f602d259801470002525c00601480230378a1cf762861590a6876a2901d70a340001af13a8a281782b10098abc4fe2ad13f0aac4fa2a913e0a9c4f61ae1408ad45147bb1431e1c5360001590a684aa78714d80004fe299,
0x400617913a05dc4de17513585cc4d017113305bc4ca78714d85ec53000003809cc53c00003682c80d606a2c707b8b0a1ea03880246f801f25a000870e06125f81201480230378a1cf762861590a687742931d88a380001af13c8a7400006d07701ac0d45860f616143d20710048df003e4b40010dfc07e4b7010829004606f,
0x42e229c00001ac08c06d033923c14047c04e01c401237901f12c400c38a02093080140a401181bc50e7bb1430ac85343bf14a8eb05180000d785bc5142803a981282f20fd38f89704f40990d681504ea28a13b8a704f229d1398a7c0e2009052008cf0e29b13f8a64f762861590a680002b00d789f054029e00001c04e629f,
0x456429a1dd0a4c76228e00006bc2ea29f00001b40d806b029120813c48106781c401237c00f92d000437f01f92dc0420a401181bc50e7bb1430ac85343b21478ec451c0000d785cc53a00003581b40da068242827c8fc0cc03880246f602d259801470002525c00601480230378a1cf762861590a6876a2901d70a340001af,
0x450e3c914b8ea85167bb1430ac85340002bf81c0b381af151839807826222383102740070a1806828216309f858827a0b90a280c80007521a108fc544012123878c48a1e212187844821e011f877c00024819695a054200003688c40d6052245034490209d03880246f801f25a000870e06125f81201480230378a1cf76286,
0x451600005206a454e00105080c013e01025c06b495e1a20518a2076a2901d50a2c0000a40d38a980020a100b827c0204b40d492bc3420a31440ec451c3aa14580001481a5152800414201704f80409681a825786801462881d88a3875428b00002903462a400001ac1ea06d1110e5009e37708d93300a64af023829004606f,
0x414c41807f905018041304d000062830f188801820e2ab00400e44160370a2800007403c22315286862aa003850420813f08184ec18a13d0838000288142226111c55201e01e811048c01222685e848a01d121807048201b11f80684920290001d486283480a18aa00020a1011027c0204c20d992bc3460a31440efc52a3aa,
0x4400004008800c14c00704a884c16e0001879c786280082090ab40020a1018027c0de4b80d792cc34c3180718c4c1be008008800c14c41d02b90580ac41305e842001e00509f04340ec10b015001c12a10f05b1c7c0660a502392b81a60a31440ed45203ae1468ea851600018786ac62810620c8ab002200509f00243fe003,
0x455c022050000498412104f81b864414225886940102ad1888aac84e058209826820c2ae0038254e3e033052811c95c0d31df8a541462881d60a3075428b0000c3c356314156003c21a0bf08582f88242ad004821821210020c8ab021e0b638f80cc00030f0d58c5020c2ae01a084424820f091883437620b0dd14581ba51d,
0x40122ae18f06c862c1ab25f03e496c0b504f000414201725a06a86282ac052811c4260b708782d800e095257034ce3e0331dd0a4c76428f0518a2076228e1d50a2c00030f0d58ac0068211092083c24620d0dc082c36e000109145c55e00f085826c21a171084840020e0ff20d880c84620820c880800010e18a8c5c63e009,
0x456601212287284861c9120872047e1c7000092048c54b159001c28210409f840c27a102000051028413a2238ac445437d013961025a5b90480d201422b214d0ec451c0000d689f40da09f25a8ab801e10d05f842c17c10905e841c134000087104c55800f08682fc2160be08482f420e09a209037400801100187f0a2e2af,
0x401c4b400101bc50e17b14c1e1c5367bb14306c45123b11470eb851a3ac1460ed45200001a606b014a31115b001c28218a09f862427a188000051028413a2320ad40020a1011027c0dc4c201312c40580a5012028c5103bf14a8eb051800001e8d5c6881ad15a00d0422261107898041a25f10589784260b70001c7801010d,
0x49660050d3803435200e25a00080de2870bd8a60f0e29b3dd8a183622891d88a3875c28d1d60a300001ac0528d206282b703381b000047c02d81ac118176001962410017900b0e0004a37901f01c401217514f85cc53a17114e05bc51427c1500ac40261ae00206ac2384b800c068c0164b100306940184b3002869c01a1a9,
0x40460a515b86c45127bb1430ac85340000d50c506901ac15d00d04221c6107871441a1c4105870c00021229a0ae401e1090b9841c2e4000087043021443015c08ac0d800024081700d606a0bb000cb0a07f0bc80586f801f03880242ea29f0b98a742e229c0b78a284f82a0158804c35c0040d5847434600b258801834a00c,
0x449202922384088a202b22a06088b418411f82e41462881d50a2c77e2951dc8a480007520d50c5048c13d01b8aec0020a1011029403009f008130804c4b903d92bc0281ac15d0d5843c34905515783b8551094828c5103bf14a8ed45203aa145800035431422d80dc68434c1228adc0081a9153869c54c1a5152868c5481af,
0x405410d03b0c38086413156043c202418043000001214418a050827803909d0d1448e34c15b80200720ab01e8a0c89810700000d807434812004f452400104f804014a00a05088e895e01426181889781b10d60ae86ae14c1a8086c6920aa2af876cab01d82a8873c4840121228adc4820fc01e839869a0651a18514a962b2,
0x41462881e48a5c00000901b06b414834818a04f00782bd060907c40c1080078c682561070b7955829641d102114c3023180ea850000e5540a504fc212000004851028410a086043827803909d0d3c48e34d2280af0556310094041801e54c0a384240ae44908310701c61400038c643ac13f084955442c45110a801c1c010b,
0x427c0070a084288a02bc1a60adc48c2b22a50aa869c1b01a300e068802c1a1005097423925901bc96006e257004013c00105081249980391b0022c8c82b52238aa42760c522682ac07000801d80c428a03212480a400e0e00a18aa0ea601908580a821a076187010c8262ac08784048300861db0a4475c28d1d60a3075428b,
0x468a03a22d80dc8a017f224016435603318807f800c0720d88a24f762861590a6800003d38f84ec5240070a0813027e036226011027628201e0af427a292120873847e1cd01d80c428a0320a18aa0ea6019000002406c1ad0520d2062855015b815821000f20b837c20e2ab18907306201282a70838a9814722585e0892105,
0x400c0a415e05dc4b61ab01985ec53078714d9eec50c1b11448ec451c3ae1468eb051800038f86b05480040d48a9c34e2a60d28a943462a40d7808c3622893dd8a1856429a00006a83580a415e001c28210609f841400014209d04f028844915a00103522a70d38a9834a2a50d18a9035e0230528ad835a2b41ab00bc69a217,
0x419c16f06692141de48f07912040d606c00005e402c37d01396e40e038104116f412238b028971c12817b14c01bc50e78714d8efc52a2b214d0ed45203b114700002ec0a113e81a80e02a500185e402c07100485d453e17314e85c453816f14509f05402b100986b80081a9007069c01a1a5006068c0164b400112cc00a4b1,
0x48b6037224016488e0c401d80c4a962b212382584920293a980643582a41df8a5475828c0518a2075428b0001c7c2762a700400dc15a0390558d8407234900a93340924b500b80ec0625681508cb014e006039092405275300c86b054844c062919021a03d1490f2452e3b11470000e3e13b0508a9800617308b85d4232171,
0x40e813b1538ed45203ae146828c5103aa1458000e3e13e05000f05440121228598486165120859047e2a21a18aa80760312238ac428a0320a181d02762a72a58ac848e09612480a4ea60190d60a9000071f01e050452400801b81980721461ab018868a0d4261002896200605200041422a604f804095e0141a18aa807a292,
0x40704be07c92c80de09e000829404803c151050c0e81450191d4c0321ac15204ec54e3ba1498eb851a0a31440000e3e13e0500a4801003703280e4110451015912806a13c003850452434c03d8d1c1aa4b800c12cc00a0a4000827c0204af00a0d0c55403b018952c56424704b0924052447158851406475300c86b0548143,
0x451c00038f80f452400709e80ac28204c228011489804401e002006e0ad01c85386c20391a68100692015266812497203025a805c14029201d80c4ad02a1196029c00c07212480a48c82b50a280c8ea60190d60a9028607409d8a9c7922971da8a4076228e0001c7c27c2a2003850407a13d01a915c11244b01d8d480f8346,
0x46580a700301c88c82b522d832427c2a204f804095e0141a18aa80760312238ac428a0320a181d02762a72a58ac848e09612480a4ea60190d60a9007a2920518a2077e2951e48a5c75428b0001c7c06e2a6000827c16a0a100b92dc0c04b400a8d2c0c834802202940481ac152113406c44e02d04f85440a31440ec851e3b1,
0x407000801b8a98aa212904f804048801225780504862641a18aa807a292120898c47e16222680d827c2a22238ac42762a72b40a84a962b212480a428a03201d80c4ea6019196029c3582a4123825828607400301c81462881e48a5c76228e1d50a2c00071f15e800414a00a050812498606226600e46ae0661b002b4ad02a1,
0x406c3482a8152c5800293a98a9800024915f80c8ea62a6000051457c0313a98a9800003b15c8ae44262a400014d055e2af1098a900005171560ab021e2a2000104c54e04a38f8af400075315302dce3e2bd000084c5480b638f8af400010f1510254e3e2bd000001c524001050812414a00226600e496a0a11b00538692211,
0x491c11923d84400de2870000ddc7140700ba8ae057010d0ba842c2e810f15100008602b115884ec18814515f000028444715485ec6282a80a10aa488c2aa2a58b00aa221022682ac0700083a98a9828a2be01d8ae400003c0d682906860361a40adc56e0081568c543a030e06d091856471f15e904c54e24915f800035a0a4,
0x451a3ac146028c5103bf14a9c7c57a00019182780101ab161003c212056085826c20e0c020b83788360e120a84f021e2a2000043062031218b00145820040d7846c3522840d385ac34a0fe0d182ec95e0470520af054e12f15484c055613115684c8b641330d88a2475428b1590a680001ac1bb86a858000003683c80d603c,
0x401e10702c04240ae10b015109810e41c071106010810f151000064610c18a8c640062c3007841c0b010902b842c05442604390701c441804200080220051608c6035c3170d60c5023a3130d38c442384b800c12dc0424b400112cc00a4b100302900020a1011130824210d159843c5440071490ed45203b21478ec451c3ae,
0x403e17514f85cc53a17114e05bc5141ae00206a401c1a700686940181a3005931c1f64bb04912e00304b701092d00044b300292c400c0a415e06ac58410d1599c7c57a213152043c54400714901bc50e17b14c06c45123c214b0ed85223b51480ec851e3b11470eb851a3ac14600006461ac2c3962cb2e17803802780102c4,
0x4012043257846861e2b01d50a2c8262a70000c8c3562c50b00828068106007883437c109060884438420f093042c136523102907c28252f105147c27e41b07080100220031618c6c2303270ce0c600bc31702e8c500b84870aa124c46a484036920c2a048002901a800006d07705d800638f0910e0c1ae3800128dfc07e37c,
0x491a0f124588c0b200a32c702886a808a1a903a08b010c22b00f421a2b338f8af44262a40878a880000391c30e204fa177035802000a10a107050458e15024101740d400018b07480da0ee2a9084cb0c12e0378a1c00003912391380e037e13e85dc6962c600385042fc13d0be851457c0000a104e827c44f1610b0813e010,
0x42822c7107849821609b28f84fc8360e100200440062c30868acc0120a818c017862805c196017c90806d240014893008d0a28af800e29238f8af48602b100005082740391238c8c27c3781bd0df47023861c40e544fa17718b01ac59016110600d021000f105870020e0c210886fca522092128390a4e207190834863e198,
0x402644f16112c400c4b300292d00044b701092e00304bf02413041264cc029851457c06f14385ec53078714d9eec50c3c914b8ef05283ba1498ed45203b21478ec451c3ae1468eb05180000a104e807224719184f814a1af16381f8b022251a208348f805b2a6072c6202c118981348fe2282c1018c68c08822500d4278007,
0x452c3b61488ec451c3ae1468eb05180000a104e807224719184f814a2c2003850421813d01a916411444b0440d5414634703196442ae58303481b000006b1640c5c3a65530a48d2c58c17600185e402c27c1500e5009e38906c0e1c0c23800128dfc07e37c00f8dec05a37901f01c401217514f85cc53a17114e05bc5142b1,
0x4012043257846861e2b00d50af08262a71d50a2c1462881e48a5ca682af2180ac400e29200002903582b415a04f42ee14515f000028413a2248b1800e1410c384f418e45f0a6914c15835b0da8d3c23c1ac00206bc58e1a9007069c01a1a5006068c0164c707d92ec1244b400112cc00a4b100306ac58a14515f06c45123c2,
0x4b140db2c304b82f20162cb07c04f82a01ca013c71e1221c501040e20090ba8a7c2e629d0b88a702de28a158804c98400a26383ec99805304f804095e0470520ad08602b10378a1c2f62983c38a6cf762861d50a2c7922971e10a5877e29500006b069634f1ad86bc560011001850c00a14419686d899a049050000413e010,
0x46b414d1a702b06941480d7001035200e0d380349680020d280309660050d1802c9620060d58af098400a0520ad089c05a22906008bc1861df8a5475828c1d70a3476228e0d88a240001ac09f80e452c296000130c3562bc1628c8836800026186ac52c2c400482a064404e196017c91c04624c02340d40000bb000c0da236,
0x400610a10708406462c500400dc15203d0748d200fe36006e16100d459c07a8df003e39402793300a627c1500ac40261ae00206a401c1a700692d00041a500612cc00a1a300592c400c1ab15e13080140a415a113406c03914b00ec5723bf14a8eb05183ae1468ec451c1b11449eec50c3c914b800035846509f81ac5882b0,
0x40081a9007069c01a4b400106940184b3002868c0164b100306ac5784c200502905680071491c7c57a03b15c904c54e06f1438efc52a3ac1460eb851a3b114706c45127bb1431e1c53617b14c0ec851e0000d6119489013f1638584418034084003c4161c10838160a540e5213021c21a2b338f8af44262a40878a88000008,
0x457459305200145823490548d5c0cc10d15980d801000902180f41ce31702e8c3c0f431102d8c4c09a34503f120c0d847b05711f40ce47f034160416006c00001ac58803914b116c19244d01b0ddc58037901f0dec05a37f01f92dc04238a02085d800617514f85cc53a16f14505c453817900b01c401227c1500ac40261ae,
0x40ca039044114405644a01a80ec5720001a300f069a13d1640580414034083003c41a1bc084815ca4014020e038821a2b338f8af44262a40878a88000008001842841c21018c8b100242450b309042c824915f9d4c54c00001e08f84842460a08a5809c48e0798c8c58a21103e883c1b210b015147010a4180420008022314,
0x4ea62a601d8ae428a2be1df8a5475828c1d70a3476228e0d88a24f762863c38a6c2f62980378a1c77429300006b028413a1910c5059400801c83a006e0a922b00f489a04c01d8ae400035201e0d242822c800400e41d0037032915807a451085050000e13d16400ec57214515f000028413a09f0d186a403c1a68b24010037,
0x48c82b51a3818cb060691bd80b46a60a22c782c870e06125f81206ac0a42c903cc07a0e72248b1868a07e2c082c06f203e03600000d60461c5010491e04e0bb000c2ea29f0b98a742de28a0b88a702f201603880244f82a0158804c35c0040d4803834e00d25a000834a00c259801434600b25880183562bc26100281482b4,
0x40041a500612cc00a1a300592c400c1ab15e13080140a415a04fc58e46415a912458c0071491c7c57a41315381bc50e14515f0efc52a3ac1460eb851a3b114706c45127bb1431e1c53617b14c0ee85263b51480ec851e0000d605082743221658774abc14c1230aec06c00801c822089403509e001c2822c81a40ae827e2c7,
0x414431702e8c3c0f431102d8d1c0c63130268d140fc58f059120c0d847b05711f40ce58303491fc0d058105801b000006b023123c09c3771600de407c37b0168dfc07e4b70108e0004a4b800c0e1c0c24bf0240e2808217600185d453e17314e85bc51417114e05e402c07100489f05402b100986b80081a9007069c01a4b4,
0x434600b25880183562bc26100281482b40038a48e3e2bd2098a9c0de2871df8a5475828c1d70a3476228e0d88a24f762863c38a6c2f62981da8a4076428f00006b06463151a60b1058820f06c842c05451c0429060108314165084437a5200a00c600bc4840a9162410034d1648008022005160843456600902180f41ce353,
0x46a434d15b00440062c30028b0421a2b3004810c63005e18b817461e07a189813490815224181b08f60ae23f81a00d80000358230b120801888ad86ee2c01bd80b46fe03f25b808470002525c00602ec0030ba8a7c2e629d0b78a282e229c0bc80580e200913e0a805620130d7001035200e0d380349680020d28030966005,
0x40fe58403501a800006d03496080c634616481c401237b0168df003e27c1500ac40261ae00206a401c1a700692d00041a500612cc00a1a300592c400c1ab15e13080140a415a04fc58e46415a912458c322165892457e03b15c9d4c54c14515f01bc50e3bf14a8eb05183ae1468ec451c1b11449eec50c0000d6050827403c,
0x40140a415a04fc58e46415a912458c3221659d4c54c03b15c851457c06f1438efc52a3ac1460eb851a3b114706c45127bb1430ed85223b5148000035814209d00f06a42ca1580d6843e34a0a495883bc5520e889080242450ed091c58455b10e0d3815803800400dc0ca24107e08fc172452063914405613c0038504590348,
0x4572753153000014a14209d04f864603c1a98d3427a2b6095154015424615d80d8010039056114818e34f06d84f000e58b0aa850459006c0000d2057406b0460c545885890400d3456c0710048e0004a4b800c0e0c1ae4bb04909f05402b100986b80081a9007069c01a4b400106940184b3002868c0164b100306ac5784c2,
0x434a00c259801434600b25880183562bc26100281482b409f8b1c8c82b52248b186442cb01d8ae4ea62a60a28af80de2871df8a5475828c1d70a3476228e0d88a24f762861dd0a4c76a29000006b028413a01e0aec0242430ec89143a855a10e891c5845540a500e001003703289041f823f05c915c306451015892457e03b,
0x488e2a90a28af877e2951d60a3075c28d1d88a383622893dd8a180001ac0a104e852c00801c8b0806e0a91230a5848616511f858c89a04c0a0001c27a2b61a6020069007f2c40230b0806a03500000da0b22c702886a42ca03880246f801f1c000949700181c3818497e04813e0a805620130d7001035200e0d38034968002,
0x49680020d280309660050d1802c9620060d58af098400a0520ad089e17c229842c8be1851df8a5475828c1d70a3476228e0d88a240001ac09d80f45462a32ce8370afc12c1b083a46840e601e0aec8c82b503880244f82a0158804c35c0040d4803834e00d25a000834a00c259801434600b25880183562bc26100281482b4,
0x49680020d280309660050d1802c9620060d58af098400a0520ad08a610b22c032007a2a309d0a5800e2920878a88e3e2bd2180ac40de28701d8ae477e2951d60a3075c28d1d88a383622893dd8a18f0e29b0bd8a607922971de0a5076c2911da8a400001ac0a10d3c5602b01ad088069c21a1a5085035c0040d4803834e00d,
0x463005e191013862805c196017cb200a3243855090806d247011890005224c0234aac14b1aa02280d400001c00200da15501b8860b140db1be007c70002525c00607060d725d82487120d8260824c7140411ca013c9980530bb000c2ea29f0b98a742de28a0b88a702f201603880244f82a0158804c35c0040d4803834e00d,
0x45440071491c7c57a43015881bc50e3bf14a8eb05183ae1468ec451c1b11449eec50c78714d85ec5303c914b8ef05283b5148000035814219180e457600f08585b821216d0878a88e3e2bd000050827610c083091856c0e42120308008011083003c0062c308585b821216d0868acc6420d212384ac0120a824683c4636118,
0x41e248403692000a449804681a800006d0ab9640146354045155c43237c00f8e0004a4b800c0e241b04c10498e5009e4cc02985d800617514f85cc53a16f14505c453817900b01c401227c1500ac40261ae00206a401c1a700692d00041a500612cc00a1a300592c400c1ab15e13080140a415a116019013a14b0d3c56010f,
0x400c1ab15e13080140a415a116c06e03d15184e852c0071491c7c57a41315381bc50e03b15c8efc52a3ac1460eb851a3b114706c45127bb1431e1c53617b14c0ec851e0000d605086462b0007842c2e0109060907c28231b0eb891856c10706110941c8004008800c58610d15980241503210690c600bc31402e0cb00be48d,
0x458210d159802408631702e8c3c0f431102d8c4c09a48303611ec15c47d03391fc0d006c00001ac4665930520d5c0cc03600400e45763771600de407c37b0168dfc07e4b70108e2808217600185d453e17314e85bc51417114e05e402c07100489f05402b100986b80081a9007069c01a4b400106940184b3002868c0164b1,
0x40e200913e0a805620130d7001035200e0d380349680020d280309660050d1802c9620060d58af098400a0520ad00762b90378a1c77e2951d60a3075c28d1d88a383622893dd8a18f0e29b0bd8a600001ac0a10ad81545510950d2057431504294740fa210162891856c20f093842c18610702c14a81ca4260438008022005,
0x403a23f00d090403624300e050856c753153092457e3bf14a8eb05183ae1468ec451c1b11449eec50c78714d85ec5300000d601b452c00801b81980721461ab029068a07e2c903ccb020b003600000d604624781386462b001e8a8c8b603722401642742961bc80f87140410bb000c2ea29f0b98a742de28a0b88a702f2016,
0x453078714d9eec50c1b11448f2452e3bf14a8ec451c3ae1468eb05180000d60a8c41e44b0bc8d1c0c6313026960c0d247f0340dec05a17600185d453e17314e85bc51417114e05e402c07100489f05402b100986b80081a9007069c01a4b400106940184b3002868c0164b100306ac5784c2005029056803c00f0918024245,
0x431636006e0cb00be59c07a926011a06a00001b452c03c00f091802424500e890c03824100d88fc03414215b05d800617900b09f054039402781c401217514f85cc53a17114e05bc5142b100986b80081ab15e06a401c1a700686940181a300593300a64c200512d00044b300292c400c0a415a01bc50e753153092457e17b,
0x403c246009091403a23f00d090403624300e0ac85343ac14606b05460071491d4c54c3ae1468efc52a3b51480ec451c0a3144092457e71f15e800028627d03596d851207d10800d0a38201107897483202a085003c4161b90838300a321fd20a84f021a2b31098a90e3e2bd0878a8800000818a801421020c1880a181d2464,
0x44922bf38f8af400014313e85e00d628a0210de44485b404796043cc4b10160d1407444803b8c4050c20d09284240ac51b09e905c1bc004008800c58631303c0c880f2318063112c07645a017914008a3141540d180703570130d3408034900a92c81684c301112e40604b500b828000209f059829404810d159802412e03c,
0x46fe0ed1bc82bc6ee03c24184588fa0cb23d83282e00030bb845062607822580ec68c1e80ba86442e61130b78448b0422723f02c46f40502db0a2414a0240868acc01209701e007848c012122807447e01a120806c48601c0038a48ea62a60d60a8c76428f1d60a3077e2951da8a4076228e0518a2075428b1590a682f6298,
0x40de28700009f40e006a18a828450c286106849421205628d84f482e0de00000206203150028c485120110028b040062c318b842062207719101e46300c6227819089203a22d00bc8a004518a0aa06940601a200b06ae0261a6810069201525b03e096008f261808897203025a805c14000104f80a0b760812da8108b66020,
0x400a28918981e089603b1a300e096406f04f0004142286052809001209701e007848c012122807447e01a120806c48601c03600000d628a0bc805856429a1df8a543582a30038a4875c28d0518a20f0e29b0378a1cea62a61248afc00014313e81c062031514b01ac9000d01be809c2ec2a52dc81c00d80001590a6876228e,
0x402c0a501200f003c246009091403a23f00d090403624300e06b05463ac146028c51075315301bc50e78714d892457e0000a189f40e029d000827c55c0a100b828c5101ac1518ec451c00005209f40da4b514e0144b8e15a1c508d09840262c907bc6ac02f22d81e46462c510881f441e0d908580a8a3808520c0210004011,
0x408434200a17082b25ba0ac16d81665b407b92b80201790b600f003c246009091403a23f00d090403624300e01c053a17b14c0ac85341ac1518ee85263b21478eb851a3ac1460ea8516753153092457e0000a189f413e28a0160d140744b003711200ee09e0008c4052c0a11430c5055034900a92d453806c00001ac514179,
0x414000104f8a282f216c0380a7414a02401e007848c012122807447e01a120806c48601c0bd8a60ea62a61590a683582a31df8a5476a2901d88a381462881248afc00014313e8a580061770b505d41a217304f05c419816f04e09ec3c830f0bb122c2ac4830a891fc1d647d07515f82584471060e1810637e0408de80a0378,
0x403a23f00d090403624300e05d800617504c05cc0ea16f02585c40aa17905d09f452c3ac1460ac85341ac1519d4c54c17b14c092457e0000a182840e2311145000c2ee16a0b782802e209f0ba82742e60cf13d87ac91c0f4242054c9000ec18a0aa0b0a07f1c581447020821be809c6920152e38250b7a0912dc81c096a017,
0x40804b90180c5055034900a92d402e10d159802412e32203c916805e03c00f091802424500e88fc03424100d890c038357013130c0443ae1468ac85341ac15185ec5307531530efc52a24915f9c7c57a3b11470ed452000714900002860a10388a7411e5b502112c40583790750d1407447c02d91200ee03c00f0918024245,
0x44da17313505dc51227d14b05ec5307531531e1c5360000a181c04ee28a04c89ec4e627913909dc4e227513809cc53c27f14c9e1c53600013e01c02ee28905a16dc0a04b301c0dec1d634701d91f809a44a03c0c4851231114505d800617303a85c40aa16f02585d413017905d09f452c004008800c586318063114008a34d,
0x42ee2891398a784fa2960bd8a60ea62a63c38a6c4fe299000050c0e02a400185cc0ea17102a85bc0961790b485d44dc17714489f452c17b14c1d4c54c78714d800028607013c8a8000616f02585e42ce17513605cc4d217113385dc51227d14b05ec5307531531e1c5360000a181c04ea29f00185c40aa16f02585e42d0175,
0x41e8356017923c09c45b03c82780020a501200f003c246009091403a23f00d090403624300e028453a17600185d413017303a85c40aa16f02585e417427d14b01c05483bf14a8ac85341ac1519d4c54c17b14c028c51024915f8000286322145000c2e60750b881542de04b0ba82602f20fd13d02644f22a013a8a7c4ee28a,
0x489e06422580ec89203a1a5018068c0381a200b096c0b525901bc96006e0bb000c13c0010b981d42e20550b7812c2ea0980508a742f20ba0380a904fa2960868acc012097052809007801e38f8af41462880bd8a6075828c1d70a3476428f0038a48ea62a60d60a8c76228e1590a680001431238a7c2b45c6028930804c38a,
0x451414515f0ee85261ac1518ec851e3ae1468eb051800004f80f453a2a90a18a2800044714b0a7c48c012122807448601c120806c47e01a1248afcea62a6000050c5140272dc82406f80ec25a005490205c1a40aa062a08528e81f44202c5107849c2160c3295039484c0871910a280040110028b0462e10818981e0622077,
0x448c2b21248afc00030e2a58a801b4246159152855403d14e8c3c0f447b0a78dd804034200a16c80504ae008092457e44714b00ec5722b214d06b05463aa14580000e217704f8a7c00e14101e84fc0b413d01a84ec0b2457044913c0c844b01d912407434401612c00dc34601c12c80de34a03012d816a35203e12f81f2143,
0x426c3480508d0c3482b002a12d00044af023802450a71f15e904c54e2b214d06b05463b11470ea851600003885dc14a2a115095a415a32c02f80d801049811b80e41163950528d840725d1038933409224915f919054803b15c8ac85341ac1518f2452e00003885dc0780a11528ad427610d0a18a2828a2be00011905480da,
0x40000710508a8454c00003885dc53e00709d80dc27a02b0a0813027e03622d00bc8a004522601106ae0261a6810069201501e0a9498602225c80c096a017050000414a2a104f8a7c1462881d88a3876a2901df8a543582a30a28af828628a00001c42ee2a61568c3831831506811e84464811168ddc26637c09b96cc3e25b8,
0x426a5bb09c16d426834b06b0d141a82b002a12dc0424b100305dc53e17b14c0ac85341ac1518ec851e3ac14600000e20a5152800c2de0a00b8827c2f21920ba82742e60cf24703d090815324003b07160511c082086fa0271a48054b8e0942de8244b7207025a805c2ee29f0bd8a6056429a0d60a8c77e2951da8a4076228e,
0x42a247f07591f41d447b0a78e1810637e0408de80a03780210dd804034200a17082b25ba0ac16d81665b407b96c80504ae00802780020a5152828454217714f85ec5302b214d06b05463ba1498ec851e3ae1468eb05183aa145828c5100000388a9800616f08a85e43201750c705cc222171065920845c47c1130dfc272379,
0x452a3ac146028c51000005005bc5420271be01acb72090036000096801503580f06902b701b80b86ec0201a1005014a04701e8a74b6402825700408f610e240033456429a1d88a380de2870388a983582a32238a5875428b00005bc13e29e14f01c454c0001398a7c00617506885cc13c17106605bc1381790c6922c2ac483,
0x47001f31c187d4b781f22df87d069e11e1a601ec56005425d8248970018242827c90c1940378a1c0e22a61590a683582a31db0a4476a29000005c414a29e00001ac08c06d0338e2827637909a97182745b509a0d580c434506a0ac00a84c200512c400c0a4000827c53c48f05011f013806f14381c454c2b214d06b05463bf,
0x456429a0d60a8c8c82a40378a1c0e22a601d8ae488e2961d50a2c00017304f8a9404e37c03596e412006c00012d002a06b01e0d2056e0370170dd804034200a00f453a5b201412b802009e000829453c48006711ec1942b214d0ec451c06f14381c454c1ac151911c52c3aa145828c51000005005c452200003581b40da22f,
0x40d838a09d8dfc2725c609d16ec2703560310d2c1ac2b002a13080144b7010829000209f152923c33448204f01bc50e0711530ac85341ac1518efc52a3b2147828c51000005005cc55015b2e802949980391ca03d86c008b036000007000803580f006e02e1bb008068401401e8a74b6402825700408f610f24c0674792297,
0x40020a5152926033c47b0880f2452e2b214d06b054646415201bc50e07115300ec57244714b0ea85160a3144000014017515480000d605203688c86f81371c487dcb701362e287d86aa1201a40284560054260824c96800224082749181990378a1c0e22a61590a683582a31de0a5076228e00005d414a2a500001ac08c06d,
0x451414515f06b054644714b0ee85263b21478eb851a3aa1458ac853406f14381c454c3b11470efc52a0000b78a6413227d00b09ec1fa2790b489dc2d02750b389cc53e27f14c9e1c53607115300002f22ad0ad974014a4cc01c8e501ec36004581b000003800401ac0780370170dd804034200a00f453a5b201412b802009e,
0x40b413d01a916805e457044913c0c844b01d80f056e0370170d480f834a0300d1807034200a12f81f44b607c12c81684ae047170c1065bb04096dc0a05b30100e1c1e037f0768dec16237701e01a800006d0358d5c04c37d0138d2402a0a5001130c0445b903812d402e0a0150922c32a48308a920019a47f08911ec21c143,
0x41025b502116cc0403870780dfc1da3790578ddc07806a00001b40d634d0200df404e34900a92e40605b903812d402e0a0148829453c48b0cb120c22c48006711f419647b065050c51414515f06b054644714b0ee85263b21478eb05183aa1458ac853406f14381c454c3b51480ec451c0000b88a6c00e13b01b850407a13f,
0x432e48408b91fc22647d08891ec21e143145051457c1ac151911c52c3ba1498eb851a3ac1460ea85162b214d01bc50e0711530ec451c3b514800002e629100384f405614101e84fc0b413b02c914008a457044913c0c844901d00f056e0370170d480f834a0300d1005834200a12f81f44b607c12c011e4ae047170c1065bb,
0x452a3b51480ec451c0000ba8a7800e13f01b050407a13d01a84ec0b244c022115c11244b01d912407403c15b80dc05c35203e0d180703440160d080284be07d12c81684b004792b811c5c304196dc0a05b502116cc0403870780dec1623790578ddc07806a00001b41de3810410d2402a0a500116f41224b500b828055048b,
0x400617b14c05bc53217114d85e455a17314885d453c0000bb0a7c00e13b01b84f405614102604fc06c45a017914008a44c02200f056e0370170d080284ae04716cc04037715c0e2c0a23570130d3408034900a971c1284c301112e40604b500b82805520a5152850c51414515f06b054644714b0ea85162b214d01c454c3bf,
0x45120390458d840724cd0248ac85343aa14589f05221ac151911c52c03b15c91905483c914b80000d60a114c001c27603709e80ac28204c09f80d88b402f22801148980441a4805496a0171a681009720301ab80989860220a18a2828a2be1df8a543582a31da8a4076228e000028407a28914481c454c17614f80004f8291,
0x498209325f812097001825b80849660050a18a280762b90d60a8c77e2951de0a507742931da8a4076428f1d70a340000a514c8b2427e0c909d80dc07a0241a383549660051a601ec9700181a9847c97e0480a18a287742930d60a8c76a2901d70a340000a522d8a2404037711096c811c57f0f292bc02834301700d801003d,
0x490a0ef18a8a180d80001ca82947160511c082080d62982e881c4b8e0942de824421e2a20038a488602b129a0abc2ec29f13e0a440e22a60378a1c56429a1e48a5c77e2951da8a400000a11448b242760c809f81688b208a227852007000801b81988b62891ab01886aa1201a9847c69807b1a5835868e0d501e809098400a,
0x43582a32570a200003421460a7413c28600000f45160b31d70a3413c28600016d85140f71d60a3013c28600016d05120101d50a2c13c28600012b85100010528a641462880508a2400009e143003c21205708681d82160c308381608380e320c021884c1420040044006143002851065a19f191866c63219324c83d891e0f2,
0x461c28a000000c51a12d13e0a4469028f00016105180150d60a8c69028f00012d05162a02a50a3400030e1450adc68428c0d60a8c14a29901e8a2c06e28a0000d2051e2aa01d8ae488e29601e8a2c68428c000152851a02e2238a5868428c00000dc5140501590a68b6c28a0000de85120421590a68b682890000de0510014,
0x46f02880350a3800047c14388a4b0828c0350a386fa28d000120450c0000388a980de2870368a1800006a147009c56429a2dc8a4000037d146804400e2920028a3c00628d000002051629c0528a644f829125a0a2c00006d143024013c2861d88a3896828b00016e45200dd28b8ab08262a71870a2800000514782988262a7,
0x420e28c000042051007620c0a2000010d14480a8830288000042c50e0df0040a2c624287000105c50c2ab1870a2862a2890038a48620286000041c5180860040a2c62a28900010605101140bb0a7c8fc2880000c4850e18f0bb0a7c8f82870000c4050c0d00bb0a7c9022860000c545120b11bd0a240d428e00011f85100af,
0x40ac4171430420510000143803c21e2a20858a1c21a289]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 2) (rowVec 5 10) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨3, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 3) (rowVec 6 11) (by decide) (by decide)
    (rowVec 5 3) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 1) (rowVec 7 5) (by decide) (by decide)
    (rowVec 6 5) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [5, 6], Gate.mk GateOp.and [1, 7], Gate.mk GateOp.or [0, 8], Gate.mk GateOp.and [1, 4], Gate.mk GateOp.or [2, 3], Gate.mk GateOp.or [10, 11], Gate.mk GateOp.and [9, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96768__k8

theorem PEqualNP.Outside.V_meta_96768__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695876830976327195743637099236513119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695876830976327195743637099236513119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96768__k8.upper, PEqualNP.Outside.V_meta_96768__k8.lower_0⟩
