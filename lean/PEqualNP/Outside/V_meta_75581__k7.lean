import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75581__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (16927600263721314944 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (4008505064 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (60648 : ℕ).testBit (tableIndex x)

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

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn2) rows

def c_Kw_0 : List Nat := [
0x40000001140558000000000000000000000000000001550d5029400000000000003520000d400000000000000000000000000000044e2260000248000000000014c44a0000d3833034c1a500005502a62240d200004461a3048868800022211088800c600010f84682320cb0d0804801a01d006000c0140060010004012005,
0x4128000000000023a000000000000000000000000000000000000468000078000046604b00000000000ef000024c46400000000000000ce118857800000000003b814e230000000000022f0ae857005e11c000000045c22d11608ac14c00011508a42b615a0ac83340001ab0ac055c23600000000000000000000000000000,
0x4058121090000000000002a047c0000000180000000000000034c2c2000000000015000011d85801e607d06903441a00cf00008e80001ae0d686b01e4000000000000000000008e4000000000000000000000000000000000af84784700000000000000000000000000000011b88d80000f111a81040000000000000000000,
0x40000000000000000000122000000000000000003680ac07b00c4366029000000000000000002ac000000121800000000000006c836200000000000000000000000000000000000000000000009084820aa04b00000000a9000000048023f03201f8246024000000047c00007a86c00000f400008f400023c09106bc12a072,
0x400024e03286ec1aa1660b2800000000000003500aa24d01689300000000dd0000000000056825c3720420dc00000000000db80000000fa0db059010024b093849824a124000058c49407f07c892449024712300000000000000000000000000058800000000000000000000000000000000000000036a24507c03dc000000,
0x4254000000013400004c000000000000000000000000d800005a4000000000000000000000003f0252000129000037c0000000000000000000000000000000000000000000000000250000128819c0000440000000000168000035c0001bd03309401ac000000059c00000000003ec0ac24f02180000001bc00000000000ae,
0x4000000000026413025c00000004b60000b700000001c212d09642da0000b605ac2d41c100003f40000220e009601b225712b09544a80000000000000068000000000000000000000000000000000000000000000000000000000000001bf040894c09c0000000000000000000000000000000000000000000000000000000,
0x40e600000009ac13400000009a84d20000e400004d0000000099c4cc265132098c00026213089804be0000000000000000000000000000000000002e4171000000000000000000000000000e385c000016f000071800000012f000038a0000000000000000000000000000009680000001c4000070c00012c00000004ba12b,
0x4000000000000000000000000001b60000980730000000000000000000013a000000000000002c400009b000040000027300005d400000013900004e200013800000000000000000000000000000000000000004bc1b4000000072c000000137872800017400000001fe1730e482c04dc26d00009b01fc0af0970000000000,
0x40000000ee015c00013305a800000017b00005e81040000ed85e44f817813d800016827a0ed09e400017713c00000001d903500003b01320eb800000000003489dc166000000000020200000004c40001d600000000000000ea80002ec27600000003a81d30e90744000275059074039e1ce0e680000000000000000000000,
0x43c20000f0041820a104081800000017c0000000000000000077c00000000000000000000000000000000081000050000013f800000000000000004fc00000000000000000000000000045000027000008300004d00001de00000000001dd000000000000013e8000000000000000000000000000000000000000000000000,
0x451e01e0000a38000000000000000028d0000a3002a00014580000000000000a2800000000807b03d60000000000000289000000000017e00980003d40000f48a2050e000000000001617d0f4000050c00000000003ce00000000383cc1e50000a1400000000000005080000150a0c3c81e31410a041be0de06e83700001e2,
0x400000000000000000000000000000000000000008c2931490000000000000000000000000000005220000000000000000000000000000000000500001ed000000000000000000000000160000000000000000000000000000000002fe00000000000000001480000000000000000000000000000000000000000000000000,
0x427a0b614f8a7800029d000000000013c03587c830a000000061027600000000005381f10000a6c00018314d021853218209d00000001f007000000000000f780005300000f7021400029714b000010818100f800000000004f027400018001c000000029514a04e427013709b000000013500000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000002a800000000001070fb8a9c000000000000000000000000000000000000a9854a00015207d854600009f027c000000000000030c1f500000000001f400000000001f30000000000000000000000000000000000000000000a885420001500000000000,
0x400000000000000001fc00000001c4000000000031005800000000001fb0000ac400018704500000000000fd02242102b000007e4000000000050400000015783841720000a0000000006c02384fc0002ae0000ab40001f815602e000000000000001102ab155000000000000001d0072000154800010e00005b8000000000,
0x43fa04f15d000057200000002f02120bb000000000000000000000000000000ae00000000000000000000000000000000015b80000000e30c50510000000000000000000000000000002b60000ad400000005d000000000004581d400000000000005681430a1000000000000000000002b30c48ac80000000000000000000,
0x40000000000b1840e00000008180000000000000000000000000000000016280001cc00016200000b603a0c68b0c0000c000008140000bf0128b0800000010201dc1ca2030000b0421418c000016800014600002f806a202000000058005901a028000018b1008afc00000007201d857c00010007fc17a2bd15e07f828a2bb,
0x403002b061800000000001d8b38000020037000000000008580000002cd16603a0596208073800000000000000000000000c98648000000000000000000000000000002ca0000000000191061051c0002c900000000002c800000000000000000640000000036800031e0000240098000000000000031c0c11638000000000,
0x406e070000000000000001186541d6000000000021a0000000b3c29019400000000000000000000000000000000000010c000000006c000000000011c05e046800000005d000000000003203780001d4000000006c04e0c400000000b800000003a40000000000084066000050800000001901701240000000000230000000,
0x400000000000005bc2dd00000000002dc16d8b680000000000b645b000000000005ae20916b0b545a82d300b80000002d2000000000005005180000000000cb80000000001688288000000000000000000000000000000000cb00000000c601e8314000000000000000000000000000002d0000052400000001e0000000000,
0x40000001750020008007000000021c2e90000ba000000000000005ce000000000000000000000000000000000b980000000000000000000172800000000000000005c80000000000000000171800000000000000005c40000000000000000000000000000000000005c200000000000000000000b8000000000000000002df,
0x40f207117e8bf05f62fa0a7084433c0900ce8670000000000000000000017c8be04202f717b03241d8113064031c33611203c053422200000000000000000a6083c41c20d106066833208f0cc02905ea14b17a003c41603f0a5000022006002f88285e610f01f0bc85e22f000000005de2ee1768bb0000000175806802201c,
0x40a40620288128080000000000000000000000000000000000c4462030f000000043219f0a90c382a230d00000000000000000000000000014054043030c1858c2861221718400000000000000c1c60c3050000c100003031810c0400030017f80005fc0000000000000000000000000014f10b085442821310901840f607a,
0x4000000000000062e21a0000000000000000000000000000000000000000000000000000000000000000018b04580000000000000000000000000000000000000000000000000000000000000000022a00000000000000000000000000000000000000000018a8000000314000000000007c08a0c4c6240ed0d000000000ca,
0x40000000000000000000000000000021b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x463a0000000000000000000000000031c0000000000000000000000000000000000000000000000000000000000043c11810e800000000000000000000000000000636000000000000000000000000000000000000000000000000000000008b88700000000000000000000000000000031a18c80000003180000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x463c0001d68c8c41062818f00007563221789eec63a00015a8c845e07bb18e80003623201779eec63a0000518c7c5d07bb18e8000c5031e16998885a430e0c018945a80060868d0855462716a9c7807a03a1748dd85786291041d4821c06e1750ea859a78617902885dc61b16b18745b061f16d18845b662b16e8000f7631d,
0x40007871538c785ce62818f000079032f17318a063c0001e30cb85ca62818f000078632d17218a063c0001e00cb05c662818f000077c32b17118a063c0001de8ca85c262818f000077632917018a063c0001db0ca05be62818f000076832716f18a063c0001d98c985b862818f000076032516c98a063c0001d78c905ae628,
0x46021a717f96f45125b60f306bc2941ad00706ac07c71e01e9d4821c2a718f06c46403ab191028c63e3b41938ebc6487bb18e8000f0e2a919800e895e123052000434400b04f82341420170d48c0034e2fe0d28bf4b7e28c2da0a0c35e14a0d6803835603e38f00f4ea410e1d58c8814631f0d88c8076c3281d68c8cf7631d,
0x47563220518c7c7763291d80c9456a3210001e1c66400b0d3849434a0490d180fc95c03a052000414201a04f80803523022dd0a20b722860d7852835a00e0d580f8e3c03d3a9043854e31e1548cc03623201d58c8814631f1d98c987603253dd8c740007871558cc40161a5092068c07e4ae01d029000209f01882840301a9,
0x454e3080d70c3456a3213dd8c74f0e3320000ac86662ed3c38cc800027f1988bb0f0e33200005ec6602eb3c38cc800006f18f002c3521260d3814034a0490d180fc95c03a05200041422ce04f8080b8428f2dc8a1c5581a01558cc45523301538c7855e20a0d580f85622f30d68038e3c03d1598bd035e14a3a90438362320,
0x461e311002082c66c01c108898441e260106897c41625e0000848a6833500889f429c27b10a89cc3a02750e889dc3a42790e989fc66278719900000e057f0bc8cd029c27c00885e000427b08785dc0be78719909fc66217b19800000e016e0b805c82e827213a09d84f071f190868056214f157885c55a30b1558c28552309,
0x42a21090cf106c3e2008002000c13a10d107145c2d4007003043c00600038f0c3c62e004105083041e33800284241201070a8905c302008002000c13a10d106842c3325170b4801c00c10f0018000e3c30f189801041420d19b87b8828062004001020c005001827421a20c085866021219728b870000e006087800c00071e,
0x4a6833519681f863c1b118b06bc62411e188058061c07c0bb00082f2334109801c21e0030038018e3e32113c874c4ee1d213a87444e61d00ba83442e60d00b8833c2de0ce24c8b289142052410b008fc18a23e07fcafc1fc23d01380d40000368b2c2f63300378c780003770380de46f637f1c38e50b3a339002842c196107,
0x4832153086001420e151084867821621803881ec6fa0ad25a816c70c0fb25f043014802710585b0a321c110685b4a3625a10784a8a3e25c0378c78f7631d1590ccc7763291d80c940001af08708442ee00919a001421a1a7083854421219e08588608461f3004001000609d28b85ac42001c1078ce041a3371058cd800a086,
0x40d604e240047c8f60ce0378c780003770380df02de33a00889f429c27b10a89fc66278719900000e027213a09d84f017919c0014216119084846020e0ca209007821a14b0020010012334001827461c07c003801821e00328b85ac0001af38f08448f617719b00000d620503685149161b124006b863e1f318a07c08441a7,
0x477c32b1da0c9c7603251e40cbc7763291d98c9875e3241d68c8c2f633000006bc6ee71e1088cf800006d0c701ac09c48e07a91ec1a206f18f00006ee0701c505d467a00003688100d604e24204888f60d00378c780003770380e002e633c00001b428a06b027120024047b06781bc63c0001bb81c06f817119d80000da145,
0x48f63360048cd0a541c60bb00082f233813984084ea10313b84104f21052ce8ce46f00ac258022c6f40d325902806fc0fa25b03a470c0fb25f043072a0fc26680582de33a0b88cec6fa0ad25a816c2e633c1c0835897208c0ba8cf40e207b1c584a4986148052009c00e006087800ca68335109801c0de31e3dd8c74564333,
0x4e3c210187042c67e00400182d80120832180558826118003801800a08629a0cd44260070001c7861c32c0848cd800800305b002410643008d104c194007003001410c53419a884c00e00038f0c3865810719a0014216157084855820e11a21882d800400400287d465a07e19186cc9320e724786380d8000035813821a14b,
0x40e037b1be05dce3c41220c802041420d1a18010006299002860800000620c8020a3a3141a100000d61ff0368b0c8fa16024309006221ee18d0a8082806220f82440de31e00001c06f23820bb841c01234100e083c41c20d106882c4182130038000e3c2100868d0041620e00e002410620d0cc882c33041308c884c00e000,
0x400e00629a0cd44260070378c780003770380de46f637c1c10e502ee71e108041c68400003581380da0e723d81f093007e18782706580b6209832886011a0378c780003770380e502ee535083800c66e337002807862411e18701f08fc18a23d01380d400003685149001ae18a0d08a3825b28b85a400e0060378c78000377,
0x499a01625700e8148027087800c93007e1960218a68335109801ce3e05f0378c7879032f1d58c88f7631d1590ccc0001060bb81c000a1af1a0807041e16a10685a44161c0000084842051719b80000d604e036839c8f607c24c01f861e01e19602180080040018cdca2e16a107007041a343105828c01234120c068c8260ca,
0x468a1e9158032469224d0d6002c3560510d4818434e0500d2812434603f25a816c3623201d80c940001ae1530aa05542ac15716e414a33719b88442d6000109145c68800508688782161190848460000106087104c68600508584642121182090078a2e33718701f08f404e035000021a340036839c42233e1ca83f06ec0f9,
0x464e0a318f8f2065e3ab1910000b6617703881a855c37b1bc8dfc71e3941a3001420e062086889c2160cb084824082a08421587d883613a20b837c6220d219386d062e0f4189814c8fa2002498b249062c123f88040e0000036839c93007e196021821e00329a0cd44260070378c7800071e1bc8dec6fe38f1ca05dc0d4005,
0x458451c0428e0c51c3811458c501285bf14696f45144800c58ac019234f1280d3437837d0be86b00165b919b86ac0a21a9030869c0a01a5024868c07e1af03d92ec2164b90460290002002002027c09e0051a2974406e2a706d8aa41b82ab06e8ab41bc0a100f801c00c2130039c7c0be0090760ac86661b11900ed86503b4,
0x414201f2d900a4e3e05f1590ccc3623201e18cb47663261d78c9075a3230518c7c79032f1d58c880003770bb81c466800508686a821615721882d80040040848cd820e334002821800e006087800ca68335109801c00071e0040c3865834700e082c38620d095948827852009d8c68152318031884413020f04b9218588484,
0x46f63462db079c6f01e52da07906fc1eb1c70a48b741ea2e50a445600c91ad094869424e1a309306881b80d6002c3560510d4818434e0500d2812434603f0d781ec98c19525b03a49640a0258022c14800104f813cba20371ca842893007e1960d1c55e28018783c80d604e23d87f80120ec153836c5520dc155837455a0de,
0x400a107048842c2a441e14f906053410d0a5948c25851d04c043c00600038f002062a31b002842042234800586bc1a61ab02886a40c21a702806940921a301f92c81401b11900ebc6480001530aa05542ac1570de83580a51a3001420e091084814821a153085854883c0b520e01a8830298000043862a31918d800c66c17c,
0x44ea1000b880bc4e61d40b7829c4ee1760b983ccb2218d2468300b0605823f80ccb020e323e81d4b0e07624183902f63300000de071037a0bb0df80e006d1a505bc41c01c2950a8c4160a3213829020c0050858cfc21a3401088d2041a16d0848240a361ef20b837c21e003109801c00071e0040c3862a31b1918014624349,
0x400030e2a58d3801214311405042b413f0ac84f42b013b066051402075301e9c7c21a0070c0000061c4471a6842490023b1be00486900642dc008096803204f000414a0c91590ccc7603250518c7c00007105005e45601ad1a6003048e274122873c4861ce120873447e1cc000092065a5681a58ce02f000213c87702ea0aa,
0x41bc2ab06e8aa41b82a706d96e40245b50f296c805237d0848de440037605e120023e47c05391ec19c1b11900eb46460a318f8ec064a3ab1910ac866600001e81c42de35000105dc0f817506885c419e16f06705ec66000018705e02e447b1a7803048e2661228994486264120898c47e2621248064ea603d38f843400e180,
0x41400a4000827c0400a100f8ab41bc2ab06e8aa41b82a706d96e40245b70be16c805237d0848dec40237605e120024047e01791ec19e1b11900ebc6480a318f8ec064a3ab1910ac866600001e81c42e23511420c4036e2ae02886a80161ad08986a40c21a702806940921a301f86bc0f64b0045829000209f010028403e2ad,
0x40a01a5024868c07e1af03d92d40b60a4000827c0620a100f8ab41bc2ab06e8aa41b82a706d96f40285b80be96c80523810c60df031637605e121024448101591ec1a01b11900ec064a0a318f8ed064e3ab1910ac866600001e81c42e63521428c484962ae1a306a80161ad08986a40c21a702806940921a301f86bc0f64b2,
0x40162ae19b86b42261a9030869c0a01a5024868c07e1af03d92d40b60a4000827c06c0a100f8ab41bc2ab06e8aa41b82a706d971c0265b80be96c805238b0c78df031637605e12381ea48103891ec1a21b11900ec064a0a318f8ef86563ab1910ac866600001e81c42ea3530dd0c503d01aa0058ab866e1ad08986a40c21a7,
0x46a210f0019c7c0be06f18f1e1c66427f198800007a1771bb0c3c686343083832800010e2098d4466e00001e81c46a0343083832882401e002001000609d18701f0a2e34423d02f0426007087800c00e00600483b06ee33438f817c2ec0020ba8d4c2e63520b88d442de3500bc8c442f633000000f40e23370dd0c503d01aa,
0x441e259106896021a221085888021221f28c0a58828295087800c4260070001c780100031888d400121410ad04fc2b213d0ac04ec1984460438d0c2ea57f15d050c33e06a000002000806d0a2001403c00304e91e81e400700309f002227503c09cc0e027703c89e40f427b03001c46a05171a2084c00e1450081d4c07a413,
0x45643331d58c8879032f00006b014a5d11a9802c3560d40d486f434e1bb0d286e43461b625a03a097e14725b809896602d25880a81400010d7809c14a3461548798b6e17c0d88c807603251dd8ca47663261d78c9075a3230518c7cf7631d1590ccc0003141bd16e054c2aa04f0ab055c1ac1a9028c41401c08300144221c1,
0x461e03c1a191186aa004001827400a086187092801231228b8d10a683350d5002c4260070038aa035e21738f882865a2940d1848c34a1240d3849435212625700e8ba23530d88c80f7631d1d58c880001ac0528abc6a8293157014465a2570d5002c35e0fc1ca00dc99a0160d1848c34a1240d3849435212625700e8362320,
0x463e3c81978ef86563bb1948ed86503b41938ecc64c3b01928eb46460000a104ec72837703809186f61af1ac00200722a901b81cc00003c01d1118a943431ab803048e2f81228bdc48620f1208bd847e2f5124806400075201e050c6ac0090a086b427e1ac09e86ac2760f123282ec07000801b81cc28622900000e8288360,
0x400410d10c842c22a10908a084467c10f00185e467071f19089e420a27708209d4206273081167467217119d85bc67417319e05d467a38607d8df81f437d0568e041ac38b0948e0c24e37805612c01164b502d92d81d24b904612ec2164be086130c2900a4000827c09e5d101b828403e5b201485ec6602b21998eac6440a3,
0x42c644706611404624ae01d12e41183b41938eac64400001e00e82760a50d68d600161ab02886bc6b037a1a30abc6a81a301f8a9c26a1a50248aa426c1a70280aac26e1a90308ab42700a4000827c09e5d101b828403e5b201486c46402b21998eac6440a318f8f2065e0000a104ec7283770380918358359002841c684176,
0x455a1380d381405561370d281245521360d180fc54e1350d5814455e3540d68d6007601b052000413e04f2e880dc14201f2d900a40de31e0bd8cc05643331d58c8814631f1e40cbc3623201dd8ca47663261d80c947683271df0cac76c3281d68c8cf7631d00000f0ea413b1ca0ddc0e035a00400e45600370398d34378342,
0x44f210513b84104ea1031398408b3a3390b88cec2de33a0b98cf02ea33d0868d008263511088cf821e0030038018e3e05e1230d64286356223833089611b22785748c80f11bd0d1856214f1bc02b096008b1c1849c97610b1c584a49861481c0835897208c1be82b496a05b1bf03e896c0e91c303ec97c10c0d7002c352061,
0x413e04f2e880dc3623200518c7c7563221590ccc79032f00000f0ea413b1ca0ddc68200508482402160cb20b86048361f1004001000609c189047862c1af18701f08fc2bf241080c8f42bb03600000d61fc2c189d8b0e2792bf89d468e2ad1a587e068607301b002000a34101c82ec20e3421b087842ec00213e05402f2338,
0x48f630e1ad014435400b1578d503520610d3814034a0490d180fc54e13515484d855613715684e0362320000174035c1ac0528d640f60a40139eec63a2b219980000e21af1a301ec0e035a0d7002c3560511578d5035a3580d4818434e0500d2812434603f052000414201f2d900a407601b15384d455213615584dc55a138,
0x400200800202840da0a5028801403c00304e12b80fe2af1408c386b417506885cc1a017106785bc19c47a05e16cc50403d19b801c00c4131a8843c0065171a2084c00e03b00d851402075301e9c7c07c2b219985ec6603c8197828c63e3ab19100000e21ab2230dd869c15f1a18d5c2f034f2a58d382e60d000000f0074446,
0x41762b10f10d842c434311d05e000417512405cc48e17112305bc48a49908517402fe0a100f91ec3fc17719a0e506825b20148dd869c464078911c19803d19b80ec03624900c9d4c07a71f01f0f2065e0a318f85ec6602b21998eac64400003886ac2763550b10d806aa4990850d082be39401b85e00045d002785dc1d809e,
0x40523430398dd869c09f05113341b032d1a5892403256908400d801003b00d80e41764641a085140201431ab00f466e75301e9c7c07c13b1aa828c63e3ab1910ac86663c819780000e21ab1b011186ae0090a086b427e1ac09e86ac0001440a104e88c834106c133014432d1a5827800256908402946a603600406b4698039,
0x47280371c5004c7000141be0048ba004f2e300d8b780312dc00806c03570bb8cd06ec34e2238d6828a0100a18d5807a3373a980f4e3e03e09d8d542f63301590ccc79032f1df0cac7683271d80c940000710d5827c6b615a0a0002427e15909e85600001440a104e888e35a1aa06b41922ae02882900020a100f8ac43c45b2,
0x465e3ab19100000e23610528cd06684471ad04ec6aa1431ab051402075301e9c7c07c03d19b80000e21ab1a70d5035a021157014499a016052000413e35b050807cb640291b00d5c6ec34e1590ccc7563220518c7c79032f00001c435644619a00082f21620ba83d42e61220b884802de11f24c842891e18f2428630902109,
0x40dc0a101692e42cc4b20dc828c63e3b41938ebc64800005206946ae00104f817414202a25d859c9601b60518c7c76c3281d68c8c0000a40d18d540161a912b069c4aa1a512a068c4a61af1a306ac69c1b119000000e21ac2660d500161ad01086a424c1a709286942481a3091933402c4ae01d06bc68c1ab1a706c46403c8,
0x442c1ac00586946ae1ab1a706bc68c1a71ad868c6aa1a91ae05ec6602b21998f2065e3be1958ed064e3b0192828c63e1b11901eec63a000038829014035d000828428e09f01912f837a4b50b2828c63e3bb1948ec064a00005206a46b8001050809813e03225b06ec96a1640518c7c7663261d80c940000a40d38d6c00209f,
0x435634e0bd8cc05643331d68c8c7563220d88c800000710520d3000800500f000c1385171a2104c6a230e1a3884c00e10f001801c00c32d03f00241d871f02f85d800417507a85cc24417109005bc23e499085123c31e4850c6120421239401b8e2802638000a0df00245d0027971806c5bc01896e00401791a602780022b1,
0x495c03a0520d3007a3371e40cbc75632200001c468c01e0020010a2e3442098d44006350109801c21e003003801862016000483b0e3e05f1870d3c2ec0020bc857c2ea0d10b983402e20cf0b783388f82be23d02f06f200d1bb80a46861b52da805cb6601f25781b414035d0d6002c35235c0d38d6c34a3570d18d5435e346,
0x40f227503c09cc0e006f18f01c468c27f1989e1c6640001b00e5465817719b80200720bb01b81cc88e35a2320d042863561a1058c27635801e844c95c03a01d806c28a0103a9803875632200006b46c00a519a00200720bb01b81cc88e35a2320d042863560a2804068416309d8d60ea600e01d8ae03583541b08cd099a016,
0x45f227f1989e1c6640711a300004f427c0ba8d5002227918c89dc63013c00484fc22c14108b89d411e2730ce051402027f1989e1c6640711a30000ea414209d091c4f427c0bc05c469c00909f886c28221c09e886828a0100001d4828413a13e05e02de34c16601b000059d0f001ac1cc27c00892641f027b03009e40f4277,
0x465a34b122873c4861ce120873447e1cc2b4842006c00801c82ec8c834101d806c28a01012480642863560bd8cc00de31e0388d180007521b00de06f437e1c40e3872a03c09d0d744fc278008965c28c2770a689d44202730ce92481ec27f1989e1c6640711a3000071c06b13d09f02e635800889e45f827717d89d45f4273,
0x471e0452e583147280372e80b4414000104f828899a1bf0528cd0f0e3320388d184fe3310bd8cc00de31e1590ccc77c32b1db0ca014631f1e40cbc78632d1de8ca87663261d78c9075a32300006b46c003c1af00082e234e0b78d302f22490b98d602ea35413e87804f61df24c0398b3820703500000da34a0bb8cdc48c00c,
0x42de0a82ce081cb240472470094b1405a24300e40d40001c5004c70401d0368d28b8c03b2df00d42ee33726181309760661968d2c6ae0741a7815cad210801b00200720b723203c48b604022981288900a509d0d7407601b1248064ea600e1a2825896202a1bc8034b6a0171bd8028b6e0181bf803cb7601a1c48054b8a022,
0x46a0213003843c0060070030c4045a0090cf9c7c4121421ad0c3869a13b066112055844604380f06bc34504b0d0c36a4b101512bc0da0a0000829466809f051133437e1450081d4c01c3ad1918eac6440a318f8f2065e0000d68d8066e08f13a00442e000213d877c4ee0820b980c04fa05613c82d04e617a0bc89042ea095,
0x40783c31968ecc64c0000d68cb014213f1a8002428222c09f88ac27a22a0a280402863563a9803807a33400006b42744491a3801000a0860018270a683352098d4461c347109801c21e003003801865a239004867ce3e2090a10d042760f12328ae428a0103a980386c033700006b407a33400f00100085171a2104c6a2003,
0x406e0b8227033489a0a600000e80783491a504fc6bc005084869420e1a4085854821a153000043883241b1ae8014212223083868c00010e085043083035a006091425e247058958c28656805d00d8010039083890c18c2410cd08fc22245e08e913819a03b00d89240327530070d8066e03d19a0d2c0aa4b70130d6c1004c7,
0x427e3481bc0de86fc3881be8e2c2ec361002001410800304f0c441a432205591f40ea48e03601b000006b023964c08827c00889ec0c027903d09dc0f227503c09cc0e0414031109c14806f18f01c468c27f1989e1c6640001ab0de0716006004041c2ee360002843435410b0ab84242ac10708d000021c4301af8020072107,
0x469413f1b28d8c00071e00404346c8340108852c00071e00404346c62a629705c4004004108007000a13a107882c41a199105866085415520d032c00e006109801c00071e18b0c9801010b1b104582e00020b780a04fa0690bc84842ea0710b980ac91c0252c202f490003403500000da34a0bd8cc00de31e0388d18000752,
0x40445bb00d16dc0305b500b828000209f019130c0984b50320d5c0e85531578d246bc243063090433423f088917823a45b078113819a03d19a00ec03624900c9d4c01c0a500b133004236019b81bc63c0711a309fc6627871990ac86663be1958ec064a3c31968ef46543b31930ebc6483ad191828c63e3c8197800035a037,
0x4128313029842c6c448002c91fc06606c00001ac08e585034964c08827c008841c6c027b03009e40f427703c89d40f027303805d86c200901c10c06be213003843c0060070030c9c1b431707f1c7c0bc246006091425e5630a18e2802637c0090d6c10038900a8dfc01e37b0050de401a5c601d96e01d032c1a8131c0785c5,
0x47683271de8ca87663261d78c9075a32300006b406e14120e083c6c206c0360000b2604403580904f801124782ac90a06313d81804f207a13b81e44ea07813981c00de31e0388d184fe3313c38cc800038118c0c886ac38b0bb8d4003821104c083c12e51c042800800800506f883411c20b0cb905812010800284346c8314,
0x47120152e280886f80122dc03a07000142de01709720651a682248a20ee193836848c00c12480644860eb120844847e0c7122832007a3343a98038ac614322f05786b608026380f014000105280589980211b00cdc13e03225a81906920b822683b42f63300378c780e23461590ccc77c32b1d80c9414631f1e40cbc78632d,
0x46fc3881be8e047061761a800082e20230b780a02f21210ba81c42e602b242009091c02524000d00d40000368d282ee3501c5004cb8c03b26181306ae08a2af82c064613d18c81a80040040028418a5c17029585bc00e00600480e06580b12b402e886035f087800ce3e05e1bc8034b6a0171bd8028b6e0181bf803cb7601a,
0x404236019b827c0644b50320d2417044d07681bc63c0711a30ec064a0a318f8f2065e3b61940ac86663b41938ef46543b31930ebc6483ad1919e1c66427f1988eec6520000d680dc2821091b200082de0a80b8808c2f21210ba81c42e602b24300e490802424000d00d40000368d282f63300378c780e23460000d206f037a,
0x422423f063891419003d19a1d4c01c55b158915823835309412fc28e58503489f002227503c09dc0f227903d09cc0e027b03005d86a037900696d402e37b00516dc03037f00796ec03438900a971404437c00916e01d038000a16f00b84b90328d341124510770e0803a5be01a92ec0cc34f02b914c1de0a0000829402c4cc,
0x464e3b01928f0c65a3bd1950ecc64c3af1920eb46460a318f8f2065e0000d680dc28236102c81b000006b01212041284850318c5410a31903500080080050f9149838851d04c084003820f1b0883411c20b0cb90740a4007003084c00e00901c0cb016256805d10c06be10f0019c7c0bc31f138091801824900c890c1d6241,
0x40445bb00d16dc0305b500b90c06be0a0000843c006007003027c06432c0589c7c0bc4bb03312e40ca4b5032091801834f02b8d3411234905c0914190243075890422423f06391782bc45307791441dc44d07680f466824900c9d4c01c0a500b133004256805d0d8066e06f18f01c468c27f1989e1c6642b21998ed86503b4,
0x41523180318c441a431404a0c5c1e8486072921017e47d03a92000b248307201b000006b05e84246c858b02b162410258503489f002227b03009e40f427703c89d40f027303805d86a032706d158c28610d1b18e0803a38000a0df002435b0400e2402a37f0078dec01437900680240705be01a96f00b85b8074131c0785c5,
0x4f0e332000050827a34c1bb0de06f43811a415406fa1771b28014212090083818882e0df20a821000010e1890c4021410c0028d9000209f019028404c4b503212d80aa34905c0d286ca44d053029402c4cc0108d8066e0a318f8ec064a3b31930f2065e0000d680dc27e35004210500c4004002041800a00319b042c6c431a,
0x441e0970848148a4013b28e021483806a001001000a3640868c58216315004820c48e26b18c018c6220d218783c8628094189814c9080bf23e81d48f614424001648fe03303600000d60bd2c48204b0a0692098d444f8011109801c21e00300380184f606013c81e84ee07913a81e04e607038f817c0de31e0388d184fe331,
0x402a5c50110e000285bc02e02800020a500b133004236019b827c0dc4b90328d3411245104904f0012145008050c6ac75300700f46681411b084fc6a017b19801bc63c0711a30ac86663b01928ed064e0a318f8f2065e3bd1950ecc64c3af1920eb46463ab191000035a13a01b8d206cc0a3105007020c00510684ac422098,
0x464c3ad191800035a13a01b85d86ce0050838290212052213027883806a00004382183190850c8c00636500105bc69817101189f40d217909085d40e2173015921004858405e920006806a00001b46941771b28df00245b8074154455c4b5032113045e37701496cc03e37900696d402e37b00516dc03037f00796ec034389,
0x40ca34d0449144124007003084c00e10d1b1802407032c05895a017436019b90c06be10f0019c7c0bc246006092403224309689040ee23f0a604f0012145008050c6ac75300700f46681411b084fc6a024505715401c03481b30ef86562b219985ec66006f18f01c468c3b4193828c63e3c81978ebc6483c31968ef46543b3,
0x43b45970a30e2c04a58710109e86b049207b123c06048207985c800416f1a609f410217911f85d40fa171011962017c48401201a800006d1a50de401a5b500b8dec0145b700c0dfc01e5bb00d0e2402a5c50110e3c08a5cb0628e000285bc02e0c4c0e454f09f112805c34702a12cc05a0a0000829402c4cc010827c0dc4b9,
0x46680a500b133004236019b81bc63c0711a309fc6627871990ac86663b41938f0c65a3b31930ebc6483ad191828c63e3c8197800035a13a01b8da0146106002882803810904808342da2110b8883c25441706f946c3de52f083147c306004002000c6ca3220581578114356026130807610b1b10c9c4fe5c70098c5c3b2318,
0x400e10f001801c00c31407e8c4c0e432c0589c7c0bc246006091415c24309695401c03481b3153c27c38000a0e3c08a37f0078d1c0a837900696f00b85cb06296ec0344b301696d402e0a0000827c0dc4b90328d3411224103b88fc298451049112805c13c00484fc6a01411b095a017414500809240321431ab1d4c01c03d,
0x466278719900004f427213b09f02ee3500518828038106002883425621104c083c12e109029148027651c04290700d400200200146c810b1b10c600c63270da0c441a431707a121017e49306091f40ea48307201b000006b05f162410227c00889ec0c027903d09dc0f227503c09cc0e01761b384346c600901c10c06be213,
0x402c4cc0108d8066e03800400f466803b00d9d4c01c0371b401bc63c0711a30ac86663b0192828c63e3af19205ec66078719909fc6623c8197800035a13a1238d344f45881b30d302dc0020bc88482e62100b8823c2863563a9803807a3340bd8cc0f0e3320388d180001ad09d09f02e817613a8d8402227903d09d40f027f,
0x46ac75300700f46681751aa05ec66078719901c468c0000d684e848e27a0bb09f04ee36100001b40b206b01a0df00245b801002780020a101692c80a8346023112805c13c00484fc63414110e920405617200105c469c16f1a605e442858509889e00222751b085dc6a01751aa09f42f227713d89cc4f4145008050c6ac0a5,
0x405a3bb1948ecc64c3af192000028813a0d685080720a11b380286f40582db8120b0406825901505643331d78c9000027d0d681b413e3471b080082f22110b986742e219c0b7866c4e401113b8d842ea3540bd8cc0f0e3320388d184fe33100006b427424713d09d04f017613e0d380041711a705bc69817910985cc29a143,
0x470401d2df02347140132e300d87280372e8013c00e0062098d4486035f087800ca2e344109801c2f63300378c780e23463c38cc879032f1590ccc77c32b1db0ca0768327000027c69635b1bf1c786243151918e384fa369004850423813f06684f405c4570c4113c20e44b0230d4c25034b02a8d1c0a84bf0a392dc04c4b3,
0x47000142de00c47140132e300d82f63303c38cc80e234613f8cc477c32b1590ccc7683271d80c9400009f13e01ac6d4349187807800800400480e000633619603e063006318d02a42ec0020b780a02e60f60ba81f42e202324c039890c039247009492614624200900d400003681d8b2c1012c302cc2f214e1c00050b78031,
0x46ac75300700f466834803212d006435602613080de24104c9e1c6640711a305ec66006f18f0ac86663c31968ecc64c3be1958ec064a0000d680e413e54e09d04fc6d60020bb81802f233813d00444ee08213984cc2de0280b980ac4f217813a85dc2ea07d0b8808cb2404724700949000342c402f89080241be0048b70020,
0x46a027b03009cc0e017600105c422c16f1a609dc2ec17507b85e447a173079961c0ec493060920c1c806c00001ac6d427d1b48e3c08a3220580c501fa3130391c7c0bc37f007972c18824600616ec1864c6040091415c4b602a8d6831255e05c954028034a1af090c18c23f088917823a45b078113414c03b00d8924032143,
0x407c1ad0071c7807a1af013868c6aa1a51ab869c6b61a91ae06c46407bb18e8ac86660000521d4c6d800801b87e00720b722785748900a51a2825807a33409d00243581500a18c7027e21b0a0887027a21a0a2804007601b0000d2c4f81780b792c05607521a80d404f606013b81e44e60703c38cc80e234600009f02ee369,
0x44ee08213c82d0b6800d2c901b0b140e51bc01d44e619b24780a090e0a824188f08f80a70d7809c3463550d28d5c34e35b0d48d7070401d2df02347140132e300d8ea636c03600000d636a13f8cc47663261590ccc3623203dd8c7475a3233c38cc80e23460378c7877c32b1db0ca00000a404f8d2c4f81780b78db40161ab,
0x46580d838f80f896803225c01b897405d26101bc9980a21be0048b7002003600000d636a0bb8da44fe3313c38cc80e23460bd8cc05643331d78c900de31e1d80c9479032f1df0cac76c3281da0c9c00009f13e05e02dc1ab1a800444f627813a89dcb0c20318b810896e0c31bf07ac35400b2dd07a835a2161580d409620c2,
0x466278719901c468c17b198000070227c03685e02dc17213b09e86dc13113c0044b0805913b85344e619d24080ac2e40020ba8d502e202f13d82c84ea10023f80ccb060581bd8028b6e04825900b0624349187807800800400480e0a2e3442180d7c8263510018cd8426007087800c00e00618c035464404b18d010c6280d4,
0x42760a522581188920b7000051028414009f0d186880391b2855084c09e0850d9400010c18c84386460031ae8d748301f020d06100003160870c5001237006584286b441b09d106430400400204346c6007003043c00600038f0c586280020040dbc2f0278008962017e27504789cc33848501185c00041751aa05dc6d227f,
0x40d644b0230d1c0a84b302416d801437a01984fc22c14108b91f805e145008092403206c00001ac6d435602613080de1431ab00e001003d19a00ec0360371b88d780ce4ca0508ebc6482b21998f1865c3be19581bc63c0711a3000013e7521a589f02f01ad18b05c46e42382310adc27436800006b46be0371b8802427a02e,
0x46b61a91ae132814238000a16f006203b00d851402024900c9d4c6d806c00001ac6d41771b48f0c65a3bd1950eec6522b219985ec6603b319306c464006f18f01c468c3b41938f1865c7bb18e800014809f1a589f02f0373006090c1342470b9091439055e05c95483f223f088116c08044f0ae84e801224104c84f405c54f,
0x431055b1590d6c10035506b8d4c2504c706213041d44bf0c9972808a5c400a97082fc38e0608e2018038610312481ee48c055122836017400105c46e403800400dc6e23170ec89e86dc2770bb05cc1e658703b120c1c837f00796ec1861431ab12d80aa35e03380f46681ac00586ac6a016f1b686bc04e1a31aa86946ae1a7,
0x45643331d68c8c00009f0d680e489006d12389ec96234e0bc16206cc2781a705dc6d20000d68d3427427c12389d04f433819c09e442827710989d442427310881c468c78719900002f236d0b909180185520fc89040ee44f11804f001213f08e890c39623f13884ec12614108e09144de45f0c4958c1c455d1599164284457,
0x4b8c036087800ce3e05e1e18cb45643331df0cac760325000027c35a039036891c63231613d8c486201731b70d682161a2086869883229b20b04e48341840000c5821c31218a80246c83640858d880080040868d8c00e006087800c00071e18b0c4862032600100206cc1d52c0838c6202681bc8034a981f72da83086881b8,
0x466806c00001ac6d42430578f0c65a2b219985e46da17b1980ebc64806f18f01c468c3c61970ed064e3b61940ec064a00004f9d4835a13a13e15482e013d1b90d740043660868d8c0123641938368ac60e21ad820098e0c42e5011464409b18a075c71c0c12c901b0b0805924903d891e03024080ac6f80122dc0080714013,
0x44d254d1558d1412c4b11a70c4c16427a19c09d420010f001960c0b031707f0c604dc71f02f0dec01424600616dc0902450e492c80a85540fd0d1808c24103b88fc298451049112805c37c00916e004038200e96f811a24900c8d300ca4b803700e001003b00d80dc6e235e03393281424491a385dc6d216f1a6050c6ac03d,
0x427a3720a2804049201901c002007601b01b8dc46bc06726502842ee3690b78d3028635601e8cd04860af0bc8db42f63301e30cb800009f3a906b427427c2a904f82e033807115881b435b0400c986cc4c7062000c66c0091b2172808a31a0990c503ae38e06096281ca58402c92481ee48704a92040e217400105cc6dc311,
0x46f40330a0845c8fc02f0b80ce027e35e2a982200d80001a58dcc0d636a0a2804069006425a00c828635601c002007a33401d806cea636c01b8dc46bc067265028475e3241590ccc2f236d0378c780e23461e30cb8760325000029013e1ad09d09f069831b13d0d502e800212300302e621d122832048211211f831c280009,
0x42743471a705f870c2c52e1864cb1c27c25f04a06a418822b047028000909f8dac27a02e2a781ac8960461a38d844f834c04f000414a01626600846c03370508d9c28a0100a18d5807000801e8cd007601b3a9803806e3681590ccc7763290518c7c79032f00006b427406d19c015068c046259812089402e2db0028278009,
0x4b101791a6019497006e13b8758b081d81a4019096803213e0d302e202324200907000142de00c413c00105280589980211b00cdc1423670a2804028635601c002007a33401d806cea600e01b8da00d40000368ce05643331d78c900de31e0388d1814631f1e40cbc7683271d80c9476c3281df0cac2f236d0bd8cc00001ad,
0x462434919102ac61e01e28b8d104260072098d4400800400380180120382180d7c6580f824c03987280372e8013c00633618d02a490c0391c10074b7c08d18a02506300630bb000821e00338f8c842de02824700947140132e300d82ea07d0b980ac9000341be0048b7002013c84c44e617a2c5076c69c06625d01744ea177,
0x40464840120e000285bc01882780020a500b133004236019b82846ce145008050c6ac06a00001b467054f03580e001003d19a00ec03675300700dc6d03471a701bc63c0711a3028c63e3c81978ed064e2b21998ec064a3b61940ef86561791b685ec66000012106b42741411af00286f409f2db8120b0406825901508fc053,
0x40704301af8cb01f04980730e5006e5d0027800c66c31a054921807238200e96f811a31404a0c600c6176001043c00671f19085bc05048e0128e280265c601b05d40fa173015920006837c00916e004027909889cc2f458a0ed8d380cc4ba02e89d42ee5880bc8d300ca4b803709dc3ac5840ec0d200c84b401909f0698171,
0x46363230018d3001213d01705046bc13f1b5953c0d644b0230d1c69c09e00082846ce03800400dc6d003b00d85140201431ab1d4c01c03d19a029402c4cc0108d8066e0a318f8f2065e00012106b4274338006091419023f063892403224104c891c0e43121a48c8815630f00f145c688213003904c6a2004002001c00c009,
0x414631f1e40cbc76c3281df0cac0005520d680e4a9c3671a48c3c03c0040020c506de007003104c6a210f001945c688213003800c69800038f0c5862431b19180206bc08e084001441801c10884b021a226085855020e0a410785bc41616e004820ca4413c20f02d484c09e29504f461e09c109801c826351087800c00071e,
0x454241a0c2000062c31b08700246c836418a0dc001035e087800c6440b018d04b862607218b83f8e3e05e1230030482099124806447e11001e8cd0ea600e2af02e48b60401ab013098406f1228364aac0e1229812869c06625d017413c00105280589980211b00cdc14202a25802586880b7224029427433812182bc75a323,
0x47103471888db829a17200109d802217101789d420017505509e43b816f05389ec3aa2730ea05dc6d247f019960c0b048d060164431a47d03a96041c627d1b08dec0145b702412c80a878719901c468c1791b685ec66027f1988ebc6482b2199800035a09f1bc0e2068e3110368dac00a10b112843434c1090d2841c34841f,
0x457a176001160026016f01405cc05617503e85c404627c1b5123804a48001a121004806a00001b46d637c00916e004038000a16f006238a009971806c37900696d418409e000829402c4cc0108d8066e0a101512c012c1791b685ec66006f18f01c468c3ad191828c63e3c81978ac86663be1958ed064e3b0192800035a345,
0x42f63300378c780e23461590ccc78632d1d68c8c14631f1e40cbc77a32a1d78c9077c32b1db0ca00005520d680e448e36f00105bc05017301585dc0c617503e85c404648e01292000684840120df00245b80100e000285bc0188e280265c601b05e46da17b1980ef86562b21998ed064e3b0192800013e3180358dac1a447d,
0x4426007087800c00e00619102c063412e18b83f8e3e05e1bc8034b6a0c22ab03848a604a1a7019897405d2af02e48b60401ab013098406f1bd8028b6e048259015062236e1c48054b8a0ea260035c6a814222c024c13c00105280589980211b00cdc14202a25802586880b7224029427433812182bc68c06b2a70d9c2f236d,
0x400806d1b200082e60f60b880bc2ea0aa0b7829c2ee36924983048fe03324683008fa07513e8d840d80000358dac71e0452e5831098c0801ad0388ac40da193041863229c29705c4a421c2108007041a08e20e814821000510585b020e06228c87b482a084085832c41e12a20d84e8a3e183002001021a3630048d9000634c,
0x413c0020020c8813600909c96480d8313059123c06027a18605c800417101785d415416f05385dc6d247f019960c0b048d06011f40ea27d1b08abc60e1431ab1d4c01c03d19a0e280265c601b0dec0145b702412c80a871f08685e46da17b1980ebc6482b21998ef86567bb18e800035a09f1bc0e2068e1aa123001882c426,
0x401a38a0098e0002837c00917141d45b5061171806c5bc01896e004009e00082840544c006b92c012c3540a10d1016e1431ab1d4c01c03d19a029402c4cc0108d8066e448052916012613a19c090c15e1791b685ec66006f18f01c468c2b21998ef46543ad1918ef86563b41938ec064a0a318f8f2065e0002a906b4072361,
0x465e3bd1950ef865600012106b406e0040358d9013c3220558008008176001002453c16f01405cc05617503e85c40463181b5923804a48001a121004806a00001b46c8005042109c14841c112105c342414031041800a10908a043443210b08a843c00671f086801c52e2471b786ac36e3111b70d180d654e1b38e2402a379,
0x40b448601c964808e48e012892403223f08800f466875300715a017438a00997180764c30260d5c0e845b0200e0803a5be01a89142e855d0a0916012635506b93043280a0000829402c4cc0108d8066e09f02e92ec0cc34f02b914c09413a19c0ed064e2b219989fc66278719901c468c1791b685ec6603b6194028c63e3c8,
0x49060e423d85108fe0330388d1800034e1ab0dd86f037a1bf0e207163830368d9c01824705889042e632d01c155030c00800210c06be34c032800c69810f001801c00c4b802e0c6826432204d9c7c21e5bd00a09e802238101209d411e48501185c00041771b489e416817504a89f408827704109cc26617301805bc05058a,
0x403603d19a0d8066e753007090c15e3b41938ac866627f1989e1c6640711a305e46da17b19801bc63c3b61940ef86563bd1950ecc64c3af1920eb46463ab191028c63e3c81978000aa41ad1b58d786440ab18d02a401208324701b090c0e52098d44b260442c5815821e00313e0da4e3e05f18b83d061e0f2189814c2ec34a,
0x4072592023923804a06a00001b46ce2450ba157428238200e8e2802638900a8d541ae37f0078dec0143790068ddc0525be01a97180765c501113043285bb00d16dc0305b500b96cc03e0a0000827c0ba4c302612ec0cc35703a0d3c0ae03600400e46c223f088116c080458049914c09413a19c029402c4cc010892403203b,
0x475e3240d88c8014631f00006b0e3c008191827835c31b0520ce001824707f09042e63161af155030c00909c8d300ca41706f92e00b831a0990c881363130591c7c21e5bd00a09e8022381012160c13e275047921404647e01785c00041771b489e416817504a89f408827704109cc26617301805bc0500041b216280b4486,
0x46aa1af013843c00610d1b185bc0501730180ac86661791b685ec6603b41938ed86503c31968ecc64c3af1920eb46461b1190028c63e7bb18e800035806b0bb1c780103232478c6813c0a41ac8d64ba235300006b035c0a51b08d7862e04218980b096e02625980b435400b050000435235c0d38d6c34a3570d18d54766326,
0x45643330d88c800001ac03585d8e3c0081918e2c63436e09486b86c24c30a40ef86560000d60e2c14a364012121404638000a05c00045bc02e05d412a4b906a92180723191ae8e0803a0021b316f806a3110208c9c09a3170210c4c0584bb021931c0784b701312cc05a4b101506a80160a000086a46b81a71ad86946ae1a3,
0x46dc0020b8808c2ea07124200909000341c000506f80122de00c4b7002004f0ce063436e0d7809c14a3640b980c02de02824700942f236d0bd8cc05643331da0c9c7603253dd8c740001ac03585d8e3c0081918e2c6de04325d017413c359247009435400b0d28d5c35e0270d38d6c3463550d48d7014a3641db0ca0f7631d,
0x41a638e0df0e542fe38b1b206b86c25d11a9931832a4b904612d81d24b502d92c81404b004592b807430f00f145c688213003904c6a210f00185e46da17b19801c468c2b21998f0c65a3b41938ecc64c3b01928ebc6483ad1918eac64400038f00143580a519c0ce035e0273dd8c745643330001c7801032318d86b013c0a4,
0x409a3210b40c7c4a24c706213041d44bf0c9972808a5c400a97082fc38e0608e2018038610312481ee48c055122836010f001884c00e10d1b18f0c65a3bd1950eec6522b21998000e3c008002827c35606d0ba8d1468a06b02705d800447b1a785c467616f19d05cc67817519e8df81f437d0568e041ac37607c8de015837a,
0x448e0721208264aac0e12b18388a9e06b01c002006e05701d806c4920190001d486263461a78d680784521b9002428623309e88dc28215c09f856c27611b22987ec8bc2b622504fc00014418d8d1869e35a01e8dc011c20c00e042000a10b0aa883c2e020b12e841c3502110e210ac3ec52f08314a430a4250fa149c3e4327,
0x470401d2df02347140132e300d84ea10013d82c8b060581bd8028b6e04825900b05643331e18cb47663261de8ca84fe3311d68c8cf0e3320388d1875e3241df0cac76c3280001c7801031b002827c35631303685bc6ea00909e80b827e0cd225811889e107000051068c34a0a104e82800391ba003047e1ca12284bc4861cb,
0x42100050858cfc4221c510585b020e0622948614a321ed20a82106421681ab011069c0561a381a062204126083a84f801125883084ee0822e200544f20b42da0034b2406c1c40300b140e51bc01d44e619b24780a091824224382a08f80a701d806c28a0101248064ea603d0868d8c61e01e28b8d104260072098d4421e003,
0x4b1031b1221c780103231b801c848c00c2a784f848207722500b8278009122836448609a11f83fc27e0f02ab061cabc08a22d01d006c00801c8dd02820ef09d81288a43720a18d5807a3701ad84046960b32cb8640b0e0761c781146fe00f2e58310b760c3263013496c042193041862c18329705c0a3c12a107007041a08e,
0x469238c1480e0002831406a172059e5bc01892d00641aa00582786dc1a91ae069c6b61a51ab868c6aa1af013829467030f00f00100080031a609240327530a4801c00c4131a8843c0065171a2084c00e1791b685ec6602b21998ebc64806f18f01c468c3c01960ed064e3b019286c46407bb18e80004fa0370d608f848054e,
0x46ae1a31aa86bc04e52b0fa909c5440a519c0c3c03c4131a8843c0065171a2084c00e3ad191828c63e3be19586c46407bb18e8ac86660000d61c782183220028cb048649016385c800459513e85dc0a635915a91fc06617101195844e637b005121017e16f1ba85d468a24200616dc09006c000091c0e44b201601ac17c312,
0x40445bb00d16dc0305b500b86a80160a000086a46b81a71ad86946ae1a31aa86bc04e0711a301bc63c2b21998ed064e3bd1950ecc64c3af1920eb46461b1190028c63e7bb18e800035858818c027814837202092c40543100420280002414031027c0de106002930c09610b19f86a80162110e304243521a91ae069c6b61a5,
0x448054e2c40c6c48871e0040ca467238607d8df81f437607c8de015837a0698e542fe1ae1b097446a64be08612d81d24b205012c01164ae01d01c468c2b21998eec6523b31930ebc6483ad1918eac6440000d6167414a37403185d869448405f81b000006b05f0e000285bc02e0e2402a37f0078dec01437900692e41aa5c5,
0x413c3720d48d7034e35b0d28d5c3463550d7809c14a37418c81a883a0520840014b381e10858cfc6c010810884b020e0912b40d2ca4413c20f02d46580b618782700040040028cb06463700868d8c4920193a9852400e0062098d4486035f087800ca68335109801c77c32b0d88c80f7631d1590ccc00027d23280dc35823e,
0x4634043191012c98406f00480e06580d8266028886035f087800ce3e03e0d5002c34a16625c01b835a3680d4859434e1640d1859c97405d0d7809c14a05b25a00c82f236d0bd8cc00de31e0388d187603253dd8c745643331db0ca07683270d88c8079032f1df0cac75e32400009f406e13a04f962065804b26101bc35400b,
0x4b0805924780c090202b0b900082ee0530b8808c68e06823f80cc9080bf0b78dd42ea3452c181600d800003582f86f80122dc00807000142de00c47140132e300d86f600a2db812096402c1890d246280d42320d0428a0100a18d58ea614901e821c6860732238d3461e01e28b8d104260072098d44008004003801800634c,
0x41444c203792e80ba4b803716e00404b401905140207530a486b46d01791b685ec66006f18f01c468c2b21998ebc6481b11901eec63a3b01928f2065e3be1958ed86503b419380004fa03709d027c6523292a784f848207722500b827800911f83fc2820ed09f829848a0ae2af02288980b82a803806ac0441a401a4b2406c,
0x417044d05304f801214107704f41244500448d30102588196050c6ac37b00500f410e5b70240d0c0e64b2016111c69a3121a48c3c03c00400200240705171a210c06be4131a8800c698213003843c0060070030c6808632c06c0c501a83220259c7c07c1aa00586bc04e1a30b386942cc37c00902940b61a90b2869c2c84cc,
0x496e0262db806096602d2da805c96202a25781b4140001052823097024f0038018826351087800c0de31e0388d185643331df0cac78632d1de8ca87663261d78c9075a3231d58c8814631f1da0c9c00009e1ab1648e3c3190d58cb000417301585dc0a617101792000b247f01985bc6ea1751a281b000006b05e96140d2349,
0x4e3c003190002c35235c0d38d6c34a3570d18d5435e0270d88c80f7631d1590ccc0001ac0d502906720000368d280d60470bb8d807140130830014b8c03b084814898604b20e01a864635d0868d8c0043660858d8801208319381347120151bf803c62e0421bd802862602c1bc803462204118781fc98e03c2e28088b7601a,
0x435a0c9158853c2e233b1bb03e495c03a1be82b496a05b052009cf7631d1590ccc7603250388d187563221da0c9c2f236d0bd8cc079032f1d78c9075a3231db0ca00001af0368cd41ce06c00012600fc06b02711ec69e32c05b0c3c1384131a890c06be10f00194d066a21300381bc63c0711a305e46da0001ca0ddc2e4177,
0x40001af1a08014212052085855083829d2130a9063223e19186cc90a204247863821e0030838d0870612725d842c6f00ac258022c6f40d32590280010004003801800a3380018c8072a0fc26680582ec0020868d0042233e38f8c842de33a0ba8cf47163640b98cf07020d625c82304f210513984084ea10313b8410b3a374,
0x44f210513b84104ea103139840872a0fc1c706f87061271c083586fa0ad1bd034c6f00ac1bb03e4b3a3741c58d9035a0c9266805898c19525d842c97208c25a816c9640a0258022c95c03a052009c56214f0378c780e23460bc8db42f63301e40cbc78632d1db0ca07683271d80c9475e3241d68c8c7563223dd8c74564333,
0x40fe4ca0cb12dc04c5b300f92bc0da0a00008ac86663c61970ecc64c3ab191028c63e00001d0c3c2ee5ce04f0290640005084824021615520b86048562a7189047864c24423f06289242c803500000da3350868d000100040838d0842233e0028ce0006320087800c00e0060bb0008e3e3210b98cf02e233b0b78ce82ea33d,
0x463c03b19b8ef46543b31930ebc6483ad19180000121760d682846760193a98c8400024919d0040ea6321000051467001b3a98c8400003b19b8db014a3350001d4c6423210d60d8499a0160d78d0479032f000029466a3371b080840001ad2660c840100371b880e411035e0338d2c0aa5521b580f46861ac19c8ddc0521ab,
0x43225c601d96f806a39209a130c0984bb033173832c35703a0d3c0ae4cb033916c0804530250d7c6e213a1b401a800003600401b46940390440e2402a37f0078d2c0aa37b0050de401a5c501116ec0344b701316dc0305b500b80f46685521b589fc66278719901c468c1791b685ec6602b21998ef86563b61940f1865c06f,
0x466a03b19b8f1865c3b61940ed064e3b0192828c63e00000485d835a33c002842435210d111042c3441070d0909c54a41609c843c00632204d8c4c16471f08789e802258304f89d411e47e01785c000417301809dc10427905a05d412a48e012964808e58a02d121807227d0bd89cc3bc16f0b08e2802638200e9668324496,
0x4756322000002435633b00105bc15017101185d40e21730159218072484012120006806a00001b40ec37f00796ec18658605992d80aa27c1b98d2811003800400dc6e235e0338e0803a38000a0df00244ca05096f811a5bc01896e004009e00082846765521b580f46681791b685ec66006f18f01c468c2b21998ecc64c0a5,
0x404c5b300f8e482680a0000973864003d19a15486d627c1b491e81e430e041904c6a210f0019c7c0be17619e06b06721ab19d80ec66e06f18f01c468c2b21998ecc64c3ab191028c63e0a519a800001209e19e800413e0a205081b499a0d825701fc65a038187020c86035f2098d4421e00338f80f814631f0528cd479032f,
0x411006c00000e001006b07300dc6e239401b8d780ce5d0027932814209e19e92641f032d01c10c06be10f00189f06d271f02f85d86785521b580f46681ac19c86ac6762b21998ecc64c06f18f01c468c03b19b8f2065e3c6197029466a0000048c802f635f1b8966832403600401a800003904401b428834b02a8ddc0524b7,
0x406e3711c904d06bc0671ab01307000141be0048b9c2d0265028498406f2de00c4b700200a18d5807a33411f89b048226d1228720aa436b0a28ce0ea63211248ce82f236d0bd8cc00de31e0388d185643331d98c9814a33501d8cdc78c32e1df0cac7683271d80c940001ad04f8cbc01e37e03b16ec18658605992d80aa34a,
0x47663261d78c9075a3231d58c8814631f0528cd4ea632100006b46763651a287dc68e34e2248d1c27604022d02e42820eb09f8318abe09a2a6871c48400c12385c862e0f40bb00082e20230ba81c42e60f30b7858490802424000d090620224b06440d400003681d86fe00f2dd830cb0c0b325b01544f83731a50220070008,
0x48b604022c024c8a604a1af8dc427436801b00200720881c480546aa0d71bf803c6960551bd80286f200d1bb80a4b8a0222608650b7601a25b8098b6e0182da805cb6601f050000413e32f0a18d58aa436b01e8cd001232013f8cc4f0e3320388d182f236d0bd8cc00de31e1590ccc77c32b1db0ca078c32e01d8cdc77a32a,
0x421e0030038018634132191026c6260b238f843c4f40112c1827c4ea08f23f00bc2e00020bb8da44ee08213c82d02e60300ba82544fa17b13987782de1612c9011cb1405a247009490c0392cd064892c19103500000da3671c5004c70401d2e300ecb7c0351c904d098604c25d8198b9c1961ab81d0aba1411a7815c996067,
0x463a3060528cd4f7631d0d50cb80002af19e8c14f7631d0d50cb80002ad19e0c10f7631d0d50cb80002ab19c8c0cf7631d0d50cb80002a719a00f835432e0001c7c65e3390528cd435a33b00006a865c18529407146422721080cfc48c1150850d6883218218a8d2461e01e0020010a2e3442098d4400634c0868d8c426007,
0x464010d1a0043c67c21319f86a865c3be1958aac6722a719a06b46762ad19e0abc67a0a318f829466a3c31968ecc64c3af1920eb46462b2199800013c2b101b890c6863441098cfc0005171a10d4421e33e000104c6823630048c80e3e32f000043468000738f8cbc00021319f800ce3e32f000043c67c00638f8cbc000007,
0x465c3b31930ebc6483ad191800014251d1918d1011c1080028830038107052082c2dc42604f14a827a21104c083c12e322025947010a4c201d8c506a45c70f616e43d23570450d241c055f04d154425a37b00516dc0300021b30c440824b10150c4c0584b3016842c6c431702112dc04c327026931c0780a00009c7c65e009,
0x45643331df0cac35432e0d68cec7563221d78c907663261de8ca875a3230378c780000a10bb09f006e2421910d1c11c1080028830038107052082c2dc42604f14a827a0021b30c440824b10150c4c0584b3016842c6c431702112dc04c327026931c07820f04b884413071f197802464010d1a0043c67c21319f8f0c65a1aa,
0x44f609b13b82084e61330b980c02de0282af02288b40742c9011c91c0251ab07b07140132e300ec98604b03500000da34a1bc8034b6a0171c48054b8a0221bf803cb7601a1bd8028b6e0180a18d5807a0872238d3461e07f25781b46861e32d9807c5601501248ce8ea63210bc8db428a33813f8cc4f0e3320388d182f6330,
0x401e5bb00d0dec0145b700c02800021791b685ec6602b21998ed86500a519a86b46761aa197002464071f197843c67c10d1a001c468c0a318f8ebc6483b31930ef46543ad19181bc63c3c3196800013c17613e0c8c66200c12081dc48a31709e00244f00110a0845c4ea08f0b800082ea35412382c047e0ff09f83c0276040,
0x46483b31930ef46543ad19181bc63c3ab191000013c17613e0cc815016e00112180721731ac0e0803a27b0ed16f806a17507a85c43645881b912ec08648f1ac8c646ba31b1b70e3c08a5cb06280086cc31102092c405431301612cc05a31702112dc04c327026931c07806a00001b469437900696d402e38900a971404437f,
0x408e48e0128e280265c601d930c096323198850c6ac03d0438d1c3ce3450f20d0c3c62b00a816cc03e4471a68c3c0fe4af03681a800006d1a50de401a5b500b8e2402a5c50110dfc01e5bb00d0dec0145b700c028000203b19b851467075319085e46da17b1980ac86663be19586a865c1ad19d81c468c0a318f829466a3af,
0x40e23461d78c907663261de8ca875a3230378c7878632d0048c80e3e32f1d58c8800009e0bb0c8806e34303b890001813c00489141b2141077955830e45202b9d4c64224919d051467000001b80f027413e0a108f84842461a78cc468e2431a180d80100391b284fc22c14108b85c00041751aa09ec13617301805bc050592,
0x461e07f25781b4004366188810496202a18980b096602d0858d8862e04225b809864e04d26380f06ac04413e0cc8b2404703500000da34a1bc8034b6a0171c48054b8a0221bf803cb7601a1bd8028b6e0181c5004cb8c03b050000498604b0a28ce014a3350d68cec21a3400878cf835432e1db0ca05643330518c7c77c32b,
0x46663b31930ef46543ad19181bc63c3c3196800014217613e923c48403c01c891847c13d1a380242820ee09e82488a00891a60204b1037218c81a883a052084001420e09120f02d463404325d00d4b7e01d1c18168b160561a78cc448e0b0121826847e0ff0a188d427e0f009d810007a0872af02288b40741a181cc88e34d,
0x414217613e923c48403c01c84f828024611f0d2c1ee4930a305d000459608085c405e35a07111fc13e56209796080d02440060d1808c24103b912805c38f022972c18a06a00001b469437900696d402e38900a971404437f00796ec03437b00516dc03016f01405cc0601791b685ec66024919d1d4c6420711a30ebc6482b2,
0x40584b3016842c6c431702112dc04c327026931c07806a00001b469437900696d402e38900a971404437f00796ec03437b00516dc03016f01405cc0601431ab09246742b21998ed86501791b685ec6601aa197043468010f19f1c7c65e14519c1d4c6420711a30ebc6483b31930ef46543ad19181bc63c3c31968024640000,
0x40d61751a6002427a14c09d84402863560a28ce0ea632100000f027c14011f8d1c01824506c8904132556070953c0d634e02b0d1c0d058a02d160c13e38200e91f805e5be01a85c00044bb02185d415431b05a923458c41f04896403ba1060028d5028410908a116012645302504e801213d1a380086cc31102092c4054313,
0x4b7a0142dc80487060391c080906fa034243825490a07d24081c46f600a2db8060004366188810496202a18980b096602d18b810896e026193813498e03c050000421e33e0d50cb876c3281da0c9c5563391538cd035a33b1568cf055e33d1590ccc14631f0528cd478632d1d98c980123201d78c9075a32338f8cbc00009e,
0x4b1405a03500000da34a1bc8034b6a0171c48054b8a0221bf803cb7601a1bd8028b6e0181c10074b7c03525d810c2863560a28ce0ea63210d50cb876c3281590ccc0e23461d78c907663261de8ca875a3230378c780000a10bb09f491e31a12100f007213c09f050069c33618d010c6300d525d00d497005c18a0d48b7e01d,
0x448a0ae2a8050047e111226829827c34e0a08d2c48209909e80b8a9e06b22581180700081248ce8ea632101d8cdc0000a10bb09f491e0361a30c6862834912100f069e0fd1230030aa0140122832047e0c722683b449233a3a98c840003141a4890807803912005046960e12ab84b88a604a1230d2c27400911f8d1c69c056,
0x423613f188114c3f644a09f80f069e31301612cc05a34e02b16280b406a00001b469437900696d402e38900a971404437f00796ec03437b00516dc03038200e96f806a4bb02185146701aa1970ed86502b219981c468c3af1920ecc64c3bd1950eb464606f18f000014217613e923c06c34618d0c506922421a5803048e0fd,
0x454e3340d68cec55a33c1578cf442633f0048c80e3e32f0868d0021e33e0d50cb87683270bc8db42f63301df0cac0e23460518c7c14a3351d78c907663261de8ca875a3230378c7878632d00002782ec3221a7802427e15b09e8c3c27630e22504fc28a3380000d1828014211f090007a34e00484f446414311705042b813b,
0x48fc02f0b8000806e3431ab01102e60300b780a0b2404724700947140132e300ec98604b0010d9862204125880a862602c25980b421636218b810896e026193813498e03c13e0cc82ea34c03500000da34a1bc8034b6a0171c48054b8a0221bf803cb7601a1bd8028b6e018050000428a3383a98c840763371590ccc556339,
0x466400909d810027a02e22d02e489604609f831807000801e8d3848209911f899c28620f0a083acabe09a2a789a8a9a1c71210d2c6900692c202f46f80122dc0d4862a08528e825c41c01c18d82d44160a320f824420c005108870841a12b0848148a4013b20e01a86300d525c0170b7a0141a381a07020242c1827c90a023,
0x402e37b00516dc03037f00796ec03438900a97140440021b30c440824b10150c4c0584b30168c5c0844b70130c9c09a4c701e02800021791b685ec6602b21998aac6722a719a06b46762ad19e0abc67a3b619406a865c0a519a802464071f19781bc63c0711a3028c63e3c31968ecc64c3af1920eb46463bd195000013c176,
0x46883461ad050807234a0af117c3121401b285146700001a20d186b414209f00e468800801c822006e0e02a902bcaa212d01d8cdc00034a01e0d2448634300105cc05616f054120006848601c8df002438200e96e06a45be01a85c436431504292ec08648f1ac947468831b1b70c8869e1751a601a800006d1a50de401a5b5,
0x403438f022972c18a4471a68c3c0fe4af036828000227c1b485d866471f19786a865c0a519a86b467614519c00ec66e75319081bc63c0711a30ac86663b6194028c63e3ab1910f0c65a3b31930ebc6483ad191800013c31a1a580304860c6120866849233a3a98c8400003c11f091048c13f1a2033427c344227841c00034a,
0x466213c00484fc68824709709141b223f0e505041de13b025155830e45202b80d80100391a5050c6ac03d0438d380ac35b0808d1c0d03450980d2c1663430ba96281ca5970c8160c0b0581071961c0ec57f0fe81b000006b01c8e0803a5be01a921c1524bb0218ddc0525b300f8de401a5b500b8dec0145b700c0dfc01e5bb,
0x402e4b101516cc03e4af036828000224919d00ec66e7531908ac86662ab19c8a9c6681ad19d8ab46782af19e829466a06f18f01c468c21319f9c7c65e009190043468010f19f0ef86561aa1970f0c65a3b31930ebc6483ad1918eac6440a318f800013c32c1960c606e459302216241023570450d3411255f04d1144124242,
0x400020e00e0c640d406b012883411c41d0290e280261080029718076211096082c386107048923c1564c3025948827841e05a8c8c6bc31a1a589f06d2176199042c6c40021b3111c69a38f0228c9c09a37f0078c5c08437b0050c4c0583790068c440823770148c3c0fe5cb062931c0785bb00d12dc04c5b700c12cc05a5b5,
0x4b703220190ec064a09e196000096831f00608fc1fe2410b9891c1fa24505715781145540c315401c02431a180d801034803480e469458402c850c6ac37c00900f410e48104a16e06a43560220d6c2023470340d1426034b0598d0c2ea3150428d30102592036165c32058302c16041c658703b15fc3fa51d04b96206e406c,
0x41aa1aa19712e064a00018c0c880242b219996e06440001be0c7c1a81aa19712d063e00018a0cac06c3be19582786580002e30cc40de3be19582786580002610ca011a3b619402786580002df0cb40ba3b6194027865800025d0c9c0623b419382786580002de0c980dc3b4193827865800025c0c940403b01928278658000,
0x465a004191000062433100f145c6844131a080106440001878c7400800718e8024640003198800000832219b0c5065631a193043c67c31819100000063310098ac86665c6198800071432802586a865c4c2194000064432d00e8ac86665be196800070432702186a865c4ba193800063432600a0ac86665bc1930000700325,
0x420c005085845421211409d002428211209e81dc2863561098cfce3e32f0020c8801232018d0c9862832b0868d0021e33e0a28ce0ea632100000f027c2461208c900142b219996dc6640001bd8c7409009e1960ebc6484b218e8000b6e33201606a865c312198800096431d1a49c7c65e0091900c6864c30f18e8c50656322,
0x400027c19580000d605a036838cb160562c004c069e0e11a202dc07000801b8cacaae0d92ae05d00de31e0388d1870432701d8cdc00003c12291248a44591bc0e204fa33200001b431a06b02d16403ba58b02b0d5028234f02b81bc63c0711a30e0864e0002ae91488b238813e80dc65601c1078c5041a313105828c422348,
0x40823200fa0c401084240d410500c4106002842c22a10908a1160126453025112014a1431ab09f06562b21998ef465409e1960eb46461aa197001064410d1a0043c67c71f1979d4c64200001e091848a13b19a0dd40d80000b70d400d636a1890cc435432e04f0cb000832218d0c9801232038f8cbc0de31e0388d182f236d,
0x468c0002c18c9000006b05f01b40b058904096080d034d0fd0d1808c451049112805c03800404f001203719484ec668141064155439224400609046481431ab01bc63c0711a30e0064a37b18e89f065603b19b851467009e1961d4c64224919d000007813e12108f848c3231990e2402a37900697141d45b506113002d04b0,
0x40ac35703a0d3c0ae45b020114c09413a19485e46da17b1980c486621aa19702786580041910c6864c0091901c7c65e38a1940dec63a06f18f01c468c38219389f065600001b8c900d027c195960c6480001a38c940a647f04f85d86de06a00001b40b03121988dec63a00919006b467671f1978c8865a38a19401bc63c071,
0x406017702985c405e16f1ba92380d847f01985d468a06c00001ac08e1791b685ec66031219886a865c09e196001064431a193002464071f1978e2865037b18e81bc63c0711a30000b243291a3850418e753190800007813e11f8c9c00417301805dc0a617101785bc6ea48e03611fc0661751a281b000006b02d164c08858b,
0x465e37b18e81bc63c0711a30000b0832319188fc64e247039153c0d6038004090c65203719200ec66e3471928c4866200001e04f865404009d00248b40b909f83182820eb2af826828635609e80b889604601c002028a3381ab0ca0ea632101b8c900763371a38c9400003c1218ca408827c19596486520001ab0ca0004173,
0x4688245057091c0e45500a0153c0d623f088913414c03800404f86543121988d2063a3471929d4c64203b19b80dc64800001e0c780d227c19596106460001a40c7405617200105dc0a617101792000b216f1ba91fc0661751a281b000006b05e85e46da17b1980c4866237c18f86a865c09e196001064431a193002464071f,
0x802428a3380a18c8827e32009e8c7427631e0a08c8400031f11b0c8865a45b18f800028632211a116c63e00009e8c742b844a18e80002823210ad912863a00009f8c8023644a18e800027631e15a0d5865003c18f00008b631f09f8d1c64a03c18f000089431d]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 5 1) (rowVec 5 5) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 6 5) (rowVec 6 7) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [1, 2], Gate.mk GateOp.or [3, 4], Gate.mk GateOp.and [0, 7], Gate.mk GateOp.or [5, 7], Gate.mk GateOp.or [0, 9], Gate.mk GateOp.or [6, 8], Gate.mk GateOp.and [10, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_75581__k7

theorem PEqualNP.Outside.V_meta_75581__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600263721314944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600263721314944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75581__k7.upper, PEqualNP.Outside.V_meta_75581__k7.lower_0⟩
