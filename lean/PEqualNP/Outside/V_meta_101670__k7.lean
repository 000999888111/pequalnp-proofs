import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101670__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282366914995384151443176864564117504 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18446719887687598080 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4286613632 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (63656 : ℕ).testBit (tableIndex x)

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
0x4000000000000000000000000000e8000000000000000000000001280e2070800000000007000000000000000000000000000000000000000001cc0000df000000000000003900000000de06e800000000000003701b60da000000000007100000000000d906c00bc0000d706b008005c070004804c0200040038008002006,
0x4000000000039c000000000010c1cc0e507200000000000000000000000000000000000000001e000000004e000013609a01882640000000000000084000000000000000002080c00ee098000000000000000001d80000000000000000000000008400000007181d412e09604a800000000000000000000000000000000000,
0x400001907603ac000000000000000002200000000000a1000000000000000a00000000000000280000000075002c13e04702301140f6000000000000000000000000000e900002780f409d03c800000000000000000000000000000000000000000006400000000001d0000000000000000000000000000440000000000000,
0x400000007880001e00000000000000000000000000000000000540000000000000000000000000014a000000000000000000000001de0a4000028c00000000000000000000000000000000000000000000000000cc0000000000000000000077000000001100000001da000000000000002300000001440000000000000000,
0x40000aa0000000000000000000000000000000001f800000000001f600007d0000000000054800000000005403e400000000000000000f8000000000000000003dc0000f607a83d000000000000001e6000000000000000000003c80000a705300000000000000000000000000000000000000000000000000000000048000,
0x400000005802bc0fc10a057000000007d0848000210000000000020e0ad01281f000000000004180000000000414000000056041000000000000000000ab0000000000000000000020610208084000000000000000000000000000000000000000000000ff07f000000000000000000000fd00000000000000000000000000,
0x40000260000000000000000000000000000000000000000000000000048000043800000008680000000000000000000000000000000000000004300000000000000000000000000000000000002c80000000000000000000085800000000000000000000000000000000000000000000000000000000000000000000162000,
0x40000000000000000000000009c0000000000450000000000000000000000000000000000000000000049000000000000000000000000000000038000000000000022600000000580000000000000224000000000000000a0000000222110000000000001a0000000000000000043c000000009000000000000000000000b3,
0x4000000000047816a0000000474096000000000000004a006047000000000000000520000000000000000000000000000000002d002e00008d846823211808b8000000000000000000000000000000000000140000000000000000022c0000000000000000000000000000000000d00000000000000000000000000022a000,
0x40000830000000252128000000000000009380000000000000000000000000000000000005c0000000000000000000000000000000000000000000000082000000024c125000000000000000000002480000000000246081000048800000005b848400000000002d800000000000000000000400480000000000000023e07f,
0x417600000004c406a02c00000000000000980214000000000000000000000002e8056000097800000002a0260000172000000000025c000000000000012d00000000000000000000258000000000000000000000000000000000000000000000000000000000004ac00000000004a810800000000000000000000000000000,
0x4000000028800000000000000002780000000000000000000000027608709d0000000000000000000000000004e400000000004e0000000000014000000009b800000000000000000000000000000000000000000026c0bd09a8000000134000000026600009902f009e01b000000000000004301380000000000134000000,
0x4000000000000007205a02c800000000000000000b0000000000001a057000000000000002b01540a800000000000000000000074070037000000000001c029800006c0890a000000000000000000000000000000000000005f000000000009f84f80a400004400000000000000000000000000000000000000004f4000000,
0x40000000000000000000000000000008b000000000005f02f051800000000000000000000000000000000000000028a05d02e000000000000000000001440600000000000000050c00000000f816c00000000000000000000000000000000000000000000000000002840bf04500000001410000000074000000000003c02d,
0x400014d000000000014c00000000000000a5800000000000003140000000000000000000000000029400000000000000000620000000000000030c00000000001a011a000000019c0cc0c200000000ca0c100000000c803b03181880c214900000000000000000000000000046000000014800000000000600a38000000000,
0x40001610b0033c2be15e048824011e15d01f00f42b806e067056c000000000000000015a06683301960000ac83282b00c9064055c0da1560028000000155036031c07815400000000d61530a90544000000035006001008e00000000d2150000053c0000000000538000000000000000000000000000000c60000000000000,
0x40000930000000000000000000000000000005cc00000000005c800017100000000000000b805bc0000000b705b400016c06981bc00016b000000000000000000001a4092007800c000000000000000000000000001a20d00b505a42d0000000000000000000000002ce1660b280002c816300005880000000000000000000,
0x8354080000000000000000000000000000000000000000000000000000000000000000000d401f80000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42e800f09a811826616b098834825e06e1c3006c0d800103480780ce00c22f044c8aa1100fe01bc27206c100855826e0040ff855458808c167831027603b1018318bbe06a035814857e03a25f018097606112d002c00c0682bd01ac97a062146012c070069260819c96a064259818c97206625b81940005ad0fb07e03f4173,
0x40c64b903312dc0ca0002d687d82e600f09981142620d209781b870c01b03600040d2038033803026a16622b04448aa10f0fd05cc27206c09b801058808c163830827603b2ef81a80d605215f80e897c06025d81844b400b00301a0af406b25e818851804b01c01a498206725a819096606325c819896e06500016b43ec1f8,
0x40d857a03580e00d24b703292e40cc4b303192d40c84c10338000b5a17400784c408812f0370e1803606c000819c03a06902a84d42ca1330b1916422445208707e02e813903604dc0082c30608b2018613b01d977c0d406b0290afc0744be03012ec0c225a00580180d057a03592f40c428c02580e00d24c103392d40c84b3,
0x42ee00025f05e02a85ad0ba0000bbe1770a916b42e80000e785d82a25ad0ba000020e1750a816b42e800001c85cc03638703d01b000212e007819c0bc06900e04d42c81330b104c42c246708a91401641f60b984ec0765df03501ac0a42d60628b041802bf01d12f80c04bb03089680164bd03104dc0080060340a30096139,
0x42f000016986142944be0bc00005a218406212f82f0000167860c2924be0bc000059618206192f82f000016406041844be0bc000058e18004612f82f000016205fc1824be0bc000058617e06012f82f000016085f40744be0bc000057e17c063177c2ee00010185ec0765df0bb800027617a0a9977c2ee00003585e429e5df,
0x400a11c068832819e0c906683208060fd1f603d81a600700009704dc57a00309cc32618b0090664204197080865420019307f80003344080c5000c20a0e208181d020209607f82541fa09408385d400025a1aa85e029c4be0bc00005b81890a692f82f000016d062018a4be0bc00005ac1870a612f82f000016a06182964be,
0x452619221c863800c0cf04983341220cb0070cd8104008002801416c00303f83441983f20540fc41f00d300380004c426e2bd00183242610ca065c31a006066837c19600e19a0498010005001848800a11e068832c19e1581fa83e47dc0f7069801c00025e13615e800c192132865431808219b83800100050650018006129,
0x42b45ad0ba041c2ea00001d071431e00606881c819e0d1066824419600e197020401000500282dc00607f1fd02a47e20a70cc004832e18d0ca86304c80ae13002b03980080e382b43960240e481ec84c04e21100d006800001b84f838a10c069801c3360170e785d80721730000aa04bc26213309a84d826e2bd0018074297,
0x451e01122880704ba0131c480dc4be0211c581504c60221c781644ce0321c982f84d60a31cb81684da0a41cc82fc4de0141cd8170af60040e2863c5ac1870e785d807217316986145a2184167860c596182163860058617e16085f400006910084dc55027700300e852e29307e86400061050ae840c2b81010ad83fc19a0fd,
0x408435b02000e42e600014e00e85261030c9000006e04d01a80ac6b80411ad80bc0721730000a50074293080864400003500d00dc10835f0180d600ea0390b9800052003a14b83fc31c18b0c906384e402321c011c73c08a0e600208ce0270e382b43960240e481ec54a050213013884403401a000006e02a1b680c46ac020,
0x406800022a802406e02a14986406da0311ad025c6ac02014780448a201c12e804c712037137805073605c069801caf6004082864c5ac18716205fc072173169861458217d00001a440213715409dc00c03a14b83f43280080e6858039615f0e4833838e15e0e2863c39e1762d685d000003a082864c00003702780d4056364,
0x400c03a14b86540101cd023872c0fa439028909809c03400000dc09a1c901e871c07837003c8d700821c50c7873c2ec0390b996b42e800014a0aa04ee03a14b8404320005001820c00a04a004803867607319200b832618b06500184e402306880fc19e03e066824873c08a0e684188ce02713000608461301528140718057,
0x40680000e6002006e04f0e5824039208f0e382386e009d1b2010838a18f01c85cc39e1762d685d000029c15409dc0741030c8000006e04f01a80686c80421af826820400308086401fa19407f8638522019229815452a01522b80e053a02622f807820a19301c85cc20e175167860c58e18016185f800006910084dc550277,
0x4392109152814085e13821382ec6da0311b303986bc09814f84508c214312e804c712037137805073605c069801c3360172bd80104c80101c800e48b200d16b061c39e17616406045a618516085f45a218400001a4402137003071020829601a83f432c00308083941fe0e407e838c20e17500004102043650ca0144870047,
0x430a2cb0c100000d220109b8aa04ee00601d00d43300080e6811c3960b10e482c087205121884e48521340e381b46e009c1b4010c6c00770e2863c39e1762d685d00002981500aa04ee03a01a83fc32e0120c9862c3321720cb85c432a170139008c1940061cf022838c00806880fc19e03e06682488ce0270e5842839a0af,
0x43062da0c401ac2f22bf0be0b1c3002c30bf0b042fa0002350e18270195004072c21a1cd05790e40a242705d872407a1c701e0dc00f235e04c84000060ff0cb83f432c299024116c2822a1019918c2881c50c784143262640080e400724590068a5c32a1030c80a7404c45f00f073c2ec5ad0ba041c2ea2cf0c18b203022d3,
0x405403600000d43301030c8041432603b0148d542f000700589d814a25b0050aa416629d0130a5402a29100c8a3c02228d01284d801e200001113c06a45100e114c0aa45701c117c03c3a20a384bc13e38901b84c414038b02a04cc14238f02c84d414439702d01a000206d00d819c0be1070ba80e42e613b0bd16b42e82cf,
0x400003509b0d943281050c9841c2ea0390b9800055029d01d0a582041960b684e00045ad0ba00000da2000ca81bc4020d00ff833c2701950fb82c88a201c03400040da01b0fc845c3f61180fe84640ce05f10185ecbbe17716085f40d617915f85f05b418800011a870c19000184040820ff03a83f404035d0268d64108357,
0x45b418803585e457e17c00011a830c00001b84ec06a12d1b5039c6aa07408106585460ef14b83b407616f14e03b85180e91c8850072c1421ce85145520b310006540d8001034822070c190033817c07217316d06200d617915f85f05a8186167860c59018100011a827219700183fc13810104c83f413037109e8d7c262036,
0x42f41f70c48b683102bf0be000027006d0c504588d418600007dc312006068835819e0d5066807c19602d19100a000400500284b081018a0cd805c1a600700384ac4f20f200485b8af600413b82984b409e09b003c2721971d2852074608b03600040d208809a8118266045098811025e07a1c306400ce05f09d85e85b8189,
0x40620fc0018db027810101e03fc0da43508584143261070ba96b42e800015280e82040370e3865417041c05500d80001cc00400d40561cb048072411e1c70470d6c0801c50c780e42e61cf0bb16b42e800012d8a4c51803a08186402341fe0b609dc14c13600784d408c13302284c408812f0370e8c11638600d91a830c13b,
0x41a025e13709703300050028128006028004803864802e19180b400025b00309703240cb0cb812800800512e804c0120b500180a0712036194036464802e19180b48a0011065001851c02a06880fc19e03e06682486ac02000382341a60072bd80104c00181c6015858217d16205fc00020109b819c4b610401b87301fa196,
0x452c00d22c00744e40231cf017420a193169861458617e16b061c59018116205fc00020109b819c4b603a01b87301fe197002802416a00503f000c05032806d0c980e032300f80004b6006130897819a18b00280140fc00905a000c0503260380c941ae32300f833000c0cb0cb864c316007046834c00e00012d95e84e60ce,
0x4b5a17408385d458817f16b061c00020109b819c4b628c01d00dc3160120cc83d432e0f40ca83cc7d411b0c9831c008005004847400602819200b864602d065001819a18b12e06604de01412f808473605b1c5814c8c40332290064540086068835019e0d314806386d004300382341a60070cd805caf60041300060718056,
0x40563700438d7803403400000dc3161030c804143262a800b0a480124540060a5801a45800e841c2ea0390b98b203022c40bf91a830c00010084dc0ce25b14600e832a0240e500208440ba0e480f46b602f080000c1fe19707e865838e1950e682a883a0b8152009c8cc05e0e2863c20a193081864052400922a003039e176,
0x427010407f00ec320003082826c20607408082581fe09507e82506be1331aa00a4074195146809452c00d132004089e13f22c007472002c12d02780cc00109b003c0d208809a8118266045098811025e07a10000080da18a08385d457e17c16406040d617909d85e8b5a17400004e070e18b001840405e0fd03c03fc06035a,
0x40d617900004e026c19500784bc1e013107604d41d61330750e780ba3900160e300ac13b0bd0b5830e2c80c08b102fe00009c04d80ce194000819c01806900f115401245e0130a4c09829c09b8d6812e3650ca03f000610304e84040f237105e8aa002c20000101b431406b0bc8b102fe2cf0c1841c2ea46a0c316b42e8000,
0x44be0211c581504c60221c781644ce0321c982f84d60a31cb81684da0a41cc82fc4de0141cd817026c19516986145a2184167860c596182163860058617e00004e00d226513086482f400f09a82882660a1098828025e09f1cb816871e0591c5815071203703400040ce194036862827617a167860c58e18016185f858217d,
0x46da0311ab00800721730000a380742a507e86300920080638c8c05a0ca00303441940cf064833419025b0050e1c3160d300395ec0081360ca80002701930c200181a2072067834419a091065803865c081004001400a0b700181fc7f40a91f8829c3300120cb863432a18c003802c4b600a1c3862c1a60070cd805caf6004,
0x44b600a09b065470e18b0e785d859018116205fcb5a17415f85f058e18000004e00d2035080865800003504380dc05437103c0d580400390b9800055228e01d03f43280080e682b03960240e481ec84403401a000006e0840e381b46b00750e2863c39e17601c85ccb5a1740000a4007426014983fc31a00001a814006e02a,
0x432a3870c58a3c02245100e0aa002c2000010b203022c40bf841c2ea46a0c316b42e82c10be8afc2f82cf0c1800027006907f00d432e0080e682b839607d213013852c00d22c00e472201013285e84c00181c6015c8aa009149864439203d0e380f032618414a80548ae0380e2863c076029146809489e03510000086aa178,
0x40141360ca8e1c31628f00891440382a800b08000041070ba80e42e646a0c316b42e82c10be8afc2f82cf0c18b1c30000009c01a41fc1920bd099002026000c0e4007238c02b916401a4550048a5c0342930c90d7c134102001840432c1930c20a7404c45f00f04143260fd0ca00ec05228d012913c06a3550bc096c014136,
0x472003922c803452e18e07f0648076029148806451a025229815489e03510000086aa17812d802826c1951c3862c32618416205fc59018116185f857e17c2d685d0000138034860c006101020840c08435d0268d9409e03600000d432e29500a915c07029d013117c03c1050c983f432803b0148a3404a44f01a8d542f025b,
0x46520db003802c4b600a1c3862c4c00181c601580cc001034860c0da18a09b065458817f03585e4000138131002019e17a002800c1060050250cec0e6324017001c01625b0050e1c3162720118e780ba06600081a430606d0c504d832a2d60c381ac2f200009c09700100cb0bc00248a8057149863471a01813085e84c8010,
0x407604c1ad01d852400922a00306d004310000080cc001034860c0da18a09b06540d61791698614b5a17416205fc072173164060459618200004e01fe26212e03302f40120cc856432e0cc0ca832c1a000606785e8196178069801c3360172bd801026c1950c9861000013813109701980080be001400a120001847c6540dc,
0x464c070191807c00e00b12d802870e18b132004072002c03300040d2183036862826c19516406040d617900004e04bc0cd0c680181a2072067824c19600e197020466c08200405f01a60072bd801032618413380c872608922d01205300bc1b001dc4de0141cd816c8c4033150021806c00001a80686be03014b00348b001d,
0x43921070e2833438e06d0e581f484c13201b000006a01a1af80c019a18d12f8084716053229006452018e01d81306b407614900248a800c14b00348b001d10000080cc001034860c0da18a09b065458217d0e785d80d617916185f8b5a174164060458817f01c85cc00013807f9090324005001820000a07e004812465a071,
0x401625b0050e1c3160d3003866c02e57b002064c30829200491500182640080e40058296006916003a20000109c804639e02e81980020690c181b43141360ca8b1c3002d30c28b2c3042c30bf00e42e62d60c381ac2f25ad0ba0b203022c40bf80002700ff0bd004451c0b922880d883c0ab1c4004c4b817a13181f0398008,
0x41f819507f0fdc24a3ff0941008254004002800c1060090070cec0e60ca00303441a80cf06987342102630110e3c0b045600a8a5010a4240c9033431a26f00a099c06439b02d8e4c11225f010918806645a0240e2c0a62a00430a6017845200c80d80002900c700d403410504d80ec0983680218d800ee35f0180d680ec007,
0x420819007f85e80001380e600ec32417812e804c01200e1c480d819400622800441a203f06780f851c18c07e000c20203d01d864020a0ce081823c1a60072bd801026c1950c9861054802723301780cc001034860c0da18a10000081fe17a16085f420e1752d685d05ac18703585e4000138066073039218e009065c1f6199,
0x412042301207280101c70cb8a4801245400601980020690c181b431420000103fc2f41c50c7841432603b0c900e42e61070ba96b42e81cf0bb0b102fe06b0bc80002701cc0e403f0330003081823820203c08385d4b5a17400003f82080fc0e3865c00003709d00d4068430058908c0480390b9800052603a150072c32c16a,
0x426c1950c9861000013806609884b817800989702f00090070e2406c0ca00311400220d101f833c07c28e0c603f03301050c980ec3241c90c7034c00e57b00204d832a1930c20a9004e46602f01980020690c181b43142000010b042fa5ad0ba0b5830e06b0bc80002700cc0e6065c17435b01780d800010000180d4068103,
0x41fe17a16d06200d61792350618b5a17400004e0076187001840c0801010178d6805603400003f43281050c98aa002c292004915001806600081a430606d0c508000040ff0bd041c2ea0390b996b42e82c40bf81ac2f246a0c3000027028e01b00e82f800606783601a20dd06580386480b4195048401017c069801caf6004,
0x430e2c70c000e42e62c10be81ac2f25ad0ba00002700cc0be005452808522b816084807c1c700884c417812e82ac83e0b901b05f040000209b06540cc001034860c0da18a01d861c39819716386000d61792d685d00001380660a383180e808206406e20bd154005840000213b029474414603300040d2183036862826c195,
0x466c0e106605f026c19501d861c52400922a00300cc001034860c0da18a100000839e1762d685d058817f03585e45a6185164060459618216185f800013801b85e002a294042915c0b003600010900f838e01100d425c2620bc107c20625d0098e2406c4500088a383181cc0cb88000041360ca81980020690c181b431403b,
0x4072173163860059018116205fc0d61792350618b5a17400004e02ec0080e482c039a1050e3841085213521084bc38a18f14880648a60531c500844bc18d14c81208b60891c900c84cc124197037839619615080cc8c605b1cd00504dc127002001400608019681c44c80101c800b0012049191807c00e00b12d802870e18b,
0x46e008701a000006e178080864452a01522b816071c02213102d87e40a80cb00483320fa1fa048c0080050ca855c006080004812465a071191807c19817c082864c07618707f85e84c8010149002472002c22a00300cc001034860c3261840cd805c00e00b2bd80104b600a09b065470e18b0368628550016100000820e175,
0x45501730000e882ea0d009c05d8bbe17710005e400006c0ba00588d418610005e40002a80b981bc3fa1750fc85cc3f617410185ec3ee1890ff85e00002000bc833cbbe17709c05d80001ff0bc05a4bbe17709c05d80001fd0ba85a0bbe17709c05d80001fb0ba059cbbe17709c05d80001f90b9800c20604007e81e06b402b,
0x10458b683103a20ba81b02e80000b983c4270176]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 6) (rowVec 5 7) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 40) (rowVec 6 41) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 7) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 28) (rowVec 7 29) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 14) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [2, 3], Gate.mk GateOp.and [0, 7], Gate.mk GateOp.or [1, 8], Gate.mk GateOp.and [4, 9], Gate.mk GateOp.or [5, 10], Gate.mk GateOp.or [6, 7], Gate.mk GateOp.and [11, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_101670__k7

theorem PEqualNP.Outside.V_meta_101670__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366914995384151443176864564117504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366914995384151443176864564117504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101670__k7.upper, PEqualNP.Outside.V_meta_101670__k7.lower_0⟩
