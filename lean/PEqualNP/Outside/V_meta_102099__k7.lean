import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_102099__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340266789792364853526898287416411422720 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18374385213485613056 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4003463168 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (61088 : ℕ).testBit (tableIndex x)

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
0x4000000000000000000006a02101a6000000000000000000000000000000690000000000031000000000006880001a0000000000000000000000000000000000000000000041833c0000ce041000019a00000000000000cc00000000000cb00000001940c906401840000c702481200c005f00b802c002003003800800a004,
0x4114066032800000000000002240000000000000000000000037c1bc000000000000000006e800000000006e000011008703200ac0000000000000096000000000000000000000000000000000000000000000036c00000006d036410c0d80428128000000000035c1ac0d5031800000000000000000000000000000000000,
0x41c40000000000000000000000000001f000000000009300000000000920168030000000000024400000004800b00d008f04702341180000000000000000000000000000000000000000000000000000000000000000000000000000000e107000000000000000000000000000000000000000000001160000338000000000,
0x4000000000000000000000000000000000000000000000000000004000000000001d800007580001d400e00003a40000000000000000018000025400000000000001d0000073800000000000000000000000000398000000000000000000003480001ca00d07200001c6000000000000001100000001280000000000000000,
0x400006a0000000000000000000000000000000000000f6000000005c00007a800000000007a000000000000000001e600000000000000f200000001e200007803bc0000ee000000000000000000001da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000064000000,
0x4000000082026009a00004b80000001030000000000000000000000000000000000000000000408000000000000000000002601b020210007f82580000fe000000000000007e80001f80fb07d03e40000000000000000000000000000000000003e00000000000000000000000000000000000000001ee00000001ac000000,
0x400002104d043c21c000000000000000000000000000000000000000000000000000000000000000000000000000000000000043400010c08580000000000000000000000000000000000004c80002140000000000212108000013820e00000004180001050000000000000000000000000000000000000000000000000000,
0x40001190000460000000000013c0000000000000000000000000022e000000045800000000000000001150000000000000000000000000008a0020000113089000022200000000bc000000000000000000000000000000000000000000000000000000009d0000000000000000000000000000901b413809b0000000000110,
0x400000000004780de11d000047014000004f8000000031018046c00000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e00000000000000000000000000000000000000000000000000000000000044000000000000000004f000023400f,
0x4000000000000000000000004b42580000000000146000000000025612a00004a40000000380000000000094000000000000000000000000000000000000000000024e0000000000000126000000014400000000000a212500004900000000918284000000091000000000000000000001210000000000000000000024011f,
0x40000000000000000000000000000000009a04cc00000000004c80aa00009881500e41300528290000053019000000000000000000a4000000000000012f0000000000000000000000000000000000000000000000000000000000000000000000000000710000000000000097000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000001d806613b000000027400009c80000ea0590000000000000053829800000000000000000000000000270000000000000000000000000001370000000000058000000026c00003a00000ae073000000000000009a81580000000000000000000,
0x4000000000000015401b03b800000000000000000000000a00000000000000000000000009f806827c000000000000c000000004c04813d000000000000901a000004613c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001520a8,
0x4000000000000000000000000000000000a280dc15600000000000000000000000000000000000000000000000d8000000000016c0f4144000000006a000000000004e02600000000000000a180940f200000005080000000000000000000000000000000000000000000000a0800000007800000000b40000000000014014,
0x400000000000000000b1000000000000000002c0000000000000015e00000000000001490000000000148000000000000001f81ec00000001f000015c00000000f428e00000000000000ad00000000780ac000000007602801d00e407014600000000000000000000000000000000000000000000000000000000000000000,
0x40001600af85782ba0ba05c85702b615a0ac85602ae0b80ab0554000000000000000015405b82d816a07c023011416805d059854c08815200e810c00015102102c8054150000000008214f0a70534000000020017002001c000000005214c000052c0000000000000000000000000000000000000002940000000000000000,
0x400016b0000000000000000000000000000000000000000000000000000000000000000004085a800000000000780001690400178000000062030c18407f000000018207e02380582d00000000000000000000000002a07d06002fc17c1670b300000000000b280002c816305e80002c40bc0b082ec0000000000000000000,
0x10b60000000000000000000000000000000000000000000000000000000000000000000000000c606280000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x40005ad0fb07e00d016d00004d411c1330b404c40fe12f02e8e1801006c000819c01245908887f00bc13902188042a413700e07fc2a22c803d04ec052203058977c08006b0198afc04e4be01b92ec07025a017801805057a02092f407228c01880e007e4c101f12d40764b301d12e407a4b701e0000b5a1f60fc01a03f416c,
0x407228c01880e007e4c101f12d40764b301d12e407a4b701e0000b5a0690b6000026608d09881fc25e05d1c300200d8001033809826a163230845c3f416c09c810c26e01c16802bc2760292ef81000d603315f809c97c03725d80e04b402f00300a0af404125e80e451803101c00fc98203e25a80ec96603a25c80f496e03c,
0x497603812d00bc00c0282bd010497a03914600c407003f03485b098203e25a80ec96603a25c80f496e03c00016b43ec16e00004d412813304984c412412f0480e5c04838f00d0e2c03238901184e408613700e0b041562c30560b1c15a2cf05704ec0525df02001ac0662bf01392f806e4bb01c096805e00601415e80824bd,
0x42760292ef81000d603316902c057e02725f00dc97603812d00bc97a03909b807000c02814600c42720432bd010407003f25b80f097203d25980e896a03b26080f80005ad0b6800026208c097817470c00803600040ce00909a858826616122c84403f016d09c810c26e01c16401e82760292ef81000d603315f809c97c037,
0x40002c10bb009c97c1710000afc2ea0b12ef85c00002030ba00a4bbe17000004ec2e614f2ef85c000006b0b9052cbbe17000012f82e21502d685b40005df0b80538b5a16d000073c2de14d2d685b40001070b70530b5a16d00000e42d80081c3822c0d800109700000ce05a09a82f02660bb09882e88c609d0fb05b80d216c,
0x45a417f16085d8bbe17000007dc2e214a25f05c40002dc0c0852497c1710000b5c3000b025f05c40002d20bf82bc97c1710000b402fc0ae25f05c40002cf0be852097c1710000b302f814725f05c40002cb0bd81e897c1710000b202f40ad25f05c40002c70bc851897c1710000b142f00ac25f05c40002c30bb82ac97c171,
0x42ea000099861000206700981a403206d03f8e441c438a04901ac2e42c80bd0b0c2ee0000fc04c430600103381e40d202303681747360eb1c402400d617216905fc5821760fb85c400012f0c1002070e08b036000425c00003381680d201209c859826e16409a82f02660bb09882e88c609d228043c57e17503585c8276173,
0x430812f0c104d430a00001d87f826006d0c381480741541aa81881f800208282e420615908085581fe1552d685b420e16e0000a3038a18600081a404806700981b401039604a0e441c638704701ac2e42cf0be8b202f42bf0ba800026a185000819c04a06900d01b40103990740e3812638704681ac2e42d00bf0b1c2f22bf,
0x430812f0c104d430a2c10bb177c2e0000100841407625d0c185800da0080fc060c70e08c2ef85c057e17500004c43120571af036c52c007132003026c00022c002472001309c80500cc001036861c276173099861025e18209a861459017a2ef85c00d6172000080420a03b0ff01a026018800004e410013700e84ec2e6133,
0x43344080c500082060c308083081fe0c107e81f820e16e00007283901c60e204100761880c500e82be5ad0b6800039a201082860c3101ff04d01a40244500088a380a835706c09743062c10bb04c4312000100841407618a01604d800038901184e40280680c401b430e1ff04d91440d828f0988d581b213b0b984c4312133,
0x43281970c6801819a0830658118674070004000c006050002847c1a20b506781147ea0f41f703c400e01b069803c00057a13289784e41920ca86300e033b06900200060ca003000c25800508d83441680cf02203340b83ff07b0fb01dc00700d834c01e0002bd09704de2720c9862c01419907d865c1f419507c864c1f0000,
0x43160cd068001819e0c006681f4196046195048c01000300281bc0060501fd01a47ea02d0cc002832e18d0ca863032618b003806c1a600f0cd816c00057a12e09944da26f12f09884d42720c7001819e0d006681f419604619904a001000300184a800a12206882d87fa06a1f903cc00e01b069803c00057a13689884d4192,
0x403a57b0210b0c2ee2d20bf8b402fc2c80bd01ac2e40000e688044b80680ff00dc26e190017115c0ec29409a0e380204240810b1c2f20000e6880406e137033898c31e04e22f81e05380a61cb005c85810516785f40001cd10080dc26e06713586300da2a4054119c1544340860e780302d70c0000039a20101b84dc0ce273,
0x40d801409c000026e19014b01cc06c00401a82903fe09a14701b00d201220f81ac59017a2ef85c02761730988624266184097860826a18501c85b0582176000073440203a1af89708a218b04e0a4026645309e908020238a00f097831c2630c789ac3182730c589b803e26c006899001839a03c8e6004a390009819800206d,
0x425e182099861026218909d85ccbbe1702d685b40001cd12e00dc31600208182141fe0841ab04c020208607e80a806c0041af862c06a0a4228004451c09101d8200710005036005020a18310001783fe07c0fe82fc3f60be0fc82f483e06b08385b807216c16085d8bbe17010185d03ee17100007344b81390c601dc720068,
0x430a12f0c104cc3081310c484ec2e65ad0b6800039a25c01a83fc31e002081822020204a07f83681fa0491b282946ba0551ac84c86ae07114e813852a02e148827051e01122f85088ae0a922984f88a2012034064020a18310000543fe165036801471200b09b000027218c08385b859e17d16385e458617716085d826a185,
0x40ea39b00f90c413026f0c709b001a26400609cc03026b00b898c02025f00f0e6006839002c8e7c06c3970120e3c03438b00c81a0002067004918401c4590038a7c0b02970390d9c0c835f03195ec08420000a81b400a38900584d80001390c60b482fe2d00bf0b202f42d70c00b3c2fa2c70bc8b0c2ee06b0b90b042ec135,
0x47300341cf80d872e0241c7806871601903400040ce02623180848c200e15080c853e0581b482286ce0652bd8108400015036801471200b09b000027218c16405e85a417f16805f85ae18016785f458e17916185dc0d617216085d826a185097860826618409886242761732d685b40001cd12e00d4202190010918806a2a1,
0x42ec1350c284bc3041330c204c431213b0b996b42da0000e6897006a4580c900388c003414f81d073200d217841c40001509b00005a017e09a861425e182099861026218909d85ccb5a16d000073427003503489b032200722c016452e0561c8803084e09713286384dc01f13600344e6018135805c4c601012f8078734035,
0x43041330c204c431213b0b996b42da0000e6897006a193010918806a2a103a8e6c03e43104c09bc31c26c0c8899001827300c09ac02e263008097c03c39002c8e7c06c3970120e3c03438b00c81a000206700495ec08420000a81b400a38900584d80001390c60b482fe2c80bd0b5c3002cf0be8b1c2f22c30bb81ac2e42c1,
0x402e263008097c03c39a01a89b032239f01b0e5c04838f00d0e2c032068000819c0b44630108a8406436903303f0004103043899012e35e03910980ac29600391603241010c803fc31e57b021041430620000a81b400a38900584d80001390c60b482fe2d70c00b3c2fa2c70bc8b0c2ee06b0b9041c2dc2c10bb04d430a12f,
0x489c02014601486aa18e07e81f807400401a864c06e18b036801471200b082860c26c000100005427218c0e2825483e06b2d685b426a1850978608266184098862427617316085d807216c15f85d40d617216405e85a017e00007344b818f001040c1ac10106a83fc1a81070b700002080fc1aa863803e26f0c709cc03026b,
0x40da18714b815c0d20220ff84346bc02a22700804b60fd07e000851818620e83f02060c308083081fe0c10e2062038e0fe0e483fc39610020f012c4b818f082860c59017a03585c826218915f85d420e16e000073440203b0c5862039204d0e5813038e096217042084c10313600344c800c1cc009472001303300040d2022,
0x40a603600201a4044035028913804041e025897031e03b0c58d540c435e01504ec2e61310c484cc30812f0c104d430a2c80bd00e42d82bf0ba800039a20107e8a3431002c1c484f026c000033000427201416085d82761730988624266184097860826a18503585c8bbe170000097440206822881b030e00922c801c0cc001,
0x42761730988624266184097860826a1852ef85c00001cd10083f432200401a84bc06e05301c85b000041f01d0d5c51c19008707f803a25a03384d80001390478e1801013b0b984c43121330c204bc3041350c28afc2ea00014611380da18c08907f803a26507204d80001390340e440ee06c0c391602264500088a580e628e,
0x420803a07e11442f811513483983fc01d09b00002720e722e045872a14109d85cc262189099861025e18209a861459817c00008040da29b0c80008206085080835c1fe08408385b800010407e0d5c31018722800440d2023147064071002c09b0000272014036863089e09914686206ac04920f012c4b818f01d862c582176,
0x42761730988624266184097860826a1852ef85c007216c000073440219008c09b41d21fe00e84d8000139075118023229e09c0d9811210200104041bc0ff06e8d8c26e29b0c800d80080350518e6428606c0c38a380d80690090d5c31013b0b984c43121330c204bc3041350c2841c2dc0390b60b402fc2c10bb00004ba201,
0x427001510185d03ee1712ef85c0b5a16d0000800306002080819420608707f818c6cc0581af01c853c00e14b001c8c002622c00240cc001034808c71002c09b0000272014036863089e099146814406800401b814c51e01122885f06aa18e07e864407618b082860c83c04b12e063c20e16e16805f859017a03585c8582176,
0x438e15c0e282e439a1710e785bcb5a16d00004143160160e4813439604c0e3825838a18621701d084c056146814406800401d81506ae1881aa863852c00722c002453c00e230009839a1710e785bc07216c100060c5a017e16405e800028e03380d81f81040ba064040018300007342e205e0ff81f03fa0bf0fd82f83f20bd,
0x419e0451fb03d47da0ef003806c1a600f0c985d000025d2bd03404cc2720ca863c23a0080590c900c00ca003033c0880cd02e034c01e00012e95e81a01930ba001006a03201d815c6d20661af00a81f817414b001c8b000915000848c405a01c85b020a18b100060c5a417f16405e800028e03380d83180160e5857839215d,
0x48b411422b00b8394016152029c53013614a01541a216b0e4856038e1571b6037c6c00dc1ae012800e01b069803c33605b2bd80704d800d1cc009459e17d100060c5ae18016585ec58e1790e685c439e16f082862cb5a16d16805f800025d09b819c06e1c401d0404320006066820c19604619d01c0010003002849800609e,
0x402c103070072c2161c90850db414e43505416b42da1050c5841c2dc1cd0b8873c2de00001b87101f803a0800a902e8006067830019a07d065811801000300281bc00609e1fd01a47da0f00cc002832e18d0ca863c326174135805c72e07822f01384e601813383944c601014e029873e0aa1c9850071e07621604108cc06d,
0x420e16e2d685b439a1710e785bc40018316805f859017a03585c858217609d85cc262189099861025e18209a8614bbe170000097451c06c0c881901fc0021b304e420615b217813420a18b08385b8b5a16d0000a7c06e0fc080072431e00207f82dc20615a082862c20e16e2d685b40000fc01d040038e17b05b83f80041c6,
0x412213700e8e2000a06c0c887fc13628f00884ec2e61310c484cc30812f0c104d430a2c10bb080030600012e914031e06307f00086bc13508182e084e04c0e5005839218f0e385ec20219001d81501fa0490e282546ae07120f814c06c18c14f003852c00723000988b000903300040d20231c400b026c00009c805020a18b,
0x4af601c09b00002721901d2851470c008036061c40018315f85d45b818109a861425e182099861026218909d85cc00025d22881a02f800401b81cc06a0511af00a86aa06207e05f052e068146023c0760801c30020722077036061c0d2012228063c07216c082862c40018316405e858217615f85d400025d09c8640000139,
0x46580ce192018064605f00385f04ba18100009944b60cb0c8016caf6187000066c31e00f2bd861c0000d30c500a000e17c00015ec30e11c12e86040000070be05f00d2012228063c5821760000974302006068831819e048066811c19605f191013c00400300284b881018a0cd816c1a600f003806c4f20ec12d019c012169,
0x47d411a0cb81ec00800300481b800604f0ca811432604419283206460480cd863caf618700385f04ba181000096c19e192005065c0d41990168ff01443f4050865416600400180240dc003027864c0b83350308cb41043250638c8c08e19b0c795ec30e0070be097430200013289b44b60cd0c8800c012125002827c00604f,
0x458e17916085d800006901b864000c0cd0c8832c32026c00689900183980128e400260cf0c9019800225a03381a427606d0028e240160d10c9834c3142d00bf0b202f406b0b90afc2ea2c10bb097430200009b8e1c3281530cc002801206e0cb82d832a0b50c982d064a0c92bd861c33618f12e86040000d10c983b433000a,
0x439204d0e384186cc05821701d006800401d81486aa18e0e2861851a020227808806e1902d685b420a18b08385b839a1710e785bc07216c100060c57e17500001a453e0fc0ba05d020204a01d81501fa0491ae81546ae07114780448a201214a80b88ae0a915281b48ce1440e2861851a020227808840018315f85d45ae180,
0x46660cf19583306500cb192018064605f036801471200b12d80ac70e19416405e84001830cd863c39a1710e785bcaf618716805f807216c082862c5a417f16285e057e17503585c800e17c12e860458217600004dc19619100200d406403b03f0da40cc0390b600005421c401b03f42da0b8081000839401608081941fe064,
0x47ea02d213813033000a0e5005838e17b0cb863439210908082284d800d21801d46d00321cc00d0068004230803807605214f85d06aa18e07e85b406e1900ca83c87e21200e28618540021130838451a02023100d471a13f22780880d000103381e473601f13784ac4d612713184840040030c982c800a09f00480c066e0d1,
0x431e0070be0b402fc2c80bd01ac2e457b0c38b042ec25d0c0800026e0cd0b784a44d800d001000c73003400284788c200e12f807853e1741c5806464c0ca19a81841fa16a00480c064604712d80ac70e19400385f05a017e100060c5861770e685c420a18b2bd861c00013706681a42da0591c880308b2007132814052e056,
0x40ae0fd06203fc18a296003916001229e007118004c1050c5841c2dc2000c18b402fc2c80bd07342e257b0c3800019e06701d85b4014197035066405a3fc0510fd0142004001800c24826c00689900183980128e4002606600081a42da195059802406019302e0cd40c232d0410c8c08e06d0028e2401625b0158e1c32819b,
0x43100fd0620fd405a3fa034866001419703d8024060323024096c0563870ca065408a193022033800c0cd0b7832c3221050c5841c2dc2000c18b3c2fa2c70bc801c2f82c80bd066c31e57b0c3834c3140d10c987342e200009b819c2d80a301a001051c18c01c85b000035603380e806c174001040c1121010430d9c27435f,
0x400c0cd0b7832c32225b0158e1c32806d0028e240160070be0b5c3002c70bc81ac2e419b0c795ec30e0d10c9834c3142c10bb097430200009b85b400410304404040943650528d740aa0360ba00ec2da29d0270a5405c45f03c115c0ec39600b8e3802026a0378988140004001800c0a02640060e4002632a04083fc18a357,
0x207c2ef85c03fc16e09c05b000016d0b384143161cd0b895ec30e1370b680003fc16e00004d430a12f0c104cc3081310c484ec2e61370b6800027016c001800c25a00505009cc0302630080e7c06c38f00d01a00020670b610081ee198005065c0f6009018065408a1930220ce81a632a0408c8c0900ce]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨4, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 5) (rowVec 5 21) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 40) (rowVec 6 41) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 21) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 72) (rowVec 7 73) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 41) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 5], Gate.mk GateOp.or [1, 2], Gate.mk GateOp.and [3, 7], Gate.mk GateOp.or [4, 5], Gate.mk GateOp.and [8, 10], Gate.mk GateOp.or [9, 11], Gate.mk GateOp.and [6, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_102099__k7

theorem PEqualNP.Outside.V_meta_102099__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792364853526898287416411422720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792364853526898287416411422720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102099__k7.upper, PEqualNP.Outside.V_meta_102099__k7.lower_0⟩
