import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96325__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (113480071538419769780062767845681889151 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (240664777340712823 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (84215159 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (1399 : ℕ).testBit (tableIndex x)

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
0x40000000bc83e800008f0000000000000000000000000000000000000000bc01402ee0000bb00002ea17400000001f20000b98000000172000000000000000000002e200000005c000000000002380660b705b000000000007c05bc000000000000016a00005a023411806c0598050040013002000c01800b000800801c00d,
0x40000000c1000020200000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000ff00000000000fe05c80fc0a603e01e80001700000c086000a400000005fc00017e0be80000a20000be05ec1fa0fc0bd03ec000000000000000000000000000000000000000000000,
0x406e0be05e8000322000037064021410905e063c00018e000015c21010708306341760000c604140da18b02b01000aa054000000000018a0c4841031000000000000000000000000000000000000000000000000000000000c386182060ba0000000000000000000000000000000000000000c280000000000c20000306102,
0x4000000000000000000000000000000000000000220000000000000000000000001800bf048866021e041000000032e0000cb000021c0000ca800000000000000003280000c98000000000000000021a0000000000000000000000000019200000000000000000000000000000000000010c0000000000000048042c042019,
0x4068027089817c0e005e02e869834a00002e000018805b0d2044800000002d0000000059000030c05a1a30d1000000000002c000022200006100980580c10d0868033e19e00000000000000ce867033600000000000000000000000000000000000000000000000000000000000000000000000066833209200000000de042,
0x4234000000000000000000000000000000000000128119000024c3581ab000000000000003900002300c6000045c00000000000000000000d500000001160000000352000000000018a0000000000000000000000000000000006a000000000000000000000000000000000038800022a114000069c0000000000000000000,
0x400000000002583681b30d900000000000d88000000000000000000000004a832036000000000000000740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007308f047418e1af0d706b423811b000000000000000000000000000000000000000,
0x424c1c1000000038000000006fc19200000000000001be0de86f024a1240918488000000000000000000000000000000000000000000000000000037600000000000000000000000000000090800000000000006e824011f000000037200000000000001b80db86d800000000006d400000000000000000000000000000000,
0x4000000000000000000000000000001c400000003860000000000000000000000000000000000000000000000000000000066800025212800000000000000938000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070800000000003301960970650000000000,
0x4000000099800000000000000000000000000000000000000000000000000000001a000000000000001cd000000000004409904c40001cc0e584c000000003b072800012f0000000392000000010c19e000097000000000000000000ea0ce0e404b40c009904c071c0001c600004b025612a0e280000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9034800000000000000000000000000000000000000000000000000003a2000000000000000000000000001d009a0000000000000073c00000006880000000000e7000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000007600000000000000000000000000000000701480880001d70eb035c1ac1d50ea000000002e0000000000000000000000000000000000500000000000000000000000000000006a8014000137000074c26c13506a034c000000,
0x400000000000000000000000000000000000000008a0000ec800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000d80000000000000000000000000000001dc00000000000000000000000000000000,
0x40000000000000000000000079c00000000007980000000000000000000000000027804701187943c809b00004ec1b21e300000000001e20f080000001e00ef800000000000004e8000000000000008c13904d000000000000001e0000138000077800000000007743b81db0ed000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000001420a0800000000000007c800014000000000000000000000000000000000000000000004fc000000000000000009c06d87c40000000f804f81b41ef00000000001ee000000000013d0f6800000000000007b03d61ea000000000000000007a43d0000,
0x4000000000000000000000000000000000a380000000000000000000000000000000000000007f000000000007ec3f4000000000028c07c0a283801be1440fc81ec1bc07a00000003f00dd04f000000000006e00000001430fb82740001f600007d40c40610fa00000000000f981e400000000000000000000000000000000,
0x40c602f00000000000000000120296000000000000000000000000000000000000000000000000000000000000000002040708000406000000000040414a0000000000000000000000000000000000000000000000402000000000000020000007fc000000000027c3fc14900000000001480fe80000000000000000000000,
0x4000000000029c2a200000008440000000000000000210000000041e000000000000020e10688300000000000000000000000082c000000000082800000000002984120000000000000015104081c09606410302940940a400000002a00a3073853c40a14e05100000000e605083941c814d0a6038c00000002482801c4000,
0x400000000000e405403500000000600000000000014006000086400000000005580000000000000000000000000000000000000000000000000000000000000000000000003280002aa21810b800042c0e8000000000000000000000000000000000000000000000042a214000000000003800005504260a800008482a6152,
0x400000000001f800000000f00e82b000000001380000000ab800000000010f03b800021d00000000fa0ed00000000000ec0000000000000000000000000010e000000000000000000000000000134000000000000000000010d83ac00001610d000001001b075000000001a000000015200000000000cc04c00e80000000e9,
0x4000228000000000000000000000002270000000000000000000044c22500000000002241118888442220000000000000003382a843e0000000000000000000000000000000000000000000000000000000000000000000001b000000004f03f80000000000000000000000000000000000000005640000000000000000000,
0x40000000000000000000000000000023300000000000000000000000000000000000000000008c8000000000000000023100000000000000000000460000000000000000000008bc000000000000000000000008b800000000000000000001168000000000000000000022c000000000000000000002b422b11508a4000000,
0x42c80000b189144881620b085804862420000000000000000021010608204082b815a0ac0af857810015d05585700d215b01e000000024101283bc48023f034004847c23d11e000000023b11d08e447000000008dc05601101208d800003b00e002403e000000005c46a234000000000000000000000000000000000000000,
0x44aa08800000000000000000000000000000003c06416c12a094c4a4251000000000000000000000000000000000000000128093c49c000126893000024b00000000000000000000000000018821c1e80f307905ac0d408604282c02d41690b409282ce2490000920000247123000000000000000000000f10b305941e00af,
0x4000000000097c2dc000000000000000000000000000000000000000000000000000000000000000000f70000000000000000000000000000000000000000000000000000000000000000000805b41ec0f5000097800000004582c816208a04481ac00000012e897000025b12d000000025912c095c4ac0000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x898000000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x44c20001d60998448628130800075426511e9eec4c000015a89904787bb130000036226311d9eec4c000005189884687bb1300000c50261114188843e314011189445200600b0d202886271151c7802203a01d0df040e6290ac9d480ce06e11b0ec043278611f028847461b110187444261f111188444662b1128000f76260,
0x4e3c0113a9019c56a2640001e1cba026111998a04c20001e489c4464628130800078627011898a04c20001df09bc460628130800077a26e11798a04c20001dd09b445c628130800077226c11698a04c20001db09ac458628130800076826a11598a04c20001d909a42b2628130800076226811398a04c20001d7099c44c628,
0x43622631d7099c1462621d50994f762601e489c400078715489cc0384b002b82900001a2001827c0121a9126869c4961a512516cc1a41af05506b40d01ab01d9c7802275203382840cc5d01308eb04cc0a313106c44c63aa1329eec4c03c91388000f0e2a713902c855a1dc155876c5521da153876456615c158856c55e15a,
0x40d44b400a829000009f00486a449e5b309a06bc1541ad03406ac07671e0089d480ce0a103317404c22a71390aa44e61b11318ec44d00a31310ea84ca7bb1300f244e20003c38aac4e80030d2816434606a259806414800004f802435224e0d38930b660d30d782a835a0680d580ece3c0113a9019c1420662e8098454e272,
0x447078713a80002f627211b9e1c4ea00003789840061a902e869c1121a5044068c0d44b400a829000009f00496cc26a2ac0590aac4e82a91398a9c4e40a103317404c22af0ad06ac0762b10ad86b40d071e0088acc2b81af0551d480ce1b11318ec44d00a31310ea84ca2b51320f244e20003c389d40061a702e06941101a3,
0x44c27bb1300ac84e83b21348ec44d00000d789dc4ec00103588440da0a22c88738b041c8038803c6f605b259806471009326001f414800e0378984f7626015909d077a26e1d7099c0001af13a89901642b10188abc2d62ad1298aac4a42a91288a9c4a01ae12a0ad44c87bb1301e1c4ea00015909d047278713a80004fe273,
0x40041790b505dc2d21750b305cc48e17112305bc48a78713a85ec4e400003809cc4f000103682980d60a42c70734b0a1cb038803c6f803325a005470e07125f813414800e0378984f7626015909d077426d1d889a00001af13c89dc00206d05281ac1485860e616143940710078df00664b400a8dfc0e04b7026029001c06f,
0x42e227600081ac1ce06d072124c08247c05d01c401e37902c12c403838e039131806a0a400701bc4c27bb1300ac84e83c31380eb04cc0000d785bc4c80873a980442f208638f89004f40130d682284ea26413b89d84f227713989e40e200f0520038f0e27513f89ccf7626015909d00002b00d789f04f427800001c04e6279,
0x45642741dd09b476226800006bc2ea27900081b441006b024920821648101b01c401e37c01992d002a37f03812dc0980a400701bc4c27bb1300ac84e83b21348ec44d00000d785cc4ee00103585480da0e624681008fc0bb038803c6f605b259806471009326001f414800e0378984f7626015909d077a26e1d7099c0001af,
0x41101a303506c44c60000d70ac054c2a81570aa85580a513e818407824122383e827400b0a182b828224409f858027a2420a280400007521a108fc4f801f123871448a12b12184a848212911f871000024819695a04f600103685400d60492450434902018038803c6f803325a005470e07125f813414800e0378984f76260,
0x43400a31310ef44dc3aa13280001481a914080001420ec04f80149781a8257867c1462621dc89b0754265000029034e280000028403409f00292d034a4af0cf028c4c43b11340ea84ca00005206944fe000050806813e00525a069095e19d05189887622681d509940000a40d189f80061ab05886b41141a9058069c1121a5,
0x40e028600680e43e60370f9000007403c223152868628500585041f813f07d84ec07813d01e8000288142226111c5080f001e81ec48c01f22682e048a16512185904820ef11f82b849202a0001d486283480a18a0c0041770c505d40aa17301f85c40a816f02985ec4e400018705e08f6282000028407209f00293003544af,
0x48300b520a02d082606b003808800030f18a0c4420e27d00002944fa09f10d028400e2af0ea96ec3ae5b80030dfc41237c00a06bc4ee482085920406c2a70690aa41a62ab09a0ab426a0a31310ec84d23b11340ac84e800003896cc5603140b98a1c09047b14101b000217901801ac0c406f1309e1c4ea00013e8c386ee57e,
0x41462621d909a47622680000c540123160d58a2802421104a083c18e20d0d9082c36251604c94743c6004006000c0ee21300d9c7c02c007011000061e314004104851200c004878800607720b03dc82608b084002800a09a08682342160320878020e3e016003808800030f18a0c4c20c419144003000a09a0048778006077,
0x44aa23f090890424424309189142480000a20508a9603d147007c48a124121848c48212211f8484000248123152c51a00b0a083f027e0fb000051028413a09e111c51803013e004c0e20e213d82184f20f313b83c84ea0f113985a88f418b3c389d44fe2730000d0c6ee179145800013e0ea050806896e1a605283d496805e,
0x42fa13f0be000028814209e04e889228c14604f42f213b07d00002881422238a1050844d0fc11180f003600680f451c03906f154019654a0de0c5008c30e0228020106210009083c10420d040882c100419046904c16621300d80ec0461450081d4c02271f07700006862470a10d2021a28f00585044b013f12b84f44ac13b,
0x400800c00181dc41607f20981ac00e01e109806c00071e187802020e29104a084002451604c883c15a20d056082c156413046001001810a005000c1b010905b041c16a00700f043c01021300d8000e3c30f0860c540104181480230824289085002801204608482d883228808389f400010e1878c4462610c18a0a38016141,
0x416a00008704302144181450a2862e1e518a011883416f20c80c80001ab004842c52029018a0a24832032209823021400a0848a4820e291087802000071e1878430010293009084412820f0639458132004006000c0ee20d0af082c2ba413045801c03c21300d8000e3c30f0040424524012108825041e0c710686bca2c099,
0x464009b259844484a04f1898a2021000a0838a4462a13b20c0a282162900040a4c21e00805280d061c0c01de89b81462621d7099c7542650001c783564af0860a480000a103f027c0524c606312c43423260a00c444fa42b047029406830e060028c4c43c31380eb04cc3aa13280003564af0048c5020e291005042416c107,
0x401051c20c0c545220831080048012045107820841a08110582008260b3109806c00071e187043452000004f83b414201a25f845896805e18f87b8628046004020c420012107820841a081105820084417520c823421829205280d042601b051898877426d1d889a07542650001c783564af14400e4140000260024813e04b,
0x427e18809e840c276187000051028446414a00300061f100287ac64e0c618e845498e07e25e83b0140000052805496a06f18a8a448540f921003e021428a003807821e00804f801421a29018780ac95e28828e8254a5c1ba1e189c077226c05189887622681d5099400071e0d58020422418149003000a1e40018360000006,
0x435205d0d3817034a0590d1815c968015259806496201c03789842f62723c389d4f762600d8898c7622681d7099c7582660000c503543480528a580000a1054827c00a4cc03992bc04a1ac00186a45021a714006944fe1a313f06bc01c0a31310f244e23aa13286c44c67bb1300ac84e80000d50d086c20a414a802c282189,
0x46843140d5119489203914c807c48e0ca1228258aa00df01c003448624301d808c49202a11f858048216101b837489a0520001d4862813f1a480f053028d12386ec000248187152c52e206036000490202003582902ec0022c284c42f20301be00cc0e200f0ba89e42e62770b889d82de26413e09e85620310d7000c35a112,
0x449023e18a0900aa229a02481a800248101001b414017600116000841790180de40b037c01981c401e17513c85cc4ee17113b05bc4c827c13d0ac40621ae00186a40ba1a702e06940b21ad061068c0ae4b400a92cc0324b100e029052a34404e0d8008e06f13085ec4e478713a9eec4c01b11318ec44d03ae1338eb04cc000,
0x434e05c0d6830c34a0590d1815c9760eb25a005496601925880701482951a3027469c1461b0011c07000d01b81e8aa229a120857c8a40ff225014407602312480a847e27c03789842f62723c389d4f762600d8898c76c26b1d889a075c2671d609980007521a100f06281aa1a4919427a29b00f891c19424504b090c192000,
0x48f829d00989ec10c27907989dc1e427507885e010e27d14e09cc4f075301d00ec0c027f1399e1c4ea0001a10c383582b01bb81c050c2862bf83340003421870ddc0e027d14e01240d400124080800da20d0bb0008b141320bc80c07060c41be00cc0e200f0ba89e42e62770b889d82de26413e09e85620310d7000c35205d,
0x4762268051898800034218a00e469213e09e113453e01210886e441e1b610686d4a521ef29287a841607f0010030012045002826884817621005c882606b20c0a2820c00a08585b42120f6087802042601b0868a40e3e01600380880003140a104ec61c31c190091853c0020bc86342de0ba0bd89c80003450b905d02ec170,
0x40e02861bb001071e044193831864209218e84545620211be8018b6402f2e5813898e07e26080e497a0ec2dc801c1400000d6809814a01518780ac13e00525a81bc95e2880d50a648be0b922401408c829409d002c2860b80a080f828a0103a980e807606038f805800e0220bd89c85642741d509947862701de89b877226c,
0x44c40001a100f06280391a48a800180030ef802408a4170b7104c0d60000030c386260040838a7c01614307785042c424014d15401be13b01e113453e145008092405423f13e1d4c07403b030000068431401c8d2427c13c14c88086b41992b1870c2f00020b881b848c29e0b781042ee0200ba80609240640b98a1c900014,
0x400c5b2017972c09c5c500e93040725b900384345200a000006b404c0a500a8c3c05609f00292d40de4af14406a853614305c0d1813a2410af9190206459080913007a44a02884f053213f14c092405423f13e1d4c07403b030043c01071f00b001c0443ba1368ac84e83ae13385ec4e43aa1328f0c4e03bd1370ec44d00a3,
0x42e8413045842001410714f8c7822c4be0ab170c1ae3870a8922832c00504d0d4828e312088906051455a09312c815010b12f091003e5b7016891c1982430940dec14655c0ff11f832035405f85e000417103705bc08217701005d403048c01b92480c817314392000280701430dd800838f0220e2402e3210490ac404237d,
0x408217904785dc04017500c12480c817314392000280701430dd80082b10ee86b40e638f0220df400c5b201797440cc4cd054972c09c5b900382800000a500a8c3c05609f00292d40de4af1441c7c02c00701105ec4e42b213a0ea84ca3c91388f0c4e03b1134028c4c40001a10c506903610d58a6401800309e002408a423,
0x44f205f13b82604ea09713f89cc00027218709f0afe29f00105c40dc16f02085e411e17701005d403049203205cc50e48000a05ec4e400018a0d205605b31be0e380e22991430d8008e46414a050c506349150051402075301d00ec0c00001a100f062803914a8a5414a2960d58a640003141a10d206c228600105c40dc16f,
0x42ec1781be0e1071006d150804c4f208513b82104ea0af0bb00082f21040ba81542e603f0b881502de05323d01200d800103581884f61c713989e04fe2733c389d42f627203789840000701a10c3c6ee27c2bf0a7050417908211e809006c00081ac0c457f14f89f453827313c01bc4c20001a10ddc0e030e150004c4f612c,
0x400009f00292bc04a0a504506b010e17904305dc0d227a00989e40be27704c09d412e57e14e09cc4f075301d00ec0c02b109b16c81a817b13901bc4c22b213a0ef44dc3b91360ec44d00a31310ea84ca78713a89fc4e60000380d0861e37713e0a880041750cb85cc32417105e85bc17848d053922441e48103185ec4e4000,
0x45642741e189c000006d0bb89f46f83201a10c3c5120460040a2483208d20982cc000314187843454600a083823821204f08580c8854140212026c8300460040a4c21e0080001c786283201878c9821829c00105d40aa17301f85c40a816f02991e805c06a00081b454238900b8e140ec37d003171403a5c103e16e400e0a0,
0x4a9a0c8050813862227d2e5011020c00a1c7085821204f08580c8924198212026c8300461930a700102930868a8c21e008123007c49202a11f89f048612a12084a448a12b2b4852806c00d01c811c8c82941b08a1807602301e818488e2840a280402862833a98044e3e0241a4810cb0a04a18a84289020630518988758266,
0x44d02b213a00006f82b00528a940061ad01306ac1804b507492b800a09e00006a45021a714006944fe1a313f06bc01c0a100386c44c63b11340ea84ca0a31311eec4c02b213a000069230e2dc829054800a085823021208b08381ac00010e086104c50c2960d583d414800004f80e0b6a0271bc8394b020ce1a287d48fa107,
0x45167530088c540bc1ad01312d403437600216c805e0a0000029454a2b101096e405009f00292bc51071f00b001c27017b13901bc4c23aa132828c4c42b213a0ec44d00001a48c386f81ab1a18a983ac2ae0588c500de1aa00186bc0661a902e869c0b81ad04506941101a303512d002a2a70e98aa43a85b901406c44c63b1,
0x496a01a050000013e0052578a2007602312480a8ea601138f805800e1380528a945620212dc80a02f627215909d07542651e189c077a26e1d889a01462620000d2461c37c0d58a9c00417512d85c44b416f12c85dc4b817314381c000206d02509ec25827902f89d412e2730e3161008657e03a01ac05c27c04391ec504179,
0x453a17105d85dc04017500c11fc14647d05085cc50e48000a00006f82b02d98d146f237b18a01c45341271200a68ab809e2a801e806c00d01c8a5407a0f41aa02fc2f00020b881b82de0410bb80802ea01824600dc9240640b98a1c9000140380a8047e27c1a18a986ec0041c7811071201718a8178b6402f2e58138b8a01d,
0x4b6c0650878020e3e016003808821a2a31d7099c5642741d6099800009f18a0c3c0da27b0b98a9853e27d02195f809058502501b000206b01711ec5041791458dd80085b20048d0804a4ae00282780000a51528ac40425b901402840344b401309cc4f006f1308ec44d00a31310ac84e83aa132800069237c0d681c061c287,
0x44f41751530a3862412e18804b4b0414f2c003948fe10923e84182e80020b98a982ee0691bc009cb680381bd00b4b6c0650878020e3e016003808821a2a30bd89c8f0e2751d7099c5642741d6099800009f0bc0c500e030f03685b82e027b1540a3862412e18804b4b0414f2c003948fe10823e84146f00272da00e06f402d,
0x454c27b15405c417a16f05e09d425e481031961409427313c0dd80085b200489fc4e678713a85ec4e43aa1328ac84e80001be0c500e030f04f85e04f806d155017c4f00132bf01204ee24823d80fc4e627813f89ccf0e27500001c06ee27c03689d04f4173154804c4f216813b859c4e627813f89ccf0e27500001c04f8274,
0x44cc3aa132828c4c43b1134000069237c18a01c035a2a803489e802617600109e40be27704c09d412e17502a85cc07e17102a05bc0a657e03111e805c06a00081b455427313c0dd80085b20049e1c4ea27f13985ec4e406f1308ea84ca2b213a00006f83140380c3c13e17813e0a9802627904289dc10817600105cc552175,
0x451c3100838c4831e17600105d40aa17301f85c40a816f02991f029647e0a691e805c06a00081b409458402189f054c1791458de805a3780138dd800834201296d80ca5b401c16c80124ae002827800010d151828403430e14392d004c0a51528ac40425b9014043c01071f00b001c04417b13901bc4c22b213a0eb84ce3ac,
0x46f402d1bc009c68802c2db0194b6803825800a4b6400904f000014201a0380aa09680260d6000c35628738f805800e0220d7803834627e0d289fc34e2800d48a0414a2a51588084b7202815909d075c2671d6099875426505189887622680d8898cf762600000d246f831415180ac61c2a72578a200003491be1c78356287,
0x42f017623d8aa008627c009961440a27b03481a800207107101b40c647a036120021427904289dc10827505789cc2d231415189fc4e678713a81bc4c20001a48df06ee30f0bb8a9c01614108004fc1fc14307e84f407a13b01e115c29044f0fd913428a0001a48c5428834b1a980f454c2840a185e8000144187111c53429a,
0x44c00001a48df0a962ab00081b40c6071051920017a47e05d81bc4c20001be0dec0d417114e80040da06303882849000bc23e0a742dc00203789842f62720000df068a3790bc05d80d41720ba05c055400103685540e201424c0668902036037898400037c1ca01a82e62a900105d40aa17301f85c40a816f02985ec4e4000,
0x41da4b607516d80ca5b401c12c00525b200492b800a09e00002840344b401306b00061ab143851402003b0119c7c1dc75311a8c3852e246146892437a1af007068c4fc1a513f869c5001a9140829454a2b101096e405031415181bc4c22b213a0f244e23ba1368ec84d23ae1338eb04cc3aa132828c4c43b113406c44c67bb,
0x44ea249139859890201818a0a8c4fe2733c389d40de2610000d246f806a0ba8a1c00206d0aa81c40284980cd920403017415505c453a17315481ac05c47b1540e5426e5d110f13300e636002380e001a03703c1190528447142050c1e003d15305dc54e1791458d4818a34a0898de805a3780138d100583760020d0804a4be,
0x414204e04f80e0b940442da809c71c0641bc828492604123e02e81462621e189c075826615909d00000a403885bc55801313c817c4ee09813d84c04fa04313a84bcafc0482c281280d800113989e06282a303580b84fe27303789840003491be11e86ee070154804c4f613013e810cb0a04a13c85a00d800103880504ee167,
0x495c00504f000014a2a51588084b7202805080689682ad1d889a014626215909d07542653dd89803622631d6099875c2670000d246f817623d0abc51071f01d800095e1ab157000c35a0260d5817835e00e0d189f834a27f0d38a003522810528a945620212dc80a06282a30d8898c5642743dd89800003491be12d055a000,
0x495c00504f000014a2a51588084b7202805080689682ad1d889a014626215909d07542653dd89803622630000d246f817614380d82e42aa24000502e229d0ba8a1c0e02a903580b86f00272da00e06f402d2db019468802c25800a42f228b1bb0010b640091a100943580030d48a0434e2800d289fc34627e0d780383562ae,
0x455c4be07692d81d44ae00282780000a100d12d055a54b1558c505461a9140869c5001a513f868c4fc1af007029454a2b101096e40502b213a06c44c63aa1328ee84da3b2134828c4c43b11341eec4c00001a48df053a2a823d0abc2f228b1bb0010b640091a100943580030d48a0434e2800d289fc34627e0d780383562ae,
0x454e0d2154834cb640d40d8898c75426515909d00005b91bb86b014a2a309b0d0c1822b004512bc0680a4000027c1d24b4013028400e5b80030df053a3aa132828c4c43b11340ac84e80001a496cc35a2871538c38534176143911850a03d153051402003b0118d4818a34a0898d0804a7530340dd80081ac00196c80121ab,
0x41de2490150000ea423e01e050c50e288257001435400304f00003522810d38a0034a27f0d189f835e00e0528a8c35a2872d903501420072dc00186f829d1d509943622630518988f7626015909d07622680000d24e3c377152874861e02b15702c43540030d784403520b00d3822434a0880d181a895e034155835455a0d6,
0x41fc13d02884ec0a04570fe113c3f244b04e91241380000a20d1068c34a1a905080722a800680dc13c03906e157424e54e0df80000743461aa80f04822a700680e428e03703d156824c55104b000069203a1a900f048a2a600680e43f403703d1548382551064800069203a1a500f04862a300f891c1e02450b2890c2c8241,
0x435c3200d58c4c3463110d10c3c05600907a801c03c10f004084c0364af01a12c40384b300c93000fa4c601a8f0c4e03bd1370eb84ce3ac1330ea84ca00038f02943562ab006000c1b20050f0109409e41607b800000c0081890c842122aa006000c27e00509c90ac11c41405a000000c0081880c9c20e2a9005850420013f,
0x40760230d58aac4f827a15880c40e200f1c5846498615805200001420072dc00186f829d04f8024b660041bb8a9488e29a0a28040ea601138f80900de26115909d075426505189887622681df09bcf762600000d242ee1af0040c38216292009084452420f056883415820b055906406410a00504245541071548434520326,
0x42ee1af2230c8052a00b09d8a7828203e12383288980dd2a801e827a29b190836463a1e901b00348c8294001003027e29801c8a5428628700284f807a06111f89f064610f1a181d091e2142bf827c0d8001035812490202018a8a44a5412029286dca3a095108004841e0ad10682b04160ab21285dc832032003807842601b,
0x40d615224682400760230a2804049202a3a980444f827a15880c40e200f1bd816c9660191c4024c98007d1bc816096201c1bf81c096e04c1c381c497e04d05200001420072dc00186f829d04f8024b660041bb8a94e3e02403789845642741d509941462621d889a077426d1d909a47582661de89b875c2673dd8980000349,
0x4e3e02403789840001770380e3c6f437808600202143212cb0a6c01613d08104ec17213f029050407c0000a2050889a45f14c027806c00d2ae83300722a8123007c2862871208a9c48a2a61218a8c07a06111f89f06a81331a983406960cf1a381d468a0421a181d0b201532c78298b0e0a52c18288b020a02bf827c0d8001,
0x44fa37808600202143210a100e40d63272268d1854c2a81a983406960cf1a381d468a0422c78298b0e0a52c18288b020a000005104fa37a1bc0df870c14201c81b454629822f05248980dd0000d2428835b0a100dc53c00a0838aa42122aa193024462205618981b492415423e83908fe0e603600040d6215003807821e008,
0x468c2a60a080f827e052003807821e008109806c28a0103a98044e3e02400005dc4fa37a1c50de070410c004042864214201c81ac64e44d15684946242aa12303d821000a0838aa462205623e838cb000421a2027089005009d002c27a0512a7837089609d003807821e0080a28040ea601138f809027e0520a080f8000177,
0x428216209f858428a0100001d4828413a09e090454c012108848041e1b429584f8a461e8191843c63610c247884c90e20b2c90740b141321ab080069c14622d06108a40ff09e002c276050224827041a1b01a28108a361e12c0838c00800c23e015800613f1880aa441607f215823820c00a0848aa862606d23f8538b04075,
0x400e5b80030df053a09f00496cc008377152842c52432014a911c5341450081d4c02230f1499c7c04806f1308ac84e83aa132828c4c43b11340eb04cc3ae1338f0c4e07bb1300ee84da3b61358ec84d23be13780006921770d7843001003c15801086881f62c0838ca981be23e015800017713e8de007206b1238c4455e00b,
0x419255006f84f407a13b01e113455a32604892481ce06a00081b454603800680dc53c14314388fc4f8343142801c03c10f00400ec04638b08c930c2b037f03812dc09838306212ec1d638703892fc09a54b14b892405435a06889f04f42b101896585360710078e380e44c601a8dec0b64b300c8de40b04b100e02900000a1,
0x401e38e039131806a37b02d92cc03237902c12c40380a4000028400e5b80030df053a09f00496cc0083771529c7c04806f1308ac84e83aa132828c4c43b11340eb04cc3ae1338f0c4e07bb13000006921770d7843001026f03a960c29c34606e11f80da54e0928c48554108005041c552311157891803e241153091412c243,
0x46f829d04f8024b660041bb8a94e3e02403789845642741d509941462621d889a077226c0000d242ee1af0860a4809248101001a800231507e81b413e14200584f407a13b01e15f80e81410c304fc30a44d0a28d080c245f10180f056035a068965853632014a842c52444714d0c3c5261450081d4c02227c13d0ac4062071,
0x442601b26300d4148000050801cb700061be0a7413e0092d980106ee2a538f80900de26115909d075426505189887622681e189c00003490bb86bc4de0f80850a288421ec20c84ec63819318a008091020e24001240d400103683848f406c187011401026f2098a1821e008038803c7081a925e0870148000050801cb70006,
0x40125b30020ddc54a14500800ec0467530089c7c0482ab06a8ab41ac0a100396e000c37c14e86c44c63c31380ee84da3b21348eb84ce3ac1330ea84ca0a31310ac84e83b11340000692177145039c926091035000464e141036838401008323d01b04200121870a4041e082106820441608021505e02182921c701c80e200f,
0x4b700061be0a747862701dd09b47642691d7099c7582661d509941462621d889a05642740000d2435a26f00680e455003714f050c50e23f13e0d6823835308b8d2c2283470618d1418434306080f42d81ac00186bc4de1ab15586940b21a302b86a41601a7044931806a4bf02692dc0984b300c92c40384af01a029000009f,
0x43520b00d382245560d51568358b700061be0a7435a26f0d1846834a11b0d8898c5642740000d2435c1aa263829452400d01c8aa006e29e0a18a1c47e27c1ad04706a61171a5845068e0c31a283086860c101e85b098c03525f813496e04c259806496201c25780d014800004f83a428a01001d808c9680263a981a0142007,
0x42ee28a0bd89c8f0e2753dd89805642740000d2452a2a40528aac61e02b2578a20e3e03b2dc00186f829d15909d00003490d589bc0061a513f868c4fc0a501a86a435a1a70d6131c52a1ad13786c44c63c313800006921ae0d50a480061a9140869c5000a514906942361a308d06b44de1b113180006921ae0d5131c52a003,
0x42e010b0b890743cc41f0f3800021c31818d043021000514f003000a1ed00184e8a4c1b828e82540003150030c7801021114e80a8ea628a00009245360103a98a2800014514900e807626f0001d4c5141441a48a5400003b13780082f2030038803c2ea2790b989dc2e22760b789904f827a05200385620310d70a4835626f,
0x40000a50d78a902c6140005891003e13d08104ec1722410e11178292562100850c50e753145051452424914d800047c03c01b890848c13e1ad8a780fe20a009041801420d08f083c36610b01914a027a51c09d10601b0002006001453c109155001c03c10f004084c03600018a9c7862431818d04300102101908a8c014107,
0x46ee1101be00cc0e200f0ba89e42e62770b889d82de26413e09e856203115785ac95e034258807096601925a005496e04c25c886c9760eb25f813498007d26300d428a2923a98a2849229b01d89bc0de2610bd89c86922953c389d4f762601e189c077a26e1dd09b476c26b1da09a87642691d889a075c2671d60998754265,
0x463610c18c864462205618981b46a60d01a5833c68e0751a2810861e06c1a181d0916150243883090a20a23e83908fe0e62c78298b0e0a52c18288b020a023d8384afe09f087802000e01e0360004e3e02403582902ec00218a0a58b0a1310bc80c03560b11c701c87100931c381c47060c41c0869c6fe0701bd816c6f2058,
0x43622631a48a547622681d7099c75826600002944c800a0838aa42120f608585b464c09109d002c9241540a0858cb2e0d1122007c27a1011208a9c6b629e09f860848e0cc12184a08b01fd2ae02786a81332c8054c91a0901908a8c42229d01b00340722a80a18a1c01204501e81848262862238a6821a29011f89f063e195,
0x4754265051898814a26415909d077a26e1dc89b07622680000c806844ae18781c04ee28105289900001a913b0a0014a264000069c4d627f05289900001a513509f814a264000068c4c000e15909d0f7626005289900001af1348aace3e03b0d5000c35e2a40d6844835205d0d3817034a0590d1815c968015259806496201c,
0x402807013b8df400c5b90038e2402e5c500e8dd80085b2017828000009f00285ec4e434914a82944c83aa132828c4c42b213a0ef44dc3b113400006403422570c3c4f22890bb0a840d80010358188afe0cd0bc80c04f82a21be8018b720071c281d8b8207c1c4805cb8a01d1bb0010b6402f050000013e0050378984f0e275,
0x468427900105dc12017102005e411e17500c05cc06c48c01b85bc55848000a01c054030f13c8dd800838900b8df400c5b2017971403a5b9003828000009f00285ec4e434914a82944c82b213a0ea84ca3bd1370ec44d00a3131000064034225709dc00417102005dc0d817904785d403017301b123006e16f15611ec1c4480,
0x402c00706d0d084ee1a313006944d41af13486a44ec1a713586c44c61451490d2452a24914d80ec4de00019000f028427a000027c0520a105492c40584cc039828c4c40a51320eb04cc3c913880006c23440d689e44f20001900d084ee0030d680943562ae25709dc3622630d389ac3522760d789a434a26a0d18980000320,
0x435627913c800064003c13d0a1c47e0ae0a109e8ea628a0000c8007827901592bc5101aa00186b44f23450a1153419031113e8418014109027842c1f242404d90ac28232614e11245180081498c5419613d01e84ec07810d1478d8008e55106f113428630e14b891851a038006952850a03703c1190528447142043c01071f,
0x40003200a189f400417508685dc12017308705c408048b0a8923006e16f1560e181ae5c210e8e2402e5c50ab85e451634213b8dd80085b200482780000a101c85ec4e40a51320ef44dc0a31310ea84ca2b213a0ee84da00019013040e227c000028403409f00292d00bc4af144028c4c40a51320ec44d03aa1328000e3c315,
0x4afc04803600044e627803889f00d602e23d8a082f228b1c4805c6ec0042e2855cb6400904f000014203926004603580030d589e46a81ff18785ec62828322c860ce3e016003836888e1f41a109dc07827a03789845642741de89b8754265051898814a2640d1898034a26a0d789a43522760d389ac3622631a48a54ea628a,
0x44c81a313006944d41af13486a44ec1a713586c44c6145149000064027e00584f40a213b028112c0f244906d8d180b434401612c80964b001482780000a103f131823a13f029050407c35a070117c53044c03d80f04f414313e85145243ae1338eb04cc0a313102944c83c31380d2452a00019006b44f81cf13e0a7cb22212,
0x435627710b81b00025960e881ac05c27c04391ec50417914581c45323760020ac43b038f0220df400c5b2017972c09c5b9003828000030f015827c00a31513c92bc5101aa00186b44f835a070117c53014313e91300f603c13d0d084ee71f00b001c1b406f1309d4c51434914a8ac84e83aa1328f0c4e03b1134028c4c40a5,
0x406027c1510c3854032013f01bc4c278713a80006f83841c40d086ee0701318a608bc0e022601ec28a2921a48a540001421ad00f44c00030d8898c34e26b0d489d835e2690d289a83462600d589e40001ac13b89dce3e03b00006ac4f200005080e413e005260024895e28819009f87542651de89b814a264051898800071e,
0x407a26001c811c72a1371b081cc6b611d1c4805c6aa1181c281d86fa0062e8819899a0a926381f8b8a01d26080e4b8207c2dc801c88e2842320a502f627205289905642741d5099449229b0d609dc07626f1e489c47862701de89b877226c1d889a028a292000050814226905f05d854248d05381b000206b03115fc19a179,
0x40a213b028050407c13f029112c0f244906d91300f634401612c005234602d12c809609e00002844d21451490d2452a0a313102944c83ae13386b04ee3ac133000028403d13000082ee19c0ba80602f20bf0b984382e204024c086090001424600dc2de2ac038098c6ec0042d900bc65a27b2578094ad214a1a181e006c00d,
0x451c310064153028410f004112451810d1479c7c1dc31506584f407a13b01e0c3852e24614695441bc44d0a1952850a03800680f44c003703c0d180b43440160d0804a4b202592c00524ae00282780000a1134911c5081451490d2452a24914d80ec4de1ac13b8eb84ce3ac1330ea84ca0a313102944c80000a1098c01613d,
0x44ca0071351c7c4c000008589c44ba14213180f04e0000004899450e75314505084c623f132800007827000d9c7c4c000010989bc01071f130000021e26b00f1c7c4c000000389a85067531450d2452a14213180006282690571d4c514142131800047e26511f85084c600038f89800161410c004fc2fe44a0fb953c380313,
0x44e403c13802944c814213186b04ee3ae133828c4c42b213a0ef44dc3b1134000062607113c804842229d107847c41a11e18f84f0a5013d001003000a13910581fc84617320a02d042626f004899400e26a18a09a464027e38f898000031008389d812a210009147052220f056883415820b05590640642131378c504d2009,
0x44ca0071351c7c4c02131378c504d214213180f04e01ac13b8eb84ce0a313102944c83ba1368ac84e83bd1370ee44d83b113400002121760bc09e800417703685c408017500c05cc06c47f051923006e48000a05e41e816f1560df400c5b90038e2402e5c500e8de805a5b6054028000009f02592cc0b434703c912816e17b,
0x421217308405bc31c48a10811f829a06a00081b454237d00316e400e38503b17040f838900b971403a37a01696d815038606b97082ac0a0000027c0964b302d0d1c0f244a05b92fc18a3530a4115830231e14e884002420d0af082c2ba20f08f94a03e0004006000c1b242502781c44f231215505ec4e406f1308c804fc009,
0x40e22791bd00b47120172db02a0b8a01d050000013e04b259816868e07922502dc6242aa03789844fe27319009f8f0e27515909d075c2671de89b8146262052899035827701e09c0284263004899400e26a00004244da01313e80c04f608613c83cc4ee0f213a83c44e627813f89ccf0e27500001c02f226900105c4328175,
0x44f801324602f84f606913c82144ee08413a82bc7120172e280746f00272da03a014000004f80a496202c13989e00de26113f89cc64027e3c389d43582771d6099814626205289905642741de89b800034403805dc4ce2040350004b061c9036829c4f801324602f84f606913c82144ee08413a82bc2ec27a0bc89a44e6278,
0x400427d06705d420c17308285c43185800a611f029606a00081b454217713385e44d237d00316e400e38503b17040f838900b971403a37801396d01d00a0000027c0524b10161d4c51414213185ec4e406f13086b04ee3ac133028c4c40a51320ac84e83bd1370ee44d83b1134000068807013505300d40012c083380da0a7,
0x44c400008609844ec311130800020e26200105dc0ac17102005d403017301b11f414248c01b920002817907a05bc5580701350de004e38900b8df400c5b4074171403a5b9003828000009f01492c405834506d91202fc17b13900f04e00a51320ac84e83ac1330ef44dc3b1134028c4c41ac13b85084c600018889844be16e,
0x804842626f106898c416262108899841e26400009801060091329c7c4c010c13080004222660411c7c4c010c130800041e2640409c7c4c010c130800041a2630401c7c4c010c1308000416262005043c4d6109136842c4e2107]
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
    (rowVec 5 1) (rowVec 5 9) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 17) (rowVec 6 21) (by decide) (by decide)
    (rowVec 5 3) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 6) (rowVec 7 7) (by decide) (by decide)
    (rowVec 6 3) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [5, 6], Gate.mk GateOp.and [3, 7], Gate.mk GateOp.and [4, 7], Gate.mk GateOp.or [2, 8], Gate.mk GateOp.or [1, 9], Gate.mk GateOp.and [0, 11], Gate.mk GateOp.and [10, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96325__k8

theorem PEqualNP.Outside.V_meta_96325__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113480071538419769780062767845681889151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113480071538419769780062767845681889151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96325__k8.upper, PEqualNP.Outside.V_meta_96325__k8.lower_0⟩
