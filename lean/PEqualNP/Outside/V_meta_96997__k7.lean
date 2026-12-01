import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96997__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (113427455640312824290549375353555998719 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (64710840607 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (218455 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (511 : ℕ).testBit (tableIndex x)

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
0x4000000000000000000000002b815a0000000000000000000000015800001e00001560aa01d82a400002a03402a014e00000000000000000000000000000000000000000000000000000a601d019c0cc00000000000000000000294148029051800000000000000a000003903281900c603800980300040050018010010001,
0x416a02d01602d000000000000ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016600000000000000000000000000000000000000000000002c8000000000000000000000002c4000000000000000000000000000d40b003482bc0000000000000000000,
0x4178000000000000000000001c80000710200000000070000000017600003780fc00000000000b800000000002e80dc03e01e81b40d800000000000000000000000000000000000000000005c80000000000000000000000000000000000005c00000000000000000000000000000000000000000000000b703580000000b6,
0x418800000000000000000000000000000000000000000002201d81860000000308000000000007c18204306000000000bf00001d400007400f002c00000000000000000000000000000000000000000000000002f800000000000000000000000000000000000000000000000001cc0000bd02100000820000000000000000,
0x400007903c032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031c0000450000000000000000031805e00000000000000000000000000000000000000000000000000000000000000000000000000000000006281dc000000,
0x40000000000000000000000000000000000000001b0000000000000000000000001ae0d6000000000000000003540000000000000000000000000000000006a034c1a40d100000001a00cf06703340000000000000000000000000000000000000000000cc00000000000000000000000000065800019400000001e8192000,
0x400000007600000000eb07503a41d000007383981ca0e40718388000000000000000000000000000000000000000000000000000008e00003f80000000000000000000000000000000000002301f800007d00000001c207c00003801be0de00003741b807b06d83680000000000000000000000000000000000000001b2000,
0x41fc0fd000008404000000003f00920fb07d00000000000000000000000000000000000000000000000f900000001f000000000000000000000000000000000000000000000003dc00000007b03d400000000000001e800000003cc00000000000000000f200000001e208100000001e000007781200000ee0768000000080,
0x40000000418130000000000041c20c0000000000000022000012c000000000000020a0000250000000000082040c20410100000500000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000003fc0000000000000000000000000001c082,
0x4000110000043c000000000043821a0890000430216000000000011004f018821c21408604280000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027042400000000000000000000268000000000000000000000000000001080000000000000108,
0x40001180000000000000000000000000008b8458000000000000022a00000000002280000000000000000000000000000000000cc000113000000000000f00000c8000000000000000000000000000000000000000000000000000000000000000000001120000444000000000000000000000000000000000000000000000,
0x40001230000000000000000000000000000000000000000000000000122000048411c000011848000011f08f00000a008d0460000000000045847423808a0000000000000000000000000000000000000000000000236000000000000000000000000000000000000000000000000000000008d04640000000000000000000,
0x4048000000000000000000000000aa1280000000000000000000000000000b0000000000000000000000002a005400000000000000000000298148000000000049c00000000000d00200000000000000051000000024c000000049400000000000000000000000000000000000000000000000000000000000000000000124,
0x4000000000000000000000004b400000009601640000000000000000000000000000000000000000000350000000256058000000000000000b84a800002502b8000000000005000000008f000000000000002b0000000000000000000000000000002520000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000009d00000000000000000000000000000000000009c80000000000000000000138000000000000000004dc000000000000000000009b0000000000000000026a134000000026613209884c025e00009700000000260488240000000000000000000000c00000000000000000000000,
0x413605c04d02640b609802d025c12c03604a803412814c0a580642941490a400000001470a30514288000000050c01200700300000000930a1050400000000000000000000a000000000000000000000000000000000000009f80000000000000000000000000000000013e000000000000004904f42780000000000276000,
0x42c4161000000004e06200e00480360000b001840c003700d0000000000000057c2bc15d0000000000000000000000001102f85702b615a0ac800000000000000000001580ab85580001550aa00002a6000000000000000000000000bc05d0a905441440a10a8053c1400000a7027c00009e0a68000000000000000013a09c,
0x85942c8163000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x426c4be0b3000058416c09a92f82cc00016005ac2664be0b3000057c16a0a4977c2ca00010185a42905df0b280002761680a3977c2ca000035859c2825df0b2800097c16609d92e825c26c08592f42780060490a7823e4bf04895e80300380a10b402525ac0a501a828c4b309792d42604b709892e42644c109a0000bbe165,
0x4b5a1f70bb00dc3fa1030fd84083f21010fb84004020950ff8250af401810185a40005ad23605982804be0b300005ba17509f92f82cc00016d85d027c4be0b300005ae17309e92f82cc00016985c81224be0b300005a217109d12f82cc00016705c02724be0b3000059416f09c12f82cc00016305b826e4be0b3000058816d,
0x40d800303380cc26a156099855089e0e809c80d426e00c2bd00600d202523605983ee17609d85a058416c035859c57c16a2ef85945ba17500016b43f217700a0e2005a06c00184b800206701984d42aa1330a984c42a444f07384e406a13700615e803006901291b02cc2c00b581ac2ce13b0b40af82d45df0b28b742ea000,
0x4128137006080412a13901a95e803013b0b40b382e006b0b38af82d42030b48b742ea0002d685e400213302004c402212f00d0e3c04606c001819c0661350ab913c1d213901a84dc01857a00c01a404a46c0b307dc2ec1f90bb84ec2d02c60b701ac2ce2be0b5177c2ca2dd0ba8000b5a1fb0bc000426206f0978068716015,
0x438a0e10e785dc0001cc21d05a406e1ff02f07f42b61fb0ad07e42b21f70ac04e02ba2030b4977c2ca5ad0bc80004001780a296b42f20000e785dc2885ad0bc800020e1760a196b42f200001c859800213500504cc03613100884bc03439700481b0006067019913c1d41fc01b87ec2f01f90bb87dc2ec06901291b02cc1ff,
0x473001603600400721662ef859440017816885c458c16e00004e439217c00380d409e03708b10bc1bc42006a00ec0382910388e2c02a29e00f0e6002c06c00800e42cc5df0b288002f02d10b88b082d800009c871c2f6004081827c20209e07f82741fa14c08385d8b5a17900000e82081c50bd00483960e40e4838c38e0e2,
0x411a36604600d000e037045040c14042c03d07280241c50bd07341261050a580ec03829d03a0e5c01229e00f0e6002c2a00218e6806806c008071c2f61c90be041c2ec0390b316b42f21cf0bb977c2ca2000bc0b4c2e42d10b88b382e000009c95ec2fa00701a813c06e119217837c8480d701d807052a0721c7808c53c01e,
0x4194002001843400a106068816c19e05a06681647fe0c91f6031800e005069801800057a13689bc4b81930be002c3320cf0cb833832a0cd0c9833000019a20405ec0241cb02e07141421040ae04dc04c06c008071c2f61c90be15ec2fa1cf0bb96b42f25df0b288002f00000ff04e439817e00203f40d410101603fc056368,
0x474802e21d039840017816e85d40001cd01b819c26e2790c0800426e07009a818426601b098804425e01a1c580543f201f0fd80803ee0ef0fe820027616816105b000013812f91848a606d0c0041400817d192009c0000060c909bc4b80cb0bf800000610c004857866e03b00000184de192002032c2fa08819a02a0010000,
0x426206c09781ac72c0551c701507140531c4014470c00f00380141a600620405ec3360082bd824c27616816705c058c16e16105b058016b15f05a80001cd01b84e00ce1830188d000d0002000033000400904183441480cf051832c144007002834c00c00500710202f619b0040000af425f13c0c9c304049236823c554050,
0x451e1390c2000425e02d09b809826a061099806c2620111c480500d8003033860c3f201f0fd808027616816005ac0d6167000073406e06823087f03fc1380c0800819e039065809c1a2029195813464a04b19980c0010000001820819a028193860800a00e13c86044d401d13101044bc03f12e00f826c00109a80f426603c,
0x40a44510238a3c30a2000bc0b002d606b0b38b082d80000e680dc0d0461148861000212f01684dc0dc13503084cc0361310088e2402825c07681b00061fe0c0819c3061390c207f41d845007707e403e1fb01004ec2d02c00b581ac2ce2000bc000039a037034118451e18500a0e2017406c0080b002d65df0b288002f0000,
0x426412e14e860417826207a84d80021fe0c087f41e813903911581ec38f01184c40221f900f84cc0361fb01004bc0341f703f84d401439700481b0006067029114408e28f0c284ec2d02000bc0b002d606b0b38b382e02c60b7000039a037034118452a18007807f830225f0c007f410013903891481e238b00a81b0006067,
0x453a18108082c86ba11814a86001fe0b11ac8454522184097806826601b09880440d800307e82c00ce0520fb81fc6ae113228811c51e1850fd80803f201f08385d8b5a179035859c58016b10005e00001cd01b81a08c218607c87f804c26b03984d800213903a11781f61350050e5c01213b0b408002f02ce0b800000da130,
0x430a0fd0ff00984d804209b000427201e14f803473001609a802872e00909d85a040017816705c05a217100004c826012e036918030804209b00044da0e009c807885e11e14f80348c21861cc005826a00a1cb802427616810005e059c17016885c400003703404c826012e036873430000408180a820a05d1b28470076114,
0x425c16f0bf07fc0bc13800084dc30a1cd0c0072c0f442d04504d401429d0c08e5c0125df0b284ec2d02ce0b8000006e06809904c025c06d0b680483920d80e3835838a0d5214846884611714c83e05260f322d83dc8aa0f20ff00984ce0bd13082ec71a1271c984a039e17710005e059416f16205b40000370368728398137,
0x430400500709e405c4080bd8e9411e19b004034c00c00700291b009257b00609a803a262020897807e25c01f0aa80a013600090e82d213501e873430639602a8e380a838a0298e200a238600784e402006600181b42da06b0b3977c2ca2be0b50b002d62c20b60b182dc2ce0b804ec2d02000bc0b742ea00003404c806e130,
0x457c16a16305b80d616700001a006e12e098060800606d00a819c01e38a0378e1c0d806b0b38b082d82be0b500000d01310c0000c0da014033803c71002d1c381ac0d616716005ac57c16a00001a025e16f0b7800006e06809904c025c16d001033c0720cb013834405232b0268c9409633301800200000030410334050327,
0x40ba10400207302d210105b83fc16c03b011040c1680fd05990ec0a036d0918da424236708e8aac0922a507f8a841fc29f00691b404a467095918c25446101201a02da5ad0bc841c2ec2000bc0b742ea2d70b98b4c2e42d10b8800006e1820c104c430012f0b7800006e0680b6800c0da023033803c71c0401c380f026416d,
0x45a217100001a451a1c70bd02e06e012407e001007417a082828420609f08082781fe09d08385d8b5a1790000aa038a16d05a8410008366011040c0c010102f83fc06c0fd00c80e800e03501907141ba1c903f072c0fa1c703e10741a642f03d90d408c431022841c2ec0390b300dc30400014f09b84e426c12d0a3439a169,
0x420a151081853c83a0d114f80348c20240e285b4552013235805c38e17a08385d807216601b8608b5a17916d85d040017816885c4000069146872430602b07f00106cc02207e806407400701a80c820a150081853820214d20e834053e00d230809038a16d154804c8d601708385d807216601b8608b5a17916d85d0400178,
0x414a32301c03400040cb0c3033430a000003034800825a067098c31000000180bc012021199819c646064000001800825a135833c30e00000181300120211958194646062000001800825a131832c30c00000181300120211958198646063000001800825a131833430a02c08000106cc02207f80d81fa01901d001c06a032,
0x481017b0cd8020af600c0e285b4552013235805c59c17010005e020e17601c859806e1822d685e439e17715f05a85b617416e85d45a217116b85cc5a617200001a426e3860c4800819a06806582b80000d20670340680186000000c0620090108d000d232301c001401c00013c001881225a0688614000003026002404232b,
0x401000000180c468018606886144c6188067861c4d401d1cb02388be04814e822c6c802a081001020205f07f80d81fa01901d001c06a032082817083a0d20e500483921830e385e839a16914603ac4b60b9227049853e00d23080904de0751cd815c4e60761cf81604da0c01cc815800e005069801800a00e13c80b874a090,
0x42e2000034873039403b0c1822c0740a01b200a820400408085901fe16307e858820a05c2d685e420e17600015e81a229d0e6072c2d218606782bc6820310010000012169002803800026e13909e000c0d220483402f400206682b419e0ab06580ec67411119b043c00026e13903481a00090b4800819a0660658194654108,
0x42e62d30b90b442e200009904c025c13803485a40241c906d071c1b242c04480d000e03b0c1872c2d21c50b68aa402646b00b873c2ee0390b300dc3042db0ba08002f000003495e81a229d0e6061400810101603fc0561050af8d9804410303003f403229f00691840481c50b68aa402646b00b841c2ec2db0ba08002f02d1,
0x408a1cc0c28a7009045e0470e5c03a26b01800200000030820cc805232301c03402f425a0368e183121c50b6801401c4080bd866c0100d3003001c00a27901709cc0ec26f03a95ec0181360008aa402613505f8e9412046b00b8e7c0b039b02b8e640ac1070bb00e42cc0370c108002f02ce0b804ec2d02dd0ba8b6c2e82d7,
0x42da0002bd096c4ba26b06585e80040cf03203340c60cb03100001a40d019185dc0040cf033833414e0cb05300001a40d019985d0138198005802406019704d865413419302d8cc805219b0040000af426b06885b400810102f83fc06c1050b0040c0c00fd00c80e800e03504487240fc1cb03e871c0f842d06d90d408c431,
0x400013209804b80d8183005866408819703b8fa80943fa042865412e004000002410619302c8c98050007002866c0100030178ccc2e83230bb834c00c0d10b68000af425b12f89ac19a17b005866408819703b865418e3ea0250fe810a19304b00100000090258c9004e007002866c0100030178ccc2e83230bb834c00c0d1,
0x401204d0ca826032605a19500e419c00206685ec19617a19185dc00602f19985d01a216d0cd80201a600600380144d401d13101044bc03f12e00f84b406d2bd803026c00109a80f472c0551c701507140531c4014470c00f033000c0d216909c804027616816705c058c16e16105b058016b15f05a80d61672ef8594400178,
0x40540fd03504040580ff0158d942363680468d9811810502e80d000e42c06e00ec0382a002187302fc13800084dc0e61ff07d0e680681350050e5c01245f0240a7430229e040918030806c0c1841c2ec5ad0bc80e42cc0370c104ec2d02000bc0b382e02d30b9000026413009709ac2d20440cc002c7d404a0cb8264008000,
0x41a057a0040338326179001032c0760cd01d0cd821c3340850ffc1943fd03c80001a00d213689bc19c0050cb85dc1580ca0010ce82200cd04b900c1960d300300001a057a00409cc19c0050ca85d81083fa03c0010000198005800c09c19704c865413019302d0cd4152007002866c01000013515e801026d06785b4008103,
0x42fc1ff02f0e6806839e096001c00a19b004002410c3330ba034c00c0390b300dc3045df0b28b5c2e62d30b900000da29f1350340af41390bb800000608700285dc7fa079000034000c0d200409b44de0ce0cb85d800000304380142ec3fd064001c00a00006815e801026d139833832a17a001032c12c0cd02c834c00c000,
0x40681350050e5c01229e040918030806c0c189ac2d213b0b408002f02ce0b80b4c2e42d10b88b082d82c00b580002641300970340af416501d0330004334027032c2fa00200000141083fa03c06600161970bb06542f41930bc833c2da27202309b808a26c03d90d024443009010b809e03400380ec0382a40620a800861cc,
0x42ca19b00415ec12400708489ac2d213500511803083a40968e5c01206c0c18b382e02dd0ba84ec2d00370c100e42cc00009904c025c16b000000c09c0050838cd407432601403300040cf0b6832c2fe1930be09b818426c021097c0e025d03704d80021390bb802410c3330ba034c00c0070028e2402838b00a8e6002c39a,
0x471c16601e04c82d20001c385942ca12f0b304c42d000009905a40ae0680c00e681822d30b9000026216802b01a02de39805f0b442e200009785982d600009904c025c16509280d000e43b0728aa818a03b00e07302fc1ff07e04e000226d04409e42241370b08020138198005865c13619504d064c0b63400348cd01540d0,
0x200303685940d616703485980ce16900005a00b02d70b98e782d000003485980462c60b70e382cc000036859401e2be0b50e1c2ca00003385a41861320b4800073c16802004c82d2000]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 2) (rowVec 5 3) (by decide) (by decide)
    (rowVec 4 9) (rowVec 4 0) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 4) (rowVec 6 5) (by decide) (by decide)
    (rowVec 5 3) (rowVec 5 0) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 10) (rowVec 7 11) (by decide) (by decide)
    (rowVec 6 5) (rowVec 6 0) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [2, 6], Gate.mk GateOp.or [3, 4], Gate.mk GateOp.or [5, 8], Gate.mk GateOp.or [1, 7], Gate.mk GateOp.and [9, 10], Gate.mk GateOp.and [0, 11], Gate.mk GateOp.not [12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96997__k7

theorem PEqualNP.Outside.V_meta_96997__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113427455640312824290549375353555998719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (113427455640312824290549375353555998719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96997__k7.upper, PEqualNP.Outside.V_meta_96997__k7.lower_0⟩
