import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98859__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282366920938463463350612242980716544 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18446744073701720192 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4294965896 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (64136 : ℕ).testBit (tableIndex x)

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
0x400000000000000000000000000060000000000000000000000001b600006d0000000000032000000000000003641b00000000000000000000018c1ae0000000000000000000000000000000000000000000000358000097000000000009606a800012a0d406980bc00009406903441a0062007808c0020170020008006007,
0x41c80e304d838800000000001ac00000000000000000000000384000000000000000000000003800000000000000000000000000000000000000000d400000000001be00003480e41bc06800000000000000000268000000000026400000000000e000000006e819c1300660328000000000000000000000000000001b8000,
0x40000280048020000000000000000001c000000000001900000000000000090000000000000006000000007580e81d406e03681b0140000000000000000007483a0000000000027c13c09d04e000000000000000000000000000000000000000039c08e0000000000000000000000000000000003980000e50000000000000,
0x40000000058000000000000000000000000000000000000000078000000000000000000007700001da01d00000000140000000000000024000006c00000000000001d80000000000000000000000000000000000a4000000000000000000000000000000000000000000000000000000004800000000340000000000000000,
0x40000700000000000000000000000000000000001ec0000000000000000000000000000007a800000000003783d000000000000000000a300000000000000000288000000000000000000007980001e4000000000000000000003c40000a1078000000000000000000000000000000000000000000000000000003bc020000,
0x400000000000000000000000000000000000000000000000000000e204a01501240000000000404000000000000000000008000000000000000000000000000000000000000000001fe0fe07e83f00000000000000000000000000000000000000000000fb07d000000000000000000000f900000001f000000000001ee000,
0x40000ab000000000000000000000000000000000000000000000000004b00002a821000008380000000000000000000000000000020c00000002a400000000000000000000000000000105000000000000000000002080a8000040c14e000000029814a1020000000000000000000000000000000000000a40000000000000,
0x4000000000000021c00000000f00000000000434000000000000000000000000000000000000000000073000000000000000000000000000000000000000000000000000000000ec00000000000002180000000000000020000000021610a000000000007200000000000000000424000000012800000000000000000000ac,
0x400000008c045c09807500002bc07c00000000000001160130000000000000000022a00000000000000000000000000000000045015c000056844c2241110880000000000000000000000000000000000000188000000000000000021e0000000000000000000000000000000001d00000000000000000000000000000003d,
0x40000b4000000024400000004840000000900000000000000000023e0b3000047800000003b800000000008e800000000000000000000000000000000076000000023811b000000000000000000000000000000000000000000000000000008d000000000000002c80000000000000000000026846400000001900001620b0,
0x408212b09504a40f202b000000000000009402e0000000000000016e000000049c08000000000000000b6027000000000000000000f000000000000001260000000000000000000024a0000000000000000092000000000000000000000000000000000123000000000000000002d407e00000000000000000000000000000,
0x40000bd02780000000000000000000000000000000000000000002640bc0000000000000000000026200009804bc0f80bb000000000000005d01ec0000000000000000000000000025c0000000000000000000000017212d000000000000000000000000000000000000000000000000000000001e800000000004b0000000,
0x4000000000000006a014000000000000000000000fe000000000003e00c0000000000000011004c0680000000000000000000008402207e000000000002c028000017e0330000000000000000000000000009b000000000009a800000000009a00000fa00005f00000000000000000000000000000000000000004cc000000,
0x40000000000000000000000000000004200000000000c0007000000000000000000000000000000000000000000000002d04200000001380000000106000000000010400d0000000000000029005410200000004dc000000000000000000000000000000000000000000051040000000000000000000000000000000000000,
0x4000000000000000013c00000000000000000318000000000000018a000000000000013b000000000013a000000000000000000000000000000310000000000016c10c00000001680b20c300000000b00c200000000ae04302b01540a80c100000000000000000000000000042800000013900000000000530000000000000,
0x40001500a7853829a14c047823819614b023011429408d0a48520000000000000000008c0458328114000044822028e06006485180be145003021c00014402f032008814300000000ba1420a0850000000002e009c00a036000000005c13f00004f800000000004f4000000000000000000000000000000c70000000000000,
0x4000091000000000000000000000000000000000000000000000000000000000000000000af0574000000000057000015b06781840000000000000000000000000012003700b03382b40000000000000000000000019a0cc0ac85602ae000000000000000000000002ac1550aa00002a615200005440000000000000000000,
0x10b085801260000000000000000000000000000000000000000000000000000000000000000015f04900000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42c400009a81b426615a098833825e0601c300ac0d800103481440ce01e22f04308aa10a0fe018427205e100851426e0050ff85105880851678310276043101831cbbe05c035813c57e04225f014c97605412d009400c02d2bd017497a055146013407005b260816896a057259815897205925b81600005ad0fb07e03f4161,
0x40ac4b902c92dc0b00002d687d82c200009981b02620ce097818070c02b03600040d2034033807826a15522b042c8aa1090fd058427205e09b8014588085163830c2760432ef81700d604f15f810897c05325d81504b402500300b4af405d25e815451804d01c016c98205a25a815c96605625c816496e05800016b43ec1f8,
0x40bc57a02e80e00b64b702c12e40b24b302b12d40ae4c102d0000b5a16200004c40d612f0300e1805606c000819c10206901084d42a81330a9118421a45208407e02c413902f04dc00a2c30610b4018a13b021977c0b806b0278afc0844be02992ec0a825a012801805a57a02e92f40aa28c02680e00b64c102d12d40ae4b3,
0x42ca00025f05982865ad0b10000bbe1650a096b42c40000e785902805ad0b1000020e16309f96b42c400001c858405638704f81b000212e000019c17e06901004d42a61330a884c42a046708711401561f60b084ec0865df02e01ac09e2d60630b041822bf02112f80a64bb02a096804a4bd02a84dc00a0060168a3009a139,
0x42cc00016985cc18a4be0b300005a017206212f82cc00016785c42744be0b3000059817009c92f82cc00016585bc1864be0b3000058e16e04292f82cc00016205b41844be0b3000058616c06092f82cc00016085ac0844be0b3000057e16a063977c2ca00010185a40865df0b280002761680a1177c2ca000035859c27c5df,
0x4010006065000c0060b400282b81a2089067821c19a05f20183e47d80a1069801000025c13715e800c2730c985e004419907f065c1fa19507e064c1f60000cd10202ee0160828370206066080825c1fe06507e819020e16300009686aa16609e92f82cc00016e05d82784be0b300005b417506312f82cc00016b05d02764be,
0x44d426e2bd001807429f149864887217b001833c1b40cd01b032c02a336059802000c00508c800c0980d10450fc81e83f1079834c00800013109b8af40060c909843281970bd000c19a0d8065805466411d004001800611e00282c01a20c906782207fa0f61f702881a600400009784d457a00306484da1950bc82cc66e0d9,
0x420614a08085241fe14807e851cb5a162083858c00003a0e285f00060d1031033c11e0cd01b032c02a32e03a802000c00503b000c0983fa0378fc40dc198011065c2f41950bc89b014e260024873001c1c7053072c0521c902410b80f642203c00d0004037099871420c0d3002066c04c1cf0b200e42c200015409784c4266,
0x409c42e03d90880f003400100dc07e36d0230d5806e28f012114404025d0088e2402025f00d8e2c0242630238e3c0262670140e4c0a026b0118e5c02826f00e8e6c05857b00287142f82d60ba073c2c80390b08b4c2e62cf0b88b2c2de2c70b70b0c2d82c10b580000d220109b8aa04ee00601d0a7c5260fd0be805820a14b,
0x400c03a14f83f430000e0e6853c39614e0e4853438e14c0e285f039e1642d6858800003a08285fc00403703d00d40543640350d6c0d00390b0800053803a149840c2fc00201b81e406a02a1ae01a46b603801c858400029401d0a4c20217b0bc06482f627200790e009439e020873001c467018071c14c1cb01487240902a5,
0x467602f19200b8326178065000c4e400f068824819e091066824073c0410e681c08ce030130009c846128152813871807e01a00088aa01f01b80fc52617d1b681186b40671ab00dc51e02422880804ba0111c480404de01d1cd80b01a60042bd801420a17f16b05d058816d01c85845a617316085ac00006910084dc550277,
0x45ac17416805c807216116985cc58216b00001a440213715409dc00c03a07e86080f843802500d00041cc00700dc0f41cb047072411a1c70650dc013c36403507142f80390b0873c2c85ad0b100005382a813b80e820618100100d417403703c8d9c1c435c03480e42c200014a00e853e1010be801800603e00280f4012015,
0x4b5a1620000a4055027701d03fc30000600180f800a03d004805467602f19200b8326178065000c4e400f068824819e091066824073c0410e6840c8ce030136007085e12e152813873008201a00088c203c01b80fc53e1801b681186cc0e11ab00dc51e02422880804ba0111c480404de01d1cd80b01a60042bd801420a17f,
0x4744138097805c7120100988060716012099806471e01309a806872e01403400040da02b033814839e16401c8584b5a162083858c27616816785c45b4175035859c57e16a16385b858616c16085ac00046a1c304e030600e0e681283960a90e4841c87207c01a000806e0b70e382306e009c1ac026438a17c0e78590072161,
0x42d25df0b28b042d606b0b38afc2d42da0ba80008d43860b3003839a04a0e582a487207c01a000806e0790e4811438e0441b802746b806908000581fe18007e860820618108285fc38a17c01d82d46aa16600380944ec0ef12d80e455211314e80ec52a03a14881c451a0aa09b00004000cd22782f88a602122b80d08be051,
0x40ca0fd0320d500ee03400100dc26a3720c084142fe1070b180e42c200014680e8554100081060802c0ff07403f41ce1070b180002081000810dc830200201b84b406a0771b103806aa09701c858400028d01d0a6820218003088041981ff06584e03061f7055914404006800081b40561f908807ec2221fd089019c0a4203,
0x426206b097827c70c166033814827616816e05d85b4175035859c57e16a00011a82e000201b84bc06a0771b3038c6aa066081060820218015583c853e0ed14d83ac07615d14603a872a1361cc84dc74a0c003600040d20321c305980ce05201c85845b817616d05d40d616715f85a85a017216605c000046a09c860402c0ff,
0x48d41700fb859840616900004e42ee01608181981fe06507e819020e16300004102003550bb043c8d417000007dc2cc003068824c19e0d106683401960cf191045000400600284948101770cd80981a600400384904f20f10048570af600513b82804b40e909b00002721811d2830074608403600040d203209a81b426606c,
0x42d8000034873406a3980b302b03fc15b13b828026c00009a81b426606c09881ac25e0601d1821070c02b23505c027616809c85dc3ee16616d05d457e16a00001b43000ad23505c04001650000aa02d20cd2d6858827217700008002ca0841d103c00d80cc15402b44000610ff832c3fa1580fd855c3f215616d05d4bbe165,
0x471601209a806872e014099806471e013097805c71201010005945ac17416085ac58e16e16785c427217709d85a058616c00001a439a0351cf05d40f642f0538a7807826d076118010413600004c403038b00904d403439700a04cc03238f00984bc02e38900808002ca2d00b90b042d62c70b70b3c2e21390bb84ec2d02c3,
0x470e03206980103360262bd801426c000098806071601209a806872e014099806471e013097805c71201003400040ce01e22a807c07216116085ac0da180035859c58816d100059458e16e16785c427217709d85a058616c15f85a85a617316585bc00003a14907343020bc21a841454803013983b88cc04109b0000262018,
0x457e16a16985cc59616f00011503241940c1000c1a2062067823c19a036065805465c075004001800a07600181307f406f1f881b83300220cb85e832a1790c985e04e400f1cf05d44d801c1cc059806800201b84a884407012e80444be01b131811c4ce0281c981404d6023137807473602c130009c71807e00380944b6039,
0x400604c1fd01bc7e206e0cc008832e17a131811c4ce0281c981404d6023137807473602c130009c71807e00380944b60391c380c81a60040cd8098af600509b00002620181c5804826a01a1cb80502660191c7804c25e0171c480400d0001033807858216b03686000d616716205b458e16e16785c427217709d85a058616c,
0x404626f00e8e6c058007012896c072387019034c00857b00284d800013100c0e2c02413500d0e5c02813300c8e3c02612f00b8e24020068000819c03c2c10b581b430006b0b38b102da2c70b70b3c2e21390bb84ec2d02c30b60afc2d42d30b980008a82730c1800c1a2062067823c19a036065805465c075004001800a076,
0x425e0171c480400d000103380788aa01f0e78590b5a162083858c55016910005940da180035859c58816d16b05d058216b16385b859e17109c85dc27616816185b000003a0800a4806a18400183340c60cb00a8cd023e008003000c16800505809b42f20d1064833c11040307d0fb81441940c1064c2f025d008897c03626b,
0x453a03b22f81440d000103380788aa01f08285fc20e16301c858440016516785c40d6167036860058816d00000e82002920c2803839608e0e4823420401607f839838e0a81b601388680bc07e826c6e00bd0e285f020a17f0e68604548030233010473e00f139860c26c000098806071601209a806872e014099806471e013,
0x419a186003000c07c00501e802402a33b0178c9005c272007801c06225f00d84d80001310048e6001813500404cc00e38c00584bc01439e0068e2c06606600081a40422c30b601b430006b0b38b582e82c40b684e42ee13b0b40b402e400022986484b80cb0c2005820606a07f83741fa0671b281e86b612901b000806a184,
0x400c00508d000c2300090258cb81ac32906a8c941a6000133098400c25c067861c00c003059001415e00901b0cd40c632604a89b0038007018897c03613600004c401239800604d40101330038e3001612f0050e7801a38b01981980020690108b0c2d806d0c001ac2ce2d60ba0b102da1390bb84ec2d02d00b900008a6194,
0x40ce1cd12e861011619801100240961970450c941280d0001833c30e0cb0c2098004e007018897c03638b019834c00819b01315ec00a13600004c401239800604d40101330038e3001612f0050e7801a06600081a40420cd0c30b582e806d0c001ac2ce2c30b60b102da1390bb84ec2d02d00b900008a62660c906504b8188,
0x401439e0068e2c06606600081a40421cf0b20b0c2d806d0c001ac2ce2d60ba0b102da1390bb84ec2d02d00b900003880370e3114c4cc26e0e410b031202414704988a207d20f03fc71001109b00002620091cc003026a008099801c71800b097802873c00d100059458216b16b05d058816d09c85dc27616816805c8000037,
0x401239800604d40101330038e3001612f0050e7801a38b01981980020690108b0c2d806d0c001ac2ce2d60ba0b102da1390bb84ec2d02d00b900008a626613709a84b818a0bc86503101930bc097430826b052873001c1cb08095ec00a26c00e09c801e007018897c03613600004c401239800604d40101330038e3001612f,
0x4038272007801c06225f00d8e2c0660d3002066c04c57b00284d80001310048e6001813500404cc00e38c00584bc01439e00681980020690108b582e806d0c001ac2ce2c30b60b102da1390bb84ec2d02d00b900008a626613709a819c0d00c906202f21940c4064c2f057b00289b0038272007801c06225f00d84d8000131,
0x40e44520388a801762980960a4016e1c70460da01c836704d0d801be35804c87142f81050bf8b3c2e22000b284ec2d01390bb8b4c2e62cb0b78b582e82d00b90b102da06b0b381b43002c30b616b42c400001d00dc1fe186011065c1ea19907c0fdc2363ff090801000c00301f002402a33b01783280060cd0c306542f226c,
0x400c25c139864819618808b002019032401703280060cd02f864831025c0c503442be0cf0af073414826b0118e5c10045e01d8a7017242c0c4834c0081c908115ec00a26f00e899c05042e09804d800012f0050a7807813100484d40101330038e6c10639303f8e7801a4600408e6001838c005819800206901091880e645a,
0x40961970450c941280d000183343141950bc897c2004210938a440e24530c4833c30e00701a834c00819b01315ec10c42d05208002ca0000e200dc38c1c80e689844b826e13689a83240ca133062c00c003059001415e00901b0cd40c632604a800000c26d12f065019a18a003000c07c00501e802402a33b0178c9005c000,
0x47360831cf003473000c1c6002c0cc00100380d40d20512bd82188c407313001248bc03b0e600385400bb211010053817e0e5823839208d0e383286d00e51ad81a038a17c100059459616f09d85a027217716785c45a617316b05d05a017216205b40d6167036860039e1642d6858800003a14980dc2061890458660044009,
0x40fe4280518e4805013600004c401239800604d40101330038e3001612f0050e7801a2000b28b2c2de2d60ba0b102da1390bb84ec2d02d00b9000006e0670e6899c2fc07214c02e08b607f214028c724028133062c1961880c985e04d6023139003c4d801c137807426c000097802826200909a80202660071cb82004ba184,
0x471800b097802873c00d100059459e17116b05d058816d09c85dc27616816805c80001c401b819c4b81c60c9073431a07315004c48c6083218041073401d09b00002620091cc003026a008099801c71800b097802873c00d10005945a617316b05d058816d09c85dc27616816805c800003703387344de18c0390a6017045b,
0x401439e0068198002069010114004828e01f8d5806e2d60ba01b430006b0b38b042d62000b28b102da1390bb84ec2d02d00b9000007403707e86482fc03b14e02e48be080216029472c023135062c4de18c13385f839204821101c04c00271360070196188139003c00e0352bd801426c000098802473000c09a8020266007,
0x42fe2920c284ec2d01390bb8b042d62d60ba0b402e42c40b681ac2ce06d0c008002ca1070b1800007410001b862c0060d1049033c1220cd048073431a0cb0c407142f81050bf89c801e25d0088e240fa1c705410d02642a4018119817e36d023001c06a0d300215ec00a13600004c401239800604d40101330038e3001612f,
0x407216100000e820017e0588ca012c0080030328006003090001415c26e0bc03441120cf04383340be3ff07b8fb01421920bf034c00800701a8974022272007898004e57b00284d800012f00504c401213500404cc00e38903e8e7801a3980060e3001606600081a40404500120a3807e35601b83f002c1030c483fc30c105,
0x400e03503382044c00492bd82188c203c0e6003853e0ba0e382306ce09a07f00582060680e580a439204807e826c6b402a21101e06e00bd01a000806e18b149061438a17c08285fc27616809c85dc5a617316785c459616f16385b858616c16085ac57e16a035859c0da18016805c84001650e78590b5a162083858c550169,
0x43240ca12e0a482cc115004022c6460930cc00881a00030cb85e819a18a0ca85e41961880c985e019e18713780744d602313380a04c604712f806c4b603912e80444e400f136007026c00009a8068266019098806025e0171cf05d47301661cd80b072e0141c9814071e0131c580487120101c380c80d00010cd80981a6004,
0x4052066000908808006901a00d800445601d00d40542940bd8a482cc1c50be0d6c0701c7022072408a1000bf073c2c806b0b381b43002c70b700e42c22000b296b42c400001d064819425c0b7812c010146192834819800306782201a21600ca060839a18122a807c20a17f08005f81a60042bd80b400e074100059400003a,
0x4526166100059458816d03686000d616716085ac58616c16385b859e17109c85dc27616800000e84ba17300707343081cb014819800242202001a406803600111580740350150a502f61c50be0d6c0701c7022072408a1000bf073c2c806b0b381b43002c70b700e42c22000b296b42c400001d0974526166007073431a1cb,
0x420a17f08005f8af602d12f845c64e0d413584706660d70ff82b04ee123001001800a03d19200b801201500381d067e0db06505bc4ba17310005945a017216385b80d6167036860058816d23505c000003a0c90a482cc00009a8068266019098806026e011097805c72e0141c7804c7160121c480400d000103380788aa01f,
0x4074166007073431a1cb014819800242202001a406803600111580740350150a502f62920b307142f835b01c071c0881c902284002fc25d0b9873c2c806b0b381b43002c70b700e42c22000b296b42c400001d06482de03c14f85f48c008214a80e873201c22b80d04da179034000426c1590ca06080ce01e0e686048aa01f,
0x420216404e0dc42c200007f858826803a0b30aa02d20001b8858401c1cd024872c05242202000d80040350150a4803e4540c18984162272091002019033b0178ca012c0ca00183441120cf04383340be1920b7834c00857b016801c0e825d0b9872408a1c70220d6c0701000bf07142f81cf0b200e42c22000b296b42c4000,
0x402638b009114404038900801a00020670b089841bc06d0c001ac2ce2c10b58b0c2d82c70b70b3c2e22000b280e82cc1390bb84ec2d00001ad04142de000097802826200909b809c26a008099801c73c00d1cc003071800b09d85a027217716b05d05a017216205b4000260033858413c3710b0800020616904e8dc42c2000,
0x417c2bf0b501a02c2000227858800206d0c001ac2ce0670b100000d016100f0b102da4550b080000ce16200f88002ca2930b100008aa16109580e82cc35a0b080005261620b7841002c0fd03384042c80ff0b1040c2d21070b180006b416100889701301360000d5816c13500d04cc03213100c0a3c04812f00b8e5c02838f,
0x42d600009a85a403238f0b5000026616700c0e2c2d200009885940482000b291442ce00014785b002e3890b1800025e16205508002ca44f0b1000051a16100a0b3c2e20680b0800072e16b0098b1c2dc0680b0800071e16a0090b0c2d80680b080007161690100b042d60680b080008a21670080b042d60680b08000712163,
0x804471216312e059026c16600005841301040b10d582c200012e05902ec1010b20d502d4000082058800012f0b104cc2ce1350b484e42ee13b0b404c42ca00009b059816c03a0b30a3c2d80001ab058416a03a0b30a342c20001aa05a8034397]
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
    (rowVec 4 0) (rowVec 4 3) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 6) (rowVec 6 7) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 38) (rowVec 7 39) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 7) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [0, 5], Gate.mk GateOp.and [1, 2], Gate.mk GateOp.or [3, 7], Gate.mk GateOp.and [4, 5], Gate.mk GateOp.or [8, 10], Gate.mk GateOp.and [9, 11], Gate.mk GateOp.or [6, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98859__k7

theorem PEqualNP.Outside.V_meta_98859__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463350612242980716544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463350612242980716544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_98859__k7.upper, PEqualNP.Outside.V_meta_98859__k7.lower_0⟩
