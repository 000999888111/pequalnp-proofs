import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_103827__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340194077661529209325594137376405323776 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18082102037473918976 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4238344192 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (64672 : ℕ).testBit (tableIndex x)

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
0x40000000000000000000000045016c0000000000000000000044c05c000089000000011105a8230000110000043c168000000000021c000000043400010c00000002160b301f022c0000b202d800000000000000002141090000000210107000000020c03d04500b400005a02c82c40b0010007802401c004002800800e001,
0x40000000000304000000000017423e00000000000000000000000000000000000000000008f030000000004782fc03411d00b8170000000000047005e08e08d800000000000000002340be00000002320bd0468100178000000000023011708b00fc00000008a82ec1740b905c00000000000000000000000000000016e000,
0x41260000000000000000000000000003100000000000c600000000000000110108000000000031400000009481040bc092048824018800000000000000000000000000128000049c1860c209300000000000000000000000000000000000000004942480000000000000000000000000012300004880601210900000000000,
0x400000000000000000000000000000000000000000013000000000160000660000196000000000003a0000000000000000000000000001c0000328000000000000000000000004bc0000000000000000000000010c0000000000000000000097000000000a06484b419012c000000025601b095000018e0000000000000000,
0x4000033000000000000000000000000000000000000000000000008a000067000000013603000000000000000000000000000025800005f000000026a134099833400009500000000000000000000264000000000000000000004c400009402200000000000000000000000000000000000000000000000000000000064000,
0x40000000a101880c214106900000000d100000002800000000000000000000000027e00000004f8000000000000000000009e8000000000000000000013c0000000000000000000027613a09c84e00000000000000000000000000000000000000000000d00000000000000000000000000009b800019e00001a0000000000,
0x400004600000000000000000000000000000000000000000000000000d4000052c0000000000000000000000000000000000000000000000000000294000000000000000000000000000000a480002900000a3800028c000069800000000000005140001440000000000000000000000000000000000000000000000286000,
0x400000000000000000000000050000000000036800000000000000000000000000000000000000000006300000000000000000000000000000004c00000006c80001b0000000004400000000000001ae000000000008e000000000000000000000000000180000000000000000035800000000f000029c0000a680002980d5,
0x4000000000000013209804b83880900000000384000024011838000000000005581be0000000000000000000000000000000005541bc00006e85502a61520a880000000000000000000000000000000000006e0000000000000000000000000000000000000000000000000000054006a00000000001b60000a780000c8000,
0x42bc0000000000000000000027c04a00004f00000000680730574000000000019c00000001b0570000000000056c0000000000000000000000000000015a00000000001590000000000066000000013a000000000013809b000039400000004d0194000000000000000000000000001c8000000000000000000005601c6157,
0x400000007505a000000000003a40000000b381280000000b300001400000000594092000000000000006a03480002c800000000002c60000000000000162000000000000000000002c200000000000000000740000000000000000000000000000000000000000580000000000057c1ce00000000000000000000000000000,
0x400016e07880000000000000000000000000000000000000000000000f000003bc07000000000000000ee0b685b000000000005ac00000007681b000000000000000000000000000000000000000000000000000000000ec0b5000000006b00000001460000b483ac096015000028800000005080dc0000000000000000000,
0x40000f40000000040050027800000000000000000000a60b983cc000000000000000000000f813814a000000000009a000000009809806f000000000001603700000da0a40b900000000000000000000000000000000000000000000000000b885c01e40000b78000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000f700000000000000390000000000000000000000000000002ec00000002a400000000000e801a000000000000017501c82a0000000000000000000001381480a20000000000000000000000000000000005d000000000000001ec0a707a800000007100000000e00000000000032012,
0x40000000000000000000055800000000000005f000000000000001f6000000000000017b000000000017a000000000000003e82a800000003e00001f400000001ec2f200000000000000f900000000f40f800000000f205303c01dc0ec1780000000000000000000000000003a800000017700000000000740398000000000,
0x40001030c7863831a18c02b821c10c10204284043161000c50624000000000000000008407f83f80ac05501400ec1fa0830c4061c104186001800000018504083f00a818400000001001830c1060400000003f803000c00800000000fc18000005fc00000000005f80000000000000000000000000000017d0000000000000,
0x400019a000000000000000000000000000000000000000000000000000000000000000000cc82c00000000cc02bc32e1960570224000000000000000000000000002080ad01e0220000000000000000000000000000420ac000000000000001600ac054029000000032a1940c9800032419100006400000000000000000000,
0x10ce8000338000000000000000000000000000000000000000000000000000000000000000001050cd80000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x433c00d09a824426619509882b425e0881c300540d800103480980ce01822f03648b20d80fe003c272081100861826e0020ff86145900a916783e827605310183ecbbe07f03581b457e05225f01d497607612d008800c07d2bd020097a07714601a007007e26081f096a07925981e097207b25b81e80005ad0fb07e03f419d,
0x40f04b903d92dc0f40002d687d833a00d09982402620ad097822070c01503600040ce039034807c26a19423183688ac0d60fd067427208109b800858e0f916902a82760532ef81fc0d606d15f814897c07525d81d84b402200301f4af408025e81dc51806801c01f898207c25a81e496607825c81ec96e07a00016b43ec1f8,
0x410257a04000e00fc4b703d12e40f64b303c12d40f24c103e0000b5a19e00684c411e12f0440e1802a06c000819c03006900f04d43261330c891641ae45206a87e033c13904084dc0042c307c0b2015213b029977c0fe06b0368afc0a44be03a92ec0ec25a01100180fa57a04012f40ee28c03400e00fc4c103e12d40f24b3,
0x434200025f06883085ad0cf0000bbe1a10c116b433c0000e786803025ad0cf000020e19f0c016b433c00001c867402a38706181b000212e006819c07206901284d43241330c804c431e4630a711401a81f60ce84ec0a65df03f81ac0da2d20550b041ee2bf02912f80ea4bb03b09680444bd03b84dc00400603e8a300d0139,
0x434400016886bc1f44be0d1000059e1ae0bd12f834400016606b42f24be0d100005961ac05492f834400016406ac1f24be0d1000058e1aa0bc12f834400016286a41f04be0d100005861a807b92f8344000160869c0a44be0d1000057e1a607d977c34200010186940a65df0d080002761a40c1977c342000035868c2fe5df,
0x400a0e1068815419e03a06682087fe0ce1f603301a600500009704d457a00309bc3261b5004066427419709c865427019309b80003344080da000c20a11408182e82020b907f82e01fa0b7083867c00025a1aa86882fc4be0d100005b81b30be92f834400016d06c82f84be0d100005ac1b105512f834400016906c02f64be,
0x44de19213286e00080cf08803341580cb01d8cd013a008000000c13c00504c83441fc3ff09b0fc80be0d300280004c426c2bd00184de1920ca065c36e00406682d019603b19a0274010000001826c00a0e206883f419e0271fa83347dc05e069801400025e13615e800c192132865436c06619982cc010000065001000609e,
0x4206337016800000c26f0cb001019e1bb000000c1cc0090560cec22600000309cc32800406686e80000030ae002407633404580004d80060c90ff40080cb0dc80101a210c067840c19a0ac06580ec65c159004000000a035001826c7f40321fa81103300080cb86dc32a1b6069801433600b00009784c426613509b0af4006,
0x400a0e2067809c8060cf1f701781a600500009784d857a00306484e60d00ca86f801019707f06541fa19b0058000af41920cc034437a023004020c646059068001019e1bb06686e81961b900280d432e05f0ca81787f80331fd00c87e61351f7825400e022069801400025a13509b0af426f0c909cc3321bc000000c048009,
0x41fe0161ae80d86ae0481af028806c00601a812820e19f01c867400028e14a00e852e26421306f800c03502500dc2e042703090e01a60390ce800055027701d0a5c4c81cd0de002032e1b70ca86f81a21bd0cc86f000e0220cd802c00025a12f09884d426c2bd09bc3242730df801019a0b406580ec66809d004000000615e,
0x40d85ad0cf073c3401070cf80e433a2d60d88b483602bf0d30b4435e2cf0d70b2c3582c70d50b0c3502c10d380000d220109b8aa04b427714b9188382003082848820605c08080b81fe03f07e80f86d20ef1b281ac6ba0361ac81246ae048083867c00028e1480a505382a013780dc38000308080b81fa03e08282f8206019,
0x43801cb030071c1a24260df07343782a406d91981ec39f01889cc37e2650dc064c36a26e0050a8429e39a0540a3c03a4510128a4402e45300f0a5402045700f8a7402645f0130974042389025897c06038b026898c03438f027899c08439305309ac03639702889b403839901c15ec00400701100ec0d23550d10a3408a44f,
0x433e2bf0d300e433a2c10d38b0c3502c70d50b3c35c000034880426e2a812d09dc52e1c0001841424e10302e040405c0ff01f83f407c3710b78d940d635d01b0d64092357024041c33e0001470a4052829c15409dc06e1bc042072001c10000187142920fd091841417c10300c83fc02c4340b68db01e035e00a00d000c037,
0x438e18c0e2862c39e1a02d6867800003a08287042041cc00704100061c90a3871428c10101783f423e1cb030071c1a210300c83fc02c4300770da006e4260250d780282a001a118838203400300dc37829d009917c04c295008115c03e29100b914c03c28f00e914404a03b0348d5434428d022913c0d85ad0cf073c340107,
0x41fa05b1b085a46be0ea0818218202084214050884c140082870420e19f2d6867800029801d00d452c1c90e202f41f80031ad859c20608508084001fe0ff21104f820a1c1083867cb5a19e0000a480740350e3870c00610308084043140ff0c483f43101050e0841c33e5ad0cf00000741c50e1003839a1020e5863839218d,
0x472e05103400040da01503381cc20e19f0e786805901ab01c86742761a42d6867859e1ae16d06c80d61a315f869858e1aa16186a05821a716886bc5961ac16286a400046a1c304e038c00308083081fe0c107e83006e20f11b385ac20605621c052885c0d2082870420e19f2d6867800029e15400e806a1cb0e2800c1fe0bf,
0x438a1c208287044c80091c801bc8b201214b870006800601b86f00760691aa86884ec04312d810055215414f818c53a01314c818852a0101498118522017147807451a04509b003440008722781b08a202522980788aa0a522b807c8b60f522f80988c21741d105d825e0c41c4812c2620c51c581342660c61c7813c26a0c9,
0x452c2a008200dc38a19709c021cb5a19e00001b44001c000788040401ff05584e038c1f706a114404a06800081b402a1f90a887ec2a41fd0a9819c0e62030d2977c3422c10d381ac3462bf0d30b683640002350e1837800307e816c20612608083081fe0c11af83a86e20f121305048700d30e600383961c50e4871038e1c3,
0x40d61a315f869800046a0e2800c2060ba08082e41fe0b807e82dc6a816201a001806e1c5082870454212f14b84b407619814604a07220701cd85d40d8001034828c70c1bc03381cc20e19f01c86745a41b016d06c80d61a315f86985901ab00011a82721c6001840c2420ff09004042380fd02d8da41de35f0b4041c33e000,
0x45901ab160869c0001382288e4036815023507140001f70d980101a2059067816019a0b0065815c6440de001000000a16120406d033600b069801400e16013c84c40120af2bd80084ee09312d017426c00d09c871874a1771d181d00d8001034828c26a091099824026208f097830c70c1bc03381cc2761a416e06cc5b41b2,
0x43340cd0cc873427641d0b18a3408a25a02e913c2e200704b8974042389037114003a28e0240d5807c0d300295ec0042bf0d30b0434e00010084101fa03703384dc4ca3870de03703fc0ae13b824c26c00d09a86582620ad1d181d00d8001033804426612c09784ac3f214b0fe85300d202523507142761a416d06c80d61a3,
0x40120230ca809c32603a19b80b46460580cd802c00026c2bd09bc00c25a067872037419507e00141c60090118ca021232305800004c057a13980184b40cd0e38000006024002811c01202319b844464802c191815c00e09700009704de25a0658718000009032801408e00306f0cb01143240160c8c0ae0ca00203443360cf,
0x400206d03804d41901310638e4036806901291800c6454023114003a29e0b60a481d228e02400d800c0350b70dc424a3660600d6817a35601f0aa01ba20004384ec3482d10d78b0434e2c50d48b583622d20d801ac3462c80d580e433a46a0e296b433c00009c04100740fd0e480cc7fa0670cc00200080000cb8150006024,
0x40001371c309703243fd0658728106009011866037a19302a8c8c0b20002bd09681a21bc04180240461980de864c0aa32302c83400080cf0e4033438e0cb0e3096c0803870de034c00a00704b89c806226e005099001257b00109b4038261049097404213600684cc19612f0650e6414e3890370e341e439e0388e68018066,
0x40d00011c880240ce071132826873e03100100004e61ba1ac00fc6be016003801caf600219680f407219d16186a05901ab035868c5ac1b100008040740ff09b81b0010194066801038c038034000473001c03380304d81b91cd802800a047137871864802c003801caf600203680544b604016886bc0d61a316906c057e1a6,
0x400206901c10b828a39800e00e433a2d10d78b2035606b0d1800040203a1af04dc0d81cd136871800206901c019c02239800e0e4401226c03389941380040e30cb407a3f50220ff006619502f0fbc12a06b0d18b4435e2c80d5800040203a07f84dc0d80080cc833439600601b812406a014148805c52c01222980788b006f,
0x44ca09b1cd8028004000137872000a0671368718398104067001019a1cb06587287f80331fa81104000871af805800e00706980140da01506886f04b60402bd80085901ab16386a80d61a316906c057e1a62d6867800013808200e81fe1371c309700101920cc873000c03707680d402829f0318a580244610539160030066,
0x400029014a0a702080fc01b872801c1cb030071c38642602507143841cf0d0000052403a14b87203980350e400506be01601a00181fc00301b8280206086080821084813f082870407219d083867cb5a19e0000a500740fc14b872437c1be14b004852a01014780748b006f22b807c8a21b4034000484e0611c880240ce00c,
0x414a26300d0e3c09e2670210e4c14c26b00d8e5c0a226d00e0e6407003400300dc3941050e08a7402645f0130a5402045700f8a4402e45300f0b483601070cf80e433a2c30d40b1c3542cf0d70b4435e2cb0d60b143522c10d3800026e20103480e81f82970e5800c20605c08080b81fe03f1b281ac6ba0361ac812420e19f,
0x45a21af16786b85961ac16386a858a1a916186a05821a700004dc0d21b80da86483700070038000af425c12f09884cc26a13609944de1c80da864837026e0050e6815046301a0a8406e3690178400006264030840c0320ff00b07303904260250d780281c90df001c00e57b0010974042389025897c06038b0268a4c08c455,
0x44d601b13381084c601a13082484be03012e80844b6040036805473203822f809872e05122d83d47260a622b807c71e04f22a829471a172229807871604d1c4812c89e06c1c3828c3f20280fd80a43fa02a003801c1a60052bd80085ac1b1083867cb5a19e0e786805a41b016406ac07219d2ef86843ee1b3101869457e1a6,
0x48ce0db15283c019e1041b684901fc003081815839400e08080bc39a1481b400dc8600ee15000d08c40a81cd80284de1c813200243921c40e3870c72006f01a00188b201201b872852e1cb07e872438a1c2082870407606909c808053a01314c818852a0101498118522017146811440000f06886f06aa1a20ff80ac4da01c,
0x40cc00006909a84c4192067002436c0b106800106540e406786ec19a1ba00400001961b900280d40061551fe00cc7f40321f582503300080cb86dc4b41bf0ca86d800e007069801433600b00015e84ca26f13989784d419213109b0344000001839800a047004808c6760b519200b0646057065001019a1c713900c473c0f6,
0x436e0cf0ca002080415f0c9861c6760b5065001019a08919206dc3320320cb817c012066068843c7f60351f9826466615b069801433600b00015e84d4273131097419c0050dc80203260820ca84c81980041f6025819602c069801433600b00015e84ba0ce002834032c19819206dc0080d1058833421c0cb01d8ca81c8332,
0x416432a02d0c940780ce0dd001c00e0002bd09a84ca26f13989dc4c425d0db80101960b6068841419a08919f039c6480e000100000121b60c986dc00a1b9003801c1a600500015e84d426f13989dc4c425d06706e80cc33305980200000ca002000c13c0d102a83341043ff067001c00e0d30028000af426a1378338008193,
0x404e19301d066c016004000000c04833701689b801439a006002413032501e001c00e57b00101980020690dc080001e1ff01581b409838902087ec0521f901407f40541070cf80e433a5df0d0880c34a1f70d98b0434e06b0d18b3c35c2d20d80b1c3542c80d5800026e25c0678a400741b900000240ca005032000c1c032c,
0x43ee1b3160869c0d61a316386a85a41b000004dc4b80cf14806e8006101017840c03236801b8d7802803400300dc3940fd0e483fc3981050e084e404029600911600302a001a118807238702e896c1be3eb04a0c8c0b0295008115c09c38e00d09880c832a02d0a7402645f0280e5803626a01a8fe8064198004065c0a8195,
0x420208c07e82ec6b80a11ac03a00741b912f855c7de0950cc002032e0540ca809c32603a0cd802c64e10714a80408ae04e1c700684c4064002000000602419b80b44dc00a1cd003001209819280f000e0072bd800865405a03300040d21b8100003c3fe02b03681307120410fd80a43f20280fe80a820e19f2ef86844061a5,
0x43405ad0cf041c33e2cf0d70b1c3542d20d801ac3462c10d3977c3422030d287dc3662c80d5800026e25c06786f000c03701b00d42ca35c0170d641180390ce800052829101d0404376003082823820211e081846c1fe08d07e84686be06a1b205a86b80a1083867c00026514b8a5053803b0dc846020800307f82342060bc,
0x409c26c03389a806a25b06f8e380343fc0198fe80643eb04a09880c8198004001000019702a000c04800904c065404e19301d0cdc05a32a02d0c9407832302c001c00e19b00595ec00413901009900123900088a5802445800c080001e1ff01587ec0521f901407f405426e0050e6801806600081b409838902081a43701cf,
0x46c805c0e600383960560e3821438a1c20e482185861a816786b85b41b216b06c45a41b0035868c58e1aa01c867439e1a02d6867800013710080e852810314b86e401c1cd0e3072c0ac1c70428d7c03210200184043761c90df03f43920ff0e607143841050e080ec3722900dd0a7402645f0280a5402039600d8e1c0ba457,
0x471c0f31c401305901ab16386a85821a700004dc52806d0d1005c520166229829084013d1c500c04bc1a20c986d44ba1b7135806c4ec04313900c44dc00a1cb81407440721cf01c473400c13687180cc00103683cc71e12913201844c60d022f004c84c0a2212828053806b01b001806a014003801caf600203486e06be019,
0x40da1a203486e059e1ae0e786805961ac16186a007219d2d6867820e19f16906c00d61a316406ac00013710080e85280fc0dd807451c16422881b883c13c1c400845821a700004dc40206701b87344ba1ba00300d406e03701b0da405e35c01700e433a00001d0a505421010da05348a21b409c84a84b80410ff02b8722070,
0x472c01b13507204ba1ba13183404da1c613381084be0300e600387260f41c5829039606022d01888a4017213028884a0a014c03ac52004901b001806a0140e383fc6c00bf1af80586b003f07f000c3921be2bd800820a1c10e287084c80091c800444dc00a1cd00302061b914b00488b001808086d054003423100e40cc001,
0x44c601a1c781388ac01014a06d05a21af16786b85961ac0e78680b5a19e16386a85b41b216b06c45a41b016406ac00013710080e80ce0370e6040437200406680f41960b6196026867c0e700003484ca27706803380061a20e483f037613901001b43441050e0977c34200009b88040742940da004c5380ec22f8140858144,
0x466a0e500200000061a200486d83261b506786f04ba1b713680704d601b1cc829c72e050230018c8bc013133810853c0ed14e03b07260f4217034885814322d018839400e14c03ac1a219c0e4821038e1001b0047400e0070698014af6002082870438a1c21320024720011137002873400c13900c473c07113b010c744072,
0x47da0e1192811c1a60050cd802caf600206786f04c80091c8004452c01222c00600cc00103486e040000f0ff80ac0da04c1c481043f60290fc80a03fa02a083867c58e1aa16186a0bbe1a110186943ee1b3160869c5901ab035868c00013712e002000a1af041866037a0002bd00203240d10d6001019a10b065822c65e158,
0x43702d20d801ac34600009b834434410a068068865809a000034819c26513b800c36200308282381fa0bb08082301fe08d08182f06be06a1ae02846b00e801d06d052a01022b813871c01a13102647e405f148805c32c00822982903320441c500c07e809c12f055832a0fc19680f464c10606600101a21ac0c9833019602c,
0x4720011069801400e0072bd80080121ac16406ac5b41b200004dc19c06719606b40080cd086832c1143310ad0cb40ca26809709900123940b98e4002206600081b415e0d300295ec0040690dc03443442cc0d68b2035606b0d1800026e0ce00486b001839b005019800226f0ae81b415e0080d6064c0aa33608915ec004069,
0x40521f901407f40545ad0cf073c3405df0d0880c34a1f70d9800026e06c14709b42061b500300d402803707480ec13e35f00b0d6823235708a80e433a00014b8a385240ff0da04cc7d80960cb002032608219282243320440ca83341980041fa027019608a0cd802c1a21a212e06bc00800000186c44ec0431d101c84c8009,
0x4af600206886880121ac01c867458a1a9160869cbbe1a10fb86cc4061a516406ac5b41b216906c0000137067019c34006a01d07046bc08e000099452e1050cf81a80741c91af016c1f8003083867c00013814b83f820410008206780ac1ca007073438c03b04f872410c1c7042871420235f00c8d5c22e20000787fc0561fb,
0x46d202f1ab845820019e082867c2061b507f86d052604622a83c871809213603944c00e319a022c650108065001019a03d19606b451e01d22881b871002112e06bc54003414b0048272020002000040000f00186c43fe02b13b010c4c800903681c074407223100e48b00181c800443f20280fd80a43fa02a003801c1a6005,
0x412c198004001000019702a000c0480090328970378195013864c0743370168cb016432501e09b8014264004833834039a0060e4002206600081b433a0690dc066c01600700395ec0042d20d80b2035606b0d1800026e19e06e09dc1261fe0570e8c0e846a0e28b6836400009b81b433a1ba0e606e406c00601a80dc07609f,
0x409a38902581a000206b0d18b0434e2c30d40b1c3542cf0d704dc33c13b0d2177c3422030d287dc366000036019833e00f10080803fe0ab09c00343f60da099832c25e0ca0fe83603f20d709a83202620c723100e473400c22c00607200110fb86cc4061a52ef86842761a409b86785a41b016406ac00006c03386742683ec,
0x433a000099868c11e3860ce80002621a00e001b034000010006881101f70d981b034000009786840e82da0d901b03400001d1867c02a2bf0d301b03400001c3067433e0670ce80000d81a000788040401ff05584e001a1fd06c84d41921fb06b04cc18c1f906a84c418a12f062117c04c397028915c03e38f027914c03c38b,
0x21301d1867c2701a2154067400019e00684bc3421370cf04d434a1310d004ec3481330d180002701a206e91a838a2000d1000055019d0488e1833a00009a8694120386]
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
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 42) (rowVec 6 43) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 21) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 84) (rowVec 7 85) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 43) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 1], Gate.mk GateOp.or [2, 5], Gate.mk GateOp.and [3, 5], Gate.mk GateOp.and [4, 7], Gate.mk GateOp.and [6, 8], Gate.mk GateOp.or [9, 10], Gate.mk GateOp.and [11, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_103827__k7

theorem PEqualNP.Outside.V_meta_103827__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194077661529209325594137376405323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340194077661529209325594137376405323776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103827__k7.upper, PEqualNP.Outside.V_meta_103827__k7.lower_0⟩
