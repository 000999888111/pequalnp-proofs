import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_76619__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (17215833010761428192 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (3941130464 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (59616 : ℕ).testBit (tableIndex x)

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
0x449c000000000000000000009342541c2126000000000007c092c3821c00df86f80e00000de8000000000000000000000012500004922480b3009c00024707b8594184000123029c25212800000000000f6034000000000009386f000000000000001ea00012283d01bc0dd0dd805002c01d04a0010010003003800801c005,
0x4082000000097c39000000000000000000000000000000000000000025e04b84b412c02100003804ba05e0620064156000000097038e07d12d896800000012c87184b00df02e85a40001c50b4071012a25700000004ac00012a800015400012a094c15212c054030c0002520e1859c2560001288000000250000000000024f,
0x4000060056000000016d13385b0000000038800000000000000002d600000000000fe00000007382660e207d03e41c213200009980001cd0e6072c39400000000004ca0000000990000000000098c000000000000000000009884c0000000000072400009902f84bc25c00000000002d400004c000000000013101f84c2260,
0x400000013787580941d502189b800000000000002e226d0ea00001f800000000000000820b801844d81d3056800000000000005bc26c00000000000000000000748000000000000000000000009ac2dc08109a80003a208000004d000006904d80c40e603003900004d426906283ec3a003b0e789a00000000000268000000,
0x400003c00000480000000000000000000000077c0d400005789e00000000ef00000000000ee83184ee0fd13b000000000013a800000027400b85d01c61730ee076c3b41d900009cc0000ae09c07600001d700000000000000000000000000000000000000000009c80001720000000000000000000000027113804dc000000,
0x400000004e00000d80000000000000000000000000005614200545061e61410a043ca00000007903c600014000004fe000000000000027e00009f42ec000000000000000000000003c400000000284f806b000000000027b00005d4000000006000003c27a00009e4000000000078408800001400000001e00000000000000,
0x4000000000000000028f147000051a00009d000000028c000000051600009c83f82ee28a00007b00001eb1448a200ae000000000000000000000000002870000a18000000000000000000000000000000000f50000000000000000000000004e80003d2000000000000000000007a00001e700780000520001428000000000,
0x42f82a11500a7c27e29e00005ec3e40000000a742f40000f884f83e013d0f787b800029c14d8a6853200000000000000000000a60000000000000052e0000000000000296080800000000008000002f20000f684f052a294000000000000000000000000001498a4800000007f800000000000004ec52229000000002f00c7,
0x40000000000000000000000000055c2ad0c00ab000000000005fc1622ab0420aa82fc0000fa800020c00015480000000b00a081b40000000be800055000015380000000000000000000000153000000000015281d020a0001520324000104022818800008315180001c81f4000040c0002a2000040828000000003203e6000,
0x40000000c300680001fa0c280000001f900006100441830a182cc00010800000000b00000fc00000002ba15c800000004b000041c00000015c050856e000042800056c00000000003ee00000002780002b500000000000000fb00001641820c0839419a0cc06583280002b40000acc5642b115800000002af0000000000000,
0x40000000000b285922c816380000002c600000000000000000000000000162800000000000000000000000ff00000000000fe80000000000000b1005400005a800021600000000001680001618b083f82c1160000000003d15f842800010915f000057a0000fd800000000000000000000000000af000000015d8000000000,
0x400001c169062000000000000000002d1000000001600008600000002d00000b3c000000016000040200000000000002ce000000000002b00008000000000000000000000000000008c0000ff8000000000000000059a00000002180000000000000000000000000059800001f000030e00016580000000000000000000000,
0x400000004380000000000000000000000000000021a0000000000000000000000000000000000000220000c580005ac00016a800000000005b0000404000000000000000000000000000340000628000000000000000000000000001cc00016a00000000001698000000000000000031200000000000000000000000000000,
0x4320035074082c4142de16e882400018f104081c21e14616e039c31c00016d8b6800000000000005b207516c0000000206102800000018d102000000000010180000000000000630000000000000005a145087000000000006705100000000318000000000000000000000000000000002d700000000000000000000000000,
0x400000000000000000000000ba0000000000000000000017380005cc00000000000002e500000000000000ca0b9000000017180000001110c980005c400000004402902e1000000028e0000000000324088170084041e20e00000000000000000000000000000000000000000000005be000000064441a0001060000000000,
0x45e6000000000000008a0000000228000000085417202404480000000a117900005e204c00f800032c00017802e01402ef00000000001950000bb81d6059089800000000008900000000ea06800000002ed0000850000000109833c5d80000000bac0462ea074884800000010882dc292000000000013e00003700000002e9,
0x44320a2180800000000010c0c005fe0000000bf800000017e800000000000000005f80000000000000000000000000000000000000002fb08a865c00000003b800000021717d000000004e03b0000000000000052c17414a00000000002160000be411604d0688be000000017b80000002f617a8bd00000000000000000000,
0x46140000000000444221000088061200000000000003080000000000307000000029c21f10f0c1804a03f03c0c140000ec10e835860801b017000029a00000002f409e0bc000066c00000000000000ca036046000000000010e00000000d505d845800019a0000c0c00000006a034c33200010d80000c83020cc034829821a,
0x41ae0ee08d000000000003d0c500000400210684000000076800000000018986806240000a780000000000000000000000188800033e00000000000000000000c40000000187800000030e11206780000000ce80000000be000067000003201b800000000000004642301170000c340002230000c300f20500468000616000,
0x4000000000000000000008d816c0a6000000000045000000003602a2000000000044e0000000000000000000069434822600000000a400000000000b40330d180000000910000000000010006800044a00000002400a206f000000000000000000001de08f02380000000000d1000000008e052028c0000000000540000000,
0x4646000000000064432100000000000000000c800000000000c7c63c000000000063a22a18e0c6c63431908e0000000000000000000006605f800000000018c00000000000000c5c0000000000c58000000000029462a00000000000001a90d4069c0000000d3000000007b0000000000020013000000000000008a42a40d9,
0x400c038000047466401800080244560000490cc400033000000000000001978000000000000000065c000000000000032d00000000000000000000658000000000000032b00000000000000000ca8000000000000000032900000000000000000ca0000000000000000032700000000000000000c9864a0000000000648000,
0x40aa067024015068634211a8d041b81b21a006c446833f0000000000000000000036023311908c435e1210ab84802ac0f008f855414c0db0aa0000000000000000035c23011788b835a1ac0d5836845a1aa19f054c67a03a19e017012600006080e418022c19d847805e33a19c8ce000000019b8cd866a3340000000666013,
0x400000000000006a423b0db80000001220b0057c2bc15d0000d444742390db057000000011c06d42b635003e06d0000000000000000000000000001e434f1a70d3469834b1a5000046e000000000000000000000000000000000d246903470000d1868a0001a20000000000000000000000000006cc46c15a07885642b0049,
0x4000000000000000000011f05880000000000000000000000000000000000000000000000000000000000000000024a124000000000000000000000000000000000000000000000000000000000000000000798000000000000000000000000000000003571ab00006aa35400000006a600000006e42c223d0dc048c478000,
0x40000001ae09000000000000000000000000058c00000000000000000000000d6c0000001ad0d640000000000d6000000011f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x224412180000000000000000000000000000000000000000000000000000000000000000000000000000000000000001af8d78374000000000000000000000006ba000000000000000000000000000000000000000000000000000000000000002c81260000000000000000000000000000000004840000000000000241]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x46c00001d68d944526281b0000075636419c9eec6be00015a8d8c6707bb1af800036236219b9eec6be0000518d846607bb1af8000c5036018c988863030e0a218946340060488d085d262718d9c7805c03a1988dd86026291149d4823a06e1990ea862678619d028866c61b18e187463c61f190988464662b1928000f7635f,
0x46c00001e30dc865a6281b0000078837119618a06c00001e18dc06566281b0000078036f19518a06c00001df8db86526281b0000077a36d19418a06c00001dd8db064e6281b0000077036b19318a06c00001db0da86486281b0000076836919118a06c00001d98da06406281b0000076236718f98a06c00001d78d9863a628,
0x40b671e0171d4823a2a71b006c46c43ab1b2028c6c23b41b48ebc6cc7bb1af8000f0e2a91ba01e495e1d8052001834409304f81641420d60d48d1834e3440d28d0cb7e2d02da0b2c35e1520d680e435605b38f00b8ea411d1d58d901463610d88d8876c36a1d68d94f7635f0001e1c54e36019798a06c00001e40dcc65c628,
0x46ec0930d3876834a23a0d186d895c079052001813e01f050823c3523482e48b50b742cd0d7854835a0390d5816ce3c02e3a9047454e3601548dd03623621d58d901463611e00dbc7663683dd8d7c0007871558dd41261a50ec868c36c4ae03c829000c09f007828411a1a91a3869c68a5bd16716d85981af0a906b40721ab,
0x46ee3353c38dd800027f1ba8cd0f0e37600005ec6e83333c38dd800006f1b0024c3521db0d38d4434a23a0d186d895c07905200181420d704f803cb842d22de8b3c5581ba1558dd45523741538d8055e33b0d5816c56233c0d680e4e3c02e1598cf435e1523a904743623621d58d901463611dd8db076836915a8d8c000787,
0x44162980000848a6837900989f436427b11a89cc19227506509dc19627906609fc6ea7871bb00000e057f0bc8de036427c00985e000627b06005dc0707871bb09fc6ea17b1ba00000e016e0b805c82e827213a09d84f071f1b186e856234e1578d3455a34c1558d2c55234a1538d2435c34f15a8d8cf7635f3c38dd80002b2,
0x41fa007004043c00000038f0c3c62e004105083041e37c001042424c1070ad105c40a008002000c19a10d117042c3565170bb001c01010f0000000e3c30f189801041420d1bd88088280f4004001020c002001833421a22d08586a821222c28b8a2400e008087800000071e1878c4400820b1bd007042229b1078a6841a299,
0x461c0e10bb000c2f2378109805c21e0000038020e3e36313c83304ee0cb13a83284e60c90ba83e42e60f80b883802de13124c8c4491421f24106688fc19923e0868afc21823d02840d40010368c482f63740378d800003770380de46f637f1c38e50b3a37d001042c14c1070ad042436841b1030020008003066843445e517,
0x470217425c868870c1e325f089c1480f11058a28a3228b10684e4a3628c1078318a3e1770378d80f7635f1590ddc77636c1da0da40001af08708442ee0091b1800821a1bc08385682121b408588dc84620d00400100060cd28b84e042001c1078df041a37b1058de800a09e29a0de465a0ad18f05b862c0fa18905ac62016a,
0x42de37f00989f436427b11a89fc6ea7871bb00000e027213a09d84f01791bf00082160f3084837420e0dc209043421a1ad0020010012363001833461c0e1003802021e00028b84e00001af38f08448f61771bc00040d621f036835491616e24201a063e20d18c08288441bc20e891821800208385682121b408588dc0e21b8,
0x475e3661d68d942f637400006bc6ee71e1088e0c00206d0cd81ac1424900ea11ec1f206f1b000006ee0701c605d470400103683540d60a124201c88f60f80378d800003770380e002e638100081b443a06b05092183a047b07001bc6c00001bb81c07041711c000040da0d5035828490807123d84c40de3600000ddc0e0380,
0x44ea2c713b8b204f22c92ce8df46f01dc258053c6f41de25906846fc1e025b089070c1e325f089c72a1eb266846c2de37f0b88e007061e125d88942e63811c085d09721a20ba8e080e21b81c6879c98a1a505203c400e0080878000a68379109805c0de3603dd8d7c5643771e00dbc7683691db0da87903731dd8db0766368,
0x48260dd003802000a09e29a0de44260170001c7861c32c0848de00080030368024058430095104c1b8007004001413c5341bc884c02e00038f0c386581071b180082161c2084859820e12a21881b40040040028b8865a0ad192875493219f248866c0d8001035828421a1ad23d8de00123632960a542ec0030bc8df84e62c6,
0x40003801c205dc00c41d2108020a4a06d1c300040d621a03688748fa16a24305b462220218d08308280f420f80980de36000001c06f23820bb841c01238500e083c45e20d117082c45a21300b8000e3c2100868e1035820e00e002405820d0d5882c354413079884c02e00038f084061c10b1be801000606d00480b0860166,
0x470a420124907018241306e001c01021300b81bc6c00001bb81c06f237b1bf8e007043840bb9c784201071c40dec00a10d18905ac61c0e123f06648f40a103500040da3862920a44a2e17600380200de3600000ddc0e037b1c00e102ee71e2091074842008105083470e0040018b7800a20818e87446320682448c1c90a0d5,
0x409c1750e785c439c16f13385ec6e806f1b000000e01761c68df86944831c300082161aa08488b021e0000001c7820c10c1058e141ba108001104821a10b0d6145c1fa10f0000000e3c106086002061e0051078df06f80050868c581f430e070920833447a05081a800206d1c3149052451707e883803820d1c3882c352009,
0x40ce41b0c6909410e41903a000021c3141900c5800a38a04986a44fc1a70ef86943ba1a313a06ac1c44bf0a812dc0a04b305192c41da4af02086c46c43bb1b60ecc6d03af1b30eb46ca3ab1b2000061e1ae0d6028471237e13c85644ee0f013a85604e61573c38dd80000700bc8e1c08449001b05c800606a00085e44d006d,
0x40d4001036834cb2003c2c20128b0009d13e01ec2f23870bd8dd00de3600001d485603451a48d543583181bc0df07103811c681c071a0f209d001c2861ae0a0855427e15409e836828a0053a980b800071e084891847e38c00a891c566245159090c56224115808fc55e0001240cb4ad038b001042c14c10d0df84241ea107,
0x42345b907716d41ac0a0003027c0184b900e8ac86ee3bd1b68ec46ce3ad1b2828c6c23b41b48000ea42b01a28d246aa0700d5829035838d1c08c6071e0030bc87342ee0e10ba83e42e60f80b883802de1310bd8dd000034218711ec71c0030b981082ee09a0ba81802e205f0b781f892003624200b491a08c240822c8fa198,
0x42a25bc048028000c09f00612e403a3191c6882c70a10f000084c02e0a503c92bc2e43c01b78ac86ee3bf1b70ed06d20a31b08eac6c80003a91c785603451a48d5461c07000180203561ac083043072037d085000842213a0848590a4018e20e081c21e0000001c7861c003083043063238d1c68e2406637d0150de410a5c5,
0x421a39138f82fc0de3601590ddc76c36a1d68d941463611d58d9000075212391485600391a28d246aa30e038000c0103200d58e4871e00038f002021a3911c2084435a00038f002021a38f07f884003852b17008341b242607b842000410b094883c2004280c914b022032401413100f45c90080e3471e3230358e000144c3,
0x46ee0000d606a81484c01c9824c34e1df0d2877496e050259828c3461e40d487943623621d98da075e36600006b03541ae260028472200103580900da0d31c1006c6f20852df0144b6a0d62c580641400061a7844c13e0322ab81cc97606a18d80d083e0260830e40b0009d13e01ec35a05505281e498228225785c82f2387,
0x46fe3801c10e107281771870e4c1261a313d06a44f24ba01912e001809e00302840b41a714086945004c01c986bc1e21b11b10ed86d43b41b4828c6c23bd1b69eec6be2b21bb80003581aa0520e441261a714206944f04c401292e001809e00302847221a90f2868c3c81af07886c46c43c01b78ed06d20a31b09eec6be2b2,
0x40d04990cf924433648506a801c01010f00014d06f221300b9c7c0700001c00e30728177187843020c06d1ca801001220a001850c83a164209837400030f0030c600081091ca067c9300ad0360004658378035828421000223d838420e3880858df421a3841088e0c21e00038f824400e1440378d800000700d78ddc6f237b,
0x49721a225b08909641a1258053c95c0790520e447563641d68d9475e3661d98da07683691db0da877036b1e00dbc7903730d88d882f63740378d800001ac0d50e5835820e00e002440c20d0d5906814c21300b8000e3c2101050c5c21639400200245c60030a190a425241307984280041091ca001413c32d0568c943aa319,
0x462c0fa23f066490419a03500040da3951058e1420e3880868e10422383109805c21e000003802061c39338f80e02ec0030bc8e1c2ea3820b88e002e63810b78dfc0e21b81ca87ac71a1e71c289f47061e11c085d06fc1e01bd07786f01dc1bb09cc35c0930d4876c34e1da0d287643461d8266846c98a1a525e8898976225,
0x442213810783f441a37b28b033441637a001001000a09e1968a1c62427718809d461c17200488f099a11b259068496014f25701e400e00829a0de442601738f816c7903731d78d9875a3651d58d900001ab0528df072c0000d606a86c401c1078df041a0d90020010012205001850c82c12620983742100020858e5062416b,
0x40001441a30d6448c03d1c0072028400722e81d828223909f88e027a1b509d856c07800d1208a700720e91228a7c48629e11f8a7406e2102a605e8a9c17b2a584f40760370a280140007521870c946223431898d186b22471bf801000a10d0018334000006004145882430f1bd8e1420e1a90868e3c00071e004082c6f401c,
0x40284b400882946f803b01b892402403705b111c70214500285ec6e82b21bb8ec46ce3af1b30ef46da3c01b7828c6c20003a90c3864a3151888c841401760bc01b42dc27d1a20d0c6261ab1c1001c2862520a082a027e12b09e829c2760c2000051061c4471c0801c27a12e0a0859c27e1c309d895828635022e81d8894111,
0x40005b31a20d0c35a37f00a890c278245036090418e23f0bc95281d055d04515441d454d10900e001a03d1c0091c6fe358014965017a49102105c80063490250d1c1081710380d5407817503016140c858306a11fc17459103c123409e37d0150dec08a3890198e300205b902316dc1445c5029172003e09e00312c815c4c0,
0x472c1ad1bf8d0830234504e89f002627906609dc196275065084c02e753017028407e2730fa89ec5683b31b40ac86ee17b1ba0ec46ce3bd1b68ed86d40a31b089fc6ea3ab1b20000e3c20a20f0c3800a32518a8c446425b30bb05e00da5800b715fc700006052853c13e1a025889d895c01605080fc1463611d68d94756364,
0x4b6403d0bd8dd05643770001c7841441e187001464a3151888c846ee1760bc0de00da37f03716e80564b60138df809c316073120807451e06305c800620e00e05c40be17503008441fc48101a923409e5221058df40543890198c680d420d09c96e408c5c502912e806451b0c6027800c3131c113000284b400882946f81aa,
0x470802c0040e3c82624438f824400e1440000c3821a383001042c72821109d843437e20b14684241ea1070338c587145290c8909410e51d16c10640e810f0000000e3c32018a00147040030ba83e42e60f80b883802de1310bd8dd00001760bc11ec7000030ba83e42e60f80b883808f41972bf8e002de07e2c0834c8fa0d2,
0x40e017613d09f055c2751c4000c2ea3400b98cfc2e22330b78cf82f23870bd8dd0f0e37600001c02ec2731c28508b1001a13d004c0d400113e86040da0d113c83304ee0cb13a83284e60c913f8dd40de3600000c606843761c081c0afe37b00e084427020f07e88342ec5161bd882c6f4007004084c02e00038f104861e008,
0x48900a9226017048a3571238d6447e15309d001c28a00509e858827e1250a086e42862423a980e47623671d68d941463611e00dbc56437700005e04f82770b7829035a03c0358e286b013a0038918366143121050437213f09284f42c416e00185d44681730d885c43601450029d4c05c1791c385ec6e87871bb0000e3c1aa,
0x495e17323f01c0076037124804888e0a7228806047e0da122890048e2410bc83c0ea60390518d8475e3661da0da45643770378d807563643c38dd800027c13b81c02e21ad09e8d0872200d01b84480720ce1a480ec68a0c525a82389620ed0500018aa00c704f807c4800152e4804048623e1c680c4b2a10a01d80dc492012,
0x425c4470539d4c0723c01b7828c6c23ab1b200004f827703805c435a13d1ca88fc48401501c00344820a501d80dc49201211f836848a24012389042f20f03c38dd800027c13b85c4ea413d01b00f0726006050823413e00c2db011497200b1bd02e869a01e036000406c00d0358d6c07223f12100544820a505281e407a022,
0x401a06c00080dc04606b0168d3801238000512e80645bc00780ec06e75301c8ec46ce2b21bb81bc6c03b61b50ed06d200024092100e01ad226914807809f1c9809413c006262803814a1601ac81d878036f0518d840001ad22e828007a391012827800c4c500702942c035903b00f07260a102080dc16c4ae00b0d0872245c,
0x42121c108583d820e0c1214864c83a0e70040e5c00a382087800063004419202c06420af18a8404e3e0bf1230054486083120831c48a06c000092047c5502ae1554ac239800e083c20021109d083451e52c088148031c002002082c6f4007004084c02e00038f0c946320040040e5c08c4b401d96e005434802c0df006a038,
0x402475301c8ddc07a5b301f8d1c0d24b30518dec08a5b70468df40545b9077154422444c02e0d240764b504715741a04580200d540aa4c102d0e080365be02892ec01234f011914c04027f1ba8ac86ee3c01b78ed06d206f1b01e1c6ec3b61b50ef46da3b11b38ebc6cc3ab1b2000035a13b11f028406e1711cc800821a24c,
0x42c210b091891c2fc10f000001c01032405a0c683f23150830c4c56a71f06009e8026277085165006238c00817200f44c50070d6409a5611cc155009634c005850c4864b804809f40322790c216f4014585045960c22a58a0120e0405a06a00089d436006d05d05e42d807103189cc46648501792000be47e03811ec1c0249,
0x490802d0bd8dd00003181c08e0c71a1780358e7000617713885d42e21710e905e426617303905bc0e24950cf123044448503b85ec6e80001948d347023911c401c47361b313d84242ee0812c881e091a04f0000ab86421aa38f0e2048c1420368e6800800301a00140e8009102107c04c418033905c37610600104241e410d,
0x441e0090a3109041c17b1ba1e1c6ec27f1ba81bc6c02b21bb8ef46da3c41b88f006de3b61b50ed06d27bb1af800035a3210d5130400609f1cd005448a23212188c448223011f86b828439a15788d84920123a980e4f7635f00006b46421aa38f0e200da2461ce800c2de07f0b981082ee09a0ba80c02e202f24300f8920036,
0x415859103c123409e06c00081ac7381791c381c47363890198e4010c38c0080e080363800050d300165c502917301485c800f96f80b25bc00792e00182af11b051400a75301c8d505063190c7148427432817310b049a106001043c3801090de842c37c10d1c794c052e21000e083452620f14a082c6f471f115084c3d8528,
0x43d842410714a041e03b01b851400a2490091d4c0720a102d0f206e63ab1b2028c6c23bd1b6800035a3210d513040063931c980f42b645301011300b813a003850c4861411ae84fc2c613d1ca921405e48002f88fc544170001955408817306d891873a27600989d471027b08489f407827908409cc57817704085d40c016f,
0x448a1ef12184f04821ee11f87b42820a809f84ac27a0a709d8308a9421022302d828a005124804800075201e0d0c06e39500680e442e03705b0d843d43420b980f42c04cd08d92b80f20a4003027c7345681c5911c70232c0368c3c708430095104c1b8106001043471e5341bc9c7c4540090a3043c38010b0df042437a213,
0x4ea403c0a18e7435e24600a850800e243152891455424115488fc2fa1410e604fc39613d0e504ec39255917915845f246517f80e001a0371ca8d843d43590f30d444f83420b980f42c04cd08d931434a4bd11312b80f203b01b851400a2490091d4c0723c81b98f006de3b81b58eac6c80000d682947341af1230054284007,
0x492a19e246088890a0770bd8dd000034d1c08e447103200388e8000e13f09584f414e13b06111181d0141090152c3de145002850c73a0003a900f00723431228e7c18413a00391181d013d052850423e13f08f152c3dc145002850c73a0003a900f00723431208e7802a2470d78914464243118890446023f0d70924024000,
0x447e17c09d8100a9e0e92ae82288b204c1a382106aa03c13e004c4ee0db0b9000c4ea1f60b881c0b060d423f82e828a005124804828639d0bc8e1c4e638509e806028205d13c84204fe3753c38dd82f63740001d4807824603805d807245113d01b4b2016e0ba0de87420030ba85c42ee16f0b887482f21330b981c82de071,
0x46cc0a31b0800035a03c12301c02ec0391c411444f406d1d1800c2e603a0b8858c90604e13e80f06fe02b1aa0228b7606e2ae01b096c043122005469409f12183bc47e15422701f04920123a980e42f63741590ddc76636800006b40782460bc05d807206d2c805b82e809f12004fc7440ef121005427c00712084f848a06c,
0x40be585032120406a37d01516e408c27d01e12d00763540260d200b045802011300b813a00384fc74424109f153c1d234703492cc14409e003028411a5b60228de874227908405d40c016f05616440f048d027851400a0a51cd050c73a75301c85e470e2731c284f403014102e9e1c6ec27f1ba85ec6e82b21bb8ec46ce3af,
0x418a4bf0a812dc0a04b305192c41da1450029d4c0723bb1b60ecc6d03af1b30eb46ca0000d685080720a11d1000c2e60420b781fc2ea0300b880bc92003624300f890802d1c6004070401b1c00028b9001f2df0164b7800f0bd8dd05643771e00dbc76c36a1da0da40001780bb01ac13e3a106d89d802617200189d4282171,
0x4140346067890414a23f06d114403044a04a092402434c00592e001809e00302947340a11d1050c73a75301c85bc1581750300ac86ee3b31b405ec6e83af1b3028c6c23b41b4800035a03c12305e02ec039036923027a3a4003850438e13f03e04f412813b054915c5e844f04f912c19e4490670d4c3c434b0218d1c0d2345,
0x474e002084859820e12a000043821410c2180e9800617301d05d43a616f05585c40e0483027123c22e48101a91fc17406c00081ac7421791c385ec6e806f1b0000013e37a1be0e286fc0700bb0e9409c37f01592080745bb03705c80064b602185c40e034a05b91fc1745520810dec08a24200a96dc14424503092c80d2554,
0x473849001b01a800206d06a161009458602b960810827c009843c00027b02409e40a827703309d408e2730299c7c0701761d285e470e38000516f001e38200d96f80b238c008172003e39403117400ca06f1b009fc6ea7871bb0f206e62b21bb8f006de3b61b50ed06d20000a1027c27a3471a48de86f838a1a5954c6fc070,
0x40000070040cb415a319034002424471f01c05d800617113685d42e217909985cc0e416f03892641d84910ce125433c48503b85ec6e80000a10d3470238d1c88e5427a5550388ea000410907a841c0ce41903a001072e0090a410c074c10d11e842c2482470f98c541323170620cb026e324024920411648305d926029c318,
0x40ca4cc05f17301485c800f92e80645bc00792e001844c06f114403045204a916812e03b01b892402423f06d1d4c2381450b411281283b31b40ac86ee3bf1b70ec46ce3af1b30f206e63c41b88f006de3b61b50ed06d20000a104f448c32c04f8ea40da00200210c074c00504f042c2485341bc891c08810d1c7884c02e10f,
0x47543620d68e6835623c000002414a3a703716e80564b60218df874e34a05b954820438b05a8df405437b022890802a5c706c16e408c5b705101c475024503093081364b401d92c80d25540500d5817234802c0d1819e24105280e001a03d04480dc03c34e0048d300161ac1cb0e500c41ab02b0e4010c38c0080e000145d0,
0x4afe3ab1c005e42d847a03185dc24447e10d80000123761a30de80e237800185bc2c417702485cc08427d01085d4060171017924006c58800d121005a06a00085e470e75308e05142d044a04a05ec6e806f1b0000027a34c1c08e3464806c0380d8c0041091bc041c6c610f0000000e3c10a0860cb061c3a71d380000120a5,
0x447e0da3a9847028a168225025000e00829a0de44260172180e9821e00008688f42161240378d804fe3753c38dd85643771d78d9878036f1da0da477e36e1d58d901463613dd8d7c00014209e8918e3c32c1b180082121c1083830485219320e839c64836318c0dec0da0d100004f421c10a08600246ec3421a60e0471a070,
0x4b9007a26280386b204d2b0820c70000a1210054b78090122841497200b2af852469a01e01b00344820a501e80886ae09b1a381a468601601c8e8855e2ca0d60e243560e21870e9c6ee03d26185449660a32d980fc95e041050001835e0f10528ea813e3a9004001000606d002827888e0a722880608b409701d80dc492012,
0x46be0a51d4800035e37c1b106b47341ab1be000014a3a91c10c8410231504c923409e48101a8e2406637d01517142345b90771c7c0702b21bb8ef46da3b11b380000da177002828474e01a0350004b12021036852c4f801323d04c84f205413b81984ea047139814c2ec1b313d8600afe3ab0388de06f60452db8234718010,
0x4aa20ea2ae822889a0580a280144920120a18e740007521aa0c5469013c0a000f00723aa00680e409803d0ca11600fa44d0e2850000e03700f050c1be13f06184ec15403b01b851400a0003a90c646a834d1a404f08a039a00680f411203700f00e40b045204a914403044c06f000007434d1a78d2027a35f0788ac86ee7bb,
0x40161ac1cb06ac0224b502316e005437c01a92001323141c10d5407832104096440f048d02780ec06e1450029d4c05c71f01c12e00184ba019131004a09e003028474e3b11b38ac86ee0a31b082947523c01b78ed86d43b41b480000da17713e80146323881d583bc48401509f001c48e101120831c48a06c11f85f027605c,
0x464208118a82642ec0030bc89b82ea1350b980e82e20700b781f89200bd246813c916221241813890203523f82e88fa0d20bd8dd00002482aa88f86b02471bc0de86f837e1c30e2071a5940368e6800e13b01004fc0bc45201191700ea03600680e47541431ce80f411014102e914073413d1af8d240763580070d3801234c,
0x46b234f01b8ebc73223f0a9800006e7520b880f01421ad09d8eb873023f0bc95802fc55d0a0154427e54d0f88c9005032100a0c5402231107e09240247530171c7c17e00012395549604b426013143563ad1c005dc1f41790b611e80c64820a611f84360001a30dd86f437e18b01c47583982b005f8aba1402a884fc648049,
0x4b0c0572c60aecb141852ca0b0cb101830bd8dd00de3600000e1469a3591a78d4469637e0b805e00d427d1d882f0b0c05703600044f816303580b40e214c0bc89a490a02f24187380de3600000e04ea413f1a58df82e23b0003850c73a13b01004fc0bc03d04405040ba13d00c114804645c03a914003c1450028000ea434d,
0x41f4319034002424471f01c05d80061750e785cc0e417b1ba00002e01780b701c49084831ca0e5021400210885dc212128083849ca3c2da20d0b6421e0000001c7862e10c105000c7663a6085870800010e08610c07642ba13d048463a1d10bb000c9123080b985782de15c0ba857c0e000103682f04e61f813b84284f20b2,
0x411034b0218d6001c34c00592dc0dc4c401292e001809e003028411e03b01b9d4c07244e03e114018645d02f0ecc6d03c01b78ed06d20a31b082947520000d684fcb763b30bb884003851e16d88341b241b094042000420f148042c1ec10706094845b841d10400100080031d9882c6f410d1c7884c02e10f000001c010316,
0x4b2a02903580f84f801324382004f604813c81504ee06613a811c4e60530378d804fe3753c38dd800024811f0df86b03781bd0df070c3881c6891c0e031a1c195542ee3b5003027c0640a102092ec0124ae00b0d3c112342011111c256452096028c6c20a51d48ed86d43ab1b2000035a13f01e8ed001a03904f80dc0ea03d,
0x420e12700380200123b8087800021a3b70001c7863231620d8ee4004109094042c1ec107060906821c41d073800063210e18b04300123b8087002071e41b1228000e3c3160868edc00410907b841c0de10b053109c28e425043906c31a0041cb80242904301d9043c00000038f0c6462c3201910c9465a10c1db0e680d8001,
0x41a437904296d41ac37b02296dc11a387072970c1ae17b1ba0eec6d82b21bb8ebc6cc3ad1b280001421780bb05c80da3bb00e084427420f06314805ba51f073001000800310388341b241d0b2001c01021300b882c6f40091dc043c00010d1db8000e3c31918b04247741431870e348260f300100102140020028634212128,
0x4b7608f1c38394b860d71c480ccb8a11a1c6004055e2d51928e5c0123b80868edc21e00038f82fcb9007a050001813e02513f8dd40de3601590ddc76c36a1e00dbc1463610528ea477a36d1dd8db07663681d88d9c75e3661d68d94756364000091c62c31900213103543bc00185d426a17103805bc0fc48b11091fc17447d,
0x428639d0388eb007a0221a5810c68e0691a180586b21e60d60e580760371248048aa81032238e0428a0053a980b861e384209837047e17d2b082c0aae07318d80d083e02608300082160a620d8ee42123ba001001000e00825781049660a325b81406ee03d2d980fc6f20852da83586f60452db82346fa02a2dc83b86fe02b,
0x40d63b5003850412c13b01004f46be13f02f114822634c178917042c038006850c73a03b01b851400a0370268000ea45552b015586b23481a780f071001313a8e204f218413e80a44f60b413b8428b140242ca00c40d40010368eec2e603a2418e184e63850bb8ed470401b2df01449760091a782e006c00d01c8e882f2387,
0x422203c1c40d380323490250d1c10835801489f0026585045960c22a2750d812000be47e03805c00061791c389e43082730fc05d426816f03f89ec16827708501c4338173021162804848601f165006249001b051400a24104109140c223f0be89fc6ea7871bb05ec6e80003a90908aaa3242b00c48aac37a1be0e34706176,
0x400410b07984241ba10706e000021c10c2098ef870047a03185e436e00001e8dd82ec0711dd813890403a0b90eec0d80010bc8e1c6fe02b2dd823c0de3601d98da056437700002842ec06a0380ef46c41ab03506b40164ba01912e00183b61b50ed06d200018d0d3013e388003850c38813f11c050447213d0da84ec2b644a,
0x4b8a11a1c582d4b8e2281c78430b961a82ad0a98ab806c2af0414ac417f0bd8dd07863701590ddc77e36e1de8db477636c0001d481421760bc01ac28424501c8e5402a24709e890c27823f0f6891473e2411cf15281d003800680dc72a3421c700f477647a03180ec06e249009111c7021450028000ea430e1bb05d80e23bf,
0x40e23bf3a980b861e3842098ef821e0000868e3c6ee03d2d980fc5643771db0da87563641de8db400071e004041c1421761a706b073e0030b984d82e20fb0b782b02ea135249867491e11624682309162202cb07f4b240b32c800f0b1c1fa13e01ec5622d31ad0be86ac14a1aa02286a42f50d68e8870e0e52e1835c712033,
0x498e1a70bc8e1c0d43bd0388efc61e3842098ef821e0000868e3c6ee03d2d980fc28639d3a980b87563641590ddc7863701df8db877a36d0001c7801010705085d80782451dd80644f807b2c500905621871c1006cb7c05125d81a8636034001001000a0871908050354396003802083e02621201bc98205a0bc8e1c0d43bd,
0x4b6603f23d8e0069604325b81405643770bd8dd078036f1d98da07563640001d4814217601b85e035a14211f04f027c16e0ba090c78000709f84bc27a09709d81008be19622d85248b20d01ad82706ae09b1aa815435839f1a782e006c00d01c8e542821202b105fcabc1052ae01b0aae10401d80dc28a0052608168986151,
0x41902b21bb8ed86d43ab1b20ef46da3b11b38000e3c0a10bb01ac06e1780d6802020e5571a70f080b813a003913422414108f954018e14500284f412a13f0960000ea40371a405088a42411e08e1890403a1c600402e40032e401e82e239926280382740071ac81342821562b0820c28a0051bf80acb7608f038818c6ee03d,
0x4080459068157015e320043801000800301a0c680e624600a89047822431e005d426816f03f921807c38200d96f80a213f09604f412a4bb004914c428007004092402434901d92d411c35502a93040b41431ce907c04c424037891477603d0110d0c02c4af020911c7021450029d4c05c30f1c2104c77c10f000043471e23f,
0x414a3a90001d4806e1ad11f091c6361411e2018c0e037e13c85644ee0f013a85604e615723d8734f0e3760000d086ec1791e1800c2e635e0b781fc2ea0300b880bc4fa02124300f890802d2c400680d43bd038818c8f63801bb80f4b6603f0bd8dd07563641590ddc0007520a08d301423811c185d82f03c000385040fa13b,
0x46b609c1aa81546fe02b1be80a86ee03d2df0144b780902e586a098e1a72608168b7608f2dc83b8b6603f050001835627b04f803097600925c802c69e0231a680786860b622f04c08b007d22982588a205d22382a04920120378d804fe3753c38dd85643771db0da87683691e18dc077a36d1d98da07623671d58d90146361,
0x40523c01b78ac86ee00005089f40da3242480d6077804d1ac0038ac23982620ef0aa81032a884fc63009a18a826462e0c424203ac902035241813800a3a703600040d60242c48084b1601913e004c4f60480388c3892627013c81504ee06613a811c4e60530bb0f002f23c31938ab4ac61962ae834070401b1c0002871e10c,
0x41d657f068920c09c47b0a5801474e06c00081ac034145002892402437701e96cc07e37f01596ec11e007004043c00071f01c09f002627502389cc0a627902a09dc0cc27b02401bc6c07871bb09fc6ea3b31b40ac86ee3ab1b20000ea40370a002842ee38303816207023c51b106ac0501ad00713100f45c90080e3417a595,
0x406e14005085dc7060701a60f1814a24000a84f000e24304184fc0bc56002691700ea3581de04ec040247039891420823f064114804655605c0d3803258a0a6921c10031b01a124409241f013050c73a3251cb8008008106001042c14c03d01100247701091dd106c7724471c0843470631804d0d0c1623170620c3c264484,
0x40123b824201a000a3820848ee88363b90868e0c63001d18a804462e027190805061e3890d50e5835a00b25c0240b7a00a1c08f14b1202125a823896e050260816800e0080878000e3e03813e004c4ea047139814c4f205413b81984f60480378d8035e37c1da0da45643773c38dd84fe3751de8db47663681d88d9c000752,
0x435602818d80d028639d26201e883e02601e80886860b62e4804020c38d2238e0471a0361878e109220492098ef864a397001001021a38f003802021e0000a280144920123a980b8e3e0381db0da85643771e00dbc00003705085dc0d600418c802078a08024300f8636034035000483e02600100100da0d508300082160a6,
0x420823f0640cb429045201195581704301d90d3801210d12406b072c41e10606ac0d410f000051400a2490091d4c05c00001b9c7801214025d8c6878e0a509e001c4800150a08258276020122841047e0c8229008caac0b81a7002448e0b0121820c27e05e25d0144ac004d22e01d4b7e01b1ac003870603e0d60e5890e080,
0x4f0e37613f8dd400003705085dc0e006b00484182141401e38e2461c3830d680242180021a786142121652c58c1483e19024305b46343c725d0144b7e01b0878000e3e0380d78df076c36a1590ddc00003705085dc4fa06b00484182141401c10d8c02a243077890423c13e00384f46c603d044850c4ba13b010091c0e6245,
0x44f60481da0da45643773c38dd84fe3751d98da000003705085dc0e006b0020c646c600e0d60e2498807a1870e0cb92010086000871a0310848594b2a02920f86406b23af18d020069c01924300f8b140241a60f187043630878000ea602e38f80e04f801313a811c4e605313c81504ee06613d812035e37c1e00dbc564377,
0x40702b21bb8ed86d427f1ba9e1c6ec3b41b4800006e0a10bb81ac6303c800a890c1de23f0aa09240240003a9090048824601e04fc78e10e20d8ee462e0270d50e5835a00b25c0240b7a00a1c08068b120211a680788a205d0a00f1c2160f6083830483a0e70040f1496e05038f80e04f801313a811c4e605313c81504ee066,
0x40103c500002842ee06b01b80106323c900d96f80a238301212ec01258b00c8d3c04645301004e800e13f1e3850c4b803d04405040ba13d00c091c088245030890410445000f155009634c00586b072c27c00986ac03a27b02412e012007118216f4014381016921413427302989d408e27703309e40a81450029d4c05c71f,
0x477636c1d58d901463610528ea40000373a9050435a3c81e389142fe247071958c32c553177090423c45e09791380f800001b9d480783171a50d6827e3a61d304344a210b07b10c429041d073800021c31919680247083be2090e1021a38f087800000071e187802078a3c918c0f2000003705085dc0d60041b184880e0363,
0x463e2a70bb0f00ab62f30bc8f0c70401b1c0002870e0e51a987886ee03d2df0144b780902e1835c97e1502d980fc14000604f8e2097600925c802c6363c422b071c69a01e228817469e023229825848c015124804848211f121855847e155122848007a0221a182d888e0a813f8dd4f0e3760378d805643771db0da8768369,
0x45643771da0da44fe3750378d80f0e3760d78df077a36d1d98da07623671d78d987563640001c7868c34c1a706b02ee06a0508f100363830a696f80a248704012ec0d42b21bb8ed86d40000d585dc14206d2c50c6878001913e004cb1414d13d81200d80010388c240d603e24585b890e08013c81504ee06613a811c4e6053,
0x4b780901c083ac97201d242826863238d083809883c03418d0f00b160192c4808400400413e004c01202c03600044f60482098ef80e23ac0028e0821a38319080506fe02b18b809c62a0111bd81146ee03d1878e2498205a2dd823c96e05025a8238b6e08d2d980fc00e0080878000354396139814c4ea04713b81984f2054,
0x46343882e801949980be2620094b7800f25c003013c0060508f1021e0001a38bb08961671a680788a205d1a7808c8a60961230054492012120847c48615611f855448a12001e80886860b622382a03543960d68f20ea602e1de8db45643770378d807903731e00dbc7683690518d8414a3a900000dce3c1410bb81a875800a,
0x40720b901e84448b4169225859c00003a01b0d186ac1411e2005064016f260814891830a2e200cc77a36d1590ddc0001ab0bb81ac13e3891c40af86aa2f72c80c2caba14024685bc6420142608148b880331c40eac4f807b03600040083970bc89a80e20ec0048e109300ad24305b47280621960158648028158842c63001d,
0x44e605313c81504ee06613d81200e20ec24c02b465805626602f87280622e801945643771df8db875e3661d98da07623671e40dccf0e37613f8dd478036f1da0da476c36a00006ac2ee06b04f8c80794015122841447e1f212084f848e0e31218408abe14a2a883a8a9e0e92a982dc00024818b8d206943461ab00e479200d,
0x46fa02a0858df4b7204610884ec90009925a004420e06f2948644628382212821c0760370a280144920120868e3c61e3c50020e5c6480282620094012384087800063001d25c003006e3af3a980b8e3e05b1a70064b140241c1006cb7c0591a60084b1001a1c00028b7800f1ac00a4b280311c60040b9001f13e004c4ea047,
0x400031713d0df80d41771e4801c27e1c30a1872027612d22504448ba07601e00340723c90a08f106ae0b31a382106960572c98458b061152c382ec7160b51bd81146fe02b2e38360b6e0a22dd81b891c17026101ac8fc26625902b827a35f241031096c027191051c6242031a4812862c3ba21303dc82c1262c2822c210002,
0x413c006050814096c0270d50e5835a3cb1398324b160192c3015cafc0b11a782246941951a100888a4095227896888e0a70378d805643771d98da076c36a1da0da41463610528ea400027d18b80f44e813d1e6010414039125700588b812e1a1008888e0a71d58d9000003d09e86b479600103681380e212124103100de360,
0x47523c81b98ed06d23c01b780002f00700d58c5c4f45880350f3c00e14306f84fc18613b12c850438c0000a204f063244f2280f386fc0710db89e42b227707809d42b02730ab9e1c6ec00001e85e479a3940bc86dc2e215d0b7857090a07724105300e000103682f00d60241bf80ac70401b1c00028b7606e2df0164b7800f,
0x408c5c401996e00543880278df006a48c056120015616e00185c405e17501812101d617301d120c09c1771e481b000238000516f001e37f01596ec0dc0041cb8c900504c4012802470810f0001c7c0b631800e92e001832c02b133017c09e00302840a04b60138ef46da3b11b38ac86ee17b1ba01bc6c03b31b4028c6c20a5,
0x40a013d1e612d804e1791e6851400a753049043c00071f02d81bc6c02b21bb8ecc6d03c81b98f006de3b41b4828c6c20a51d4800007a07013e86ac4e83171e780680d43cf1c00028b7800f04f001814205025b009c7663680518d8414a3a91da0da456437700005e00e01ab18b89e8b103d01c10c8402831500893040a44b5,
0x45643771e00dbc76c36a1da0da400003d13e914035606b04f8f3006206a000965405206d05e0d640ec58602b917013034a0ca850000e44f1e7050c1be13f06184ec1544510440d300425881e809ec1c857e0588d080444471c08c3c78a0091c20dfc05632c02b0e3002031800e96ec0dc4cc05f172003e4b8006027800c0a1,
0x40040040028e08e3e091003851462a01125a8238642014260816878036f1db0da85643771de8db47623671d78d9800003d13e8c5835606b050802028413d1e7001c28209809e82548ba07622982246b00291a70064b280312c500902860df1c6004070401b18c0074b9001f2df016497000c0a28014ea609209d82a827e0c3,
0x46de2b21bb800007a27d18b06ac0d60a100185047a20d9106007021000210784004220fe0838098a58110291063c83c03419200a063406a26201e89740512e48040b7e01b085849071a0311c1809048e2a02ca80a4b160192a704f86b20761a782244801b522e04b88a409508780004260170868edc6260ae259828c41637a,
0x402e00001e9c7862010c10505082763d2001041c49e109127042c25242e17390b05ca4280c90ca850a3280f48c900504ca18b932062a4c403d173c5ac5cd04317240203931880e4461e38d018966c58a599162165405235f17e8d745f635903b11884c8460131117013010f000043476e71f048801c28a3c61b90f106e23c0,
0x496a08e190805098205a00480b08263be0878000e3e05b0868e0c0e206323d88646ee03d2d980fcafc0b11a1008888e3810a28014ea6092187838895e0411db0da85643771d58d9077a36d1d88d9c00003d13e86ac0d60a109f8e3003820d1a9083c6a62111ab041800410b09184247182470f895302f223e0ad843c000213,
0x40b4009016104c77c10f0001c7c0b610d1c18c3c1c44af02084fc7183ab1b20ef46da3b11b38ecc6d03ad1b2800007a27d0d581ac1421421e981a897405118d80d0b7e01b20f80987060240830e40b160191aa085469e0891a4065068821322c89808a412c226895c8922540d68058562186001001000e0080028e0862a011,
0x41da5b301f92bc0821791e6851400a753049001c01010f0001c7c0b62b21bb8ed86d417b1ba0ef46da3bb1b60ecc6d03b11b38ebc6cc3ad1b28eac6c800001e89f435606b0508e3000e13b1e904f479c1450029d4c12431107e12c41da20b1bd05047a231701392dc0a0002002001c0100051c10c540224b50470c840284c1,
0x44bc44d12c112c38844912a913c4b61421e981c40c647b10c80080082b10c306b402c57e0588024058342011104c77c0051c1111c70210d1c18c840283870728c7c4fe37f0158c5c04e3150088dec08a3130570de410a31107e0ddc07a30f07113040b45c306b92fc2a05bb04792dc0a04b504716dc11a4b305196d41ac4b1,
0x48a03cc2de003c13c0060508e3014a3a90518d847683691590ddc00027d01e86ac0d63ce00d8e0c07c5be028921c1004bb03505d800631b01a05d426a17103805bc0fc17301d107c04c48b11011fc22a47d0cc120c1761061c816383f4582042160013a58602b8d5042a35217b0d203283460888d1042634a0ca91644c2457,
0x421e00038f816c0d638c1590ddc77a36d1d68d940de3601e40dcc78036f1da0da400003d13e86ac13e3ba00185dc2421750af85cc2bc1710ae85bc2b817b1ba00002f027213a09d84f027a0388ee400410b053042477441b1dc843c00000038f0c6421810618b0f3079c00001e89f435606b1c60084b1001a1a6822070000a,
0x47120332e28148b6a11926000509600fc190021c628074188062c84806f20f809883006720a03d06ec0d10830f300d800118b8f3c0e23b913d83904f20cc13b832c4ea0ca1398324afc0b11a1008888e3810020e5c61e3c51058de821a38f0048e1065805619200a063001d26602f898802525c00302f23cd0a28014ea6092,
0x47563641e00dbc76c36a1da0da41463610528ea400003d13e8c387180010388ee40da0d113d83904f20cc13b832c4ea0ca1398324afc0b11a1008888e3811bb80f461e0e22d980fc95e041050001813e3ba0358e302f23cd0a28014ea60920378d805643771d58d901463610528ea400003d13e86ac6fe37f0bb8eac6f2085,
0x40d400118c837c0da0d122882202840071bb80f47180101c1006c70000a1a6002c28209809d84b4b661a02e4007cb7c0592de003c97000c22e8e4413c0060388ee414204113d83904f20cc13b832c4ea0ca139832495c0162bf02c46840222238e042f23cd0a28014ea609209f8ed027a3cb0d60e5835637f0378d80564377,
0x447671f115800007a30f0a18dfc78a00911d9c7c456142003850415013b06111180443431dc8c3871813d1e584fc7681ac1cb06ac6fe1450029d4c12400001e89f47740070a0826027612d22e8e441420410a1894c95c0162238ba828a0053a9824827e3b409e8f2c3583960d58dfc61c38c1d58d9000003d13e8d0c77239c,
0x471234f04486b479645204a85e479a27d1dd0ed86d40a31b082947521af1be000007a30f3a904f479c00f2de842c13c00615801ec1423890d68e3069a08822802a82f23cd13e8ee87683690518d8414a3a90d78df000003d1879d482763b902092b802c0a01c8917025a342011111c1843ab1b2000007a13b0d68e3078a009,
0x40f60a11c485e479a27d1dd0d640ec45c04c050000e13d1e7050c6fe13b1dc84fc79e75308e0f006de0a31b082947521af1be000007a30f0a206b07a200f2de842c13c00615801ec1423891a6822035a3b4228030c2f23cd13e8ee87683690518d8414a3a90d78df000003d1879d4827e3cf02c96fc30e09e0030ac00f60a1,
0x41463610528ea47563643a98dfc00003d0d60f440247531bf80004923cf0029d4c6fe0000a28f3806e7531bf80000763b91b106ac0b61ad01c9c7805c0003a98dfc0824ae00b02807221ac1e88d0804445c04c111c15014000384fc79e13d1e704ec77275308e050c6fe3ab1b2000007a30f0a20f4803e5c90c5027800c2b0,
0x400e1441878f4828a3ce1e40dcc1463610528ea475636400000f472c0070a0826027a0950a1837c27e0c309d82a88ba07622982248a20881ac062869c1871a6042c63001d2e4007cb7c0592de003c97000c04f001814203f2d9061856007b0d50e582f23cd13e8ee86840222238e0461e3d20a28f3878036f1db0da8768369,
0x46d403b1dc8ef46da3b11b38f186e43c41b8800035a09f09d8d0c71839d3a98dfc07a396000050c70200400181b400a09e19689948ca3000a1001c6c02880a082609980be22e8e4413c006050810427638c257005827a3cb09f8ed03583d100480b0a683792098ef88603b2109805c21e0001a10088e3e0912238e0421a383,
0x414844706108fc2a656617e0d7850c4ca18b118c4c624508215582264530100df40545b902312d007634802c11300b838901997140a44c002a8d5009803800680dc75e34e00492e806434c00592e0018358007131004a4580200ac86ee3bf1b701bc6c03b31b40ebc6cc2491e78eac6c803d1cb1d4c6fe3c01b78ed06d23b6,
0x474055207195382f63221708c8428c3190738c5821c312102109c494424037907018241b093905c37610600104344a010b12384242ca42f174107c3200081e2843c00032a1570c680e630e09e9c7c17e24600a8ddc07a24309e16cc3402411cf15281d04ae00b0e000145bc0078e080365be02c8e300205c800f8e4010c5cc,
0x404a3431c6043c00071f048801c41203d1cb01bc6c01431c08f006de3b41b48ed86d47531bf80ec7723bd1b68ac86ee3c41b8800035a09f09d8dd863006a1878dc874a1770990e2c16a47b0a58dfc05637b022971c1b006c00096ec0dc5b7051130813606b1ce12d80864b20348d582941791c38d2816e34607495783e8071,
0x44fe3753c38dd800007013909f04e82780bb8dec2641761d191ec29627b0c001b000257f1bd81c47403210a310900de106001042c24610907904342c20081e2891c3e038000516f001e39004317301484500550e240665c502913000aa354026116008054b10880e001a0371d78d380124ba0190d300164b80060d6001c4c4,
0x406434c00592e0018358007131004a4580200d0c7181431c089fc6ea7871bb05ec6e806f1b00f006de3b41b48ed86d47531bf80ec77203d1cb0ef46da2b21bb8ec46ce3ad1b2800035a09f09d85e06ec3181ce807042213b1068a38a522df28e8b5c84806f20c019c0002121050c50640003107041c72201313d81204ee066,
0x41a620b1bd01b000200901601c40c64131df11ec71c10d1c18c3c6e421300b843c00071f04881ac7380071048e000145bc0078e080365be02c8e300205c800f95582264530100de410a5b508c92c018a344067112015237d01516e408c4b401d8d200b044c02e0e240665c502913000aa35402600e001a0371d78d380124ba,
0x47101781bb0c644f63141900dc831e52307f0c680e621000e09181e420d06c84200041071c8883c20010b09494b02204280c900080080051c10c901683210848c5420c27a009965017a27706d924408417200185dc6f617503009e421017102f89d428216f03f09f413a2730fa923409e59103c120406a58503211f41a4581,
0x40e039e05a0c9472e59405e8024058491021104c77c172001843470617503005c40be16f03f0c3c30048d027920406a47d06915fc1a206c00081ac74217702401c47400051c10e000145bc0078e300205c800f8e4010c5cc052043c00071f06005ec6e806f1b01e1c6ec3c41b88ac86ee3c01b78ed06d200004f8d346f037c,
0x469a3781be0e202f037618c89ec6e40030bb81a02ea15f0b985782e215d0b7857090a0770380e780da07813b8af4b201091900dc862a1061398ad870000a2de003c4ea10713c82c8b101820bd8dd07683691590ddc00009f1a68de06f83880bc0dd863227b2c20e8c74206a00085dc09006f1b01e1c6ec00004f85e04f606c,
0x41a458106981b00022731c281ac7427871bb05ec6e827f1ba81bc6c000004f8d146f037c1c405e04f40700bb0ed070047a03185dc2420000bc0dd84f40711d1800c2ee0680b781c42ea15f0b985782e215d24281dc0e039e03681904ee2b72c20e8c4f20b213a841cb101821c00028b7800f0bd8dd07683691590ddc00009f,
0x409803800680dc75e34e00492e806434c00592e0018358007131004a45802001bc6c07871bb0f006de3b41b48ed86d47531bf80ec77203d1cb0ef46da2b21bb8ec46ce3ad1b28f206e60000d6827c2761781bb0ee81b617200189d802617503009e421017102f89d428216f03f09f413a48d02796440f048101a96140c847d,
0x410232c09b8c9009248104592341184980a7124006c06a00081b41a659001e161009458004e843c00027c1bd89e40a827502389cc0a671f01c05d87680711d189ec6e43181ce8e300205c800f8e500c45d00328de410a5b508c92c018a344067112015237d01516e408c4b401d8d200b044c02e0e240665c502913000aa354,
0x42ee12124c83b090a0770380e7470000a2de003c7280622e801942f63741e40dcc5643771da0da400009f1a28de06f83881a105e06ee27a1e580040d6218036834cafe1812c002744f837b13c81504ea047139814c2ec3b40378d80f0e376000027c68a3781be0e206841781bb89e80e039d1cb80147040091c20c54132321,
0x465a0ad00484882ec0030018e4c3561e90ba875c2e21d60b981c82de0711900e8065239b24c83b090a0772640c5069800b25c003070000a2de003c7200862e602907280622e801947120332e281482f63741de8db45643771e40dcc7883711da0da40001ad04f93042f000629a81c473a0030ba875c2e21d60b981c82de071,
0x419c4480548df40545b902312d007634802c11300b838901997140a44c002a8d50098458020152c42203800680dc75e34e00492e806434c00592e0018358007131004a3431c6050c70217b1ba1e1c6ec3c01b78ed06d23b61b51d4c6fe03b1dc80f472c3bd1b68ac86ee3b11b38eb46ca0000d6827c2761781c98278008004,
0x46ec0001a68e042f23800c990a049632405a041800459405e842c24610907904342c2491021002078a2470f805c800630e07205d40c017102f85bc0fc57e0cb923409e48101a91f41a447b1c001b073c17702401c473a5341bc884c02e10f000001c01071f06009e87963761dd0e300205c800f8de410a5b508c92c018a344,
0x475e34e00492e806434c00592e0018358007131004a45a04b85c405e17501800f472c17b1ba09fc6ea3b31b40ac86ee06f1b00f006de3b41b48ed86d47531bf80ec7723bf1b70ebc6cc3b11b38f206e63c41b8850c7020000d6827c27a48513a09e04e42760bb0df80ee48409981c06fc2790ac89dc1e02750ac09cc2ae787,
0x416e17200189e802634b02185bc15627d02512dc0dc48101a96140c85ba01581b000237e1d281ac7421791c001c475038000516f001e38c008172003e390043173014839403117400ca554050114403037d01516e408c4b401d8d206be37b02296dc1444b20348d1819e44a04a0e2c16a5c706c130813635605c80e001a037,
0x406c06a00081b40c8592059961009410f0000c6013427c1bd9c7c07038c008172003e39403117400ca06f1b00f206e62b21bb8f006de00004f8d246ae0701be0e2890a27413c09c82ee38c03a001072e41803380247701061e6043476e32405a0c5c1c6318022165017a2461d2043c00049102112344d63150831c7c180553,
0x405e17501805ec6e87871bb01bc6c03c01b78ed06d23b61b51d4c6fe03b1dc80f472c3bf1b70ac86ee3b11b38f206e63c41b8850c7020000d6827c27a48513a09e04e439b1be842800421107f84241ea10703394ac21e41903a001072e10d1c78c3c78a0091c20c8c2e031504c8cb026e324024923c22c481045926029c490,
0x40000701398df815616e001920406a17306d81b00022761bf01ac7421771c605e47000711d40e000145bc0078e300205c800f8e4010c5cc0520e500c45d0032955014045100c0df40545b902312d00763481af8e2c16a5c706c130813635605c80e001a0371d78d380124ba0190d300164b80060d6001c4c4012916812e171,
0x470000a2de003c2f63740378d805643771df8db875e3661d88d9c28638101d8ee47683691e00dbc76c36a3a98dfc07a3961e40dcc78837100006b413e13d1d000040d601a0368350b121072c107d80de3600000e040e037a13a8e7800206d08c01ac0345920fd962416406f1b000007020701c509e470a3850bb814cf0e376,
0x40d602d0b981c82de0712428e6c4ea39e13c8e144e637e1c582d46f60451be80a8b8e0d82db8288b72046261026c0e23a825901a496803b1ab02e4aa80a01a3033c69035f22d025c8a201822502507180102e4007c7200862e602907280622e8019407000d01b8ebc69c00925d00c86b000e26200942f23801a6002c97000c,
0x42f63743a98dfc00017809f8d2c6fc17003805d04e82780368e6c0061771bd85d44de27905909d420e49311196201d627d1d881b000206b01685cc0e416f03885e47002731bf05ec6e806f1b0000069a3811a78d4470a3591a58df82e038e03812106e20030bb8dec2ea1d30b8817c4fa04a247845c9020352c281900d8001,
0x49740321a6002c97000c1ac003898802522f04bc07a3963a98dfc0de3601e00dbc7683691db0da80763b91e18dc05643771dc0dac79037300006b413e13f03809d04f03a80198e201185c502916400784c002a8ac86ee3bd1b6800035a09f03589f491a3551d2000c2ee37b0b784944fa0570b980e8b0e0bc24181384e637e,
0x465813719201244f837b38f80e093014e24800d863039c0bb0e840d40010368e6c70401b2df01647180102e4007c7280622e801942f238012084784e637e0ba80c09083711a805d49781a31c20620b801a40b88ec070000a2de003c6fe02b2dd8ecc69409f22701f071e10c2e5869898c09c1ad045007000d01b8ebc69c009,
0x48bc12f3a98dfc2f63743c38dd878036f1da0da476c36a01d8ee407a3961e18dc05643771dc0dac0001ad04f84fc0e039c00081b461a06b00d16583f858905901bc6c00001c08e380e02791cd8f1c48e0af12281b0aba08a1aa8e90918081190021c84806f0830f3062e0c40020e5c21a38f24182ec0123842c3015c21e000,
0x476c36a01d8ee407a39600006b413e13f1d204942dc00313e815c2ee0470b986c4b0e2b813a0ea04f239b0ba80c09083711a805d49781a31c20620b801a40bc8e002e23b01c00028b7800f1bf80acb763b31a5027c89c07c1c78430b961a626302706b411401c003406e3af1a700249740321a6002c97000c1ac0038988025,
0x428013e1b0801814a3a90518d840000a004f0d8000206f1b000000e006c0350e7001a03d1cb00ec77200001b00e07283940b781c490414c24281dc0e039c0b88ec06fe02b1a5027cb763b322701f007000d01b8ebc69c00925d00c86b000e26200942f23801a6002c97000c1c00028b7800f3a98dfc5643771da0da478036f,
0x4b7a3801e700ac56437700016e86fe3cd0150ac86ee0002dc0df47960451590ddc0005b61bd8ee810a2b21bb8000b683791d980f456437700016c86ee37500989fc6ea00013a09c84ec27813d09f07600151248f3c00024012108f84882461ba000c2f637400005d82f01700ba05c82dc3a8003851479c1431c0800027813a,
0x413e4b12da8d9007e3ab1b200001425b31ec8104756364000028495e3770310ac86ee0001ca17447b010c1590ddc0005ca1c78f5c0202b21bb80007185c91eb02d456437700017187163d50198ac86ee0002e20e247a80e51590ddc0005c21c38f4c3102b21bb80007085c11e9006c5643770000e08b7e3d10050ac86ee000,
0x47c20501d98da00000a125b8f800dc3b31b4000013e4b72dd8d9c1dc3b11b380001425b91ef8238762367000028496a3de0230ec46ce00004f92d4b723660468ebc6cc00005096dc7ba0a31d78d980000a12598f701443af1b3000013e4b32db8d941ac3ad1b280001425b51ed83b475a36500002849623da08c8eb46ca000,
0x477a36d000027c9825c51b6035c77636c0000284b8636b0d20ee06d60002e0027c7cc1a31dc0dac0004bc04f8da80a23b61b500001424ba2df0f940b23b61b50000b7c09f1f200c876c36a00012e813e3690480ed06d200005092e0b783e30078ed06d20002de027c7c400c1da0da40004b804f8da011e3b31b400001425bb,
0x40000a12e58fb834e3c31b800001424c71f68698786370000027c98e5cb1b781e878036f00002849885c81f6007c78036f000172013e3eb0128f006de000262027c6dc2281df8db80000a12e38fa82a23bf1b700001424c31f4836077e36e000027c9865c71b6846877a36d0000284b8a3e802d0ef46da00005093047ce052,
0x4ea637f00009042823f60aa9d4c6fe00011f85047ea0ef01e8e58ea637f00004fc4863f408f1d4c6fe00009f89047e61543a98dfc00013f11f8fc814a03d1cb1d4c6fe00009e89047e20da3a98dfc00013d11f8fc02a603d1cb1d4c6fe00009d88fc6e60651e40dcc0005d004f8fbc17c3c81b9800099809f1b806a0786370,
0x45603760241e1c6ec00003809ec2ee40002a1e1c6ec00013c85dc7fe0473c38dd80002750bb8ff86847871bb00000e02790ba8ff46827871bb00004ee1751fe08d0f0e37600009d42ea3fb06d9e1c6ec00003809dc2e63fa0d89e1c6ec00013a85cc7f212001e8e58ea637f000050448a3f80ab1d4c6fe00012185047ee11f,
0x447c7531bf80004f817809d81ac4862770b7901c2c21431c0800027671e123043480c1240a18e0400013d38f0918216405091850c70200009d9c7848c10b20203c828638100004ece3c246084900c6aa1431c08000e3c037083891827620f12190086a81431c0800048c71e08384ec41e24120081ecea637f00009f02f01ac,
0x40061061c48e2c4923cf0000cb4ad037c1c486bc6f8000187828435840e0dc9d4c6fe0000bc05044f816f2068d70ea637f00001ac2f024709f89f02e627b206058cea637f00004fc2f027c0b8902c24a7531bf80002f013f13e05bc8141623a98dfc00017809e89f02de4091ad1d4c6fe00013e05e00d624709d89ec2de408,
0x42781401aa0d206be35f01d8ee400034d1a784f46903981d1050c7020000d682840723921cc092479e00011f1584aaa5502ae0e2871403d1cb02947520000bc09f00d61ad13b85bc7203923a98dfc0000031580d140e0008187091c6aa45201c8d243563201c58e40ea637f0001c785603551a48d1461c07008600203561ac,
0x42f006b0bb091475e3bf3a98dfc0000710bb0dd861c3ae1da9d4c6fe0001c6955464838318915586f437c0bb0908ac006b1d50ebcea637f0000d3c69a0371ac8ea475c03d1cb1d4c6fe0000d684ec1420370b88e687342491e7800048e23e1bc0e206f837a1ac0df871a5942aa8e180da3a21d51d4c6fe03d1cb0000072315,
0x406c1411a30d586fe3c83a98dfc0001ad0a080dc72c3a601e8e58ea637f0000d6862e34a01b84fc77e3c73a98dfc07a396000090027e2441230eec78c7531bf800070614005085dc0e00371a60e047827531bf850c70200001b8d208a42411da8eec07a3960001c780100a10bb041c48a3951ca9d4c6fe1431c08000142039,
0x474c1750180c583e64841b895485de3841e917007cc0381ca00dc7521791c0113c38c2461ba09047ec2431fb88fc7ea2451fc09e47363801e716f07c400004f8d3469e3511ac850471c0700b80df86963b902b89f06f62751ff161c1761761d081a873806d02709cc6fc00004f85e00e02781bf0d2c9063a61e200ec772000,
0x49743691ac003898836e22c01f400e00829a0de442601738f82fc48c3741208fd84863f711f8fd448a3f80a00d8427a3a009d8e4c2f23801a6002c9703681c00f38b783e209f8e900001ad04f8c5874c38c24201a04e637e000027c6ae3191c501c04f03491be09d02ee3711d889f081a06b1d085b875017706205cc074483,
0x46860e80020010a9613d00180d061e3c510586a483e02620c019c8280f40048ee020c3cc0868edc88e0a818d01ccaac11322982586300442aa02808a205d08780007123d42e28db07163d52e38db498409b1ab02e48b416913c8e6c71e3d72e58dbc98c09c1ad04508bc1300388e749800551aa013007039401b8ea469c009,
0x46dc4bc1b512e86d25bc1f112e06d00000d6827c6c81971bb0dc8afe0e40360e704f43b40358e842ee37113a8e786f63ba2db8d949640691a303a4a9c17b1be8f2c6f23b31890630b723662da8d90a3413925a00ec9600c510600706900ea1a208484220fe2a80404a9817a10783188f638e291082c628074188062ca3e0e6,
0x408634a05b95481c63161d301c473a5341bc8e3c7ae38b1ea884c02e007004172c6de5c71b69c7c17e4c604e13081364c002a89186e835a08a0d5817235402609147f02431fb89047ec23f1fa917826045a0b491600fa1401b084fc74813d1d004ec7261791c000e07280371d48d6001c3500ba8d380123801e70d300164c4,
0x469604325b8f806aa0552608f9c6b609c2638fb42f23c31a1805895e3771bb8dd4b663d90a08e58aa804b09e80608a001e01b0e500723920500d8013e36400006b40e038138f091c69a3171b50f244f64000bb0ef46fe3cd2dd8f840000a10380c5c0d43691ce01b422e06b01692381f648501785c077237f1e696ec6ce4b6,
0x490802d00006b40e038138f091c69a06b0bb0d386e23a80b981082de07f0ba80c02ee36324800d890c03e24200b40d43691c60f58b903ec26280387043d11ac813400a3822df0f94ac238a19082bc97600918a8404aba0d01a7808caa21120b88e648b0040229808089805c09d0d8447e2a109f8efcaa40e31a480ec96a3de,
0x40d61761b90fe84ec3b00b90ea04f61f913e80642de07f2c5009090c03e1c10f446362a42df0f94aae3c225d80242f23c31a1805895e3771bb8dd4b663d91398df84f239b1c78f5cb963ee13a8e786f63ba2db8f7420c3cc0048ee021a3b708780006300442aa012c06c39401c8e4814036004f8d9062e36a0b880bc2ea030,
0x46c810d1db8c5c6d40000d681c070271e1238d340d637120505b875027d01485cc084594018924006c38c1eb17207d813e1b0931401c13b0100d647524520118d386e21791e18d0c02c4af1bb8ddc6ea5b31ec850472c13d00c114003c0361ca00e47240a01b0027c6c817101785d4060484016800035a0701c09c7848e34d,
0x421e00000006b40e038138f091c69a3721eb0e340625c81f616540524c50070d640ea45d02f04f86c213b05491245d654c0bd0c4031627c1bd80106c61761b90d1418a4b11ed050472c2731bf09e473638f1eb972c7dc2751cf0dec7745b71ee84f403045000f10501e81061e60c6008855402580d87280391c902806c009f,
0x40723921398df84f239b1c78f5cb963ee13a8e786f63ba2db8f7414036004f8d900001ad0380e0469806a1b50ef06b204d2488124ac20b01928e5c4f837b0028e9c2ec3bd0360e700d63710048ee021a3b718b8da86300442aa012c06c39401c8e484e637e13c8e6c71e3d72e58fb84ea39e1bd8ee8b6e3dd0500d8013e364,
0x479a5bb1f085e478634300b12bc6ee3771ba96cc7b21411cb00d87280391c9043c0001771bd89cc6fc2791cd8e3c7ae5cb1f709d473c37b1dd16dc7ba0a01b0027c6c827d010962003406a1b50d346e40000d681c070271e12385cc6e20091a786149743e52c58878b7e3d11c18e044f837b0bb0ef40d839c0a08e5806c394,
0x47dc2751cf0dec7745b71ee82806c009f1b2000035a0701c09c7848e380080954422431403a11301bc0041cb84f06c232405804ec15456002690600ce4511780d6001c0091dc0418798554081843476e4c41f60c602843170fb84fc8185c91eb09e876058705d8e3470c2771fd120807434901d92d47bc34b02192dc7c037f,
0x46860162578ddc6ee3752d98f6428239601b0e500723920500d8013e36400006b40d627c0b78dc481027a1d804e86c22771c804fc81413d20485b87501731b885dc6f627d01085d4060171017962003448401681a86d434d1b905e478634300b12bc6ee3771ba96cc7b21411cb00d87280391c909cc6fc2791cd8e3c7ae5cb,
0x473c37b1dd16dc7ba10f000091c70058800d05c405e175018121005a06a1de82806c009f1b2000035a0701c09c782ec27c1c50dd04823b511f8dcc8a60201a480ec96a3de01b0e500723920500d8013e36400006b448c24412104ec6e40091a7808c9743e52298080b7e3d109d0d8470603e09f902827a40924381fc2f23c3,
0x47e013c1b084ec6e424304184fc0bc56002691700ea2451ca8d6001c1061e6002477010d1db93107d83180a10c5c3ee5c91eb09e876058705d8e3470c2771fd12080741721d405bc6e234b02192dc7c037f1e696ec7c21791e18d0c02c4af1bb8ddc6ea5b31ec850472c0361ca00e47242731bf09e473638f1eb972c7dc275,
0x47280391c902806c009f1b2043c00071f048800035a07000309182ee27d09d8e287a238301216f87ca58b00c92ec01234f011914c04013a1b084fc77613d00c09140c2241041114003c5540258d3004227c1c5162003406a1de850472c0361ca00e47240a01b0027c6c82471c0000035a0701c09c782ec3901ba09047e223f,
0x44e637e13c8e6c71e3d72e58fb84ea39e1bd8ee8b6e3dd0500d8013e36400006b40e03810030da803458901081a86d40000d681c070227d1a60e4c06831a0400008008009087121829a0051d38c5c6d206c1ce01ac0483821e896f87ca41f013106c24e58b00c92ec0121060010d3c04610b202042480610d203114c040036,
0x40324bb0048d3c04645301004e86c213d00c114003c34c1c9850472c13f1df8d6c1384c71f680d87280391c90d2c0864b71f001a86d20a01b0027c6c83160a280186d40000d681c070227d1c00d8427e3bb09e806048a06112082088a001e2aa012c69839309d8e284f837b0bb0e4048e38038f824428239601b0e50072392,
0x470238a00006b40e027c0b705d84f027438f8da47f41721d409d876016f1b889f470017501805c405e48401689ec18017701c01a86d271e0040c5828a0061b509d473c2791cd8dec7745b71ee8e3c7ae5cb1f705e478634300b12bc6ee3771ba96cc7b20a01b0027c6c82731bf000035a0701c08e287a238301216f87ca58b,
0x47c60a01b0027c6c85bd1e70e0471410f000000035a07013e01ac4f027438f05d46d43a80b88e6447e3730b98fe82ea3fc09d0d844ec3b009f8eec4f60c012382fc2f23c31a1805895e3771bb8dd4b663d90a08e584e637e120820848a0612aa012c27a018228007806c39401c8e4869800b25c0f8c14036004f8d90b7a3ce,
0x47985940188c6008810d1db8e307ac2461dd8c5c77e5c81f604f86c24c500704ec0403591d4914804634e00492e87ca32108496fc7a227a1d8164411838301f09dc7f848c030121c26834b02192dc7c03891ea17147d035b04e131c7da1411cb09cc6fc24104109140c255402584f403045000f00d87280391c90d300164b8,
0x40164b81f182806c009f1b216f479c3811c505bc6e20000d681c04f806b0bb0da46d271e1b509e47fa2751fd85bc6e20000d681c04f806b0bb05d472036109f902c27639a0bc8f0c6860162578ddc6ee3752d98f6428239601b0e500723920500d8013e36400006b427827c0b88e0010e0041cb90900de32405a0024770106,
0x408856002691700ea3190c10d6001c27a1d813107d82790fe17247ac5970ce962460638d1c309dc7f42751fc924826c48403912080741721d405d472034b02192dc7c037f1e696ec7c238f1eb972c7dc1791e18d0c02c4af1bb8ddc6ea5b31ec850472c2731bf09140c255402585c470013d00c114003c0361ca00e472434c,
0x40723920500d8013e36400006b40e03721eb0e340625c81f616540524c500701a873806d10e162030634c00592e07c60a01b0027c6c85bd1e70e0471427c1b8800035a0701ac0da46d206a1de85dc6d40a01b0027c6c80000d681c04f83711bd89e47fe2751ff09cc6fc00003809f02ee36a1b904e86c224304184fc0bc247,
0x400071f1b10d8835a36900006a86c83c538f830061c38e0048de04f43a323d018c0e03720bc8f0c6f63ba1a381a46ee3751a18058b6e3dd2598f70b663d92578ddc14036004f8d900001ad1b48f447060242df0f94b1601925d802469e3a91ac0da40d439c0368870b1018313e0dc469800b25c0f8cb7a3ce1c08e2806c394,
0x46580561c60f587043d11c00f3863001d2e80fbc9983702e40facb7c3e42de0f889703680d50d9000007104f8de472803717f00e442e4641bc8000ad23601bd8d842821cc09f872c27a1ca09d87240004641bc8de442637700014d06f001738f8d880002131bb8000e3e362000043c6e400838f8d880000071b8816c354364,
0x47280001a50d506903561a300d86f837e0388dec0002731bc8e1c0e237b00005e46ea30223e85a82ec3ae1bc8ecc6220fc1bb8dd461e40e2da8f6c9623da2d98f6414036004f8de43543640d68da40000711bd8dec6c22720bc0ea02ea1d40b887402ee0680b981c82de07124c83b0ad037c248867090e30624281dc7283d8,
0x46f63ba2db8f746fa3cb2dc8f7c6fe3cd2dd8f847123d42e28fa07163d52e38fa841637a001001000a38218a804496a3de19080509823e700480b08263be0868e0c61e40e1098ddce3e3620878dc80e237b0d68da43543640038dc400027d0508e0490837e1b084f41bc13b02004fc0f844d02c116409844f04f85046fe038,
0x435a3690878dc800e371000028490a0372c505dc700391107900820c0021210dd0216404084900c47e37309d0d8427e3bb09e806048e04412281844820822280078aa804b0a08eb006c37c1a6008468e0841ab82cc69204a1aa80f069605718c81a0b100eb2c18350b261182c28190b220782c382f02ec3bd0360e700d602d,
0x496a3de19080509823e700480b08263be0868e0c61e40e2420df821e37238f8d8835a3690388dec3543640038dc400027d0508e0406e13b1b180d083e02618d0f0020c3cc0360e7063009a0358d8c62e02725b8f800040040028e0862a01125a8f786420142608f9c01202c2098ef821a383187903835436438f8d880e237b,
0x47a65c31b58e247a85c51f404ec6c60711bd86a86c800013e82847020370a00e0443c3831c096287001761de81b073806b00d16240424841bf01c46f600013e82847020370a00d3070c00208590102124031238110aa804b1a6008463238d2c4006820e39f0350ef42ee3802c5806469e02322980800040040028e0862a011,
0x469e0231a680788a609622881742803812420df80e237b00009f414238101b8d8c73806d1d101ac06238c1eb17207d8595014931475a35903a891877623f1f911740bc13e1b084f4030245030890410445000f155009634c1c312c47b44b51ef13047ce3791d996d47b637b1dd16dc7ba37d1e596e47be37f1e696ec7c2387,
0x46ea71f1b106a86c80711bd86b46d210f1b9001c6e25341bc00004fa0a11c08d286a83801be0d1c1083570598d2409435501e0d2c0ae58306a164c23058503216440f058705e0dec7745b71ee8df47965b91ef8dfc79a5bb1f08e247a85c51f40e2c7aa5c71f500004fa0a101b01b46d63bd0bb8e000d601a2c58064b12021,
0x46c224503608fc2f814103e84ec08055d04511640984b11ed0df47965b91ef8c5c04e4b71f00c8c0d64c31f48cb00da4301d900080080051c10c540224b51ef0c840284c11f380240584131df043470630f20705c405e17501812106fc34c010962003406a1ce01b46d613f03e113c13e243081154c16e0381ca00dc6c6179,
0x421e3720038dc40000a101c81ac4843551a484ec70c1402ae0be048c37411f8fc08b225f122818448208209e0d84aa80a009d82a800032001c8d3427c2421aa85008a03811d405dc092173021124006c38c1eb05bc1565c81f60c9476c481045931475a31802216100942461ba155014034802c09047e245100c11301bc13c,
0x469a13e1210d542741401c380f890e0801c10f442ec3af2df0f9448837425d81a848240118d80d041c39120f809820c3891238e2c6880ce11f8dcc8a602022402a441637a001001000a38218a804496a3de19080509823e700480b08263be0868e0c61e40e1588624b8a3e80bc8dd435436438f8d884263770d68da40e237b,
0x472834c010962003406a1ce01b46d60371b185e46ea71f1b106a86c80711bd86b46d210f1b9001c6e25341bc00004fa0a11c08d2870c13f1230dd0aa02ed1228fe04823f611f8fd489a1c50a00e1c27638618a804496a3de19080509823e70d50d900000a101c81ac69a13e1210d5469238100c04f06c24501c08000640039,
0x470e24106388fc3e413b02e15441d444d02c0d2470216f056123411859001e0d5070024308104fc0f855305b913c13e4b11ed0c5c04e4b71f00e247a85c51f40c8c0d64c31f48e3c7ae5cb1f70cb00da4301d900080080051c10c540224b51ef0c840284c11f380240584131df043470630f20705c405e17501812106fc038,
0x49863e919601b48603b2001001000a38218a804496a3de19080509823e700480b08263be0868e0c61e40e0d50d90e3e3620d68da421e3720038dc4a68378000028490a06b0bb8e0009249001b05d875038c1eb05cc26c5c81f60c9476c4930ce931475a31802216583fa2461ba0d6822855405009147f045e09811440ba140,
0x46f23b32da8f6c6fa3cb2dc8f7c6fe3cd2dd8f847123d42e28fa041637a001001000a38218a804496a3de19080509823e700480b08263be0868e0c61e40e0d50d9042637738f8d8821e3720bc8dd40e237b0d68da400e37100009f41423811c08f5871a0362e40fb092204926280a064a3b618c026862e02725b8f8064606b,
0x427c361291063c83c0340a081f463406a120831c27a0de09d82a48b204c25d0f94aa20ea22681608920ce1aa80f0b7e3d11a4812868a09d2c8823070603e2c2822cb0219824602b090e07f24002ac8f807e0b70ea048a3af0bb8e002e603a24182ecb0c0571a50e180d439c0368dac07039401b8d8c2ea0300b880bc90837e,
0x49200360000c486f437c1930c6464831a1c68e0c0d62471b58ea8ac20b02ab81ccaa81031230eec4863f41208fcc2ee04924800d80003121bd0df063232418d0e3470606b12204fc6c60312ca80a47183d61ac8858b903ec2b082c098a0281928440a5a100107007041a0d9084000821637d1230eec8ba05e10883f820e026,
0x420c3cc18b809c96e3e00868e0c61e40e18c00749703e32de8f387023810bc8dd4e3e3620d50d9035a3690878dc800e37129a0de000027d05081ac6fc37e0a08dfc0703940000d1869035609f00d870036109d817027a09422681608960cf0000d1869013e0a000e46fc3aa1218aacac20b02ab81ccaa81032b18ab02ee049,
0x469c0190bb81242e60421ac00a490c03e2c500909200362ca00c46260ae2598f706f63ba2db8f746fa3cb2dc8f7c7163d52e38fa864e1e82638fb47183d62e40fb098a0281928ed865806d2180ec864606b2618fa47043d12df0f9497606a18d80d00040040028e0862a01125a8f786420142608f9c01202c2098ef883e026,
0x414237e03412141aa1761de81b073806b1bf0c6003a4b81f196f479c3811c086a86c80711bd80004fa0a11b58fc42783611200dd028209609d808047e0c8121820c8a40232ab02e0ac004d01b0e0048e36b09f8d8c6ae0b31a4812868e0842c98458b0a08b2c1845491c0fb240017c8fc0700b80ea048a3950ba84d02de07f,
0x471e0091c20cb00ac4cc1b80c6003a4b81b405e46ea1aa1b21c7c6c410f1b9000013e06d0bb0c507003cb1be00d4b72366240026496801118a0e086420142608db0b883d41c40eac0083970048e106580562660dc063001d25c0da06480282620db813c3600508df835436438f8d8821e37200009f40da1771b58dac00027d,
0x428209609d808047e0c8229008caac0b8000091006e13e121091869e38108b92381f638b1ea85c07505c71b685cc0744c2035920c09c17503005bc1583220878dfc79a48d02794a81fe5bb1b38e247a82101be92d804e5c51b604280043161e6130002810907a841c0ce3201c110640e80041cb8c900504c41b70c3c78a10d,
0x408045b0a491641a055e0fa157015e2461b9890c10613f02f158009a45c03a80006903211aa0d6464635612200dc6e82a32ab8e184803741a78e0447e3870000d2048803709f090848c3731fa85006c213b1b984f47e000009f08fc70e3b51200dd08a621411f832000034812200dc4842461a7155c70c3f109e0d84480374,
0x46480282620db841637a0048e106580562660dc063001d25c0da069204a2c281902de0ab0b8817c9020351be8f2cb7236625a004462838004f0d8014237e0bb8dac3543641098ddc2f23750878dc8e3e36200009f40da3211af825027835f225833c28237f01c0e500003151a40d5068c35601b0e186c213d04b85040fa13b,
0x47163d51bd8ee8b8e36d2db8d9498406b25902b864410f1890630a5417828d04e441801c1088a5841e0c62978b90a3e0e619387a062e0272638dbc96e3672e50f5c6b00292dd0f3471c2232ca02f46fc04e24904d892204224100e82e43a80ba81806aa03c246813cb220781c48f50b8a36c26000507183d62e40fac008397,
0x46be37d1e596e46cc4b40088c507001771b5801072e32401413106dc30f1e2843471e0091c20cb00ac4cc1b80c6003a4b81b402786c00a11bf01c46f61aa1b2043c6e471f1b100004fa06d1b60d8427a09709d81008b614922c83402823f82af0414ab806c09f817848837422e01d406c3861ab82cc68e0842c98460b060d4,
0x4b140241c10f44b7c3e41aa80f0b2208c1c48e209180811900f282ec3a104f0d8014237e0350e700da36c0388dec2f23750d50d9000027d1ab0d7c74a38b1ea8dec7745c71b696dc6ca4c203592c815c37f1e68c8828e31210196ec6ce42607b905824c4b601384200043161e6042c6fa107037884427642504394a4322321,
0x47a25be1f20d540785910460e2471048c0408c807941761d082786c00a11bf01a873806d1b601c46f61791ba86a86c800013e84fc6ca3bb09f0d844822a809e825cabe14a22d82e42760400a081f48b204c12281b048e0af2ae822807039401b8ea46b00292ca00c47183d62e40fac6980212c400687003ce2de0f8869c019,
0x40e237b0878dc8e3e3620bc8dd400027d1b78f547141162e38db491c17026101ac2ec3a104f0d8014237e0350e700da36c2c902cc6ac35f0d50d900e237b0bc8dd400027d1918dac7762411f989140d824705795741140381ca00dc752358014965006238c1eb17207d634c01096200343801e716f07c434e00c9628048382,
0x48b204c1aa80f0b2208c01c0e5091808101b8ea47123881900f2869c0191ac00a469802113c82c84ea1070bb0e84b140242ca00c4b1001a24200b40d439c0368db021a38f0020e5c01238419601587183d619200a07043d11c00f3863001d2660dc0b903eb2620db8b7c3e42de0f8897036804f0d8014237e0d50d904e6379,
0x46f61aa1b205e46ea2131bb9c7c6c41771af843c6e400013b0c884f409f1b50dd835a3690bc8dd44fa36f0000ac06ca36a0388dec4fa36f00005dc6be01125a8d986280742dc0f2c8300671be0e3020c0021c58c302120f724789b084e1471918dac2164051a40e6027836109f8d946ac35f12382bc28207d09d8100aba08a,
0x46ca1aa1b206b46d21771af9c7c6c410f1b9001c6e25341bc01c46f6000191028463236b05909e07605881e809d428231607316140c851e0630df479620e00e16e46cc21107f88342f04b400894ac21e20b1bd0c507000041cb802470806c1ce0cb00ac3240140c6003a06b1d093306e04c41b712e06d027d1b789cc6f2071,
0x41705be1688c6c0684c50140d3873e2451ca907c04c3251db041879806a1de8c4c15c4b31ee0dec77437d1e58c5c04e4b71f000d86f83470ff16dc7ba3550c497147d0357100971c7d43490ff96e47be34b10016ec7c232c03690c0764002002001470431500892d47bc32100a13047ce009016104c77c10d1c18c3c81c2b0,
0x46443690388dec2f23750bb8d7c354364000164c6d436313d8b044ee2c0000164c6443691d809e470a2751cf0e0079c5bc1f192e403a3191b58e2c7aa37b1dd171c7d45b71ee82806c009f1b506a86c80711bd89cc6f227d1b780004ec32213d0d8c1062421c0958009a13f1b18d6031438c1eb091c0e63821e897207d8556,
0x42e20fb25a004491e11718a0e007163d50360e70b8e36d0358e842e63fa0ba8ff013c36013b0ec01423e913d8b0898406b0bb8d7c2f23750d50d900e237b13c8db04fa36f1398de44ea3692c98da80003231b887ecb2636a00009e46d82bf2c98da80002751b484607163d50360e70b8e36d0358e8413c3600508fa498406b,
0x44ec36325b009c4f610618b0398b0a06428f03186fa3cb1070070b7236610883fc41a17825a0044a5610f1058de86283800020e5c0123840360e7065805619200a063001d0358e849983702620db89703681918dc43543641098ddce3e3620bb8d7c21e3720388dec2f2375000027c6d203524002ac6fa3cb0b70ea0b72366,
0x46cc1ff1580d94b723660000d246c01fe1580d94b6e3600000d1c6d636b1918dc41403620000c646d83bd0bb8d7c0e237b0500d8800006a1b50fa8140362000171c6d23e80500d880005c51b40f8414036200016ec6ce3df0500d880005b91b30f7414036200016dc6c036004f8da40000a01b102f06fe3cd2c30ae4b76367,
0x40005881b300b40d436a1c00d880004841b2842c5603652de0d9800034c1b38f38b783660000e006c43e30500d8897236900016f06cc37c1a38dac6aa3671a48d806963661ab8da00000361b2007435436418c8db00004b91b488045603652e38da40003571b406245603652e28da00003551b388005603652dd8d9c00034b,
0x44f636500009d86d005d2280da00001411b600608a036800004f46c404418c8db0aa8362000091c6da0612aa0d880002451b58208aa836200009046cc14218c8db0b1036600009ec6ca0302420d940001751b480bc90836500005c46ce01e01b0d9069836700011406d004b01b0d9069836700015506c401a0350da8700362,
0x120389f46de1791ba89d86d006a1b505b86c02421b084e86cc0001af8ea02e23670bc8dd42ea3690bb8d7c2e636500005b86c03731a48d8048a36b01b0d9048e36d09f8d8c0002421b08d8428236c09e8d8827e36300004e86cc3fa0388dec4ec36800005cc6ca3bb1238db44823661228dac00013f1b18d8c646371]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 5 17) (rowVec 5 25) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 6 2) (rowVec 6 10) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 5) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 1], Gate.mk GateOp.and [0, 5], Gate.mk GateOp.or [1, 4], Gate.mk GateOp.or [3, 7], Gate.mk GateOp.and [8, 9], Gate.mk GateOp.or [2, 10], Gate.mk GateOp.and [6, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_76619__k7

theorem PEqualNP.Outside.V_meta_76619__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215833010761428192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215833010761428192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76619__k7.upper, PEqualNP.Outside.V_meta_76619__k7.lower_0⟩
