import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75739__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (64710840831 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (218463 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (863 : ℕ).testBit (tableIndex x)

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
0x82e0000b41602b0540000000000000000000000000000000520a0138260000001280000000012023044084000000000001000003e0780e81c00006c000000000000001a0320000001800005c00000000058000000000000000002a00000014026000000000240000880002003c0700d01802c0500901001c0300500800c01001,
0x800000000000000c41843005f0bc000000000ba0000005c00016c2d0590b015c2b0000aa0002a00000014c000520001442804f09c000000000000002680000013000000096000000000001282484808e1180004500011021842082000200000000001f83e0000f40003c0760e81c8000700001b83606a0d0000330640c41802f,
0x88b114224000000000000000000022000000000000438860000000000000000042884106208408800fe000000000fc1f43e07b0f41e4000000001e000077000000000000000003b0750001d039800000000000720e2000000000e00003786e0da1b03586a0d21a000067000198328640c6000000000000000000000000000000,
0x8ab000000550001522a0000a7000000000a6000294000a4146000510a114027c4f0000000004e89c1360004d00000000000000000000000000000000000000000000000000000000000000004c89812e0004b0000000000000000000000095000000000941262484889011e0000000011c00000000000000000000000004688c,
0x8cf19c33466000000000000cb000000650c9000000000000000006400018e318000c500000000000000000000c40000000000000030c00000184000000c1180000000000000000000017e2f85e8bc1762e85c8001700005b80016c2d45a0b30002c8000000002c400000160000000000000000000015e000570ad0002b000000,
0x800000000000001b8000000000000006d800000000000000000000000000000000000000000000000003686c8d8000000000d71ac0006a800000000000000000000000000000000000000000000000000000000000000000000000000000001a834c0000000000000000000000000001a40000000000000000000000000688d0,
0x800000000000001ec3d47a0f31e43c4780000003bc000ee0000000000000000000000000000768ec0000007580000000075000000000000001d23a0738e61ca390000e31c4384700000000000000000000000000000000000001be000000000000000000000037800000000000000000000006e8000000000000000000000000,
0x800000454000002280008991200000088800000000000000000000011021e0008710d21842c000002140008490820e4180000000000000000000000000000000000000000041482000000000000002060000000000000000000204404800001fe0007f0001fa000000000003f07d8fa000000000001f2000000f8000000000f7,
0x8000000000000025e4b8000000000000000000000000000000000000000000009692c0000009592a00000000129000000000000000000000025049c0000024c4949200000000000000000000000000000009180000000000000000000001222424800011f23c4740000023846c000002344648c00000045c0000000045800000,
0x8000000000000028200000000000500000000000000000027e00000000000000000000000000013e00000000000000000000000000009e80000000000000000000000000004f000000000000000000000000013b2740009c8002704dc9b135268000999320000009880026000000000000000000000000000000000000000000,
0x800000000000000000000000000000000000000000000000000000000028e0000000000000000000000000001460000000000000000000000000000a2800000000000000000000000000000000000000000000000000000000000051000000000000000000000000014300000000000000000000000000000014200000000000,
0x966000000b2800000000000002c800000000000000000002c60000000000058800000000000b09602be00000000000578ae800000000ae15b00000000000000000000002b4000000002b25600000000055c00000000558aa800000000aa000000000001532a454400000000000a800029e538a6800298000a594a29252000000,
0x80000061000000306608c0800300000bf8000005f80017d0000000017c2f65e8bc978000000bb9762ea000000002e8000b980000000000000000000000000000000000000000000000000000001722e2000b80000000000016f0005b800000000000000000005b4b616b2d4000000000005a4000000000000016800000000167,
0x800000000000000006c000000000000d79ae35a00000000000000001ac000000d59aa3526a0d39a634a690d19a2000000001a13400000000033e0000019e33a6700019b3340000000000000000199000000cc000000000cb9960000000019532864cc919132063cc718d3180000018b3146240018830e61800000000000c2800,
0x800000000001db00000000000000000001da3b2760001d7000758ea9d43a6748001d13a073c00000000738e680039872c00000000000e5000392720e39c6000000001c538870ce11c13800000000037e6f80000037a6f0dd8003746e4dc1b736c6d4da000000000d99b236200000000000000000000000000000000000000000,
0x9fe3fa7f0000003f6000000003f47e4fc0000007dc000000007d8fa9f4000000001f33e47c4f81ef00000000000000000000000000000000000000000000000000001ee0007b4f61eb000000f5000000000000003d2000000000007a0001e73cc794001e43c600000000000000f11e1000000f0000000000ef9de000774ee000,
0xa1f43c874000000000000000043886c000000000010d0000008650c2170000010b000000000000000000010aa1400000109800000001092110000000000042083c00000000838000000000000000041a8300020b41400104a0840e0000020600000102800000001022034040000020100000000000000800000003fe00000000,
0x80046a00000000000000000004680000000000000119a324628c0000000008bc00000000000000000008b8000000000000000045a0000000000000000000458000000000000000022b454000000004528a113a2644a0011200000088d11221000000000000000000000000000000000000000000000000000000000088000000,
0xa5a4b29612ba560009552a2534a49452824f49c9352600000092d252494900000024748c9152224300090920a4047e0011f23d4788ec00000000000000000000000000000000000000000000000000000000023a000000000000008e400000000000000004700000000000000000237000000000000000011b00000000000000,
0xa93524a454828f51ca34000000000000000000000000000000a3145a8a000a254400050e0000000000000000000000a1942a84506a0940a800000000027f0009f93ea7c4f69e93ca784ee9d800000000000000004ea9d139a724e29c137a6e4da9b135a6a4d29a133800000000000004cc995322634c49853025f4bc9752e25b,
0x80000000000000000aa15380000000000000000000000000000000000000000000000000000002a6000000000000000000000000000000000000000000000000000000054aa9151aa2542a800000053ea794ea9c536a6800000000000000000000014c800000a614b8000000000000052ca54000000000000000000000000294,
0x800000000002aa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa400000000000000000000000000000000000000,
0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ab000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0xab445b8a156000760acd16628558001d72b24578a156000758ac514e28558001d52b049beed5580056aabd267bb556000d8aae497eed55800146ab51dfbb556003142ac45f889123182bf89518006478d30c9627463c792703a482e00ea629465d492786e48ced104f864a02892561b44b8751361f44f8851462b454003ddaab,
0xab0f76aade4abd001e1d53abf016ab4a52ab292aa4a42a728eacd2dab14b2abd2bf1e49dd4927ab555e003c3dd057c8eb142ac000f255ea39c50ab0003c35788e3142ac000f055da37c50ab0003bf5748db142ac000ef15ca35c50ab0003ba5708d3142ac000ee55ba33c50ab0003b656c8cb142ac000ed55aa2ec50ab0003b2,
0xbc957a003c3aab58201cd28aa346a66599ff14800c4f9f5352a28d3a88b664d0d7a5a35a960d5a56e3c93ba924f14288ae82be54eafcd8aae75cac851aad754ac3ddaab792af400787552b00fdcb014a290019a200e27cfa9a951269d439a550d6cc999af4b46b52c1ab4adc792775249e285115d057ceb1588a355a6c5573aa,
0x80313e7d6d993655802d55ac1552b0153abf14288ae82be55e95cd5a56562964d6a58e3c93959a5b35e96ba924f362ab9daab5146ab5d52b056aabde4abd001e1d6100734e2c4d2a9a346a665ba0514800c4f9f5352a2ed993535e968d6a5835695b8f24eea493c50a22ba0af953abf552b00d8aae764ad051aad754ac3ddaab,
0x80035e9dd640020d6740369c4b12472c11110e2a91bd8ae9667fdc00be970828522930deb0ddaab5564b1bddaab75cac8001af4eab1c05ab1524abd48aad520aad47aa951ca9d469ae52aad557fbb557e1d61000564b1924f875840013fac5491e1d610002f6b1123f8758400037ac300e6a45c9a75366954d1a35332e1050a4,
0xaab000ac0d7a7c596018bca802ee9f8baa7b2e69e0b8a762de9d7c3ac22f6b10000704e6b280106d3bc1ace858e24b6248f071548e005f4b8414e1c63cbf4262914986f586ee95c2b258deed55bb556a000d7a79592008359e30da736c9929b0c46038aa46fe2da5ba0571434261219148a4c37ac377eae9592c6f76aadd92b4,
0xc7e0e41c55237b15d2ccffb8017d2e1050a45261bd61bb556aac9637bb556eb95900035e5c5668020d6788369bd91e23a3e06f0e2a91bc8a99627edc50d0984864522930deb0ddfaba564b1bddaab758ac4001af2deb314a75349c5e54271f4a89e8051ad53c9d563a775909e564a735941c5520a4527e1d6127f58aac9637bb,
0x80948e4252290848641d2090647e4140024865b5a1680020da774359cf91422e428810e2a91c00be970829c38c797e84c522930deb0ddd2b8564b1bddaab76aad4001af2eab3c0106b3c41b4e648f1212083d071548dfc5b4b740ae28684c24322914986f586efd5d2b258deed55bb2568000d797359c008359cf0da70e4287f,
0x9f49702de5789d146ab5daab5754ac0000a4346b50039ab53a6b54f1a953869d4d9a553468d4c9b155c000d72b054caa1572aa558295698020d67bc369b8728359bb8a499888e579f7148a4c37ac3792af5d52b0f76aad592c60015fc3859c35eb48bd03c4cd11c1693a00a50d381414d84fd3493d4ce51522000ea4d091fad1,
0xa434e490538a3f4e092522800ea4c61a61435b2018bb86b2ea1a8b98692e21a0b78672f6b100030e2f11ed6c00314285c4f9f498432e578a0146ab5dfaba754ac0000a4352b5c018a140e27cfa4b81712bc4f8a355aed55abaa560000521a75ac00c50a0e13e7d25e0c295e27851aad772addd52b0000290d2ad50062850389f,
0x8e241e385068e041637c00212a68b74018a55a6285042af27e27cfedbc2816dc9e3803aadece29af59b2143fc7e0e4a9c99aa9268aac9aaad26c28d56bb556aeb9592b258c00038db3560c60b8adc0020e4bc0372ec0001d03c88d529a1adb00a5041813d05c4ec2293f08e000a21428a111d6d27407a64d230098a212522a73,
0x9aa5c2018b98902de238ba8812e21fe471e7908755c5944702502e3a18b7a820bdac4564b19dfaba76aad4001780e25d850ae000e6bd499ad144294fb9a914069c4f9a513c68c4e9b155deed55ab258cea9580006846aa57adf0108446ca0f1b1458a80040008352f00747c84d2000329f04c06800e3c82987909010b7804211,
0x89f5c8539ca1f1ba28824c09c998351592c6792af40009f3561b4bbb2d5c60108581520e0408481221a07a0d95c82a5560b95884659800311626c5d8f90e012b88039ad1786a45c9a7162694551a314a6bd524b84152dd02cb33ff2c4fd8a400627cfa4af5be6c5573b556aec95a3ae564eb1588a355aea958000684d30388a0,
0x8298625c80100000a5cd96ae3012b88bb0062ea1a8b98692e21a0b78678f46e4360020d66d69a2ddafe43909a4021e8fc03a3e4f8a518f0c462c2c9890ab62029b8fa565624e1bb139354b7cd68a297c8425b2029647f2581f8b647d6571f4ea69041d9792f6b1037ac3564b19dd2b8764ad1d72b2758ac5d52b0000d08bc070,
0xac4564b19dd2b8764ad1d72b2758ac5d52b0000d084fb0f2f0b9c0210b04441c1010d02e4240b4262d7070b000800000cb90052e6cb46a32319ac645dccd44330d0bcb940e01d1f5345ba84d204305ca43d1ff1f4acf255ebbf574ed55a8003562857300421a0b08582b2120a88382900043a182e50084341610b05642415107,
0x800e3cc3c04005216ba8042111b283c6c20d1af458a820b4b904c062134800038f30f01001483ae900000cb90052e601d1f5345ba84d204305ca43d1f800e3c021962e800c5d4459730f45c43916f0de5dc3648b3bf20ce747f38b1f4dfc7b3761c1723762736c8fab782776d0fcb7a2796d8feb7e27d6e901b862877090897b,
0xb16164c4855b1014cc3850cbe4212d9014b23f92c0fc4ae3e801d1f10f47fc7d2b3ba570ec95a3ae564eb158baa560000d589f5dc0000194f00aba60980c00e8f80071e61e02083aed5bc82d2e800e3cc3c041095d802108a6541e99106a6341698909a40001c780410d5d636508008a2c54107a6141a98105a5f82603909a40,
0x96721e8fd8d8bf976835908c898285486aeb012a885200313ebb850ae6e3e95885aef146ab5de2b976cad8001ab00abc0000032d0014ad4270450680a80747dc7d2b009544c5c59cb740ac88664c24322900189f5dc285733bf57428d56bb2568000d590b5de0000194f00abaa0980e21401083aed212bb086aeb012b898f0c4,
0xcb13f6694554b33fe69c58cb740a6a45ccb8414ac9631ab5e26c5577875849fd62bb556aec95a3ae564eb15880014ad08bcaf200841c1010902d098b441c2ba008000055e042d7790d5d6c8866318174025514c24332e1050a400627d770a15cc43d1f80747dc7d2b3bf574ed55a8a355a000d5af10084240c10703f07cb0c25,
0xaa9268a9c999af1496c89d2b258c001874ae14ad09bbaf4270ac14f5b22746b003b763746bd521a314b2c4fd9a51552ccff9a71632dd029a91732e1052b258c6ad789b155ced55abb2568eb9593ac56200052b428f41c579938560a7ad913a35801dbb1ba35ea90382854f80293da844f2a0d3ba824eaa0539a808f61b4d18a5,
0x8368a2bd8f4c931301a80117600c1b4dc17950b5f887b8e1a6ddc520715485d56797359c5c56696f5989f165ab15246b8039ad1473190f9a314b2c4fd9a51552ccff9a71632dd029a91732e10506f5865ed62787585eed559ab5e26c5573b556aec95a3ae564eb158bc3578001934ae14ad0d7aad355e4dd5893855a4d955935,
0x8e54823911f8e30009218754b5f2014a18662821949f86427a18c9d862000cb4a24645f0014a18312820c09f82f27a0ba2317a276a580014461cd091f03d5ee9d123009284015228f94863b49f8424823a89d833ab6672a998989e622a79818925f01c00107a650a084827a1181da4328a91124a45001d491f34468cd29a934d,
0x9ac00e6bd498a53ee68c4e9a513c69c4f9a914028d56bbf574ec95a1b155c6ad78ab258deed55baa5600025783d27ebec018a140e27cfe4b817b2cc5634c326d1cc1c5108d1281c9ac00e6bd498a53ee68c4e9a513c69c4f9a914028d56bb556aeb9591b155c6ad78ab258deed55baa5600025783d27abe804a471ce91473243,
0xa7521564cf2d7e3721b00106b3689cd6527f58a1bd6180061cd5dbbb8a0e11e97e80313e84050a0797e3165c0bd6a6679a61938ac1422884835801cd7a9314a7dcd189d34a278d389f35228051aad774ae1daab5362ab8d5af1564b1bddaab754ac0004af07a5057e00314285c4fa0298433e5b8b46ac6a5a598b8b615e27042,
0xc6507827a288a460233e61a1735801c50003352b5cd3ad634ab54d1ad435ea4ddfaba356bc4d8aae146ab7ddaab564b180009e6ae291800052860c4a083027e0bc9e82e2760b40014461d11d7f80a4faa153da844f2a0d3ba824eaa04bc2d88f4bf539aca4feb17c3ac2000c39abb777141c17f00a4fa4b13d90d4f24313b90b,
0x8a12f01b58280421a03c8580e2120348380c00043a09b040020e4d90376055a16824948bd4d208000740f1b032d6066c2322f8ad0b40a2a44492914007526c00dd96b020020dcd803931ed846ab4d17b33510cb940e6b0038a00066a56b9a75ac6956a9a35a86bd49bc957aed55a9ab5e26c5570a355beed55ab258c0001d569,
0xa7f2ec0193d00a4ee448b98734fa4693c9194ea45cba87b2e21e4b7878b047063f1c0b0c72e411ca0d400836b054e6b2bc3ac22f6b113fac50deb0c00323142deda537f0e05e1830062e6258b78942ee24cba8912e223e499ea9227a2479e4716512e3a1871a516e4a1b71e51ae5a1e2f6b11592c6786af1e0abb77eae800323,
0xdb63fd4786d4b3158838043473068446dc4a079480af3122ac010000032bac616cb4d17b2e503a134810580941d02c82d2ea0d4bc024a941360843d1ff1f47801ca8ab258cec95a3ae564ed55a800ea46b58710907a50d918a16100293ea854f6a113ca834eea093aa812f0c1939aca4feb17c3ac2000c8c50b7b694dfc38307,
0x8a461c4241eb0b0149f49727b21a9e4862772169d4855973d75f8dc86c0041acda2735949fd6286f586001873776b6e383847a614018ba8812e61e8bb8982de256421d590673a491ed2e2b70bcaa12f6b10002b007b6cdbfb1864ce01c70716121d63f9c52ecb80bcaa10e0c1dbf13eb748125b8b469662e270446f44f18b15b,
0x939b7480e591fcb647d44f003142c2191059284014a0afc27abe89f857276156570a38b46a5a117a562a30d600735ea4cd1ad434ab54d3ad6352b5e23aff28a913a9a410766a004952826c1087a3fe3e8f00395182c04a0e8168560993fac5f0eb09592c6786af1daab5764ad1d72b2754ac051aadf76aacd8aae356bc400356,
0xa4588ebfca2a44ea6905962e801254a09b0421e8ff8fa3c00e54451aad792af5d52b0356bc4d8aae564b1bddaab0000e85230e078c300527d50a9ed422795069dd412755025e16c47a6149cd65071612e3ca35cb438e04a04c61a56f50335a35f2e05ec5f0c2d316cb272dcc64ae802000014ab31307912cc1b7e27cd1856376,
0xa7d2349e48ca7522e5d43d9710f25bc3c58e3b9228edd86397208e506a0041b58297961a9cd657875845ed6227f58a1bd61800646d2850b7f70e1c18700a4faa153da844f2a0d3ba824eaa0539aca4feb17c3ac20001c0bcb0d0062851089f3e93306acaf5bed8181b435b66b0039af52668d6a1a55aa69d6b1a95af52d7ca49,
0x8c596e2d25d8c06a6679a598b69e65e2b05189c1122904b63c5918b15a634584020000065a2930dc42002107a6141a98105a5f84e08a0f019834054d600735ea4cd1ad434ab54d3ad6352b5d09a40e3e8f1592c6774ae1d92b4146ab5db2b6362ab8d5af1f76aac000a400c0201e94364642d87a7f2ec0193d00a4ee490b988a,
0xf1f47911d7f8072a2515227534820ecd41ac00e6bd499a35a86956a9a75ac6a56bf875849fd6297b5881bd61ab258cee95c3ac562ec159bc357828d56bbc5726c5571ab5e3eed558006ac291873110e31f4df9765c05e55080007ac4450b790e2c403ec8339c5d9701795421c187386286df89f5c24256e9020a000627d05cbf,
0x93d6b634ada1fab7080263a1d14000c4fa1496229e5a8af982325a297e692615aa9a141e376240378980fe2c054a545a58815362856590167008000019684169721582584e0821201f8300520a01020c01085b0f644164a1005282bf09eafa27e15c9d85595c28c84b0b8b46a5a117a078c3086aeb01254a09b0442690087a3f,
0xb1300841d769095d84357590b61e43d1f80747c0254fb220b3c7d28800148c3c1ec5b286c493fa7a0145d80327922a5d43b27d24c9dc922752465cc451711125bc4458438f200e358e3b9228ed86a0041b58297961a9cd65071620e18a1dc24252fc62b5333d15828b1e2c94986e2100108346f52e2dec9830c5e35ede09db7c,
0x86b3821b4e95832276208f86f58600038380624c65bda7b62c28da117a95ebea2382e278014a0b14286c489f8572761562d1a928a913a9a410766a0d600735ea4cd1ad434ab54d3ad6352b5d87311362ab8d5af1564b1bddaab000d585203d62a28da117a95ebf2238300006b41e941628bac86004e3e8f4001080104188510e,
0xb192f2c34bdac40deb0c007520e04f5a137748e9e93c176634018baa7c2e69e4b8a774e80293bb172deaa539aca2f2c34bdac4f0eb093fac5001d483813d48e9e93c1764f8c640106d3ca1acdad922555fc8606f5860003838a6ee9e58c0062e2aa8baa7d2e69e8b7aa92f2c34bdac4f0eb08007520e04f5239764f89dd8b802,
0x97506c0041c9a54829a11fa678b415a2b84e8a81322784188e0b924a45ea69041d9a835801cd7a93346b50d2ad534eb58d4ad707ac54bcb0d0deb0d592c675cac9d52b0792af5dfaba772adddaab5774ae1d92b4146ab4d5af1362abbddaab000d585207027ac6c031750d45cc349710d05bc33c7a3721b00106b36b5fc8727c,
0xcb3158d1cbfd4f1d6c60b03132b10740b4160244200210d03442c11107041080b1c262d6c747c0085d043d1fa46013c7d1e2431ee01cb532d607564cc32361cdd89cb611aae2ca2351186e04a0386286df89f5b23ed33510dc74312f5075bd411709095ba40828001cbf18b2dc5a24520027d724af5bed4cccb4b30d57cd2343,
0xab258cee95c3aa560f255ebc3578f055dbb956eed55a8a355a6ad789b155deed558006ac2903814163c018b88872de1f8ba8972e625a449da90a746499ea2f6b1000178700e11c71760dac740106b3b61b4e8c8b1192104186f58600038380632c79c3977638008369d10d6702420838fe1d0bb31a4f2c613db166f44f2db1fe,
0xb03ac66bab09ab6ec4e5b08d571e519ad8d26b2345c2942702502d91f699a886e5a1e98e87662a1ab8283edea0814000c4fae495eb7c87a3f6865d78fa5206c0052300907269522a6f4869b920a6d47e9b22f0608b81722d05888e0c124a45ea69041d9a835801cd7a93346b50d2ad534eb58d4ad707ac54bcb0d2f6b1037ac3,
0x89f3ea6b0039af52668d6a1a55aa69d6b1a95af11c16c5008a6ad78baa560ed55a8a355a6c5572b258deed558000742901e13bb64c7c031750d45cc349710d05bc33c7a3681a80106d63a5dd8e386287709094bf18ad4ccd55b1f4c7cb33182c10880f41d02e4300210904c41c1290b0490a8b84282da02174327208c948132d,
0x8992f6b10001782ec5b8b949864463c1c00169a2f41b975972819a12e713c00c50a0835801cd7a93346b50d2ad534eb58d4ad788e0b62804576aad451aad362ab8d5af1564b1bddaab0000e85230f0785e09ddbd642018ba86a2e61a4b88682de19cbdac40005e0bb47b6400041b97507263da12df69a2f6571f697281c50003,
0xa7a0149e49827525e5cc4016f0fc9f490a7723b674f94993e3214e8d893a49cd6517961be1d6127f58a00038380728d3436b243620e000b611aa0dcbaccd440d097389e006285111ac00e6bd499a35a86956a9a75ac6a56bc4705b190313c957a28d569b155c6ad78ab258deed558000742918783c2f04eee8b2300c5d44d171,
0x80321e8fc50a21e3e94a660d548c025a618f6c06c5228e6486395208e4070006a52db06e5d524a45ea6904d600735ea4cd1ad434ab54d3ad6352b5d39aca2f2c353fac5f0eb0837ac3564b19dd2b8764ad1d72b2758ac451aad792af4d8aae356bc7ddaab0000e85203c0e111a2544e8a315a32a3e6eee01ca34364a9fcbb322,
0xad6352b5cbcb0d564b19dd2b8764ad1e0abb76aad451aad362ab8d5af1f76aac0003a148c3c1e070276c984e4993e0cb17459c2640257127c014c403827b4fe9e4862772169d4851766411f0de57e36b1e8da06a0041b59231e1f4c58773121d7568ced52315538c135218ad285a346158de09dcbe4212d9014b23f96d0fc89e,
0xb252052fc62cb7168c647a561356d4cccb4b30d554c70085d043d1f836003c7d2903931e91804b591a2d345eb2d5a09148424320e904834c54352e503d696022800189f5c8d0d92b9529d74591b812816f590b762736c98fa3f4cd1903145c0b715c26c5008b13c2044b07111c16a4948bd4d209ac00e6bd499a35a86956a9a7,
0xcbf18a27d72353332d0cbaa4948a6b0039af52668d6a1a55aa69d6b1a95ae5e586c4705f14023c5709f1782fc640c88fd34a414d490d35f53482ac9633b2568f0d5e3b556aee95c0a355a6c5571ab5e3eed558000742901e07027e0dd9382084c5ac83004646c388582470c50dbf13e21a05c848168505b6e1212b748120e160,
0xb244e6b28bcb0d21e8fd3fac5f0eb0837ac30001c1b0b4de3cdddbfb80622c4d8fb946504fadd2046fec3a5b8b469661ea98ee6445ad8b95c84e08a0d0152140108382521a05c848168545c20e160010ba087a3f64e4118c8f4e3e94ab19aeaaa639230096b6349a68bd70c50d96ad048a42263a1d97281ee1212ad2c0450003,
0xa698c81922b84f8a011e2583a8920d524a45ea69041d9a835801cd7a93346b50d2ad534eb58d4ad707ac55592c6792af5daab5774ae1d92b475cac9d62b1754ac051aad362ab8d5af1f76aac003561481c09fb29139264f832c5d1670990095c49f0053160f89ed3fa792189dc85a752145d9904823955f8dac7a3681a80106d,
0xf520784e920b2b01291d3a2454e690d392414e28fd3824948a003a903c286ca8a75d1440e519431e1f4c4875b101d3568ced4e305530beb81280d4862b7e27cd185634414edd89cdbd40d2f9085ba4072c8fe4b03f16c8faf1f4a427801a4601228510cb817a914804cc1aad30c7d5f34cd80d88380020dd93a434d69053523f,
0x8006ac2909d24565a83a5e0c314000da819813e7d01b00195eb7c1c9a5686b6e2d0568a81322382e2780149fa6b2829baac0f7a96394a2a4435801cd7a93346b50d2ad534eb58d4ad7286ca81eb15ea69041d9a8772adc51aad754ac0d5af1362ab9592c6f76aac003561484e921b2c00a4f5341414da4fd3514548850d95000,
0xc4705b14022c640c4ea9581ab5e20001d0a40784ed20b2f00a5053613f4d24f533a3e01291596a4365890595945488925229436540f58af534820ecd40006ac2912313a65cc06320648a011c4f9f427c01657adf27a159a19768b66901b001072698a0a6fad0422af100a96398a2a44286ca81eb15ea69041d9a8754ac0d5af1,
0xbac562ea9580000e31e8bb09f6647d257adf13cc05a1adbad0422a58e648802521b30482cbd1fa668c818a2804588e0b49d32e492917a9a410766a01eb15754ac0d5af1000d58522466627d257adf13cc05a1adbad041ea58e588e0b6280458c8189d52b0356bc40003a1480f09da436607d257adf13cc05a1adbad041aa58e4,
0xb322ee1b23d9bb6ec4e438326b64c7cd600735ea4cd1ad434ab54d3ad6352b5d592c676aad451aad362ab8d5af1f76aac0003a148c3c1e13b666018ba88b2e61e8b88722de1be459df90673a3f9c58fa6fcbc86e70c50dbf13e6f44f1bc13b684b7ee1211b7480edb1fdb687e6571f42f6b11592c6356bc5dd2b8764ad1d72b2,
0xaab000d58523375d0cb581809668d846ab4d17b33510cb940ef255ebb556a0001d1ad079c78388a166c0149fb29282c789eb1b28a910a1b2aea69049db3307ac55873110766a0003561481c19aae02f2210bbaa0908755c0940b7a821592c676aad4000a169802438b343ab21442381280d345e9785c16f5044b940e2800189f,
0xcb740a6a45ccb84142919bf534820ecd413d0ac5042c7bb5566c5573b556aec95a3ae564eb1589ab5e2efd5d3aa5601bd6197b589e1d610006ad16a283386645dc3647b376dd89cdb23ea278018a166c1c19af1f4a49199883d62ac39889ac00e6a56b9a75ac6956a9a35a86bd4983b350ac9633aa56028d569ab5e26c5577bb,
0x9b155ced55abb2568eb9593ac5626ad78bbf575e1d617bb556ea95806f586001ab10b6720149f847276114a1b2a07a5ea23aff61e1b23d9b72ec018baacf2e2b34b9ace2deb30bca8528a911a190fafe6e0360020d678ec992b71434038aa46ee292579f74f8b2d58a9235c01cd68ce984864d18a59627ecd28aa9667fcd38b1,
0x8006ac41d9d0000065a00295a84e08a0d01500e8f98b87d906731bf8b664424a471e601254a09b0421e8ff8fa5361e1b23d9b70d8008359e3b264adc50d06ee292579f72ec018baacf2e2b34b9ace2deb30bca854f8b2d58a920e2a90d700735a33a61219346296589fb34a2aa599ff34e2c65ba053522e65c20a148cdcbdac4,
0x89291c79804952826c1087a3fe3e94d8786c8f66dc360020d678ec992b714341bb8a495e7dcbb0062eab3cb8acd2e6b38b7acc2f2a153e2cb562a4838aa435c01cd68ce984864d18a59627ecd28aa9667fcd38b196e814d48b9970828523372f6b10d8aae76aad5d92b475cac9d62b1356bc5dfabaf0eb0bddaab754ac037ac3,
0xacc2f2a14360020d678ec992b71434038aa471c34e6321f4f8b2d58a9235c01cd68ce984864d18a59627ecd28aa9667fcd38b196e814d48b997082852337f76aacd8aae76aad5d92b475cac9d62b1356bc5dfaba786af037ac32f6b13c3ac2754ac00035606ecec000032d0014a9c270410500800747cc4438c7d37ade454b22,
0xc5e359550c6c5031892522a3f5a250d9503d2f511d7f945488d0c87d7f371d4d2083b350d30905883a7214413192bb0740b38017cd6896d963d924c4c3272dc008000052ad058093130eb1fce1b7b15c01d1f42b04c42189907674024a941360843d1ff1f4a6c3c3647b36eddc524af3ee42d9c97600c5d56797159a5cd6716f,
0xaa42eab3cb9ace2e2b34b7acc4f8b2d58a9235c01cd68ce3522e4d38b134a2a8d18a59848665fa1397082a5ba059667fe589fb95e7dc5233728a913a9a410766a037ac32f6b13c3ac2f76aacd5af1362ab9dfaba774ae1daab5764ad1d72b2758ac5d52b0000d599e26b27c01521009276175238f348a3c9208f02821209e846,
0x837676d30905883a7214413192ba008000052ad0740b4160244218990767442d9c83d2f48fd68c475fe024a9347228c4c3ab5324ed2c8db45220d0c87b0f0d904d825833891fce1d8f3bd61ce6d8137d5fcdc47b36e43d1f80747c1b00171f4a61acf197600c5e542d93256e286837b15ce005f38718edfc5b379152ddc52071,
0xa491ea914792411e04ec2293f08e1bd6197b589eed559ab5e26c5573c957aefd5d3b556aec95a3b0566eb9593ac562d599e3aa5600001b2468a1555a00000065740295683a05a0b012000c64033120104259fb2a07aa6000246ea450d9f0094869b91fa6c4823c1228f2ea6909248f500091aaa94167ace22d9a58a2bd81c001,
0x914728359c50d06fa2c1bd8ae7002f838aa42eab3cb9ace2e2b34b7acc4f8b2d58a9235c01cd48b934e2c4d68ad34a2a8d18a52f2bca662239848665c20a96e8165aa019667fe589fb148c004f9f495eb7da1978690611a3180a963941c0014840241ea9747e99e2603e8940e49e00588eb68a1b3e282cf4a2a4407690fa9a42,
0x9ad4b06bd65a7d4aaac52c9ab5e26c557000ea6291a10052821609e8568b66a81e00128a9101da436accf0000362744f81c142ea4d04000032d0014acc270410600a1066264259f8092e90c172b130eacb04db22124c543b90b54e43d1f80747cc604147f385260f748e3c5204e471f4a7210e786a0041b4e217600d6108b582,
0xb2701042001b486820e4c8d556804fc2393b08a50d9f7536860001b24669b141a3a45ea6d0c0024968c913a9b43000515a2a43ea6d0c0003b68801cd48b934e2c4d28aa3462965c20a96e816599ff9627ec5234235eb2d58a5935a9613ea55356bc4d8aae76aad5d92b475cac9d62b1001d4da1807352b5cd3ad634ab54d1ad4,
0xc4e08511c17a416564f80294367c1bd6197b589eed559ab5e26c5573c957af0d5e3bf574ef15cbb656ced55abb2568eb9593ac562d599e3aa5600eda224968dd4da194568a0012313c2800f01c93a694c4c8581920e07e0f96184a59c02000006d200000621cc6991b276400208434962642c1110704b098b442a2dc00087323,
0xa530da764bb006b204a2c5122728359c70d3714341c18c17002f9c48ca0e2a90baacf2e6b38b8acd2deb313e2cb562a48d70073522e4d68b534e2c4d28aa346294bcaf299888e6321f98486660a159768365c20a96e816599ff9627ec5230013e7d257adf6a8681a1adbab83f2a58e669c655a518848802521a6b47e9a62904a,
0xaed00e8fa1201f84e08037ac32f6b13ddaab356bc4d8aae77eae9de2b976aad5d92b4760acdd72b2758ac5d52b0076d1124b460000f223345692d578f107010d2c000052c200caec1e0310740b108692024ba32111acb04db26130c884931b10cc60414305cb234f04983dd248f4c8e3c521cebc8439e43d1f80747c1a80171f,
0x80048c0f09db45692d578f34c000014b38032d0c8446b22125234f048e3c41a80106d3925d8035902516108b38a1a0df4583891945d56797359c5c56696f5989f165ab15246b8038713751ed6c1a917269c589a51546b4541a314addd7a1795e53090ccc142b2e1054b740b2d500cb33ff2c4fdcaf3eed0d6d8a461952d7cb0f,
0x8b00e2a90baacf2e6b38b8acd2deb313e2cb562a48d70073522e4d38b134a2a8d68a83462966622397082a5ba0596a806599ff9627ec5233361c54996974010d2c83004826c12182e521aaa085aa6212a9487a3f286cfa2382d0deb0cbdac4f0eb0bddaab356bc4d8aae792af5daab5764ad1d82b375cac9d62b1076d13a9b43,
0x83969c018bca850e2a90baacf2e6b38b8acd2deb313e2cb562a48d70073522e4d38b134a2a8d68a83462965c20a96e816599ff9627ec5233361c544bba5300c8f38f34c076d11d62b175cac9d92b476aad4d8aae356bc7ddaabf0eb08bdac40000f09db4548cd25aab4d3dc1a8014991361b4e497600d6108b17950ae506b37d,
0xa4165690c78a3f1df11d6d13b08b554c845131e0e00094367cd35a786f587eed559ab5e26c5573b556aec95a3b0566eb9593ac562d599e3aa5600eda2753686925a314568a0001b246078d41a70380020f4ca1410904f42345068e0eda200006c919a6b4f69ad50cfb48308d10be4580a51301ec480664e9a50002785012303c,
0xc640c911c17fbb5566ad789b155ced55abb2568eb9593ac562d599e3aa5600001e93f6a2008359d00da726c4920b08459be8b07002f93e2cb562a4838ae135c01c50a073522e4d38b135a2b4d28aa3462965c20a96e8165aa019667fe589fb148c01a418468c6004f9f48980fa2503995eb7c9e34e686b6ca0a6fa9639922009,
0xb535a55f887d9d2621c55227c596ac5491ae00e6a45c9a7162694551a314a6b551cb84152dd02cb33ff2c4fdfbb5566ad789b155ced55abb2568eb9593ac5620001eb436c0295a92d2afc43ece9310e2a913e2cb562a48d70073522e4d38b134a2a8d18a597082a5ba059667fe589fb148c00d68a313e7d1b09b36845ea57afb,
0xa9327ed449e8562821622d9aa6accf0a2b45564b19dfaba356bc5d62b1754ac0d8aaef76aac0003d148d5053cb03f06b00389e6006a56b9a75ac6956a9a35a86bd498a56a4d84d9b452fcd08bd4640c512019c4705a4e9a093f6a20e4c7c503260f1a834d69e50d9f3ac5626ad789b155cd599e7bb556ac9637536860001b246,
0x9fb34e2c65ba053522e65c20a148d5037ac328ad14bdac4362ab9daab5764ad1d62b1356bc5d72b2f0eb0bddaab792af5d52b00000f5a1b551245d99948e3cf1ecdd8705fcc3c193230b45080293b066e2ca24492fd11cbddc742cd1053b76272d096fcc219f2c0fc5b23eb2b8fa1ac00e279801a95ae69d6b1a55aa68d6a1af,
0xaed00800004a9f00653ca100561cbdc9da9647eb45a1b552821609e85627ed462d9aa00e8fa09b0421e8fca2b45ea6d0dab33c001c781eb563dd2644d86a004cb57c06d371194d9d7e21ed81a93771492bcfbb941ad3311197600c5cd6716f5985c56697559e5e542a7c596ac5490715486b8039a51552ccff9ad54668c52cb1,
0xad82f2bc9878e8a965dc1c00107ad5b8fa5248cd4c5230013e7d257adf0deb0cbdac4f76aacd5af1362ab9ab33c754ac01db4476aad5d92b475cac9d62b1786af1dfaba778ae5dd2b876cad800036684505ac122b1675da719690c21aab0f60700041eb56e3e94923353076d10000364fae08bb86b636d5d8990b5d442576107,
0xb18105234f04923d3238f148439e1a80106d3bc5d80359025163893b8e1a6e2868383182e005f389194e1c6397559e5cd6717159a5bd6627c596ac5491ae00e6b46335433ed48cdc580a71582800747c024a941360843d1fcbb41b2fd09cc142b3090ccc643e68c52cb13f6694554b33fe69c58cb740a6a45ccb84141c579c7b,
0x9fb34a2aa599ff34e2c65ba053522e65c20a0e2bce3dad82f2bc9878e8a965dc1c00107ad5b8fa5248cd4c5230013e7d257adf0deb0cbdac4f76aacd5af1362ab9ab33c754ac01db4476aad5d92b475cac9d62b1786af1dfaba778ae5db2b60000d9a13476b2000029610065760f01883a05884349636d5d9088d64c26191092,
0xbb656c0001b34227ed68945913c0d50d048c11b5707eb206924259fb130eac984c322124c604147f384c6dabc923d3238f148439e1a80106d3885d803582228e3869b8a1a0e0c60b7b15ce005f3891945d56797359c5c56696f5989f165ab15246b8039ad15a01d1f0092a504d8210f47f2ed06cc142b3090ccc643e68c52cb1,
0x8578a412a2704200e8f804952826c1087a3f97683660a1598c87cd18a59627ecd28aa9667fcd38b196e814d48b997082838af38f6b60bcaf261e3a2a5977148c004f9f495eb7d898eca9e605a3b590700041eb56e3e949233530deb0cbdac4f76aacd5af1362ab9ab33c076d11d52b076aad5d92b475cac9d62b1786af1de2b9,
0xaae6accf0a2b45786af1de2b976cad9daab5764ad1d72b2758ac5d52b0076d13a9b430000d9a135b251644f035434123046d5c1fac81a490967ec984c318104c6dabc923d3210e786a0041b4ec97600d6289138e1a6e0c60b8017ce246517559e5cd6717159a5bd6627c596ac5491ae00ec88809ad16b578d3b4e32ad28c445b,
0xd5e34ed50cfb442f916c2ac580a51201993a00a4fdad3131d84f41cd4f30312cc03476b2505ac0715e71ed6c1a917269c589a515468c529795e53190fcc142b2ed06cb84152dd02cb33ff2c4fd8092a42918030f1d027cfa54b2ef2bd6f80747d04d8210f47e50d950380020f5ab71f4a4919a986f5865ed627bb5566ad789b1,
0x94f61cd7209b0421e8ff8fa5248cd4c00036010d756dc475ff52d7c83d6adc7d292466a6d09ad83b688515a2a4968c0001b30e6b8d2484b3f6422359309863020a469e0636d5e491e990873c350020da6f8bb006b204a2c011071c34dc18c17002f9c48ca6f22a4baacf2e6b38b8acd2deb313e2cb562a48d7007644404d68a8,
0xb2a0700041eb56e3e94923353684d6c0435d564b19e4abd28ad15daab5774ae1d52b0356bc4d8aae6accf3ddaab076d13a9b430000d886b613681a80147b6401b59217961a1bd6180069adddc03942ec1c1b031c0e2a8000009632c79c3b802eed7d7acaf3eeea958000686c9852b5e6264257610b5d4010001075da01d1f003,
0xb430000d885b626651ecdd8706c05ddafb9529d745104cc1aad80d8c640ca5000293d09ce04a045633b6f503386286d4862b762732e05edc24232f9085b23ea6b00389e6006a56b9a75ac6956a9a35a86bd498a56bc4fc2b93b0ab168d3b4c32157c80d5b1f55507a3272e2c8cb631f2ccc60b042a05109811c2203d0740b943,
0xc4e314df89f34a168dd89cdba4072d9015b23ea6b00393b666279801a95ae69d6b1a55aa68d6a1af526295af5531dcc9cb8b1e2cac5cae3122aec40aa42a04f08c0ec1a02b05c09c1502250d950380020f5ab71f4a4919a9b426b6c39ae0086baac9633c957aed55a94568aec95a3aa5606ad789b155c0eda2356679eed55f53,
0x8b134a2a8d18a535a28cd7aa497082a5ba059667fe589fb95e7dc5230013ed8cd5af1362ab9daab5764ad1d72b2758ac5d52b06accf0003432ec1c5b21bb6ec4e63d332b647d5592c6754ac0001760e227db1b328f66ecbbaa00e0ca1ca94e702502e8a20b7a81a660d59702f5b01b169863e320648a011c9f00528210c9e841,
0xcae14650d950380020f5ab71f4a4919a9b426b6c39ae14568aeb15883b688d599e3aa561d4da180006d530d6b6a4142916bcb9172ed55a800352da5028a45ad2d858bb2568000d3b683fe2916acb2154eb95900034ad9cfd8a45a92c052bac562000d1b6600c5d56797359c5c56696f5985ed620002ec5e0d7b6500e6a45c9a7,
0x97159a5bd6627c59629149ab15246b8039ad6d4d48ce55a1f753474b1e2cac44aac23037050080380020f5ab71f4a4919a9b426b6c39ae0086ba1bd6197b589e1d613ba570ea9587bb556ac9631ab5e26a5b49a36cc695b39a76d06c55703b6880001b1076d6014a083627e0d49e8348905f5a20a79607e09db3313cc00529f7,
0x97359c5c56696f5989f1658a4526ac5493426b6c39ae3523395687db1e2cb08c0e10800841db590f47e42db110d6c2021ae8380020f5ab71f4a4919a986f5865ed62787584ee95c3aa561eed55ab258c0eda200006c6bdb60020d66da3d06c0da779c38c76ee290bb006b1c49ebf10f2f2a1438aa497e84e579f72eab3cb9ace,
0x90b6c4435b08086ba50d950380020f5ab71f4a4919a989e600294fbcae1466b0039af6d8d09ad86f586ac963356678ea9581b155c69db41a56ce68db31a96d26ad78bc957a0eda214568bd4da1bae564ed55abb656c0001b0706da008359b68f41b0369de70e31dbb8a42ec01ac7127afc43cbca850e2a925fa1395e7dcbaacf,
0xaf1352da4d1b6634ad9cd3b68362ab8000366dc7583500290e21436b242ecd818d96283c061bb139b647d5c1141b7c831c0940b7a81a5c0bd698642aa0f46305820e81672a53ae8a20998355b01b18c818c9e0052820ee2518268c2b2591fca9e3ad8995882c0489d85527e15e2d1a7abe4059196c84c0848400420edac87a3f,
0x8712ecde1957536860f5b9800286ddd95f536860f5b993b6e200120b761ff579b8000486dd47f55e6e00011fb74354d599e45a6de0001eb730af169b780027edc82ac5a6de0009db71346d599e0366dc002af370344d599e0366dc0022d36f6c65dd500706da279800a53ef2b8519ac00e6bdb60086bad09adb56678ea9581ab,
0xb4500111dbe30d0e2de8001796f66edbb1398f41b2d91f561cc304f30014ade4bb378564b19d52b007adcc1db446accf0000716f4b4cd7aa454e51d549485565255694a55e52d5894cba2535ca9f3930271b0302658ba004aa0e3e94cbb378ea6d0c1b36e564b180007114ade59047a5e65e5790a460027db1b436c8d599e000,
0xbc3578291c000098ce190abbc572291c0000982e1506bb656c291c0000976e11053b556a291c0000970e0cffbae564291c0000966e08fdbac562291c0000962e058035667827dbf800148e01720716f45e5bdb436fa0004fb7f5be6ad78b436fa00257b7e2ea0d9b74476f8001a1b7d00a5041813d05c4edb893f6e450dbb945,
0xb7b7202a658b8135ce280037971e29257b7e35ce280037771cd94bcb7b35ce280017671ab2d58b8b35ce280027c718a4bddaab35ce28002b171601cd8aae34eda0d2b67346d98d4b69356bc4d6b890006b9c50bc970e0da6b880006b5c498c06cdba28b87000d35c40052821209e846276dc49fb72286ddca2b45001145c3a1f,
0x86c7340023db9c60843dcc800826e6c010716f41bd6186b72e0003639a47fc7dcb00021ee651f71f72c00003b983a0e01c8d8972a00035b974a65d9c6800e3ee589034d7109f1c6000b12e5469cc670c6b9c500071ce50654c170a6b9c5000712e4c60cbb7086b9c5000706e485f4b87066b9c5000700e44574b37046b9c5000,
0x8822ece36423a1000c61d38862ece3643ba0000c6dd30752ece363fb9f000c4dd288d2ece3646b9e000c85d20712ece363eb9d000c45d186c2ece363db9c000c3dd11d3b12e55c03910d8e6800484742761c1b920d8e680048774070dbdb900d8e680047f73e785c4b930d8e680048d73c6f5bcb8f0d8e680047d73a6ddbbb8e,
0xbad0004f1d726f07adcfa9b43488eb00014175a02521b7547edd120b76492d1923bab000911d63aa64ed2591101212ea404ba8642e918dba621ee6403b98abcdc0002477564b6cb1ec6b66b649898ac640cbb38d06cdb9c73940d8e693e38c00091d933aa67ec4dd2807730025d431874e00084ba92a504dcdb0f74400004ba8,
0x97671b249db00064cee0a9b11747051da00000aedcf638e7281b1cd597766002493b604a419d9000856ed4081067640020a3b425a9f1c635b762002cbbb3626425d480975043dcc90b760000833b23580d9b745f75e001adbb154e91dd59436efc7dcb13c75c00085bb00bc4f1d70008beebc0294568a50dbb93f6e44edb8941,
0x12dd0addab26770009dc80077400003b98012ea002bb7000009dc898]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 5 1) (rowVec 5 5) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 6 8) (rowVec 6 9) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 5) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 5], Gate.mk GateOp.or [1, 6], Gate.mk GateOp.and [2, 5], Gate.mk GateOp.or [3, 4], Gate.mk GateOp.and [7, 9], Gate.mk GateOp.or [8, 10], Gate.mk GateOp.not [11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_75739__k7

theorem PEqualNP.Outside.V_meta_75739__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64710840831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64710840831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75739__k7.upper, PEqualNP.Outside.V_meta_75739__k7.lower_0⟩
