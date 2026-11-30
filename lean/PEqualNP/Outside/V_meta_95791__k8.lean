import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95791__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (116096337593264310148668080880507910143 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (1230420955640059231 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (324476767 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (4895 : ℕ).testBit (tableIndex x)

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
0x82800009c130250480000000004600000000000000000000000000000000000000000000000000220000840002003e0780e80003800000000000000000000000000d800000068000190000600b800000058000000000000001502800000000026000000000000000901102003c0700d01802c0500901001c0300500800c01001,
0x80000000000000000150298000000000000000000000000000000000520a21402780009c0002684c096128000490001200000008e00000000000000000000000002304508810c210000821001f83e07a0f00003b0000e81c83806e0001b00006a0d019832000000000310600bc17000000000000000000b4000000580ac15029,
0x8780000000000000000000000000000000000001dc000760ea1d039872000000000710e01bc0006e0da000000000d81ac350690d019c0000000019800000000000000000000000006500000032000000000000000c6000000000c4000308600be1782e85c0b6168000590001602b8560aa000000000000000000000000000000,
0x8920000004880012023c0008e0000000008d0002300008b1140004488810e218428000000004208300000000000000000000000000000000000000000000000000000000000000000000020800000000000000000000000000000000000000000000000811001fc3f000000000000000fa1f000000000000000000001ec3d079,
0x8b91702dc5b000000000000b50002d0598b200000000000000000588001602bc000ae000000000000000000000000000000000000000000000002b4560ab1542a4000001500000000014e298528a4146288508001400004f80013c2744e09b000268000000002640000013025c000000000000000012c0004a89400024c00000,
0x8c500000000000000000000000000006200000000000000000000000001860000000000000000000000308608c0000000000bf17c0005e800000000000000000000000000000000000000000000000000000000000000000000000000000bc00000000000000000000000000000000000000000000000000000000000005d8ba,
0x8e51c80000000000038c710e11c037c00000000378000dd000000000dc1b6368000d9000000000d81ae3586a8000000000000000000000000000350698d21a2340000cf19c3346600000032c0000000000000000000000650000000000000000000000000000324000000003200000018e000630000000000000000000000000,
0x80000040400000000000001000000007f80000000000000000000000fe1fa0007e0fb1f43e47c0001ee3d87a8f41e63c8000f1000000000001e00000000000000000000000000000001de0000000000000000000000000000ee00000076800000000760eb1d43a400000000000740e70000000000000000000000000000000e6,
0x8000000000000022c000000000000000011500000000000000000000000000000011400000000113000000001122220008800021e4380000021a000000002180000000000000000000000000000000000008590a0000000000000000000109210000001070004180000020a000000000004100000000040c8100000000000000,
0x8000000000000024e00000000000498000000000000000024a00000000000000000000000000012400000000000000000000000000009180000000000000000000000000004880000000000000000000000001212400008f80023c4748e11b2340008c91800045c0000000000000000000000000000000000000000000000000,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009580000000000000000000000000000009500000000000000000000000000004a400000000000000000000000000000000000000000000000000000009400000000000000,
0x800000000a200000000000000000000000000000000000000050c00000000000001422825009f93e000000000000004f49e0000000009d93a00000000139000000000002700000000026e00000000000000001360004d40000000000000000000000001342664c80000000000098800260000000000000009792e25a4b000000,
0x800000578ae8002b856cad159000000ac00000000000157000000000002ac554aa000000000a99522a2000a800029e000a7000000000000000000000014d0000000000000000000000000000000000000000014c000000000000000000000000000000000000000a580000000000000294524a4000000000a394600000000145,
0x800000000000000000000000031061c00000000000000000000000000000000000186000614c2183000608c0980000000bf97e2fa5f0bd97a2f2000001782ee5d8000000000000000000000000000000000001750005d0b99720005c4b816f2dc5b4b616b2d4000b49682ce000001662ca5900000000058c000002c4584b015f,
0x8000000000000000000000000366000d91b1360000d79ae0006b4d61ab3546a4d41a734c69400000000690d19a2000684d0000000000cf99e33a6700019b0000000019a332000001980000000000032e6580000032a650c9800324644c800031e638c6800000000c618b31462400000000000000000000000000000000000000,
0x9d039e738000000000000000039a730e580000072800000000724e4000000000001c738c000e29c40000000000000000000000000000000000000000000000000000000000000e1800384000000000000000000000000000000000704001c00006fc001be37a6f0000003766e8001b937000000000000000db9b636a000da000,
0x800000000000000000000000000000000000000000f60000007acf51e9000000f400000079c00000000000f31e5000000f2000000000f19e20000000000000000000000000000f0800000780ef9de000000001dd3b8000ed9da3b2000001d8000000eb800000000eb1d53a8000001d3000000000003a47440000000000000000,
0x800000000000000000000000040200000000000001001ff3fc7f4000000007f000000000000000000007ec00000000000000003f400000000000000000003f200000000000000001f83ee000000003ec7d4fa1f33e4000f88000007c0f79ee00000000000000000000000000000000000000000000000000000003da00000000,
0xa234448851000000087d0f21d43886d0d21943085d0b0000008550a2134240000021142083d070000008350620b41400104a0840e81800000000000000000000000000000000000000000000000000000000000040a0000000000000000000000000000000008100000000000000000406000000000000000020200000000000,
0xa5a4b29612ba564aa95000000000000000000000000000000094d292510009412780049c00000000000000000000009352624b4949252424748c9152224300000000242000001208004808fc000000000000000047c8f51e23b4748e51c23746c8d51a2334648c5180000000000000045e8b916a2c4568a914a2844e89912a24,
0x800000000000000009d53a0000000000000000000000000000000000004e6000000000000000027200000000000000000000000000000000000000000000000000000004e29c137a6e4da9b0000004d69a934a684ce998002654c898d312614c00000000000097d2f000000000000004ba97000000000000000000000000025b,
0x8000000000027700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0000000000000000000,
0x800000000000000000014027f4fc9f4000000000000000000000000000000000000000000000000000000000000000000000000009f13da7a000000000000000000000000000000000000000000000000000000000000000000000000002794f0000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0xa893f58a140800760a20fce28502001d72873f18a140800758a18fb628502001d528542feed4000056aa110b7bb500000d8a8342beed40000146a09037bb500003142813f9888f8b1827b894fe80640ed30b66273fdc790c03a418e00d5e293ffd490c86e420ed0edf864342890a61b3e5874f9e1f3e9884fae2b3ee003dda80,
0xa191427bee8291758a1851a82362a0dd5285f76a01e4a90001e1d53a92016ab4972ab25aaa4962a7256acd122b1444abd1071e431d490cab5508003c3dd052281714281000f2548204c50a04003c251e80f14281000efd47202c50a04003bc51a80714281000ee946200c50a04003b75167ff14281000ed5451fbc50a04003b2,
0xaa95266c541bb251228d413aa50beed403c9520003c3aab52801cd2891346996599d014800c4f9c8352944d3a4fb66468d7a2335a884d5a1fe3c863a92191427bee829154ea48d8a8375ca1c51a82754a17dda80792a4000787552a4ce6cb0118290019a200e27ce41a94a069d271a549b6cc8c9af4466b5109ab43fc790c752,
0x807352284d3a6734a998d1a659707705200313e722d991c55802d55a94552a4d53a921427bee829155e880d5a1f562888d6a21e3c86159a2435e88fa9219362a0ddaa8a146a09d528556aa11e4a90001e1d4a80734e264d2a663469965b9d714800c4f9c835294ad991b35e88cd6a2135687f8f218ea4864509efba0a4553a92,
0x8a44b41bd4b3bf51cac94cfbb500ec94480035e9dd4d8020d669836999b12416c10ff0e29c1bd895966741c00a69707705225a0dea59daa8a564a67dda8075ca1c001af4eaa6805ab14b2abd2c2ad4aeaad2b2a94aaa9d2a1ae4b8ad5427bb501e1d4a800564a6509f8752a0013fa98425e1d4a8002f6a5d08f8752a00037a96,
0xa9d0e29c05225af0ea553fa98564a67dda80000ac0d7a7c53c018bca472ee908baa412e6900b8a3f2de8fbc3a952f6a5c000704e6a740106d36c1acd358e217624830714e0e00534b83b8e1c584bf3c82912d06f52cee9462b2533eed403b5514000d7a79538008359bd0da68ec9912b0c40c38a706fe27a5b9d77142ea611eb,
0xa890006bcb9aa10041acd286d33121436c7e0c61c53837b12b2cce838014d2e0ee0a44b41bd4b3b5514ac94cfbb500eb94380035e5c5500020d66b43699590e1c63e0610e29c1bc890962735c10ac9747805225a0dea59dba8b564a67dda80758a18001af2dea7d2df534305e525f1f43c9e8051ad4d49d54d2775369e54e273,
0xa3527e8c89ea3028a838007526848fd5200948e3d9228f44863cd208f247e3c40024865b5a1518020da6d4359a59141e24286e0e29c1c00a6970771c38b097e7905225a0dea59dd28c564a67dda8076aa28001af2eaa880106b3781b4d148f0fb208340714e0dfc4f4b73aee285d4c23d62912d06f52cefd472b2533eed403b2,
0xbb7516ea942800148695540031427644f9c797027e57884146a09daa8a754a14000a4346a9c039ab4d26b5351a94d069d339a54cc68d329b1506000d72b054caa1572aa558295530020d6710369907282f9bb88b9987c2579ca14896837a96792a41d5285f76a01592990015fc3859c35ea94aa83c45f11c1393a00a50d1c941,
0xc5088eab51e83d2da91804c5107e9151e2434769051d23f47292507800ea4c61a6143558018bb85d2ea170b985b2e2168b78592f6a5c0030e2f11ed558031427a44f9c79842d657887146a09dfa8e754a14000a4352aa8018a13b227ce3cb81412bc430a3504ed5453aa50a000521a755200c509de13e71e5d0a795e21451a82,
0x82e4800262595848a359218d528a83924a0f001d491f34669050923037a9eac0018a554c284ed2af24a27ce7dbc24d6dc91380358deccd1af54121436c7e0c6a9c8caa9234aac8daad23828d413b5514eb943ab253200038db3560c60b8aaf0020e4a98372a40001d03c88d529a1aae00a5041513d0504ec1d93f07a000a2142,
0xab2532efd473b7516ed5450002f01c4bb0a156801cd7a5a35a224529ca35221cd388634a214d1884362a0fdda80564a65d5285000d08d54af566021088c141e3028b13100800106a2700e82509a0b0064c20980d001c790530f21202159008422339078cd41a331058cb00084a9a2b10624e802c4d2bc5051b13f4675406c13d,
0xcb93b201d04d3456284d05c3056c43d0571f43ef25483bf51cedd45bb5514000d58a156e010868262160948482420e08c0010e860ad80210b02a41c089090244340dc1b2770549a41726d08ca2000622c4d8bb1f21c0255a8062e61f4b78712ea1b8b886d91c702431b29086b1c592a70649dc0926b8e7aadf9dfb7a768bda97,
0xa2a41a8a505a2882603909a0b001c798780800a42d5d008422305078c041a2fe8b1314168960980c42682c0071e61e020029075720000194d00a53803a09a68ac509a0b860ad887a0a001c780432c5700108582120e0648681821205e1314a83c50a0e13e0100000194d00a539968bc6462dd8d8a963228e669ee9867a65d9de,
0xabd212af086abb012ad58f0ad62c269890926202358708897c7865b1d496473a581cb95c71c03a0921e82b8fa1f774a31d928975ca1dd6286754a14001ab13eaf8000032600155cc1301801d04800e3cc3c0410757aac905a26001c7987808212af00421145c83d16a0d45882d15a134160038f00821aaec60a1001145898a0f,
0xac10084240a1070390649bc2528a43d0531512d2d4e9b21163304f390d576025370a400627d5f0a156fc7d0f90b57e28d413bc51aec144000356015600000065200293984e0860d01500e8278fa1f0129b98b89b96e75d910b69847ac5200313eaf850ab777ea3851a82764a24001ab216afc000032600155d41301c42802107,
0xa494ea92139a478f617cd188c962734d2891966740d389996e75cd48a197077159299356b04d8a83f0ea553fa9876aa29d928975ca1dd6286000295a11795840108381921205e0f1408384f00100000ab0085abf21aaed8d0a863028804a6e9747825c1dc14800c4fabe142adc87a0a00e8278fa1f76ea2ddaa8a146a08001ab,
0xaa655e4755891e55a4715591b5524695391935e22ed9120564a640030e95c295a13775884795826ab64480d60076ec648d7a70346232589cd34a246599d034e2665b9d73522865c1dc564a64d5ac1362a0ddaa8a764a25d7287758a18000a56851e838ac323cac1355b22406b003b763246bd380704989f00527b4969e525277,
0xa0d28a8391faa4001d498d319684d3da2346694d49abb4d58e8f523009284015228e64863709f8384823509d82cab65daa996489e58ea795a8925581c00107a5b8a083e27a0f01da0d28a83924a0f001d491f34468cd29a934d06d1456300527e140a1845276104a083e27a0f22d1808a45be281670005118d34f6aed341bac5,
0xbae50eeb1433bf51cee9463b7516ec144000ea4c699131914ad083803c560b28029430565041513f0524f4144462aa4ed2e800288c39a123e07ab2404a451cc9046a2471c490c6fd5b2ed53cad5552d40012431947cd19a934c072b200294108e4f4174572eb12cac8380020f4aac4755a50c2013f07a4ec1dc5158c0dd6283b,
0x9b6b0e68ec299eb06666c0996b146c4360020d66b64787f90e1d4bb0067142e9c10ac6fa261bd89570e2c1bf89e6f2240baaa22e6a84b8aa02dea7d3e25b35c01cd6a6a07683524a0f96a74e5d1e097e792611eb346232589cd34a246599d034e2665b9d73522865c1dc47ea90bcac20dea58bda97356b04d8a8376aa29d9289,
0xcba3c12fcf24c23d668c464b139a69448cb33a069c4ccb73ae6a450cb83b86ad609b1507eed403b5514ec944bae50eeb1433bf51cee9463b7516003a930e634c898c8a5684b2c6a24001353d582431d850c22a471c891471d5e303148b7d562e00d800839590d3563b56226d4c8634b208d2481347200d147f34e213648dfd8f,
0xa9f4f8a7958a5935c01cd688a684b2cd48a134e264d28913462325d1e09707725b9d7966742589cd0dea58bda97f0ea57dda80356b04d8a8376ea2ddaa8a764a25d7287758a180075261cc699131995c295662c768e251ab0b86a62bda70aa698291a589d68a23cd600735e965582ca07ab2438ac38f6aacbcac247ea90a2a0e,
0x800490c3aa5acf17b334f71ac00e280019a955469d549a555068d539af4b427ce38a55972bd59bc95206ad609b150628d417bb500ac94cbaa50a003a930e634c898cb61684b38029430b05042b93f0ac4f42a93b0a8001969448c8b34d6c870ea1a80117600c1b4c81794995f87eb82158ddc458714e05d5511735425c55016f,
0x83d274508a034d5a6b32579ca754a140075261cc699131914ab480189f39c284eccb31272e0529ac00e6a5551a7552695541a354e6bd2d0a3504eb943bb55146ad609b1507eed402b2532001a334d148b44008393160f564b6159c8fd5203b41a51507000ea55a58731a644c641b3425a0025238d348a349218d14823411f8cf,
0x9ac00e6bd2d1a354e695541a75526a5550a3504ee9463b55146c5419ab582ac94cfbb5000005203d282b54018a13d227cea4c21732dc4e35630ad2cb345b0a11381c1ac00e6bd2d1a354e695541a75526a5550a3504efd473b25126c5419ab582ac94cfbb5000005203d27eb501713c00b12cae93f07ad1968c512dc000a20a4,
0xc535b29313e00a0e29b53da4b4f29293ba494ea92139a47f0ea553fa980000f4bcad80149f48527b1f69e47d2771f29d47c58b3615f8c886c0049cd4e86b31a9fd4c06f52c0018734f6eee0a3d0705ae0f22816d278015a6ad327eb50a0ad50005105203d2745096b00313e784509d997e2ba5c0a56a65e1a616d8ac11e2883e,
0x9770ea5d43a16f0e320cd247f335218d90705aee0c93b7e248de89137623f6fceedba3ab6d8e7db2390278018a13bd2e855b4e2e914d6cc7b5565e56c1ac00e6bd2d1a354e695541a75526a55517b52eac94cbb7516ec944bae50eea9428a35046c5419ab583eed40000288c398d0a407ab696b14308a4ec20800288c685203d,
0xacf49283e23adb28a8381da0d0dea58bda97f76a00d5ac1362a0ddaa8a764a25d7287758a1800752ad2c398d32207913c528365ba2ae5d9de35801c50003352aa8d3aa934aaa0d1aa735e969dba8b356b04d8a83146a0bdda80564a640009e69e2916e0052860aca082a27e0a49e82827609c0014461d11d6d8062e61a0b8863,
0xbaa50a6ad60800ea55a58731a6440f09fb4f5be025238e448a38c002486348f920242aaeb78d286a0052143786d3465d803586208e005337f13c5d5511735425c55016f53e9f14f2b14b26b8039ad13ad28b1838002c65681a31192c4e69a51232cce81a71332dceb9a91432e0ee071324ddd624af5671ed55979584d0d5754b,
0xa9e562964d70070e264a3daab35a2a8d48a134e264d2891346231bbac42f2b0a5d1e09707725b9d7966742589cd95eacc37a962f6a5fdda80356b04d8a8376ea2ddaa8a764a25d7287758a180030e634d09a70a55c0b741b970148b704f9c795eace27038aaeb7921a344828cd1faa4686abaa5acf88eb6ca2a0e07683524a0f,
0x8a45c42f6669ee35801c50003352aa8d3aa934aaa0d1aa735e96852ae06c06241b0010725c5a7adf8a410c4f9c795eacda1aaea96b3d24a0f88eb6ca2a0e076835e4a90356b04d8a83146a0bdda80564a65d5285001d4ab4c6561cc699103c27eb84d886c00521c3a86b35c5d80358b212e08561755445cd509715405bd4fa7c,
0xb4e5c0291715575bc90d1ba4146d16828c530888fd5209f38f2bd59b4355d52d67a4941f11d6d94541c0ed06baa50a6ad60800ea55a632b0e6340f0a0ae30020dcc4839304d845eb57173334f74c33d26b0038a00066a5551a7552695541a354e6bd2d3c9520efd471ab5826c5418a3505eed402b25320001d5698ca0f04f45b,
0xa0d0dea58bda97f76a00d5ac1362a0ddfa8e76aa29d928975ca1dd6286754a1400752ad31958731a6440f09eae534a1a8014850de1b4cc97600d6088037b12ae00531755445cd509715405bd4fa7c53cac52c9ae00e6b44a1a51226a45086f52c5ed4bfbb5006ad609b1506002594b92f0c60d11a60e0d1d720010725cc1b96f,
0xb8a174e00531755445cd509715405bd4fa7c53cac52cb573026b803d5f1d86b4522425bcd34b3d562e00d8008392b2d1d720713251ed559a914269c4c9a512268c4634e5c0c65693775885e5614c23d72e0ee4b73af2cce84b139a2917124146316827c510791281723f54827ce3caf566d0d5754b59e92507c475b65150703b,
0x89934a244d188c69cb818cad26eeb10bcac298e7b2611eb98279e5c1dc96e75e599d09627351faa495eacda1aaea96b3d24a0f88eb6ca2a0e076836298418b01262d84e0dea5bdda80356b04d8a83784a3ddfa8e778a35daa8a764a25d7287758a180075261cc699103c276295731aa0d800a4286f0d66f4bb006b1241ec9913,
0x9c795eacda1aaea96b3d24a0f88eb6ca2a0e076835e4a9076aa28d5ac1362a0c51a82f76a0159299754a1400752ad31958731a6440f09dae70041acde86d38564c89d9622ae285d38f1769f14f2b14b2d68c3b573086b803d621dd57c761ad1669096f2411a8d50be5562e753cad038002d1d720372de1c4c947b5566a4509a7,
0xa80356b04d8a8376aa29d928975ca1dd628600002001f1e20eba404a4747a9151e2434769051d14200a4ed7393d5ca5057193f5c28fd5234355c0ed06d4b59e92507c475b651507000ea55a632b0e634c881e2e80020dcc48392d2d845eb4d14b334f74b93b26b0038a00066a5551a7552695541a354e6bd2d0a55cd1401d89f,
0x8a45b4d84c63422ab11d6dfbb5006ad609b1506ed5453b2512eb943bac50c000a246561cc681eaea54b6748bd7e1fa1c53827c53cac52c9ae00e6a4509a7132694489a31186b537cb83b92dcebcb33a12c4e68a45b4d84c63422aa0f1744475b6c8ca431b280c3d5ec2704107c0cd6854692507c6459a51507753430cb15c7bb,
0xcb096d2e65f17869e1c1a31af5da8d09f005484025208de276104a183f27a0f1238e448a38eaa1688a45be28167aac5c0a2a0e49283c00752630c681e14047cd3da68375d80041b98907262c0003aad31941e3605d6a96ce917afc3f438a704f8a7958a5935c01cd48a134e264d2891346230d6a6f9707725b9d7966742589cd,
0x800ea4c398c31a07850052aee01291c70a451cc90c6e2411a9550b5d5b2ed54cb254f2b5145630380020dd7634c20ed4c8634b208d147f58835563cdb587347604cb06c0041acd2c850de5d80338014ce1c5837f13cde4481755445cd509715405bd4fa7c53cac52c83b41a9250786f52c5ed4bfbb500003a93186340f0a023e,
0x8e148a399218dc482352aa16bab65daa9964a9e56a28ac60700041baec6a62bda589d68a23da60a435801cd7aed68eb90389928f6aacd48a134e264d2891346231a72e06eeb10bcac297e7925c1dc96e75e599d09627351faa495eacda1aaea96b3d24a0f88eb6ca2a0e076834d5ac1362a0ddd28c76aa29d928975ca1dd6286,
0x803352aa8d3aa934aaa0d1aa735e969e4a90356b04d8a83146a0bdda80564a640036113c291780bd99a7b8d600714000cd4aaa34eaa4d2aa8346a9cd7a5a14abb9b02eb13e71e57ab3282b8da1aae07aba81da0da96b3d24a0f88eb6ca2a0e792a40d5ac1362a0c51a82f76a0159299754a1400752ad319587318634bbc04a47,
0xcbe98130da31ad5e60149f850276104a183f27a0f22d1808a45be2816706c0041caf1076834a2a0e001d498c03c47cd19a6b5769ed29a9354280bc91ea4601250802a451cc90c6e2411a84f41713b0924fc1c55b2ed54cb254f2b512cacc592f913cb194541c92507800ea40f11f346694d49aa140072bc45eccd3dc6b0038a0,
0xacf49283e23adb28a83837a962f6a5fdda80356b04d8a8377ea39de28d774a31dba8b76aa29d928975ca1dd6286754a1400752ad3195873186440f17a8010725d41b9678ac11e2883e0000e81e35269a5057a0010725d41b9678ac11e2883e280bc9aa8b36a62bda589d69c2a9ab0b86982901da0d001d498c03c47d2da5ccbb,
0xd9137363cdb587347648df86c0041acd2c8f0ff2143797600ce285d38014ce245a387160dfc4f1755445cd509715405bd4fa7c53cac52c9ae00e6b579b475c81c4c947b5566a4509a7132694489a3118ddd62179585308f5cc13cf2fcf24ba3c12e0ee4b73af2cce84b139a2917809f38f2bd59a3f548d8175b4355c0ed06d4b,
0xb4734c688380a55f2a9438a7014896bdda80564a640057fb386bd7c0efacc3c11f25d48c9c49d00527abd8a2a0eea68600071e21283d8932b07a5009f1425ee35d23272a9c3512025e001c7884a0f6240f4a113d5ec0149f850276138a183f27a0f22d1808a059c1b001072bc4a0af469841daa9116a6431a59046ac44ec41aa,
0xab2532ed5453aa50a28d411a75fa68d7e00061c0f5a1b6069a9f57f1d7148aa65b099764a24001a75fa734522a7960231d628600068d7e007352284d2891970772599d0148be9d728776aa28d8a83356b04001ac35c698d12fb00e6a5551a55506ad609b1506000d71ac34c688522fa5c92e0ee4b33a0ed5453ae50e0018c178,
0x83d6c050d800a5972760d62fb13c00cd7a5a142769daa8a34ebf4d1afc146a0bdda80564a640034db7a2917f8062ee98cbaa622e6984b8a602de97c380020da6a43598d702499bb11fb7a762d91c813c00c509d997029452a6f358becd7af84f63ed3c8fa4ee3e53a8f84e63dec4108b3a45ebf0fd8f6aacbcad82f6a5c37a96,
0x80001042801f1e604becd7a700e0be4d6a6f68c570522d48960bcbcad834ebf4d1afc000c601e93f602becd7a7035a9bc522ffb78499c01ac0e09193d00a90a1bd3ca454ee9113aa434e6908bb0062ea9fcb9a7e2e29f4b7a7c4fabf9a62ac68455623adb28a838bcad834ebf4d1afc564a67c3a954fea60bda97001d4987318,
0xa0800c81f8f30200002085003606becd7a700e0be4d6a6f68c570522d58960c0a02f727ec04a1b002f2b61b098c078bd59514c64652589935a6432a958c8a363090700842231291141634bbd8c93c61eaf106a2741689a1702283a05c8400420eba6322cdad0a8d24a0f28a83886abb658ae3a9a1842682c87a0a34ebf4d1afc,
0x8aa6ac2e1a60a407a9bfa9a21686228d62fb35ec12611eb98279e5f9e49747825c1dc96e75e599d095e72923a1c2ee874d3afd346bf1dfa8e778a35dd28c76ea2ddaa8a764a25d7287754a140071f14ac152617800c9f14f0714e05d5511735425c55016f53eac52cf8752a5ed4bfbb500000bb0a535ec1098413020c389910e,
0x82827609ca1a1b28a83ba9a21358becd7a5a14ac14d1afc34ebf559299f76a000071f28111d8380948a349218d148e87124a0fea6884d62fb35e96852b05346bf0d3afd564a67dda80001c7d1f240a96c1804a431d89046f2451c7578c0d542d1558b80360020e5789415e892507a3f5480ecaa355166d4c57b4b13ad1c4a34e,
0xa21358becd7a5a14ac159614f00c81dd5285356b04d3afd346bf3dda80564a640071f61872c4f2dc962239a717468a55e298418900b09d2d628686ca2a0eea6884d62fb35e96852b05758a18d1afc34ebf559299f76a000071f07ac2d839410540038fc47614c21208d0001c7ea5b0919e8f983000e3f52d2030800a4fc1493d,
0xb10774a31dba8b76aa29d928975ca1dd62860008f85293b35ac5507f5362000124b1441dd4d8800028ac4d06f536200001db1256c43d87000860c450c71f618003a9b10417c7d86000426c3d0571f61800087b0e413c7d8600000ec34e3caf5662797834355cd817583d61711d8554b6135a151c6459a9250794541c0ed06f53,
0x86d33b20032a7c53c5d982382158df44c0714e0ac52c9ae5f66b58ac5308313018cb53a72e8f003b6241bd4b7bb50069d7e9a35f8edd45bb05100018aa3e0782949db170084240a10702643d8700021842a0c31658c0dcb7b5315ed385534c148d2c4eb47128d1447cb139b2cce84b73af2e0ee4ba3c12fcf245007714c20f53,
0xc1862c4355d80400000d81f1f61884d8790f61c9258a7536205158980761a0000410a47c0f09d1426fce21c71774fa1ada4140072c646da46013544b024547090d1ba4146c0e00094000a0dcb793f0864f421249629d4d8803b6245158980062a8f81e13a284d3da44526300041c95f06e5bda490269c426c299cb146b835002,
0xb0c784a3ddfa8e778a35dba8b76aa29d9289760a20000082148f81e0a52846bd8d227418020840044163188381ca5251a129456421f1088c941e30e469b8a5e52e8f93ab204459388162e1adaa17d926706419a1ab83a6cb115b0c411220096b4619a51634868d22f05289c0e09f00548e36d208d827a0caa896089a57d8a137,
0xc5a301140b38360020e58c9410891498c349204d5889b4e212d3083d85339648ded8a35d620d306a0041b4cec800ca9f14f176608e285d38f176e245a382158dfc4f37d130e00530714e0ac52ccb53a72dcebcb83b92e8f04c13cf308f5cc73d84ed8bb1426f0618b10d576010000036065158983b6241bd4b7bb50001d86f1f,
0x93f0a04f41e45a301140b38360020e5789415e8d585c355166d4c57b4c148d2c4eb471286b17d9af6352cce84b73af2e0ee4bf3c9304f3cc23d64ed8bb1426f0618b10d576010000036065158983b625d4d881a75fa68d7e00761bc7d863bf51cef146bba518ed5453b2512eb9438000104291f03c14a5098d80527e1409e83c,
0xb6035ec80aa83c63b11d6db0f63c51589800010429a131f00841d5e9095784355d90f61dc7d8600001042987b1e638291783605d719166d68546cb15c23f54827ce3caf5660ed893aa50a6ad60f53621c7d8624962851589800010429a103c63a02523a3d48a8f121a3b4828e8a131bea6c4124b140004291f0080782958e005,
0x9730e65c43948f37d214d448735e1b0010715685dd9086b3369ec7dd852035f87eb8124d6f4ed38324f6fcefb8b25571cf539525f744f797b52e1bd4b2b2532f25483bf51cedd45bb551400196b0e6865e1a40a16fa9f5910020da71438a6393020c37a96000cb5ca27a0d45dd90af8b3a45ebf0fd4f8a7958a59f76a0000343,
0x80065ac558734307ac912307133e9e8054800ca9e522a774889d521a734845d8031754fe5cd3f1714fa5bd3e27d644df091db83a42800189f3a32d44bb492c51301a9795b0295379ac5f66bd9036131919166f8752a9fd4c17b52fd4d882b2532ec1440a350468d7e1a75fa5158980065ac558734307a50d918062ea1f8b786c,
0x89c68823a5b1d496072c52a6f28ac4dd9289758a180003d35ac5c4fb2655d52d6783d648d098fc475b6c3d8f31426f0618b00400000d81b2c5704355d83b6249258a14562601d86f1f6180000410a64a72c4f2dc962239a717468a55e298418900b09d2d6286c8c52a6f358becd7b206c2632322cd758a18a2b1334ebf4d1afc,
0x80761a69d7e9a35f80ed8924962884d87f1f6180000430e686ca4031750fc5bc361730e65c43948f37d214d448735e5ed4b8002f0e01c138a2ec1b594110b206dd3e00a0d40093da460e26ec369c59181f24c0834f29153ba444ea90d39a424fea6037a96f0ea540032d642e51aa3892eec9d6b1430744ec1644f2cd124abb4a,
0x92770249a29174ba27bee39eab7e77ede9da69eb705000313ec999014663c50d8b13914a9bc02000358bec0194135ec818d2ea2f2b61b098c078aba322cd658ae20d015a46312930c5a5031d0800841e8a906a294168a085325a96b3e23adb2f6a5c37a96564a65dd28c764a25de28d28ac4de4a9077ea39dba8b76aa2851a82,
0x9dc97e792609e79847afa9b10492c50a2b13076c49dfa8e778a35dd28c76aa29d928975ca1c0023e078294d6b2a00c5cc3b9750d25c43396f0cd228d9c823401a80106d6501c55a17764ee189437e248e2094dc23c76e8eb5c43cd2fc574b7139304593532f0d2cb33552ff1582444e075160269425ac4ec20b9525ee2c95383,
0x9436560f4aac475b68fd52343653c7d8603b62451589f5362084d87800010c39aa24648acb004a4747a9151e2434769051d249629d4d8800047c0f0a1b2b47a9180494200a90c7613f0a0914702411bc4f41e55e303168c05542d1140b38360020e5789415e8d585c355166d4c57b4c148d2c4eb471284ed8acb33a12dcebcb8,
0xa2a41a8a505a28214c941e955686ca623adbea6c40a2b13426c3f8fb0c492c500000861c00d9700527e8d0a0a3748402522b2c2769cc9ea74214c94a1b2b07a55623adb47ea91a1b2928ac4fa9b10492c538fb0c0000218735448091996a7506c0049f0050725f4a0a38ab83a50800841e8a906a294168a09ea742769cc85325,
0x955686ca623adbea6c40a2b13e3ec301db12346bf0d3afd754a14d5ac1492c53dda8076aa2837a96764a2403b0d426c3ddd28c77ea380000861cd519800527e1409e83c8b4602281672821309d8498b25ec1b0010725f4a2b13076c480003c284d35abb54abacbd7431b282c8ca446459b5a151b2c57109c10d231888400420f,
0xd9237ae285d4c23d65057a35321963cda3871612fcf248a0f4c78a1d2618a8400420f45483514a0b450d3083d8834c1a80106d34520835b162720100000365d0680a90a64a5d98237f13d2dceb871324ddd6247b5565e56138014d2e0ee27c53cac52c9ae5f66b5950a45e0d8175c6459b5a151b2c57027ce3caf5668fd5203d,
0xcb73ae291783605d627ce383d2ab2bd59a3f548d0d94c475b719166d68546cb15c41a02b4a063a1001083d1520d45282d1410a64a1bd4b00761beed401a75fa68d7e3bc51aec94483b624ea9429ab583d4d8814562684d87f1f6189258a000010c3998a3327c0152032d2769cc9ea7448e3aeaeb2f286cad90146a5031dab113,
0xccc3e1304f386f52ccb5999a75fa68d7e3c9520ef1468000788fac88a566854218311010cc80032d66600002aba0064c1873318260388532500ec378fb0c00002199111b226e1aa3300d4008369a29181f24106b6405198b13900800001b2e4f8a78bb3047122d1bf89e562964d72fb35aca8389928f6aadbbac42f2b0a609e7,
0xbbf51cedd45bb551428d411ab5820001e3558488f9a127d66eca0360022f293037a96f0ea540027d700e09c506a2ec1c19b0042160848481784c52a0e13e6462018c87091e6fa429a80d800838a6c20e0708681f21ec38043320dea5800424700e283517766a70c35002932208369b92ecc11ca0be7122d038a7035cbecd6b2a,
0x85b2e2168b78598f4634350020daca0bda970dea5800176700e09c53770e05e19d2b42f29900027c2ec28438b395f66bd821ad65469d7e9a35f80001e23e2ec2959c07690c6c8bc2b40e0cd8bbb350d6639bb11f7164a9c192770249ad91c9b8e7aadf9dfb7a769a7adc14000c52b34b20446bf8fc13e71e57ab3564a65d5285,
0xb4267a0293da460e29b13ca454ee9113aa434e6908bb33b010ccbc3a954fea600023e0792b93e33c0149ed25a794949dd24a754905e19d27353a1c59cb7623ee2c9538324ee04935b239371cf55bf3bf6f4ed0a00062959c09f38e9fd4c78752aac94cbaa50aefd473b7516ed5450a35040001e23e95c9f0bb33b00c5d42e173,
0xb43078501b034200a4f42a93b0a9194c50380020dca8c476805158983b6240001e142686501b013e6820149e82827609ca2b130005089f14088ed00031730b65c42d16f0b25ed4b8002ec5d0bc47b67e0293da460e29b13ca454ee9113aa434e69093fa98f0ea54043320009f0bbb3e6789f59bcaf5666ad60800078d561223e,
0x95148a8e121a374828da2783989a0d22382a69025e5a1d16942725b1d413cbc1b0343286cacd62fb35e96804332076c4924b14ea6c40d1afc34ebf559299f76a01d9289760a200003c2188f9a18a4282d10008393140dca8c640af11c151406840ed890006860f0a13606860041c98a06e5463205688e0a49f341076c4800142,
0xa99010cc9dba8b346bf0d3afdf76a01d8288754a140010c4f82904f83948e4fda380a4f692d3ca4a4ee9253aa484e691d3fa98f0ea540027c2f2d18031730fa5d43748e381210d60706745c53c16f4ee5dd9f17b52fd4d880004f8ddc9fb8a700e08bc34502a4298b41b2770649c3161bac506d5522cb540b083800291804837,
0x8212740161314a27a13d918ed8b660aaf98320e0708681f010cc887b0e28ac4c00424284d1ca003948e4f9ab348172d58c1cc33d157876dc6254c88a538a68b09c10b8324e4298b5bf3bae04934192712e855dbd5fec506d34e2e2d30b4d502c314821c5007b13419b7623f6c8e434812f2d0e89ac5f66bd2d17968cefd472b2,
0x8ab69c5c4b7a768a4109c0926278016deaff2760b5a616a89456eaa0e2a9e35d8c13e6264da0e81782c048bbb3e6ec47ed91c868c24e591ce358becd7a5a2f2d18bda97564a65dba8bea6c40a2b13010cc8d1afc34ebf7dda8075ca1dd52850005093e0a413e5001ca4727ce2884b4926cc486bc16025538ad90800912c1690b,
0x809070005228d2486345208d006e546a52ae20e071a3093964739a509c96c7504f2f06c0d0ca1b2b358becd7a5a282d10529ca95ccf08681f28ac4c0433221ec395929977ea3924b14076c49d5285346bf0d3afdf76a01d928975ca1c0003c8488f9a1a7c88cd28031730fa5d4371710db238e04843581c19d38324f6fceecba,
0xb19b12e01c117869c018baa622e6984b8a602de97cbba632f6a5c0027a4e49d13b2782f01c5a680527a0dc9d83628ac4c001422804fa27b4c6804fc14c46694505a20a53952b99e10d03e50d95baa50a0001e42447cd0d3e34b00a4f41b93b06d138b2d531bac5c9dc1a02a42802109692e2c955c73d13085cb566904fda3a46,
0x8a56689e47d2771f29d47c2731ee9ec8b5902235f87ed9c2309f1a5b60686d099e94365643d870086641bd4b2b2532f25483ba518ec944bae50eeb1433aa50a69d7e9a35f9eed4032d6660001e3558488f9a81930e09323d060f0ea54003434faddcbcb4f34f2103806a0045d99d07169a1bd4b0004f49c93a2764f0ddc3638a,
0xb14ea6c40043320000f1aac4627ad480293b45e50d1c94146a4fd1913d46051589f536200001e23f6a2ad58806263c1e58906462c1a8bb33f2ea1723e1949146ce411a08fc65e3d18d0d400838b4d2f2d3c369c672a4bee89ed70c4a1bf1246f4489bc1216ec47e660bdb8478add1d5b6c73eda1ccb64720d62fb13cbc0d7a5a,
0x800078d562344e895159b0a7d6a83aaae17a48c0241b00148a3d1218f34823c81c98aad2bad90947848d411fb51492c501db12010cc80003c6ab195b0353669640888a45e09f19e09f38f2bd59b4355d52c6924401291c752431d1570bf3603140e0008372f290518c640ab1642532128f091a823f6a2ea9429ab5820ed89249,
0x9c62f2d3ebf0fd06e546a52ae72a4bda90ae694271a30936f0485bb11f684226e89ed97c7865b1d496473ada1ccb64722571c79982f44f2f0b38460d62fb35e96852b344f643d3b90e4ea436c811164251e1235047ed4487b0e010cc837a96492c501db12564a65e4a90774a31d928975ca1dd6286754a14d3afd346bf3dda80,
0xb5289ed3223b40286cac8481d21607a1235047ed44bda97564a65dfa8e76ea2c0433221ec3924b14f76a001db12774a31d528534ebf4d1afc356b04a2b130000f1aa93e280d559f9770c45d42e31156b1f0ca47a31ac7873b161bac486b86a005568bbd522cb538ada460121c5a6a791f49cc7b838002914692431a29046806d,
0xcba156d58c1b4e2e557876d561cac88a531a284c649fc2704107c0cc1c02c4180210d03708ca238124cc7873dbd5ff568bbb4c2d291804b5215cdd88fab14a60e000a451a490c68a411a12f8f0db23906b17d8372a35295709e5e06bd2d342566294e517968c5dd9f4ae6789f5aa3606a71902a45708d1401dc4b05a4e80293d,
0xb538c815e2d051564a65dba8b010cc9dfa8e792a41d528534ebf4d1afcf76a001db1265accd24b14ea6c400003c6aa504523570dc5d0034843585cd3d9714f45bd3c8706745e5a317767c5ed4bf53620000a0b77714e01c127c6ac018b987d2de1c4ba86e91c702431b29086b0b8aaf0e0ce9c592a70649ee39e8b7e776610b9,
0x97969f5f87ed9622b6708c5902229f1ab38324f6fceeb8124d2e855dbd5fed38b934c2d555872d541c4c68a131827ce2c9541f0350740c39525f71cf410c689744f6b7623f3085cb421133305edb23912b8e39ac5f6279781af4b4c84a3c246a0d68c345e0a6d58c10380020dcc45691ea91804a454709051b24346e8fda8b60,
0x89748e3aa5a1d1ab85f84f2f0070005b035306e5e521a344828ce320568b212e2683327cd54d62fb282d5cd7a5a14ad6190947848d4004332564a67dda80346bf0d3afdea6c401db12760a2124b140000f1aaa3e6b24453e33cb22cd2579ca47ed45d52850000f1aa8a56b0d393c8fa4e6450369c64f643d3b90e4ea436c4108,
0x9e6b8e7aade9da686d0da7adc14000db0af013e796608b2358becd7a5a286cadaab5947ed44043320dea5959299356b05de28d77ea39daa8a146a08d3afd346bf3dda800000f05235b0ed218d91785681c19b38124d6f4ed38324f6fcefb8b25571cf52b2532efd473b7516ed545000142d393e86a2ecd686cd502c291004b48,
0xb9417cddc45c7a0bd264410714d86b97d9766706b5954cc3e12bce50a46b68fda886f52cc39aeb2d666021991a75fa68d7e3c9520ea942800078d789980866504dae00061cd740210d01e42c0710901a41c0610f61c00209b5c0f7230dd32128e1b00142466a1c5361766b41acdbd912209f19e388252e2c9538124d2bd59dc4,
0xb62001121b22fb346bf0d3afd35ed84001ac6c6b58a1b5f078d78a2b1314ad800013a6c496959299f76a0052b600006bdb08020da63c359c38f417a4c8822ecc11ca0be6ee22c38a7035cbecd6a6f9987c2579ca0dea598735d65acccd3afd346bf01e35e792a41d5285000295b026b010cc81e35e00050daf8020d670c3698f,
0x9cb758a1a58b6813cda40036a5b8295b034e6ce0004f36911c6b1b1b456cc00258b682e80f1af4536ca001a73672ae0f1af4486c8001a2b660824e9b10008a6d941613a]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 6) (rowVec 5 14) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 1) (rowVec 6 5) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 5) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 10) (rowVec 7 11) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 5) (by decide)
    7 lower_1

def wit7 : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [2, 6], Gate.mk GateOp.or [3, 7], Gate.mk GateOp.or [4, 8], Gate.mk GateOp.and [0, 9], Gate.mk GateOp.and [2, 5], Gate.mk GateOp.or [1, 11], Gate.mk GateOp.and [10, 12], Gate.mk GateOp.not [13]] 14

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit7, by simp [wit7, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95791__k8

theorem PEqualNP.Outside.V_meta_95791__k8 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096337593264310148668080880507910143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096337593264310148668080880507910143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95791__k8.upper, PEqualNP.Outside.V_meta_95791__k8.lower_0⟩
