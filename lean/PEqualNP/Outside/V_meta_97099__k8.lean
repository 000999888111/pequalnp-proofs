import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97099__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (22685492237256839688846783898275763551 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (844437815252823 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (50529143 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (887 : ℕ).testBit (tableIndex x)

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
0x400000000000003d81eb00000002c200000000000001ea000037800000000000003d20000870000000000000043400000000000003d01e7000000000000000000003cc00000004300001e500003741b800006d80003c816006d057c2bc1e30f107840700000f0077c2ba0330ae00b8050027032008400600c0008010004006,
0x4000000000000022a1f80fb87d800000000000002281f50fa0000000000000044c2d60000000000000000000000000000002980003e61120f907c40001f00b5021410811108800000a40000b485a014416700001440001660b2859014200007007bc14008304102040001ee0f6843c1be00000000000001630000000000162,
0x42e811a08c800040c00003305cc40a2040b9080c00000000001542e20001010000402000000000005e0e403284604001700000000146000000000000000000000003fe1fe0b7800000000000007f43f80000b7000000005400005b41c616c00000000001fb00007e81c400000000001c21f908b84580000000000000000000,
0x4000000000083c41c000106800000000000000000000e508f0000000179000000000020c0000474000000105800000000000005e00000000000000000000000000000000008e0000000000000000023600000005dc000000000000000020a0000000000000000000000000004385d800020900000000002081038218072175,
0x4028023023060c2401820c086002fe00000d000011002a0bf02900000000be800000004500001a004421b07300000000000be00000880000bd80a443405610c886042e216000000042a21408f800000000000000000000001098000000000000084800000000008440000000000840000000000000000006700000002f4000,
0x400001501200000000000c380000000000000070000000000000000000000000000000000c3000014a0e900003a0000000000000000000010f80e8000185000000030800000000001120000908000000000000000000000000008780000000000000000000000000000000000d800043a06910e039c0000000000000000000,
0x444e000000089844a0000000000448223111000000018b0c5062444200003502a4150188000000024a08c000022c0000000000000000000000000014e0000920000000000000000000000000002980001230000000000000000000000001d01e82280002200000000000000000000000005700004880000000000000000000,
0x43221900c780001d8000000000031c18d11708b41d600005582a811c08d0c603a800022c11588a8452000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a000000000000000000000000000000000,
0x400023d0000000478000000000047623a11c8000330000000065c00023800008dc000000094000024e000000000000023600008d4000000000000000019611a000000000000008cc0000000ca8000000000119000000023100000000000000000000460000000000045e1940c983bc00000000001ac1dc1260c903b4000000,
0x40000000490000000000000000000000000009380000000000000000000000000033824d00009300000000000000000091023892c494000000066c33400004804a80002490000000000248000023c48e000123000048a244000000007c19912184a415824212089000000000000000000000000000047e00000008f8000000,
0x415a258000095c4ac25512a0000000000000000000000000000000000000000000000000000000000000012984b000000000000000000000000000000000000000000000000000004a4093000000033e0000000000000251000000000000000000000000000cf00000002500000000000000000093c256000000000033a000,
0x40000ae0000000000000000000000000000000000000000000000000000000000000000000002500000000000000000000000000000000e12f09740000000000000000000000000000002b00000000000000000000000000000000007e00000000000000000000000000000000007c00000000000004b825b12d0964000000,
0x40000b10000000000000000000000000000000001600000000000000000000000000000000002540000000000000000000000000000000002400000000000000000000000000000000000005780000000000000000000000000000000012d0000000000000000000000000000001b000000000000000000000000000000000,
0x400000000000000000000000998000000000069c00000013280004c8000000000034c0f105a00000001a5000098c3481a309780004c42610d1000000000003703c00001a113004b800000012f80000da000059800000000004b00ec0001a000000000000000000000000000000000016400000000000000000000000000000,
0x4358000000000000000000000000001ab00000000000000000000000000000000000000000000000001aa00006a400000000000000000000000000350000000000000000000004c8000000000000000026a00000000001310000000000000000000000000000004c0000000000000000000000000004d200000009a04ce000,
0x42740f50000000000000000000000027007a09bc0000000000000000000137000000000000001000000000d906c44da00000000003600b805b84e40b413800002d80e204b000000035e13709b09b000026b02504d40001340d703cc00007000003c809200002c800000000003784cc35a00000000000b000005a8000000000,
0x413002c00002e40000000000000000000000000000000000009ec28227a000000000000000000004f214013c0000000000026000000000000006d827e097000000000000013b84f827a00000009d84ea00000003d82781b500004ec00000000000004e800000000000001b4000000036627313900000000001388000000000,
0x400000000006f800000014106f4000000000000050214b0000a000001bc000000000014a0000524000000000000000000000000004fe00000006ec00000000009f81f827d0dd06e40000bd05e06e02900740a383ec0e60fa00000000001460a285101760ba0a1800000000007c83e036e0f70a101704f8000000016c0e4000,
0x4000000000017406002d00000001fe00000000000400090000a3c0000000000a380000000a7800051a0000000000518000000000000028b000000000028a000000000000007f0000384289000000051014e00007040000000000a1c00000000000003800001430a1429a0000a603f437e00000000000002841418000000000,
0x400000000f000000000000000000000c100001d800000000000000000000a80178000291000000038a042060000000004f0000000000000000000017e00014800000000000000000000000000002c0000000e20000000000080013800000505f000008203501e000000000700000000ea000000000009a03400b00000001c3,
0x40001ca000000000000000000000001c9000000000000000000001920c800000000000c706303141880c300005480000000e400d800000000000000000000000a4c20c105000000000000000000005241040818000000000004000000015102f871c00000000000000000000e301dc204000000000002e00000004040620c2,
0x400000014d8000000000000000000029a00000000000000000a6400000000000000000000e6000000000000000000002980000000000000000000052e0000000000000000000072c00000000000000000000000a58000000000000000000014a80000000000000000000294000000000000000000001320cc0658328000000,
0x421006103d81e83ac0d603c87540f02ac000000000000000007503a61d208380005561d1155054c1aa2a906a0aa004a2a7030000054c2a515207400002a3069826c39e09a15100000000d21508a8053e00000003440a001801900000000d00e7033c19c0000e6833453c29d0000000000000000000000029c0000000000000,
0x457215815c000000000000000000000000000adc0261db009004402000f02180000000000000000000000000000000000015b0ad45680001598ac80002b100000000000000000000000000005055c3b41560aa855013e09e04001fc0fc0001580abc3b200015707600001d71568000000000000000000000d04e81f413807c,
0x40000000000b0c584000000000000000000000000000000000000000000000000000000000000000002c1000000000000000000000000000000000580000000000057e0000000af800000000c818c0002bd0000af00000000ef0aec0002ba0ee856c00000006c87702b410b06c000000010a03100dc04c00000005642120d7,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001630b145880000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x45942c91640b1c00000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x43b81a30ad12d00080a4000027c03e5b312d8ab02b61af0698acc5501ad0120ac454e1ab02f8abc54c3aa06386c41322b50e71eec1a20a305e8ec4130628061188c192314059801819871e04d189419434805b00e819e752069189c19637c05d81b81a062b064187418861b061988418c61f0628000f0e0a01530aa05542ca,
0x434a1dc0d18568968004052000013e01f0d48ad4b6625a1550b2835e0d30d6809035605f1d5031c3620993dd83441460bd1d88260c500c231183246280b30030330e3c09a31283286900b601d033cea40d2313832c6f80bb0370340c560c830e8310c360c33108318c3e0c50001e1c1402a61540b2c0c61a90c0869c5721a5,
0x434a17c0d18568966006052000013e01f0d48ad034e2b22d989645502cb0d7834c35a0240d5817c7540c71d707243620993dd83441460bd1d88260c500c231183246280b30030330e3c09a31283286900b601d033cea40d2313832c6f80bb0370340c560c830e8310c360c33108318c3e0c50001e1c1402a6165018c34e180,
0x4f0e2ca00a92c02f60a400006880c609f00f86a45661a715886945605b312c0a985941af06986b40481ab02f8ea818e3ac0e406c41327bb068828c17a3b104c18a01846230648c501660060661c781346250650d2016c03a0679d481a46270658df017606e06818ac19061d062186c186621063187c18a0003c38280596063,
0x42f62cc14f1e1c5940000378b2c0c61a90c3069c3061a50bf868c2fc4c301812f40824b501a02805961b104c9eec1a20a305e8efc3963b90e50ec4130628061188c19231405998941941ab02f801819834805b189c1961ad0121c7813403a0678df01761af0699d481a406e068187c18a621063186c18661d06218ac190000,
0x476c2d914a18a059e0001da0b6052662816780007642d704c18a059e0001d88b58392628167800075c2d50e418a059e0001d60b5018e62816780007542d30e71eec59c00015a8b481327bb16700003622d11509eec59c0000518b4053a7bb1670000c502cf1511e1c5940003dd8b3854078716500004fe2cd14f9e1c594000,
0x400071e1950c3c00820b171809842222b10788a841a22910588a000021229a0b3c53862816780007922e214d98a059e0001e38b84534628167800078a2e014c98a059e0001e18b7c53062816780007822de0e598a059e0001df8b7452e62816780007782dc14b18a059e0001dd0b6c39462816780007722da14a98a059e000,
0x42c010706b04242104280d4002000a00304a84343a4517054001c19a10f0670000e3c324187801041420c1078b940161090b0841c1ac42c0d5002000a00304a84343a210b155145c14e007066843c19c00038f0ca061e00410508345c81ab2178588010005083002c00609508684182161d00848548a2e187003833421e0ce,
0x421810706b042c2b0109084108025e008002800c12a517034884004c20f17288345c820b17180140ae30e02a8cb411432b0918ca42443250908c743084ae07f133406a4cb08293242064c503b12f4082007066843c19c534167884c39a71f02f8ea85a63c91710f1c5c23c51700f045bc3b916d0000b641ab0508b9801610b,
0x46ec3941b00d0c65a3441bc96705d220f0b8008092828a0b7835c0e000303583d82f21540bb81f82ea2ae0b98ab4b022430bd8b300de2cb3c38b280003901bc81b04e42751740a3092e211038000c2dc02003582e82f21530bb81f42ea1d80b9875c2e21d62c1891c0de2cb0bd8b30f0e2ca0000e486f606c1398b9c01610d,
0x45940001c609c86f206c13a09dc5d627b0380ab08f616f0b700802f21530bb81f42ea1d80b9875c2e21d63c38b282f62cc0000dd84e62ea10a05e004017706c126051c1750ed85cc2b217108505bc1ae07000181ac1ec06d02d160448c57e01e89f005a27b12b89e44ac27712a89d44a827312985ec59806f16589fc59a000,
0x447e2ef00104ec57e14303d85040f213f03c04f40ee14500b8000ea471e108841c48c23f17700802e21ff0b785bc2f62cc00005c82f01760ba11ec5da00303585040e215923e88040de2cb0000de40d82760b98bb0418172010124038017108505bc1ae07000181ac1ec1790aa85dc0fe175157960448817b16601bc596787,
0x413e03326300f09660291ad012c68e04a22f83888940a109e000827602501e000406e06e0a1826c28207a09f8354a9618b01d80c428a0173a980901462d01e18b7c75c2d500006b41480381a188f84822f0024912014003c00084e8004037037050c0f614103c84fc0f013d03b952c1d203b018851402e0003a90d14070343,
0x40480a500a92c00ce0a31680ee85b63b116b0eb05a800012306b468a0381a18bc800009f02682840684b703412d004434b01f8d2016e44e088913410613e00104f406c13b01280f0002037037050c0f8141030152c11803b018851402e75301209045e00a31680ec85ae3b116b000035a0a401c0d0c47c243178800014205e,
0x404a03c000890c1dc24107580dc0de23f075050c1385530c9153c31c54d0c600ec06214500b8000ea434501c0d0848a2f3000027c0ba0a101a12fc1d04b40110d4c36634805b915822844d042050000413f03084f406c13b01280f0002037037050c13854b046891004e24317889045e023f17780ec06214500b892409e753,
0x40760310a2805c49204f3a980900002460d68d140702f604084f000444602404ec04a03c00080dc0de14304d85040f413f06a953445803b018851402e23f17a0000ea434501c0d084822f502400f055644704004e800414303d85040f213f03c04f40ee14500b8000ea434211f8bd013e140001111809013f03084f406c13b,
0x40b23570118d44072349011130c0604bd02092d40680a0000027c01023f17a12bc0502490279d4c0480a500a92c00ce03817b0efc5ba3b916d0ec45ac0a31680ea85a63ac16a000048c1ad1a28d085e408209f000888c04809e80d827602501e000406e06f0a181f02820602a688b44840271208bd447e2f41228bcc6862f2,
0x427a08109d820088c0580a181f02820602a5823028a0170001d480723431218be000413d04084ec10044602c050c13614103d04fc1aa54b0c5851402e0003a900e468624117b8200274002223016028607b0a081e427e07809e81dca960e90a2805c00075201c8d0c47e2f3013891424c2430ca09041d855f07a9564272551,
0x47582d4000091835a0390508bd80000a101802940ea4c201192f814835607a8d484e455e09315684660a31680efc5ba3ba16d800035a09e01c89145e40020a0827c27e08209e8204276080223016028609c2a582344880271218be04822f711f8bcc6842f201c0bd828a017124813cea6024000091835a34517c800827e082,
0x469621c1a3821c96e00a25980181480000508bd848a2f211f83a8a9a1ad124813cea602404f80bc9620211a28be47642d71d70b541462d01d60b500002460d680e45f002712186504820ec2ac84e4aa20591a880e469202225e810496a034124813cea602411f83a8a9a1ad1228bc813e02f258808468a2f91dc8b687622d6,
0x46842f40a181ec28207909f81e027a0772a583a40760310a2805c00075201c0d5847e2f6013890432e2430c8958827c55005a88fc5e80360008d681123480228d0c2f403d031131800e4b400212bc05803b018892409e75301200e45f03c316f8ec45ac3aa169800048c1ad12202945e402712183b84820eb2a986c0a9e136,
0x406c00101d80c428a0172b208ecacc23d0a0818028607c0001d4807035c1af090c0782fc07084e800445d09e04f43a803600080f45f414304d85040f413f06a958046c03b018851402e0003a90d1007035811f09045f616309e000889013409d80940001441a208f827c1400a100f45f427422d845407800109d000806e06e,
0x427c2fa22404d00782fc0a181f0282060121009c4822fb11f8bd86be0a61ae82946b20561ab808c996105264840c98a07626180c01400000528bc828a017124813cea602404f80bc9620211a28be40722f81e38b8478a2e01e08b7877e2dd0518b407582d4000091835a24417e800827a16e09d85b48c627923089dc27e1d5,
0x400203d179090c1dc24107588fc1d414304e158847056011b957824c5530c9154424a54f0c7153431824417e80e45f009f01792c404234517c851402e03b0189d4c0483c316f8f045bc3bf16e828c5a03b116b0eb05a800012306b45f81650a0000889013409f818427a03609d80940001441a2050847c24012100f45e4164,
0x44f609e13c82744ee07f13a81f891e0e40378b2c4fe2cd3c38b280003561c581c04e43220bb8b482b62b315b0abc3b42b51691eec59c0000520a985502aa1560ac035e2f800104fc2d813b07084f422c45f0da917427845b0da0d6c07835902b0d5c0464c702f13140ec4c301802800000a500212d408a34905a850420e036,
0x43c21090f0000020c41517c800c0d607203681c490203823d00b82ec2b713d8be462a1a518701b035a2fc20980c88300da38f873021e15d20a00dc0de2cb0000918ea41421a106a86fa2ae15801c06ec1070048bf42ae27d0cc05e42ac57e1211e1c5940000d61d486842b018789ec5f22852c982480d800313e00b40d60fc,
0x47542d3000029035230103186a43021a70c006942f81a30bd92d00084b300312c402a1b11688ec45ac3ae16a8eb05a80000d606a835c0a518000b44f21d913b85544ea1540bc055c4fe2cd3c38b280001ac3a90ac04e427a13e0bfc01610d161842c5821091601c7c39800012305082761060870bf801610f0ae84343c410b,
0x496817f25788583480630d18c0c34e3020d48c0414a3000d88b447542d31d88b581462d000006b03541ae182000014203404f802096817e25788541462d01d88b587542d30000290346303000028408209f00412f03064af10b828c5a03b916d0ea85a6000052069c60400005080c013e008261061895e2180518b4077e2dd,
0x47642d71d88b5875c2d51d50b4cf762ce0001c7c5602d101005cc4101710b885d423816f105120c1f647f0a2123450606c00181ac5a217b16601bc5960000bb01c06f437d1bf0e2071638f0bc0c000401710bc85bc2f01750ba05cc2e64920a692381f848003905ec5980000bb0df471638f0bc01ac5a200005080d013e008,
0x435605f123873cf762ce0001c7c6022ff13e8024ea62a50bc0c004e62ea1c700707140141c4806c6fe01a1be004c6f60191bb810c0e2018263001c984016260807496e00a25a001096600625780b01482f80bb8a8c4f62a4153803855200f155804055a0110d70c1035605f0d68bf048e1cf3c38b287862df1df8b747782dc,
0x45f02ad0088aac0202a90078a9c01c2b10091e1c5947531828ea85a67bb167000035e27c184813cea630500009246100173a98c1400014518380c4ea630500000ec59e2cf1098c0c0005341830268e3e3010001d4c60a1cd38f8c040002131818338e3e301000043c6040cd38f8c0400000716880485602d10d70c1035a2fc,
0x40580a417c0ab40222ab0080aa401e2a70070ac402427c184801c5a27531828ea85a67bb1670f0c5be3ae16a8ec45ac3b216b8ef05b83bf16e9e1c5943ac16a000035e06d191850848c10718500140061a900286848561eb20b036400e2d10000c4864e0080848bfc2ac27a17f85e02ae1ad0ee89cc5d437702192bc0580a4,
0x48a626e0a08180aac2300a28c1cea63050000d3828413e09d00dc4862fd002800c26200509680245fa42706e905006e1ab15d0abc3b431102a11f41ee37902212c402a17618005e401238a00a130802c38900d930403a37f00d12dc01437c00992d000837b00c92cc00c07100c0e380384c60038d0c07a57f02d0ddc0864af,
0x461a027121818048207a0a0000827a2fd09d8bf84923083a98c1428a3070878c0800023e122041821014209f091861800b0868b102162c20878c08e3e301000041821014212304f45fa0a109e000889626b0a081e8a9c0eb120009c4862fd0a28c1cea63051248c2000034e1a308f848814209f091827403718585a8278002,
0x468834611f0c506921421238c40352002002801425a00903610ac3d441401b904c064007168800061c310193841c61e026108874c41e1d21068744416106086002c21630d0848bfc0120ef20a8be442630338f8c0421e3020000c406243161938c5420c30e00280144c60030d1906821641906d801c5a200018b0c5401010b,
0x410644704100ec59e0001a10d2869213f17e8120078107223827c2800021220c3047e2f409d8bf827a2fd3a98c1428a3070878c08000342083042028424609f0bc800414104204fc22413d05084ec14044c09c114c1e644b09a91241e403800080f45e424307700dc16a241076154c326551076851460e03b167800062c34e,
0x4f762ce1d70b547622d61d90b5c7782dc1df8b74f0e2ca00006bc0da24701b8c986240020a0845027a0a109d82808ae27122584d48920f20a28c1c0003521a20d1828413e01c8c4401824601380f409024504e090c0f824104d911c3dc23f17a1d4c60a249184000061c3420a18c3000203913600dc0e003d024113822244d,
0x45ac3b216b8ef05b83bf16e9e1c5943aa1699d4c60a3ac16a0ed85b20000d781b448e31418984ac6b613e2cb0704ac623924981982ec3000bc80244f83091c500509840161c4806c98201d1bf806896e00a1be004c9680041bd8064966006038806071c01c263001c1482f81568044556010154803c54e00e15880487862df,
0x411c58107c0de40884b100a8d1c11e5830a288fc5e81431860d0c07a57f02d0c3c05c47b0388ddc0864af01605d860017900489f061238a00a130802c38900d930403a37f00d12dc01437c00992d000837b00c92cc00c07100c0e380384c600382905f02ad0088aac0202a90078a9c01c2b10090f0c5be7bb1670eb85aa3b1,
0x455a011155804055200f15380385620121098c0c00e2d138f8c0421e3021e18b7cf762ce1d70b547622d61d90b5c7782dc1df8b74f0e2ca1d50b4c7582d400006bc0da03709f841862811209f0c448a60f30000d4869c3441a30508072310023161036e3491881204070317043120c1f634f048962c29238304412ec09c345,
0x482a2f918881508fa0f71bc811096201518981948fe14418b82189060fb0a18c3061e02e23d81c462803824006dcb0a0461a48bf469619b2c389f468603d2bf81686ee04325780b02ec3000bc80244f83091c500509840161c4806c98201d1bf806896e00a1be004c9680041bd8064966006038806071c01c263001c1482f8,
0x400837b00c92cc00c07100c0e380384c600382905f02ad0088aac0202a90078a9c01c2b10090f0c5be7bb1670eb85aa3b116b0ec85ae3bc16e0efc5ba7871650ea85a63ac16a000035e06d01b84fc5fa026108889441e22428e0988004005002868441a2a9105854882c0d9084002c21a2c50858c3448e31200483bc64e30e,
0x47622d61d90b5c7782dc1df8b74f0e2ca1d50b4c0762cf00006bc0da03c1930b486242461850c9c61e10618a0c885a435709d116c3f02731750c440a847d07b8de40884b100a850c61834301e95fc0b430f01711ec0e237702192bc05817618005e401227c1848e280284c200b0e240364c100e8dfc0344b70050df00264b4,
0x498201d1bf806896e00a1be004c968004038806071c01c263001c68e08f2c185146f6019259801868a08e2c083e06f2044258805469e0912c5852470608825d81386a619d2c786f470e18525f81d41482f81568044556010154803c54e00e15880484f83093a98c1428a3071dd0b6cf762ce1db0b647582d41d70b547862df,
0x4f762ce1db0b647582d41d70b547862df1d88b587642d71de0b7077e2dd3c38b287542d300006bc0da03c175041c48830b0a0000827a0e209d85ac8bc0961ad04acb2c1c11238c4892606611f8bd027e2fd01b00040723100a18c3068603d2bf816861e02e23d81c46ee04325780b02ec3000bc8024714014261005871201b,
0x495e02c0bb0c002f20091c500509840161c4806c98201d1bf806896e00a1be004c968004038806071c01c263001c68e08f2c185146f6019259801868a08e2c083e06f2044258805469e0912c5852470608825d81386a619d2c786f470e18525f81d41482f81568044556010154803c54e00e15880484f830901d8b3c7742db,
0x401e2a70070ac40241451839d4c60a3c316f9eec59c3ae16a8ec45ac3b216b8ef05b83bf16e9e1c5943ac16a0ea85a60000d781b45a42f20848bfc48e31300483bc62a30e20a8be420e30f1930b4827e2fd01b000462205423e83dc62606523f851062e08624183ec0723100a18c3068603d2bf816861e02e23d81c46ee043,
0x45ac0000d7850807a2ea17d050413e13f041111809003c175050c61823f17a0d1411c34301e8c3c05c58107c15fc0b447b0388ddc0864af0160de40884b100a85d860017900489f061238a00a130802c38900d930403a37f00d12dc01437c00992d000837b00c92cc00c07100c0e380384c600382905f02ad0088aac0202a9,
0x4f0e2ca00006bc0722471898bc800414107004fc22613d08804ec21e45b13a91544e044d0d78d2008c58407d0df00264b40020d4025458c13f8e1043c4bc1480d581245920a581a800606d16901c403038a00a130802c0a417c0ab40222ab0080aa401e2a70070ac402427c184851460e3bf16e9eec59c06f1658ee45b43b1,
0x435e14209d84185f408f2c1850c68c13623f0194a9c1900bb0c002f200913e0c24714014261005871201b26080746fe01a25b80286f801325a00106f6019259801871c01c263001c0d40030368b480e20180520be055a011155804055200f15380385620123dd8b380de2cb1e18b7c75c2d51d88b587642d71de0b7077e2dd,
0x414037902212c402a06a00181b45a417618005e401227c1848e280284c200b0e240364c100e8dfc0344b70050df00264b40020dec0324b300301c403038e00e131800e0a417c0ab40222ab0080aa401e2a70070ac402410f1810f0c5be7bb1670eb85aa3b116b0ec85ae3bc16e0efc5ba78716501bc5963ac16a00ec59e000,
0x402427c18480f45d400716880ec59e3bf16e9eec59c06f1658f0c5be3ae16a8ec45ac3b216b8ef05b87871650eb05a80000d785082762fd0cd8d2836058713e154845c4820430c5861c31317909185fc31401c12000e4326033124829a31102a11f436c5800470d101e403800080dc27445b08a8d581245920a580f45d4448,
0x45f431102a11f436c5800470d101e403800080dc27445b08a912014037902212c402a31401c12000e432207212381f817618005e401238900d930403a37f00d12dc01437c00992d000837b00c92cc00c38e00e131800e356049164829606a00181b45a407100c0e280284c200b02905f02ad0088aac0202a90078a9c01c2b1,
0x498201d1bf806896e00a1be004c9680041bd8064966006038806071c01c263001c1482f81568044556010154803c54e00e15880484923080038b447862df3dd8b3875c2d51d88b587642d71de0b7077e2dd3c38b280de2cb1da0b600001af11f09000723120838be800a003098802434a005096909c1ba41806d105006e106,
0x460671f180843c6040001890c6820c00808400145b002712188bc48e23512288d0aaa26d2ae89cc69a24d1aa8940b1227e2c88a08908209246082c63026519009a400800500184c401212e21383748481e820e079482e15e1c0887497228f191039091c0fc035000c0da2d20bb0c002f200913e0c24714014261005871201b,
0x40344b70050df00264b40020dec0324b300301c403038e00e131800e0a417c0ab40222ab0080aa401e2a70070ac402410f181001c5a23c316f9eec59c3ae16a8ec45ac3b216b8ef05b83bf16e9e1c59406f165800035e31218d04180102fe01308443a620b083043001610b0f3083c44e20d110907c4cc523133946c4c0213,
0x401e2a70070ac402410f18100ec59e7531828f0c5be7bb1670eb85aa3b116b0ec85ae3bc16e0efc5ba7871650f245c406f1658ed85b20000d780f027a2d800584341b810b06d906034600200280145b010917f8c500704800390c980cc4920a681a800606d16905d860017900489f061238a00a130802c38900d930403a37f,
0x411e34e0798d1826a03800080dc12c2410ea08fc0ee45f07111482d444a0508e0c1104bb0270d682565961438cb023c4980a701a800606d1690e502484cc0a885d860017900489f061238a00a130802c38900d930403a37f00d12dc01437c00992d000837b00c92cc00c07100c0e380384c600382905f02ad0088aac0202a9,
0x44923083a98c147862df3dd8b3875c2d51d88b587642d71de0b7077e2dd3c38b287922e20378b2c76c2d900006bc078141185002c21210e086878c21615f21886b082c12e0878c0800032d18904180122ff005842421c10b0af84343ce4310d6105825c41e13400205fc10717d0c6c234313032921c29047f0a19628122582,
0x406e070122841c48606012081e847e079226821070608825d81386900462c203e865811e24c05380d40030368b4872812426605442ec3000bc80244f83091c500509840161c4806c98201d1bf806896e00a1be004c9680041bd8064966006038806071c01c263001c1482f81568044556010154803c54e00e15880480762cf,
0x400837b00c92cc00c07100c0e380384c600382905f02ad0088aac0202a90078a9c01c2b1009092461003b1679d4c60a1451838f0c5be7bb1670eb85aa3b116b0ec85ae3bc16e0efc5ba7871650f245c406f1658ed85b20000d785086160911a709bcb161482ab08c490c11a18d0bf80122ff0838be86262f201c000448c027,
0x4234246013921c290245092962812255009c0d381e603800080dc0e02430ea89041aa23f03c114822444d04184f800414118504f45b013b17e80f45d438304412ec09c34802316101f432c08f126029c06a00181b45a439409213302a217618005e401227c1848e280284c200b0e240364c100e8dfc0344b70050df00264b4,
0x4b080fa24001c80d40030368b482ec3000bc80244f83091c700707140141c4806c6fe01a1be004c6f6019038806098c007261005898201d25b802896800425980181482f81d70b547622d61d90b5c7782dc1df8b747862df3c38b280de2cb1248c20ea63050000a985502aa1580ab035e2d817f00245fe10717d0c4c5e431b,
0x427a0e209f820c2820840a28c1c000142226917c5e430e0838c3c62e21b18985f461e219188886800031525712c09644b619386ac5d42b83c38b2835e2d20000ac85b02d8158804855a011155804055200f1538038f762ce00006bc5a400c123009c07a1af122827048607c120826c47e07b22607bc28430b1a40118628038,
0x40ce1ac18206ac5f04c600392fc0ea4b700512cc00c4b100a92bc0580a400002840805b80068df028c48004284fc10645f17900ec59e1af1690f0c5be3ba16d8ec85ae3ae16a8eb05a83aa169828c5a03b116b0ac85b00000bb81ac0781422c2913413c3151750ba864c21f0000c5495c4b025912d898e1ab17c05ac274002,
0x45f42b112e00e00025b912e80dc16a37d03915441da48101c0c545d409f02616dc05414300616101203ae16a828c5a03b116b06bc5a403b1678ac85b075318280002ee24713e81ac0783492268de85fa034050000096802205287747622d60518b4000034904f0ac035a2fa00080dc12c0391888d681123530520d1c10e345,
0x48f402b002815c6ec01e1968228656123194848864a12118e8610b642e626680d4996105264840c98a07625e810421e3020038b4442630338f8c04a683061590b607922e21e38b8478a2e01e08b787722da00005dc0d61ab0508ba811e5830a18d1826c47e032953832031205192c80e80a000002940084b508f86a86081ad,
0x441e1891068620a301a000200140122e6001897882a2f90878c08e3e3011098c0c00e2d10000c4c62231718f84185fc00b086843421610b084836484613020d869882e1a20878c0800031318b8c7c20c009173002c21a10c0858560212108083835884012f004001400609528b81a44200261078b9441a2e41058b8c61c0e3,
0x415020d0539458164004002882c1a8009036800c07441401b904c06410617f0c781ce3160730c401ca30e02a92f80ba4b602692c005e4ae00402780000a1175029400c4b20be884c6060071689c7c6023ba16d8ec85ae3ac16a0ea85a60a31680eb85aa0000bb81ac6261ab173002c21a1060858740212152105009842218a,
0x428247a0158df401a3860960df812637801f0dd803c5b901d970829e5ba07f96d00b85b200f82780000a500302840684b204392d00441ac18206ac5cc3460948c482e458205d11f8172584048001c5a22b216c0ec45ac3ba16d8ec85ae3ac16a0ea85a60a31680eb85aa1af16900002ee27d0358d246f62ff01308440d220f,
0x413e04c2268bf4b6e02a1bd8bfcb080900a1803035e2d21e18b7c7742db1db0b647642d71d70b547582d41d50b4c1462d01d88b585642d801d8b3cea630500005dc48e27d03580f06923000028014348009036800c07441806d105006e41301904185fc3150428c782ee3160ba8c402e030e071920428c48a0de120837047c,
0x4b8414f2dd03fcb6c04c2da0170b6401f1098c0c00e2d138f8c045642d81dd0b6c7642d71d70b547582d41d50b4c000177035827c5fa3101a9829069e1201a2819c68e0870d60c103562f8263001c97e07525d813896e00a259801896201525780b01480000508100b7000d1be051890008518a03b4aa013801c000406e070,
0x42843431a380dc61001e1bb825cb640fe2bf866095e0281590b607542d300009f40d61ad0508d085fe02610881a441e0a8106829ca2c0b200200144160d400481b400603a20a00dc8260320830bf863c17718b05d462417218805c061c0e324506f09041b823f02e48f814123d00ac70c12c1bf024c6f402a1bc00f86ec01e,
0x42ee06b0d58c340000a500202845fe4b5022828c5a03b116b00004fa06b04f0d206841ad185800828209f09f820827a08109d820028a307000050888e30a00105041c013f08984f422013b087916c27645507a113426e14518380002843481a80d5807230900104f41021410b404fc2ce13b0b3111826444a135051460e000,
0x4000037099029400834218592d408a4471850d24600143006027c5fa1ac18206ac61a3bf16e8ee45b403b167828c5a03b116b1d4c60a1af16900002ee24713e81ac0782e617c0c5023e4c600392dc0144b400212c402a4af01612cc1460a40000c4c5cc0a1175027c5fa3c316f8ec85ae3b116b0eb05a83aa169828c5a0000,
0x47862df0518b40f762ce0d78b4800017711f090048e27d0358c001265ba0e18dfc3724b7034161c4982b216c0ec85ae00013e81ac35a0a11a50ba45d237801f0d140ce5b40e10d841164cd01a8e5433e5d10e38ac85b03ac16a0f245c40000d6828468659c1968dd89602ea1848d5c04635101c930c0604bd02080e00020a0,
0x46942e90838c3c62205022481246880212580ba86ee02b23d838c61e0df196028864c05318a05a42840022ce82b08c80b822f012c28208409f820c88e0f11b0822c6b603c22602dc6842ff26680d498e05e1a48be8140000158810827a03609d809414a06201e0b983583040d58c3413e2fd1590b6075c2d50a28c1c7922e2,
0x400609528b81a44200261078b9441a2e41058b8c21e3020038b4442630338f8c040003141950ca06480041878bfc16e03c00611342d2753182800048e34818a050c5fa00303883600da07313d89289000850378b2c0001770350df0b0831517300a8b6c0741bd82e89660292c184a468e04a225014462430e18b814889e03f,
0x45642d81e48b8878e2e11e28b807822de1d88b5800017713e81a835a0a1171802c21a1ed08587b021210e21882d00040050048b8c00a0570878c08a683060038b440003141960c3820c2e400584242b810d06e042c1b641203610601e010f181000062830e08300245c600b086837021615808484208300f00838358010005,
0x44801ad1a4050868603817280140060b400481b08600de20980c820c2e41878bfc00a0571928838652210195884865a2132488a1892a28924b8a2c93228d036000c0e20bc24080e062a2e62c2811872a19f1c982c47220b01c682506fa00d1a48088ba21c72e78a48b9a2912e48714b7204025a80d000e2d129a0c180de2cb,
0x45e22b216c0ee45b400013e86b469014204f80e40da3110238e285085c706096484a24c20118ac85b03bf16e80004fa1ad04f81b46ae2f100105042d013f0b3851460e0000a104e827844b173000828208409f81848980b709e80d827602501e00044862f1052801096a04501b84c888e30a0a28c1c0762cf1d88b5800023e,
0x40de2cb00005dc47c24012389f435a314188800c0e205b0368c448f402e18702a4a9405801c0b946ec01e1a100a0b6401f257002013c0002238c2814a0040a18bf496a0450508b8c0d63000378b2c5642d81d50b4c1462d01d88b5800017711f090048e27d0d68c506902f10358e105005c105f963049c4bc01c8d40612357,
0x45aa3ac16a000048e1ad01c82945e231001c000428600c1a9829069e1201a3821c68a06701e818897e07525d8138966006258805414800004f80ecb7000d1be051c0d800303883604f624901b82d49680222c202406902f12a883b41422e30358c000762cf3a98c147742db1db0b6475c2d51d60b501462d01d88b585642d8,
0x40b607000181b428e57e01e8df401a37600f0d080505b901d96c803e4ae00402780000a517892d00445840480d200b20a117181bc5962b216c0ec45ac3aa169828c5a00000bb891c4fa06a0d69544072310188050c0183530520d3c2403470438d140ce03d03112fc0ea4bb02712cc00c4b100a9d4c60a3ba16d8ed85b23ae,
0x4b6401f257002090008501c8c40aa006a18a0c440d63003a98c147622d61590b600de2cb1d90b5c75c2d51d60b507542d300005dc47c24012389f435a09f18a02bc71c2882e58718b2c25226300f05642d81e18b7c00027d0d6827c0da35b18984a061e02e13d03608f605b00005dc6ee57f0388c4825030f01709e81b047b,
0x460003b1679d4c60a3c316f8ec45ac0a316800002ee23e120091c4fa1ad1890c3820e30f193014c8bc04b1ad8c4c61e0df18b8148626051188814088e0f122780fc89604a224812407800c0a10b9469202225a80ecb7000d1be01cc0d80030388c48afc03d1a501a068c0291a200846ec01e1a100a096c04d25900cc96002f,
0x45962b216c0ec45ac3aa169828c5a00000bb81a835631517c0be062811f263001c96e00a25a0010966006258805495e02c1e18b7c7642d71d88b5875c2d51d60b507542d300006ac14a2e317911300e045e04b00d80021430060d6811234802280f40c44c600392d00080a4000027c62803918815400d431418882845c606b,
0x4622005002869001206d00180e88300da20a00dc8260320830bf863c0e718b03986240a3188039497c05d25b013496403325800bc00e2d11dd0b6c7642d71d70b547582d400006ac62830f04f8c4000607102d81b40e647a0170df401a37600f0c380aa5b901d96c803e4ae00402780000a101a12d030448004282945c606f,
0x414000004f802095e0551878c4462a2f80528b8c3543040d68c480d63000d78b487542d30518b407922e229a0c1800e2d100008f848017712389f45fe0570020bfc65a08a195848c652122192848499a035265841499210326281d814000004f8c4014a2e329a0c187922e21e38b8478a2e01e08b781462d000006ac62830f,
0x40fa27503f09e413a2b216c0ec45ac3aa169828c5a01af1691e1c59427f16680002ee23e120091c148314188000014204004f8020b7000d25781546f80bc1878c4490203818a8be014a2e30358c341462d01d88b587542d31590b6000017703886ac60000500182d001206c21803788260320830b9000a057196822899a035,
0x498c03c2e502bc6b404b1c703f48be05324981983583040d58c007862df1590b6035e2d200005dc0e209f0a180f464c31202c152c152038172911c61430f017050c5fa47b02d8d2404437600f0d080504b501d96c803e4ae00402780000a102016e001a37c05e12040701ac18206ac60007004f09e805a27d17f89dc0fe273,
0x4b6c04c2da0170b6401f03802784f402d13e8bfc4ee07f13981f44ea07e13c82744861911228494aa006a0a28c1c0762cf1590b607642d71d70b547582d41d50b4cf0e2ca13f8b3400017711f090048e3151a1827c62431201e0030ea630500005dc48e07104f8c98286315187041c61e00018a8c3862031218b0c9c6281c6,
0x40525b70150d1c09437b07c91280a247e03286b06081ab1800eb85aa2b216c06bc5a40000bb81c414214301e8c4c62a0020a0842427e06109e80d827602501e00040720582238c282863151938c5006e06e2a582a462e086189819462205418780b89061ba23f83e48fa14223d816c6fc0931bd00a86f003e1bb0078b740ff,
0x460007004f09e805a27d17f89dc0fe27303e89d40fc27904e95400d43141880eb05a82b216c1d4c60a3c316f828c5a01af1691e1c59427f1669eec59c0000bb88f84802470520d0c62e1c325b81a0b760931a580fc6fe1ba22701489040860d60c103563001d90b5c5642d80d78b48000177038828428603d18b8c580e84b3,
0x460e03b1678ac85b03aa1698f0c5be3c116f0efc5ba0a31681eec59c1af1691e1c59427f16680002ee23e120091c1483120e112c40425b501f0d140923790a111200a047c02a0c4062831718b0c4c62a30f06f911c1e232603300f001849207e85085ca38f05780e40b25cb0a80d245f40a0000027c6242b102106b06081ab,
0x40cc3241068c881c847b02d92481fa4900e0123837e37600f0e3c15e35b01e0e3412835902b0e2c08e35701180e40b25b207f172c2a04c702f172438a4c503b171c2004c30180d245f40a0000027c0104af0140d0c62e5500350c506202b102106b06081ab18001c013c27a01689f45fe27703f89cc0fa27503f09e413a145,
0x407a062263001c9680040520c483583040d58c000e009e13d00b44fa2ff13981f44ea07e13b81fc4f209d01d8b3cea63051e18b7c7622d60d78b48f0e2ca13f8b3400017711f090048e30c00104fc2d813b07085041c013d08b117c36a45d09e116c36803600080f4090447185050c61856211d158032c55e0938c3c05c326,
0x41d82b10211d4c60a3c116f028c5a07bb167000035a23e120829013c2f8002800c16800903610c01bc41301904185c800502b8cb41144cd01a828000009f00412bc0aa30f1888c545f00a517181ac61a3aa169828c5a03c917114d060c00716880002ee1ab17f8bc889807022f025806c0010a180306b40891a401140722f1,
0x45ba7531828ea85a61af16900002ee2f709f00d800235a04480e45e203d031131800e0a417a958c32e24018609185f81ac18206ac5fe03b1678f0c5be1af16900002ee23e1780bc00722f71a100a095c00804f0be07542d33a98c1400023e0d689041482f517a8d105f63431780d640ac03902c93140ec34917d0280000550,
0x499a03525a80d000e2d129a0c187922e21d88b580001ab0508bbc00009f01782840604b1010930804635617b0d145de0391798d085e80a31680eb05a83bf16e9d4c60a00005208fc35a2f0000027c05e0a101812c40424c20118d145de35617b029405803917992b82f434217a08f85e01ac18206ac5fe0a31680eb05a83bf,
0x41ca30e02a92f80ba4b602692c80664b001792b801009e00002845de1aa18206b45e013a001050c0f614103c84fc0f013d03b952c1d271f180884c6067531828ee85b63b216b8eb85aa3ac16a0ea85a60a316806bc5a4145183800014823f17200140060b400481b08600de20980c820c2e4002815c61e311196822862a182,
0x482e15e20a00dc8260320830bf863c0e718b03986240a3188039461c05525f017496c04d25900cc96002f257002013c0000508bbc42630338f8c0400e2d11dd0b6c7642d71d70b547582d41d50b4c1462d000002903562ee06a082804c00903688445dc20f15f083457a41401b84185fc2470550c781ce3160730c48146310,
0x45e60200ba84742e611b0bc881c2e21190b7846091e14c24485289020730bb8bdc2f62cc0000d246f83841c501b45e002610881a441e0a8106829ca2c0b2105835000800500180e88260321098c0ce3e3010038b4400030f08380205de02610688984222231078888a3c26428d09844160d4002001401206d00180e88361e4,
0x405e1ac18206ac5dc78716509fc59a17717b81bc5962b216c0f1c5c23c51700f045bc3bf16e8ee45b43b116b00ec59e1af1690eb05a83bc16e0ed85b23ae16a8ea85a6000052027c62055f2b384ec5e80200ba84702e61760bc881491a1be24386ec8fe0f90b884282de0d70bb8bdc2f62cc0000d1c6f63831c489c84e8071,
0x42025c7060970417e5b901d932814c4c805293100ac4c201192f00724b40110d784f435c09f8d6027a35607a8d401e834809b80e000203d01291802da45c07091503e644c08788fc5c837600f16c803e37801f16d00b834601492c806637a01516d809838205696f817c3880571710180037037953431a24617e0d100424b0,
0x406c4490b180dc0de03b16780004803452a604f45f000101c84cc07a109224859406e06f01d8b3c00034512215302822f600489f005a17817689ec48a27905585d40c858007b15f812e47a01581a800617317601c45e627717589d45d027317381b45e03930588e4416038d04a0e2c08e3850358df401a5cf08217342045c9,
0x45ec13b17a159847c54d0c6957824e32a0d58c440da3220d380205de42f0b1109c1ba41401b89045ea23f1720d100424b0017890c118245046952815424617e06b06081ab1771d4c60a14518386bc5a43ac16a000014809f187841c5fc00101c84cc07a061224859006e06f01d8b3c000345121153027e2fb00080e426603d,
0x45ec009077800061e4142090c405e82f408587780001062098be004c211034883c15020d053882c44051605914644be004002800c074213181801c5a20001878c4001041217b002c21a1df084857021e302000041821441317a03c488c0df01e0030ea6305000091c68630f0a18bbc57603c006050800413f17d84f45f0141,
0x44fe2cd0bb8bdc0de2cb1590b6078e2e11e08b7877e2dd1dc8b687622d61e28b807782dc1db0b6475c2d51d60b507542d300006b413e142189159427403917d80040721ae01e809489616601d8b3c00023e1a380d8a9c13b17a0098416187108862841e1891068620a2c0b228c06806202f41098c0c00030f20a104800a2f6,
0x4b8e0c12e082fcb7203b2650298988056261008c97803925a00887220b01af05006b013d1ab04ec6a00f41a404dcb9a10223105b88b81f922d04588a81f422604409900a509e0b986b827822506b86ec01e2d9007c6f003e2da017068c02925900cc6f402a2db01307040ad2df02f87100ae2e20300a9e18f1230bf0f0e2ca,
0x46081ab177002000a00517b10545f200301d104c5f010717f051460e03b167801c5a21af1690eb85aa3aa169800014809f18784245cc00913e00b42f02ed13d89204f20ab0ba8190b040ba2bf025c8f402b035000c2e62ec0388bcc4ee2eb13a8ba04e62e70368bc07260b11c682507160471c281ac6fa00d2e78410b92101,
0x476c2d91d60b500000a404f8c3c21a13a17d800828210909f818427a0360a28c1c000240121091028413a01e8bd000414108484fc0c213d01b00f000203917d84ec5e856411e153c31e3280d50c4c34442d0b090581b224117a88fc5c8243046091411a54a05500dc61014317789185f834201412b801034601492c80661ac,
0x468c02925900ccaa006a18a03c08320dc2ac08c863812f2108430ab619518f84c084410d004001400a2f620a8be400603a2098be020e2fe1230bf03583040d58bb8f0e2ca13f8b342ee2f70378b2c5642d81e38b8478a2e01e08b7877e2dd1d88b587722da0a28c1c0762cf0d78b4800e2d11d70b547542d31de0b707742db,
0x48c41fe23007f08b81fa22d0380b7203b2e082fc28000225a008897803909f87dc27a1f61a401646a013922b06c807000101e8bd04822f511f8b906ec01e2d9007c6f003e2da01706f402a2db01307040ad2df02f86a40e825f017470c12c2e1053c7100ae2e2030048608c1228234a940aa01b8c202862ef1a100a095c008,
0x45aa3aa1698ee85b6000052027c61e10d17f80244f802d0bc0bb44f624f13c82ac2ea0642c70a04afc09723d00ac0d40030b98bb00e22f313b8bac4ea2e81398b9c0da2f01c982c47220b01c682507160472e78410b9a1022e48404b8e0c126502989900a526201589840231af05006b813f1ac04f46ac13b1be803470a06b,
0x414809f1878c000020390d880f404a44f0f800ec59e00011f0d2c06c55209d8bec0020390d900f404a4570fa84e85f655b0ca8c7c26042208688fc5c835207412f80ba037184050c5de24617e0d080504ae0040d180524b201986b06081ab177002000a00517b10545f200301d104c5f010717f00ec59e00716886bc5a43ae,
0x403e37801f16d00b834601492c806637a01516d809834a03412d809a1ac18206ac5dc37e04996e81fe38205696f817c388057171018078716509fc59a17717b81bc5962b216c0f1c5c23c51700ee45b43bf16e8ec45ac3c116f051460e03b167843c6040071688ef05b83b616c8ec85ae1af1690eb85aa3ac16a0ea85a6000,
0x41ea34802c8d604ec44e0d880e000203d17a04ec5f65600cb157824e5530c995400d43240d40c8834e3170d30c501e04290b0109c3d241a08590641b610a00584345fe109173002000a00517b000c074037184104c5f014317790545f210717f091411a243046152815424617e09045ea23f1720d080504ae0040dd803c5b2,
0x4156175032161837257e04b91e805606a00185cc5d807117989dc5d627517409cc5ce06d1780e4c1623910580e140d65cf08217342045c105f932814c4c805292f007235e0a00d7027e35007a0e2c08e37d0068e341284620fe91803f6454089971c1825b901d972420213e00113080464b401113100ac1410f904f43e2356,
0x43b22770aa89d42a82730a989fc59a78716500000e017917000244f802d0bc0bb44f612813c82ac4ee24113a89004e623f038816c2ea0640b9845cafc09723d00acf0e2ca13f8b342ee2f70000ddc61c06b16f016088e30a01c000428600c01b81b80762cf3a98c140002471a195280782d100489f005a17817689ec496279,
0x409234401092c005e313028912c09434601492c8066317029113c07e03c168952c15234201412b801024617e0d280d04b60268ac85b03b116b01bc5963b216b8ea85a63ae16a8eb05a80000d6827c61c1430380b3404017516485cc59017116385bc58c75318285ec59817717b800028617813e0b2805a27d00489ec2ac279,
0x4b6805c257002048c2fc1208bd43583040d58bb847e2e40bb8bdc2f62cc0a28c1c5642d81de0b707742db1db0b647642d71d70b547582d41d50b4c35e2d2000029013e2de0068df028e5b901d96101204b40110d205fa315187041c61e326029917809635b18989f059417917001b000606b16f0dd803c5b200f8c440a0449,
0x41ae17717b85ec5980000bc09c84e827613c01c459a0200ba84702de2000b985d82e21710bc8af091a1be23e850890e1bb23f83e40e02cd0a100082760250a0845027e11122b86cc89e03f09e80d80782d12a582a461e3001c402b86a40e81c102b46940681bd00a86f003e1a100a0b880c025f0174b7c0be25b0134b6c04c,
0x48fe2021be8034b7204018a0bf46922fa1588108b3a0ac193014c8bc04b1ad80f098e05e19602888c80b801e003048c2fc1b0822c99a035050000013e2de0d60c103562ee1d70b545642d80378b2c35e2d21e48b881462d03a98c147862df3dd8b387622d6000029028627d03811e82de2d101005d43b61730ac85c421416f,
0x43583040d58bb85642d81d70b540de2cb0bb8bdc2f62cc3dd8b3835e2d21dc8b681462d01df8b747922e23a98c147862df1d88b580000a40bc050c2e417416a014462431422581286220501a300a489204925901d062e0521a20084b6e02a22780fc9602ea1878bbc6f60b91a50ba46ee02b1a10c2c0d400303681cc900118,
0x46ee02b1a10c2c0d400303681cc9001190b800802de2d123d8bb46fa00d2dc81006282fd2ce82b064c05322f012c6b603c26381786580a223202e007800c1230bf06c208b26680d40e22cd13c8678b260921ab808c98603013b8670b1a12a1a880e497a04105000004ea19a1398664b0a04613e0b286922fa04f8b78562042,
0x46580a223202e007800c1230bf06c208b26680d414000004f8b783583040d58bb875c2d51590b600de2cb0d78b487922e20518b40ea63051e18b7cf762ce1df8b740000a40a189f40e017516880a86f60ba2db01d0b0612925980a468e04a2250144624314188814089204918b814868802122780fc9602ea1878bbc6942e9,
0x41462d01e18b7c77e2dd1dc8b68f762ce00002902f014316b814462431422581286220501a300a489204925901d062e0521a20084b6e02a22780fc9602ea1878bbc6f60b91a50ba46ee02b1a10c2c0d4003036853091c11d23f88108f60641c5811cb8e10018a0bf46922fa1588108b3a0ac193014c8bc04b1ad80f098e05e,
0x40e22cd13c86784ee19c13a86684e6199196028864c0532ce82b0b260922c684a8b0a04623202e08bc04b13e0b286282fd01e003048c2fc1a48be85620421a880e497a0411c281acb821c41ab808c9860301ad80f098e05e1b0822c99a035050000013e2de0d60c103562ee1d70b545642d80378b2cea63050d78b487922e2,
0x42f62cc1590b6077e2dd1d88b580000a10bc05c80da2cd00181b429406b015922023647b08b81bc5960001c20ddc0e0173165014462431422581286220501a300a489204925901d062e0521a20084b6e02a22780fc9602ea1878bbc6f60b91a50ba46ee02b1a10c2c0d4003036852891011b23f880c8f61170b90b502ea2d1,
0x413e2de0bb8bdc2f62cc1590b607542d31e18b7c1462d01df8b7435e2d21dc8b687622d63dd8b380000a40bc0b285da17503211e805606a00181b459a1731650e140d65c10e205dc5ee06f1658ac85b03b916d00001421781bb81c05a20200ba84742e21190b7846091e14c24081cc6fa00d2dc81007160472e384002ee2f7,
0x45bc2b10211eec59c0a31680ec45ac2b216c00001481ad16580802e21790b785e02ea1740b985cc9240fd24706fc9000bc0380b446ec01e2d903f895e0281a18b940723090a18b5c4822f511f8b906922fa15881086fa00d2dc81006a203925e81046ae02326180c03583040d58bb87160472e3840071e0af2e58540140000,
0x459a0a416506b059c00001c8b440c40a416506b059c00001e8b405f81ac167000048c2cd18206bc5a41ab16680003582ce17182905940000d58b3400e3c316f82905940002630b300083b116b029059400025a0b2c5961ac18206ac5dc1af16900001482ca05e120440c07017005e059437d00696e408034917d028000009f,
0x8bc82862cc2260b2c8bc2ce0000b280e034816500d859a0002260b2c12c0361668d6859600022f0b3800203916880ec59e03d168000006c2cd006091859a75318280f45a00000a18b301124c616606b059c0001ad0b2c08a4b416586b059c0001a40b285e2246]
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
    (rowVec 5 2) (rowVec 5 10) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 1) (rowVec 6 3) (by decide) (by decide)
    (rowVec 5 3) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 36) (rowVec 7 38) (by decide) (by decide)
    (rowVec 6 3) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [2, 3], Gate.mk GateOp.or [5, 6], Gate.mk GateOp.and [4, 8], Gate.mk GateOp.or [7, 9], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.or [0, 11], Gate.mk GateOp.and [10, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97099__k8

theorem PEqualNP.Outside.V_meta_97099__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237256839688846783898275763551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685492237256839688846783898275763551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97099__k8.upper, PEqualNP.Outside.V_meta_97099__k8.lower_0⟩
