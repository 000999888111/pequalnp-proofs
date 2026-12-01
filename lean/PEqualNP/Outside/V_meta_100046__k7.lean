import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100046__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340193773355789712966962805838150893568 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18068441705010429952 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4206886912 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (64192 : ℕ).testBit (tableIndex x)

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
0x4000000000000000000000003f81fa000000000000000000000001f800007d80001f407d05300000000f900003e0000000000000000007c00000001ee0f605280000f60a407a83d0000000051800000000000000001e60f2000000000000000000001e20a207800ec0000a1026828007400600a00600220020040004008005,
0x405801c015814000000000000a80fc0af08380000000000000000000000000041800003d0828410206000000000000010200002b800000000002b409e101080000000000000000001580ab00000000000000000138000000000000000000000000f000000007f82a81520a8053800000000000000000000000000000000000,
0x407c00008984481740b900000000000800000000000111000000000000000c8144000000000044000000008780741700b705b01fc16a0000000000000000000000000010e00004341680b30860000000000000042c000000000000000000000002c821400000000000000000848000000000000000000010800000001620b0,
0x400000000000000000000000000000000000000000000000000fc000000000000000000008b800000001208b030017e115000000000001e00002f8000000000000000000000002040000000000000000114000000001c0bd000000017800000000000480000000000000000000000000002d00000001760000000000000000,
0x4000041000000000000000000000000000000100000000061000000011f000047800011d02900000000000000000000000000047000008300000002360000000304000000000000000000000000002340000000000000000000046400008208c0000000000000000000000000000000000000000000000000000000004a000,
0x4258000095800000012a000000000000000000000000000000000252000000000025000000000000000000000000000000029800000000000000000001270000000000000000000024c125092048c0000000000000000000000000000000000000000001220000000000000000000000012100004800000000000210186000,
0x400002600000000000000000000000000000000000000000000000000c600004c82620000000000000000000000000000000000000000000000000260000000000000000000000000000000000314000000000000025e087097015010c00000000000000850000000000000000000000000000000000000000968310000000,
0x400000000004f0276000000006800000000004e80000000000000000000000000000000000000000001390100000000138000000026e00002a80000000000000000000000000007c000000000000026c000000000008600000000000000000000000000042000000000000000004d400000000a800000000000004d02660c7,
0x4000000000000019a0890a20330088000000000000002f0170000000000000000019600000000000000000000000000000000050c194000064850828214009f800000013e000000000000000000000000000440000000000000000000000000004f40000000000000000000000032000000000000000000000000000000009,
0x40000d500000001a8000000000000014b0a50000292000000000011c08d0000520000000022851c0000000000230000000000000000000000000001a6000000000000000000000c01a400004580000001460688514000000000000000000004503400000000000000000000000000019e0000000000000000000000019c000,
0x40001520478544000000000000000000000001600000000000000000000000015c08c000000000000003102b00002a0000000000029e000000000000014e0000000000000000000029a0000000000000000000000000000000000000000000000000000000000000000000000005301ac00000000000000000000000000000,
0x400015a04985640000000000000000000000000000000000000002b00000ab800000005a000000012400006e8370122021000036c00000004800c800000006d00000000000000000000000000000000000000000000000d9000036008e000000000000015606b8554000000000055000000000001640000000a98000000000,
0x40000000000000050036070000000000006f800000016006f0178000000000000000000001a817400000000000000b8000000008c090034000000000002702d80000660220af80000000000000000000000000000000000000000000000000af05741280000ae056c000000000000000000000000000000000000000000000,
0x400000000000002ca00000000000000970000000000000032000000000000000000000000b2000000000000000002c60630b100000000e200000000c4000000000002001b000000000000001480e00c20000000000000000000000000000000002581c2000000018000000000000dc026000000000000016102f8254000000,
0x400016c000000000016b0000000000000000026400000000000001cc000000000000016a000000000006e04c000000006d00005a400000000000001ca00000001b02d000000000000000e400000000d60e300000000d404903481a00ce16700000000000000000000000000033000000016600000000000650000000000000,
0x40000eb0c1060430017f03c027413817e03b81d82fa0ea0be05ec000000000000000017a04d82681d207502581d01d017900005e00e61770018000000176039039c09417500000000e21740b985c8000000038005c00e01600000000de17100005c000000000005bc00000000000002dc000000000000016d0000000000000,
0x400018d000000000000000000000000000000000000000000000000000000000000000000c6027c00000000003bc0000ee04f01e8000000000000000000000000001da07901c81300000000000000000000000000001e0ec0c58628312000006803001600a00000003101870c3000030a184000060c0000000000000000000,
0x43200000000000000000000000000000000000000000000000000000000000000000018f0c700000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x432201009a82d82660ed098827425e0791c300980d800003480a00ce03622f04e48b61370fe001427207210085dc26e0020ff85d859409716783942760491018398bbe070035816857e04825f019897606712d00b400c06e2bd01c497a068146015407006f26081b496a06a25981a497206c25b81ac0005ad0fb07e03f4190,
0x40d24b903612dc0d60002d687d832001009982d426209d09781e470c02603600000ce00f034809c26a18723084ec8ac1350fd064027207209b800858e0e416802602760492ef81c00d605a15f812097c06625d819c4b402d00301b8af407125e81a051805501c01bc98206d25a81a896606925c81b096e06b00016b43ec1f8,
0x40e457a03880e00de4b703592e40d84b303492d40d44c10368000b5a19100804c40fc12f03c8e1804c06c000019c01e06901a04d430c1330c2118427445209a07e032213903904dc0042c30718b4013013b024977c0e006b02d0afc0904be03312ec0ce25a01680180dc57a03892f40d028c02a80e00de4c103692d40d44b3,
0x432800025f06542ea5ad0c88000bbe1940b996b43220000e7864c2e45ad0c8800020e1920b896b432200001c864004c38705a01b000012e008019c06c06901104d430a1330c184c430445b09b114018c1f60c804ec0925df03801ac0b42ca04b8b041c42bf02412f80cc4bb033896805a4bd03404dc0040060370a300aa139,
0x432a00016806881ca4be0ca800059e1a10b492f832a000166068012e4be0ca800059419f0b412f832a00016486781c84be0ca800058e19d0b392f832a00016286701c64be0ca800058619b07112f832a00016086680904be0ca800057e199073177c32800010186600925df0ca00002761970ba177c32800003586582e05df,
0x41a600600009704dc57a003099c3261aa00b866424a197092065424619309100003344080d4800420a0fe08182a42020a807f829c1fa0a6083864800025a1aa86542de4be0ca80005b81a80b712f832a00016d069c2da4be0ca80005b01a60b612f832a00016b06942d64be0ca80005a81a40b512f832a000169868c1304be,
0x41a8008002000c11a00504483441343fd0418fc80a20d300300004c426e2bd001832426d0ca065c35800706683dc196038199051c010004001823400a0cd068826419e04a1fe83087dc082069801800025e13515e800c19213686543560d419b83e8010004065001c00602f002832c1a20e806781cc19a1781fb83047d80c0,
0x4010004002811000602f0cb814432a0821fd01007ee03f1f984707de11b00009904d4006069099c3241990d5801c1a207a06783b019a07806580e065808a004001000a04400180bc7f40401fb80fc3300170cb86b032a1ab069801833601600009784c426413509b8af400613386484da1ad003833c1f60cd03c032c070336,
0x4af419213606604e61b0002000c1aa00903c0cec1fa00000309cc32800406686bc0080030a2002407032c07980004c80060c90fd40080cb0d7001c19a0a506580e0668149004001000614b00283341a209906781288061211f702081a60060000978af40060c909b04e61950d6001c1a207a06783b019a07806580e065808a,
0x40360ff0150d940623570228d9812203600180d41201070c900e43200001470a7007429f13610b835c00301a824006e15d21782188700c501c86400002a813b80e853e26c0e686b005c00803a0c8c0980ce003833435e0cb0d700141120d104d0fd023c3f2028865802e1950d6001c05a0d3003066c02c00012d09784c4264,
0x489e0322d6864439e193083864807219016b069459419f15f86645a61a3167868459219e163867458619b160866800006910084dc55025a13b8a7c8b41b2000840c052105082840409c0ff02683f40763650188d841b035d02c0d640ae357022841c3240001470a4052829c14c099c06e1b1000840c0520fd01d841415e101,
0x438e08521706b839a1ac152021c8cc0961cf80904e61b00cc86ac4da1ad0c986a84cc00d14c84e072405f14780508a202214881048a603414a80788ae02714e80648be02812e806071204712f81fc71605c13180b071e035132808c72205e135807472e03713780f873606200380b41a60062bd80080760301aa865451a025,
0x4072190160866858619b163867459e1a100001a440213715409684ee29f0d8000420a10d08180a420204e07f81341fa03b1b885706ca0311ae81606b20571ab811420e1920000a3852029414e0aa04ee0370d601dc394013081000438a12f07e842420a0af080806c1fe02a21a05646d80921b3008006800301b86c4392053,
0x42fc1cf0c996b432200001d04143620ea0e6004c2080010e4814c38e085080806c1fe02a0e5830c38a12b08180f01fa10221702406cc020214035c6c004614c007c8b41b201a000c06e1ac14e80648be02814a80788ae02714881048a603414780508a202201d80c06aa195146809489e0322d6864439e193083864857e199,
0x412635f0aa040c13810103b10e026042609484143621070c916b432200014b0aa00740350e486d01540fc0008d6c2a010304d84040ea0ff074908824e1050d8841c3245ad0c8800052403a01a871c36600108185f420217c07f85ec1fa17a08286c420e1922d6864400003a0e286c80261cd075072c3021c90c0071c2fe1c5,
0x420e1920e7864c5a01a201c86402761972d6864459e1a116d069c0d619615f866458e19d161866c58219a169868c59219e162867000046a1c304e036c00108082cc1fe10707e813c6e20931b485586ce0db08181dc870131218031085c12d08286c420e1922d686440002a015400e806a29e0e586d40020ff05903f415a371,
0x48c200814f86c006800301b86b00760301aa86544ec11712d8070552142150831c53a01914b815052a01e1498108522041147805051a02509b004040004b22780c88a202222980d08aa15f22b809c8b216022f80a08c61621d1059425e10f1c4811c2621101c581702660ba1c780d426a0bd1cb80dc0d000003680980ce064,
0x400029814f041006e1b0002880401c1ff07584e036c1f7063114404406800001b404c1f909f87ec2801fd0a0819c0c82030cc177c3282c10cd01ac32c2bf0cc8b6834e0002350e1835800107e813c20610c08082cc1fe0b21b3836c6e209321704b88700c50e6004c3961b50e486d038e1b30e286c820a1b11360044730061,
0x434e06b0cb0afc33200023506c000210305484041500ff05383f414c3540a700d00060370d8041436229f08b0a6422603b0c58a3021c3930700e641c206c00001a40423860d6019c0c81070c900e43202d00d10b6834e06b0cb0afc3322ca0cf80008d41390d9800420602b07e813c20210407f840c6ce0dc1b0836020e192,
0x432c2d00d10b0433400009c11447301a909f11a83600000fb86a000e0d1050033c0980cd04f832c07232206500080080050a6902035219b00b034c00c0070a609e423200904f15ec004277040896816e13600804e43663a50b30e8c0ca06c00001a404213505b04cc16a13103f04bc1683860d6019c0c813b0cb8b703502da,
0x424c41d0a78a3404a25a05b913c2bc2680400e5012a0070440974030389019914002828e0228d580760d300315ec0042bf0cc8b043342cc0d0000040210407e80dc0ce1371c386b01901fe07709dc10213600804cc1da13104e8e8c0ca06c000019c03413508a84bc2281f909907ec26606901111a836013b0cb8b6834e06b,
0x4132193074034000e0cd0da034c00c19b00b00004c057a13980181940ce00406bc19c0040d786541ce32807900004c057a13980180100cd0da00100060d1002810c01202e197829064803a19180e400e08800009704ce25a06586cc00800904580140860030650cc00f632401d0c8c0720ca003834431e0cf0c683343181cd,
0x48a001414b035852408e147011406c00301a856c6e210b1af02b46b40aa1ab00ec5500c9100012c276197160866858a19c16486785ac1a5165067c0d6196168068807219023506c0b5a19100004e020803a07e86d400e0d103d03341e832c045002035e0d300300004c02642bd09cc00c0ca06706d002e1990bc865c134195,
0x407436609b81b065a1cd1ff8014358004001823000a0d000480b866a07c196028c64604c06706d01961b312d807070e1ac00382204e402413300344d80112bd80084ca02313080f44ba01809b004026a0bc09782ec7120331c681747220941cf018c72401203300000da0e109982fc2620be1cc06a40d202222c01508a8042,
0x46580a3192828440004b1b380a800e0150cd8058af6002036816c712050168068859e1a1035865859419f1608668b5a19100004e020803a07f84dc4b80cf0d9800c06e15501a808052e05414f00208b2094230003c0cc000034818884c12a1c8008c73403e13203404dc0d301c864059219e16806880d6196169868c000201,
0x400e0152bd80080da05b1c4814007219016b069458619b035865859419f160866800020101d03fc26e25c004032c3521ae14f002053a01923001848be02814780500d000022886a40ce01221782187320111c980344da08c13380bc00400400286b07fc1201fb80fc3300170cb81d00120cc0e6063832a04a0c981cc66a07c,
0x40062730d780dc0ae26101e8a4408238d06e914c0683580268db416200700a95ec0042d60d280e43202c50ce0b0c33600010080e81fe13706700201940690d6000c06a09201b815c54808714881048cc09622980d00d0000033804873e0241c980344e60d51338344004004002810c6760fc197829064803a1ac01346da0b1,
0x44c01af01a80804e402414f002073c063230003c0cc00003486b01961a91ad02ac6ce02a0038054af6002036816c712050162867007219016b06945a01a2035865858219a00008040740ff09b897019c0080db005c32e0830ca830833203f0c983047f808d1fb00bc00019a13389b40061b4043919812c2a50490e7c048034,
0x45a01a2166068059419f00004dc0120ce03386b000006704a81a40423950400e18038269045896805c33003d8c8c0720ca00383441e00cd0778c901980080db033c36606d02d8e240a0200025834c00c57b00101ac32c2cc0d00afc3322c10cd16b432200009c04100740ff09b897035204222a817452408e1c600f406c003,
0x41ec323026033834006d04f0afc3322ca0cf81ac32c00009b8024358007068828019a09f06580e464402e12d807070e02103400000ce1ac0698018af6002036827857e1990358658000137004833834000706883e419607b06683d466a14a198822c65e0d213600444d0080133003473001a1ca02547240120698018af6002,
0x42a603a0d9841c32400009c0a6453e25c14e04dc5281040db800c06e03101a81186c80291b080f020400108086801fe1a907e86d4072190083864800013709c0a6453e25c14e0a5020803a0d9800c06a02001b81606ce01b1ae01380721900000a7c52803a080868000006700901a40423930068e18038267069096805c32e,
0x473001a22d00d872401210000140cc0000ff80303f20090fd80283fa00b003805464a0a119502887da11a1fb80fc7f40400cc005c32e07400486b032a04a0c981cc3360162bd800858e19d1678684bbe194168068859419f0fb86a0406198035865800013706781a00d81b300084040fa10305603fc2000fd07f8d901b435c,
0x459419f167868459219e163867458219a15f8664bbe19410186603ee1a800004dc19e1b906409dc1021fe0770e8c0ca46a0d80b6834e00009b81b437005901d06c46cc0b008206dc52a01e14e80648ae0df22f818071c02c1cb00744c40cf13501104ba143002001000602f14f00204d801114c007c4cc00d09c80388c000f,
0x400a0cf01d80c06aa19514e80644d601d132808c52a01e13180b04ba01814680944b601c22f80a072e0371c881788ae0271c780d471204722780c870e02103406cc3300170cb81d032a04a0c981cc66a07c195028800e01506980183360162bd80080121ac09c80384000050ff80303f600a0fc80243fa00b03686e05a01a2,
0x43342d30d18b3c3422c90cf0b1c33a2c30cd800026e06914f06a835a1930d5001c02a0002bd09704bc26213209a84dc26d13386cc08c36101e00d000610200080dc1b810100d84143620390c8041c32400001d03f81f829e14c8d9c35600814f86dc8c006114c007c73201122d017c4da08c1c9803400400408286c44ce1ab,
0x403c457013899404639102f09ac03a39701b89bc07c39b03103fc36c25d00c0e2408e0090d6033c3721c50d903f436a1050d880ec06028d012913c0643550ca896c03838701084e401c20000287fc0181fb00507e40121fd00581b43701cf0c980e43205ad0c8841c3242ca0cf8b403445df0ca080c3301f70d40afc3322c1,
0x4b5a191165067c20e192169868c59e1a1164867858e19d161866c58219a15f8664bbe19410186603ee1a800004dc0d21ab00987342581cb06190a01ae03400180dc0b01c903b071c0ea35c02704000021030158d9c35629800f91680be393006899c36626c0088e600c246100415ec00425f03f8e2c0b82630160e3c06a295,
0x41fa1b50e286c820a1b107f86d80760301aa86544de03e14e80644d601d132808c52a01e13180b04be07f14780504ba01814680944b601c1cd81888be0281cb80dc72205e22b809c71e0351c581708a20221c4811c89e0321c38084af600200486b027200e10000143fe00c0fd80283f20090fe802c0da1b806786e439e193,
0x4666146069801819e1b906580e864a0430c983007da0cb00200100061b4136004473001a133003472401203300000d21ab03686e033601600486b000e0152bd800859419f03586585a01a200004dc4b826a0ca86b885e08613686cc39801313300343960770e4827038e09b1c9017c20400122d807c2021a014c86dc53c1aa,
0x43361070c9177c3282030cc07dc3502d00d101ac32c00009b8a700761aa02c80e836236605809b002239800d0a7801046000781980000690d5880000a1ff00601b43701fb00507e40121fd005977c3282030cc07dc3502d00d101ac32c00009b84143360830cb005c7f81480ca839c66a0a5066001c33204006883e07f6044,
0x401c20000287fc0181fb00507e40121fd00581b43701cf0c996b43220390c8041c3245df0ca080c3301f70d401ac32c2cf0d08b143382d60d28b2833e2d00d1000026e25c1b306b400210301584040fa0ff05703f420c36702c8d901b429e004118001e06600001a435620000287fc01806d0dc07ec0141f900487f4016105,
0x42a21c903b071c0ea0360018400002035010040c05629e004118001e29302111540ba38c01e898035e0cb01d0c94086004002000c36826c0088e600342660068e4802419b00b033c37200700a802435857b00109c804839e03187143640fd0da83fc35203b0d50a7403245f0300e5803a26a0ca81980000690d58414336139,
0x40d21ab10000143fe00c03686e03f600a0fc80243fa00b082866c59e1a12ef86504061980fb86a05a01a2035865859419f00004dc4b81a900180dc0620350a90d9005235d056040800210100d8d9835a0ff0d483f436a03b0d50a5036e1070c900e432000014c84e020829f09b8a704b81ae009872c1081cd09410b411e423,
0x435620000287fc01806d0dc07ec0141f900487f40161c50d900ec3541cf0c980e43205ad0c8977c3282030cc07dc35006b0cb0b043342d00d1000026e29c07f86b400603701880d408c3640148d840780390c8000053229c01d040c32a1ae14e80648be0601cb00744d419509c803853001f22d00d853c008230003c0cc000,
0x40cc00003486ac4000050ff80300da1b80fd80283f20090fe802c39e19301c8640b5a1910838648bbe19410186603ee1a8035865858219a168068859419f00004dc5381ae00987340a41cb04207240a641f02b10b411e42e04880d8006035010071c1d23670150a780104600078a3c0284510198e2003025c0d48198000069,
0x439e1930838648bbe19410186603ee1a8035865858219a165067c5a01a2167868400013701d03f806e3660ca804c39a0520e5821083e056216823c06c00301a80803920760e381d46ce01b08000041fe1ad08186541fa1b50e286c80761aa09c803853001f22d00d853c008230003c20a19b14780508a20331c400604b81a9,
0x453c008230003c3320401fd81104d601d1cb81808bc01914e06b800800400186d04d80111cc00684cc00d1c9004833601600486b000e0152bd800838a1b207e86d420a19b09c803839a05220f815851e01422880cc71001803300000d21ab10000143fe00c03686e03f600a0fc80243fa00b12e06a45a61a3164867858e19d,
0x401606d0dc073c3265ad0c8841c3245df0ca080c3301f70d401ac32c2c10cd000026e03a07f00dc33c11f1ff834c3280170c984744de03e0cb81447ea1451cd85847e6089132808c8c40c713180b0722094150055c71e0df22c01508600c422b007852c0d60e5004c5281a01af04043920530e38214200001217024420602b,
0x401c20000287fc0181fb00507e40121fd00581b43701070c900e43205df0ca080c3301f70d40b2833e06b0cb000026e03a07f064c0261cb03b87241381c704d840800210100d8d9832a1cd029107c0ac28f00a114406638800c097035206600001a43561c50d903f436a1050cd84e401c20000287fc0181fb00507e40121fd,
0x43340f119483381941af06786e44e40241cf018c00800400186d04d80111cc00684cc00d1c900480cc00003486ac0da1b80cd80580121ac0038054af6002165067c0d619616806885ac1a500004dc4c0195000840c07810103e8d8008c36406c80d00060370cf0a6003e45a01b01980000690d58a7035c0fd0da8414336139,
0x43701fd00587ec0141f9004841c3242d80d30b503482d00d101ac32c1f70d4080c3305df0ca000026e19000180d41b20370470d9415c35a05583f832629c0d70a4c08445502e8e3007a2600ca81980000690d5880000a1ff00601b43701fb00507e40121fd00580e43205df0ca080c3301f70d401ac32c2c50ce000026e03a,
0x4bbe194162867000038c034864c19246a0d8080032400015406441d61fe00287f43141fb0c487e4310138025977c3281f70d4080c3305ad0c8800040019200083fc21010301583f409e1010850dac2b036f0ad0d9c0b203a0cd04143362a609e8a8827829e00411a02c84640b1918001e06600001a435620000287fc01806d,
0x471819500004d43301111c606540001330c980402660bf09a82f073001a1c900480cc000034864c27200e03683782620b909782e027619709b86405a01a2165067c0d61962ef8650400192162867000038c0ca804026a0bd09982e872e0371c780d425e0b809882e427200e036837827619709b864059e1a11638674400192,
0x40001310c901e43ee1a8036064800012f0cb01945b41a703606480003a30ca809857e19903606480003860ca00000d219a03586580ce19500001b032400e09c00402620be036838025e0bb1cc00687240122ef865040019209d865c26e190099864c26a198165067c5a01a2000019c32a0dd162867071819500001a4334112,
0x108c0aa03223a30ca84e03280000c8004026a198099864c26e190098864827619709786580001380ca01f870c194]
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
    (rowVec 5 6) (rowVec 5 22) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 6) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨4, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 38) (rowVec 6 54) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 22) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 112) (rowVec 7 113) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 54) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 1], Gate.mk GateOp.or [2, 4], Gate.mk GateOp.and [4, 7], Gate.mk GateOp.or [3, 9], Gate.mk GateOp.and [8, 10], Gate.mk GateOp.and [5, 11], Gate.mk GateOp.and [6, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100046__k7

theorem PEqualNP.Outside.V_meta_100046__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340193773355789712966962805838150893568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340193773355789712966962805838150893568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100046__k7.upper, PEqualNP.Outside.V_meta_100046__k7.lower_0⟩
