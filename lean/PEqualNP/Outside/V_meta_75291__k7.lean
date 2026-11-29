import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75291__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (18368774315436592320 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (3907578024 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (59560 : ℕ).testBit (tableIndex x)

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
0x40000001630b14000000000073058800016180003962c20a908c4000000000000013e0001180b0400022f0000000000000000000000022e02b86140000000c202dc580000000072845a1c900003d811a12307a800057e22c07a054400022b15f04880422bd15e072038e121115023003400f00a804c0140100020020004005,
0x42ac0000000b4c5a40000000000000000000000047800016880005a02cf0c4049830e2ce00008ec59a1d30aa817c474000000000059808e0c30b2c0001d216502e40440b806c800000000011c84942a8238000000046e1d111b08d41b000000008d02a60f807b84900002c911988c83a00000e7873839a0470000b200002c7,
0x40501290ad00000000000c785640001d603880000002de0ea818425018e07d863409000016e89183180600ac03e81401270000b700001d40c583e4314000122800048824312100800000000000b6c0002da000000000000012086244802d900008fc00015716c00005ae000000000047c2d60478b5400000000008f45a8000,
0x400024d00009305d615c1258ba85d200000000001fc2e806d8b9c17a000000000000024a00003f4000000173000000000000009243b22e517200000002e300000000000001710000000000000000025400000001281b40000000b840002e00ad82f01f8072000000000000016f8760490049000000000024700002ec1741d7,
0x40002510030bcc022193025800000000000002880522500c90000000000179000000000005080585e203800000000000000c88000000064039857417e1da03182480c4091000093c0000dd00000005e000000000005de0001770240000000000037000000000000000000001768bb0000000000000049c0000c802f8000000,
0x400012e0130bec0620000000000000000000000000005800003fc5f4000000000000000000002945f200017c00005ee000000000000000000000005ec0001298000000000000000000012d00d8bd40600000000948000000000024c00012c009065805e1950af83782bc00000002900460000958bd000019400000000000a3,
0x400000000004002c430600000003be3050b08c100002561818c083bc0000ee87703b625500002500000001808c005fe00000000000000000b000005fc00e000009c000000000013400000000000005fa00012a0000000000000000000000002600001c2000000000000000000003800002fc02c80001be0000000000000000,
0x43c60000000c506260000000598624000000000062200003a09682ca1640f109640003101878c3861a00000000000001e1000000000025800000001501e0000000000030c12b8c2c00000005380002c600000006600000001850000612000000000000000000000000000001840298180000000065c00012f000000060e065,
0x400000018e800000000000000003360000f587a8000000000097863800018d8000000000072000033400018d00000001e90000c6400000000000004ba000000000000031800009700000000000000000000071896c62e19918b00000001e8081879c00031500003880ec1e60b404083ca1e4000059c0ea1010980000000000,
0x4000000027842418a1f319402582d432700007c80f419d09a85a464c134000000012a1f10620000000108131898800026101501e41d013307387c064a000099041c20c3240000000262323000013820a19c191000000032108200000f00e607289801860c203b830400032000007bc3dc25f18f80003da03f0000c780001ec,
0x41d41f9000014408005001c800021802b000042c00000000005b00000001988000000000000000000000007480003f000019809a400000000000002d632f19707dc00032d13400001521f609b8cb02140000fa800000026700007d00001360000cac4cc00019500004ca000132000065200000000000000000000000000000,
0x40582750d1000000000013a0cfc67c00000007f806433d0fe8cf000000019d84e46740000338000672000000000000033819b80000001a100e8cd821a00013989c834000000000000742710cf80000000001380cd44de33400001484dc333000000000000000000004da00003309b027033200009ac3f826a0fd87e800019e,
0x400000010100000000000000d240000000000000274000000000000000000000000000000000d2021c00010080000000001a3800000000001d8d184f23450000000000000000000000027800000000000000000000000000000000040027700000000003440ff8d0c68434100000004ec00000000000000000000d00000000,
0x40003540b8081c00028000000000001100d38d4c2de00000001f04fe000000000018e16e0b689f80002061a904f034c27d0d288146a21a409d80006a034f13e081000027b13d00b400034e000000007800c029800069a00006302a8000000087800000034c0000000000000000000069607b000080c00034a00000000001a3,
0x46be000000000000000010581046bc00000000000000000000a246ba000000000000007e1ae0d6c00000010500000000001ad00006b22881ac0a1c6ae00000002ac3502860000a1400000000000004120eb1420000000283104000000035600000000000000000000000000000000000000000000005040001aa81f40b4281,
0x40000001b6000000036b0d800000000ee0a006bc51c28d0d70da80001731b486b451813f0768da035800000001fc1903670000a2c15a21100004f86cc1ab1b280cc07a00010800006c820f1070d8c0001721b106a800000010686a451400010600000d03611b0025c00000000003b000000000000001580000b8800000013d,
0x428805c06480000000000000a54362000000050c6f40000890de400037802d81086ee0000000dd8000000000000000000014a000000011110988480003750bb00000000000000a4c6e82921b98a446e400000005082ea1410000dc4000370000000052017414780000000001b780000000000000db80000001b68000000000,
0x40000000000a7471029c00006d053600000000000000000000000000387000000000006a01f03bc70c0000bc0e140000cc10c085c70805d04200000000001c1820c1961461c10a6828a216000026453211300000dc0d23811c000005300980410a5c6fe1b31bf032800021501a010c2ee37d0d90df010237b0570200428296,
0x419e0af06700000000000120e5800006c04308700000000a4000000000015006d472a21b0000e5072600010d0e4872200002a821472000000000000000000000e3c71c000000000000014708c045c0000000bc8e340000001c60a7c00011614f0e2c7140001c481500d61150000000000000000000019a11410c8000000000,
0x400000000000000000001cc0a8c544000000000016400000006dc43c000000000000000000000000000000000e5c542000058800000009c0bd01b400000002300000001b6000000000004500f0000160000000046c234119000000005c0000000340000000000009402e00004d800000004410e85240000000000268000000,
0x4000000000000074c3a500000000003a41d18e880000000000e84740000000000073e2a61cf0e7473839b0438000000000000000000014b15285280000000bd800000000006900700000000000a90000000000000073400000000000002201cc86e0000000068800000021f000000000011e02f000023a00000002d02380b3,
0x4016001078000c76800900680500000000038ecc0003b200000000000001d88000000000000000076000000000000003af0000000000000000000075c00000000000003ad00000000000000000eb000000000000000003ab00000000000000000ea8000000000000075200000000000000000000ea000000000000000003a7,
0x43782250bf089079c2231e68f305662221e58ac87943c9000000000000000000007902211588f1c78c1bb1e28ac055e3c41570ab41a60f20be8000000000000000023e2ac1558aa87862a915402741e20351e106e87820881e0007c54e3bf05a81b83723be1de85f00323bc1dd8ee80000001dc8ee076e3b6000000076a018,
0x40001c20c0835824009e06a800056e14c079822c0e006f00000007ba0001ee0ad800000015a87043803db15a0228000000000000000000000000001120d41ed0f647b03d71eb000044e00000000000003d500000000000000000f507a63d20000f447a00001e78000000000000000000000000006fc06c1800df05fc44c1bd,
0x400000000000000000001f185380000000000000000000000000000000000000000000000000000000000000000057214d0000000000000000000000000000000000000000000000000000000000000000005b000000000000000000000000000f880003e10000f800003df000000057000000001584523de0c108a0386000,
0x400000000000000000000000000000000000035c00000000000000000000000fac0003ea1f48ae800000000000007d000000000007ce3e61f280007c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x43062bb0000000000000000000000000000000007e000000000000000000000000000000000000000000000000000000000a8071838a000000000000000000000007de3ee0000000000000000000000000000000000000000000000000000000000038814f000000000000000000000003ed1f600000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x47e20001d68fd854a6281f880007563f51dd9eec7e000015a8fd07747bb1f800003623f31dc9eec7e00000518fc87647bb1f80000c503f11cd988873430e00598947380060030d086c06271ce9c7803003a1d98dd86f46291529d482f606e1da0ea872a7861de028877061b1cf187474061f1d1188474662b1d28000f763f0,
0x47e20001e3100c75e6281f880007884021d718a07e20001e1900475a6281f880007804001d618a07e20001df8ffc7566281f8800077a3fe1d518a07e20001dd8ff47526281f880007703fc1d418a07e20001db8fec74e6281f880007683fa1d318a07e20001d98fe47486281f880007603f81d098a07e20001d78fdc73e628,
0x403c71e00c1d482f62a71f886c47e63ab1fa828c7e43b41fd0ebc7ee7bb1f80000f0e2a9202808c95e090052000c34401404f83441420ce0d48f4434e3cf0d28f38b9e1a22da09b035e1b90d6821c35601e38f0060ea417b1d58fd41463f20d88fcc78c4031d68fd8f763f00001e1c54e3f11d898a07e20001e41010760628,
0x480e0140d3824434a09d0d1835095c023052000c14211a04f80903523d32dd0cdcb7219f0d786e435a0870d58078e3c0183a905ec54e3f115490143623f31d58fd41463f21d98fe47603f83dd8fc000078715590180281a5030868c1a84ae011829000609f02202840861a91e9069c7a05bd09c16d84dc1af0dc86b410e1ab,
0x48103b73c3901c00027f2030ed8f0e40700005ec80a3b53c3901c00006f1f880503520620d3847c34a09d0d1835095c023052000c1421b604f8090b841fe2dc89c455822915590185524051538fc455e3bf0d580785623c00d6821ce3c0181598f0435e1b93a905ec3623f31d58fd41463f21dd8ff47603f815a8fd0000787,
0x47e80120ba855c2e60f90b8827c2de12623d016c0d40070368a7cb383f40bb81b42f23be38f00602f64050378fc40003770380e50ea640904589e40a027701f89d409e27301c09f454c27b05a1c7803027f2030000ea659c1fa08a45620d31578f6455a3d81558f5c5523d61538f5435c3da15a8fd0f763f03c3901c0002b2,
0x42162a708483c0a2e254003804c21e00c0001c7861e311002082c81800e1088c3c41e30e1068c3441630c0000848a6840b04589f437c27b01a89cc18027503b09dc18227906109fc80c78720380000e057f0bc902837c27c04585e002427b05a05dc0da78720389fc80c17b20280000e016e0b805c82e827213a09d84f071f,
0x40e03791bd8dfc70e3942ce903c01e10b0e4841c37e1090e0106c6a4008002000c18a10d155945c3b6007009843c01800038f0c3c62e004105083041e40e00784241e61070df905c4f8008002000c18a10d155042c5505170ed001c02610f0060000e3c30f189801041420d20689ec828020004001020c00f001831421a2a9,
0x4a2e1dc108003841e40e106903441640c00282aca6840b196837063c24818b075c624158188049c61c05f0bb00482f240a109802021e00c003804ce3e3f413c83084ee0c113a81d84e60c00ba855c2e60f90b8827c2de12624c8e509141b32410a648fc1b223e06c4afc14323d016c0d40070368a7c2f64050378fc4000377,
0x40da11224589209000ba18f8a0862816d21108bc8320f5086003c20e1bf08487002162b403881546fa0a225a80b470c0a425f02c41480881058774a322551068580a361de1078190a3e3060378fc4f763f015910207763fd1d80fe00001af08708442ee009205003c21a22f08386fc2121c00858ad084628200400100060c5,
0x413e06f1f880006ee0701be05c482600703684480d605b24005648f61260378fc40003770380df02de41204589f437c27b01a89fc80c78720380000e027213a09d84f0179208803c2161c7084871820e120209014821a11e002001001240a001831461c05f003804c21e00c28b87700001af38f08448f6177208001c0d61b3,
0x421e00c29a102c4260080378fc4f763f015910207804001da0fe87603f81e410107763fd1d98fe475e3f71d68fd82f640500006bc6ee71e108905800e06d14f01ac0b64900ad91ec2ae06f1f880006ee0701c605d482a00703688580d605b24203ec8f60f90378fc40003770380e002e641400381b422406b02d920025047b,
0x464a24b24c86d092229e036001c0d605b08684788f64100049028a5830b0bb00482f241113980e04ea04f13b80fc4f20502ce903c6f00a025802646f40a125902686fc0a325b02bc70c0a425f02c472a09326682182de4120b8904c6fa0a225a80b42e64141c082489720450ba90540e20551c6837c98a0d0052022000e013,
0x401c00901d883455020b153904c38e2130040000e3c210187042c82e00400185c001203b21808c48261c6003804c00a0ab29a102c4260080001c7861c32c08490400080030b800240764300e7904c2400070098014156534205884c01000038f0c38658107205003c21623208488c420e1cf21885c00040040028d6465a0dc,
0x462841a28e0c14a2e1da003804c0de3f10000ddc0e037b1be05dce3c41220c802041420d20d8010006351002881400000620c8020a3a31420d001c0d61b10368e408fa12724b0bb462227b1950d7882802021781180de3f100001c06f23920bb841c012419007083c55620d155082c5522130040000e3c210086906078420e,
0x441c00e106906c41603400490648300f4209848000e01329a102c4260080378fc40003770380de46f637c1c90e502ee71e108041c838007035816c0da1b423d817c9300dc18782a465817020984808601cf0378fc40003770380e502ee535083800c83440d0028148624158187017c8fc1b223d016c0d400703684489000ba,
0x43580140d586003520d50d3847c34a09d0d1835096a02d0d88fcc7603f800006b854c2a81550ab055c5b905290648322110ee000042451720d803c21a2bb085871c2121c6000041821c41320d003841e1db1068768416254000084842051720c801c0d605b03686d08f605f24c037061e05219602ac0080040019068a2e1db,
0x47ea0002d985dc0e206a1570dec6f238b1c18e5083c00f083808021a1ca08588b42120f320a80b084e1a720f816482e13a18881806460fd18d84a462618e23e8df491e38a2438e188fe380038001c0da1b424c03706580ab0878030a6840b10980200de3f10001c786f237b1c18e2c728177035001483a10c1580704692250,
0x43fa31405c973c4045bd0fe120042a2b00e08d7c5fa34d0958df43401ac00a16e48321ab0c006a41aa1a708f869413a1a306a06bc0aa4cb0a492e408a0a4001800800809f0a5001483a5d10870a9c3f22a90fd0aac4d22ad0fd82840d6007009884c01071f036802444e2b220406c47e63c62018ed07f40a31f90f208083ab,
0x45644080d88fcc77e3ff1db8fec75e3f71d68fd81463f21e410107563f50000ddc2ee071205003c21a2c808588c88621700010010212410083902800a0ab003804c21e00c29a102c4260080001c7801030e196107c01c20b0f0083425c532105148021e32a0478c602b421107f883c2c24961c9121070851c09d8e4c694381,
0x4b683321c50d147042742e309e0b7c1a115807046ac2fa1a70bd068c24f1a20bc03580140d586003520d50d3847c34a09d0d1835035e05526104709740b02590268960099052000c13e14a2e8843872a14724c037065841f15789a861e18b035816c8f637b004889c54e1f915487e855626915687ec14206b2d90194e3e06d,
0x49860b225d81b097001d25a005835e08804f000c00e01308780304260080d88fcc75a3f61e3100c77e3ff1db8fec7683fa1d80fe0f763f015910201463f20001c780100a018906b0b6a5c72df829083c00f08381182120b608683d421608c21701008381a620c069400010e18a8c6465600320809c06f641e2db06786f026d,
0x40da42100a06bc1421ab0c006a41aa1a708f869413a1a306a12c81341b11f98ebc7ee0001530aa05542ac1570de83580a5210003841e0a510882984161dd1068580a4607c29582a8a3227928d868c008004001904065402619180c063602f18c00b862801018880dc3540140d1813034a0dd0d4864834e04a258833499401b,
0x47683fa1d80fe07563f53dd8fc05644080518fc800071e00280202105b32dd96fcb96343052108c8222790bf89dc37a2750bf09cc44a78720380000e017921100482f241113b841c2e6048139840c2de04713c84244ea1f40ba83682e20bc2c382089060ca2c080cc8fa0422c9814c91e06a0bd901400038a1bc05d86fc070,
0x4848034083003c41400e0868b144220a710682fc41e064085872485635b29781f4a4607c28f81ec83627e193838063602f18b84a83540140d1813034a0dd0d4864834e04a0d681c898e1b725d81b096e118265006c97001d25a005895e21b0d7822013c003087803042600805081ac3623f31e1900476e3fb1d98fe478c403,
0x406000038f001461c1082611300356426046042801e41813e843423c51d07f884084a10701010540583140738c4433610f00600240764131a60000e3c0051870420b0a58013d905c01e10b20b843483010f0060000e3c30e0840418420425007842c82e10d0e5084414c4270d394ac15410f0060000e3c005187042020c322,
0x415c00503e12c002a31b0710d1035055707691201ae46300f8f188060a31f90eb47ec00000310b848e00829184ec35a0a41a700e485200909d8f782822ae09f8ab027a0f10a28028ea60180001c7820e20f0a1091847e42800c891c63e2450f7090c3da24112f08fc63c0001240cb4ad042704f10941d41062120c841fc323,
0x480e17b2028000ea424709d8dd84f817413a90b000e07121501ac06c1790bf961426427804581bc7e278720389fc80c0001910e286fa27c0ba09e80d827613a09c88560120bb8b9c2de06e0b881bc2e608a2470e242f64050000c887141740bc09d04ec27203890a822235e006959c07c4ca00d8cac08009e00180080080a1,
0x471a2a61540aa81402ae217018c35c419257008c14800304f8110b7a0311c0832c6ee0ad24281c48f609f0b800482e602715689c49000982dc06807563f50518fc87683fa15910202f640500005d00da57e2c216202ec1780b70a985502aa0500ab86fa42d04001c056247b04f85c002416f15c85e42fc1770be85cc442787,
0x47763fd3c3901c00024709d89f02e806d13c90bc26e5b31358d082b82b00e08ddc15a1ac00a06bc1be1a903111ec1f21ab0c0069c23e1a504e868c1a84c506812b80461720090290006171094027c04848108916e403837d2168ac88101b11f98f008003ab1fa85ec80a0a31f90ec07f00000ba01b4afc5842c405d82f016e,
0x46901aa1a606b007000101b8dc007a2b51ab0d1047e3171580accab425c0d6889863c34315710b81421b61558d085523411538d00b8c03a2e107fc71838b1c5014c70c29c0b78fa42f217f0bb86ecb281f62c90424b1c2632c485a0b0a1322bf83080760003a98060e3e1b822603608a023922d8b502f64051591020f763f0,
0x400003a2af95400785c70d6827c86200f08488b021a2be08588ac20e15020d05b882c1a4000043862431600490c013e47a05685c002437621605bc5721790bf05dc2fa17311095fc0ec75300c1c7c37017b2029e1c80e00012384ec4f817403689d485c0120b9809c2e207124002609080cb1be00707000312dc0cd4b7833c,
0x469227d0bc904482207115b09e42fe2770de89d42fc27311285e0566787203800035875215809f0868023052000c95e15c04f90c41420b31d58fd41463f21df8ffc00003a2af95400783422e386b486600101c8d7c06e0eb00000e8a9444601e0d0c86400101c850406e0321ab809469000526182c89680161df8ffc7603f8,
0x415814105c04fc04203b00005140140003a90d2468a3101af80e089a43800381ac2ec06d01981bc7e200003811f4b0237821b801c0da21903582100de3f100001c092c59a1c990d802417705d05bc0dc17103785d41e4173045120428817b20280006fa31513a09d84f02720bc01c486a14424009180e01be3c3901c00037d,
0x447e43c004850455e13f15685140140003a904e827814212090ec0322471e3890478c23f1e2892402e0003a9090848803c0a190e801214112184fc4844630a100f000203701e050c3a213d05b84ec1b044d21c00ec0001450050000ea434918a8d1462035f01c10e401213b00f850c46c13d11a118808244810580d800203d,
0x495e085050000c13e0d12e781e872639324b0bb80760000a2802849201715910207563f50518fc878c4030001d4807835f0d582900e217921f80242862330a0854827e0f709e83d8276123000051061c44721f002427e3c30a08f1028a00a0001d4827403c0a104f048643d004850455c13f15605140140003a904e828413c,
0x40de17b2028ac88103ab1fa828c7e40003a900f04e435f13a06ac14827a03891040241750ad85cc1f64910bc12142ee38c0868e000625c808e96f008817b2028ac88103c02000ed07f400003885c02dc1760bc027c880019123896448a164121858c4821e111f8960a9443222390f868424523d02006ee06518782f8b6606b,
0x449201700000f0ea435f1a3091848824222181048c601f01b000427400901c883827a0d20a08abc27e2ad2a70c480760000a2802800003c3a90d7c68c142120910803224712c89142c82430b189043c223f12c000049030e2a590fc0241750ab85cc1f247a0400ddc0ca5b3035828000609f22005e487e1770a585bc0dc171,
0x410a323018130c2363bf1ff8eac7ea3bd1ff00003560a1002911801213d04704fc5ae13b00f916c28045c1b9118808203600080e42821410dd050c44055e0cc80ec00014500500000787521af8d586b2245222800406e29101c83b4ac231a2ab066000003c01d0d386b224322210f027617c09e83c447c019120910828643a,
0x407c55103a050c874246221891488a2432220d602d43480148d5c15034f0270d1c26203b000051401400001e1d486be5822c5164862832a2c296544fa44801a082801c106007883c2c210d07a842c11851c09d906034a10f006084c01000038f0020006108106084062a4470a8909c34e1082131c7c03c4c11510c3c17c4af,
0x498611b1c580e8b8e0b3001001000e01300490c021e00c38f8078626191259887062e12a25b846400a44615910207804001d80fe07884021da0fe87663f91d78fdc77e3ff1db8fec7563f500000f03560a11af89d04e417403601ac2e244900484ec03e13d0c3050417013f010918822245309f913027a03800080dc064567,
0x46560402dc033c416034217811896a010083109462a447108865841a25708482d8a4010f2980a208381a6194094c63002e2640a8c9701b52e688044ee0952de80c472238d2c98450b160ee1c0820cb0629624a8bac91c0bc243036490a07123f01c04260083a9806061e0be25782146f60392db810c70602b2df826c646030,
0x42b81ab0ec86940c21a906a869c23e1a306a12b80461b11f98eac7ea0001870dd854c2aa1560d0814a40a04011ec0be37720505d802417507905cc11416f03705c40de2750fa09e421217b202800061c2762c909c82f007121590ac4f60e713e9120b281151c60434b9021e262837864a2872c200d8a5a2561be007041c00e,
0x40304850388ddc15a57f12f8c3c18a51720d884c01071f05a11ec13e5be0158e0807a48606c971807438a03512381782a71998aac6682ad13782840865b601c8de810247e03806c47e62b22040efc7fe3b71fd8ebc7ee3c62018f008003b41fd0ec07f00a31f91eec7e0787203800000627b0b881b407844800a06bc0c61ad,
0x401c32b02006ac02020b01a10bc08c315223841884a2110cb083425c0090b7842416c520087907034c31809a16201961a30260e000621a506e86a43241a7025130c1644bb03612cc2904ca00d93100ba5bc02212e003a4b400b02780061af044029481434321905e406a00700980ec00044721f051401454b21f892402e753,
0x428a00a3a98060afe25f1878314a2e41b1098020e3e0b423d827c8fc0701d80fe01463f21d78fdc5644083c3901c00000313d85c40da40a00484f47d613b21480e000203701915440e8246221850c5741410e284fc386245222890c88827d0858d5c04a34f00d0d1c05035802c0d2000a35e006948814a59b08506b002820e,
0x469a13d2250270210425106003801227c08385404221de1078c1041630320b0d38a3434f1878314a2e41b109802000000338f0c4c89000909e82dc2760d822682b069000525a005813c00305288a02862ba0a0871427e1c30d610d04fa07715884dc68406701e11201420432db00e4b6626b1bd02046ee0ad0bc80d488e43e,
0x407814322700482e21c50b787102f20353a98060e3e0b40bd9014f0e40700009ec2ec27c0b905d028244d00905c438616f0a705e406a75300c1c7c16817b2029e1c80e00013d85d84f81720ba04fc89800101b81040721a8231807c8900d700000e80783441af84ec89600101b83b007220d228817889415300000e8078346,
0x469044f052811497012b22680848a41250378fc45644081db8fec7683fa0518fc800003a09f80f069a27d23f921090e0700d6914000e06b01b01b410237c00e0dec0725b806796dc0860a0001827c02c4b5002961405206f1f88ac88103b01fc0ebc7ee0a31f900004fa47f03806b414834822790e848a2201218ac0000752,
0x47603f80518fc875e3f715910200de3f13dd8fc07683fa00005c40e01ac2c58c6c972452001828413609f02216f80565bd0188e081dc38104192140e248606c828c7e43b71fd8ed07f42b220400002e258b05201ac8a200703680f40d60831c180ac7000312df81b0b7804404f000c14217925d006869c13f01c000406e03c,
0x43fa5b601c8e0042e37a040868c2ba1a70af027c03a1b11f9828c7e43af1fb8ac88103b41fd0000b1247f0d612e035406d229805035602f0d1813034e04a25d81b099401b25a005813c003050810cb7c02b2db00e470403d1bd02040d8007035914435e08805281143521940d283748fc07024303643623f31db8fec78c403,
0x4b1247c23f921091431903806b0b1458225c11480281af03186a40c41a503092b80460a42288ddc0b606a00381b48a61ab0ca869c2bc1a30ae92e48a431a0f911ec13e47e0380c6026807103789d42661b11f98eac7ea06f1f880004f61712c486b0b1645400a069413a1a906a82900062a909c02840862ad13786bc1245bc,
0x435e0880d88fcc7603f81d98fe475a3f60518fc87683fa1591020f763f0000121035858418a06903500a403590800060a52100ab43fc0a10da8abc6762a71360aac67c2a919e970c4ec5bd01896d44da5bf13a0dec6fc3870d98e041063790d88e0c70a06a00381b48a61ab0ca827c03a0a31f90ed07f42b220401bc7e2000,
0x490a07123f01c08fa18c2c407c42e001213e113089612422680848a41250bc80d43623f31e3100c7603f80518fc875e3f715910200de3f13dd8fc07683fa0bd9014f0e40700000e827e03c1a689ec2e816e0bb05c88a60140d5804034e1930d186409680cf25b84649620ae050000c13e0442dc8070b7a0311be80d8702083,
0x47e43b41fd1eec7e000001d04fc07827b0b989f497206d210005034604c0d5804034e04a265006c96801604f000c1420432db00e46f4081036001c0d64200d7822014a0450d4865034a0dd25c114862a0782c18418b0a0291a385c469203c01b000407213f1a78138b164540d691400e206f18c04d04ea1332458b8c90c0d9,
0x400003a09f80f04f617303809f497245001786a802831a0f906b403458a0270d3827e03800080dc07834801496101301a30260df00381a702512ec0d84ca00d96e00484b400b02780060a104d96f805638201e9134042452092920404e48602486941ba1a90ca06bc1100a502286c47e62b22040edc7f63c62018ec07f00a3,
0x435401418a81e035a0052c280a469203c01b00040720c71a58250b0e1451bf819834e1930d186409680cf2dd846896e11925882b814000304f8090b7201c1be81a00d4007036908035e08805281143521940d2837489a021227023490202724101203623f315910207603f81d98fe475a3f60518fc80de3f13dd8fc07683fa,
0x48a80140d4835434a09d052000c14242015687f855226e0d78248b862762db89c07003831c386cc6f61b223f87549080fb2458b9034615d0d3857813e01d0d88fcc1463f215910207683fa00005ccb124b80d506b00d645200a06a45ec1a517892fc43a4b310e06c47e63bb1fe8ebc7ee0000d106983541ac0d70284840010,
0x47e43b41fd000069a38118c8ab01402a825c11400281a906a869413a0a40018aa42700a104d8ab44e61af04916f03fa5be0158e0042e38201e81b000e06b22906b42561ab0ca827c03a1a70af068c2ba4b92280c602685880f892180921b11f9828c7e43b71fd8ac881006f1f88ed07f400001d04fc07834d13d85cc0e027d,
0x47002161bf032870403d2aa04f869203c036001c06c0010358fb80723ed13e915007600022680842f203524101209080fb24301247603f80518fc87683fa1db8fec5644080378fc4f0e4070001d4827e03c1238d344f617303811480281a906a869413a0a400186bc1241ad09586ac32a09f00e869c2bc1a30ae86c47e60a3,
0x4b903472bf830413e4401be08546ec0801c60e304ec08a03811482e2070248892890202723f87548f60f90b9114c0760000bc80d41463f21d58fd45644083c3901c00075209f80f048e34d13d85d02dc17622810d056210c0d68014b7002425a005813c00305281149704501548cd814209b15689ccb740662df00ac630102,
0x4f763f015910200000a40d606a834c1a222b108035a0220d3864c3461900d582f896e11925882b895e0851d98fe475a3f61d58fd400030f0d70d2c14245511381c037878720380004f60090bb9150834107090000021c413229906435e055052000c55e26a05081ac55a1fb15487e854e1f91558d1861e0e42dc0680b64065,
0x403c3c02000ed07f43b01fc028c7e43ab1fa800001230f05206ac8b0003050846413e01625b064c96a04a0518fc87663f91d80fe00000a40d3915c00609f00d828415c4cb02612c03200a31f90f188063ad1fb00001481a3210005034a0dd0d4864897001d25a005813c003050908035e0880d88fcc7683fa1d80fe01463f2,
0x478c40315910207683fa000027c4f427c13b01ac8b41ba122006428000912190f447e43c12090ec27a3e209d853428a00a124805c28644e0001d48e3c10d09f00f048c459007843439610b0c1842424410707a10a441241d0b7906418c32406f0c6005c31400813100ba4b800e92d002c09e001828410a10f00612b817c71f,
0x421212208383d000010a087043083045b00381b48b606f1f880006263781bf0de871406a03811681cc27622d161006c37c00e16e00483b01fc0ac881000004f89e84f806b22e06382ec42123f82040003131bc0df86f438a03801b48b608b13985ac4f216813a84ccb340542c401707000312de011072407a2e703444fe406,
0x48062b22040ed07f43b01fc000062234504f8d246f037e1c509e88be0120b7836c2e60270ba82ec2e207124b0210900068242020c0d400703690842f24220bd90140de3f10000df47023931bc0df87140700bb117888017912305c425016f0ac92042881770a58df00385b80120ec07f02b2204000013e34913d01c48ba00f,
0x463020620e82d8646286213054465613c2170730f0e407159102077e3ff1d98fe475a3f61e3100c7683fa1d80fe01463f21d58fd400000918780e435a13e18a042448e460026960486e27c04591f00c02790dd89dc4482750be89cc44617622f01c48ba37c00e16e004838001896f008839203d17381a227f2031e1c80e3c6,
0x48c411122604f46fe0661bc814472407a1af00347000311be00706900052dd8460b6a0cd2e7034499401b2de0110b7002425a005813c003052811414208525c04ac96c022258005495c0721a60da069407e1a208306840962b380f8aa81e72a901d4a981652a881d0a940730a28028ea6087188080c82a12118b05b883622c,
0x4e3e01e0d5115835a0720d3812814a02d25a005834604c265006c78c4031d80fe000009f0048d0c95c45f22005c40de16f037000013e1780bb09c84e807122f03c82e842a13c83084ee0c113a81d84e60c00381178afc0e40bb91502f203513d117c71603a2e382c89840251ab05d08b408e09e002427601f0a18b242820b8,
0x443634207296c80ca27c0458dd80fe27906109dc1823ab1fa8ac881027f203000013e27a03680244e82722bf91881b616e00905cc04e17505d85c40e249604212000d04840418df00385b80120e000625bc0220e480f45ce06885ec80a3c62018ac88103b41fd0ec07f000004f85e02ec06b230914c82403b087803061e0be,
0x428246401c825848a1641208784a94073123022400030f0d50ab869234d01d051068471e13d05d827413e0a1119400203701e00f47b844d05c000069203a12200e028246403380f089644709180006be03a1a10d1027641a20d043c5781070900000826453229904807610f0060c3c17c71f00f00000124ae0d5918c8be4af,
0x48c823f21e090487614000484f487403b000051401424900b800061e7521a48d3428434209f04e8078244121119c12c54a03980e000224600c80dc1d824106908fc1e245102f00ec00024900b800061e7521a68d0807824412104f487443a01e870848a2201218ac00000093a9050c8cc00101b83b007a3db2288178278009,
0x40385b80120abc44c3480028d300224b800e80ec000145005050c8cc7530438e0c0565bf03612e80341ac22b069c0941a302613280361ab22c029405a4b400b0c3807606f1f889fc80c787203904c8a63b01fc0f188063b71fd8ac88103b41fd1eec7e000004f802468413e09d0d3ce3c31413d11a00e654b04b0918032038,
0x4ea608701b80c86900050d6115834e04a0d1813099401b0d5916014a02d25a005861c03b2a884bc0de3f13c3901c8264531d80fe078c4031d98fe45644081da0fe875e3f71e0100000009f0048d0827c13a01e090ce3c46503401a800e48105c81b40d258a02709f01162790dd89dc4482750be89cc44617623281c48ba37c,
0x486043018b830c6261052c38208b06097036001c0e245e13a81d84e60c00359184afc0e40bb91502f203513d11a062a0c620c116c2162b8086916421e00c1a711106b0058262017448e0732a5858c6f60392db85209640281a3112869801125c007427843d0a191986fe0662dd846096c0221a501f8aa410101c0004076000,
0x40700011a311288b408e25d006806e03209e10f469c4442a884bc6900051a6004497001d1ac016098805d01d80002864663a9821c3584560d3812834604c265006c35645805280b496801618700ec2f64050378fc45644081df8ffc75e3f71db8fec8264531d80fe078c4031e010007683fa000027c01234209f04e8078243,
0x40941a302613280361ab22c029405a4b400b0c380764132298ec07f03c62018ed07f400004f802468413e09d00f08b20120b783582ea0da0b981242e20d913e84c491e06a24380f4b06097036001c0d64610bc90880e245d13d82d02ee06d38f119471603a2e382c86f60392610094b6e1481c180ac6ac17425900a0b7e06c,
0x400a35802c13100ba145005050c8cc75304386b08ac1a7025068c0984ca00d86ac8b00a501692d002c30e01d904c8a63b01fc0f188063c0200000013e0091a104f82744300b911440bc03800084f001203701905043745550f31544200244233890c8603480028d300224b800e80ec000145005050c8cc75304386b08ac1a7,
0x4276002002001434e20d04e082c1e04260a8801c0262130040000e3c32218a80202124662120c3c0a4004002000c34a109091041c1e8007009945c836213004104c8a600038f0c8862a00820c11948b610d115042c58241906310504064261ab000021c3221880c5401245900485042ac13d05b91742ea44d05600f08b2348,
0x400034938f0c4062a107223083469a3591af8d2869c35a0a0050848c342234800407213f01b83b08a4186228817800003a1a68d3807813d234006448a1ea1208c54ac61102ab83b407043911f8adc68841a01d80004920173a9806000034938f0c4062a1071068d7c69c35a0a1091868424209d919c01c21107f883c2c251c,
0x433631407390bc08c7872038f188063b01fc0f008003b41fd000013e34938f09ec2ec1742c005b82e64b62c292e898c008084041c61c46a00484fc2a813d05b84ec1b04510d691341580001a4851069a1400a100f48ce00101c831c06e03c227023489a02109f002427a46809d919c48644401e819c0760000a28028ea6018,
0x48d034321900f48ce1430c1050429e27d0858c6421e35b0258d3c03434b0110d7801a35802c0d3002252205f948425c1ac22b083088e59b08506ac04c21107f8cac08051c09d800800800520b952c87e44721f12e003a4c402e869c0940a501692d002c1a3026132803600700980ec000145005092402e75300c05e406a311,
0x462219b2dd01982de0472c080cc6fc42123e81086f801c2dc009000e01308780302e20bc0ba836891e06a19184d8b26053036001c0d64610bc80d48264531e1900476e3fb15910207663f90bd90140de3f13c3901c7603f8000027c69271e13d85d80e038a1bc10a485203800084e801203709f04fc8a055508109188d213d,
0x48ca00e10682704160f0084003c4220ff107858421a0f50858230a3813b20c069421e00c109802000071e0040c5420c00322c80100060a900280b061c46a20a008020c00f084919821a0f50858230830465004916498e1b725d81b0b941392df00ac6280e71c7045c70403d2c202609240bd243012490202725b84602e4012,
0x46980111a400140d6461265006c98805d25c00749680160b7811c8fa0fa0ba891c90404801d80002f20350bb82e890202703882284ee0e62c201e088e43e0a28028a9643f124805cb241361d78fdc77e3ff15910200de3f11e3100c7804001da0fe87603f83c3901c0001733a909ec62a30e191960c35a34e0a0050862009f,
0x4b080782c104145644081df8ffc7663f91d78fdc75a3f60518fc80001730521d484f63150028c3882832318986b469c1400a1083c8724391a2106807214109d0024abc0e309f914048c443122911468e0281ab809496614826182c8b6c0392e300e827a46812191106864321bd025c71405301e919c0d80071af00346b0058,
0x44ee0e62c201e061e05228b906c426008159102077e3ff1db8fec7663f91d78fdc75a3f60518fc88264533c3901c00017325d1c784f600818a801441810923505140d445a1c580e86fe0661bd80e46f20512e382ccb7611a2db810cb6a0ce050000c13e4652c3030c62c07b18889e8a3c06428c8c0890404803882284ee0e6,
0x40d445a1c580e870602b1bf81986f60391bc8144b8e0b32df826cb7611a2db810cb6a0ce050000c13e46518889e8a32255108003841e4390a1860828214f13e842069e01a0d61158b140c40d580bcb0410518d016462413a19111984160f020f015882c0f320a848490c0490d3894434642005282c0ea60180bc80d40e208a,
0x471e1391bc8144b9621f2da83380de3f115910207864011d68fd80004930381604b2e0a123511a841a09c08410e4008004001916400e01300005cc97471e13d802062a106232823021400f20c09f421a11e28e83fc420425087803061e05228b906c426008002001000e01300191648264530001c7801031508304208720ee,
0x417a0a505800ec000145005092402e75300c05e406a17705d120404e07104509dc1cc4170a8160082e58403c0c3c0a451720d884c01010909090500401062328eb47ec3bf1ff8ac881006f1f88f188063c02000ed07f43b01fc028c7e44132299e1c80e3b71fd80002e64ba38f09ec01031500288448d600703584580da033,
0x48d024322200f48ce1430c1050429e27d0820d7801a35802c0d300223480028d5c04a34500a8d3c0341ac20f12c419a4c305916d00a25c601d16f80563780198e280a638201e81b000e06b23093280364c402e92e003a4b400b02780060a123516583ee59209b0c980fa3220550c4c6a052e05394a814c51b0ef1218092492,
0x464c07d18d01f0a5c1df291029490404824902f434e2510d1908014a0b001d800028a00a0bc80d42ee0ba240809c0e208a13b8398b080781d68fd87663f915910200de3f11e3100c7683fa1d80fe01463f23c3901c76e3fb00005cc97475213d8c5400a581107907803224722908fc87824121d84f801213b225891488a13d,
0x482645300005cce3c27b002827c8a400101c831c06e03c227023489a02109f002427644b1a28054696022258833496e1182da0144b7406609e91a06f00331bf032807a467036001c6bc00d1a600446900050a1860828214f035918499401b25c007496801613e842013c0031a7806814246a0d61158b2c1f72c5031035602f,
0x40e217703581a034604c1c000c46f801c05280b434e04a265006c98805d2de011097001d2dc0090968016240809c9080fb24301242de04723e83e82ea24724101200760000a28028ea60180bc80d401203b1878148a2e41b109802077e3ff1d78fdc5644081d68fd876e3fb3c3901c0de3f11d80fe078c4031e010007683fa,
0x4b6c0391a280546bc00d1ac01606980111a4001469e01a1c5014c6f40970d61158b241362c50310b041050d580dc6440aa18d01f06241a32588334a5416229102fca341602da014441800e1bc00cc41e41e2c0105c62002c084848441603420a008042246b083119497606c2df00ac6280e71c100f4b080980bb86f00d8007,
0x41665bf04d96ec2345b5067121809249205e802407630f029145c83621300405dc37806f1f88ac88103c32008efc7fe3b71fd8ecc7f23ad1fb1e1c80e41322980002e671e13d80140e00a120f114027c009123110c27644b121911048a44509e912807a4671ab809468e0280a1860828214f26182c896614813e8420b8c03a,
0x47f23af1fb8eb47ec3ab1fa828c7e441322980002e671e13d80140e04672190d082b803d11412b80463ab1fa80000744462a5029435a45001a041884a20a007084414e20f052883417e10902b14bc0fa52303e107c0b23270fb8c6c18859708b162c1dc06a00381b484238f09c8e2c0743830158dfc0cc379028972c43e5c7,
0x400a41e2078e1814837e0518dd80c63780500de814239504986b80281ad22806ac3b21a9031069c1221a5030868c1204cd04312f81624b605792c81344b004c92b80460a4001828483c03b00016703f032c05594d081644721f051401454b21f892402e75300c0c3c0a451720d884c01009f22906c47e63c82020eec7fa3b3,
0x47ea00005286ac8324190d78154148003050810c55e34b1568d2055233f1558ce854e3392dc0680b6c0392e88438b9a2012e089d4b7a0311be08546f437f1ca851c72238f1c28a68702177038119c13e45219602ac8fe1d5240809c9080fb2440b849282ec24c0bbca6840b10980201463f21d78fdc56440800005cce3c27b,
0x435a45200485042ac13f0aa04f416e13b06c11745244510d611343540001a40d306b01440a100e483a05b23d817c0d441d1878148a2e41b1098020e3e06d209914c00037b1bb8de470638b1ca05dc00a4500558010008534205800c152213004001c02632d17f80247ba30e0ec9c7c03c4ae011933410c4132298f208083ab,
0x47ee3ad1fb0f208083b41fd0f008003b01fc0f1880617b2029eec7e03bf1ff8edc7f600005280f069013d233802428215209f83dc27a0f609d848c88c0eb01b000407241d0a1913828a00a01d80006b22fb1a684ac6922501a1057007a2283a9821c95c02325a80b497204526283407804001da0fe87603f81d58fd40000a5,
0x41444b501685d482a38d06f93141a017320a0e041244b902289cc07027502789dc07e279028167481e3760318e541264cd0430de01404b004c8de81424b204d0df81464b60578e181484be05881c40aa1ae00a068c1201a704886940c21a903112b80461ab20c86b48a441322981bc7e23ab1fa86c47e63bb1fe8ecc7f23af,
0x400e24600c81ac2862450f7090c3da57f07295a43605511b20d0c1d603600080e435424106908fc1e246407c113016e44707b00ec00024900b80148a038209612e816038a09693082383610ce89f08682b10699d4c812007009843c01810d20c041c83817600905e48443930af932c29221120b1c7c7e817120985bc82437d,
0x43460900d3824434a0610d4818895c0230d5906435a452209914c0de3f11d58fd43623f31dd8ff47663f91d78fdc75a3f61e410107683fa1e010007603f81e3100c2f64051df8ffc76e3fb3dd8fc00000a51a600f027e46a007842416c10b046107040c4180b680200080030548c380be31916f91e815a48510b0c542cc06c,
0x498411c003804c21e00c086906020e41c0bb00482f24221c9857c9961491089058e3e3f40b8904c2de4121be828896a02d0ba905471a0df26283402e64141c0824897204513980e04ea04f13b80fc4f20502ce903c6ec0631ca824c99a0861bc02809600991bd028496409a1bf028c96c0af1c3029097c0b1038815435c014,
0x407813d235823021400f20c05b42121c0004001041a40d10590300060a91890560620127187017c62a0ba23f0a5c8f821423d02b4902112036001c0d61432c18418b021042bf839468e1711a2882c6860eb01b00040721ac228055089612422488d488e0f701d80004f8434158834cea6409002914070412c25d02c071412d,
0x46fa0a225a80b40760001b08674b3a40f1bc02809600991bd028496409a1bf028c96c0af1c3029097c0b113e10d05620d33a990246ec063038815472a093266821835c0140d1824034e0910d28184352062257008c3564190d691480de3f11d58fd43623f31e41010f763f01dd8ff47663f91d78fdc75a3f61d80fe00000a5,
0x40aa1ae00a068c1201a704886940c21a903112b80461ab20c86b48a441322981bc7e23ab1fa86c47e63bb1fe8ecc7f23af1fb8eb47ec3c82020ed07f43c02000ec07f03c620185ec80a7bb1f80efc7fe3b71fd800014a34c01e04ec8ce1432bf83940d40071a183ac0da29801b0004b0826001c8a5069046723203e088e0f6,
0x48682b10699d4c812007009843c01810d20c041c83817600905e48443930af932c29221120b1c7c7e817120985bc82437d05112d405a17520a8e341be4c506805cc82838104912e408a27301c09d409e27701f89e40a059d2078dd80c6395049933410c37805012c013237a05092c813437e05192d815e38605212f8162071,
0x47f60000528d30078418007842416c10b046107040c4180b680200080030548c380be31505d11e815a4810890c643ce06c003891803206b0a189143dc2430f689044bc57f07295545165690d80d0c1d603600080e435823f0be119031245011c911c24603b000092402e0052280e082584ba0580e2825a4c208e0d8433a27c,
0x407027502789dc07e279028167481e3760318e541264cd0430de01404b004c8de81424b204d0df81464b60578e181484be05881c40aa1ae00a068c1201a704886940c21a903112b80461ab20c86b48a406f1f88eac7ea1b11f98eec7fa3b31fc8ebc7ee3ad1fb0f208083b41fd0f008003b01fc1eec7e017b2028efc7fe3b7,
0x41d603600080e45284640e9913c59644b11c11243a04470a9050001213b23384f48d613f235050c89c03b00005140140052280e082584ba0580e2825a4c208e05d80241792110d8433a27c21a0ac41a6753204884c01021120b1c7c7e817120985bc82437d05112d405a17520a8e341be4c506805cc82838104912e408a273,
0x410c1ae00a068c1201a704886940c21a903112b80461ab20c86b48a406f1f88eac7ea1b11f98f208087bb1f80ecc7f23b01fc000014a03d09f919c81c20e007083481a20b2060c4024e3160eb8c482b030e02f91f04284821c111f852e47a05681b000e06b0a1961c3e0583083160420857f0728d2c5143470b88d14416343,
0x40aa395049933410c1ae00a068c1201a704886940c21a903112b80461ab20c86b48a406f1f88eac7ea1b11f98f208087bb1f80f188063ad1fb000014a03d09d91a800e06b1c081b45305870f816104c034b1b38d2042044e046913404237d05112d405a37e05192d815e27c21a0ac41a67532048dd80c607102a8e541264cd,
0x434e0910d28184352062257008c3564190d691487563f50d88fcc7763fd1d98fe475e3f71d68fd87904041da0fe87804001d80fe078c4030bd901477e3ff1db8fec0000a51a611ac00e06d1c881ac6f859a085960420835e1bc8d146c246300f91201ae37805012c01323930af932c29227c21a0ac41a67532048dd80c6071,
0x400e01328b906c42600808390702ec0120bc908872615f265852442241638f8fd02e24130b790486fa0a225a80b42ea4151c6837c98a0d00b9905070209225c81144e603813a813c4ee03f13c8140b3a40f1bb018c72a09326682186f00a025802646f40a125902686fc0a325b02bc70c0a425f02c40e20550d70050346090,
0x4960099257008c0de3f10bd9014f763f00d88fcc7904041e0100077e3ff1dd8ff476e3fb1da0fe87663f91d80fe075e3f71d68fd87563f500002948300b608410948381a6187831400400418c0b300121c20a1002427646a09f919c2821d209e81788a036901e106028a00a3a9902400a4501c104b09740b01c504b498411c,
0x44ee03f13a813c4e60380b99050ea64090ba90542de4120b8904cb3a40f0bc908870c0a41bf028c6ec0631c6837c7020921be828871412d1bc02806f40a11c104b072a09303881545620d30d7005035a4520d590643520620d3824434a0610d1824099a086262834098411c25f02c49740b025c811496c0af25a80b496409a,
0x47603f80518fc835e3f30000d2069630f206115c14a418000069c81242005290600001a31fa02205644083dd8fc014a41800006bc7e640e107003841a40d105903062012718b075c624158187017c8f81b12410a648fc1b223d016c0d4007036885cb101f11a611ac422416109802000a45038f8fd04f84340bb00484f2050,
0x430a3ad1fb0f0c8023b31fc8ac881006f1f88f208083b01fc028c7e40a520c068c7e81a7204904c8a60003a900f427a0050d6103886a1790c0800007a3151be89c84e827613c01c481a05228b906c008004109802000e0130049160e3e01e0d5115835a00525a005813c00305091540060a9209914c14a4180d18fd034e409,
0x406638e0a30df810406c00381c481a06b10d09e40a027701f89d409e27301c16581d058604a160009a59d07489f08683940870ac421837c00e0c500205d00a516e00484b400b02780060a122306a88ac3440d4912446835a149917c47e36106411901f000901d884c01071f003001c01630f2060d2415844c05b8d2835644f,
0x45644081d80fe07563f50518fc814a4180001d4807a13d25a104800609f00b02842324b500292d80440a31f902948303b01fc0ecc7f20001a40d2c35a40f007084414e20d04e042087220b0ee841c04020f03214644f241501614bc0fa51f03d8c4406e3270700c5c2544b1066931c36e4b708c16d00a25ca09c96e80cc378,
0x41463f205290603463f40d390248264530001d4807a13d20990ac2f2181038001c0d603603681fc4ee03f13980e0b261f52c280a4afc0772ce83a44f84341be00705621371bb8194b700cf2d981ac14000304f805868406722383d86ae29022d02386c20c823203e061e40c0d6903c6920ac22602dc6941ab22786140de3f1,
0x4b3a0e913e10d072407a15884dc6ee0652e705e8b6606b050000c13e01b2658098656040217811820c45918a0040968412001001000a40e0d5115835a40f38f801801203b003802c61e40c1b083206be1421ab8a406941ab1a482b068406723203e08c424122d023889e18522602dc88e0f60378fc45644081e3100c7563f5,
0x40602b109b8ddc0ca009231801488c5c7059930c2365b303592bc10a342033911c1ee35f0a1118848436106411903140070099c7c03c1aa22b01bc7e22b22040f188063bf1ff8eac7ea1a31fa069c8120a520c0000ea403d09f86b062a0a120710ac2f2181038001c0d605403681fc4ee03f13980e0b3602a2c987d4afc077,
0x43144132298efc7fe3bd1ff0ac881006f1f88f208083c62018ed07f43b01fc028c7e40a520c068c7e81a72048000ea403d09f92d435841221505e430217507901c000e06b02a0e480f45ce0bd132c04c32b02001b40fe27902809dc07e27502789cc07042f023166c05457e03b96741d210622c89f08680020020e2c074323,
0x482259205416404cc57e03b96741d200320809f08683940870cb05fc32a0130ac43f83180170df00385d00a513305484ca00d96f00884b800e96e004809e001828481c51720d884c01010f006001c0263140081c7c03c1aa22b0d080ce44707b8d2042044d0108d3435a4500aa0d506de4591698d586e245b16a8d84190464,
0x407a13f20a90a82ea0f20000c8871417813909d04ec278038905000609f150028415c4bd17a92c002a0a31f902948303b81fe0eb47ec0001a28d4035a40e233042084c3230180c3c0a44c3059130454200400217180745c413b80248c438a0298e2019806c00381c486a06b10d09ec3f027902809dc07e27502789cc070179,
0x45621371bb8194b700cf2e382cc98611b2db810cb6a0ce2d981ac14000318a8bc813e01625a90483544560d690386c20c81a88db06902101a3083c6881a91a1019c8c818a22a08ec89a021225849089223522383dc2f64050378fc45644081d80fe077e3ff1d78fdc75a3f61d58fd41463f205290603463f40d39024000752,
0x475a3f615910201463f2052906079040413f901800014209d88fc69000600406ac65a06b13b167081c0120b881c02ee0b90ba87582e60270b7811c8fe29624001a08fa437035001c0e241403681fc4f205013b80fc4ea04f13980e02f24112c104c4b0004d2bf01dcb3a0e913e10d06f801c1c580e86460301bd80e46f2051,
0x413e0242db0678b7210c0518fc814a4181d78fdc7603f80000d1c6902b1209111c4223e01068adc20c459084919848e31118a004000400419180c062203725a033c00a446261846c9620ae2dc80701400031be80d813e14a2c280a4ba210e13e022c72a21a13d87e04f205013a813c4e60382a60c40e3e0061d80fe077e3ff,
0x459a44f16511301b044b11b911c2460a520c0ac881006f1f88f188063b41fd0ec07f00a31f9068c7e81a7204904c8a60003a900f428413b20c90a82f21810ba83c80e000703681fc71603a19180c06ee0652e382cc98611b2d981ac0de3f1159102077e3ff1d58fd400003d0d595fc4e427413b09e00d40a120b000c142043,
0x403831400813280364b800e96e00484b400b02780060a120b01ac81c27902809dc07e27502789cc07058a02716581d058604a15f80ee59d07489f08682b1209043c01832c20f9c7c00c1aa22b002407600700586b481e30f206159c3d63610640d6852634e0d78d283563490560d1841e34203388f856a4640c4917c5b0453,
0x423a4c402e92e003a5b801212d002c007009843c01871f00f0eb47ec3b71fd8ac881006f1f88f188063c02000ed07f43b01fc000007a57f2c09650b1627213a09d84f01ab04f90308465b203297282725ba03316f805637603f8e3828c37e0410e080d210905a801000806c003891c3d800320801c481a32a0130c6005c37c,
0x478040015910207563f50518fc814a41800000f4afe5812ca1668b3058b13909d04ec2780d5903887210701004240ac415016107c0b231101b8c6c05e4b106692ec0d800400216d00a25be01580248c43780198e080d206c003800c82006b08a89ec65c0712068ca804c38c0868c901bc3180170df003831400813280365c8,
0x421800f10800382122c6106895c4161e008381182162c3107895885835c2980a20a6420a21701008503572960a1c65025319500986480de2640a8c99417a2620878b9a2012e781e8b9210d001001072238e1c9815071a115004918c0d4416002911895e085050000c13e40c109802021e00c003804ce3e01e1e2100878c403,
0x4b323302cd80a8b2a16a2c00134afc0772ce83a468406722385486881a922487406ba3762300b686be142231090c6c20c8232074c3544560d6903069c1af229861c6b217522e05583463f40d3902414a41800000f428227d207800c13e05d05085e498a05825d00681463f205290607804001db8fec00034f1ac06b481811e,
0x400014401e850881e003050826c13e11d2df0684b922000518fc814a4181db8fec7804000000d3c6b02b1206000c13e11d050810cb922002db067856043413e903c35a40c1ac85d469c1af1a3083c8b8156229861c8962380518fc814a4181e0100075e3f70001d4807a14120710384f205013b80fc4ea04f13980e0b1404e,
0x4b861b625f8874b7e09b2da83389620ae2d981ac95e0850a1103c00e01338f80785644081e3100c2f640505290607763fd1db8fec75a3f61d58fd400014401e86ac4fa58b13909d04f00a120900706fa0682dc033c9020b925a80405644081d80fe00001ab05081ac2ee314207002427641909e904c27e4150a09038ea6002,
0x47260842e705e892e08f2658098656040217811820c45918a10382ec0120ba87602de0472458a6c8fa1762c70ca4b0004d1a90db86881a922b8b488922360b981242f22dc24383b88f62950b891440d441613b8304afc0771a1019c88e43e001001070e1ff18f8bdc70602b1bc81446220371bb819461e0be004918c00a446,
0x4b9011d2de011097001d2dc009096801604f000c14241213c87d84ea32c139899cb1404e2ca85a84f84341589030ea6002004870800e0130878030e3e01e0d511586362cf2298da828440f159102075a3f60bd90140de3f11e3100c7804001da0fe87603f80518fc814a4180d18fd034e409000051007a1ac1a78d6081c07a,
0x42ec01225800dc2e60270ba82ec2e207118800b02de0db24002609080cb20a008092c436036001c2f242208310e40e240d08481584ee32520f8164b3602a2c481e4b0a02900200106be1421a686b46920ac00190408c424403584548a023a226074472407a195009871810d1c000c463002e1be00706280102e7034499401b,
0x47e81a7204800028803d0d6103882427503b09e464e27319315f80ee58a0270d080ce27c21a111c87c2b10d08c3c17c5bf04d92bc10a0a0001827c0ba4c506f0c9447c45d0ba8d6081c753001050881e1aa22b0edc7f63ab1fa828c7e40a520c0f008001a31fa069c8120000a200f435834f20601086f205123e0180b6a0cd,
0x447444c0e88e0c05639203d0ca804c38c0868c901bc3800188c6005c37c00e0c500205bf03617381a24ca00d972023a4c402e96f00884b800e96e00484b400b02780060a10bc92e805e31a167114835e34f20606a88ac753001050881e17b20281bc7e22b22040edc7f63c62018f008003b41fd0ec07f00a31f902948301a3,
0x483e005055801c026534205884c010413229800001071e196103002417709485cc04e17505d85c40e216f06d921c07a48004c121019649621b01b000e17921101c481a06b08a89e43ec27313389dc12a2750b4966c05458903c96140525950b5162c21027c21a0ac421835f0a10d642ea34d0d68d24158462122117047c450,
0x4836004002084c010007009800c152413229800061e00838f102c8160000a200f481a00400281480060a918708cc88c0671a181c895e085050000c13e2a42668c006c20c82320b6c65840c28b906c426008003804ce3e3bd0d610380121c20a1103c79040405290601463f21d58fd4826453000051007a40b054800800830e,
0x435c03600080e441a24106908fc1e245a047114830c44a0a980ec00024900b9d4c00403d20680002882461a30d386ac13d209006448a1ba11f90f048243b0a0002448643d124805c28644e3a9800807a40d000051048c13a09f04f081e0090a0854827e0f709e83d82761230a19138ea600201e903400014422390380a4517,
0x42f64050d18fd034e40905290607683fa159102077e3ff1db8fec7663f91d78fdc75a3f60001c7c14234c13909d04f027d20a800406e21101c831cac41ea22f062089c08d122006427c40f11f90f048243b12190f4076000124805c28644e3a9800807a40d000051048c34a1ad04f027441300c89143322430cc157c280557,
0x44441790de85ec80a78720380002ec37813909d04ee07120b07502f001223e03242ea0f20b982282e206f0b781b80e045a03581704ee0952c481e4b161080bb81b4624204003001868a01525882b86f20512da83386f60392db810c6fe0662dd846869e01a25d85e471603a2e382cc7000312de06d49720110d6115835601e,
0x402417b20280002ec1780ba05c82dc1701f9000c14a4180518fc800009e0500fc400e06f1f880000d806a03810581b616e009125810817122885cc56406a00381c482c06d04105e437a175111162812a58608385ec80a0a520c1e1c80e06f1f880002ec3781bf0e4c4e427413b90641f417200911f019217103785bc0dc175,
0x40005c41c491403fe2b22040000b8438721f09d45644080000e10b8242b0158ac88100002df0e0c85403115910200003802de908c0cc2b220400006fe5ba21000705644080000df0b7241f01c8ac88100002db0dec83805115910200005b41bc906c0ca2b22040000b64377203022c4fe40600009d04f427613909e04f8405,
0x41424b1236033475a3f6000027cb6a4b11fa81ac7563f50000284b6646b0428eac7ea00005092bc8d421b1d58fd400009f2d992bc8a603b209914c000009187102021c2b220400007285d123381e85644080000e48b9e46309c8ac88100002e50e3c8c410d159102000038c2e4915c0742b22040000b8c38b22909dc564408,
0x47f211a1d98fe40000a12dd91cc2323b31fc80001424b723904607663f9000027cb764b71fc033c7603f80000284b704b423880907603f800016e013e47000b0ec07f000025a027c7ee0431d78fdc0000a12db91bc4383af1fb80001424b3237052075e3f7000027cb6e4b31fb033875a3f60000284b6a46d0570eb47ec000,
0x477a3fe000027c9825c51fe86d87763fd0000284b8647910e8eec7fa00005092fc7f83961dc0ff00005c004f91e05403b81fe000097809f1fd826c76e3fb0000284b7e4770bc8edc7f600005092ec8ec06c1db8fec00009f25d96fc7f41b51da0fe80000a12de12e08ea0441da0fe80005bc04f91d003a3b41fd000097009f,
0x40000a12e592047303c320080001424c724006dc786401000027c98e5cb200087878040000002849885c823f8474780400000172013e47e02e8f00800000262027c7fe0b31df8ffc0000a12e391f42363bf1ff80001424c323e02c877e3ff000027c9865c71ff0e5c77a3fe0000284b8a47b1510ef47fc00005093048f42a1,
0x42e64881109e1c80e00013a85cc90e3ca3c3901c0002730b9921856278720380000e017113a921479278720380004e61712420f20f0e40700001c04e616f2020528790404000174013e4030bd0f188060000509328b9c4830688f188060002e7027c90401b1e3100c0004ca04f90087323c4201000099009f200887c786401,
0x444a78720380004e617924906f0f0e40700001c02ee27b24886ecf0e40700009e42ee4901121e1c80e00013b85dc91e17d3c3901c0002750bb923844678720380004e61772468f34f0e40700001c02ea2792460888f0e40700009dc2ea48b1e61e1c80e00013a85d49143cb3c3901c0002730ba922456478720380004ee070,
0x43543f322a86bc7e6000187828469645122882948300002c581ac2e244f227829483000013e81c035a34823f91048820a520c0000ea403c0d58d7c4e427a13a01c47e02263dd8fc00002af0d692587a80a520c1eec7e00000d58abc80e0353c3901c00027b0bc92542fe78720380004f217924a05f8f0e40700009d42f2493,
0x49285890b409e081227720c85dc0da312102001800c37920d96d48da37b20e16dc8de37f21016ec8e638b229171c8fa38021196f08ea4b900886b07e61ab00f0000e3e0a11c98d304e427420a90144fa41513d82d000071f0508d304e427413b09e0812458052906000030f0d580247e8456052906034e4090d18fd00001ac,
0x44824150c605c07e447c06485bc0dc07022d01ac0b817924985d4914173243962426627420a85dc0da312102001800c37920d96d48da37b20e16dc8de37f21016ec8e638b229171c8fa38021196f08ea4b900886b07e61ab00f0000e3e0a11c98d304e44090c685d07e447c06485cc11417103785bc0dc07022d01ac0b8179,
0x47262720b790607ca16e1f909f420817924905d491217324305c49085800818000ea41761a204ec4862732048f8c2dc3f213e84102f24920ba92242e64860b89210b00103139102469a13e2aa8c502ee06d1c9118cb9c48326580346be41a1a2805496246c01d80006860720d60fcc35601e25791a800075238f8284276037,
0x46ec3861be85d48b041603683280d60680388200904048240809c8f60f90000dd86fc37d0b9915826427820289dc83258401b09f488227524281a882c06d04081c410047e03811ec13e17703689ec1681ac1f986ac03c00038f8dd86f037a1bf0e4c69037d13905c48aa41603582100da04203881b892e0db23e011c000378,
0x469e01a1bf90806f641c1a380a06f241b1a280546ee4061a181c8696451263920098647c26091e8b8647925d91d8b764732db91bc96646e2da91b496246c2d991ac95e46a01d80004920173a9800807a40d12386e02ee06d0d60fcc35601e000051061e71f050916882c06d1c381ac0d007104012283b04810eb11ec2ae000,
0x47fe35e00693288040000a2091835a09f03685c48120c923e87500e04220bc0fc82ea4580b991582e24550b790604e64091be107cb7047125a80146920322a884bc484019120905448a3181c9118caba28e2e7120c06c00126580340721a81af906847e17c22c05548900d709d104c27a4121ad812c6ae0251aa815c70e43e,
0x404e03b0001d4c00403d2068df083e5b82380d300224b81fc8d7801a4ca20101c48ba34800292d07ee0000a209184f41ad04f81b42e6415221891488a2432220d5c04a34f00d0d1c0504c31ff12ec7f44b31fb17188a45be21516d883838a0350e0807a37a040923817848606c91f80e003b0001d4c00403d2068d600b04c4,
0x413e06d0ba91548385b71fb0de812e4b201416082620000d6827c0da27d1a390688365b51fa8de00664b000a960009a34422584e882613d2340d6c09634f00d0d2c0444c720012ec7f44b71fc09f080a5ca23116f88545ba21009e426438e08b8e0807a37e065161013027724409d490e273243124817a4860249208090481,
0x42882461a48d346be13a1a3125000203908800dc0645620f4954425e2422218d1c8342452228d6c096357012931c8004c31ff17288c45c622909f080a38e08b8e280d427924609dc91627524509cc9124920c792381b403b0001d4c00403d2068d600b04c41ff8d7801a4ca20101c48ba34800292d07ee0000a209184f41ad,
0x481206c20b01ac8c217921101c48ba35e0068d3002234800293288044b81fc92d07ee09e1f882848b41ac1f986ac03c27b05a05dc0da2470dc00ec00075300100f481a0000a20c3ce3e44200080e427a03701e154420044d010891003224321e84f881e23f21e090488413d22500ec00024900b850c89c75300100f481a000,
0x488e40e000051001224604f8d2468e13a207800407213d01b85c4aa21002268084896124122006448643d12090ec27c40f11f90f0076000124805c28644e3a9800807a40d000051048c3491a384e827845a20784f41ac13f0a709f483434624a04ec89634500a92c47ea5b420d8de008447c02385b87e417522a85cc82a171,
0x42a0106007842c29810d0a6842416a13a20791fc10258304b8dec8385b71fb12c80501432271d4c00403d206843c0182af24b0d2000a1ac1f986ac7e80082059c7c8844b41fb800028830f123027c0da347218006448a164121858ca944321a110c027e124120834847e0f1225054c27845a01d80004920173a9800807a40d,
0x49683f71be107cb704701a600449703f91af00343583f30d58fd001040b38f9108994402000051061e24604f81b48780270b90fc89000980bb9244b0a0e70000df40da17018a05b82f00700ba09ec87640513b923c4ea48e0bb022455e4960d60fcc00014238f06a848c27213c09f04f440f04485dc31c27b0828c48348417,
0x40d827a218103c4fa04d13d90ec2ea0fc13c84d491a1132c8833071245003883242f22dd0b7811c4e61032e28ff48fa0422c080cc9800571bc906c6a81732da8fd462a0c601c000496001520c116c06e0411a2112c21614c08685348c601f22c05542744941a390c02e240901d800028644e3a9800807a40d0878030690005,
0x40da43c0a19138ea600201e90343563f4004102ce3e442000051061e24604f925c30610a22d843439641d0b7906418c4291048c602b431405c8c905d448404192000d049014e81a882c07122e85d811210f0060abc92c34800286b07e64b41fb8df083e5b82380e008465bc23a0e308ae5c823f000028471e00486a848c09f,
0x44e60c02c70990b140c42c3030c2ee4542bf03902f24951bb9018b6646b1bc906cb6a46d0000c3c0120a118b8c6c63e39313d90f07e41750ec05cc09048b14d920c28a1712278dfc8405bb2398e1c87c5c323c80001421780bb161cb1658f0b701ac86041603891780d646113a81d84e60c00bb9150afc0e40bc92544f4430,
0x427a4121ad812c6ae0251a7806868e0281a280546ee4061a5914498e48026191f097647625991b896246c2d991ac1403f104f925c0760000a19138ea600201e903421e00c15792583583f30d58fd001040b38f910800014418789188603f20ba83c82e608a0b881bc0e041603590c02de41803681fc4f20c213b83044ea076,
0x482e15020c116c20c00f08687382161cd084873000010e00486b448e03703805dc4fa42e2288150b3602a03510580da21313e10140e214b23d062c4f249013b923c4ea48e13992342ec08913d90f072446318f081c63428118b05b8b9c48321188b883e18420d872099600d083003c6be44b085853021a14d08482d4274413,
0x46bc49700004380121ad123828406e06b13e92608c639302a173890659b015132c01a0000d682840d627d1af125c9065cf231932c01a3930420d7c0b4497047959c07c32b09e10b88a227c20289e492027724789d491c273246800021c0090d6891c4f40a101b81c00d6177220910469203223f0638aa2074189069062a0c6,
0x4b8e47d1c79188b964810bc90880000a103801ac2ec27924d00242821c409e835827e14e09d8fa02dc3f20b8913c2e64880ba922cb140950a19138ea600201e90342f2422000051048e07003585d84f827724c907c6fa0362dc11c4b0a02925a80146920322a881d062a0c620c116c21a1ce085873485e13c19500f8acc05a,
0x47e61ab1fa002081671f22112bc8d40000a20c3c4f40a103601c08580090a0871027a0d609f85382dc3f20b8921427642c0ba92282e64870a19138ea600201e90342f2422000051048e37603805d84f827524d8fc82e60bd0b882f02de2e5249845891e11424688602ea48c2cb0cbcb241092c804d47124502e291ec716452,
0x400014418789e81424981f905bc24c1790ea05d431a17307d05c431847a04011f01921770a580004f43761a20de00e24411f905bc80817524485cc90c17124209c880a27524d89e493427724c89f493017722081a882c179211043c01837720316cc8d603600080f481a03b0001d4c00403904b15280e62462180d0c0e41ac,
0x47244632e712080e245d1a400143583f30d58fd001040b38f91089683f704f0fc414249823d062c4f840513b923c4e648d13c92404ea48e000051061e27a0bb8dd885818b0bb10848f621303610b00e24411c591486fe4201bc906c68a0151bb9018b8e47d2dd91ccb6a46d25891b0b6646b0d60fcc3563f4004102ce3e442,
0x492027724789d491c27324680ec00075300100f481a10f00615280e62462180d7801a4ca20101c48ba34800286b07e61ab1fa002081671f22112d07ee09e1f882849300000a20c3c4f417724e114406c00121784f0072096195023c68607724b0210afe29503510580da21301d8000ea600201e903421e00c2a501cc48c430,
0x427e021231010489803c0a0919006c00109e90e807209601d800028644e3a9800807a40d121858c48a1642a501cc48c4301a400149683f71a600449703f91af00343583f30d58fd001040b38f9108994402000051061e09f1a110b027832a01f10b88a256602d00d800203904b0d0c8be4af22996c880c37621609f080a279,
0x427c13d22f863c2e83f2249845c2e64561c791886fe4202e59000b763f8263012c96c0221ad08486940c70b785382e21c322f062089c08d1be107cb704700001d4835a09f0bc05d80da0391bb09f027e45120289e47de27724589cc9121741f905c438a1730a785bc3880003a9091c4f41780bb09f04e814121d002427601f,
0x499040125c0fe49683f704f0fc414249801d800028644e3a9800807a40d223903821e00c0d60fcc3563f4004102ce3e44212310c000014418789e88c00c618a118083045b084003c21a2c7085860c20e2bf2168d7483a16f1940c706301022b20dd4aa81722308b648a205e0d60fcc3563f40000c3c21c0091238d346ba039,
0x42121cc1c491406f241b21784f0b8a3fd2da8fd465403e260015c9600152b304446a81731a2112c8c601f22c055427400909e917c27e4510a090e84ea49b13e81dcafe07f1bb90180700012d9914c06e0eb25701c868442c03610580d64610bb92702f242203891747244631af00346b82fc1a600446900052e71208994402,
0x496246c25791a80760003a9800807a40d08780303583f30d58fd001040b38f9108a9407312310c04f4460224035c00014418784ec14245120b01c48bc06b23080002f017613909d00d809f200808896e3f81a501f8b744202a901d46fc41918b05b84ec40520d87204f2135139840c20c00f2c88330b0203308687382161cd,
0x4b664531bb01fc95c072036100468442c0d60fcc3563f40bc92542ee454004102ce3e44213983004ea0762bf03904f4460000051061e09f21e10f063c20718d0a0462c16e21188b883e18420d872020c00f08688a82162bd08484848282031c9118c6221652e7120ca9a289265803406c0011af912c0720961a28054686072,
0x412c54a039891886034303906b07e61ab1fa002081671f22112bc8d40a01f8827c8780000a20c3c2164531f905c40de16f03701c082c06b01b05d48b017322b0df083e5b823892d400a34901916141ce55103a05e492a37720316cc8d637f21016ec8e638721f170c8f20000d6891c4f617613909d014206c01b8c50858406,
0x401214116892e402213d0a9915c6da34d09f112c6c455a12e162426855508115383c431e1038c642de3120d2108c58041c0c1905c45614322705e492a27706089e418413b2288d1c0504b32370d4c5f04bf1fe0c5085817722a09cc18027503b01b40fe57e07209e88c037720316cc8d603600080f481a03b0001d4c004039,
0x40720961c591486ee4061a181c8b8e47d2d991ac95e46a0500fc413e43c13c83084ee0c113a81d84e60c00bb9150afc0e40bc92544f44602a501cc48c4300d60fcc3563f4004102c21e00c38f91080760003a9800807a40d000051061e3fc20f8df486a5b823881c082c4b500281ac0b834901e0e0084644d01096f08ea13e,
0x469e01a25d91d86ae02526191f000014405086b42f027b01b891c2ec06b18a8418828439084848820e0f40049020e3e006003802c00030e18a90607e847f2e4915c98a0581c684546b22910351058b2a32d2b08c6c0e24141928824646286214072c84c1ca086003c216453084848820e0f420c831862842c01b00040da07f,
0x48fa177248800061c0a10bc09ec0e006b2c290982103232180fa82740090b70fc827e1250ba836828223d09e82382e244f22986b891e11413e87d48b61402c50310aac0e22c904d8abc0e318d016464446620f01580080040b99194210439001916428644e3a9800807a40d0049020e3e006003802c61e3fc1c59148b8e47d,
0x4acc05a19581006bc00d0010010994483002905cb9e4632c090dc72641823e011c01240838f801800e00b1bc906cb6a46d0000c381421ad13909ec06e247038161485c1080b790f008e16e1f911f486e17506d05c417858020b85cc83c48f08a001000859209b000c5080092041c7c00c0070058de48365b52368e2c8a45c7,
0x485e04621202788280200831050b0807818a10b00d44160bb924428644e3a9800807a40d0049020e3e006003802c61e3fc1c49140b8a47b1a2805496246c1aa815c98247a00005101421ad0bc01b04e427413d80dc48e070228920cb9e46326580347260541af8168b3610a2b380f80000a10d689ec06e2470358ca888403e,
0x448c42c1f905dc0be1750c685cc1f417103785bc0dc47a04011f019237720316cc8d637920d96d48da00018702842f027213a01c482800909e8fb027e44c0b80fc82ea0fc0a088f02760d724688608b228e2248a24b201f32ae07a0a9816513e84106400ea18800b0b004170b9907800800400181006544420b790f0212121,
0x48b61060078d7c89610b0a6043429a10905a84e882613d20900ec0001432271d4c00403d206802481010f006084c01071f003001c01630f1fe0de48365b52368e248a05c523d8d1402a4b12360d1c0504b32370d2c0444b72390d3c0344bb23b0d5c04a4c323e0d6c0964c724005dc9220000a2028435a17813901c00d627b,
0x489e0c722c85cc8921a80a19138ea600201e90340001441a20d1869435401c90c00f831b062148814a58b227883801c1701f9084414c20d0b105d41f852b055123443032321816403e658403c0c801d417320f0c5040a004002000c08032a08516680a816f20c0e488c65ce241882c06842f023109c46042404f132c01a418,
0x406c00101e90340760003a980080724301a2805496246c1a380a096646e1a5808896e4721aa815c98247a03510580e24141878ff000014405086b42f006c13909d027413c22110144fa02913c84c84ee0e62c200d86f841f2dc11c496a005000028435a27213a01ac4f434821e002427a15309f823428223c09d835c89620d,
0x48ea27b22892e40222462090d348d034f00d12ec8ec357012930c8f803600080f481a03b0001d4c0040392180d1402a4b12360d1c0504b32370d2c0444b72390d540ae4c123d01a882c07120a0c3c7f80000a2028435a17803609c84e813d21e00242820b809f808489803c1a410f04f6451123104c28644e1ad812c98e480,
0x461e3fc01b000407a40d01d8000ea600201c90c068a01525891b068e02825991b869602225b91c86aa05726091e800014405086b42f006c13909d08a649a0bb92400000a103801ac4f241920c85dc91e37920d96d48da37f21016ec8e600005089c84e839313b913c93217724789d880a27d03c89e42d058802e0e008465bc,
0x44163091088c2041e064084105ca522082938d54a3e07b002001000644819087cc63e26418b830c624323004902042600838f801800e00b2c08c80b041302c207bcb0e2622c78ca0b2232a0000c384ea27b216114448c42c13d10144f241913b913c7244632e7120c4fa49726580346be44b09d110827a43c03510580e2414,
0x42f813a20984f482416e1f9091c93617124281a882c07122089ec85827d08305dc91c17524505cc90e582098092402e75300100f481a30f1fe0ddc80c5b32358de48365b52368d1402a4b12360d1c0504b32370d2c0444b72390d3c0344bb23b0d5c04a4c323e0d6c0964c724000002880a10d685e00d827521e003841a09c,
0x400a349019120417255103a00001421ad01b81b42ee27d1238c508a202c20a0080008004083003c21a0f5085823000641008491988303f4004902021e00c38f801800e00b0000c3862032218c8cac62a44804001c080847b09305b87e417724685d491217324305c49080001bb05e04e644200c89147ce2411f2090c7cc23f,
0x48ea58903c92e40222462090d348d030f1fe0d3c0344bb23b0d5c04a4c323e00d800203d20680ec00075300100e486034500a92c48d834701412cc8dc34b01112dc8e435502b93048f431103011f408437920d96d48da32307e923c0d438b229171c8fa0000a2028435a06d0bb89f427a45420f8df41305b823896140524b5,
0x400a02c2178118828020083003c21a0f5085823021246620c0fd0628451004902021e00c38f801800e00b18881808fa0421bc906cb6a46d19183f491e06a1c59148b8e47d0000c381421ad01b81b42ee27d123917c8c639310c973890659b015132c01a35f02d125c11e56701f0cac8903142288c602b44840658e008465bc,
0x46f241b2da91b46fe4202dd91cc70e43e2e191e47164522e391f46b604b263920006c00101e90340760003a980080724301a2805496246c1a380a096646e1a5808896e4721aa815c98247a13991086ee4062d991ac00014405086b42f02741fa118c7262192e7120cb3602a26580346be05a24b823cace03e1958100004004,
0x48de0000a2028435a17820a010065408f001001092c43600280b072446321781188280202e7120c20c00f2cd80a899600d08482d46be44b085853021a14d09d104c48e45f09e91504f840513d92444f226313b841c6220600bb1084b1e29c2c382088fa04203890500d84530a191380124080878030e3e006003802c61e3fc,
0x481010f0061c7c00c007005800061c32600184182104411f905dc24e1750c685cc1f41710c605bc0dc47c06480006f03100bc09c80e243c04011ec48a07021100006843760bc905088207021109ec92a17820a0d1402a4b12360ddc80c5b32358de48365b523680002880a10d68fd012e06c21e16082602741fa0dec8385b7,
0x4a4628010682704160f0213054483c056004902042600838f801800e00b0000c3863432200184248a600e108829841e0a52958a14a46280106827084c15120f0158210441105878020e046299082885c040004902042600838f801800e00b0000c38634322193000c656451162042801e42b1ad043423c52e053884084a009,
0x400014418c0d3469435a09e04e887c02a13e10146be44913a92144ee0e60b80fc8b080360ba91602e64561c390f8b8647913c90640d441603690846fe4202dd91cc0e243c18880dc96246c13991086ee4062d991ac6f241b2da91b47164522e391f400003c05086ac2f016e0bb166c4f437d22a00384220a61078294a56285,
0x400437720316cc8d637920d96d48da38b229171c8fa39223197389064cb0130cac8a231b01792ec8ec323018130c8f8327070131c90000200200248100070058c3c7f800522306a87e61ad1fa00002880a10bb0d248920090a0890027e08d22f884889e0c701c000406e13e2aa840848c41301d800028644e3a9800807a40d,
0x4176171038921010638021196f08ea4b90170c6421e521097083088e71f003084432e5291418c841fc4c123d109013c10622084248a631400812d08e25b920f8df48a816f20c09ec21459a02a01a882c06d2108dfc8405bb23981c487831101b92c48d827322105e482834321900ec00003d206911c81c54b21f892402e753,
0x47e61ad1fa00002880a10bb10e08d224701f0d6052456608880e087014322711301b045c16b118c03e3442258d780541410e811201ae13a21f0d2c1285870a2920809035b074165c22c38f231172c90249205e84f48d034c03c8d3c09c27c20289e483227722789d426658802e162c1dc38321516fc8ee48602485c87e4175,
0x487831101b92c48d816f20c09cc88417920a0d0c86403b00000f481a447207152c87e24900b9d4c00437720316cc8d637920d96d48da39223197389064cb0130cac8a22110cb94a450632107f13048f442404f0418882327070131c9001092298c6c05e4bb23b0c8c0604c323e0008008009204001c01630f1fe001488c1aa,
0x41dc5870a28d7805434c03c924817a486024920809027c20285c87e427722785d417617103889d426648404196200b838021196f08ea4b90170c6421e521097083088e31400812d08e25b920f8df48a827b08516680a827920c81a882c06d2109c7c00c37f21016ec8e638321516fc8ee38b229171c8fa38f231172c902071,
0x46f641c1bc906c6ee4062e5920498e4802e391f498647c2e291ecb7e47725d91d8b764732db91bcb6a46d25891b0b6646b003802c0124081a190c807600001e903488e40e2a590fc4920173a9800861e3fc00005101424190d500e000234922480dc08246300f91301b013a21f04f48d035b0740d3c09c34b04a165c22c58b,
0x468a04d2cb8518b260532c88330b160692c38208b060972c080cc6bc02a03610584f84052cd10d80d608413d92444f249013b923c4ea48e24b823c2ec4381c9118cb9c483265809865645103890f04e64420bc9050004004193838064603018d80bc62203700291183543f30d68fd071e4621c591487124501c190a86fe420,
0x4b7847404f0fc414241900005104fa27201b8cac8b65880d585e00da24520911a069801109e104c3583f312380f835602601d8000ea600201e90349703f9265100813c3f105090640001441a50d68ace13a1a70ca87e841309e904848e03e2b3016806c00101c90c027644b1ad83a06ae0a81aa899869e04e1a5825068e131,
0x49863fe2e311487140532c902a0b0a0291ab05006920322af0664aa2100155867c6f841f2dc11c055213815386887244632e71208afe0e51a190c807600001e903488e40e2a590fc4920173a9800855e4070020010012408001904021e00c38f801800e00b1878ff062801025a0fdc63002e25c0fe42ea0bb242032c700423,
0x44920173a9800807a40d004902021e00c1098020e3e006003802c61e3fc25a0fdc9703f91c0108cb7847404f0fc414241913985acb3410b11f87acacc05a13a85a4b1610800005104fa35f01b8d3865613d20a10b42ee2490b7906091a1131bc906c7124502da8fd4b8a3fd1900be496003726010986204480849198646030,
0x48240532c902a07164521ab0500b8e3fe2af038c98403019102a8a540a6108003841603408310e441e0a510682fc21205629181f083e05918d838848c01912290480d84160bc90880080040388fc000641013d867063002e18a00400d605c0d50fcc4861982c481e435a0112ab86b869a46812083488b408e2290618076000,
0x48a228b0a19138ea600201e903461e3fc1c0108cb7847413985acb3410b09d807c8c404118a00409683f72aa079c63002e25c0fe413c3f1050906400014413e8d7c6b403713a04f048e1ab0028d3084200e10580d041a1620831090a560aa08491980124081098020e3e006003802c41e1df108829c00030e18a8014a5c322,
0x400c0070058c3c7f84b41fb92e07f209e1f882848322750b4962c21024620984f482832a1fa15980b413b00f91880820000a209f46be34a1ad00dc69c1ab213014cb240a81c591486ac1402e38ff8abc0e326100c064441229781f464e19a2b188440d841622f09008b423d0388fc028000913d86700d605c09f8550b12079,
0x40820000a209f46be34a1ad00dc69c42101a082801c10621c884414e20d05f84240ac20f03214bc0fa52303e107c0b251f03d8c9c33431b0710c5c0ea563108955c35c5531b31178310452092913811a13e00485043a44500760d30842004002000c8203180170c500201432271d4c00403d206802481010f006084c01071f,
0x48420000a209f46be34a1ad00dc27841400484f40bc13f01091401d844c01e0d30022348002850c89c75300100f481a4b41fb92e07f209e1f882848320000a200dc2741400d68fd001214105c04fc04244c01e0d2000a1ac1f986ac84c13d20a0ca87e81432271d4c00403d20692d07ee09e1f8828483256602d04ec03e462,
0x43565882c2104c82c0711f801b40d206b01b09ec0f02750980e0c854585014960c20c5bf1fd0d240783470b892e805e44d010912c24831a12d04f8012246209850c89c75300100f481a37c20f96e08e02730b5966821658a027155851a31400812d07ee09e1f882848321aa1f986b47e813b00f91880821410c3914851834e,
0x4b7c42a242032c70406903610582f24220388fc04ea1ef3a9800807a40d155867c6f841f2dc11c055213815386887244632e7120855e4070020010012408001904021e00c38f801800e00b1878ff0654026265100862801025a0fdc0d605c1c0108cb7847413d867063002e25c0fe413c3f105090640001442bf0d7c4e458b,
0x484223f0f584ec03e56602d11880824b81fc8e008465bc23a02787e20a120c95fc1ca34321900ec00003d206911c81c54b21f892402e7530010c3c7f82730b596682160000a209f46be34a1ad00dc80e0600bb10b48fa0420b790606f241b2da8fd496003718800b082802008310e421205620f816463602f25d8fe82ea0bb,
0x48320000a209c84ec27818a8d242f007120a04a490e0ee0bb118400009f0bc0c6c70458b035904c7f44ba01796f885431a12d0e080d224600c81b082c24309781c48ba5500190d2005258420989ec33806b02e16240f234d07609041a445102f04f082831801706a87e61ad1fa091462c1410c3955851a452146162809c34e,
0x406e2100070c801d4310016082c06842404f105004010621c883c14a20d05f84240ac52303e107c0b22130040010008009204000c82010f0061c7c00c0070058c3c7f832a013132880431400812d07ee31801712e07f209e1f882848320000a205e00da1ab18d108485827421a89e88ba30f1fe0df083e5b823802787e20a1,
0x48365c51fe96d47ea4c007f12c006e3200750c4005842404f105004000004f85e00da1ab00285c02e417608390987e417305e85c417849308b923c0d438f2310e2c8a417507e05dc0c016f023972c8005c71ff123422647d02113181c04c20180e248a037920d8c980fa32205517147fa5b51fa94b814e52a05313001fc4b0,
0x42ee1290b981242e20d924380f470642a2df8fe897402f18d1084008004001904065402618c00b862801001d8000ea600201e9034012408087803042600838f801800e00b1878ff09683f725c0fe49944021c9118cb9c48204f0fc414241900005104fa17803801b43564381f905d41f816f023923422647d0210e248a0379,
0x46b60e81a582506bc02a2cb8518b0e0822cd10d871e4621bf908092e0db2e59000b763f80b70fc898c0e025b04a868e1310ba836864c07d18b01ecb0609724781a8a5c1df28f01906f641c1c5914841c00e2db8fd8b8e3fe108865896419126100c0a4027f18904e864446610682704160f020e82d882c0f308410e420e426,
0x4ea43491af84f006e42600f918808213a1fa00d800214123200e441c24508015383c45500b3091811227b08280ec00014322700f481a71f003001c01630f1fe0abc92c35e006932880409e1f8828483214500506b07e60003a90d243543462c10c542ec313208110c48a1ea12381d44861012b18440aa607e01c000406e407,
0x400030e18d8c54624316002910411224703a89ec18614322700f481a71f003001c01630f1fe05140142af24b06b07e60003a906a8b0c5520bb0c5c87c4202dd8fe06fc08225b0088b0c09404f0fc41424190a28028ea62a600009f40da1ad1a590f001214105c04fc04213b00f9130078462020850c89c03d2068514014000,
0x488244118b90f86264100020010012408003802c0064461878ff028a00a0001d486921aa1a31608b0c55218d8c542ec4470c204188b241e1a9802481071f003001c0160001870c6c62a0032230c1c42000e2910d5041603420f861020c439107819041a16008483cca3e07b28d868c82e13a004902042600838f801800e00b,
0x484c35e006932880413d22500ec00003d2068d300224b81fc82787e20a120c85140141ac1f98000ea434903686a868c5821a5161863631521810c06aa0571a280549823fd2588fd4b884502da106c7101131bc010891824923e01806400ea18800b084809e20a008013c3f1050906400014403686b468c0391a500142ee107,
0x499440213b841c0e245d1a400143583f30d580409683f704f0fc41424190a28028ea601838f801800e16c13d830c0003141918c5c6365860bb911c16a13a24a091c1c410821c955c1da1072208d3c0344bb1fd16f885438201e92182521762238010008003223050c89c0092041c7c00c0070058c3c7f855303f00e0002037,
0x46283231908c5c636586222110c48e07512291144864442a981f86ae0251a780680700012618ff89763fa01b9098b8c4522df10a827a44a1c501a870403d1a390680d84161a582500d606813e101491c0fd24082e490c12913c92404ea48e139923407600001e90346f841f2dc11c069801125c0fe46b00582620ffc6bc00d,
0x47fa27908489d43e84c002b89f41285930298d5051e34a03f0e2c8a4038000971c86203701915703d055e07195440e806c20b091811255221f01ac8c217722385e484407122e89ec18627708380ec00014322700f481a2af13916e08e034800286b07e61ab00812d07ee09e1f882848321450051d4c03071f003001c2d8000,
0x48321450051d4c03071f003001c2d800018a05e482243e13e904400037d1a485e489201f09d0fd08c40410a0919006c00101d800007a40d1a400146bc00d26510083583f30d580409683f704f0fc41424190a28028ea601838f801800e16c0000c504880382238ad80e042200009f02f243e06616404ca38922809c880a5c5,
0x484a322212051401432c2060c3c81675300c043c0180090b6842424410707a1c7c00c419102801c2d80000028c508a64941a3916827614c09e8ae028644e01e903428a00a3a9806000071e0858d2469a35f123111c88e03903f09142ce00018a0d28aa644f2248df083e5b82380d2000a1ac1f986ac0204b41fb82787e20a1,
0x482c06b03401c428e48105c92601b817620081b410437f21016ec7f04b60110d2889e55203a891888e17920889d44c4273130961888835e0068d3002234800286b07e631a02c8c584fc3942338df083e1ab008107845a41a0e497408064ca20112e07f25b823812d07ee10a22d8c8041009e1f8843423c5280cb8284832210,
0x428a00a0001d4835a2470bb01c04f827613d09c84e842522f09cc4c2275216161818627a22e8c3c7f81792248df083e5b823802787e20a120c800028834918b85d80e241104a09f08b85870a289ec92206a20b01b419407121a92085bc27924809dc91e27524709cc91a37c20f96e08e000018a827c2f03171a58df82ee40b,
0x490a17524515fc0ec06c20b01ac8c209e1f882848320000a205e048e17603809f02e4275216802427e14e09e835827642f0b710b42ea48c2c485a0b0a1322bf83084f04050a090e828644e01e903455619f15484e0b784741538688b9c48215792580d841603591842f24491be107cb704701a400149683f704f0fc4142419,
0x4ea60ef12483840005530d680e08223f20b790102ea4890b892104e442513a90b42e604813d830c4ee10713e90f09060ca2c382080d841603890440d64610bb902c6fe4202dd8fe096c0220bc91246f841f2dc11c069000525a0fdc13c3f1050906428a00a0000c54ea41ad1238c5c69642f09311e815a16e1f90dd8936171,
0x481a71f003001c01630f1fe05e489237c20f96e08e009e1f88284832145005000000a7521570d2448c3780840d186261aa0bb10bc85e3160f29d4c1de2490708d280fc038208800062a5530d6891c86a01f09d0fd08c40410a0919006c001122859c07600001e903469000525a0fdc6bc00d265100813c3f1050906428a00a,
0x47ea4b000a8d1089644b11b8c508a603b000050c89c03d20680248102130041c7c00c0070058c3c7f82af24b0d7801a4ca20105e489237c20f96e08e034800292d07ee09e1f88284832145005153c6260000029d4835a039123090c27640120081b4066273191160082e58403c09d485858220809e8112314229850c89c03d,
0x48004c60258e2c8a45c71ff02787e20a120c85140144c2012800000a7520d68d2c48c35b1a38d5c2ee41702689f08b806a20b160486e27b24881b408407120a11f00c027924809dc91e27324685d885e1ab0c88c4834651a0b012cc49e310016083001c3471b1882c06841401008447c220f1ef841887210905a8de48365b5,
0x48e009e1f882848320000028510692176038903c82452f03e8c8c1fa327126923c22849308b01a882c596074164815006d20d09f081e27b24886ac5e607120a0c5c81627924809dc91e2732468c508a614322700f481a71f003001c01630f1fe05e489237c20f96e08e034800292d07ee37f21016ec7f04b60110e3c8c45cb,
0x40fc03820885e489235e0068d300223480028c508a623f0f189043c82450b3850c89c03d20692d07ee4b81fc932880437c20f96e08e009e1f882848321450051d4c1de249070800000a5530d690487e41750ad85c425016f0ac85cc83c4910bc120428827a22e9c7c00c0070058c3c7f838c22b97208fc1792248df083e5b8,
0x48241792248df083e5b823802787e20a120c851401475307789241c2000002954c69234f0bb10047e41750c785bc1ac173024124c22e17120489f487848306501b082c07120781ac8c217720b8d582e845a04704f087a34624a04ec80238f231172c8004c60258d682205620f4890803224721a8dfc8405bb1fc12d804434a,
0x400003d20680248102130041c7c00c0070058c3c7f837c20f96e08e009e1f882848321450051d4c1de24907086a87e61ad209154425e5560cc15883d2000002954c48634920890a8b7e3fa1c1104c97402f000027c3561782c581ac63640f1fd16f83424ba0178ac086831a21089f487006c20b01c481e06b23086a87e61ad,
0x489c03d20685140140003a9090c8c840f231172c80038e08b13181c04921268c980fa52e053884001c20b01a041887220f052883417e10902b148c0f841f02c8c6c81e06a20b01b4870596074162809c27c20289ec92207120a09e492027724789d491c27324685d880235a0880d381da03800080dc0641792248c508a603b,
0x4ba040304f0fc41424190a28028ea60ef12483843543f30d690480000052a9890c82e41603690e02f2422000051035627d03501c08282e00bc11782ee14b24285dc7004232de11d000009f13909d04f434d038901c80e35e1bb8d6c6e834b145118848245f11f913c30a0000a2159c4fa03709e904c87a13d07c04ec312143,
0x48ae5c823f02787e20a120c80000741440a11544ab25612b385e47e01b001b00046c224e01c8de02f045e0bb852c6be3f024c851c0e0414232103c0d603613d81e04ea1ef1398c90b0a02913e10d056210c1a49044acc31d18a114c07600001e9034ad04271961030e3e006003802c0124081878ff06f841f2dc11c0728467,
0x45d216f174000071a3251bf05e00e04902088fc82ea15b0b983ec2ee0ba0b884a02de15924885e090a17724085100003151be8e0471a178038903c0121410ab04fc47613b16804f482645d1b991546d60360008d6449835117100e46ca4910bc122453427c21f0d2489207021100f481a37c20f96e08e038421597008f038c,
0x48e838c22b97208fc1791f800ec00014322700f481a5500b30c508a655812d8c704a44bc1fd95804ba32406f13107fe5660f60ca804c4ca20102787e20a120c851401475307786a87e61ad209091803224907089043c82450b388fc3c624320b800000a5530bb107819448202401b082c1721f901ac53a17712585d42b6171,
0x4b9047e2620ffc9783fb2de11d0b7047004f0fc428644e050906407a40d0a280280760003a983bc4920e1122859c4821e411f878c6284530000014aa640121304f48d00360008d3c80203903f0d7840434c0fe0d2021834b19c0ac086827d20a01ac8c25ce24116ec7f04b60950c583ca0712078df083e5b82380e008465bc,
0x46900291af00a827a4132c200d8b3405401b00040d441401c81f84f840513d924469640b13c92404ee48f13a92384e648d0bb10780e240f0bc8fc06fe4202dd8fe096c12a2b307b0ac025d2ac096c62c1e52a8059848c019121905c65402619203786382520d50fcc35a4121c9118c7184571c0108c6f841f2e71208994402,
0x407000101e90340760003a9800806e3f0000001428817713e81ac35624720584507164522c902a0b8e3fe1ab050491c0fd26100c0abc0e3000027c2ee27d03580e43562471918fec84c13d20995980b47530010d7805459a02a0e488c65ce2410d2005258401b0df083e5b823802787e20a120c800028827d03580dc7e0426,
0x42ee27d03586ac2764120be04e88b423e00c84f411c24118c8d1888645b0ba157c28224522280f481a24900b9d4c00400012105106be3491ac80e448c3561fd8038416034108829841a1620831090a560aa08491986463fb1078190a3e07b18b81d46284532a9900401240804f0fc41424191098020e3e006003802c61e3fc,
0x413c3f1050906407000101e90340760003a9800806e3f0000001428817713e81ac35641320d8de02ec5b51fa91f00c04b001b8c400584140100418872580026842416a3442258c508a603b000050c89c75300100f481a0092041c7c00c0070058c3c7f835e01516680a8392231973890409e1f88284832247205800000a144,
0x469a24609e04e88241e61220064aa817212083488a205e01e90344920173a980080002420a20d3407224611f04f48161e61220064aa8172120834847e0f1228817827845a1a31250276412123902c4861012a990044920171af00a8b340541c9118cb9c4821a400a4b080361be107cb704701a601e4b1005c1c0108cb78474,
0x400c0070058c3c7f835e01516680a832a04792581083922319738904348014961006c37c20f96e08e034c03c96200b83180ad121010638021196f08e83580b5165022a38c22b97208fc09e1f8828483203800080f481a03b0001d4c0040371f806b07e61ab209800000a1440bb89f40d624620b916868c49400005106be349,
0x416c009204084c01071f003001c0160000028c3863220e08490788365b51fa8de02ec4b000a960009a34422584e882413d20588fc85020e007082c06821105308342c447c030041884852b0550c408901092330c8c1fa48f08a0e2c8a45c71ff130804a5920540d587f6314229890c202553200850c89c009204084c01071f,
0x409a34410611f00c054c0b28c40058414010041887210920f083c0c851f03d8c5c0ea24620b86b07e61ab20980e00020371f80c602b44840418c508a655320080f481a03b0001d4c0040092041c7c00c0070058c3c7f838021196f08e809e1f8828483200000285102ee27d035909032c21000714804fe20d04e082c1e041d,
0x463643009e9128b061062c387c06bc00d1a600446900051a3906869643c0d60fcc0d84160d590500d642413e10144f649113c92404ee48f13a92384e648d18a114c07a40d01d8000ea60020049020e3e006003802c61e3fc25a0fdc9703f9265100813c3f1050906400000503805102ee3f020d96d47ea3780bb12c002a580,
0x40760000a19138ea600201e9034e3e006003802c61e3fc1a400149683f71a600449703f91af003499440204f0fc414241900005102123130d68d188201062c1104068e41a1a400143583f30d59050ea600225a0fdc13c3f105090640d84160000c540e01440bb01a862627d20990e420e441084815807000120f816406e426,
0x43d00380008c8041003709f14a032e555081084001c31920f083c0c851f03d95581c455e0718c5c0ea553200884c01020b07808341383222331c7c00c0070058c508a60092040c680b241e02b0d300224b81fc800000a03c18700e813e06d08489f035a27413d091c8280b509d125048e1e22a7883807000101b909827a44a,
0x469000501d800028644e3a9800807a40d38f801800e00b1878ff09683f725c0fe499440204f0fc414241918904e882c0f300000142f01440bb01b421227c0d6905c80a27313289dc12a279084964419858b034964c0a63892280e0c85438b22917147fa5bf1fd171c7fc4c002b92e80344c20128d5051e34e0768d5828255c,
0x482c0f318a114c4861012a99004ea600201e903401240838f801800e00b1878ff09703f92e411f8b9c48203610580d646104f0fc41424190bb8fc00000050bc01c028810920803582784120b70fc82e641509d82d42ea45512390502e207013d84144ea13023f8204b060971bd9070b6e3f625900a068c4101af0034698011,
0x41fc4ba0178c6884227d21c06a87e609e1f8828483234321900ec00003d206911c81c54b21f892402e7530010c3c7f80000bc01c028806d19086b082444312381d448a44518b01ec68e19e1ab89e0a3c0642db8fd8b8e3fe10710786bc2021ac080096419126100c063002e15810d03543f30d6905c4fa41318904e8644466,
0x426a27308189ec18827704a89d42d2591066160406658b0348e248a037920d8e0c8545c51fe96d47ea5bf1fd13001fc4b001b92e805e31a21082787e20a120c80002f01440368c4464227c0d5901880a27909a89ec18827704a89d42d2273221164419858b0348ddc80c3892280e0c8545b319897147fa5bf1fd0ac08684c0,
0x44220a710682fca5e07d29181f064e19a18d8388ac61102ab83b407000101b909827a4681ad812c69e01a26390009763fa2e51188b7c42a1c705187040692cb09a0b1409501d800069000525a0fdc69801125c0fe46bc00d265100841e06428f81ec62e0752a990040000053a900f013e212036882835a24713b904c80a279,
0x44ee413123022428644e3a9800807a40d10980204160341579258358412139905035640603610580d646104f0fc41424190bb8fc062002c20a00806400ea212027820c43938f801800e00b004902061e3fc18a114c21241000000142f00700a209f04f44041f905bc80817524485cc90c17124200002f00700bb09cc82800e,
0x420255320080f481a03b0001d4c00434800292d07ee34c00892e07f235e006932880409e1f8828483200000285106221ad1a20fd07e814123200d8002039106091420054c0b295402cc34800292d07ee13b22580ec00075300100f481a35e006932880409e1f8828483200018a85106221ad1a2091c80c42d0b9921c4e8425,
0x40007531f810104f619b13e8134b020331bc906cb6a3f525800546883f40d610486400ea18800b084809e20a008020c43908490400d841603591842ee3f038f801813c3f1004902000e00b050906461e3fc18a114c0000050bc01c028840100080e481603707608fc1e245102f04f08b434624a091c80c13b2258c508a6243,
0x482a43f124901861e40e000152c8104081879038000009209802c61e40e000001c82444e3a98fc007a40b000050c8204190a290100000a11fe0ff028a4040000c3c81c40e0a29010000447206903428a40400000f48160173a98fc00002492030028ea63f000005148080003a98fc000003b1fa0fcc35601e0d6821ce3c018,
0x413c415000173880440204f10540004ca20c91f813c41500017207fe3ff04f10540004c420b91d013c41500016f07f23f904f10540004b820691c013c41500016e07ee3f704f10540004b420410c80763f401e902c88e40d2a590200003432061030e3e3f1004904c00032c1fe001800e4120001c7c7e23f10508ff000009e,
0x41f013b0c4850c82014520200008c840120781c08023142298e307f238020f8df080c145202000000a17820f119cba041e0000e508464632e710080003921ff915cb903ff0000e307f24232de0fe400038020f907cb703f70000df080c42712490186583fc00015a084200838f8fc4000213201900c13c415000174083c482,
0x47f83942118df080c0000389004008009209801c824005200800000440720f05e481e00000290040020370d800e483a3611270d644984990a392442f034d2038d2489207021109ec92a27524989cc92403b1fa00f481646420095a0842145202050c8203942118e307f209e20a8df080c0000bc903c0121410e984fc31413d,
0x407000101b90986900051af003427a44a1a6004468e41a03610580d63fc0d60fcc35601001e902c13c41501d8fd028a4043a98fc0968408038900497040d26510649884170000c504fa24620902e49000680bb11846f840604f10542f240f0000c500d63fc22005dc1b817109405bc2b24990a39204288179207827882a32c,
0x40e824620904fc11a44f06380e000203721304f489434720d0d2c8783480028d3002235e00686b07e61ab00801b082c06b1fe027882a03d20580ec7e814320805148087531f801c48024b420413288324b8206800062827d1fd91487140532e390c4b240a82af0664aa21001ab0fec4884431ac01604861012a9913c69643c,
0x468844b1af00342ea0fc246844c0d84160358ff07124502e28ff49800571aa05cc07000101b80c86900050d60fcc3560102a881d08b0155001101c61e40e01e902c68640c01d8fd013c4150bc903c0e240125a10209944190000c5048e13b13b904883637801996d47ea58002692c002a34422584e801214105c113027a551,
0x42e043b1be10180e24010bc903c00440700005d00da3140b709ec818451191838c64e19a18d8388abe4332b18440aae0ed2e311486b604b1a7806871406a26390009763fa24702f0b944622df10a82e03f21c705187040690b992202ee48f2cb09a0b1409519500f8acc111231807c2de04723e81086f241b2da8fd4960015,
0x44f440513b90484ea42e0ba83f04f21350b7811c4e6103246844cb220cc23e8108b020331c491406f241b2e28ff4b6a3f5260015c9600151aa05cc68844b22c05546bc00d03610580d63fc13e8fec07000101b80c86900050d60fcc3560102a881d013c41501e902c0763f425a10200e2401265106400031412384ec81440a,
0x48385c71ff16fc7f45b71fb130804a4ba00d12c80503560ba0d388d016f06b0d1889445a04704f001213b205050417013f010913027a03800080dc06455103a0d2000a34c00886b07e61ab00801b082c06b1fe09f47f6179207827882a03d20580ec7e87531f8050c82014520201c48024b420412e081a00018a091c7fa40c,
0x46f8406038900499441925a10200003141fb90144f249013b923c4ea48e13992342ec0890d5804055e27213e8fec48e3fd38f8fc42864102dc0fdc9684080000c504f43f620289cc91a27b20605d87e417506d09e421217302489dc12a17103809d426048f035164c0a648701e962c0d247f040960c12e38b2290e0c85437b,
0x4012413001101c6283f700004187f413b001101c6283f700014707ec0151a2112c9623f509d0024b6841b09e83586f04180b7103028244d09f91302ea1d60b9809c9000981399050b0a0e70bb92444f43f613e8fec0d84160358ff06bc00d0d60fcc35601001e902c0763f404f10542864100a29010ea63f00bc903c7243ff,
0x485e3fe0000cac7ec284001101c84e3f60000c8c7ee00e109900c41e3f710590184223fc00008307f403438f8fc40124130830fe800020b203011820c3fa00010bc7fc2c20830fe80004281fe88c020c3fa000109c7ec0ff28e0fd80002111fe0584a383f6000083c7ee446187903800440718a0fdc00031b1fd9164e3e3f1,
0x480600525a10203583fd0000d207e63f30d590080001ac1fe8d600044072140ff4a584030000c907fc10f001101ca423fe0000c647f834d001101ca323fc0000c4480c02626510646563f600006ac8043492e710086563f60000abc7f430a1060fe800052c20184b84183fa00014847fc3011060fe80005191fe0100004407,
0x471037910a123c5cc47d07d05c87e417505d921019617120485bc1b606c20b125886c06b2309624268581190966c21459319585dc922071200827882a71f1f88d207e61792078e0083e1ac1fe85148083921ff8c647f83112030cac7ec3231fb800048c27b20400349944190d60ff400035e203804497040d0d60ff400034c,
0x40005671f90fc84f640800009187e241b1bc00ccb6a3f52c001349600151a2112c2744941a390680d841603582104f840524b823c4f249013b923c4ea48e13992342ec0890a19040e3e3f11578fe83564021958fd87243ff038900428a4041a6100c6903f301d8fd007a40b1af101c3583fd04f105400024613d0fc885238b,
0x42823f509d8fcc27a3f400004f87e41d22280fc80001411fa81788a03f200004f47e801f2310fd000013b1f985c86984032aa8fcc0703f700011407e41111af101cace3f201c0fdc0004621fa000407a40b01d8fd006e3f500000e07ee05a1af101cace3f200000dc7ea10218c8ff048c3f100015547e603e1958fd848c3f1,
0x413c4152630fdc0005cb1fa8fe013c41525b0fd40005bb1fa012c3583fd1ad0fd00004c61fb80883583fd1a50fe80004b61fa88480703f722f0fd400035a1fa04fc0703f72290fd000034e1f9831c0703f72270fcc00034a1fd062027c3f200011787ea12509f0fc80004521fa023427c3f200011387e60090a29010286410,
0x47f0179207851480837f1fb8d287f409e20a80004f43f620b01b487806b04209f080a49704789e492027724789d491c27324681c48021ac1fe8d287f43921ff8cac7ec00013d05dc7ea24a2480fd40001731fc10447183f91920ff80e24010bc903c6fe3f700012407ea4622e58fd400038f1fa1080b763f40000dfc7ee400,
0x47e41771f809e87ec27d1fb80002e83f320b01c480206b1fa80000d83f10270d387e658b1f880004fa3f723085e481e09e20a85dc7e00000358fd43e431b1fd89e87ec0002c58fc492207120089e87ec0000bb8fc020e27621289d485a58704109f487806c20b09cc82806b23085dc7ea1ac1fe89187e20712009d4c7e0173,
0x863c9263f00ba0fcc0003f108b8e3c7e806c1f880009263f022605cc7f013e]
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
    (rowVec 5 6) (rowVec 5 14) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 6 16) (rowVec 6 17) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [2, 3], Gate.mk GateOp.or [0, 6], Gate.mk GateOp.or [2, 3], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.or [4, 5], Gate.mk GateOp.and [7, 10], Gate.mk GateOp.or [9, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_75291__k7

theorem PEqualNP.Outside.V_meta_75291__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368774315436592320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368774315436592320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75291__k7.upper, PEqualNP.Outside.V_meta_75291__k7.lower_0⟩
