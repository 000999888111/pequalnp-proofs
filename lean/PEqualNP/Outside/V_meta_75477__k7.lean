import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75477__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (16755898088346388616 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (3907577992 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (61160 : ℕ).testBit (tableIndex x)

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
0x40000000d708800000000000000000000000000029a14c000013800021f000052c000000080800000021e0000000000000000000035a21d10e03300001ac10d82880000000000284434219000021c0e02180d5800042e2160378528000000000000009a00010a84001fe0cb0d5007c01c01a00a80240040080030004014007,
0x400000000000002ae000000000000000000000000000000000000000000115000045202f00008a044e0a51130558362000112800000015500000000001b000005500e415311200004460000a908881482210000000000000000000009e000000028c0e21030a885400001af0a7853820400000000000000000000000000000,
0x40721080ae0000000000044056c0000000100000000000000033c37000000000000e60000db841c19c05d0ad04182b210500004100001b60da86d0366000000000000000000000000002310000000000230117800000000011705600000000000000000000000000000000011688b00000cd000017000000000008ac3640a6,
0x400000000000000000000000000000000000000000010c000034800008a00008d800023511a042c15015f000000000000011986ec37400000000000000000000000000000000000000000000000004640d10850000000043000000000015e028022421205f00000000000000ae86e40000a7000000000000000003400bc030,
0x40001bf00d88f81560d40698000000000000043804c162032000000000011e800000000008681d02c2063000000000000011e00004760aa00b822c08a0a903101100c206000006f800005111d00000000000000000000000000000000000000008e400023800000000000000000000000000000000037a2370b006f0000000,
0x400000000000c4000077000000000000000005980002430238000484000000000000000000004401ae241046000048000000000000000000000000000000000000000000000000003840000e080e80000ac00000000000d600005940001c000b00000ec0000000354000000000059008c16303a800000023f000000000010f,
0x4000000000023415a248123800048c0000b6800000024500000002d80000b585a82d21c700003640001c603c07142d0000000000000000000000000000000000000000000000000000000000007101b000000000000000000000000000244088859c3860000000000000000000000000000000000000000000000000000000,
0x40ca25f12f097415c25c000096c4b400000000004b200008a09602e21700b785b800025712b09544a80000000000000000000000000000000000004a625200000000000000000000000000128872c000113000094049e24e000000049a000000000000000000000000000000e509304961c9000092800011200000004921c8,
0x4000000134000000026700000004cc000132800000000000000000000000000000000000000037c0001170000990000000131800022c17600000004c40000ba80000000000000000000000000000000000000005d01bc000000098400000006e82bc3980dc00000002e6260000036c00000000005c822a05206d0000000000,
0x40000000ea01e800011a0be000000027c000074c0a60000bd89ec00027a00000001c41d213c89e00001d108c85e800017901d80001641180bc000000000001389dc16227613a89d00f200000003844e617713909c44e026f05800001c000013700003a01cf0e7073400026d00009b04d626a13480000000000000000000000,
0x4300000000047c23c11d08e000000000000000000000000000000000000000000000000000000000000000ea80000000001408000000000000000000000000000000000000000000500054000046c00017f00000000000000bf00002fa00013f800000000007189f800000013e800000000000000000000000000000000000,
0x43c002d000077c000000000000000028d00007780240000ee80000000000000a30000000010861830a000000000051628a1448a200001dc00a00003b60000000a1c50c00000000000301840c18000000000000000050a00000000b03041810000000000000000000050800000583902400000ed0a0c3b21d80eb8758000282,
0x40000000f08000000000000000000000000000001661880c3800000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000002920190000522000000000000000000000000aa29014780000000001470000000000000000000000000000000000000000000000000,
0x43160e614d87a4000000000000000012409187a03ce0000000a68244000000000053218a0000a6052e1e614b02dc1ca1e50c480000001e405b00000000000f180000000000f1023c00000000000000440b5047000000000005a048400029503d80005280000000000000000000000000029300000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000002a600000000001f00f78000000000000000000000000000000000000000a940000001520a8c3dc0000928198544000000000054200000007b43181ec150000000029f0f580000000000000000000000000000000000000007a853c00014e8a70000000,
0x400000000000000002b100000001760000000000320091158000000018f1578ab855a03e05d000000000000002e431c000000000017000000003a855800000000f424e00007480000000330740aac0000000000000000000155015800000000000000782a915406341ce00015384980f800000000000ce0000480000000000,
0x457403401f80000000000958ae43e600015c00000000000000000000000000000056e00000000000002b615a8ad000000000000000001f20950000000000000000000000000000000000000000acc000000076000000000007581f456400000007c400000000002f025200000000000001280c880000000000000000000000,
0x400000000003b833000000007e800000000000000000000000000000000160800010200016000003f20bf0cb8afc000068000065800019502007e0000000000020017c2be00007dc25c2bd00000dc0000bd00004b40fe1f6000000000003601a86500001930fa800000000003f01200000000fa04b003a2bc00003b43242bb,
0x40d404106080000000000080b2800000c0118300000000099000000000016482485901fe163800000000000000000000000000b1858a000000000000000000000000001fd00000000002c40cc87f00002c3000000000000000000000000000000000000000034800000000009883c026000000003bc0001fb0000b0825e000,
0x412c05a09a00000000c5000000000009506200001e600000002080b219a000000000000000000000000000000000000133000000018600000000000d6024079000000002e000000000003800c800018400000001280540f100000000b0000000012400000000000a403c00004a0000000042014015c000000000024c000000,
0x400000000000005ae2d600000000002d516a0b4c0000000000b485a200000000005a02011678b3859a2cc04200000000000000000000083026000000000000000000000001658000400000000000000000000007fc1e800009a800000019d0ce066c0000000000000000000000000000000000000000000000258000000000,
0x433c2e3009801401a000000025c5c400017080000000000000b8000000000000000002df000000000000016f0000000000000000000000000000000000000000b74000000000000000000016e000000000000000005b60000000000000000000000000000000000005b400000000000000000000b6400000000000000002d8,
0x43460f909e86883422090d00be04102f717b0000000000000000000002b04c83241300f809e032018e13b09d04e45ea0f717a081c000000000000000013810308144082f3101880826e2f207b0bc426c2f00018bbc10a2ee0cf831804a06c1768bb01ea05b1758ba85d20000000ba05ce2e617280000002e4008801001e000,
0x41f414504f82180000000a2050c34c1420a0800061a1401078c3041c000000083434a13f1858c286120000000000000000000000000006d1060c2060e3061828c1000030300000000000000000c0800030118000005fe2fe17e80005f82fb0000be80000000000000000000000000027c09e04e827013609a17c869041620a,
0x40000000000c4c1fa000000000000000000000000000000000000000000000000000000000000000002110a30000000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000000031200000000003110000c4000000000000001401a71878c3819421000000000dc0fb,
0x40000000000000000000000000035000000000000000000000000000315000000062800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000630000000000000000000000000000000000000000000000000000000000006a41fc14900000000000000000000000317000000000000000000000000000000000000000000000000000000000000001480a3800000000000000000000000000c5800000000000000000000000000000000,
0x118c8850426212]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x46340001d68c7c40062818d000075631e1751eec63200015a8c745d27bb18c800036231c1741eec6320000518c6c5c27bb18c8000c5031a166188859630e05a189459a00604b0d085506271671c780b403a1710dd85766291001d481e806e1718ea859278617582885ce61b16798745a261f16998845a862b16b0000f76319,
0x40007871538c685c062818d000079032b16f98a06340001e30ca85bc62818d000078832916e98a06340001e18ca05b862818d000077c32716d98a06340001de0c985b462818d000077632516c98a06340001db0c905b062818d000076832316b98a06340001d98c885aa62818d000076032116918a06340001d78c805a0628,
0x45fa1a717d96f45165b614206bc26a1ad00106ac10871e02d1d481e82a718d06c46383ab18f028c6363b41918ebc6407bb18c8000f0e2a9196003c95e05f052001434401404f81a81420690d48bf034e2fa0d28be4b7e28c2da0a0c35e1350d6800835608438f0168ea40f41d58c7814631b0d88c7076c3241d68c7cf76319,
0x475631e0518c6c7763251d80c8456a31d0001e1c65c0140d3810c34a09e0d1821495c00f052001414204904f80a03522fe2dd0a24b722850d784d435a0020d58210e3c05a3a903d054e31a1548cb036231c1d58c7814631b1d98c887603213dd8c640007871558cb40281a5030068c10a4ae007829000a09f01b82840821a9,
0x454e3030d70c2856a31d3dd8c64f0e32e0000ac865e2e63c38cb800027f1968b94f0e32e00005ec6582e43c38cb800006f18d00503520610d3851034a09e0d1821495c00f052001414208104f80a0b8428d2dc8a185581a91558cb455232c1538c6855e2ee0d582105622ef0d68008e3c05a1598bc035e1353a903d036231c,
0x461e311002082c664019108895841e25510689504162530000848a6833100f09f427a27b04e89cc3982750e689dc39c2790e789fc65a78719700000e057f0bc8cc027a27c00f05e001027b06285dc04878719709fc65a17b19600000e016e0b805c82e827213a09d84f071f18e86a456220b1578c1c55a3061558c14552304,
0x427c1090d2106c3ce008003000c16610d102945c2d2007006043c00800038f0c3c62e004105083041e33400384240dc10709f105c3c8008003000c16610d102042c4045170b4001c01810f0020000e3c30f189801041420d199878882804c004001820c00700182cc21a20308588042122f128b871800e00c087801000071e,
0x4a68331196814063c1ba18b06e062415a18806dc61c05c0bb00202f2330109804821e0040038030e3e31d13c873c4ee1ce13a87344e61cc0ba85642e61050b885602de10424c8b1c9141f924107d88fc19223e07ccafc2b923d00cc0d40000368b202f632c0378c680003770380de46f637f1c38e50b3a335003842c140107,
0x4832086086001c20e13e084869021620c038827c6fa10e25a815c70c10f25f03c814806c10585aca3224410685b0a36245107871ca3e2480378c68f763191590cbc7763251d80c840001af08708442ee009198001c21a10008384f82121a408588308461eb00400180060b328b85a84200191078cd041a3331058cc800a066,
0x40d6033240056c8f61040378c680003770380df02de33600f09f427a27b04e89fc65a78719700000e027213a09d84f017919a001c2160ff08483f820e0ca209023421a137002001801233000182cc61c05c003803021e00428b85a80001af38f08448f617719900000d61f903682f09161ba240033c63e1eb18a0624844100,
0x47783261da0c8c7603211e40cac7763251d98c8875e3201d68c7c2f632c00006bc6ee71e1088ce800006d0fd01ac06648c08511ec2b206f18d00006ee0701c405d467200003686540d603324204208f61050378c680003770380e002e633800001b417806b019920020e47b0ac01bc6340001bb81c06f817119b80000da0bc,
0x48f63320048cc0a5024f0bb00202f2334139846c4ea11c13b84744f211e2ce8cd46f010c25802486f410d259024c6fc16325b030470c10f25f03c872a0d8266820c2de3360b88cdc6fa10e25a815c2e63381c085909720f10ba8ce40e209f1c4859498213305201b000e00c0878010a6833110980480de31a3dd8c6456432f,
0x4e3c210187042c676006001823c01202121805348260fe003803000a06629a0cc44260120001c7861c32c0848cc800c0030478024042430080904c19400700600140cc534198884c02400038f0c38658107198001c21614e084853420e101218823c0040060028a8065a05019088d093209124687e80d800003580cc21a137,
0x40e037b1be05dce3c41220c802041420d19f8018006295002879400000620c8020a3a31419f00000d61f30368afc8fa1b724308c46221e218d0a7482804c20f832c0de31a00001c06f23820bb841c01233d00c883c40a20d102082c4062130090000e3c2100868cf05e420e00c802404220d101082c40241307f884c024000,
0x400e00c29a0cc44260120378c680003770380de46f637c1c10e502ee71e108041c67c00003580cc0da09123d8170930050187848065808f20983288601010378c680003770380e502ee535083800c666333002823462415a18701708fc19223d00cc0d400003682f09000cf18a0cf8a3824728b85a000e00c0378c68000377,
0x499a083257003c14806c08780109300501960198a683311098048e3e0240378c6879032b1d58c78f763191590cbc0001060bb81c000a1af19f806441e16910685a04161c6000084842051719980000d603303682448f605c24c014061e08d19601980080060018ccca2e169107006441a33f10583d401233d20c06a88260ca,
0x46841da15801b46921be0d600503560fa0d483e434e1440d2827834608525a815c36231c1d80c840001ae1530aa05542ac15716e414a33319988442d4000109145c68200708688502160ff08483f8000106087104c68000708583fc2120fe2090234a2e33318701708f4033035000021a33c036824442233a1ca83606ec0a9,
0x46fe38f1ca05dc0d40051a20cd04f211e13b84744ea11c139846c2f00082ce8cd42ea3390b98ce02e23370b78cd80e23420bd8cb00003431be0ddc6f237b1bf8e0070e3881c78e502ec34300405bc0e41750af85cc14c17100f85e436c47d0fa124c3f84830fb91fc3ea47b09585ec6580001a18ddc6f237b1bf8e3c2ec071,
0x465e1b118e0ed86483b4191828c6363c81958eac63c0002d985dc0e206a1570dec6f237f1c78e5068a007083813021a1ad085828021206e20a82388561ee20d848482e0b5188833864e1bc18b857062608723e87d09261fc24187dc8fe1f503800000da09124c01406580660878010a6833110980480de31a0001c786f237b,
0x411820f056121858048415f147016c3830ef8e043ba31402e96fc3bc5bd0ee12005782b00368d3c38034d0df8df43b61ac00a16e46661ab07d06a41f21a70a2069413c1a304286bc13e4bb09912e41e20a4002800800c09f04100146885d103d0a9c3aa2a90eb0aac3ae2ad0ec0284016007006084c02471f01200241922b2,
0x45521d6155875c55a1d8050802cb6400a38f809056432f0d88c707863281d98c8875e3201d68c7c14631b1e40cac75631e0000ddc2ee071199001c21a1ae085853886208f00100182123320838cc000a066003803021e00429a0cc44260120001c7801030e1960ccc03220b0e408342225220c5148024631a0680c6009e211,
0x462a31918d800c6881831bd8d14b6c1821bc0604b681801bf061471c1872dd0610b9418615801b46b41661a5058868c1611a205803580140d583e83520f90d3851034a09e0d1821435e09f26304d096c0c1259024c960092052001413e0822e881e872a13124c01406583331578a0861e0cd03580cc8f612b004832454e1d5,
0x454620b07a909c09a106003842c67610d19e084468a20d0b604240dc51b0f1905c16a10f002084c02400038f002061c31518d8c8c00a3121a3001c20e0cb08581bc83c29c20c0a5c21a1372918724a3a08c087801000071e0040c54636005084084468a007083832c2120a1086821821606f20f039483812220c039000010e,
0x43520f90d28278346085257003c36231c1d58c780002a61540ab835c2ac15802946922370bc002092a2c40ba85082e61a50b885042de1400bd8cb000035d13a09c84ec2781c885d80e234800480e454e037153000007454a22300f0686347006891c4d8245135890c4d424113488fc4d00001240cb4ad03450e5083803252a,
0x428a0031248040ea62ed24080e091a0a7247834456432f1df0c9c7783261d80c8400027d03685cc06e09f1a508c08c234a194099c48c00d12089984920100001d4806e24212204f828013a11f050caca34b015050800203d15b0d7056813d11785140060003a900dc27c14009d159448e4611a5005034e0430d681b43560fa,
0x43fc2770bb89e422e3c41948ac865e3b0190800013e35d2c289d04e40711a600a848c00d12085d428400109e829407a0b711f898c27605b0a0854c27e07112281444860d92af03a88b407c2ae02ec8b01282260498aa003c1ab014c6a817d1a400e8b240682c803b8b080361c5006c7100311be004cb8c0952e20250b70028,
0x413e350038050000244601d84fc41c13d18584ec41a0000a20d0828423e120090807a34f006890412e23f07b85086102490080000ea42ae0d505d84f471e122090848c34e07615f81be3770050d081145b305f8ac865e3ab18f00004fa09f0d681b495e34d05889e828631506785d86904810968df00265b80140e403c05cc,
0x414a1ff26304409901c30518c6c7863281e20ca400035b1ae827835a35100084ec05c13d0aa84fc0e245205d114031c44c0748d3807234c00a8d200341ac00a06bc0d81a306a86941a80a502b86a41a61a706912e80464b800c12d003a1b118e1eec6322b21978ec06423b61920ed06460000a21540aa85560a100e42801aa,
0x479032b1dd8c947663221d78c8075a31f1d58c780007521b086a813c1ac1aa000427e1b409e86cc2761b200005082881402320d4c0281a911f869c47c1a511e068c4764bf02c12dc0524b301392c40800a000286bc0d81b118e0eec64a3b31910ebc6403ad18f828c6367bb18c8ac865e0000d502783580a41a9001414219b,
0x456a34402a918045c448027028c6363ad18f8f1065200001c827835a13b1aa8c242f233413e8a044f211e13b84744ea11c139846cb3a3351bf058c70c10f1bb02a46f010c1bd043472a0d8038827c56220b0d700503520610d3810c34a0600d1817c99a08325f03c896c0c1259024c960092257003c1483523dd8c6436231c,
0x4194000087104c6600212098d000103330838cc021e0040001c7861c32c1aa800427e15409e828c89e18d225839c6960451a3809496e029259809c140005052820c27635526607143583543a986746c02b82320d4c7663221d78c8014631b1e40cac00014201c85102801aa04f0d5800a0a102002943fe4b0039932038635c,
0x40083b41918ac865e3b0190800013e71e1890c6c64630e13d81b42ea35700405c40bc17501785cc07048401f92000fc37c00996e005038000896f006e17b1960ed06462b21978ec064200004f85e02dc1760358d000101750dc85cc14c17100f922c32e48305e91fc06817b19600002f016e0bb0de86fc3860368ccc680107,
0x42f831405896401dc58401b123414e48101c0df00265b80140e200625c404a001c0182130090024042413198043c0083bc1930ac865e3b0190800013e71e1890c6c64630e13d81b42e6358003000c6880051a30c602f431405896200ce58401b12141104810178df00265b80140e000225bc01b801c018009010904c66010f,
0x428e45205d09f43a65570b9962c2327530ce85e413a78719700002840390a2050069e24713d85c427831a1ad000427605b09f851c8b40eb13e89fcabe0de2c98468ea619d0bc8274f0e32e00005080721440a00d5c48e27b0b884f064435900c883449a20b0e4084411820f05614a03d85220c5147016c002003001468c320,
0x404627508c16184f03b31910ebc6402b219781bc6343b61920ed064678719700004f60390d6827c62e1711aa0014142029052820c96c07426607103543540518c6c7663221e40cac0007521b08cb462e1ac04f0d7000c0051a3000c6880070060024042413198043c00800038f0c6462432318d8c3862a35b00084ec05c13f,
0x401a55605d08fc40c45301704e800214107e891c2e424306d050c44813f0aa090415a03d07404f414627d0e8954c17044f0c6953c06444b0738d2c08a34701292dc1e04b302b16e80405b600b8df80fe37a01a01b000006b01f81c428248502f11f803e17904e85140062490081d4c0b471f0628e000225bc01b8d380724ba,
0x447e35f003000c11e0050330cb40a000906485d801017308412642624850cb05d428416f0a005e413a00700614d066221300910c06ba10f0021c7c18a38000896f006e39403d174010417b1960f206562b21978ed064678719700004f609f0b809c84f00711af001c21a1ae085853821214d083840400010e2180d741ba244,
0x42f009e0d601c00105bb1b10cd00e230d13c82704ee09b13a82684e60993c38cb800003d0bc8cc400c00304780140cc4301ae843c008534198884c02471f04b000000c0081960d8400213d10804ec28a14500184fc270141063050c12e75302d0000e3c246120842c6c000109d881827a2f30a2800c0007520a000f027c142,
0x46f410d1ca836035c0140d5871034e0430d483e434a09e0d1821499a08326084cc97613225c83c496a057259024c960092257003c148005050812455a28a1548a2054e2872098cc021e0041960d8400e00c0378c682f632c0d88c7079032b1de0c9876c3241da0c8c7603211d78c8075a31f1d58c7814631b1d98c8800071e,
0x407644d05b80002883491870d0807a33f00405bc11217102f05dc0ba17501785cc07048e077921007e48003f05ec6580000bc0c506fa3811c581ac67c03323d81700d400018784800da09100100189300500028cfc20e33e0bb00202ea3390b98ce02e23370b78cd842233a1c485947021641be84387061c11bb02a46f010c,
0x464c31a0028d986b632203b0c6815631803a93080b24ba01192e003071f04b001c1683be1938ed86483b4191800061c31518906ac13e36500480dc17203907391442aa44a051800007434601e0d3427a36400480e431a03709311382a844d03880000743491a500f027e363000850c14414103804fc20413d0a904ec446446,
0x441e0ac2950490a4012328e02d80040060028d9863635b109804801207b2180d7421e0041960d54e3e09600382d0622062258810064e1c2263866c140005052803c95e0a804f8d9414631b1d58c787863281d68c7c00030e18a8c483563191918d9c03220b0b588444a420f12588344945190f094bc3de52314d8000424310,
0x416838f059172c3380a0002829401e4af054027c6ca3b61920ac865e17b1960ed064606f18d028c6363ab18f0f0c65000018709f48b458701c965c48e31518906ac3581780380da42605930298e28036357075971809455f06f130c0ec2b21978ef864e00013e91680722470d582840d63221b40064416112106844442208c,
0x409a10d043042c0de211046083c15852a09210980ca418072147016c002003001468c31a05592e81845bf0160e0c17c48702105b801017702785c40bc48401f8e000225bc01692e40ea3191b38c886d01750af85cc14c4930fd920c57a06a00001b40fe37f01016ec6c421300900240f64301ae843c00832c1aa9c7c12c007,
0x461c27d22d0d084ec2782c380e46b635d1238c546241ab1ae00202e61a50bb850c2ea1420b885042de1400380da44e617913a84604f627718b8d7013e3651b004a8ad03451248040ea605a1960d54e3e09600382d02f632c0000c384fa45a13b09e0b0e0392cb891c62a3120d586b02f036709b042000e20c00c882c224107,
0x44ee17713c845c4e617913a8460b0c0e10378c6856432f1d98c8836231c3dd8c647603211df0c9c76c3241da0c8c00030e13e850828045a1a116146960391ad8d7448e3151890d4403847b08301c06681781b38ddc0145b3005828000a1ad1a8827c6ca0a500792bc1502730bc89d42305960ea0ac865e3ab18f028c636000,
0x44fa3471ae0d6c63004f18d03402ec3400b7810890c0be24200fc0d400003681fc6fe0201910378b760f02af03ac96c0451ab00c03580140d781b02f23341c100b03460d51c0004434a0d4052815c3520d30d383480e234c2610164b7c06a25d008cb7803725c006096801d04f0d5835635c0a2800cea605a38f825800e0b4,
0x46983400bb821c2de04223f864c90c0be03500000da0351bd805cb6e0562590094b040261c100b0b7c06a0bc8cd04ee17713c845c0e234c1ae035c9900f32c205e069001a25a00744ea2792c4074869801525c00604e627b2c5074c69c03925d008c0de31a1590cbc75e3201db0c907683231d80c847883290000c4c13e1ad,
0x46c20381208d9c6c232d081802441e14200084f42a446501f04ec41a14109f84fc41c44d05b80f06980070061c7c0d614500188fc4b624312e09144ba0003a90d2469a34f1b080e0a9e3461238d9400213b01705042a613f038914812044c09304f46c8036004850c05403b00705140060003a90d2469a34f01c0d1848e03c,
0x48b022a22381c014a1a60518c6c7783261d58c780001ad01e85046d200109f840827a15009d853c88c03b1a1805895e022050001413e04b26681dc6c203e2320d4c28a0033a9800814a1a61d58c7814631b1e40cac0001ad01e850828036801f00f00124641a980dc07a14304b850418c55506d80ec01c1450018000ea434d,
0x420413d0a804ec29e0000a205082804471b0801800a08d00182cc61c0a222300ec686016257808814000504f812c99a0771b080f88c81031960d8401220f0a10da0282369052869800e00c2098cc021e00428b8d044260121d58c7814631b1e40cac0001ad38f00f46d400504f830c142022260811895c0161aa8ac468403b,
0x432248305e81b000017909e81c46d606b16089e44f82770e809d40f027305796442fa58f13e961c3a258313b16044e406f18d1e1c65c0001a10dd86883781a30de869437e1a90e186a838900489f46d80080bc84182ea1420b986942e21410b785002ee0c923d00702f632c0000d086ec00913909d04ec2780388dac00213f,
0x4682213009000001071e1878dbc00c005046800c2405171a0904c660213009043c0080070060c380b871f012000001047b0bb8db803c27b17c09e434627710509d44122730d109fc65a78719700004f80700bb8db4660412010843c00830f0669c7c63a17619985d437217100f85bc0e4173053122c32e47f01a11f408e47b,
0x461c0a81568c0454e2ff38f82103540140d782a41420220d4818434e0430d2818034605f2d9838c79032b0518c6cf763190d88c7075631e1590cbc00037615806b05504af1b8001413e0c3050808898204605281b495c0160518c6c7783261d58c780003431580d5035a341003001411a003090001c018413198043c008517,
0x434e0d22e8020899804b25d008c97001825a007407a33101d803828a0031248040ea619e0380cd04ea09a13b826c4f209c139826435e06c052803c36231c1590cbc79032b1db0c907683231d80c8475631e3dd8c64f0e32e00005e46861ac257027c69204b266859c13c00519681ec14a3492180d7401036f157876421e004,
0x475631e00005e46864ae1b982882843610a081c088c3472a58dc407a33101d803828a0031248040ea619e00005e468630e1b9003448e25712285c048616f12085b847e16d000092061c54b1b88d842860a20a081c088c12501b002407212a2b40d146c21bd196059c61e04424c84c43540141ca01e83460d50d283503520d3,
0x413627904e09cc1327bb18c86c46382b21979e1c65c0000bc91ec6820311c484bcb8809424608d413c0051aa0d0414a06d158847cb660e31bb84ac0e033413a82684ee09b13c82704e6099050808895c3731a1041856432f1de0c9814631b1d58c78f0e32e00005e48f61ad1a48d4835604404f8d2435a016052803c61c372,
0x44ea09a13b826c4f209c13982648f63411590cbc79032b0518c6c75631e3c38cb80001790d58dc061c0081b7829000a30e054027c17e0a10059c7c1080a318d8eac63c0002d986ac95e34918006a80282a81b806b46921af05486a40c21a702186940c01a302f92b86e62b108f96cc1c63420830ddc25607019a09d4134277,
0x46382b21978f106523b61920ed06463b0190828c6363ab18f1e1c65c0000bc92b86620010a1840c2821b509f86d027a1b309d86c88ca1f201b002407212a1b086f49321311ca01e8ad03452e8020865835504f001461e044052803c95e34938f821007a33101d803828a0031248040ea619e050802cb6400a1bb00700e0334,
0x40383430db11ec68207019a0ac865e3ab18f06c46380a318d80004e827613c05e44e434806b8d746901ac00a0e403c01a306a86941a81a9069869c1a45cc0ff13201e64ba01192e00304b400e827800a1af11d029401e1770a189ec13a0a100596c801437600e01c066827504d09dc13627904e09cc13247b1a086ac6e01b1,
0x43580140d7827c34605f0d2818034e0430d48184960092259024c96c0c126304d056432f0d88c707863281d98c8875e3201d68c7c0001aa25782940e23341a409e413827704d89d413427304c9e1c65c0000bc8cc413e0a400286b802809f05f86b41141a9030869c0861a5030068c0be4ae19886ac6e00a100596c8014376,
0x462c1b82490b088fc19224107d821e00438f809000037f1bd8e3c2ee00908301ac68200003682440d603324c01408f605c1960d54e3e0240378c680000701bb8e502ee30e1990d082ee3321bc060471c1871bd060c6ec0e31bf0614b681802e50618b6c1822d9047cb741841ad05986941621a3058468816015801b468408a,
0x46921be1a3058468816015801b468408a258024896409325a815c96c0c125c83c497613225f03c898213326304d099a0830378c6856432f1e40cac7863281de0c987763251db0c907683231d98c887603211d78c8075a31f00012bc14a0701bb86b468400708686b421206e08582808562a520b87908361e719308d862415a,
0x463215d18a833c90a19524082f00d80000358d0420e33d0040dbc61c3320878010e3e0240bb0d0c72a2941c48a4470c28f1c1877c7021dd1be876c6f01811c7061c6f41831bf0614ba22932e28a40b8428e2df8778b7a1dc2dc8768b681802e50618b6c1822dd06106c21c51ad05986aa2421a9090069e1c01a686fc694162,
0x40c24b004912c81264b502b92d81824b907892ec2644be07913042664c609a133410607119a029000a0a101101bc63417919885ec6582b219786c46380a318d8eac63c3c81958f0c6503bc1930eec64a3b61920ed06463b31910ec06423af1900eb463e0000d512bc13c377199001c2120a1086821821606f20e07a0830189,
0x43123190ae8c5419e4850ca920417806c00001ac68210d19e041c67a21119d00206c410f0021c7c63a17600409e423c27708e89d423827308d85d467217319c16e804017119b85bc66c59d19a8e242ca3810b20df82c637d0870e1821e3830e08de021837a0868e3848639506c06b80281ad1a1068c0be1a5030069c0861a9,
0x46d427c1b69c7c04837700516cc17e34204500ec01c145001892402075300101bc6343ab18f0ac865e000257827c35a0700bb8cc823e2b00368d081141ac00a06bc1525b30718ddc6640a4002868c0be1a5030069c0861a903082840441b118e0ac865e0a318d8eac63c0000d512bc13c31d003842414210b03790703d0418,
0x408e143108850429013f0a304f434e47c03900ec01c1450019d4c0043ad18f8ac865e179198800013e1ad1a181b44f803c0b78ca847049616285b868039214917385941791988f186542b2197800013e1760358cd000214305105040e013f08104f42a013b0a7911868e54b1b88c3c19a47b15d01a800057e06f81b469a03d,
0x404037b00b970c3325bb07816dc0ac4be06b12d808a4b20128d4824e34a05c0d1806455a13095482e454e0320c7853e3160f30c4831042310e906c4304170a485e46622b21978eec64a3b31910ebc64000004f86b42ec06d0b700e448e0090838cd40aa34503980e00124b106000dc24a44802716d00564471b084e8002378,
0x400213b01704f42aa45205d114031c5570b995541b831b0f48c6453441e10e10704340001a68d3c2881420a000e448e00909f042c66e01e13c83e04e61a00ba00202e60a613b87409060bd2c381fc2e201f23f80d04ea0782c180d44fe32d3c38cb82f23310bd8cb00000700bb01b44f816e13d0de86fc3361998e1c0a837f,
0x404a37a19b0d186c837f01004f00025bb07804ec05c4b6022914817434a05c155c2e65520b90c6c3d23160f3107843641b10c8d3002a4b800c0d380724ba01180ec01c1450019d4c00406c00001ac6683af1900ac865e3b319101bc6343b61920ed064600004f86b40e017613e00f02dc1420a000e448e27a00484f8212338,
0x41d64580f8157c1bc55d1310c8c548321150909829842410f043000e10919c042c66e34c00a92e003034e01c92e8046354023130018635601813080b21450019d4c00410719a81b000006b19a01bc6343be1938ef064c3b61920ed064600004f86b40e017613e043807816e0a1050007224713d002427c33602b16d802e4b2,
0x401036f13d89b448c00d01c002461c37112285c048616f12085b847e16d01b8494a943472238d8469001a25a007407600e0a2800c4920103a9800821e0040b78ca80d80000358cd007a36a0bc8cc42f632c1590cbc7863281d98c880de31a1d80c8400009f0d68d0c0e017613e15f8e3c1420a00cd400213b02d84f414a45a,
0x43422730d000e0012174004091801a03709285cc35017107e8914276243063890418c23f09d111c0e003b007092402027f19685e466278719705ec6580003a90d0c0e017613e00f02dc14119b00202ea15f0b9829892619824182f471e0b21bf8080b9619a2dd83c098c11025b01146b41291a50d8c2e214722f055c27c336,
0x40d80000358cd00de31a000027c35a34303805d84f81422a500f067000d12285c048616f12085b847e16d000092048c54b19a803448e02a12282604860c8120825c47e0f70a10cd42823360b78ca807a36a1248040ea600203600000d63340378c6800009f0d68d0c0e017613e15f8e3c33700f09ec62e27907c09dc278275,
0x463c3bc1930ed06460000d512bc65432a2a58cd448e06b0a18bb0e3c3372bf83b04fa34d03600000d63340bb8cc86ee00a2d982fc68408a1248040ea60020378c6875631e1590cbc0004af04f86b40e03361b405046d203c19c000035a34303805d84f809f0a115286543610a08cd888c3470b78ca807600e0a2800cea6002,
0x47683231d80c8400009f0388c746dc00906485d801017508505cc21017108385bc2b647a00e123425e4850cb120425a07019b06b00281af0360ddc0143880188e0002237c00982940ae5b305f97101285bc01b96e00504b400e827863a1a9030869c0861a5030068c0be17919885ec6581b118e1eec6322b21978ec06423ab,
0x466c03201c0d9ca9c0ad0001d4869a3611a3090466a0171bd00d4b6e0562c100989640251590cbc75e32000006b413e27d0368d1c66435e13d050c4f21a313986882ec0080ba84282e61080b8841c2de15b24684bc90a19624084b46f80132dc00a07000112de00dc7100312e20250f0e32e0bc8cc42f632c1de0c9856432f,
0x475a31f00006b413e27d0368d1467200901c8d4006e03c0a084ec2860982ab8374aaa0ae2a8814407600e0a2800c0001aa3a9027c69203c1228ce01d645b02d80e001213a00080dc07813f09c850c190141063957c22c55106c80ec01c1450018000ea43491ab80f027824319b8d7c2860f70a084e827e2f40001d4807823f,
0x402034c00a92e003038000896f006e34e01c92e804635601813080b235c06b93201e636003b93300965840bc0d200344b400e89f06da07118e88fc66c75300100f46d471f01201bc6343b01908f206563c41948ef864e3b61920ed06462b2197800035a34204f85dc48848419d00ac6f007d2da8300b000e025801cc56432f,
0x400034201d051069235d13e80f007213c09d091c2843120a00cf06a231408a0d682525500748d286c645e0ab916c19844d03884f800213b0270c3c22644902a850414854b0c60d14672313032114031c54f01915541b80381a6050c054246006890c66e24119a84f46c834719901b00003190ae81ac07e03b0070514006249,
0x466403b00705140062490080d200344b400e8d3002a4b800c0d580604c202c8d701ae4c80798d800ee4cc02588fc66c7530010ac865e3bb1928f206563c41948ef864e3b41918ec06420000d68d0813e27d01e091007206d19e8d446281141ad04a4aa00e91a50d8c8bc15722d833089a07109f0004b08178187844ca9618c,
0x400e00c2180d7421e00411f8cd8ea600201e8da8e3e02418c013c90833a0bc8cc40de31a1e40cac56432f1df0c9c76c3241da0c8c76032100006b468409f0bb891007233202a0e181da5c30cc96381c44be06b0d483204560ab0500678313032050c05424600684ec09c24319b91240aa54f019090466a13d1b20d14672347,
0x448233509e8d9068e35c1890d1861e36f002001801207b0018d10658239191042c6340d024c0b1891c0ef24302f862833e03500000da33d01d80384920101a4006896801d1be004cb700281a600549700181c00044b780371c100b0b7c06a1ab00c09840591c5006cb8c0951b001dc99804b1ca01e8ba008213e0db40e231d,
0x436213d0529590566452048157017645005c916025003600480e466424519c08fc66c03d1b51c7c04834300b12bc65403b00705140067530010d200344b400e8d3002a4b800c0d380724ba0118d5008c4c00618d701ae4c80798f106523bc1930ed86483b41918ec06420000d506b413e17719c803448e0641218cdca9e032,
0x448633a1b400f066c14307b8504274753001000035a23f199000427602e0a0829027e1b109e82948a409022802e48b01280a180a806c00901e8da8e3e06b01d803828a0033a9800869801525c006069c03925d008c6a8046260030c7783261db0c9076832300006b413e0381238ca40021431a584ec05c24308a850414813f,
0x46320000d506b413e2420a10918e3c3291a780f067014304c091001a24319d091c6522411b38d0c02c4af19505140062490081d4c00423f1990d200344b400e8d3002a4b800c0d800ee4cc0258f206563b41918ec06420000d506b413e03819e002407a36801b80f02860c80a0831caa20d901d8038ea600200006b4692038,
0x40e447d02381b000007118e81ac66817719c8de40565b506012c00e634402a912009c13a000851400614106304f41ec13f09c090001a24900809146707530010d200344b400e80f40764470730d0c02c4af19500e067823f19905e466217b1960ec06423ad18f8ac865e06f18d0f206563b41918ebc6403be1938ed86487bb,
0x410048e034162c23259308d0c6c1ca323032800800c0090c4001411c427026907c1964170a490500981060038c442ec31305804341f810907d842c6c027a1a7043c0080070060abc60438201616f80d438a00d971812a58301a85c403e47f01a0dec02e5b702b12c804a34619a8d3002a4b800c0d800ee4cc02596040fa16f,
0x467224519c1d4c00434800d12d003a03d01d911c1cc34300b12bc65403819e09fc65a78719705e466217b1960ac865e3ad18f8ebc6403b019081bc6343c81958ed06460000d506b413e2420a1091868211713c0078b0803613b882090203813f8cb4f0e32e0000df40e006d13e09d04e427a0b98d0001017508485cc1a2486,
0x40101731a009ec18a71e19489cc15e16f03916040fa47d0238de405627503c05c403e5b5060160c06a47f01a12c00e637b00b8d100aa5b702b112009c4b201284e800234619a84f41ec14106304fc270240006851400624900808fc66437c00996e005034c00a92e003036003b933009627d19e81b000007118e81ac668177,
0x463017a18a02c44f401e2c50200b100672c200d84f20f813b84f090e109242822090202f1be004cb700281c00044b780371c100b0b7c06a0388c7400e00c00481ec86035d087801065835513982bc4ea07813f8cb4f0e32e1db0c9056432f1da0c8c760321000027c0da27c38f0c38b005820ba8ca403c27907c09dc278174,
0x412838a00d971812a07118e801c01821300900240f64301ae843c00832c1aa9c7c0d627305789d40f03c31940ac865e3be1938ef064c3b0190800035a09f03680e44f82471871600b041731a1001c21633b0838130422250086853021206e20a8238a562a221387b482e0b500200180063441918d5c62217618982c0634119,
0x431641e07290980ca0000870c6c6463210018d0c00e1090a5041c09a10d043042c0de4240c590980ca418072000800c0051b30c9c4ca5630f88d6c2204c70cd0c6c6b05ca0590c882343200be0c501623110bb0c4c16038e0cc16480d0590077161006c27a1a0124837648f068923414e48101c0df00265b80140e200625c4,
0x41fa48d0af12140bc1450019d4c00438000896f006e34e01c92e8046388018971012835601813080b2007006084c02400903d90c06ba10f0020cb06aa71f03589d40f017919889fc65a3be1938ef064c2b21978ed86483b4191800035a09f03680e44f81421238c384e45820b88d1800e1090a5043435810b0a5841c09a424,
0x477c3271590cbc76c32400006b413e17601c89f02842471871600b0434309b884003210c003883c38e10b050082c48c1070d508342d8109037147c53241b090947452c4190f2946c3c641705a801000c0031a18c546b63200be0c602f43171aa0c4c1603221ac8c686b413d18a89e803c27713f09e44f459007716200ce141,
0x46343b4191800035a09f0bb00e407827c0a1091c61c58019480784f631413b85f84f217b09d0004b240682c5020028214809f851827a1a7247822490e0420b700202e23460b98d082ea32913a81e028a0033a9800870402c2df01a871401b2e302540d80000388c740d633438f81ac4e60af13f8cb42f23310bd8cb00de31a,
0x465878719700000e01761398d0800213b189850429013f0a305b80101750d085cc33e17110389d003c27b13a8c4c0c854f01904f46c834701292cc0ac5b600b8de806a27913a09dc4e65821a189cc15e03b00705140067530010d3002a4b800c01b000007118e81ac66817919885ec65878719709fc65a3af1900ac865e06f,
0x44e237803e96006521430150c3c22675300101b000007118e81ac6683ad18f8ac865e06f18d000035a09f0bb00e4a9403c13e09ec48e3401a009d433e78719700006fa07003689f04e427a0b98d1803c27907c09dc2782750d089fc65a78719700000e027c13909e82ea34300405d434017317b85c45ec16f17a85e466217b,
0x44f227013b89bc4ea26e2c00ca44f63400a180a861e1133a980084e63420388c744fe32d00006b413e17601c952807827c1238d0412e1421a0890001a24900808fc66424519c1d4c00434800d12d003a03d01d911c1cc34300b12bc65403819e0ec06420000d506b413e2421230d1c0e634415492c418054c12d16d0056310,
0x47763251590cbc7663221d78c8075a31f00002842ec06d19c02948b01f009e0cdcaba1151210d1c48e34113e8cf448a33801e80ec88e0e62a5863007033c03600000d63340bb8ce40e231d1ab00c06a80461a40068984059260030c96801d3a980086860162578ca80de31a1df0c9c7783261d80c840001aa0d6827c65201e,
0x466217b19601bc6343ab18f0ac865e0000508df471238b0bb0cf001017501785cc14e1710af12000fc48c09705e466217b19600006fa3890bb05b80d633900001ac1de07100e123c11247b08201bc6340001bb0e2c0d816f19981c82dc33323e811c6f202b2da81a46f60172db81046fe0202dd812470e0542e182042f2331,
0x46820b801c0ce8aa40da00006b46943491218d000101750ac85cc20a1710ac05bc20817919885ec6580000bb11ec67a36e23d007001236b0380db44f21a313b88284ea2091398688f0e32e0000d086ec27c0bb8ce401017308285d421417108391e803848d097920425a07000001ac67216f19981b467037700516cc016179,
0x400006d19c01c403847b19e85dc67234300b0ddc0145b3005828000a0a500792bc65409f1948ed06463b01908ac865e179198828c6363ab18f01bc6343b319100003541ad13e09182ea347116917c2521401ab05140067530010d6c2204c70cd828000a0a500792bc65409f194828c6363ab18f0f0c6500000d506b4284039,
0x46422b219785e46620a318d8eac63c06f18d0ecc6440000d506b44f82460b98d2001a24106d89140a255401e954007803600480e46822431a00d3002a34800d12e005a4b402400f46d45bd00896e402671f0628e0407e37d03f09e868614318c121411048101780ec01c2490081d4c00423f1990d2c08a4b701489cc68406a,
0x40a255c05d95400782431a00d5008c34800d13001884b402400d80125c501896e40260391ab00f46d03890970df40fc143109850435048d053920407003b00705140062490081d4c00423f1990d2c08a4b701481a800006d19c01c403847b19e85dc67234300b0ddc0145b3005828000a0a500792bc65409f1948ef064c3b0,
0x40625bd00880e46ac03d1b40e2425c38101f850c42414107e92342bc48502f00ec01c145001892402075300108fc66406a00001b467007100e11ec67a17719c8d0c02c37700516cc0160a0002829401e4af195027c6523bc1930ed06462b219785e46620a318d8eac63c06f18d00003541ad13e09182e234000689042ea245,
0x407235601e8da02740011c58ccc2862110a0852027e14609e869c07600e0a2800cea60020368ce02ee3391a180586ee00a2d9802c140005052803c95e32a04f8ca477c3271590cbc2f23310518c6c75631e00006a835a27c0b78d2c01a24308a891415c24106d957017655401e8d5008c34c00a93001884b801680d80125c5,
0x41a248d05380ec01c1450019d4c00438f059172c3382731a101a800006d19c01c403847b19e85dc67234300b0ddc0145b3005828000a0a500792bc65409f19485e466227f1968ef864e3bc1930ac865e787197028c6363ab18f01bc6343c319400003541ad13e00e02841731a680c06ae07c261012806c00922d816cb8e01b,
0x42e81421a7001c2122170868858216215083852483229820b062001036f1870d6c21e0040001c7863231218d8c8c62a34800084ec0b613d05291680f845809404fc62c3560180d5008c27a00f13080944c006200d8012279140171c0365c501880f46d05970fd8e2c1de38909709186901410d409dc4102750cf924837648f,
0x403e17000405cc69a03b00705140067530010d1c04a4b30138dec02e5b702089cc68406a00001b467007100e11ec67a17719c8d0c02c37700516cc0160a0002829401e4af195027c65216f1a58ec06422b219789fc65a3be1938ed86483b419185e466278719705ec6580a318d8eac63c06f18d0ebc6400000d506b44f8038,
0x425855108a16141623151a40c8823431a08c8c4c16027a00f09dc2fc2790bd964826058a0fc0e2803638201617180945be061130c0604bb01c8d5c0f834f048116c0b64530170c601b813a000955007a13d1b20d3002a4b801680d80125bd0089c7c0d603d1b40e0407e5830c9891868013f0a385041fa27510392140bc47e,
0x495e32a04f8ca476c3241da0c8c7603211590cbc14631b1d58c780de31a1d78c800001aa0d689f007034000405cc426171109050869c75300105dc67234300b0ddc0145b3005828000a0a500792bc65409f19485bc69617919885ec6580a318d8eac63c2b219780003541ad13e00e02e832e02412d40345b90098d2407837d,
0x47663221d78c800001aa0d680e465c34c1a700e46980151a400689740c225c00b496804801e8da8b7e02c2de8044b7201338f83147060be1c080fc6fa07e1230d1c4f4343243842490a08824080bc2e832e3a9800868e025259809c4e634203500000da33803880708f633d0bb8ce46860161bb8028b6600b050001414a00f,
0x448213b0041c7868200d12282604860c8120825c4920103a9800847e33200006b448c14319c803448e02a12285d04860da12082b407a03b0a10d04ab61272a982e0a9e03222383986860161248040ea600211f8cc868e025259809c69604525b80a46a60d625f8160140005052803c95e32a04f8ca414631b1d58c78776325,
0x404a4b30138dec02e5b70208d2c08a4b70148dfc0405bb0248d4c1ac4bf02c0e1c0a85c3040850c67206f18d0ac865e3bc1930ed06463bb1928ecc6443af1900eb463e3ab18f000035a34205089f448c03c01b890468e0191068c3c4160f51078c40422311083001c21a0fc08483ec216360109804821e0040000918284037,
0x467037700516cc01606f18d0eac63c2b2197800014206a0bb0d0403807000011ec67a06d19c05dc04871e1a080246d806b0ca0e2006238000897101885bc016930408c58902912e402a13a0008d5417634d01e84f41ec14106304fc27055d0ba95541b61450019d4c00437700516cc01634503992c408037901596d40d2347,
0x407258902912e402a58501d12d403434f0c78d3407a34901e155c1ba55505715440a237700516cc01637901596d40d237b00b96dc08237f01016ec09206f18d0ac865e3b61920ed06463b01908ecc6443af1900eb463e3ab18f000035a0a113e80dc48a34b1b7002419247a00e00006ec1770388cf403807000011ec67a06d,
0x4298109037106c242415047109c3da41705a801000c3231ad800c6880090108c500ba31a0680c6009e3170ae0c4c10e3110670c3c19a48001b1218100484033920c17a47f01a11f408e47b0c881b000007119e904c66010f002001c01871f01205d868206b0960e080583800088df00265be06116f005a5b8024162c0f24bb,
0x405a45115616240a44b900a8514006753001050c672007006043c0082130091c7c04831106711f408e37901596d40d231304391fc06837b00b96dc0823270de124c33038f059172c3382b21978ed06463c31940ebc6403ad18f800035a0a113e891806e5550a004f80101770368c546423231a60d3000e10b050041c09810d,
0x408234b02292dc05237f01016ec09235306b12fc0b038702a170c10214319c81bc6342b21978ef864e3bc1930ec06423bb1928ecc6443af1900eb463e3ab18f000035a34205080e04fa24601e0d3400e1090a5041c09a4240c590980ca00200300146cc31b1a40c6009e10d189042c42048403384f000238000884ec3605bc,
0x425838a00d8e2006237c00997180945c406216e0090593029930c0605910be930408c58501d12d40343570750d5417634919d04fc272141063957c22c55d08a955039624200689146962411a380d801203b00705140062490081d4c00423f1990ddc0145b30058d140e64b10200de40565b50348d1c04a4b30138dec02e5b7,
0x40001ad05089f448e0370350c886723680a08da407834d0a18ce40001ad1a1028407027d1230cc800c003032801411c427026905009810600384341f810b0a284241f613a00084f46c834c1a60c882163201198c500ba31106712380d048c077120006c47d02381b000010f002001c01807119e9c7c04817619e00246d806b,
0x469600708684002160a0083813021206e21187a883612120a823882e0b5000043862031218b0c7800a3470038434356109050842c2961070269070244426032800021c32318c800c67401b1c581a0b8c04a2c9814c9860301ab83a891e10b2af83780d80000388cf46ee00a2d9802c2ec3411590cbc77c3271d58c780de31a,
0x404231f1190c5c2b83130438c4419c30f066922c32e48305e91fc06847d02391ec32206c00001c467a1761a08ddc0145b30058de40565b50348dec02e5b70208dfc0405bb0248e1c0a85c3040801c018413198043c00871f0358ac865e3b419181bc6343bb1928ecc6443af1900eb463e3ab18f000035a0a113e891c06e06a,
0x414a00f2578ca875e3200518c6c75631e00006a835a34d0088e043285bc01696240a44b900a8ac865e3b4191800035a0a113e81ac69834c00d8e2c2605c6025164c0a64c30180ac865e3be193800035a0a113e81ac6ac3390088e040ce5bc01696240a44b900a8d3407a48502795541b831919d000800c0051a38c88672009,
0x496801d04f0d4835a34d0d781b014a00f2578ca836231c1db0c907683231d80c84f763191590cbc75631e00006a86520a40a000048a00b909e8d9069834c09f833027605b22d01f06ac3390350d2c28602a01b002407a36a38f81ac48c33213e0d0007232e1a38094966027050001413e3290a2800c07600e1a18058ea6002,
0x40000a118a8c6469a0103a98cc80002491a6000cea6332000051469600e3a98cc800003b1a00d7421e32a00010c06603300878ca800041319c8168e3e3190001d4c66401238f8c640002131970010e3e319000043c65400c38f8c6400000718e02103543290001c7c6320140d1835434a0d40d4834c34e0d225d008c970018,
0x42e81760360e2c69c0f5105006420c00710684442120a1290048c83812210782b042208c28e02d821606f08682188300e40010018012021187811095e0220028d1c6220622588100626063259809c62e07425b80a463e08b25f8160e3e3191098cb821e32a1dd8c943543291d98c8875e3201d68c7c75631e2098ce400e31c,
0x46ee00a2d9802c004006004808461e044257808800a3471888188962040189818c96602718b81d096e02918f822c97e05838f8c6442632e0878ca83543291df0c9c56432f1da0c8c7763251d98c8875e3201d68c7c75631e2098ce400e31c00002840d631519980202e60d10b78ccc91c0ef0bc8cc42f632c0000dd80d6170,
0x477c3270bc8cc42f632c1d80c847763251d98c8875e3201d68c7c75631e2098ce400e31c00002840d638119c04d8418019084001c4161120838134a5412421301946440762610128b8e01b1c58d380da3380bb813c2ea0880b8817890803f1c00044b7802d25c81d421a08608581bc42208c10782b063234d20c0390a380b6,
0x4b7e02c295049084c0651c182f8644076243810898404a0b70020b8e01b0b8817871633e24200fc004006004808461e044257808800a3471888188962040189818c96602718b81d096e02918f822c97e0580b980e02ea02f0bb817490007e1be004cb7004825a82a862a33338f8c6442632e0878ca83543291db0c9056432f,
0x468e31103112c408031303192cc04e31703a12dc05231f04592fc0b01aa1948ef064c2131970ac865e71f18c843c6543be1938ed06463b01908eec64a3b31910ebc6403ad18f8eac63c41319c801c63800005081ac67c1361060064210007108872421a1ac291062883c0e518d02ac9740c21078728416112085852c20e04d,
0x475e3201d68c7c0000a112389f46283260f60c80482529127130018820e00c971406220b07a8e246781060038e2803610b19d9718094211124883422210d0d584241424c303b148024641c0910c8c67431803a92e005a5bd0088e0467017702e92000fc37c00996e00904b50550c54666002003002404230f02212bc044005,
0x490205d2a8845096a0aa187811095e0221a1837cafe0ec1a28380b0207d1bc80acb6a0691a38098b060351bd805cb6e0411a58384b0e07f1bf8080b760491a98388b1e0ed1c38150b8608103600000e233d1bb8028b6600b0bb0d040d633e0a28d2c0763403a98cc856432f1d80c843543291d58c780de31a1dd8c94766322,
0x463c06f18d0eec64a000050891c4fa33800085042ac13b027115c32044902a84f46c813f1b1850c05403800480f467e1451a580ec680753199000061c2471a10d1068c34a1a90d3406c349199800428215609e828c27604e22b86408960e7224815427e3630a180a807000901e8cfc06e03c1a400e8b080361be004cb70048,
0x41d858103e8de40565b5034960c06a37b00b96dc08258703f8dfc0405bb024963c1da38702a170c10206c00001c467a37700516cc0161761a081ac67c23f12c15344b231103112c4080241056953c4bc31303192cc04e24306d154c4be31703a12dc0521451a580ec6802b21978ed06461aa1948ecc6443af1900eb463e3ab,
0x4afe0ec036000048e33813e0db40e233d1bb8028b6600b0bb0d040d633e0a28d2c75631e1590cbc0de31a000028407a326051050869e44601d80f00120391558d2466603701e8d300a45880338e000225bc016921409e55506e12e40ea3191a695402e23141930d4c1c434b0708d1c04c3450700d0c1be30f02212bc04457f,
0x424e55305c153c064347013160c06a37b00b96dc08234b070961c0fe37f01016ec092353071163c1da38702a170c10206c000091c67027c1b681c467a37700516cc0161761a081ac67c23f19b00f464c2491a61d4c6643ab18f0ac865e06f18d0eec64a3b31910ebc64000005080e46663610a081c088c03b0a18c306860df,
0x44f836d0388cf46ee00a2d9802c2ec3410358cf806c00901e8c980723331590cbc7603210d50ca40763401d58c780de31a000028448a33c0088e040ce5bc016921409e4b903a81b000007119e8ddc0145b300585d868206b19f0ac865e3b419186a86523ab18f01bc634000050962063033b00689142e824306d090415a55b,
0x468206b19f08fc66c03600480f464c039199891467875319905146962491a600ec6802b21978ec06423be19386a865210f1950eac63c06f18d0ecc6443bb1928ebc6403ad18f904c67200718e000014231919f804c6fa0362dc012090205d25a82a862a34d18c0cecb120522c280e869a03d1a480f0aaa0ae2a881440d8000,
0x40f855e0750d20074356029961006c5920340df002638a00d96e00905c602512040ba4b5055123c2164c303b0c5469a32319d000800c0090108c3c0884af011001468e31103112c408031303192cc04e31703a12dc05231f04592fc0b034b070961c0fe37f01016ec09206c000091c67027c1b681c467a37700516cc016176,
0x402e3130318c440c43770050c3c0884bf02c12dc0525b702092cc04e4b102016cc0164af0110ac865e3b619206a865210f1951c7c6321451a59d4c6642491a600ec68006f18d001c63841319c8eec64a3b31910ebc6403ad18f8eac63c0000508ce81ec13c000890001a1410a9850c45613b02d890c22c13f1b1913024c45a,
0x41ca41f065962c0f21060038d3c12010d07e042c28a10907d914c05c13a00084fc272242006850c44c14105209041b613d1b2114017255401e8d300a458819d8c6467e24519e00d801203919988fc66c03d193091c67034701309f06da58301a81b000007119e85d868206b19f000800c0051a3802404231f0458c5c0e837b,
0x400034d1a48d3c6c234601b091466600109d80b827e07122902e88980e90a084ec07000909e8d90aa20512ab83742860980a28d2cea633201d8d0000034d1a48d3c68c03612280f064c00d11f89804860d912282b8aac18f2a800f0aa803d1248d3000034d1a48d3c48024601b8c8805838304016f818448706812ec15631b,
0x448800d01b8c8848233511f8c9849234c3a98cc800034d1a48d3c6c2346121091866e33709e8d9007a03e2320d4c2860c80a0831cea633201d8d0028a34b0000d346923571b08d1848633601f11906a603c19b050c1ee14109d051469675319900006c223f1930d4c28215123280f88940e801e0c982860980a28d2cea6332,
0x402e5b702b11f810e4b20318c4869039403d0e2803632203b0e0805831a0558c600ea37c00981c463a5d0041171812a4c202c96f80d44ba01192e00305b8014027800a0a502b92d047a75319901bc6342b21978ebc6401aa1949c7c6323c81958ef864e3b61920ed06463b0190828c6360a119d00004fa34d0bb8c54644333,
0x49703210140ec064209e18f0000b7033300e8ec064209e18f000096831b00282846740a318d829466600004f0c783b25b31a48c381502ae07d12b801e1aa1948eac63c0000528ccc6ca03901915380c824619b890c66c3470130d802fe3560298d380f234801d160c32659c0fe964826058a0fc161025806a00001b406837b,
0x46f831b05506a86524b418d800062831d18e827863c0000388cac1043c8195827863c0002e80ce40963c8195827863c0002660c9c12a3be193827863c0002e30ce00b23be193827863c0002610c900d43b6192027863c0002df0cdc0463b6192027863c00025d0c8c06e3b4191827863c0002de0cd80303b4191827863c000,
0x466631418e8c6866c0000018ce40f42b219797406720001ca0c9c2ce1aa194933064e0001960ce00362b219797186700001c50c900ec1aa19493086480001910cdc0582b219796f866e0001c10c8c1561aa19492e864600018d0cd80222b219796f066c0001c00c840ea1aa19492e064200018c0ccc0262b219796e0666000,
0x467400013e891c6c234d1a48c8002e2b219796dc6720001bd8c700ac09e18f0ebc6404b218e0000b6e33903186a865231219d000096431c003001c63800919d800c6720000020cc00f64301980cb06700000048cec68a2491a60cb06700002b40cd869071f18c8c5063a31a19b0c6066632219b800062433a1a2043c654318,
0x463033300009106c234d01e8ce46a61430d7850427e46501f113416e03c00480dc69417200405d421216f021121810058b03c8d3c6ca24502895402e217100f91fc06803901915380c8347013160c06a06c00001ac668177191051469631418e80ec68009e18f05e466217b1960e0864675319901bc6340711958dec638312,
0x401017501785cc07048001b161407434919000e406434701305c403e58301a91fc06806c00001ac66817719115380c824502895402e21451a580ec6807531990e2864838219185e466217b1960df063637b18e01bc634071195827863c31418e8c4867400013e891c6c234d1998d4c2862270a084fc8ca03e2288abc28a34b,
0x46620000bb05d02e01720b70cf40021451a580002781400a104f827432a003843c654000086041821010a18d00000e232b0378c6800006a0360cf001203b1a0000007003601e0c8000213f06604ec05c14105211680f8452048114017203600484f46c814301500f46723560298d380f2592034162810048f044921c08416e,
0x463e34403106a86520002580c446820871890ce800017723f0ce020632c19c000028646419b88b0644337000050c8b433f0d78c5063a0000a1913067c2221890ce80001432250cb403c27f19680004e427c13b09d04f027a198803449234c000090047c242123091065c0191098cb8000210105083041c32c00405ec658179,
0x464c42b1a78a780083300000c78a4e34e0f5001066000018f108c69a1e10020cc000031028c8d3011c004198000062041519782c856432f000172871e34902a0ac865e0002e10e1c69002b1590cbc0005b41bc8ce816031219d0000b0427b1a3819062433a000091ca9c3290e106a86520002630c9c68a08b0d50ca40004be,
0x471432400001b4b2448e191820070432300001b4b14486190819c70032100016200da4841aa865070032100001acb1035401b0df06360000369200b0831c01a8dec638000036960c6a40341bd8c7000047f0368cd825456819b00000723601a887c8ad033600000dc8ca36019807bc0083300000c98a5e3500f70010660000,
0x44821431ac84ecea633200009140781411ac031cea6332000090c28235709c9d4c66400012180f027e35607b1d4c66400001e090427a33b09b002467671f18c800021220d194066813c31e1e18ca00005cb2638c9433209e18f0eec64a0002e192fc63e0c004f0c7875a31f00012c4b6a3270fe8e5064e0000359670648068,
0x40763400000d3468c03c09e8d2c6a61451a580002841402320d2869409e18f00004fa06d01b85cc6320fc38f8c640002460a104ec21a35f0a29c7c632000123050827610b1af03ece3e319000091828413b0848d74054753199000048e14301e0d70130753199000048a1431ad8320ea6332000090c28635a04b9d4c664000,
0x4652246197153c55424119d912814600011f0d1848803701e090827a31d1910c5063a00013e8d342ee31b1a30df063607119580000da27c13909e82e63351a181c465600013e09c84f417519a0d080e232b00005d84e633219a9d4c6640001a68d186c224118f0cd013c31e00001ac2ec3531b681c46560000bb89f0680364,
0x464400013e8d84b100381220c7465c2471ae09046b214219504f463a13f066090c22c14111484ec05c45a03e15781d44520480d580a634e03c964864658a190923c11248702105b867a03d01f05cc63246415b88fc64c17100f85dc67047f19b0d1c04c5831a905d41104841aa81b067806b1aa00004fa3612c4091006e322,
0x43a406b1aa08fc64c00013e8d84b1031d190921c08458b03c85b867a34f0c785cc63203619000f46441431ad955c1ba24418e85c403e17719c11fc66c347013160c6a417504412106aa06c19e01ac6a800013e8d84b100381958d2828215123280f88940e80000d8468c14201e8c8869414319b850427e46501f00f0640037,
0x466c347013160c6a406c19e01ac6a617718d8d300a458818e80004fa3611228ca065020c196042063420b0b5841c0985191a6105465e000108043041c10a1880ca46541411ac091065c13f11284ec3602430e580f41d014319684f4146247194890415a451156955455c44b073953c0640381958d1c04c5831a901b067834d,
0x41c016f03916040fa47d0238de46745b519392c0682310194842c43e20f128843420021112610ac69e52f1a8108c69a5271a70c9c68a31f1a2131c64a4bf18f97286925c21a40e3858638607696583a858e0710d683e235209385046b003819004f469603d19100dc07a1431ad95884c855a0ba155415c55102885c403e47f,
0x482804c0830c6821a35f0858d7821235d224013827432a09e8d2c27e3560a18d682823572a8836407a3391210cb848a3281208c7868e0260b8807cb0635223f8cd80d833c0358d4c48e3330bb8c6c6980522c40c7447e32600009f46c231f19e85d405e17301c120063858501d0d241d244d03884f865413b02711240aa345,
0x463859302996140743571590d2416e45a19f913067c17100f85dc67047f19b01b067806b19216742fe03c19000e46a20371980d8463e46418c80004fa14318d0d282863370a086d400046418c8c7090202f2c280e82e833d1a480f02e631901b0c800720551a283802de0722c081f48fa0471bc8ce8b6a3272580d0462032f,
0x46360000bb8c6467a16f02105d405e17301c121864248018e162c0f258501d0d3c56034905b914845044c0a904f065414318d05042a213f11084ec44044a07400f06400371980d1c04c17719c05c403e5831a911fc66c06c19e01ac64859d0bf80e46a236118f919063200013e8c6c67a16f04485d405e17301c1238646480,
0x463e17319100002dc32419a81b063a27d18d89cc63827b19000002e632219a09f463627318e09ec6400000ba8c7868e58318f00004f632003c160c63c00013a8c6803e47f18d00002e231f1a901b063a0002c18c7866c06c18e80008fe31a19e01ac6340000360c7466417718c80004e631c1a985dc6320000358c6868027d,
0x23311398c704fa31b13d8c804ea31a13b8c784f231d0000c642fc59218c80004ee31e0bd962863e00013c8c7464606c18e923c63c0002c90c6464206c18e921c6320002c50c7c11216e192000091e31e02105b86480002438c6467a17718c85d463c171]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 5 9) (rowVec 5 13) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 6 25) (rowVec 6 29) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [4, 5], Gate.mk GateOp.and [2, 6], Gate.mk GateOp.and [3, 7], Gate.mk GateOp.or [1, 8], Gate.mk GateOp.and [0, 9], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.or [10, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_75477__k7

theorem PEqualNP.Outside.V_meta_75477__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755898088346388616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755898088346388616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75477__k7.upper, PEqualNP.Outside.V_meta_75477__k7.lower_0⟩
