import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75495__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (16782919686110636168 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (4008241384 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (59528 : ℕ).testBit (tableIndex x)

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
0x42fc00000005f400000000009e000000000000003c80000f18000000277000000013c0000be00004ec00000000004ea000000000000013b0f1000000000013a000018e00013985ec3c21e000003180d61df0ef00004e427104109c0000000000000027400013784e42700ea0ee801406002f00d000c00c008000800800e00c,
0x40b6000000000030c00000000000000000000000504281140000000000000007b027e00000000004fe0000c280000b400000000000000c9000000000027e00006103d61ea04f800000027d0f489f027c27b00000004f400000007a01d6000000060c27a18209e06040002790f38798300000000000000008300007942fe0c8,
0x408004c07700000002900c5851451e28e0100a3400000000007c43e028c14583b40720001450a2431405d0a2050c0b814200007bc000000000000000000000000000000000c481b000028800006202821ee06500000000000c3850000000000000000002870000a1850a0000000000508000076000000000014187b4000000,
0x40002970000a580001f614a8000000000000000031c000042800019c00000000000000f200003340001f5078800000000000006340bc2940a4000000029300000000000000c60a48000000000000028e000000028019800000000000000f000000000da1f4065800000000014887cc00004e0a300000001f200003bc10804d,
0x400008a00b8a740be1940c98000000000000052c01a06f0a5000000000014e00000000000fd0084324041000000000000014d80000000f402b02243f229a044021c1480a3000000000006e000000000000000000005320000fc06440000000fb806c000190000063c10c0f3051004014200000000005300000678524000000,
0x400000006883dc1a00000000000544000000000000007000000c40000000000000000000000066008e14d0000000542000000000000019700006580000000ff000000000000000000000000a603d814c0000000000540000000000000008b07a80883fa00000000003f8000000065408429f0fd800000029e00000000000a5,
0x4000000000034829c2aa000000055200007d80000002a800000004040000d0868033e20100003e800019e10000000000000000000000000153800033a01315301800000000000a940002a400003e401c19c02400000002a3000000000000007c00003360000000000000000000066800019900000003fe0000000000000000,
0x457e20615f0af440a2bc0000aec5742b915c000000000015b8ad856a2b41598ac80002b11580abc55c000000000000020400000000001a5000000034800000000000002ad000000000000007e800000000000003f0000000000000000000000000000000000000000000000000068c55800000000001180000d10000556203,
0x40000000698b240000a7000000059000010580000000000000b1c00020a0000000000000000000058c00000000000002c5000069c000000000000000000000000000000000000b10000000104800000000016180000002c200000000001a6000000029e00016080000000000000000000000000082040e0ff07f0b00000000,
0x40000000d5000059e0000000864000000000040c0001a900000001aa00000000001a800010c000042e2ce000000000005705408583500430278544000000081085400000010a0000202000000040000021300005404242cd1088000420000166000041e20e1068830000000000000000000000000000002cb00000000002ca,
0x400000000006b835a1070d6000015407100008780000000000238000106028023415201d011807005000006b000043a00010e00000000000000000000000000000000000000000002a6000169000043600000000000001050000868000152000000000000008200005a20000d58000000000000000000000000000005a0000,
0x412210b0588000000000000000000000000000e821409000000000000000000000000000030836435e00000000000000d8000000000001100584241600000000b6c5b40af05700000300ad047800000000000000005b200000000902100ac16c00000002d716b0b5443e000014835c1562d40000b4c2ae1560aa8550000000,
0x400011000a06d00e600000000000002de00000001640001110000000000000000000000000006cc3640000d880000000000000000000000039043c1b4000000000000000000000000000510000b74000000000000000000000000000c409208700000000000868b7000000000004304420000d800000002200000000000000,
0x400000000000000000000ac86dc23000000008a44500000000bac5d4000000000044e1170000ba40002e8173845822a2261730b9400015806d80000000001128000000000172089000000000000002282e3059800000000008984480001b6111800036a0000000000000000000000022207500001d00000001710b845c02df,
0x45ea000000000000000011602d02bc22b000000000000000006ec2ba00000000000002f417988a800000017900000000001788000000000000000000000000005703742f0000000000000000000005de15b0ad00000001b91770000000000000000000000017680000000000000000000000000000000000000006e02322ec,
0x40000000df000000000000000000002fe06e80000000000000bf4000000119018c462000000000000000000000001b800000000002c400000008c000016111786f41260000de00005f822e08e00005f600000008b40002fa00005805f200017c00000762f70af8bd8000000000046c000000000000016a00008d0000000000,
0x447203211c0000000000000000000000000008dc000000183000060a000182025023c0000000000000236181819446a000000000000030208e88d00000000000000000000000000038000000000000000000000c041bc000000000000030000000005fe064119800000000000000000000000df80000000000000000000000,
0x400000000004881761c800002e848600000000000002421860000000241000000000000004a838000000012008fc00000006f81dc1720000000000616000000071c0ec12111f04801700b700007182c803d0e280d40881c405b00000001c301a08f400016300008f000030a08f80f061230811d88e80663070000708382000,
0x406c01f0b300000000000020c500000250150c4c00000018900000000000e602fc6220000000928620000187800049230e03c80780cc165000072c17c0e2070805802a00000000000002480e5025c000000123800000000000009180000001868914000000000000012c0bd0000000000244000000039207805e0000000000,
0x4000000000000000000009501a4252000000000018200000001e80b224d00000001ca00000000000000000000930496000094000000012718a8498000000000049400000007201a01c6000000000039a000000019c0b0167000000009200000003000000000000024058000029000000002b0130490000000000048c000000,
0x40000000000000644321000000000032018f8c780000000000c74638000000000063625218d0c6463031704d8000000000000000000025112804b800000004d000000000004c80b425a0000000150000000000014c08a00000000000000e718b05a0000000073000000000000000000001ce127800025800000004ac49c098,
0x41d003e025000000033000c803c04e000000073c65e00019700000000000000cb4000000000000000032c00000000000001958000000000000000000032a00000000000001948000000000000000065000000000000000001938000000000000000064c000000000000032500000000000000000c900000000000000000323,
0x42e03431a10d046801300b785b867e16d0b60cf80d407d0ec0000000000000000000025f12f09744b825b0eb87583aa1d412d074c3a416b0b5030800000000000000001d112c89604ae33d12b09544a82530748cf02d233b01b874001400000001f002433a03d8ce425e09c19c0cdc66c0000000cd46683331990000000331,
0x400000001f831009604601c00b800026413184d0266055099000000000000000000000001aa09883b41771a98d486a20000000000000000000000000009d13085d86a034f1a70d340001751a60d2c6942600ba000000000000000006923481a3800068c3450000d10000000000000000000000000002621d906185cc2e4171,
0x4000000000000000000000000004d6000000000000000000000000000000000000000000000000000000000000000000001350000000000000000000000000000000000000000000000000000000000000000005e8000000000000000000000000000002690000000000268000099c000000000000018a2660bc89942f01db,
0x40000000000000000000000000000000000000000fc0000000000000000000000000000000000004d80000000000000356000000000035500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x44dc26d0ee04dc000000000000000000000000006b2000000000000000000000000000000000000000000000000000000000004d8102080000000000000000000000000001ac0000000000000000000000000000000000000000000000000000000000007f09a8000000000000000000000000000000000000000000000357]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x46b40001d68d7c4a26281ad000075635e19b9eec6b200015a8d7466c7bb1ac800036235c19a9eec6b20000518d6c65c7bb1ac8000c5035a18b988862c30e17118946300060e70d085ec62718c9c7813603a1978dd860c6291289d4825c06e1980ea862678619c028866861b18d187463861f18f188463e62b1908000f76359,
0x46b40001e30db06566281ad000078836b19518a06b40001e18da86526281ad000078036919418a06b40001df8da064e6281ad000077a36719318a06b40001dd8d9864a6281ad000077036519218a06b40001db8d906466281ad000076a36319118a06b40001d98d886406281ad000076036118e98a06b40001d78d80636628,
0x401271e04d9d4825c2a71ad06c46b83ab1af028c6b63c41b58ebc6c07bb1ac8000f0e2a91b7000c95e0a2052000034401904f82601420350d48d1834e3440d28d0cb9e2de2da087835e1680d680d835600938f026cea412e1d58d7814635b0d88d7078c36c1d68d7cf763590001e1c54e35a19698a06b40001e40db4658628,
0x46e00190d3821834a0370d180b495c003052000014206604f80203523482dd035cb722d90d785a035a0360d58024e3c09b3a904b854e35a1548db836235c1d58d7814635b1d98d887603613dd8d640007871558dbc0321a5051868c05a4ae001829000009f02902840541a91a3869c68a5cd16e96d85b01af0b406b406c1ab,
0x46e23333c38dc000027f1b78cc8f0e37000005ec6dc3313c38dc000006f1ad00643520870d3811434a0370d180b495c003052000014207904f8020b8410c2dc8b685581dc1558dbc55236e1538d6855e1cf0d5802456233a0d680d8e3c09b1598cec35e1683a904b836235c1d58d7814635b1dd8d9876036115a8d74000787,
0x44162ad0000848a6837300209f426027b0ec09cc41627510609dc41a27910709fc6de7871b800000e057f0bc8dc826027c00205e000427b03d85dc0227871b809fc6de17b1b700000e016e0b805c82e827213a09d84f071f1ae877056226015785d455a34f1558d3855234d1538d3035c35215a8d74f763593c38dc00002b2,
0x433e007013043c01c00038f0c3c62e004105083041e37600384241021070bb105c44a008005800c22410d12b842c4aa5170cf001c04c10f0070000e3c30f189801041420d1ba8890828139004002c20c007001844821a256085895021225228b880000e026087803800071e1878c4400820b1ba00b84222b01078abc41a2ae,
0x461c05c0bb00082f2372109806021e00e0038098e3e35d13c88384ee20d13a88304e620b0ba850c2e61420b8816c2de14124c8c409140b9241047c8fc16223e08e8afc23823d00c40d4001036872c2f636e0378d680003770380de46f637f1c38e50b3a377003842c2f41070bb04243b241b114002001600308904344b0517,
0x46fa0a425a812070c19725f030014809c1058804a322a710683e8a362a81078808a3e2aa0378d68f763591590dc47763661d80d840001af08708442ee0091ba001c21a17b08385d82121d908589848461b8004002c00611228b868042002e1078dd841a3751058dd000a0b429a0dcc65a06d18f063062c1f218905106201ef,
0x42de37900209f426027b0ec09fc6de7871b800000e027213a09d84f01791bc001c21613808484dc20e0e920902c821a1d0002002c012374001844861c05c003809821e00e28b86800001af38f08448f61771bb00040d60b903680f091618c24003b863e1b818a045884417b20c831421800708385d82121d908589840e20c4,
0x475e3601d68d7c2f636e00006bc6ee71e1088df400206d12281ac0624900fa91ec28606f1ad00006ee0701c605d46f800103689040d6031244062c8f61420378d680003770380e102e637b00081b407806b018920009647b02d81bc6b40001bb81c06f81711bd00040da03c03580c49000ed23d85040de35a0000ddc0e037c,
0x44ea10613b86b04f21ad2ce8ddc6f01f925804886f414a25901446fc19425b073070c19725f030072a0f926682682de3790b88de86fa0a425a81202e637b1c2865897a0e40ba8df00e20c41c6866498a0e5052027000e0260878038a6837310980600de35a3dd8d645643711e00da47703651d80d8479036d1dd8d98766362,
0x4826137003809800a0b429a0dcc4260180001c7861c32c0848dd801600308c80242264300bf904c1d200701300141685341b9884c03000038f0c386581071ba001c2161e6084879420e17f218846400400b0028bc065a06d1928a549320be24889140d800103580c421a1d023d8dd80123742960ab02ec0020bc8de04e61ab,
0x40062e60028b9c00000620c8020a3a3141c080040d623a03689208fa1ef24b07dc6222241950bd082813921782080de35a00001c06f23920bb841c012380017083c4b020d12b882c4ac21300c0000e3c2100868dfc67820e017002422620d12a882c4a841309c084c03000038f084061c10b1bf002c006119004844c8601e5,
0x46f637c1c90e502ee71e108041c70200103580c40da0be23d817093006d187844465811920983a486017f0378d680003770380e502ee535083800c6ea37500282c862414418701708fc16223d00c40d400103680f09000ee18a0e04a382a928b867800e0260378d680003770380dec6f817738f1048832008105083470400b,
0x4a683731098060e3e0110378d6879036d1d58d78f763591590dc40001060bb81c000a1af1c100b841e19f106867841620000008484205171ba80040d603103682f88f605c24c01b461e0b219602d000800b0018dd4a2e19f10700b841a38210583a001238020c07748260e90038098a6837310980600de35a0000ddc0e0379,
0x434e0450d280dc34602d25a812036235c1d80d840001ae1530aa05542ac15716e414a3751ba8844340000109145c70800708689b821613808484dc000106087104c70600708584e021213720902c8a2e37518701708f4031035000421a37f03682f842237d1ca83e46ec0f3266826895c003052027021e00e24c01b46580b4,
0x44e61ab0bc0008b3a3770ba8df02e637b0b88de82de3790388e142f636e0000d0c6f83771bc8dec6fe3811c18e1070e38b1c60e502ec38600105bc19417504205cc13e17100f85e451248511f923c48848712011fc38647b11c85ec6dc0001a18ddc6f63811c18e2c2ec0711c282bc56003e1a482243580190d5830c35204a,
0x4b6617703881a855c37b1c08e2c7063941c4001c20e0c6086878c21613a084820483a1b621386e483e11820b83686320ef1918634636146189862890a23f247891090e24023f870c0e000103682f893006d19602d021e00e29a0dcc4260180378d6800071e1bd8e0470638b1ca05dc0d40051c38de04f21ad13b86b04ea106,
0x41065cf03997340e448005b0ac007c35f0ce0d741f037d00806b00325b91ba86ac1861a9025069c08a1a501b868c05a1af062132c25a4c90960290000002005827c4a00051c397444442a70a98aa42a82ab0aa8ab42ac0a1012001c04c21300c1c7c0220090bb8ac86e21b11ae0f186d83c41b5828c6b63c81b68eac6bc000,
0x436235c1df8da076e3641da8d8c75e3600518d6c79036d1d58d780003770bb81c46e600708689e02161e6218846400400b0848dd820e37400282d000e0260878038a68373109806000071e0040c38658387017082c40620d0d214c84565300dd0ca832032804288441a220f0a6925861e4940b2147022a3930880e4421e314,
0x471410e1c10428b8c0d92df02c056003e1ab03d869c0f51a603d068c06e0d600643560c30d4812834e0450d280dc34602d0d7831098412b25d049c970124259014414800004f8940ba22221ca8c4493006d1960e1c55e2d218786240d603123d88e4012177153854c552154155855455a1560508090b6402838f8044564371,
0x46d03b71b20ed46c63b01b09eec6b22b21b8828c6b600038f00201403120d616f4b8e5bf0520e2000e107041042418e10d062842c0d442e05990b02b841808a000021c3151948cac00637600002940a209f18912cc0dc4ae02a82840480a31ad8ebc6c03ab1af0000b663431a306b46e80ac1bd8e20b6c08e1c00424b7808f,
0x40103120d606b896a4c926592e098438901708441f820f045882c34220d07d14ac2b65210ac146c2ae004005800c6ec32a02f8ca008e3230678c6404231402f06a80321a514f868c3f61a90c9869c3244ca01613200884c304b92ec24a4b907112d00561af04e0278000007013043c01c21300c06c46b83c61b60f106d63bf,
0x475e3600000c4c1405b715706ac7160020bc83082ea12f0b783282e606c0bd8db8f0e37000005d82e007024209e471402e10883f041e08b105868441a0fa295856ca4215828d855c00800b0018dd865405f194011c6460cf18c808462805e0d5006434a2a1003809821e00e109806034e1920d4864c3461fb0d88d7000071e,
0x414838c0d58e2c54e153154855055615515685581420242dc00407603611590dc475635e0000c4cb661ac1be96dc55c38d00c868c5481a515106a43261a70c913280584c802212d00561af04e02780001b11ae0f186d83c41b58ec06c27bb1ac8ac86e20a31ad80001401ac0d5029071800004f848c14a0c3259052414635b,
0x46f40ac0d58e2c1420240378d682f636e0d88d7079036d1e30db07803691dd8d987703651d98d8875a35f1d58d785643710000c4cb662ae2db86b071e001035847c0da03c24187c89000ee18b88a062811620d05e883206a085001c21208120b88940de35a0000c4c6f80701bf85dc21c10c083002471c0a40d70dd496a048,
0x42ec00238f8d742f237813c86b44ee1ac13a84184e61ab0ba8df02e637b2ce8ddc2e237a0b78de470c1971bf06507262a61c6866470a1961bc07e472a0f9038831035c0190d4812834e0450d280dc34602d266826899612d262839497c0c025e839096c1cc258048814838c1be8e3454e153154855055615515685586ec0d6,
0x46b83bb1b30000e3c0091bb82943441a40d306a02ee06b0868e08706107074800021c4131c080040da0be03580c493006d23d817065838738f80440e23730378d680003771ca05dc01030e1bb80040da0be03580c493006d23d8170658387187844400400b0048e3800a3822098e0c20e3810868dfc42237d087803800e026,
0x46281160358e088320c50378d6800071e0048ddc6f80a50d1069034c1a803805dc21a3830d70d2853c2b001f06b00325bb06c06bc3284b60e606c46b82b21b88ecc6c400005286883481a60d406a86fc37d086970c1223520a60ac007c38705c86b003248b0c606bc6fa31f0dc08406a64220bd92f81801ab0bc0ac86e21b1,
0x47041a305106941461a704306a410e4ae00186ac2f02b21b88eac6bc3c81b68f186d83c01b48efc6d03bb1b30ee06ca3b71b20ed46c63b01b08ebc6c03ad1af80000120a503686b471a0721ae83e056003e0d6006435e2a32e6043c99212c0d88d705643711e20dac0000a50d1069034c1a80d50e4470403c24003b80d8001,
0x411e5b905796d01565b604716c81543610ce8d7c3383590cc0d581ec3520a60d4432a34e07a8d301e83490448d180dc3440c88d081102b001f12c02444b202892d40904b809212e824e4bd07212f81804c209593141ca4cb096933413437e1be85bc14017305085d41e40710b212541c227301389dc04427900e166417a391,
0x46c23af1b000000120a50368e4000e109063842c0d442c115043c01c41808b0ca431c10d1c1841c70071f1ae89d42a031507705d870c1711bd16142c648101e0e5436a3930880e3436438a0870e181223850858e082143800848df40203780838de815837606b17443685cf03997243605c606c970821a5c10d796f81605bc,
0x46ba3131c789d420c5b201405c46f45b600b96743963760798df414837a0a50e541f22af0ba86b80321ad1c689e403827701109cc04e0710b205d41e417305085bc14059905e92541c24b202892d40904cd04d0e447041a305106941461a704306a410e4ae00186ac2f017b1b70ac86e27bb1ac86c46b83ab1af0f206da3b0,
0x470a1961be82906f414a038831055e1750d7006496405125a812097a0e426283943460a20d2828c34e0860d4821c95c0030bd8db85643710378d68f763590d88d7075635e1e00da47703651d80d8475e360000029435406c0d60e3418e42c115042000e3290c704344e210b138041c4de176001043c01c41617285e46f071f,
0x42564be06012f41c84ba09392e02484b502412c80a24b009112b800606f1ad0ac86e23c81b68f186d83c01b48efc6d03bb1b30ee06ca3b71b20ed46c63b01b08ebc6c03ad1af8eac6bc00000482946e40020bb85102f23721898e3c8fc1622bf08e0b640280ba8df02e637b0b88de8b6c01703500042de3791bb03cc71a199,
0x420e37a0560dd81ac5d10da173c0e65c90d817181b25c2086970435e5be05816f011e5b905796d01565b604716c81543610ce8d7c3383590cc0d581ec3520a60d4432a34e07a8d301e83490448d180dc3440c88d081102b001f06b071a06d1c80df86fa1a9043869c10c1a5051868c1441ab0bc13341344cb09693141ca4c2,
0x468634805206b46f802f1228ad04862b31208ac847e2b1000092048c54b1bd80346ba105264014cb320e02e6804c78836b1590dc40001ad05081ac4fa4951c80de428847e0b10c4c71c06a000843c01c10d1c1841c7000711b99c7c0221761c30e5436a3930880e3436438a0870e181223850858e082143800848df4020378,
0x475a35f3dd8d6456437100006b01481aa1c70e04824113087803861e1f838f802400000925706ac70602b25a817813c0000d500641420290d4821c34e0860d2828c3460a20d782707603610518d6c36235c1d58d78f763591590dc40000a418a06b095e380000027c0560a101492d402c4ae02a828c6b63b01b08eac6bc000,
0x44ee10b13a10a45e24211760c903fc31c0fe84243bc1070ee931049c4bc125106444c09e0000c507000a1014843c01c4ae1c19c7c0121aa1c702946e43c01b48ee06ca0a31ad8eac6bc0000d600247200190d48a8034e29d0d28a6c34629a25f816096e057259809496201e0500e3035e09c0d88d707763661d98d8875e360,
0x4b320bd24a8384722382266826896a048259014435c0190360e3414838c0d58e001420290d4821c34e0860d2828c3460a20048e402f636e1590dc4f763591e40db47603611d78d8036235c1d58d780001ac2578e44016005059000c2225171c2104c70221300c043c01c0070130c3853271f00480000104af0d58e0000e10d,
0x499004425a00ac21e00e38f802478c36c1e20dac76036100006ac00609f1ae002c00a0b20018444a2e3842098e0461c377109806021e00e0bb000800e2e438f8d742f23781898e3c4ea1062d900a0b6c0172ce872c2e237a13c80704ee022139809c2ea0f20b982842de0a01bb03cc6fa0a41bd052872a0f9038831055e175,
0x427618018787e028a03d3a9826ce3e0090d50e3814a0032578e4475635e00006b088e37a074041800e20a017042418e20d0d210b02b85300dd002472010f007084c03071f00486a871c0a500192bc72220f0a688441a251c08a842c0d410d06290602283ab1af000035800318a8ca46ee376195017c65004718a017899402c,
0x472802f123834848a20a2b20190ac623301b00180720db12189644821d211f87448bc13f2270320076049124839c0007521940d286b435d01e04fc72600601b88d007211b23087b489413d00000e868c35d01e04f472400601b824c07215f23181ac8900ea00000e868835f01e04ec71e0050a1860828213c09f860427a13b,
0x40265cc029932408e39203a17381324cb02f86a871c0a500192bc72227f1b79e1c6e017b1b70eac6bc3c61b60ac86e23c41b58f0c6d43bb1b30ecc6c43af1b00eb46be0000d6028465032a0368e540c856506900d800c24601780e437c2450eb090c3aa2410ea08fc3a64560c280ec0922490738000ea43281a90d74078141,
0x40041791bc09e435417502e89d420017100f89cc42016f01c09dc59a07118505cc09a597123963c24248b05d160c38447f019960423c47d01d95fc3825870e3120c0ea03b024851407a2490739d4c13671f004911c6f437701416cc04837901196d406a37b00b96dc05437f03016ec0cc387030970c0f238f058972c1cc390,
0x472239303609f4b125910380e5c05e24712f09144ba24312e09044b623f12d09241ce0003a900f0286396017891c4bc24512e890c4b824112d88fc4b4142002850472813f1c984f472413b1c780f407435e0380d7009e35b06a8d4c2063470808d141fe3431078d2c1a659a187166039427c002125c32049504289ec2de176,
0x44ea01b13d88744e608d2c80410b101022c003fcb301052cd02a42f636e00002846503911950e4c0d835f1ae8d3468a35513e8e6000417506605cc0d816f00d05dc10a171007923417648505c125803a49400a05e426006a0008e040725bd0718e240a05c509485ec6dc7871b801bc6b43bd1b38ac86e23b51b18000142328,
0x46c000005093240d64cb0bb86b073418f0bc00082ea1330b984c82de13124a81942e20540bb89882f636e0000d744e827213b09e04f43910388e646f007113189e41842770b909d42e22730b805e06a27871b8000035875215809f072e18f0bc00082ea1330b984c82de13124a81942e20540bb89880e039713c853c4ee211,
0x4e3e1ce000001801030f1ce001427e3930a08e5027a39209d8e3c28639601d812428a03d0001d4868c34a1a90d686ba3441af8ca007839b021920410637c0050c545385b805f92d47123130a486a871c0091c812cc04a4b9033930c49a1af04e02940064af0149c7c0222b21b88ec06c23ab1af1eec6b23bf1b40ed46c63af,
0x49280711ce800013e24f05080a499a1ff25701546c22371a100e88c81ee22386086583871878e700121da0a1001427a1880a087a027e27b09d89e88c623622506ec28a03d3a980d814a12d1af0048e3e1ce0518d6c79036d1d58d7878c36c00006b499634600300f470800b00282c80061112098e0421e00e28b8e10426018,
0x40001440a104e827844d1d0005cb6e1231bd070896400c2c104045643711d78d800001ad04f89f40da3471cf808c6f011e2da8594b000ff25800805643711d68d7c0001ad04f89f40da3451cf08746561f70bb00084f439924b89242e205413982342de0a00b982842ea0f20bc863c2f636e0000d747223932cd89d04ec278,
0x46a63a101c001806e0922268e8027a39209d8e3c6bc0121ae00346900161a38e7c68a39e26500b099004425a00ac0760490a280f42863963a980d85643711d98d8878c36c1e20dac76036100006b44fa03c036827c7440612e1893070c12125f0118b1c1031590dc477636600006b44fa06d04f8d4c7420050a0860c27e1ea,
0x4010003107084021410c1948e8c00e10709c84343c610b09d0424102415111909c37241f08c105c1b400018d043862031219100147420050a0861427e0c809e84f42760ea22b86f889e0db225846c89215f00005102843441a30d286a40391cf0180b761661bf071896c0412c3034c6940db227032027c0050a086148ae1be,
0x44ea17113985c0f0e37000009f02f23a700105bc26817b1b70000ea413f0bb09f02e41740b805e074c001035810c0e203224081308f61430378d680003761be81b02ea3a500081ac086071019120407e47b0a101bc6b40001bb0df40d81731d203a020c00710500b82120c7106869085815c29806e821e00e109806000071e,
0x414635b1d58d780005b52de97143583a5129883005c10800388441f610d13b083c11610b139882c40210709c94a45dc4250ad14842b041d0db14645c6415111801001621300c043c01c00701300000100021880c6064071e1d200082ea3a50b98e902f636e00005d86ec37d0bc05c02dc06c1d40de00e226313c83084ee172,
0x44405c01258e303625c80e685ec6dc3c01b48ac86e23b81b28ec06c20000bb027c2f00711d5001427a1880a0861c27e14009d83248c623623084740001420a20d746be03d1d48024e3c3a419080c0632021188810098212825c83889621650018d7013c0000d50e3814a0032578e4401239005080d477a3671da8d8c75a35f,
0x40041791d385dc0223b01b0828c6b67bb1ac8eb46be2b21b885ec6dc00038f89f02e01740b901b475838f01e858468a0201af0048690016258859499402c25a00ac0760493a980d889809e1d68d7c78c36c1d80d840005b50d684ec13e3ab00105cc3161750fa85c409616f0769224484491123120416e37c00516e0010384,
0x475c00413c853c4ee21113a8b304fe36f00009e84f82722c08eb41481ae1ba92d40900a4000027c75613a00285040fe13d03e84fc74c14501e8a9c4be75301b06b074a0a101a8ab45ac2ab16a8aa45a85bc01c96e00205c402816d004638003b0df007838803b8de007614303d0abc39e47c01c12001da48406512301e016e,
0x435204a0d3811434a03705200001421292e201407200e01c402ecb3001c2c8054414635b1de8d9c56437100006a854c48d24a81ac5502aa15602784f23af1c1068c05a1a9025069c08a1a501b82900000a107196f00723900700e0017059801116201a80a31ad8ed46c62b21b880003542a624292540d62a81550ab013c277,
0x451417107609cc3ae49700d125014048c078121019448007691f007047b0a0850c0f417700889ec0f61ab0048abc39e1791d38a9c43c5b50838f106d63c61b60eb46be0a31ad8ac86e227f1b781bc6b47871b80000e3e27c0380de02de37507986b86ea4ae0018eac6bc0001570a986ec2a81550ab0b720a51d80e0834602d,
0x42e807013e0eb875203c1c784e800a35c0068d7802434501005040fe13d03e84fc74c14501e80ec0924c802993281324b100f1d4c06c0a000006b071c0a51d817340265b80080e4402a37c0e216640365840a809d00082791d789dc75c09f04c0ab45c22ab1700aa45be5cf03a0ddc06239300e81a800206d01d85d4516173,
0x468a020258807868e00c25980946a604625f816069604125b815c7261101af004835838e0d5802414a00325780a49940991e30db075635e1590dc47663621dd8d9875e3601d68d7c00071f0358284b9c37d1d780104ea06913981f02e00020b78dd42f23a70bb80444f607b13f8dbcf0e3700bd8db800071f1bc09d84f0172,
0x467a17103e05ec6dc7871b800002ec1780b709cc75c0922268e8006c00609e8e4827638f01e8ea46b804f2cc005472037924a02802dc35d0b887d84ea10024b8c344e608d1a4029cb062142cd02a44f83ae03882dc2ea04c0b980fc4f204213b81389000432c200d06f20232da80d407604901c8e7828a03d3a980d828607a,
0x4142126155835c55a21f2df0240b760d82e0042c7040df1bf847c70830b03500040da03c2440a4490c0cb241851490004b0b800082ea16e0b985b0b182cf2c508602ee0110d5802454e0ad15482b813e0082dc802814635b1db8d905643710378d682f636e3c38dc07603610001c7c6f81780b701c04ee3b000105d467c173,
0x434602d0d4812834e0450d280dc14800005084a855a10c155835cb8c0712e18244b760d81c502f070e0b91bf88f40d400103680f091c0cd245851c90004b15382b45520ae04f8020b7200a2c38858b2421a0518d6c77e3681590dc40de35a1d80d840001aa1be01c04f21711d88df434602d0d4812834e0450d280dc148000,
0x46e206f1ad0ec06c20000d516e04f207024285cc7663820d180b435204a0d3811434a037052000055a10c05083985560d72e18244b940b12dd836070e0b91c702587200e01bf88f454e0ad15482b813e0082c38858b2c21b2cc007091629324905209280a10518d6c78636a1590dc476036100006a8b702790b981ac76437d,
0x490838a0ba84bc2ee0110d580242f23a72c0853c0de35a0bd8db8f0e3700001c7cb7027c13c85c00e03b41c1068c05a1a9025069c08a1a501b82900002ab16d82841c62ad10f97080c25bc01c97002163860908e000ec3900708e1048206c00081ac76449405092203162a70568aa415c09f00416383540a31ad8ed46c62b2,
0x40da03c240012c54e0ad15482b8b7200a1590dc40de35a0001c7c4f01711be01c076e0bf25a80581400000d60e3813e0081d80d8414635b00006a8b703480520ed876027600205e474e27b03d89cc0f816f01c11f41d827503489fc6de7871b80000e3e2780b88df00e027c1da8c1c0d40011bc0dd40da3ac0b700082e63b3,
0x448638011f0dec38637811d8dd80640701db827c0105b900511ec0b647d07611f803e4850f992343e83af1b0028c6b63ab1af0ac86e23b01b08000e3e2780b88df076a37d0d180b435204a0d3811434a0370520ed869205613e0ed455a10c155835cb860912dd836070e0b91bf847cb0a1c403500043560092418514916147,
0x44fa0a713b8138b0803403500044ea06903680cc0e203213981f08fc01f23d816c4fe36f0378d68f0e37000009e86fa3481bb0de84f01711dc02bc56003e1a4822435839125a812095c0031d80d8475635e00016e414a3b70370d1c11c4b20288ac007c0a400006b074a0a101217100a05bc01c96dc1585b401196c8050388,
0x4e3e37d1a409e06f037813b85c84ea17113985c0f0e37000009e00e01791dd80082e606c0ba833090a07624681dc0d83a81bb80a0b660241c080e4b7a0e31c48140b8a1290bd8db877a3671590dc476a3631d58d780001761be82842e016e0bc0ee800417914785d451c17314685bc51817b1b700002ec3460b811fc772004,
0x46b63b01b08000e3e37d1a40ee006806a000961414e06d01d89f06ea47c01c05b87741791dd81c416a47f1dc85c477017700889ec0f637701416cc04837901196d406a34700612cc04a37b00b96dc0540a0000027c0564b500b06b071c1ab004829476e5b800801bc6b42b21b88ec06c20a31ad8ebc6c03ad1af8eac6bc000,
0x429e27d02b0d207705850210ac86e23ad1af9e1c6e000038f8df44f21700508de077247e05a85c40a807000081b424206b01a09d420058e0d5161408458310989e06f03870308dec02e347006170c0f25b701512cc04a0a0000027c0564b500b05dc0221ac1c706ac0120a51db96e002006f1ad0ac86e23bb1b30ebc6c00a3,
0x478c36c1e20dac14635b1590dc40de35a3c38dc000071f1be89e46f003f0b90eb09001c503600042ea12f0388ea813c0000508de02ee0110528edcb700100bc83080d603413e81586903b82c281080de35a3c38dc014635b1590dc400071f1be89e42e03bc1ba81c426237901185b87745b501a85dc02217906109cc420581,
0x407a3a91aa81bc68e00c1af00486b800d26084a096612326500b099004404f000014202a2e20140b6c0171c407206f4033036000428208009f81f80e205423f007c2e03bc13e81580d603413a84002f20c22c80544b0a0422c1884c28607a01d812428a03d3a980d835838e0d5802414a3b72dc00406903b81de8d9c75e360,
0x402635c00693280585cc029132008814303d09ec0f603b024851407a75301b06b071c1ab004829476e5b800811f803e49500789cc0f827503485e47762791bc01c416e4800258ed46c62b21b88ebc6c027f1b781bc6b43c61b60f106d67871b80000e3e37d0b8827c77800601b824c07206323181ac8b005a09d001427a392,
0x40203481dc09e46f027f1b78f106d62b21b881bc6b43bb1b30ecc6c43af1b00eb46be0a31ad9e1c6e000038f8df42e23bd00300e40c40370498d3411446303591400b24b907104e800a5bc01c84f472438006f0d1c01858806a12cc24614104004fc0fc27600216d802e27d1d10de806606c00081ac02803d1d48d78024390,
0x401a59a03c09f00084c80298e480e827702717340265ce1d7961006839100a01a80020391cf01b40663530230d2c08237b00b8d1c01834501012fc0b04b702b96dc0544b301292c403c0a0000027c77827503481c416e27303e125401e48002591f803e14303d09ec0f603b024851407a75301b06b071c1ab004829476e5b8,
0x46fa0700358ebc0e839300e973875e06a00081b407649700d11f007016e1dd05e477607105a91fc77237b00b8d1c01837901196dc0544b301296d406a17700886b071c1ab004829476e5b800809e46f01711de8ac86e206f1ad0ebc6c03ad1af8000e3e37d0508ef012444d1d000d800c13d1c904ec71e03d1d48d780e035c,
0x44ea3be1d605d42dc1730b61e1c6e000038f85c00e006d13e09dc6ba35d13982344ea01b0b780682ea04c13b81382e62942cd01e0b3001524b00749000432c200d092030c13c8de02e23bd1c606c4b901cd1c8004cb980521c901d0b9c09804f000014a3b72dc00401423bc0518d6c5643711e30db078836b1e00da400071f,
0x477c2771ae89f474406c00081ac75e1791dd85dc02227b03d89e46f01711de80f475214303d051407a75301b0d780244ca0160d7001a1ac1c706ac0124c802202780000a51db96e00200a11de1e1c6e027f1b781bc6b40a31ad8ac86e23c41b58f186d800038f8df40e03ac1d605d42da1730b59e1c6e000038f85c00da27c,
0x401847e05a91e80641ac1c70dec02e37701402940065b701512cc04a5b301212bc05217700886ac0122b21b88eac6bc3af1b00000e3e0710508eb007c1ac1c6800035406c15802946f01f10bc0ea89020b70380eb013c0000508ef06903b80528edcb700100bb804414635b1590dc400071f1be8d7475c16f0eb89c8008275,
0x46ec0d62e30364b7c0b02de023cb6c08e2d902a86ac0f61a703d46980f41a301b86840881580de035838d26104ac97412725c0490964051257000c1480000508eb00da03c24002d82ee0110d5802413e0082dc80286fa35d1590dc477e3681db8d9076a3631d78d8075635e0518d6c7603610001c7c0e23af1dc85c40b6347,
0x41101ac1c886a410e1a7043069406e1a301693341344c507293082564be06012f41c84ba09392e02484b202892c02444ae00185dc0221ab0048a9c15a2a905716e401437d1ae8ac86e23c81b68f006d23bf1b40eec6cc3b81b28edc6c83b51b18ebc6c03ad1af8eac6bc00038f829470a3851c5043870410a1c004246f40ac,
0x42da1730b585ec6dc7871b800002ec16e0b805e04ea3861c30de020e3950da8e3436438a0870e181223850858e082143800848de815837606b16d01565d10da17243605c606c970821a5c10d796f81605bc04796d811c5b20550ac007c37e1be8d8433a3590cc0d581ec3520a60d4432a34e07a8d301e83460370d10322342,
0x46be00038f8d740783b002b09f07681711d896140840711d78d2076c1ab00496e401437d1ae829470a2b21b88000e3e2791d600104ee3b01398eb82de3750bb80444f607b1bc808cb6a035050000013e0082dc80286fa35d0528e142f23bb0388ebc4fe36f0518d6c5643711d80d8475a35f0001c7c4f027413e0e34004175,
0x418224105309141fc24307e84e8740564032154037844c04900d800c13d1c9091c6723481db00ec09224907380e473c14501e9d4c06c14303d0d140404b100f0d1c0184b30128d2c0824b702b8d4c08c1ac1c706ac0124bf02c028000009f00416e401437d1ae829470a0a31ad8ac86e23b01b08eec6cc3b31b10ebc6c03ad,
0x46ba4c900686b071c1ab004829470a35d1d881bc6b40a31ad8ac86e23b01b08f106d600038f89f476000509e879c28218709f85002760c922408b08c211d01e0ec028607a0a280f4ea60361a2808035838e0d5802496201e050000013e0082dc80286fa35d0528e1414635b1590dc47603611d68d7c00071f1ae8ec405e23f,
0x401c71f1d8800021e3750131c7c7620000038d7470c2741c685bc6ea27d1d805e47761711da89e475837901196d406a0a0000029470a0711d7827c0105b90050df46ba1770088ac86e23ad1af828c6b63b01b08000e3e3b100081ac02a06d0b1966409e58402b01c475e3481db0e400265cc029828000009f00416e401437d,
0x409a2750a805c409616f076922c17448303a96142c648101e01b00021791d389cc04e27701109e40387871b805ec6dc27f1b781bc6b400013e16606f837e1c301a80e03b40739d4c71a0001248ec007a7531c6800028a3af0249d4c71a00001d8e0470210f1ba80008263ac04d9c7c7620003a98e3403071f1d88000426385,
0x40640701da01ac02a3870308dfc0c037b00b8d1c0183770140e400265c303c96ec0cc5b701512cc04a5b301217300a60a0000132401a0a501f06b072e2b1084027c0105b9005001c6ba2b21b88eec6cc3b31b10ebc6c03ab1af0f106d60a31ad9d4c71a3b01b080004f85981ae0d246f83b50b785d800427a00205d40ba173,
0x42e047b1de00104f616f13a8d004e602713b80884f201c13f8dbcf0e37000009f0b300700bb8eec77017600105c409617509985cc26416f098920416e27301389dc04427900e05ec6dc0000bc16606fa0711b9817061e39c23d00c80121771bb8dcc00e35d00001c42ee3b81ce0c380b80090bb85d877217102d91f816a47a,
0x43560470d680349900532e6804c72201503500040da03b23e00e06f20230b70ee8b6a0350500ef414a3b72dc00400e23731e20dac5643710378d6875a35f00005e0b3035c1be85d82e03281c60e303560470d6803499004404f000078836b0518d6c00035c0520ca01403bd00105d42861730a105bc28217b1b700002f0176,
0x448a3551218d5021a26a08589a421217912389ac8c00c922602782740050a184d828207f09e81f427e3a60b70e182ea16d0b985ac4e800413d823065038c139809c4ee02213c80702ee3bb0388dcc2f23a71be0ed442638538f8ec44923b03a98e340763810878dd428a3af3c38dc04fe36f00009f0b3035c1a485c077c38e,
0x406637b00b96dc0540a01de8ca411827a00209d40d249500791f803e1701df01c46e60a51db96e002037c1da85e474e27301389dc04427900e0f106d62b21b881bc6b43af1b009fc6de7871b800004f85981ae0d2477e02e10583a0422268106899841e267004857448002f21605f447e0c101b001820c00701c88d407a161,
0x402a06d0198e4002637b00b97300a65b7015028077a329046132401a27a00206b072e2750348ac415e0a51db81c46e65b800805e474e27301389dc04427900e0d2477e47e00f81bc6b42b21b88f106d63af1b009fc6de7531c69e1c6e000013e16606b81711be8ed471c1ab02386b401a4c8029973402639100a01a800206d,
0x435204a0d3811434a0370d180b4012372257000c1480000508ef455a10c155835cb860912dd836062a2151c382e46fe11f2c2871054e0ad15482b813e0082dc802875635e0518d6c5643711d80d84000348240920891437c13d81ac77c3b60d5817814a00325a02fc95e0291d58d787603610000d20b703140508ef400206b,
0x490004b23e83b08f605b139809c4ee02213c80706923bf13f8dbc0de35a3c38dc07603611590dc400027c2cc0d702e23c001f02900002b103906b074a0a1012173021e5c402816f00725b401196c80503900b20e2048638011f0de0476376019028c6b63ab1af0ac86e20001ae11e88f8484246125013c0711be8df4356380,
0x477a3671da8d8c75a35f1d58d7814635b0000d20b705cc0520de01542b01bc0d081101ac1c886ac7000091b912b80063ab1af0000b6406c0528ed400417507905cc14216f05005ec6dc0000bc05c02ec4941be8ef84f400403500044ea0690388df413e00803680f0b7200a1be8ed492a00f24687d091614724287cc906145,
0x46de2b21b881bc6b43b01b080004f85981ae16e00e03831da81b41c20a41bc17340265b306b0e4402a3770188ac86e20002cc0d20b7047a24a81ac7003770010e906500470d6805864203018c80846220400048e0c6283bd264014c9680bf26081a0972067258807895e02905000003543b604f8020e3e3b11e20dac760361,
0x4b3035c1db00082ee3b80ba84cc2e61320b784c44e602713b80884f201c0bd8db80001782cc05c00e23b5000029407c0a11de86b072e31510a8ac40e427a002173021e2750a80e401c25850b181b000206b1c012506fa47b1de05dc7761791d389cc04e27701109e40383491df85c478009f0040df40200a31ad9d4c71a27f,
0x414849609d80f035a06b1c189ac48c35009d00142861360a081fc27a07d09f8e982dc3860ba85b42e616b0d5866c4e8004264803455e17413d82303583971940e305620af1be0028b703830bb8eec0e23b50b88f006923bf0bc8e9c4e602713b80884f201c3a98e34e3e3b10a28ebcf0e37013f8dbcf763591590dc400027c,
0x40de35a3a98e3428a3af00009f0b305b90b78e9800009f1d5828406a5b40118de007606c00081ac7060a31ad8eb46be2b21b881bc6b40002cc02900e047d24b04ec0781ad1c60e3c6bc0121a28080994099258807814000004f8148b9e0742e6804c72601d1c880540763811e30db075a35f0518d6c78836b1590dc4000598,
0x46ce3b51b180ec7023c61b60ec06c20000bc05d82dc17004f86b40da13b1c60e94b880502de00e4b680231c401dc7000761bc00ec0d800103580547200132e606cc5603970d68e3007a11d23003242740050a184d828207f09e81f427e13424b80689180f024203288f80381ae0ed814a3b70388dcc2f23a71be0028564371,
0x400035d1a484e82840371e0001427e13f09e83ac8be11c22d837428a3af00004e82843561ad05000723bf00105d419817303612340ee48503b0e240a038101c97142505bd07113000de4b80450d500c634c03100e000c03704980f42c246303591600b445002c913013c34800b12d005635e009132805817b1b70ac86e23bd,
0x42821350bc8e9c4923b03a98e3428a3af00009f04f613a0a100e427824212205cc7840020ba82102e609f247825490e0941c581c47060902e3825cb7e125261034097414b1ab037469c0dc22d03ac8a413e0bd8db85643711df8da076e36400005e02ec16e0b8027c35a06d01c84f47821ed09e0e808c0234226024828a3af,
0x47140951c302e89240ce247021091405d0ba00082e63c212283f84860fd2a808bc89a3a009e8f0407000601b8f002863961a4005896802b09d8e302f23a73a98e3478636a1df8da07763661590dc42f636e0a28ebc0763811d80d8400027c1ae85d82dc17004f89ec6501ad03680f078602f1238d5c4821d211f874427c005,
0x41423ba139809c4ee02213c80706b83b60528edc2ee3bb0388dcc2f23a71be00282de3a60a28ebc0de35a1590dc479036d1e30db078836b13f8dbc14635b00009f0b305b90b80e1c73830e1c39c7c7620071ae800001032c1e10efc2823941ad83dc6ae0d01a9811898e167261825c97e24c2e502c4b8c0712e1018471c1c9,
0x475e0001ae850827c1401a100f474c00005080a813e0522db005cb9a0131bd00cc7221ca0518d6c75e3601e20dac564371000166014847f24a01b46da3c2004876865a1ee0a10ea48ca23701e0f0c6c01ff1af00480d80010d60e380d60150d5811c720013194823099824f26500b0b9805226401104f400404f00004ea386,
0x405e2450d3090c29c55d1191554460247069090414c23f06091600b445002c95900c813a00280d800c13d1c900f474c0391cf0d540de3530230d3411434b0208d1c0183450100d0c0aa2491d81d4c71a1451d780ec7020001ae850827c14019412b89604b225b12e097c4c00d68f0800a13d09d84ec19244601d118423a145,
0x400009f029173402639100a81a800206d1b68ca411827a00209d40d214104004fc0fc1430ed925401e47e00f85c070e0711b9829476e37c00505e474e27301389dc04427900e0d7076c7531c68ef46ce3bb1b30ed46c63b31b10ebc6c03ad1af8eac6bc0a31ad8f106d62b21b881bc6b427f1b79e1c6e000013e1660b723c3,
0x400027c2cc05c46e603203800046ee0280358054b660241c8004c1400002e606cc14a0031580e5c95e3911ae0ed813e00823d816c0da03c1be8040b723c3240012c0de35a1590dc475635e0518d6cea638d1d80d8400027c2cc05c435836d1cb8ac43661ad1e113040d04bf02c12e40ce4b702b92cc04a4b100f12bc0520a0,
0x46503c21bb80a098206825f816097206725b815c9660252588078b6602425780a414000005284b09900f80d60db428208009f81f82861db23d816c2f23a7139809c4ee02213c80706b83b604f8020b723c313f8dbcf0e3701590dc477a3671dd8d9876a3631d98d8875e3601d68d7c75635e0518d6c78836b3a98e34760361,
0x405234700612cc04a06a1da0df402037f03016ec0cc0711da85e474e1711b98e1c0c25c303c828000009f00416e47860a509613201f035c1db051475e27f1b780ec7023c41b5828c6b63b01b08eec6cc2b21b88ecc6c43af1b00eac6bc3bd1b38ed46c63ad1af80004f85980d6850828013e1b680104ea06913d82300e2032,
0x475e3c41b5828c6b63b01b08eec6cc3b31b10ebc6c03ad1af8eac6bc00013e166035a1421c3001806e09201e80e889a1ea22386040763810000d0869203809f8e0c0344961c185b870c13a00289d000813d1c909ec11803d1d30ca078427301389dc04427900e05dc7764b100f12dc0ae4b903392fc0b04c10340d0c0aa4af,
0x400417513685cc4d816f09b05dc7760711da85e474e1711b985ec6dc7531c680004f85980a18db400c03704900f407444d0c1911c2781401b684fc7060391cf0d0c0aa4af0148d140404b100f0d1c0184b30128d2c0824b702b8d4c08c4bf02c0d2002c4b405f828000009f00416e47860a509613201f035c1db00ec702145,
0x46c43af1b00eb46be3ab1af028c6b63b01b080003582b10a10d206da3b41c381846fe0602e181e4b760660358e001400001a4842014a0031580e5c95e3910d68e1828636d24a0df48f63bc0bb8eec0e23b50b88dcc6fa01004f8020b723c30bc8e9c5643711dd8d987663620518d6c75635e3a98e3476036100009f0b30387,
0x44423210180d4c21a3190108d2c35c3470470d141563110200d0c1543141de972c1cc4c1034170c0f24b903396ec0cc5b701516d406a4b100f16cc0480a00000d700e409f00417306f05b905780247204471bd06a871c0a500192bc72210f1ba8f186d871f1d8851475e7531c680ec7023c31b50ef46ce3bb1b30ed46c63b3,
0x44fe36f1e30db00763810378d68f0e3700a28ebce3e3b13a98e345643711de8d9c76a3631d68d7c75635e00009f03581420b805d814237305990bc10432a02f841800e4ca04c84242f25cf03984e800a247069043418a10b0350d7c73613f1c9850472856403210602283291bb80d800c13d1c900087480391cf00f407435b,
0x46be38f03500044e61d709d00140da03b0010e9007a03a03880c828207f09e81f427e13423e00e064203018c808468a0ab1bc808c6220401a182a86ee0280b70ee898206825c819cb6a0352588078b6602413a806cb303870048e4088e37a0d50e3814a0032578e446f800a2dc042069036d1580e5c8f63bc0bc8e9c21e375,
0x46b80722e601486bc0731580e5cb9c09804f000014a0032578e4414237313f8dbc21e3751590dc477e36838f8ec476e36401d8e04ea638d0a28ebc14635b1d58d7878c36c1e20dac00e35d3dd8d6400027c0d605082e01760a004f86ec3441bb0dd86281a719402a065405f13d001099409913c81084ee04e2e781ccb08034,
0x490a076191833c70203918d82949860972de8e209761251898e2cb0211e2e30364b7c0b02db02380d83a81398eb86ac0dd1a7037068c3920b781f48b40eb22904f807000609e001406e3c01bc808c27638f2da8b5c4ea01b2cc0e1c55e1731be0028b701081a40db40e23aa0bc8e9c00800b0048e4000635c0d50e3807a3a9,
0x471c0a500192bc72203d1d48d700e45cc0290d780e65ce04c00ec7021451d78eb46be3c61b60f106d63ab1af00003582b10a1027c28013e1a28e0005e24715c891457024315b95305f203800300dc5ee2410b508fc2d24490f3892476003b1c09d4c71a00001e0d1462013d1bc00104f621213b83504f238a1880e84b120de,
0x42e01760a000e46ec3761a28e0056039704f000014a0032578e441423730518d6c75635e3a98e3400027c0d605082e01760a00dd827c3861bc000061c54b1bd8dec48e2b51248ec000030e2a58de074a5c416e16f011e3540318d300c403800300dc12646303591600b445002c84e800a13d1bc0c440804b10b296d01561aa,
0x4b7c0b02de023cb741ae1ad047069c0dc1a601886940db22f04fc8a41eb228061089c0c809f0e186ee0282d98b4c68615e2238de85603972a58dec61e39c002002c0123900018d7035438e04f000014a0032578e441423731098e1478636a1db8d9076a3631d98d885643710518d6c75635e0038d74ea638d00009f0358142,
0x456039713f8dbcea638d3c38dc04923b00bd8db80763810a28ebc78c36c1e20dac14635b1d58d7800027c0d605082e01761bd81ac8c409309d0f000001421a48d746be0371bd00b84221a31068aac4161a11078808a5e2f329186dca4215828f8ba864e19a18d829463202118b87e898e16725d84949720e225b8598b94221,
0x47702791a109dc68227319f89d40365981c39e1c6e027f1b780004f81771b980104f635813c84bc4ee16e12300bc2e80021398eb848a1d60b984d42de07f12187544821d411f874c28037601c001806e37a01e8ea46bc0731ae01c80e23aa2e70260b9805204f00001423730bc8e9c4ea01b2cc0e1c14a0032578e4469036d,
0x4b120de25c0e24702039261825c99402c25a00acb7a38804f000062638b05080a8b8c0712df0240b6c0171c502547040941bd00cc01239015785cc35438e052800c95e39123f007c90c0cb2470334e3e3b11590dc477e3681e30db07603610518d6c75e3601d58d78f7635900006b035c17113d93240da3760b789e8008071,
0x47483210180c6404231102013040d04b903392c403c0a0000027c0a40031bb97340263140d38e4402858401a01a800206d1bb132033632805400247201aa1c702940064af1c8925401e07102a09d403671f1d88ef46ce3b51b18eb46be0a31ad8f106d62b21b881bc6b43ab1af0000b321ac0d705c46fa27b1c006a06301fc,
0x42f23a713a806cb303870bb8dcc0123900d7898056039715785cc35438e052800c95e3913a98e344923b013f8dbce3e3b11590dc477e3681e30db078836b1d80d840763810a28ebc14635b1d78d800de35a3c38dc075635e3dd8d6400027c0d6050870c00413c81084ee04e13a806cb3038713f8dbc00027c13909e8b0a376,
0x413c00001b8de827638f01e8ea468a0ab1898e2c14202a1af01cc6b80722da841cb8c0712df0240b6c0172e70440b9810f1bc8c247140951c102506f40331c909207200bd03600040d60342c28dd8b023ad13d8e006f800a038815028208009f81f84e607c24b07d891c0cd243032c8fc01f23e83b0b701080b80dec69036d,
0x46e606f1ad028c6b62b21b880004f81700b71200b0806a1be8dec00417513685cc4d81710ed85bc26c1791d385dc6e617b1b71d4c71a00013e050c6da35612200bc4f000412386944ee0d418c07f048614e2c483789703892aa88c448216a11f85a469a08f1c080e498609726500b099004425a00ac07000609e0014b7a388,
0x44f000403600044ee16c04f80200e20b62dc80286fa37b13a806cb3038715785d03583860a18db490203f24201b090c09f2c28dd84e63ae0bb8dcc2f23a70518d6c76e3641590dc44fe36f0378d68f0e3701d80d84f7635900009f02e016e0b989e80d43801d501c000209e000029476e06d0e282847745b800805e474e177,
0x4b940b1052830c71c0960d50ec8b2c21b13c00104ee16c04f80200e20b62dc80286fa0340350e00b0a37613a806cb3038715785d03583860a18db44e63ae0bb8dcc2f23a724080fc9241481e18da814635b1590dc44fe36f3c38dc07603613dd8d6400027c0b805b82e627a1c40000142126052830cb7c0900d50ecc704094,
0x44ce211134082c1d010600384344d410b13484242f213a00284f42d42131c29c7c76210f1ba851475e7531c6800028414009f0020078037123090470002f120829847e0c1123881848a0fe12183f4ac806409d0f00aa01bc01b001807a3a609f8e0c4923b03a98e3407638100005082803141a48d0807035d1bb0398140000,
0x428a3af1590dc47763661d98d8875e3601d68d7c75635e00009f090614013d81acb703140508e2800a13d09d84ec3001451d7800028414009f111c70000509d830427a16911f00bc482380123881848a0fe12183f4aa01bc01b001828a3af3a98e344923b001d8e040001420a00c5069203809f002007838901708344cc20f,
0x434602d153897c5523491558d2855a34b15785d0f7635900006b47220a51cb801c2121e0083877c21a0c508581a883422720c045801038901e80e888e38018b885c27e3832c3848007239e1a981186fe0601a5810468e00c1a280806860551a40ef497e0582dd819896e057259809496201e25780a43583860a18db421e375,
0x401010d1d3002c00a2e9001845083417a20c81a800e35d0000c5462c0080858e84746211068883c11651c08a948422e002005801436c41c063041800e71f1d8801c6ba10f1ba800065231518c002021010c0850e6c0160030ae001423042d06390783c20071ae800065231a00404247043820d5830c35204a0d3811434a037,
0x470e2b21b88edc6c83b51b18ecc6c40a31ad8ec06c200013e1254900483242921c28027b0358e6c00e10b0bf04344e41090f0041c3be42d0ae906844e0081cd843c6ea00018a8c5865231818d0e846fe10b1d084247040001948c5462c31818d00207363a60860e6c00031518c00206521080850dfc6fe2110e81c7c762000,
0x490404d0a084d42f23a70a28ebc0763811d98d8878c36c1e20dac7603610518d6c5643713a98e3400027c0b805b82e60a00368e2874231b1670c6435031710b962c1be58905c161c2403830480e0407237f0300c507145bf09316f41c65bb03302800000a51cb827c0105b90050e401c037d02186b070c1431b68ca0150598,
0x40d639b24a0df42ee37324080fc90404d24201b090c09f0a084d42f23a713d0e20ea638d00009f02e016e0b981c475a0c809f001489e0db09e8f0407000601e8ea406e3c01a581046bc0121ae003469001625b859827638c26500b099004425a00ac13c0002dd018014a3971bf01d47200bd2cc0e1c2ee3730d60e1828636d,
0x40763810a28ebc77e3681e18da878c36c1e20dac7603610518d6c5643710bd8db800027c0b805b80da38803316e80c00a01c50df80ea06c00081c475a06b1cd89e871014109a921813e484036120809a48101f92506fa1791d385dc6e63b31b10ac86e206f1ad1d4c71a00013e05c02dc1731d90138b0837b13b04c86f80b6,
0x471006f1ad05ec6dc00013e05c02dc06a1c506182803bf22f847007000601e8ea406e3c01ab83406b60f71af00486b800d1a40058986097263859c27638c26500b099004425a00ac13c00005084a8b940b12e301c414a3971c707247140951c802f4b303870d60e1828636d24702109240ce0ba00082ee3730bc8e9c2e63b2,
0x421617e08385f4832226216857421e3750000ca462a0091c6001c20e09d08584e884a15a20f846000800b0848e0821a3a60878dd400e35d0000ca464031a001002071000601b824807a03a226860c88e13c01d8e040003421a480e028237b02116106f62780998df016c070000920409817400105dc6e61791d385cc76406d,
0x475e3601d68d7c75635e13f8dbc14635b3c38dc02f636e00009f02e016e1d9801c20e09d084878821617c212856884e1b92158bc800800b0018e6c21a3a60048e3021e3750038d740003291900c8864c3151d68e8c21606a108834441e14d20c0450a381150868e9801238c38f8ec400032918a800c736007084877821a1e4,
0x496e057259809496201e25780a44f400405000004f212f04f802014a39703882d8b7200a1c803806fa0430350e284ee16e249033891c084246033091405d24081302e80020b98ec84e63ae13a806cb303870d60e1828636d24a0df42f23a70bb8dcc21e3750a28ebc5643711d80d8478636a1df8da077a3671dd8d98766362,
0x471400708489d421a1e408585f820e17d2110bb485a15d0040e2462a3ad01e80e888e3800a08dec64e21c1918b4464221918f8b4027e3832cb8258b260bc2c882ecb1e1c701c8e786900161c782c47160711c4814070e0611a981186960411a3803068a0201a181546500a825a02fcb960e62e384a8b8a1292e181e497e058,
0x40e85c509401c47545ce04c02780000a103402940904c003792d01123540318d202c01771b986b070c48c078125c03444c04f11600b413a00284fc26814103f850c6da13d03e85e474e06f1ad0ac86e23bd1b38f186d80a31ad8ec06c27531c6851475e00013e05bc07237c1be0d242c234201d02944ca0000d6911889a03d,
0x413e02c052800c99601225782206be0931a1846806c00601c8df007a38a23181ac89809e2238e002740050a081fc27a07d09f84d092e01a23e00e02dc3b323d8ef02f23a70bb8dcc3583860a18db40de35a1590dc478c36c1d68d7c75635e0518d6c0763810a28ebcea638d00009f02e039700081b40ee06b00e8e240a0392,
0x41001791d385c072e03600309247607531c6851475e03b1c089fc6de3c41b58ac86e206f1ad0efc6d03bd1b38edc6c83b51b18ebc6c03ad1af9e1c6e000013e00e00780a11be0e9000639b0048e30e3e3b10000ca46203181900c546e600103580740da03b03880c87240741bc808c6ee0282e70264b6a0352d98090140000,
0x40a627710c09e44345cd009962c1be59305e0e4402806a00081b406638b0388d540de3830480d3411437b00b8d1c018345010171c2544c103416fc24c4b903396dc0544b301292c403c1ac1c311f803e480025920c28a486065922c28e48e066925401e27303e01c40a827500d966070e34308d111c7001431b684fc0fc141,
0x46da13f03f05041001791d385c072e3c61b60f106d63b01b0828c6b63ab1af00ec7027531c680004f803801e0dcc77c37d01a0d246ec5850d38c546e63211620c6434a31115d091805e2450d3090c29c55d119155446054d17c08fc18245802d11400b2448075090414c13a00295900c813d1c90ca015035c00689e80084c8,
0x46b40010378d6800007003501b076400601d8e0400003c01c00d875c00b0038d7400000400400086f800509e87a427609e0a18db427e07e0a082002f23a70b80e5c28a3af3a98e3400027c2260dd86f435e0090d7001a34800b13280584c802212d005609e00002846f80a500192bc11034308d00d800c1ac1c3111c700143,
0x40005b41bc8ed00502b21b88000b643771b780104fe36f00009c84ec27c13a09e84f03b0017892476000011f09084802461220e1405c2131c2800041420c10808386dc0020bd8db80001760bc05c02dc1720ba0ecc00a1451d7800027c1400a104e8278375003843c6ea00008604202141061ad800014635b000029014009e,
0x46e20002e50e3c78a1b11590dc400038c2e48f100e22b21b88000b8c38b1e1814056437100017107123c10308ac86e20002e10e1c7802201590dc40003842e08ef81202b21b88000b7c3831dd80e456437100016f07023ba0300ac86e20002dd0dfc76e00a1590dc400037c2dc8ed802e2b21b88000b6c37b1da808c564371,
0x46c000005096dc7980251d78d800000a12598f2c2463af1b0000013e5b72598d7c06a3ad1af80001425b51e5007875a35f000028496235e0018eac6bc00025702947920241d58d780000a12d98f200523ab1af00001424af1d6044c8263ac000002461c37103a0ac86e20001c9173c78e0131590dc40003902e68f181622b2,
0x41425bd1ea019c76a36300002849723d30710ed46c600004f92e4b7a3620330ecc6c400005096ec7a40571d98d880000a125b8f442cc3b31b1000013e5bb25b8d840903b01b0800096a0a51e802fc7603610000284b704b41e7802076036100016e013e3ce0158ec06c200025a027c6c00511d78d800004b20528f340543af,
0x49863670948ef46ce00005097147b40681de8d9c0000a12608f642503bd1b3800013e4c12e28d980f23bb1b300001425c31ec0160776366000028497e3651258ee06ca0002e0027c7ae24a1dc0d940004bc04f8d9024c3b71b200001425bf1eb0c5076e36400002849763d50928edc6c800004f96fc9763630718ed46c6000,
0x40a63c41b580001425cc2640f840a43c41b58000b9809f1f0011078836b000132013e36a0730f0c6d4000050972c7be3151e18da80000a12638f782ce3c31b5000013e5cb2638da439a3c01b48000b9009f1ee8938780369000131013e3680950efc6d0000050971c7b824d1df8da00000a12618f6c12e3bf1b4000013e5c7,
0x427e2411f50744ea638d00004fc47e3e90b51d4c71a00001e090427a3e80b49d4c71a00011f84f47ce0c13a98e3400003c09d88fc7cc25338f8ec400000808488347ca25238f8ec400020b0848f901d071f1d880000101071058db01323c61b600001424ca2e70f8c1303c61b60000b9c09f1f100b078c36c000132813e36b,
0x42f23f50611e1c6e000013c85e47e81723c38dc00002770bc8fcc2e27871b800004ea1791f905c0f0e37000009cc2f23f103e1e1c6e000013985c47e01d63a98e3400014101e09147de1d53a98e340002430a08fb83a87531c680004821411f6874cea638d00008fc2823ec12c9d4c71a00001e04fc4863eb0e91d4c71a000,
0x46ba13f1940e0472403b1c080000783461ae84f471e38f01d8e0400034401e04ec6be37e1bf1c7c76200018708402163f90401d4c71a0000bc09f02e21411fc01f8ea638d00005e04f817109f8fdc2f271f1d8800027614212304246b21733dd8d640000a40d58abc6e01303c38dc000007013e85e47ec1d83c38dc000027b,
0x4630310190002000439c1d19c7c762000086042800600819488384203961cf051475e0000a10d100723521a30d287083a00a28ebc00014222684e827835d1c2001c6ba0000d680f468c4cb1ca0e7000e35d000002061e38d1cb1d4c71a00001e050c7263943a98e3400035201e0d742823281c90e4cea638d0000d6869403c,
0x428636d2598e8000027c1a18e8c76406d01981ac02837b1da8e4078c5b71af97307c009e1ad028479647e00f925401e07102a09d40365981c382947a04b40448d202c00381b980f47141ac1c3111c7001431b684fc7ee1411fc05e474e1701cb91306ec00013e12cc7403a90a28ebc00014201e8d746be39e1d21c7c762000,
0x497008a1a601888a005913c8544b221c81c48f04b8a36626001bc6a806322c01680d83b203881504ea01b2cc0e1c0d601424a803c7203c62e60f8013c35a0528f409680891a4058014235e258008068815f22403a827437509e84f489611b01c0dcc07a38a2238e0027e3f70a08fe02f23a70b80e5c8983761a38030358386,
0x427a13d120881089611b2a788b468e00c2598e8014a3d025a022469016001c0dcc07a38a2260dd888e38003881502823f809f8fdc4e63f024a803c91c0cd243032c2e03970d60e1828636d13a806cb303870bc8e9c00027c1ba0704afc2cb1bb8dbc61c3782d98dd0a9415e13d0ec04e63f013b8350b120de1c08ee8b7a362,
0x44f43b02618d9c97636313c85444ee0d42e30f0cb7c3bb2c88720b0211e2c483787140951c102500d83b22b30c140d60141c48f047023ba1bc8ed06bc0121c80f18b8a3662de8d88b6a3ab2650dacb983e004f0d6814235e26001bc97008a25800806a80631a6018868815f11f8f988c606b22c01688a005922403a8274375,
0x479a4b303709f06e80000d681b468c0391b68da498c0f72e50f146b43011c7091cac42c72cb087064c229297068c4203f921505f021435b083820885c0b30010e702123820868e980123711878ad8a962f51a18e8c6542ca18d8b0848c3851228b144862c12af8c00aae2fd190886462221218c86a06500a81ab834069e14b,
0x47685b51e505d40ba48b05d0e1c7805c31ec09f06e800003682846283481bb0f0827e3810a08e486b804f2cc072865218e1a581046a60460a18e4c4f837400006b40da4b225712c096c4b825f13006b403c0bb8e449283731c20d4c08c34b0208d140404bf1b292dc7a24b11af02806b409f1d1050c72603d0dd912c2360a5,
0x4b663c80b8807c8fe0331bd8ed4b6e3cc0b780e08fa03b1bc8ed0b6a3ca0ba81749160ba1c38f00b863d813e0dd000006d01c028468403c18a0e0038a37c1db161414e5b81de92041061761d985cc09a48303a8dfc76e5bb1e905e47ec07101911ec3803771b796cc79017100f91fc06637b1da96dc79816f01c11f4076379,
0x46f23b41bb8dbc6860552638f78b8a3da2608f64b863d825f8d94b7a3d425c8f4cb763d225b8f44b6e3cc2da8f2896235e2d98f2095e3ac25981b807236d13e0dd00001ad0368d1888c0a11bb0dec28038909f8e0c6903760a18e4c01237118786242ec3b30b981349060751bf8edcb763d20bc8fd80e203223d87006ee36f,
0x46e80000d681b468c09f1b680346ba1052640f84b320bd2e68f1872237324a821465239b18a0e0000439c0048dc46420f118c83bc6221f018786242ec3b30bc8fd82ea05d0b981342e201f0b780e00e203224681dc9160ba24281d890607523f80cc8fa03b23d870007a03a1ad83dc7123c11c38f007023ba1bf8edc6f63b5,
0x46e60a51bb000035a06d1b68db468e39f13e0dd00001ad036827c6e415e01c0eb8a9637801b846861e38d1a1022007a2650048dc895c3c92238dc40001ad0528dd80183461bb12cc7964471b8800035a06d0508dcc71a0090ed0c3830403c1c985086ea14109e04fc30213d09d84ec3000002238dc472803c1d113286d627c,
0x47d813f1f488f870a24507f090c1fa55011791346ba13b1ac891c57c31206d1058102241102000069213c0a100e4a9c0050848dcc76616f00d05dc10a17100785d409817301f925803a49400a120008606a1d905e47ec0711cc89ec15027500d966020a27c1ba00000d837d1ae8e4472627613c09c86503721b902786b40a1,
0x406e37a0a18e4c00639b1940dc86b800d2640da84ee04e13c8108b080561a400589683601398234b340a91af004899436b18a020c2ec3b30b980fc2f23f60b8803c2de01a24b00747243c72e70f882ea04c240010c6f83b62dc0f380d43b20368db40e20651c80f18b983e013e0dd00001ad04f80f001049509d8d646ea141,
0x47243c72e70f882ea04c240010c6f83b62dc0f380d43b20368db40e20651c80f18b983e013e0dd00001ad04f80e492a13f1ae8e706420f118c83bc91a0bb24282e07123c11c08ee86221f02e28d98b7a36223e8c20b2010426001bcb1010225c02286f23b42c003fc6a80631a60188b6a3ab1a20df88b005a22801640703ae,
0x490a0b824184807063bb1c08ee86fe3b72df8d8cb7a3622dd8d84b141a925d052cb1010225c0228b0c0d325b010469c0dc1a601886940db22907ac8a018422703206503721ae003499036a13b81384f20422c2015869001625a0d804e608d2cd02a46bc0122650dac6280830bb0ecc2e603f0bc8fd82e200f0b7806892c01d,
0x492c01d240010c0d43b20bc8fd80e20650b8803c6503720368db46f83b62dc0f387203c62e60f807243c72e70f884ee04e13c8108b080561398234b340a909e8e3c0703ae01b8de869001625a0d806b800d2640da86bc0120a18e4c07a3942650dac4f837400006b413e34600412546f63a118d85186320ef18b8a4090e0df,
0x420a27c1ba00000d835d1c88e4cb3627613c12506fc3ad1938a5c64618d19083c492609624782f091a0bb1c78f147163c31c48f04b963692e38d9cb8a3662cb035498c0f72c905489840d02c8041098006f1ad04706ac0dd1aa018c8bc18622d0a0c8b01ec0a00dd427e35d09d8d646280830bb0ecc2de01a0ba81302e603f,
0x408637c1db16e079c06a1d901c40ca4941bf01b46da35c00693206d43901e317307c03921e397387c459a0548d780244ca1b589dc09c27902116100ac34800b12d06c027c1ba000035a09f01e0e1840a2461c295385f62451f7890c7dc2411f688fc7d844b0f4000068e31201e00e42823831d901c473a06b00a09d4036598,
0x41a058a0d492e829635606e8d381b845a075914827c13c1ba850470613f1ae80e075c0371bd04ec6b21431c9843474c109040905c1b420d07d146c2ae0041be000c7363130c511fc4785820808dec76a5b71af92c80183461bd80247183281b909cc11a31404185d876617301f85e47ec17100785bc03449600e85d4098480,
0x44f204213b8138b340a92c201587243c71af00487203c61ae00346f83b61a40058b9c3e22650dacb983e02640da8b703ce25a0d800da36d2238dc44f837400006b413e3591b608286dc1061ad88441f820f0d1042c27452b0ad948c36e41f08c0c8c31a31b0a3123c17848706f8e2c7863831dd971c6ce5bf1b196482a44c2,
0x497e3650a18e4c07a03a1a1815495e3ac0500d6814a37604f8d644f83742238dc40001ad24a81ac6be3b61be80d0b703cf2c2829c96a0160500d6814a37604f8d644f837400006b40d63481ae89f428439e2268e2807838618a020c2ec3b30b780682ea04c0b980fc92c01d240010c0d43b20bc8fd80e20650b8803c92837e,
0x414a37604f8d644f837400006b40e235f1dc91f816a1771dc01c076406b1af85c401e06d1b68d1c0184b31e58dec76a5b71e602806b40a51bb027c6b20000d692546d63c72e70f8c7260782658048b360701af8de869035d1ae013cb300151c80de406c3ae01c8e1068a0202588d7868e00c2598f2c69604125b8f446a6046,
0x49903e12e68f1869035d1c880500d43b20388d7c92a36b01b0eb80723840a18e4c07a03a1a981186960411a3803068a0201a1815497e36525b8f449663cb2588d7895e3ac0500d6813e3590368db414a37613e0dd088e37100006b46e43b923f02d42e20540bb8ee06f63b52db8f304ea1002c1885068e00c2598f2c14035a,
0x40424b91e98c3c6be1aa1b680246b2000050842c6e03700528dac35436d0000abc6ec38e0d68dc814a36b00006a86da3781878d7c00054b1ae8f2495e35d00002946d63a60048d6400010d1b28e340123590000c3c6be3910d68dc80004af1ae8e4035a37200000246b23c72e70f8c7260782658048b360701af8de86b800d,
0x472c21107d883c1165290ac948422e42404e907018c1061ad842c6e01091c100087383280238c8406031b0528c6404231102013207c24c11ec92ec7aa4b91e992c46bc0a01ad027c7c00091ac84346ca1aa1b682946d60002e60de034652f11488407f242a0be0c9c3344c71ef000873832101813047b231102012c46bc319,
0x46b210d1b280000d61780bb028420e14209e00e46f63750a0861827605922f84708a206209f8e046b60d51a684086960d32cb8258b120b82c3848092414824201b090404d1ae013cb300151bf8edcb763d21c08ee8b7a3d41c78f14b963df13e0dd072037900001ac1423280a100f02780390b98de078c5cc1bc0000720379,
0x40283871e0170c7b03891e097147b438b1e1971c7b838f1e2972c7be3291cb042c6e020f045948422e41c06308441f65290ac909013a16f00d125803a03d1cf0d780e059a03c0e4878e5ce1f1932c0be32b059800873832101813047b231102012c46bc31901092e47a642f0410d7009e59800a89f06e83901bc86a86da009,
0x4b1e1c7249033891405d1c38f00b863d81c78f14b963df120829848e0d22b201906b804f2cc00544f83741c80de400006b0508ca028403c09e00dc27423e0ba8de00b413a1df91640c61411c90d6c1aa3570a90d54208353081965c12c59305e164417658f0e3924819c48e042123019848a02e85d07661731bc05c401e494,
0x48380c610883eca5215921202746bc0702cd01e02de01a24b00747243c72e70f8c99605f19582cc00439c19080c09823d9188810096235e18c80849723d321782084f83740d50db40123590868d9472037900001ac2f0176050841c68c1421bf08284883852b188cc4863eb22f04fc27c3750a08e486b60d51a9840cb2e096,
0x40d61780bb028420e3461bc0e1448a3ef1218fb828037509f8e046b60d51a5834cb2e0962c3848092414824101342e43b30ba8de047e2c909d81ac48e0d21208298acc303231024cac806401b0eb807237b09e8e3c07a39e1ae013cb300150b8803c9280141bf8edcb763d21c78f14b963df1948e58216370107822ca42117,
0x448a2bd1218af047e2bb2b20190a9c2fa0000d7462434701b8e0473035417f8d305f8344116116450445113f11244f203c1c98c440804b11af0c640424b91e98c840604c11ec8e4878e5ce1f1932c0be27c1ba0e406f21aa1b680006ba06c0508ca865035f0a18df837644b13e00f07261421bf0c4c2924b31e586a86da000,
0x472c4cb02f88441f620f0458cac1665290ac948422e42f041109013a41c0630d7009e59800a85c401e49400a042c6e03130a492cc7963831dd96fc7ac38b1e1971c7b80021ce0c840604c11ec8c440804b11af0c640424b91e989f06e80091ac84346ca1aa1b68e406f200003581b02f0176050841c704385120829848e205,
0x406031b0528c64042311020042c6e04c31ed93047b24bb1ea92e47a64b11af00246b210d1b286a86da00003581b02f01760508de076617504205cc13e48f05e121c1be5920a9162835235606e8d381b845a075914827c13c1bd80e075c0371c080f473c1431bf0d186f016f00d0d780e049600e96680f03921e397387c6329,
0x40703ae01b8de827a38f0a18e4c00035d0028d246be1091a300f06f001a24b00742dc3a81c90f1c6f83b62e70f88b703ce04f0d681423781bb80c48f63bc0b8803c9280140528dac72037900001ac0d81780bb0dec6dc21107e083c34452b177948c5d620d1f2882c7c84260f110783c21081ad841c7040021ce0c8c19e321,
0x46f423c2db8e2c8fc18a2c104046240da1a30de082c0810020df000635c1a4029cb080341be0ed8b703ce01e8dcc6b804f2cc005465008524a00506bc0702cd01e07243c72e70f8813c35a0d50db455e37613e0dd014a36b1c80de401235900001ac2ee0a00848df850e1421cf118423a0001ae8ca46be03d1b98dcca9e22d,
0x46e635e0380d2014e59a03c16100680041be0e4878e37c1db0c500bc0031ae17387c45b81e712d06c009e1ad0d7009e59800a8ca010a49400a09f06e81aa1b684346ca0091ac82946d63901bc80000d61770500d7c1a251c17408407f24190350c500bc4b41b000106f80031ae0c3c6be1aa1b680246b200004f842c6f03b5,
0x435436d00005dc0d64c90508dcc7d02401c284f06ea2450d305043d855d17f11640c635508204fc30813b02c891c34a2430a708fc58059105d91440c45551188e2478234d08117146cc58905c130006048c0788e047743200ad16f46c442404e92e004248407784186b63181bf842c6f01091bf00e075c0371bd050c72603d,
0x400006b1b98ecc2ea05d0b981342de03824582e890607523e80ec70e3c01bf8edc6f23b42e18f60b763d22da8f282e200f0360dec2ee37a0bc8fd80e206524a005072037913e0dd000006b0508d7c6e60a01af932033632804292500281aa1b68e406f200003585dc6f401d24b86407243c71958a94b9c3e32658e6835a372,
0x497636325c8d8896e3612df0eecb783ba2dd0edc7040941c001d86fc075243027c90806c241013462805e25a0d806500472640da835436d000027c0da1731af8ecc2de01a0ba81302e603f24b00749000431c90f1c6f83b62e70f88b703ce04f0d6814235f0bc8fd80e20650bb8de82e200f24a005014a36b13e0dd0720379,
0x474a5c41e096f07745b41da0e200ee38003b0de007648c078121019447c01c06b46e400003685bc6c43ad19386686460cf19080c098e3692618d9c9823662e50f14b8c3c32e20f0471c1c91c50254710077249033891c084246033062805e25a0d806500472640da835436d000027c0da1751b08e846360a518c808462e1fa,
0x46b652b0ad948c36e20d07d04241023230678c6c14a51b0ab905c1b44c31b392ec6c63131c597187865be1dd96d876a38a04a8e0812837a019923819a48606591f803e1701d985bc6c41751b085cc6be06c1d901c475410b1bc00106f80031ae02786b40091ac84346ca1aa1b68abc6ec06b1b982946d600005005d82f0369,
0x457e5610df956437a55111708fc7cc45c14211504fe44c04f000062a03c1a40d406b003709d8d8870a245164091c586565181156437a2431f589047d423f1f49180280454140800063a03c1ae0d4006e13f1b08dd427a1880a0861c27e14009d83248c630423088d400035c0a10d7807235f1b7082c6d821107e083c344106,
0x44f63f513c8fd04ee3f313a8fc84e63f118a01789683601be0ed8b703ce18e07f49783641c20ef8b803d719207f89883681c60f10b903dd1c90f1cb9c3e21c80de44f83740d50db400009f0bc8db058c2461c2958437e2451f7890c7dc2411f688fc7d845c143000064a03c1ac00dc2823671c28914412243104091c40e241,
0x47640711dc05d86d21791b602786b41aa1b682946d606b1b980001403211af8e1448a209121882048e2072b086fcab21bd2a888b84823e811f8f9c8b828522a0a008981e909e0dd428236709d8d8827e36101b0eb807235f1af8a606b22961a88a486921f10a18e4c92e249248891891224224082dc6ba39901e89900e03f6,
0x46c00002dd8d847980a01b00000b6e35f1e502806c00002da8d786bc0a01b0000096235c1e402806c00002d98d687765bf1b18e081284ba052921828c31a1c40c846be06c1d901c47701761b485e46d8328023800c6b84c81b502786b41aa1b680246b206b1b982946d60000500d807825c51b30e200ee4c001812301e206c,
0x46da4c11b200006423631e0170c6c60001c38d880421aa1b692e46c400018c8d8476e5bb1b080006fe35f1da96dc6be0001bd8d787685b51af00006f235c02006a86da4b11ae000062235a1b796cc6b40001bb8d9c6e00a01b000002163661ec82806c00002608d907b00a01b00000b863631e982806c000025c8d887a40a0,
0x4b0211e2bf870488e37113e0dd070e3621bf8d7c6f635e1bc8d706ee36700001b46b23e51060db821035b105880c20e08229908ac85c0b3108834441e14d1950e54a381151948ddc6283800d68dc81403600010d9021a3650858d980123590000d0807806d01c0d687383211b18c446b40091ac8c646c20000010d900601aa,
0x46b42640380d682f035f00000f46b237d24a8d6c2ee3590b88d780001781af816c8f435c00005c46bc0321bb8d9c0e035a00011e86b80651c80de40e035a00012546b63b80380d680001771ac8ec80d63730368d640000701ad0d680723840a18e4c07a03a1a9840c6960d31a3840468a0ff1a1883cb1e1212c38718b061c2,
0x475c03d1ac80e46b80371ad80006b415e2a58d7488e3711a10d680000391ae046888e3711a10d680000371ad8a208f435c0bc0d7c000342]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 5 1) (rowVec 5 5) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 6 9) (rowVec 6 13) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [4, 5], Gate.mk GateOp.or [3, 6], Gate.mk GateOp.and [2, 7], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.or [1, 8], Gate.mk GateOp.and [0, 10], Gate.mk GateOp.or [9, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_75495__k7

theorem PEqualNP.Outside.V_meta_75495__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16782919686110636168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16782919686110636168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75495__k7.upper, PEqualNP.Outside.V_meta_75495__k7.lower_0⟩
