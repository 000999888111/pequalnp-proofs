import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78398__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (17216961075331784928 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (2863179912 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (65258 : ℕ).testBit (tableIndex x)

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
0x400000011588a81060fd000000000000000008a432e0c30cb01d400022800000000000000ca889c0002260000000000000000000044a11d0a381b4000224111888800005a11080d844019400000000000000000000000193053864800021f04a86441a821e10e825043821b0c8014c04000b006804800c00a0040044002009,
0x400007900000000b600000006700000000000000000000000000046600004383b01d604500000000000000a4866c000000000000023c0860a4066800000000008c80002310000000000000000000010a0c500000004600a9054021008800000008bc1880d507f02dc00022e03708b433200011600000001980000000000000,
0x400023c000000000014b063868800000001f800000014a0d088ec17208905503182020000d004000de0b8077035c1ac09700008e80002390cf88e033c000000000000000000008dc0000000000000000000000000000000011b000012c0270000000000000000000000000008f88d41fe08807680ec0000000000674000234,
0x400000000000000000000000000000000091090c350098000053000007a000000000000000009080000000000000000241077869c0460000000000000000000000000000000000000000000d300002420ab090000048002e000000000000011f800034a00011f000034823d045068c00002b00000000000000000000000000,
0x40000000d800000000000000000000000000094806e251081000000000012800000001af000093c01e1ae045893849a24c0a9000000024b00709280b81ad0a8854029e14e00000000001ac0d58924490247078000029a0000d5000000000000000000000000000000000000000000000000009189183520ad122891015803c,
0x44ba0000d880e04b80ba000000000004000000000000000a980000000000000000000000000096c05e00007880004b400000000000000000000000000000000000000000000000004b200012c00f400007c0000000000014000095c00000006c00000000000000000000000000095804825503d89500002530000000000000,
0x40000000000000000000000000000000006400000000990da89940002640da06cc364156000098c0001550920000206000000000000000013100004c2260000000000000000005500000000000000000000000000000000000000004be00012f015000008c0000000000041000000000000000000000000000000000000000,
0x40e215a0dd86e8192159000000015c1b90ac055c00000002e89b020a104079026800026b13509a44d00000000000000000000000000000000000000000000dc0000000000000000000000006c823836e2670000000000000000000009600000000000000000000000000000038099836c0000000000000000000000000008d,
0x40000000000000000000000000000006813a00002b60000000000000000000000000000013981784e41060000704000000138800000000000000000ce27005d89bc0000000000000000000000000000000009281981b41c00df80000000001370000000000000000008c1be0de832837826d00000000000000000000000000,
0x400000009500b00001c7079800000012900000004f80000000000000000000000008e1c606e80000000b200000000000000000000000000000000000000002a85781960000000000178000000000016200008482c01b80db000000015e10808389ec2501270ae857000000009307143881c313d000038427913c09dc4ec275,
0x44fe27e0b285902c61620b0800039200000000000000000000000000000000000000000000000000000000b0015800015f00000001c010a00000000000000000000000000000000025607613e837c0000de00000000000000000000000000000000000000002f800039000004d800000000000000000000000000000000000,
0x400001e0000734000000000000000000000000002ce0000000000000000000000000000000b0730218000085800000028d00000000000001460000000000000000000000000000000340001458000396000000000051400000005980fa00014480003942881438a1800000000e80001c200014280005082831410a04000280,
0x40000000000000000000000000000000000000000000250000738000000000000000000000000000000000000000000000000000000000000000f80002910000a4000000000000000000001478000000000000000000000000000000300000b400000000001470000000000000000000000000000000000000000000000000,
0x41200b414b0000000000000000000000014a82743a2000000023c0980000000000000000000000000000000000000001d008685ac0000cc05e800000000007a8a502d40b30000a4c00003114900000420e2018000000000007a02700000000b48000000000000000000000000000000001cf00000000000000000000000000,
0x43b600000000000000000000000000000000000000000000000000001da0ec80003b0000000000000007e0000000000000000000000000000005b43ae0f60eb02f800000004f827852e000000000000000000000000001d50ea000000004d00000000000000000000000000000000000000000004383a60000b60748000000,
0x400000000000000001730f080000e41720b887801c806a0b8000000029e000000000000014e80003be0000ef00e41c616f00007745380000000000000000000000053629a08800002dc04e050000000000007b80000000bf00004bc0000cd0308a6402012e0ee01a400000008784b40c0000000000025802a0488000000298,
0x42f01120f280000000000000444000177000000000000015485d80000000000000000000000000000000000000000002a815380000d82a600000002ea06b00000000000000000000000000000028454a2a402b8a8c3c82a209801dc3c60000000a840000000000000000000150000053e04f0f105d00000000000000000000,
0x456600000000c804411300007b40000000000000000000000000000017b00000000b02b20f607ac0c80510f500000002b10000ac00000000000abc55c00000000d00500e500007a455a000000000000000000000000000000bd000000003a01984c43d01e707c8ab00000f800005e4000050031800000e2ab15502880c41e6,
0x4000000000033c0ca0000670ae400001704004cc0000000fa00000000000f98ae056e1f20f885f400000000000000001f000000000000000000000000000000000000017c00000000902b615a87bc1800590000000000000000000000000000004c800000005180000001ee03f81cc56800000000000000000000000000000,
0x426e074000000000000000000000002c015f800057c00000000641241360000000000000000000000000000000000001f8000000004c000000000026a07815e80000002bc00000000001f708a00003ec000000005408417f000000000000000000000000000000aec5740000fa800000001c05205f800000009a00000000c1,
0x40000001668000000000000000059800000000000002cb16500000000001648b2058e1fe1630b145882c30fe80000002c200000000001810c007f00000000fd80000000000000b04000000000000000000000000000001fa000000006a00000000001a00b50000000000000000000000000000007e40000000218000000000,
0x40262d902901245b000016b80000000000000b58000000000000000000000000000000000000b540000000000000000000000000000000000000005a800000000000000000000b4c00000000000000002d20000000000000000000000000000000000002d10000000000000168000059e00000000000000001670000000000,
0x4414209104081c5d020609f800000000000000000000a50c384f830c11809e84f027613a0c283a0308117102881000000000000000002e7101880830604a04984e44021821000b982702e500f8b901a20b6171839c1cc0290ff8b8822c00c1708b805be0000000b785ba2dc16d80000002da00d80140060000408454004004,
0x400018d0a088505f82fb17d00005f20e906902981040000000be042618c17b8500316000000000000000000000000002121088bd85ea2f41798bc80002100000000000000000000000000000000005e22f017780005dc2ed0000bb05d60000000000000000000000005a11a10786283120fa08c8ba841c1881068ba441820b,
0x460c0000000000000000000000060a3040000000000000000000000000000000000000fc0a2000000000000000000003030000c0800000000000000000000000000000000000046c0000000000000000000000000000000000000000000000000000000000000000060230017f850c42e0fb00000005fc21617e885431c142,
0x400000000000001d4000000000000000000000000002180000000610000000000000000000000000000000000c1c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018f,
0x400000000008686142190000000000000000000000000000000000000000000000000000000051828a0d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000309061000000000000000000000000000000000000000000000000000000000000000000000000000,
0x11868c3061611c0000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x461c0001d60c4c3fa62818700007563121701eec61a00015a8c445be7bb186800036231016f1eec61a0000518c3c5ae7bb1868000c5030e161988858430e07098945880060240d0825a6271629c7801603a08a0dd85546290fe9d4822a06e16c8ea857078617082885ba61d163187c58e621164186c59e62b1650000f7630d,
0x47563123dd8c343623100001e1c54e30e16b18a061c0001e40c785aa628187000078c31d16a18a061c0001e10c705a6628187000077c31b16918a061c0001de0c685a2628187000077631916818a061c0001db0c6059c628187000076831716698a061c0001d98c58598628187000076031516598a061c0001d78c50592628,
0x4f7630d0001e1c556320006069429c1a30a092b819a0a4003828403609f06706a45de1a717696d85125b514286bc26e1ad00f06ac1a071e0059d4822a2a718706c46203ab189028c61e3af18a0eb06267bb1868000f0e2a918f83341482ea257853434400c0d48bb834e2ec0d28bac35e1370d680783560d038f002cea4115,
0x454e30e1578b8c3560d01588b9035a01e38f002c5662e50d784dcea41150d88c407563120518c3c7763191d60c4c56a3110001e1c64200c0d3853c34a18d0d1850495c0cd052001c14201404f83383522f02dd0a30b6a2860d784dc35a01e0d58340e3c00b3a9045454e30e1548c7c3623101d58c4814630f1d98c58758313,
0x41cc71e00589fc6400003a9967062218f158884055e2f51568bd05562f31548bc854e2f10d70bd856a3113dd8c34f0e3210000ac86442dc3c38c8400027f1900b6cf0e32100005ec63e2da3c38c8400006f18700303521500d3885034a18d0d1850495c0cd052001c14201804f8338b8428d2da8a1c55818f1558c8055231f,
0x464200003815fc2f232401609f00a417800889ec1cc1770729e1c64227f19005ec63e00003805b82e01720ba09c84e827613c1c7c6220110ba83b42e60d60b883542de09623d04440d401003687c8b383110bb83942f22e238f002c2f631f0378c380003770380e50ea632302909e42c62770b109d42c22730b009f416a27b,
0x4010003079843440210b049145c362007009043c00600038f0c3c626004105083464e1da217865c01000808300240060f308686082161380848604a2e155003804821e0030001c7861e004195082c64c00a10889a841e26910689a04162670000848a6832502909f405827b08c89cc2b62750ae09dc24c27909389fc640787,
0x4ad032700484343281070c5842442410b17b908c3a8008004000c1e65170d9884001420f194083464e007009043c0062130008000e3c30f1898c5c63e0041050ca401210b01a841c316109109106c138008004000c1e610d101145c364007009043c00600038f0c3c62e004105083041e328004842414c1070c5905c39e008,
0x46ac23e01c090048632a04a84f000a45e15304ec10203c00000dc21c1430c2850427413f073952c1e203b00105140080003a90d0c6b423e01c09046500050a083a027e0d109e82942760810a183e807800001c85d4acc1c1123007c06e17612287104861c3120870847e27901d800828a00412480680007521b08cac01235e,
0x468e35e1230d686ac34e1940218280005229078027e0d109e829427608101e000006e10e0a18618a96104122007c48632a1208ca007217511f89d00760020a2801049201a0001d4868635e1230d686ac34e2b38cac10e13e002916854813d05284ec10203c00000dc21c14309e850427654b08180ec0041450020000ea4343,
0x43d05820f391f83cc57e0bb91e822206a00801b43e475319185ec63e06f187000056037703806b06f637f1c10e1c71438e1c90e50b3a32a00000e42da03d0f0114c08844b06204e800a037087050c22e14109c84fc30613d102153c2b054b04c88f803e24513b890c4ec24113a959c65603b001051400824900d0000ea4343,
0x40e841f03600200104960d484180120030798ca864c10d0c1042c2701090c0945c2aa20a19480142565341928cb435631e0d30c583443120d08c3816e36013f0d182ba34208385d802227c09f85e4648213000843c0060070091c7c62227909389dc24c2750ae09cc2b617507685cc1ac17106a85bc12c49915b12283d8482,
0x4216093084886c20e21a000043882632b005084436620f0d908343620001090828a2e32702f80203fe4300cc041801210d0c1042c2701090c0843c00600038f0cb441631109289186505681938d7c39059b0f78d6c2be5970f70d5c2545930f68d3c25258b0f5124835048e0d392182403260ec0c883ac31a0e910ac1f8427,
0x42ee1ab0ba89202e62470b889182de0ef0bd8c7c00032d0bc126065e0110bb82dc2ea0ed0b983582e20d50b782582f631f0000c382f047b19700142820c309f835027a0fd09d82d888c1db0a1829007000001d800828a00401b8438000752123952868603c196802000a02f00183cc000006004145882430f196002421a21c,
0x464e005105041c66600a108826041e1b428c02c841a20020a86400120202098cac21e0031058c4465812b29a0c9442600138f812000e0e10000c386220050848cc8012109041042c18410d112041c0d842a03e909813a41e059800021c31b1918c9c00633109992c035c0a41088eb06267bb1868ac86440001bc86bc660011,
0x40c84b212792c44960a31878ebc6283ac18980001481a519a80400d605803680c871c0241bd8064b940342db806c14000704f81dc98e04025d804c0de30e1590c8878431c1d78c5014630f1db0c6000047f24902900e01a319a002841a1b7107823442206f297075ca541d529105ac8560fc21381d083e06c0000848636323,
0x416e47e063124c15837700e16cc02c37b00c96dc03606f1870ebc6282b21910eac6240000508c9862638f18705dc672327105855400021228b8ce000e0a1048827c0c84be12c92c449a0a31878eec6323ac18980001481a919b801c14204104f819096c252258893014630f1d98c58758313000029034e336003828414609f,
0x414231324981b467805213c82684ee0b113e81544e610913d83284ea0bb2c780c4b0e0332cb011cb0603903600400d60581bd8064b6e01b1bf8054b760141c3805cb8601813f8c800de30e1dd8c645643221d98c5875e314000028462635a1c781c092433b07f85e065c0001a10c388f633a00801c400c06d01901ac0b047b,
0x440c16f01d85c415617b18f9e1c64200024989cc67a05213e80b04e60f90bc00444f209a13b82c42ea0220b980a84f60ca13a82ec2ee0c62c780c4b0e03324580849060272c180e48fe0321bd8064b6e01b1bf8054b760141c3805cb860180b780ec2e20ab13f8c80f0e3210bd8c7c7763191590c887663161d78c50000070,
0x430613d10205140080003a900f047e34000284ec40614308b88f803e14105404fc14e13d04189143702430ab91200c054c066051400824900d0000ea403c123090006e34519f8330a9a15601b000048001f01c813448a1ba12186e447e15801d800849201a0001d4868c34501e0918a9e33e00885e41f217710605d4412173,
0x44104840d2120805447d05491ec1ac17200885d441616f01d85c41561b11880eb06260a31878ed062e3ab1890ac864478719085ec63e00024985e02ec2771a1842c5602fd1a5095096c1f51d98c580005ba05286b46840110bb861c2ea20a0b9881c2f631f3c38c8400016e0b805e04ea34100284ec40614308b850427213f,
0x44aa4b60fa868c29a1a50a7069c29e1a90a812b819a1b11880ac86443ab1890ecc62c00005286b06fc3300e48ab842a3110d686a80181ad1a106a45f81a710a069431a1a30a092c42660a4003827c3ec0a100b0ab45062ab1410aa45022a714016f42cc5bb0e586bc6605b40b296c80383810f48dfc55c3781558dd800c070,
0x44fa02c13d89f42f032f13985804ea16113b85884f216313f8c80f0e32100001c0b384981968c9065c17919211e822257e0bb80006ee07018701ac68832c28b8ce082632b109800421e00300385a40122fe38f83406221ad18706b095c0cd25884cc7583131d58c480000a50d58d082142ae10a8c584a61aa00616ec3961af,
0x461c0001bb8dec70438a1c70e480e075213e802461e31318d8c8c64e32b0bb8d2000a13b05b05041fc14311904fc1d613d075111825845b150914c3be0000a20c6c68634e1ab155cabe0371a381484fa02c13d84644fe3203c38c8400007013909d04ec2780bc8d1801210d116842c0da109116041c33000008710c068a052,
0x427634700285041d013f06884f414a13b040850c1f403c00000dc68e0390b889041e22450dd090c37223f0ac15784e455609215280b854e038091865035f0e40d5c25434f0948d6c2be3460ae8d0820e59b0f7964c3da58b0f5165c3dc5820f395f82ee06a00801b43d64920d4125835248e0d3921824003b001051400806f,
0x468634d00f891430c24309e890430a23f08b850831424900d00003542ae3a91c782ec27a1230d3000003908800f41d046411c000007436001b091028234b00000e422003d068919033c00001d0d8006c24209f8d2800003908800f414a46411b800007436001b090027a34900000e422003d040919033a00001d0d8006c23e,
0x42ee3100048d3802217507685cc1ac17106a85bc12c47a08881a802006d1a705ec63e06f18700006ee3801c10e380e01780bb0d3c02217111f85bc47a17512205cc4864870f5921455e49315a05ec63e0001c00e0871c1780bb01b469c0a40a1001407a2980a0830c27e0d409e83f42760b622304b028a0040001d4848e037,
0x4656213000843c00671f024001c2d275319181bc61c0001bb8dec70438a1c70e487280702ce09f42ee3101a40d206541da19307606441d618d074862410c217865c8560fc21381d083e06c20b864420c00908688782160940848640828293187008082632b087800ce3e04800385a40003771bd8e0871438e1c901c0ea427d,
0x49761f725f0af49861f826387e49961fb26687f034614d0d2853834e14f0d4854095c0cd0d58d080de30e3dd8c343623101d58c4879031e1e30c7478431c1df0c6c7763191db0c607683171d78c507583130000294358324004000c1200050958cb464849915b81b002006b1a20c3c6580091a710c068a51719c14d064a413,
0x49041e824507b08fc1e60350040a2e3382098cac0da178109800421e00300380488f823a38f83946203480bb0d3c4f813f0bc8d184f216313b85884ea1611398580b3a32a3a98c8c0e23001ca89887262611c7897871625c1c309687062581c089586f42511bc86b86ec24a158884035c00c1bf0cc096213325907d09722bc,
0x46b625d1ab86c069e25701e8bfc6c21541a1092468c2503a9807835832426687f09961fb26387e49861f825d87dc9641f4257033479031e1e30c7478431c1df0c6c76c3181d78c507563120000294646009083834c21613808686502120a620a83d0414329211875082e1cf00280bc01032c18b068863c1a6189068461c344,
0x40da30f19b80000721e101e803c8ac05a223830c00003a1a10d4806c14119b0cdc14a32300006a466a3360528c8c0001a71980cd414a32300006946542111590c88f7630d0528c8c0001af192001428234b09f8d2827a34909d8d1c48a104121840c4820f10a1829006e34d2a50cb448c32811f8d0028a00401d80086be260,
0x4b1c05e25f00b87763191590c8814630f0528c8c00027d0d681b46a634202e091803e54b034091427803800000dc0c003d0078d1001c34300692c00c84af099027800e0a100b16c803837603091e80dc03b0010924034447061912415023f09c890427424309d8eb06263ab189028c61e0a51918ac86440003a906b4282177,
0x400629120d00d482a0940000018010316188842c6900242e500d071e047263814cb2e0551ad85d0ac606724982b05643221e10c7000027d0d685dc0da037123828464c34709916c803809e0038dd81420a103f95f815c4ae0068eac6242b2191028c61e0a519180004fa1ad0368d0c6881352e1005c13c0071c300c4142091,
0x418e527026146c19631f0770c4c18c48b01091fc06438700b8dec0325c300c16dc0362130009c7c1ca2b21910eec6323af18a00002ee20a00288380da0a11a5802841a1b7108812841e08c297075ca4e04c28f823800800800182cc4161ff21583f083e06c00380484260010001c7801031e18b0c6c64e1071a5002000a04b,
0x46a003a09d00148b40560a184f4abe105121007c48a0ba2ad813807000011f8d0007a0f609f829c27a08301d800828a00412480680007521a90d146ae0360a009184804491a78cfc48e0a40a10014276044120855807a0f60a082a027e0a709e820c8a40692a603308900600a280100007521a28d3c06e34e005084409420d,
0x4206000124091848023e2a58d4800e09f08982840fe4b906b92b801a34d0b78d0801e4500a4111c1a813e002850c5f013d05280f06a013b02185140080a318782946463b418b8eac6240003a906b406c2460a0090068a4481a8807c48a1b8121855ca980be01c000047e34001d800849201a0001d4806c2461200d1489003c,
0x463407b188022835400c0d1804c99817f26302d098407325d01dc960064003804842600120a034c83e06c0d78c9034e3300d48cd434a32a0d88c4079031e1e10c7077c31b1db0c607583130001c7820e1ac04f8d5000e09f03982840824c301b92d80460a318782946463be18d8ecc62c0001a58d5835a35300f8914208243,
0x42f013f3c38c840002b00d61d484f835709f85e433e27d05711ec0c257f05080003583761581d4868606d1ab002841e08c108836041a1b628f8238a560bd18b81e864625b25b810414000704f81cc77c31b0518c3c14a3231d98c580004c2109082800a1ab1aa8ccc0080081058c440060b300483d0658102193022c6440b9,
0x4b9c1fa2e500d0b7c025265854c98e04025d804c68c14a23f05e46f60192db806c48e3583a984500762a31a10ce807a1420bc0cb88f40061bb8070b660161590c8878c31d1e10c7076c3181d58c4875e31400002846ac071187068c65a26b2a50cb40007521870d0c0782471ac0d180e218c13c88384ee18913a86204e60f9,
0x488c03c2a50d0c6b80050a188b82820c309f835027a0fd09d82d8000144187111c6a435212083c400024812308f8a9635b004842440010b049043c0060000041c7820c10c1068d68014211173083c40420d100884c0020000041c7841410d1ac8ca06be14c1ad848869e1a524b85f090e17a24985ec7241ce1c7009070401d,
0x4a683251098004e3e048000002000c32c1ac0d6ca9435c1238d60076002124806888e3520a2801047e3400001d4861c03c1a18d7801c3450a486b001847d07c068c02637803e12e80ee5b406712c00c81af192069c6601a919a86946541b11880ac86443b618c0eb06260000d501c42f209f1ae80000721db01b84b000003a,
0x47281682e8060079031e1590c887583131e10c7077c31b1db0c6000030e04f81c46c005213d89e84fa10713c849c4ee12613a85704e615b13f8c8000030e1a115fc6be00704f86001420162e885a0b6401c1ca87cc6ec0060518c3c14a3231e40c787563121590c8800047a24c81c46b8008001824000a12b2180d1421e003,
0x45643220000c388f43771b0826042000a28c02c841e04920a82502140090848cc80080081068d680063310838d5064c08b19102e463407b188022835a00e0d50d7468a1490bc0cbc8fa0f824c87cc4260010868d644163111960d600120202098cac21e00338f812000e0e1258019097407726101cc98c0b41bc01f0b680ce,
0x420e3540d5003035a00d1a10d7cafc2a903600400e23600d1804c95e13226302d098407325d01dc96006404f001c1420160358444b6401c109800421a3591058c44658358004808082632b087800ce3e048003838435e3240d38cc03523350d28ca83623100378c387563121e10c7077c31b1db0c607583130518c3c14a323,
0x46661091990c9811632205c8c680f6310045084c00210d1ac882c62232c1ac0024040413195843c00671f024001c1c24b003212e80ee4c203993181683c218e0ef86363b618c0eb0626000187027c00a1ab1aa026042000a28c02c841e04920a82502140090848cc80080080018cc441a35a193022c6440b918d01ec62008a,
0x435a31f01c842c62e06d0a104ec6c605213988144ea0da0b80044b000f70b784004fe3203c38c842f631f0000de40da27c13b09e82e41760bc09e02e847c1b1001427e14809d810c28611e0a083f827a0ec22885bc8920f622d82800001441ab8d1469a32301e8d7c130210005146016420f024905412820d1ad0428012107,
0x44e613e0b700442e20c523e0d882ea02213c82682f21a30bb82242e602a13d83704ee0b12458084b1e031241809cb0e0331c3805c6fe0152e184d4b7617e13e8d0897c02e25b008c6a404e1a500e0ab40662a9011448c1433a9802c6f007c2da03384fe3203c38c842f631f1590c887763191d98c587583130001c7813e070,
0x46580292180d1421e003083834c82a2920bd8c7c0de30e1590c8878431c1d60c4c14630f0528c8c76631600006b400a14209d9c780e024701c8c4021636505689186a054c05f09041ce44905380e000003b0010000ea434501b00f062013f1b202b4a980be12303ec8920830001c7868a0390858c4028413d1b101484ea307,
0x40000701880de471e06b1b18d182f00110bb82e02ea0880b982a44f20af13b836c4ea0da1398cf42e20ab0b780ec8f80622c0013c924058035004071c0241bc01f00da3632e5033cb680ce04f001c14204125b008c63c04c1a500e0a4c04a2a9011442000a18b012c41e04920d00d44260011068d6821a359004817c416311,
0x46440000b786b42762471a301ac6ce01003680e40d60501bd806470401d2db85f4b7c13404f001c1420a32c101509640360378c385643221d78c5076c3180518c3c14a32300012180e01ad13e8d1c6cc3460bc00442ee0b80ba82202e60a913c82bc4ee0db13a83684e633d0b882ac2de03b23e0188b0004f24901602f631f,
0x405c34b0118d0c01a4ba01293080844c601a12fc1224b702092bc0fe0a0003827c19e5bf00e971c07a5cb0120e0c0a038b0390e3c0b0487016923c0f249301d80ec00475300f114c08845b01d117c04c007009104c65610f0019c7c05003d087912c1883b618c0ef86363c218e0eec6323b318b0eac6240a318782946462b2,
0x404a58b15896fc03a3b618c0ac86440000d689f40da0a11c10da001210b01a842414c10d1ac906c09641705e082c6220040040cb06b01071a5000c6620090100c7c0cc3170228c4c0e03260338c880ba31a0328c3c0b855b027154c07054f02695880d655e02b15580e254b03400e00000370350d3807835601b8d680a6353,
0x400671f01400f421e44b0620d0c6883531a101b002006b1b38d1c6cc48701681c46b847b04b12601de3b318b01bc61c0000b786b427624713e82846d600908580d42120a620d812c82e0bc0000438624316086041800a36a0298d6c2be4c601a165c56a5cb0120f086382b2191000035a27d036828471c36901e0d3c2524ba,
0x411e00200400146d420d1ad041c69432603395880d635a02a965808e38e1b484346b220b1888cb06b00090100c7c0cc3170228c4c0e031a0328c3c0b855b027154c07054f02695580e254b03400e00000370348d3805658a02b8d2c0463821b412dc08249301d80ec00475300f114c08845f013001c024213000904c65610f,
0x40ee09e00382846d63531a10d0c68806c00801ac6ce03d0878d1c6cc48701681c46b847b04b12601de03b0011d4c03c44b062114c08845b01d117c04c007009084c002413195843c00671f0140f086383be18d8ed86300a3187829464606f18700002de1ad09d891c4fa36c024842801220e005042410421103790a80fa522,
0x448e0050858c406461ad04f8dac09220e0050428012211025083418e109053041c66610d1ac949c09851b065905c17820b188801001032c1ac000c6620090100c980ce32202e8c7c0cc3130380c680ca30f02e15880d655e02b156c09c54f02695580e254b03400e00000370348d680a635601b8d380784c605a13080e64ba,
0x47763191590c887663161d78c50000005105083862e0a103809f00da362054050000a44805f04ec6ca13d1b104fc6c8038000050c14803d1af80dc19835601b8d301ae34400701c46c04c203992e02264b003200ec0041450021d4c01630f017945c670213000904c65610f0019c7c05054d0568ef86363b418b8eb0626000,
0x40c406a00801b46c478719089fc64017b18f81bc61c000002882841c31718802840e03441bc89f06ca0110bc83e42de13e13901482ea02213c82682e602a13d83704ee0b10b880f84ea0bb2458084b1e031241809cb0e03323f80c8b060390bb8d2c6f60192db806c6fe0152dd805070e0172e180602f631f3c38c844fe320,
0x465620f02480240be32c01490c068a10f0019c7c0505520228c5809641a01a953415a17b18f81bc61c7871908ac86443ac1898eec6323b318b0ebc6283ab189028c61e0a5191800048e0050858c4064655b0d68d8827c27202905b802227b08409e415e27706d89d41b417705c05e434017504405cc152171062960009e47c,
0x46ca37803e16d018014102d04fc10a4b1007115c2e644f0b70d14198036000050c14803901c01c400c47b19d00f401e38700b8d4c05c37f00a8d2c04637b00c8ddc038343006970c0304bf04896ec0284b702096dc0365b300b12bc0fe0a0003827c6d603b001082c6224471a905140087530058c3c05e51719c084c002413,
0x470e0172e180605643221e10c7076c3180d78c9034e3300d48cd434a32a0d88c402f631f1dd8c647663161d78c5075631200000142160a113e85e00da365035117c12a35a02a84f000a59602384ec6d849301d85b802217501105cc05417101f122c04248301391fc0641771a58e386d206c00801ac09e179016160416027c,
0x4916021241809c8fe0320bb8d2c0760022238d4828a0043a9802c61e02f209824ca2e32718882c882a09428c826063c04c29301286440bd295036042000a109800441a0921058c4465802921801b441e04938f814421e05900482706ee01c2d980586f60192db806c35607a25b81046fe015157842862c04b20d00d4b76014,
0x427604422f01a88a40691ad015469c02b2cb011cb140571c7009070401d2e500d0b7c0250a0816827e085263810097601322b85cc89e16e0d1003006c0000d68d880720382ad0198aa40450a1829092603b24380b448c34c01e803c2dc0111a981784f60dc1a581186860ae0ba80882e602a0b880f8b1e0312c380ccafe0a1,
0x405a47c0801d4c016311059105412851904c0c780985260250c8817a52a06c0840014213000883412420b1888cb0052430036883c09271f028843c0b200904e06ac0f44b70208abc214316025906806a5bb00a06bc6481a719806a466a1a519506c46203b618c0ac86443b318b000000a10b05089f40d616f1b5801427a095,
0x44fa17803585d86dc0110b882ac2e614b0ba847c92405824701c890c0501c7009071403d1c10074b940342e30108b7c025263810098603f25d804c2f631f1590c8878431c1df0c6c76c31800002842f006b0b705d834636d1b115680cc2461a609ec1b85870e28d2c0461ac006068c0264ba01296fc03a38302805dc170487,
0x448c34c13d8370b0e1c51a5808c35800c0d18db4ea600b18882c882a09428c826063c04c29301286440bd295036042000a109800441a0921058c4465802921801b441e04938f814421e059004827035607a25b810455e10a18b012c8340352dd80502de36b0d78c9034e3300d48cd434a32a0d88c4076631600000142160a1,
0x448218511f845c49201a0001d4848c1431b788bc284143224010ce3e0510878164834035000042c62024609d8d886c455a0330c4416441504a146413031e026149809432205e94a81b0210005084c00220d049082c62232c01490c00da20f0249c7c0a210f02c8024138316025906806a000002842c35a2471b58d88ab4066,
0x46541b11880ed86300a31878294646000002842c48c2451b881f871403d0350040b8c0420388cb498603f2c981d434400c13e0d5c0da3560d581e85620e01bb807096e0412d980585643220378c3877c31b0d78c9034e3300d48cd434a32a0d88c407663161d58c480003173a90c386863560d602846e001f122861848613d,
0x40ee09e00382846e01ad1a98d283bc3570500d0801e03c09e11681fc44f08e850000a13f182111c6a41450020c3c05e413049945c64e13b1b10c4416441504a1464130210005084c00220d049082c62232c01490c00da20f024802413831602584f41f61431b79d4c01671f028843c0b241a01a86bc6481a719806a466a1a5,
0x412851904c0840014213000883412420b1888cb0052430036883c09271f028843c0b200904e0c5809641a01a800000a10b1230dd000a14109c84fc3061450020000ea413a0a104f047e37300284fc60614109d851400813d07d850c6de7530059c7c0a210f02c906806a000085884448c13a1218dc80181a300986ac6a84ba,
0x4696371006068c0261ab1aa12e80ee30f017904c126517193884c00220b1889c7c0a210f02c906806a32c01490c00da1ad1b589186e81af192069c6601a919a86946541b11880ed8630000002842c13e362002850427413f073890003e23f1b9890c6e42451b884f41f61431b784ec6c414500209240347530058c44164415,
0x40760020d68dac6f60192db806c6fe0152dd805014000704f8d88894084227851c0e20061bb8d848f633a1a18d78ea600b18780bc82609328b8c9c4260011058c44e3e051087816465802921801b407a0a512086ecaa404518b012c8340351230dd00de30e3c38c8414630f0528c8c7663161590c8875e314000001421613d,
0x471c0242e500d098e0400d1003035a36b1230dd035607a18b012c83403525b810414000704f8d880de30e3c38c8414630f0528c8c7663160d78c9034e3300d48cd434a32a0d88c4078431c1590c8800000508584f46e408924183902ec36e03500400da0390bc80b0b0c0462c1015068c09f13e0d5c070000158842c06e1dc,
0x4766316000001421613f1b9800006e16e01c838800003a2a9913c07834a1b880400da36503582fc2f202c2cb81544f835715887346b606a01b00000720381a58dc40e20061bb8d848f633a1a18d7807a0a522f82540760023a9802c61e02f209824ca2e327109800441631138f814421e05919600a486006d12086ecaa4045,
0x468635e01e834489c08501d8008ea600b18780bc82609328b8c9caa40450d68dac48626e2ad019863c04c293012842000a109800441a0921058c4465802921801b441e04938f814421e059004827062c04b20d00d448c3741bf8054b760141bb8070b66016050001c13e3620378c38f0e3210518c3c14a3231d58c48564322,
0x46bc7530058c3c05e413049945c64e213000882c62271f028843c0b232c01490c00da03d07409143785520228c5809641a01a89186e806f1871e1c6420a318782946463ab1890ac86443bb18c8ecc62c000002842c28234b1ba82249060e40bb0db80d401003680cc2f202c2c301184f8357158842c69437103880188f633a,
0x461e0a51918eac6242b21910ecc62c1af192069c6601a919a86946541b11880ed86303bb18c800000a10b0a08dd811248307205d86dc06a00801b4062179016161808c58e02f09f06ae35219b0ac42160370ee00ec0041ad1b58dfc02a5bb00a0e1c02e5c300c113c23a0710030ddc0385b300b028000e09f1b111ec674343,
0x40b445304300ec0047530058c3c05e413049945c64e55a0330c780985260250840014213000883412420b1888cb0052430036883c09271f028843c0b200904e0914378552022970c03038200e96f804a4bb00986880181ad1b589186e81ab03d0c5809641a01a92dc08237700e16cc02c0a0003827c6c406f1871e1c6420a3,
0x435a36b1230dd035607a18b012c83403525b810414000704f8d880de30e3c38c8414630f0528c8c7663160d78c9034e3300d48cd434a32a0d88c4076c3181590c8800000508581c069c37500801ac0c606d1b2962c05617901609f06ae2b10b38d3c0d23520b980d800003901c0d2c6ea07100311ec6743431af00f41d0456,
0x421e059004827035a36b11f89b0aa404518b012c8340351230dd0b860181bf8054b760141bb8070b66016050001c13e3620378c38f0e3210518c3c14a3231d58c485643221d98c58776319000001421613b1b280400d60630368d94b1602b0bc80b04f83571588730ea600b38f814421e0591c10074b7c02525d804c34400c,
0x41260a31878294646000002842c6dc08924183902ec36e03500400da0330bc80b0b0c04613e0d5c5621671a500e06a404e01c000006e0691a70dd40e200623d8ce868635e01e82048a604401d8008ea600b18780bc82609328b8c9cab406618f0130a4c04a1080028426001106824841631119600a486006d1078124e3e051,
0x46c432e0bc85088f40060000dd807a30e0388c9c6e03570500d0801e03c052116823c14200284ec6ca1411bb04fc6e613d1b9028000e09f1b106b46d62461ba0c8817a4471a914a81b030f0178840014145002145c64e20f0248834124753005884c00220b188802413871f0288cb0052316025843c0b2430036906806a413,
0x403a5c602116f804a32308f130c07e4bb009916c1401a20060d586e01ab03d12dc08206a00801b46ac17901609f06ae2b10700d0801e4471a905140080711938ddc0385b300b00f01482461b78ac86443be18d8ed86301af192069c6601a919a86946541b11880eac62478719081bc61c3b318b0000ea41ac050850c61c317,
0x4a2e3382180d1482632b01e0290426001087800c48c36f38f87f828a004259828c97e0911bb8070b660160d78c9034e3300d48cd434a32a0d88c4077c31b1590c880de30e1d58c487763191d78c500000053a906b01421431b580284220d810686d80002121050838a543651b685dc12e16f01692380e44860280e2807a382,
0x4f0e3210378c3876c3181590c887563120001d483580a1187068c2ec03d1b1002842204a106831ca4e04c28d832c63e0f0189840435400c0d180fc9840422e380f471607e2c981d46ae0a022d04786440bd2950d9441e08c28f823862e36203500400e232713e0d5c0da356158838068400f2238d4841631118780bc658029,
0x44f20f213984a0b2c0bf2c901f890c0502c5018c70401d2df00949760131c500f4b8c04226180fc71c0242e500d098e0401e10c705643221df0c6c76c318000028434617603801ac6e402d0b70db490c0500bc80b00d401013e0d5c0da356158838068400f0388c9c6ee01c2d9805888e3520a2801070401d2df0094976013,
0x4b660161bd8064b6e01b1bf8054b760141c3805cb8601818780bc82632b28b8ce04260010868d6401205f1058c446580292180d1421e00313f8c800de30e1590c8878431c0d78c9034e3300d48cd434a32a0d88c407763191d98c5875e3141d58c480000053a906b014232338f08346da36d0bc8d184ea0df13b83742de02d,
0x468e05401b85d04f80522b1819ca9c070139842448c34c1ad0cecb2c04713c82684ee0b113d83284ea0bb2498cf0b1e0312c380ccb0603903600400d637203880188f633a1a18d7807a3620bb8ce471c0242e500d098e0400d1003064e333157872835610118d07446240cb0830d68a441b528d031c076002259828c6ee01c,
0x406406c00800ec0041450020dec0325b700d8dfc02a5bb00a0e1c02e5c300c0e0803a5be01292ec02638e01217280684c7020068801817b18f89fc64006f18706bc6481a719806a466a1a519506c46203c218e0ac86443b618c0eec6323b318b0ebc6280003a906b014214209f1c7861c1aa1570c4c0d40701b98134070000,
0x4756312000028461c1a30388dd000a14104304f412a13b01311480d245e0350d3805603600016280ae039026921c05a34702a05b802227c02915380e017909109cc2122461a600f46c435a19d965808e27904d09dc16227b06509d417617501105cc05417706305c407c49319e163c062587019960c07248b010920c04e47f,
0x427a084121832448e070120832089609f2a980e0a9e04d01c000047e34001d800828a00412480680007520a104f8e3c1091898d1869403601e0dd400a14104304f412a13b01311480d245e035000028814209f0d6c69e03719684842f032e1ab0cb491e13123d00186ee01c2d9805871403d2e3010898603f1df0c6c564322,
0x46dc14500212dc08237b00c96dc03637f00a96ec0281431b58c3c05e413195945c67021300084346b200902f882c62232c01490c068a10f00189fc6407871908ac86443c218e0ef86363b618c06bc6481a719806a466a1a519506c46203b318b0ebc6280000029d483580a109f0c8ce3c20f1bb04f0280005122007c27611a,
0x408c34702a0d680aa583098161c1c827c02911f818c48204489ec23027506f89dc1ba27907909cc2501761b9165817e59203f16280c606a1b981c46e838e0120e2807a38200e8c481785ca01a17180845be012905814c4c7020130c07e4bb00984200121a2006041c0e82af08506ac0f44260ea8c5811c52b046947811810b,
0x42de2f90bc85080e0010035818c70401d2df00949760130d100304f60ca0d584049660a313984244ea0df0bd8c7c0de30e1590c8876c3180d78c9034e3300d48cd434a32a0d88c4075e31400006b014203d2cb9608b1406c13b09e062637500284f428e13b062050446a44e0ef112821e45f15380f06ea0371968d3805634b,
0x424e27709301b46ac58b015960c2ba57e0570ac41c054e0640d5c14034f0b90d1c532342007890014a45a07611481d444a042111c1fa10b1b70ddc0385b300b050c6d61af192069c6601a919a86946541b11880ed86302b219101bc61c3ab189000000a7520d6028407a27d2cb84f46ee0110bb85002ea2130b98bec2e22fa,
0x41783bb18c800000a7520d6028427c3120d58dc00f61aa0060c6c2d61a3009948c0de4ba01288400145bf00e883c118383031947c11c06a0080c5c6e00711938c3c05e41f036145c670413195882c622106004884c00210f001843431c32c1ac083418e1090531c7c0902470ac802421851b065905c1780070b50c4c6ea279,
0x478431c1590c8877c31b1db0c607763190000014ea41ac05084f862671e1bb80142760c40a083f889410f22d828027a3770a2801028636b0000014ea41ac05084f8b2e27d1ab8d1807a375005084409420f1bb149c09832205c8c7c1e04c21aa92fc12220d063946c196213000882c62271f0240cb06b00070b50024218417,
0x40e2374004817c41631118780bc65802928b8ce08603452098cac426001087800c21636e01d800828a0041bd806470e0172e1806028636b1578728b6e01b1c10074b7c02525d804c71403d2e3010898603f1c70090b94034263810034400c0d584049660a313f8c80f0e3211d78c5035e3240d38cc03523350d28ca8362310,
0x4a9e04d0a08cd80700001a18d7807a3751a98178b1e11224503b863c04c293012806e32d10800282100091a381506b40551ab01d469c02b1068db441e3760838cccb0613013e014864409718d02a864c33923f03184f611813a837c4ee0dd13c83c84e612824701c890c0500bb0dc8b2c0bf2c901f8b140630350dcc21a359,
0x462232c01490c068a0711ba0c3c05e413195843c00651719c084c00271f19c8e0803a5be01292ec02638a01e97180844c301f8e380485ca01a131c0803c218e0ac86443be18d8ed863000005080143461070358dcc05e517131904c43a30e07088485b010e02880180900000029c7c67200509d846827a08412381c089609f,
0x442600138f8ce42f631f3c38c84000752002850827c1070380e0c71638f0369608b0c58e0b805c82e817601e09f469608e28f023062e0891070d2c41631119600a4860345087800ce3e339241809c6fe0152dd80507663161590c880000a100281b42ee3751998c9815832204b8c6815449202c12380e448602805d86e420b,
0x448c01f09d001448a0ba09e82104860c91208320ab604e225827caa60382a7813428233601c000006e32d1ad01546ac0751a700acb2c0472c90288b1405724980ec91e07924380b42dc0111a981786960461a381502f202c01d800828a004124806841631119600a486034511f8d0068635e18780bc82632b087800ca2e338,
0x46e010600484346b200902f882c62232c01490c068a10f001842c6dc109053105c1783131bb9c7c6721af192069c6601a919a86946541b118801bc61c3bb18c8ac86443b318b0ebc6283c218e0ef86363b618c00003580a13a9001427c03c1bb0ccc64c06719101746340652b101acabc0562ab01c48be02622d80e88a6044,
0x46bc23f1a000ec00414500209240341431b58e0803a5be01292ec02638a01e97180844c301f8e380485ca01a131c08058301c961c06658f01885c407c47f0190dec0325b700d85cc0544830138dfc02a5bb00a05d404448b0108e1c02e5c300c05dc6ea06c00801c46e830f017904c65651719c084c00206b1b986880181ab,
0x46481a719806a466a1a519506c46200000d60284ea400509f0d2c6663260338c880ba31a03295880d655e02b15580e245f013116c074453022091803e13a002891417413d042090c192241064156c09c44b04f954c07054f026850466c03800000dc65a3561480d6839a3530b38d3839834b0858d1c5142b01ab89f4696343,
0x434a32a0d88c407763191d98c580000a100286b09863561ab0ac41c037700e0ac86440002d91d480da1ac1a18d886c403c1bb05dc6ea06c00801ac6e60711ba04180121a2006042414c1ab1b8105c1783131bb842c6dc30f017904c65651719c084c00210d1ac80240be20b1888cb00524301a2843c00671f19c81bc61c1af,
0x4b1405701b000090e02d01c83882dc0111a581182f202c0bd8c7cf0e32100000e80e017603696182e01720ba113c0783832ab09f46d600a108812841e08c1068db4a4e04c28f82386440b918f83c062e07a0d5003034603f25b810497e0911098004ea600b1058c446580292180d1421e00338f8ce435e3240d38cc0352335,
0x405448301385d404448b01089d417658301c8dec0325b700d89dc1625870198dfc02a5bb00a09e413458f0188e1c02e5c300c05ec63e2b21910f086381af192069c6601a919a86946541b11880ef86363bb18c8ecc62c3af18a0eac62400005080140e017603686b067a0472498cf4b2e10900001b471e2731b680ac69e0e3,
0x40ec0390710d580ea34b023164814427c060923c0f216e00885e468c2731b68e380485ca01a131c0801a20060e2807a1ab1aa97180844c31ab00f401e3431b1116c10e44e04284f86965b300b00ec00420b1888cb00524301a2911c6a41450021d4c01630f017904c65610f001945c6702130009c7c67217101f11fc064173,
0x496200e1ab81d868a06001b00000720e222d821c89c085224829c0760023a982d46963390bd8c7c5643221df0c6c7763191d98c5875e3140518c3c14a3231d60c4c00006d13e86b40781780bb04fc6e017e04f001cb7401505081046fc03325b008cb0c0461d98c5814630f0528c8c56432200001b44fa1ad1a58ce4000037,
0x433445f04a85ec63e2b21910ed062e3ac1898eec6323b318b0eac6240a3187829464600013e891c27a06d0d680dc6ec0a41230dbc00075201e050c6e80110b781e42ea0220b980a82e203e2470288916021241809c8fe0321c500f470e0171bf80546f60192e30108b860182dd8050b6e01b050001c13e06426180dcb26075,
0x40dc17600885d4044173015121056017912285c415616f01d91f01ee48b010920c04e47b0308e002cc4920238de00f838700b8dfc02a37700e16f057638e1b496d01805c300c16ec0285b300b028000e09f032165c0aa58913d92e41ae58105812c401c35b0350d34538345030001c024413195843c00671f0141124106451,
0x477c31b1db0c6000071e0d6027c69017d04f001cb6c019050828c6f403925900d8b040541a3027c07000001b8dd80760023a982d48940841d78c5014630f0528c8c56432200009f407824709e81b435a347004841c1f810d111842444242a03e907052810b1a400080100090100c6047c31005c00146ea3170448c9868e30f,
0x406e3221bb00303560b90d180fc35e3240d38cc03523350d28ca836231000006b06444c31aa0d500080081878cb0006331004817c64c08b18d01ec6440b9196040835400c0d1804c99817f26302d098407325d01dc00e0122098cac860345087800ca2e338109800435e3240d38cc03523350d28ca83623101e40c7878431c,
0x414438a01e97180844c31aa164c0ea357097957c0ba17101f11fc06437b00c96dc036173015120c04e37f00a96ec028175011122c04238700b970c03017901601c400c47b0308ddc0385b300b028000e09f1a41c7c05017b18f8ac86443be18d828c61e0a51918eac6247871908eec6323b318b0ebc62800013e891c0da1ac,
0x404238700b970c03017901601c400c47b0308ddc0385b300b028000e09f1a41c7c0501af192069c6601a919a86946541b11880ed86302b2191028c61e0a51918eac6247871908eec6323b318b0ebc62800013e891c0da1ac01b8c686f00110bb82a82de02d0bd8c7c0001700b905d02f031a2438ddc02217704b85bc0f248e,
0x40a837b00c8d1813e5b700d80e00000a000380dc6ec09f1a406b468e44a04200ec00475305a8ac86443af18a028c61e0a519180004fa06d38f0c8807824709e8de40181ab03d868c0264ba01296fc03a38302b921c6ee58b0158d3c1c655703285c407c47f0190dec0325b700d85cc0544830138dfc02a5bb00a05d404448b,
0x470e0172e1806014000704f81cc2f631f1df0c6c14630f0528c8c7763191590c887663161d78c5000027d0368c889843561be002421211a0868d64e3e051105899801216c08788a02160c208381d0a5409e21302740000030a109182763231bd807c48a13c12184ec48213a124806847e3400001d480782460a08de8072582,
0x402c03703b028000e3561be027c6904c31aa00ec00475305a850415071f024001c1ea2b21910eec6323af18a0eac6240a3187829464600013e81b448c44622491686441ac1be80442ee0970bc89082de0792470288b260751c500f4b8c0420b880f88fe0321bd8064b6e01b0b980a89060271bf8054b760140ba8088916021,
0x41464c702992c806c35b0358d1867c5630ad153819024000f890c19224505d154c07055b0270d1025c24900d08fc6800a318782946463c218e0ebc6280003a9091889245e0d68d4869403c01c8df869e2410640d1025c54f0268d4c0bc34702a00e000058f018960c07203d0078e1c02e37b00c8d0c6c45c300c16dc0365b3,
0x46323b318b0eac6240a318782946463ac189800048c13a00309f40da1ad1ab85dc06e3801be130c06e00019109f40da1ad1ab0dfc6f84c301b8d5c0ec03600000e46fc03d0078d2c6723531a10d0c6881ac1be8c8c6f645f013116c074448021911c16c03b001050c6de75305a80004fa06d001891827633e003827c1680a1,
0x402a37700e00146ea38e1b48e086d05c300c16ec0285b300b162c0560a00038d3c1c609f032155c1b259702a92c401c24400f8d6c0d4345030042c1f610d0c7090422c45f04a912410613c00285046f424308288fc38003d05004fc10e55e09791680ec413195843c00614500209240341431b79d4c01671f0240ac86443bb,
0x44fa06d0d68e0803e243064891417455301c156c09c24108b00e000023f1a004f000a03d05004fc10e03b001051400824900d050c6de00012304e8ea43521a50d5c06c14022d8e0410410800490a80fa1071a500080100090100c7c1dc3170448c3c0dc3260560c6815448b010920c04e47b030924808e48602b8e1c02e37f,
0x435803622d091870600001c838807a00f227021488e0d400000e868434a01b04fc70000001c838807a00f227021488e0d409f001427a0ec22d8e0428233601b8e002ec18a13d83783560b92c904a89841b01ab0dfc6963391a98d08686344157883c0760020a2801028636f3a9802ce3e04800383d4f7630d0000918274322,
0x46443ab1890eec63200019109f40da1ac01b11686fa37d224010c88e0b609d001428636f0a280102823361a98178b1e0311c3805cb8601809f8e000760021a18d88ea600b2d980586960462c380cc6fe0152dd805014000704f8d20e3e04800383d427a0ec0518c3c14a3231d98c585643221d58c487763190000c884fa06d,
0x41f4008196050800a30e1a904ec16c44600780f000003902b157c0ba2461c184f41d8413195843c00651719c084c0021450020d586f84c31aa050466c35302f163c06238700b970c03013f1c000ec0043431b11d4c0165b300b0d2c08c5870198dfc02a5bb00a028000e09f1a41c7c09000707a828c61e0a51918ecc62c2b2,
0x48f42461878de46f213c002891870203d050050c46813b01d11686fa13f1c0050466c03b00105140083561be130c6a83431b11d4c0165b300b0d2c08c5870198dfc02a5bb00a0d4c0bc58f0188e1c02e5c300c028000e09f1a41c7c09000707a828c61e0a51918eec6322b21910ecc62c3ab189000064427d03686b006c383,
0x4036173015120c04e37f00a96ec028175011122c04238700b970c030009010104c65610f0018c3c6f24af03f91ec0c237700e16cc02c3c218e0ed86302b219105ec63e3ab1890eec6323b318b0ebc62800038f01b414227a15705e048c10c0851658b140030bb0df431417703706ac0b61431b79d4c01600038f12b84f42ae,
0x441e1b41068990000212105146470a07c2da03006f20f725882288fa0b81590c8875831300001b41425800bb86ac620384041042001242a03e841c6943260458c680f64c601a12e804a5cb01216fc03a38f0238e0c0ae31f0780c5c0f449301d921c05a1aa1a605b802275300592dc0824bf04885c407c47f0190dec0325b7,
0x403827b06f17180845c300c16ec0285b300b12bc0fe592095028000e3561be027c6904c31aa084c002413195843c00614500209240347530059c7c09000707a8ac86443c218e0ed86301af192069c6601a919a86946541b11881e1c6423be18d8eec6323b318b0eac6240a3187829464600019109f40da1ac1c30028422098,
0x462232c1ac00080100090100c3c6f258b0158d3c1c655706c965c0aa581058091003e35b0350d140c010b07d843431c24108b117c12a44904184f000a1411bd001469624308288fc38003d05004fc10e13b01d050c6de55e09791680ec2471bb00d870617901601c400c48b010920c04e47b0308abc51e38700b8dfc02a377,
0x462232c04814d064a21300090c068a10f0018ac86443b618c06bc6481a719806a466a1a519506c462000038f000c4fa06d0bb86a814258a0d60d2810410800490a80fa1071a50c9815831a055124808e48602b8e3804838200e97280685be012931c0804bb00986880181ab1c20c440605191c28c7c1dc31704485d86fa20b,
0x413a3821b40c887041ac1a504346b20090100c3c136413195882c62232c04814d064a21300090c068a10f00184ec67c00038f000c4fa06d12305dc3540a12c50dd815431b04792180ae5230378e0803a21000508346b45be012883c11a10703a12ec02652a04f109813a1a20060c8870c10d1ac802404030f04d904c65620b,
0x47040672b101ac48c37b1ad0154b2c04724982b064e07d2158208210009085830820e07421302748be026000043800610c13e81b42ee1421c780e42763231be81f0b680c01bc83dc96200e2c082c05643221d60c4c00027d03691f01421ad1a20df00de522047884001420d1ad0c6815420f046841c0e848602b94a813c426,
0x46d203b00104346b200901011f4170311018146470a20b1888cb0120534192884c0024301a2850c6e803d007911c6a41450021d4c01634305715fc1423771b091ec16e30f04d904c65610f0018d1c0a858301c8dec0325b700d8d4c0bc58f0188e1c02e5c300c0eec6322b21910ebc62800038f000c4fa06d0bb828469e1ad,
0x421a359004808061e09b2098cac20e07421302744163111960240a683251098004860345087800c41e08d29502786443861e10c705643221dd8c647663161d78c5000071e00189f40da17705086b048e37f02b157c0ba3561bf891867c3231be916c07413a002850466c13d042112c13e03800004fc6c80371a70d106f838e,
0x48a604409d001427a084225827c07000009f8e0028233601b8de0aae06501d800828637401e803c88e3520a28010ea600b1a182b8afe0a11bb8d848f60b71a38150b060391bd8064b6e01b1a58118b0e0331bf8054b760141a98178b1e0311c3805cb8601819381f485608208400242160c218d823ca4606f108002841a35a,
0x40283b318b0ac86443af18a0000e3c00313e81b42ee0a10d60e2003e245181090c60224108b092403423f1a0050c6e87530058000e3c03c084884448c03709e8e1c10844b04f84f000a03800004fc70003b00105140081431ba0000ea434201e0d1869413a0a000d870608b0d50d2898c0342c580acb960241a781c471e37d,
0x401410800488346b420f046842c18410703a14a813c42604e8c8870c24900d04346b20090100c440605191c2882c62232c04814d064a21300090c068a23f1a0050c6e803d007911c6a41450021d4c01634305715fc1423771b091ec16e30f04d904c65610f0018d1c0a858301c8dec0325b700d8d2c08c5870198dfc02a5bb,
0x462203028c8e144163111960240a68325109800486034501e803c88e3520a28010ea600b1a182b8afe0a11bb8d848f60b7187826c82632b087800c00071e00189f40da1770508d2805658a1a50d3c1c61ab1c2155c1b2581058091003e345030090c308241073912414e13e00284f470e0361c185046f413b19f091c6fe210,
0x4120534192884c0024301a2850c6e83431af0c3c136413195843c00603800000ec0047530058ac86443c218e0ef86363ac189828c61e0a51918000e3c00313e81b448e03601e05dc6ec00001c85c406e0cc2ab0490a9a0ad18d02a848c376243015c35608a2c580ac96024e1a78e0868837c1c10da035838801d80088fa0b8,
0x468635e3a9802c61e09b2098cac21e0030bb8dd878431c1df0c6c76c3183c38c8400071e00189f40da24701b00f013e37d02e95780ac3231be916c07413a002850466c13f1b204f468e3531a10e3804835601b8d1001c1ac1a4172819e4c203992c00c809e003828469414500204346b20090100c440605191c2882c62232c,
0x47663161d78c5014630f0528c8cf0e3210001c7800627d036891c06c03c1bf8cc464c06719101746340652b101acabc0562ab01c48be02622d80e88a604409d001428233609f8dc027a3471a98d086b40531ab00dc69c03c0d60d2098c0b426101cc9740770a2801028637401c00000760020bc80b00e20061bb8d848f633a,
0x49060272c180e48fe0321c3805c6fe0151bd8064b860182dd8050b6e01b050001c13e37d0bb8dd82f202c03880186ee36123d8ce80700001a18d780760023a9802c21a359004808061e09b2098cac4163111960240a683251098004860345087800c35e3240d38cc03523350d28ca83623101e10c705643220bd8c7c776319,
0x46901ad1a21d4c0163ab189028c61e0a51918000e3c27d0368d0c6ec00c0d5822c34604026300d0b960241c7811cb2e0551ad81acac606719381f485608208400242160c208381d084c09d1910e1835a36c22f809827438324980ec2823360b700446a605e0ba80886960460b980a868e0540b880f8b1e0312458084b0e033,
0x464417b18f8eac6247871908eec6323b318b0ebc62800038f09f40da03c05086b00063781bc00d86fe31b047948c0de21000508346b410d1ac802404030f04d904c65610703a109813a20b1888cb0120534192884c0024301a2843c00620f04694a813c3221c30000e3c27d03680f03580031238df402c0a000396c86c409f,
0x413a1771a50cb012030f04d904c6564301a2843c006534192884c00203b001051400824900d0d0c6ec23f1a0050c6e875300585c407c47f0190d1c0a858301c8dec0325b700d85cc0544830138d2c08c5870198dfc02a5bb00a05d404448b0108e1c02e5c300c05e405807100311ec0c237700e16cc02c3221c30ed86302b2,
0x404a4bb03d96fc03a1aa1a60e0c6d627b13e155c1b259303a891003e35703b090c308241073916c10e44e04284f800a13d1c380d87061411bd04ec67c2471be8abc39231b04796d02ca5230378de02f0311018084001410800488346b447c080146470a10d1ac883c11a10b061041c0e816e008882c62200901014a813c426,
0x40c237700e16cc02c2b21910f086383be18d8ed863017b18f86bc6481a719806a466a1a519506c46203ab1891e1c6423bb18c8ecc62c3af18a0000e3c27d03680f01421ac19e8cf42ee37503880188f60611bb8070b660161d58c4856432200001b41421ac0028cf86f227b0830abc50800038f15f895c5b223d091861e325,
0x40f2487016931c0804c301f92ec02654a02e05b80221a2006091864a17703706ac0b630e010002001000519f000c6f0007009104c65610f00180ec00414500215fc20e3431bb050c6e875300592bc0fe17101f11fc06437b00c96dc036173015120c04e37f00a96ec028175011122c04238700b970c03017901601c400c47b,
0x46242b21910eec6323b318b0ebc62800003682840121ad0bb1c784fa37819684fc6e0036000050c6e803b001051400875300f00000da1ad0bb00e04fa1781a78d6c07836b04384f865a45a03b0d680aa35603a8d38056596023964814458a02b8e3804838a01e8e0803a03600017280685c602116f804a039034124c07648f,
0x402238e1b48e086d017901601c400c17101f11fc06437b00c96dc036173015120c04e37f00a96ec028175011122c04238700b970c0301450021d4c03c2410e1090c3862450e215a424a32d02f90c068a0390340d0c01a54a02e091864a57f05092bc0fe47b0308ddc0385b300b0c38040413195843c00617b18f9e1c6423ab,
0x40d61ad1bc801c13e0cf050806cb960242db006471e0471bd00e4b040bb2cb837c14630f0528c8c78431c1d78c5056432200012484ea06d1b600442f20f90b784f82f631f3c38c840000700b805c82e81761398c9400a14107404fc1a213d052850c1f403c1b58d680aa34e015965808e58a02b84ec6d849301d921c05a16e,
0x41d213f06085140083440070d5806e34e01e0d1c06c3530171d4c03c4b305192fc1224ba01296fc03a383028121c05a4c2021171c07a38b039123c0f24b006016d40f837902796041b40a0003827c19e5cb0120e3c17e59706f8ac86443c218e028c61e0a51918eb06263be18d8ed86303bb18c8ebc62800013e05e02de275,
0x414000704f833cb8e03d2df8074b960241c581c87060501c782fc0d40100368db0b2e0df24380b491e07924980ec35e3240d38cc03523350d28ca83623101df0c6c76c3181e10c707563120518c3c14a3231590c880de30e00005d84f817803805bc4ea34f1a7890460c2471b3912008613a00280dc69c14308d85041a413d,
0x40184af03f86bc6481a719806a466a1a519506c46203ab18900001421a226392ec9861ac1a78d3c2f21880bb861c0e235c23d82589300ef3c38c8400027c0b789d46d8020004002082632b0018cc421e003003804863407b193022c61e05b38f834000a3561910d5035400c0d68de498404225d009498c0340d18dc895e07f,
0x471e0581c1814071607e24380b492603b0388d708f609624c03bcb020db2c983742ee20d0bc86247583131df0c6c76c3181e10c707763191d98c5875e3141d58c4814630f0528c8c5643223c38c8400027c0b789dc0d63790100020010413195800c66210f001801c02431a03d8c9811630f02d9c7c1a00051ab0c886a81aa,
0x469e00001c8df807a00f1238d9c8be026224010c88e0b609d001406e34e0a1846c2820d209e83a427e0c10a280100760021a2003869c03c1a1803468e0361a980b86960233a9807835834f258030098404225d009498c0340d18dc897e09125b81049660a325781fc14000704f84d8b6a07c2e58090b7e01d2e380f46f204f,
0x4b7c1341c500f4b8c1361398db471c0242e5033c4fe3201e10c705643221df0c6c76c3181da0c5c75831300001c00da09f13e05bc6f200704f84d81420142e380f4b740151c582886fc03303600400d63792c98374b0c0b124781e40e235c23d82589300ef0518c3c14a3231df0c6c7663161590c880de30e00009f02de277,
0x407000011f8d008be02622d80e88a604401e8d7c27400501b8cb46980d71a200386ac0371a700f06b40530a1846c2820d209e83a427e0c1124806828a00401d80083583483a9802c6440de38f83982f234613d01484f20f22c90288b1405713b8d3c4ea36c24781e490e02d258019097011325d01dc98407326302d070401d,
0x464e3231890c6c01037d1a8090422c44904184f000a13b1be851400824900d08fc6801431ba00e00000371a700ec0040003a90d6c69e34501e050048413e1230e0803e2410ad09141b256203595580e245f013114c0880001240d6c69e23e01c890848c13b1be807c486105122836448215a2af0158aac071123885cac406b,
0x413e38700801b406206b0318e1c02e38200e970c26a5be09a027800e0a104881bc61c2b21910eec6323b618c028c61e0a519180000e058a2c792fc70c009085864820e191086865821219520b043084e16c00004386463120048e106d410719984346b220b1888cb06b0004004001c024213000800c66210f0018000e3c316,
0x40304af03f828000e09f1c380e409c35301700ec0044bf1c30ed86302b219101bc61c3bb18c8eac6240a318782946460003a90c8c88c0702c51558b1e55b0d68d7c00003d1af80dc69c35601b8d3807834c06b8d1001c4c203992e80ee4b808992c00c803b00105140083be18d8ed86303b418b8eb06260003a90c8c35a038,
0x401617708c01c46b847b1970c3c65851719c084c002413195843c00649819785e423232c1ac001c02458b0e3155c0ca06f187028c61e0a519186bc6481a719806a466a1a519506c46207871908000e3c32313d80206342470028e1c04a5bf00e92ec0783830318d3c1c606a00800d800006d01880f401e38700b8d0c01a5c3,
0x40f85b40600de409e4b100716041602b21910eb06260000d682840d627d1a20d7c012109041042c18410703a10a80fa42604e800021c3230860c9c00633e00801b467c06b1b9028000e1a2006027c6901ad1af86ac1e04bf1c315680cc58e0e38c78098526025084001420f132883436a5230e8882c6224471a90514008753,
0x423007107c05d411017305485c418a47c0310de00f85b4060050410c13b02209f46be4b100711480d23451a7051400875300f05e423217b18f9e1c6422b21910eb06260000d680dc2840a103589ec69e3881bf091c0cc45f013112008655b02704e870614119b00e000003b0010000ea41ad1a10d1869435201e0c7c06c386,
0x434a32a0d48cd434e3300d78c900001ac0d5068863e0110bd8c7c0001720b805e02e816e0bb0c3c00e0a5191828c61e000050027861c0100378c3800007003601a867e33f120855807a0f62a603308900600001d4806e2461a28e2802217305485c418a17b18f80002f016e0ba05d88fa38900284f41d213f06085b8022177,
0x471e0171590c880005c21c38e3803a2b21910000b7e3821c685985643220000e00b7a38c00a8ac86440002dd0dfc71628b1590c8800037c2dc8cd40322b21910000b6c37b19805945643220000de4b6832a03e0ac86440001bc16d464801c1590c880005b21bb8c800a427f19000004f827613c09d04f42721880030362310,
0x41803ac18980001425b42580e5c19c3ac1898000b6809f1cb019075831300012c013e31200b0eac62400005096cc72a07f1d58c480000a12578e502643ab189000013e5b32578c882d02b219100007285d11c98738564322000173c7243920120ac86440002e58e3872203d1590c880005c71c50e4051c2b219100007105c5,
0x476c31800012e813e3170fb0ed062e0002de027c73a1131da0c5c0004b804f8c580283b318b00001425bb1ce0104766316000028496e39b0bf0ecc62c00004f96ec96e31515d0ec062a0002dc027c7342b91d80c540004b404f8c500363af18a00001425b71cc828c75e31400002849663980be8ebc62800004f92ccb6e313,
0x40004c604f8c6c0843be18d80001425c62610e9026c3be18d8000b8c09f1d181cc77c31b000130813e31a15f8ef06340002e2027c7442be1de0c680004c004f8c640303bb18c80001425c31d08244776319000028497e3a009a8eec63200025f827cb863180128ed863000005096f897439f09a0ed86300002df027c73c077,
0x47582063c38c840002730b98eac5ce78719080000e02750b88ea840a78719080004e617118f0b0479031e0000284ba04cc1d4860079031e000174013e3a80bf8f2063c000266027c63a1fa1e30c740000a12e7132874e2c01e30c740004ca04f8c700683c218e00001425ca2630e9819e3c218e0000b9409f1d282d078431c,
0x4f0e32100001c04f61771db0ba4f0e32100009e42ee3b51069e1c64200013b85dc7681873c38c840002750bb8ecc41878719080004e61771d90ba0f0e32100001c04f21751d8882cf0e32100009dc2ea3b01051e1c64200013a85d475e2093c38c840002730ba8eb841078719080000e017313b8eb440e78719080004ea173,
0x44fa35f1bc0c90b683970500c3813e31225880380001ad1a20e0c0d632319a02946460000d181c08fe492186883cf7630d0000abc35a3210161e1c64200003809f42f23bc08c9e1c64200013d85e477620e3c38c840002790bc8ee831278719080004ee1791dc8620f0e32100009d42f23b807c9e1c64200013985e476e118,
0x422803b09680006842460a08ef861e17507685cc1ac17106a85bc12c0000bc05d88f63bd1960c3867400910b11e800c0701db001c024413195843c00651719c084c00271f073000068437613d85dc6683b60bb0e244f43100b780b44e612813c82bc4ee0db13a83682f21a003883e02ea0882430140b140632c0013c8f8062,
0x47020381b580dc65a3531a10d2c67245a076091c68e13c002851400813f1b8050c6e80000bb1d482f01ad09d00f00da27d0a00d3c6b63c0196145c670413195884c00210f001801c02400907d1c7c3fc1420028c386a414106184fc1a813d07e911801e1450021d4c22803b096800068413a01e8efc01e03c1bd111c186753,
0x46e017001c000069e3c001b81a88be09522903a82780050a280102863743a9845027e3701ad0dac00017601d05e035a13a01e01b44fa1401b48c3c2ea0220b980a82e20ab0b780ec916021241809c9240471c38e386fe38b1c70da4b863a12dd8e7014030e04f8c6cb2e055263814c0001760bc06b40da27d1ad0dac3c6357,
0x44ea3410b985142e21440b783488a608601d800848c37a3a9820028a07822b016800003c0a085d82f01ad03689f06f802d0b70e242ea088243015c8f837c1c10da014030e04f8c50b1602b25a86bc68a0601a781a469229a01b0cd88a608622688c48920a80a00da46a634201d84b407a3bf00005d86841780d684e80da27d,
0x40e20061c10e346ee3202df0e7cb663950500c3813e3172c580ac97603c00011e835a06c13e8d386f83701a18dd84f837c38f80a048c37a3a9820028a07822b016800013a01e05042ec1780d681b470203c25d0c5c69e06904f0c3806c0000508e840723092e10e384f43101c300844f221813b8ec04e63ae24500882e830f,
0x42f01ad03609f47823890ba80882de03b23e0188916112249016070e38e1c70e446f03240350cfcb863182e50e94b68396038801813c30e1bb8d841423a01878170b1c05e25f00b8a960681a90cd80760023a9820028a07822b016806e069229821869c37c23d8ef400014112385d82f01ad03609f40723421e00cfc0d6063,
0x40b400009d00f02821760bc06b47803890ba80882de03b23e018891611224901600d433f03880186ee3201c38e3871c3911bc0c90b663222e18c60b943a52da0e5813c30e0508e50b1c05e25f00b895c00d1a907846843c001c000006e0691a70df08a608601d800848c37a3a9820028a07822b01688f63bd00000f0282176,
0x40064af1ca001469613f042913c23a07100311ec77a37719016cc72a0a0187027c69071f01409186f475304005140f045602d06b478013b021912415000001e05042ec1780358e0443206a19f89e862007110989e44302771d809cc75c17418789d46821730a285c428816f06909f478206d1c089186f475304005140f0456,
0x448c37a3a9820028a07822b016800003c0a085d82f03c100000e417c0370300d1016027c18809cc64a17504405cc15217106289ec21027905789dc1b627506d11f00c45800278de06485b41cb92c411454d0568c440605191c2882c6220020040cb06b00090100c3c0b61aa18f868c6e403b001001c024213000904c65610f,
0x47280a0187027c69044706191681fc03b0011c7c0502461bd1d4c10014503c11580b40701a309dc7722751dc09cc76e2791dd00000781410bc86b070230f0ba80882e61450b885102de0d224580844fa33d0360cfc0d6381038801870e38e1bb8c80b863a12d98e5414030e04f8d2035a3c023d8ef427604322482a0e3e028,
0x462409e18702847801ac1c081c068c2791dd09dc7722751dc09cc76e00001e05042f23c200311ec1fe3771900d0c01a5b31ca92bc7280701a309dc7722751dc09cc76e2791dd00002f21ad0508f007205c61d20e2c2624c301f92382421a218f8d583c61ab02d80e000030e1af00dc25834207f91e800c37719016cc72a4af,
0x44ea3b313d8ed80e238128b8ce02ec3c10bc8f0868635e0868d64a3238510980044163111960d6000e012004808082632b087800ce3e0281230de8ea60800a281e08ac05a00000f028230e0d6827c65c35c23d8cb893032f1878cb0658358004885800000620914582f01770388e041f047c0a48de064834400716d072c4b0,
0x40dc1761e085e478400001e05048f41ad197802420e3330848cc821636e19302b0644097002002092405824701c80060300350cfc63406518802b40da3422ab01c4a980be1a90cd807000001b818071c3911c50e4069c03c1a20038b943a52e30e8c9743172580c488920a8229821807600213e0c404f23b51398ec84ee3b4,
0x46f475304005140f045602d05d87821791e1000007814123d0cb80100031a500146ea06c1be0d3c0d203619b0d4c05c4bf1d0028061c09f197114c10c03b00109f06202791da89cc7642771da09d476627b1db01c4702007009145c6702130008024040413195843c00671f01409186f43431af1d4c10014503c11580b430f,
0x47485be1cf931c0804c301f92ec0261a218f86ac1144b01cb96d464837903111f417031101801a867e00200401b467a0051a5828061c09f1a406b465e5191c2882c62232c1ac002404030f03704fc10a44f08e89f06202791da89cc7642771da09d476627b1db01c4702007009104c65610f001945c6702130009c7c050246,
0x461c09f1a4114c10c03b00109f06202791da89cc7642771da09d476627b1db01c4702007009104c65610f001945c6702130009c7c05054a02e09186f475304005140f045602d0c3816e1761e085e478447a19700000781410d60cbc6623260560c8812e31a05512480b048e03912180a038e1c88e287203821c6972874c5c6,
0x40e238113c8ed44ee3b413a8ecc4e63b20bb0f042f23c228b8ce08603452098cac426001087800c00e01238f80a048c37a01d8008ea60800a281e08ac05a22482a000003c0a08cc405634f03496280c60360000e0871a03903416f873e34305712ec02657f0f2868863e06a19f8ddc6401ab02d81b467a5b31ca92bc7280a0,
0x48900432a581a027438301c000028233101d8008ea601e1a1803495e3941a380d89663981a5808c96e39b1a980b897e3a000000f061e1ad05080d865c33601b81806a602e1a1803468835f25f8e8095e3940500c3813e3a82e88e4c72a1f00350cfc0da3370d60cbc9321aa196817c01032c18702dc8f432e13e0c404f63b6,
0x46c01232660ea4ba23931ca87c09321aa196817c01032c28b8ce08603452098cac68835f109800421e00300380480d433f03885004f831013c8ed44ee3b41398ec8e3e0e503681844f633413a8d042ec3bd1bb8c8068600d0bc8f00b663952578e502de0960b88354ea601e00000f08f630f0d6828465e37e12381708be026,
0x40784ba18b80000781ad04f891868200509d80e827a08322d01588900be2af8414a9a1571210e082823310a2801028637401c000007600201b8d3800003c3a90d1469e3571ad891827c337064890870455301c04fc70014119880e000003b00100dc69c00001e1d4868a34f1ad8d0848c34a19b0494ad01761230e2806c32e,
0x400c1790cf85dc0dc0001879d486f23431bb04fc0d827c23d0d7061e16f06085d404417101f05dc0dc1790d185cc05448b01091fc06447b030920c04e27d1bb000061e75238f0d0c6ec13f1a58df86f43860368d446a2241073912414e13e19b850466235601b930863435a02993186360371a71d4c03c34400712c062434e,
0x447e09922702148b6087232067807a0d1121840c00030f0d6952c27e0391c10cfc0d60500388e0490e3770bb0ef42ea0ed0b983582e20d5003804882632b087800ca2e338109800400071e1c18c680d817823d8d7468c0711ae89e47742771dc89d47702731db800035409f0bc8de871217504411f00c406a19f85bc182071,
0x42121951bf8e2c6ee3201c10e346f03241a2003862438421385b0b763152d98c88b7c39e2da0e58960312191017413c30e2af015814232e0d5840896c0231ab0d4c95c00d01b85d89981541a503886840681b00440ad2125196817c8603450040cb000e0122098cac21e00328b8ce042600138f80a048c35b1248068ea601e,
0x400271f01409186b624900d1d4c03c23f04c800061e1ad2a584fc6a23890ba847c2de02d23e018890c3660350cfc4f835c03880182ee06e23d8d742f237a0368d4470e38e2e18c6097c02e1a90138ab406618f074c63610d211889883c11c1bd8cc02140092db8c4c20e0d325900d882a0f41a301346203642a701c021a196,
0x41c6563033955c0ca3270ec8c6c21a31208610a845241e08e105c32410a004843444010910f841c3260710030ddc64041a0e811ec65e5b31ca8c5c08a0a0187154c6e209f1890d2c6a64b10070d5c0ec34503000d80000391c100f41a245b043913810a44905380ec0042430818020658007009104c65610f001945c670213,
0x4162173015122c04258f01891fc06458301c95fc142587019920c04e27d1bc0020658007009104c65610f001945c6702130008ddc6405b31ca8dec6605b71cc8dfc7165bb1ce0e1c71c5c31d0800061e1ad38f05d80e00a10368cf067806c19f924867606b1918e387223821c6972874c5be1cf931c0a64bb01e0d6c2e834f,
0x472834701b12cc73034b01192dc73600018786b4a960a103589f068a1731b3818089208301b0e0c07a3bf09e001428a0040001d4827c3421a30d2868a1400a104e86b80050a1846c2763670a0834827a0e90a28010ea601e00006b448e13e0bc0d180d627c0b78d4c64a27218805d404427904d05c407c27505d89ec20c277,
0x49603972da8c906f206223e8e2468600d2578e5069602325b8e6c2de3531230d6c49201a3a9807847e09909f8d442f23c01a380d89663980000c3c35a54b0bb02840d627c0ba0dc465c03703b00f410245b01d04e86b835601b93087485c71c80e2c0e4143185850428a48f0a59d4c03c23f04c84fc6a21791e00d0c01a4af,
0x490e11f23e82202e837101d800827e3510bc8f0068e0362598e6069602325b8e6c0720681a1803495e3940350cfc0da33c38f80a048c35b1248068ea601e11f826400030f0d6952c2ec07005089f06ce06a1ad014c06c32e2630e9807a08122f8098b9639109d0d7071e0580a18c2828214424982ac2e030f0b98d9c68800e,
0x40000371a70d386f83441af89f06ce06a19f81b46780390340d0c01a4af1ca00ec00471f01409186b624900d1d4c03c23f04c85dc0dc00018786b4a9647a03802846e200001e820406e34e09d0d7069c03c1a2003897439f2580e5c2822192df8e34b6a32413d0c407060501bc81884f23b10a18c304ee3b013a8ebc4e63ae,
0x4860345224820c89408422886688b22330368d1c2780050a18dd028233101e8de028a00412083c448a10409f8d4401032c003804882632b087800ca2e3381098004e3e0281230d6c49201a3a9807847e0990000c3c35a27d2a584e868a382002850c1f414107404f414a0000a2090048813e00484e807a3781df84ec10203c,
0x48f635d18d843483c146084002421a227085888884a29620e8a5464027018c09b420e0d31bb8c80ab82a02aa0a742f237a20a83d0b663221aa054870438d1a6035c6f03240d584086200ad25700349803192df0e789703162da0e589981541a3027ca980be1a101a013c30e1b00d240700000508cb806e06001d800865a05f,
0x400030f0d6952c0780a11a880186ee3200380dc48f632f2d98e5414030e04f8c4896200e1a28e0807a3780a280104820f1122841027e3510040cb000e0122098cac21e00328b8ce042600138f80a048c35b1248068ea601e11f826400030f0d689f4a9613a1a48e242ea11f0b780b48f80622430d980d433f03880182ee06e,
0x499831d2650c70b943a525d0c5cb683962580c4813c30e0508d4407a08123188d88a604409d0d2465a05f0040cb0a2e3382180d1482632b109800421e0030038048e3e0281230d6c47e09901d800849201a3a9807800030f0d689f4a963711de91e800c1770a000002f027a1bb01c46cc0061bb8c800e037123d8cbcb66395,
0x49683142580c4828a0040a18dbcea601e00006b448c09f18e0d8c0d433f0388d986220f420a034c20c00908688ac21611c08485186ee3202178a5c83e10d2d98c8865427818d01940da3442570034acc2a82ab01c468406813d85900700000bc8de8b3827f01b8d383561021b0048c6bc25f1c70e4469c03c1bc0c9068800e,
0x40da3700358d7c2ee06e1a28e288f632f01b0e0c07a3bf3a9807868e0362598e6069602325b8e6c2823be1a1803495e3940500c3813e31c1238170a963710bc8ef000030f0d689f40e013a18a001428219c09f852027a23009d810c8b21e222885bc89a29b22483d86a81521a6035c6901af1a200380783412600c64970316,
0x461e1ad13e8c586cc1791e001c062c27b08315fc20e3771900d0c01a5b31ca92bc7280a0187027c63824702e152c6e200018786b44fa3141be01b46d635b0350d3c0d217703700d865c47b19780f401e45f013114c08844705b04e86281791de0d0c01a4af1ca028061c09f18e091c0b854b1b8800061e1ad13e81c062c33f,
0x4a2e3382098cac2ea2410b986902e223b0b78400426001087800c00e0122468acc90a1e92408ab08fa0f838f80a071038f1c00e306f83351bc0c9048c31c2e20e88b7839d2dc0e68b6839604f0c3814231400006b40e21781978ef42ee33423d00184f43661bb8c8068600d2d98e5495e39400006b40e21780508c50628000,
0x41ee06c19f91f471206b02785bc69e1751d816041b617719780004f80700bc0de44ee32518785bc6d81711d505d475e1731d605dc65e00013e01c02f027518f0c942ea3ae0b98eac2e231e00001c02ec27319a0c404f63b613c8ed44ee3b413a8ecc4e63b200009f00e01771978cbc2f218c00006b44f807118a0e042ec30f,
0x447e099109800421e003003804806e34e2a50170e3e0281ca0e4c69c03c1bc0c9068800e1230c70ba03a825d0c5cb683962580c480760023a980784e63340bb8cbc4ea31e0388c504fa3160000c3c35a17804f8d0471247c07b85bc6f206c19f81ac09e1751d8960415e1771978de06485b41cb00004f80700bc027c4f2335,
0x418210706985b861e41507a05d411017305485c418a31008411f00c458002785140081431b7843c00671f0730000ea427c0bb05e048c14013d81ac01237919102042743bf01e00000720681a1803495e3222d90c806ec0a10360cfc0d61f12ce8590afc10613d0c404f233513b8c9465a05f0040cb0a2e3382180d1482632b,
0x49603972da8c906f23221b0048c9983a92e88e4c72a1f12ce859065a05f0040cb00d433f28b8ce08603452098cac0da33c109800421e0030038048e3e0e63a980782823be1a1803495e3941238170a963670bb8cbc0e231413e8c5814030e04f8d0400030f0d685e04f6344004843460a10908d042c28613a00284f41d213f,
0x4b020af13c0c404ee3251bc0c90b68397258803868a38a01b0cb807a32213d8d1048e05c1c38e386a602e1a18034a963672e18e8497e3a02578e5014030e04f8d044ea31e3a980784e63340bb8cbc0e231413e8c5800030f0d685e067819b22b0a7c2743bf0000d086a403d19106748ca1e409d0efc07832e01b8e2868800e,
0x44ee34119f81ac6e406d050868863e37719006ac0b65b31ca92bc7280a0187027c69057e0831c7c1cc1ad18b000061e0700bb09ec67834613c8ee84ee3b913a8ee000007013905e465c32e0000c3c35a3161a309e47742771dc89d477017819e09cc66817719781c462827d18b000061e1ad1970cfc0da031035813cb1c09a,
0x40da0310d10c7c70e38e0d5816cb863a12578e5014030e04f8cd4b1c09a13c0c404ee34113d8cf04ea31e0bc8cb84e63340bb8cbc35a3160000c3c0e027c186816c95e3940d50c7c14030e0d18c3413e39623f00f8b6a3240b80c3c6f23250b78d3c2e63ad2498d0c2ea3b00d68c582f232e1398cd02ee32f0000c3c0e027c,
0x435605b2578e5014030e04f8d0435a3160bc8ef00760020a28010ea60b513e0c3400030f03805d865a08709f0cb48b4076000051028435b1a78d5c06e34418f86ac1a01a30099c786904ba18b800035809f1a08cfc0d637203680c434431f1c38e3835605b2e18e8495e3940d68c5800030f03805d8b1e0a119e0cfc0d6372,
0x448e02800301202dc30f38f0cf42863740a08cc42ea0220b980a86960460b880f868e05401e8c88916021241809cb0e03323f80c8b060391a18d880d833f0358dc86a605e2c78cf0b663951bd8cc0b6e3991bf8e2cb7639c1c38e38b863a11c10e34b7c39f25d804c7143902e30e9098603f1c70e44b943a6263810034431f,
0x46405b31ca8dec6605b71cc8dfc7165bb1ce0e1c71c5c31d08e0871a5be1cf92ec02638a1c817187484c301f8e387225ca1d3131c0801a218f86ac0b64af1ca028061c09f1a086b462c00018781c067612e224010c07000009d0e0c06e3441a28cd86ac0751a700ac6b433b2c90288b1405718905a892603b24781e490e02d,
0x4326583098041801247e06304344543121c210ac3b210b08e042428c35a02a8c8812e34e0158c9815835603a8d0c15c41f086965817e48e03916280c649202c16480fc57f0f2802065806a19f945c6704131958c686ba06d030884c00210f001801c02447a0371c7c1ca176196851400803b00105e477875305a89f061a377,
0x434a58a09491e800c37719016cc72a4870bd01c06763821c696f873e4bb009868863e1ab02d92bc7280a0187027c6821ad18b000061e27d1a78c3466c24702e0d1025c54b034112008603800004e87060371a2050c6e814119880f464435302f0d2c08c58f089161c1c848a077120811231e0e98c583a034702a108c44a41b,
0x400c07019d8ddc6405b31ca828061c09f1a086b462c17719105046621431ba1d4c16a00018789f40780391960d742f23bb18d84804f414038f839490e17a1c10e34b7c39f25d804c34431f0d5816c95e39403681848f40060380cec6ee3202d98e5414030e04f8d0435a3160000c3c2ee3220900c6838c1761de89e86cc179,
0x41d613d075114c2e034a11e120855a37f1c596ec73835212012285643871c7170c7421450021c7c0502461940d081fe35b091124c2f638e1c8972874c4c70200d5c24248f0988e287205c61d2130c07e3460a511f82f237b19816dc73234f1868d7c2984970be0e487245ce1d3932c2a61a218f86ac0b64af1ca05e077a47a,
0x42f237b19816dc73234f1868d7c2984970be0e487245ce1d3932c2a61a218f86ac0b64af1ca0d081fe1781de91e800c07019d8ddc6405b31ca828061c09f1a086b462c177191000061e27d01e0c9864c20a1948cac38231e1378c5837a3120ac959c2ea55a14f15483ba54e0b6915c33644f0cc912c1880051a584e800a13f,
0x400671f191000021e326024001c62c00038f8c881c230f186800000e31619309f031803d0a105e077a17719111e800c07019d8ddc6405b31ca828061c09f1a086b462c0001878c3400003919600ec0040371a6891865075305a8d6c2444930bd8e387225ca1d3131c080357090923c26238a1c817187484c301f8d1829447e,
0x46b200919c1c7c64420b19e000021a3111889c7c64432c19d800041633c1ac001c62c00919c000065833b1a90c3c61a145196800088e32c0100c3c61a413196000001233800d1d4c6520001248cd8008753194800028a32d0011d4c65200001d8cac65610f193000082632c0059c7c6440003a98ca400271f1910000426328,
0x46ee36123d8ce868635e2c580ace3e3221878c34ea632900009f407834e18d028468c3770ba80882e602a0b880f890c057245808490602723f80c87043680360df02f23bc03880186ee3612c580ac6f63302db8e646fe38b2dd8e7070e38e2e18e8461e30d00009f48f434e18d028435a3451c2884c65020b19e0000a32344,
0x497e3a00500c3813e34509d00144861bf12086f827e0eb09e83a8aae17122985c028233111f8d002863740048ce000e3163a98ca421a3110878c98e3e3221248cd828a32d00009f40780391a70c5c0781ac1a412e862e71f191000069c09f1a28c7c35607b0d1804c97439f2df8e347060630350cfc0da33d0d68d140e2006,
0x416631101816041600020040d1466e0051a581a867e0710030ddc6c247b19d0d0c6bc06d19e882c678213194043462271f19100246705191a2001c62c7531948c3c61a00013e80f069e0a10d609186363571ad84f868c0080028d2c0060b30d680b883e06c1a9013820c0092ad02e821211a085850c48801f1238490634346,
0x40141761b9130c07e20d1ad068863e211037841c0d81ab045148811e41e0598c4406020b19e084c65010d1889c7c64400919c1464688000038028435806b18d92c40063371c80e2c0e45c61d2123c12e1761b9130c07e32304f068863e52b04686ac11420e00512c072e20d1ad16d4648211037841c0d8379027948811e41e,
0x4abc2712ad02e848801f12186fc4821be11f8d0069c31701c00006fe38b2dd8e7070e38e2e18e840d433f03880186ee36123d8ce868635e0368cf441633c1098ca021a31138f8c880123380038c58ea632901d8cac4923361878c3400027d01e00d81421ac1230c6caac34904b92380e432304f0e2872052b046971874820e,
0x403e2430c209041ce23f1a0092466c753194800007824612204fc68c00a108812841e08c2938130a3e08e18f83b862e0891068d682ec3720838dcc34431f0d58d5498635600200200063372580e5cb6a3241bc813c9060e42c082c0b0c0461a28d40694380224829c27c3462458448b1c05e1ad0a946ac2a21a90138ac4273,
0x46c610b0248de06481aa18f883801420d1ad16d072e1a30a888440de10703612c466e522047907816631101800080100051a584fc68c24506c955869206a19f81c400c3771b091ec6743431af01b467a10d188843c64c71f191002467020b19e084c6505191a2001c62c7531948c3c61a00013e80f006c0a10d6091863634d,
0x4678213194002467000718b146468800003805e01421ac0358c6869e0501c10e3490e0aa2df0e7c2ec37225d804c00007005081ac6341a31a48ddc2ea0880b982a42e20c524301408f80621c10e346f03242df0e7cb6839725d81ec96208a00005e014206b18d0c403563460458c9c0fa4c61d310ac1045cb1c8842001238f,
0x46c610b0248de064820e00508346b45b41cb88440de10703612c466e522047907816631101800080100051a3043462210f1931c7c64400919c082c678213194146468800718b00000e00a10d601ac6361ab1a48d549863561058cf042632800002843581ab0028d186aa4c31ab00100100030180c4068c1aa18f868c69220b,
0x414c108004841c6e610b1b7001001000319b85d86e44b00a8868863e1ab1a4891869a31a1a781a867e06d19e85e47780710030ddc6c247b19d0d0c6bc0380000dec6605b71cc843462210f193002467000718b1c7c64403b1958c3c61a75319480004fa03c01b02843583460458c9c0fa4c61d310ac1045cb1c8842001238f,
0x473014119888fc6800710030ddc6c247b19d0d0c6bc34e18b80e000020b19e084c65010d1889c7c64400919c001c62c24919b1d4c65203b1958c3c61a00013e80f006c0a11a8002841a0c7107823042204a28d832ca3e08e293813041633c1098ca000031e18b0c4800a34d02a0d1809a58309815380e047e0630c48178416,
0x40fc5c61d2164c0ea4c301b8d5c0ac55f02e8c8c13c52b046883801420d1ad08440de10703601a867e522047907816606d1bf80080100051a68c680ca3130380c5c08a556038891803e24505d116c0744530220904190243064956c09c13a1c18c7c70c54f026954c0703530170d1c06c34b01186b068c4bf1d012dc7364b3,
0x46c649202c12380e448602811f00c410b1b7082c678213194043462210f1930c3c61a00003805e06f23831c58e3c00a06b1a88d8c0d433f18880c00da37f03880186ee36123d8ce868635e1230c703583481bc0c90b683961c70e44b943a504f0c3814235028c8d10e3e3221878c34ea632900009f40780360018d1872038b,
0x46365c61d193086345be1cf16d072c09e18702846a034e18b80e0000141198850c6e81791de01c400c3771b091ec6743431af043462271f191002467020b19e084c65014519680ec65600718b0c3c61a75319480004fa03c01b0d486663260560c8812e10600485d861e31a1bb842466416f01685d411017305485c418a310,
0x468a3171ad041c66620c0050c980ce32202e8c680ca211025083c11856203595780ac556038949c09851f047117c04c45b01d114c08831f0330c5c08a13a002956c09c55301c04fc70013d1a38d4c68434b19c81b067e06b1a880100100031a30e3872235a0298e2872035601b8e0871a37819209186381ac1a4172874a4c6,
0x404c45e03504e86d235a1b585dc6ea0a0187027c67a1ac19c85046621791de01c400c3771b091ec6743431af00d86a403b1958c3c61a75319480004fa03c00281b468434e1a2003869c3452580c48ea632900000dc35a09f19e8c3814233d04f8d04e3e32200009f407806d0d60ce415a54c0660918714753194800006e310,
0x407806c1a101f8b260751c50e406ae0762e30e908b60872618d5827c34b0500c3813e3410d68d180d433f0368d080e20061bb8d848f633a1a18d7806c3523a98ca461e30d00009f40780051a38d7c14030e1a28d3813e33d1a70df006c3520350cfc0e20061bb8d848f633a1a18d78ea63291878c3400027d01e01b035a346,
0x47780710030ddc6c247b19d0d0c6bc14119880ec65671f191002467000718b0c3c61a75319480004fa03c1a30cdc63434f2580e5c14030e2da8c9013e3411bc813c35a3460350cfc2f23bc03880186ee36123d8ce868635e2c082c068a31701b0d48622030001002000a3470048ce000e31628c8d1061e30d3a98ca400027d,
0x471c3911c50e4070438d1bc0c902f237a0388d80b943a52e30e8cb7c39e2da0e5813c30e0d586b01423941878c3400006c2578d080600020040c406c60051a8801c62c00919c14646880000bc0de470606b1c581c071e33901311780d413a1b48d686d61771a5028061c09f19e86b067206c1a100080100051a380d86a4179,
0x468e30f1869d4c65200003606b064e1721a700ac8a40eb2c5018c27c34b1c10e340080082df0e7c00633725d804c9601510d10c7c35634918d0d3c0d433f0bc8ef00e23271bb8c80b663950500c3813e3410d6803495e3420368dd868400f01e0d18ea63290048ce000e3161878c34e3e3222238cb000027d1a38ce40d433f,
0x411431101800080100051a68c7c1e031703d0c4c20206a19f89d463c17919709cc66817719781c46281ac19392cc7304b71cd92fc74027d1a3946468800919c001c62c000036028435631f1a48c6869e1aa18f85e465c1a31b909cc66817719781a867e07100311ec6743430700ddc6405b31ca828061c2b01ab827c68227d,
0x495e3421a200383583272580e5cb6a3241bc8cdc6220300868c4421e32628c8d1088e32c3a98ca407632b13e8d1c00006c050800c4ee33a18809ec210279057960009e27719281a867e27518f05e465c27319a05dc65e07118a06b064e27d1a380000d83101bc8cdc62027b08409e415e58002789dc64a37819216d072e4b1,
0x40062791a08cf864c0671910174ac406b2af01586b40531ab00dc98c3a62610e90b963912e38e4071e0581c581f89263432c983740d433f0bc8cb84e63340bb8cbc0e231422d80e848c37e22f80980700001a980b897e3a0224010c27435c1a5808c96e39b09f8d9006e3170a08cc468e0362598e6028637401e803c68600d,
0x466817719781c46282461bf117c04c0380000d4c05c4bf1d0112008613a1ae0d2c0464b71cd84fc6c803718b850466234701b12cc7301431ba00f401e34300692bc68434400706b064e4b01cb96d464837919b8c4406010d188843c64c71f191002467020b19e084c6505191a2111c65875319480ec65627d1a380000d80a1,
0x40b01701878e387221730a5972874c48e039131c0a638a1c80d6c0d65c61d2158c0ce4c301b8c9c0fa35702b10ac10455f02e842001232304f042c09252b046883801420d1ad08440de107036148811e41e0598c680ca5560388d380784ba1cf96fc71a38303185d476258b079114c08845b01d05bc6a606a19f85e465c273,
0x40700001a980b897e3a0224010c27435c1a5808c96e39b09f8d9006e3170a08cc468e0362598e6028637401e803c68600d2578d0868800e2580e5cb6a3241bc8cdc62203013d0c404ee33a13a8c782f232e1398cd02ee32f0388c5035832713c8d044fa34728c8d1088e32c3a98ca407632b00001b01420031930d0c156492,
0x46f233718880c00d433f0a08cc428637401e803c68600d2578d084ea31e0bc8cb84e63340bb8cbc0e23141a380d89663981a5808c96e39b1a980b835832725f8e8021a3110878c984fa3473a98ca407632b28c8d1088e32c00001b01420031a30e98b96391263814c71e0bf1ad81acb2e15e2b1819c0d433f1230df88be026,
0x40e23141a5808c35832725b8e6c0080080018d1807632b1058cf04263280048ce000e31613e8d1c88e32c00001b014227b1238c8866e3a42e38e409860371c581f86ae0562c98378abe05d1918cf864c34313d0c404f234113b8ce848c37e22f80988b603a224010c07000009d0d7027e36401b8c5c68800e2580e5cb6a324,
0x46841ac193842c6dc31a1c380100100031a30c8866e10d188843c64c20b19e084c65030f186802467000718b1c7c6444471961d4c65227d1a380000d80a113d917848e03719d000007203801b84bcaa40451ab00dc62c08e2610e90a3c08c2e38e4041c3651c581f8a560bd2c98378abe05d01e803c68600d2578d080d433f,
0x401a4af1a10d1c06c4b31cc0d2c0464b71cd8d4c05c1ac19392fc740004004000c68c75319480ec65600919c001c62c44719600000d80a113d917848e332004841c6661091990c982bc31018b965817e3441918e387223821c6972874c5be1cf931c0a64bb01e0d6c0d434f1c401a867e07118a050c6e803d0078d0c01a4af,
0x46801431ba00f401e34300692bc68434701b12cc73034b01192dc73635301706b064e4bf1d01d4c65203b195911c65827d1a380000d80a113d891866c01f12282e84860c91208320ab604e2a980e0a9e04d1248cd800023e1a30d286a424601c8ccc69a3170228c4c0e055301c153c09a31f1c300e000003719d00f401e343,
0x412a13b0130c6870e45e1990c8866e24619b01a867e07118a05046621431ba00f401e34300692bc68434701b12cc73034b01186b064e4b71cd80100100031a3051465a753194802467071f191001c62c44719609f468e00003602844f63231c696f873e38319192ec0783451c50d3c71003600000e466606a19f81c462823f,
0x4740004004000c68c2461a605dc65e07118a06ac63e2af19086b064e27b1919d4c65203b1959c7c64427d1a3802467000718b111c658000036028406c33305789e062058002789dc64a06a19f89d463c17919709cc66817719781c46281ac19389f468e00003609e86f23320ef91481d634f1c404f800a0361c1955824813d,
0x4b6a3241bc8cc84f63231a5808c68e03625b8e6c9663980350cfc2823310a18dd007a00f1a1803495e34213a8c782f232e1398cd02ee32f0388c5035832713e8d1cea63292238cb000006c0508c7c69a3170228c4c0e055301c153c09a31f1c300e000003d0078d0c01a4af1a10d1c06c4b31cc0d2c0464b71cd8d4c05c4bf,
0x468e0000360c7c67238e1c88e287203821c68de06485ca1d297187465be1cf16d072c09e187028463e17919709cc66817719781a867e27d1a380000d807019081f8b260dd1c50e404ec3102e30e904f20f226180dcb140631ab81d870438d22d80e8b7c39f09d0d7097603c09f829c69e34e224018006c3331a20038960397,
0x464405d18d0194ac406b2af0158aac07118b811462607022f80988b603a2298110aa60382a7813427435c01c00002863740a08cc427e38001e803c48c31c1a70d1406e33d1a200389603121ab00dc98431a1ad014c3583482630c6c01233838f8c88ea632901d8cac88e32c000027c6943461a10c5064207118a06b064e27d,
0x4e3e3221058cf04263280868c4421e3260038c58a323440a28cb40d831f01d8cac61e30d3a98ca44fa347000027c694319002850c4721410ce04ec08613f07584f41d44650f211643c444907b114c2e434e1a28d1001c4b01890d502a44c018c8d802461ac1a4133063a1451968cb067671f191000013e03d18d0df464c067,
0x400603018802b4a980be224820c27800509d831089416d2a785646260ca2c180e46f63302db8c4c62e04525900d8aa60381a30c5027e3801230c7068800e2580c484f431013c8cd44ea31e13b8c946f03242da0e582f232e0388d804e636d1c70e44b943a50a08cc42863741a18d7807000001b8cf435834801e8c68012338,
0x44ea31e0bc8cb84e636d0b78de42ee32f1c70e446f03241a2003806e33d1230c700e23600d60d20b943a52da0e589603120360c7c0123380038c58a323443a98ca44fa3470a28cb407632b1878c34e3e322000027c62838718d85ac6440bd29181bca54365108002841e08c20f81b041a0c728f823820c36a28d832c008008,
0x4b6c33025900d86f40391a30134b040ca2a701c062434d18f8198ab604e1a980b897e3182e10e3870c021002002091402200180c02e830f1880d902e230809f001427a14709d866489c1dd2a986f42e602a18b83709060272c380cc6fe38b2dd8c5496c0231a50c640700000a18dd028233101e8c684f431013b8c944f2335,
0x46ee31a00011ec63238e2e18c6400038718a8e2cb763150000dfc6263302db8c4c00037b18d8c80b663120000ddc6343a10500c340005c318c8e8014030d00012fc63039c0500c340005bb18a8e6c14030d00012dc6283990500c340005b71898e5414030d00016cc6243940500c340004af1870c3813e314000028061a313,
0x46420b12c38c6c00027718e02ecb0631d00009d463403e23f8c7000017118c80186ee31a23d8c6400007118a80c40d831f1c38c5400058f19000840d831f1c38c5400048b189809c0d831f1bf8c4c00048318f00cc0d831f1bf8c4c00058718d80e40d831f1bd8c6c00058318e80c80d831f1bd8c6c00047f18e01840d831f,
0x46260ca2c18c744f43150000c4c61e30f0bb8c882e23190b98c842ea31e0bc8c9000016e1880c404fa34713c8c4c4ea31a13b8c704e632300009e862a32e0388c544e632300005e46483340388c542ee32200009cc64632f13e8d1c0e231500005dc64409a2c78c80000279189808891631300005d463c02a2418c78000173,
0x42f23243a98ca42dc310000050c6420d213e8d1c2f23243a98ca42dc31000005046400e913e8d1c2f23243a98ca42dc31000004f463c0c113e8d1c2f23243a98ca42dc31000004fc63a03b0b70c4000049318e01e42dc310000123c6361000b70c4000047c18d071cb1e32013d0c5400031f18c8370b0e31b13d0c54000317,
0x464003028c8d100043190000c4463c02609d0c4c00045f18e80e8274313000116c63404309d0c4c0004481878ca86f030f00016d062c0080038c580123380028c8800000218c801428a32d0a08c8027e31d0a18c8427a31e00004e86261780360c7c8f831a0000de061e34d1898c3c62e31318f8c64000005191046c4fa347,
0x464c27a18a81b063e49318e123c6360a018689f468e75319496d062c45f18e916c63431118f000006e30f1bf0d4c05c34b01186b06a84c21d2171c72038b051164c1bc3231bd891c42e448187917c63a75319492fc6304b718a028061a48f18d81b063e27a18a84e8626143190800863216e18805e464827d1a38000078039,
0x8d88b663123a98ca40d831f1a10c3c35a30d0000c3801a4af1870d0861e0000d68c3401e44719600f061a0001a10c3c00003919000ec656037187800007830d19f0c982bc32206f165808e5920510e3872238a1c8172874c5c61d2131c0a64c301b86b06ae2b11440d6c0d435703b0d1462e00218c843462210f]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 5 2) (rowVec 5 3) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 1) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 6 4) (rowVec 6 5) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 1], Gate.mk GateOp.or [4, 5], Gate.mk GateOp.and [3, 7], Gate.mk GateOp.or [2, 8], Gate.mk GateOp.and [4, 5], Gate.mk GateOp.or [9, 10], Gate.mk GateOp.and [6, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_78398__k7

theorem PEqualNP.Outside.V_meta_78398__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961075331784928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961075331784928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78398__k7.upper, PEqualNP.Outside.V_meta_78398__k7.lower_0⟩
