import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_71551__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (12144132319891988480 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (3938511040 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (63720 : ℕ).testBit (tableIndex x)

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
0x400000000000003a6082000095000000000000004a600009c094800000000000001740000e900000000000000000000000000000000025100002780000000ba02e43a20000e801182e617200003680d803e01a80004a01cf080893c49c24d12605c40b224b12504dc26c0d90e7003804a021008000800c003005000401200d,
0x410a00000000002f20000000000000000000000000000000000004b800012d87683b203f00000000000db08282102f000000009682ee0a308204ec0001d8000020c20613a08100004b200012c095c0f213900000000001d70eb000008e00012b05d81440a1050027c0002550ea87502ea00000000000000000000000000000,
0x404e0a805380004c826308404f8000000083800000000000005f427a000131000014c0000be018c2f6088043821814a0a400009840001de0ee87703b600000000000000000000000000000000098000000000000004be00000009781b805a000000000017a12e8000000000000000020c00005d800000000000004f0000000,
0x400026e00009b400010b13600000000001358000302000085000021200000009a8000180000038000026906f800000000000007804d00000000000000000000000000000000000000000000ef80004ce0bd0a0800000003900005fc00026606f01901ba02c000000000026504485f800004f00000000000a90a004fc178036,
0x44e010e00b061c1ce049024061830a000000039804c0e50720790000000086800000000007180a03c60e200000000000000a200000000bf017038417c1e20a1822830818300007840000aa000000000000000000000000000000000000000000000000026f0000000000000000000000000000000000001820000000218142,
0x40001e901107a03ce0000000000000000000000000006d1390628000000138800000000000003a43cc000000000031200000000000000000000000000000000000000000000000003ca0000c4007000007b000000000005c000044000008e02800000f4000000016c000000000043c0220c00a303a011a145046022c0000ab,
0x43da00000003b029227b00000003d827a075800000027900000004f02770c686303161eb00003a80001480f500004ec000000000000000000000000000000000000000000000000000000000000000000000000000000275000000000000000000cc0001110000000000000000051c00027405600004e60000000000000000,
0x42262891440a1c3e0286000052c00000000000000000000000a143de2841418a0800028114009fc4fc0000000000000000000000000000000000000000000c8000000027d0000000000000060800000000000004480000000000000000000000000000000000000000000000c7800000027c00006380001ee0000000294065,
0x40000000000000000000000000000014f0000000322000000000000000014a00000000000578000000000149800000014e0000000000000000000000000014900000000000000000000000000000000000000003b829a2911480a3c0001f308a02b851c0c30f900000dc28d000053051800000007c41da0ad0610a2c514000,
0x400000014f02400001940c980000000f00000a740e029c063014400004a00000000de1fb0478000000066000000000029b06280003240c40a8800000000008a8a683f400000000001de00000002c00001f9000000000000003e00002a01f800000003ee1f60fa87d00002990000a6052e29614a80000000000000000000000,
0x4000000000066c3341990cc0000000000000000000000000000000000000000000000000000000000000000004580002a0000000032e29f0000000400000000000000000000000003fe0000cb00003fc000000000000015400007f400003a0ca854c2a40000fe0000000000000000000000000000000000000000000000000,
0x45580180000aac0000000000aa80002a90000aa002800015380000000001530a940000000098678418000000000000020b000000000011b00380004140000ce88244102a4103800006219c1030000000000000000040a00000000ec40820300000000000000000000546000020031c40420108d0a882aa11908c045c0002a1,
0x400000015880000000000000000000000000000000002f00000000000000000000000000000000012200000000000000000000000000000033868041a0000000000560000000000000002915780000000000000ab8000000000000033e00000000000000001568000000000000000000000000000000000000000000000000,
0x434a0f10d20ae457021200008440001a30ac8adc23e11e0d101cc0980000000ad816404b039084000005d15a85601922b4159832041e11d0ab80000002b2107068400000000002c4000000000000004607100e800000000008e01f40000000ab00000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000034c00000000000000cc160000000000015f8000000000000000057c000000032c242000000000000000015e80002400ca000000000021300000000000000000000000000000000000000000000000000000000af057600015d0000000000,
0x400000000000000002c900000002bc2c810d80002ba04d10d00000001ac16385704320b304a0000248000000024c2461ab163086035400000006a442e15b00003cc19c00010b00000001a80490b14588215000000000000010a01f82b40000000b0c0642c20d3800000000016083c8000000000000019a0000910000000000,
0x45a60521690000000000000049843a00000000000000000000000000000000000000000000000000002d100000000002d0000000024a000000000059e095167000000000000008700002cd1660000000000000058019e15f0000000000000000000059607f0d7000000000000000000002ca0d680000000000000000000000,
0x400000000008985ba00000008940000000000000000000000000000022416e000025200016d80000ea03c07b0b680000d3000088c00005f02108885b200000001040e812816c06c00a60d2000034400012700002d00321af16b800000009607a88845ac163110000000000003403d05aa0000b103400bc2d410f858443c000,
0x40c001a07c00000000000220b940000430120b900000000d9800000000017183dc5c40000000000000000000000000000000000005c200000000000000000000000000000000000025800000000002560d4095000000000000008a400022817006c8000000000059012e22700000005be0000000b780a80690d88000000000,
0x40000000000b9800000002b86d40ec00000000002ca00000008ac36822a00000000000000000000000000000000000012e00000000ac000000000008a01f0350000000061000000000003001e800010000000000b403c055000000005400000000dc000000000004802e00004c000000004e00d83e400000000004b4000000,
0x400000000000005e62f200000000002f11780bbc0000000000bb85da00000000005d822e1758ba85d22e80b4000000000000000000001671168000000000000000000000000000000000000000b9c000000000000000000000000000c4000000000016a0770b3000000022c00000000000d606a800036e00000006d8070099,
0x400000017f802c00801511808bc01e2fe0000bf40000000000000000000000000000000017e000000000000000005f600000000000000000000be800000000000005f2000000000000000017c000000000000000005ee0000000000000000000000000000000000005ec00000000000000000000bd400000000000000002f4,
0x426216c0e388ec38c1c504088e81f60d811c88e000000000000000000000e20c3c61c30d11b870c3842360e0870037e1300b586f81ae00000000000000000b508d44682330de86f03762320dd0160618169185803061406b0000c243720fa0dc08c461012f0158c1c60c30500000006083031810c04000000180008000a008,
0x41fc0b703c02d8136000000000000000000000000003241918c88482240000000047e1ca0b68c8447c0fd0000000000000000000000000001a08f464031f18f0c7463800007e000000031b18d0000000000000000000031918c0c5c00031618a8000628000000000000000000000000001c911e0c4c62431118802682641c8,
0x400000000000000001350000000000000000000000000000000000000000000000000000000000000000012304d0000000000000000000000000000000000000000000000000000000000000000001fe0000000000000000000000065632a0e60ca40003281228c9c488000193000064a09d099890c1381cb12100000000b8,
0x40000000000000000000000000000010000000000000000000000000000196800065800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x42e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a24812380000000000000000000000197000000000000000000000000000000000000000000000000000000000000000b785b80000000000000000000000000000000000000000000000000000000000,
0x449232f]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x46600001d68cd445a62819800007563341831eec65e00015a8ccc60a7bb19780003623321821eec65e0000518cc45fa7bb1978000c5033017418885ce30e03818945d20060070d085826271751c7805403a17f0dd85a66291169d4825c06e17f8ea85c8786183828860661b17598745da61f17798845e062b1790000f7632f,
0x40007871538cc05f8628198000079034117d98a06600001e20d005f4628198000078433f17c98a06600001e00cf85f0628198000077e33d17b98a06600001de8cf05ec628198000077633b17a98a06600001db0ce85e8628198000076833917998a06600001d98ce05e2628198000076033717718a06600001d78cd85d8628,
0x462e1a718a96f45485b610206bc2d01ad00586ac0d471e0151d4825c2a719806c46643ab19a028c6623b419c8ebc66c7bb1978000f0e2a91a1010c95e182052002434400f04f811014205f0d48c5834e3140d28c4cb7e2a82da0a8835e1680d6802c35606a38f00a8ea412e1d58cd01463310d88cc876c33a1d68cd4f7632f,
0x47563340518cc477633b1d80cdc56a3330001e1c68800f0d3822434a0b50d1826895c043052002414202c04f80443523182dd0828b722070d785a035a00b0d581a8e3c02a3a904b854e3301548d083623321d58cd01463311d98ce07603373dd8cbc0007871558d0c01e1a50c1868c1344ae021829001209f017828409a1a9,
0x454e31b0d70c8056a3333dd8cbcf0e3440000ac868a3023c38d1000027f1a18c04f0e34400005ec6843003c38d1000006f198003c3521420d381dc34a0b50d1826895c043052002414222a04f8044b842ac2dc88205581cd1558d0c5523421538cc055e3090d581a856230a0d6802ce3c02a1598c2c35e1683a904b8362332,
0x461e311002082c6900201088a0041e27f10689f841627d0000848a6834700689f439027b11d89cc3e62750fa09dc3ea2790fb09fc6867871a200000e057f0bc8d1839027c00685e000227b0dc05dc1f27871a209fc68617b1a100000e016e0b805c82e827213a09d84f071f199873456223c1578c7c55a31e1558c7455231c,
0x42d81090e4906c56c008006000c23610d11a145c31600700a043c00600038f0c3c62e004105083041e34a00104242001070b6105c566008006000c23610d119842c3765170c5001c02810f0018000e3c30f189801041420d1a48834828058004003020c002001846c21a23208586e82121b928b87a800e014087800c00071e,
0x4a6834719682a463c1df18b05f462413d18804f061c0870bb00042f2346109802821e0030038050e3e33313c87d84ee1f513a87d04e61f30ba82182e60850b882902de0a324c8b8491422424106bc8fc16223e0584afc2d223d01440d40000368b882f63420378cc00003770380de46f637f1c38e50b3a34b001042c08a107,
0x48320d9086000820e16c084872421623e03882706fa0aa25a80a470c0e825f059014803310589dca3227810683a8a361eb1078190a3e1490378cc0f7632f1590d1477633b1d80cdc0001af08708442ee0091a3000821a1d108385b02121c908588f8846212004003000611b28b86304200201078d2841a3491058d2000a0cc,
0x40d605124002988f60a30378cc00003770380df02de34e00689f439027b11d89fc6867871a200000e027213a09d84f01791a6800821613608484d420e0d8209007021a1690020030012346001846c61c087003805021e00328b86300001af38f08448f61771a600000d622403684989161df24004f863e21218a01288441d1,
0x478033e1da0ce47603371e40d0477633b1d98ce075e3361d68cd42f634200006bc6ee71e1088d4800006d11401ac0a249008511ec10c06f19800006ee0701c605d46a200003688880d605124203708f60850378cc00003770380e002e635000001b424c06b028920014e47b05201bc6600001bb81c06f81711a780000da126,
0x48f634c0048d18a5827c0bb00042f234d139865c4ea19813b86644f219a2ce8d2c6f00e225804b06f40e5259025c6fc10e25b01fc70c0e825f059072a0e9266859c2de34e0b88d3c6fa0aa25a80a42e63501c0843c9720690ba8d440e209c1c6851898a16505200cc00e014087800ca6834710980280de3303dd8cbc564345,
0x4e3c210187042c6a600c0018484012022218074c826135003805000a0cc29a0d1c42600a0001c7861c32c0848d3001800309080240444300ba104c1b000700a00141985341a3884c01400038f0c386581071a300082161d4084874c20e174218848400400c0028af865a0a919289b09320f624888a00d8000035814421a169,
0x40e037b1be05dce3c41220c802041420d1ab80300062b4002817000000620c8020a3a3141ab00000d61610368b688fa13c243099862220d18d0ae882805820f82740de33000001c06f23820bb841c012355010083c46820d119882c4642130050000e3c2100868d5037820e010002404420d0dd882c37441309b084c014000,
0x400e01429a0d1c42600a0378cc00003770380de46f637c1c10e502ee71e108041c6b000003581440da0f623d821c9300a918781f065812120983608601740378cc00003770380e502ee535083800c6ac349002807062413d187021c8fc16223d01440d4000036849890013e18a0d58a3827a28b862800e0140378cc0000377,
0x499a167257010c148033087800c9300a91960330a683471098028e3e0f90378cc07903411d58cd0f7632f1590d140001060bb81c000a1af1ab808041e18b10686284161ea00008484205171ab00000d605103683d88f608724c02a461e01c196033000800c0018d58a2e18b107008041a357105815c01235520c00d08260d8,
0x46b620915802dc69210d0d6003c3560fd0d482d834e0770d282d434609a25a80a43623321d80cdc0001ae1530aa05542ac15716e414a3561ab0844318000109145c6b4002086892421613608484d4000106087104c6b200208584d82121352090070a2e356187021c8f4051035000021a35403683d84223521ca83a46ec0be,
0x46fe38b1ca05dc0d40051ae8d344f219a13b86644ea198139865c2f00012ce8d2c2ea3510b98d402e234f0b78d380e235b0bd8d080003431be0ddc6f237b1bf8e0070e38b1c60e502ec35c00085bc14a17302705d421217108305e42f647d10f920c44248f0d891fc35c47b06785ec6840001a18ddc6f237b1bf8e2c2ec071,
0x468a1b11990ed86743b419c828c6623c81a08eac6680002d985dc0e206a1570dec6f237f1c58e506bc0020838160216045086894821210020a82c083604b213848082e15618885f062e088191860062610723e887c90622124786c48fe1ae03800000da0f624c02a46580cc087800ca6834710980280de3300001c786f237b,
0x41d620f0a412185b648416c94702ae3831558e0454e31405d96fc5545bd15312001a22b005b8d3c30e34d0468df42341ac00796e46ac1ab07e86a416c1a703b869416a1a304d06bc1384bb09692e40d20a4004800801809f0b300146ba5d10aa8a9c22c2a908b8aac2302ad0aa028408400700a084c01471f07c80243942b2,
0x4552117155846055a1540508108b6403f38f83e45643450d88cc877e33d1d98ce075e3361d68cd41463311e40d047563340000ddc2ee0711a3000821a2540858750862121001003021234c0838d1800a0cc003805021e00329a0d1c42600a0001c7801030e1960d7404020b13d88343da5220d2148034431a05e0c601ba211,
0x4b663431a306b468e19b1bd8d78b6c2051bc080cb682021bf067471419f2dd082cb8c20c15802dc6ac1e71a502fc68c0e41a2078835800f0d583f43520b60d381dc34a0b50d1826835e09c26106d896c07f259025c96012c052002413e1662e8855472a1b224c02a465835d1578a8461e17a03581448f60cf004872854e116,
0x400071e0040c5463600508408446be00f0d783943560fd0d482d834e0770d282d434609a259025c3623321d78cd80002a61540aa85582ae1bd06b014a35e001041c13a10905c04341b210b03590781e041c0ac10601900000870c5463231b0018d300120a504b827c5c64b307212b805a0a1021028c6623af19b0eac668000,
0x478033e1590d147683391d80cdc00037704f8d0c2ec0711b08d342f000113c80e42ea0df13a83b82e210613981ec2de0a513b81942e604e2c8814c91a0682c182548fe0f42c0819c8fa0f32c381009060730bd8d0800037e1bc05d871037a03801b46c0002083827421606b20f0ae483020f08685a4a4618e28e83ac21e003,
0x421e0030a28010ea602a38f88bc000005109091847e363012091c53024514b890c52c24114a88fc5280001240cb4ad034d1a689e462427718889d46202731879e1c68800003805e46c40010ba84282e60dc0b8829c2de0a60bc85ec92212924283d490205223d833c6f80062dc00447000132de00bc7180902e403542f6342,
0x41de17101585d406a17301316280e8484020920003038200b8e0002637c00316f80885bc01796e00221791b11e1c68827f1a185ec6842b21a28ed86743b419c8ec066e00003801ac4e827613c05b84f809f1b2008041e3261068c944163241088ca020c00208684d021613308483f82740050a188d82821c009f84bc27a1bd,
0x46643ad19a8eac6683b019b9eec65e2b21a280003584b50d20c3c14236800285042f213f082050c3ae13d09c917459a45110c91343520000a20d2469a35918a84e807a367012091c5082450f7090c50624114108fc5020001240c38a963661010d103c42b005b92c02583ad19a8000b681ad0528d9413227a00685d8002273,
0x40d41aa007868c0b64c406a12e803c09e00482846d01a702386a40901af01982940521a502d06c46643c019f0ed86740a31988ec066e7bb1978ac868a0000d612d497230f1b500300120b10028070830034209836000030f18a80180045160838da401e1a30a186ac17a4b100c92bc0461a702386a40901af01982940521b1,
0x4040106001042417020d0f684341b210b03588441d620f0a410702b05200d1106019051c0ab800801810f001884c01471f007000000c31518c801001036b00104344a610b0b9842407a42915f9074346419058802001800500e104c6b21071b4945c6b40031a6084c01410f001801c0283241390c680f431803c8c501cc71f,
0x418214104104fc2045560ae155016445004995401e444c06680d801003d1b380ec00e145002092403e0003a90c5469e3491a68d6407013a1b680142760fe09f82882821050a1896027a078123844889e12222d83388960912a7869c28a0043a980a800071e0848c4c68c3561a500e46b2359083836000010e2098db00ae20a,
0x4b262262c18880b282272c40178b080b32c501d04f800d03500004f609903683d00e2052241022091c18023f041c90013e13c84c44ee1c713a84c04e616b01d801cea602a13f8d0c0de3303c38d1000071e18a84246263231be8e0470638d1bd0e2862e37e0bb8db8386246012050800a23f147090418413d0418914158243,
0x442e54e1619128428145002092403e0003a900f069634701b8dc000216f01c05c420c48609411fc1e806c00005e46c407102905d406a17301301ac0e817b1a101bc6600002c50df470637a0bb12046de21501e002006e04c22980f889613809d0db40723591a581b86ae1fe1a384506b01ff1a601bc6900c41a7023cb0e127,
0x46fa2aa156028056031525a0dc838414000289100481430eb891c3e013b0bb88fc3e213f0ec84f43b0243148090451e44d0ad154442c4510ad955458c45310d155c58e145002092403e0003a90c5469c03c1a60d200723710e18918048142002890451613d081891450e24314308fc50a14112b84fc4ac13b09c154858a44e,
0x413c0090d6805414a029124807cea63082098db021e00323207746920cd22682081420422d900fc6ec05d23d81886860f122382845643451e40d047683390518cc47603371d58cd00000710bc80dce3c14125a8dcc01e1ad05b86a416c1a703b82900121ab0c3027c02c1af055069430a1a30c206c46640a31988ec066e000,
0x455e19c052002462a37204f805835e0aa25a8dcc562200050810855a15415584605521171538458b7011a2d900fc6f80d11bb017490213f23d81886920cd1a183c489a08222382841463311d80cdc7563341590d140000710bc80dce3c1411ba08706c21e02b40d349321b21960d740120221ca055461e36a2e8059897003c,
0x42f63421590d1477633b1d98ce075e3361d58cd01463311d80cdc0000710030df455c4b41b9803000607c00280700121ca187021c82636c087800ca2e35a1098028e3e00e00001c400c47b0bb8d586ac2a918d0a9c6321ac00786ac1fa1a905b069c0ee2ab1038ab44107bb19786c46640002dc8ab83441a40d702946e4356,
0x46942641a309886840621a482a007a09b0bc00042ee3560ba82182e60852410b608fc2d623d01743521881bf804834e1441bd80c06ee03f25f86ccb7602c25b8074b6e04d2d9810895e023050002414a37204f805835e0aa0d2861434618401d801c28a004124807cea602a38f8038b7011a0b782982e20a72408148362332,
0x496a375012091c386245187090c61a24118608fc46c24900f8000ea403c0a18d9800a1430ba850414213f05004f413e13b04f111834c03800400dc58054b1b300ec00e145002092403e0003a900f068630e1b900142861750a0828427e0a0223069827a13909d8404a96366226856861e0bd01c002035400f01b8dc035a02d,
0x42325b30630ddc19e30e1b91d4c05471f007001c0e203d04d8d080c40a31988ec066e2b21a280000e23140bc91ec07213d1bb003c34a10c0d1850c35a02d2598068962019257808c1400090d789bc3560e605280a43520480d3811c13e0112dc80183623321d78cd875a3351d58cd01463311d80cdc5643450000c5068637c,
0x46840621da0ce41463311d80cdc56434500001c462817923d80e427e35e1af02900121ad086828406c4b51ba8ab455e2ab154827c0222a71030aa44085c70cf96fc02e5b900316dc33638b0d88e0c44637d0290dec35c48e13512183bc48005411f84c63560670d384343480ad0d1812245a05d11483b044c09c91280f02af,
0x46623b019b8ac868a0000388c502f247b01c84ec6ee06025c8da81400090d6805414a02925a0dcc6f80d124084fc13e02f1a486a0b7a0132a883b07020f5123009090817e12287b869815b2a506984861bf12086f847e12f228041089a102223828049201f1578464b660c61bb833c61c3723a980a8e3e00e00381c407a09b,
0x401e1ab07e86a416c1a703b86bc1380a40048ab455a2ab15286b421a0a101b069430a1a30c2027c0225c515716f40264b51ba96e400c38916f0e041ea37d02912304d24840bf120015035403f0d302b63480ad11601084500bb91302022af08c96cc18c3770678c386e47530151c7c01c00703880f413634203106c46640a3,
0x45c038d09495441d849413712404da2460120d705a035810d89143842430e0890446a23f0e011804be45c0bc913410414000284ec6ee13f1af04f46ec145002092403e1431b30abc2325b30630ddc19e30e1b91d4c05471f007001c0e203d04d8d080c43c41a0028c6623b019b8f0067c2b21a280000e23140bc91ec072375,
0x46627bb1978ac868a3b019b8eac6680000388c502f23481af001427e0a009e827c27609e22303c428237401b00200723751a101880760070a280102863663a980a8e3e00e00381c407a09b00001c462817923d8d004e84c817306906d00a000486b402a0a501492d06e637c068827c1aa48109f97345605c90480d24350391,
0x46804131b6043c0065171ad084c01471f007001c0e21b11990eac6680a31988ec066e2b21a280000e23140bc8dd401e1a302d86940b44ba00f12e007809e00486bc0661ad00a86ac1cc0a501486a40901a702392d06e62af0ce16e023437c068920427e00703882840845b201f8dd80ba47b1a006c46643b619d0ed06720a3,
0x43c2009121104c6d810f001945c6b42130051c7c01c4ae0218eac6680000030294356340006000c0f800500e0c383c200912106a801e1ad05b86a416c1a703b869416a1a304d06bc1384ae021829001209f00896e400c37d02912001503481af0ac44000a10210ab42a82ab08c0aa422e2a708b16c807e3430bd8dd80ba47b,
0x471419f1bf06746f419b1bb0318b8c20c2dd082cb6c2052d908046f020315802dc6940bf1ab079c68c0e42da0d946840e00d6003c3563400d4850834e0890d282d434609a0d782709841b625b01fc964097257010c5643450d88cc877e33d1d98ce075e3361d58cd00000710030a985501760528d7801800303e001403830e,
0x46ec0010bb8d582ea0860b9821400e0710bc8dd42de0a60b8829c9020521be0d6c2f634200001c462847b1b280042e20a40b7828c8f405d1bb80fcb66042050002414a35e0bb82ec2ea0350b9809813e0111548a8c54e2062400344b7200600381c42f23750bd8d085643451d58cd01463311d80cdc00007118a0df06b635b,
0x466e7bb197828c6623ab19a00000e20061bb8d6c00217508505cc1b849109492141ea38c0480e000265c806a96f005e09e00482840841771a316c807e37602e91ec6ca0a501492d06e617105385bc14c2af0ce12040a45b808d0df06b61791ba801c0e217b1a10ac868a3c019f0ed06720a31988eac6683b019b80000e2314,
0x42aa38c0480e0802e1a302d8e000261a502d0df000c1a9024069c08e5d00b313304585c806a96f80884ba00f16f005e4b801e16e00224b400b06bc06609e00482946bc0a10210aa422e2a708b05dc68c5b201f8c506ec03b003851400824900f9d4c05471f00706c466417b1a10ac868a3c81a08f0067c3b619d0ed06723b0,
0x42ea08623d01746ee35b1d78cd81463311da0ce42f63421590d14000071003029090034600284fc3b813d0ed84ec3b446510e15a069a1411ba0cb04ea03600406a801e0391b886b402a1431b30d843c034f0ef0d342fc34905400f413617800085d421417306e05c414e16f0531264364491094921c44648507a92040a4394,
0x46840620bc00042de0a30bb8d582e20a40b982142ea08623d01746ee35b1d80cdc75e3361d58cd01463311590d142f634200001c400c0a41a68430348368259806814000904f80f097236a0d680549683731a482a06f80d11578464b660c61870dc8ea602a38f803807a09b1a101882f00010b7828c2ee3560b882902e6085,
0x41121a50c1868c3041ad05b86ac6801af04e12b80860a41a68ac440234203105e00021771ab05d410c17304285c414816f05191e80ba5b30630ddc6b62b21a285ec6843ab19a06c4664000038801868c3680d2843035a02d25a00d896601a257808c14000904f8044b720061be81489003461870dc8ea602a38f803807a09b,
0x46e20371b800ec00e34f0c38d3411a34a05f8d181c803d0990d2421a75300586b001e1a90a1069c1121a50c1868c3041af04e12ec25a4b903492d80fe4b501492c812e4ae0218c506ec1ab0351c780280061a686c46643b619d0ed06723b319c0ec066e3af19b0eac668000038829468c34600001c400c34d00786a42841a7,
0x475633400001c42f035e00085d410c17304285c414816f05185ec6840000bb05e08f635b00085e415017504305cc10a17105205bc14648102911e80ba37c0030d2002a3771b096e00224b400b0278012342070028404617707c9c780280061a6829468c17b1a10ac868a3b019b828c6623ab19a00000e21ad2578d58010039,
0x40c434301692bc6ac0a51a305e06bc2b21a28ec066e0a31988eac66800003886b46c20010ba84282e60dc0b8829c2de0a624884a490a0f524081487180901c0004c6f80062e40354b7802f2dc004413c0090508108b6403f1bb01748f635b0bb83e4e3c0140030d3414a3460bd8d085643451e00cf87683391d80cdc146331,
0x496601a258806414000904f8d5835a3610d780cc14a3460d581a8e3c0140030d343623321dd8cec7663381d78cd875a3350518cc4f7632f1590d140000711af0da897003c25a005861c0700030d3435a3611da0ce476033700001c413e356029120015037c0030d2002a5b800892d002c09e00482840845b201f8dd80ba47b,
0x407813f1b1009048e0ec12282b04860c12a803c806c00801c824448216a11f86f489407801d801c49201f0001d486283461a480f027a361002850c2ea14105084fc14013d04f84ec13c000187051088e35604385d86b61791a3000061c47b1a68d880e235e00005e468c00f0d4862034e1440d2843034614325f86cc96e01d,
0x466c3ad19a80001421ab25a05dc6d0020106890c41e244105815c4221cb08300082120fe08684d0216133120009048e0ec12282b04860c12a803c806c00801c81f447e0d6224011821e0031098028076007124807c2863663a980a800071e0040c5068834901e04ec6ca00801c848806e0cd227028889a10200000e869234a,
0x401a27b04c920417627909889dc38e27509809cc2d637701f96cc08437901d16d40be37b01816dc09a37f00916ec0583870cf170c45403b00380240444131b6043c0064471ab0c3c17a4af01185140087530151c7c0d43150c30df000c5b801b01bc6600711af09fc6867871a20ec066e2b21a28eac6683bb19d8ecc6703af,
0x428237511e89f41882b110485e468c0000d61d48b725851a40dd00100390d400dc19a00001d00f08985501a48dcc0100390d600dc19a4560bc113410414000284ec6ca13f1b104f46c21431b300f40623530fd8d2c0dc3430a78d2018834708a0d1415e58f112961c08057f0b016101a058304a96040ce06c00001ac03027c,
0x41e0005058107c13a41402c00006200060040c6c20e37800284ec1ac13d0de85140081431b30000ea403c09f050047e377012090437c23f09784f800a1411ba891c1d8245056090c1825501b984f427213b08080ec00e145002092403e1431b30000ea43141a480f0898376012090446a23f0e0092403e0003a90908488246,
0x46842b21a28f0867e3b619d0ebc66c0711af0ef46783ad19a8ecc67006f1980ec066e3ab19a00001421ab25a041c6f837b0001c7801010d1aa0d504221690001c7801010d1bd801427a24509d84cc28a0043a980a800071e0a104f82802460858de80180030ac00142ac41d05c105820000018900180103190848de4018003,
0x40705ca03092180764c70880e0802e32706596f80aa00200612ec0f40050580c6c6f042b04090500b031107092c403200700a002404430f05e92bc0464131b6043c00671f03505cc04c17501a920003037c00316e006c06a00001b46c037f00916ec05837901d16d40be38901417140ac37b01816dc09a1771b405e468c17b,
0x475e3361de8cf075a33500002843564b41bf069000400c291863800a04b1080d4c83404500380500120222098db021e0030001c7861c31618d842c6f21a20010030a4218d002812c42035320d01142140020848de400e0140868d500120222098db021e0030001c7861c31218b041863237d08592481a61700008e3805c16f,
0x42ea0350b9809890001803500000da3600bb8da06f80062dc00d86f203a2da817c6f60302db81346fe0122dd80b07120282e281586260e3259806862e14525b807400e0140868d5001202218782f495e0232098db021e00338f81a878433f1db0ce85643450bc8d182f63421da0ce40de3300388d787603371d58cd0766338,
0x46f802010883ac41e14828e055c00400c002855841a23110586e482c100003805042600a0001c7862400818a84246d000c001832c00a156215874882c1000840008216379193044063407a26301849740552e580b8b7e0171c7834c70603b249850490e0380b700042e202b24201047000132de018097207918c8df420e37c,
0x428625909e890028232209f8c8427623f227048c07837c12087bc48a0ac1218a3447e1f12b18538a9e2882a807c0aaa1130a2801000031218b1d4862a3181930d2869a35b1238df400a13b02c85041b413d04184fc6c445e092114035634810b00e00101431b300ec00e14500200dc1640003a90d2869a35b2aa1544ac403c,
0x425e44e05100ec00e24900f8000ea434a1a7891807813f1c0009048a0ad121852caa81ab2a9824807000801b824c48216a228820c27800511f8ddc076007124807c28636601e8df028a0040001d4869434d12304e828013e1bf801427e1040a085d827a10309d84e8286323228886489c123000051069434d12300f46f8005,
0x44e60ef13d83144f205013a81242ee0dd0ba818c2e202b2cb04a890c03b2c501d0b1005e24201040760070a2801049201f13f8d0cf0e3440388d782f23460bd8d0800037e1890c58ea431518c0e0464c3831c781ac70437512287084861c10001d4848c03c0a08e042b85570a600d801024401200e42442430df890437c23f,
0x40de3301590d1478433f1db0ce87683391d58cd075e3361d98ce075a3351de8cf00000a10d580107060241228530482190121852caac15d2b10490aa609201c002006e04c22f81648a603e11f8ddc27437f0a08e0427e38001e8df048e37d1ad045469c08f1a601bc69606e13e0034b0e12713b820090404e0b900042de038,
0x4b7806020c0320972079001003063236b1bb80fcb660421bc80e8b6a05f1bd80c0b6e04d1bf8048b7602c1c480a0b8a056188838496201918b851496e01d00380500760072238d5828a0043a980a821a3540848da06260e3259806801202218782f495e0232098db021e00338f81a86280e625a0df84fe3433c38d100e235e,
0x448e37d1a581b868614f1a282bc6b41151a7023c69806f2c504a0b2c12b2c403484f800d24382f092618124283744f609913b81944f203913a83b84e607b0bb0d80b0e0402c8814cafe1602c18254b0206703600000d63821c700b87040172e50184b7c055263844097607a193832c636378215820420c0021c0004c21606b,
0x420e1421088918276354001042c08a10702c106c09641505800107061091b40c501cc4b41bf04346a8009011104c6d810f0018c5c28a3130718c441c230f05e9c7c0d44af01192c40324b300d12dc03a3b319c0ebc66c3ad19a8eac66800005086ac70800801b813007207d22980f889004609d0dfc28238109f8e0007a031,
0x40b032206514a81800003a90d1068c34a1ab1c7800a03c0838844692363012091415824306095401e403600400e41222410b511280f013c00284ec6a81411c088fc6c603b003851400824900f884c0141431b30000ea434638f00140781071088d2427c2461bf009048a32a120872c48632911f8d8c42600a0000920e3c005,
0x43001761b0123c12c37901d16d40be37b01816dc09a37f00916ec05838901417140ac38b033171c36a0711af0efc67a2b21a28ef46783b319c0ebc66c3ad19a80001423230368df800a13b02304f417414104111242b245b0af113019a03600400e442655e05715302942461bf04fc6c403b00385140081431b30c40160414,
0x4b140741c1005cb7c05509f001497601b09d811828210509e82e869e15c22485648b615e01b00200722132ab83b4abc0ae2a6052868a02725880646ae02126180dc0760070a280102863663a9802c0d40000368df82f23460bd8d085643451db0ce80de3300388d7877e33d1d68cd40000a10d680f062231a19185c848e383,
0x40e235e0378cc05643451d80cdc77e33d1d98ce075e3361d68cd47563343dd8cbc77a33c000028435a3151890c580100051c300042e21080b7837891e22624686c0b241952c807f04f40fc0bc8d182f63420000e207141aa1571c7828432119181ac2e42460ba05d870a0010b885b82ee0bc0ba85002de03813e823c90c03b,
0x4286366083000807a031107819021604510683a888e35628f81c883604b28d847061e01c1c480a0b8a0561c58198b8e1b50d58e1055e0fb1a180b495e0231a2809c9620191a3809496601a1a5804096e01d1ab80849860370a28010ea600b2098db021e00328b8d6842600a0868dec21236838f803800e0c713f8d0cf0e344,
0x46743c219f8ed06722b21a28eac6683b319c0eb466a00005086b462a31218b00200d61771b180344f609913a84c04e616b0bb0e142ea03513e83104f20c31238e0c2e602613b85409000182c202cc0d40000368df86f80062dc00d896a0151a48d8c6440ca18d8d7ca540c010800806400c918802c041605721202e4828058,
0x40c24b803016fc02e5cb01716f402638301d8e3c1a6381020921c1784930c092141ba34501392c403234b00812dc03a03b0038c646d603d0188d0c05a4af011911c6ac1450021d4c01630f03e104c6d831b078107c13a32706590ac102106001043c0061091b404346f671f007042c0d64180640008018007063801470c3b6,
0x40e838102f162c32658906289e81f81411c086ac7082af07d8d1404e4b100c8d2c0204b700e80ec00e1431b31d4c0163b619d0ed06722b21a28ecc6703ad19a9eec65e00005086b4e3c31801e0c680d61761230df401003702600e40fa45301f112008c13a1bf850470213f1c0091c6fa34e00d8d6806434c02792e80aa4c6,
0x461e07c2098db06360f020f827420c002087800c2123680868dece3e00e08581ac8300c8001003000e0c70028e182ee3631590d1476c33a1da0ce478433f1d58cd0766338000028435a3151890c5801006b01b8df801003702600e40fa45301f112008c13a1bf84fc70034e00d8d3009e4ba02a92e00c05bf00b96f4026383,
0x428210509e81e027e0a222481f48b60ce225824489e1220000d1068c34a1ab05102840391b18e087040171c0004c71c02e2df0154b780602e5018497601b25c813c98e0321a7857069a0b21ad8b386fe0122dd80b0aaa1132b1853864e0cb2158204aae0ed1230df463236b01e80c468602d257808c88e3560a28010ea600b,
0x448c13f1c1004c7020d22de0180b1206f25c813c4f800d13981ecb0206713d82642ec3601bc80e8b6a05f13b8194b0e0401bf8048b7602c13c80e4b220531c480a0b8a05613a83b8b060951bd80c0b6e04d1590d147683391d78cd877a33c1d98ce00e235e1d68cd4f0e34413f8d0c0000a10d681b490834c1be8014276046,
0x468602d257808c68a027258806468e025259806869601025b80746ae02126180dc0760070a28010ea600b2098db021e00338f803800e0c71590d1476c33a13f8d0cf0e3440388d780de3301df8cf47663381d78cd875a3351d58cd077a33c000028435a3151890c58010383012090c37e23f097892403e0003a900f0480244,
0x44f800d24382f090a0dd13d82644ee06513c80e44ea0ee13981ec2ec3602c38100b220532c18254b0206703600000d637e01b002007236318d83c083e09d0a18d9820c00201e80c421606b2238d588300c818781f000400c18c8dac00a3860848da021a37b1bc80e8b6a05f1bd80c0b6e04d1bf8048b7602c1c480a0b8a056,
0x40060c810786f041a1bb10586e883206b1098028e3e00e003831c01237d0000c5462410b1bf000821a24f085873821203d08380d082c2b220c82c421e00338f803800e0c70000c546240091be805c7061282df0154b1608f25d806c69e04c22980f827437f0a0836827e382123844c48a0ad12083088a00932aa02c869837d,
0x470444e05104f800a13b1c285041b413d041891415a241061114012655405905140081431b30000ea43441a51c7862e10700280f041e0371a68e18048243193891c29454d0ac88fc1ac448023092403e31005810500b01431b309041842450568000ea434438f041c00a03c10780dcaaa13b1c2883ca3a0eb0020030420020,
0x46880711af05e468c17b1a100006fc31703585c02e827413c09f071e38800689ec1322770e389fc6867871a201c46bc00013a09e04f82720bb8e1c1101761b0120c0e637901d16d40be37b01816dc09a37f00916ec05838901417140ac0711af0ef46782b21a28ecc6703af19b0eb466a0000508c5c0da385036954c354246,
0x466e3b419c8efc67a3b319c0ebc66c3ad19a8ef467800005086b463232101e0d300d613c09d0dd429a55d0d689186ea2430e0916027614000284fc20845110c091415a1450020000ea4354190850806e34c09e04e8aaa38904709e801a58709389dc10048202705c80021771c389cc53c16f0a0965825449206989fc686787,
0x40364b500a8d3c70016f0b68d246c413e00285047022470f91554712355036130436803600400ec00e0391b18d1404e4b100c8d1c04a4b300d0d2c0204b700e8d5c0424c301b85140081431b31d4c01617101585d40c648402089d409227902809f40de58802f0e000265bc03012e409e1791a305ec6842b21a28ed86743b0,
0x400e0c71bf8048b7602c1a180b495e0231a2809c9620191a3809496601a1a5804096e01d1ab808498603701d801c28a0043a9802c78433f1590d140de3300388d787683391df8cf47663381d78cd875a3351d58cd00000a10d68c546243891c385d800227307785cc04c58a03a120003038200b8df000c5be02a96e006c4bb,
0x44ea0490ba818c2e202b2c4017890804103500000da3851c0004cb7806025c813c69a38601b00200723631070080286366108852441a1ec01e80c46400c918c0840a3c1a12238d5800800c1878da40062b5105815c8480b920e0740836171083000821637e18b0e0c2123680868dec01237d28b8d6842600a087800ce3e00e,
0x46a621300504346f6009011104c6d810f001800020c71e187083842038a010083c4f22110a488343d851a1071478342004006084c01400700a082c0ae71f1170024162003158843c49a41b0b8906006841712710500b000018a8c4c62e1071c1816427437509e836c8bc0941ad00c898c0612e580b871e38813e81bc4f2050,
0x45643451e00cf876c33a1d80cdc77e33d1d98ce075e3361d68cd40de3300388d7878433f000028435a3151c08c5c4f871e01e04246462461c6000821217208587388341a120b0838a3e14928d87ac21a37b004808861e01c28b8d6842600a2098db021e0030000c4c62e1060029c7842238b010083446220b0dc842000410b,
0x42823811bd80c0b6e04d1c58198b8e1b51890e2427605909e836c8bc0941ad00c898c0612e580b871e3881bf8048b7602c0b880ac2ea06324201044ea04913c8140b1005e03500000da38501b002007600701c8d8c68a027258806468e025259806869601025b80746ae02126180dc28a0040a18d98ea600b0bc8d182f6342,
0x409227902816200bc06a00001b470a1071c18c4871206f19801c46bc3b319c0ac868a3c219f8efc67a3af19b0eb466a3ab19a00001421ad18a8e0462e27c0029c7871a0010b980982ee36e24000607180901c1005c6f80062e408acb7c0552dc00d898a0ab25d806c96a0151ac8b2c69e3800b785b469236222e897027c005,
0x46a62111c584f41b613b02c917812803600400e46c61431b304346f603d01880240444471ab0c3c0385171ad104c6d8213005043c00634301692bc04634501392c403234701292cc03434b00812dc03a357010930c06e03b00385140087530058d680644c6030972c05c38f1c40dfc0245bb01605c40561750319210082275,
0x475e3361d68cd40de3300388d787683391590d1478433f000028435a34c18b9c7c07838c1c600001421ad18a8e0462e27c0028e3403851713b104c49430e038084845e10e117001801c71e1c6800035a3151c08c5c14227c0028e3000a14108284fc14445b0af113c35455e05715480da2461c60c8824042609b842000410b,
0x427605922f025006c00801d801c6b40322630184b9602e1c78e206fe0122dd80b02e202b0ba818c90804113a81244f205013e81bcb1005e1c0004cb7806025c813c0d40000368e146302b71900af000c00e01c8d8c68a027258806468e025259806869601025b80746ae02126180dc28a0043a9802c2862301df8cf4766338,
0x44f027c0bb8e4000a14105084fc1400000a2050827413c2238e3c018009120800c0f81420028c386ac14105084fc14013d04f84ec13c4460188000684144002001882403d1c600142820a109f828027a09f09d827888c03101e0e302862301a180b495e0230a28010ea600b1d58cd00000a10d68d3062e71f1c70dd427a0db,
0x40204b700e8d5c0424c301b80ec00e1450021d4c01638000996f00c04b902789fc6867871a201c46bc1791a305ec6843c219f8ac868a06f1980ed06723bf19e8ecc6703af19b0eb466a3ab19a00001421ad18a8d3062e391002850448c13f0b685140081791a30000ea427c0a104e827816f1c38e1c4e616b3c38d10000274,
0x410027307d120809c17200085bc70e1771c804f41b613b02c917812803600400e46c61431b300f47184131b6043c00600700a1c7c71c0051c68d680644c6030972c05c38f1c409f40de27902809d409217503185c405658802f121008206a00001b470a37f00916ec05834301692bc04634501392c403234701292cc03434b,
0x404810b1bd091c3e455510c11402ee13a00284f471a245056090c18223f1bb95401e413f1b100d801003b003851400824900f843c0062130050000ea43461a50c5462634c38f050028403818c8d2407838e089091804854f16209042d444a03c092403e0003a90d1862603c01b88f848424409e8e3411c27a006961c24e277,
0x46c037f00916ec05837901d16d40be38901417140ac37b01816dc09a1771c809d40922790280ec066e2b21a289fc6861791a31e1c6880711af0ebc66c3bd19e0eb466a3b319c01bc6603bf19e8eac66800005086b462a34c13e16242e637702b8828040009058883c4882110e5883448641801a041800410907f0434268240,
0x477a33c000028435a3151a609f0b1238d1c784f413e13b04f111806203c1c70d2002a4b401b0c6018a5b900300e46c627a0068df4030143124050439827704009cc1f44810130d0c05a4af0118d1404e4b100c8d1c04a4b300d0d2c0204b700e8d5c0424c301b85140087530058c4871271f007001c23a3171c881a800006d,
0x42ee39013c81404ea0491bc80e8b6a05f1bd80c0b6e04d1bf8048b7602c1c480a0b8a0561a180b495e0231a2809c9620191a3809496601a1a5804096e01d1ab808498603701d801c28a0043a9802c7000132de018097204f1db0ce85643450bc8d182f63420378cc00e235e1da0ce477e33d1d98ce075e3361d68cd4756334,
0x42ec36023f83d06f203a2da817c6f60302db81346fe0122dd80b07120282e281580e235e1de8cf05643451d98ce075e3361d68cd40000a118981b46ee04c01b002069c01b01e80c497405522980f888e09e2df805c07236309d0e1c70603b0a185bc27a0ff24380e02dc0010b98ddc2ea0630b880ac90804103500000da360,
0x40000a10d68c544f858924280f02763911c5084422220f03214a423e30f00e147c0e41071bc00106d64131b6043c0065171ad084c01471f007001c23a00018a8c5863231b1880c8001038d1c689f40de58802f0e000265bc03012e409e06a00001b46ee3121c48ac868a3b419c81bc6600711af00001421ad18a8d3071c107,
0x46243890bb8e404ea04913c81402e202b0ba818c4820c212282b4aa80b21a60e3806c00801d801c0723631a2809c9620191a3809496601a1a5804096e01d1ab80849860370a280102863663a9802c7603371590d144fe3433c38d100e235e0bc8d182f63421e10cfc76c33a1df8cf47663381d78cd875a3350378cc077a33c,
0x4b7200628b8d6882636c13d00346fa018109802821e00313b820090202638f80382e400100384742de03813983bc62e38824300ecb140741c700b87040172e50184b7c05526380c897601b1ad8250aba1ad1a78130a9a15911f83588be05922c02108a603e22401186fe0122dd80b06aa06c26086d049201f03500000da377,
0x42ee39013a81244f20500b880ac2ea06313f8d0cf0e3440388d782f23460bd8d080de3301df8cf47663381d78cd875a335000028435a31513e162490a03c1a60008216173086873c21203d0838da483a1a320d04788320b1187008801038d190853462214a12300904860c12a803c86900150018d3096803618d064c6300c5,
0x468c17b1a10eac66800005086b462a27c2c4921471a00d13b82004e60fa13d8cb42e40011230e082de38709f00142763910a0836827a08312282b44820c2228024caa80b201b00200723630a18d9868a027258806468e025259806869601025b80746ae02126180dc0760070a28010ea600b03500000da3771890e2469838e,
0x416637c00316e006c4b500a8d246c413e00280ec00e1450020d2c0204b700e850c6cc7530059e1c6881791a305ec6842b21a28ec066e3b319c000035a0a103580f027814009d0d3000217312405bc2de1421c784f413e13b04f111806203c1a605d40c61710158d0c05a4af011851400875300585dc72027502489e40a0179,
0x469838e1a2809c9620191a3809496601a1a5804096e01d1ab808498603703500000da3771890e2478033e1590d144fe3433c38d100e235e0bc8d182f63421e10cfc76c33a0378cc077e33d1d98ce075e3361d68cd40003150d682840783911c809d426017600085c42dc16f1c385d406a17301309f41882790619200030584,
0x49080dc0b900042ee39013a86582e210b0ba85002de03813e823c4f219213983bcb2c12a249034c90c03b2c501d071c02e1c1005cb940612df015498e03225d806c6b60941a7813047e0d622f81648a603e09d0d302820da09e820c48a0ad12083088a00932aa02c806c00801c8d8c28636601d801c28a004124807cea600b,
0x41463310000c5435a03d1be007000838c28b8d6882636c109802821e0030038050e3e1b71870d5848c37c22300c40783911a5804068602d1a60e3896e01d257808c28a0043a9802c7663381d58cd00003150d682846ee2932b00b304840241ac02ac48e11326208ac63229b2e482404f400d1c68b7cb1238d13b820092226b,
0x441e14820f03c0a381570000c54e3c31b187000c6d2002085894021a1cf08480f483e2bb20d04788320b1004003020e36900181f000a01c2098db000031518d8c5800c10e28b0c3c71210109d0d9c89a1a91ac02ac69804f1a400549880d425c00f096801604f002414a1320a28010ea600b0508ddc78033e1da0ce4760337,
0x468c17b1a101bc6602b21a28efc67a3af19b0ed86743c219f8ef46783ad19a800062a1ad04f84ecaa41061c700042de0380bb83742e202b0ba80d42e602624300ec90804124000606f80062dc00447000132de00bc7040172df01102f23460bd8d0876c33a1590d147683391d80cdc00009f18c01ac71a38a08382744220eb,
0x410810b1bc84346f620f032147c0e400400600240444131b6000c6d230f1c48c681da317036801c02810f001945c6b42130051c7c36e246012092403e2410c8158824845f02c8d680644c603b09142985560ae80e001003b00380dc09834e00d92e803c45301f08fc1ac03d1be1d4c0162430a59e1c6880711af09fc686179,
0x420e17108309f415e27303d91f41e6591029923c12c58304a91fc1e858103381b000006b1c68e2c0cc37b018171c1305b707c13080424b20128d582be3460d3957815c3191089538224322090148431a3121b4109826e41d05c08407141080010de40745b507b92c004e34403e912008c38901417140ea4c00360d500fc458,
0x401410f001801c0283170368c681da3260a71c7c36e246012090c29624900f88fc1ac2410c8158824845f02c8d680644c603b09142985560ae80e001003d1be00ec00e75300580dc09834e00d92e803c45301f0ed86743c219f800062a1ad04f84ecaa439104009d801a17200085bc14a27901c85d421227b0fc89d41dc177,
0x42ea0df0bb85f02de0a513c80e44fa0af13d87e04e607b2c3810090607324681a08fa0f32c8814cb020673c38d100e235e13f8d0c2f23460bd8d080003451bc0e206fc3110368da404020d0c788446be52e0d284242e020b02b90ac10241402c041871c20f032147c0e4004006000c6d20090110c3c7125171ad104c6d8213,
0x47241272c301b890408813e0e202ec0010b780e04ea0490b880ac2ea0350b980984f20c324300ecb1005e24201049000182c202cc6f80062dc00447000132de00bc7040172df011071c02e2e502d02f23460bd8d0878433f1590d1476c33a1da0ce4760337000027c69637e18b81ac71c0d713a00342e000113b81942e604e,
0x476c33a1da0ce4760337000092028409f09d8d146f03881bf0c5848c0051c9835c4e800d0b800044f608e13b81942ee0880b981382ea0df0b782944f203913e82bc4e607b2c3810090607324681a08fa0f32c8814cb0206703600000d638e3c38d100e235e13f8d0c2f23460bd8d080de330000027c68a3781c40d2c6fc317,
0x464e1a50350000a5e18f0368da441802018802c0422354105815c41e0640048478a3e07220d812c6f80062dc00447000132de00bc7040172df011071c02e2e502d042600a20a0160856081083000821e0030858de827e1d50a0875889004608684d02120fe38f803800e11d0bc8d182f63420378cc00e235e1e10cfc564345,
0x408c2af07d80ec00e24900f850c6cc75300580f46f838000996f005e34e00d92e803c1791a305ec68406f19801c46bc2b21a28ecc6703bd19e0eb466a3b619d0ed06727bb197800062a1ad04f84ec72039013a84c0f0e34400009f04f01771aa00042de0380b880ac2ea0350b980982ee181249034c90c03b2420104900018,
0x40d047d07996440a658103381b000006b1c68c646d6009058801472641801a041800410f00184241fc10d09a042c6f471f007091c5181ab073801c23a3171c90dfc0245bb02a12d802034a04915487223890140de40745c503a96d41ee4c003612c004e35403f0d100fa03800400dc0981410eb04fc3aa458042114c07c448,
0x46f40f403600000d6041247042090a02b23f04180760070a280102863663a9802c69001525a00587000132de00bc5643451d98ce02f23461df8cf475e3360378cc00e235e1da0ce476033700006b407809f09d00e42e2391069162418a48501589e81f817000085dc6a817302705d41be16f05289e407227d057920c0e648d,
0x475e33600006b413e27d0368d1c72819e1c30894b862292c707ec97c1e51590d1477633b00006b413e27d0368d4c7263810a00dfc00075201e0d3427434a09f09187240121bf0100b760542c301b896c01013e05b869436209f001428210509e81e08b60ce22582446ae0211a3809498609825983e0b8c0662db00c0714096,
0x468a3b319c0ec066e00018a86b413e06b38f0c6ca9c13f1c980486fc0402dd8150b0c06e25b004069436209f001427a078225824468e3940a085e08ae1ac1a98e4c0760070a280102863663a9802c69001525a00585643451d98ce076033700006b407809f09d00e44fa06d1ca80c06f40952db83e0b041142590094564345,
0x46600711af000062a1ad1a689f42ee71e1a30dcc04020f03208341d420b02b947c0e451b08e08446be10600100106d610d1bd84246d010b1bf00246fa3171c70c4c22437f00909187045bb02a09141584b600815406e634a1b1113420403b0039d4c01603d1be0d2002a4b400b0c6071a00700a043c00621300509043de2b2,
0x470245809d850000a13f1c984f40f044b048953c34e145002050c6cc3181c68c6817848601d8e0802e5be02201a800006d1ca80f46f80381b69d4c01634800a92d002c34e00d92e803c35805593101a813b1c802780120a11bb82940d24b8046801c02810f0018ac868a3bd19e0ed06720a31988f0067c3b619d0ec066e06f,
0x468a3af19b01c46bc1791a305ec68406f1980ed06720a31988f0067c3b619d0ec066e00018a86b469a17413e8e4c0245bb02a0df871c4b60080ac868a3b319c000035a09f0358c5c6963810bf8c8019248d0d8109017238901404180040041b584346f65c503a84246d010b1bf00246fa5900a993000d83130890d500fc246,
0x400600700a0c6817871f19985d800216f01c05cc04c3181c6921807648000c01a800006d1ca89cc1de2770a809e40a0275024962853a58414d162053803b0038df000c5b80088e0802e5be02205c472203d1be00e06da7530058d2002a4b400b0d380364ba00f0d601564c406a04ec72009e00482846ee0a503492e011a2b2,
0x400c5b80088e000265bc0178e0802e5be02201c46bc3b619d0ac868a3b419c8ec066e00004f89f00d6373036891872455304904fc6c434b1c08c580e451e032083804020d075082c0ae51b08e08446be10600100106d610d1bd84246d010b1bf00246fa31308391fc44037b01816dc1f058208a12c804a3461b9884c01410f,
0x469c01b25d00786b00ab262035027639003600000d637304f002414237705281a497008d13e8e4c5643451df8cf475e3361d98ce04fe3430bc8d18f0e3440388d782f63421da0ce41463310378cc078033e1db0ce87603370000c5435a34d0ba05b84f03641b205bc07027502489e41862770a8121807658802f161016637c,
0x498402118c044c9640251ab0338aa81ab1a302448b40ba228820c89407818b81b42780051230e48aa609209f8d88696010109802821e003003805096e05438f86e0b7401213d00346fc0730a087304ee08013a88e44e60fa24101382e40010bb8d500760070a280102863660b88e4407a37c01c0db4ea600b1a40054968016,
0x414a06925c02344fa3930bc8d182f63423c38d107683390518cc40de3300388d7878033e1db0ce87603371590d140003150d68d342e816e1be80804220c0107819041a0ea105815ca560ca28f81c8a3611c083000800836b0868dec2123680858df801237d19186546261f92c9858cb060951c581986f60302e38260b6e0f8,
0x41fe16e1be89f47261431b31d4c01603d1be04ec72009e00482846ee0a503492e011a1791a30ed06720a3198800062a1ad1a685d06c80260b900049000d00bb84c4b0a0c313c0d906f80062dc00442e239101e8df007036d3a9802c69001525a005869c01b25d00786b00ab262035027639003600000d637304f0024142377,
0x47203580558e0802e34e00d8e0002637c0030d2002a4c406a16f80884ba00f16f005e5b800892d002c09e00482940d24b804680ec00e14500202846ee1431b31d4c01603d1be0ac868a3b319c0efc67a3bd19e0eec67627f1a181bc6600711af1e1c6883c019f0ed86743b419c8ec066e0a3198800062a1ad1a68df470e13d,
0x45925171ad104c6d83570108d540d83530f2884c01410f001801c0284c304c13040ea4bf1149c7c3705c603317100505c20cf0c6832631806289e801a38a04b0e200d038616e162825058806909f472a06c00001ac0302790e309dc4742750e289cc38848e08492301be48a133921c280485031920406a1741b200e06da13b,
0x414237701d801cea600b1db0ce87663381d80cdc75e3360518cc47683390000c5435a3641c5041c172211060083c0c842506494ac19451f03900106d60090110c3c712317047161c08037f00916ec0a83230570c8429a4b6008091870434a1b104f800a13d05d09045241410bc091452245b067157c2be55d165115c35855b,
0x462a09e1b8803c3521880d284303461430d58e1097e1b32598068962019050002435e03305281fc34e1440d88cc877633b1d78cd875a3350518cc4f7632f1590d1476633800006b013c4b61b6802006e37001c8dc469e1871a502fc69210d1a3039097612d25b01fc96a029259025c14800904f80f097204f1a68df407a37c,
0x421c3780710de81ca39507486b801e1ab0c3069c1124cd0b393142ca4be0b212ec25a4b903492d40524b204b92c02584ae02182900120a100e86a41181a5045868c1144b61b686b46c80711af01bc6601791a305ec6841b11990f206823c019f0eec6763b619d0ed06723b019b8ebc66c3ad19a8eac6680a31988ecc670000,
0x400009f0bb05d00d63331a5083804020d1a4882c6903160be8c4827a31009e0c3810e4820d791f82c447c0b091e80a20051ab81a80001071ac01b424c2111a9084c01448009f1c7c66617600089e43342770cc89d43302730cb85cc6a01751a885c469e16f1a716746963810878e181d037605f0e3428c3830f20df415437e,
0x4ea44b725985d069e06d2a986a848c380227028827c00509e836c28225a09d80f88bc094229013006c0080a18d980760070a2801000075218b8d3c6b634a01c00f069c0010b780e02e202b0b9809890c03b24201049000181be0018b700111c0004cb7802f1c1005cb7c0440bc8d182f63421db0ce85643451da0ce4760337,
0x40120222098db021e0030838e0c62c0e738f803800e0701878da86241e30d5003c34a05a25c00f034e0470d4812035a3640d1816c97401e0d780cc14a02925a005813c37113f8d0cf0e3440388d782f23460bd8d080de3301d80cdcf7632f1590d1476c33a1da0ce43623321df8cf47663381d78cd878033e1e10cfc000315,
0x42e604e13d82384ee0650b88420b261632c182549060732c3810091e09603600000d63331c700b8b940b418d01e828a0040bb8db87180902e403546f80062dc00447000132de00bc7040172df01106f60302db83e06fe0122dd81507160662e382609841e6191048084c137084000821a37b0858d4c42238b0020dac630079,
0x40660a501492d002c09e1b881bc6600711af0ac868a3bf19e8ec066e7bb1978ed86743b419c86c466400018a9d4896e4b31a8001428625b09f876428217609e840c27613a2298b2089c12301e0d380723591ab87f868e1141a581b86b41151a7023c4f800d2cb04acb1436f13988dc92614124002982dc00113c87f44ea0ee,
0x46bc0001be8e202ea34f00001b412c06b00c123821248101a85d069e38b033171c1304c20f30c8824042609b842000410b1a988447161071c18c483c637c00316e002210d1bd80106d631803c80240444131b6043c00671f007001c0e030f1b50c581ce1aa00786940b44b801e069c08e1a902406b46c81a302d92e803c1af,
0x434a05a25c00f034e0470d4812035a3640d1816c97401e0d780cc14a02925a005813c3712598d407603373dd8cbc5643451db0ce87683390d88cc877a33c1d68cd47663381e10cfc78033e0000c54ea44b70358d5c27413a1b3913824600018a85106943491a68d6407a35100001b40d006b00c12301be48101a81bc660071,
0x4b7802f1c1005cb7c0441c60240b900d51c700b8b940b401d801c28a00418b039c6fe0122dd81506f203a2da83dc9600e11880de063407a0ba8d3c6f80062dc00447120282e281d4980189190032400836b18c01e48480b9083000821637e0868dec212368004808882636c087800ce3e00e00381c061e36a189838c35400f,
0x448e06d22c81f889207d2278488aa60920001d4862e3441a68d286a80391a88dfc28213b09d811848e06d22c81f889207d2a9824827e36201c0d3807a3511aa854c68a0af2c886c0b022d424605fc8f817c1ad04546b01ff1a7023c69806f1a40dd02ec3331a58e384f83732cb04a8b282272c501d0b1005e2c202cc700013,
0x40e030f1b50c4c1c61aa00786940b44b801e069c08e1a902406b46c81a302d92e803c1af01982940524b400b02786e24b31a801b000006b1ab81bc6600711af0ec066e7bb1978ac868a3b619d0ed06721b11990ef46781791a30ecc67017b1a11e1c6883ad19a89fc68600018a9d4896e03c1ac0dfc28213b09d811827e0a2,
0x40ce37901d16d41ee4b00708c406f031a03d09dc0ca27b047161c08027901c96440a627506b85c000217302705d469e37c00316e00221770440c581ce4830398dfc0245bb02a05bc1bc48d0340e240505c503a930031232006480106d631803c9090172106001042c6fc10d1bd84246d0009011104c6d810f0019c7c01c007,
0x400827f1a19e1c6880711af05e468c17b1a101bc6602b21a28ef46783ad19a8ecc6703b019b8ed06727bb1978ed86741b11990f0867e00018a9d4896e35100400dc70c03b003883804021300508446be20b02b88341d451b08e00e46a23451b48d300de5880690e000265bc017921405634b0370d542a627c00689cc0f6581,
0x41923101bc109017210600104246d010b1bf0c4c1c64b31a80dfc02431607396ec0a837c00316e002238e017172816831a03d0c982204c603b04346f60041b58c600f21aa00786940b41a702386a40901a302d92e803c1af0198294052009011104c6d810f0019c7c01c0070380c3c6d41ad1b212e00784b400b02786e2145,
0x462a3160830d4000a14312f04fc4ba1410bb04f420613b09d117c59e44e09180f06b034b0370d6822a27c006965825627506b924c21617000089e407227303d85bc1bc17704405cc09c27b04709dc0ca59102996040ce48d034120c0e658702001b000006b1ab85d469e3890140de40745c503a96d41ee4c00c492c01c2320,
0x478433f0000c5462c35710890741705210c684200042101c504346f610b1bc8c680f420f032147c0e40041b58c600f21aa00786940b41a702386a40901a302d92e803c1af0198294052009011104c6d810f0019c7c01c0070380c3c6d41ad1b212e00784b400b02786e23b019b8ed06727bb1978ac868a3b619d06c4664000,
0x442235f2970694212170105815c85608120a016020c3501078190a3e07218d01e864c11026301d842600a0020dac6300790d5003c34a05a0d3811c3520480d1816c97401e0d780cc14a029004808882636c087800ce3e00e00381c061e36a0d68d9097003c25a005813c3711d80cdc7683393dd8cbc5643451db0ce8362332,
0x4e3e357000084c6b200338f8d5c00010f1ac003800e3510001c7c6ae07118a8d400000071a88d4496c1453a980a862c35738f803835400f00381c035e0330d1816c34a05a1878da814a0290d4812034e04725d007897003c25a005813c3710d68d903623323dd8cbc5643451d80cdc76c33a1da0ce40003151a8008041a18f,
0x46be3ab19a000061c1ad0528d4817c4ae0218ddc6a40a40198eac66871f1ab9eec65e2b21a280004221af1a0005813c00925a83981423840528d007603370518cc462a3500038d440001ab1b48010ea635f00005146d00073a98d7c00003b1ad0d68426359000145c6ce36c0878d600004131b200a8e3e3570001d4c6be00a,
0x423e52808886bc6802101a98c3c03810a001041c06810901e84346f600902510640b81a304506941161a9046028403a7871a201c46bc27f1a185e468c17b1a101bc6602b21a28ef46783b319c0ec066e0a319886ac6d21b11990c546a071f1ab843c6b05171b3904c6c800000292dc98236b1b90d081c003d09912b8086753,
0x42f634213f8d0c00037d03689d84f427c0b905d871035206b89d001a17000089dc0ca16f06f09f42a627b0fe09e40722730a885dc110173027161c08048d03416440a61751a7920c0e606c0000e2405037f0090df000c06b1c097140ea5bb02a16e002209e00482946a43541388d2817e1ac007869c4e0316025906808a320,
0x490e03813f8d0cf0e3440388d7800038303689d84f427c13a05bc6dc14124904ac2dc0010ba8714b2e1960b889a04e800d2460b744f203913985442f23460bd8d08f0e34413f8d0c00038f03689d84f427c0b905d87125901b6035c2e000113a00342de0de13c80e44e615124681a0b220530ba8d3cf0e3440388d782f2346,
0x409441902e09fc6867871a201c46bc1791a305ec68406f19806ac6d21b11990ac868a3b319c0f0867e3b619d0ed06723b019b828c6623bd19e0c546a071f1ab843c6b05171b3904c6c800000292dc6e205013c0034b100d213988e090a02b13f8d0cf0e3440000e040da27613d09f04e81711b786484f000d2c504a04e6237,
0x411017302709f40dc27b04709dc0ca483039961c08006c00001ac70234a05f86b001e37f0090e3805c38200b8e0002637c003069c08e5bb02a17281685be02216f005e5b800892d002c09e00482945ca4c11b5828403a1a904606941161a30450c5809641a02286bc6802101a98c3c03810a001041c06810901e84346f6009,
0x434605b0d2816835204825d007897003c25a005813c36d0d78d00420353187807021400208380d021203d0868dec01204a20c817034e14425b8dc43563690d88cc876c33a1da0ce476033718a8d40e3e3570878d60a2e3672098d900000050d60dac01a2790e309cc38817400085c46de16f1b709d42a45901b60e206a4177,
0x42a42770ca05e468c17b1a11e1c68806f19801c46bc3b619d0ac868a3b419c8ec066e00004f89f0b2227a1bc03e82e400113900342ee35413a85484ee1940ba8dd0f0e3440bc8d182f634213f8d0c00027c2c889e82dc17013c0ddc01a2790e309cc3882750a909dc32827f1a19e1c6880711af00004f859113d05d46e800f,
0x409441902e0d2c0204b71b88d380364ba00f0d680641ac1b593180ec1451b41d4c6be3151a81c7c6ae1791a30f0867e3b619d043c6b05171b3904c6c8000002827c4f83560b88db804c17200092001a017709896141862781bb85d46e81711b785bc6dc37c00316e002238000996f005e38200b96f808806c00001ac6e6275,
0x42f63421df8cf456434518a8d40f0e3440388d780de3301e10cfc76c33a1d80cdc21e35828b8d9c826364000001413e27c13d8dbc00a13d12004ec47e03c1a700e42be24114508fc51255e05715441d82461bd050448e14319704fc2dc316025906808a32206514a81802101a98c3c03810a001041c06810901e84346f6009,
0x42e236e1ab80849860982e301982ea0350b980987141632400340b241952c286442ee09918b012c8340451910328a540c01080d4c61e01c085000820e03408480f421a37b004812883205c1a5804096e3711a400549680161be0018b700111a7006c97401e1ad00c835836b26301d80d80000358dccea635f0bc8d18e3e357,
0x400006b1b98efc67a2b21a281bc6600711af000000a09f13e05c46d832b13b0db027438712303f07100680b9898427a0ff0a185bc9180de23e02942ee35413c80e4ea635f0bc8d18e3e3570d58da40002ae1c789f00da27a2c805bc6e834e01e86a407232c226040448c37a09d0e1c28224609e83fc28616f09f85b42dc001,
0x46e81771aa09e40722730a896446f027b1b781b000006b1b98abc1f61ac1b58e3805c5ca05a09fc6867871a205e468c17b1a101bc6600711af0f0867e2b21a29eec65e000002827c4f837700689dc10027511c89fc6867871a201c46bc00013e09e84e42780b98db81305c6033130804238a04b0d586dc48e08406b06d606c,
0x483205c1a5804096e3711a7006c97401e1ad00c898c0761a38e504f837703600000d601824080d46aa06c0d60dac9820752e200a071034f1be0018b700113a98d7c7603371590d1477a33c0378cc00e235e1e10cfc76c33a18a8d40e3e3570878d6000000504f85d427636c00689dc4742750e285d00021731b705c46d816f,
0x40b834b00812dc6e234e00d92e803c35a01906b06d64c603b09f06ee06c00001ac03037c00316e002248101a84ec6d87531af8ec066e2b21a281bc6600711af0f0867e3b619d0c546a071f1ab843c6b0000002827c2ea03c1b78d3807207e01e88548b008422584e062c04b20d011421400208380d021203d0868dec01204a,
0x468e2b21a2800035a27d0368d1868636f0b00ddc07e57e0a796cc68e34201880f06de3471ca01b000006b00c120406a4471ab0c3c0381ac1b58df000c5b800889f06ee2b21a281bc6600711af0ec066e5171b3904c6c81451b4000000a09f0ba8db072a0381a70c5809641a022842800410701a042407a10d1bd8024094419,
0x40382af07d8d380364ba00f0d680644c603b09ec11c316025906808a10a001041c06810901e84346f600902510640b85870fd0d2c0204b71b886b06d627c1bb85d46d871f1ab86ac6d27531af81bc6600711af0c546a010f1ac0f0867e3b619d1eec65e5171b3904c6c81451b4000000a09f0bb0d1c2c037701f95f829e5b3,
0x4a501111080d4c61e01c085000820e03408480f421a37b004812883205c1a5804096e3710d60dacea635f1de8cf05643450378cc00e235e18a8d4078433f1db0ce876033738f8d5c21e35828b8d9c8263640a28da000000504f8db00da55304909181f80381a7050c6cc03d0188d0c6de3471ca01b000006b199911c6ac30f,
0x46685171b3904c6c81451b41d4c6be3af19b0eb466a3bf19e80ec6b43151a8043c6b000000284f468e08422c81f82743951aa81b007034e26081d407a0312e200a068636f1c401a068e39403600000d601824605fc9020bb0bb0d1c4f83771ad00c869c01b1be001898c07625d0078b700112238d5862c04b20d011464011f,
0x40e235e000001427434e057157c2bc246122916817432206514a81802101a9842800410701a042407a10d1bd802409441902e00d80100391b18d2c020357010930c06e34501392c403234701292cc0341431b300f40624471ab0c3c03834301686b06d64af01182800120a503f92dc6e209f1b61c7c6ae0a31988ecc6703ab,
0x421a37b004812883205c01b00200723631a580406ae02126180dc68a027258806468e025259806828636601e80c488e356187807068602d0d60dac95e023050002414a07f25b8dc413e36c09e8d1c1463311d98ce075633428b8d9c8263640a28da0ea635f1d78cd875a3351df8cf407635a18a8d40e3e3570878d600de330,
0x421a37b2238d5801204a08480f420e034187807083205c38f8d5c07635a0a28da0ea635f1df8cf477a33c1d78cd875a3351d58cd01463311d98ce021e35818a8d40a2e3672098d900000051a383688a00930a00d3069837518c0840838173190047ca501111080d4c0d40000368e1462c04b20d011421400208380d021203d,
0x477e33d0a28da075e3361d68cd4ea635f1d98ce007635a00000f035a06b05084ec69c14d2ae86b448c13322c021027434e01b00200723630a18d9807a0311ab80846aa06c1a3809468a0271a180b498603726086d096601a258806495e023050002413e36c1a5804035836b05281fc96e371190047ca501111080d4c214002,
0x42de03813e823c4f21922cb04a89240d324300ecb140741c700b87040172e50184b7c05526380c897601b1ad825069e04c22f81648a603e1bf8048b7602c01b00200723631a5804096e01d0a18d9868a027258806468e02525980686ae02126180dc21e35818a8d40e3e3571d80cdc5643450bc8d182f63421e10cfc76c33a,
0x402a4b401b0d246c25b900304f069837d00c05043984810130d1c04a4b300d04ec69c3b019b8c546a07531af8ac868a1791a30ebc66c00001e06b40d60a113e05cc6a600208485c820e171086836421606b20d047883004a0040d9469001525a00d8b720061be80609020260b9000462e3880bb8d504ea1960b8842c2ea140,
0x42e00010a00d302de3870a18d9827634e0ba8d3c7120282e281582ee0bb24000606f80062dc00d896a0151a48d582e63533a98d7c2f23460bd8d087603371590d1462a3501de8cf000003c0d681ac14227c09e0d8c69814104104f46c244c1bb0d1c04a4b300d04ec69c3151a81d4c6be3af19b00000781ad0358284692356,
0x46ac3b019b8ac868a0000d680f00d60a11a180344ea0d713988e02e00010b783fc2783630b98d4c2ea34f1c480a0b8a05613b85404f20c313d8644b080b30bb82ec9000181be0018b7003625a805469235613f8d0cf0e3440388d782f23460bd8d08ea635f1d80cdc56434518a8d4077a33c00000f035a06b05089f0698247,
0x42b60370788d3411a34207012e40d24ae021829001209f00b12d402a3491bb114020844d08100ec6b43b419c8eac6680a31988ec066e3151a81d4c6be00001e06b414044609f8d3800a1410ee84fc3b813d0ed84ec3b41451b400002844641a18d0c00003c0d681ac14234c06209f06985840598df000c5b801b12d402a349,
0x40d406c1b1802007635a00000f006c0381ab003000a3470038d440000020040d3801003910d80dc1e23591398d081c04c50b292b80860a4004827c02c4b500a8d246ec45c0bc913410414000284fc69c4471c7850c6cc03b1ad0f0067c3ab19a028c6623b019b8c546a07531af85146d000001e06b414013c09d0d4c010039,
0x400058513d8dac1763151a800009021771ac8080426359000083041420e1080cc801e1b119906ac6d20000d6069835c1a20d206a06840010bd8d082f234600005c82ec1740b705c06ce0050a28da000014209d04f028013e1ac000821e35800004182141080860cc40120a319880001400a404f0cc00000711af01bc660000,
0x468a0001c7172c6fa0661590d140005c61c58df00502b21a28000b883891bd005c5643450000e08b7e3780098ac868a0001c016f46ee0121590d140005ba1bf8dd433a2b21a280006fc5bb1ba00185643450000df0b723730180ac868a0002db0dec6e203a1590d140005b41bc8dbc07e2b21a28000b643771b6064462a350,
0x466c00005092cc66a12c1d68cd40004b00528e180be3ad19a80001425b51c2806475a335000028496238407b8eb466a00004f92c4b6a3340218eac66800025702947060421d58cd00000a12d98e080463ab19a00001424af1c0812862a3500000024830380011104c6c800018700246fe07c2098d9000030f0018df805c2b2,
0x40004b804f8ce00fe3b319c000096c0a51c800b07663380000284b7638f00e8ecc67000005092dc71c0541d98ce00004b704f96ec66e0291d80cdc0004b50528e3406c3b019b80001425b825a0e2c0223b019b8000b7009f1c4805876033700012d013e33604b8ebc66c000259029471004d1d78cd80000a12db8e1c0343af,
0x498a0a519e86d877e33d000130814a39804c0efc67a00004f971c98633c02b0ef4678000050971472e0751de8cf000009f26097146761641dd8cec0004be0528ce825a3b619d00009760a51cb011076c33a00016f813e39400f0ed867400025d027c6720691da0ce40004b90528e4c05e3b419c8000b7809f1c900f0768339,
0x41481af1cf08f0f7632f0000ac435e39d07d9eec65e00015786b46881313c38d100002790bb8e701f47871a200004e61731bd8dece3e357000002021a39b0de1c7c6ae000004042c41e3410b38f20682000266829473422c1e40d040004cc04f8cfc1683c219f8000b9409f1cc81d878433f000131813e33e0b28f0067c000,
0x46ae0051a3800061e317105083041e3491a49c7c6ae0051a3800061e313105083469034838f8d5c00a3470000c3c62220b1d003fc2f23463a98d7c00027c0b784f473e13338f8d5c00013b0a1042c48c36911e9d4c6be1791a300003582b013e0d141f81ab1b49c7c6ae0000a105d855c27a1230cbc0662b21a29eec65e000,
0x407834909e8d186b61791a300002ec47b1b30d98ea635f00000f02863701b91d4c6be00001e0c386863601b81d4c6be00001e0d2c68e0371af0d800e235e0000df86f03881bd05d80da35d1ae9c7c6ae00018700206583551aa81c46bc0001bc80247041770838d2c6960711af00006ee3791bd8dfc70e59d1ca0d2869471f,
0x427045301f000035a0a009d80dc68e38c2098d9028a3680028d1c00e35100000f46843571c51c7c6ae0000830c3841c2101af8de4e3e3570000c5863630e0858d406ec7531af8c546a000001e0d248983611b29c7c6ae3151a8000027603c1a2002069235a1b100ec6b400009f80f06943491ad8d84ea635f18a8d40000346,
0x47344cc0a38d8024a4641a1850c6e00a11a604ec6a200001e06b40d60391998d642ec33324000602ea34f1c48de86f83732e28cecb7038904f0cc014a39a26001b09981471aa01f86c012501c0d5806e34722c02108c83430a18dc014234c00000f035a06b09d8d4466009f19c82947104bb00d92cc1c834f0260d1c42844b,
0x41e2451041911c13e13c1a980000781ad09d00dc14034c1b100000781ad0358ccc66009f19c02947204b902792dc17e34d0498d2c42e0361ab00e4666451041913c20613c1a984ec6a20a11a600000781ad0358d886ce16f01c05dc6b217501a85cc04c48601d92000303821bc0df06e61711c896f87285b81c482786600a5,
0x46b613d1a311306c23481a88d2c02034701292dc71c4b319a850c6e006c1b181ac66600001e06b42740a11ac8dcc6fa0d02dc0e2cb0a0c425a805490235913e0d504f239c0bb0d746fe3752dd8e3c6f236f2da8e1471237a2e28e5c6f63712db8e1c0001ad0368284690351198027c6700a51c192e409e4af0700d34126343,
0x42dc2782400d186d658406809e86dc2731bd920404c1721b385dc6a817508489e43fa48f04b164c2c638b1be05bc73e37c1b9971c6781711c889f472a5b81c482786600a51cd13080424cc0a38d5819c36009280e06ac45a05d00dc69813c1a982846b24641a1850c6e006c1b181ac66600001e06b42743351ac050410413f,
0x46fc04019182b86340ed1930538b0c0651230cbc4ec3521578d106f83732dc0e242ee35413c80e4b22053000050835a06d01c827c7105572b189f02e455e13d0d406621090e9041c10242a065800869c10d1cd842c6a00091bf800064e31b18b0c3869836e13d8dac2e43672c203402e20a70bb8d5000006d1be85d04e427c,
0x410845f02c84e866a00001e06b414034c1a7000c1960090d190ac10241c0e8000064e3190838d1069c0030ac002434041d05c10542e000018c8c402123370d00020736415126000062010d1978cc4212172083894421a0d908581ac83411e2130af48303800040d3800637e1870d3062e06d2a9824869601025b8cdcb74375,
0x414a27d05789cc0f61751a796440a647d07996040ce56209215582ba3891bd0de46de38e1be8d6806434e00d8e006ee37c1b997146765b519a17287324c619f12e86725bc1c916e071209e19802947344c003612c004e4cc0a38d500fc34403e8d8024a0381ab00dc68e4641a1850c6e006c1b181ac666448023114c07c458,
0x414034c09d0cd40d83630358ccc00003c0d68cbc31c2101af948834830f1bf083c6820021a70c681da0090d009186d241512584286621071a2042466e10d1978c443f03180628c9853e27a1a8157c2be357010930c6785c61be165825638a04b16201a4493085923821048501585c06ce173013120068c1771aa09e407216f,
0x46ec21d23d05e821606b08683648303800d1822834a08b0d4823096c36d04f8cbc61c37f00006b001206d0bb8cd06d44b819c12d066c0000d60c3c13e32f19780000781ad19985e861c37f0bb0d748f621d0040d6871237a1bf8dd46f63711bc8dbc68a0271bb8db06903512e28e5cb7638f2db8e1cb6a3852588e10b66382,
0x47141e82610e6071a1462628cf472a0e92668e684f83451588e7435c3420d4823034a08b0d1822834e0892570e0c1483300508e3896c36d04f8cbc61c37f00006b001206d19882e08382b80840cc46322650838d2c90a2221c1879070210f1bc038835c3420d381dc97639625c8e4c9603860520cc01423821558460b6436c,
0x417c37e0870ac473a1ae1a1069c1124cd1cd12f86744b21c412c070c4ae1c182906600a11c706a41181a5045868c1144b61b6827c65e30e1bf91906861431b806b466600001e00246681f71a18d70afc21e23d8d982ee3341bf04386fa0aa25a8e346ec0be1bc03889603861bd03949643881c0843c9723931c303a097c33a,
0x434605b0d2816814a38d0d4812034e04725d0ce497033825a0cd80001ac04f8cd40ee1a61a102906601af087028471c1a904606941161a304512d86da2ab10516ec6e80000d60df813c32f1af0d283f434614c80d86ac58616b96085aa03909281a86c636115001b466259d1a509f068a3950748e181d037a0728de01c4376,
0x41520021a712641ec00919880003583940bb81b466e2c201e0cd8684333000111c66835701e0cd800034219988780d83632bf87dc0d605113e0d146ec0be1588e7435c3420d3822495c3830520cc014238e0d4823034a08b0d1822896c36d04f8cd468636023d8d3461e37e0010d380123340d68ccc00003c19b0e7835c342,
0x49041af23d01440d43630368cdc2ec35c1ca83a471a1461c507a070c0e81c0843c6f40e51bc03886ec0be1be82a84223400d70d0834e0892668e6898a33d2610e6097c33a25c8e4c96a38d2590e209603862570e0c35208c0d2822c34608a0520cc096c36d04f8cd414238f2dd0dd46843330000dfc3583311aa8c3c6fc32d,
0x499a1e925700b414a1321b08cd068433301e0cd80001ad1988cfc13c33026687a414a1320508e3c3583312dd0dd46c233401e0cd800037f1990b440783362320cc800036119a0d5465a260004890461e2550a10d0c0783362238cd00004641990d2441c3321068d204163a018904f462013c18b05f461c34d23f05888f8161,
0x11978dfc6641ad198827c6600001998cd435a331000027c66033004f8cfc142381]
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
    (rowVec 5 10) (rowVec 5 11) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 6 12) (rowVec 6 13) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 6) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [2, 3], Gate.mk GateOp.or [3, 5], Gate.mk GateOp.or [2, 7], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.and [4, 9], Gate.mk GateOp.or [6, 10], Gate.mk GateOp.and [0, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_71551__k7

theorem PEqualNP.Outside.V_meta_71551__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144132319891988480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144132319891988480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_71551__k7.upper, PEqualNP.Outside.V_meta_71551__k7.lower_0⟩
