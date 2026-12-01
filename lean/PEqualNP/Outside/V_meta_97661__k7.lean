import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97661__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282366920938463463374583245746257920 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18446744073701197952 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4294965416 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (63656 : ℕ).testBit (tableIndex x)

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
0x400000000000000000a705302940780000520000000000000000000000000000000d6000000000000000000000000000000000000000000000000000000000000000000a30510000000000050828000000003500ec13e06900001a00ce03a04f000000000000000c8000000000027409406600d0064002013008000800a004,
0x4000000000000000000000002b0000000000000000000000000000000000000000000000000000000000000000000de06e01980000000000000000156000000000015400001e80940da06c000000000000000001400000000000000000000000013c000000054813809a04c0258000000000000000000000000002a0000000,
0x400001203981c8000000000000000001b0000000000008000000000000001a8000000000000001c000000058005006802a01480a004e00005780000000000000000000000000000000000005700000000000000000000000000000000000000001c404c00000000000e0000000000000000000000000000ad0000000000000,
0x400000003b000017000005b82d8000000000000000000000002d4000000000000000000000000000ea000000000000000000000000000b4000002800000000000000000000000000000000000000000000000000000000000000000000000059800016402b00000000e8000000000000003e00000000120000000000162000,
0x40000be000000000000000000000000000000000000000000000017a0bc03d000000000003c800000000002980fc00000000000000000520000000000000000000000007803b82ec00000005d00000000510000000000000000000000000005c8000000000000000000000000000000000000000000000000000000002e000,
0x400000000000000f80000000000000000000000019e000000000019c0cd03d8330000000000032c0000000000000000000065000000000000000000000c9000032018e0c6062800000000000000000000000000000000000000000000000000000000000c4061800018400000000000000c1000000000000006000000000bf,
0x400002c0000000000000000000000000000000001b00d706b035400000000000000000000000000000000000000000000000003501a600000003481a200000000000000000000000000000000000000000000000001a0000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000380000000000037c00000000000000000000000000000000000000000000000000000000000000000000000000007000000000000001bc00000001f400000000000001ba000000000000001500000001b80db000000000004100000000000000000368000000020000000000000000000000d9,
0x40000000000000000000000000006c00000000000000e700b039800000000001f80aa0000000150000000000000000000000000001ca000000000000000000000000000000000000000000000000000000000c000000000000000001c8000000038c00000000000000000000000388000000000000000000000000001c2000,
0x400000000000001e0000000000000000000000000000ef040800000000000000000000000770000000000000000000000000000000000000000000000000000000000000000000000000ed00000000000ec00000000ae0eb00003a800000004003a400000000000b40000000740000000000022010c00007f00000000ac042,
0x41fc00007e80001f801f000000000000007d8168000000000000000000000003e80b2000000000000005807c80001f000000003dc1ec0000000000000000000000000000007a800000000000000000000000000000000000000000000000000000001e8000000000000000000003cc06e0f200000000000f10000000000000,
0x400010a010042400000000000002100000000000000000000000000010700000000000000000000000106000000000000000000000000000000414000000000000000000000000000000000000000000000000000000000000000000001040000000206000081000020202e000000000000008003fc0000000000208000000,
0x4000000000000010c00d088000000010f000000005e000000000003c021000000000000004280300b80000000000000000000021001605b0000000000022087000010600f022800000010d000000000010c0000000000000000000000000000000000000000858000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000003100000000000300120224000000000000000000008a845000000000000000000000898000000000000000000000008904440000000000000000000044003800000000000000000000000000000000000000000000000000000000000000000000087000000008c000000000004605d,
0x400012800000000001270000000000000093000000000000004940000000000000000000000000000000000000000000000920000000000000048c0000000000488242000000048023e11e000000023a11c000000023608a08d0464230117000000000000000000000be05e000000000011600000000000000000000000000,
0x400003903181880c206004b825812a094049824812213d09e0000000000000000000009004784ec27413904704e011a08c02484dc09008b001800000013601c04d4268133000000026413109804bc0000000970074022047000000025a12c00004ac00000000004a8000000000000000000000000000001290000000000000,
0x4000099000000000000000000000000000000000000000000000000000000000000000000a88540000000000053c00014e04c01900000000a6853029614a000000000000000005240000000000000000000000000000c1480a3851828a144000000000000000000002861420a0800028013f00004f80000000000000000000,
0x82701360000000000000000000000000000000000000000000000000000000000000000009a03280000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x423a4be0a9000058615808d92f82a4000160855c1124be0a9000057e15609a177c2a200010185542665df0a88000276154099177c2a2000035854c2565df0a8800097c15208c12e822e25a00a92f42320060960a301f04bf04495e806e0380968af821a5ac09a81a82624b308d12d42384b708f12e423e4c10908000bbe151,
0x4af403715f85580d615309d85505ac160160855cbbe15100016b43ee15209512f82a400016e05882524be0a900005b416109412f82a400016b058024e4be0a900005a815f09312f82a4000169857824a4be0a900005a215d09212f82a400016785702464be0a9000059015b09112f82a400016385682404be0a90000588159,
0x45881592ef85440005ad0fd859000013101384bc0c638601081b000206701101a41081350a084cc27e45906e91481b213902384dc00457a01b87dc2a413b0aa0afc2ac06b0a98b202b62c30ac177c2a20002d687e42c60211c380980d800109700000ce02f034820c26a14009984f826213d233838c8a00d809c811c26e002,
0x40ce01d22f03788aa0db0fe01943f61640fc858c3ee1520ff822826e00210084d82720472bd00dc27615415f85580d6153167857058815910185540005ad0b28000266028098825c25e0631c300840d800103482140ce01d09a85088ac0dc22a836827204709b8008af40370fb85483f216309d855057e156035854c58e15a,
0x42c81070b1800051a03a01a859c0321cb06b87241ac1c706a87141a81cf0b2000039843a0aa81943fe1470fe85183f61450fc85103ee14309c05204061552ef8544b5a16500008002cc1302d685940001cf0b204bcb5a165000041c2c612e2d685940000390a9000026a0290998534262097097818c70c02103600040d2087,
0x46b60fc01b001006a16715582e45460b714b82c85260b001d854074a1161ce82207220861c684385180af0360014b5a165083858c07215216e05885a815f164056c5881592ef85444001660000e1c27216801c0730032104009072c18e1c9063071c18a1c5062040c09a10102603fc0960fd02510701ec35407a96b42ca1cf,
0x41961c706887141a041c064108819a434069841c2c60390a900004b628c1308a4c52e27315289e45561cd0b4804820614c080852c1fe14a07e852420e163000071038c1c80e5041007616708600e807037205716b42ca00013c8aac39a1050aa80e02080120e6055420606f08081b41fe06c07e81ac87610b1b5841c6be101,
0x406232302480d80080ca00780d403e0d104d033c0c80cd04c0db404a356027001c08c0d300815ec0042600088e300402a400b919805e2c10ab88002cc0390a90b582c02c40ac800026e25b033873020803a07e85540240fd01283fc06410301e040404836c00f8d7805a35a00f00d000803b0b384142aa03707b872c0f41c9,
0x40ce10401d03fc2d60180cc81dc32e0760ca82e87d40e5002000c0060540c9812064604912d00cc00e0460cd8070af600209b0000266028098809c26a029097809827216809d8550000387004032c2d400f0668278196068000034819c0d0194059c06825c01a8e240b4004001914007e009016000c0a828e02c0ca00d0324,
0x46be0321ac013c00e0460698040af60020e685a44b403314680ac89e044130004471802014900508a801d14b006c8b0022139005873c023152005c8cc02f13c014026c00009980a026202709a80a425e02609c85a074805d155014c8d805e161856040016601c85485b816209d85505ac160164056c58815915f8558000387,
0x427615416b058059015b162056457e1560000e1c0ce10401d05b41fa42303d00d80081ca00c80d403c1c9049071c1221c50480d6c0480390a9073c2c85ad0b280005261cc01d04042d8003002810400605419300e464609c066003c19616a00480b065016712f806871605b229010052005901b001006a02d068826c19e099,
0x40ce1040aa80643960960e4825438e0940e2824c20401208085b01fe16b07e855439a16912d00cc51a02b22781104c00111c6008052401422a007452c01b22c00884e40161cf008c54801723300bc4f005009b0000266028098809c26a02909780982721681d20174554053236017839e1642d6859420e16316e0588400166,
0x4046458011115003a38c010113c08806600081b429c25a01984d80001390b401a401c13501484cc05013101384bc04c1cf0b216b42ca2000b30b702c42d60b00b202b62c40ac8afc2ac06b0a984ec2a80000ff0e1c2d6012081813420204c07f812c1fa04a1aa015c07416d14680ac89e044083858c57e1561000598000387,
0x40e41330388e7804639002e115003a38c01000e80701cc00c87140be1c703007240c21cb03104ec2a82000b30b582c02c80ad8b102b25ad0b2873c2c800009c04140ce16200c872c0c41c9030871c0c01c502f84102aa1cd0b48aa80a62780280a9002e27200b0a5803629200a098002228d01591b00bc3a402e919805e39e,
0x4266008098801c25e00614680ac72e00d1c7803071600b1c4802889e08203400040ce16201d00e03980190e581883920610e3818038a05f09c80140da02109d8550400166167857058e15a161856058215715f85580d61532d6859439e1642ef854400038608285a402226105484d800035b04084bc0ea1310398a48028135,
0x41fe06c07e81ac6d61081af840c6b6081151038852c01b14900508c811422c00888a801d03300040d208222700ac51805703680846aa16d08285a420e16310005985a815f164056c588159035854c57e1560000e1807616e009040c09a10102603fc0960fd025041c2c60000820d542da01312d02a026c0001aa015c26a009,
0x41443390788cb41d800013289c41a432800485c42ce0cf05003440d432b0740cd410000006909b065026200285c000600301b001406a33b01d8c900620ca00783342da00901603440d20cf01d00004c226513980181a425c12f0ca42de00300183a800a041196828464c039000099400c25e00403342da01208181bc20206d,
0x48c211014f0414730074217033c400166168857400006709b873406e26d0b881005200fa229816c8400ca1c50068400166161856000006709b873406e25f0b7806032a0510cb80f83320bf0c982f87de0551f8039c7fa0ee002000c012171001810865216f00009844ca27113980181a419a12e09b04bc1720b383441460cf,
0x48b0022152005c8cc02f083858c5ac160100059859015b162056400010403380d42de03f228816851c0f91c400d083c0c912e05c84da17112f85bc4c00111c600804c802a1c801704e00b51ce044c4e40161cf008c1a60100cd8070af6002100059858215716b05805a815f164056c588159000019c26e0060e680dc2e60e0,
0x407e0ca0078ca02ce28e02c03441340cf0320334130356027098002238c01009c802c39e011834c02057b00107342e600700a896c02603600200d42de03b0b70e1c2aa2c10ab88002cc0390a90b582c02c40ac80000ce10409b83f42e201207e80941fe03208180f02020241b6007c6bc02d1ad007852401422a007452c01b,
0x426607101a85bc20a1621cf008c8b00221c801708a801d1c6008058e15a10005985a615e0e785905861582d6859420e16301c854827615416b058059015b162056400013803385d00321cb04b072412a1c704a07141261cf0b216b42ca00001d073020617201a801000625d01a000c06c38902d0cec0763240188024058450,
0x43900191c5816c01202c231038439607b2290100650167150041884c10214801641a209b067826438e13c0e284ec6d00ac1af80c86b004f07f004820617207e85c420216c0e685cc33601c069804000e01501b00104e401613200a84c00112bd80084b601301d85b826c0001c3855425e07514b006c262073149005026a072,
0x42d23870070a3c07e4510418a440804530420a540f84570428a741be45f043841c2c62cf0ae08002cc2c70ad0b0c2b02c10ab8afc2ac00003480dc2aa0180cc830032a0510cb81e07fe0ef1f781547e607f002000c4c603d00180d871e10f0c9812067603b22b01f019400f14a03fc19a16d13782d08480ce12f8068736112,
0x40763240188c8c09225d01a001c02a25b0098e1c01c13600004cc01038f00604d401239700684bc00c38900504c400e38b00581a00020670ba04e400a5df0a888002cc06b0a98b0c2b02c10ab8b3c2b82c70ad04ec2a82bf0ab00000d8273065857802410305584041540ff02783f409c3650820d741fc35902c8d5c0b0105,
0x44c20420e6019065203a08285a4af600209b00002660081c7803026a0091cb803425e0061c480282620071c5802c06800401d85b870e00e01b85540d000103385d027200510005985881592ef85440d615301c854857e1561618560582157167857058e15a09d855000006c07e800c19e162001800c06c00501a80241cc33b,
0x402c13600004cc01038f00604d401239700684bc00c38900504c400e38b0058e7806046700b8a9403e03400200ec2dc38700700dc2aa068000819c2e81390028db404a5df0a888002cc06b0a980e42a42bf0ab0b582c02c30ac0b042ae2cf0ae0b1c2b413b0aa00000d80fd004000c2d801414983ec8a802e211833071a011,
0x402057b00104d80001330040e3c0181350048e5c01a12f0030e240141310038e2c016068000819c2e8139002977c2a22000b301ac2a62c30ac0b042ae2cf0ae0b1c2b413b0aa0b442ba000036032800a16200c066411e197047034001e0cf0b1065418619306103341484020790ce806c0d3008066c03857b001032c2bc272,
0x400c38900504c400e38b0058e7806046700b8a9403e03400200ec2dc38700700dc2aa068000819c2e81390028db404a5df0a888002cc06b0a980e42a42bf0ab0b582c02c30ac0b042ae2cf0ae0b1c2b413b0aa00000d80fd004057401e0cf01d03340720d10350ca02e03270208cd410025f00d098c07a26d03a0e642220d3,
0x426a0091cb803425e0061c480282620071c5802c06800401d85b870e00e01b85540d000103385d027200516d05845ac1601000598bbe151035854c07215215f8558586158160855c59e15c163856827615400001b01fa16c001800c2d800700a896c0260050b1032c2bc27200b04d80001330040e3c0181350048e5c01a12f,
0x471200a098801c71600b03400040ce17409c8014bbe15110005980d61531618560582157167857058e15a09d855000006c13080242ba00f066829c1a20a6067829467e0f419d83cc01015d06585784ec0b813900587441151cf00c08d60e4233805c55210a152807c6e20ad1b680941a60102bd800826c000099802071e00c,
0x426c000099802071e00c09a802472e00d097801871200a098801c71600b03400040ce17409c801401215d2ef8544400166035854c586158160855c59e15c163856827615415f855800006c130834019c3270b0859c1a2067067819865202c19301f84be01a0698040af600209b00002660081c7803026a0091cb803425e006,
0x406e15503400040ce17409c80146b6024100059859015b0e785905ac1602ef85440d615301c854857e1561620564586158160855c59e15c16385682761542d6859400006c080832c2ce0180cc814832e03e1f8010c32a08c0c9822c004003066003c00a04106582744be01a00380544b60131c380381a60100cd8070af6002,
0x439a0d20ca00608681090cc814832e03e152005c7e004323300c00040031cf805800a0350c981204e615e19200c44ba03400380544b60130cd8070af60020e2824038e0910e4824801215d130004426c000099802071e00c09a802472e00d097801871200a098801c71600b1c600b88aa014149807806800401d85b870e00e,
0x472e00d097801871200a098801c71600b1c600b88aa014149807806800401d85b870e00e01b85540d000103385d02720051ad809000a162065859cbbe15110005980d615301c854857e1561620564586158160855c59e15c163856827615400001b02020d00b2006c8b004514b840072202a21381ec4ca0560e500647ea079,
0x400c38900504c400e38b00580d000803b0b70e1c01c0370aa81a00020670ba04e400a2c40ac88002cc5df0a881ac2a60390a90afc2ac2c30ac0b042ae2cf0ae0b1c2b413b0aa00000d81010b080e419800f19385841a60102bd800819e03a194010800400300380544b601300485744c001109b00002660081c7803026a009,
0x4276154164056c00006c08186542ce00f06784dc19604806980401a216400015e80100cc0c98594030199047865c11c19509d064c27219b00e0000af400806885900d20d00b20ca008400200180142c40cb0b380242ba2600088e3005c45500a0a4c03c35b012001c02a25b00984d80001330040e3c0181350048e5c01a12f,
0x400e01512d804c4c802a1c801148b201b14b80b46be06e00485744c001109b00002660081c7803026a0091cb803425e0061c480282620071c5802c71802e22a805052601e01a001007616e1c3803806e15503400040ce17409c80146b603c2ef8544400166035854c07215215f85585881591618560582157167857058e15a,
0x42e000300281fc0060431f901e07e203e13180f400e01512d804c70e00e09b00002660081c7803026a0091cb803425e0061c480282620071c5802c0d000103385d02720050048574bbe15110005980d61531618560582157167857058e15a09d855057e15600001b04c21970b7800c00605600281547ea0791f701444be01a,
0x405a29300f0d7c0dc35b01e097c03426b059801c02a25b009866c03857b00104d80001330040e3c0181350048e5c01a12f0030e240141310038e2c01603400200ec2dc38700700dc2aa068000819c2e81390028b202b62c40ac88002cc5df0a881ac2a60390a90afc2ac2c30ac0b042ae2cf0ae0b1c2b413b0aa00000d8103,
0x470e00e03400040ce17409c801420216107e85b02061702ef8544400166035854c57e156083858c07215216b0580586158160855c59e15c1638568276154164056c00006c0040564006005076800c0863fa05e8fc40a419800c065c2de1950b3864c2ca0cd0b680242ba26401509800223900228e3005c45900d9154028297,
0x432a08d1fa015819c00f0c9859400400306685b41a216412f806800e01512d804c1a60100cd8070af600213200a872004522c806c52e02d1af80c800a16206585784e401609b00002660081c7803026a0091cb803425e0061c480282620071c5802c73c030233805c54a01f01a001007616e01b85546da07007f004820a169,
0x420216107e85b006800401b85541a601013180f44be01a2bd800826c00009a8024266008098801c25e00601d85b820a1691cb803471e00c1c5802c71200a1c380380d000103385d027200516b0580400166083858c07215209d855059e15c1638568586158160855c57e156035854cbbe15100001b02ba0180cc82f032e138,
0x42b20291c305440001350ac00a070c15100004cc2ae0271c305440001310ab009870c15100004bc2aa08816a057c0d815d0000e742a6086164056c0d815d0000e442a402115f85580d815d0000e182a200f066827c1a206706781986540e919301f801015906585784e40161cf00c08ce017152807c6da07007f0048206170,
0x42b20102bd85500000d30ac0118af6154000001c2a60b61ce854c26c15b00009c42a40b11c8854826c15b00009942ae14f036057426c15b00000242ac0331c3054426c15b00009682aa08a0ff056800057b0aa0000276154099855c27215909a856025e15509885580001360ad85ac70c15100007f82b41681c30544000139,
0x432615b0ca857032e15100006602a800300283ac00607d1fa02ec7d6076004855800e153132855c4b4155000065c2a200f067823419a08c068854419615a0698560af615400485580001950ae059419a08b0048558af6154000064c2b61642bd855001215600003442a216a1c30544012156000032c2b401c2bd855000019b,
0x40060070a980242ac0050a8800c2a80000a903c04e2152200055c0000050a881f44b41551f585440000030aa030433015400010002ae0770cc05500003eb0a88060336159]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨4, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 0) (rowVec 5 16) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 6) (rowVec 6 7) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 40) (rowVec 7 41) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 7) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 4], Gate.mk GateOp.and [1, 2], Gate.mk GateOp.or [3, 4], Gate.mk GateOp.and [5, 7], Gate.mk GateOp.or [8, 10], Gate.mk GateOp.and [9, 11], Gate.mk GateOp.or [6, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97661__k7

theorem PEqualNP.Outside.V_meta_97661__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374583245746257920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374583245746257920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97661__k7.upper, PEqualNP.Outside.V_meta_97661__k7.lower_0⟩
