import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101744__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282346558989998620985657050695467008 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18441940234391257088 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4205508608 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (60128 : ℕ).testBit (tableIndex x)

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
0x400000000000000000ba05c8000000000000000000000000002200000b8000000016e04d05b00000000b50000000000000000000000000000002d00000b301c800010e086019021400000004202c800000000000001060b10000000000000000000000000000000c400008204082c0060080008806c008017006002c002002,
0x40ae056045800000000000002f80000000000000000000000000000000000000000000bd00000ec04600000000000aa08a01000e800000000000000a8000000000000000000000001120bc0000000000000000014c0000000000000000000000014800000005d81440a004f027000000000000000000000000000000000000,
0x4078000000000000000000000000000000000000000059000000000000000e0000000000000016000000006180a003002701300940480000610000000000000000000000000000000000000000000000000000000000000000000000000c104600000000000000000000000000000000000000003000000bf0000000000000,
0x400000000000000000000000000000000000000000000000000a800000000000000000000638000000012000017c000000000000000008d00001780000000000000000000063000000000000000000000c5000000001000000000000ba000062000000000702e00000b6000000000000002900000000b40000000000000000,
0x4000000000000000000000003341980cb000000000000000000001220000000000000000000000000000000000000c009000000000000000000000000000000000000008f0650324000000064000000003d0000000000000000000000000000000000000000000000000000000000000000000000000000000000238000000,
0x41b400006c83601ae00006b00000000d500000000000000000000000000000000000000000000000000000000000000000030800000000000000000000d4000034c1a40d106800000000000000000000000000000000000000000000000000000250126000000000000000000000000000cf00003380000000000248000000,
0x40000140000000000000000000000000000000001c80e3071038400000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000025800000000000001be0de000025400000000000000000000000000000000000000000000000000000000dd06e036c000000,
0x400000000003b400000000003b000000000003ac000000000000000000000000000000000000000000000006800000000000000001d4000000001400000007480001d000000000f800000000000001ce00000000000c60000000000000000000000000006200000000000000000398000000015800000000000000000000e5,
0x4000000000000000000000000000660000000000000015007025c00000000000000820000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000064000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000019,
0x4000000000000013606600000000000f700000001ec00000000001ea065000000000000000003d0000000000000000000000003cc00000000000001e40000000000000000000000006804300000001e200000000001e004200003bc0000000000268000000000000000000000002641300ee00000000000000000000000000,
0x40000000350000000000000000000000000001a4000000000000000000000001a00ce000000000000001d07d80001f400000003e41f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a09c000000000000000000000000000000000000000,
0x420c000000000000000000000000000000000000000000000000014009f000000000009e000000020a0000820000206045000000000000000004080000000000000000000000000000000000000000d80000000000000101000040004204400000001fe00007f00001fa01a000000000000007e01ac0000000000000000000,
0x4000000000000014802c0378000000000000000000000008501b8000000000000000000002381b40000000000000000000000028c06c035000000000000908480000440a20230000000108000000000010700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1,
0x400000000000000000000000000000000087800015000000000000000000000000000000000000000000000000000000a7024000000010e000000014c000000000003c013000000000000005280dc00000000004340000000000000000000000000021800000001c4000000000005802010b00000000e0000000000001400f,
0x40000000000000244000000000000000009080000000000000480000000000000023e000000000000011e000000000000008e847000000008d800023400000004642300000000000000117000000022c11500000002280a9089844822211000000000000000000000094049000000000000000000000000000000000000000,
0x400004c03e81f00f607a03c81e00ee07603a81d00e613509a00000000000000000000133099000000013100000001580ab03904c009612f001800000012e01c04b425812b0000000254129094049c000000093007c00c02e00002a805a12500004900000000000000000000000000000000000000002460000000000000000,
0x40000ae000000000000000000000000000000000000000000000000000000000000000000a50524000000000052000014705681f80000000a30514288143000000000000000005080000000000000000000000000005e1410a004fc27c13d09e0000000000000000027613a09c800027013700004d80000000000000000000,
0x10a6000015e0000000000000000000000000000000000000000000000000000000000000000014b03f80000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x422c4be0a6800058615308a12f829a00016085481504be0a6800057e151096177c29800010185402565df0a6000027614f095177c29800003585382485df0a6000097c14d08892e822025a00692f42240060160a301f44bf05415e806e0380928af82105ac09681a82524b308992d422a4b708c12e42344c108e0000bbe14c,
0x4af403715f85440d614e09d853c5941571608548bbe14c00016b43ee14d09192f829a00016e05742444be0a680005ae15c09092f829a000169856c2404be0a680005a015a08f92f829a000167856423c4be0a6800059815808e92f829a000165055c2364be0a6800059015608c92f829a000163855422e4be0a6800058a154,
0x458e1552ef85300005ad0fd857c00613101204bc0fa38600401b001406700481a408c13509c84cc26e45907391481ca13902504dc00457a01b87dc29a13b0a78afc2a206b0a70b202ac2c30a9977c2980002d687e42bc0081c3808c0d800a097000c0ce015034828826a13809984d826213522d83a48a00e409c812826e002,
0x40ce00922f03a88b20e80fe01fc3f615f0fc85783ee14d0ff84b826e00210084bc27204a2bd00dc27614f15f85440d614e167856459015610185400005ad0b0000c26602509882b025e07d1c300200d800a03380740d20a309a84e88c20ec22b039827204a09b8008af40370fb85343f215e09d853c57e15103585385a015a,
0x42be1070af000051a03a01a85880201cb07187241c41c707087141c01cf0af800039843a0a801fc3fe1400fe84fc3f613e0fc84f43ee13c09c05044061502ef8530b5a16000008002c21282d685800001cf0af849cb5a160000041c2bc1262d685800000390a6800c26a02609985182620ac09781f470c00803600280d20a4,
0x46be0fd01b000006a162155831c53e0c614c831052e0c301d852474a10f1cc843472610b1c884285180c203600b8b5a160083857807214d16e05745a015a165055c5901562ef85304001610000e1c272163025873002010400b072c1a41c9068871c1a01c5067840c0a010102783fc09c0fd02690701f035407b96b42c01cf,
0x438a0d920e034c85c0de21303608500dc083857807214d000096c51826514b899c53226d14f89e45561cd0b2005820614508085101fe14307e850820e15e00007103941c60e4041007616208380e809637206096b42c000013c8aac39a1050a8012c2080160e6054020605607f80e820208907e80e48761061b3840c6c2100,
0x406c000065002c06a02006882b819e07e06682b46c20221ab014400e02d0698014af6002132001872000e14c00308b4015160854840016101c8534594157164055800013712d819c39810401d03f42c401608081541fa02208181501fe01f1b301106c00201af006406800001d858820a15001b83e43920940e383543960da,
0x40120ee19b02dc6560b1066002c006041067821419608400000181a426506809884dc32c0b300403920940e5835885c10421303f806c00001a806438e1340e284cc6ce08a1af807c39e15f01c8534b5a1600000a5c53e1cc01d03fc2ca01b12e00c871203400200048a002a0048108006040147019865808419200c064602f,
0x45a615b163855440016101c853439e15f2d685805b815d09d853c5a015a165055c59015615f854400038703384100741010b4006833208e0cb832432a0c81f50258008001001810032607119180bc4b401700380b433601e2bd800826c003099809426202409a809825e02309c858c27614f0000e1c0100cb0b3800400a065,
0x486009501b000039401001a81101a214b0e481d038e0730e281c86ce0551ae014c00e02d0698014af60020e685904b4017146804c89e045132001872000e14b00108b0009133001c72400f14c00308b4015136004473001214f00608c001d13c00f026c003099809426202409a809825e02309c858c74804815500fc8d8049,
0x400613301284c404813501304bc0461390b18e900902aa01f91b00921cf0af96b42c01070af0b702ba2000b084ec29e2d00ad0b282ae2c80ab0afc2a20001c3819c20803a0b3800400a0990018100654083191820019c00b065859c01204206680c465816613780a44c60281cd811c71e06e23100f88ac03d150027c52806a,
0x40a010102783fc09c0fd0268d5003803a0b38a3402644f022841c2bc2bf0a888002c20001c3819c208162008072c0f01c903b871c0ec1c503a840802c1010b403fc2ca0fd0b107342c825a00b8a3402644f022899000c3900070a58008458004899800e3920078a6001845a00a89b00223980090a7803046000e89e0078136,
0x453c018136004453000c133001c52c004132001851a0132360124748048230007473001222d005472400f22c002472000e22781140cc00a036851c4b401709b000c272163034828426a0260998094262024097808c39e15f2d6858040016116e05745a015a165055c59015615f85440d614e09d853c0001fe1c3859c02c103,
0x42980001c304142a003c13c854026c00315500fc26605e097817026a05b09881688d80491d201207300121c9003c72000e0e6004038a0790e381e839207b0e581f027614f10005845b815d16805685941571640558b5a1600e7857c000138082819c2c40100e581f039207b0e381e838a079082058839a16415500fc4f003c,
0x41fe04e07e813420e15e00004106aa15d01389681741360018d5003813502e84cc0b213102c04bc0ae28d0098e5c06c38f0158e2c0d838901a913c042068005019c2c403a02587300201cb03e07240f61c703d07140f213901701b401013b0a788002c22cf0ac8b1c2aa2c30a98b042a42bf0a881ac29c5ad0b0073c2be5df,
0x406a1cd1360598002005079802402833205a0c8c1020d00b3000c08200700680004b426213509b81a426519605a0002003019801406432f01c0c900600ca005833c2c4009021034410c0cd01880004b826200303484ce2651368cb42c8001001819000a09919a8130654083000098800c26d004033c2c4016081814020204f,
0x472200613285a44d816612e806c71203513180a071e02b135823072e03613780a47360a60698014af60021000584590156169856c59e159163855458215200001a426e03512d099c39a1640b20cb02d000700680004b425c13109a84dc0d213389b44ca16900c0a7c20446005290bc1ba39900888002c22d00ad00000d2137,
0x44b602701a000026c00301b819807601c09a8174266059098816051e02a097815c51a0131cb80d871e02b1c581b08a20a21c480d489e02109c80b80da0081aa857420a1501ab01446c2022165055c40016101c853427614f167856458e155161854c58215215f8544bbe14c0000e181fa0690b4801052e0fc22c01bc84e0d7,
0x419a03106882cc668064196010465c03300009944ce26d069032800616b000800c066005019002402832f01c0c90060323017801c01a00012d099c4b80cb0b5000400603300280c801201419780e064803019180bc19400b06882b819e07e06682b439a164133001c72407022d80301a6005003803453202012e806caf6002,
0x4590156100058407214d162855000010407e819c26e00606500202da03d14a03ec8ae06e212035071c028131058839807e2bd80084d80111cc004806c00001d810c6bc03914b00108b000901a80806c202214c00308b4015100058458e155165055c07214d16405585a015a00004101fa06709b80180100cf0b6002c19e04c,
0x42980001c303f42d801a0cc84c832e131068002c19e16c0ca817c32608f06682087e2098194825c0080010cd80784c203b1c681b48a806214901a46b40bb01b00000760431af00e452c00422c002406a0201b0808853000c22d005400616b132001872000e133001c72400f13600447300120698014af60021680568594157,
0x400a00700680d800026c008899800e26400315ec00425b01380d404003b02184d800613302f0a6001812f02e0a5800813502d84c40b4398009116802a392007916001239000701980140690b48d8404435e01c8d580a213901701b40101050a80b042a42000b080e429a13b0a78b402b42ca0ab8b202ac06b0a70afc2a25df,
0x453c01814c00304cc00714b00108c001d22d005472400f22c00246be01f1b000e8400161160854807214d168056859415716405580000ff09b89681960670b6802c1a2081067820019a0af06580bc0000d219185a40160d105b03341640cf0428cd41ec32f0788cb40840080b6832c2d425d00d8e240684500150a380cc0d3,
0x40140670b6864c0e23280580c9006006d0040d542ba1050a80d600a435f00f8d9c114007006866c03c00900a096c04e3230b4834c00a57b0010b402b42c80ab08002c20390a68b142a82c30a98b042a42bf0a881ac29c0001c303fc26e0cb0b2819c51e02a20f01808a20340e6059471001b01b000007606b12e05a806a019,
0x459015601c85345a615b167856458e155161854c57e1510000d501fe13712d0cb00d216e00d065c1221990480ff01e83f407789b00222640030e6014a390037918403045900206540be29f0220a5c0323f107680d000000200080dc0d000501900ec03826101d8a440c225d00d8a3402638d084914c08c38901a913c042068,
0x4074007006802402825b0138c8c2d20d300295ec0042c50aa08002c20390a68b282ae2c80ab01ac29c2bf0a8800070c0ff09b83342d000422c01bc52e0191c8801806800013285a006e06801d80704de02913582304c6028148818451a0131cd829872e0361c780ac8a604622780846b00521af807c1a60052bd8008400161,
0x402a26c0088e600242d30ad8b142a82000b080e429a2d00ad0b282ae2c80ab00001a400806604dc70c06707f85bc0da4540310e30076292034898012e036000001000203b03580d40320030208a60018296002099000c45a00a916001239000701980140690b70cb406232804101b40103550ae84142a035a0440d7c03e360,
0x419e15409806580340ce005866419c0d104386540be1930478ffc1343370328fc413026f014898407639b0238e340da46201f11500c42a004f0a480d200400080d80000030b580ec0d603500c832c2ca36805f0d8007435f00f8d68110007016866c03c57b054899000c3900070a58008458004899800e3920078a6001845a,
0x41a425a06604dc0ce1030b880a851c06722880d083c0601c4006c06c00001a806452c00422c00246be0540e6004038a0750e381d83920770e581e007609d14f00608c001d1b3015840016116085485a015a2d6858039e15f164055807214d00004dc0ce10312e85c000200504d800c0c833a05c0cd409800000300204da272,
0x42d425d0b8033c2a827304689bc05239f0538e6c08e466031918807c2a40500a8013c03600000ec13a03500c8db018036805f8d980ac35f02a001c05a57b05480240283230b4899000c3900070a58008458004899800e39200789b00223980090a7803046000e8b5c2b82d30ad88002c20390a68b402b42ca0ab8b202ac000,
0x45a615b0e7857c58215216b857058e15501c8534b5a1601680568594157164055800025a09b819c20217200d06541561930550330016199049865c1240d105c900c13833b04d80100020030b5866c03c00900a0c8c2d20d300295ec05800700680004b426513389b44e40ce06505500ca33604380100020d0005800c2d60cb,
0x432607119780e019415406785884e608d13180a073e0a71c781b88cc06322b00f45480a014a01a806c0000e481d006a04401d810c38e0730e281c86d808b1b381546bc0891ae014c33601e00480506461690698014af602c00380344c80061c8003852c00422c00244cc0071c9003c4d80111cc004853c0182300074400161,
0x419816f00000201a41371c3019c1fe15b0b8040802c25c0b503fc2da1050a803f42d838700b899800e39200784042e41070af0b282ae00012d04dc0ce0cb0aa00f88c6047150027c73402921802544dc09a0e500407fc0cd0e6818032801a20f819c3320930cb824851e02a20182708a2034002000471001b00180cc4b816a,
0x40620cc0b8840802c0ff0b500100020030b5832c2a81010b909b0022266003899000c3980090e4801e390007066c03c00900a0c8c2d20d300295ec05800700684142a00fd0b60e1c02e1070af0b402b42ca0ab8b202ac00012d04dc0ce15b0ad80240283230b4834c00a57b016001c01a38700b80004b413703383fc2d4168,
0x40400340000730020037080872c0f01c903b871c0ec1c503a8d9017a36105e0a741d645f05200ec0383550ae84142a028d009913c04206800501b401038700b819c2b62ca0ab88002c20390a6873c2be5ad0b001ac29c2bf0a88b3c2b200012d04dc20615400d065c1221990480ff01ea3f407806541561930550cd416a32d,
0x42940ce00580d00000d104300dc0d032c0b703342d00cb0b28d600a400900a0c8c2d20d300295ec0580070068a440c2453023098c05038f01580ec0383550ae84142a028d009913c04206800501b401038700b819c2b60390a681ac29c2bf0a888002c22c70aa8b0c2a600012d04dc1fe16a0380e4c00e45b006099c2c8299,
0x420615401d807054a06314a80f451a01323384388ae0a322780840d000a033856c6aa15d07e85b020a150036802070e017035853857e15116385545ae15c100058420e15e2d6858007214d0e7857c00025a09b859001829907f91680e042906d8e4c00e2670b20b282ae2000b0800026e03512d01a439a1620b309b42c41cc,
0x40d614e2ef853040016100004d80d815000184e405c13502e84cc0b213102c04bc0ae06d0040e5c06c38f0158e2c0d838901a8e1c14213b0a7977c2982000b08afc2a22cf0ac8b1c2aa2c30a98b042a400009b01a429a1620e600403960df21a841406800001b81a83920740e381cc38a0721b6022c6b805308000581fe16a,
0x42a402d2bd853c0000070a8809c26c14d12d05380003860a8000826c14d00015ec29e16409b053400025a0a7000c27216309a8098266025098809025e0231c300200d815009d853c57e15100004d829a003099817825e05c09a816c26205a1cc004872400f1c800380cc00a09c80b80d214d09d853c5a015a165055c590156,
0x40003f90a6831426c14d1ca853c0002690a6000400e151004855000614c00000102a414809b05340d815200000242a810c16605600d81520000e5429e04012d0538646150000000c29813b09b0534bbe14c0ff053c00006c0a905a41a61520000c8c2a01671c305400001fe0a78078af614f000066c2a60052bd853c0000d3,
0x100d066c2a61950a7864c29c1970a8066429a0000a602387d414c000066429a0cc1fc85340001970a8032c7f214d000065429e0ca1fc85340001930a7025864615012d05380081520000fa82980f21348530008152]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 9) (rowVec 5 11) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 20) (rowVec 6 21) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 11) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 40) (rowVec 7 41) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 21) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 1], Gate.mk GateOp.or [2, 7], Gate.mk GateOp.and [3, 8], Gate.mk GateOp.or [4, 9], Gate.mk GateOp.and [5, 10], Gate.mk GateOp.and [6, 8], Gate.mk GateOp.or [11, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_101744__k7

theorem PEqualNP.Outside.V_meta_101744__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346558989998620985657050695467008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346558989998620985657050695467008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101744__k7.upper, PEqualNP.Outside.V_meta_101744__k7.lower_0⟩
