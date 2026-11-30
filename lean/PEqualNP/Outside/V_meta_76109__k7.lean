import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_76109__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (16927599439080647168 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (4007717088 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (57472 : ℕ).testBit (tableIndex x)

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
0x43d00000f384c852200000000005201e614780000000000f2800000000000000001620001470a3400000000003145181e40f180002f60c40460a2c0000000858a280c20000000394512000000000000017a04e800000017905800000000000000000104000144078850e1780bb80d401001b008003c00c015002007401800a,
0x416400000007c43e02a51520a8c0002a20bf016c3de17d09b800054217c150014009e0000000a7c00013606307b80c40000000a7800029d0000a70000000000000000029b09a8000000000000000053400000000000000000000a6426800000004cc3da29814b87b00002960f58a5452800014980003d40a80000a483d20e6,
0x456a1390fe800000000000000005682b30c1000000000000000003f81fb0fd0ac8190000000000000000015880003021f900004300001f81580abc55c0001568ab03002ab0fb81c40002aa00004e03ec08d0fa80000000000fa031c00000000000005521f30000aa03e4000000000054e0000bf8000000000000000054c000,
0x4000000000061c00013e000000058200000000004080000c3000030a0000000b0057e11000003a000000015f0000000000000080c27a2bd0000af0000202000043c10a04115d84f027600015d080409013a087023c10810d0000ae457009e15b800011c200041800000000007387fc3081fe15b0000000000000060c000000,
0x400003600001d000000000000000000000000000410000055000000000016580000002ca16485045900730000000000000163800000011401c83b022618c075827c120140000062c58c1120c50000000000000000000000010382a458a2c4103014400018900004fc10c11110281303100000000b0c0e42c207503a4000000,
0x400000001d80005a00000000000000000000000000003a0000244000000000000000000000006401dc000064800059e000000000000018f00008300420000768044000000000000059c18e00b00000ae00000002ac59a000000000000005310581244140000290000598000000082431a00005000000000750000000000000,
0x40000000000000000215000000032c1950a1800000000016b00004280001098848328000000064c00021107800c00000000000000000000108000000002f1078508000000000004c0001920000b5409620e0778b505a6012169000000000000d08340c6000000012800000000000005a219100003280000000000000000000,
0x443a21c00000003380000000ba45d000017380005cc0000000b943362e410d8b8c0002e21708b805be00016f00005ba2dc00008683340cb00000001e41990000000000000000086400000010c000000000000003c4000000000000022a00000000000000b30cc0b6c00000016d085c42c0000000b6432e00000000005b02d7,
0x400022705608985e80cd00000000c82f3049051400000000000000002f20000bc400000017800005de00000000000002250000890000000000000033a223111000000000000003cc0ee06c00000000000000188bb80000760660000000116176800028800017600000002210000880000000000087c0002eb1750878000000,
0x460200001402d046414c0d083d0462300000017046011900000002300000d0000045e22e00000000002ff000000000019f17f0000000000000000000000017e80005f800011688b022e2fb00008ac5f40000000000000000000000029622a0000be45f022911406780002f70a5052429014717b00005ea1460000000000000,
0x4142000000000061830b11c00002a006518503dc23414f184817800023702a000034c23611a81b461000001e0c1c34a0000a70000000000000069060c00000000000000000000000346000182800046800000000000000f6000000000030400000000000000a680000000001818000000000000068808400007a8174604233,
0x40441aa18c0c5c000000051046c2a4079000009800023d000000000000018b000000000003c0c54000000000000000023c000000000004d0000000000000000000000000000000001f0314189800000000000008ec47400000001b835231200000000000001888c403500000a882b4472000187800000030e18680000001a7,
0x400011c00a000035800011f80000001ab000000007c0001908000000000000000000000000003e80000000000000000320000000063e0000670000000000000000000000000000000000580000c780000000000000000000000000010e000000000000000018e8c7063631a00008f802e00007c80000003190000000000000,
0x46640001988000484000120815466032f19709000000000000cb42aa0001960cac00000000000006540881948000000000000000035e32805a80000000001938000000000193024c000000000000035c3250d680000000000aa000000000001b80002a6000000000000000000000006480320000c8c0000000000000000322,
0x449c00000009344980001a1034836624b12500003643411a003442ae33f19f00000000d00ab0cf4000000000000000000019e092467600019d00000000000000ce46703370000000000000000000023c0cf19b000000033519a000000011d000000000000004a092048e00019982dc3620b612309143600000000910112243,
0x44a60000db80f40cc3500ac80000000b904b825869e00012903ec0000000ac028c23e34e0000d344a20000000d300000001a5800000000000000006942500db093c00000000000000001b50000d240000000000d2000000000006d068e34600000000b234505c000000000000001ec0f4000000000068801c04a8000000343,
0x437a1bc03380000000001af04943761ba0000490372000000000000035d0ae01f424635c00000006b600012c81f01480000000000000098091056c6b40001ac8d600000001ab89606ac000000000000000000000004ae256000000000035500000006a81210dc000000000009000000003531a909540000000ad0950000351,
0x438c0000000da838a15f00005780fc00000003f838815d000009c0521c30e1000038205a01c01a01fa126000098400000005e010c17600000000006d200013007001f80000000da00000000000d9c4be0ba1b30000000000000000000025e1b28d9000036312e86fc00000012e06f800036212d80004b43611b00d7c000000,
0x439406904d00000000000220dd400026904c8dd0000000052800000026813389984ca0d405f0dcc0000001320dc84c637101580d015c000000049c3920d31b800a80660001b780006dc08a027017c0000000000000000000000072038e36d00000000000000000db0200160000000000036b00000004c40bd07f8000000000,
0x400000000000000000000b107380de000000000039a00000002fc2020d700000000c00000000358000000000002c03e0000e6000000003f05300900000000000000000000137835404600000000004dc00000009b410007f000000000000000000004d81cb02b0000000000000000000026b045858400000000009a8000000,
0x4702000000000070037f00000000000000000df80000000000df46f800000000006f62721bd0de46f03770128000000271000000000002e0e809c00000000b4000000000001600781360000000408000000000006405a000000000000016706c01140000000000dd80000000b304a02ca0000000000000000000059039e163,
0x400e0010010000000390004800c01c000000036471e0001c700000000000000e34000000000000000038c00000000000001c58000000000000000071400000000000000000000e24000000000000000038800000000000000000e1c000000000000070c38500000000003841c1800000000000000007040000000000000000,
0x41c027906f89e04ee39f0ec05b83ae1080eb07544ec27513a000000000000000000000de08384b01ba1d409584a815e16d094829c2d81060b589cc00000000000000001d306e05a820a07006007482081d11cf0e742d239c0100e6c01a0401cd036c03004606d0e642060051cc0e5c72c0000000e547283931c90000000391,
0x400000007109f41380c206081ac0000000b904bc2e21dc09700002e01db0b784241c20000000edc3b412d13e01a84f6000000000000000000000000000470ec8ed876a3b41d98ec800027a0000ec40000001d80ebc75c3ad1d600007563aa1d48ea074e3a60000e94000000000000000000000000001023a41d18e887423a0,
0x400000000000000000000000eec7740000000000000000000000000000000000000000000000000000000000000000000007200000000000000000000000000000000000000000000000000000000000000000038c000000000000000000000000007721731dc00000001de0000a004fe00000000002141310ee84c04fc0c3,
0x40000000000000000000000000000000000000003be000000000000000000000000000001de0a085020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x47801e11430a140000000000000000000000000077e00000000000000000000000000000000000000000000000000000000000780508176000000000000000000000003be000000077a00000000000000000000000000000000000000000000000000001750ba0000000000000000000000014180000000000000000000000,
0x11e080000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x47840001d68f1c4e26281e100007563c61cb9eec78200015a8f1472c7bb1e080003623c41ca9eec7820000518f0c71c7bb1e08000c503c21bb98886ec30e19218946f000606c0d086886271bc9c7800803a1c78dd86c06291389d4820406e1c80ea86e87861cc028872861b1bd18746f861f1bf988470662b1c28000f763c1,
0x47840001e30f507166281e100007883d31c518a07840001e18f487126281e100007823d11c418a07840001df8f4070e6281e1000077a3cf1c318a07840001dd8f387086281e100007703cd1c118a07840001db8f307026281e1000076a3cb1c018a07840001d98f286fc6281e100007623c91be98a07840001d78f206f6628,
0x401871e0021d482042a71e106c47883ab1e3028c7863c41e98ebc7907bb1e08000f0e2a91eb010c95e13f052000c34400f04f80ac1421c90d48ea034e3a50d28e90b9e3212da069c35e1680d6807c35600c38f0010ea41021d58f181463c30d88f1078c3d41d68f1cf763c10001e1c54e3c21c698a07840001e40f54718628,
0x435e1680d6807c35600c38f0010ea41020d88f1076e3cc1da8f2cf763c10518f0c7563c61d98f280007871558f6001e1a704f069411e1a309f86bc2d01ad00f86ac01871e0021d482041b11e20000f0e1a82578f5c01e1a5047868c0d44ae021829000609f00c02844d41a91d4869c74c5cd0d516d84721af0b406b403e1ab,
0x4f0e3d900001bc7843d70d483a895c043052000c1420be04f8028b8431c2e08c605581761558f605523d61538f0855e39a1588e6ce3c0041598e70ea41021d58f181463c31dd8f387703cd15a8f140007871ec803c34a2cc0d18b2c97602325c808834e3a704f000c14a0432578f5c14226c0d48ea8b7c11a2de0c54b7423b,
0x427400522686d427a10501b002c0760010a28000aa021d09f82982820ae0a1837000075201c0d2048203c1ed816007827222387ac2740050a1874c28216c09f85ac27a16a0a280000007521a108fc7b40071238bd848a148121851c48214611f8bd400024819695a07b03933c38f6400027f1eb8e48f0e3d900005ec7ac391,
0x48b21b70a084a806c00b01d800428a0002ae088cabc2ee2b102442861060001d4807035a1ab0d5048a03c1ef001427a04e09d81848a6095228847827e12801b002c07a0582238f7028612b0a084a4aac0752aa050c0760010a2800000075201c0d386983421218f7400a13f14b84f452c13b0f580002881400a1111c7b8134,
0x40001440a105008c83dc1ee05043d80000a2050888e3e106e891800e03d0ac891420c24309589041b823f0e991505422490030000ea431d1a8850c7c01ec0a0001488c05809f85b827a10809d83800783de0a1841828a00011f8f6800075201c0d686ac3541a109004842451ef801427e0c609e85f82760b122f85688b6255,
0x4a34142003803421e0020001c7863a3291050c4841a3e504990803c400800484180280031a0801464a10d082042c3a21090e814cc5b6518109801c01a10f0010000e3c31d1958c404163e400d08445c220f17008345be20b16f00004245341f1802c06e1ba01c8d7400003a2b491940783601f1001427e2af09e8ab82762ad,
0x4842093000043863a3290048fa0028107030042411641d197907c48410b037800801200904990807cc00519604341b652210b148032c51e16b001c01a10f0010000e3c31d18c0c6862c20f1f3805021628b084878c20e1e200004382184201f300502121e308384b084209300400240060d00028c9c21a16908582fca620ca,
0x400071e00404304163ea00d083419421105914c01a052405a80080120051f5001c01a21300400247d010f0010000e3c31d1948c9064c20a1070fac03420d10c08441e252d19d94bc19e0001090c9064c20a10700147d415521507980080090860f98006245003803421e0020001c7863a32600410807d22910860f9885a1b2,
0x4028109072841c14e42c0ab10b81a2002004801419e10b03794b833020e1f5882c7d410d06210807d20091f40c9c0c43250648ca82823280770c701d84c702213142c84ca00e93200584bc00f001c01a10f0011c7c0183c31e90f047a23c61ea0f107a63b81e68000b925cb0d5827c7d80140838e742161d1084874021e002,
0x47de35e2bf05286ee1501a103acb663731d58f1800027d15981b413e1ad2578fb83562b00708d745a81ac00786bc3221a9075069c1821a5060068c0d44c904d12b80861b11e20f107a63ab1e300007225cd1530aa05541aa0528fb047c3291068ab84f84c904d029000609f1f60f107a60a31e18000b925cb2e682803563ed,
0x43b2008004800c3604201f3001466420d0a1082c42610d06d949032e51b0ca14645aa03b000851400010f0011c7c1b00003a90d4847c0061238c7006c20f1f8801c48a10612184ac4820dc0a109e84920060001d484f41760d508f855c71e1230fc04f424703b050c2fa55801e11500ca00013d05d83543511571c78638037,
0x4422219107866420e1e729886c485a34008780084260081058fa8e3e0d8003892400032808600202140051f9805021a29508587a82122940838a4c00010e2180fc800a14306105043b413f0b704f421013b07000f00160391a909142902430a3890428c55a0ce15a429232d03c8c786664300f5108c51810a00a041c258109,
0x400471f06c0abc47c00712488fc7b40003a909e82ec5cd0d50d486a83561ad0d746c23421940fd800a13f06304f42fc13b05885043de45f090916c4ac459090115c6a203800580f40b04471f080ec0021450000000ea43521aa0d586b434201b05087ea05822384c80780dd0001d48684247187050c7e81031060068210014,
0x47f401a10688544220f11078660a46243297833c00021219308286340051fc8084b7e0231c101649740152c5009c76e3cc00009f456606d04f86b469e3f809100f01ba4601548000ea435d194891c2863f70048014686009061000c12832d08591940cc03c06e85087ea03703d90c07e456505589187e05341f1884c01010f,
0x41a042c0ab00080120051fc8c6c06055704a882c7d410d06210807d2327031958c2b445e063114809e13e00280247d013b03804f411832a0a285040b431c1f791880f846005195982b645403280d87ea1431fb884c01010f001001c01a71f02285140000003a909e82ec1aa1a88d486a83561ad0d746be3421948ab869c247,
0x47200d21c701347181c71c503fc7100bc1c3071028a0001248018ea603f24504f09180e7247061492013d24903a49281103dd8f043623c41e18f4877e3d01de8f3c7763ce1e40f5478c3d41e20f4c7703cd0518f0c00027d15989e82ec1750368fbc0de10a00a0838034107053884416420d06504241ca42e068949016a530,
0x46503f611f8f686860382578fb86c00ef1af00b86b804a1ad80646ae03a1aa80e46a60ed1a8008035800f0d381243460120d28044352010263811098616226081b897e0d6266073c99401d26400b097801e0d7811813c0030528fb03563ed05082f855631b1548c6854e3192e6046cb9403d2e403e4b8c0cd2e2015cb84086,
0x479a3b71e60ed47963b31e50ec47923af1e4028c7863ab1e30000ea45c012300dc68403c0d68fb86960381ee954843e0003a90d0869434c1a7090c7da12809f001448400709d81c027a08c120833048a06b0a081688c407c230028cac807b2ac00f08a806501e816006c3f52238f842860d938f0fc048e3fa1a78fe055e279,
0x43583f800786bc2261a9075069c1821a5060068c0d44ae02186c47883ab1e300006ec2a61540aa83541ac0528fc03680381ed9538336240003890c7da24503595600783500100d3c02a34d0290d2c31834901a8d1c40e4bc06a92ec14a4b906a12dc0fe4b50e512cc1140a000182940864af075892400c09f00508fc7b43b8,
0x47863d21df8f4077a3cf1dd8f381463c31d58f1800075204f050835a0361a10fb87dc03d02c0d0c0f40003a9170048c4460d680dc7e000f0d48b3834e0740d28b283462c625f840096e07f25982289620680d781181400030528fc03623c41dd8f387663ca1d78f2075a3c73dd8f041463c30000acc6ec2a61540aa813c1aa,
0x40700a31e18eac78c0002d9027835a3431fe000c14a0e1050826056223825700e06843ee01b8fc03583f82238f8435600c0a1836428a0002d982b013e00a0518f0c7563c61dc0f340007521598dd8b802a61540aa848c71f1fd8fd46b60191ab80e86aa0391a983b498e0d726187389821cd25f8400140003052810c95e0eb,
0x414c54b10d00ec0024471f085140000003a900d86a43430a108f84824001870c383162ae13e12b80863ab1e30000b641ab0528ffc00e245083090c25624106e092400c0003a9091847c1431ff001c48a10612184ac4820dc0a10fb847e3da1a18ff04920060001d48b6409e12300d835a3fd00182941c20a104c0ac44704ae,
0x462207225881a064a0c9262849c64e062263835c41e3e718b827c96e07f18d81589760a518c81209720d42238f8428a0003a980fc78c3d41e20f4c76a3cb1db8f307663ca1e18f487823d11d68f1c00027d15981ac48c71e01b06ac14231d1a1850847c240121100454613c002915823e13b07000f001603905b850415c13f,
0x448440112090000760012238f8428a0003a980fc00027d15981ac48c71e01b06ac14231d1a90d0c28423e1f20f904143eb19505046500ee265059c9901012e780c4b9a0131c980a87220292cd8190b320531af848c6ba12223105fc8c01370a0001427e16e09e84202760e001e002c0720b72a5866848800701d8004492006,
0x44fa2b324581ac6ec5c01530aa05542461a18ff87fc23f0e98000ea42460a18f9023e45715100f001613a00280e416e1410b604fc2d613d0b5152c5c423e1f2111c7c203b000851400075301f80004fa2b30358918e3c0360d5828463a3521a185088022a409f00148ac11f09e84202760e001e002c0720b70a084a4a962e3,
0x47fa5b3056050c7c875301f8f0c7a43bf1e80ef479e3bb1e7028c78600013e8acc91648d247924c0d63761530aa055409e1230d0806c4010a60d4880258f0af0c701d838704312f01aa5c305f02800060a51ff86a87f01ad1fe00dc0f45b3056027c01471f1fd911c7c2145000050c7c875301f8ee079a3bb1e7028c786000,
0x424010d1dc842c1c610907111703e2458058892400c007006843c004213004050c7c80003a90918e3c23e01e00dc62032418e88386a83561ac0d682764021fa8d6c0763570d10d541ea3530a6165c0bc5930af96441fc58f0af0e3c07a38b0668e240ae387043172c2cc5c70b197142c25c305f02800060a51ff86a87f01ad,
0x464a0c9262849c64e062263835c41e3e718b827c96e07f18d81589760a518c81209720d41e20f4c76a3cb1db8f307663ca1e18f487823d100009f456606b1231c7806e1ab0508c7427a40310c14b467420c00d00080122111dc082c7d4005049090800e00904990a051c41404089045e02451ef10807cc10600a15846aa039,
0x476e3cc1da8f2c7663ca1d68f1c1463c300009f456648b246923c9224930358dd8b802a61540aa848c4051ef091000e039090890c250241053117818c2490030000ea424611f00f06a83561ad04fc8080ee26404046523eb2e6804c4163ea1c880a40120932cc814c8403e61ae828c21a3ba230823021e0020a18f90ea603f,
0x471a0f919283247160cd1c4815c63605618c812062e09f18881c89780d52e58598b92165262849cb8e1632e285849760a525c835096e07f25881a01400030528ffc3543f80d68fc006c40101e816047e3da1a18ff888e3e10a18f90e3e3fb0a280004920063a980fcb660ac04f80287703cd1e18f487823d11df8f4077a3cf,
0x47963b31e5028c78600013e8acc0d65b22e0091c06e3260d58ff80525990298e4002635d03d973020256505593241dc3c41e980004fa2b3035891c06e1ab0508ca07f600712284a848612912082b828000509f901027a40309d90086b603b1ac868c6ae1a21aa83d4b2e05e2ca8718b2615f2c883f841e3e718e03b071e03d,
0x401e1af08986b41d61a907506ac7fe1a706086941801a303512b80861b11e20eac78c0001bb16c854c2a81550d0814a3fb1f504342080091f408287d63281fd883c7ce31c0760c9419231b02b0c6409031704f92f01aa4c509392ec14a4b906a12dc0fe0a000182947fe09f005043c00471f0228ee079a3c11e88edc7983b5,
0x46a002015789e43583f83a980fc9760a5050000c14a3fb2d982b078c3d43dd8f041463c31db8f3000027d15989e82ec06b1bb0a985502aa04f091c6844bd1a90d506ac35a01b86a88060132e604047220292648128b320531e20f4c00027d15981ac1421ad1ae10081264201f300207d410d082043c00400038f0c74416401,
0x456627a0bb122c91a48f24992540d63762e00a985502aa1238d088060621930ff8354403263835c9780d5050000c13e00a0528fecb660ac0518f0c7703cd1e18f4800027d15989e82ec06b1bb170054c2a8155091c6843521aa0d586b40371fd00c4b9c1671c980a899602e2cd81906be3fa19402acac807b1ae100869e015,
0x46523f72cc08d86b84020d60fe03561121870fd02843f501b8fe86b603b1ab86886aa0f51a98530b2e05e2c9857cb220fe2c7857871e03d1c583347120571c38218b961662e3858cb8a1612e182f895e098050000c14a3fb3a980fcb660ac04f80287903d51e18f4877e3d01de8f3c7763ce1d58f181463c31dc0f3400027d,
0x41d249009e923830a48c0739228278489020120c30647f15991f43f447b15800ec0021450001d4c07e3c31e90eec79c3b31e50ebc7903ad1e38eac78c0a31e18ee079a06f1e100004fa2b313d09e02ec1751fb047c8ae1f001e03740007521238c786a41431fa00d8ba02701ca834c99a0ef2ce82806c23f62e6046c72036f,
0x45c83270310e1c10c31f0640c5c13e3130548c440e430f089131c1ae5c305f12fc2004b703f92cc1144b103412bc1300a000182947fe1aa1fc06b47f8342201891880a09f0050aac4762a911c8a9c34e5c100b16ec6285b718996d43505b30560e1405037f1b38dec6c437912d0ddc37606a00e01b47de0710971250220492,
0x497c0c825e83b063c22218e83c8ab42212ac81ac1463c31dd8f387703cd00006ac1482471228fd001c17315e05bc57617b1eb00002f01760ba05c09163ef00285043b413f0b704f421013b07000f001603905b911c7c21431fa0d4c298245110890c43e2410cd88fc5ca0371ff163c2bc55b111154c44054f10d95345ce54b,
0x400400908683106483eb0028fe48403e9003803442600810590040123e8087800800071e18e8ca465631a1070c987fc0672c5009c7060211a702e0b7e0232ab00c09740561db8f3000027d15986ac48e06b04f80e490e31b1fe001427e1ee09e85f02761360a087688aa15900005106a22440a100f47f4003050840013e01e,
0x4b8000a0bd8f587703cd3c38f6478c3d41e20f4c00027d15986ac48e06b04f80e464e40500a041c14e10907290b81a242c0ab000021c32919584302140032018178b2c03b1c780f46b40972e58110ac406326301887863d200009f45661ab12381ac13e0392498c9c7fe014083829c21628f084839485c0d12140ce4858156,
0x40964940190e400265cc00c05bc0a04960198e480625ce01585e410007103e922005038400b170001417b1eb0ee079a7871ec8f187a83c41e980004fa2b30d5891c0d609f01c8c6c7fe00e0bb81c42e60e82498ffc2ea0400b8812c9280321c8004cb980180b7814092c0331c900c4b9c02b0bc82000e207d24400a0708016,
0x421e0021098020e3e00c1e30f507883d31dc0f340001ab002027c7d240308581bc0040091070ff800a3f918d8ffc21a0c42100fa464e4050038034426008105900465414126500740123e80878008e3e00c19403b899002c1e20f4c78c3d400009f45661ab12381ac63a09f01c8ff001c17702385cc11c4871fe05d4080171,
0x4140003052826899020d003803413e3e9292065c41a14228d86508403e6087800821a0db38f803076e3cc1da8f2c7663ca0518f0c7883d300006ac00820a1078ca480a06f107006821440310882c841a0ca0868310a480b5298034084024500100240123e8105900465414119403b86380ec265007499002c25e007800e00d,
0x47d23b71e6028c7863c81ea8000356004105083c80e1ad18784488261e12578260214014050000c20e12c084876414a1dc087800821a0db38f803041a14228d86507563c60518f0c0001ab04f082841e00920300502161e808384b02121d921686c801000900186c063a3e718d815863204818b827c9760a525c835096e07f,
0x4138000109082841c00318a0c8020e40610b884003452b19b08342064260f2084c01000038f082841c0080018c8821240502b0c684844bb05290781160a000184200280a5012041c3ce4cc01790b467e32c04a042c0de002004802480c32920284341b65300cc948842c00700690c07e410f00114d07c62130041c7c01809f,
0x439a4b50e502800060a5012133005e32c04a000801200700690c07e410f00114d07c62130041c7c01809f1f4883c80e3c31e90efc7a03bd1e78ec47920a31e18f207aa0000d5801041400820483c442001a2978cf041a0bf21504c44260080001c7841420e0018c9821640800d08441e020d10a14a466a51d1941090160418,
0x413e3e90878008e3e00c1d58f181463c300006ac00840700a043450e109143104835a30f08912bc1300a0001841c25810b1db02943b8008204883c80e10f0011c7c01809f1f48eac78c0a31e1800035600410510280342110e908342d210c00a042c810107203042480a3270310c8c59e3210480c540e64c706b930c39c4c1,
0x40d04b00390c40124004203905010217b1eb1e1c7b23ad1e3828c7863c81ea8f187a83c41e98ee079a3b51e5800035631d083891c56627d03590247d410d08200240f232c00d90c07e410f0011c7c018004203800035620b1f4844895e09818706b414000320985dc14a1dc08300500103ea08684102161d1084874041440a,
0x40c81710258d700a635002085d4080071052125806659a0151250064598014963004c488014126017a0391fe00ec0021450001d4c0082451fa155022a38101296f40444b80240c600a841c0300e5006c5d00168e1002c5c00050e400265cc00c0e480625ce01582780060a5012133005e32c00d90c07e410f0011c7c0180a1,
0x41720710df120027047d15881bc7840001bc0df00d41711fd06f40d801c23e031c0e21c50b700389163ef0378f082f63d60000de070c06a0b905d82e81780b80fd001c17704e85cc11a48505d16200b634c08f114018a13e00284f411813b03805040b446005191880f845403280d801603d1fd050c7c017904005bc0a035e,
0x470a06a0bb903003806d0e201c437c48a09e11f43f406f1e100006f038603505d48163dc0a084dc8ca1ba23089606c218a1ae862006c00b0a183749320a424a82b407a12f03802000760010a28000ad03d81248018ea6004196006c8603f20878008e3e00c002101cf0e3d900006ac48e5651ca8e444fa0380bc902803806d,
0x414206825801c8620092002101c8280813c38f6475a3c70518f0c7903d51e20f4c7703cd1e18f4876a3cb1d88f240001ab18e841c64e2472b28acc70c27d1fa00700da042038871490808d2458fbc2e43f40ba902c0de3c20000de070038603505c02ec17820680700da04d03881f492407124404380de3c20000c7464e38e,
0x44f817920508046a025224481f407040a03802002f040d0bb90302e23fa0359024ab00f21bc81b4b6a0991be8130b7205525a01cc62808720c02707020252de808897004818c01508380601c780f4b9604426301887280362e800b47080162e000287200132e6006013c003052809099802f196006c8603f20878008e3e00c,
0x47763ce1da8f2c7623c91e30f507883d31dc0f340001ab18e841c4222472b28acc81e11813d00d0b120ba13b841c90808d13f8f5cf0e3d90000c6470027c03581c04f027413905cc81c40d0bb90302e23fa0000c7464e3781be0e0070c38e1c285e00d440b01a09ec7462791d109dc7422751d009cc73e27f1eb9e1c7b2000,
0x4b980182e700acba002d2da8264b7205525a01cc62808720c0270b7a02225c012063005420e0180b860d625f032063c11c2930450b9604404f000c14a02426600bc65801b2180fc821e00238f803014206825801c862009220a020498c062193033c00840729703c44fe3d73c38f642f63d61e18f4875a3c70518f0c7903d5,
0x40180042039eec7822b51e29e1c7b23c81ea80003562b21fa00d04f60df13b83782ec00e0b990382de05013981742e204b13a81b04f205c0ba81000e20a424b00ccb3402a24a00c8b300292c6009891002824c02f40d440b0bc90284fa3f41c900c47200131c200587280361c780f470e0861c080946fa04c1bc81b4b8000a,
0x492c0332cd00a89280322cc00a4b1802624400a09300bd035102c2f240a13f8f5cf0e3d90bd8f5800031d18c8de06f83801ca8e147223931938e1871c27c207903cac82261590fd00001ab18e8ca420e21112390403b02b00bb06b84f62a71d58aa47582ab1d68ab475c2af1d782940484cc0178cb00364301f9043c00471f,
0x44462430a195746a65550ab80004902461200d306a823e01c8fd400a13d04604ec0e014102d04fc80846005191880f845403280f40b00361fa88fc7b44471f085140001431f20000ea42461a88d486a83561ad0d746be34220880d04f60df13b83782ec00e0b990382de05013981742e204b13a81b04f205c0ba81000e20a4,
0x490a0ba24b00cc92803224400a02f63d60000c647003851c88e4c69a589035904c00a13f152850426a4581aa11401f413b07004f421003c00580e47ea03b0008514000249003050c7c80003a9091847c24001b0d5069841200284ec76e1410b604fc2d613d0b505140001431f21d4c00800038f041c42224611f901000e245,
0x431003d097925415a07000e05e081606f1e1000007431d1bc0df07003851c88c9c70c38e2b280d80d806a20a8da891a2be03800702f040b035904c0da0bb2c4016c6984120378f0800075218e8c646f037c1c00e2070a3911c98c9c70c38e12309f447c24001b0d5082800e0bb82742f22b80b982342de0500b8812c2ea040,
0x408036005012341fc496019925006448801416701a606a20a81b44c259007a8d5082803b0008514000249003050c7c827c207890419817b1eb0000ea431d18c8c846f037c1c00e2072a3851c88e4c64e3861c7091847c56501b105c00e245048890c28656304b95542ae000124091847c2401a60d680724161ad00e001635d,
0x48c407c230028cab003c22a01946bc0641ae014c6a00412cd00a8b300292c6009849200601e816068607a2238f8428a0000a18f900007521c28e4472624613e88f848003703590507b814109a91940cc45007d00f001603920b0d6c07634d02d965c0bc58905d12481d048404685c801c17708785e457e16f02805c4096175,
0x405638f01e972c08809e00182940484cc0178cb00364301f9043c00471f00602840d04b00390c4012400420390501024c60310ac87e87871ec8f0c7a43ad1e3828c7863c81ea8f187a83c41e98ee079a3b51e58ec47923bd1e7800035631d0838c9c70c24611f159482a128121001c27c00509d81c027a08c12281ac28205a,
0x431435d0c4126414849505681c010017820581ac82803620b890419814500015a07b02490030e240ae5c5037130012032006710901601431f21d4c00827c2078de40da5b504c8df40985b902a92d00e6314043906013838101296f40444b80240c600a841c0300e5006c5d00168e1002c5c00050e400265cc00c0e480625ce,
0x406c5d00168e1002c5c00050e400265cc00c0e480625ce01582780060a5012133005e32c00d90c07e410f0011c7c0180a103412c00e4310049001080e4140408ac87e806f1e10f0c7a43bb1e70eb478e0a31e18f207aa3c61ea0f107a63b81e68ed47963b11e4800035631d194841c4224171ee050426e4650dd11844b0361,
0x43da44914c04f000a13b0b9050415c13f053090000e245112890c5e656520a88fc80827c207850c7c82472080e3c07a387043172c0885c306b13180c44be0640c9819e31e08e14b81e252608a05140002490031d4c00837903696d413237d02616e40aa4b40398c5010e41804e0e0404a5bd01112e009031802a10700c0394,
0x42863e01b005486a00f80a084d456006922803e835a20a1a6901028a0000bc902800075218e8c649725c12e896f095c27c01e902c0b04471f08d0c07014314f06b00d24511288ac447814500005e48140003a90c64b784ae13e00f469a40409785e081607000e01ac82606d12d96200b65801150d301f43441a380f020a451,
0x411814102d118014645403280002883511ae850827413e01b8fd40d624400395600782431ee80d88240391fa892400c23f1ed0000ea42401a60d446a834e1a1091881e00712281ac48e1151218f7447e3da2ac00f0aaa11e1a181e806c00b01c8288076001124801800075218c890007834c1a88d3888c4512020f708ca066,
0x483200e0ba84402ee10e0b98ae892a0ad24481f42f63d60000c7470a3910bc05b82e007120c104848e11511f8bacaaa15701c002c06e3f509f8314276061228901088e3e10a18f8069e3171ae06ac6aa31d1a803e05600690d688280760010a280002f240a0001d4863a31925c9704b9a5c42df09004f803c1a6104000a13d,
0x40024471f085140001431f205ec7ac0003a90c646423881c109004fa17803589186c21741a885c02dc23e01b0d3083612a122001c07a0fa12184a48a21351248018000752120091847c34c0a0906806827b08c09dc22e27302e89d40d827902e162482659a015166005258c01309fc7ae00018c8e0070a3911c989f069a06b,
0x463a1072570d8083a4180bc84bc2de12d0000c7470a39101e89c82e007120e0f7028610b0a087dc28a0003a9801065801b2180fc821e00238f803000840700006ac8c841a02704f000a45304b04fc18a13b03080e001645120200f40cc4641ee050483434f013962c0ce48604705c801c17708792341fc59007a8d5082403b,
0x497004818c01508380601c4815cb8a06e26002406400ce21202c07280362e800b47080162e000287200132e6006013c003052809099802f196006c8603f20878008e3e00c05081a0960072188024800840720a02045643f40bd8f580de3c23c38f6475a3c70518f0c7903d51e20f4c7703cd1de8f3c76a3cb1d88f240001ab,
0x403807120c05ec7ac06f1e1000063a3191c00e2070a39103505c02f016e20f00382ea0e70bb82742e608d0b7820891a0bc24281080d801c0bc82000e241c0b88fe80d60d313988dcb3a0a013e102c0783e201d8004ad03d81248018ea600423210686f206d2da82646fa04c2dc815496807318a021c83009c1c08094b7a022,
0x447e42320900dc8280003a90e1472239303589f448c34c1aa090047c42220f05bc83e1711fd000063a3191bc0df07003881c28e442f006a21082900e008024c06284f840a3c38f640003951b085e484001c03881f40da1bd24404e88f80c70378f080003781c281a82de41f00705d41ce17704e85cc11a48d05e121408406c,
0x400471f00602840d04b00390c4012400420390501022b21fa0edc7983ad1e3828c7863c81ea8f107a63b81e68ef479e3b51e58ec47923c61ea000035631d0838d844fa34c120108c8461410b60000ea403c0a108fc7b634901c0f6caa021d0001d48078348120909000a13b13904fc2d613d0b505140000003a900f0284140,
0x4056350020963004c23f1ed80f40cc46420d050c7c8753002091c81206a2108de40da5b504c8df40985b902a92d00e6314043906013838101296f40444b80240c600a841c0300e240ae5c50371300120320067109016038400b170001439000997300301792100e5006c5d001682780060a5012133005e32c00d90c07e410f,
0x47903d51e20f4c7703cd1de8f3c76a3cb1d88f240001ab18e841c6c227d1a6105482a3261fc959044a3870ae8c6c0ac244003922c7de4bb011890c28617708796f80425550ab92341fc38220d80e001659007a80dc828354211084c01003b000892400c20b1f485d408048801405c409649401905bc0a04960198e480625ce,
0x46f206d2da82646fa04c2dc815496807318a021c83009c1c08094b7a02225c012063005420e01807120572e281b898009019003388480b01c20058b8000a1c8004cb980180bc90807280362e800b413c003052809099802f196006c8603f20878008e3e00c05081a0960072188024800840720a02045643f41d68f1c1463c3,
0x4e3e00c05081a0960072188024800840720a02045643f41d68f1c1463c31e40f547883d31dc0f3477a3cf1da8f2c7623c91e30f500001ab18e841c6c227d20482888a006101c002c27400501b81ec27a1050a082b827e0a62b2833048042301d800428a00001e81988c841a1ae014cb300290a18f90ea600412390240d4421,
0x47920000d58c7420e36120a904cb1005b1a610547240312e700ac0d44211bc81b4b6a0991be8130b7205525a01cc62808720c02707020252de808897004818c01508380601c4815cb8a06e26002406400ce21202c07080162e000287200132e600602f24201ca00d8ba002d04f000c14a02426600bc65801b2180fc821e002,
0x40a841c0300e240ae5c50371300120320067109016039401b174005a38400b17000143900099730030392018973805609e00182940484cc0178cb00364301f9043c00471f00602840d04b00390c4012400420390501022b21fa09fc7ae7871ec85ec7ac3ad1e3828c7863c81ea8f187a83c41e98ee079a3bd1e78ed47963b1,
0x40084072100f9821e00238f80300001ab086042021440901a09ec1be27706f05d801c17320709f481216f02809cc0ba17102589d40d827902e05d4080071052125806659a0151250064598014963004c488014126017a06a21085e484037903696d413237d02616e40aa4b40398c5010e41804e0e0404a5bd01112e0090318,
0x400840720d0390f0e3d90378f087663ca0518f0c7903d51db8f3077a3cf1da8f2c7883d31dc0f340001ab18e842c6c041500e01b406e0710ed921810606f1e1000070427403505c481c01a107884441a19328b06b061c18b25710746c2415108905c82617708300506503f31098020012079196006c8603f21058fa46380b6,
0x4a2e2121c20058b8000a1c8004cb980181ca00d8ba002d1c08094b7a02225c012063005420e04287120572e281b89800901900474a500f010800684260081058fa441a0bf10781bc0120791c180845643f42df808c97405618d022083c0c304f000c14a02426600bc65801b2180fc821e00238f803014207f25b027c62c154,
0x483c17120b85dc81806f1e1000063a3191938e147223801c40df870438e1c305e00d441d13a81c46d0274207120c56a7871ec80006fc38203505c482e41e0b782082f208024281080d801c03890702e240e035834c4ea30a13988dcb3a0a013e102c0783e201d8004ad03d81248018ea6004232106895e18b18786b08261e1,
0x44ee11713d8460630054002101c83810a1d98f281463c31e40f547763ce1e18f4876e3cc1de8f3c76a3cb1e20f4c7703cd1e30f504fe3d700006ac63a10b2c400d88440e309d001448e21b09e84142820ae09f8298a9c19b0a28000ea60040001c7821631201e050848241e00e01b408407112e121010447c0638de081a16e,
0x46fe0772dd81f87060212df808c97405618d022083c0c31c780f4b96044263018864c15521504c470e0862e1835897c0c818f0470a4c11410800684260081058fa441a0bf10781bc0120790bc90807280361590fd0ba002d04f000c14a02426600bc65801b2180fc821e00238f803014207f25b027c62c15420d03906c0415,
0x42ea04024400a02e204b24a00c82de05024b00cc69a05b11f8f6c48241e18986b882e17828d865407a06623210682863e03a980106a004113e00d04ea06c2cc00a44e605d2cd00a87240312e700ac4f205c2c600980d441d1c20058b8000a1c8004cb980181c08094b7a02225c01207120572e281b89800901900474a500f0,
0x47d220d05f883c0de00903c85e484039401b0ac87e85d001682780060a5012133005e32c00d90c07e410f0011c7c0180a103f92d813e3160aa001080e41a0720d8082a27f1eb8ecc7940a31e18f207aa3bb1e70f0c7a43b71e60ef479e3b51e58f107a63b81e68f187a80000d58c742165881fe0ff048c41b01c002c076001,
0x405227302e9668054392018973805606a20e8e1002c5c00050e400265cc00c0e0404a5bd01112e009031802a107021438902b97140dc4c00480c8023a5280780dfc0ee5bb03f0e0c0425bf01192e80ac31a044107818638f01e972c0884c60310c982aa42a0988e1c10c5c306b12f819031e08e149822821000d084c01020b,
0x47aa3c61ea0f107a63b81e6828c7860000d58c7421641b062914423c13e002955022a13b03804f411814102d091882846203e118014645403280d884424120f08fc7b61431f00d340b635e0320d700a635002089f006827b08c09dc22e1450001d4c0083130d7105c2f051b0ca80f40cc46420d09e40b858c01309d40d8598,
0x40fe528078149822851b0ca93180c44ba02b12e00904b604f88400343260aa8c6811031802a0c582a820f037883417e42a098907818641c08510681c84170bc084c01075300200240f20a5012133005e32c00d90c07e410f0011c7c018004203882c7d22b21fa11908343bb1e70f0c7a43b71e60ecc7943bd1e78ed47963c8,
0x4e3c32908480f04823fc20f050c1b824020809f445e34d20996207f806a20e85e484003d0330d8082a3870430e3c07a3830108dfc0ee38902b8e0404a39401b0e480623900098e1002c5c306b172c0885bf01196ec0fc5c503716f40445d001697380565cc00c17000144c004812f819009e0018c8023a31e08e0c4c35c0a1,
0x401838400b170001439000997300303920188ac87e85ce0158ed47963c61ea0f107a63b81e6800035609f01e114448e06b18c904c0b658920989f08320001c00e147223930358c6469a41500580dc23c039051000007403c228955469841007104e800a24711304f420a14306e050415c13f05315941981450001d4c008000,
0x40f80391ff8d780c803b0009d4c00831a044107811659a0150e480622b21fa173805609e00182940484cc0178cb00364301f9043c00471f00602841144b20548c48168004203905815e3af1e4028c7863c81ea8f187a80000d5842407846212381ac4fa41020a8d3082038101296f404455408a92e009003b0009d4c00871f,
0x405e0a104512c815231205a105815e3601f100ec00246420d15a07b02490031d4c00832c00d90c07e410f0011c7c0180042038f0c7a43af1e4028c7863c81ea8f187a80000d58424078451231091c0d641e0348ac46441ad0170000ea44cb2e785e04f835e20e81a456223c0d681480007520bc12e04f85bc1a69064016037,
0x40001ab08600f089245122c9188a9e06a13e10400d22b119006b40a435a04b8d3014403800580dc0f835e20e89f48205cb02215880c64c60310c9819e52e078884003420f0cb14844804b91048c64826213004082c7d220d08180240f24ca1070ca849642e0f497380561792100e5006c2b21fa174005a09e00182940484cc,
0x496807318a021c8301790bc90807280361590fd0ba002d04f000c14a02426600bc14208a25902a46240b420b02bc210409085906c6380b62100f986c03e201d80048c841a2b40f604920063a9801065801b2180fc821e00238f80300084071de8f3c76a3cb1d68f1c75e3c80518f0c7903d51d88f247883d31dc0f3478c3d4,
0x445827711589cc5f417b1eb01bc78400018e8e146f4178035160c8264211c4815c7020251bc81b4b8a06e2de80886302092da826498003925c01489601400d601a45623121aa04806881b31a306d06980a201c002c06e07c1af107499420e195092c85c1e92e700acb6e1601c20058b8000a1c8004cb980181be8130b72055,
0x41144b20548c48168416057842081210b20d8c7016c4201f30d807c403b00091908345681ec092400c7530020cb00364301f9043c00471f006001080e06f1e10ebc7900a31e18f207aa3b71e60ec47923c41e98ee079a0000d5843007814209d908401c17708705c427616f09685d425c1730b812240fa07000e01b44ba279,
0x40160390da05c481c34717e09d422c58320989f082006b20f153843855010f09181c4463038116016245003091302684480998e1002c5c00050e400265cc00c0df40985b902a92d00e631404390602f238301096fc0464ba02b0c6811041e0458dec1ee5b70b005e484039401b0ac87e85d001682780060a5012133005e0a1,
0x44ea1162c1904c0de3c20000c7464a3851c88e3070437a0bc01a884600e0b982382ee1860ba84f42de2c024380dc9221c70bd8f580003251c60e082f0170036908883016f096800063a3851c885e02e0272038907800a1410bf84fc5540000a2050827413c231104027416e20c12240fa07000e01b44bc5840cf0d2036a036,
0x4b3402a1c900c45643f42e700ac13c003052809099802f196006c8603f20878008e3e00c05082289640a918902d082c0af2ab00c0634088002101c83c08b13f8f5cf0e3d91d78f201463c31e40f5478c3d41e20f4c7703cd1db8f300001ab08480f00d614209d091c4f417320704e82dc41824481f40e001c03690882e240e,
0x47a83c41e98ee079a3b71e6000035610901e01ac28413a12389e882604f229825427c3f501b002c6b80531a801040723ff1a7809c4f80342c5819c4ee10724302380760010a28000ea60041c18084b7e02325d01580e20a424c02f47280362e800b44f205c2c600987080162e000284ea06c2cc00a47200132e600604e605d,
0x405027902e163004c38400b170001427503616600521710259250064390009973003027302e966805416f02812580663920188ac87e85ce01582780060a5012133005e32c00d90c07e410f0011c7c0180a104512c815231205a105815e5560180c68110004203907811627f1eb9e1c7b217b1eb0ebc7900a31e18f207aa3c6,
0x401c48703385dc1be58a11885ec7ac7871ec80006363820bc01ac0e01740b805b84f63ff027914c12a13e1fa80d801634f0138d700a635002080e47fe58b03389f006848602389dc1bc17600705cc81c1450000e0c0425bf01192e80ac1792100e5006c5d00168d807c403b00091908345681ec092400c75300205d4080488,
0x47920000d5843007814220c04a8280005122001c27e04f09e81384860752298258aae0b801c002c06e4141a7809c4f80342c5819c4ee10724302380760010a2800049200613c8170b1802613a81b0b300291398174b3402a11f8f6c4fe3d73c38f640007521c28e4472638201e09000d607013d05082742460b9903811c172,
0x41ee5b70b005e484039401b0ac87e85d001682780060a5012133005e0a104512c815231205a105815e108204842c83631c05b10807cc3601f100ec00246420d15a07b02490031d4c00832c00d90c07e410f0011c7c01800420389fc7ae7871ec85ec7ac3af1e4028c7863c81ea8edc7983c11e88f107a63b81e68f187a83b1,
0x40aa4b40398c5010e4180bc89047f83281f980240f227902e163004c275036166005227302e966805427b1ff81c414849805e85d408048801405c409649401905bc0a04960198e480625ce01581a884638400b1700014390009973003038d07c97242c84c40648c904904280f28e0c0425bf01192e80ac31a044107811637b,
0x46c035e035904c81c14220c1d4c00871f006000035610c01e0f907c824706e8000ea403c0a1903800a13f02785043e413d14d114c12c45d12b913449e0380058d3c04e3590d18d2433c03720a162c0ce5950e316146ca27c01a121808e4900c3120030427706f05d801c173207091c82613b21088fc7b61450000df40985b9,
0x41684280f29078116416057842081210b20d8c7016c4201f31d4c0080a5012133005e32c00d90c07e410f0011c7c0180042038ac87e846420d0ebc7903b71e60f047a23c81ea8f107a63b81e6828c7860000d5843084208003884bc4f840a3c38f6400003d0bc906083a17916289f414049805e96701a60003a9132cb9e395,
0x42d210c210882c7d200903c8cb003600420390c07e4213004043c00471f00600003563e405016701a627c03481a884617920c06b41de2b10a90d840cc03c1f20dec1ee3830108e341f239401b0e4002638400b16dc2c05bf01197242c85d001697300305c000502780060a104513101924ba02b12c81523241240c68110312,
0x435e18d0d4826c34e0c10d2830034606a25d072c14800305089a0b641501bb0fe05521511558468b7e1a91538c7855a31f0d58f903623c41db8f301463c31d58f185643e90000e08b9009e0d60f142ec2b10ec0abc76a2ad1da0aac7662a91d90a9c7621ae13d8ad478a7bb1e09e1c7b20001590fa40342110e9083c1b620d,
0x441a16910584104260080001c7801010d20480d04f227813b83784ea2770bb00382de28413f8f5cf0e3d90bd8f580001783a9050c4e427a0b805c82e827c20380d04f63c013989d82ec00e0ba8efc2e61e00b88a142de28413e853c4f211913b85384ea30813f8f5cf0e3d90bd8f580001780359d482862471af96687e800f,
0x461c13212305bc00e00d10980204163ea0869024e3e0d900483082843e10a28000ea601f223016068603825782605643e91e30f507563c600000f40d61ad050973884200900286c40061532980864a2e2120000c3c010006194084483600900286c40061532980664a2e2110000c3c010006194083c83401a108874841e0db,
0x42dc0701a8108c3584130bb801001210600a000c2a6109081842c17e5170c9801c01a10f00104348120001879c7801020d1fa002400a24c001854ca642dc28b864c41801a108906c41e41a1948fdc6b840213e101c2ea2c40b98b0c2e220524b8dc04f60f61398174b343f41958ab08c61231af00b89941671c98c8c2f2418,
0x47b43530768d3c02a34301c12fc2004bb05292bc1300a000185140000a50981d4c03e1ac1e285e48302b21f48eec79c3b71e60eac78c0a31e1800007a06b1c1172013c40720389ec7fe1730f005c450a27d02085d408058c013122005038400b17001aa4bd0101d4c03e2b21f48ee079a0000bc01ac7041ad050850c636272,
0x4834000004001842420a18788306503da16c948866221000d000801220f1f8801416c31d1f00d4084620d1fa01c46e416f02809cc0ba4960199668054392018973884220b1f510807cc10d20480dc4a8213004043c004007006956833831a0bd80241842460b79c7c1b231e0f80c382641421f0915823e4520ac11180b023f,
0x416c4650330c747c03600500d4008227c0f005c801c1770428ca47ee35c1f890807cc5341f190c07e410d2049d4c008213004043c00400700680241842460b79c7c1b217920c05c409617b1eb000007a4c92e69634b324952ce85d02dc14320d01a45621ab0d681284fa05300005e09925cd2cc9d486b83f100d084483620f,
0x42780052320f7028213709f87d42761f423084886b83f10a280002f2418265007428641a26400b0b180262cc00a49280321c8004cb980182ce034c7280362e800b42ea04024400a07080162e000282de05024b00cc7240312e700ac78c3d41590fa47703cd1e40f547883d300000f40d609f3a9106c1280020048cb4216005,
0x44ec03413d83682ee01713e80fce3c0043a9106c2de05013981742e204b13a81b04f205c03881f42ea04024b00ccb3402a24a00c8b300292c600989100281c900c47200131c20058b9c02b2e60060b8000a0bc9060f0e3d90bd8f584fe3d71590fa478c3d41e20f4c7703cd00000f40d609f209848c6bc41323107d86c2066,
0x483027f1eb9e1c7b21ab1f206c47883c11e88eec79c3ab1e3028c7863b71e60ac87d200001e81ac80e00f0d786343520ea0d184fc35a1300d3830434a0c025d072c95c043052000c1421652e4101c55611a1548544b7e1a904f904c3563e40d88f1076e3cc1d58f181463c31e08f445643e900000f40d638220d041c2e400e,
0x400027c01a1d4c00831a09c89ec1be71f00b85d87de1710c009dc45027511396506d848a0ae91e837657e0de0e305a03860c78dd82261ae007869c13c1a504786a41361a303506b42604c41ba92f83984ae02182900060a101f0ab41422a703c09e434027317f81c438417508696f804258a07e121824a38220d027c826179,
0x42604cd012132c4de4c904d12f40be4b613692b80860a4001828407c2ad0508a9c0f017920c01ac80e27f1eb9e1c7b217b1eb01bc7841ab1f206c47883c81ea8f187a83c41e98ee079a3b31e50eac78c0a31e18edc79800001e8278b7e41300285043e413b0f8850c54013f02784f409c45d1ac114c69e3581828d38166145,
0x4068753002084c01010f001001c01a31d0870cb422232b1030ca427c27b06f9c7c02e17600709e423227718089d446427318005c440a17508805cc40816f0c3966439059b1b896343864890ae12644ca49713112541a406c00e01c42123950c90e4c41e3910c88e1431c37e10406b801e1a704f069411e1a904d868c0d41ad,
0x47883b71e60eac78c0a31e18f047a200004f0aa05543820d610683fc48212f8c5c47e58711690681c834b1a6042802844e14e041c14e109072843418813e00290b849a42c125108048e13d04604ec0e01430be85040b400800491806b64620dc11504a600500d800c12835d11b0d7c29e3510d085140005341f190c07e427c,
0x4b7a26e2dc89acb6a1c925782601400030a2800014a1303a9807c35841a1c1808455611a1548544b7e4130bc90600d64071e20f4c5643e90378f087823d11dd8f3876a3cb1d88f2475a3c71d58f181463c300000f413c3c500786bc31a1a9075068c27e1a706086941804ba0e592b80860a400182842ca5c81e286ac7c81b1,
0x478a3c81ea8f187a83b81e6800007a1ad1fb8404b9a01326481287220ad1ae8fdc92813e1940f684163ea038007041a3f408690240da422109802000e00d004830848c16f1920aa0e3e01718704c82843e122e0d5c2ec40d0b88fe888c0581c683e46b21901c382187020251be81306f206d1a180e0b92165262849cb860be,
0x47843b81e68f107a67bb1e08ac87d23c61ea06ac7c81b11e20ecc7943c81ea800007a1703a91c7828635f1a88fe801200500d800c1285341f190c07e4213004043c0040070068cb42160090611c7c1b214220804f42f813b09b11940cc46309191542b21450000d801de35e0170d4004075300f92f003c4ca00e933039e09e,
0x45ae2b10a90840034361033083c32e20d16d11902165250d80cb0128002004801416c31d1f005e483006b203974005a37f03b96ec0fc4b603a069801e1a3009132803a1af02302940be1a500893200581a900812f003c09e1e286b47ee00700690c07e45341f1884c0104201f3043c00420b1f5043481200906105ec7ac06f,
0x435201025e007813c3c50d68fdc2f63d60378f087703cd1e20f4cf763c11590fa478c3d40d58f903623c41d98f287863d21da8f2c00003d1c11d48e3c1431af8f8001c17509705cc2e016f09685dc2e207000e01b437e5861170d284a027718589cc0ba27b07a09e40b844f14e967414059a0a7963034231719589f00d251f,
0x42de0821a7809c2e608e249813490a0422c5816490e03703600700e241c1398174b3414f18e05f44f806922a094c5620f81a88fe82f24181c20058b8000a1c8004cb980181c08094b7a02225c014471e03d2e5811098c0490b8905c0d64071bf81dcb7607e25b01d034c00f0d1804899401d0d7811814a05f0d2804499002c,
0x49700511c780f4b9604426301242e2417035901c6fe0772dd81f896c0740d3003c346012265007435e046052817c34a01126400b035201025e007813c3c50d68fdc2f63d61dc0f347883d33dd8f045643e91e30f503563e40d88f107663ca1e18f4876a3cb00000f470414313e81b47f417b18d811c8a41580bb00382ea0e9,
0x434c00f0d1804899401d0d7811814a05f0d2804499002c0d4804097801e04f0f1435a3f70bd8f580de3c21dc0f347883d33dd8f045643e91e30f503563e40d88f107663ca00000f470475238f050c82617b18d811c8a41580bb00382ea0e90b7820869e0270b9823892604d2428108b1605924380dc2f24181c08094b7a022,
0x47883b31e50f0c7a43b51e5800007a38213b09e04e41761fd00382de12d0ba84b82e61700bd8f580001780b809d84f02720bb01c47c000e0b784302ea12e0b985c02ee17124307040e001c0368fe84f630913c84644ee14e1950aacb3606413e10748c41b81af8f802f24182e700ac2e2417035901c6fe0772dd81f896c074,
0x41d216f04105cc11c493026921408448701b81b00380711f005e483038101296f40444b80288e3c07a5cb022131809217120b81ac80e37f03b96ec0fc4b603a069801e1a3009132803a1af02302940be1a500893200581a900812f003c09e1e286b47ee17b1eb01bc7843b81e68f107a67bb1e08ac87d23c61ea06ac7c81b1,
0x435e046052817c34a01126400b035201025e007835a3f709d81c08c41b80bb0fe84ee14e13c8464b360641398674afc14a1a1016088e3e10a2800028641313e107499401d2e700ac13c3c50bc906078c3d41dc0f347883d33dd8f045643e90d58f903623c41e18f4876a3cb1d98f2800003d1c11d48e3c35e036906c01c175,
0x46ba1221a885648c01f522a07b827c00509e87b428229f22803e88a415819502a064e07118c827462e0e61a6816c69e02718d811c92c263249813490a04224183ecb120bb2c5816490e0371c20058b8000a1c8004cb980181c900c46fe0772dd81f896c0741c08094b7a02225c014471e03d2e5811098c0490d3003c346012,
0x44f417100489f40e001c036906c2ec3fa13986744f211913b8538afc14a2cd81904f841d0bc90600d64072650074b9c02b1c8004cb9801804f0f1400e00d10980206840582238f8428a0000a1904c0de3c21e20f4c5643e91e30f5000003d1c11d48e3c35e20e0ff841e3e7194021463808424a04989100fd2cc8fc4b1a041,
0x405a37f03b96ec0fc4b603a0e0404a5bd01112e00a21a6007868c0244ca00e86bc08c0a502f86940224c801606a40204bc00f027878a1ad1fb851400006f1e10ee079a3c41e99eec7822b21f48f187a81ab1f206c47883b51e58ecc7943c81ea800007a3823a91c787b43da1068fd04163ea19484f861c2f8086902492a0ad,
0x47a81ab1f206c47883b51e58f207aa00001e8e08ea43f415b0c6423048413009e82e207000e01b437e1761fd162445e58611709e446a27711a09cc60e27c03496647e22b10a90d7424434d1288d284a036103311803e8450030913c5364641ee04e88201410bf84f43ec4630918d7883814320985e483006b20397300305d0,
0x47943b51e5800007a3821398f687f427917b89dc4502730ce95f829434202c09f08164471f08c7048c31812085dc02e14306c80181b071e1ed05140005c0005174005a4af04f16f40444b8028869801e1a3009132803a1af02302940be1a500893200581a900812f003c09e1e286b47ee3b81e68f107a67bb1e08ac87d23c6,
0x403816e00701b41761750eb05cc3a85880cf85e483038101296f40444b802885c482e06b2038dfc0ee5bb03f12d80e81a6007868c0244ca00e86bc08c0a502f86940224c801606a40204bc00f027878a1ad1fb85dc02e71e0021d487e806f1e105ec7ac7871ec8ee079a3c41e99eec7822b21f48f187a81ab1f206c47883b3,
0x4ea43f40b8905c2f2418035901c7080162e000287200132e600606fe0772dd81f896c0741c780f4b96044263012434c00f0d1804899401d0d7811814a05f0d2804499002c0d4804097801e04f0f1435a3f70378f087703cd1e20f4cf763c11590fa478c3d40d58f903623c41e18f487663ca00000f470440b0e0921c218070,
0x44e406a0bc01b42e07531e28084b7e0231c1102c9740aa0d3003c35a3f70d781183460120d2804414a05f0d4804099401d26400b097801e04f0f145643e91db8f303563e40d88f10f763c11dc0f3478c3d41e20f4c00003d1ed0fe84f214d13b8bf8b2e0892c386fc0d801c03890784e63da18e09182ee0170030360e3c004,
0x47f00a51f60aa461e5cc08d96d00da3900690ddc6be2ab11d0de083e4940c391ec3f05b607b85b801c3840e18de84ba1750b685cc3aa58c119160822c57f11389d006827b06d06b403e27d01f9c780082a703c06ac7c81b11e20edc7983c61ea0f107a63b81e69eec7822b21f485ec7ac7871ec89fc7ae0002df85d84f0276,
0x49182bd24202089001fc15381e014203e11f8f6c88e3e10a2800028640e15486a8b9811b01e8f683563e40d88f1077a3cf1da8f2c7623c91db8f3078c3d41e20f4c7703cd0518f0cf763c11590fa40005bf03501b4ea42461c88e142de3f4007869c1541a300906940221a900812ec0464ca00e93200584bc00f06bc08c09e,
0x40983b11e48ac87d200003692004fa09f0d68df47ee07a1a1103c06c41212090906aa0391a681486920351a780546a00200d6003c34e0aa0d1804834a0110d4804098206e25c808896a05525d808c99401d26400b097801e04f000c35e0460528fb05563102e2015cb780252dc0130b6806d1c402f07000421be02e46f041f,
0x40444bb011932803a4bc00f02780061af02302941341a5008828407c03b000892400c23f1ed911c7c2145000050c81c2470228c6048200606c00f47b41ab1f206c47883c31e90ed47963b71e60f187a83b81e6828c7867bb1e08ac87d23c41e98000b7e06d3a91c7c90027d2de972c9923f801a8d205fa4b502a96106cc5b8,
0x40061af0c8827c0581a9169869c5a41a31688a9c0f00a101f0aa43545cc08d9eec7821ab1f206c47880a31e18f107a62b21f48edc7980002df8e449903f71fa80d801613f06284ec0c203920b11448082412120d2433c58512f0df47ee35b00c8d340a434f00a8d7009435001006b001e1a7055068c0241a9008131c0884b9,
0x47d800e0ba85b42e61d513a00d04fa3ec13d83682f63d63c38f644fe3d700016fc2ec27813b09c82f006d0b81d48e3e4c90b70fd87f05ca01e96f004a38e0268e00084492074121011a48115a05c801c1751fb09ec1b42b21f485ec7ac0002df85d84f017803685c0ea471f26485b84fa3ec1d806b001e2aa1f606941800a4,
0x447e3db2238f8428a0000a1903807a3da0001d486a235d1af8d386a43541ab0d6848c3f800705d422017310205bc30e17b1eb00002ec1780b812507ec0161c28fd0b8000a0b70fd813c00305282689903f705080f8ea63c512381145643e91dc0f341463c31e20f4c76e3cc00016fc2ec27813b09c80d417803685c0e3e391,
0x401210b03780147f220e1ff001c01a213004082c80210d20480247d010f0010000e3c31a1948c7465632620380142760700a0816827e04f09e81388c407c22a01948a609501b002c0720b801e8f6800003a0a205086a235f1a7155c7f400712286684860752a502dcaae0b801c002c48240001b81e868441101d8004492006,
0x4ac807b0001c786a235d1af891c63432601b90487ea13f06304ec0e045f0ad11880f803600580e412e03d1ed00000741440a10d446ba35f1ad158c81e03413d852c4fa0b32c507004ea16d24384344fe3d73c38f6400038313c09d84e406d1a70c682ea40b00705d41d217307405ec7ac0000bb05e02e016e2490ff8806002,
0x41544bb011931c08809e001828407c0a504d13207ee5be0108e401a44941fb172807a38e02692487fc03d1ed0ed47962b21f485ec7ac3c31e90f107a60a31e18edc7983b81e68f187a87bb1e086ac7c81b11e2000070617613c09d84e417803685c00741440a11c782dc247209901c65414518e01d86500ab2b3056cab003c,
0x44e417803685c0074144124050847c71e0b7102c00a1410f984ec0c213f02784f409c45f090914414445304b00e00160372090c9c0c634d02912e40445bc0128e0008448404685c801c1752058c6c0605571fd0d3c02a5632078d4004035c0250d7805c35b00c86b001e1af023068c0244ca00e86940221a900812f003c1a7,
0x40885ca01e8e3809a4921ff0d70094241065890c0ea5571fd0d4004035e0170d3c02a1ac00786bc08c1a3009132803a1a500886a40204bc00f069c1544bb01182780060a101f02941344c81fb96f804239006912507ec3c31e90ac87d23c41e9828c7863b71e60ee079a3c61ea1eec7821ab1f206c47880001c185d84f0276,
0x40144bc00f02780061af02302941341a50089c7c7d84c81fb8e401a44941fb08fc7b6143207092400c14500000ec0027531e2828407c5be01089fc7ae1ab1f206c47882b21f48edc7983c61ea0ee079a0a31e19eec7823c41e980f47b40001c185d84f027613901a82f006d0b8104c00e24720989141225632078d6c0324c7,
0x428a0000a1903807a3da0001d4869c35609d00e47d800b01b81f007224f23181c089813401e8f6800003a1af8d202763c514004e800a27401a05042ea13f0b984f43bc27b0a589f416631b01816283802461fa121c21816e205955c7f434f00a8d7805c35001006b001e1a7055068c02438400b06a40204bb011932803a5c0,
0x496a05525d808c99401d26400b013c003052817c97820b05080f8b7004c1be02e49001382e303347140ff24706100760010a2800028640e3a98010e3e0451590fa47863d201e8f6877e3d01d88f2476e3cc1e30f507883d30518f0c7703cd00016fc2f006d0b8891c35a35120580142822a609f813c27a04e22d89588a6096,
0x414a40b001827c03c0a507092f40402b107c0d448160a101f170047a3840ae12202760a31e18ee079a2b21f48edc7980002df85e00da17112386b47ea03d2e5811071c0892630064b2c03b1ad103c4f81742b1018c27c3f5193104806c00b01c8fb02763c518d80c0aae3fa1ab80e86920351a780546bc02e1ae0128986162,
0x43460120d2804435201025d808c99401d26400b097801e04f000c35e046052902c14203e0d58f903623c41db8f3078c3d41e20f4c7703cd0518f0cf763c11590fa40005bf1c28aa835841700786bc31c1a504786a41361a3035069c1824bd02f92b80862a703c0ab41421ab1f206c47883b81e68eac78c0002df8e145541ac,
0x44ec27203505e00da41801e15640d6036005891000e0391f6090c0ea13b1e289048485571fd0d5c07434901a8d3c02a35e0170d400404c30b112d40aa4bb011932803a4bc00f00ec002145000092400c23f1ed850c81c75300f80f47b43bf1e80ec47923b71e60f187a83b81e68000b7e5b92e386b448c09f205803c34e0aa,
0x42e03e024387080e001c03690600de3c200005d84f02761390e0c0d41781fa83e06a220b158038497a05f052000c13e40b1238fd435841715588e8b8c0cd2e008f4b7004c2db03dc7140ff1c205706f80b91bd0d9091c18424404ec90013823f06042e041305080f8b7c0211dc0f341463c31590fa476e3cc0000e0c2ec278,
0x40241a500886a40204bb011932803a4c801612f003c5be01086ac7c81b11e20edc7983c61ea0f107a63b81e68ac87d20001c186b013e40b03e922040238400b0d400405c000512f003c09e00182941c207004009f08142b21f48ee079a0a31e19e1c7b200005005e45601ad1fa8fd40003830bb09e04ec27203505e07c0083,
0x47883bb1e70eac78c0a31e18ac87d23b71e6000070617603586b07ea00f0d3827834a08f0d7842435209b0d181a895c043052000c13e40b0d68fd45623161a78ae490e1c203802004f840a15381e055a0a105080f8b7c0210d58f903623c41d58f181463c33c38f645643e91db8f300003830bc904c01e1af166869c1541a3,
0x47a83c41e98ee079a0a31e18f207aa03d1ed000070617613c09d84e40391ee0f702821f70a2800028640e01e8f68000752232105c7de1710c012282ba47a0dd8e1831e37608986b801e1a704f069411e1a904d868c0d44be0e612b80860a4001827c8162a703c0ab41420a101f16f804217920985d421a48609286ac7c81b1,
0x47f4494019166005258c0130d3c02a3920188d7805c3900098e1002c35001012ec0465ce015932803a5cc00c17000144bc00f02780060a50121330420360092028407c5be01096281f816f08605d421a48609280ec002145000050c81c46420b9d4c03e1ac1fa81a87c01792098ac87d23b51e585ec7ac27f1eb8edc7983c6,
0x478c03d1ed000070617613c09d84e441820a8e0404a31802a16f404441c03000100124b802904180280032018d3014410b07184241c4450030843481213a00280247d010f001001c01a24701805043be32a07b0c701e83280d29c7c1b431a0a585c801c13f02784f409c27a01a05c4096275036114c12c27d0599668054557,
0x405256403d956007834f00a8d7805c3900098d7009435001012ec0464ca00e97300304c801612f003c09e00182940864af0758d0c0f403600580e47b84471f088fc7b6143207092400c14500000ec00275300f86b07ea58a07e01a87c00a101f16f804217920989fc7ae2b21f48edc7983c61ea0f107a63b81e6828c7863ab,
0x43505b20a80e140fa37912e0dd84b2070139922027447c06391ec3f016e00705d43ac1730ea05c44e82a703c0ab41420a101f16f804217920986ac7c81b11e20eb478e0a31e18ee079a2b21f49e1c7b217b1eb0edc7980001c185d84e63dc0180c6829624600389e806824303a89d40d824106609140d627d059955c7f4598,
0x40001780bb09dcea43511ae8d7c4f824012100dc83600b01c849006e07a1b088406840eb266809095c04301d80048c84172238f8428a0000a19038ea601f01e8f687903d51d58f180001ad0528f806223441638ac01c21ac007869c1821a506006bc2121a904d868c0d44b0134829000609f0050aac61a2a9186170402c5b5,
0x413c00305080f8b7c0210528f800de3c20bd8f58f0e3d90518f0c5643e91db8f3078c3d41dc0f3407a3da1e20f4c0003830bb09dc35a17020e00382e63bc0b885d02de17309f001448c00709d81c027a08c0a0816848a06b23101f08c00a322a0194ab003c0ba875c28a000124801847e3db0a190382f63d601e8f68f0e3d9,
0x47e83f41238a040d801c09d00140d61250a085d490e10c0b700382e610703882b49283f60ba875c7080162e000287200132e6006027a04e09f813c8a609601c002c06e41b0bc904c6b804a26400b04fa0b32c503cc4820cb12181d4aae3fa01d800428a0000a19038ea601f1a8008097801e1a780549760231af00b899401d,
0x401603720d890c0ea24106589f41665571fd0d3c02a35e0170e4002635c0250d400404bb011932803a5cc00c13200584bc00f02780060a51f0050c81c14500000ec00275300f828407c5be01085e482658a07989d422c5831158ec47922b21f481bc78403d1ed0edc7983c61ea0f107a63b81e6828c7860001c185d84ee1ad,
0x41361a303513241344ae021829000606b1fa827c8161ad1fa16604682a703c0ab41420a101f16f804206f1e106ac7c81b11e20f107a63ab1e3028c7862b21f48edc7980001c185d84ee41b02a96e00984b401a8df01723481e281b003813a00281ac06414114181c43b6495025920027017020e04fc09e13d027114c12c038,
0x47d20001bb16cc7ae03413f8f5c00027213b09e04e827c13d0f1001e1b11e206ac7c80000d206883581a80d706987ac00e0bd8f580001700bb05e02e816e0b90f0c0060a31e1800014009e0520f0803806f1e100000d40700360fd401603d1ed000007403601c0fd003807108481b43901ae0078e447ee1a704f069411e1a9,
0x45643e9000170870e42800b0ac87d20002e08e1084e0211590fa40005be1c190983522b21f480007045bf21280945643e90000e04b7842303b8ac87d20002dd0dfc84404c1590fa400037d2dc10841ee2b21f48000b6c37b20f81b45643e90000de4b6841e0d40ac87d20001bc16d48381501590fa40005b21bb8f901582b2,
0x475a3c7000027cb6a4b11e3010c7563c600012b814a4321340eac78c00005096cc8620981d58f180000a125790c006c2b21f480007285d121780c45643e90000e48b9e42e0098ac87d20001c8173485a03d1590fa40005ca1c790b01f22b21f48000b9038d21583345643e9000171871642a02b8ac87d20002e20e24852086,
0x479400005096ec87407f1d98f280000a125b90e40fc3b31e5000013e5bb25b8f244d63b11e480001425b921c07287623c9000028496a43702a8ec479200004f96e496a3c81350ebc79000005096dc86c08a1d78f200000a12598f1c4d23ad1e380009600a521a872475a3c70000284b6a4340340eb478e00005092c4866099,
0x497a0a522103547703cd00002849785c022080287703cd000170013e44000f0ee079a00025e027c79803e1db8f300000a12df90fc14a3b71e600001424bb21f008c76e3cc00016fc13e4bb1e589b876a3cb0000284b7a43d06a0ed479600005092e48780221da8f2c00009f2de92e479426d1d98f280004b605290ec4d83b3,
0x47a01631df8f400000a12e3912439c3bf1e800001424c3224058877e3d0000027cb8e4c31e7858477a3cf0000284b8a4470e68ef479e000050930488c06e1de8f3c00009f2e2930479c1cc1dd8f380004be052911417c3bb1e700001425c322204007763ce000028497e44306b0eec79c00004f970c97e3cd02f8ee079a000,
0x47a800005097389944500158f187a80002e7027c89e01d1e30f500004ca04f8f4c1343c41e980009920a522704047883d30000284b984c822680607883d3000173013e44c0160f107a6000264027c7a41661e18f480000a12e5912c1ae3c31e900001424c722501107863d2000027cb964c71e885907823d1000027cb924c5,
0x48b02733c38f6400027303805bc81c40e01e8f680007520a1915c25403d1ed0000ea4141122915825003d1ed0000ea424309f915420a03d1ed0000ea424109e8f540483c81ea800099a0a522a09c07903d50000284ba04cc22980b47903d5000174013e4520e78f207aa000266027c7a826f1e30f500004cb05291442ce3c6,
0x4f0e3d900009d42ee46213b1e1c7b200013985dc8c239e3c38f6400027903805d48c01d73c38f640002770ba917c2da7871ec80004ea17522f0758f0e3d900009cc2ea45d0839e1c7b200013b81c02e645c0ea9e1c7b200013a85cc8b61d43c38f640002730b991684ea7871ec80000e017113a91644e87871ec80004e6171,
0x47d24021590fa40000a103586b44fa35c1f10f8807a3da00000e88ca3602b48f787bc03d1ed0000ea435612280e06b43541e081185643e93dd8f040000a40d7919c3b07bb1e080005621af1ec8200f0e3d900009f42f2070233037cf0e3d900005dc0e027b23289e0f0e3d900009e42ee46406f1e1c7b200013b85dc8c6277,
0x40da1c80d70f587223f70d3827834a08f0d4826c34606a264913895c4320520f0813e40b15381e055a0a105090fcb7c4262cc08d40d60fc2c5868000038313c86b07b43fc01e8f6800071e19484244823db1ed80f47b40003a9050847e40421200f47b40003a90d2048240220200f47b40003a909006a234e2289118698319,
0x482431b0181c7c08a32703189187f05632078d5c0743530768d6c03235501c930c79e4bf1e6931c7a24c11e717188545c221417288585c42148e286d63861b48e381123881308d700944c81e9155c7f403b000851400014322b9d4c03e35001012f079835e01713287a60002c79644b265970d6827c69c06d1fe0fd40e2109,
0x48603f20878008a683e31098020e3e01700005dc72a0711ed0fd82e21db24a82b40e03f50368ff069e0151c810b49763cb2e6113013c3c20528f803583da03583f04ea1162cb0534b242332c80c0cb1c3022c58680b0622c13c10604ee41b1398f7014243f2df10982f24130000e0c2ec3f805884e87d845909000e07e8037,
0x48ca0711ed090c0ea241065955c7f434f00a8e5085e35e0170d7009435001012ec7965d022913287a64c81e912f079809e1e102947c00a121f96f884c27323089d48c427723189e48c803b000851400024900308fc80814322b9d4c00871f00b85d87f00001c186b47b8009002806c00609419684449320a400489f400e00d,
0x49964511ca864899a45413e01a4ea600438f805c2ec3f80bc904c5623d90d70f5834a08f0d181a854e0780d4826c55a0a10d3827895c4320520f0814243f2df109813e40b0d68f700003830368f2c85838e044972c7a259601d931803235a2079588122244003891c06031a09c921838006c1fa81ac1f858b05989f078827b,
0x485c24d216092884024701b0fd048a148121851c48214600400240721242b48f7800a01b00182506c21a6196844465620618e843865213e2ce899893226524b898891215c24a834800e00d2180fc821e00229a0f8c42600801d8004492006232105c47e4040a1915c7223f726491386fc20825b10ec70a18e25e910872620f,
0x434606a266915097c44525810d495c4320520f0813e40b0d68f7088e3e1232105c2864570a2800007600129a0f8c8603f23a98010426008087800800e00d38f805c2ec3f80bc904c14243f156828454e0782df10980003831fb88b469634a2c3097caa622024187f862e23f20d0390214014083829c2120e5086831048c007,
0x40005bf1e5805020e0810868a342160c3084822c82a3262118cd083e244004002400a01b001825065a11124c8990b381a61b004900703f401b81e86201fb18f080868422918d04e48f825a2450574afc1bc24304940d43f50368f2c4f8069038842472a1921c3063c6f02c81bb044c5623d90d70f5834e09e0d2823c35209b,
0x4686038266114c98e44a261912098244625d90f897243c25b90e496a43725790c01403c20528f8035841a04f9148ba242f13e0f104e646113b918c4f246413a91884f6465124801847e4040a1915cea600438f805c7063f71548f645563dc00001c02ee3941e58468b7e3cb0000aac7b81512df8f2c0002a91ec90947063f7,
0x448c2450d60fc08341ad1f8027c8805c12138e1404c58d0208d440784471f0851400014322b8e0c7ee2a91ec8aac7b80003a909f40d62462ac00dc7be3df01c9058488007123852465a11124c89900d43f50368998ad01b92ce06984863ed120900806c3ee1b003bc6b60191ab80e86aa0391a7805469a0521a58630692035,
0x47ac496019925006448801406bc8ce392217068c024390216869402238421382948841a9008173889e4ca1e997308984c81e917008804bc1e60278834007006843c004145000050c8ae10d20485048ac59601d8d6812e56204880e07e803b00080dc7be7530021c7c02e5590358e0c7ee2a91ec8aac7b80000bb89f40d6008,
0x428a0000a1915cea60041058fa821a40938f805c00017713e81ac0102461228fe00a841c030001001231920a84180280032018d3014410b07184241c445003084e800a13f02784f409c45304b0d3c04e58b033921808e31a2038c9c0e249302f0e3c858381211972c7a25bd1e513180924b80288ca81503280428c701081a6,
0x46540a8194021463808419381c464a18624b00cc92803224400a092605e248871872442e1c810b47084271c790b071a42b2e7113cb9844c2e01100b963d12e48f4013c3ee26300649881900d60fc0b2c03b2ca068c6860b71ad025c6b035601c0fd006e3df2b10244ac02f12ac81aca9619a003803421e00201d800488e3e1,
0x40ea5620a20e0c7ee2a91ec8aac7b80000bb89f40d624301c8fc080e3270388ca81503280428c7010849302f1258066494019122005038f2160e4885c3902168e1084e5cb1e8973889e5cc226170088009e1e102848944c600c82947c071f00b80002ee06b1ad965c6341ad1f58024006403002833c21606f297066041c3eb,
0x40d624612000dc13e3fc02f0e3c858492038972c7a2326203931809232a0540ca010a31c04206987ac496019925006448801406bc8ce392217068c024390216869402238421382948841a9008173889e4ca1e997308984c81e917008804bc1e602788341ad1f58c6c08e487033962804e59601d8d3817035a04b9c7c02e556,
0x414a3fb153869cb6a41c2d98f5c6f23611bb86f0b022f92bf88a468a3451a181e806c3f401c8fc0a9a2e6121001c076001124801847e4042238f8428a0000a1915cea600438f805c7063f71548f645563dc00005dc4fa06b123091048040b20a0e4885c3902168e1084e5ce22797308985c022008fc80814322b8000ea427d,
0x4422172217829c20c014085838c2120e209d001427a3d50a082b827e0a62a5886848040b1228fe000e00d087800842600801d800488e3e10a280002864573a980104163ea0869024e3e0171c18fdc5523d91558f7000017713e81ac0102461eb8fb469e0151a6814869618c25d90f897243c25b90e41403c20d6106813e3fc,
0x489832a0541258066392217173889e09e1e102947c00a11f69d4c00871f00b80002ee27d035891c0721ad18d0fb026613a1f6112436635701d0d3c02a3450a0130c8904bb21f12c48660003a900e435a0a11f68fb835841a04f913cb9e42e1c980cc92e0a81a182dc6560d101c0fd000400901b89fc00a27e106006841e1dd,
0x43520102e7113c9943d32e611309903d22e011009783cc04f106835a3ec18d8fb8e3e0171c18fdc5523d91558f7000017713e81ac48e0391f8009c69c0b82c5819caac030243011c7063f700005dc4fa06b12380e46363ee1f5965807635a04b95880c63262038c701084880140e1084e5c02200ca010a4940190e4085a5cc,
0x47ac1a500893207a41af23382948841a900812f07981a300913287a609e20d0e0c7ee2a91ec8aac7b80000bb89f40d62470d60c9c7d803b1ad025cb2e05e2b1018c9240711c790b064c4072e58f446540a8263012465008518e021092c0330d30f5892803224400a035e4671c910b83460121c810b434a0111c2109c14a442,
0x4834145000050c8ae0361fa00ec0027530021c7c02e0391f80e0c7ee2a91ec8aac7b80000bb89f40d62470d60fb807635a207965c0bc56203192480e203b000851400014322b9d4c00871f00b8d4008258c0130e1084e5c02200d700a65980148e4085a5cc2260d780c859a0150e4885c5ce2278e3c8585cb1e893180921a6,
0x4002145000050c8ae7530020d787d800038f09f40d624701b86b46a20a11fc1140b9e42e0500f0872602a04f8f4cb3606426580b814a3e000009f40d61ad1af0fb004e34e1fd162c0ce556018121808e31a2090c9c7d835e0320d700a63500209668054598014963004c3922170e4085a384213973889e5cc226170088009e,
0x46bc3ec0d60fb87063f700005dc4fa06b1238d447d63eb2cb00ec6b440f2b1018c64c4120a280002864571af0fb06b804a2640f4813c3c20528f801423f801b0fd00760013a98010e3e01701c8fc03583ee00005dc4fa06b1238d446343e22090c9c0c631b018158c81e5571fd0d6c03234f00a8d707c44c722512ec87c03b,
0x4b180080d68f887d600903c8cb031249805e90c07e410f0011c7c02e0000bb89f472a06b1eb8f8848c3d700009f42ee06b0040fac8820a01e1170484e09f1e60e1404c4bd01016340823511f582947c01ac1f700004fa177035891c7c40271a70fe8b160672ab00c090c04718d0f880760010a280002864573a98010e3e017,
0x463209d18b839862a18224403f492604d24783fc91a0bc24281089060fb24082e47084271c790b071642a1c490a47024231bf90886fa4212e01104b9644b2e39124b8a4472de90f4b7643a2dc90e01403c204f8f3097a0200528f8000e00d087800842600818d811c90e0371058fa821a40938f805c7063f700005dc0da350,
0x434a0111c2109c14a4420d480409943d32e611309903d22e011009783cc04f106835a3e21058fa821a409003803442600801d8004ea600438f805c63604724380dcb1a0411c18fdc5523d91558f7000017713e81a80da2471a800207d6014083901821240508590200040090028fe441e3e718e021064e071191880c64210f,
0x42ee27d1ca81b448e3501f1014c6ba07b2cc0498aca0ab24a82146520d0298832841801a10882c8a480b5001002441e3e70028fe463209d18b839864e40c24281089060fb01b0fd071e42c1c0908c6fe42201c8948b963d12de8f28b763c92ac03c898c04925c014496c07418e021034c3d624403f435e4670d1804872042d,
0x478c09e1e112c02800a51f002848680001a296d435a3eb1e102847da0a51f006b083409f220170484e38507e80e07e848904200dc37231d0498d801404201f316704ce10d0bd15a42924990c4907835e32d03c80207d658d02090c07e410f00100ec0027530021c7c02e06b1eb8c6c08e48701b8e0c7ee2a91ec8aac7b8000,
0x48a006122404cc27400509f813c27a04e0a081688a609622a0d400703f42ac81d806e1b918e824c6c00a02100f98b3826708685e8ad214924c862483c1af19681e48603f208780080760010a280002864573a98010e3e01718d811c90e0371a7809cb160591a80f887063f71548f645563dc00005dc4fa395036891c0123ec,
0x47ee2a91ec8aac7b80000bb89f40da2471a880203583eb00285043e613b03084fc09e13d027117c242451051114c12c0000a2050869c34c1ad00e478c3d60d3814435e2c90d1804834a0110d480409723ca2588f189943d32640f489783cc04f106835a3eb2de108cb6841e1c002ec6f025b2c4016cb0022a1a602886881b3,
0x409a597044921408458905d920c1f638f2160e0484637f211172c7a25bd1e516ec7924c602492e00a24b603a06987ac1af233868c02439021686940220a522106a40204ca1e997308984c81e912f079809e20d001c01a21300400ec002145000050c8ae7530020c6c08e48701b8d3c04e58b02c882c7d410d2049c7c02e383,
0x463a0a11f8018c64c4122b1903c6bc02e1ae01289943d32640f480760010a280002864573a9801000071e18d091c6a21ad01b8d6813e3ee0298d740f659809315941564950428ca41a05310650830034211059149016a20f1f38c700ec55801e00d87e80391e300080120051fc8c9c0e235b01d8c6413a34d02d8c5c1cc493,
0x4216408001002441e3e70028fe4646203190843c63209d18b839862a182193903091e0ff24682f090a04224183ec9020b91c790b071642a1c490a47024231bf90886fa4212e5912cb8e4492e2911cb7a43d2dd90e8b72438003803421e002109802063604724380dc4163ea0869024e3e0171c18fdc00017703501b470a008,
0x412e5971830d6c0324c71e8972885809e1e102947c00a11f69d4c00871f00b80002ee27d036891c35a0391c78fc08585cb1e88e381124c600c965807635a1f702787840a11f80c700ec55801e1c7c02e31b023921c06e3840e196303420a51f006b07d63831fb80002ee27d03501b448e35100400dc7f6014084901420e406,
0x44820cb2b1825caae0b8000092047c34e1230d680723e221196f479438005d92e00a458802d8d3078c35b01d965c11238f1f802787840a11f680e07e80371fd82947c01ac1f580247d83501f100ec002145000050c8ae7530021c7c02e06b1eb8d3c04e58b02c8e0c7ee0000bb89f472a06d123901458232703192486da563,
0x40244ca1e986bc8ce0a522112f079834303d111c7c2145000050c8ae0361fa00ec0023831fb8000ea427d036827c0702431f6006841a27f107877442217208300502160e3084838827400509e8f542820ae09f829821e002109802028a0000a1915cea60041058fa821a4090001c7848c00801b89047d60071228244486075,
0x485a5cc226068c0244ca1e98e4885c5ce22786bc8ce0a522112f079820b1f5043481271f00b8e0c7ee0000bb89f40da24604f802071c3f01eb069c0a21ad01712e479435f1e296f084613a0028e0017613d02716200b645304a8d2449c34c1ee84fc8aa14109495580ea5511748d3c04e58b02c86a40201a500893207a41a3,
0x418c1ad010163408245f0ad0d4407834912705048ac56204895640d6551175091000e2431f609047d60361fa00e47c400200480147f23270388d6c076493026965c112007006843c00421300400ec002145000092400c23f202050c8ae7530020c6c08e48701b8d3c04e58b02c86a402038421397008801a500893207a4390,
0x4074144124050847c34e123027c98c3c91e284e800a35e03204f411859a13191801464970540d700a632b068966024c42f053925410a10600a0ca41a010908194c419420c00d042c81020f1f38c6413a317073121408448307d8e0484637f21108441645bd1e516ec79252405a92e00a24b603a0c701081a61eb12201fa13f,
0x484e5cc226170088010f00100ec002145000092400c23f202050c8ae7530021c7c02e31b023921c06e34f013962c0b23831fb80002ee27d036891813e3ea0038904196245048890c2885571fd158c81e35b00c8d7805c35c0250d400401ac1eb069c0921a900806940224c81e9068c0244ca1e986bc8ce0a522112f0798000,
0x4e3e0171c18fdc5523d91558f700000700bb8f8819824000395900f62450358d700a655801e166024c350020925410a58c07e8ca436448904210b03d031d04984280284201f304245202431f600d87e810d0bd041c51442a19e80e47c441e0d78c9c0e235b01d80207e0493026965c11238f216172c7a24c61e48e4085a384,
0x400027d036890c7960071228f044863dd12090086b60191ab80e86aa0391a681486920351a180e00723ed2639128986448260911897243c25a90dc95e4300500f0814a3e00d6106813e3ea123901469e0272c581640d83f50358f5c7283cb11f901028645712480184f83c43a980104f646513c91904ee46313a91884e6461,
0x47024231bc907806c3fd2e19110b7a43d2da90d0b664310500f0814a3e00d61068ea603f1c18fdc5523d91558f7000017613e85e02e02462ac02787ae43c0500f089700520528f806983dd0d6106868607a04f8fb006c3f401c82e0aac07501d800488e3e10a280002864573a980fc69e0272c581647063f71548f645563dc,
0x47945bc21192e00a238002106987ac48404106b441816e1ff0d6c076493026965c11238f21606bc8ce5cb1e8868c0241a500882948841a900813187924ca1e993207a44bc1e600ec002145000092400c23f202050c8ae75301f85c410648701b8d3c04e58b02c8e0c7ee0000bb09f42f006d123027c7be40d0358f7c70e428,
0x47b800005002787ae3fe0b7831c92604d23e86f471e42c1bc9078b9644b2da90d02e208324380dc7063f700005d82f006d0508f2c06a34820112d486e240003828078424503582947c05581eb86b083409f1ef892400c23f202050c8ae75301f85c410648701b890c7963831fb8aa47b22ab1ee00002ec27d0bc01b448c3ea,
0x49700522de108c6983c61c001080703f4242020806e3ee0b70ff86b603b2498134b2e0890b8820c90e03738f81146360301230fa8aae3fa01d800428a0000a1915cea603f1a800809783cc1a7809cb160591af00b89943d304f0f5c1423cb1c18fdc00017613e85e00da1ad1c70f087c00a41e106b08343831fb8aa47b22ab,
0x4796171041921c06e3831fb80002ec27d0bc01b47844232de8f287000bb25c0148b1005b1a60f180703f401b8fb86b60192638f44b9442c1c70f086360302ab8fe86bc02e1a800800760010a280002864573a980fc69e0272c58164e3e0451230fa89783cc2650f4c13c3d70508f2c7063f700005d84fa17803686b47be3ca,
0x41965571fd00ec002145000050c8ae75301f8d4008258c0130e1084e5c02200d780c859a0150e4885c5ce22780004fa06b04f924c90a34e0d38f7c7fc16f041124c09a4850210e3c858381211972c7a25bd1e513180924b802886987ac1ad1ef86bc8ce1a300906940220a522106a40204ca1e993207a44bc1e602787ae0a1,
0x400024900308fc80814322b8000ea409f1a88d38aac1ad1a60d687d44232de8f287000ba25c0148b1005b00009f40d609f24286b469a3e02090c9c0c631b0181c7c08a2461fe00d87e856320780e478c35b01d8d340b659702f162417438f2160e048465cb1e896f47944c602492e00a235c02996600523902169730898241,
0x40a01710258d400821750201668054496019925006458c01312200501af2338e4885c1a30090e4085a1a50088e1084e0a522106a40205ce22793287a65cc22613207a45c022012f079803b000851400014322b9d4c07e3831fb80002ec27d0bc01ac13e3c61f70c6c06071f02280d87e82461e480e478c4c710600ec002145,
0x447e4040a1915c49200601d80042f24663a980fc2ee3e21c18fdc5523d91558f7000007013e8f7c84e5c02208e1404c4bd01016340823511fc00004fa0a10d6891c0d603738f0f248585cb1e88e380bc4c600c965807635a1f50d347c01ac1eb069c7be5571fd0d3c04e58b033921811c48404685c87864921ff0d780c816f,
0x400027c3a9050027416f1e30f0c2e61df0b785d42ee3e20bc90284fa3df00001c0ea41740b805047843c938f811448c0071228f044863dd120900806c3f41ad80646ae03a1aa80e469e0151a681486920351a180e00723ed2639128986448260911897643e25c90f096a43725790c01403d70d6106813e3c60350fd40da3c2,
0x498e44a1aa80e49824461ab80e898644813c8170b18026139867c4ee1172c482e87024232de90f42823c23a9807c2ea04024400a00d43f50368f2c2ee3e20bc90284fa3df1c2109cb804410500f5c97a0200d610682e21ff1c18fdc5523d91558f7000007004f0d4090a13a1e4801427e17309e87782f240a0a28000286457,
0x48820a01eb92f40401ac20d0e0c7ee2a91ec8aac7b800003802786a04851e105f08aa1b609e0014ab00f209f8ef46380f413d0f104ea45b0b90f0c2de3c60a2800006c3f401d800448c00712480184863dd1a180e095e4301a7805497643e1a6906497243c120900869203525a90dc47e4040a1915c48a3c101c8fb46b6019,
0x41741710ff8e048460361fa00ec002246003892400c2431ee8d0c0704af2180d3c02a4bb21f0d348325bd21e92e48782412010d2406a4b521b88fc80814322b89147820391f69d4c03e35b00c931c89435501c930488c35701d130c890175020122005027902e163004c06a1fa81b47961771f105e481427d1ef8e1084e5c0,
0x402a4bb21f0d3483217920516f487a27d1ef92e48782412010d2406a4b521b88fc80814322b89147820391f69d4c03e35b00c931c89435501c930488c35701d06b08344c322402807ae3831fb8aa47b22ab1ee00000e009e1a80f2478616f14005cc8b62741e209ec1e831d079156436c45409b04e879227708b89cc33e589,
0x463a31800408302163c20db115026c55807904e800a31c07a04f450427a1e209dc1e658b033850450613f0ba09d48b227322c12181061701e185cc11a16f041121478427902e05d408058c013122005038421397008824bd01005140000361fa00ec00206a1fa81b47961771f1091800e249003090c7ba34301c12bc86034f,
0x4b7a43d13e8f7c97243c120900869203525a90dc47e4040a1915c48a3c11ad806498e44a1aa80e49824461ab80e89864482ac00f006c3f401d80040723ed3a9807c35841a0500f5c6a03c91c18fdc5523d91558f7000007004f05c47c00b529282c8004009108006800a05410781bc83810a0038034426008105900400071e,
0x4b9a42d13c88cc4ee0f31c880c8b2615f2c5819cb0636309f85d04ea459139916092a04b247061090c08323f06046f641f2db90d871642a2e391240d43f50368f2c2ee3e22238f8428a000003803421e0020a081688a80651059004e3e04518e01d848c00712480184863dd1a180e095e4301a7805497643e1a690642f240a,
0x407800001d051028434e1aa0d5806e2471a8843021420c0028c607d4014084879020e0b02138cdc84a0ce00200240064030858f086540f62cd00a872442e0869024b9c450190889041a3e50048fa099602e2ae86dc6323e919402ac6be3c522c02c48a00612b201ec2740051ae01286463041898bec27a28226411344f43c4,
0x47921711f00e0c7ee2a91ec8aac7b800003802782e410c085083000a3eb208118c6b813d0bf04ec16235f1fd116c4aa4590db955806056617a15785de55c1120c6811032a1260c8867032008e907811653216e94a842e528078042002821000d041c0c020f0cb10740a8521120043c004213004082c80271f0228c700ec558,
0x47c2145000084c01014102d11500ca20b2009c7c08a31c03b091800e249003090c7ba34301c12bc86034f00a92ec87c34d20c85e48145bd21e89f47be4b921e090480434901a92d486e23f202050c8ae2451e08d6c0324c72250d540724c12230d5c0744c322415600780361fa00ec0020391f69d4c03e1ac20d02807ae350,
0x46b601926391286aa03926091186ae03a0d610689864480500f5c2e23e01c18fdc5523d91558f7000007004f05c86543c61fc8c9c34831b01809e878855704a965c0bc27923009dc8be27522f09cc8ba45202712487fc1741e184f000a16f1e304fc18a13b03091447d23181f50e3c8585cb22581a87ea06d1e585dc7c4447,
0x44f246013b917c4ea45e0ba0f0c4f60f613981742de0502cd00a892c0331c910b8b9c45026580b86be15b2b3851406c3f401d80040d43f50368f2c2ee3e2123001c4920061218f7468603825790c069e01525d90f869a4190bc9028b7a43d13e8f7c97243c120900869203525a90dc47e4040a1915c48a3c101c8fb4ea601f,
0x497243c120900869203525a90dc47e4040a1915c48a3c101c8fb4ea601f1ad806498e44a1aa80e49824461ab80e835841a26191201403d71c18fdc5523d91558f7000007004f05c801010a1948fb089a4c9025173485a35d03d8e44052565055966434a0361fa00ec0020391f69d4c03e0000d682840d624713d8ca07d43c4,
0x48963482ab00c0aa021e2a7087063424318a0ca46243e52910854a382141060fac008009001900c28a0001a3881c9663c7003803421e0020a081688a806510590046380762ac00f006c3f401d80046a03c91950f1821a40938f811448c00712480184863dd1a180e095e4301a7805497643e1a690642f240a2de90f44fa3df,
0x47be4b921e090480434901a92d486e23f202050c8ae2451e080e47da75300f8d6c0324c72250d540724c12230d5c0741ac20d130c8900a01eb85c47c03831fb8aa47b22ab1ee00000e009e0b904ec4ee3e51e185bc81c17522e85dc7c417920509f47be00003805c02e42731e3801427e04f09d84d027a299229825489a1b5,
0x487a27d1ef92e48782412010d2406a4b521b88fc80814322b89147820391f69d4c03e35b00c931c89435501c930488c35701d06b08344c322402807ae3831fb8aa47b22ab1ee00000e009e0b900202143eb14085b878617522f85dc7c4246003892400c2431ee8d0c0704af2180d3c02a4bb21f0d3483217920516f487a27d,
0x489a42e068949016a4c9025000801235d03d89ec7d40051f995941563291f6051400006a1fa81b47961771f1001c01a10f001084c01014102d11500ca20b2008c700ec55801e00d87e803b0008d4079232a1e309cc78e1711f0043481271f022891800e249003090c7ba34301c12bc86034f00a92ec87c34d20c85e48145bd,
0x46ae03a2619120ab003c01b0fd007600101c8fb4ea601f0d610681403d71a80f247063f71548f645563dc00001c013c1720040f9478616f1dd85d48c02781e209dc7ca13a00284fc09e13d027114c12a5560180c687ce20e00d0c6465a31719509d40d820d081907451241b144166005210800a0e4085a10705388441645cc,
0x4a422d82288fa442001a18c0f0841e06f10682fc83c0c30850fac88e3e10a2800000e00d109802028205a22a019441640138f8114638076123001c4920061218f7468603825790c069e01525d90f869a4190bc9028b7a43d13e8f7c97243c120900869203525a90dc47e4040a1915c48a3c11ad806498e44a1aa80e4982446,
0x469a4190bc9028b7a43d13e8f7c97243c120900869203525a90dc47e4040a1915c48a3c11ad806498e44a1aa80e49824461ab80e89864482ac00f006c3f401d80040723ed3a9807c35841a0500f5c6a03c91c18fdc5523d91558f7000007004f05c87840302ab8254634088229013800800909e001400632e09f8314276061,
0x400c03b00081b47960391f6972c8964c7225130c8904c122312ec87c5bd21e92e48784b521b92bc86075300f82807ae1ac20d05dc7c417920509f47be3831fb8aa47b22ab1ee00000e009e1e30f9821a292210824c85e3420040f946543c60878008e3e04518e01d848c00712480184863dd1a180e095e4301a7805497643e,
0x41ec5670a28cac80e3270d20c6c7fe3281f509e87882790a6965c0bc1750c185bc18e27722e09d48b627322d12481d04820fe91f43f21721e105c47c031c03b15600783501e49c7c08a24600389147822431ee890480423f20201a87ea0361fa0e3c85835b00c8d5c07435501c8d3c02a34d20c8d2406a34301c050c8ae249,
0x4b180260350fd40da0370ba860c2e21810b7831c4ee45c13a916c4e645a24903a090c08e24107f48fe2b223e87e42f240a13e8f7c3520101c2109cb804400d280449903d21c810b4b9844c0d180489943d31c910b8b9c44f0d7919c14a44225e0f3013c3c61c18fdc0000700b98f088a05cf217132c05c3930150d7c2b659b,
0x427e0a6120001c48e06312282444861442b1903c6b60191a800803583d60d3812498e3d12e510b071c05e11f9010b2c1a408690246b83f10a0877c6bc41d0a1915c4920060a28000076001193101c0123e81059004ea6004109802021e00200380346540f618d8ffc6501a518e03d0e3e0da13d0f104f205c2cd00a8b30029,
0x478c00003801ac7aa3c30b8812c2ea04024a00c89100280bb8f882f240a13e8f7c7084272e0110072042d2e6113013c3c60b98f080000700b701ac79606915883e035a0200bc90284fa3df25e0f30b8044004f0f180000703a90d4079201a107877441a27e10885c80080090830050006403085838c2740050848f6c27a3d5,
0x435a03525c8f2896a3c81a40f14b784232dc10842740051c001086f80b90a085d427e17309e877890808224007f03520100d280449903d20d1804835e46705291089783cc0360fd40d63d501d800428a0001af10749943d32e7113c13c3c60bc90284fa3df00001c02847520b78f2c0a016e1e59258066392217173889e09e,
0x42de3cb0a1915cea63c51c18fdc0000701238f2085838e044972c7a25960a693180922781e206987ac27b06d06b403e71e00209f47be1a900806940224c81e9068c0244ca1e986bc8ce0a522112f079809e1e309d4460277079962c0b22731e385cc784171041921c06e06c1fa81ac7aa3831fb80000e07531e28f5834e051,
0x44e63c713a88c0b1605913c91806b60191aa80e49823ce2e210a47100bc246039c6b21902628f40b9042b1c6071c92013d0ba0f0c2e63c20d60f5834a0112640f483460122650f4c35e467052910835201025e0f3034e0492638f4413c3c62e510b071c04d2490ff82ee3e20bc90284fa3df0b8820c90e0370360fd40d63d5,
0x40760013a98f142e208324380dc0d83f50358f542e63c20d7919c3460120d2804414a4420d48040b9c44f2650f4c9903d225e0f3013c3c60bc90284fa3df0bb8f887063f700001c078800509f831827a2a709d82c48be1210a08ef88ba25722c84800703f401b8fb8e3e04501d800428a0001a80f2463623113d0f104ee0f3,
0x448240001b81e848a09112185106844111238f20ac640f1ab80e86aa0391a983b46b60191ae01283583d60d381249863cf2608f3897e3cd2638f44b8c42a2e210a4b844282e510b07140ff1c402f070c1c41c7013491c185246039c91413c2490ff82e83c32238f842de3cb1a80f2447e4041af1074286457124801828a000,
0x46920351a180e00723ed2639128986448260911897643e25c90f096a43725790c01403d70d6106849200611f90102864571c18fdc5523d91558f70000752123027878c3f60b884ec92a0ad24481f472042d1c2109cb9844c2e011000e03c400005e02ec09f1e2843490c3c200005d47861c11c18fdc0e03c40001218784007,
0x468a1401bb8f900723ed2e1911097e44325d90f8b6a43425890ccb664311230f181403d70d6106813e3c101d800428a0000a1915c90c3c20ba8f0c0e03c41c18fdc5523d91558f700007520bc0f147b439421785d878a5d022901c07880000bc027c7820071218f744824021228f046b60191ab80e86aa0391a7805469a052,
0x413c3c31a708002f03c52430f080e03c40001d4848e3c621f12e802a0a01eb86b08343831fb8aa47b22ab1ee000069e09e1e180142821ef09d84cc27e04f09e81388ae2542248d188a60952ad0670a982e82ab00c063c20218807ec6341390bb0fbc2e218024507148f81be23d096406c3f41c390a06a60ed1a780546f241e,
0x48603f2109802021e0020038034e3e0451968f604920062b48f78aac34e2aa0d346982b724209807024232de8f289700512b10d6406c3f401d8004072124232105c6b42c22490db871e42c2e58f4498c0490d30f5834a0112640f483460122650f4c35e467052910835201025e0f3035a0ef2660f506c24201ca10bcba0452,
0x4ea43c400006b47863993a90f100001791e1001c48e3c612285204861471208518ad23de1b0908072842f2e8114813c3c31a708002f03c511f90108c84170a1915c49200601d800490c3c20001d48788014086879820e0602158cf883a3301930bc86302ec085830c21208b20f89106342ed004002400a01b0018250a683e3,
0x120d0aac7b82a91ec8e0c7ee1ad1e1827c7880001e08f042f23c2000027c78801f]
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
    (rowVec 4 0) (rowVec 4 7) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 6 12) (rowVec 6 14) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 5) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [1, 2], Gate.mk GateOp.and [0, 6], Gate.mk GateOp.or [0, 6], Gate.mk GateOp.or [5, 7], Gate.mk GateOp.and [4, 9], Gate.mk GateOp.or [3, 10], Gate.mk GateOp.and [8, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_76109__k7

theorem PEqualNP.Outside.V_meta_76109__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927599439080647168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927599439080647168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76109__k7.upper, PEqualNP.Outside.V_meta_76109__k7.lower_0⟩
