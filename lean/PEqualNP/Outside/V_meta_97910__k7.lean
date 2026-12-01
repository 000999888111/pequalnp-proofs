import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97910__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (338864761716270023923750493979464957952 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (16915707120614146048 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4176513152 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (60584 : ℕ).testBit (tableIndex x)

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
0x4000000000000000000000003e81f20000000000000000000000000000002d80000000f80000000000000000000000000000000000000000000000000000000000000000000000000000f7000000000000004702341ec0f500003d01e608c00000001e40f104580a400000000000001e0028008006c004001002800c00c004,
0x40000000000268000000000026400000000000000000000000000000000000000000000000003f800000000000000000980308000000000000000012e00000000001fa00004b018012a0410000000000000000017c1f800004a03ec0bc09302e81700000000000248122090047800000000000000000000000000000000000,
0x421000b0838418000000000000000001100000000000a400000000000a30150108000000000028800000008284101420a004f827813a00000000000000000818000000000000000020400000000000000000000000000000000040400010004e00000000000000000000000000000000000000001880000ff04d8000000000,
0x40000000000000000000000000000000000000000000ab000043002400000000002160000000000154000000000000000000000000000a900002a000000000000000000000000000000000000000000000000000000000000000000000000000000021400e000000021200000000000000a7000000014c000000000014a000,
0x400011300000000000000000000000000000000000000000000000000000318000000000089000000000005802bc00000000000000000ae0000000000000056810c000111088043c21c000000000021a000000000000000000002b0000000000000000000000000000000000000000000000000000000000000000ac000000,
0x4000000092048c16a000034800000012200004840d0000000000024011f033847800000000002d000011d000019800000005980b00ca0b2032007c00011c000000000000008d800023411908c045c00000000000000000000000000000000000045822a0000000000000000000000000000008a00001620000000000000000,
0x400006b09984c826200000000000000000000000000000000000000000000000002600000000000000000000000000000000004bc00012e09680000000000000000000000000000000000009604ac254129094000016c0000938000000000000049800006a000000000000000000000000000000000000000000000024a000,
0x4000000000000000000000001b800000000004f000000000000000000000000000000000000000000013b0000000000000000000000000009d0054000139000000017600000001b40000000000000270000000000026e01400004d81740b90000000000013000000000000000004d400000000e01b01700b70000000000134,
0x400000000005100de14300002f408c00000005080001410168000000000000050000000000004fc000000000000000000000000000000000000000000000000000000000000000000000000000000000045000000000000000000000000000000000000000000000000000000004f804000009e800000000005e0000088000,
0x40000000000524000000000030c1840000a40000000000000000000000000000000000000a3800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000005180000000a280000000000000304000000023800000000000b00000000c0000000017e0be,
0x429a00003a00001900c7000053000000002501cc000000000031805e00006281240e4000024000000002101700000000000000000296000000000000014a0000000000000000000000000000000000000000000000000000000000000000000000000000c400000000e2000000000000000000000000000000000000000000,
0x42b40000000000000000000000000000000000002b200000000002b00cd00001dc19800000000000000cb0ab8558000000000000000000003b05542a800000000000000000000000000000000000000000000000000000000a9800000015200000002a20000a800000960ca0000000000000064853c29c00000001d4000000,
0x400000000000000f807b0af800000007a00000001a2000000000001e00c000000000000003c8134046000000000004400000000c4098078000000000000d01800001a00cf000000000015e0000000000000000000000000000000000000000ae8570000000000000000000000000000000000000000000000000000019c15b,
0x4000000000000000000000000000000000b303501000000000000000000000000000000000000000fe000000034c000000000009003a00000000000001650b2058c000000000000000000003f01f42c400000000000000000000000000000000000000000000000002c2000000000000016000000001a40000000000030017,
0x400000000000000000db00000000000000b500000000000000368000000000000000000000000002d2000000000000000006c8000000000000036000000000000e410200000000e006e0d7000000006c0d6000000006a02501a00cc064168000000000000000000002ce00006a800000000000000000000000000000000000,
0x40000e202b82100ac0550bc03840800540bb80fc0a60e0029037c00000000000000000000bb014410600002802081bc04f06e85d407c174004813800017301e837004c17200000000781710b805bc00000001d8064010007000000007416e00005b400000000005b0000000000000000000000000002d60000000000000000,
0x400008a0000000000000000000000000000003ac30a0000000610000183000000000000004486080000000c081680001800440164000000075021c0b002700000002fe08600f00280000000000000000000000000003408507483a01ce17e07300000000000be80002f817b07280002f40e40bc838c0000000000000000000,
0x83bc1dc000000000000000000000000000000000000000000000000000000000000000000ed07600000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x40005ad0fb07e00d018600084d413e1330bf84c410e12f02c0e1801806c001019c01c45505c87f004e13901e88042e813700407fc2e62c404004ec04a20306d977c07606b0178afc0484be01892ec06425a016001807257a01e12f406628c01680e00744c101c12d406a4b301a12e406e4b701b0000b5a1f60fc01a03f4185,
0x406628c01680e00744c101c12d406a4b301a12e406e4b701b0000b5a0690c2800426609e098821c25e0581c300300d8002033803826a17b22a82e03f418509c80f426e00816202002760252ef80ec0d602f15f809097c03125d80c84b402c00300e4af403c25e80cc51802d01c00e898203825a80d496603425c80dc96e036,
0x497603212d00b000c0392bd00f097a03314600b407003a034861498203825a80d496603425c80dc96e03600016b43ec18700084d414e13305284c414612f0508e5c0f838f03d0e2c09838902584e407a1370040b041aa2c306b0b1c1ae2cf06c84ec04a5df01d81ac05e2bf01212f80624bb019096805800601c95e80784bd,
0x42760252ef80ec0d602f169036857e02425f00c497603212d00b097a03309b802000c03914600b427203d2bd00f007003a25b80d897203725980d096a03526080e00005ad0c3000426209d097816070c00c03600080ce01709a85e826617922c82e83f018609c80f426e00816403602760252ef80ec0d602f15f809097c031,
0x40002c10c7809097c18a0000afc31c0db2ef86240002030c68094bbe18900004ec3181712ef862400006b0c585b4bbe18900012f83141722d686180005df0c485c0b5a186000073c31016f2d686180001070c385b8b5a18600000e430a00c1c382700d800209700040ce02309a83902660e309883888c60bb0fb061c0d2185,
0x45a4197160863cbbe18900007dc31416c25f06280002dc0cd05ac97c18a0000b6833216a25f06280002d70cc036897c18a0000b4832e16925f06280002d10cb036497c18a0000b3c32a16825f06280002cb0ca036097c18a0000b203260d725f06280002c70c9020097c18a0000b103220d625f06280002c30c8035497c18a,
0x431c000099867400406700b01a409806d0438e4421038a05181ac3162c80c98b0c3200000fc04c433800203380700d204b036816073610a1c402840d618b169065c58218f0fb862800012f0cd803070e09c036000825c001033808c0d203009c85f426e17c09a83902660e309883888c60bb22804cc57e18e035862c27618c,
0x40a40ff02896b430c1070c3800051e1c50d000800740de1aa82381f8000082815020605308081481fe0512d6861820e1870000a3038a19f00101a40f806700581b40183960538e3420c38704f81ac3162cf0ca8b103222bf0c7000026a19e00101a40f406700581b401838e0528e3420a38704f01ac3162c70c90b103222bf,
0x40a40ff02890c424e41e00f00e430a1070c396b430c0001508a4051c1c50d101742040001ab00b820208607f815c1fa02601d001406e0750e4819c06a0c70e3819438a01e08281588580692128480846066210847083e064083861c0721852d6861800029314e0a383961a106280e81bc35602d83f000010502a040c0a6101,
0x440210501d87f80d01300d2800427208809b816427618c099867425e19b09a867800003b0ff04c00da1a402e03f800035601703f404c03a00280d409403702484140aa10301f840407c42703410800ca1070c380e430a5ad0c3000052e290147071038e1a30a58d641f603a00283f000003503b00dc09010502a040c0a6101,
0x40da1a40ff82dc8a206b14783146ac09309d86302621a6099867425e19b09a867858218f2ef862400020108280ec4ba19c0bc01b40181f80ce0e1c13a5df0c48afc31c00009886980e835a07e0a4802626000504d80024540070e3001613900c819800406d0d204ec3181330ce84bc3361350cf0b103225df0c481ac316000,
0x44b826f139064c35001a0cc846432e1180ca845c32611600006688101a7000040c1d210104303fc0ae0fd013041c30e0000e5072038c1c408200ec34a1a701d0384b5a18600007344021050ce06943fe0b603480c08a001b14700b86ae0fa12e867058218f098869800020108280ec34e02909b000471204b09c80640d01a5,
0x42ea3f20888fc415c007003034c00e0002bd09844d82620c9065032e1aa00203341f20cb00e8ce8186008001800c0de00505f03440a00cf0278fd40c43ee056801c00c0d30038000af426512f09c83241950d4830c6760f8004000c194004001830800a0bc068820819e08106681387fe0b01f6010800e006069801c00057a,
0x40fe4340970e780542d70cc000039a20101b84dc0ce2730d403d81a000406785f819a0850658074654145004000c00a14600180547f41121f882bc33001a0cb86a832a1a90c986a000e006069801c33601800015e84b826113289bc4d825e13109a84e41ab002033c1ee0cd042832c03a3340a380200060050a2000c02a0d1,
0x47321621cd00707200161c6002c0cc0020368164af604d16186405a2196169065c59019316206440d618b000073440225c03407f806e46109b86b40d84570af0a5019038e05310902422c70c9000039a20101b84dc0ce2630d601b48be16114e01d472c0a8216049459e195000073440203709b819c4d61aa0220a9019a467,
0x403213800084dc35a4600218a782ac29203980d800a03502387fc16c28e03581a406035a0200d9813241f0158b103225df0c484ec3181310d304cc33a12f0cd84d433c0390c28b0431e0000e688040740fd12e114435c01214801248a602221002cc71401012f06ac4c61ac13586a84e61a813682a44dc01113200344c000a,
0x40561050ce08000121390d7841c30e5ad0c3000039a25c01d00dc8a21b0000040c0ba10104903fc0b835606200d800a0fd0d700d408e45000d8a3814403b0440e2004206c00c841433820001387fc1081fd07407ec1ce1f9073107c0561070c380e430a2c10c7977c3122030c687dc3140000e689702721af03c8e3014806c,
0x44c61ac13586a84e61a81cd00707200161c6002c8c21ad03300080d20782bd81344000090ff83940da0211c4810426c00109c86bc586190169065c59019316206440d618b09a867825e19b09986742621a609d8630bbe189160863cb5a18600007344b803722986b800010302e84041240ff02e0d581880fd0d70a380d641f,
0x403839000b0e300164610d6819800457b02687fc1ca06d0108e24082136000897c1664210248a440244530d708000121390d78b4832e2c80c98b1032206b0c596b430c1350cf04bc3361330ce84c434c13b0c6177c3122c10c7800039a25c01b81a03620b513606ac85e0ca12f80404dc01113200344c000a14f810c716022,
0x40d22640d5000020609808082586ca1541ae853853a06d14a81b08be07d22b81ec0d01b107f81786b207214880488a61ae07e816c6ae071147806c8a21b0082867040000909c86bc20e187167865458e1922d686180001cd12e00e806e1a805a90bc19426c0d589b8022264006898001429f021898c35826b0d509cc35039a,
0x433a1310d304ec3185ad0c3000039a25c01a81a435a01322a03405260c71c6802884611e100002426c001162064426a19e097866c26619d098869827618c2d686180001cd09c00d40d22600d600508b00d114b812872200d213848840000909b000459019309a867825e19b09986742621a609d8630b5a1860000734270035,
0x431e1350cf04bc3361330ce84c434c13b0c616b430c0000e6897006a1aa00f91881a42a103b0e6c02243109589bc3562600d6099035427301509b415226b054098c14c25f0080e7c1a63990b18e5c0f838f03d0e2c09857b026880001213600084e435e2d20cb8b5c3302d10cb0b3c32a2c70c90b0c3201350cf04bc336133,
0x42721af164064c5881912d6861826a19e097866c26619d098869827618c00007344b803b03386ac0000fd04d03fc0c010304a84040be3680658d7819235a0630a8003e29600a0a48026462011916002e45400701980040690d6841433820000481b404238902084d80021390d7841c30e2d20cb8b203262c40c881ac3162c1,
0x489e0cf03400080ce1ab07e809838a01e20f80ac20a19c10000240da0211c4810426c00109c86bc20e18715f86380d618b160863c26a19e097866c26619d098869827618c2d686180001cd12e00ec3581a50e381a03960660e4847484c123211047c4c800d13000287200161c6002c38a01e20f80ac26c0010828670400009,
0x43fa13b0fd84dc3f21340ff82dc26e02903680308be07d22b81ec8a607822880c071204b1c38338bbe18910186343ee18a09d86302621a6099867425e19b09a867857e18e167865458e192161864058218f00009740d21a800280dc35003b0d600d43540390c2800039a25c0d5800020609108082401fe08f1aa008051a06a,
0x404e13800488043541f905d07f41721fb05c116002e454007177c3122030c687dc3145ad0c30b203262c40c8800020803503386b00000fd04d03fc0c010304a84040be3680658d7819235a0630a8003e29600a0a48026454007116002e462011841c30e2d20cb8b203262c40c880002080350338804354019100009c270001,
0x41401fe02c84d8002139082113c26428d0a50d5435a2000d50e1801806c001019c35803400284141c20690d4097035613b0c604c434c1330ce84bc3361350cf0afc31c06b0c580e430a5ad0c3000039a03601d06b800010304884041200ff04783f411c1070c380002083550d686002700092d6861800006d10006a81081fe,
0x45260740ff84c04b611b1ad010089c06a20e84681f800014600803881a508183a420208607f815c38e0630e482c439606420f02c80d21a812e06ac6aa1ad0828670588191035862c4001aa098869820e187000073407618a01387fc1081fd07407ec1ce1f907304e00122030c687dc3145df0c496b430c00010006a826225a,
0x432e2c40c888003540000e681b4348000081818420209707f82501fa0401b483306be14f1ad81cc54213d14b84e452613623184f08b213822a84d44de10b13284244c21070ff016420a19c01b06b807618a1c681e472215f1cd81f820e18710006a85a4197164064c58819100007340da1370c680380cc00222a804c0da1a4,
0x40d21a820f02c80d618b10006a8bbe189160863c26a19e097866c26619d098869827618c00007344ba18d00003f4080101080840c0c20ff07f0d6c0e63710ad8da41982930520aa41562a105504e00021370c68e8c1a839b03f0e340f21050ce00d835c03b0c5041c30e13b0c604c434c1330ce84bc3361350cf0b683322d2,
0x43141cf0c416b430c00014980dc51c1010d280683321100cb843c00019a0c906507d61a4002033410a0cb00e80001a40ce06806483280090ce050c0100dc19200a019400406681381a600700015e84ba0ce068064c31a18d12e06ac0001cd0c500a426c0011c481dc27201903300080da1a4228006c51c04801b06b807618a,
0x40102d70cc08003541cd0c5073c3102c30c816b430c1070c38b0431e2d20cb8b203262c40c880000ce13701b897435e01a0cc845432e114000066832419420106b801e1cb0bb87241c01c701f87343141cf0c416b430c0000e200e82061ab033072801e4220a607242ec1c701f0d6c0be1c500f107c09003b0170d5c0e21cd,
0x40882a406690d025825f008072001e38b011072c168452009064c31a4260a80a400e40d1077033c1d81c706f8d7c0c035802f03f80001030d5840434a03b01704141260fd02d871403c357038907c09028f00d91440ee3880148a480264540070a5802845800b899001a39000b09b802239a00e001c00c0d3003866c03057b,
0x401219c00380181a600712e86bc8041ae00180547e21a50cd8060af6008130002871800b10006a820e187161864039a18a16b8660588191000019c26e0370ca06481a00ce0d580683320af0cb82b800019a0ca06487e21a5002032c0b40cd0450cd81823240a08008006005038100835c0090ce06543522730150e7c0fe466,
0x471800b00380183360182bd80204ba1af162064400006709b80dc3281920d8800c00a04600481b865208c19283c0006015000098400c25c1f8033c3600721ac017852201207f00008a602207e822471401008284002060ff080826c4bc0bd1b6856864c08b152811019800423381fc1960281cf00a864a04513901c0008003,
0x40102d20cb8b203262c40c880000ce13701b86c80080cd045032c03a32403700001a425c0c903381a00090d803006500f4004000c194004001830800a0bc068820819e08106681387fe0b01f6010800e006069801c00057a13089bc4b81930d5800c00a04600481b865208d19283c41a01ab06786c00060151f886944c000a,
0x400006701b071038c1040d880a0194004192811419a0dd002000c0121b000380181a6007067813c1a20500c981087da0ac00015e832a00212e06bc0500ca0020c9408a0cd06e80100060090d8000c0de0d1028033c09e3f503106503621930d5897435e2600050e300162640068e4002c26e0088e68038007003034c00e57b,
0x438e1a30e2868852c01422c005c54001f231008c4001aa169065c590193000019c06c28e14806c401e1cb02b07241061040d896b430c1cf0c4073431400001b019c3881c60d60000206061080825c1fa0261b485606be15107f815c07400501a86b052c01422c005c54001f231008c20e18701c86144001aa169065c590193,
0x406c0cb0cc871c3460f506600106520c0065807401000300282f84be0101c580888a401214806c451e01b22881dc71002912e06bc00606f0c981081a2050067813c7ea0621f702b47da0ac130002871800b132003472001600380181a60072bd802006e1b216186404001aa160863c590193162064400006709b86543441ac,
0x40080cd0458c9c17a004001802433829600a116002e2aa09f11b02cc007003034c00e19b00c07343141070c396b430c2000d50b703342c80c980000ce57a13780d832825e0c900081a00ce0d784086e615d07f000007400507e83a806a04a082815420603f08080f884e068083861c0721850e68628b5a1860000a5c55657a,
0x4af4261137864c33800300281180120bf194823464e0f306806bc19e19c00180547e21a50038018336018000019caf426113780d832825e0c9068c006005023002417e3290460c9c1e400300a80004c200612f0fc019e19c0c203f000010502a040c0a610102903fc0a21c40d6071c34619800d065c2263fe0a40cdc0b40ca,
0x438a1a014706c4522012229808871401012f068c32619c0ca868806e1b213700444c000a2bd802052401309b000473401c22a003871800b09c80640cc002035862cbbe18916206445a419709a867825e19b09986742621a609d863058619010006a8b5a18601c861420e18700001a00d818d0c689703560d1041033c102000,
0x458218f00001b433800f0e581903920b10e3818c39a18a0e786200001c420f8668348195087064c21a3ea09f80080060050a4902034e19b00c001c00c25a05009e42180090c095ec0103860060e942ce2dc0cd0afc31c00003684dc31600007f82501fa0261ad81d007400501a811c20a05508180fc20203e20f818c38c1ac,
0x40d018b0000e1c31201910006a8bbe18903686700001390c686340da19c00001a031600f0e484bc39612a0e384a087215c218855c06c00501a811c83e19a0e286805520ab15082a851c0a201d822027000109b862c7460d41cd81f87100210e6862839e18801c861427618c098869826619d097866c26a19e16d06645a4197,
0x40004670ce034c5ae198034062c00039f0cb05905a2196034062c0004610ca81f459e195034062c00045f0ca0580596194034062c00045b0c901ec58e192034062c0004570c801e0586190034062c0004530cd0130586190034062c00038b0c780c058218f034062c0004510c7033c57e18e034062c00044f0cc833857e18e,
0x40002990c801b04001aa22b86400002950cc80484001aa22986680002910c7804026c1a01c5863c00025f0c7006c4001aa228863800028f0c681a84001aa227866400028d0c4840c26c1a01c3862400025b0c6000426a19e097866c26619d098869827618c09c86340001360d006a00d018b000097433016516b86600d018b,
0x43120390c28a543325ad0c300000681c90cf8060af619b000066c33c0072bd866c0000d30ce867c51a189000071433800809b068000057b0cd85084ba198000001c33404410006a88ce19c0000a9432c02a09b068073e19600009cc32a04310006a88c21950000a7c32806d10006a88be1940000a7432413a10006a88b6192,
0x40000ce068064c346003001805400a07000486c07e21a520106b800e19a13986544ba198069867433619e000098419c0d00ca064833e02001d00146aa1ad01b81d420a05621601a439400f0e4867c51a18901c861453a1922d6861838a19c0e6862839e18800007180681a201000e800a3550d680dc19010504190900ce28d,
0x41360fd04c840c13045900a115402636d0ac8d9c2aa3650a98a5c0942930d084140ac43409690b824c42c034909c16825f0c709cc32a57b0cd87343141360d0041c30e2c80c981a03162c40c888003542a50cb0a7c32829d0c90a3c31a5ad0c3000006a1cb0c605000100dc19183bc19400406681384b618c2bd866c1a619d,
0x41fa10104b0a840ec3610a90d7429a105041840c1c043109490a0248424033872001e1cb0c600d03440070cd09743300d30ce84d834057b0cd87343142d20cb81a03161070c388003542990c80a543325ad0c307143381cf0c4000038c18d0cf86543521930d183441dc0cf076099001a26000503f80003900688e301a0101,
0x431000001d863c35a1050c700006aa1880248a4431e4200c4000006e19002a96b430c1c60c6800020a18e01f96b430c1c60c6800020618c01f16b430c1c60c6800020218b032871831a0002100620006003060801408a00900e8cdc0b4324014064c3460ca00209b80220d1076833c1d60cd0448e681a40fc000118c03e0ff,
0x430a000065062c1da1cd0c5041431c57b0cd83f030c00006886241d61cd0c5041431c57b0cd83f030c000067861c1121cd0c5041431c57b0cd83f030c00006686140001070c3840c3181050c704043160ff0c280001f818606f871831a5ad0c300ec31e00007f861400a0370c800e430a03b0c780000681880100a34312355,
0x433619e0c9861432a1890cc862032e18700006181d41cd0c503f030c57b0cd841431c1c60c683283160000cc86203041cd0c5041431c57b0cd871831a0fc0c300d03100ca0c5800032a1890c187343141050c715ec3361c60c683f030c0ca0c5800032e1870d1833c30e0d10c48000326185002034c33a0d10c4833c30e0cd,
0x201a]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 6) (rowVec 5 7) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 14) (rowVec 6 15) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 7) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 96) (rowVec 7 97) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 15) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [1, 4], Gate.mk GateOp.or [0, 7], Gate.mk GateOp.and [2, 3], Gate.mk GateOp.or [5, 7], Gate.mk GateOp.and [6, 8], Gate.mk GateOp.or [9, 11], Gate.mk GateOp.and [10, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97910__k7

theorem PEqualNP.Outside.V_meta_97910__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338864761716270023923750493979464957952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338864761716270023923750493979464957952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97910__k7.upper, PEqualNP.Outside.V_meta_97910__k7.lower_0⟩
