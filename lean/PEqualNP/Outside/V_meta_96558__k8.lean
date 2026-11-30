import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96558__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (25707454011224022775725454816429211647 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (1393603874402074623 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (324534271 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (4951 : ℕ).testBit (tableIndex x)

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

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn3) rows

def c_Kw_0 : List Nat := [
0x400000011506180000000000000452000114000000003e000008c000000000000030a0000628000000000000089c000000000000000000000000000000000000310308000000060c000000000024820613c061800000000002806080000000c088980be0001128890184034027803409c00f004001c006006000800800a004,
0x42100000a2800028823a11c88e0000000000000000018f000000046e00000008d831c000000000020e23504984182860000c688d00000620c608cc00000003a84140c20c603a0000464000118850828218b00006280002300c488bc2800000c408b80e610409f818000022d11608ac30e000000000000013e000000000013d,
0x4130097065000000000004b066400000003c0000000000000092c33024a124865c12a0000a480000c610a0cb06540ee194000092048e19312309142900000000000324244000090c000000121051c3222410c8000019224011f8518000000000000000023e11e800047800000002500ec00008483200000c700008ec000000,
0x4000000000000000000000000004aa0000a700004a8040032867029a06400000000000cc000000000019b000000000000004d8000196000000000000000000000004a6000129000000000000000000f40000000000000000000000000014c028894421603f0a5800000000004d094049e099127093400024c0a5066805e079,
0x434a01908701ec3481530a9068c13e00001b000034409e00005440000000a80000000035000068413a0000d009904c62620330000048000000006033e052067053c1380cd00000004c226008680004be19e000000000000012f000000019d000097400000000009704b600008609684b2000000096008200000000004ae256,
0x400002900806b035626e0d5000000000000003400000000518000000000000000000000002180003520a213686a00000000000000000000000069c00026c0000000000000000000019e00000009ac4d4000000000000000000009a404a0420aa02844d0000087800034c00001800004ce0a013309940000000000000000000,
0x400000000009e44f027700000000000000000000000000000000000000005284482ac27600000004ea07d13a04444e600000000004e400000000002200000d78000000000000000000000013882900001ae000000000000000000000f800013803444de000000000000000000000000001ad00005540000000000000000000,
0x400015900000005160000000000362000000000000000000003482b028a14480000002881438a1850a0000000000000000000000000028400000002ae1b0000000000028300000000000001410a0450027f000000000000000000004fc0000000000000000000000000000000000004fa00000000004f827b000000000027a,
0x40002990000a60000000000000052e2960de0a540000000000000000294000000000000003f0a4c3761ba000000000029200006e400000000000000001b814880000000000000a400000000db800000000000000000001b6000000000015b00006d436828f000000000028e0000a34000000000034c36615a0d90a30000000,
0x400000008a800000000000000000000000000a940d0000000000054800000000002ba1bf0000000000000000000000015c01b845000000000002000fe000151800000000000000000002a20000a8437c2a00000a7c53c29d00000000ce29c00000001aa0d414d8a680001130000000000000000000037a0000000000000000,
0x42c02b50000ad05661c6159000038a00000000000002b100000000002b00af8abc0001c403500003860000408ab80000001568ab03841c10000aac000000000000000000015500005520a60e000000d20000af00000000d61540000000000000000000000015380000002a6000000000000000000000000000000000000000,
0x40002bb0000000000000000000000000000000e40000000000000000000000000000000000000e00001d00000000000000000000000001115d0ae40002b800000000002b70e7800000003100000000000000000000000000000000004c0000000000000000000000039c0000e68058398000000072c3941c90e4071c0002b6,
0x400004400000000000000000000000000000000000011600000000000000000000000000000074800000000000000000000000000000000009000057c000000000000000000000000002bd0b080005780000000000000000000000000006b00000000000000000000000000000074400000000000000000000000000000000,
0x4000000000076400000000000005942c90b187600000000000b20000000000000058e08506c8000000162163075c58a08416200000000000eb00000002c3053875400000000007500000000000000106000161000000000006c045c0000d70e98b045802bf0000000000000000000010400000000000000000000000000000,
0x42ca0000000000000000000000000016400000000000000000b480002d100000000001190ee80000000000000b40000000000000059e00000000000a61dc167076c000000000046000000000000000001da00000000000da00000000002cd00000000000000000b30000000000000000000000000000000000000b2c000000,
0x40002e217080000002e000000000002df0f48b7800000008e837c0002dd16e0b6c2381e80b381583ce00016d0b645b0000000000023602a06f07982341e516b83741501e400000003c62d60f100005aa1e10b300000002d400007800002d30ef87780aa000022800000000006e01501b600000000000740000360000000000,
0x41c20570b50bcc0000000000bc824200000000005e20000000bc03e42ef00000003e22ee00000000001690f800005da0e000000000001680900bb05d60000000ba80000000000ba45d000000007bc0da00017382a815211f0f707b410c00000000003d81eb173000000011e00000005ca2e40f500005c60000000000000000,
0x400000000000001ce2ff17f00000002fd00000000002fc00000000002fb00000000001f909407e000000000003980001270fb849800012504403940000000fb07d415e2fa17c8be00000ae07204900de0ad0fa016010e0e300000000000000560bdc5ec1f309180000002f517a05b400016c07104882d600000001b8156000,
0x400000000001180e201c00000000e0000000000003400a0000c3800000018685bc618201096800061600000008003fe30a00000000003090000c2016212c18380000001fe00000000000e909584a83fa30600000000000000fe0c1400000000000001600000fd81680b2000094822460830300000003f43020b70c046000e8,
0x4000000075800000017200000000000000b880ac00000018980000000000468230000000000000062420318880000000b30000000000000000000062030f000008000000002e005c404000000009c0000000000000000000019822c000032075000003e00e045000000001e00000002e000000000000b60b200e800000012e,
0x400020a00000000000000000000000209000000000000000000001e80f300000000000f207883c01de0ee00005dc000000104011c40e000000000000000000005d840c12f000000000031500000001da175076000000005d00000002e80000000000628205000000000000000005cc408000000000004200000000b4058072,
0x400000018e8000000000000000000000018e0000000000000000063600000000000000000000830000000000000000000018d00000000000000000000319000000000000000000006300000000000000000000000062e000000000000000010580000000000000000000316000000000000000000001680f707b03d4000000,
0x442a02e099812c1fa132025085009208f00000000000000000cbc4262120bc8cb82f021119684c426032c07e084009020f0048cac6543290470ca000032707d80ec41c0b619300000000fa1928c9064600000003e464420d19080000000f8009802c01800000002d464031f0000000000000000000000031e0000000000000,
0x403617b0000000000000000000000000000002440280bb05d02e41700b70000d0468033f19f0cf4000000000000067800019d8ce867200019c0cdc0003360000000000000000000000000001404d866a33410d05e807810108004d41fe3331990864430000198885c0002161980000000000000000000013404800881fc04c,
0x400000000004ec180000000000000000000000000000001a680000000001a6000000000000000000000bf000000000000000000000000000000d2c6940000000d2443e3481a3887800000000a817843a0be1a302f400000010e04e80003450bf82f000034410d85f82fa13908100000003430be013407a0000000d08270137,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011086001820000000000000000000000000022000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034e,
0x4446222000000000000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42fc1a305d92d00620a4000027c0325b30e48ab009c1af07d8acc6561ad0238ac441e1ab0040abc41c3aa07906c416a2b51069eec1f20a30748ec4166628076988c1e831406c001816871e01d18941ea34806e80e81ee75207d189c1ec37c07181b81f062b07998741de61b07718841e261f0780000f0e0a01530aa055434e,
0x434a17e0d182ec968031052000013e0190d48ce8b661c81550d3835e0fb0d6811c3560081d503c83620b53dd83e41460e91d882ccc500ed31183d06280d800302d0e3c03a31283d46900dd01d03dcea40fa31383d86f80e303703e0c560f330e83bcc360ee31083c4c3e0f00001e1c1402a61540d3c00e1a90a9069c6881a5,
0x434a14f0d182ec96601d052000013e0190d48ce434e3372d9871c55034f0d783ec35a0470d580207540f21d708243620b53dd83e41460e91d882ccc500ed31183d06280d800302d0e3c03a31283d46900dd01d03dcea40fa31383d86f80e303703e0c560f330e83bcc360ee31083c4c3e0f00001e1c1402a61a7001c34e151,
0x4f0e34e00e12c00ca0a4000068800e09f00c86a46701a719b069466a5b30e30a9869c1af07d86b408e1ab0040ea81e43ac10406c416a7bb07c828c1d23b105998a01da62307a0c501b000605a1c7807462507a8d201ba03a07b9d481f462707b0df01c606e07c18ac1e661d077986c1dc621078987c1e00003c3828069e007,
0x42f63501911e1c69c0000378d3c00e1a90d4869c21c1a50d1068c13c4c301592e402c4b5006828069e1b105a9eec1f20a30748efc4163b51050ec4166628076988c1e831406c18941ea1ab004001816834806e989c1ec1ad0239c7807403a07b8df01c61af07d9d481f406e07c187c1e0621078986c1dc61d07798ac1e6000,
0x476c35d10518a06a60001da8d7062a6281a9800076435b05998a06a60001d88d684126281a9800075c35910418a06a60001d60d601e46281a980007543571069eec6a400015a8d5816a7bb1a900003623551929eec6a40000518d5063e7bb1a90000c503531931e1c69c0003dd8d486487871a700004fe3511919e1c69c000,
0x434a36700002840de0a505d92bc19809f00c828c6a83aa1ab800054c5b20d18d4c63c6281a9800079236618e98a06a60001e38d946386281a9800078a36418d98a06a60001e10d8c6346281a9800078236210598a06a60001df8d846326281a9800077836018c18a06a60001dd0d7c62e6281a9800077235e18b18a06a6000,
0x400600306b843442210b0bb945c2aa007005843c01400038f0ca061e00410508346d416421784f401000308300140060d708685e021621008484c0a2e275003802c21e00a0001c7865430f002082c6d200e1088a1c41e2861068a144162840000848a6836800002840de0a50bf12bc13609f00c828c6a83aa1ab80005505b2,
0x44d64ae037933408c4cb10293242e84c50b912f4404007005843c0145341b4084c02471f0040ea86ae3c91b30f1c6ca3c51b20f046c43b91af0000b641ab0508db000a10b114041c26c10909b90a059e008001800c1ae10d109145c222007005843c01400038f0c9061e004105083041e36b002842427810709b10b02c6008,
0x4b0036f1600d804e62b010d93302ec3c91b30000ba01ad0528db857c32c1390ab82724cc0bb02900000a11b6027c0323c91b3028c6a83aa1ab8000ba05b20d58db400a10d113041c26c10b1a0842426e420165802000600306b945c148210007083c6d620d1b5082c6d200501c8c380a232d0880cac35c3290d68c942a831d,
0x46ec3941b00d0c65a3441bc96706e230a24b89700e00010b700180d62f50bc85e42ee0fe0ba885c2e62160b88854b062a10378d3c2f63503c38d380003921bd81b04e637000305d432a1730ca05dc4341791a191e82d417109c05bc20207000089ec53e06b0b589cc3802750e085ec6a006f1a780006ec3111bc89f00d8597,
0x46f227c03609e46e836f2cb0aacb0229d0000dd862237913e01b04ee37300609e466827719989fc6a27871a700004f827a13a09c82f237213005e000c1750be85cc2f817710d126061a17109c05bc20207000081ac2d606d036960437a57e03309f001827b15a09e456627715909d438a27315885ec6a006f1a789fc6a2000,
0x427047d0cb01bc69e0001bc81b04e81711bb09642e000624a0c202de10103800040d616b0bc88642ee1340ba88602e63302c08a702f63500378d3cf0e34e0000e404e437903609d46ea16a0380cbc8f61930b700182f21790bb83f82ea2170b988582e22153c38d382f63500000dd84e636f1b7965855858114f00006ec311,
0x46de7871a705ec6a027f1a88eb06b03c91b30f146c83b11ad00005663761ca06b41423431968c3862a3112580de800206b07081c42fa47d12481bc69e0001bc81b04f01751bc80040d60e103885f08fa2480378d3c00037903609d82e637800081ac3e6071080920019206f1a780006f827203616142de37700081ac1c2071,
0x400075305206bc6e600209d8d2428604b0a0812827e04909e812028a20c0001d48e3c211083891847e3710b501c007647b08485d800c1751bc85cc6f016f1bb85c46ec17909a961022627a00609d46ea2791ba09dc6e606d18609f42be59c1b88de004a5b40968d1434037d00816e403c39102197341d836103e133408c273,
0x414a01d25a068896414f0518d5076235a1d70d6400009e0d28ddc0000a1006827c0124b404f12bc1981a200386bc6e60a500e06a44c61a713106944c21ad02386ac01071e01d028c6a83b11ad0ea86ae1b11aa8eb06b00003a992c46e804e159824055a0b915582e05520b715382d856220f1578838e3c03a15a8d58f76352,
0x40504c201002906e61ae00386a46f21a71bc06b408e1ab0041c780741a51bb827c0e01a303292c46e806f1a78eb06b01b11aa8efc6c20003a985bc6f600005080ac14a03126106a496a1520518d5077e3611d88d6800009e0d48de40000a100b02940624b808712d42a20a31aa0ed46b83b11ad000013c1a71bc000014200d,
0x46b01b11aa8ea86ae0003a985d46fa00103682b80d6086241026090209703880506f81a425a00c46fe02f25b80981483730d7001c3523790d38de035a0470d58020e3c03a0d28ddc13e0700d181949623740378d3c7583580d88d5476435b1d88d680007530b98df000206b04401b42d848f03191f012837901a01c402838a,
0x46ee09f038068c0ca4b11ba06ac01017704686b408e1791949c7807406f1a785ec6a03b51ae0eb86b21b11aa8eb06b00003a98df801827919909dc66227510c09f465427b19401c40282731b78ddc0464af00d82906e61ae00386a46f21a71bc06b408e1ab0041c780741a51bb827c0e01a303292c46e827f1a89e1c69c3ac,
0x428a3743a98df800023f0d68df40342b300a86bc0265b20e59e1c69c7bb1a900006863761588df06427531bf000049237b1061d4c6fc0000a28dd06407531bf000007637300081ac10e06d055921407c47e03b85c000c1751be85cc6f816f1bd8e0004837b01a81c40284b800f92cc03a0a41b986b800e1a91bc869c6f01a5,
0x46c2169232051c68405401e023888e05f09d000828604b09f812428204a09e81208f6076246866893019d0378d3cf0e34e3dd8d4828a3743a98df800023f0b88ac46fe00005080ac13e170261003c9820a205281746aa08522c041c6ac06c01e02388b60c709d000828604b09f812428204a09e81201463541df8d84778360,
0x47001ca187867855c1390d5001c3460bb257806c1480000d48de434e3780d28ddc14220704f811454e1cd2d90730ba00d62da809456401a0d88d547543570518d507923661d60d60f0e34e00006b06f03951bb86b86f816e03600040e23021ca83580d60561c48af056401a1bb0df0b8a2bb0d7804cba22bf1aa82148b0107,
0x46fc1451ba000047e1711c0824014a031159013896a1a415782e855a0b915582e05520b715382d8f763521d88d6856a3560000ac06f81af1be024014a01f159013897202415782e855a0b915582e05520b715382d835c37c1bb01b472816e1c084986f22f43dd8d4876a35c15a8d580001ac23e12109322b02c415fcb0006d,
0x40ac3791bb01a800206d1c001c42702750e2960437a57e03316240ce58501b16742be27c0bd0ac46fe1790a4126033a48501f11f432c47b03b0d2423444c0398d342384500a10d842d24640a38d142ca44809f8d080a803c047111c0be13a001050c09613f024850409413d02406b46fa1b11aa8eb06b07871a701bc69e753,
0x426a7871a700002f227c2c20d4c56e3140d18ab82724b401882900000a11b606a800e1a91bc869c6f01a51b3868c6a609f00c8aa456c3b11ad028c6a81b11aa8ea86ae0000d606b854c5b82d90db400e1a91bc869c6f01a51bb86ac6da1a31a9827c08a2a70e697443a45b300a96d404a2b200d06bc6f83951000df40ae377,
0x40e603c04704e800414302584fc09214102504f40901ad1be85c47022b200d1d4c6fc7871a705146e800011f85d835c2a615801ac6d800c13a8a684e629913e809c4f61350bc00184f20d413b834c0e21210ba86542e61940b7864cafc0e023d01584fe3513c38d382f635000005c02ec06b1bb8d9c6e427503f89cc0fc27b,
0x47543570518d500001ac0d70a98b660a004f0e0000c1750be85cc2f816f08085ec6a00000b805d84e427613c05e00e237f05e81c004e7871a7000007a27d0bc8dc86e427b09a89d44322730bc85e02f47531bf1e1c69c0000d60ac04f83760bd05e429227d01b120010c58402b8df05725b81b696cc02a3771b38d2423444c,
0x400a10d060042c17e10905f084c02410f0050c4033e71f00406a800e1a9066869c29c1a504d868c1984b003812b801213a001050c09613f024850409413d02406b46fa7531bf06c46aa3ac1ac0ea86ae1451ba000048c23f0d7027c7041ca187867855c1390d5001c3460bb257806c1480000d48de434e3780d28ddc362355,
0x47260811588af4b9e1752e380b00d63670500e006ec0151ae87c08c018f1ab01b08b60c71af0bc007808e23189082740020a1812c27e0490a0812827a0480d68df42e238115900680de34f1e38d9477e3613c38d3828a3743a98df800023f0bb06b813c2a62d98e0c25e20a007002414c2111b8883c43c20d10e90500bc106,
0x42f23722bf0198b3215e13e0dd80d636c1398dbc5621cb1bb8730b663831ae87c08c018f1a1015007808e223817c2740020a1812c27e0490a0812827a0480d68df42e238115900680de34f3c38d3828a3743a98df800023f0bb06b813c2a61c000040e237f03687fc4f21c313b81a44e61c20bc8dc8b341c42cc85784f8376,
0x42740020a1812c27e0490a0812827a0480d68df40de34f1d50d5cf7635215a8d5828a3743a98df800023f0d78dbc0384b003282900001a2003828403c1ab19d96e039c2a61c006a46f21a71bc06946ee09f1c106b46fa3ac1ac028c6a81b11aa8ec46b47bb1a9000048c23f0bb06b86d80010388dfc0da06d13c870c4ee069,
0x46a87531bf05146e800012308fc7000070d586a834609e26180ac96a00d0d88d5477e3611d88d680001ac0d7069034c1a819182846fe06d03600046ee023035815c0e2014257806cafc0662c280d814809013e0dd856404e1be0df056201315782e855a0b915582e05520b715382d869211a22601cc68405401e023888e05f,
0x422e0000040c98634323003084884c36c003868c0ca1ab10e12c40380a400002846fe322029002025e20a00708446e220f10f083443a427011041800a10d060042c17e10905f084c02410f0051c7c11a1a91bc869c6f01a51bb85d86d809f1c106bc6de1ad1be84e8004143025850409413f02484f40901b11aa8eb06b00a3,
0x46ba3b21ad8ec46b43ae1ac8eb06b00000d606b814a38300180145980030eb14984fa51d13c000062a00818f0018422382001801458e0030eb14784f251d13b800062a00818b001841e381002842465810d108843c01400038f002020c10a1068dc401c20d13e08442ac20f140082c4fc52316514bc23052a1668010006003,
0x441638400284342f0109098082801c2111c1083c70220d1b8842c07a10701110986d8213009043c0140070058c884da3171328c6c4d231f1360c9c4dc00910e0c5034671f00406a800e1a90a9069c2a21a50a7868c0ca4c702e13080404bf01512ec1644b701312d00624b300e92c40381b11aa8f086c63bf1b08ee86be3b6,
0x448271e004041870e00209e84e82760bf09f84c42821320a183f428a3743a98df80002461209c78216386007084469820f1a584f000413b05f042000a20d1b884fc262141099050c1fa10f005084c02420b1c205146e87531bf000048c24138f002020c10c0850e1400a10709784342f010b108042426010f0050000e3c008,
0x400a1da18a81e864637f25a80341400000d48de434e3780d28ddc13e009257814461e38529509fca3827628b855414a383003802ce3e0081d88d681463541d50d5c0001ac0d706ac01041220c88347100030028b04006116000001801041228b0c3c70a00e1088cb841e2120860e1441a37110980482163861058e10000246,
0x4184413019841870e20b1c20294706007005884c02471f0040f046c40a31aa0ea86ae00012309043581ae0d580207140030018b2400a16118c828062a07a25c805896a00d050000013e009257814461e38529009eca2e111003802ce3e0081da8d7076235a0518d507543570000290356008209106483a20f1c4800c0062c5,
0x40001ab085002420c0a11c5800014202b04f81c09841aa258867c644052188829884e02220a01781463541df8d8475835800002903560090838e1c00600316700143b43250aa0c8c6fe4c50b902800001a91bc869c6f01a51bb827c0124af0288c3c70a52c14114a8502517052084001c20f1c488347104281139070306418,
0x46aa0000d606b83544af1c5001421a0c4084813c8460d920b820c63c1a7189054097c08b25902c413c0000508e2c20e3870040e282163860878028e3e0080528e0c77435f1d70d6414635400009184821ac0d706ac718005084830c21a09120e076083008418c828062a07a25c805896a00d0878028e3e0081da8d7076235a,
0x4e3c38d00081b43e806b02b96182b858501b0d283cc34908d00f042644f0c5913018a06f1a79d4c6fc0001208df44fa0701bf04f4718271266811834400705000003523790d38de034a37704f802495e38a0d58e3014a3831e48d983623550518d5075435700009184821ac0d70e2c00e1a9066869c29c1a504d868c1981b1,
0x42e203e0ba81e02e6097247022090808724002180d40010368e182f63500378d3c00037d0380de06f437e1c08e187161780bb0e3800c16f04a05d419417304c05c40ee47d0b6122c1cc48305711fc15617b1a800006f037a1bf0e182f01760368e1800a10d060042417c10b1c3043c01414307e9d4c6fc0001230904276106,
0x45560b815482dc54e0b60d70e2c47e38009f84c42821320a183f40de34f01d8dcc28a3743c38d3877e3611de0d8077435f1da8d7076435b1d70d647583581d50d5cf7635215a8d58ea637e00009184821ac1c780040d608603682a890202e23d018862a2c618702080de34f0000df40e03760bb90488320091c300182de063,
0x40123861078d2042234a20c03088260330830e34426012003802ce3e08d0bb0e3807a03c22c041c27400209e8e302f20271c500a07120cf1c381087000241bf80bc6f60351bc80d06ee023038805098402026083a897e02a25c007c96e026259807496201c257806c14809013e0dd856404e1be0df056201315782e855a0b9,
0x43c6451082912828013c00104ec0780a31aa0ed46b83ae1ac85146e800011f04f82801420d6829007a38d0480ac809c0a510d8ac40262a719e0aa467a2ab19f0ab467e2af1a01eec6a42b51ab000035a1af1c580040da1f9035821cb200d524281406a81ea18c8b20070004001000c06e3470028d18a4227a106003841612f,
0x408803706d8d0802e4ae00482780000a100692d00303481c811300e644702f84e800413d10980f471a54b144154051613f098850426414307e80ec6e63aa1ab828c6a83b11ad05146e87531bf000047c2410d6829072200401b8b5807211901d8dcc00055101e1134690390000028402c09f05892e00824b304e8d301bc347,
0x47543573a98df8000246121829427c0371c880100722d801b83706962661a4043407a05d2a886c4aa428c25a00c496e02601d8dcc76435b1d88d6800024305286b471e00401b879c0722d51a6054c68e1a101e817497001f25980741483910d60e3caaa28e2a70a2847e38001d8dcc76a35c1d70d640002461208e48008039,
0x49760b21c781ec98e05c003802c21e00a1098048e3e08d0bb0e382f202713e0dd8714028261008070e04225f80a870002425c007c6fe02f25b80986f603525980746f203425880700e20141be0df05620130d70e0c35a38f0a28dd00de34f3dd8d487583581d70d6476435b1da8d7077435f1df8d84f0e34e1e10d8c76c35d,
0x402400038f0c8c64c31a189041c72636c004820884e02220980cc20c00508683002120be08582fc27400209e86348a62dd19100fc64e04018d81e469e114187818891c1fa24984a890e1272c587e08f60aa03600040d60572c98294b0a0361ab87b46920dc2a886c4aac1b52af86e428202d0a180846ee023257806c7060ce,
0x49840201c3810897e02a1c0009097001f1bf80bc96e0261bd80d496601d1bc80d096201c03880506f837c158804c35c3830d68e3c28a3740378d3c0763733a98df8f763521d60d6075c3591d90d6c76a35c1dd0d7c77e3613c38d387843631db0d7475435700009184860a501e0e506d8009161909c0444170c0801c016213,
0x42760c722d0b98636079193810064403f1ab029463005024387dc9261292470220b24128242021c0d400103683a0b141142cb020069c2de1ad059c07000401b8e4427e0fc2ab06d4abe1b92b10a5028202d0a180846ee023257806c7060ce25d82c871e07b263817000e00b0878028e3e08d0bb0e382f202713e0dd8714028,
0x44f83761c000906ee02303880505620130d70e0c35a38f25c007c95e01b11f8e004823920a080b42860210378d3c28a3743dd8d4876a35c1d50d5cea637e00009184860a51c8800c0061620048e1800a1d520e830c83013b20b013c8260c1084001420e39318982548fe2f62c10a8868c1e108685fc21613a2250500278002,
0x456609f26205b835639405d0ab809c1ae00d0acc0702b10e78ab43922ab0e40aa438e2a70e316f44025ba01916c803209e000028402c7bb1a90ad46ac7871a70ed46b83b21ad8ea86ae0a31aa000014834a1c092e471e00103584900da06d2c4819cafc0661a68470684054228024888e10309f000827a04c09d80f0078394,
0x46521ad266881899612e26483acba00d62e70204b980431ca05b87241fe1c804ac93025e24b067092810b0b90018a683680bb814021a220109804821e00a003802c61c05119285506320a038f80202860210528e442e203e0ba894095c0091e48d9878e3651e28d902f63501d50d5cea637e000091848613f03685e090a4b8,
0x424c0a51c88d2c0aa44e03084f800413d026090472413b01e08fc700141016850c0421b11aa8f046c43b21ad8ea86ae0a31aa0ec46b47871a705146e87531bf000048c24301e81b42f05862c40df471a3811b580142121370838e1c010003001835c21621f28b829042000e1078dac41a36a1058da400a03919684406561ae,
0x461e1061ca800c00a161001845883013b209830400031418780180101091ca00142120c308584088381d820c021000031418c04382181060048e3c00e1ad04f86ac72816f12612083ea37e01b86a419a1a504d93144065ba01912d81144ae00482780000a100f17203a25b80080ac80341af134069c21c1a30d292e471e484,
0x489c06109f000827a04c1208e4827603c11f8e0028202d0a180843461a50d384383623551d88d6876435b1d50d5c1463543c38d3828a3743a98df800024612180f46fa4b80d70e5001c21110f883c65a20d0bb842800a1091ca082c7080091c7801c01610f005084c02410d110050c0427531bf000048c24309f9c78628318,
0x448603d03801b44fa3560270acc1202b10098abc1742ad05c8aac1702a905b8a9c16c2b51ab1eec6a400005206bc72c00300285840061160048e1c8300c220980cc20c395003802c61c05118c828062a07a38f80203540070d6827c3520cd0d2826c96a08925b022895c00904f000014201e2dc004056401a0528e44696055,
0x49703940b984282de14a242849470236b1c607ec6f806e2ca0aa8b120672c386f8b0815b0bc809c56401a0d78e5814a3911a400a489a0601a5815489c0611a684708a00921ac0ba48ba23c09f000827a04c1208e4827603c11f8e0028202d0a180842f63501d90d6c7543570518d5076a35c3c38d3828a3743a98df8000246,
0x4700141016850c0420a51c881bc69e1b11aa8f246cc3b51ae0ec46b40a31aa05146e87531bf1e1c69c000123090c07a07004f0e5000009f045028401a4b704f92d00300a31aa0ec86b63b11ad00001483491a506b46d60060ba89382e224d0bb852c9041f518c099c6fc0370d50e28b74032257002413c0000d6854c142016,
0x40ec00501c91e80ac5341b401a800221300901b46ac32d0880c6414031503d1c7c16837600a89f06ec1aa003801c3b65b21b68ac45702a70e7068c13c3231bf933408c4b900b16e403c4b500682800001a91bc869c6f01a51bb8ac80341af1cb06b46d634b02a91380c234801491340c013e00104f40982411c904ec07823f,
0x46ac0010358be00da3562c386f84f83761bf00dc5621cf2dd00c813c394159006835e3960d68dac6960552270184690029226818027c00209e813048239209d80f047e3800a080b42860210528e440de34f1d90d6c28a3743a98df8f0e34e000091848603d0380db400600308b002470e413019841872a30e08485d86ce171,
0x4f0e34e3a98df800024612180f47280060ba83282e60980b881dc2de0940bb81889160e724183908fe0e223e84888f61211c301a86fc0371bd00c06f00251bb005461c0510d50e28b8408c2dd00c8b6c05a2da0114b64019257002456401a0bd8d4077435f1d90d6c75c3591d60d607543573c38d380001ae0d601c42f009f,
0x49000ad0d5001c7160111c080e06fa0100d18278b8e02c2de816cb7201e25a80341400000d48de434e3780d28ddc13e3560bc82f40e036d0d68dac6960551a400a489c061226818027c00209e813027603c11f8e004823920a080b4286021159006835e3960528e442f63500d88d5477e3611da8d7076235a0518d5028a374,
0x46b40a31aa0f246cc3b51ae000014809e0d60e3c12210c1c79060108008001800c0d64301b680140720000030c5063032c08714d420c395002843445810b1158424454000087041886036d001800c5840091c3905c30200005206ac00c004189841c6ac0060b7818c2e203e0bb80b82ea0780b9825c62a07a24702bc9080e5,
0x497a20225c80581400000a28dd00763731dc8d7876a35c0518d500005552ac85002840a401e04f813c377001800c0d60091c390c030c1061ca80140725341b4084c02410f0050cb42203190500c540f471f004001c3b61aa0038c8c6fe1af1cb06946ee1a71bc06a46f24b900b133408c1a304f12d401a0a000006c46aa3b1,
0x4658378084001435e396003802c4260122180db421e00a38f80200000a40d606ac61e31308304302143560418020006416027800c0d610800290c06da1071ab0014072007005843c0145341b4084c02471f00400001481ab189842821832c1bc000827a18e09d85088aa2e0228846c06c00401c8b6c6a21a61a6810435838f,
0x4aa81b30d88d547543573a98df875c35900009184861ac1cb800827a17f09d830028202d0a1808427e0fc01e8e5028a3743a98df80002461219c7821a37f00104f427413b05f850405a14301084fc1f803d1ca05146e87531bf000048c24338f042c6f200e108829041e1111068e20a2c385004836841613020c04ec8260c1,
0x45121451ba00ec6e63aa1ab9d4c6fc000123090c6aa0a41080038a2c3851058e1041e3891068e2001238720e060c8300c220980cc20c3560868dfc216379109804800e00b189054061c05138f80203540070d78e589640b10d1833034a09b0d385383520cd257002413c37709f83f007a3940528e442860210a080b4ab01b6,
0x46f67531bf000048c1ad0520d0c27813e1bc800013e08b050803497e0a125a00606a611d1a400a407821422b050c89a1040518d5077435f1d88d68ea637e000091435a0a40a08d5800413d09f04ec0be44602200e000803706d8d0802e1ac1cb92b801209e1bb84fc1f803d1ca0294722143010850405a5580db155036654b,
0x448804d1218d5448239211f8e000763731248decea637e000091835a0a41a18e2000803902200f42f644708180dc1b654b0ab891009a2431aa890472423f1c000ec6e62491bd800048c34309f8dfc08844702f80e000813a00100f471a14304785046ac03706d952c2ae244026890c6aa2411c908fc70003b1b985146e8249,
0x448c1ad0520e2400413f0c804ec4764610f791745ce560149959052e14304785146e87531bf000048a1401ac0d702780371bf801006e11e01e81308b410801c82a4abc1ba12201344863551208e4847e38001d8dcc49237b00009186ac13d1bc811088e13e01c001027837901e8e3427e37f01b836ca961570a1823c282356,
0x448239211f8e000763731dd0d7c76235a1248dec0002460d68de471a13f0bd80f00080371bf84f46f20390548d741463590d60d5c01e4c90ba13142e44c3015828000009f00492bc02e3431c405046ac55e0dd050c11e244026890c6aa2411c908fc70003b1b98f146c83c11b10efc6c20a31aa0ea86ae7531bf09246f6000,
0x476435b1d70d647583581d50d5c49237b3a98df80002460a000dc14a38814194c05a220c00700080062111c1083c70220b1c200143a600904110500bc413019801c0162130090000e3c3161870c4063c315194841c6fe00401c8b8c06e0dc1a986a069010d01e817497e02a25a00c41483892a88564ab42901220134486355,
0x40e20141be0df05620131c809c071e07b1bf80bc35c3832640c5098e05c26100809820ea25f80a897001f25b809896601d258807095e01b2ae06e0ac41bb0a1823c35a3791a48370aa21591a6879caaa1b412201344863551208e4847e3800a28dd00de34f3c38d38f763521e28d907843631df8d847783601dd0d7c76a35c,
0x427610709f85148b22e522f8bac63005018a00b86aa0d518f8268626095188892861e0621ad820062e09924204989001232c887e49160e623f82ac8fa16c23d82a8b2e0e824182b80d8001087802800e00b035815ce3e08d2c4819cb0a0360bb0e382f202713e0dd87140281c4833c70e0421c000906f60351bc80d06ee023,
0x461e31318b8c7c20c3851c4945870a20b1c2001c0162130090000e3c30f20900207280050868890216223084830400010e083104c72200e108829041e1111068554000212105145c712003001858800a1d5004820883a0c320b013c8260c1084001420e37f19409689283072cc85786ba2ec08685fc21613a2308900278002,
0x46c03aa1ab8f086c62491bd800048c03c1c28e5001238720980cc20c38518f069c62c264189054061c05138f802035438a25f022c96c08a25902c495c00904f0e3c35e3961dd0d7c76435b1d70d6475435700006b01483781bc043418810b0c10cb41b442306c906c3ae0081ca104c7224301b6843c01471f00400001481ab,
0x403638906793041d4007005843c01471f04685d871c38a014130804017901389f06ec38702112fc05438001212e003e37f01792dc04c37b01a92cc03a37901a12c403807100a0df06f82b100986b87060a41bc06b46f21451ba01bc69e03b1b99d4c6fc7bb1a90eb06b03ae1ac8ec86b63b51ae0ee86be7871a70efc6c23bc,
0x4066106002843418010905f042c17e13a00104f420a13f03011405b844c0f28c8419632201f8d300ce34801b12342da48e044162024858402b81a800206d07416401aa5960400d503d635a0b380e00080371c405044285510ac955436855c0dc1588376143047891009a2431aa890472423f1c00e3c0f64c702e0ddc0464af,
0x4afc0661ab87b868405422d01d488e0720a0000827e17b09e813027603c01e0e144f83761c500a06ee02303880505620130d70e0c984020257806c1483780d68de428608f122013449237b3a98df87543571df8d84f763520a28dd00de34f000090047c2461210e1800600308b80143b20091c3109c0444240c21060184413,
0x45620130d70e0c6ae1ee1a1015035a05d257806c98402022381c88b40750378d3cf763521df8d84754357000029428203d1b40da042638500014d070c01238f8d540002131c28028e3e355000043c70000b38f8d540000071bd8c9c48c3790001c7c6aa3861218d5448239211f8e000002461bc80040d612803681b4b260a5,
0x40080030018e2020e3871088e084163841098e14e3e3550038dec00031518c8c8c64c31e1900020712005084830c21a091085840883816220c0b1021e3800000c546321060018e2000600308b80143b242701110903080071bd8000646320004041c70e00103584a00da06d2c98294afc06613e0dd87140281bb808c0e2014,
0x46fa3811c30e2071638e13e85dc0d638f00200e43d20370538d4c35034808692d00624bf01511342084560a180f46d003b1b98ee86be3b11ad000014a1410d68db86dc5d10e906b07062b200d06bc4e84cc0bb1e1c69c3c91b3000014a3941b68db420e1860878e000004301c5003841a37110786bc21618529784608561dc,
0x4b241fa2af8a4891e03f1230de400038b13e85dc0da0371910e487123210658c7c13432702012342da48b17f124c25259006a963854c5960400d503d43520f48d6823e03800200241b40370538cb021832201f8c600a03140170d2006c48e044121010e48004316100ae49809600ec6e64301c5000072a44c22b91648be03c,
0x42cc34905380d800803908f8c8419631f04d0c4c12a30f0310c9c08035b0400c6c0f248d180922c1cc47f05591ec154493095165c1d048709381b000206b1c785d871c179013843c70071f1aa80ec6e606f1a79e1c69c0001ca91308a045722c917c07837d1bb0de06f43811c30e2071637e1c10e380e027d1cb82946ae1ed,
0x48b023a22b050c8a2234226841095e01b258807096601d25b809897001f25d82c897e02a26083a8984020263817072836d3dd8d487843631df8d847783601dd0d7c76c35d1da8d7076435b1d70d647583581d50d5c0000a50a08e3c1044131c880207121071c98c887243180280c5005c4840931200246589033961406c34d,
0x48f60aa24984a890e12724182b80d8001035815cb0a0361a4829ce3e3551098e1400e37b0878e000de34f0000df40e03761bd0e1871637e1c10e384fa17722600dc6d039703880504f83761c781ec7060ce1bf80bc7140281c4833c70e0421c000906f60351bc80d06ee0231be0df05620130d70e0c35a36e01e8da08bc23e,
0x469e03b1b985146e87bb1a90eb06b03ae1ac8ec86b63b51ae0efc6c23ba1af9e1c69c3c21b18ed86ba3aa1ab89186f27531bf000014a03c0d791306dc37108580f441800e2130db04223821078e04416384004820882639118a00b820e39318f8268626095187818864e04018d81e462e099240048c64439224583988fe0ab,
0x46d045e0a2914846a44e03084f800413d06284ec0e63941b6850471e1430998ddc0464af00d8e0c19c4bb0590e3c0f64c702e05d871c17901389f06ec1ad1c58e1c0844bf0150e280504c20100e000484b800f8dfc05e4b70130dec06a4b300e8de40684b100e01c402837c1be0ac40262131c2801c6f671f1aa90c071406f,
0x46f600018a8c640103260830da02ac52f08c084001c00400188346e20031c4042c07a10701110986d820f1c0882c70800906d0c6c0f231704c8c9c08032201f8c600a03140170cb02184870fb920c5f24930949238110484043920010c49809601a800206d07416282285860ae165810034e0f40d285ae35a08f80e0008037,
0x471000906d0c8807e3180280c5005c32c0861238110484043920010c49809609186f24301c5000072a37d1c08e2071638e13e85dc07206b1cb8354b2216d1aa07ac9180cb2ae0a4448c3790000e204fa17701c81ac64238800708346e22110ab083c35e10b0c294bc23042b0ee00100060031c4082c7082131c29c7c6aa007,
0x44223821078e044163841098e1400e37b38f8d5400031618f00204183151cb800827613f09e86348921df22987a068a2a01a78450b022f32c587e00d80010358e5c72836d0a08e3c28a3740378d3c0000a50a10df40e03781c08e207163821c709f42ee13e01c8e201005970948d682ce492020158852c3261b4041c70e321,
0x414a03c0d78e0806c5840918d241b848101715443643151cb88346e210b01e90986d8009041104c7221071c98c7c13431304a8c3c0c43270200c6c0f231704c8c8872448b07311fc15647b055124c254487093920c15c2461bc9c7c6aa0071bd884c70a10f1c000006fa3761bd0e1871637e1c10e384fa17701b81b470200e,
0x419e3870210e0004837b01a8de406837701181c40281ad1c58df06f82b100992bc0364b100e12cc03a4b701312e003e4bb05912fc0544c107513080404c702e050471e14309985146e806f1a780ec6e67871a71eec6a42461bc9d4c6fc3c21b18efc6c23bc1b00ee86be3b61ae8ed46b83b21ad8eb86b23ac1ac0ea86ae000,
0x46b83b11ad0eb86b23ac1ac000014a03c1c080082760c709e841427e06022d07b08a0166226029c28a37400005002843491a68d5c06e36e00104ec18e13d08291683d84500b30d5814a34c033964825058809201a800206d1c080d80080391c404fc0c044c1b705d871c17901389f06ec38f03d8e0c19c37f0178e28050389,
0x46b03ae1ac8ec86b63b51ae0efc6c23ba1af800014a1430368db800413d0a004ec27e13f0a2917c23e44b0f091243be03800200dc6dc35b1378d5835634c0a98d2021a3470d08d143401ac1c186bc70414309992c40384b300e92d00624b800f93080404c702e050471e1451ba00ec6e67531bf09186f23c21b18efc6c23b5,
0x40783810378d3cf763521d60d6075c3591d90d6c76a35c1df8d8477435f000029428638211991383cc31704c8d2c2b8483057161c3e81761c705e46e427c1bb0e1c0844bf0150e280504c20100e000484b800f8dfc05e4b70130dec06a4b300e8de40684b100e01c402837c1be0ac40261ae1c186b40ba03c1c09eec6a43ac,
0x46ec2b100986b87061ad02e80f070206f1a79eec6a43b51ae0ea86ae00005284fc6da24723285a465810c1b0057c93012c2ce08000d40010368db872836d0bb0e382f237213e0dd870e04225f80a8714028261008070002425c007c6fe02f25b80986f603525980746f203425880700e20141be0df05620130d70e0c35a05d,
0x435836d1cb02946dc0000d78d4871824002604f000413f1b6850c70413b01e09f06ec37f01781c402823f1b78df06f82b100986b87061ad02e80f07021411c792dc04c1451ba1eec6a43b21ad800014a36e00081ac24806d03696240ce57e0330d3423834202a114012444708181c402837701192bc03638001212e003e27c,
0x41be459042915c23a35a0680d5014435205093184084c00b812f811600905e0ac86de3b11ad06b06da3c21b18ef06c03ba1af800007a14313e81b463209f1bc0164b242a81c580446ac1ab2e381c456436f0d60db477e36100009f40da09f2618dd86fa1ac1b6800047e35200d1e1c69c1af1a9000056436f1bc02946dc000,
0x412c16f064923c0b0485092920415838b0088e0407037d008171c0585bd02d96e403c0a0000027c6f01791b905ec6a02b21b78efc6c23b51ae0ec46b40a31aa02946dc00001e850c4fa06d18c8df002037c03716e41125840ad92d003034801491340e83151c48c8812645a0360d5c01e4c31bb0c9c1903210630c7c28845f,
0x40d60a11ad0df06ce17708485c40ec30f0c391e80ac4470ee8dd802a34200b96c80324ae0048ac86de1ac1b68ea86ae00001e850c0d609f1bc0804b7803804f00007001f60508058b102a425c01046980de228841863237c0d60db414a36e0518d5056436f1da8d7000014301e89f40da37200305d40c81770a585cc214171,
0x41be35a1be0c881263180830c500e845a03611401bc44c0148d5c01e34d0208d240304c301592e402c4b5006828000009f1bc01a800206d1b900241782b21b78ef06c01ac1b68efc6c23b51ae0ec46b40a31aa02946dc06f1a7800007a14303809f46fa1151c787f0b941732cb8ab498e0d01590dbc7843630d60db400027d,
0x48a00de22600a472a0d61b081f06ae00f1a681046920182e8881c99a04626180ac97201625a803414000004f8de00120bc0d60db456436f1de0d8000e37b38f8d547923661df8d8476a35c1d88d681463540528db800003d0a18c980d63720b00e246005c40b8964454e4c10510d5410a4580630c8070e1061b40c9c19045f,
0x456436f0d60db477e3611da8d7076235a00000f428627c03682846f41090bb0d9c8f40560b886686ec37a2460bfc96209c1c4058068a1652e205c489018926082886201d31a101506aa085002000c88e22d22c03180061171878e50640387213808882805e20980cc20c368196091864409318c04186280742320bc88b406c,
0x44fa37d3c38d382f635013f8d4456436f1e28d9077e3610d60db4e3e3551de0d8014a36e0518d5077435f1d90d6c7583581d50d5c00003d0a181c00da3151c080304f206813b8a8c4f611313a81fc4e607e18a01d0b260592c487d8b0a06e22600a47160111c080e06fa0101a48060b8e02c2de816cb7201e25a80344fe351,
0x4b260591c8810c7160112e683acb8e071264028c98400f1ae0bb46ac06c23089048b60931948dfc6463870830dc42161771060e5c0120bc187861c88e1dd1a1005c95c00918886248921651a2027096007018b863089e0551a5027c96c08a18f85108ae11d1a9028497c08b19083188b20851aa028898017004f000014237a,
0x40fe27303f12041585850370df40205b904492d003034801491340e83151c082780000a11bd09f46fa27f1a89e1c69c17b1a81d4c6fc2b21b78ec46b41ac1b6828c6a80a51b7000007a14303801b46fe03b0bb00184f400c0b9842c2de25813b81a44e61c20bc85342ea0640b885304f206813a857492a12b2cc82c091e058,
0x44ac16f12a89d43822730e0124860a5960fe0e3822a5ca0b9931c1a035b06f91781900a00000c986e409f1bc01a800206d1bf89f46fa06f1a782946dc0a31aa06b06da3c21b18ac86de7531bf05ec6a07871a709fc6a200001e850c0e035300609ec07627908009dc1fe17600305d444417311085c412c16f06485e46a6275,
0x4b94173249010098e0d019308fc6b60df0bb00182e60970ba81e09000ad1be8040b7201e0b880f89080e51c080e0b7a05b0b7818c91c0af1c58044b8e02c0bc82f40e03531590dbc7843630d60db42f63501df8d8476a35c1d88d6800003d0a182848be37200609ec07627908009dc1fe17600305d444417311085e44ae171,
0x42de063191024c2e203e18c04182ea0780b9825c62807424702bc8b406c24203948a00de24002b48980291c580446ae00f1c080e069a0411be80406920182e380b098602b2de816c9720162dc807896a00d00482f02f20bd0380d4c7783601590dbc35836d0bd8d4077e3611da8d7076235a00000f42860a11bc045471e1fd,
0x49160e71c301a8b8408c0b881dc8fe0e21bd00c0b6c05a0b782508fa1221bc0094b6804504f00001423780bc82f40e03531df8d8456436f0d60db42f63501d60d6014a36e0518d5075c3591dd0d7c76435b00000f42863221b005c4b8a16026082887123031aa82149180cb22c03186403870830da064e0c822f8dc82ec006,
0x40644b604516d80b44b205896d008a09e00002846f017905e81c06a600905e02946dc0a31aa0eb06b03ae1ac8ec86b63b61ae8ee86be3c21b185ec6a02131c2801c6f671f1aa86b06da2b21b78ec46b400001e850c6d00712e3004498400f1c502bc6ac06c24780fc8b60930bb00182e609824183906fc0372dd00c82ea0ca,
0x40e83151cb88346e210b01e841c7264261b60c886c01760030c9c1901750650c7c28831b11b05cc1303170c605c40ee31311885bc12845f06f922c1ce45708e914c5be483072113c0aa47f071112c3c647d0910d681a03860350d4814234e1350df806e34a04f8de806034604e8de004a4c610217081184be04592e861c5ba,
0x424447b09085ec6a00001a18ddc6f237b1bf8e1c61e0711ab04cc48c3793a98df807a352000050c6a636009f8d4c28636800000f46a43421228d5828038d11f8d4835836d0528db800014201e84f86c036b1a58154690029227018489a0600d60db414a36e00000f427e35304496e00204b400c0df015a348014920405c44d,
0x46be3b21ad8eb86b23ac1ac0ea86ae0a31aa02946dc03b1b980f46a40000a08d246d000c13b81a44f206813d844c4ea07f13981f8b320b02c98164b0a06e13e8dd87160112e381c44fe3511590dbc77e361000027c9863151be0e400da36000305d419417304c05c40ee16f04a05e4290177031122c1ce48307211fc1c447d,
0x406e37a0180de004a37600a8d0802e3140d9132821e4c8051930801e5b904497081185ba01916d80b45b402296c80324ae00495403ca35e0f88d702d03560540278000038002028401a03705392d0030447039113420845a03a918028c4620c889fc6a27871a701bc69e2461bc8ac86de3c71b28f146c81ac1b68ec46b43ba,
0x470071f1aa801c6f64301c514d070c27f1a89e1c69c06f1a780000e03771bc8dec6ba35f1b08c5061e3901c90e500d83600ad96143e627c006120033227b01d85d86ce27906a09dc1a617103b09d46ea57e07011e80ac2731b801a800206d1b001c46ac30e0688e4c10239102195280885cf09717341d637d0080e180d437e,
0x46da03b1b980f46a43ae1ac8eb06b03aa1ab800028207004f8da400a10d048842c20410909b906010820d1b5041c26c008001882c6d2003035801407232d12f8cac4ba32912d9264616497184925460c59c15a966838859815789f001827b01d85d86ce27906a09dc1a617103b09d46ea57e07011e80ac2731b801a800210f,
0x421e4c805193103584c20078c541a454a0220d805e235e0f88d702d03581740d5815055108c80e00080370298de80603780128dd802a34200b96d80b45b402296c80324ae004911c0e445a03a917047a4600a311883224640c90d246d07871a705ec6a027f1a88ac86de3c91b30f1c6ca3c51b20f046c43bf1b089186f21ac,
0x4f0e34e13f8d442f635000001c06f838a1c80c540da36001d85d800c27a00605bc4a827315485e429a1710a609d42ba17308589dc0d217503209e40d0495095966416049118216543f648f02c164c0b227d1bb01b06c039506b0e4c1023910218e343a238b008974440c5cf09717341d65c9101971c0e230e06893300f84ca,
0x46be1ac1b689186f210f1c0001c6f64301c514d070c3ae1ac8eb06b03aa1ab80ec6e603d1a90f246cc3c71b28f146c83bf1b08ec46b40a31aa02946dc0000a081c06c402713e00302f00060b9842c4ee0690ba81904f20680bb86642e20960b783244f611313a81fc4e607e24a84acb320b02478160b2605924082b0b0a06e,
0x40fa32d0890ca45304b304e92c41384af00b957c23c56909015943de3470f00d143bc34302980d80080390540d840f83930408e4408635d0518e2c0223570078df40204cd023173c2ea5cd07613242e85c7016130c0565b900f028000009f1b4911c0e4449117912c46045a03a918028c4640c909fc6a206f1a78ac86de3ba,
0x401827b15289e41a827706989d46ea27d1be16385fa57e07009cc6e006a00081b46c038603517086244bf0508d6c5d4353171158c52a55b0db8c9c5a031f06c8c5010842a1149088188419048843000a10909e042c07a10701110b02c6426029002000637a0180de004a37600a800c0d600501c96d82de5b409696c80de323,
0x42ee03f0b7818c64607d0b880f82f21490ba81e02e609724702bcabe11e24203949000ad1c580446ae00f1c080e06fa0102e380b098602b2de816cb7201e050000013e009257805c68605322381c88b40751a48da00e03620bd8d4048c3791590dbc35836d1df8d8476a35c1d88d681463540528db8754357000050406e369,
0x46c40d11878d58a940441c301a86fc0371bd00c06f00251bb00546840172e10230b740322db0168b680452d9006495c00904f000014202b261003c6ac0a801c001006e3690380d888b407522381c848c3791590dbc35836d1dd0d7c76435b1d70d647583581d50d5c1463540528db877e36101d8dcc07a35200005046d0006,
0x40ee1790a4124c3fa48b073921c5f448307211fc1c447b0908e3822a3860350e0857437e01b8de806037600a8d0802e5ca18997081185be18796e80645b602d16c80324ae00485bc0c61730cd85d40f071f1aa801c6f62131c285ec6a02b21b786b06da3c21b18ee86be3b61ae8ec86b63ae1ac8ea86ae000038923c90209f,
0x40305c118896f40b64b900b12d401a0a0000027c6c417503c05bc0c61730cd80ec6e603d1a902946dc1431a985046d02461bc85ec6a02b21b786b06da3b91af0ed46b83b11ad028c6a8000038923c90235d1b8842c07a20c1cb841c7264261b60c9c08031f04d0c8807e314017002468a31b03c8c4c12a31704c85d800c171,
0x448c37901d8dcc07a3521590dbc35836d1dd0d7c76435b1d70d647583581d50d5c00007104f8d8c00413f08184f427c13b02f850c6a61411b405146e80002238d8823645004900d800813e1bb80e423255814795502b45500690c704a43180280c5005c17600305c407c48817e12101ca1790a48e143a038101c0d34082349,
0x46d01451ba06b06da3b51ae0ec46b400005080e46ba35d24702bc9000ad1c580446fa0102e380b0b7201e050000013e3631590dbc77e3611d88d681463540528db80000711ab0110a960d101c001061e35601b814c70c06a1bf00dc6f40301bc00946ec0151a1005cb8408c2dd00c8b6c05a2da0114b64019257002488e362,
0x40b637600a96c80de4af00b8d0c0a603600200e46ba06f1a781c46ac2b21b78ea86ae1ac1b6911c6c403d1a900ec6e63b51ae00001421762428da400206b0f901b424a47f0cc121029606f1a781c46ac0001c00c6462437b0bb8d8c00413f04904f418a13b03991445b444d0f20d240304b50068d340824b900b050c6a6141,
0x4b6406f257805c68605301b001007235d3c38d380e235613f8d442f63500378d3c56436f1d70d6435836d1230de421e38029a0e1800e37b2180e2807a3521d50d5c88e36201d8dcc7923661e28d9077e3611da8d7076235a000028427a36703b05c06ce47a02b00006ee1760358da800206b1b381b424a17101f0e040705bd,
0x4a9e158194058c62608321684f082c04f0840014630395086824421603d0838088830084213014801000300181ac00a039196844864607d18a8348ad21202af8478aa239023209108b4108226031469201825a80346fa0102dc80787020382de816c6ae00f26180ac7160112e380b07220432e683b06c207c26681186ec015,
0x44fe3510bd8d400de34f1590dbc7543570d60db488e36201e8d480763731e28d9077e3611d88d680000a119185d86c602713e00302f000613d8ab84ee0690ba81904f20680b882584ea07f13981f8b320b02478160b2605924082b0b0a06e03600040d636a0b984282de14a2428da42ee3631bd00c0b6c16f259827468e2d4,
0x46cc3bf1b08ed46b83b11ad000014213b1b4809c4f800c0bc00184ee0690ba81904f61bf13c81a02e209613a81fc4e607e2cc82c091e0582c981649020ac2c281b80d80010b984282de14a0358da890a3691be8040b7201e1c58044b8e02c1c8810cb9a0ec1bb0054b6406f257805c68605301b001007235d3c38d380e2356,
0x40a4311053002000642701110500bc00303580140721061ca8cb42243190ad0c541a456909015542365511c8119028e4500a111300e634900c12d401a34d02092e402c38b008971c05836103e133408c03600200e46ba06f1a781c46ac2b21b78eb06b01ac1b689186f20071bd90c07145341c3043c70003d1a900ec6e63c9,
0x403c27f1a89e1c69c0711ab01bc69e10f1c014d070c0071bd8ac86de4301c50eb86b23ac1ac09186f21ac1b6850c6a61411b405146e83aa1ab911c6c403b1b980f46a43c91b30f1c6ca3c51b20efc6c23b51ae0ec46b40000508d8c00206b07081b40b047d0cb92384a61761b18de004a5b409692c41383451691534360322,
0x42de5b40968cb422432b0de0c642b44b304e92c4138569090159c5dc55508d8d1c3c03450ef119048a462121914012444b0a0912431013e00104ec6d213d1b38dd802a5b203792bc02e34302980d80080391ae8d840f83930408d7c21e3910218e2c02234d0208df40204cd023173c2ea4cb10297341d85c701612e402c5b9,
0x46b009e1ae0000b683630380eb06b009e1ae000096035700c8ea86ae09e1ae0000b6435d0048ea86ae09e1ae000095c35400002946dc0a31aa02846c600004f0d7001827b01d89f453627906a09dc1a62751ba85d86d457e07009cc6e006a00081b46c03141ca841c27a42e0b2002000637a0180de004a00303580140725b6,
0x46b00001a30d8c04a2b21b796d06c60001bc0d5c1381ac1b692c06ae0001a20d7402a2b21b796c86ba0001bb0d5002e1ac1b692b86a80001a10d7c1163ba1af82786b800025f0d6c0643b21ad82786b80002dd0d9c1143b21ad82786b800025b0d640b43ae1ac82786b80002db0d981623ae1ac82786b80002590d6008a3ac,
0x462231318f8c5c01235206889186f254a1a9000061c35b0220d086be4471b100e06d20002a50d4800803d1a900ec6e60371ad8000070369029911c6c43421af800006e35b05086b06da4be1ad80006a436701b8ac86de5ba1b380006fc35904f86b06da4b61ac80006943660180ac86de5b61b300006f435804e86b06da4b2,
0x46c431e1aa800084635b0db89186f255a1ad800063c35517200e06d23521b3915c6aa0002ad0d6c00413f11c84f447013b11b850c6a61411b405146e800022b8d5472871f1aa8c386b64131af80000103621c8841c06610f1c0000082635f002842c30410d062042409e10702f106c3ae42306c905c106415053043c700000,
0x46b20a91ab803cabc07d2618dd8644052036000484e03d0358bdc214005241893c21204f18b8d4882e08313e00304f210013b83fc4f603b13a84d04e60fe01c0da435836d1230de413c35c0040d880de34f0388d586fc3590868d7c21e38018f0d544fe3513c38d380001770830c4462635b062108c6b60000868d7c1b2008,
0x482e0831890d6421a35f0878e0001036200005dc20c3580540d5c01e45a084130c6ec13c00101b000213f0a084ec31406b0f911283c447f0cc153c2b027c00609e420027707f89ec07627509a09cc1fc0381b486b06da09e1ae050c6a61411b405146e806f1a781c46ac37a1ac0d186c62461bc89fc6a27871a700002ee312,
0x400006c1aa0da86ec3540bb8d6400006b1a70dd898400f03600046ac0a90358384abc07d23e865c644052188829884e02220a017820c35813e00304f603b13c84004ee0ff13a84d04e60fe04f0d7035836d0378d3c0e235601c0da46f03571230de401036213f8d44f0e34e00005dc6b218008500148281d41888d6c21204f,
0x4274002265043c98400f09f862027a22e1af0bbc6ac0a92240b4cacc1bc2af01f4a9a1b01950590644052188829885e13d213808882805e1230de4ea637e0bb8d642f635013f8d440d83541590dbc78e36504f0d7077e3610a18d4c2823680a28dd035836d01c0da468835d0040d880001071a700040e23560378d3c0d634e,
0x40103621a50d9820e34e0868d7c21e38018f0d546203510000c4c69e1d40040d8882a34f0000c406a200508586002122250838d3821a35f0878e000004151a78d342dc00613900302e619c13b8ac02f214d0ba81902e214c13d86fc4f206813a857492e1fe2cd87fc91e0582c981647260811c58044b9e12e13e8dd8b8e071,
0x46fa0102e683acb8e0712dc82249900a3261003c9680181ae05a06ac0a91a404648c01902af01f4aa00d209f000864405218a021027a18b09d88c884e03d20c840889c2d90850014aa628d084813c62e35220b820c0d83540388d5856436f1e28d9013c35c1df8d8476235a0d60db40703691230de42863530a08da028a374,
0x40003501a707900703692260d380003481a7842027834f00011686a418e09e0d3c0004541a8831427834f000113069c0020a28dd02823680a18d4c27634e09f8d4400013c1a7850489434f00004fc6a218a2250d3c00013b1a7078868c36301c0da4a9e34e000112869e1581230de462634f000153c69c3601c8810c716011,
0x40003851a8804056436f2dc8d4400037d1a701c413c35c1df8d8498434e000171c6a631004f0d7077235e25e0d4c0005c11a9022413c35c1d88d6896835200016e46a200f0d60db46ac351000130869c1a60d60db46a034e00012f06a60180d60db469034f00012d06a40a801c0da48b43520000d586a22e101c0da48a8351,
0x46b21731a785bc6a41791aa80006a20642478d440001751a7094491234e00005cc69e24b1a40d3c90235300005e46aa0962408d4c0001711aa032490235300005bc6a40580360d50716352000123c6a22fb0360d5070a351000122469c0ac0360d506fa34e00012046a60111590dbcb8e3530000e2c6a41d01590dbcb82352,
0x100305ec6a01751a705c46a8177]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨4, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 3) (rowVec 5 19) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨4, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 3) (rowVec 6 19) (by decide) (by decide)
    (rowVec 5 19) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨4, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 3) (rowVec 7 19) (by decide) (by decide)
    (rowVec 6 19) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [5, 6], Gate.mk GateOp.or [1, 2], Gate.mk GateOp.and [0, 8], Gate.mk GateOp.and [1, 3], Gate.mk GateOp.or [4, 7], Gate.mk GateOp.or [9, 10], Gate.mk GateOp.and [11, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96558__k8

theorem PEqualNP.Outside.V_meta_96558__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25707454011224022775725454816429211647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25707454011224022775725454816429211647 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96558__k8.upper, PEqualNP.Outside.V_meta_96558__k8.lower_0⟩
