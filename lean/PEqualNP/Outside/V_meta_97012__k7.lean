import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97012__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (6735947308571708937784643622229 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (4278471758935935 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (56098815 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (8191 : ℕ).testBit (tableIndex x)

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
0x41a802502681300000d301200000000000000000000000000034800000000000001a200000003400000cf03b81d80ea000000000000000000000000000000000000000000000033800007400f8334096000000000019804a0000000000073000000000000000000bc0000cb024832809004700f0028002003003800800a006,
0x41c6000000038800000000001f41c20e006f800000000000003780000000000000000000000037400000000000000000dc000036c00000000000000f800000000000000000000000000000000000000000000001ec000000000000000000000001e800000000003681b207906c000000000006b83580000d500001e009c000,
0x41d800000000000000000000214000000042000000001200000001d600000000c0000000000004400008300000000a408204082000fe00000000001d40e900000000000000000000000000028800000000007400000a0000000000000007e027839c1cc00000000001ca000000000000000000000000000e40000000000000,
0x40000000000000118000000000000000000000000000f20000000000000000000000000004580000000000000000000000000022800008900c80541e20f00778000110000000000000000000000000000ee000000000000000000000000000438000000000000000000000000002180000ed00a00000260000000000000000,
0x40000ff02b81580aa000000000000000000000000000000000000000000000000000003207f000000000000000001fa00000003f00000fb00000001f400000003e4000054000000000000000000000a60000000000000000000000004009007c00000000f7000000000001a04783d811c0f500003d000003100003cc11a000,
0x4000000088000000010f000000000010e0498434218000000000000000000000000000000000000000000000042c000000000000000000000000000000350490244214109084000020e1060828410000000000000020600001a040820200000000cc2000000000000000000000000000000000000000000000000000000000,
0x400012001b800000009904c025c12c0000000000000000000000000000001b000000011f000000000002808f047423811b000016012a11a00000000000000000000000000000000000000008c8460000000000000022e11608a8000000000000009c04c09408a044c224000000000000000000000000000000000000222000,
0x4000000000000000012400000000b2000000048c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000910000000000000000000000000004840000000000000000000,
0x400000000000ec0000000000000000000000000000003a00000e4000000000000025e000097000000000009684b025612a00000000000000000000000000000000013400000004a4000000000000000000002d0000000000094000000000000000000000000000000000000000000024e00000000000001260000000000125,
0x427000000000000000000000000000137000000000000009b000000000009a80f000005d09a000000000000d800000000000000000000000000000000000000000000000000000000000000000000000000099800000000001484c800005c0000000000000000000000013100000000b613000000001360000000000000000,
0x400000000000000000000a380000000000a3051400000000005100000000000000286000000000028400000005040be000000029814a0000000000000140000029000000005184fc00000000004f800013d05100a827813b000028414009f09d02780bc000000000013a13904e000000000000000000000000000000000000,
0x40c2155000000000000000000002a8000000000000000000000000000000a98548000000000000000000000002a42a20000a8000000014f054000029c14d00000000000000000000298000000000000000000000000000000a580000000000000000000000000029c0000000a500000000000a480002900600000000000000,
0x401c00000000fc000000000058004215f000000000000000000000000000068000000000000000000015e055804000000000000000000000ae80f81540000000000000000000005c02c00000000000000000ae000000000000000000000000000000000064031800000015b00005682b200001e81882b0000000055c2ac000,
0x40000b1011000000000001600000000b0000000000000000002bc000000000000000000000000002c6000000000000000000000000000ae000000000000000000000000000078000000065000000000016201582b4000000000000000000000000002c2000000000000000000000000000ac00000000000000000000000000,
0x4000000000000000017200000000000000b8800000000000000002e000000000000000000b78000000000000000000016e000000000000000005b400000000000000000000b6000000000000000002d616a00000002d21680b385982ca000000000000002d0338000000000000007000000000001980000000000000030164,
0x40d00b705b062831218805a810016802e0c3861830a0230c2060c304000000060430017f0bf000000017d004001001600000002cc2f817b000000000000000000002f4000000000000000005905e42f00000000000000177000000000000000005d800000000000002ea00000000000000000ba000000000000000002e6000,
0x4000000062866c18807002200000000c303781b80da00000006683321980cb8308000000000000000000000000241821960ca865032600000000000000000000648322190000063c31c0000c68000000000000000000000000e810c0840c005f82f80d80bd05e02ec1740b90c602e0316000000000000000002081ac0d4069,
0x20c90390118000000000000000000000000000000000000000000000000000000000000000000e20450000000000000000000000000000000000000000000000000000000000000000006400000000000000000000000000000000000000000000000000000000000000000003018e0c6]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42d84be0ce00005841a20b592f833800016006842d24be0ce000057c1a00c1977c336000101867c3045df0cd800027619e0c0977c33600003586742f65df0cd800097c19c0bb92e82c827409d12f42f00060590a982b44bf05895e80440380be0b602c65ac0c201a83004b30b292d42cc4b70b392e42d04c10b50000bbe19b,
0x42f44be0ce00005ba1af0bc92f833800016d86b81624be0ce00005b21ad0bb12f833800016b06b02ea4be0ce00005a81ab0ba12f833800016906a82e64be0ce00005a01a90b912f833800016706a02e24be0ce00005981a70b812f833800016506982de4be0ce00005901a50b712f833800016306902da4be0ce00005881a3,
0x45841a2035867457c1a02ef866c5ba1af00016b43f21b10078e2002006c00084b800006700b04d431e1330c684c431844f04a84e407e13701695e804406901611b03382c00d081ac33a13b0cf0af83405df0cd8b7435e0002d687dc3600460fe84b03f612b0fc84a83ee12910082d03fe0b32bd008840619f00016b48d819c,
0x400013300904c40de12f0218e3c01a06c000819c02c1350c8913c12e13901f84dc05a57a01101a405846c0ce07dc3601f90d884ec33c2c60d201ac33a2be0d0177c3362dd0d78000b5a1fb0d90000262011097810c71600c03600040ce01609a864026618e227825827203f09b80b4af402203480b08d819c0fb86c027619e,
0x43365ad0d980004001b20bf96b43660000e786c42fc5ad0d9800020e1b00be96b436600001c867000013500a04cc18613103784bc08639700701b000206700b113c1301fc02307ec3641f90d887dc36006901611b03381ff05984dc05a20105a04e407e57a01104ec33c2ce0d401ac33a2be0d0080c33e2dd0d78000b5a1b3,
0x45901a51630690000139082072436a00401a80f006e14521b846c84010a01d802c5220841c5803054c0191d0005c0d800801c8670bbe19b10006c85b21ad16106880001390e386d000410305d84041700ff05b83f43141070d816b436600001d041038a19f02307fc1801fd0ca87ec3281f90c987dc3241380cb080c33e5df,
0x40101c70da041c3600390ce16b43661cf0d8977c3362000d90b583582d20d50b403522ce0d4000027257b0d300081fe0dc07e83686c214a1af829806800401b852020606b08082e8850110213043884810b01d802c52a0851c7803452e0861c882ac5320ed1c985800d800808386c007219c2d686ccbbe19b10006c85941a6,
0x418213706201b00101c70da15ec34c1cf0d896b43665df0cd88003640000ff04e43981aa001040409c0ff07183f41c236d0300da42a436705400d0008037053840c17a43408c90c022e42e08a10b01261ca00e872436a1c50cf873430c1050c280ec01629d0448e5c01c29f0450e6415a2a10788e6c2c42a50180e7c05606c,
0x45b21ad16b06b059c1a8163069000057a0cc873427242d0dd001400601a0048664666076000001832c26b002033c372005001806801219819981d40000060ca09ac0080cd0dc001400601a004865c666074000001832426b002032c36e0090cc841832e1050ca841032610300006688101b600e872c0841c9020871417c104,
0x46b807b080000820607c07e81401fe04f1b285346e00621b7018406800401b829c4d402500380281a600320100c83260f81f683e432a0fa1f783ec32e0fd1f980c452a0851c7803453a0891cb803854a0301cf80ac54c0191d0005c55001f1d1006c20a01c01d802c0d800808386c007219c2ef866c4001b22d686cc5b61ae,
0x426e0c609a86682660c309881bc25e04309d867800000909c07f03ec1f80fd01b437000401a80f006e05e153006451a08201d802c7400171c382a40d800801c86705b21ad15f0680bbe19b10006c800043620e84e436e1310040100656073068001819e1b906686e01961b700282704e6057131843486a060212851c6d804e,
0x470e07e03586745b21ad15f068000006c09786f000013504684dc03013307804c41de12f0770e8404239603201a000206d0dc07ec24e1f909287dc2460670b087f424446702c918c24c461092117c0b02a50aa0a842a229f0a80a7429813b0cf0b6435a2ce0d401ac33a2000d9000085826a00490c085c43409c00d4376000,
0x433c0390ce16b43660000e690b001241d09c00d00741c000081a404206700a8e8011a38704081ac33a2d90d68af834000003604d437e00103480840ce0151d003d070e08003586745b21ad15f068000006c09986f8002069032819c02a3a207b0e1c0fe06b0ce8b6c35c2be0d000000d81310de80040d202103380547400f3,
0x44d602608386c000057a0e690b01a21b8001040c1ce10107003fc1be0fd06f0dbc2b03640a70a9c13229c02c11a416045e03201a00020670150e5c03013600004d437e1330df04c437a12f0de01b43701fd04c07ec12e1f904b07dc12a44e08f8a300bc036002041403826b013041c3602000d90b6435a2ce0d401ac33a13b,
0x40000d20680ccc376002081830820206e07f81b41fa06c08283140741c001a86ec2721b70e3847839211c0e2846886a09420e00d085e115218846087203521b809c4e605d12d00e44da13613784dc4ee0a213a80a40100400cc002432e06a0ca81a432606819f03506780d319d034866c0d119a03406460ca0cd801c396093,
0x400a09f00380288101b60cd801c646047194012467804b1a0035432618703586745ba1af15f068027619e00015e801013806589d034600009a805026601209b83ac262011097804072e00e1c7803471a15e1c5803071200f09d867859c1a816306905881a316106885801a100004e04c206d0e0001819e07606681d4196074,
0x4af426a00404e01961c200081a40420670150e8011c39700c04d80001350df84cc37c1310de84bc37806b0ce8b6435a2ce0d404ec33c00013504e04ea06c0e080040d206603380547480521c3814426c00009a86fc2661be09886f425e1bc03687004c012f1f803f03280090cc80cc32e10112d84b880a09e13c028c004005,
0x40183890078ca019633d02604ec33c2d90d68b383502c60d20b083442c00d0800000c00809c03340da1a305089d81ee00200284d800000502d04d402813300904c402212f00809843803a200d8e5c01c38f0068e2c01838900781b03822740d18cfc09a328024801c01413b0cf0b6c35c2ce0d40b183482c20d10b00342000,
0x40a42770478e940cc3a303281a00020670150e5c03013600004d437e1330df04c437a12f0de01b434634006b0cf80ee007005102036c19b0038b7435e2db0d701ac33a2ce0d404ec33c0002bd09a8010138066870c13a27407a800800a13600000140b413500a04cc02413100884bc0202610e00e8002e3970070e3c01a38b,
0x473e02b1cb803871e00d1c5803071200f03607044e409b13a027800400500284cc80803320100c87f40fe0cc002432e0670ca82d83260b519e0090674023067001819a1c3065870800e00a0cd801c01203b19986ec1a600309d86785ac1ac16706a058c1a416106885801a100015e84d40d009c068c00a003051801427a279,
0x438600401a818806e1421b881406ac07901d802c51e0ea1c4803c55001f1d1006c0d800801c8670bbe19b10006c85b61ae160068400013907e870800410303e840409c0fd02803fc09e36d0300dc00c436e03080d00080370aa841c3600390ce00000742a41538aa42084350e0800026e0f209a8050266012098804425e010,
0x454a0301cf80ac54c0191d0005c55001f1d1006c20a01c01d802c0d800809c068c4d602606886e0bbe19b10006c8b5a1b316d86b85b21ad16b06b000057a0e690b019400301a871000803503080dc28836f0278d600f403b0058a4410838b0060a980323a000b81b00100390ce177c3362000d90b6435a2c20d100002720ff,
0x45981a701c86705b61ae16c86b45ac1ac00015e839a42c065071800410307204041ba36b0a98d8c2961070d800005342a208203f01fc0370e280c8330009201826c32e06719d008c19c0060c9840832a100066813080c13c20204e467809d13b00d44e802721c018c86c03c0cd801c01203b19986ec1a6003139815c86a1c1,
0x41980060cc80c832e0ff067808c80609c19d84e0008005001871000e00a0cd801c01203b19986ec1a6003139815c86a1c115280c073e02b1530064740017154007c74401b01a001006e1c514d821c72a0ac151822c73a0ae082807007600b03600201fa1c207f870c2701a313580981a21b82ef866c4001b22d686cc5a81ab,
0x406800401b87141fe1c307e870820a01c154007c54608b14f822853608714b821807600b1d1006c73a0ae1cc82b472a0ac1c882ac0d800809c068c01203b19986ec1a21b8135809800e00a069800c20e1b001c8670b5a1b316d86b85a81ab16806a45981a71640694bbe19b10006c800057a0e690b03820090ca8624326188,
0x42661be09886f425e1bc146829484a092036870083a091131816c4c005a12d80e065604a1940124646047035867458c1a415f06804001b209d86780001cd01a80147d43f209c032c34a00208183882020db1b382a06be0a6217045884c10f13604d44c813200200140060a119f81346680cf19603341941c613b00d4870063,
0x41a600309d867859c1a816306905841a2160068457c1a010006c800057a0e680d41a00050d5823874202109b00000d000109a86fc2661be09886f425e1bc16c86b427619e035867400013813a81980d81a9003033c0900cd06480001a40d00650c8c34e00103480f871e01303380588ae03709b000089e03614a817c26a1bf,
0x427619e16706a058c1a416106885801a1000002427006d0d2800026e08809a8050266012098804425e0101cb803871e00d1c5803071200f03606a40ce01622780d851a0a520e82444b6038191869c1961a513a02802721ba20200cc7e60311f5814c3300090cb815832a0550c981507f405c0cd801c4d402521607046661bb,
0x40ca33c09d81a00022750d484d80001310de84cc37c12f0de04d437e06d0d28b6c35c06b0ce84ec33c0000690340012138067019838603714a817c8ac03e21282480d000113183b00ce02010006c858c1a403586740001cd01a81b026e38e0dc000026a0140998048262011097804026e0c61cb803871e00d1c5803071200f,
0x419c32b0dc004c71c1b813180a026c000195007826a1bf09986f82621bd09786f019c1c303686940ce01622780d851a1c409d86784001b215f06800000d20e680d41a000909c071403810400100ec28210306c84041b00ff03c03f41ae35405216b43661070d8000039a035146871009a33e09f032800c27704783340983a3,
0x43561c4004001400a1ab00180686661bb00380281a600313500948581c100015e839a03506806b800c0cd03b832c0960cf0120cfc14433d01489d806a27401390e00c643601e0aa003e2a600c8e880363a000b81b00101380e288003645df0cd8b6435a2db0d7000039a03506903400121c400303341980cb02500001a40d0,
0x400013704404d402813300904c402212f0080e5c01c38f0068e2c01838900784ec33c2ce0d40b183482c20d10b0034200013584e00da1c50098e3804013600001983521350df84cc37c1310de84bc3782c60d204ec33c00009c09d44c406c0e2010033000900484d032e06a0ca81a4326068199033833600700015e84d60d1,
0x45801a1000034839a0d000483381961ba0d38c880700cb02509680a232a02d8e1802a13600009883880660d484d437e1330df04c437a12f0de01b438a27405004e43744040198fcc0623eb029866001219702b06540aa19302a0fe80b819b0038ccc3760d3001834435626a01290b03822be0d004ec33c0002bd073400a1c6,
0x4bbe19b10006c80000d20e68340068009067071c1061360000e281541350df84cc37c1310de84bc3780660e181b434a13b0cf0b0834400006903400120ce12f04e038802f09b000071003d09a86fc2661be09886f425e1bc033070c0da1a509c86dc86e02720e00d04ea02912e80e84b403919e012c64802e191811c27619e,
0x400e00a069800c20e1b001c8670b5a1b310006c85ac1ac16e86bc0d619d163069027619e00015e839a1ba001040c18410103703fc0da0fd036041418a1070d800003881c60e4002439403b0d3817806c004146820807600b1c382a40d800809c07104be09a20e00d064c07212d00e4198006191869c1961ba01c867057c1a0,
0x454805915584b48cc0af23680b00d0001033808073e08c1c7804c26c00009a86fc2661be09886f425e1bc03686942721b70e5824086e02721a825083803413a80a44e605d13180a04b403919e00906740231950078646048067071c010005002871800601a01a86b86661bb06886ac4d40250e4844c38e1120e284448581c1,
0x42b8451090019838628f0a184e43840d1022833c08835603c80e833e0fc001041417c10305d84041700ff05b834c0061cd0dd0b003422000d9041c3605ad0d98000af40090e286b803a1cb04807242121c7084071420e1cf0d8800039841d0d380082060e908083a01fe0e607e83946e615b1b6055806c00408280700761a7,
0x42661be09886f425e1bc03686942721b408282fc2060bc08082e41a60030e686e85801a108386c0b5a1b309d867800057a004871c36e15d22984840cc1c314885181a207106781c06b007a07f00081fa06c069800c39a1ba0e286b82020b908182f020a0bf09c86d05841a210006c820e1b02d686cc00057a004871c07619f,
0x40741b4017897407438801e8c9005c0660e1832800c0d1022833c0880cd063834c0061cd0dd04d80001310de84cc37c12f0de04d437e06d0d284e436a1050208b003425ad0d984ec33c0002bd00243920fd0cf80bc4ba03a1c400f464802e033070c194006068811419e044066831c1f800207f862c07619f09b000026a1bf,
0x42721b5082810420606b069800c39a1ba0e386dc58c1a403586744001b208386c027619e2d686cc00057a004872434e00401b850006a0a414600d889c016033070c1a207106781c06aa07807f00082020ba069800c83a1a70e686e820606b09c86d420a04107e867c07219c10006c857c1a008386c0b5a1b300015e80121c9,
0x40522630140cf004832a00f04140841ca00e871435c1c70db87343741c90d381a41602c60d201ac33a2d90d6873c3625ad0d98000af4009234833c33e01313180a071c03e19500780d0001067070c0ce15f22b80dc52a14906883206b807b08000081fe06d01d06d01fa19f09b000026a1bf09986f82621bd09786f00da1a5,
0x408a26b0d5840419006800083403860d300184140841ca00e871435c1c70db872434e13600004c437a1330df04bc3781350df81b434a1390d687343742000d916b43662ce0d4041c36006b0ce84ec33c1cf0d88000af400906701983361aa0ff8300bbe19b00007302721ad010019800238f00981b418813606087fc250275,
0x439e1b100015e801219b00303340e40cb017034435632704d0c9407426a00c097810625c0178e5805438a0550e2007a0660cd834c00613600004c437a1330df04bc3781350df81b434a1390d687343742ce0d40b083442c00d084ec33c0002bd002419c1aa0a78a700b003a05e8d900f845e032040800439700c03fc0e20fd,
0x48cc0af22b00f80d0001033808006e1591cf823071e01315382644e605d13180a08d219f07f81c01fa04419d008c65401e06706a826c00009a86fc2661be09886f425e1bc036869420a04221b047484a10c0e500743921a70e386dc38a1ae09c86b439a1ba08386c007219c10006c85ac1ac16306900d619d09d8678b5a1b3,
0x40ce19f00a8e1c0a20660d484d800025b01c09d013e1350df84cc37c1310de84bc3780040dc81b438a3eb02989a834619800483440e6197033865416c19305a8cf004832a00f0c8c090007005066c00e1390d687343740090cd8af834013b0cf0000af40cf0ce01f42040021b6855c20206e01d001006a05f1520164528037,
0x40ce19f16e86bc0d619d00015e826e0d00ce00243320310cb815832a0550c981507e405b1fd017000800500180686561b819986ec1a21ab13500604c401309b000026a081099820026207f09781f872c02a1c7008070c01500380281a60030cd801c2721ad0e686e801219b067867027619e16706a058c1a415f068000057a,
0x433a1390d687343740002bd06700001350df84cc37c1310de84bc37806d0e284dc33826a0d184ec33c00009c15e81a019b004866408019703506540d2193034066c00e0090cd8000af40d10ce814874a06613c04fc0d000100200140da1c500180684d41a319986ec00e00a069800c8101b60cd801c2721ad0e686e801219b,
0x800027619e09886802661a109b867427219f097867026a1a2000066c37e06d0cd800026a1a20df01b4336000099868437a06d0cd80002621a00de01b433600009786703801390cf8980338000036866c2600060cd80004c019c0d315e833800009c867c05a57a0ce000026e19d05915e8338000003066c3360d1]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 18) (rowVec 5 19) (by decide) (by decide)
    (rowVec 4 13) (rowVec 4 0) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 6) (rowVec 6 7) (by decide) (by decide)
    (rowVec 5 19) (rowVec 5 0) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 0) (rowVec 7 1) (by decide) (by decide)
    (rowVec 6 7) (rowVec 6 0) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [1, 6], Gate.mk GateOp.or [3, 4], Gate.mk GateOp.or [2, 5], Gate.mk GateOp.and [7, 9], Gate.mk GateOp.and [8, 10], Gate.mk GateOp.or [0, 11], Gate.mk GateOp.not [12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97012__k7

theorem PEqualNP.Outside.V_meta_97012__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6735947308571708937784643622229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6735947308571708937784643622229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97012__k7.upper, PEqualNP.Outside.V_meta_97012__k7.lower_0⟩
