import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97620__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282366919314577415966517458754338816 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18446683088395223040 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4289364096 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (64136 : ℕ).testBit (tableIndex x)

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
0x400000000000000000a3051028407200000000000000000000000000000000000014000004f800000009e0000000000000000027400000000000000000000000000000068000000000000000000000000000230114138067000026c134044000000000000000000c000009904c019808606500a80bc00200f00a0008008006,
0x40da06c019000000000000002ac000000000000000000005501ac00000000000000000000000138000000000000000000000000000000000000000152000000000015000002680c40d4069000000000000000001300000000000000000000000012c0000000538128092048023800000000000000000000a60528290000000,
0x415e01003801bc000000000000000001c0000000000008000000000000000f0000000000000001c00000005700600660260128090046000056800000000000000000000000000000000000056000000000000000000000000000000000000000000004400000000000000000000000000000000000000006e0000000000000,
0x400000003a00000000000000000000000000000000000000000000000000000000000000059800000002700000000e600000000000000720000028000000000000016400000001c4000000000000000000000002c40000000000000000000000000009e0000000000000000000000000000000000000120000000000160000,
0x40000be00000000000000000000000000000000017a00000000000000bc00002ec000000000000000000003b02e80000000000000000075000000000000000000000000b905c02dc00000005b0000000050000000000000000000000000b505a0000000000000000000000000000000000000000000000000000000002c000,
0x4000000065800000000000000000000000000000000000000000019407803b832400000000003200000000000000000000063800000000000000000000c600003141880c3061000000000000000000000000000000000000000000000000000000000000c1060000000000000000000000000000000000000000000017e000,
0x40000280000000000000000000000000000000001ac0d506a034c00000000000000000000000000000000000000000000000003481a2000000034019e0000000000000000000000000000000001e800000000000000000ce000033400000000000000000cc00000000000000000000000000000000000000000000000f2000,
0x400000000000001be00000001f00000000000378000000000000000007b000000000000000000000000510000000000000000000000000006e80000000000000000000000000037000000000000001b6000000000000001300000001b40d9000000000003b0000000000000000036000000001d000000000000000000000d7,
0x40000000000000000000000000006800000000000000e300d038800000000000000780000000148000000000000000000000000001c2000000000000000000000000000000000000000000000000000000000c800000000000000001c00000000000000000000000000000000001f400000000000000000000000000000017,
0x4000000000000000000000000000000ef000000000000000000001dc0ed000000000000007603ac00000000003a80000000000000000000000000000000000000001d2000000000000000000000000000e803f80000000000000000000000000000000000000000a400000007380001cc00007280f40000e400000000fc053,
0x41f600007d000010002a000000000000007c8158000000000000000000000003e00aa000000000000005407b80001ec00000003d41e800000000000000000000000000000079800000000000003c80000000000000000000000000000000000000001e2000000000000000000003c006a00000000000000000000000000000,
0x400010801600000000000000000000000000000000000000000000000000418000000107000000020c000082800020802b000000000000008184080000000000404000000000000020000000003fc00000000000000000fe041000000000000000000000fd0000000000000000000000000000003f00000000000204000000,
0x4000000000000011000d0000000000087000000006c000000000003601d000000000000004300300b000000000000000000000214016057000000000001f086000010801101f000000010b000000000010a0000000000000000000000000000000000000000848000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000040000000000002d01080000000000000000000000000000000000000000001180000000000000114000000007e00000000000400590000000000000045803822600000004480000000888000000000088043c0000000000000114000087000000000000000000000000448434000000,
0x40000000000000000129000000000000000004a0000000000000024e0000000000000126000000000012500000000000000920000000000000048c0000000000488242000000048023e11e000000023a11c000000023608d08d0464230117000000000000000000000b605a08b000000011500000000000000000000000000,
0x400003803101840c005f049024412008f09e84f027605e02e8000000000000000000013a09c8000000000000000000000002e04e008408e001800000013701b84d826a134000000026613209884c000000009780b8024041000000025c12d00004b000000000004ac0000000000000000000000000000012a0000000000000,
0x4000094000000000000000000000000000000000000000000000000000000000000000000a88540000000000053c00014e049818c0000000a6853029614a000000000000000005240000000000000000000000000000a1480a3851828a144000000000000000000002861420a0800028013f00004f80000000000000000000,
0x825c12c0000000000000000000000000000000000000000000000000000000000000000009503200000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x423a4be0a9000058615808d92f82a4000160855c1184be0a9000057e15609a977c2a200010185542685df0a88000276154099977c2a2000035854c2585df0a8800097c15208c12e822e25a00c92f42320060968a301ec4bf04615e806c0380970af82165ac09b01a82644b308d12d42384b708f12e423e4c10908000bbe151,
0x427615416b05845821572ef85440005ad0fb85482564be0a900005b816309512f82a400016d05882524be0a900005ac16109412f82a4000169858024e4be0a900005a015f09312f82a4000167857824a4be0a9000059815d09212f82a400016585702464be0a9000059215b09112f82a400016385682404be0a90000588159,
0x43f616500004c404612f0310e1803c06c000819c03e06904284d428213309f91841bc45206b84e408213700115e806c1f70a904ec2a82bf0ab01ac2a62d00af8b0c2b05df0a88000b5a1f90b2007870e022036000425c00003380b00d208409a850026613e09884f48ce0df228035827204109b8008af403615f85580d6153,
0x43f80640fd85943f21640fb85483fe08d09b800840213709c8104af403609d855057e156035854c59e15e162056440615500016b42cc0000998090262092097818870c01e03600040d2087033806826a14222b03688aa0d809c810426e0022bd00d83ee1520fc859027615415f85580d615316385685881592ef85440005ad,
0x406a16800a072c1aa1c906a071c1a61c5069073c2ca0000e610e82aa0640ff851c3fa1460fd85143f21440fb850c2701481018554bbe1512d685980002000b384c4b5a166000073c2ca1302d685980001070b204bcb5a16600000e42a400009a809426614d098824825e0621c300780d800103482280ce01a22f03748aa0d9,
0x45560b514f82c85360b114982bc0761501d284587321131ca844471a08614602b40d80042d6859820e16401c85485b8163168057c59815d1620564bbe151100059c00038709c85a406e1cc00a041001c1cb06207241861c7061071418210302484040900ff02383f408c41c07a0d501e65ad0b3073c2ca1070b2000051a03a,
0x418a42206490d01a21070b200e42a400012d8a304c229314f89cc54a27915587342d400e081853020214b07f85281fa14908385900001c40e3072039410401d85a021403a01b8dc81585ad0b300004f22ab0e684142aa037082003839815508181b020206a07f81a41fa06821d84246ce1041b183fc6b60f901b000c06a168,
0x4026035015834412a0cf031833412636d0108d58094007020034c02257b001098001e38c00e0a900304660160b042ae2000b380e42a42d60b08b102b200009b896c0ce1cc08200e81fa15500703f40420ff018840c0981010180db00563660150d6805203400180ec2d01050aa80dc1ea1cb03b07241901c7067871419c41c,
0x43320b80cb82dc32a0b61f5038400800500180ec32605b19181084b4032003810033602d2bd800826c000099809026202309a809425e02209c85a42761540000e1c0100cb0b5804c19a09b06581980000d2067034065016800e897006638902b001000a45001c802405000301d8a380a83280330c9005e32302100d80060ca,
0x41a60112bd800839a16a12d00c851a02722780f44c000f1c6007052401222a006853c016230007c4e40151cf008054801823300b04f004f09b0000266024098808c26a02509780882721691d201645540512360168586158100059c07215216e058c27615416b05845a015f162056457e1560000e1c0ce10401d03fc2d802e,
0x458815915f8558000387033841007416e07d108c0ec036001872802803501487242781c709d871427435b01800e42a41cf0b296b42cc00014987300741010b6801400a05200180ec64c043191819419801306585ac01202819405a04be01b1c5815c8a403a148015406c00301a80a81a209606782506ce0311ac012c00e040,
0x43920900e3823c38a08e081003820216d07f85b01fa1550e685a84b4032146809c89e03d130003c71801c14900488a801a14f00588c001f139005473c02015200608cc02c13c013c26c000099809026202309a809425e02209c85a474805915501448d805a0e78594b5a16608385905b8163100059c27615416b05845a015f,
0x403844f01e819800206d0a7096806413600004e42d206900804d404a13301204c404612f011073c2ca5ad0b308002ce2dc0b18b582c22d00af8b102b22bf0ab01ac2a613b0aa00003fc3870b6003820604908081201fe04707e81186a805301d05b851a02722780f420e16415f85584001670000e1c0ce1040aa8050396091,
0x40b045400d0e3003803a01b87300281c502f071c0be1c9030072c0c213b0aa08002ce2d60b08b402be2c40ac96b42cc1cf0b28000270105033858c0281cb03087240c01c702f87140bc1040aa87342d42aa02889e009e2a400c09c802a29e00b0a480242600078a3404e46c02d0e900b24660160e7804046000f915003438c,
0x451a0271cb803471e00c1c5802c71200a227820c0d0001033858c0740370e600503960610e4818038e05f0e281782720040368078276154100059c59e15e1638568586158160855c57e156035854cb5a1660e78594bbe1510000e1820a16a007898414e1360000d6c10012f03984c40e429200904d40de1330370e78040398,
0x46c61001ad820053c01614d01e8524012230007c8b810f22a00680cc001034820c89c027146014c0da01e1aa85b820a16a0838590400167168057c59815d16205640d615315f855800038601d85bc01c10302484040900ff02383f408c1070b200002083550b7005c4b40a609b00006a805309a8024266008098801c25e006,
0x44d226d0690ca00121720b4033c0ce0d104e8cb40fc33307500001a426419409a800a171002800c0680050198cec07032401783280260cd0b700240500d1022833c08800013089b44e600606909704bc3290b800140060ec002814866a09e193010c00026d00309780100cd0b7003820606c08081a81fe06907e81a06ce106,
0x484c0ca100059c59215b000019c26e1cd01b89942e803a14803e08a6057210031c71401b100059c586158000019c26e1cd01b897c2e402e0ca81d03320750cb82ec3260ba1f781f47e00e61fa839c00800500485c800603c19485c000026113489b44e600606906684b826412f05cc2d00d104f833c1383350770cc41d2000,
0x420e16416b0584400167168057c58815900004100ce0350b900e48a205614703dc71001d20f03184b817313285d04be172130003c71801c13401c072810e1360098730058139005473c020069804433602d2bd8008400167160855c5ac161168057c59815d162056400006709b801839a0370ba83708b210c14b03f072004e,
0x40a80d104a833c0c60cd0498d580942600078e3003827200a8e780400d300895ec0041cd0ba801c03225b00b80d80060350b900ec2de3870aa8b042ae2000b380e42a42d60b08b102b2000033841026e0fd0ba00381fa02107f80c420604c08080c06d802b1b300a86b402914900488a801a14f00588c001f15200608cc02c,
0x473c020230007c73005822a006871801c16785784001670e7859459615c1618560b5a166083859007215209d85505ac161168057c58815900004e00ce17700a072c1221c9048071c11e1c5047073c2ca5ad0b300000741cc08185d8066004002897403a00301a0e240ac33b01c0c9005e00901411400720ca0098ca02d028e,
0x43920cc22d01408a403a19405a085c10514c03f4520055068825819e0940e3817438a05c1b380c46c004d1ac012c1fc00e08185d81fa17408085b439a1750cd80b41a6011003806406c00313900544d8026130003caf600212d805c07616f09b000070e15509781cc53c01609881c852401209a81bc26606e01a85c820a163,
0x410829101d114c10a29506d915c10e29d03d917c1141070b20b3c2bc2000b38b1c2b42c30ac0b042ae2bf0ab00000d20370aa80b832e0bc0ca81d03320bd1fb83a07de07d1fd83ac00800513581c40060341cb844832605b19d80e08bc07b065004c53810206685b88580cb13382c04be01b0e5005072610d1c5815c012028,
0x403a00700c896c02e38700804d80001330040e3c0181350048e5c01a12f0030e240141310038e2c016068000819c2ee139002177c2a22000b381ac2a62c30ac0b042ae2cf0af0b1c2b413b0aa0afc2ac00003609cc196163007040c15410105403fc0960fd0250d9420235d07d8d640aa35702a04142d43870080a3c072451,
0x420a16a2bd800826c000099802071e00c09a802472e00d097801871200a098801c71600b01a000c07616f1c3804006e15503400040ce17709c80104001671620564bbe151035854c07215215f8558586158160855c59e15e163856827615400001b01fa00306785b400a00301a00140660090710cec0703240178c8c08425d,
0x40181350048e5c01a12f0030e240141310038e2c01639e01f919c0302a501580d000603b0b78e1c0200370aa81a00020670bb84e400836d010977c2a22000b381ac2a60390a90afc2ac2d60b08b0c2b02c10ab8b3c2bc2c70ad04ec2a800003603f40100030b9004852607f22a00d48460771c6803c4c203c0e6018c652044,
0x401038f00604d401239700684bc00c38900504c400e38b00581a00020670bb84e40085df0a888002ce06b0a98b0c2b02c10ab8b3c2bc2c70ad04ec2a82c90ad80000d80ca00285b405c19909c865c2700d0009833c2da195060064c17e0cd05010081de33a01a034c02219b01695ec0040cb0b189c802a13600004cc01038f,
0x401639e01f919c0302a501580d000603b0b78e1c0200370aa81a00020670bb84e400836d010977c2a22000b381ac2a60390a90afc2ac2d60b08b0c2b02c10ab8b3c2bc2c70ad04ec2a800003603f4010171009834408a0cd021833c0ce3280b88c9c0a432d03f097c0362650270e4411026b038834c02257b00104d8000133,
0x471200a098801c71600b01a000c07616f1c3804006e15503400040ce17709c80105b416216b05844001672ef85440d615301c854857e1561618560582157167857858e15a09d855000006c07e85c800a0030b9001c03225b00b80142da0cb0b189c802a13600004cc01038f00604d401239700684bc00c38900504c400e38b,
0x40d000103385dc2720042ef8544400167035854c586158160855c59e15e163856827615400001b04c20090b8804c19a0a3068828819e0a119f83c86760f000405c419616313b02cc4e40151d1045073c03f23583808ce018154842054a02b1b882ac6da0210698044af600209b00002660081c7803026a0091cb803425e006,
0x406800301d85bc70e01001b85540d000103385dc2720041ad80c0bbe151100059c0d615301c854857e1561620564586158160855c59e15e1638568276154168057c00006c080832c2e8168068826819e09919480a064c0e312f806c1a60112bd800826c000099802071e00c09a802472e00d097801871200a098801c71600b,
0x42ae2cf0af0b1c2b413b0aa00000d81010ba80b832a0be0cc81d432e0b91fe03b47e00e4001001400a0330c9816c64802f12e807400e01912d805c33602d2bd80084d80261cc00f88c201614f80a86ce06b00485c44c000f09b00002660081c7803026a0091cb803425e0061c480282620071c5802c71803522a8048526029,
0x404c2600078e6007c38c01a918402c4550090a7c0542930148d9c0d635b018097c03600700c896c02e0d300895ec00413600004cc01038f00604d401239700684bc00c38900504c400e38b00580d000603b0b78e1c0200370aa81a00020670bb84e40082d00af8b102b22000b3977c2a206b0a980e42a42bf0ab0b0c2b02c1,
0x402a13600004cc01038f00604d401239700684bc00c38900504c400e38b00580d000603b0b78e1c0200370aa81a00020670bb84e40082000b38b582c25df0a881ac2a60390a90afc2ac2c30ac0b042ae2cf0af0b1c2b413b0aa00000d81cd13905b80260d1022833c08832801e000800a0050b6832c2e80cd0b700242e226c,
0x41a60110cd80b4af600209b00002660081c7803026a0091cb803425e0061c480282620071c5802c06800301d85bc70e01001b85540d000103385dc272004100059c5a015f16605745881592ef85440d615301c854857e1561618560582157167857858e15a09d855059215b00001b020616100c0a9420e46601f90d41a039f,
0x42a62bf0ab041c2c82d30b000e42a42cb0ae16b42cc1cf0b28b402be2c30ac0b042ae2cf0af0b1c2b413b0aa00000d82610ad805853e10323000f885e0cd1cc80984da17313905b84d0070130003c7281101c600d48ba07a22a80485360fe14980a43981761b182a46b604c12e80744be01b132813872208800380644b6017,
0x401a12f0030e240141310038e2c01639801f118402c29f0150d9c0620050b6832c2c62720b707300281c502e071c0ba1c903c10a4102299028116c112360026872c0f243104100d000603b0b780dc2aa2a103e118c11636803683f801c1050b50e1c020068000819c2ee13900204042ea0fd0b9040c2c25df0a888002ce06b,
0x401838b0058e2401438700801a00020670bb84e40082000b38b102b21cf0b296b42cc1070b200e42a413b0aa0b4c2c02cf0af0b2c2b82c70ad0b0c2b02c10ab8afc2ac06b0a9977c2a200003605740780020028ca42e00090b8897403a25f00d801c03225b00b834c02257b00109b004c13600004cc01038f00604d4012397,
0x42ba0001c6854803c2bf0ab01b02ba0001c3054402429303f915006a42303b8e3401e2610ad87300281cb03c87240f043104110a41021c702e87140b83680368d8009a0fe007040c2c21010ba83f42e403400180dc2aa1360000a840f81350048a640a013300404c400e12f00300ec2de1050b5118c116397006916c11238f,
0x40643860a884d82b600012d055411a1fe0ad0000af615400004ec2a81330ab84e42b21350ac04bc2aa1310ab000026c15b0b60e182a20000ff05682d23860a880002721590128e182a200009a85600483860a880002661570118e182a200009885580443860a8800025e15508a8b682c406c0ae80007461530430b102b206c,
0x467e153002801c2a60090ab000c2a8000002054407625a0aa8c8c2a200000185500260d104c033c12e0cd032832c2a80d30ac00006461510b58e182a20090ab000019615400895ec2a8000069856008057b0aa000000e15305a0e8c2a61360ad80004ee1520570e342a41360ad80004c21570a781b02ba1360ad8000012156,
0x216806985601a21540678544652152000054c14a33f0a980001a21540520cfc2a600006785441ca2610ab80102a200019485481e22770a900102a2000]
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
    (rowVec 5 5) (rowVec 5 7) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 34) (rowVec 6 35) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 7) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 24) (rowVec 7 25) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 14) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 2], Gate.mk GateOp.and [1, 2], Gate.mk GateOp.and [3, 4], Gate.mk GateOp.or [5, 8], Gate.mk GateOp.and [6, 10], Gate.mk GateOp.and [7, 9], Gate.mk GateOp.or [11, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97620__k7

theorem PEqualNP.Outside.V_meta_97620__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919314577415966517458754338816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919314577415966517458754338816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97620__k7.upper, PEqualNP.Outside.V_meta_97620__k7.lower_0⟩
