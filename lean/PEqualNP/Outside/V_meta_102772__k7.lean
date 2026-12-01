import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_102772__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282366682321879891219033630691600384 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18446443834019737312 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4272618664 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (60104 : ℕ).testBit (tableIndex x)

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
0x40000000000000000000000000000000000000000000000000000000000000000014600005100000000a10000000000000000000000000000002800d409f01d800000006900000000000000000000000000034027813a0670000000000066000000000000000000bc000000000027008a06500380b80020050060010004006,
0x409a0ab019000000000000002a80000000000000000000000000000000000000000000a90260000062000000000000000000000000000000000000150000000000014e00001f00c009604a000000000000000000f4000000000000000000000000f00000a60528124090047023000000000000000000000a40000000000000,
0x416600803601ac000000000000000001f0590000000013000000000000000f02c400000000000480000000580044066028013809804a00005780000000000000000000000000000000000005700000000000000000000000000000000000005680000000000000000000000000000000000000000000000ac0000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000005c000016e01600000000de000000000000006e00000540000000000000000000000000000000000000000000b600002d401200000000000da00000000000680000000000000000000000000000000000000280000000000168000,
0x40000c500000000000000000000000000000031000000006180000000c20000304000000000000000000003883000000000000000000070000000000000000000000000bf05f02f400000005e000017604e0000000000000000000000000005d000000000000000000000000000000000000000000000000000002e4000000,
0x41a400006880000000000000000000000000000000000000000001a007506781d019c0cd000033000000000000000000000658000000000000000000007300001c81940c90640000000000000000000000000000000000000000000000000000000018e000000000000000000000000000000000000000000000000018c000,
0x4000029070037c000000000000000000000000001bc0dd06e036c0000000000000000000000000000000000000000000000000000000077000000000000000000000000000000000000000000036800000000000001b207600003601ae00000000000000d60000000000000000000000000000000000000d502783501a6000,
0x40000f300000001e400000001e000000000003c40000000000000000000000000000000000000000000f000500001de00000000001dc0000768000000000000000000000000003b000000000000001d600000000001d400d00003a41d00e700000000000400730394000000000039000000001f838c1c400000000000000e1,
0x40000000000000000000000000006a00000000000000fa00b83e400000000000000a200007c01400000f7000000000000000000001ec0000000000000000000000000000000000000000000000000000079000000000000000000000000000000000000000000000000000000003d4000000000000000000000000001e800e,
0x40000000000000000000000000000010400000000000000000000206102000000000000008084000000000000000000000000000000000000000000fa000000000000000000003fc06c00000000000000fe03e00000000000000000000000000000000000000000a800000007e800000000007e03ec00000000000000f607a,
0x421e00002a800021c03708680000000000860150000000000042c00000000004280a600000000000fe0520848000210000000041c0fc0000000000000000000000000000008300000000000000000000000000000000000000000000000000000000000000000000020a000000000000000000000000000000000000000000,
0x4232000000000000000000000000000000000000000000000000000000008c0000000117000000022c0000420000106038000000000000008a84500000000000000000000000000000000000000002260000000000000082000020405600000000000001120000000000000000000000000000004440000000000200220000,
0x4000000000000011401b000000000008900000000b0000000000003401d000047c00000004400640ae000000000023c000000021c030056000000000002008e800010c00f020800000011c000000000008500000000000000000000000000000000000000008d8000000000000000000000000000000000000000000234000,
0x40000000000000000000000000000000009200002460000000000000000000000000000000000000000000000000244000000000000008d0000000086000000000004602c0000000000000046007024200000000000000000000000000000000000011600000000e4000000000008804200000000000000000210480000000,
0x4000000000000026c000000000000000009a800000000000004d0000000000000000000000000000001330000000000000099000000000000004c400000000004c025e00000004b825a12c000000025612a000000025208f094049c24c08e000000000000000000000b4059000000000012500000000000000000000000000,
0x400002d030017c0bc05d04c025c12c09504a024c1240910480000000000000000000000000000000001480a3800000000002e0518088145001800000014401d050c284141000000028013f09f04f400000009e009001605b000000027613a00004e400000000004e00000000000000000000000000026e0000000000000000,
0x4000062000000000000000000000000000000000000000000000000000000000000000000ae0000000000000056c00015a04c81840001590ac055c2ac15500000000000000000550000000000000000000000000000201530a905442a014f0000000000000000000029c14d0a6000029614a00005240000000000000000000,
0x81901360000000000000000000000000000000000000000000000000000000000000000006304d00000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42564be0ae800058616309492f82ba000160858811c4be0ae800057e1610a1177c2b800010185802825df0ae000027615f0a0177c2b800003585782725df0ae000097c15d09312e824a25a00b12f424e00609d0a302104bf04715e807203809d8af82385ac0a181a827e4b309412d42544b709612e425a4c10978000bbe15c,
0x4af403915f85840d615e09d857c5941671608588bbe15c00016b43ee15d09c12f82ba00016e05b426e4be0ae80005b416c09b12f82ba00016b85ac26a4be0ae80005a616a09a12f82ba00016805a42664be0ae800059e16809912f82ba000165059c2624be0ae800059216609812f82ba000163859425c4be0ae8000588164,
0x45881642ef85700005ad0fd85bc00013101284bc0c038600f81b000606701101a410e1350a604cc29446107891481c613902184dc00457a01c87dc2ba13b0af8afc2c206b0af0b402d22c30b1977c2b80002d687e42dc01f1c380900d800309700000ce021034821826a14b099852426214822d83b48a00e009c810c26e002,
0x40ce01922f03c08aa0e70fe01903f616f0fc85b83ee15d0ff851026e00210085142720432bd00e427615f15f85840d615e16785a058816410185800005ad0b80000266026098826025e0601c3007c0d800303482240ce01909a85348ac0ea22a839827204309b8008af40390fb85743f216e09d857c57e161035857858e165,
0x42de1070b7000051a03a01a85c800c1cb06e87241b81c706d87141b41cf0b7800039843a0b001903fe1520fe85443f61500fc853c3ee14e09c054c4061602ef8570b5a17000008002e213e2d685c00001cf0b784f4b5a170000041c2dc13c2d685c00000390ae800026a0270998564262098097818070c01f036000c0d208b,
0x46b605401b000406a17215582ec53e0b714c82d45260b301d856c74a08d1cc823072608a1c682205180af036003cb5a17008385b807215d16e05b45a0169165059c5881642ef85704001710000e1c272173016073000c104002072c0e21c9064871c1901c5063840c09010102383fc08c0fd022907020c35403e96b42e01cf,
0x438a0d120e01c885c0d8211033c8500d408385b807215d000096c518261149899c53226d14f89e45561cd0bb001020615708085581fe15507e855020e16e00007103941c80e3041007617508d80e805837205716b42e000013c8aac39a1050ba00b02080040e6058020604c080812c1fe04a07e81248760841b3820c6c2081,
0x406c001065002c06a02a068826819e09906681846c20301ab00ec00e05a0698028af6002130001c71801c14c00248b4021160858840017101c8574594167162059000013712d819c39810401d03f42e800407f80c41fa03008180f420202f1b300dc6c002a1ad00d806800101d85d420a17401b841c38e0d60e481cc3960d3,
0x41fe179016866417c19705e86541783ea07c001000a003028064c0b6323022096806400702d066c04657b00104d800013301304c404a13501384bc0481390b984ec2be0001c3802019617800583341380cb03300001a40ce0680ca02ee01d12e00d071205500200148a003e00480a4006050147014865006619200b8646044,
0x401457b00107342ec25a0190a3405044f020098000e38c00e0a4801845400c89980103920100a6001245a01089b002a3980158a7801a46001109e009a13600004cc04c13101284d404e12f01204e42e63a402c0aa809e46c02c8b0c2c62000b880e42ba2dc0b684ec2be2d00b48b282ce2c40b20afc2c20001c3819c20803a,
0x42c82bf0b0800070e06708200e82f410e211833806c0010e5001806a0360e4824c38e0920e282446b602f01c857439e16f2d685c00002930e600e820217800280140f20030280c980ca32304d83300160cb0bc00240523280bb897c03c38b02b114807e29002980d800203501b83440c60cf0310d9c06235801e001c0b40d3,
0x412810200204042f00ff0bc83f42e81cd0bb096806428d014113c0802600038e3003829200611500322660040e48040298004916804226c00a8e6005629e006918004427802684d800013301304c404a13501384bc0481390b98e900b02aa02791b00b21cf0b796b42e01070b70b702da2000b884ec2be2d00b48b282ce2c4,
0x40da15a12d00c826c00009c85cc0d200e09a809c266026098809425e0240e785bcb5a17010005c45b816d16805a4594167162059057e161035857827615f00007f870e179002040c09010102383fc08c0fd0228d500a203a0bd0a3405044f020041c2dc2bf0b088002e20001c3819c208174003072c12e1c904b071c12a1c5,
0x438a05c0e3817439205e0e5817c27615f10005c45a0169165059c5881642d685c039e16f00004e020a0670bb001839605f0e4817838e05d0e281702081740e685d855404f13c013453c00d1360054530009133002052400c130001c51a0282360164748058230008873002b22d008472402022a006471801c22781000cc003,
0x402e44f04281a00060670bb00e80581cc003072c0be1c902f071c0ba1c502e04e401e06d00f84ec2be2000b88b3c2d02c70b28b0c2c62c10b10afc2c206b0af16b42e01cf0b7977c2b80001c304142f4007130829826c0001ad81fc26206e09781b052400c09a81ac26606a1cc00ac72402022a006471801c01d00b0398006,
0x4018460011116804245400c8198006069042913805028c02881b403e3550bd84142f41070b708002e22d00b48b282ce2c40b201ac2bc2bf0b0800070c03b0be0010206048080811c1fe04607e811420e16e00004106aa17b00809681481360000d500a213500a04cc02613100904bc02228d0140e5c03638f00d0e2c030389,
0x41a20a019681ec6660ff00003484c832813500142fc00500180d400a03419780e864802e065002c19a17b00480a41a2067067827400026113389b400c0d212e097865217d002800c20200503c8cd414232603280004da00612f002019a17b002040c09810102583fc0940fd0248d9c22c3610890d6c0fe29e0068a60012292,
0x426e1cd01b89942fe03f148042c8a6056210032c71401e10005c4586163000019c26e1cd01b897c2fa02d0ca81bc3320700cb83043260c01f781e87e00fc1fa83f400800500485fc0060fa19485f400026113389b400c0d20cd09704c825e0c005dc1a20a206781a466a10319781f000026713683486500090bf85dc19e068,
0x45a016910005c4594167162059000010403380d42fa03e228815451c1091c4007483c0ca12e06004ca17f12f85f44c00071c600704cc0081c900804d80151cc00ac1a600a0cd808caf600210005c458216216805a4594167162059000006709b801839a0370c083b08b211f14b044472003321303404001711648598000067,
0x41340cf04c83340c235601d898000e38c00e0998010392010034c01457b001073430200700b096c02003600080d42fa03b0be0e1c2e82c10b108002e20390ae8b282ce2c40b200000ce10409b83f42fe00407f80c41fa03008180f420202f1b300dc6c002a1ad00d852400c22a006453000922d008453c00d230008820e16e,
0x473002b1c900808a80191c600705ae16b16785a04001710e785bc5861632d685c020e16e01c857427615f16805a45941671620590000138033860c00c1cb04b872412c1c704a87141281cf0b796b42e000001d073020618201a001000a25d00e800c06a38902a8cbc074324017002405245001f03280163280bb8a380a40d1,
0x471605600480a43920d722900fc6501772170454520053068818c19e0620e3824038a08f1b380c46b003c07f001020618207e85fc2021780e68604336023069802800e01601b00044d801513300204c00072bd80084b601001d85f026c0001c385d053c00d09881b825e06c149003026a06b09981a806a17d08285d88c0022,
0x407e4530438a541d64570448a740ee45f045841c2dc2cf0b408002e22c70b28b0c2c62c10b10afc2c200003480dc2e802d0ca81bc32e0c60cc83107de07a20184107f610000200144e60b813581b40060351cf848872e1200c9816c65e03a23301e08bc077065002c54811914e045019a17b21a01d88580d512f8078394006,
0x402c25b0080e1c01c13600004cc02638f00d04d402839700d84bc02238900b84c402438b00c01a00060670c184e401e5df0ae08002e206b0af0b0c2c62c10b10b3c2d02c70b284ec2be2bf0b080000d826706585d8008103054840414e0ff01e03f40763650898d742203590298d5c0a41050bd0e1c01c28f01f114410c291,
0x44b601009b00002660131c7806826a0141cb806c25e0111c4805c2620121c5806006800101d85f070e00e01b85d00d0003033860c27200f10005c45a01692ef85700d615e01c857457e161161858c58216216785a058e16509d857c00006c07e802019a178002800c06a00501a00241f232f01d0c9005c323022097403a007,
0x42b82000b881ac2bc0390ae8afc2c22ca0b38b0c2c62c10b10b3c2d02c70b284ec2be2c90b300000d80fd00405fc05a1970a3865428c0ce0058664186193061034413e3f607f0cb806a0d3005066c0460002bd099c194008066000c2fa00d14f82088c004221781d473201513685ec39806108285e8af600212f807800e016,
0x400006c07e85e00160d1033833c0d03280bf0cb40f6004002800c2fa0cd0bc099406639102089ac0da00700b096c0200d300515ec0040cb0bb099801013600004cc02638f00d04d402839700d84bc02238900b84c402438b00c0e4807045b0048a6405403400080ec2f838700700dc2e8068001819c3061390078d840605df,
0x44cc0081d1049072403823583d48b6009154846853202a1b882b46c20300698028af600209b00002660131c7806826a0141cb806c25e0111c4805c2620121c5806006800101d85f070e00e01b85d00d0003033860c27200f16d05b059416710005c4bbe15c035857807215d15f8584586163160858859e168163859427615f,
0x403612f0088e2402e1310090e2c03003400080ec2f838700700dc2e8068001819c30613900788002e22ca0b3873c2de2d00b48b102c85ad0b8177c2b806b0af00e42ba2bf0b08b0c2c62c10b10b3c2d02c70b284ec2be2c90b30b5c2d600003604042d800b068828c19e069066827867e10519781f001017f06585d84ec0b9,
0x420616b00491680702990400e4c010429027099c30026c00a898000e1cc0030e6008438c02b872c0ec461006915401843508c0a7c06e29301b07241261c7049071412236c0560d9c15435b0178a940f0467091897403a25f00f0994066391020801c02c25b008034c01419b01195ec00413600004cc02638f00d04d4028397,
0x44be01e13280cc72204100380584b601006980283360232bd800826c000099804c71e01a09a805072e01b0978044712017098804871601801a000407617c1c3803806e174034000c0ce18309c803c40017116805a45941671620590bbe15c035857807215d15f8584586163160858859e168163859427615f164859800006c,
0x430613900784042d80fd0bc040c2d61cf0b788002e22c40b2177c2b806b0af0afc2c21070b70b4c2d40390ae96b42e02c30b18b042c42cf0b40b1c2ca13b0af80000d82600bb003453e082230010885e0751cc80544da18013300204c00071c900e071805722d80248aa00c14c80a85260360e606086c20a81ad80f44ba01d,
0x42d02c90b30b1c2ca2c30b18b042c42bf0b081ac2bc5df0ae00000d816a00307340e81c9039908821a29200611500ae38d00384d80001330098e3c03413500a0e5c03612f0088e2402e1310090e2c0301c5047871c1201cb06c90c422e03400080ec2f80370ba0a841e84630908da01560fe00204142f438700701a0006067,
0x401a29f01b8d9c0620fe002040c2d61010b603f42f003400080dc2e819b011834c01400700b099406625f00f097403a57b001096c02013600004d402813300984c402412f00880ec2f81050bd0e5c0363910208e3c03438b00c0e2402e38700701a00060670c184e401e2000b88b282ce2d00b4841c2dc0390ae84ec2be2cf,
0x42d40001c6858823c2c30b181b02d40001c5058423a2c10b101b02d40001c4057803e2bf0b081b02d40001c3057005a19506286640e019705f8ff02043f007d800800a00501a064c0b632401703280160cd0bd80240523280bb83440c60cf031073409c4280400a6001245a01c0e4c0102670c009802ec26c00a8e60084461,
0x42be1330b404e42d41350b484bc2cc1310b3800026c16c0bc8e182b80000ff05ac2e63860ae000027216a0138e182b800009a85a404c3860ae00002661680128e182b8000098859c0483860ae000025e1660468b702da06c0b5000074a1650460b402d206c0b500007321640450b282ce06c0b500007261630440b102c806c,
0x42bc00022905701c21fe0b589702b800022805981bc1fe0b589682be00022705941743a50b284d82d800013c859016c3990b204d82d8000136858c1683930b184d82d8000133858816438d0b104d82d8000130858416238a0b084d82d800012f05781603880af04d82d800012e05700643860ae04d82d800012d057c00013b,
0x453e16707788002e245b0b3800053215e07488002e24550af000052615c07288002e24520ae000052016607108002e24500b3000051c16506f88002e244e0b2800051816407b07f82d62790b200008da16307907f82d626d0b180008c216807707f82d62670b100008b616707407f82d62610b080008aa15e07207f82d625e,
0x42c20741308584398165000108c2c016901d000406e08421d058007215d01a858c55616800007302ca00408180f420202f07f80f01fa03b1ad043c6b210c1ab842820a1581470594520166149857020e16e000073007616903f00e82e435403e8a302c800001a858c1ee2000b891b42c600015585a01e62000b891842d0000,
0x409810102583fc0943670418d8410235b02a00d800203b0ba841c2dc29f0b38a642bc2930ae00e42ba0350b187242c01c70b4072c2c21c50b300001f81040b101c4838162000072c2c20d221485840001c90b00334846160000071c2d00cc21185800001c50b301c84b415f0e6059400041c0b101384ce1620e60594000429,
0x815052615c01b05786b415d000057c0920fc0b000006b415d00080d42c60390ae80ec2be00001b05782c41050af00001f81600ba87142cc1cb0b0871c2d01c90b004142bc00001d857c0fc03a0160d5014a28c0b216b42e01cc0b289682be0000828578008103]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 1) (rowVec 5 3) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 4) (rowVec 6 5) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 10) (rowVec 7 11) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 5) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [3, 4], Gate.mk GateOp.and [0, 7], Gate.mk GateOp.or [1, 2], Gate.mk GateOp.and [5, 7], Gate.mk GateOp.or [6, 8], Gate.mk GateOp.and [9, 11], Gate.mk GateOp.or [10, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_102772__k7

theorem PEqualNP.Outside.V_meta_102772__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366682321879891219033630691600384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366682321879891219033630691600384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102772__k7.upper, PEqualNP.Outside.V_meta_102772__k7.lower_0⟩
