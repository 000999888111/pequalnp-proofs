import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96265__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (22695875880238699326087419528570951007 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (373712683863 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (471863 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (1847 : ℕ).testBit (tableIndex x)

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
0x400000000000000a00ec000000035800000000001d60000d580000001aa000000035200004c8000000000000000000000000000002640000d401840000000d38000262000000010c00000000001e409e1a60d28000000000014800000000000000000500000d202ec2600ba07500e800a0180010030016009000800c014008,
0x438e0000e300001e41c50e2070c000000000000000000000000000001c209a070438005200000000000000df800037c00004d86f437807b0dd86e80000be0dc81440c61b80db800017a0000db06d40f41b400002683661b20d884cc0c400007882f01e00ef07703b40001b00d786b835a00000000000000000000000000000,
0x40fc0f507a000000000003e875c3ac1d5061000000000000001f03a8000000000018200006003cc3a613703381980ca06400007480001d10e8073c39c0000000000000000000000000000000000000000000e680003980bf0e5800008800000000000001ca09b0724390000000000000000009a80000000000000000000000,
0x400000000000000000fa00004e827200000000001f2000000000000000000000000001380000000000000000000000000007c000018600000000000000000000000000000000000000000000000003b4045000000000008000000000000f70000000000000000000000000004f00003b209d00000000001d807b027005607f,
0x410c0210f483283d00c906404fc27c00007e00003ce0680f30794000000042800000009f00007900901e309e800000000004200001f60000238118106082063831818a0c400000000001e201607843c0000000000000000000000000000000ef800000000000000003bc1dd0ee00003b6000000000027802f00004ec102000,
0x43e800000000000001f3000000000000000007c80000000000000000000000000000000007f00003e20a00f80000000000000000000000000000000000000000000000000000000000014303487bc2841ee000050400000000007b40000000000000000000000000000000007e80003d803b0f587a80000000000000000140,
0x4000000000040c20400000000000000000510000000000000000014200008085242901f7000000028e0cc0000400000000000000000000000000000000000000000000000000000000000000003fc000000000000000000000000000000cb01687d828c1f5000000000000000000000000870a280000001440000000000000,
0x440a105000000000000000005341a0204101800000000000002201460cf067033400020210088003fe000000000000000000000000001fe00000000000000fe87f000000000000000000000a6000000000000007ec0000000000000000000000000000000000000000000000a587e800014a00000003f20000fc0000000104,
0x4000000000000000000000000002a220e00000002a0000000083400000000000000000000000000000000000000000000000008300000000000000000107000000000000000000000000000000000000000000082c4140000000000000000000000041200000000004101060000000000000000053c40e14e1030000000000,
0x400000000004280000000000000000000000042400000000000000000000000000148220000000000021f0000000000108045087800021d10e086c00000006903440000000a98548434000000014c43200000000000000000000000112218000085c42c21510a0000000213000084842221010780000000000000000000000,
0x40600000000000000000000000000000000000000000000000000000000000000000000000000000000000ac029444c0000000894448000000042c000223000088800015700000002ac00000000000000000000000000155000000000000000000000000000aa0000000000110800000000000000000000000000000000000,
0x40ac000000000000000000000000000000000000000000000000000000000000000000000af81b4000000000000045a22c00008ac00001902588a82bc00000001b00d608c045800000002e0000000000000000000000000000005740d40000000000000229114089c00000001880902b815b0ad05640aa0540250124000000,
0x400016000000000000000000000000000000000004400000000000000000000000462230000023445e22e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d300000000000000000000000000000000000000000000000000000000000000000,
0x42c80d500000000000000b1843c0000000000350000000000043815400000000000000a911c88e000016200005841200a800000000000a702c0000000000047800000000005301b8000000000000046e10d01e0000000000086015c00008e000000000000000008d846a234119800046400000000000000000000000000000,
0x400000000000000000000000000000000000000000000000009040000000558000000000000000048005900008fc000000000000000000000008f800000000008f42ce23c00000000000000000000476166000000000011100000000000000b28000000000000000000000000000000000000000000220000000000000023a,
0x40000000000000000000049000000000012700002de116000000000000012685b800000000001c049800008a892c2da00000000001ae05c12509242d816b00009202d40910000000228247089800000000003789180000d60b485a000000000009140b62441218000000000121016815a00000000000001120560000000000,
0x44aa05d019000000000006c80001b00000000000000000000000000000000000000000000000000000254000000000025301e8000000174129000023411900005cc0000001288460000000000000000000000000002e4000000000000000000000004a024f0000000000171000000022e0000b800000000000000000000000,
0x400000000005fc2fc26000000000000000000000000000000000000000003880002fa00012f80004bc0940000000000000000000023e00000002c400000000004782f811d12e89702f603e12d85e82f20de0bc024c0680b000000004b41770bb04701ba0dc057800000000005705d423625912c036c06600012b83684ac000,
0x400000000002cc09a0250000000306000000000003e0100000380000000000060800004c02f000000000000000004c80000000000000263000000000026200000000000000398000248123091000024207200000000000000590480000000000000000000000000004c2181000000000000000000000000000c000000000df,
0x40002691340000000000000000000000000002d8000000000000000000007182d4000000000000000000000000000000000710000000076020099c0000001330000000000000000000000000002d00000000c300000000000708138000026132800004001c03a8000000036000000030a000000000007e07401a8000000184,
0x400027600000000000000000000000275000000000000000000004e8273000000000027213889c04de26e000062800000002101dc000000000000000000000009b4000000000000000000000000004d8189135800000000004b000000004102f825400000000006200000000c383941c800000009a80000000000000000000,
0x40000001410000000000000000000028100000000000000000a00000000000000000000000009fc000000000000000000013f0000000000000000000027d00000000000000000000000000000000000000000009f0000000000000000000013d8000000000000000000027a0000000000000000000031627913c09dc000000,
0x43321980cb84a4250127093065824a293000000000000000002e032a2920ca02dc3262910740648322190073863c07018e0150a4000028f01b839802628e04b801851a28c145800000028a1448a2050e0000000a1800e011013800000018d0070034008000000063050a284000000000000000000000002830000000000000,
0x454619f00000000000000000000000000000003c1d22a21508a8033c19d00000000000000000000000000000000000000014f8a7853a00014e0a6c00029a0000000000000000000000000004c04b833819b0cd0a6425a12c09584a8530000000000052e0000000a5800029514a0000000000000000000001700b0054028012,
0x40000000000684000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c81800f00000d0008c00000005c84bc03c01b00e80680000000000000000000000000000000000000005480000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a500000000000000000000000000,
0x400000000000000002aa1548aa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9c54c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x43461a21560aac00000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x455a0001d60ac84e462815680007542b11461eec55800015a8ac05167bb15600003622af1451eec5580000518ab85087bb1560000c502ad13b18884da31411c18944ee0060c58d2049262713c1c7800a03a0c60df04b46290c51d4812c06e1428ec04c8786146828851261b13718744de61f13818844e262b1398000f762ac,
0x455a0001e48afc504628156800078e2be14098a055a0001e28af450062815680007862bc13f98a055a0001e08aec4fc628156800077c2ba13e98a055a0001de0ae44f862815680007742b813d98a055a0001db8adc4f462815680007682b613c98a055a0001d90ad431462815680007622b413a98a055a0001d70acc4e8628,
0x40007871548b040684b004182900001a2000827c03c1a914e069c5341a514c96cc0901af07306b406e1ab0149c7800a75204b02840825d01568eb05640a315706c455e3aa1589eec5583c915f8000f0e2a716003a455a23515588d055223315388c856618f158863855e18d38f0014ea409615a8ac00007872e80ab4506628,
0x41cc1ad01b86ac05271e0029d4812c0a1020974055a2a71600aa45821b11578ec45680a31570ea85627bb1560f2457e0003c38aac5840010d2821034601925980d414800004f807835229d0d38a6cb660490d7839835a0370d580a4e3c0053a902581420412e80ab454e2c00d88abc75c2b30518ab87542b13dd8ab07922bf,
0x40021a9064069c0341a500e068c0324b4012829000009f00f16cc0a82ac0748aac5842a91608a9c5800a1020974055a2af0c686ac0522b10c706b406e71e0028acc31e1af0731d4812c1b11578ec45680a31570ea85622b51580f2457e0003c38b0c0021a706386940381a300c92d004a0a4000027c03c1a914f16cc0a61af,
0x458800203584800da1762cb888cb0421903880e06f60fb25980d471c0ca263025414800e0378ab4f762ac1590b087862bc1d70acc0001af13a8ac01d22b10740abc5422ad1500aac53e2a90ce8a9c3381ae1510ad45607bb1561e1c5860001590b0851078716180004fe2c11439e1c5860000bd8b0050c78716180000de2ad,
0x452678716185ec58000003809cc58c00203685f80d60922c70880b0a21c03880e06f808525a009470e0fd25f82d414800e0378ab4f762ac1590b087742b81d88ad00001af13c8b1400406d08e81ac12458610f161443607101c0df010a4b40128dfc1f84b7059829001c06f1569eec5582b21610ec856a3b115a000035e277,
0x407037904f12c40683820a112e81c20a400701bc55a7bb1560ac85843b715b8eb05640000d785bc56019e3a980142f212d38f8a384f40390d682e04ea2b013b8b104f22c51398b1c0e20380520038f0e2c313f8b04f762ac1590b080002b00d789f05902c600001c04e62c700585e453017714b85d452c17314a85c452816f,
0x42f606b019920813848103e81c407037c04292d004a37f07e12dc1660a400701bc55a7bb1560ac85843b215a8ec45680000d785cc58a00203581c40da17524982008fc0c103880e06f60fb25980d471c0ca263025414800e0378ab4f762ac1590b087862bc1d70acc0001af0b88b1000406b04981b42e848703f91f0180071,
0x4b381af165816807829222383b027400a0a1804428212809f849427a1240a280400007521a108fc594004123884848a211121884048220f11f883800024819695a059200203685f40d6033245030890207e03880e06f808525a009470e0fd25f82d414800e0378ab4f762ac1590b087742b81d88ad00001af0ba8b1c00406d,
0x47542b1000029034a2ce000028403609f00792d027a4af061828c55c3b115a0ea8562000052068c59a0010d584b835a0b80d4807434e01a0d280703460190d88abc0001ae1580a985502ae1550ab014a2cc00101ac09606d06c8e5028c37707d13303124af012029001c06f1568f2457e3aa1589eec5582b21610000afe070,
0x40222490030000ea43141a4050c5a400b0bb84d82ea0660b981942e20640b7818c2f62c00000c382f047b16880001420e404f803c98814325783181462ae1e08aec7542b100002903522d0000028407e09f00792e82804af062828c55c3b715b8ea8562000052069c59e000050806c13e00f25a04f895e0c40518ab87622b4,
0x402e211100883c40020d0ff882c3fc00010914d059808218705603540011570b3035a0b80d4807434e01a0d280703460190d780e095e0241538120552049155814c55a0540d88abc7542b100001c4b662b00528b5001203912100dc48200001d00f088c54a1a18b4c02c03d02d891800844d0dc091402a24300a090402623f,
0x40aa5b503496c80603820380de415c37601906bc56048703f91f018047b03186c455e3aa158828c55c3b715b8eb05642b216100000120711a185bc5ae00b0bc83c82ea0660b981942e20640b7818c2f62c000005d868447b16b000014203f04f813097414125884f014a0770518ab876e2b71d60ac800000918d8c403562d5,
0x413e03e1568150556053154812454e0482e50084b6e02d2d900c071c0721bd82bc6ec0320d78b1092608023f03048f60640d88abc7542b10518ab87862bc1d70acc5642c200000240e23430b88b600021ad02306a403a1a700d06940381ab03b868c0324af01202900000a103a827c1642ad02a0aac0a62a90248a9c0905be,
0x40381ab03b868c0324af012029000009f070028403e2ad02a0aac0a62a90248a9c0905bb03616e00305b20180dfc16037c01e8dd80641af162920813848103e91ec0ca1b11578ea85620a31570ec856a3b115a0ac858400000481c468617316c800435a0460d4807434e01a0d280703560770d1806495e0240520000142040,
0x43540a516d800435a0460d4807434e01a0d280703560770d1806495e024052000013e0e2050807c55a054155814c5520491538120b860d22dc0060b640301c383786f803d1bb00c835e2c7245030890207e23d81983622af1d50ac41462ae1dd0ae07622b41590b080000090388d0c2ea2da00086b408c1a900e869c0341a5,
0x40120711a18b6c07a48107a8df403034901016e403e4b500d86b00020a000006a45a01a7167869459c1a316686bc01c0a516d8ac85843b115a06c455e0a31571eec55800003885e413c2b00d50b700021a9064069c18e1a5042068c1061ad05c06bc0704b401292cc06a4b101a06c455e3b115a0eb85663ac15900000e22b0,
0x46343260048b5c010109027841c0c010d03c042c09c42a055107821e4180540c9c28a31b0a08c541924c702f12ec07e4b500d828000010f00602940ee71f01486a85b82b10ad827c03c5b30118ddc1b447a05f85e001617516d05cc5b217116c05bc5ae1770cf8f0c5783b715b8ec45680a31570ea85622b216105ec580000,
0x48602d80878030e3e0290518ab87542b11e48afc0001ab0520c502122da000027c0e60a102f12cc3c84c60a28c4c14e326055105805042b027828c55c3ae1598f0c5780000d5829021200916c802021a1af08586b82121ad08386b000010e2180b60010109027841c0c010d03c042c09c42a055107821e418054000021c314,
0x4e3e0290518ab87542b11e48afc0001ab0520c502162de000027c01e0a103b12bc1024cc07f8c3c0ac32c05594d059821300690c05b010f0061c7c0520a31570ea85623c915f80003560a4209000c5ba00004f803c14207625782049980ff18781586580ab001001c0122d900285848301a520984bc00e00329a0b3042600d,
0x421a2df0858b782122da003800c21e00c38f80a40001ab0520c505c00b7108005c0120a8107865041a291105864c832078109803400071e18a04345be00004f803c14207625782049980ff18780ec658111002001c0062dd28b840042001710782d80120a8106864841629020c81388260ba003800c42600d2180b6021e00c,
0x45b4017108840041e148106851ca2c03b002001c41619000482380062dd20a009c8260b9003800c42600d38f80a461c081257003c62013c258013013c000050806c9680c918a0b807622b40518ab87582b21d50ac40001ab052041c5aa2d5188823863410f004001c00a1610018b7483e06020c069082802720982e420c008,
0x421a0ea0848b6484e23d004001c00a03b2098b7400e00308780306441f226109a020e2d5001842c61c081257003c13c000050806c9680c918a0b80a2e2da1098034e3e0291d88ad01462ae1d50ac477c2ba00006ac14810a16f002021a1a308484bc00010e08304288262dd00b884420020f0a4083428e20b0fb0000424517,
0x48f62de16885e41e447a0190ddc0605b30ac0c3c1042ae09712bc0480a416a8ac85843aa15880000e23420d58b6400e009069801407641a021104c17410a16f000c2163160f48c381024b602692b801e09e00002840364b40648c505c0007001945c5b42130069c7c0523b215a8ea85620a31570ec45680000d582905aa008,
0x400c23f1651d4c31803b12186ac5b217b1600ac85843c915f8f0c5783b715b8ec45680a31570ea85621b11579eec5580000388d0861c2e2005050c3a21410e804fc39e13d0e704ec39a0000a20cb48c82e1004042409e10703004340f010b02710a80b041e06a106011e0000870c546363270018b805a2179079000068430e,
0x45c203906c15a059232c01585d801617104005bc0fe17503f05cc0fa49806f92480e4486038120007a3950468d8419638f0108e0c0aa37d00c17440824cd03b172c0805bf03a96e403e0a000005e45b809f00792bc08a1ac00086a45a01a7167869459c1a316686bc01c0a516a0ac42b45b20180dd806447b16f0514020249,
0x46ec03223d8b582ee2de1870b883562d93dd8ab03622af1d50ac41462ae1d88ad076e2b71e18af05642c20bd8b000000711a10b8c5ba10b05d041c17241201d801000e003085945c5b4213006843c018007001802433e71f01b00000e230f0bb8b7817614200505041de13f07704f41da44602d04ec54603c00480dc1ae464,
0x409437d0bd0ea85622b216100000e230f24085e45b22d505284b80001ab1570b585c60000388d085a800b0b882002de07f0ba81f82e607d24901c890c07024000f471e0211c181546fa0182e58100b7e0752dc807c1400000bc8b7013e00f25781143580010d48b4034e2cf0d28b383462cd0d7803814a2d41588568b64030,
0x40480a400002840ea09f05916f80aa5b50348e080e037905706bc56048703f91f018034216a06c455e3aa158828c55c3b715b8eb05642b216100000e230f1530aa05542ac0b78b8c01617103205bc0c617b16000002ec1720ba05e08f62e216b06a85b82af0ac827c03c5b30118ac445237706d0d201ea47a05f8d085a85b9,
0x4b940212db80b471c0721bd82bc35e2c424982008fc0c10b8002c2de2e315681505560532d900c06ec03223d8b882f22d9154822c54e08a2dc81286fa17a0ba81f82e607d1a10b503622af1d50ac41462ae1e18af075c2b31590b082f62c000001c42ec30f2408b900021ad02306ac1041a900e869c0341a500e068c0324af,
0x40021ad02306ac1041a900e869c0341a500e068c0324af012029000009f0700aa40922a702416ec0d85b20180dfc16037601906bc58a48204e11ec0ca34216a06c455e3aa158828c55c3b215a8ac85840000388c3c5542ac05005cc5b20010d681183560820d4807434e01a0d280703460192578090148000050810013e03e,
0x42e20f40b783cc9022e41a10b507542b11590b082f62c01d88ad00000710bb0c3c5ca0010d681183560820d4807434e01a0d28070346019257809014800004f83885520491538120b860d22d900c070e0de1bb00c835e2c724503088f60661a10b503622af1d50ac41462ae1dd0ae05642c200001c461e2aa15602802ea2e3,
0x46281e718987946221e2263025497e0b525d038496e0b325a009496603525880d01482d50878030e3e18b1e18af07742b81db8adc7642b51d88ad075c2b31d60ac800000800306ac5ac2d60d50b7055e15904f8078b6602315885746ee0da1a4875c8f40bf0bc002c2ea2e30b98b6414201f15681ac55606a2dc00606f803d,
0x42f22d90d58b580122db1a10b5000e10c1878b942f62c01590b087862bc1db8adc7622b400001c42ec0a116e0b7056215b04f8078b660231bb83688f40bf1a10b507542b11590b080000710d505e45b2008086826021604208480a020e02721185908360a920b815c82a06d002001c0062e019307d063e1ef18d07b462e1ea,
0x45c80010d6811835201d0d3806834a01c0d1806435e038257809054e04815481245560531568150b640301bb00c88f62d10bc8b643562d60048b6c6842d400384303622af1d50ac45642c200001c461c0a5171802c2e20800b781fc2ea07e0b981f492407224301c090003d1c780847060551be8060b960402df81d4b7201f,
0x482a06d000043862031218b0c7800a2d900585d418417304e05c418216f060122c1bc48305811fc15e47d0570e181a437e0360de805a37803497081c45ba07016d807c5b405902780000a517182845b817916c86ac5ac0070860c3c5ca00916d8d085a817b1600ac85843ba15c0ec856a3ae1598eb05640a315700000e2176,
0x40722e700b00f4122246002114c38224500a890c02824100988fc0222490030000ea431a1a7050c5cc017106839c4161910048b6c6842d41098034e3e0360bb0b9041e101108840800007128e84245ca008084813c20e0eb085813821a078000043883242b16e002021a0980858108212028083809c84616420d82a482e057,
0x41ee176172122c1bc38606917081c43c515e8ac85843b715b8f0c5783ba15c0ec856a3ae1598eb05647bb15606c455e000038827c62a2e900504fc0f413d021850426613b028913c0de45e01e11481220000a20d2c6b434e0a100f45d000a09d87302821ca09f870027a1bf230894c8be25122989340001441ad0d386b8142,
0x420210d03c042c09c51c0b0106011e21300680ec04c1450081d4c00a34a01d06b00021af007069c59e1a5167068c59a1ab16b06a45a00a51718c3c5bc4b6026800800e00700180245b634216a00145b210f0061c7c06c31103d91f415c37803496d016431303e11fc15e37a01696d807c31704e920c16037e03616e81c031f,
0x41d80000a2050888e2e500505041de13f07704f41da13b07611180b203600480f45d0039173850c5cc35d07f13244d45cc0af8d3c0d039013112ec4cc4950ee96f80aa3291200e080e05310fe921c08820c00b8c6c1a820b0c8107c0c010600404245ca35b016131c1285ca0108e380e44930170c9c0b042b16e084420420f,
0x45b634216a001c00671f01b06a45a00a51718c3c5bc4b503a16e003037c01e92040541761720c545d22b21610ec45687bb15606c455e000038827c27e2eb00480e42d403d048113036e44a03c80000743471a400d827a2ea00480e42d403d037113036c44803080000743451a400d82762e800505041de13f07704f41da13b,
0x43562d60048b6c6842d4003800ce3e0360d48b4014a2e31878b782ec2e41d88ad05642c21d70acc7582b23dd8ab03622af00001c413e2ec002091c10e245051090c24e54a16980f40b624109308fc24a44d03100ec04c249003111c5ca145008050c5a47530028d240401ac00086bc01c1a7167869459c1a316686ac5ac009,
0x456e3b115a00000e23121880c585d2004123821c48a1982a50b4c07a05b121865c48219611f84a089a0500a0002827e2eb09e8ba82762e801b816488e2e50a18b4869202025a81d0b700181be00f490202a18a8ba468c0671a2011c96407325801300760260a280404920063a980143580010d7803834e2cf0d28b383462cd,
0x408451f086906c152213006842405041702b883414251b053041c04e415036882c140519052801000e00700180245b634216a000c5c010f0061c7c06c314015120007a37d00c16e403e31a02212180e038302a96fc0ea32601712480e438f010972c0800a000002945c630f16f05d85c809f176028c55c3c315e0ac85843b7,
0x43580010d7803834e2cf0d28b383462cd0d58b580122db1a10b5000e0030d48b4099a0762b40b244920063a98014e3e03619600ac9300df1ca8234ba2041050000014a2e31878b782ec2e404f8bb07642b51590b081462ae1e48afcf762ac0d88abc7622b41e18af076e2b700001c462e2ea05b884002e10c004083c20610b,
0x45d83ac1590ac85840a31570f2457e7bb15606c455e3b115a0f0c5783b715b80000e2311175861496e03a2dd81b069606f1bf82c089c09a241027428400a09d81448a40911a781a097603f09f818827a04322f00f06b602c2638178282050226016c69202025a806c07800901b835c8c82e10a2804007602601c83606c20cb,
0x40c413d021917807835b016131c0bc14102811300b634901012d403603c00480dc1ae464170851402003b01300e41b036106586b00021af007069c59e1a5167068c59a1ab16b00245b634216a001c0061a916813340ec568164892400c7530029c7c06c32c01592601be39504697440820a000002945c630f16f05d85c809f,
0x43522d00d38b3c34a2ce0d18b3435e00e124801828a01001d80983562d60528b8cea6005003800c61e2de38f80d82ec2e40048b6cf762ac0d88abc1462ae1d88ad076e2b71e18af07922bf1590b0875c2b300001c46862ed0c192c408e5b50348d140dc379057112013247c03d850801413b028914812234f03412ec07e13f,
0x400007116486109660672db80b468e0901bd82bc8940bc23f01f06242e91888bac62e2ea0a1002827a04309d814428205009f81888bc03c229024489805b01e002406e0d701c83608c82e12b40b2465802b24c037c72a08d1b0832c6b602c1a781a06920202e8810499a076263817897603f25a806c14000004f8bb0358001,
0x44fa0d013c85484ee15113d88744ea21a2c10370b0a17703500080da0dd1398b344fe2c10378ab40e22c90000d186f837b18a920459c0dc0350008b060d003683744f8039240026c4f612c13c84ac4ee12a13a84a40de2ad0388b244e62cd13f8b04f0e2c30000d186f837b18a85dc58c2c60388b240002731668bb46842d4,
0x400a71f00905ec58006f15681c45927871618ac85843ae1598f2457e3b115a028c55c0000a18d1835a2d016800002861760b705c04f82cf01c89dc3342790cd89ec25a2750cc85e059e78716189fc58227316680002ec16e0a185c04f82d000585d43441730d09d4c00a71f00905ec5800000a185d82dc17013e05e059e039,
0x43aa1730ea05ec5800000b705c02ec17823f8b180161750f005cc3be4990c081b000406b06e160c1a017904b89f059e17107a05bc1e648116705dc58c3141690de805a3950468df403034901016d83085d102096e403e4b500d828000009f03992cc0ce0a502f80f002c246002092400c23f008890402624300a091402a753,
0x41422db15688b0b7415e1bf047035e2c5241027054e08a154822c3622af1d88ad01462ae1590b080001aa0d6161c13c5b803585cc5bc0010d4850c34e1400d284f834613d262839097603f25a806c3622af1e08aec76e2b71d88ad00001aa0d606b81422db00101b44b206b06e01bc55a0711648000b0447e1bd8b50016175,
0x40001aa0d6027854c2a81550ab035c2de00086a41901a700d06940381a300c92d004a2ab11582900005bb03602845b637f12d86bc58e4830ec05d001617316f0a9c1142a904586c455e3b115a028c55c2b216105ec5800000d506b02dc1700bb161c2f009e2dc01ac5c60010d3831c35201d0d2807034601925a0094148000,
0x40e22c91590b0875c2b33c38b0c0001431a58d1468c3152400b8c0684b004f029001c1ae16f0ab44502ab11396d02b837805681b000406b1718aa41162a70450eb05647bb1560ac858406f15681c45920000d506b02dc1700bb1604b0e17804f16e05c80010d4807434e01a0d2807034601905200001422db0d88abc1462ae,
0x45840000d506b05542ac0500de454c09e17200080da17903580cc6f804a2dc0b9013e03e2db80b46f62d423f8b18b060d00bc825cb0c0a32c00148b0a08913e0b3c2ee09b0b883d02de0f30d58b5800e003004808835a2d01a48358078016123001049200611f8044482013121805048a0153a98014e3e01222602f40de2ad,
0x4146580029161411227c0cf0ac42ba0a100f8df00942ad0358aac0d41ab16b001c00600901100f002c246002092400c23f008890402624300a091402a7530029c7c0241b11578ec45683aa1588ac858406f15681c45920000a18d2c68a1ac1a405e0b722de04f12c40681ae16f02900002a911316d02b83ac159028c55c2b2,
0x4e3e0120d68b407622b43dd8ab05642c21d70acc0001431a58d1468c31517500043520c80d3831c34a01c0d1806496802505200001422db0d88abc7622b40518ab80001aa0d60a9855009e0d70ba40021af09f86a418c1a706286941881a306192d40e84ae00782785c82a711516e82bc37e08e8de015a06c00101ac124586,
0x45d23aa15886c455e0000d60a983542a80d70b8c04a4b5042829001c3b115a1eec5582b216100006f81af167009496a085052003835c2e904f80f8b6e02d1bd8b386fa018154822c54e08a2dc8b782f20f52400b8c6920d622602f43562d6003800c01202201e005848c004124801847e011120804c4860141228054ea6005,
0x43622af1d70acc7582b20518ab87622b41590b080001431a58d1468c2eb00086bc27e1a9063069c18a1a5062068c1864b503a12b801e37c02516e05d21b11578ec45683aa1588ac85840000d506b013e2ce17186bc59c37d00c0aa41162a70450ac85840000d506b0b702e900086a418c1a706286941881a306192b801e09e,
0x42ea2c70b98b142e22c40b78ac04f82c815883a035c0010d282103460830d4807434e01a25980d4962034052000013e2ce050807c6f804a15681ac55606a2dc0ba462a2ea0d68b403562d6003800c01202201e005848c004124801847e011120804c4860141228054ea600538f80480de2ad0388b242f62c03c38b0cf762ac,
0x403e37c0250ab40d62ab035027c59c5b817486ac5ac007001802404403c00b091800824900308fc022241009890c02824500a9d4c00a71f00901bc55a07116485ec5807871619eec5581b11578eb85663ac159028c55c3b115a0ac85840000a18d2c68a1ac17500cc0d400224080a80da0ad0bb002c2f20972c001486f209e,
0x442a27710a09d442659709115f84ac06c00101ac0b827316689fc58206f15681c45920001bb8c386b638e23d0b7805431505e920006644d06b01a800434816f01b415a17600585e412e5800290de413c17516385cc58a17116205bc56027c1640ac41d01ae00086941081a304186a403a1a700d12cc06a4b101a02900000a1,
0x4b6401e257003c13c000050807c00e003087803001202218982f08960901a30bac14a05f0d60ba869424b22786f068824501e005848c004124801847e011120804c4860141228054ea600538f80488921b23c38b0c0e22c91590b087862bc1d88ad07742b81d50ac41462ae000050c62c3102dc8bb007227d0ab89ec42c279,
0x45d403913e825c4f612d13c866c4ee19a13a86644e62cd13f8b04f0e2c30388b24000179167825c4f82cf0bc0b442ee1360b881902de06323d0b7871e0212e5825098c02c1ad00f08be0be19381608562dc20c023c0040070028b6463e1c518783c06282d222b85c088e2441a480806a409f1bb008c68404525a81d097c0b4,
0x45642c21d50ac40de2ad0388b242f22cf000050c2ee30e1ad8e385da05e050000098c02c052817c7862bc0518ab800003d1ad827835a2ea1751d4c00a71f009000028627c17580e44f612c13c84ac4ee12a13a84a42ec00b0ba86882e61a10b88aac2de2aa0bd8b002f22cf0388b24f0e2c313f8b044e62cd0001d4828627c,
0x40484ae07d02900001ae171827c59c3aa158828c55c0000d50a985500a01bb86b05dc0bd226835862802a1a402249000332c202486f804a2dc0ba435a2ea04f80780d40022d9808c0da1221bb8b783562d6003800c01202201e005848c004124801847e011120804c4860141228054ea600538f80488f62d12cb055c4f82eb,
0x435a09f176825013c2ea26300b03582ee1bb03640d8002050810055223015388bc0d60712e5008471c2ed24980b864e1cb22f89483562d6003800c01202218783c0afc08813e0bac68405a01e005848c004124801847e011120804c4860141228054ea600538f80487862bc0378ab40e22c91590b080001430bb91186b62e3,
0x421020c18b0c405de2d21a4841c62a09b2c285e09020dd1be8060b722ec18b8268622099036000889e06f22481b80d605c1a500e86880471bb008c96c04d2580130b6401e01e005848c004124801847e011120804c4860141228054ea600538f80484f82eb1590b080de2ad0388b247642b51d60ac87542b1000050c2ee47a,
0x41462ae0bc8b3c0001430bb911835a2f10348de44b05b40c196044304b10238ac85843ac15900004fa1ad05081ac6882f005b884002e10c004082c140107013946414a415036843c018213006802404403c00b091800824900308fc022241009890c02824500a9d4c00a71f009042c08441b054883c20651f0868000286005,
0x46282d21c7808469e0681a48080b9604025d80fc96a01b050000013e2ed18982f08960901a30b4014a05f003800c21e00c00480884f82eb23d8b4461e0f024904ec64c0be22f00f0078016123001049200611f8044482013121805048a0153a98014e3e0121ad8b8c5642c21d90ad40de2ad0388b247862bc1db8adc7622b4,
0x449200611f8044482013121805048a0153a98014e3e01213e0bac0de2ad0388b243622af1e18af075c2b31d60ac87542b10518ab87622b4000050c2ee44617301b06fe25c2dd0614b0e21f25b80e869606f227026862c2ef188826489206e1a20bc041a0a108480a0a360a620b815c00800703500080062e003684846342e6,
0x45663ac159028c55c0000d506b83582dd16e842c17410705c800021c41317180080d6120036836471c0ca1bb83e835c0010d282103460830d4807434e01a263025496603525880d095e024052000014201f15681ac55606a04f8b38b702e90d68bc4b2e0a41ad8b8cafc0881a101683562d6003800c01202201e005848c004,
0x45843c715f0f1457a0a31570eb056400013e85d835a0a41a20b6c02e21105b883c32820b0c9884c01a00901100f002c246002092400c23f008890402624300a091402a7530029c7c0240000a1883021a2af00086941081a304186a403a1a700d12cc06a4b101a02900002ad0358aac0d40a116d827c59c5b817486c455e3ae,
0x401202201e005848c004124801847e011120804c4860141228054ea600513e0bac8262e30878030e3e0121d88ad01462ae1d90ad40e22c9000050c00a2be00585c43bc1750ee05cc3b616f0ed125c4c649513081b00043931188e442be06b178173c4d85cd135828000009f02612c408e17916785ec58006f15681c45922b2,
0x441e0b620c813869606f085002089c09a105828020e02718b0bbca320a520a81b462209922481b86882db0868abc41a0a108480a0a360a620b815c6260bc225824068c2d0052817c3582dd0d78b2cafc0882ce80bc2ee2e61a101686c203122382ec8c82e118780ec6581112180b60a2e2da109803428a0100d58b5800e003,
0x417630f02b104c5c659d01789f05d636101891905c21450080cb0156534166084c01a43016c043c018002003801c00600901100f002c246002092400c23f008890402624300a091402a7530029c7c02400515f0ec45680a315701c45920000a1827855e0201a40b4896a01b18a88dc14000028e840813e04d108005c96e03a,
0x402c246002091402a24300a090402623f008892400c14500814d059843016c1d4c00a213006843c0180070019c7c0242b21610f0c57806f15681c45923b215a8ea856217916780002862d004790645b831416910a80b03490100c9817c4b500d91780780a00000d6c5d40a502f86b05ba1ab16b06bc59657e0440d080b4447,
0x40b042b16e106011e3141690d2420e5850bc0df40305b91760c5c13406c001113c0de06b02e0d2807437601192d809a5b200f027855e31104c91240dc34416d82940be1ac16e86bc59657e044167405e1771730d080b436101891ec5a244705d91905c230f02b0cb0156002003801457c41317189f05d61ab16b002404403c,
0x459200013e05dc59609b0bb0b882ea0660b9819490217723d01700d400203682c4b081072ca04282f22cf0378ab40e22c90000ddc6b23151c60d246f827d15f00282820f109f81e827a07909d81848ae17022781bc89609022481b82862d0000051068a3471a58d4c07a2af010972c12838e16f131805835a01e117c17c327,
0x45ca34202292b801e03b01300f455e1450081d4c06e34402392c009834603392c80e635204f92f816834a01d12d809a06f15681c459217916785ec5802b21610ec45683c115d850c5a03b215a8ee85703ae1598eb05643aa158800035a09f22411388942c301c89ec25827909589dc25427509489cc59a27f1609e1c586071,
0x414e45c0e48c48208140005153822613d03c8dd80465b200f0de805a5b601f04ec0c2107013905411c31006795301aa13f03d042c08441b069802000e007001800c0ac00501d945c5b42130068c3810e413171843c01871f0728c5820a246002092400c23f066090419a243067091414454a169954822803800480dc0b2447,
0x45920001bb8e3064e38e13e0b4807227b11289dc44827911089d42ac597091165416227316689fc5820001c60c9c71c27c0368b4423e06c00112401f206b06d85d001647f16305dc59617315485c455016f15389f457c37d00c16e40e84b40100d202d65500a70e3411831416f97241c610c004131010c1090140d6022e417,
0x488e2e51a1011495c00f01d809807a2af0a28040ea60371a3019c9640731a500e896c04d1a9027c97c0b41a2011c96004c0bc8b3c0de2ad0388b245642c21e18af07822bb0a18b407582b21dd0ae07642b51d70acc7542b100006b413e4482270b445c417503305cc0ca47a02e01a800406d16885dc59617916781bc55a071,
0x4ab411622e07208ae1c309e00282821b52250b0c21604220d834c62c1052a9045027e07a1bb008cb6401e1bd00b4b6c03e09d818420e02720a8238010007003800c00605600280eca2e2da109803461c0872098b8c21e00c38f83946200cf123001049200611f83304820cd121833848a0a22a50b4ca980d501c002406e059,
0x42f22cf1590b087822bb1d88ad02862d01dd0ae07642b51d70acc7582b21d50ac40001ad04f91205862c60bb87582e20640b7818c8fc0db23d01700d400203682c4b2810a13e0b4871e0212e5825098c02c1ad05ccac415019302a86260a7215813c82c028084002071a08c0868260b920e3211844098808618f04186b0117,
0x4b6c03e01c002406e059004001c00e003001815800a03b28b8b6842600d187021c8262e30878030e3e0e5123001049200611f83304820cd121833848a0a22a50b4c0760262238b94684045257003c07a2af0a28040ea60371a2011c96004c1a3019c9640731a500e896c04d1a9027c97c0b41398b344fe2c10378ab40e22c9,
0x42de2a513e8af871a08c1be8060b920e32dc81d098808625a00806b02501a405acac020c2a8053864823e18a02a08521ab20c81382140080868260212028211844082e0a718f04186241042ad0458a9c11322b87108961b409f00282821bb09e86e889c2d1083809c82a08e188033ca980d509d81846ec0232d900786f402d,
0x408a4be05a12d809a5b601f12c80e65b405912c00985b200f12b801e03b013092400c447172851402075301b85e459e06f15681c45922b21610f0c5783c115d850c5a03ba15c0ec856a3ae1598eb05643aa158800035a09f15f00e44f622213a8558b2a0b103600084f215213b85440d60db2c10b508fe2c60bb8b2c2e22a6,
0x422e55a08b154822854e089917038e4570e1113c37244b0d984e80141410d884fc36013d0991120586008003801407600302b145c5b4413171884c01a10f006001c00630e0439c7c1ca2460020914144243067090419a23f06600e001254a16980f455e03702c8d4813e34a01d0de805a3460338de00d23440238dd8046342,
0x45822e20ba81982e60650bc8b3c00017623d8abc58c1770e985c40c816f03191f04ae47e06d91e80b806a00101b416259408509f05a438f010972c1284c60160d682e65620a80c9815431104710ac1d6414013841801038d046043413010b02104240505c9071908c22041b069905c14e4c40430c7820c3160828c48208358,
0x476e2b71e18af07622b400006b44fa3580358b3401413d02185040a013f09a917807844c02d91702e403c00484ec5d003b01305140201431680000ea43581a40d6807034501b0b180000a505c02841c82b1116931010c09f15f028c55c3c115d800035a5c81ac8b0c01617109c85bc27017916785ec5800000bb05d02e4490,
0x45642c21e48afc7862bc1db8adc7622b40518ab87822bb00006b44fa38c163008cb641821bb895095e0452bf885c68605901b0b186882f02238b9469202025a806c0722e70a28040ea60371ad80b098e05e1a781a097603f1ae83f8992188050000013e2be052861c98a1441590b087542b11e08aec1462ae1e28af42862d0,
0x40122d7109803421e00c003800c6361d918a826c65a1e119384ece3e0360bb002c2e613a0ba83e42e21390b784e090e25e2408374932181249848492211f03600080d62cd1ca823471e0211c181546fa0182e88104b960402df81d4b7201f050000014a18726285106b22c32e488b813e2be0bc8b3c2f62c00378ab40e22c9,
0x406e1431680f0c5783ba15c0edc56e3b215a8ec45683ae1598eb05640000d6829459a00a0a083c427e07a09e81e427606122b85bc89e16c22584488921670a18b400001441a20d1869435201c8b300082410a7891c40c2450a6890c40a56208c954048e0001240d246b623e18a00dc58600700284440060ab29a0b308602d8,
0x44fa2c61c68230b92186050000013e2be0528b341462ae1e08aec5642c21e18af00001ad0368ac801413d02184ec0a214102804fc0c445e08c114822a44c0b480d80120391660d683ea3530f80d383dc34b0f58d203d03470f30d143c603d02f931812a4bf05a92e81c24b705992d004a4b301a92c406803b0130514020753,
0x46ba0fe1ad80b071a08c1ac821869e0681a480809921882638178b92186262839097603f25a806c1400000528b3413e2be2238b9428a01001d8098ea60370a18b407542b11590b080de2ad0388b2478a2bd1e18af07822bb1db8adc7622b40518ab80001ad16084e82e42c10ba83e4926121248847c71e0212e581002ee2cb,
0x45762dd0d68b043562ae00006b85642ce0d68b043562ae000027c5622e90d68b043562ae00016e055e2d600481dc00e0030520b54e3e02900006ac55c00a09e810c2760510a0814027e13522f00f08a4091226016c8b817201e002406e0591a1011495c1822d9808c6ee05c03500080da2b223d8abc2ee2cb01c8b9c4fa2c6,
0x435c2b200005cc5842c40d70ac80001711580ac035c2b200005bc55800e1590b08f762ac0d70ac80000a416683a0f762ac0d70ac80002b11658674f762ac0d70ac80002a915a0670f762ac0d70ac80002a7157807c7622b42dc0abc0000a116301285642c22dc0abc00037c15f01acb702af0000ab457a06a2dc0abc0002ab,
0x476e2b70520b340004ba15a89947682b60520b340004b915982cc7642b50520b340004b715880d475c2b30520b340004b31578b2035c2b21588b2c00027c1570b903562ae0d68b045562bb0508b1813e2b11568af454e2af0000de45682ee0d58ab854e2af1548ad035a2c10508b180003771628b1c35c2b200005d45882c5,
0x435c2b225b8ac400037f15783ec35c2b22598abc00037b1580a3c4f82ae0001d4c55800b0bd8b002ea2c40b78ab02f22cf0b98b082e22b000005d85761891e48afc1482cd00013305740951e18af01482cd00013185722691df0ae81482cd000130c5702671de0ae41482cd000130456e0b51dd0ae01482cd00012fc56c0e1,
0x400024915e8040ea62ac00005145780263a98ab000003b15d00d82ec2bb0001c7c5641460d70ac89982ba0000e505720ca0d70ac898c2b90000e385701f30d70ac89862b80000e2c56e1f10d70ac89822b70000e2456c0fd0d70ac897e2b60000e1c56a1420d70ac89742b50000e085661ec0d70ac89722b30000e045620fc,
0x40a013f031117823045208a91302d2348044961012434e08496284ba35a0521658240143168051457838e15c09f055c3821598df057c00003580dc58e2e30878b000004131630b6021e2c000010c05882e50a18b4028a2bc000111c58400d38f8ac80002131608030e3e2b2000043c58000338f8ac800000715f8018ea62ac,
0x4890061002001c0062e018d011090c09318a00a890003319300b892407100482b007000901e80c46c002f2ce012c8c82e119600ac93005d01b8b1ce3e2b21098b0421e2c00bb0aec7122b61c08ac46f22b413e0ab80762ba1ca0ae428a2bc2180b1071c2b81be0af87042b30038afc00006b09d8b2001413d02184ec0a2141,
0x44922bd0bb0aec6f22b413e0ab8ea62ac1ca0ae428a2bc01d8ae800006b09e8d145960e7106005c21000810887e821a1a910787e02161a6105828020e02729488e884a165290858883a10e28c829482a06d19084dc6320f618881ec91a17f24284788fa11a2c80550b101082c001486a824e1a605b468816722c07188a01bd,
0x493005d01b8b1c8b413438f8ac84262c10878b000762ba1ca0ae42ec2bb0a28af04f82ae1c58adc8602c41c70ae06f82be1c10acc00e2bf1bd8ac000006b09e8c4059a0cf123001062207b122880c48620223e8468a980d52c0014807000901b8b1c89213211f849048219501e80c46c002f2ce012c8c82e119600ac93005d,
0x459c0b6107005c214008105828020e02728c829482a06d08480a082e0571068284a360a618981f08fe11b2c1034468c11222501e421a0ea213859842214b29588f00080070018b80634044243024c62802a24000cc64c02e24901c40120ac19183e091e1802c905546ac17101c002407a0311b000bcb3804b2320b8465802b,
0x426844a03c801000e0031700c680884860498c500544800198c9805c492038802415803800480f406236001796700964641708cb005649802e80dc58e24915e89f055c38915b0e0456217615d843c58071f159050c5a038b15b8dec56075315600ec57439415c85145784301620e3857037c15f0e0856600715f80000d613d,
0x457214515e00000d62471888ad8008245105890c41055d12795544983550aa0d342105910bf962423c48c09b92101ec3200b28c6021c4240d41070260106004042c3402470a60c4059a54d0b40d1459610d07504240504270b3105c0ae32307c0c4c0f848f0c011fc2365920aa96081a23560b88d182242410ca88fc24845a,
0x427e2cd068960c23634612311f80f854e10200e001203d0188d8005e59c02591905c232c01592600ba03716389f055c37b15805d857603b15d0e5057214515e00000d62471898b2c0a458108d0d102d047c03d953029803800480f406236001796700964641708cb005649802e80dc58e27c1570de456817615d80ec574394,
0x489c07a22681886900892c202480080070018b80634044243024c62802a24000cc64c02e24901c40120ac01c002407a0311b000bcb3804b2320b8465802b24c017406e2c738f8ac84262c10878b002ec2bb1c08ac46fe2af1248af44f82ae3a98ab00762ba1ca0ae428a2bc2180b1071c2b81be0af87042b30038afc00006b,
0x40762ba0038afc8602c41ca0ae471c2b81c10acc6f82be00001ac5620b7108005c218008106828421202828d829882e0571898b2c4161f708384c041e1030858108a4216220e8438a3e10d20d82a46320f618b827490a11e241847048c0042c40420b0c0a3122853469816d1a505b0aa0248121849c48212611f84948a01be,
0x46222b62c7054c48c0041a905bc48a198121865c48219611f84a08ac0f10a0002827e2cd09e8b382762c801c002406e2c701e80c40080072320b840120ac0018b8065802b1b000bc64c02e18d011093005d2ce012c924071243024c62802a24000cc4f82ae1bf8abc2ec2bb0878b0070e2b51248af4ea62ac0a18b4028a2bc,
0x400058715805d46f62b00360ad800047f16285d86f62b00360ad800058315a05d06f22b40360ad800047d16202b46f22b40360ad800058115c83646ee2c50360ad800057f15889546ee2c50360ad800047b15680080e22c90378ab40d62b100001b056c0a32c3847069424a2410274aa420718b0b6463e0f7245897c6262cb,
0x45680d113e0ab8b062b40000d1c58807b0bb0aec8fa2c40000c4457205213e0ab8b022b90000d1456208813e0ab8afe2b10000d0c55a1d20bb0aec8f62ad0000c3c56e2601c58adc0d82b6000123c56a17d1c38ad40d82b6000122c59017e1c38ad40d82b6000163c55e17b1bf8abc0d82b6000120c58e11d1bf8abc0d82b6,
0x46962c51a98b1c000039156816888e2c21a18ab400003d1630b28ea62ac1a18ab400023f15b88d88262c61878adc00000915a83e02ec2bb2478ad400032316403dc2ec2bb2458b2000031f157854c4f82ae2c78abc00035316382742ec2bb2418b1c000317158028c4f82ae2c38ac000034b16281f02ec2bb23f8b14000313,
0x441614910885284262c138f8ac80122b5000148c2162b10848d3c2dc58a0be155c41448702209f055c03615781b056c38215985d85760001238c685600070038afc0122b50028ac4000002156802407a2c601d8ae80722ad00000d855e2d90878b006262b418b8ac06222b918f8abc0000051588b3028a2bc1a28ac468e2c4,
0x44f82ae1be0af80d82b601b0abc47e2b71248af42ec2bb0010ab471c2b81098b04e3e2b20048ad421e2c00000c6c5600a41ad8464b2c1232b1883492602e193816085604f084002021a1310858ac420e060291058c83c0d418d0ac04f82ae01b0abc71c2b80360ad82ec2bb0010ab421e2c0000091c56801710782d841a192,
0x400045215c85b806c2af1a70ac400055615984244f82ae2c50ae400034e15885f07042b30360ad890e2b100016285720440bb0aec6362b0000121c5620892c205e46922c324080a86b40a418a8580b2c12328e840492602e107005c64e058106839c85604f08400202162b1108852841614908684c420e060291058c83c0d4,
0x407a2c609d8acc2862d00a08ae828a2bc1238ad048a2b111f8adc4922bd01b0abc00035b158005c42214b10787e4a5623b29188e441a0e7105864484c1aa20f069c4262c11918b200042ad18d8ac0e3e2b20048ad400010915c84cc8a42b900005045740512290ae400013b1598824aac2b3000091456211501b0abc69c2b1,
0x45701fb2970ac000020b1570b7021e2c02150ab800041915b03ac8542ae000041c55e23f0010ab464c2af00014b85600580010ab464c2af00010a855c02e0bb0aec9242ae0000c9855e1230360ad871c2b82cb8abc00049215702904f82ae1ad8ac0000597157849c27c00a121001027a043120853c8bc1182b10464ea62ac,
0x455c2df38f8ac862a2b0000043455a2ad09f002842001709e868041e0b609d8acc2862d00a08ae828a2bc1058ab841a2b81098b04e3e2b21238ad00122b5000042c55800412084984862a40a18b40e3e2b23a98ab04922bd11f8adc48a2b11238ad000010b09f884455a08f0010ab48322b60000c545601fc2970ac000020d,
0x1004043c580107157842457210d156842c558000]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 2) (rowVec 5 6) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 1) (rowVec 6 3) (by decide) (by decide)
    (rowVec 5 3) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 20) (rowVec 7 22) (by decide) (by decide)
    (rowVec 6 3) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [4, 5], Gate.mk GateOp.and [1, 7], Gate.mk GateOp.or [0, 8], Gate.mk GateOp.and [6, 8], Gate.mk GateOp.or [2, 3], Gate.mk GateOp.and [9, 11], Gate.mk GateOp.or [10, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96265__k8

theorem PEqualNP.Outside.V_meta_96265__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695875880238699326087419528570951007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695875880238699326087419528570951007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96265__k8.upper, PEqualNP.Outside.V_meta_96265__k8.lower_0⟩
