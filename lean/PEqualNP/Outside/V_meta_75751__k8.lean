import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75751__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (1096281980927 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (1015807 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (895 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 3 → Bool) : Bool := (23 : ℕ).testBit (tableIndex x)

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


def rows : List ℕ := [0,1,2,3,4,5,6,7]

def F : List (List ℕ) := enc2 3 4 (rowFun 3 fn3) rows

def c_Kw_0 : List Nat := [
0x843000108000410800fc0003e0000f41e03b0000001d0390700dc0003606a0d0198320000c41802f05c0b40002c0560a81482800009c1302504808c000000440841001f0000780e81c0000000d81a0000000c81800005c000160000540a013000000090000000000001102003c0700d01802c0500901001c0300500800c01001,
0x8000fc0003e87c0f61e83c8780ee0003b0000ea1d039872000000388000e00000006f0001b83686c0d6000000000d41a4340670cc000000000ca190318620c2000000600be1782e85c0b60002d0000b21602b8560aa000000540a61482885009e0002700009a1300004b00000000000094124000000900000000008e11822844,
0x8b2162000000b0000000578ae15a2b0000ab154000000a915029c000a614a000000a4000000000a314400000000142000000a013e2784e89c1360000000013426400098000000000000000004b89612a25049800000000000001242444808f11c234000000002304588a112220438000000000000010c214420831042044007f,
0x8000003786e8001b836c000001b436400000000360000001ae358000001aa000000001a834c690001a23406780019c33400000000330000001960000000000000000000194324000c818e3186280018830c610c11800005f8000000000000017c2f4000bc000000000bb174000000001722e05b80016c0005a8b400000059800,
0x800000000000fc0003ec7d0001f23e0000f71ec3d4000f400000000000000000000000003cc0000000000000000000000000001e400000000000000000000003c4780ef1dc3b4000001d83ac000001d400000000000000000000000007480000000000000000000000e81ce398728001c838c710e100000070000000000000df,
0x92f0004b89692c0004ac951292500009392624a00092123000488001210000000000024047c0011e0004748e11b0000000011a0000008c80023045c8b00022a0000011400044c890002220000000022043c0000021c4348610b0000008510921041c83000000000829040000000010300000000102202000800000003fc7f0fd,
0x9722e25c0000002de5b8b696c2d65a8b49682ce598b296400058cb1161000000001602be578ae95c2b6000000002b4564ac0002ae000ab0002aa550a98002a4544a8000000000a794e29a0000014c2960000014a0005240014828e518a280028850ca11412804fc9f00027a4f09d8002744e49c13726c0009a9342664c898930,
0x99e33a6700000000066c00000334664cc000000000cb800000658ca994000000c980000064800000000644c800031e6380018d31862c00000314000001890000000018830e6180000030a0000000030860cc100000060400000000600bf800000000000002fc000be97c0005ec0017a0005e4001782ee000bb0002ea5d0b9800,
0x9ca000724e400038e718e29c4386708e0800000700df9be37a000001bc3766e8dc9b80006dcdb1b53686ccd91b13606bc000000000000000035c00000000000000d6800000000000000006b000000000000001ab3546a4d4000000000d38000000000000000069800000000000001a534800000000346688d09a000067c00000,
0xa01000001000003fe000001fe3fa7f0fd80000000000000000000001fa3f27e0fb9f63ea000fa1f300000000000000000001f23e2000f800000000000000000000f79ee3da7b0f59ea3d27a0f39e63ca790f19e23c200000000000000f01df3bc774ee1db3b4764ec1d7000000000003ac754ea1d33a4744e81cf39c734e61cb,
0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004280000000000000000000000000000000000000021300000000000000000002124220000021000000107a0e41a83105a0a00000104a0840e8190280000081101a02,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021943085c00000000000000000000000000000000000000000000000000000010b21500000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P_0 : List Nat := [
0x8004dc888d540a43400136a2134d0290d0004d4880d2c0a4340013421f3470290d0004cc878e150f432000e4a1d38343d0c80023e870e050f43200036a1b35f43d0c800814868d3c0433e81885407350018d822826b024d4ca83860a0db24a2cd02cd54ca388128dda6c31b3b0e286c37effcd040134300cd140d34800287a19,
0x8009da6fd141856241c03700322401c3497f22e7c08a9ef7763808e9ce2367308c9ca95070e651c40d6675e42264d087c36a1b23e8713321ea1e8653aa250013b4dea270167047b1bf1ea6f47a1c739e714e69c33972a0e1cca3887250e8009daf21131ae8148680027544a6b60521a0009cd121ac814868002714466ae0521a,
0xa0462c638370030d25fddd8e238002cdfa2837a89c3599d790898e19cb232728e29cd236732541c338e73c8e9ce9947108fa1c4da88436a1b4cc878e4a1d4ea894004ed45201c8a8772268118a9890dc00c3497f22e7c5dd8e123a7388d9cc23272a541c39947103599d790898dea2723e871352200da86d3321ea1e8653aa25,
0xa6e44471916d0f4329b51080023a67d1780208e5c42495f74635dce0cb09a8392487d62a62527091634658371f90968a938a2338c8b687a194d48800011d33a8b8059c53f070cfb9c13ec6fcfa9bd3e8470fd9c943b43d0cced452000e322d37d3b51480034a8b0deced4520007da2b3793b5148000968a80391710045502913,
0x99a0dc7e425a2a4e6890e322da1e8653421f00047478a323f532ce18f93db2a4e41a001446d0419d45c67d1799b4601350706e3f33b5149a545871916d0f432000e211d3448c4030f93d43dcf30f53c63ccf08f13c13b5148fb4560002619b4600082496d08e589d00d473e34026a0e4942158b18e49a22d8c9920dc7e425a2a,
0x80030083dc2235004124b60472c2bd82b2f50a01350724a10ac58c724d116c64c906e3f212d1526e44471916d0f4329b51080023a3d51a00208e5c02495e5f216d7904a09a8392487d62a62527091634658371f90968a938a2338c8b687a194d48800011d1e68cc010472ec124ac2fb0c0bc02384d41c91c3ab1330a9404b31c,
0x86a0da86d36a214cc8780006e2268e40391940e46d0411740c4550291340847d0e000238710de1be38470037a3800411cbe0492a69484ca450dec78cf3113021b8fc84b4549d512a6643d43d0c9c645a001cc84c74c4751b9210547596681e19c0146a9dc1a6764689d71ae6e4004ca4445e51b0092fe30cbe8c12f6300bc8bf,
0x8201a207c6781e0003586a2cd47c77c159362fc0256982f2fa778bd9dd2f2770c09ba001329032281aa8f4030f708a3d4220f30863c4210fb456001000f85de8f00186b3281a4bf31a118c443606d4369c511a6643c0003711747600c3598b0d25f98b07f6221ac36a1b4da8853321e0001b88aa3a0061acc58692fcc583f311,
0xb7b164df05a86d4369a10fa6d4429a9100002f2464bfa4300a344168cf0580006a0d61a4b49210ae2fc025bb1202fa76c130010564d8bd9da2f27656982e0526e0c09ba04a47c004ca40088d662281a69040082b28a09c99ad706eb48168000508a1160241a29000082b29409c99ad9074b48160000508a11702419e8fc028d3,
0x9f90da86d39a244d087c8fa1ca1e864e322d0008bd121180dc914018693041accc3130e2c7049a032048308c86f418020e815601056d0815941eadc0caac0202b0020b14262bd0917f486574da8b33692a4e506d4369a10fa734480006a0cf2f2465220030de6143598b0d26198907262c2098a8794042c1030b740a2d1bc0af,
0x9a2462714fc50f4320006702b23a1306a24746ee9c6fb981926891884d41c714fc11c00e45c401150ee44c3811b41ac58c7315312c4cc286e48a4652223129e894941783fc8b91fada07cb381150f43247d0e26d4429a91026843e0006a02845088c1202b19e9180186b3301a4c131c12ac4c3991a00e45d1d91547444d1c91d,
0x84b4543ed15ced45343d0c91f4389d512a6d4429a91026843e9990f00019c0ac8c06f492105070685b653d7e17b46037c2300274c8dc249531ec0187c9ee3448c4e29f81e28c879a331ea8d025a2a1f68ae87a199da8a40002b23a94d2204c1aae65240051a61006883f5b653d180df74c8ddcc0c944448566a3e1ae6e6659c9,
0x800400689cca4b00c3d50c0f342e3c50b0f74063e5058fb45600015cca1aa688d004d49453d6d04146037d0706874c5f17e17b08c008249525dc11900021598485118c97329206a2471ec0187c9ee09a8392286f4a42647aa341e68cc78a323448c4e29f823801c8b88022a1dc898702368358f19e62c6398a98962661588981,
0x97b3ba5e4ee18137532ce1ca938c71916a6843f3b5148fb4560006a9a22361ad8924e00c3cd0b8f142c3e4f60f73d03d4f299e0146752619b460135251a54593b5148fb456002650d5056688d024d42c3c0030f93d63dcf38f53c83ccf14cb3872a4e30fb4573b5148001aa6882619d498028d08c733e318ce8c5336310d2a2c,
0x91b4a0131799604080a9240e95a04b9df18844e1f0261e91ec01879a171ea86078a161f27b4d024d05477cbf0092fa778bd9dd2f2770c09ba99670e549c638c8b5352209da8a47da2b000354d111b0d6c51278495e25690102548c3a167127778611128740987a47b0061e685c7aa181e28587c9ed340934151df2fc024be9de,
0x9df2fc024be9de2f6774bc9dc3026e91423d99670e549c64cc8788fa1c0da86d36a21a1e864e322d9da8a47da2b000355002063449480186f4921a4c511910233cff02a3be5f80497d3bc5ecee9813745e4ee4cb3872a4e306b3181b50da6d4420006aa06782c5d2898a0d000d8b0840de8343598c4da88436a1b0000ad14bc1,
0x8fb4560001599c33c680cd04d4a81b58817e23001c3400322e8ec8e9f92362103798e22a1fc8987e4cc8788fa1c0da86e87a1938c8b536a210008011486a62c94c36b102fc4600386800645d1d86f31c4543f9130fcc5d2891d3f0710fd11b4a01acc63c01e0928b3af50a2130f48f600c3d50c0f342e3c50b0f93da6812682a,
0xca938c47d0e2734489c511a6d4420006a8af41a00d2b15008c009220e67745fc249640d000d258f00de925e0a512322058b25319e7f8151df2fc024be9de2f6774c09ba2f2771cf0d34508f6659c395271977a3c1f27b8d12520968a8e322d4cc87836a1b9da8a4000d54008182606a4aa0187aa021e680478a001ee80c7ca0b,
0xafc4ae01c8c89322e2308d88422a1fc8987e63a6618d99462e62c8ea370d495426a54336378d08dc33e36cce8da730325d38df74a374d12524444851894f4508f5668215b4105039074023ed0711a5560355c01c6b6289b10aa2b4020ac9d2012824ab9d12ba6d51794b5b00f4151df2fc024be9de2f6774bc9dc3026ea659c3,
0xa6643c7191684b4553b51480041e81d0023044c88d1504c3469640391b0f646436b1430cc40bf06800645d1d91547444d1c86f4701acce9c51f070c719c11c46fc709bd1c0f207d3ba1ce948bea442a647d0e26a4409990f06d4369d5129c645a0010023044ce648e2fd092960030f70d23d4338f30cc3c4328fb456001078f8,
0x9de2f6774bc9dc3026ea659c39527187da2b9da8a4000d541e81d002264541312d0072362208c8826306458b98b0d400c8ba3b22a8e889a390de8e0e18f73823d8df8f537a3d0e28e50d25fde18f17923e5dd8e649a5a92997c48a540230020929617e2575de8f08ea371f27b9d08d5730325d38df23e871372224da88436a1b,
0x8694ba9248ca0719e7f8151df2fc024be9de2f6774c09ba2f2772659c3952718000d53841bd2e00723a2288d88822e2308c88222a1fc8987e6306458d99462e62de18f123e871372224e288d36a2138c8b40020745493035a5b00c3d50c0f342e3c50b0f73d23e4f69a049a68d2ca3129eb6820a22242b341082a3be5f80497d,
0xa2725eb501aad005682087a011f881081a062128388daab01aab808ab0026ae00e355136d705195a010564e90094120a8ef97e0125f4ef17b3ba5e4ee18137532ce19573a2574daca938c3ed159c645a9cd122714461b50dd0f4320006a8af00a9780391b0f646436b1430cc40bf11f4389a91026643c001002262384488a116,
0x91700400002a5e6c02a0ad0082b2748ab9d100e6ccae9b5012824151df2fc024be9de2f6774bc9dc3026ea659c3952718000d556e2bd2f8061e21807985b1ee1607a8565f45e97c1755ee5bd288f349e3c92625b78e665e29950d400c34a5d22e8ec8aa3a2268e48e9f90de970e18e377439d221555de8f07ca0b0989691593e,
0x8561e6128788475f05d57b96f5e65817895a1f282c7da2b0000ad052474929352704d4c401c8e9f92362408b88c2322083798e22a1fc8987e6366518b98b23e87287a1938c8b536a214e288c0020745a1ad308082b6754ac9d42ae74cae9b5012824151df2fc024be9de2f6774bc9dc3026ea659c3952718000d51629812b20c,
0xa3a2268e48e9f934a8b276a2938c8b538a2323e871372224d48813421f4cc87836a1ba1e8640002b40082115a0a45a1a8372652e4120012f80b811ca80f400cbbd1e04b4543ed158004009152704c1e03c87b0f84c8364d124b7465cdcc15409000977a3c08e5a47c8590968a8002004568b522a4d49c1317b26300c3dc2e8f5,
0x9086be291ad0a119e7f91513d5aa0d0151df2fc024be9de2f6774bc9dc3026ea659c395271938a2300035558803400820aca6601468cf71a13da67cf619d3d63e1320f70ae3cc2a8f10a8bd93199b4601353124f1e4f14c9b1a12046803a4c1e292074a461d0910731190daf08c83be30eef0c1bba2fec40bf06800645d1d915,
0xa2847a8388d20a22481c83b62154d7852b5b144568041594cc88890acd04282486a011f60080000520055ce82b8036ad00bab302aac0092ac020aac06007366574da8094120a8ef97e0125f4ef17b3ba5e4ee18137532ce1ca938c47d0e2714469b5108001aa80856a6711a46124b1a32c1b93286b4c28b0a2ad707282c88a06,
0xa254e288c000d52b21ad350082b627cac89e2ba6d4ab9d015801057a68162980599b4012824151df2fc024be9de2f6774bc9dc3026ea659c3952718000d56ae9a52fab60340006a8af4d001c8c88e22e2308d88422a1fc8987e6366518b98b0d49548ea3709a951d38df34231ccf8c633a314cd8c446253dcc0c95b4104d1252,
0x9191041bcc71150fe44c3f3c933ac6cca3173168388dab80368a49bad206081884ab002489c97ad0056810823581408bca5ad807a8308c36014e010000031fed5d34a024ce2b0020af4d02c5300b3368025048073660a8ef97e0125f4ef17b3ba5e4ee18137532ce1ca938d3b51484b45471916a6a44047d0e50f4329b510a75,
0x8092fa778bd9dd3026e8bc9dc99670d0126715801057a68162980599b49527193421f00035437a6c4ba1a0019174764551d113472474fc86d43743d0c9c645a001002260d41b935a575fa5f47c9ee09000826a5408e570cf8db342344ce8cf336339ce8cc74a375cf8d24903a4d124f77c6218a87b23401c8e9f94a63e88b88c,
0xa024ce2b0020af4d02c5300b33680250482a3be5f80497d3bc5ecee9793b8604dd4cb38601cd9ca938c47d0e26843e9990f1c645b43d0c8001aa1a5370082b626cac89a2ba6d4ab9d015801057a68162980599b4012824151df2fc024be9de2f6774bc9dc3026ea659c3952718000d56aa9b439118492c4cc28cf3fc0a8ef97e,
0x80400000c7fb574d2809338094120a8ef97e0125f4ef17b3ba5e4ee18137532ce1807366ac0090ac0082bd340b14c02ccda4a938d3b51484b45447d0e1c645b43d0ca6d4421b50da7544a0006a95b4de01c8d8732321b5891826205f91292859c0988e9f92268e48aa3a22e8ec37a6c4023f1aaa6d556030020000063fdaba69,
0x9b495271836a1b000355382575fa5f47c9ee09000826a5408e5a8cf8db742355d28dd49896d1794b4564f96c03d5a80d50611841043db00a86b828d0711b57006d298fa792674cd8ce33a33cd08d173e348d124e6261cd1292859c0988d0072322098b98b0d400c34a6e23a7e48ba3b22a8e889a390de9b1149375a40c103109,
0x8d54e00006b2da4e60146783a1a20dc69a415b05296b14544448566a3e1ae6e46aa700013291422c45c80015a72204020e82ac0202b0022022022c4e98af3a2d584e8b336800002ca82ae9c4041594d456d3786a0061a53706f4d855ce80ac0082bd340b14c00250482a3be5f80497d3bc5ecee9793b8604dd4cb386574da8b3,
0x8cf47e34520025298b693982729c8c44c22f12a8b44822910846803b8446a4644720e23882889b62154d785295a01055d3898137435cdc82937132ce1ca9364c74cc31f33844c3f1150fe45c4631b328474fc86f31cc5cc58d54e047d0e1c645b43d0ca6d4429c511a7544a9cd120000d65600295c4e8014698401a20fc6783e,
0xada4e6604dd0d73720a4a22311308bc4aa2910932ce622d4c246803a0e23a81885119394018d831d330c7cce1130fc4543f917118c6cca11d3f21bcc73173163553811f43871916d0f4329b510a714469d512a7344800035ca94ec3f15580f4003f4591b100c6c2541b56aa270ae2740001acac0054ea0b9691361a401415001,
0x9573a2ae00e2b6034c74cc31f33844c3f1150fe45c4631b328474fc86f31cc5cc5807366574da829370604dd2da4e635cdcccb386aad3b8b33692a53b0054ea47d0e1c645b43d0ca6d4429c511a7544a9cd120000d656057a780082c4070af01a2b406000164aad3b82e5a44d86900505400467a3f1a29001394d04a531c2235,
0x8f1084bd8b72ee2a8120010472a23e4f73a11aae64640fb45612d154ed4520010422248a8a92684c3469e8172d226c3480282a00233d1f8d14800a4dc0d7372355380009948b11422e04c0913c80104a5301394d0569c91889845e255168904522108d0077088d48c89341c469061174023edb10aa6c02a0010002b4020049fd,
0x91d3f21bcc7117118c6cca1150fe44c3f3173168b530acd47c35cdcccb3872a53b0fb45612d150d54e09b51091f4389c5119c645b43d0ca734489d512a6643c00035a074101307c27c00c3dc290f50cebd4b1afd2fa92c783c131894c7d3c933a3ed159c645a9d512a6d44200035a071f03c0790494f60187b8571ea11079843,
0x91f4389c5119c645b43d0ca734489d5128d54e09990f0000d681d0404c4fa0187b8571ea1117b1695dc540230020929ec79a151e2850692425a64c9be0b83469e92625b4564e5bf8ba2fc024be8c12f6301c294c2f28d8c09ba488399dd1806221b91191f0489e41394d4622618f99c5b49cd1789563a6611488423401c8c882,
0x86b2b02c53f00a3427b4cf9ec33a7ac7c27c3469e8cda30488399dd1806221b92625b4564e5bf8ba2fc024be8c12f6301c294c2f28d91191f59a8f8c09ba0489e41394d4622618f99c5b49cc6b9b945e2558e9984522108d0072322088e9f90de6388b88c6366508a87f2261f98b98b45a986659c39529d8d2a2c9da8a536a21,
0xb8529888c8f8244f209ca6a311308bc4aa29108468039191048b530a09220818858083aa568041573a6ac80b2b1028c74cc31f33844c3f1150fe45c4631b32893c793c532a474fc86f31cc5cc595d36a604dd2cd47cb69398d737332ce1ca94ec3ed159c645a9a91026843e3553811f43943d0ca6d4429c511a7544a9cd12000,
0xa254e68900006b2b0021400a22b4021ad1072ae74001000012430039b32ba6d5580120012a0ac00415a81d3f8061f217c7a8561e6128788475f05d57b96f5e65817895a1ee8282627d4903a5230e877c621de18462a1ed8987344e4a5129225a20a56782449896c692424564e5699326fe2e9be0b82fc024be8c12f6300bca36,
0x82b4e48c44c22f12a8b44822910846803b8446a4644720e23482889362154d785295a0108047d9573a00080031d330c7cce1130fc4543f917118c6cca11d3f21bcc731731601cd995d36a0a4dc181374b69398d737332ce1aab4ee0153aab402eae00d8ac0082c53f0af4f02ccda4a94ec47d0e1c645b43d0ca6d4429c511a75,
0xa704d48813421f4cc8780006b2b03e14280209258c239505e813d778430968a80024a48a13079a84004124b18472a0bd0272ef08412d15000494914260f15060082497208e5417c05c5de11025a2a0009392284c1eaa08030f50ac3cc250f108ebdcb7af32c0bc4ad0f74143ed1580001291d24a4d1f01354080104a5301394d,
0x97e0125f46097b180e14a617946c88c8facd47c604dd0244f209ca6a31130c7cce2da4e635cdca2f12a8a44222d12132ce191a00e46449a0c232021402b70322b0020b14fc2bd3c0b33692a53b31d330474fc86f31c45c4631b3284543f9130fcc5cc584b4543ed159c645a9b91111f4389b510a7144743d0ca734489d5128d5,
0xd0f4329b510a714469cd120000d6561430020925e0239565f4191788481ec01879a841e2a0c7aa8209aa05258f0782631278f278a655288f378e665220e67746018886e48c3a1de1846261cd129236f22c101902558041240e977c6218a87b44e4a5688274983c5e1191632221159385aa0c4670051a60f06883b5b2521c10be,
0x8095107b8d100a09a59cd09ed33e7b0ce9eb3367a97a8539da8a4d2a2c000929140f950e7b8d100a09a59cd09ed33e7b0ce9eb3367a97a8531f0a151488423401c8c8934184640428056e064560041629f857a7863a6608987e22a1fd258f07826308b88c6366508e9f90de6398b98b1666d254a769da8a4d2a2c23e870e322d,
0x8072322390511440a4155a81855c0445700415a7f18e99863e6708987e22a1fd258f07826308b88c636651278f278a6548e9f90de6398b98b1666d0c09ba59a8f96d2731ae6e6659c316275254a762ae275ab89e2b0a1825a2a1f68ace322d4dc8893421f4d48806aa704cc8788fa1ca1e86536a214e288d3aa254e68900006b,
0xa89004124b90472b6be02f2f30963d8030f35083c5418f5504135408f950e93078a461d0f08c8bbc308c64443130e68ac9c22524492074ad5064b3c11bbe31034002b150f634c1c0cf06c89c952d7282dec59b8017a9107317e012ee8c017d1825ec603110dc5e51b38529888c8f8244f209ca6a311308bc4aa2d1208a44211a,
0x82529809ca6a311308bc4aa2d1208a44211a00ee111a91912e83944ada4e6604dd0d737332ce1ca94ec474fc9171181bcc71150fe44c3f31f338c74cc31b328c5cc591f43943d0c9c645a9b510a7544a9cd1227144600035a8a00000c8d00523601cd9b62152ae00d8ac0082bce90095102c4ea15850c2ccda4a94ec00035a0e,
0x91d3f21bcc71150fe44c3f11f4389990f06d4361ad4550f43271916a6d4420026520062ca34028d105033d232d125e0a800827266b49210d34820948fa260f6888372291080a4dc2cd47c35cdcb102fcc50c30680061bcc70d54e09a91006b5141b50da6d4429990f0009948018b11b518020ad89b2b22680015c2acd5545a79,
0x9bd1d4f047784b45471916a6643c1b50d86b51543d0c800400c5d7704c494a40762061027090391800e455029134081b8018692fcc45471171006f4751bf1d6f047791d10a47d0e06d4361ad4526643c71916800400c5d2511a51e01c8c86d22a1ac8986a23e8700020022c4708d31151c01c8c86d236a318817e0d000c8ba3b,
0x8225a24ad6a93a59e4906aa700003591222645409d490041620585781115a0415990e55e40d569004121610284c4061247b0061ea1587984a1e211d7b96c5e6579789581f68ac000051643e12324849812548a4b34634dcc15473e5902400208e541220e67745fc340030de8e0e28ee45020ce19f33827c88d28f23a214df8eb,
0xa4d11693848a490fa714fc04b45543d0c80000a2c87c04c624c518c31b4584754a00519e0e8688371a60b96c1475ac4fd6913004800413a9245c2511608f4562251387c44a1d015a0d45020c149b81ae6e58998562a6258c9926346598e19a1aa9c139a244e288d372224d48813421f0013298b86f236a4c028d105034c198cf,
0xb7a168bc8262042065f9092ae02235538000950015241a31ee11c138cf15ea5c028d305c33c1d2d2260b60a38d106eb589f8d54e00006b22d4528bc12a960082bc088b102c2b4082af206acc872ad2008143d20910e80c3931330ac54c4b193249b91126a4409a10f80000a2c83791952a5c42300274636024a913448c523875,
0x8494044015601015801057a991ae6e6659b71666d06aa7000060254005160921231a31ee11c150271a0a689637a16889c6697e012e74ae97d3b65eced1793b2bc8260d200a810818cf52eab8088d737332cdb8d54e0000c04a800a920d18f708e0a8138d015ea640415b3aa564ea15d36a000044a82ac2c54c0cd44c4b1ce95d,
0x9850dc00c3498a7803c1252900526e16d2731ae6e48b88062ca36659b75de8f1008fc6aaa2caba712ba6d555a771666d025a2a1f68ae87a1923e8713aa254e689138a234dc889352204d087c36a1b0d6a2936a2138c8b400180950014580f8098a6c0497d3b65eced0d200a33c1117f1625e457acf248de492a25194e6cabaf0,
0x8ac008564500af022d64822af206814262f32bae7066a262565ecec1793aeb40140d05340980082b29e8c06fba62f80954b22e1ba8a0693a42eee78b1046004125488f600c68918a2c5289404b2470ea93445a521329243e8f54683cd198f1464714fc11c00e4654a91b5264543b9130e0c78cf31c334c68cb319324c54c4b13,
0x9b55569dc599b49966dc7da2b38c8b5372224d48813421f0da86c35a8a000602540051603e14e8072268108ea0e232a548da930dc00c3498622a1dc8b88023e87036a1b0d6a2935220001328028b262e134de314538024be8b92fe2c5bf93b6f2495158d644a329d096b73655d7b0585e01250410f404401ae0a3558040ad008,
0x84c3dc688051a13da66cf519d3d667cf61c645a9a91006b5141b50dced452695160004003e43729e0082b4080af022ab4802af20680c24a050983d8030f50ac3cc250f108ebdcb7af32c0bc4ad24c1e292074a461d0f08c83be30eef0c18680061bcc4b145386f4703ba1ce910aa84c536bbd1e31651a8047e35551655d3895d,
0x86d4361ad4526a440002654a9628a80039150ee44c3811d41c4654a91b526c54c4b1330a1b94f04c3dc688051a13da67cf619d3d666cf50f853a2c54c117100c5946a011f8d5545aab4ee55d3895d36a2ccda0040012a4d84cb36e47d0e26a4409a10fced452695160000106000100653e581240e95e4135df18744c9ac34003,
0x91f4389a91050f4321ad4506d4363553826643c0026500709868c79aa23dc134b01a2014bc82699f3d8674f599b3d53b5149a5458000d02274923e5509ee1f0018d123109a8387aa341e68cc78a3238a7e08e00722e20089870236a4d8b18e626614370030d26188a8771ee71c8c9ca9da8a47da2ba1e8648fa1c4da8853421f,
0x8954622618e99763e66de30f37903e9148844a05e12917d62e628240027803c023950494a117d0615de10d6d273488399dd17f04a47d1106e6205f966a3e1ae6e57e2571f2a85240e977c61c3400344c1ec8d00723a7e48c9ca22e1e08aa3a0de62489876628a80d09c89506cd0711d38c8b538a234e68913aa254da88425a2a,
0xa441ccee8bf82523e888373102fcb351f0d7372bf12b8f954292074bbe30e1a001a260f64680391d3f2464e51170f04551d06f31244c3b314540684e44a83668388ea734489d5129c645a9c51184b45447d0e26a44143d0c86b5141b50d8d54e09990f00099401c262281eaa8c7924e2e6f14c9ba21b2c684822c4f209ca6a2f,
0x80344c1ec8d00723a7e48c9ca22e1e08aa3a0de62489876628a80d09c89506cd0711d1aa9c138a234ea894e322d0968a87da2b23e87135220a1e86435a8a0da86d3321e0013280384c1e48a15227904e535178954622618e99763e66de30f37903e9168904a05e12917d63664c240027883c82395049ca097d0625de1116d273,
0xa2b38c8b536a2123e87135220a1e86435a8a0da86d3321e0013280384c346a94028d305c33d232d226c0a8008d148009ca6a2d1208c44c31b326c7ccdbc41e4f207d24e2e4948be84800411ca82f80b4bbc210f000c3d551829370b69398f738e910733ba2fe0948fa220dcc40bf2cd47c35cdcafc4ae3e550a481d2ef8c3868,
0xd0f4321ad4506d4369990f00099401c260f254e028cf9e533a790cda3034a8b276a29000680261a21eaa98a82ef088118010f400c124b20f150692c783c1314e7869b161088a1520f35443dce3a441ccee8bf8f954292074bbe30e1a001a260f64680391d3f2464e51170f04551d06f31244c3b314540684e44a836612d150fb,
0x8e67745fc340030de6258a2a09506cc25a2a34a8b276a2938c8b53321e0d6a2836a1b4d4880004ca00e131540f07826292528362c21078006450a907b9c7488399dd17f1f2a85240e977c61c3400344c1ec8d00723a7e48c9ca22e1e08aa3a0de62489876628a807aaa6346a94d09c89506cce322d4da8847da2b23e87135220,
0x8475ee5bd799605e2568262a81f2a85260f14903a5230e844c1ede119077c61dde18323401c3400322a8e88e9f90de6248b8782261d98a2a0232728d09c81ee71e541b31f68ace322d4dc889352204d087c8fa1c0da86c35a8aa1e864004ca00eaa4aa39918c1200119e01411ca819d3c4bbc218f254e68d5299b460684e4244,
0xad326eb549f0d54e00006b2294560ad560030dea4c34983234a3dde8e84965a12395a5e81397804762ca3436a1b0d6a293421f38c8b4004ca40013478aab00e455029134084650391b5261b801869314f007824a2ce4751a2f50a045c4011f4381b50d86b5149b5109c645a0026531709a6f0df1c21eaaa8030f50ac3cc250f1,
0x86d4361ad4526d44271916800994800268f81ee0ac8d2b04704750706e0061a4c53c01e09294791b55c7147231651a6f4701bf1c2704711c31c61b50d86b5149b5109c645a0026520009aeed112af2fc1a001b110dc1bd49a6643c1b50d86b5140026531744446d570092fe2b8be8ad2f62b0bc8ab0006010037755a90869833,
0x82a00209c9002523e889578f600c3d5551c31c66fc709bd1c0ee873a442aabbd1e029370b351f0d7372c59468f15569b91106d4361ad450fb456719168d54e0002652006ec134790f85629246782c0dc00c8c8815a64dc3498a40e149140ed7803c17a9683887e92528f62ca34d18c9444abddd0e748855577a3c73231cd0203,
0xa200da86c35a8a00132801b7609aacc0415714c5645215b144d808b35e222d6883a0c12482846a06102460039150ee44c3811d41c46d49b1c334c68cb315312c4cc295d36a45c4031651a8047daab4ee2ccda4a936001d5491f4389cd122714469a91026843e0026500309a1bd5908863063d15aac0d000d140830dea4c8d2b0,
0xd0f4329b91126643c000041801f02c0acab601055c5315914856c5136022cd7888b5a20e8304920a11a818408000065718bb1b63a4655aa904963c177a3c7826287ca9e0d000ce322d4da88436a1b0d6a280020062e130372b42c0bc8252481d23c958bbe30e3e54f0680061bd592011f6aad3b8b33692a4d800755271916a6a,
0x9b859a8f86b9b94921f52709148a1bd8898149a22d8c99248e1d5280963447e8e29f81ec0187aa341e28c879a3323801c8cab56386698d1962ba6d48a87762a6248b880236a4c89870626614372b409aacdbbaad62ca35008fb5569dc599b49526c00129f00eaa6659b71aa9c025a2a1f68ac8fa1c4d087d352204e288d39a24,
0x9075604180129f1666d0ae9b59526c003aa99966dc000083003e103ab73b63480297c0123441b97f1785ec5d8cf074b589fb80280b60a382400209d4902b2425e51b22e1ba8b06c2251948ac6b22719a88c64ba42f2e88ba39b2b2e84b6b9d2bee64a9afb0c61200120d22a11cb82b7032be42e8ac00882c888af3a4d7c52029,
0xa4d116c64c92470ea4700391956ac70cd31a32c574da9150eec54c491710046d499130e0c4cc286e56813559b7755ac5946a011f6aad3b8b33692a4d800253e01d54ccb36e3553804b4543ed15a6843e47d0e26a4409c511a734489b91126643d43d0c8000106007c2b80082bce88ad4fe5580415956c0154e95b1442c40a35a,
0x980572020ada112ae740acab615801058a1315e848670051a2760bd0092fe2dcbe8b61a60b9be1315a44c01200104ea48159212f28d9140d244a329158d644e335118c973c595cd9597425b5ce95f73254c2400208e5857a85140eadc7b0063447e8149b859a8f86b9b9494a3ce29f81e28c879a331ea8d12487d48a1bd88981,
0xb1330a46ce61193952a0e191d462714e69a339247d0e26d4429a91026843e0026586f5747b8d12311f0ae0e29f823801c8cab522a1dc89870236a4d8e19a6346598a989626614372b409aacdbbaad22e2018b28d4023ed55a772ba6d4599b4004a7e549b000eaa6659b79da8a687a1923e87139a244e288d352204d087c00008,
0xa77166b0c002ab5886d254ac20002cd619b000eafc004a9584ae4c0abe00002160a3e1aa9c06babd000b35602a9996aec0000757e6ea65abb0006055f1b9996aec000d757a6e265abb0000a55e00722e8ec8aa3a2268e437aba23a8c48c9ca38a7348d9cc346726541c323e870004cb57601c8b88022a1dc8987062c6398a989,
0xa1e0004696491e010b055c2c700083d640041620745781c15a06c59ac3000ae1638041620585781115a0415991055e41556902410219020794041c58c18f6286198918223001c3400322e8ec8aa3a2268e48e9f9166b0c042c14dc889352204d087c8fa1c0da86c35a8aa1e864e322d000468372c61fc02160aab588001002c5,
0x86f594000342cb526c58c711a59332d5da6d44200037aca00411cbd8492a4bf4342ee08c3d8030f93dc6891884d41c91437a521323d51a0f34663c5191c53f0470039171004543b9130e04650631e33cc58c7315312c4cc2b113021b96304b45483d6420058a3ed15ced45343d0c91f43802160a7544a9b510a6a4409a10fa66,
0x873234b25892ce0008916b0e638c8b5dd2cd0009116a86e234b25882cc0008896a1904dc888342cb000f096998f4dc888342cb000c61691874d4880342cb000ef9689864d4880342cb000c51681834d087c342cb000ef1679824d087c342cb000c496717f4cc878342cb000ee96697e4cc878342cb000c41660030d6a2836a1b,
0xa2810612d152485b23ed15a445aa9316da465ae021609c645a1a165a71446469648255b80a55e0d757a8a96d18157cb35602225a89b51080015ec5c7c2dd23eb35602225a800012adc1e271916bc25a6001262db11046964b185a4001152da1d271916bbe5a2001242d90f646964b145a0001132d81d071916bbc59e001232d7,
0x8295780956e18157c00105a2c1a0e1170281010b05232d7498b6d242d91f2b780004d5bea84d09ed490b65132d89da8a4000f95bc0082497208e56d7c05e5e612c7b0061eaa0879a841e2a0c26a8140a415570114963c1e098a49e3c9e2993634241161437002f4bf0092fa2b4bd8ac2f22adbb1204144515a81804c00415aac,
0xae300a34c1c0d1050b5ca32d125e355380d757a8996c00045a33815ae200209ca102b26cb581c2d305c348028cf4245fc613845c03452020a228ad40c229108c5d6e8295780956e0d54e035d5eca958483d6411a5923e56f00858200057a2c5c2014699ff19e7f81500104e50dc00bd2fc024be8c12f6300bc8bf1aa9c06babd,
0xae219e7f81500104eb90bc8bf70a308bf2e3458b8414abc04ab7107ac80002bd728291a49096812d5a64cd1488462eb75bd8b32fcb8d0290555c0446babd1aa9c1132d8010b048d2c91f2b78000af04eb900497d15a5ec56179156dd8900260020ad710cf4248b17098157c8896a2cd5800a55e0255b92a5610d54e00005797e,
0x8d54e035d5ea245ac5f97600858200056aed0126055f1795d25ed7517d5d6000bf2ec15add9740002fabac563765d0000bdaea156dd9740002f2ba4902cd5808896a0265ce001bb2e80020956e0295780ad7300004cb9c028d3066344140cf48cb549f229558b44978d54e035d5e8255b88896a0295788a96d2265b000015ae6,
0x8b05dc0082497808e5597d0645e21207b0061eaa09278f21e6a1078a8378a64d258f0634241e098a4585098b0844a23cd6b0364504cde399719c01569242638254698241a208d1714959c499c10be6f22c1061194064095b81955804025a2a09ab7d232d71f2b787da2b488b54e322d4e288c342cb234b2536a2104cb9d39a24,
0x800782be8192d45ec00068af9062b517b00019ebe04211a5928a17a80062cbdc9e22a5b409973b7f5e80016a2f626809973b7c5e6001142f51745f9762095e4001bfaf41705f9762065e2001be2f322002160ab25e000104af221602160ab15de001032f102c2c177000564bc00a0b05dc00158aef0082cd618af5ca2b576800,
0xadf49ec0c000f56083c8e322d78ac080024f60664c342cb4e288d8d301000f1581090234b2516300000c698094204cb9d6b2fd0008b18028409ab7d222d5496bf0000f35fea0c26adf488b5525afc0003c57f0381a4bec002d65fa3c0e322d782be80024b5f80146babd1aa9c068af919ebe0000d25f6628342cb4da8858b2f7,
0x80209ab7c25a2a092c2023b09000c28b4a4c5b6bdd8380008ec24b1a4b5f8bd183000092c202ba095e43d9828005eec1c292065e23d9828005e8c18030fb4563e56f0f15fc3cd7f8f56080007b3055049116a84d]

def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 11 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 fn3 t → 5 ≤ t :=
  size_of_unsat2 3 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 4 6) (rowVec 4 7) (by decide) (by decide)
    (rowVec 3 0) (rowVec 3 3) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 5 14) (rowVec 5 15) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 7) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 8 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 6 14) (rowVec 6 15) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 15) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [1, 2], Gate.mk GateOp.and [3, 4], Gate.mk GateOp.or [0, 7], Gate.mk GateOp.or [3, 4], Gate.mk GateOp.and [6, 8], Gate.mk GateOp.or [5, 10], Gate.mk GateOp.and [9, 11], Gate.mk GateOp.not [12]] 13

theorem upper : HasCircuitSize 6 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_75751__k8

theorem PEqualNP.Outside.V_meta_75751__k8 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1096281980927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1096281980927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75751__k8.upper, PEqualNP.Outside.V_meta_75751__k8.lower_0⟩
