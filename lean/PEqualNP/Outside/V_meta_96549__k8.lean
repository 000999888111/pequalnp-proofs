import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96549__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (23038572702040257987481084251239554911 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (1519144635194619903 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (369047551 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (5431 : ℕ).testBit (tableIndex x)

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
0x4000000000067800000000000000000000000000268000000000000000000001f400000007a00000000000000000000000000000033a00000001840000000ce000033600000001f00000f300001ec08419a0cc800000000001a84cc00000000000000680000cc02542640b807900a400c01a001004001000d000800c01e007,
0x400000000000001f200000000000000000000000000000000000036013a0d786b80000810000000000000000000035a000000000035808007c06ac0001390d502600fe1a90d400001ee0f60d384e00fc13700002e826c1a60d286900541a309a83d417209704b01880001a20d0868033e00000000000000000000000000000,
0x40c81bb0dd000000000004106e428414105f83f00001b8000013836e000000000017c00005e83ec1f402205e02ec0c609a00006d800014009f84f827a00000000000000000000000000000000000000000000000000000000da86d000000000000000000000000000000000000000000000009e00000001b309d86c8362099,
0x40000000000000000000000000000000000000000001c10000000000000000000000014402780000000850e000000000000420000182000000000000000000000000000000000000000000000000037e043000000000008300000000001be0de8000000000000000000000001b80000000c000000000000000a186f006c065,
0x408e05100003181fc04602287283920000438000292068033872000000001d000000003000005200cc1470a3000000000001c80001fa00001c01101360860e3871838a1c4000070c0001c202803141880c306100000000000000000000000000000000000000000000000000000000000000000000028a0000000000000000,
0x43a800000000000001d30000000000000000000011006c0e905342981d1000000000000004e00003a01010a58000000000000000000000000000000000000000000000000000000000006b035073c294100000073800000000007340000000000000000000000000000000001d80003980ff034872c0000000000000000000,
0x4000000000027820a000000000000000004e8000000000000000020800008185442a01d500000000da0520a78408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029c00000000000000000000000000000000000000000000000000000000000000000000,
0x43c0109084077c2ac000000077820e1550ee800020c1dc00002841400c8063827c0001db0ed07643b00000000000000000000000000000000000003ae1d6000000000000000000000000000000000000000000000000015400000002a600000000000000000000000000000000000000000000000000000000000000000152,
0x4000000000000000000000000000000000ae00000000000000000000000000000000000000000003d400000000000001e90f400002b61e700000000000000ad00000000000000000000000000000000000000007982b20000000000000000000000000000000000003ca0c90f204282b0000000078c3c41570f08000000000,
0x40000000000330000000000000000000000007d8000000000000000000000000001120000b1800000010b000000000016206580000001f50fa00000000000b085800001f300000003e400000002883e2000000057c2bc15d00000001941f0000000000000000000000001ef00007b83da1ec0f580000000000000000000000,
0x40dc00000007f03f61fa00000000000000000000000000000000000000000000000000000000000000000086000000000000000000000000000000000000000000000000000000002ca000000000000000000000000001f9051800000000000007e00000000b200000000000fb800000000000000000000000000000000000,
0x40ac00000000000000000000000000000000000040600000000000000000000000000000000033400000000000000000000000000000031087080800000000008044001670b300000000480000000000000000000000000000000000aa0000000000000000000000000000000900f03fe10d0ff008c0a805303801bc0001fd,
0x400000000000000000000000000000000000000000020800000000000000000000000000000000000000000000000000000000000000000000081c0000000000000000000000000000003d1030000000000000081440800000000000000ce00000000000000000000000000000000000000000000000000000000000000000,
0x40000d310a0000000000000084c00000000008482da11400005b014a00000008440000d210805ac00016a00005a41a216810783400000a402c000000020e089800000000008901c4000000000000022220d02480000000000450440000057067843c000000000083041620a104800000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000021600008540000000000000000000000000000000000005c4000000000000000000000000000000d4000000000000000005c02de000000000000016e08b000000000000000000000000000000000000000000022a0000000000000000,
0x4000000000000000021f046000043c00010e80002f021c0000000000000000086c00000000005dc00021a05404741b000000000002ec05a10c8860000175000047000008b08d800014e11a08c800000000003905d000011806b812800000000005cc0b217206b000000000010b80f81aa00000000000000a608b8000000000,
0x42f607300d800000000006d00901b200000000000000000000000000000000000000000000000000000000000000000000000000000022a11488a0000000000000000000000000000000000000000000000000000044e226000000044a0a90000890446222000047844217a000000000017911000000000000000000000000,
0x400000000006041c018000000000000000000000000000000000000000003a00002fe00011980002fc08f00000000000000000000464000118837c000000000037811c0dd000000024c04b118049445e22e00002b00b60dc000000000017d04688b424812305580000000000be02a8244121116036c026000115848023e000,
0x400000000002440ec01d000000030c000000000004a01c000039000000011c817000009007180000000000000000000000000000000000000000000000000000000000238000000000018500008dc000000000000000000000000000000000000000000000000061000000000008d846a075000060c468182000038815a0e1,
0x447e23e00002c800000003c017425200000002c4000000000000000000007384a000000000000000000000000000000000058000000007701f88f400000011e0000000000000000000023b00002bc0000000000000000000073039400002011d000009801f0c4000000001e000000024e00000000001240ae0158000000187,
0x400024c0000000000000000000000024b000000000000000000004942490000000000248123891848a244000024c000000016010048600000000000000000000000000000000000000000000000000000000000000000242000000000000000000004820000000000000000000000000000000009000000000000000000000,
0x40000000000000000000000000000000012b00000000000000000000000000000000000000000004aa000000000000000012a0000000000000000000025300000000000000000000000000000000000000000009480000000000000000000128800000000000000000002500000000000000000000031224f1270934000000,
0x41e00ef07704b01da0b309583b0322190000000000000000003ac25426713303a831e18e13289900f218d074863004e18b0168000000263005862804226204a00144c226012f800000025e12e89704b6000000096800800a008896404c0e8007002402a00000001344b0257000000000000000000000000000000000000000,
0x44f627a00000000000000000000000000000003005c27913c09dc4ec27513a00000000000000000000000000000000000013989c84e200013809bc00026e0000000000000000000000000002f02d43281930c909b416812f09704b44d800000000004d600000009a80002691340000000000000000000001900c005c02c014,
0x400000000009fc262000000000000000000000000000000000000000000000000000000000000000000b700000000000000000000000000000065c000000000065800027e13e800000000001402d80f40000ca818000000002f84c008203301900bc0000000000000000000000000000000000000004f80000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a001e20000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x45082831410a0400000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x450a0001d60a2849062814280007542891301eec50800015a8a204be7bb142000036228712f1eec5080000518a184ae7bb1420000c502851261888486314107989449a0060260d204306271271c7800803a0738df045e6290c41d4812606e12c8ec047278613082884ba61b122187448a61f123188448e62b1248000f76284,
0x456618c158862c55e18a38f0010ea409315a8a200007872e80a144ac628142800079229412a98a050a0001e10a4c4a8628142800077c29212998a050a0001de8a444a4628142800077429012898a050a0001db8a3c4a0628142800076828e12798a050a0001d90a34310628142800076228c12598a050a0001d70a2c494628,
0x414202b2e80a1454e2950d88a1c75c28b0518a187542893dd8a107922940001e1c55229601512c00700a4000068800209f01206a44e01a713706944da5b303706bc1d01ad01306ac05871e0021d481260a1015974050a3ac145028c50c1b11438ea85127bb1420f245280003c38a9c52a0f1156882c55620a154882454e208,
0x40021a702206940621a301712d003e0a4000027c0481a913916cc0a41af07406b404c1ab0161c7800875204982840565d01428a9c52a2a914b06c450e3b1146028c50c3aa1449eec5083c914a0000f0e2ab14b800434a0390d180b896601d052000013e0240d489c434e26f2d981bc35e0e80d6809835602c38f0010ea4093,
0x44b878714c00004fe29612d9e1c5300000bd8a544b478714c00000de28500086a408a1a701906940621a301712d003e0a4000027c0485b30298ab01e22ab14b8aa452c2a714a82840565d01428abc3141ab0160ac43161ad0131c780082b30c606bc1d075204986c450e3b1146028c50c3aa1448ad45103c914a0000f0e298,
0x40744b7057029001606f1429eec5082b214b8ec851a3b1146000035e27714c80080d60e103685f0b221f72c107c40e20271bd821896601d1c4021c9800b1052002c0de2853dd8a105642971de8a4475c28b00006bc4ea2880788ac405a2af13c0ab44ee2ab13b0aa44ea2a713a06b84f42b51441eec50878714c0000564297,
0x453a29b00001c04e629c00785e44d817713585d44d417313485c44d016f1339e1c53017b14a80000e027314d80080da18003582acb1c1f62c287d00e20271be011896801f1c3826c97e0b0052002c0de2853dd8a105642971dd0a4076228c00006bc4f229a00101b41ba06b05596182145850f981c404e37c02312d003e37f,
0x477a2911d70a2c0001af0b88a7800406b04701b415248704111f017a0710138de405e4b10150e080d44ba057829001606f1429eec5082b214b8edc51e3ac145000035e16f14e09e4ea60040bc82d0e3e26213d00a035a05e13a8a204ee29913c8a684e629c038809c14800b3c38a604fe2963dd8a105642970000ac035e27c,
0x414800b0378a14f762841590a5c7742901d88a300001af0ba8a8000406d04681ac0b448205f92040c60710138df008c4b400f8dfc0744b7057029001606f1429eec5082b214b8ec851a3b1146000035e17314f80080d60ac036823091a08423f02f80e20271bd821896601d1c4021c9800b1052002c0de2853dd8a10564297,
0x41244af00e029001606f1428f245283aa1449eec5082b214b8000afe0702ce06bc54605801e063c88e06109d001c2860130a084ac27e12a09e864028a0090001d4868423f151001448e1ee12287b44861ec12087ac47e1ea000092065a56815080080da0df03581689140c024081900e20271be011896801f1c3826c97e0b0,
0x4512000052069c54e000050807813e01b25a072495e1c40518a1876228c1d50a240000a40d28a980000a100f027c0364b40e412bc3860a31430ec45183aa14480001481a3152800435612f0d681783520400d380c834a0310d180b836228700006b85602a61540ab85542ac0528a9000406b04781b423e3940360ddc1f84cc,
0x488c54a1a18aac03003d02c891800a44d0d4891402e24300b090402a23f00989240060003a90c50690143155003c2ee0210ba82ec2e60ba0b881882de0990bd8a5400030e0bc11ec552000050817013e01b260074095e1c60518a1877a2911d50a240000a40d48aa00000a101f027c0364ba0e692bc38a0a31430edc51e3aa,
0x43b420f0ec88343b020b0eb8000424534152026861c0220d5000455c2a40d681783520400d380c834a0310d180b835e027257807054e06e15481bc556052156814c3622871d50a240000712d98ac014a2ad11511ec55206c00105e40ba06b0bd01bc50a78714c00004fa30e1bb95f80e02ac00700e41aa03710b000007403c,
0x40a85b20088e080e63790550dd80241af14e121c10447c05e91ec1321b11438ea85120a31430edc51e3ac1450ac852e00000481c468616f158003c2f20fa0ba82ec2e60ba0b881882de0990bd8a540001761a111ec55e00005080f813e07525d052496214505281e41462861db8a3c75828a00000246363100d58ab8032211,
0x455a053155814855206f15381b8b8803c2db811cb640111c401d06f60db1bb004835e29e24682108fc0be23d81883622871d50a241462861de8a4475c28b1590a5c0000090388d0c2e22b100086b406e1a9020069c0641a501886ac0f21a301712bc0380a400002840ec09f0480ab40a62ab0290aa40de2a703716f80aa5b5,
0x40f21a301712bc0380a4000027c1ca0a10258ab40a62ab0290aa40de2a703716ec1985b801816c802237f06f0df009437600906bc53e48205f92040c647b05d06c450e3aa144828c50c3b21468ec45182b214b80000120711a185cc5640010d680dc3520400d380c834a0310d581e434602e257807014800005081dc13e091,
0x45680010d680dc3520400d380c834a0310d581e434602e257807014800004f839814204b156814c55605215481bc54e06e2e18334b700302d9004470e0e01be01286ec0120d78a809140c024081908f60bb0d88a1c7542890518a187742901d88a3056429700000240e23430ba8acc0021ad01b86a40801a701906940621ab,
0x46862b4025120428437d0180d240a05b902592d403c1ac00082800001a9154069c54e1a5153068c54a1af00582945682b214b8ec45181b1143828c50c7bb14200000e217904f0ac03542b500086a408a1a702206940721a301c06b40bc1af01392d003e4b300e92c40541b11438ec45183ae1458eb05140000388ac03540a5,
0x40122b000604240f810703004340f410b02090901a641e08a10601a23210a60c6c29231506293040b84bb01f12d403c0a0000043c0100a503c9c7c0581aa15a8ac43fc09f01216cc07637706d11e817817800785d456617315905c456216f15805dc3283bd1488edc51e3b1146028c50c3aa1448ac852e17b14a8000012071,
0x421e00838f80b01462861d50a2479229400006ac1483140848acc00009f05682840b84b30e393002983130b38c801a641601a10940f80a31430eb85163bd14880003560a4084802456400c08686842161a0084867c20e19e00004388602b100604240f810703004340f410b02090901a641e08a10601a20000870c50634320,
0x41462861d50a2479229400006ac1483140858adc00009f00d828407e4af042933020230f0878cb022c534152084c01a430158843c01071f016028c50c3aa1448f245280000d5829082400315b000013e01b05080fc95e085266040461e10f19604580040060048ac800a16920c06648261310038050a682a410980348602b1,
0x42162b70848acc00e0140878020e3e02c00006ac14831415c83a8420019004834441e129106899841626520c81e842600d0001c7862810d15c000013e01b05080fc95e085266040461e04819602940080060018ad8a2e102108006441e0e9004834441a18e1058634832041209825000e01410980348602b10878020e3e02c,
0x4422102107854041a14f28b012000800610581e00121120018ad882803320982dc00e0141098034e3e02c187021495c01b188051496007504f000014201e25a03146282b91d88a301462861d60a2875428900006ac1481071570ab862211218d045001000600285a40062b620f818083019820a00cc8260b7083003021a2b8,
0x42122b221385c001000600281208262b6003805021e008191074898423d0838ab8006089187021495c01b04f000014201e25a03146282b928b8acc42600d38f80b076228c0518a187542891df0a480001ab052042856e00c086865c212131000043820c10a2098ad8032211081083c2a020d0a7882c3a8000109145c566019,
0x455217907d11e802437700896cc04430f04d0ab825e4af00e029055c2b214b8ea85120000388d083562b2003002442200502410680f641304a042856e0030448c5839430e04292d81c84ae00d82780000a100f12d018a31415c801c028517159884c01a71f0160ec851a3aa144828c50c3b114600003560a4157003021a133,
0x454475307380ec2e21ab15905ec52a2b214b8f245283bd1488edc51e3b1146028c50c3aa14486c450e7bb14200000e23421870ae800e1430da850427e13f09f04f427a13b09e000028832d2320ae401810903e041c0c010d03d042c0824240b710781a4418068000021c31518d8c840062b815485e41f40001a10c388f62b7,
0x41b25681508cb009e17600785c410816f04105d40c817303192601c648c03a12180e64800250e540ac3610288e2407838302a8df40605d1015933407e5c503b96fc0ec5b9025828000017915a827c0364af02186b00021a9154069c54e1a5153068c54a1af005829455a2b108616c802237600911ec56e145004892400623f,
0x48f62af0bb8adc61c2ba0d58ac8f762840d88a1c7542890518a1876228c1db8a3c77a2911590a5c2f629500001c46842bb15b042c12810705b9048090004003000c112517159884c01a10f004001c0280090ca1c7c0140000388c3c2ee2b707a050800e14105c04fc12c13d04a91180b013b13d80f001c03706c1190572039,
0x424a3aa1448ac852e0000388c3c9021791590ab814a12f00006ac55c2af15d80000e2342156803c2e20840b782082ea0640b9818c91807424301cc90004a1c480f07060551be80c0b8a0772df81d8b7204b05000002f22b504f806c95e0430d600043522a80d38a9c34a2a60d18a9435e00b0528ab456210c2d900446ec012,
0x40241af14e121c10447c05e91ec13216e0078ab44085c51028e244681710420d0855a17303185d40c82a70b28aa42cc5b90868df424a17915906c450e3aa144828c50c3b71478eb05142b214b85ec52a00003885d861e4812468ae855e1aa15a8abc3fa09f01216cc0762b11008ddc1b43480a111e817834215696e421a37d,
0x42e000f1c401d02de1bf2468ae82f22b2154859854e1652dc84346fa1250ba81902e60631a10ab43622871d50a241462861d70a2c5642971de8a442f629500001c42ec30f2408aec0021ad01b86ac1341a9020069c0641a5018868c05c4af00e02900000a103b027c1202ab02916f80aa5b502a16c80223820398de4154376,
0x457400f0ba83002e60bf24583809060de1c303346fc0cc2e10398b740e50b786e42e21ba0bd8a545642971dd0a4076428d00001c42ec4800bc027c5640010d680dc35609a0d4810034e0320d280c434602e257807014800004f824455a0532db811cb640111bd836c6ec01205081dc5562030d78a788fc0be23d8188b8803c,
0x45640da23d02f06ec03b0bc0ac8b6402404f000014a2ba050812c55a20015587fcb700301be01289022bb1a10ab45642971d50a241462861d88a300000710bb0c3c5780010d280e43460380d680dc35609a0d4810034e0320d7809c96601d25880a895e01c1a10ab43622871d70a2c75828a1d50a240000711878aa85580a5,
0x477a2911db8a3c76228c0518a18f762840d88a1c0000710bb029057400f0ba83002e60bf0b882f82de0bd0bc82f09160e024183788fe0db23e82a88f60da1c303346fc0cc1bd011c6f00541bb00ecb840e62dd0394b6c0912da0240b640241a10ab42f62951590a5c7742901d90a3475c28b1d60a2875428900001c42ec09f,
0x456834215686c450e3bd1488ee85203b71478ec851a3b11460eb85163ac1450ea851200003885d856400f0b882102de0820ba81902e606324601d090c073240012871203c1c181546fa0302e281dcb7e0762dc812c1400000bc8ad45622730d600043562ae0d48aa034e2a70d28a983462a50d7802c13e2b20bd8a54564297,
0x414a2b500604341e610b03d8424068107019908c22a41b052105c0ae415038001000c00315c0c8029631f0a50c681fe3170340c501fa3130330c4428c1aa00086a408a1a702206940721a301c06b406e1af01393001624bf05812e815e4b705712d003e4b300e92c40544af00e029057410f0041c7c0980071060c3c578009,
0x404230f15b85d85641a9154029456a2b214b8eb85163c914a0ef45223b71478ec45180a31431eec5081b114380000e24b215d000435a0370d4810034e0320d280c434602e0d7809c95e01c1a10ab454e06e15481bc556052156814c3562af1578088b640111bb00488f60211878adc2ec2b20d88a1c7542891590a5c000071,
0x40b203c00700dc1b003906c91905725681508c4c10232c02791fc1b64980718de808e39502b0d840a23550358d3c0d234902816d824c5d1015933407e4c102e12ec07c4b500f02800003470a4027c15a03b00805140122490019d4c00871f00506b00021af005869c54e1a5153068c54a1ab1578abc0445b20088dd802447b,
0x435e00b0d38a9c34a2a60d18a943562af1578088b640111bb00488f60211878adc3522a80528ad499a03f2320ae428a0093a98010e3e00a196013c2ec2b224c038c72a0562e880ac5642971d60a287922943dd8a1036228700001c41421432580aec00e14307a84f413013b040050412e13f03f1128234458054114811644c,
0x42ec2b20d48aa014a2b51590a5c7922941de8a4476e28f1d88a30f762840d88a1c0000711a40d5062434e0508af4032211075083c25200915a0d0855a2130069c7c01417615900000e220c105043457804d23e82a86201351bc01508901732da061868a14701e00380720d901d804006e0d82b40a844920031b08144358001,
0x465804f190013863404218a00d49300e324601d090c073240012872a0561b0814471203c1c181546fa0302e880ac99a03f2e281dcb7e0762dc812c0122b41a10ab400e014087802042600d01d804028a009124800cea600438f80283580010d7802c34e2a70d28a983462a50d58abc55e0222d900446ec01223d808461e2b7,
0x47842931590a5c76428d00001c413e10b150827442001928e05a841e0e920c810421400c0868af041610308380cca3211120a81c06220b922481c46880652580aec28400709e82602760800a0825c27e07e22c02a08a408b226016441a09c08480d007800e28d828c82e05701b83600720d900200188c82b92b40a840062b8,
0x427a2bc00700e42e803d03880dc07a44c0d391200524470308d0855a03b0081d4c00871f00505d85640000388d2068a13b15d8850a5c1d60010018420019002829041e0e9106863841618d215067483407b0048ad06842ad003805042600d38f802862e03624183786fc0cc2dd039464e1440bb0ac89262371c7081cb94240,
0x46842ad01d8040ea600438f80282ec2b200001c469034e09f8af801c0390ba00f411403701e913035044a03e911c12a34215680ec0207530021c7c01434603386b00021af005869c54e1a5153068c54a1ab1578abc0445b20088dd802447b0108c3c56e17615906a45500a515a92c85742b214b9eec5081b114380000e2348,
0x402237600911ec04230f15b85d85641a9154029456a13d15e050457e2b214b8ee85203ac145028c50c7bb14206c450e0000388d206a83121a70b0001c03911080f40b203701e916036244d04b911c17034215680ec0207530021c7c01417615900000e23481aa050457e00e01c887007a05901b80f48a41ad22681f888e096,
0x411603c00c091800a314155091402e24300b090402a23f009850800e13f15f04ec57610b1508c7c106311026922c1c047d0550e1819a37802a0d100ca5c207316d01204b003a82780000a115e8024568342156801c02810f00405140122490019d4c00871f00506b00021af005869c54e1a5153068c54a1ab1578abc0445b2,
0x4a942ab01e81644820b211f84a889a07e22382586842ad1878adc076010124800cea600438f80282ec2b200001c469013f15a006007a21e12300148a41af122805c486016120805447e013124800c0007521a78c6c2862a100604341e6107019842406842308a90540e041702b801000c00315c0c8027431a09c9160150452,
0x413e07501e003896206501c812406e03d1a28aec8a608022400a488e0611a10ab40760103a98010e3e00a0d6000435e00b0d38a9c34a2a60d18a943562af1578088b640111bb00488f60211878adc2ec2b20d48aa014a2b51db8a3c1462861d60a285642973dd8a1036228700001c469013b15e801448e0a0122827c4860ec,
0x4486016120805447e0130a1001c2822bf0a280244920033a98010e3e00a1a3019c3580010d7802c34e2a70d28a983462a50d58abc55e0222d900446ec01223d808461e2b70bb0ac83522a80528ad49642ba09e8af027e2b409d8af45642971db8a3c1462863dd8a1036228700001c469035415d80f8974069050000069c08b,
0x4b640111bb00488f60211878adc2ec2b20d48aa014a2b51590a5c77a2910518a18f762840d88a1c0000711a40af803003d112091800a4580d9091402e24300b090402a23f00989240060003a90d546421431508154b7e23c1c101cc13c000243810814203e18d8a849740691a70b006260f62258228078018123001448a017,
0x45640000388508078241150801448e0a012283bca942ab01e81644860ee12083b447e12b226825c88e0b80a0001c2862a119001389180741c480f0b8a12804f000014205c26001ac6a82bb09d8af427e2b409e8af06842ad01d804028a009124800cea600438f80283580010d7802c34e2a70d28a983462a50d58abc55e022,
0x4556141077952c13e34215680ec0201450049d4c00871f00505d8564000038850807824515d801c27a09509d818488c2ab09f83b02820ee2a5831c6842ad01d804028a0093a98010e3e00a0bb0ac80000710a100f04862b403084e800e44615584f41d614107684fc16454b0630d0855a03b00805140127530021c7c014176,
0x45642973dd8a103622871d88a301462861dd0a4076428d1d60a280000710a10a8400a24705008fc13c54a155891457624315a09045423421568c3c56e03b008092400644715e05140127530021c7c01417615900000e214201e0af400e14105c04fc12c13d04a84ec0c20000a2050888e2bc00384fc12c13d04a84ec0c2446,
0x455a0070a083e027e07f09d80a427a07d22b85e489e17622481c489608a01e0af428a0093a98010e3e00a1a3019c9642ba1a201949600751a503f896c0e41a9040097c12704f000014201e25a01403580010d7802c34e2a70d28a983462a50d58abc55e0222d900446ec01223d808461e2b70bb0ac83522a80528ad46902be,
0x407a1751230014898138122805c486016120805447e0130a10a8462803524001286fa0302dc861c13c00005080789680501a40af83580010d48aa034e2a70d28a983462a50d7802c14a2b50d58abc55e0222d900446ec012124800c8f60213a9801061e2b738f80282ec2b21590a5c76228c0518a183622873dd8a10000071,
0x475828a1d50a2400031424015fc3584b5152800434a2a60d18a9435e00b0d88a1cf762841590a5c0001ac0d306a03540a415780080da22e03581c86fa0301bb00ecb721872d9009013c000050807896805005282d40de2850388ab45642971d88a307542890518a1800003d1a491e8b0a1ad14d8a6c0e22ad00009cc542018,
0x44f212e13b84b44ea12c1398a844fe2963c38a600e22ad00000f468630e1a48c502ee2a515786ac55c1a9154069c54e0a500f92d454a3b114600009003142bf86b054c00203581680da11f1be01186ee0fc0d7000434a0390d180e096601d25880a895e01c0520abc3560fd0d4811434e0440378a140e22ad0d88a1c75c28b,
0x434a0390d180e096801f259807496202a0520a983622871d88a3075c28b1d60a280003140d706b055005d0bc003c4f829d0ba8a802e629f0b88a782de29c15880b4f0e2980388ab42f62953dd8a100001760d78a9c55e1ab15706a45501a715380003580a41530a9835a29b2c20584afc0c913e00a090203523d80844f60b3,
0x40267530021c7c0400000a18d0c69229b01409ec1682790c989dc3242750c885e053678714c09fc52c273150800028617613e0abc01e17114085bc50017514185cc5047530021c7c04017b14a800028617613e05e05362a923d0a6c2f205d2c20584f0e2980388ab400003d1870d2435a27d15700043560fd0d4811434e044,
0x420e03308480d084611520d829082a07020b815c00010e1890c4062c31e0028a9454a0000a189f055c02813d82cc4f212e13b84b44ea12c0bb0abc0e22ad3c38a604fe2961398a8400014313e0a9455e27d15706b05501af15385dc54a31509c11342ea30f09a111c2e403c00c091800a249001891402e24100a890c02c23f,
0x40765c509416c80484c003582780000a101f12e80d20a505a81bc50a0711568ac852e3bd1488ea85120a31430edc51e00001e91e869e3552c886b45640191068990416263109803401205f01e006048c005124800c48a017120805448601611f804cea600438f808041e104108827400014328e842455e00c08683cc21607b,
0x41923141550d2453630f09a111c2e400902f85e40ba59d03689f055c36100d00f0030246002892400624500b890402a24300b08fc02646415c85140127530020cb022c534152084c01a430158843c01071f01006c450e3b71478ec45183ae1458eb05140711569e1c5300000a1800c6862b400101b446606b0390e24078376,
0x448601611f804cea600438f80800001430018a900021ab07f86a408a1a702206940721a301c12e815e4b400f92cc03a4b1015029054c1af15186b45645900fc0d5015045909d0c842de34e04594a42a645309c883003231b069082c0f041f030041801810915784340f410b020884413a20f08210601a051c0b411ec55257e,
0x4030246002892400624500b890402a24300b08fc0267530021c7c04000315200002863121880abc032211075083c25221300680240be03c00c091800a249001891402e24100a890c02c23f0099d4c00871f010000028620c10504345520f4223016061e0891a18ad0a2e2b310980340780181230014492003122805c482015,
0x428c1a301c12d003e4b300e92c40540a415306c450e3b11460eb85163ac14500006221ae0d60a6c55434914d8c542d434202c147413a44707a084003230f024083c1d2419020904c12810a006043455220b081841c06651908890540e010f004145c566213006842406841702b883413851b051801000c00700a00240be03c,
0x40ca0a505a8eb05140a3143000007a34405006b455400f0bb87042ea0c40b9830c2e20c20b783042f205d13e0ab86580a52180ac421e008002001800e014004817c0780181230014492003122805c482015121805847e0133a98010e3e0200018a902f62953c38a600e22ad000050c9302a900086a408a1a702206940721ab,
0x41241ae14d829054c3c914a00006223940d60ad010c4b300e86b85360a415306b45540a101597400ac37a0be0e500b649815496082c027c1570d140e244805c8c4055e31307b112c11403c00c091800a249001891402e24100a890c02c23f0099d4c00871f0100eb85163c914a0ac852e0000a18d1c0da2b203a82780004b1,
0x4b6a0541ca823c6f212003500080da2b22c087c068a07122402e46202af18983d889608a2ce81b44f82ae1b080688c82b90a280246580a52180ac421e008002001800e014004817c0780181230014492003122805c482015121805847e0133a98010e3e0200018a9075828a1590a5c0de2850388ab40001431a38ad40d84cc,
0x404034715a81bc50a0711568eb85160000a18c44564002035848c0da05b1bd011c72a0562db0498ba202b259819c1402aa01e006048c005124800c48a017120805448601611f804cea600438f80809302a92c1857c4f82ae1a38ad40de2850388ab45642971d70a2c792294000050c6881ad15786181402aa25881943582b4,
0x475c28b1d60a280001430d60abc11806c00111f810237b04301ac11e17615392cc03a39415a06b85360a415306b455e345038912017259d03689f055c36100d11905721450048cb014a430158843c010004003001c02800902f800c54831207a912823403c00c091800a249001891402e24100a890c02c23f0099d4c00871f,
0x4346038266024896801f259807496202a0520a98b3a06d1b080688c82b90a280246580a52180ac421e008002001800e014004817c0062a418903d489411a1a38ad4b000a113e0ab868817301e006048c005124800c48a017120805448601611f804cea600438f80808921351888ac80de2850388ab43622871e48a5076228c,
0x44920033a98010e3e020000050c552002035848c0da05b1bd011c72a0562db0498ba202b050000013e0ad259819c14a0b50d60abcb0615f1a38ad49302a913e0ab80780180518a187922941d70a2c5642970388ab40de2850001d4828624715200080d608f03685ec72806c1bc80bc35c0010d4811434e0440d5819834a039,
0x451e3b114600000da177004828455e00f0bc82d02ee0b30b783042e20c20b9830c2ea0c40bd8a54f0e2980388ab400049813d8ab816617600789e80501790db89f414247d05496042f678714c01c455a17b14a89cc54227f14b00000da16e0b805c82e827413b09e068a3781520a9048c005122805c486016120805447e013,
0x469635301e8ad000e13f0d804f413013b040050435c143154800028845322c8ac800e13d04c04ec10014104b84fc0fc458054114811644c02c850c5520000a20d386a834801e8ac05603210a18c6c37c3150dd9234302487119120445a38901e0e0c0aa37d01817140ee5bf03b16e409610f0041c7c0142b214b8ef45223b7,
0x4a942ab01d804088e2bc1a1010c95c01b01e8ad028a0093a9809868806525801d468c06725902b46940fe25b03906a410025f049c77a2911590a5c7742901d90a3475c28b1d60a287542890a18aa40001ad03685dc13e32115a801c2820f809f81fc27a07d09d80a48ae17922785d889608a22481c42862a9000051068a347,
0x4b6c0913c38a600e22ad0bd8a544e62a113f8a5875c28b1590a5c75828a1d50a2400009f18901ac56c2b6085825020e0b700004388262b9003850427e13f09f04f427a13b09e050c5520000a2119056e1e82ae88886aa06b26084a0b8803c1c4060491814301c003806e03d1230014492003122827c4820c6121831c47e09e,
0x421c5d1067028407e4cc0288d8004646415b851401275301305ec52a06f14281c455a3c914a028c50c2b214b8ea8512143154800035a39401c842457405d0bc003c4f80280b881882ee1b80ba85042e61400b783ec4f61f213c85784ee15d13a85708f407223f0488b041232c004806ec03b2d900906f00542da02406f4047,
0x452c0001ca0d840da2b500785e438417506205cc18617106105bc18217715a92640b606c00101ac56c3200698c4c2ce42503e1058068008003001c0280030448014090517159884c01a30e050104c57210f0041c7c312246002892400624504f890418c24306388fc13c54a06a911c57834202192b803609e00002940bc2b1,
0x452c78714c01c455a17b14a81bc50a2b214b8ef85243b41470eb85163ac1450ea85120a31430f24528143154800035a39401c8ad801810d099842c336107019909c2e041d10990542243220e00c603783100db000021c00908411f490a48f0bb8ab805027d0fe09e43f62770fd09d43f227b157167447049902d89cc54227f,
0x4572003044945c566213006843c01000700a0c3814071f0c4891800a24504f890c18e24106308fc13c54a06a8e2840c3801010de808e37802a0dd8076342021971847c5bc11d16d81225b404816c80484ae00d82780000a502f028407e2b108713300a2360011892400644715e119056e1450049d4c04c5d106709cc54227f,
0x41462861e48a500001ad2e802786c22b501409f40ba27b05a09e43262770c909d432227315089fc52c78714c01c455a0000bc8ab805027d02e89ec16817800785dc55c17103105d42821730a005bc1f62790af09dc2ba2750ae123846a48411811f045647a03911f824458009001a800406d15a84245740080030014090413,
0x496a01e050000014a09226685386c22b504f8244b6603b2db811c6ee0721bd84880d4002036816c9300c123f83ec8f609901d804088e2bc0a28024ea60262e883380722b61d50a2477a2911db8a3c76228c0518a187922941d70a2c5642970378a140e22ad0a18aa40001ad1ca05bc574000052817814203f1588438998051,
0x46840431aa81ac69e0691a4814095c185260817097603e25a8078140000052824899a14e1b08ad413e02401d804088e2bc0a28024ea60262e883380722b61d50a2477a2911db8a3c76228c0518a187922941590a5c2862a900006b47285b215d803806e03d01e8ac06840431aa81ac69e0691a4814095c185260817097603e,
0x404c3bd1488edc51e3b1146000035a03d0508ab800406d02d81ac0e449806211ec17606f14281c455a0001ca0ddc2ea29500785cc17417103111e80e406a00101b40b649815a85e455c17b14a81bc50a071156800072816e1bb85d82e82bd00785cc18617106105e455c17b14a80002dc1760ba126056a00e01b80f407a2b0,
0x41462860378a140e22ad00006b47282aa15a0d4820034a07f0d180ce4be09392d81c84b20568d1055409e000028455c03c007029403803701e92b806e03b008111c5781450049d4c04c3ba1480ec851a3ae145828c50c3aa144850c5520000d680e06862b01580d540d634f0348d240a04c102e12ec07c4b500f0514012753,
0x406e298155000035a39414a801800a048001843c61c2ac0048abc0d800205000000d617a052817813e01b2bf87bc56210c257810c6862b028b8acc8262b913e00a042600d087802000e01413d82cc4f212e13b84b44ea12c38f80282ec2bd0ba8a546ec03b2d90aec2de2ba01c8ad85642973c38a604fe2961398a84754289,
0x41f013f03f84f40fa13b014915c43e44f06b912c23044902480e001c03714c0d503a23530e78d3839c34b0e58d1c2903450a380f416a4c005892fc1604ba05792dc15c4b300e92c405403b0080514012753013050c5523bd1488ee85203b71478ec851a3ae1458eb05140000d682945542b222c08808a421b000051069e355,
0x403e3b1146029050c00025a0a2c03a3ae145829050c0002598a280543ac145029050c0002588a240383aa144829050c0002578a5454c1ad156000014828601180e05603610288d080864cd12112b803609e00002945540a101597400ac39414a919056e1450049d4c04c3c914a0ea85120a31430ac852e0000d68ab000e141,
0x434e2a601c92cc5140000d28a5c0704b114480003462940490f245280a414300009982931208f085260a4143000098e29211f8ef85240a414300009862910588ef45220a414300009802900580ee85200a4143000097e28f0578edc51e0a4143000097428e11d8ed051c0a4143000097228d0570ec851a0a4143000096e28c,
0x435c0010d5819862c0c8189042048c005120855c48a1071218778aa40a72a7029847e18f22786a8896136124800cea602501e80686c00232320adc0de2850388ab496e28c2588a24f762840d68ab034a2970d48aa834e2a60d18a503622872598a280000390a20d1c69634509d8ab808a4b414580003522aa02212d0516000,
0x448a1541218770aa40a72a6045c4820eb11f864089e0f7224868c4920033a9809407a01a1b0008c8c82b70378a140e22ad25b8a309622893dd8a1035a2ac00000e428834b1a284f455e0dc0350008b0c08824100d80da2a413e0a742ec2a71bf80e86f202f0ba8a802e629f0b88a782de29c13c8a684ee29913a8a2056202d,
0x44820ed11f84ac89e1ab22486944920033a9809407a01a1b0008c8c82b70378a140e22ad25b8a309622893dd8a1035a2ac00000e428834b1a285045600dc0350008b0c08824100d80da2a413e0a742ec2a71bf80e86f202f0ba8a802e629f0b88a782de29c13c8a684ee29913a8a2056202d0d70a6c62010618b032048c005,
0x44920033a9809407a01a1b0008c8c82b70378a140e22ad2588a24f762840d68ab02862a900000e42883471a58d145640dc0350008b0c08824100d80da2a413e0a742ec2a71bf80e86f202f0ba8a802e629f0b88a782de29c13c8a684ee29913a8a2056202d0d70a6c62010618b032048c0052a9029ca9811712283bc4860ee,
0x455a4b31451eec5081ad156069452e1a9155069c54c1a314a06c450e0001a38c4c55c1210350008b000a123e01340da2a413e0a742ec2a71bc80bc2ea2a00b98a7c2e229e0b78a704f229a13b8a644ea28815880b435c29b188041848c0051228550a9811712183b04820b211f84a88921a409f001c2822b009e8abc2762ae,
0x48940a62a98320a9e1081898ab8276029224812468a2b20a18aa40000390a20d1c69614018b091c56003a1bf037035c00124100d835606825b8a3035a2ac0d28a5c3522aa0d38a983462940d88a1c0005870bb81ac62e2af00101ac45806d04616082c047e04089f053a37b04305d854e2b101686b80021ab03301bc50a071,
0x448c2b504c04f000e45811184fc1d855d0ad1d4c04a03d00d0d8004646415b850c55200001c85106aa13a0a0090c5681071220014a9c0a612082c889613709f001c27a0f7227029c486109124800cea602509d80a489204911f8414a9a0d61a28ac82862a900000e42883471a5850048c552159801c27a0f709f84dc89c0a7,
0x45081ad156069452e1a9155069c54c1a314a06c450e4b714600006963171578abc0d400203683746fe03a0bb0a9c35c0010d581a00de2850388ab496e28c0d68ab034a2970d48aa834e2a60d18a503622870000c5cb0e2b300289143c62410ab95485662490019d4c04a23f08295341ac34515900000721441a38d2c280242,
0x456a24315a050456024715b08fc20a13b01495341ac4490248d1456475301280f4034360011919056e00001c85106aa3471a58ae800a245077890c1dc24107689240060003a900f047c2460a08ac034c44a053050056054f0840c4c55c31715780000721441a38d2c48e2b604409f053a5871598ac405a1ae00086ac0d07bb,
0x482e05729385b400800600483500062b818f820c65804f18d010864004e18a00d491617f24c038890c08e24602b090005a03500080da1800bb0a9c72806c1c3826c70406a1c4021c6f804610980348602b10878020e3e04c003833c0de2850388ab499829325f8a3c97428e2600a4096828b0000c4821410c18b163c35e2b2,
0x435c2b53dd8a1000031208504306a6316143001800a2a50018ae0012079190052c63e14a18d03fc35400118a0aa062229b0878020e3e04c003833c1482862600a4097e28f25d0a3835a2ac0d28a5c3522aa0d38a983462940d88a1c00031218b06b856a078105006420c00c107854441a09c08480d042215228f85aca360a3,
0x421a27f08589f84820eb124800cea602501e80686c00232320adc42600d2180ac421e00838f813000e0cf0378a140e22ad1398a844fe2962660a4c98e29225f8a3c96e28c25d0a3898029025a0a2c35a2ac0d28a5c3522aa0d38a983462940d88a1c2862a900009180721441210c4847c13d14d858c4f829d2c78ac856202d,
0x463e083193851065804f18d010864004e18a00d491617f24988d89300e224302389180ac24001680d40020368234b2c10b2c7058c90403613e00a02ec2a71ca01b071e14d1c3826c6fe03a1c101a87100871be01184f229a13a8a204f616213b842835c0012c38acc35606818b0a186b42291a905e0ac415b2ad0564488005,
0x421613022584d889002909d001c27a29b124800cea602509f81fc89e0d71218424aa611c087802042600d38f813000e0cf1898ab80de2850388ab497428e2588a242862a900009180721440a00d2868e23e15401e0414019083003041e1d510682702120341088548a5e21528d828c82e05729385b400800600483500062b8,
0x454454b04f00ec0200003a9111807823f14d82380d400224381080da2a40bb0a9c70406a1bc80bc2ea2a00b98a7c2e229e0b78a704f229a13b8a644ea2880d70ad462e21018d834800400600289f041801910581e041e195108865801220e120001483e06020d83c882e132122841c20c00c2a7029868804908683c02120b6,
0x42de29c13c8a684ee29913a8a2056202d002001835c00100485b000620d0d5819883819a20d83c882e1321890a1820c00c08683c02120b608584c021e00838f813000e1130378a140e22ad25c8a349622893dd8a1035a2ac0d28a5c3522aa0d38a983462940d88a1c96628a0a18aa400024609d8d1469a35318b0aac556342,
0x4aa611c227835c49200311f8a6cea60252238af007a01a1b0008c8c82b70378a140e22ad1398a844fe29625d0a389622890d68ab034a2970d48aa834e2a60d18a5036228725b8a302862a900009180721440a00d2850c2310350008b101f524206f40da2a413e0a746302120bb0a9c7021cc1bc80bc2ea2a00b98a7c2e229e,
0x40d600508504ec51a17d0350008b160cb0368a904f80281c101a86f202f0ba8a802e629f0b88a782de29c13c8a684ea28813d85884ee10a0d70004b0e2b30d581a062c2ab1a905e069e21d1a608686880492ad0564aae15822982008a01ac22400a448800509d001c48215509e81f4a9e119225846068e2a8121842427e07f,
0x404a44715e00f4034360011919056e430158843c01071f026001c2263171578d2850c14315481bc50a07115693305264b714612e851c4c014812d05164b11449eec50800012300e42881400d78a5809a31003811f424241401996001421060060d1009210d078042416c448014843c010143154800048c03938f0de02ee27d,
0x400e24315a04ec51a10b03d906c1482410aa84f40fa004003153c23244b08c00241a800315c0d1c57432c0278c680843200270c5006a3480650d50144498071121811c48c05612000b458405596401c206a00101b41ba58604409f053a1761538e500d837f01d0e080d43880438df008c3790178ac405a24900188fc536753,
0x4ea4009223868828828d0000918072286158050050c23f14d80f4034360011919056e44715e1d4c04a143154800048c0390a20a3451a00012300e428814014301986242b50d5000435e29618b8abc6942860d88a1c3462940d38a983522aa0d28a5c35a2ac2598a28000039123051028028d10b95442ac44d03f091000a13e,
0x45184b314506b45581a514b86a45541a7153068c5281b1143800035c2b215b85145360002320aac57814315485145360002238aa000675314300004922a10049d4c50c0000a28a6c02075314300000762960898c5c55e0060260d2843271e00200e81ce0003a98a1850c00012300e451a0d52a5876c68417112409600740e7,
0x45640001be0a2405e4b114486b85640001bc8a541f84af14a86b85640001bb8a785401ae15900002ea29c14f86b85640000b98a6853c1ae15900002e229914e06b85640000b78a5c5341ae15900004f229414c86b856400013b8a205101ae15900004ea2840169eec5081ae159000056228715a8c5c0d031303306a80024b7,
0x450e00013e0a2810c4b314506b85640001bd8a7c54e1ae15900002ec29303613305261ae15900007282920a6931c5241ae159000071e2910e9930c5221ae159000071628f04d92fc51e1ae159000070e28c01d12dc5181ae15900006fe28e03512e851c1ae159000070429004393005201ae159000071028b02312d05161ae,
0x4536753143111c55003b14b000048c24115181b46c201a2ce0a8c07800e2bf032406e03d13e0a288c82ab0388ab435c2b201d8a5888e2a800000e06862ac15c843c5400002098aa856210f15000008602a70069c7c50e0001098a9801071f143800021e2a000a1c7c50e0000038a740141761498000e3e28714e86b85642b1,
0x40002461228ac42d800803c0c5c06c20a00c920c11a20d13e884432c20f0ca906c1e406c001041801806b07084341e010905b042c26059105104e800e35508e84f41d613f05915743cc14115808fc54403600700f40b034315600e451a71f14385d85262131530dfc51c14315481bc50a071156843c54038814589f0514145,
0x490608d03600080d60ab2c5832cb0a0ca1a785dc69211b2b1056cabc1e92ab8560aa21560a08ac047e2a201b003807a0581a18ab007228d0878a80e3e2870a18aa428a29b0038a748262aa0bb0a4c4f828a1c10a406f82891bc8a546ee29e1bd8a7c71628f1c38a3071e2911bf8a380de2850388ab488e2a801d8a58ea6286,
0x40e22ad13e0a284922a101d8a5888e2a83a98a1800024615800302120b6085810421a19c083818027400720c034083c0d209e84ec00400609f86cc01211022d889400a2a522f889c63404218a00d462204d18783e46260811ab859063e0831ad842c62e03624305f890012423e82a48f611e23f8230b26183245837cb2e184,
0x463e08318b80d891818224004908fa0a923d84788fe08c245837c90608d03600080d60ab2c88288b0a0ca1aa847469211b2ae8568aa21e0121001448a2b11208a8c06c00e01e816047e2a21a18ab007228d38f8a1c21e2a01098a9800e29d2098aa82ec2931c40a2c6f82891bc8a546ee29e1bd8a7c70e28c1bf8a380de285,
0x4526246158000006e06d18d0a3400406d09201ac0b4585065120406a34908d8c543c406f14281c455a37c14489f0514176149891856000001b954050c078083003041401908481f041a15308681e8216041108827441e10421205b8a5016f20c0340a3816800100180121100028a9464004e18a00d462204d18783e4626081,
0x4aba1e71908ae063428d00100180121100028a9462204d18783e462608118f820c62e03623e82a48f611e23f82309160df24182346281e12a80a184f828a1c40a2c2ec2931230ac021e2a00038a748262aa1bc8a546ee29e1bd8a7c70e28c1bf8a380000370368a8419658a0bf0d3c2ee487021155c3ca27c1450e08520176,
0x409e498071000c57031401a92000b4320027123015831a021121811c71f143884c54c10f1500e085201761498e2051637c1448e50524430153801c53a0000358c586243101460a606a80a21a7032cb200e12c505f40d40020368a8428a29b13e0a2871028b1c10a400de2850388ab40000371430288b201821aa847491a04e,
0x43be24615800000723131448284b021211a203588f804d2a6077407000e01e80686c006d2ce023c4f828a1bc8a542ec2931230ac07282922320aac07629601b8a1800006b1888a1c1d421000c843001820b081841c06651908890540e010b03d906c14820f0a8947c2d610901a105c0ae20d04e146c14600400300241a832c,
0x453c06c1438000afe28c0c18e2c51e06c1438000b2628b0c20e3c52206c1438000b2e28906e8dfc51c06c1438000b0e28500101c455a06f14281ac5160000360a1c23834b15795483c83161460c4c51231114380e001c03d00d0d800da59c047891856003b14b00dc50c46415589f051439414900000d628b08c8d1c55c54e,
0x45100002248a1801c03714300ec52c03d144800007028802c111c550343144000007a28906489f051457f14600006862880b209f051459314580006ae28708589f051459714480006b628504409f0514587142800069628415209e452816f14b85c453217314d05d453827514209dc51037914a81b050e0001a28a3423e377,
0x801c28a29b09d8a1c2862a909e8a1028228809f8a1800028509d916c50a00009e8a1036845f142000028228803f913c51200009f8a1805244914300002762871130d5c50e03814400008b62851140d6c50a03814400008be28406b8d2c508038144000089e2890248d1451a038]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 3) (rowVec 5 11) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 3) (rowVec 6 11) (by decide) (by decide)
    (rowVec 5 11) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 1) (rowVec 7 5) (by decide) (by decide)
    (rowVec 6 11) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [1, 3], Gate.mk GateOp.or [4, 5], Gate.mk GateOp.or [1, 6], Gate.mk GateOp.and [8, 9], Gate.mk GateOp.or [0, 7], Gate.mk GateOp.or [2, 10], Gate.mk GateOp.and [11, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96549__k8

theorem PEqualNP.Outside.V_meta_96549__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038572702040257987481084251239554911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (23038572702040257987481084251239554911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96549__k8.upper, PEqualNP.Outside.V_meta_96549__k8.lower_0⟩
