import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77892__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (4395216885759 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (2035999 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (1879 : ℕ).testBit (tableIndex x)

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
0x40000000e883582c010f00007400001cf0e7000039a0000e600000001cb000000039400002d800000000000000000001c9000000000015f06a80000001c8087043438e00000000fc00000000002ac1180aa045800000000001f00000000000e3000005c1c5086042c2140d408480d406802600180180140110028004016009,
0x43bc0000ee80000981140ee044c00000000000000001db00000002d200000005a02ce16600000000001da08903703b200008880003b005c0b285900000ae0eb836c1b411005680001b20000eb058c0a616200002340000d8056035c0540000ea85843a81d30e9012c000000000000000000000000000000000000000000000,
0x41be08f02e80000000000ba079000000008c800000017300002382e4000000000006c0000f185c41bc17008c045c22c040000078800016f0b705b422a00000000000000000000000000000000000000000000000002d80dd05785ac3c2072000000000000000000003c000000000000000000ef800000000000005a8000000,
0x400000000000002f417908e800000000000000002381ed000000000000000000000001ec0f582440000000f5000000000005905e01620000f483800000000000000000000000000000000000000000ea00000000000e81e8000000000017708d80003ce1760ba80000000000580798000073000079400000000004680a8090,
0x409e0290fc83902f801e00e82d816a00003c00003f00280fb87d800000000d000000005e000047c09c0b40fa800000000000f80000ee0000fa00901c60410f987c83e21f000000000000000bd8000000000000000000000000000000000000f780000000000000000000000000000000000000002cc1c40760f704781c204d,
0x424000000000000000000000000000000000060000000010080000000000000000000000030000040002b0bf87fc000000000000000000000007f80001fd000000000000000000000f200000002e02fc000000000000000000000001260920fe039400000005b800000000002f80003f602f0be87e80000000000000000000,
0x4000000000049030c1851050000000000104800000020800000001cc2070c2060c40c20500000003041230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a01086042441210000000000000000000040820300008080000b90000000000000,
0x40000ba0000000000000000086412821810b8858000000000062442a21410988480000000000000000000000000000000000000000000000000000422000108000000018800000000000000938000000000000083c000000000000024c00000000000000001070000000000000039c24a000000083441820b0000000000187,
0x4000000000000000000000000001d2227113000044a0000000890000000000000000000000000004460001110000000000110800000000000000000000950000000000000000000000000000000000000000c5000000022010f8000000128000087843a00000000000000bb000000000000000003a0438000000086c434000,
0x40000000760000000000000000000000000008c825a0000000000000231000000025800000008c000022f00000000000be03d88b845a1900c786380000000758634000000000000045800000002f4318000115800000000000000000c80ea11502f00c6062030862c00022900004ac25412911400000000000000000000000,
0x432800000000000000000000000000000000000000000000000000000000000000000000000000000000007682fc3260000000000000000000000000000000000000000000000000324000000000000000000000000001910000000000000000000000000009708d0000000119800000000000000000000000000000000000,
0x400005500000000000000000000000000000025c000000000000000000000000000000000000194000000000000000000000000000000170cc000047219709a84d02661960ca80004700c200000000002370000000000000000030408400011b00002640f207883c01de00004b006000023500004c426012f0770300000000,
0x40000000000000000000000000000000000000000360f31210000482000120066400000000002600000000000000000000000000000000000008fc000000000000000000011f000000023d0330000478000000000000000011d8000000056000000000000011d0000000000000000000000000000000000000000000000000,
0x400000012903dc00000000006784a219d00001f400000000006701ec000000000026e050128066c49e099127093433407c000000000024c07a8000000000061800000024b07a019c000000125000002a00f018000000000009b015c0002490000000000000000092048e246122800048800000000000000000000000000243,
0x4000000000000000000000000000000000000000000000000000000025b03f00004b4000000096400013912c00000000000000000342000000095c0000000000680000256000000033e00000000004aa000000000000006800000000001380000000000000000000000000000000004a8000000000000000000003e41f0253,
0x4000267000000000014400000000001a50a180000001a4000068c0000000a105044cc2650a001a800000006380004c8000000000018c13f131800027c0690d1098827a051000000018a00009e000000000002180000000c413084ec00026009d097c0fe00012f000000000012e80c400000012e00000000000000000000000,
0x44e40200d38000000000138800028a0000000000000000000000000000000000000000000000000000000000000000027004000000000c904d80004de0c8000000000000000000004dc000000000000000000009b44d800000000004d600000000000001a600009a800006b000000013400013480000002680000000000000,
0x400000013f05341fa27d000053000000000000000000000000000000083000000000027c07e052c00027b00009e80001b100003ec4f21b00d78274000000000052819800000006b84f006d13b86b43580370d583e81041aa00000000000cb0a4800035227602200000000000a402044ea1470d409d0194000036027028c273,
0x400000000000e40b0038000000008a000000000004401c0000a2400000000000000002881438000000000000000050c000000000000000000000000000000000000000000042000029e0a004f800036806e00003f800000000006cc000000142800000000000000005081b20000a0c13c000000000050428114000004fe14e,
0x40000000dc000000028d00000000000a2000011c000000146000000000003780b000000000000000001b7000000000005900000002a800000000001421b6000021c0000000a980e82a40000000118000000145800000000004300cc00000c145000004e025042800000001300000002a2000000000036a0320080000000150,
0x4000297000000000000000000000002960000000000000000000052a29400000000002931490a4452028f00006e400000006685580000000000000000000000000000000000000000000000000000000000000000000000001e800000003c01d81680000000000a38000000051822000000000005540000000000000000000,
0x4000000000000000000000000000002a300000000000000000a8800000000000000000000000a8400000000000000000001500000000000000000000029f0000000000000000000053c0000000000000000000000053a000000000000000014e0000000000000000000029b0000000000000000000037429a14c8a60000000,
0x45720000000ae038200015b800056c15700000000000000000ad45682b3159040819e1010e006fc5621be08006f40101bc03800000000ce07f82940902b0052001c55e2ae15680000002ac1558aa85520000000aa003200400900000002a700700080461bb153003454a2a4000000000000000000000000000000000000000,
0x459e15b1670000000000000000000000000000581142cd1660b2c5942c9069070c00000000000001a200000000000000001640b1c58c0001628b100002c3000000000000000000000000000e102245842c11600afc1a0107083041457c000000000057a0000000af00002bb15d000000000000000000001040ad05642b0103,
0x400000000000005a2000000000000000000000000000000000000000000000000000000000000000002d00000000000000000000000000000000000000000000000000000000000000000000a05780000a9054029c00000005301c40a404a02480b400000006985742b81080e2000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000016b8b580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b545a8000000000000000000000000002d3000000000000000000000000000000000000000000000000000000000005a4000000000000000000000000000000000000000000,
0x45b62da16c8b6000000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x45b80001d60b8452662816e00007542e01571eec5b600015a8b7c55a7bb16d80003622de1561eec5b60000518b745487bb16d8000c502dc14b988851c31412798945300060060d204c462714c9c7800c03a1530df04ec6290dc9d4814606e1538ec0512786157828855661b147987452061f148988452462b14a0000f762db,
0x40007872e80b7054662816e00007922ed15118a05b80001e18bb054262816e00007822eb15018a05b80001df0ba853e62816e00007782e914f18a05b80001dd0ba053a62816e00007722e714e18a05b80001db0b9853662816e000076a2e514d18a05b80001d90b9037262816e00007622e314b18a05b80001d70b8852a628,
0x47542e03dd8b6c7922ed0001e1c5522ef00792c003c0a4002068800409f01086a458a1a716186945845b305f86bc1fe1ad00386ac0de71e0031d481460a106617405b83ac170828c5ba1b116f0ea85c07bb16d8f245da0003c38a9c5dc108156891c556246154891454e24415986f45621bc15786ece3c0063a9028c56a2df,
0x40421a916396cc25c1af07f86b400e1ab0379c7800c75205182841985d016e0a9c5dc2a917786c45bc3b1171828c5ba3aa1701eec5b63c91768000f0e2ab178000834a0190d180b0966012052001013e0210d48b1834e2c42d983b435e0ff0d6801c35606f38f0018ea40a30508330ba02dc1538bb83622de1d70b881462dd,
0x455078717880000de2dc00106a403a1a702486940901a301612d00160a4002027c0425b30978ab02102ab1780aa45de2a717702841985d016e0abc3761ab0378ac43781ad0039c7800c2b30de86bc1fe75205186c45bc3b1171828c5ba3aa1700ad45be3c91768000f0e2f1001069c0381a5024068c0584b4005829000809f,
0x45c83b1171800035e27717900000d61af0368328b122302c108ac0e20131bd81dc9660121c0024897008605200540de2dc3dd8b6c5642f01da8b9475c2e200006bc4ea2df0840ac41122af1660ab45962ab1650aa45922a716406b859c2b516f9eec5b678717880005642f01551e1c5e200013f8bbc55278717880002f62ee,
0x457817315d85c457416f15c9e1c5e217b17700000e027317a00000da14c03583e4b1c2322c2863c0e20131be013896800b1c3817c97e04605200540de2dc3dd8b6c5642f01dd0ba07622e300006bc4f22f300001b429206b07c961845c5850c701c402637c02712d001637f02f12dc08a0a400a81bc5b87bb16d8ac85e03b2,
0x410049302611f006a0710098de40ba4b10078e380f24c601e029002a06f16e1eec5b62b21780f0c5d83ac170800035e16f16f8568ea60060bc8220e3e0cd13d00d035a0a513a8b7c4ee2f213c8bcc4e62f5038804c1480153c38bc44fe2ef3dd8b6c5642f00000ac035e27c17b0bd00000701398bd400a17915f05dc57a175,
0x40001af0ba8bd400006d06581ac10248203912041bc0710098df009c4b40058dfc0bc4b7022829002a06f16e1eec5b62b21780ec85c83b1171800035e17317980000d61ae036852090a17523f04600e20131bd81dc9660121c0024897008605200540de2dc3dd8b6c5642f01da8b9475c2e200006bc2e22f200001ac0da06d,
0x45b62b21780000afe0702ce06bc5f207e01e055888e04a09d00242861020a08adc27e2b609e8ad428a0030001d4868423f17c00cc48e22812284a848612912084a047e227000092065a56817b80000da0fc03582049140b0240823c0e20131be013896800b1c3817c97e04605200540de2dc3dd8b6c5642f01dd0ba07622e3,
0x495e1f00518b747622e31d50b800000a40d28bf00080a1012027c0364b405a12bc3de0a316e8ec45c63aa17000001481a317d80083560700d682943520510d3812434a0480d180b03622de00006b85602a61540ab85542ac0528be800006b14381b41363940c08ddc0ec4cc0dc12bc06e0a400a81bc5b83c91768ea85c07bb,
0x42b22430ac09042ae23f08109240300003a90c5069014318000142ee16f0ba845c2e61160b884542de03f0bd8bb800030e0bc11ec5fe004050821c13e01b26202e095e1f20518b747822eb1d50b800000a40d48bf80080a101c827c0364b805b12bc3e20a316e8ed45ca3aa17000001481a717e801014202404f806c9680b5,
0x455a12f0d88b787542e000001c4b662b00528c0c0080a517d027c10a0a10130abc2685bb03216e002c37f04e0df00d81af17992080e448106f0a9c17e2a90768aac25c2ad097828c5ba3b21720ec45c62b217800000e25b31580c502e630200500e44ba03712e000007403c223152868630108180f427c24601991343ac245,
0x400a09808682a821608b003808821e00138f81bc14a03725703881462dd1da8b9475c2e21d50b8000030f0d58c5020c419182802000a098004830800605620c022882802d209834c0003141878c4400c107182038861c1300d5000855c2fa0d682943520510d3812434a0480d180b035e01325780dc54e0bf15483b455612e,
0x4628305008043421610b085104860c0090278424152419182843c00271f037800061e1ab18a041860e025108860c41e182106861041620928b00bca3a24e0020020006056003808842600d0000c3ce3c314004104860c00405080e413e03125c03909661f518c03d862607b004002000605620e843082c03d2098424210010,
0x461e1ab1848094422183107860841a205105881000021228b8c2002010b01f04340b4109054841c11441b03e108c0ce41909b000021c31518b8c7c01230701d02800084c6090827c0ae32603e92c43e80081830c4460842b087104c1a6106183801c04471f037829406e4ae0710f0c5d80a316e8eb05c23aa170000061e1ab,
0x4b663431bc8dec70e071185004021a10b0858428212109083834c00010e2098c1402010d085842c214109084841c1a6412017801001000309a945c6100091838c783fc3160fc92f80564b601902780080a101212d01c6314182829406e213006843c00200701112b81c471f0378ee85d03b2172028c5ba3b11718ea85c0000,
0x461a010084857c20e10e085822c21a0aa000043883242b18600142e611d0b882382de05c249827890203603600002ee0b1035852c2ea0b00bd8bb80de2dc0000c7c70e0701be0e382f048a18580142ea0b00b884602de0350bc87882e630224585348fe1a923e810c8f62730bb829c6ec0170bd8bb85642f000000246282b0,
0x47622e30000c5414227d03501c06220251088ad041e2b31068ac84162b1109803400071e004043462024a28c881c0080081080094006249107840441a0ce105840082a1c5003808842600d0001c780103110858c3c06624510a090c42624110908fc4220001240918a9630e00485043a613f0e904f43a20000a20508274447,
0x4b0218b2bf018c6f00412da053c140004052857413e05725881342f62ee1d60b841462dd1590bc00003151870d0c07a3440d689f46240050ba85e02e61e60bb84642e208e0b781709221b224283e890203603600002f21c11be8058b720261c08258b7a1521c6825cb920a20bd8bb80de2dc3c38bc47822eb1590bc076a2e5,
0x471028024607a41420262dc00586f803624001701462dd1dd0ba05642f01d88b8c00016f2da80f46222a603685104fa30e09f04f0890314017945c40c4130e20c3801c2120dd043854a006006000000a71f18980142ee0d20ba85702e615b0b8841c2de1c30bc82a00e031103585184f60bb13c81884ee06113a81804e618a,
0x495c01b04f00103522fe0d38bf434a2fc0d18bec3622de1d60b847542e00518b7400030e0d702806880a417d001013e06e0528be8b8605515784c070e27d2d9025456223b2c788cc6ec09b1aa89a86a606a2bf018c8b016922b012c68407e0a0002488e30d0a18230276029245837c35e2df15483bc5560f015683c4b8823c,
0x41661aa001068c03c1ad0ae86a40a21a702486940904b10078aa41de2ab0780ab41e21b116f0eb05c20000d716d407a0a518b04c455c07018882cc3540020d1807835a0a50d4814434e0490d2812096200f0520be856223515483bc5560f015683c43622de1d60b8400030e0d716d414034418a800835a04d0d58100960057,
0x4b64021257006c13c00409d80a48920421a20c5421a310004805061e02f2098c1421e00128b8c2042600d38f8c4c0e204323e00d43462fb0d28bf034e2fd0d48bf814a3160d78b7cb680c00378b703622de1590bc07742e81db0b987642e41d70b887542e00518b7400014400291e82de37901e89f41403170988ab80e0311,
0x40de2dc1da8b947622e3000051000a47a0b78de407a27d18a004021603e08480f420e02d20d83d482e0f420a819862e11018983606223140a1002427a16609f816c28204b22581408a614322781a48ae06a036000068c0271a702dc69402e1a900a80d601f0d600086ec01715382fc35604025f00ac9741b525b00c8964031,
0x4b122782c286a870627a1bf86b4b001461bb807c0d400003680d87020961be8058b7a1522dc80981403170868c4001201418780bc8263050878004a2e3081098034e3e31324001709061e424205d090e1e7038810c8f80350d18bec34a2fc0d38bf43522fe0528c5835e2df2da03003622de1db0b987642e41d50b805642f0,
0x47822eb1da8b947622e300005bc358070187028462c010084835021603e20f83dc8360f508380b463616818b844082a066229850c89e069188823069c0b71a500b82840090d6000827a0db0a0836827e0d909d80a4356040228068889813e25d054c96c28a224810895c0441a688c46920bd2df8150b760641a2062cb66017,
0x45c20000d706b0b6a1aa0528c602623110598ab80e04b1007829000809f00d92bc0803ac170828c5ba3aa1700000b6a30e05006ac62e0172d901106ee01f25781000d40000d500080da0360d482e034e0b61be805834a0b50d182d098a08725c80e4b7202625a80908f603f240017035e2df1590bc07542e00378b703622de,
0x45d63b51728ec45c60000b786b014231718b028062e30f18486a863007102196d018047c01a86bc5be2b217800002de1ac1bc8c646320000d706b0b6a1aa18c00083522fe0d38bf434a2fc0d18bec14a3180d88b780001ac0d716d4354319001068c03c1a9028869c0921a502412c401e2a90778aac1e02ad07886c45bc3ac,
0x41480040508c5c13e03815383b80da0802da81046f231923d80fc8f8035249813035e2df0378b705642f00d88b787862ec1d88b8c75c2e20518b747582e100005bc35831618b0c3c61207104186a800438f00d06a41701a705b069416a1a305a172c0764c504392e40724b5012124c0981af16f86c45bc2b21780f0c5d83c1,
0x464e03c2240c6804035a05f131c0b25960a717280343c31760ac85e00000d6827c92406d13e8e3c63201b04f001095e04005281c061e3091d50b801462dd0000ab81401ab18b80000d606d038832471c0f21bb8254b942402d984c064c12015701c061e3090d5000835201d0d3807034a0190d180b098c03c25a002c966012,
0x461c27a1a28d0c69034c1ad0c9c2ec03c18e0c0488e04a2a586202740091230b3455e1c201d804428a0033a9801ce3e00c0038038f762db00006b435430e13d0d0c2ec03c09e04f828014218d802428616b0a082b827e11109e843c8be09a228850089a06801c002806e13909d80a40760110a2800c0007521a28d2069835a,
0x48ae06a22781a4896050224810800a31401e0c702ee0e10a2800cea600700480508263050878004e3e00c00380388f603f24981300001ad0d50c382de27a1bc8d146863471a58d4c4fa3481a60d6864e31a019891c2062450ac890c2b02410ab88fc20414218d85041ae13f05584f41ac44818d0924030753003800035a1aa,
0x42824510a0154427a44d03400e001403709c84ec05203b008851400624900c0000ea43451a40d306b403c2240c6c01214306e050409613f02d84f40a413b01491780fe457035113c0d244b02811240840000a20d1468e34b1a98d6864c03d18a066462830020c8c3028400921504e028204b09f816c27a05209d80a4004008,
0x492604c0d78b7c4fe2ef1da8b947622e31590bc00de2dc1dd0ba07642e41d70b887542e00518b747582e13dd8b6c0001ad0500c382de27a1bc8c7406624708189142b22430ac09042ae23f08109240300003a900f028631c0818918066142004891444a141057090c43813f088890443423f10c84f421e563064117c134555,
0x44f803425c854496a08413c81884ee06113a8180b780962dc0058afc06b1c003e86f803603600000d601f1a900a869402e1a3009c6ec0171a1008c97c02b25b00c89640312d9008495c01b04f001014a00f25804784e62f41a20c540e20432da03000760110a2800cea60070d58c5c55e1c223d80fc8f80352400170908174,
0x446835a0c00d0c3e62b005293180784af01b829000809f01c01b41005b502091ec07e47c01a924c09806f16e0ac85e03c31760ea85c00a316e8eb05c20000d682802de37818c802807206801b80c08980ac22381282740090a18c702820d709f82ac27a0d62240c6c07a3141938c686b60ec2cb827c71e3191a68244692028,
0x40221450018000ea454a1a180f062a30e1238620000248187152c5be00003681ac0d601f1bb005cb6402104f001014a00f2580478afe0bb1a20c544f431d038810cb680c01bc0c6435e2df23e00d48f603f0378b705642f01d50b801462dd1d60b840001ad0500c382de31a00001ac0da0710648e381e437704a97284825b3,
0x435a0a01870de44f60a418e8c3083019921504e000010e1938c5400631b03612040a637d00b0c5415a5b9042113418a4b40140ac85e03b1171800035a09f03885dc07a1431a48c6410649303a8e3c0343270b5972c0b245f13793180402b21780f0c5d80000d6827c0e217701e850c6b630118684ec094446180850c63803b,
0x402e34201197101424be01596f81405ba04292d80644b201896c80424ae00d8d105f409e00206bc02a145001843462000900a104c60a10f0009c7c01800700705bc63454b16f892403075300395fc17647b17f85e411017b17701bc5b82b21780ef05d23ba1740ed85cc3b21720eb85c43aa170028c5ba7bb16d9e1c5e2000,
0x41ee41b07a90540cc004004000c6363141800d2463232618a0d6c602142004850409613f02d84f40a413b014915c0d444f034912c0a044902100f062a31b03a0c5c15e31104685d800a17504805c40e6173039123413a487041120c13847d02181c000006d03581ac03e3880328d4805438202a0df80c834a0170d1804e376,
0x400030e0b70ddc6f80701c70e302ec17818f00142ea0900b881cc2e63020bb83482f20a8246827490e0820bd8bb800016e15809e8b663831c480f462807118c8840420025297896041e1011068338416100215035442600d00480508263050878004e3e00c003803800030e193000c21630100804241a810b01f041c05a41f,
0x462a54b16f89240307530038d080464ae00d89fc5de06f16e0ac85e03b11718ea85c03bc1748ed85cc0000d68c382dc09f15809e828634919000d04fa1c113c8b044ee2c013a8afc4e62f413f8bbcf0e2f100009e80e017918f80142e611d0ba85e02e208e24982789221b224080d80d8000035807c8f62ff0bd8bb80de2dc,
0x4a460f828f866ca320f329384dc0002121880c5863431e0028c8400a1750f685cc23a17b17700002dc1780b805d892431901a09e40c427703089d431a27d05e95f80d65850d581b000006b00f91ec5fe17918f89cc5e807118c8df402c31505696e410844d06292d005037600b96c804238202a16f8140388032971014203c,
0x45c00a316e9eec5b60000d6828061c27a1580c9006827d07609e40c427703089d40c059704f95f80d606c00001ac03e47b17f85e463e27317a09fc5de06f16e000061c27a1bb8d6c71c07019180402121be0838ac021a31000480508263050878004e3e00c003803800030e085082c644025106849041e1861058394422125,
0x40a834e05b8df80c834a0170d1804e37600b8d080465c405092f80565be05012e836a5ba04292d80644b201896c80424ae00d8d105f409e00206bc02a0a505285140062130068024028413182843c00271f006001c01c16f18d152c5be24900c1d4c00e17b1770ac85e03c31760ef05d23ba1740ed85cc3b21720eb85c43aa,
0x42e00001870d088f631400285d412017103985cc0e417706905e415048d04e921c10448304e01c064638f00d172c0b24c60100d6862832718d80080100051908c506003491900c7c3b831b0b40c5c220311046050801214102584fc0b613d02904ec052457035114c28644f034912c0a044902100f062a3880328d48054382,
0x47742e81da8b947642e41d88b8c75c2e21d60b840001ad0528c9c01403913180dc27844e02d91341b200001d00f069234a09f8c9801403709f80e427645106d91280a400001d00f068c34d09e8c9401213f08984f43b60000a2050828013a22b8c8001403913400dc27845602591341b400001d00f06923520a08c685fe179,
0x46f00412da00e013c0040528c9c1462dd1d60b845642f03dd8b6c0001ad0500c3865000a01b831c07213a22f81c489002909d002427e32609e8c9428231a0a18c706b41801a987fc6981fb1a587e86901f81a387dc68a11e01e857498c03c25f811897008625b811496800b259804896200f01d804428a0033a9801c7862ec,
0x496c0321a900a897c02b1c30154b8406e004002000e022001815800a02f1870ca08263050878004a2e3081098034e3e0cd1230c384920182a50c54ea60071a1008c95c01b04f001014a3271590bc07862ec0378b701462dd1d50b807742e81d90b9075c2e21d60b84f762db00006b414027b01e04ec63a31d13d0c905620d1,
0x40d61462b103a0b2c1922c088a864c07d1888c1085630c083004021a05a20c013c0e230a08580f821203d211819c62a30720d81f082e07b18f025062c0ba18902e4ab40992a90318a9c0c401c002806e03022b844889e163225858488e04a01d80445620d12d900846f00412da00e068c02725900c46f40c12db06d069402e,
0x401213d16905045ac27d076165c13e06c00001ac03e47b08a851400617904401bc5b87871788000ea437713d81c028424709d00e46b638e09f05c46540050ba85702e615b0b8841c2de1c30bd8bb800017813909d04ec2780bb01c46520a7038033cf0e2f100009ec0121771920068b960591c7027c98c02003600006b40c8,
0x435a09f13d80240e014212384e807235b19500242822d509e8b444fa0ec2cb827c0d8000035807c8f603f0b70cac2e232a0a2800c2f20880378b70f0e2f10001d486ee27b0bb01c028424709d00e46b638e09f0c6400a17508b85cc22c47a00f81a800006d04f124863217b17701bc5b80001bb85e02ec0701c705c02dc32b,
0x40ce41703d905418431e04a0c48172310049956813254e0621530186457089912c2c444905584f863238f00d172c0b24c60101d4c00e37600b96c804234601392c806234a01712d806435201512f805634402692c00ae179044043c00271f06685dc6482b21780f0c5d87871788eb05c23ba1740ec85c83ae1710ea85c0000,
0x413c0040528c9c0e23290bc82204e618a13a81804ee06113c8188afc2290bb8c90010008003808800605600280bc61c3282098c1421e00128b8c2042600d38f8334f0e2f10518b747742e81d90b907542e000006b414027b01e0c6465617116a05bc5a627d095961c45e31703e106807c10a00804340b410901e841c05a423,
0x47742e81d90b9075c2e200006b414027b18e82e862e3072a9031863c09418a013c89e1642ad026483230c09e00248ae32021501f42820ae09f85a864e0e822f8268ac60c81ad8ca807000a01b80c088e30d09d8c7448c30e2a50c5428631c01d804428a0031248060ea60071a1008c95c01b1a500b896c0321a900a897c02b,
0x40001441a38d4c27414209f00f46320090a0812c27e05b09e81482760290a182988ae06a22781a48960502248108078319004002000a02f0018158a2e3082098c1442600d087800400e02238f833428a0033a9801c68c02725900c469402e25b00c86a402a25f00ac61c3281a2013496005704f001014a3270518b747582e1,
0x488e30d01d804421e00138f829048c30e1248060a943151a1008c95c01b01e8c6428a0033a9801c68c02725900c46a402a25f00ac13c0040528c9c0de2dc1590bc076a2e51e18bb07622e30518b747742e81d70b887542e01d60b847642e43dd8b6c0001ad05004e828413e00491586480090a0812c27a05222b81a8896050,
0x40e230a08580f86fa01608380b462a30720d81f0b7208420a830862c0ba25a00a06200930868168aa40c61a401a0a980c3211819c89e164226043c8920d618f02502780092ad026428204b15883446ec0172d900846f00412da00e06f40c12db06d069402e25b00c870c0552e101b868804d258015c4f631d01c002806e030,
0x46f80700b88ca400006d07d01ac2964840bb122c2ee06f16e000070e31918f0e000e017718500000da0fa03589d490817623f878c2ec32b0b887a02de0df2450c2c7020961c78068b7a1512e5816497009126300806981411ad0320aa81272b103a06300f618981ec64c07d20e843082c03d2158c302f231f084004083004f,
0x464e17b1770ac85e03b51728ec45c63c3176028c5ba3ba1740eb85c43aa1700eb05c23bc1748ed85cc3b2172000035a0a009d050827c00918500000da036035807c90005c23d80fc2dc32b0b88ca42ee30a0bc8c7c0de2dc0000ddc70e27a1c70c6463c37c1c001c065400003680d80d601f24002388f61150378b70000377,
0x41ae140190115864837600b96c804237802096d007034a01712d806437e03216e810a38202a16f814038602a97080dc388032971014234402692c00ae27b18e80e0014037018111c61a03b008843c00271f052091861c24900c152862a34201192b803603d18c85140067530038d1804e4b20188d480544be01582780080a5,
0x408617705381c065438104b0df402c5bd0a896e41084b804892d005034c0a08d2027a55409395401ce31f0338c601ec31402790880b441d0e3906415410c0080e3c03410b01f042407a107016972c0b241b03e105c0f6415061131804031605d0c481723100498d68134552063153818854c061917815c44f0eb912c3aa449,
0x405e4131828024614517184084c01a10f000801c04471f052091861c54a18a80f463214500189240307530038d080464ae00d8d1804e4b20188d480544be01582780080a51938c386500a316e8ee85d03ae1710ea85c00000d6828027414209f0c8000a17504805c40e617303905e42e416f01a923413a487041120c13847d,
0x461c3281a2013496005704f001014a32713d8c740de2dc1590bc07622e31e18bb01462dd1d60b847782e91dd0ba076c2e61d90b9075c2e21d50b800001ad05004e828431900285d412017103985cc0e41790b905bc06a48d04e921c10448304e11f408617705385ec5dc0001bc8dfc7063891a280240e230a004000c26a005,
0x4ab40992a70310a980c31230c3807000a2a50c5407a06922f05a88ae113227016c89616222482ac27c32001b80c088e30d01d804428a0031248060ea60071a1008c95c01b1bb005cb640211bc0104b680381a3009c9640311a500b896c0321bf0190b740851c10150b7c0a01a900a897c02b1c30154b8406e1c40194b880a1,
0x49061e50bb0cac2de0df2450c2c2e23290bc8c7c0e230a1be8058b7208425a00a069013d2a8039c62e07c18a013c83403e20c822c214010086816821203d08380b484606720b81ec82a0c2004002000a02f001815871e01a28b8c208263052e5816442600d087800400e022263008063c09418902e462009338f82906b409a,
0x4b880a12e101b897c02b2df0280b7408525b00c89640312da00e09600572d9008495c01b04f00100760111248060ea60070528c9c0de2dc1590bc07862ec1d88b8c7782e91dd0ba076c2e61d90b9075c2e21d60b847542e00518b740001ad0500c904bc03c18e11183a80003a90d0c61e14319000000da03603586b4900119,
0x4b72084109803421e001003808862c0ba25a00a063c09418902e4e3e0a42a903186900682ad0264a9c0c41230c3807000a2a50c5407a04201b80c08ae112227858c8980ac225858489002922381282743190a18c804f631d1a2013461c3281c4019470c0551a900a87040541bf019069402e1a3009c6f00411bb005c684023,
0x42e206f16e000071c3271880de40e017718380000da09e035869c9240e123e85c42ec32b0b7837c91430b1c78068b9605926300806b40c82b103a064c07d1888c1085630c083004083004f08580f82e23290bc8c7c21a05a08480f462a30720d81f00e230a211819c82e07b004002000a02f00181586fa01628b8c20826305,
0x461e30701a09ec32427d07489e40c427703089d40c059704f95f80d606c00001ac03e47b18505dc60e17119489cc5e837d00b16e404c38f00d172c07627f17781bc5b83c31760ac85e03b117180001423421bb8c9c6203790380c2c6561790b805bc07e0001c70d086ee0700b805d88f630a00001b413c06b0d392481c247d,
0x41224b901c904c60a10f0009c7c148246019892403023f0ab090425024309489142545690a20d842444cd0aa919022803600500e40d034901412d404844c05600ec02275300380f40fe35b010131c0740a0192117c0e217b1770ac85e03bc1748eb05c23c31760ec45c63c91768ed45ca3b61730ea85c07bb16d800035a13b,
0x44004b10268d544d234512f957444054d0498c8433c311182109039232603e841802010908610ac61810d055042c11641c07b106009e0081830ac41a20a51938e3c0345cb01d801c4b632d17b8dd802e5b202212bc046343018111c09438202a16f82a64bb05b8d3c3464530b28c541ce5510d08c6424e55513291403b034d,
0x40d034901412d404844c05600ec02275300380f40fe35b010131c0740a0192117c0e217b1770f0c5d83b11718f245da3c11758ed85cc2b21780ee85d03aa1701eec5b60000d684ec0e230400285e416417504805c40e616f01a85cc604492041923413a48704111f408617705381c06163880328de00825c414616d029e4c1,
0x41042b1068829464e38d04b972414438f00d172c0765b202212bc046343018111c09438602a97085164bf0150d4c4ce4570890e080a85be0a992ec16e34f0d1914c2ca315073954434232511195844da45c0ef8d644044c5043891806624900c08fc2ac241094090c25224509515a428836109113342aa46408a00d8014039,
0x40e2304035807c8f63141878c1c6ec0172d9011095e0231a180c006c00a01e81fc07206822f81c48980ac22381280760113a9801c69202825a80906b602026380e814032413f8bbc0de2dc1590bc07542e01e18bb07622e300006b427630200285dc2f217905905bc09817505805c40e617318112401fa492041922c29a487,
0x435a14201e8c2c00006d01b01ac03e48002e11ec07e06f16e00006f80701bb85bc61431f13d8220f0e2f100001c02f230701a09f41d227b05d89e40c427703089d40c057e03581b000006b00f91ec62827317a09fc5de06f16e00000e03771a10c3860803413e83a44f60bb13c81884ee06113a8180afc06b03600004e62f4,
0x40d4314004850415c13d0ed04fc22245f04d11544cc4510a005140067530038d341224b901c8d443fa4bd0db0d6c0404c701d028064813b1810f0c5d83b91738ed45ca0000d6850807230e00484f41b614106d04fc1b24500d1113027c1450019d4c00e34901412d404834d04892e40720a019204ec6043b51728ec45c6000,
0x461842a03e906009e0081830c3860834301800d801403918700f46164471868c9c1c2143180124c13c31518881b000003b00885140067530038d240504b501204ec604413182843c00271f07f05d865617918385c465238f00d172c07616f1850df402c5b9013028064806f16e0ec45c62b21780f0c5d80000d681c06ee27d,
0x44e62f40bc8c1c4fe2ef3c38bc47862ec1590bc07622e300006b40e037718a002806e03001c8c3807a30b2238c342863201a103a461c16f2bf09c48f401f0350c500760110a2800cea600709d8c082ec32b0bc8c1c2e23291c78068b9603b0b78c286fa0162dc80981403241d88b8c5642f01e18bb00001ad0380ddc4fa319,
0x45642f01d70b880de2dc13f8bbcf0e2f11d50b807862ec1d88b8c0001ad03805dc632025108848c41e1011068338a3819a085004083230c084857c21e001109803421a3100001c78010315002841841442b18500d04f60cf13e8c644f210613b84144ea1040bb0cac2de30a0b88ca46fa0162dc809871e01a2e580ec140324,
0x462208c22481080080081a20c4800631b18a0c0064c0dc0a10c2c8bc07f0868c400783150048050a962df18783748f627203500000da09b2bf018c82630513e00d021e00100380884f60cf13c84184ee10513a8410e3e0fe1248060ea60071a480a096a0241ad808098e03a1398bd068402325701101403242d9805c6ee314,
0x42f23070bb8c645642f01d70b887622e300006b40e01431a30c7c00a17516d05cc5b217116c05bc5ae17b1770000ea41780bb050c4f83110d4160c31806a188800014207018a8d186f627d18e83046f61a82db0540b0618c259809c68e05022503606240f420b00f4210010085835485630a105839420e02d28c83cc82a066,
0x400631b193037021a31022f01fc0120a6087800400e02218a0c0061e32001e0c70e3e0473a9801c69202825a80906b602026380e82f23071a1008c95c0440500c90b660171bb8c502ee3191590bc07542e01e18bb07622e300006b40e014318e8304b6c1501bd8c7496602718a0c0069202825a809014032413e0c44ea6007,
0x42f62ee1e48bb40001ad0a10c3801403701800e461c03d185911c61a14318e8d080464ae02216cc02e37718a00ec0221450019d4c00e0a019204ec6043aa1700ac85e00000d681c062403d084004082e0f408583546260d82158c28896050105839468c31f08380b4a320f320a819862208c224810868831213e0c44008008,
0x48ca14401b002807a30b01d804428a00309d8c080722701b0848899a1552b40bdc4920183a9801c65817a24c0a2072a2482e883302ec0050b984709200fd1c6825cb920a20b781302e20e00bc82c86b602026380e89240831c78068b9603b0ba823c90006c1be8058b720260500c900e03121d88b8c5642f01e18bb07822eb,
0x40824b10268de408634502111f011a44804605d800a17308e12401fa38d04b972414416f02605c41c01790590d6c0404c701d124810638f00d172c07617504792000d837d00b16e404c0a019201c062403c18e1d4c00e1421870eb05c22b21780ec45c63c31760f045d617b177000035a31117b802428216e09f85b427a16c,
0x4638142187001001000318d843462010f000801c0443140298c980ea0090539c7c1fc17600285d411e17308e05e416417107005bc09848003612401fa49204181c062438f00d0d6c04038d04b8df402c5cb01d931c0745c905116e404c0a01921d4c00e3ae1710ac85e017b1770f0c5d83c11758ec45c60000d68c0829e5b5,
0x40161a505a868c1684c504396f42a44b901c96e404c4b501205bc5ee17b17706b46041b116f1eec5b62b21780ec45c63c11758ed45ca00003885e014230a18b06b46040000b78bdc2a05b706092cc04e37b0d48d1c0a047e0b991281b031207a105807a108008042c1aa42b185082c1ca10701694641e64150330c445ee03c,
0x44fa0bd23d8bfc6f806c2c288b061e306240814c6903002098c1421e001004829814230a0bc82a007831c3a98018e3e04713d034835a3020d88b781462dd1d60b84f762db1590bc000014303885dc62830b02985d800a31507185c42ea17504785cc1bc1aa00112104f248003606bc02a1a905c0e0412c1a705b0df402c0a5,
0x46fa2772c208b48980ad240046462830b13d034814230a0bc82a007831c3a98018e3e0470d68c083622de1d88b8c1462dd1d60b84f762db1590bc000014303885dc5fe0020d4814434e0490d2812034602c052001013e0382da8c605520ed15382fc3563170d78224b6409515784d055a13315584c856015a1bb0324b70016,
0x413e0850528c0cb760642d902546fe09c1bb032490407223d84581462dd1d90b905642f000001c41402b00b98c3800a17504785cc1bc16f17b85ec5dc0000bc05d82e0481185800835201d0d3807034a0480d180b096800b052001013e0382da8c603563170d7822455e196154865454e1941580568b7219713e81e86920c5,
0x45fe179054104c60a10f000802414c03c18e1d4c00c71f02385bc5ee17b1770000286071181801013e06e0528c0cb860552d9025470e14d1bb03249140b023d845c2e80050b98c385622382dc00586f806c2408c2c2e210713a8634b0a07a0508c281462dd1dd0ba05642f00b78bdc2f62ee00001c42f017613e8d20624004,
0x4b0a37c183000834a0190d4814434e0490d180b0966012052001013e03815383b8b6a3180d58c5c55e13415684cc5561320d68c083622de1d70b881462dd1d60b840001ae18a0280b722ff03015f80c62740838d080fc170002911c2c01750ae05cc2b630f18309e431e2770c70c5415a58405e913418a34818909f0622177,
0x4b7230611b0c4c3ec2ae03806a80041a500c86a40a21a7024868c0584b300906b46041b116f0eb85c40000d70aa85585b715302945fe2ff0508098b700161be0c1862a0ad2c202f489a0c501e0c70ea600638f811c0e2303240023835e2f21d88b8c5642f0000050c4fa1711a48c2800006b0d501b435606f16e00000e0481,
0x40081a917f069c5fa1a517e068c5f63b117186b46041b116f028c5ba0000d70c5413c0a417f8c5c55e0d00d500083522fe0d38bf434a2fc0d18bec14a2ff1538908b6c2372e7090c6f41481c90a140d800003583e41420261be065c55a13315584c8f762db0d68c083622de1590bc00de2dc1d88b8c00007023f925c35c584,
0x40a21a7024868c0580a417f8ab447e2ab0cc172c1e438f036827c04206a00016cc02e06d01b0ddc6522af0cb0df402c2a90ca8a9c3285b918316140f43141800d246141af17912583dc493070120011c47e08c1d4c00c71f02381c46061ad18106c45bc2b21780ea85c006f16e000028627d0b88c2c1c64b501206a80040a0,
0x424031f0bf0c6c2fa3170be0c441663140bd86a80041a900e869c0381a500c868c03c4c601e12fc08c4bb02c12dc08a4b400592cc0244b1007801c04410f000884c01a00905300f06387530031c7c08e1ad18106c45bc3c31760ee85d03b61730ec85c83b11718eb85c43ac17080002861ae0528c000041ab03806940901a9,
0x42de2f700005e02867520bb0c2863c37600b8e3c03438d04b8df402c5b2022172c0765c905116e404c0a018b92bc0802af0680c3c6121aa00106a45fc1a717e86945f81a317d829460017918381c460616f17b8ac85e03aa1700f0c5d83c11758ec45c67bb16d86b46041b116f00002861760d70c1801000318d8014642326,
0x413603c18e1d4c00c71f02389f006827508209cc5e827b06781c460627908309dc20a1761830ddc0ec4af01b8e503024cc0dc029002a06f16e1eec5b62b21780f245da3aa1701e1c5e227f17780002861af2bf8c286147530031c7c08e17918381c46060000a185d860c0050ba8bd42e62f30d70c182e230b13e0c442f62ee,
0x406827b06789e420c27708289d420817618309cc5e807118180f063878717889fc5de1b116f06b46047bb16d8f0c5d83aa1700ac85e00000a19d4861600800280bc00605600380888263050878004a2e30810980340120a601e0c70ea600638f811c0001431878bb43c232c0bd119434c4981430d8032606a00016705f206d,
0x45ca3b1171800061c1ae2d902845e20090a085b827e16d09e85b02761140a18bb40001442320bbc6167530031c7c08e0000a18bb40fe35b191917c1b837600b8e3c03432709096c80885cb01d931c0740a018b92bc0802af06806a80041a917f069c5fa1a517e068c5f60a518006bc61457e0318d080fc4470b00c3c5da27c,
0x4156143176800028813c09d112460031b193048062817b0d5000835201d0d3807034a0190d1807898c03c25a002c966012258803c35a3020d88b787862ec1d88b8c75c2e21d60b8400010e00186b814a2f400106ac0801a905c069c16c1a505a868c1684ae022131410e4b901c92d40481ad18106c45bc3aa1700f045d63b5,
0x40041a917f069c5fa1a517e068c5f60a517a084c01a10d1880024028413182843c00271f006001c01c3c31760f045d63b91738ed45ca3aa1701eec5b61ad18106c45bc000187000c35c306012884430e20f105883430852d0d014844a051d12690a039a41c0e31060114000109000c628318192082820e30300485041ae13f,
0x491e2831c5847c986154052005435c3063dd8b6c5642f01df0ba82de2f70bd8bb876c2e60000c3800606d0848b9c04a2110c3883c41a52d0d014944a620d0df90a039c4200e40420020107181882c64410b1808c9c2423251008c743f83190720c545fe4c701d131410e4bd0db12e407209f00d828062e4af0200abc1a01aa,
0x45642f00b78bdc2f62ee1d88b8c0de2dc1dd0ba07642e41d70b887582e11da8b9400030e0018c5007810b17a00944221261078398a56255291894841a1bf10586f884c1cb20f035042600d00480508263050878004e3e00c003803863607424383ec70607825d816064611b0bb00142ea2f50b88bc82e62f30bc8c1c0e2013,
0x46f205d258803c68e0ea2c183286f6077259804827e3261a584acb0e1491bf817896e0450a08c680760113a98018e3e00c003803869007a2c206b06a612d13e0bd85620892c7853070e05f25f81180d800003582046f804e25a002c9020530bb00142ea2f50b88bc82e62f30bc8c1c0e2013052005435c3060a18bb4f762db,
0x45c43ac1708ea85c0000187000c88c314185002806e0c701c84e88be07122400a400003a1a200f06b613b181898406c00a2a8886c07213a1230b4089002909d002427a3251a604b0b101b0242846863219c2908830420025107840441a0ce105840042600d0a2800c0120142098c1421e0011c002489700861a282f0b02147,
0x4028413182843c00271f006001c01c27c17b0ac411237703b12bc06e37902e92c401e37b03b92cc02437c02712d001637f02f12dc08a38702f92fc08c38e03c931807817600285d45ea17117905cc5e617918381c40260a400a86b860c14317681bc5b87bb16d8ac85e016f17b85ec5dc3c31760ee85d03b21720ec45c63ae,
0x427413c01c8b9c01403706380e427645f0f011280a413c00484ec60635a05f165829c49303a8c9c27042b087041802010b17a04245ce14118d04fc64c03d03f0d200f43530968d2c2563470750d14178343031961035858f0a6161c292583065160428e57f04d81b000006b04092040a603b00885140067530030434620009,
0x470009225c021870607825d816071217f26086dc71c07926300f02ec0050ba8bd42e22f20b98bcc2f2307038804c1480150d70c182862ed0378b70f762db1590bc02de2f70bd8bb87862ec1de0ba476c2e61da8b9475c2e21d60b847542e00000c3800644617a002427e1670a085a48a614222c86942862ed000051069c354,
0x469e0eb1a383a868a0bc1a1818c63219c2cb0538b222812c589ecb060ca2c0851cafe09b29088280d8000106009441632203581b4422123107861421630124981d4a3824c1938c6c62830a087800442600d01d804428a0031248060ea600638f803000e00e13e0bd85620891bb81d895e0371bc817496200f1bd81dc966012,
0x40067530031c7c01800700712c401e4b702292ec0b04bf0230ee85d03b61730ec85c83ac170800061c0a50d58c0461a13b025050c5da0000a2111c5ce1c009f00244840330a0876448a21d123889848222422804fcaa82642b109b806c00a01c8b9c27a3251a604b0b101b009d8c0c07a07e11f8be090a11a1ad02f86aa190,
0x40164b300912c401e213006801001000900a104c60a10f000800c5e844717385140067530031c7c01800700705bc5ee17b17701bc5b81ad18106c45bc3ba1740ed85cc3b21720ec45c63ae1710eb05c2000187161014a3061908c7c2fc31b0be8c5c2f8311059884c01a0040040024028413182843c00200317a111c5ce145,
0x45ca3b117186b46041b116f1eec5b62b2178000061c3440520c2864231f0588c4411a3170578c6c0e848b07e121c1f648306591f410017600281b000017918381ac1f20710098e1c0be38303c0dfc0bc37c0270de40ba17517a85cc5e617117906b80041a900e869c0381a500c868c03c1ab18092fc08c4bb02c12dc08a4b4,
0x45bc3ba1740ed85cc3b51728ec85c83b11718eb85c43ac170800061c13a01b89f414a2fa008042c21a109054841c11441d0ce90641303190720c541c64b901c92d40481aa00102805f41a917f069c5fa1a517e068c5f61af00a84346200040040024028413182843c00200317a111c5ce1450019d4c00c71f006001c01c3b5,
0x40be38303c0e0012437f02f0de40ba17517a85cc5e61711790d200f41ae00106a403a1a700e06940321a300f161060c1ab18092fc08c4bb02c12e010c4b702292d00164b300912c401e213006801001000900a104c60a10f000800c5e844717385140067530031c7c01800700701bc5b814317685bc5ee17b17706b46041b1,
0x4e3e00c003803835a3020d88b787622e31d70b887582e10000c3827403717b02245602f63dd8b6c0001af13e0c0060013d06b000028813a2248c2c64231f0588c6c0e83170578c4411a48b07e121c1f648306591f410006c00001ac35e5890960d3427e45106d84f001217600285041b413f06c85e460e44c09e01c4026387,
0x403a1a700e12d00161a500c92cc0241a300f12c401e1ab180829061414317681bc5b81ad1810eb05c23ae1710ec45c61b116f05bc5ee17b1770ef85d43ba174000061c13a01e0d1027831a17d0c0035c0020d4807434e01c0d2806434601e13e8be835630125a002c966012258803c14830a1a284e489230b0a2800cea6006,
0x42bc10906a148c1f041f07b884c01a10d188001001000900a104c60a10f000800c5e8447173851400623f17c0d0c62a54b16f892403054d13000e001403b0089d4c00c71f006001c01c03717b0de40ba38702f92fc08c38b08f930c2a834803d161060c27c18005d800a17517a85c45e417317985e460e07100986b80041a9,
0x46043ac1708eb85c43b117186c45bc16f17b85ec5dc3b6173000061c13a01e0d102783060e0090806613e0048914444241110850463455f1360d4c25a3570c8963c4f85930d881a800006d040123823648a05891f011a24710c0c8833e31e09b8c400cc52a093149824a414016884004a106008082c64420f073083424810b,
0x428434f075962c29406a00001b41f648603a0c685f414500188fc5f034318a952c5be24900c00e001403b0089d4c00c71f006001c01c03717b0e0c0f04bb02c09f060017600285d45ea17117905cc5e617918381c40261ae00106a403a1a700e12d00161a500c92cc0241a300f12c401e1ab180829061414317681bc5b81ad,
0x496800b259804896200f0520c2842600d00200200120142098c1421e0010018bd088e2e70a2800c07000a01d8044ea600638f803000e00e01b8bd80de2dc0b78bdc2f62ee0d68c083622de1df0ba876c2e61d88b8c75c2e21d60b8400030e09d00f06882fa15c0910066140004891c31224310f890443c13f0b3955c348453,
0x441a1240858578a5619f29183e083e0f7191846c63607424786c490e14a03500000da0ca2c90644b140eb2c103a86ac26b1a7050868c13b22d07788a416622501482783060bb00142f230713e0c000e20131c5847c7060781bd81dc2ea2f50b98bcc2e22f20d7000835201d0d3807034a0190d180783563012618550976058,
0x46081ad18106c45bc3b11718eb85c43ac170828c5ba3aa1700ac85e00001870d086225810380c2800006b13a01b410037902e91f011a4b100785d85d40a400a85e460e06f16e0eb05c27bb16d8ac85e000018896040e01af18300142ea2f50b98bcc2e22f20b78bdc2f62ee00005e02ec1af1750094416322108849841e0e6,
0x400409e17f86a45fc1a717e86945f81a317d86bc02a3aa17006b46041b116f1eec5b62b2178000061c3150520bc4020109054841c11410d1880024028413182843c00271f006001c01c00018704288302dd00106a403a1a700e06940321a300f06ac6024b400592cc0244b100782900080a117886bc60c09f01096cc02e377,
0x401e0a41788c5013041816e842c61e310049891806624510b890c42c24110a953018634417d00e001423f17c0d0c62a03b008952c5be24900c001001000900a104c60a10f000800c5e844717391246161450019d4c00c71f006001c01c03717b06b46041b116f0ec45c63ae1710eb05c200018704e807830402012b80361aa,
0x40c627c18001c40261ae00106a403a1a700e06940321a300f06ac6024b400592cc0244b10078d080fc4471738d8434c46417785140067530031c7c01800700706b46041b116f0ec45c63ae1710eb05c200018700f414a2f605e160460c27c18001c40261ae00106a403a1a700e06940321a300f06ac6024b400592cc0244b1,
0x45bc16f17b85ec5dc3b2172000061c31417886746320e420e04349720390850b7414031715783408320980d5000862a2f10d48bf834e2fd0d28bf03462fb0d78054008008004805082630508780040062f42238b9c28a0033a98018e3e00c003803876a2e53dd8b6c35a3020d88b785642f00000c381482ef17c967432657e,
0x407c06b04084285ba48102990641300040040024028413182843c00200317a111c5ce1450019d4c00c71f006001c01c37c0270dfc0bc4b702285d800a17317985c45e417517a85e460e07100986b80041ab180869c0381a500c92cc0241a300f12c401e1a900e92d00160a417781bc5b83b117186b46043ac1708eb85c41b1,
0x400271f006001c01c41817c01bc5b83b117186b46043ac1708eb85c41b116f05bc5ee17b1770f0c5d800018708345ba0251068338416100108848c41e1850850b74a3819a1098034008008004805082630508780040062f42238b9c28a0033a98018e3e00c00380386282f10000c388302f8057920c19631607a81b000041a,
0x47642e40000c3841e2f100001ac0da06d0a4124c0ea47e0b98c9c4b231212594bc41e51a104001001000900a104c60a00317a111c5ce1450019d4c00c37b03b8e380f24c601e05d800a17317985c45e417517a85e460e07100986b80041ab180869c0381a500c92cc0241a300f12c401e1a900e92d00160a417790ac61810f,
0x48be07109d0c1007a2f613e0c006fe05e25b811470607825d816071c07926300f02ec0050b98bcc2e22f20ba8bd42f2307038804c35c0020d58c0434e01c0d280649660120d1807896200f0d4807496800b0520bbc21608b20c0be02862ed0378b707622e30d68c087582e11d70b883622de0b78bdc2f62ee1e18bb076c2e6,
0x400030e16f80402122cf08380b448e18920a8198aae1a41888c2807000a2c002f006e0c71a20c0c69e0eb1ad02f8b1614a2cb06cc0d4000036832c90c07424102bc6340f818b066ca440e628f06180760110868c40008008004805082630508780040062f42238b9c28a0031a18c54a962df1248060ea600638f803000e00e,
0x48b01dd0d700082743040d4807434e01c0d2806434601e01e8bd835630126300f09821b725f811896800b259804896200f0520bbc0080080018bd088e2e7004805028a00301d80448263053a9801842600d0878004e3e00c00380380de2dc0b78bdc2f62ee0d68c083622de1e18bb07782e91dd0ba07622e31d70b887582e1,
0x421e00138f8c4c61c2df00000145c83091870b7c0001ab16e80280721a501b831c6aa1901ad02f8b2227f2cb06cc0d400003683f09181eb24502c464025418f04dca5020e29304944200251078bc441a2dd1058c8821608b20c0be02ec0050bc8c1c71c0791c485fc70e05f13e0c000e20130ba8bd42e62f30b88bc88be071,
0x41e45c711f17140ca5c302a8e3c0da38d1420e2c50438913f0e1c29649303a92442f248f0f612343d448b0bb8f045d67bb16d8ac85e03ba174000062a31e1900c8864832603585dc5ce0020d3812434a0480d180b03520510520bfc35a3020d58b743622de0000c5455809e1530aa05541ae17300bca2e3082098c1442600d,
0x41480150d70b980de2dc1870b7cf762db1590bc07542e00000c5463c3201910c9064c070170800835201d0d3807034a0190d180b096800b25980481482ff04f80e054e0ee2da8c6035a3020d58b743622de1d88b8c75c2e21d60b840003150d70b9851a4c5101829002a1ae1730aac3302a911e8a9c47409f0370ab44725cb,
0x426a51718401bc5b830e16f8ed45ca3b11718ea85c07bb16d8ac85e000517200004241060d78b84026070170829002a1ae1730c9c4b432512b8c8c4ac3210cf0c7c0ce31402790a83a04280e790983984240e510880b44190551eec5b62b2178000001210d17380000da1450358b9c8f40dd0bb0ba82f23071bb81d895e037,
0x434602c25a002c96601215383b8b6a3180d68c083562dd0d88b787622e31d70b880001ae0528b9402010b086842415241d128906426c31808d0c500a64840d7120010206a00001b428a47a06e85d85d43800490df009c37703b05e460e4b804312d00164af01b81c40260a400a843c00210d17380200100070111c7c374003,
0x40003771728c1c0e22db00005e45ba03c1e18bb01482dd00013185c600b1d88b8c1482dd00012d05c00371d50b801482dd00012bc5bc0130520b7435c2e200001c45b60151590bc0f762db0d70b880000a416e80083522fe0d38bf434a2fc0d18bec14a2e50d68c083562dd0d88b780001ae171000835201d0d3807034a019,
0x45ba06d1c70b800d42dd00012485bc0811be0b780d42dd00012005b80fe0bb0b8c00071f16d80000e22db0378b700da2df00001a85ba1451bb8b948f42dd00001b45be0dd1870b7c2ec2e300011e85ba2ea0d70b882f22dd00005d85c60790d70b8898c2e30000e385c004e0d70b889682e00000df05bc0760d70b8895e2de,
0x109b0c505b600816f10605b800016e802000e2dd0028b900062e000000205bc08a0830b7800041816e0c6c21e2df18a0b6c64c2dc000000c5c02e10d70b884262e000004185bc0750bb0b8c9242de0000c985b80530bb0b8c9002dc0000c505b600d38f8b6c0002131700004e3e2db000043c5be02238f8b6c000007]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 5 4) (rowVec 5 5) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 6 10) (rowVec 6 11) (by decide) (by decide)
    (rowVec 5 5) (rowVec 5 0) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [1, 2], Gate.mk GateOp.and [0, 6], Gate.mk GateOp.and [3, 6], Gate.mk GateOp.or [4, 8], Gate.mk GateOp.or [5, 7], Gate.mk GateOp.and [9, 10], Gate.mk GateOp.not [11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_77892__k7

theorem PEqualNP.Outside.V_meta_77892__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4395216885759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4395216885759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77892__k7.upper, PEqualNP.Outside.V_meta_77892__k7.lower_0⟩
