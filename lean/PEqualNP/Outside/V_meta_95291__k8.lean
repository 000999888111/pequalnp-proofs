import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95291__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (9591946297733982553073638729779732479 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (1248923528725872511 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (353703223 : ℕ).testBit (tableIndex x)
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
0x44be000000069c00000000000004bc000000000000000012e800000025c0a502e429200005c096c34c1a500005204b42590d2000016e1a312c00a800000012b895828e0000000518000000000051416c14403280004aa254014868800000000000000500000818684204058032018c0940080068024004004000800c00a006,
0x4360000136800021426c08489ac00000000009a800010805f800000015313482f82a407400009a0000267133054420e0000d780004ca150132098c00014f05e80cc04602200d000020c0000d706b41781ac00002ec0001ab0d5098807e000000053829a0ba03980f80002610d4853020a000000000000010400006a04c014b,
0x42b207708680003740000dc8a004fe27e06089f4000000000030037027c13d86dc0ec00013d00001220750ac055c21815600006d80001b513c89e021600000009dc00000000009d80000000da00004ea1550aa00004e800013989c8000000000000000027100009c000000013780004dc0000d980000000000d90240362059,
0x40000000000000000000000000000000000000003800000000000000000000000037e1be0af0a3421e15d146000000000006106f42b800014580000000000000a280000000000000000000000000051209314406f050e15b00000000001bb000000000028600000000000000870a1400015a14200000002831410a040f0092,
0x42c601304a01982c40c806387180f200001b800018c01b00001680000000628000000036000031006a2990e28a6052e296025800006800014a80ac2c20400b0057c2220c300000005281c41498a485221c300000000000000000000520000000070800000000000002200001478a3800000000000003820000000000000000,
0x42ce00014f073053a0000000000000000000000003004c08a0a700001cb000000000000001680002260ca14d8598000000000000000000000005940001ca0000000000000000000000001702085903921c8000071c000000000044800000003d000012c0000000000000000016000019209514d00000000000000000000000,
0x4000000000045c22c1cf00000000000000000000000000000000000000002683380f82a500000005480cd15181ec544000000000039c00000000002d60000b500000000000000000000000066032c5421690000000000000000000022a00000007345400000000000000000000000000029f00005a00000000000000000000,
0x43ae16c0000adc0000000000ad823200015a800056800002e016c2300970eb00000002b31590ac4560000000000000000000000000001d5000000055e2ae000000000000000000000000000ea000055a00000000003a62ac00000005561d2155000000000000000000000000e880005521d00000aa054e00000000000002a6,
0x40002c40b80b0c00000000000005840000f0077c58200000000000002c0000000000000015f80002de0000ef00000001dd08d800057c000000000057a0980ee00000000000000344000000068000000000008d0af03b62bb00000000002ba0b7000057200000000003b41d90000ae0000000000033c3b016d03e8000000000,
0x400000016a81f80002d40000b4c00000000005ec5a4000000000000000000000002f4000000000000000000000000001790170b443d22d016785e02ee00008e05d80002ce0f4079c0001e600005d43ca2cd0000b305962ca000000009c2c916407902e81730b905c40002c7000078c58c1e216280003c20000000000000000,
0x41341f00000b943de17e17200003dc000000000000000000000000002e304c80000001ed0f600005c40000690b845c000016f8b783d62dd00000005b82db000000000000000000002fa2da16c8000000000000000000000003380000002d800000000000000be07a85ae00000000000000000000b580000000000000000000,
0x405e2f70fb000000000000000000000000000bd85ea0000fa800000000000000005e800017981740002f2000000000000000000000000140c007d00002f100000000002f017780005dc01c0000bb400000000000000000000000bb0048000175800000000000000003e60000bf81083e42ea00007c45d22e81738b98000000,
0x40000d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380fd07e4000000000000000000017c80005f009b00007e0000000000000000000000007dc00000000000000000000000000000000,
0x460a0d7182000000030300007f460400000007f00000000000c04600000000000023c08106b0bfc5fc09f17e827800008008e800000000004e800000000006a800000000000001a4000000000000003a000027800000000003f82700000d40fd8bf05f62fa000000000000000000000d000000000000000000000000000000,
0x430600000000000000000000c4840c2050000000000000000081062200000000000003101878c380000000000c3400000000000000000000000000000000000080c00030c00000002400d90000c2c00000000008086140d8184800040230800000000002000000608000000000047c0000000000c1c0d41810ff8c183fc000,
0x46400001090000000211050800063e2100c4883c41c128093800000018818f0c7463800018d861c63400018c861841a00018c0c5c0d603a06e883024c050105820c62c0dc18a800024a20a092000062812305000000001851048488410184000000008600006d80000000000410484626000000000007220706d0000000000,
0x443a05e070800000000019680003200000000000438000000086c00000000000004342190000cb065632a194886042e216000000000018f0000ca00000001938000000000000000064c0000000638000000000063400032500000002520e0000063064821519188501be18b00000001bc18a10980006440000000c84000000,
0x400000019f8cf826022719e8898000000000000067833b0000000000000112800067400009780001cc0a50000ce40000001120ce066e3360000cd4000000000088c14833400008886660e5072064c25c0850c901101080a300000000002211100cc825a12c0510cc4000330197838c43e1910958878254000197017c1c4000,
0x400000000000ec03c046000000026a000000000008a00e1a70d340000001a604d000034b1a5000045800000008ac6920000000000000348000065068e3460000d1445400000000000001331a20d0c00000000000000000000000000000000000000000000000008a468434100000000000e70000d000001320000298262228,
0x400023000000c400000004381bc15400000000f4000000117800000000007482a400000000000000001971170000000000010000000006e03002a00000000cb0000000000000000000022d01800f00000000ca800000000005384dc000026074000003200b0368000000025000000010c00000000000d801600f8000000136,
0x400023600000000000000000000000235000000000000000000001e60f200000000000f107803bc1dc0ed000066400000009d009c000000000000000000000002ac272234000000000023300000004640ec0cc00000000eb00000000000000000000000231000000000000000004e000000000003a80000000000000000000,
0x40000001ab000000000000000000000001aa800000000000000006a8000000000000000000000006a6000000000000000011c00000000000000000000352000000000000000000006a2000000000000000000008dc00000000000000000001a80000000000000000000034f000000000000000000001580f607a83d0000000,
0x448407007e815027a0ae02989040a408900000000000000000d9c48023f11f03f047a19a1b304f027636507d88f00a223b0060d906c63620308d8400036007d011c4740ad1af80000000f91af0d746b800000003e06b62391ad00000000f7007802802200000002206b2358000000000000000000000003570000000000000,
0x400e19d00000000000000000000000000000023802a0b1046823011608a0000000000000000000000000000000004900001ba8dd06e60001b90dc40003700000000000000000000000000001902c06de36e09f83f848e36d1b6091833836b1b509144880001b4890c33613e1b400000000000000000000048038808415e055,
0x400000000004040ac000000000000000000000000002511c100007023801bf800000000000000000000490000000000000000000000037e1be89406f80001bd893c49c37a1bc8934000000009023c49810005a092c0000000a185080003780d002cc00037707f867c28206205900000003760a001c8020000000092849219e,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012982d40ae0000000000000000000000000025200000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x23841c1800000000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x433e1a305912d004a0a4000027c0885b31740ab00c61af07d0acc6c81ad0280ac44761ab0058abc4743aa07886c41582b511c9eec1f00a30738ec4156628076188c1e631406a801810e71e02318941e834806e00e81ec75207c989c1ea37c07181b81ee62b07918741dc61b07698841e061f0778000f0e0a01530aa0554384,
0x434a19f0d182c8968025052000013e0440d48dd0b662e71550e1035e0fa0d6814035600b1d503c43620ac3dd83e01460e71d882acc500ec31183cc6280d5003021ce3c04631283d06900dc01d03d8ea40f931383d46f80e303703dcc560f230e83b8c360ed31083c0c3e0ef0001e1c1402a61540e140181a9063869c6ee1a5,
0x434a0c40d182c8966024052000013e0440d48dcc34e3712d98b985503850d783e835a0500d5802c7540f11d708d43620ac3dd83e01460e71d882acc500ec31183cc6280d5003021ce3c04631283d06900dc01d03d8ea40f931383d46f80e303703dcc560f230e83b8c360ed31083c0c3e0ef0001e1c1402a61c2003034e0c6,
0x4f0e38400f12c00940a4000068801809f02206a46e41a71b806946de5b31728a987081af07d06b40a01ab0058ea81e23ac11a06c41587bb07c028c1ce3b105598a01d86230798c501aa0060439c7808c62507a0d201b803a07b1d481f262707a8df01c606e07b98ac1e461d077186c1da621078187c1de0003c3828070a00c,
0x42f63861ad9e1c7080000378e140181a90e5069c38c1a50e2868c0f04c103712ec0be4b5005028070a1b10561eec1f00a30738ef446e3b711b0ec4156628076188c1e631406a98941e81ab005801810e34806e189c1ea1ad0281c7808c03a07b0df01c61af07d1d481f206e07b987c1de621078186c1da61d07718ac1e4000,
0x476e3931a798a07120001da0e4869c6281c4800076439105598a07120001d88e4046a6281c4800075c38f11a18a07120001d60e381e26281c4800075438d11c9eec71000015a8e301587bb1c4000036238b1af1eec7100000518e286b07bb1c40000c503891af9e1c7080003dd8e206ba7871c200004fe3871ae1e1c708000,
0x434a39d00002842680a505912bc18409f022028c7143aa1c6800054c5b20d18e246ae6281c4800079239c1ab18a07120001e38e6c6aa6281c4800078a39a1aa18a07120001e10e646a66281c480007823981a918a07120001df0e5c46e6281c4800077a3961a898a07120001dd0e546a06281c4800077239411b18a0712000,
0x400a00303f043447c10b11e145c0f6007008043c01200038f0ca061e0041050834740182217840c010005083000c00607e08688f421619908484eca2e2a4003804021e0090001c7865430f002082c73e0071088ac841e2b11068ac04162af0000848a6839e00002842680a50cf92bc22009f022028c7143aa1c680005505b2,
0x43924ae09a133404c4cb09c13241d64c509b92f432c007008043c0125341cf084c01c71f0058ea871a3c91ce0f1c7363c51cd0f047303b91ca0000b641ab0508e8800610b12e841c33a10912410a0618008002800c0fc10d11f945c19a007008043c01200038f0c9061e004105083041e3a100184242941070ce90b0408008,
0x4b003a517d8d805442b00a113303303c91ce0000ba01ad0528e905f232c1508ab82824cc0cc02900000a11d1027c0883c91ce028c7143aa1c68000ba05b20d58e8c00610d0a3841c33a10b12484244904200c0802000a00303f145c098210003883c74220d1d0082c73e00501c0c3807e32d03d0cac2d23290b40c942ce31d,
0x46ec3941b00d0c65a3441bc967074e22b24b87040e00020b700200d612c0bc83f42ee19b0ba890c2e62420b884f4b061e50378e142f63863c38e100003921bd81b04e63a600405d42ae1730ab05dc1fc1791bb11e825217103085bc16207000109ec59806b0c809cc5b82750f505ec70c06f1c280006ec3111bc89f00d8597,
0x46f227c03609e47543a52cb0b74b022ca0000dd862237913e01b04ee3a903109e46dc2771b689fc70e7871c200004f827a13a09c82f23a814985e00101750cf05cc28017707f126069817103085bc16207000101ac32006d02f16043c857e02689f00c427b0f789e45c82770f709d42fa27317185ec70c06f1c289fc70e000,
0x40c247d0db01bc70a0001bc81b04e81711d60a342e000824a0d1c2de0b103800080d61900bc84f82ee2450ba89102e63682c08b242f63860378e14f0e3840000e404e437903609d47561290380d9c8f61550b700202f20fd0bb866c2ea2430b989082e213d3c38e102f63860000dd84e63a51d296585bc58116580006ec311,
0x474a7871c205ec70c27f1c38eb071c3c91ce0f147343b11c800005663761ca06b41423431968c3862a3112580ec000406b09501c433c47d13d81bc70a0001bc81b04f01751d780080d612a03885008fa27a0378e1400037903609d82e63ae00101ac322071058920021806f1c280006f827203616142de3ad00101ac254071,
0x428a2380001d48e3c211083891847e3aa024891c58c2450f1090c58a2410f088fc5880001240cb4ad03a909481c048c47b03a05d80101751d785cc75c16f1d685c475817905796105a027a03109d47562791d509dc75206d1a589f413259c1d38de00465b409a8d1418637d00996e40303910691734462361066133404c273,
0x40000a1005027c01a4b403c12bc1841a200606bc75a0a500f06a452e1a714b069452a1ad02806ac01671e023028c7143b11c80ea871a1b11c58eb071c0003a992c475c063159823455a08c155822c55208a153822456223b15788e8e3c04615a8e30f763880001d4c1481af1d6800427637b0a1815028205309f814827a051,
0x408c1a51d7827c03a1a302512c475c06f1c28eb071c1b11c58edc7260003a985bc76600005081b814a025260072896a0c70518e2877a3961d88e4000009e0d48ec80000a102f829404a4ba0e312d418c0a31c50edc7263b11c8000013c1a71d8800014200a05280909681c5259031014638a1d88e4075c38f000027834a3af,
0x490215803880446f816225a00946fe02b25b80ec1483ad0d700303523b20d38ec435a0500d5802ce3c0460d28ebc13e01d0d181289623ae0378e1475838e0d88e2c7643911d88e400007530b98ed000406b05201b41c44870ad11f00ea37901a81c402238200b12e803e0a41d686b80181a91d9069c7621ad02806ac01671e,
0x408c06f1c285ec70c3bd1cb0eb871e1b11c58eb071c0003a98ed80c42791b509dc6d227512209f46c627b1b081c40222731d28ddc0664af022829075a1ae00606a47641a71d886b40a01ab0059c7808c1a51d7827c03a1a302512c475c27f1c39e1c7083ac1c706c47163aa1c68000ea61751da80080da0a3035820c904159,
0x47087bb1c400006863761588ed06b47531db00004923b311c1d4c76c0000a28eb86b27531db00000763ad00101ac26006d10f92342b847e06005c00101751da85cc76816f1d98e2002e37b01b01c40224c001812cc0480a41d686b80181a91d9069c7621a51d7827c03a1a302512c475c1ab00585dc0c01ad02805e46c471e,
0x428205309e81448f610b2428a149301c20378e14f0e3843dd8e2028a3ae3a98ed800023f0b88ac476e000050817c13e02f25d0100972079052823869a126228041869c0a001e02208a607309d000428605409f814828205309e814414638a1db8e4c7683920a28eb8ea63b600008fc35a3b50030acc0821af00a16c83e2787,
0x434e3b10d28ebc14213904f80e854e1f22d905f8ba00d32da808c5640060d88e2c75438d0518e2879239c1d60e38f0e38400006b06f03951bb86b876813303600080e23381ca834c0d605d1c08bd45640061bb0ed0b7a1f40d78050ba22fa1a684988a01061b083808c810a1a1010807808822380f42740010a1815027e052,
0x455a08c155822c55208a1538224f763881d88e4056a38c0000ac06f81af1da023414a030159018c98201715782c055a08c155822c55208a153822435c3b41bb01787281331c48cfc6f232f3dd8e2077a39615a8e300001ac23e12309322b02c815fcb0006d1dc07c061e160157050435400c0d182c895e04505200003523b2,
0x40cc585016967413227c0ce0ac476e17913c926038448d0ae11f436c47b0858d240d444c00c8d542504580d78d841c04640850d1413e44801f0d0808403c044111c07a13a000850c0a813f02905040a613d02886b476a1b11c58eb071c7871c201bc70a7531db051475c00011f85c477208d052809456406325a858855e0b0,
0x40000a11d106a80181a91d9069c7621a51ce868c71209f0220aa45de3b11c8028c7141b11c58ea871a0000d606b854c5b82d90e8c0181a91d9069c7621a51d786ac7461a31c4827c0742a70f917443f45b302096d40462b200306bc7683951a50df408637702e8de475806a00101b477007103089d42fa5810f215f809a591,
0x47722b20031d4c76c7871c2051475c00011f85d835c2a615801ac74406213a85c44e617013e80c44f60af0bc00204f217313b85c80e221d0ba855c2e61560b78554afc21c23d01744fe3873c38e102f638600005c02ec06b1bb8e747502750bb89cc2ec27b0579e1c7080000bc89f0b083891780c502c22ae0a092d004a0a4,
0x428016f05885ec70c0000b805d84e427613c05e00e23ba07f81c00627871c2000007a27d0bc8ee075027b05789d427c27307e85e03387531db1e1c7080000d60ac04f83b70ce05e450227d01692001065840218df02fe5b81d196cc0823771ce8d240d444c00c80f011013a000850c0a813f02905040a613d02886b476a171,
0x40181a90af869c2bc1a5088068c1844b000e92b801a13a000850c0a813f02905040a613d02886b476a7531db06c47163ac1c70ea871a1451d7000048c23f0d7027c7781f0187858055c1410d500303460b225781141480000d48ec834e3b10d28ebc36238b1d50e3414638a00006b035c2a62d9828013c3bb00405d433c173,
0x48c01531a702808a60731af086c07808823189d42740010a1815027e0520a0814c27a0510d68ed42e23b915900180de3851e38e6c76e3933c38e1028a3ae3a98ed800023f0bb06b813c2a62d98ef427420a00380241a82111d5083c49a20d126105004e10600184340ac10b02a8424090213007043c0123100e21c7c0161aa,
0x4b663bd1ae88648c01531a1010807808822380f42740010a1815027e0520a0814c27a0510d68ed42e23b915900180de3853c38e1028a3ae3a98ed800023f0bb06b813c2a61dd80080e23ba03688a84f21ec13b87ac4e62e10bc8ee0b341ed2cc82604f83b71c9819c5621f52e782a8b7e06d0358e741403bb1bb01046ba219,
0x4f7638815a8e3028a3ae3a98ed800023f0d78e9403c4b002502900001a200602840301ab12396e05dc2a61dd86a47641a71d8869475e09f1de06b476a3ac1c7028c7141b11c58ec47207bb1c4000048c23f0bb06b87440020388ee80da05e13c87b04ee1eb0bc8ee0afc04d2cc82604f83b70358e884e63a515887c46ee17e,
0x496a00a0d88e2c76e3931d88e400001ac0d7069034c1a818d828477205e03600086ee033035810c0e20112578114afc04d2c280b414808d13e0edc5640631be0ed056201415782c055a08c155822c55208a153822469206a226006468404201e022088e03d09d000428605409f814828205309e814435a3b50378e1475438d,
0x403c0a4000028477231a034802027420a003884475420f126883449841f014841800610d02b042c0aa109024084c01c10f0049c7c0c01a91d9069c7621a51d785d874409f1de06bc74a1ad1da84e800214302a05040a613f02904f40a21b11c58eb071c0a31c51d4c76c1451d7000048c23f1dd80303561c80d181e097605f,
0x460e00304e949855451d08b000062a00818f00184223bd002801460000304e947854a51d08a800062a00818b001841e3bc00184246ca10b11e043c01200038f002020c10c1068ea800e20d156083c55a2110e8082c39e52b10114bc61e5220ff001000a00306b00000103261910c6c00c21220f0e880181a302506ac4964b1,
0x416c1070149078744213007043c0120070080c6838e31714c8c7c53432314e0c9c53e0091258c502c271f00586a80181a9063869c18c1a5062068c0944c7075130c1d24bf01e12e803e4b701d92d004a4b301212c403c1b11c58f087323be1cb8ee872a3b71c98ec87223b11c80eb871e3ac1c700003581ae0528ef800a005,
0x420013b02a84fc15a14107e050c15c1451d71d4c76c0001230904e3c10b1e0801c4223811078df827800109d812027e0ad0a083f02860ae109803828a3ae3a98ed80002461209c7841420c0848f0000610709d043447a10b0cc842427610f0048000e3c0081058efc00610b0cc842427620a003884477a20f1de083475410d,
0x43561070018f1009c30e01f801000a4ae006800c13a09e0000c502c20a1005001c02071f005945c19a51d08a8ea871a0a31c50ec472000005206ac01041210792d47860071088d9841e23f10688f842600e1058efc00071e00404347803c0084000c41a3aa08780242163c11058efc0002461209c780101060860f0800213d,
0x441e3c3050809896806526601e862809e19608180080050018f1086010420c01908260570830f0821a3c01058efc00e0101098038e3e00b1d50e3414638a1e48e7000024612082903560081e2800014202604f803499807a25780fc6580d9187826ca6839e1098038e3e00b209815c8601040518e2879239c1d50e340000a4,
0x483c0691908a6c6363b926081b81400000d48ec834e3b10d28ebc21e00938f802c20e3c20528ef877a3960518e280001ac0d706ac21400904f0f180000a102f827c03a4ba0e412c438831a0348c441a841f014905004e0a31c50edc7263ac1c700001481ab004841c784007108813041a07b28b013861c03f257003413c000,
0x436238b0518e2875438d00009184821ac0d70f200181a90af869c2bc1a5088068c1841b11c580003581ae0d512bc78a00308682dc212028211835c82e07f18f059462405925f02a096401504f0f1820e3c20040f142163c10878024e3e00b0528ef87743951d70e3c00024612086b035c1ab1e3800c2120b808682d88480d8,
0x42f01760368f0400610d02b042409010b1e0843c0121430571d4c76c000123090427610638f0f2400406d11101ac0865860bc961405a34a18c8d240d403c120113c4c644c01081bc70a7531db000048237d13e81c06fc13d1e3873499a0260d100301400000d48ec834e3b10d28ebc13e00d2578f143563c70528ef879239c,
0x471e3b21c88edc7263ba1ca8ef472c7871c2051475c000123090435806b1e080202de15a0b885702ea0910b9856090c0a424604c090008303500080da3c10bd8e180de3850000df40e03781bd0df87063861c485e02ec3ca00405bc0ea1750ad85cc2b217106011f41c448b097920c14647f10f85ec70c0001bc0de86fc386,
0x449e20f127041879213a00084f478e13f05685041f871f03005d879417901889f076e38800b930006038701612fc07838200b12e803e37f01592dc07637b01b12cc04837901a92c403c071008829011a2b20318ab41182af0580a9c1122a90450aac11637c1da0ac40281ae1e4050c15c7531db1eec7102b51c60eb071c3ae,
0x41142a704486b879023f1dd95783ba13f05685041f814305700ec75a06f1c2851475c7871c20ef872e3bd1cb0ee872a3b71c98ec87223ae1c78eb071c3aa1c69eec7102b51c61d4c76c00012309043583cb1bc083000e004002882c77e00306b002423a31a0490c500ee4860521200106007008084c01c418032107c052211,
0x445006c00101ac78220f127084449e41302b84187922130071c7c0c01761e500f401e13a00084f478e1790188e2c2cc38800b8e1c05838200b0dfc05637b01b0de406a37701981c40224c307493000604bf01e12e803e4b701d92cc0484b100f12bc08a0a404689f076e2b20318df07682b100a0abc1602ad0460aac1162a9,
0x48a607322380f414638a1e48e7076e3931d50e340763ad00008f8a9455f2b486b42763c700002941d20a1005027c01a4c214e92d00244af0150d583183480278d0c1b444701e91300320a31c50ef872e3b11c80ea871a0002a5157c35a13b01c8f0400e20d1bc882c77e03600200240380390c60c3c1203570be11ec1c2593,
0x445e4c0025930c3960a50470d501be3570c680f048045a0d911640b013c00084ec78e1ac1e5850c15c14107e04fc15a5680f095783ba54b0ea88fc7760a31c50ef472c3be1cb9d4c76c1451d7000048c2411e08000142026052807c13e00d266033097616325780a86c018f1a7849c68612001b00100723c101e803c8c810a,
0x42741ad0520f2c00803710700e409e34f0200d240244bb02f92d401403b1d68edc7263b11c80000aae1ad01e11348a60a11e4800013e136050802896e09425a00486961861a400e489c14f226808827c00109e81c428206f0a1808014638a1d90e447623900a28eb8ea63b6000090048613a0d6829007a3c800002840dc09f,
0x407218501b82086960c81a4024c07a08e25b80ec9680250520f2caa207c2a90adc0763ad1d90e44762390000090048613a0d68f2000803906d00dc10234201512b801a09e00002847924520a8913004244703904f000213f09e00f479054b04b1558574141037850c04003b1d68ea871a0a31c5051475c7531db0000480243,
0x41305850168d7442c34904115440f810f004884c01c4610aa042c20010d05a1c7c0c014301001bc70a7531db000048c2431be8dd86fc3861c88de00e027d0bb84f406e3cc0ea14c040620c003800800a2111de883c77820b1df80140d000900e105004e41302b801c0202130070000e3c30e18b0c7862032918a841c796004,
0x475c7531db1eec7103ac1c70eb871e3b21c88edc7263ba1ca8ef472c7871c20f147343c21cc8ea871a000123090c2740a501e0f3475420c0038024038211128083c70020b09d904c202108001841c79631403b8ca021e31105f8c7c1823170868c3c1204800c9125032647d071122c25e48305191ec1c206c00101ac086599,
0x431603800200dc79845902c04f000213f09e157457a5620ef05040de1430100ddc0664af0228e3c2284c70750e401964c811905d879417901889f076e38800b930006038701612fc07838200b12e803e37f01592dc07637b01b12cc04837901a92c403c0710088df07682b100a06b877c1ad1e4090478206f1c280ec75a145,
0x479a00203583940da05e2c581f4afc04d1a7884068404222902f488e0b909f000427a07101e0f344f83b71c100580e20111bb80cc5620140d70ef897401f257811428206f0a1808035a3c81208f040de3850a28eb8f763881db8e4c75438d3a98ed800024612184e814a3cc00101b426406b05296581a25910330d6831c355,
0x421e009109803821a2520a18080ea63b6000091848613f38f0c3c62631918a04187a0005002827800609b20c050c8261010000c3c00c314004042479e00308480a021625620b81fc83a303000043821831318c84180123ce00996e40302b200302800001af019827c01a3b11c81e1c7080a31c50ea871a0000520ddc6fa4ae,
0x40123c20018f108300640830f4062a06518c025462405925a81b097002f259005413c000003804014201818700fce3e00b2dc004c3543c5159001835a3c81208f0414a3cc1d88e407683921d70e3c14638a3c38e1000024612184e827e37d25786b87a2007108894441e0fb085000c2123cf1068ea84163bf0048f3800e010,
0x42ec3ba0b881846ec0410380008b643a318700fc54e24703684b4b7217f0d50f146fa3d10d68f204823c1159001835e3d00528f300de3853dd8e20f0e384000091848613a09f81a82f058513909d04ec2782578e300c62b30468ac40282af0580ab41182ab0458aa41142a70448ad47187bb1c400001481af1e8001400a09e,
0x40001a91d9069c7621a51d7827c01a4af1c609e42e62770b909d42e22730b816102f057e02685e47701ad1e40ac800c1af1e80294798342021111c17234801c913404413e00084f40e22411e085040de14301001bc70a1b11c58ec47200a31c50ea871a1451d71d4c76c7871c2000048c24309d00f40d427d1e882408f621d,
0x400c1af1e802947981b11c58f247383c71cd8f147343c11cc0ec47200a31c50ed07241451d71e1c7087531db000048c24309d00f47a4000050821813e22c2e207e0b7a1f40518e2877a3961da0e480000a41a60d5456238c07f05d877417103089ec3c60700010c3c2c006d09686a801837d009868c0f05b900c12d40140a0,
0x40824810c886a80180070c016c874637d009868c0f031b1dc933404c4cb09c13241d64c509b96e40304b500502800001a91d9069c7621a51d7827c4582a717996f45e838119a81a87a258916896102f027c1db8ac471835406f8d3424c34801c9164360450132913404413e00084f40e2141037850c0401ad1e409047822b2,
0x400e1800d181e06363b9266809896a00a05000003523b20d38ec434a3af0d78f4036238b1e48e707623900518e280002460a106b014813d04f0e3000a0091e3000c0fc10b128945c098210003883c74220d1d0082c73e00501c14d073c30e03a084c01c47a02e85d873a17103b0cb40f432b0b48ca42d03250b39c7c10e376,
0x427800109f84f007a3d20a081bc2860200d78f4014a3cc0d68f204823c11d50e34ea63b60a28eb875c38f1da0e4800024612184e820c3d31e7041c78410f0049c7c01600005206ac62631908600247a2003084852c20e3c4218836400400500280e00123c629a0e7821a0b4085840042600e087802465a07a38f821c35400c,
0x427e13c01e8f4835e3d00528f3035a3c81208f0428206f0a180807683921d70e3c75438d0a28eb8ea63b6000091848613a1ea0dfc008005107001c00609b10889408261011068ea821000318700fc00e010087802442600e08584004163bf0048f4421a0b418c025497002f189016496401538f802c3543c5257003413c38c,
0x47140002ac91348aa03c18d829013c3d2000027c01a0a101312bc07e4cc03d028c7143aa1c68f247380001968c381481ab1e6001c42204c107833441a07b28b01380080050018f108260570830f4c4163bf0048f4421a0b4109803800e01038f802c630095189016461c03f0d50f1497002f259005495c00d04f0e30278001,
0x435a3d500200e42480370c18d1803434401a06b078a4b200a92c003a4ae00682787a41ab1e606bc7a003b1d68eb871e3ac1c70ea871a0002a61538ab244a226915407832d1870c6c1483d300200dc4220390278d442c834900906b07724bd0cb12d40140a000006a47641a71d8869475e1af1e800ec75a3b91ca0ec47200a3,
0x428c43008208446f8106001842409010b02a84340ac10f00484e87a814301000ec75a06f1c29e1c7087bb1c406c47163bd1cb0ee872a3b71c98ed07243b21c88ec47203ae1c78eb071c7531db000048c24338f082800a3d600200dc1040390908d2012634506192c403c4b401280ec75a3b11c80eb071c0002a811240780a5,
0x40281ae00606b47aa1a9063869c18c1a506206ac5301a302513000604bf01e12e803e4b90ca92dc0764b401292cc0484b100f02907a631a1828c3c09c522154145c0f620c003883c6f43100340c603f832c103153456854f15b15440f8558067912007c44b0d5913003245405f00f401e23f1dd884c01c41302b905004e41c,
0x4f763880d88e2c7843991de8e587743951db8e4c7683921d90e447623901d70e3c75838e0001540aaa563224914407831a0528f4c00803909080dc1043450ba0d2005a58110f161008606a00101b466e47c05f92103741761e505e406227c1db8e0802c3810888dfc0560710088dec06c37901a8e2002e3870160df07682b1,
0x46b60d12c4888cb2e13203600080d60a424382482ec3ca0bc80c44f83b71c784507040161c084446fe02b03880446f60361bc80d47100171c380b06f83b4158805035c00c0d5871c3520c70d3831834a0c40d1812835a3d526383a898003025f80f097401f25c865496e03b25a009496602425880780763ad0378e14f0e384,
0x469201225e865896a00a01d8eb47723941d88e4000055922691540781ad0508f600000a1005027c01a4b403c12bc1840a31c50ec47203aa1c680001481a31e2873499a0260d100301400000d48ec834e3b10d28ebc13e00d2578f1435e3d01e48e7036238b0518e2875438d00002903541ac1eb801006e31b01c863869a17a,
0x48a80be226006489003e2ac033caa207c003804020c003084812021605508681582743d40a1808021e0093a98ed80002461219c7813c0a41ed803413c00025780a81423d80528f5475438d0518e280005502ac912489a45501e0d0835a3da00200e41b403704080ec75a0002a511180783431ec801006e21101c813c6a2164,
0x47103bd1cb0ee872a3b71c98ec87223ae1c78eb071c3aa1c69d4c76c000123090ce3c4ae1ee873ca441fe1050f5883e029083000c212048085815421a05609d0f502860200878024ea63b6000091848671e18d80147b83d600200144163bf0018f100123c60d50f5c35e3d00d68f686863d922380f4a9609601e803c47e3bb,
0x402800306b06b877c31a1e993000604bf01e12e803e4b701d92cc0484b100f02907b609f00695505705620ef114020c1ad1ed0d0c7b244701e952c12c03d00788fc77645405f113003244801f156019e55103e001c02041302b90600c841f0148418006109024042c0aa10d02b04e87a8143010043c01206f1c29e1c7087bb,
0x402014301006b47b43431ec911c07a54b04b00f401e23f1dd915017c44c00c912007c13a1ea156019e55103e0ea871a7531db000048c24338f0f4c00406b04181b41c248103b91e812031508e8c3803800800280147b81761e505e406227c1db8e0802c37f01581c402237b01b0de406a38800b8e1c0583770198df07682b1,
0x41483d70d5802c2ee06038f0f4c35a3da1a18f6407a00f22a02f889801922400f888e03d09d0f50ab00cf2a881f0a9609611f8eecf0e3843dd8e2077a3961dd0e5476e3931d90e4475c38f1d60e380002461218f587ac004002882c77e0091e1000c7881aa1eb829408a4ae1ee841800610d02b042409010b02a843c012007,
0x470e02c1be0ed05620140d70ef896201e259809096e03b25d007c97e03c26000c0f0e3843dd8e2077a3961dd0e5476e3931d90e4475c38f1d60e380000a50bb06b07a60310bc0f284f83b71c100586fe02b03880446f60361bc80d47100171c380b06f83b4158805035c3be26000c097e03c25d007c96e03b259809096201e,
0x40922431eb090478223f1dd851475c06f1c289247667bb1c40f087323b71c98ef872e3aa1c69d4c76c00012302942800371ed001007218901b82086a61121a4024c07a08e2a885b0ab41db25a009497e03c01d8eb47743951d88e4000024505286b47a80310bc0f284f83b71c100586fe02b03880446f60361bc80d4710017,
0x41203570be0d6c1a248619c924c68648f1a091ec1c2593114165c26406c00101ac08658b03e961405a34f1068d241045510b6155c3b455e0b715883be1430380df076837701992bc08a0710088e2c2cc4c30748e0802c4ba00f8e3c2284c707509f076e2b100a06b877c007008043c0122130071c7c0c01761e986b47a8244,
0x47263be1cb8eb871e3bd1cb0ee872a00012302940783dc002800c61200504e109417041601404200061070149078744007008043c0122130070000e3c32118d8c8864c10a0860c480103db1d1002403841f014904c0ae10600184340ac109024042c0aa13a00084f436413f138916c64845f1938c681243270e00c8c37e30f,
0x44825510b6155c3b455a0ed95782dc5620ef850c0e037c1da0e1c0584bf01e0e2002e4c00180dec06c4b301201c402238b0b3130c1d238200b12e803e38f08a131c1d427c1db8ac40281ae1df043c01271f03005d87a61ad1ea09100922431eb090478223f1dd851475c06f1c280ec75a7531db09247667bb1c40f087323b7,
0x461041608e00207b63130dc11fc66258208d8d1824610d05a042c20044a05d84f000213b03984fc04445218f11304163270e00c7c1823230df8c681243200ae8d380fa348016924c68448b113123c680486052123026058a072961008606a00101b426458e0bd96482f85960688d483123560c60d6831c03800200dc7b4141,
0x40d60a50368178b220662bf01346aa1281a101088b008f223853028000109f84fc27a07109d803c0783dc13e0edc0e20111c4005c6ee033158805035c3be0d68f50980030257811428607012201244863d61208f0447e3bb0378e1428a3ae3dd8e2077a3961d50e34ea63b61248ecc0002460528f680061090d2841c342422,
0x402a09e00002840301a90af869c2bc1a508817003ec5b800992b879a38419d8df025a37602f068c78a2b200306bc7a01b11c58ee47283b11c80ee872a3b41c90eb871e0a31c51e1c7080000520d48afe5852c681b47b8003085896420e1a300004382181082100f6c16e10c1e8908c1ae00005206ac62631918f80247a8002,
0x435e3d00d88e2c79239c1e38e6c78a39a1e08e607623900518e287743953c38e100000a41a49614b1c5900358f3c00610b0d0041c78841204d800800a00508f10807b61091e784347800091ea043c0120070080c743923150328c782ca31804a8c480b230e01f9c7c0161aa00606b41924bd11692d40d84be05412e005e4b2,
0x441639f00280e0a6839e18701d042600e23d01742ec39d0b881d800e18019681e865616919485a064a16738f802c6ec04124086446363b90d50030b643a31be804c35a012266809899613826483ac98a1372dc806096a00a05000003523b20d38ec434a3af04f83a054e2f82e18268b8a1f91c38cf07120a50d18f14564006,
0x40120b338f81804f40fe0bb0ee82e206103800080d63cf0368f704f217313b85c84ea17113985c0b3a0992cb8b80b2a2db2c98b64b220662c787a4b182d52c50b50b081782bf01342f23b80378e140000a401e8d0c69234f1a88d486a83561ac0d686c027d1c589242143c6004001400607e28b81304200071078e8441a3a0,
0x46ac3580520d686c03a1000027c1500a100512fc1924b4009028c7143ba1ca8ec47200000520d246a41ad1d0000c2161a0084840420e05700004382184131cf801c41e3a11068ea800a03808380a4a6839e20f0e884223bd0868f004163bf109803800e01019687bc64e2df1928b686462d818f8b586342d318a07a061c1e3,
0x48c81b422f09c88b827022d09b48b008f22b04248aa26922989a089a032223853028000109f84fc27600f0a181c04880491218f584823c111f8eec14a3da0a28eb8ea63b61248ecc00024609e00f471600004f83a01420182e187dcb701f31580edc35a3a013e8e2c7623901dd0e5414638a00000f46863491a78d446a4354,
0x42740091e1000c788418032104c73e10600194d073c10d02b042409010b02a884c01c10f004801c02071f00586a87ae1ad1e3952c22e55e0b715a03c414303809100922431eb090478223f1dd82947b47531db092476600012304ec7423a11b083806b62151ac8c986ae18d1aa84a06a618a1a80c8069c0a01a400e4684042,
0x441a07b28b013841e3c31058efc0080050048f5000609b18f0594630095189016461c03f25f02a097002f259005495c00d04f000014200a003804042600e38f802c7743951da0e4875c38f1d50e3414638a1d88e400000a40d5904896a3a200388340f620f1e1945809c4b40328c387982111be8c5013c32c01c001000a20b,
0x471e7531db092476600012304fc3583a3001842c3501090a590c41b21071e2000800a00501c0cb479830f1d1882c77e00700814d073c2130070c540ca4b51d1104c73e10f0049c7c01600005206ac2180081d7801c42204c107833441a1ce28b0138a3a2fd002001400609b000001842441218a002041430f1d1801c42204c,
0x44863d61208f0447e3bb0528f682763a101d8eb478a39a1db8e4c14638a1d50e3428a3ae3a98ed84923b300009182783b102c8c4c0fe4b200a905805009e1e3042000610b05a90601001071e1002075e31503292d47444131cf84344a410f0049c7c0161aa1eb850c0e0244024890c7ac2411e088fc7761af1e802947b43ae,
0x44de3431ec911c0e403d03884f076254b08b89100922431eb090478223f1dd80ec75a3c11cc0ec47200a31c50ea871a2491d9800048c1ad1c5801006e32801c86206ba0ca1a781009920eb25d817c14000004f803495e02a0d60e8c6863d923009d08a40bd22382e427c0010a0890407a38b2a5845cac82c20a181c0488049,
0x44863d61208f0447e3bb00009187163d10040ebc630095189016421a0b425c00bc96401538f802c13c38c0d50f5c35a38b09e0ec414a3da0a181c04880491248eccea63b61d70e3c768392000090047c2461210e6000803719280e409e35914f0d240244c509b92d40140a0000027c01a4af015158057e0a51ed113004245c,
0x462405920b00a0964015084000c13c3c608582d483008018a819496a3a22098e7c35e3d00838f0801039e0d50f5c75c38f0878e840000a40d6043075e3af0868f00e3e38c00002903560081cf0e784263a300014d076200e38f8e300002131d18024e3e38c000043c74201038f8e300000071cc0d8048c38b0001c7c718398,
0x40e239e13c8b5c4ee2d213a85dc4e617613d8b1c0d621c2c88198b1607d2c280b4afe2c80bd8e180de3853c38e1000030f1a40c8469c3541c40d086ee27d1d106f82f03ba24603982ee0fe0b881840003541c409e84e427413b09e00e239e0328c501004b51d11064288413081043075e0081cf06a87ae00005206b076407f,
0x42de3af00405d412216f0e085e437c17308705c418017705992001c849611592301cc47f05105ec70c0000048df06a83881c90dec0e23a603109d47562731d309ec3d006d09689e459e27716709fc70e00018a0df07203921bd8de44f85851cf00202ee1bd0ba855c2e61560b8842c2de15524684c48f432d03600082f2031,
0x43ce2770f3160825806a00101b41082750cd09cc27a48003b09fc70e06f1c29e1c7080001890df068c37b03805c477200203684c40d612b2460a308fe27e0378e140003881bd81c02ea3b800101b425c06b095921837647f13e81bc70a0001c10dec0e01731db80080da08403584ac90010c23f89f00de3850000df06f6070,
0x40365b60428d1c18a37d00996e403038301716fc0da35502593040dc1ac1d90e2406e5c50430e4c0ce5cf0550ac800c1af1e81e1c70817b1c30eb871e3c71cd8ef472c3b71c98ec4720000052002462432105092c878200203584ac0da13123f89fc9181bd0378e140003121908e206f60700bb8eec0c427b16689f42ea279,
0x41420eb09d80649900ca226813c6b832a0d60ec828a3ae1d70e3c14638a1e28e680000a40a10d20a9c56509e00e47840010a08dd427e13f09e81c427600f0a189284821d5121825848a1170a28eb800023e004952c07a3b91d409f406227b05789d427c27307e85e00101771dd85c47721751dc05cc76e16f1d781c474c37a,
0x47865641618ca040832006c10b429442505c04200061070d0953c2d641608e050c08e03d1dc95280b630e00e104c73e23f1da86b076403b1d6891871610f1d09d4c76c00005200242183480850c487820000508f0413e0150518e2875c38f000029001231219092c87860010a086b427e1ac225049068c01a259005413c000,
0x43583b20a28eb875838e0518e2878e39b00002902843482a6159c2780391e200042821ad09f86b02761ab0a28eb800014209e112c786034258007468a18304f000006c0040508f2407204f22905448980210d60ec875838e0518e280763ad00002900783482a6155c27a3c201084f078444d02780e00080371898d180344b2,
0x47167531db000014800901e0d2020e3c900101b425c06b095121851047d0db81bc70a0001880c6c70437903805dc78c0840360eb09000760000df06f22740b88ea075027d01889ec15e27509f09cc1fa7871c200000e01791e280042821aa09f86a48901841a200d096001d04f000014213809d806499416a226813c6bc21a,
0x40da5b900c028000009f00e92cc0344b101a0d1c2443551098d1430603600200e478844b1e184f47845660f0157423455608c953423032a0c10c8423e31a0348c441a842f081909029041f014905004e2b200306bc7a01ac1d9050c08e7871c205ec70c3ac1c70eb871e3c71cd8ef472c3b71c98ec47200a31c500ec75a246,
0x475606b04f0000b6e01b05088c46f60a22e603480e019a1c80eac4e83ac159001835e3d023f03004e613d1d70e3c14638a1e28e68f0e38400002902e206c1bc8f087502750cd05c00101771e305e478a1751dc05cc76e16f1d781c474c3780118de80363930338e2406e3830170df40265b409a96d810a5cf055171410c5bf,
0x46903c400405e478a1771e085c47581751dc05cc76e16f1d781c474c17b1c300000123821aa0e2072437f1bd89f06f838703109ec48c2791b609dc6d627512289cc33627f1c39e1c70800013e01c02ee3c100101ac44206d042120c50648003b01bc70a0001bf8df00e01711d6094c2143c120b04700000a40048430690312,
0x4aa61d82a803386400d818d8c1862e1fb18a020084a14920f068883414520c82d421400308480a082e07f1890eac20e3c9159001835e3d00a1811c07a3b92a5016c61c01c2098e7c47e3b50d60ec875438d0a28eb875c38f1d90e4478e39b1de8e5876e3930518e280763ad1230e2c21e3a13a98ed8f0e384000029001210c,
0x469a0371d10f346f838713e8e886ec0412d904d095e02a1a1848088e0b909f000428208f1bd006c8b23222db02146fc05c1c9819c7120371aa812c70602e2598068b741942e782a8b8a08626081b8b7e06d1a384881400002258f0c13e13609e808427601925b825089a20a1a7883469631701b00100721252ae0770aae2bb,
0x40101771e305cc76e1751dc05bc75e17b1c300006f237b1be0e2062031b1c105e02e00701e4800427e1a909e89848901842a684606220d420a009c20c00308585242120b8212036028208f09d86bc6421dc22c8850aba3230a28eb848c38b0878e84000009086050868a0391aa0eac78613d0a8112824445018d0000284347,
0x47143b11c80ed07247871c20ef472c3ac1c70f08732000052002421813c1900e783721781dd05dc16647f05100000123471bd89c84ec2780b801c47120080ba82442e610e0b782c42ee0b324003909180e60380f242e23a80bc8e244ea17713985d8b0a39e0bd8e180000091bc8dec6f83881880c506363821c90e404f83cc,
0x406e5c505493000963541d58d100684b000e8ac800c1af1e8042405041703f8c482d654e092112c78603800200dc74434c03c92e005e34600d12c802a09e00002840144b40090d2078814302380f477254a02d8c380384131cf88fc76a1ac1d90f147343c71cd8edc7261451d7091871610f1d080ec75a7531db0eb871e0a3,
0x419435c1948e4c0ce38301711802a65cf11996fc14e13a00093282d44ba020050435435e10d0d3841e4480c215983c055608c953423032a0c10c680d231508e8c441a842f081907c052418032105004e13f0d804180064580c5842c29255d08d10901b037801196d007437a00d96d80d635a0e6131846037d00996e40d8389,
0x468e37b1be0e202e00711dd02880e03ac23f030000037b1bf8df02e23a800101b410806b110920050048314205d80101731db85e478a1751dc05bc75e06f1c285ec70c0001bd8dfc6f838818a8c587041700380e247921791e281c47121711d409d43d42790f389dc3cc2730f296581a258208d89f0798391069173432e4c8,
0x468c01a2590054688034258007413c00005080289680121a40f1028604701e8ee4a9405b187007082639f11f8ed43583b21230e2cea63b60878e8475838e0518e2876239001d8eb475c38f1da0e480000a400484306403cc00405bc0ea17504885cc21c1790dc91f414217705992001c848c07311fc14417b1c30000012379,
0x40344b200a8de00465b401d02780000a100512d00243481e206b07642b200306bc7a01070a4109423e3201e605ec70c3b71c9843c7422461c59e1c7083ac1c7028c7143b11c80eb871e3bd1cb1d4c76c03b1d68ed07243b21c8800014800908604f473c05822c062c27839e2ae84686a83ab01c001006e3a21a601e497002f,
0x476e1720040e0c05c1771dd96fc14e3131e712e80803180b68d383105540c391482a24510a805bc75e1751dc05e478a0711dd05c475037e02e16e814c38901b97141524c00258d5075603800200dc74434c03c92e005e34401a12c003a14302380f477254a02d8c380384131cf88fc76a37d00996e40d837a00d96d80d6346,
0x404634401a16e40d84b801796e814c4b609b16d80d64b200a96d00744b000e82780000a100512d00243481e2050c08e03d1dc95280b630e00e104c73e2b200306bc7a023f1da86b07641451d70edc7262461c5843c7423bd1cb00ec75a3b11c80ed07243b21c88eb871e3ac1c7028c7147531db1e1c70800005200242183bb,
0x40024bb05384ec4c45be01711386303821c4954c3b03170fd8c50100141133106828a41905a914030e10a00195542da1090140c6479c41703f8c482d654e092112c78613d1cf041c29042508f8c807980711dd05c475038901b97141524c00258d5075603800200dc74437d0098d300f237e02e0d2812837a00d8d18034378,
0x48321442ab046463406920f82d8ab00d018e06048421472ad825c63e0d721102dc28604701e8ee4a9405b18700708261020860eec47e3b50d60ec80de3850bd8e1877a3960a28eb87723941db8e4c7623901dd0e547643911d70e3c75838e0518e2848c38b3a98ed8f0e384000029001213c01c8e2431045205e8d3c08013e,
0x498004b1aa08502e23a822c023c70a1f61c180b86fa0131c302686fc05c1bd006c6f00230a00004b8222d2df829cb7206c2e103a0b740a62db01acb6803a09f89ac27626a04f00008ac0dd050802897816425d01006a43a025a00486a031f1a7083c68c2091a404945640060d78f40a9c1d6189047082e2542a80338628080,
0x484825b0a1811c07a3b92a5016c61c01c20984082183bb11f8ed43583b20378e142f63861d90e4428a3ae1d70e3c7743951e38e6c77a3961db8e4c7623900518e280763ad1230e2cea63b63c38e100000a400484f07280020368ce80d62252440a249161bc0bb00202e63b70bc8f142ea3b80b78ebc0e23ba1c480dcb8a0a9,
0x470c09a1c9819c7120371c180b869e0401be804cb6c0852e108b8b9e0aa2e28218b7e06d25d817cb72018050000027601904f82a089a20a259806897e0c91a48e8068e1221aa884c6a632101b00100723892258f0c5640060d78f40aa00ce18a02008321442ab046463406920f82d8ab609718f835c8440b72ae846864211f,
0x41ae31c0c08c680d230e00e108816e4210a3907c16c413081043077623f1da86b076403b1d68ee872a3aa1c68918716000052002470e0020368cf80d612c24586f0b1e1e92c185d42ec00813e0e1c2e23a81bf0170b7419425b825069631622789902800010b98edc2f23c50ba8ee02de3af09f82f40e23a622988386f401b,
0x407039e001842c3501090a5841c20810f1d080002184301ca001007a0db01b848068c01a1a100a8964015257003488e07222502ec0763ad1d70e3c75438d00006b427a03804f8e2400803906e80dc2403520648d080544be05412b801a09e1e9115c210454083913004244703904f072803d1dc956c12e55806815280b631f,
0x42123a21d00d4c1ba34802780e073c55b04b95a075231f0ff8cb01b21ac1d910c072810d1e0002470e44c010915c2102461c589247665341d89c7c71800005204f48440031c4801006e18f01e837c6c20cc1aa812c99a02626081b814000004f8e243583b222c81608c827701d8eb479239c1de8e5814638a000029027a569,
0x469807918f025c97002f2ad037413c3d21a90e8007a06a1a4049407039e2ac0340aa00ce2b40ea463811e18d07f462809e19600e00080050018e248461a5210096083c25720e89548301430d60ec84163bf0048e1c89802122885408a810722b84204263a31230e2c7683921248ecca683b10038e60e3e38c000029027a20c,
0x464c30e19600e0a2e04c00200144200070018e2441e0fb215069884625a20f06882140032100f6c2123a21068ea83583b21058efc82639f0868f0001238722381c889802122a041c75438d1230e2c4923b329a0ec400e3981098e8ce3e38c0878e840000a409e841874c2a72900c0842000718c05b441e1d12aa061ca4c200,
0x400a0031c4908c3484200d190600c81061d3115c210454083913004244703906b076420b1df904c73e10d1e0002470e2461c5884c7463aa1c6828c7142491d994d07620071cc043c74271f1c6000014813d1d1003413c3d225780a807a0711a183684822c001c0e78a9605a2ac0340ac42c12b40ea461e04e18e04786341fd,
0x417213b01e91181b454b02d051475c2461c580002780391a18c3873c007108813041e0cd10681ec4263a30000828a2e389027145c09830e02d084000e54a1ec883c3a220d1548d0805452610012b801a31e04b827800055a06e82847b03521d000f40d434809280e073c558068154019c5681d48c7023c31404f0cb0070004,
0x42860470a28eb80763ad3a98ed848c38b00004f0ad20381b000f073c00004f803414202625780a89980cc1a18e786c032c0d60ec827a3a21878e980123870518e2875438d1e48e700000a42b480e4712005002813800607e2098e7c21a3c028b8e244163bf0038e60e3e38c0878e840000081878e980021430a6850429813f,
0x48ac10922680c83583b2000029007a1411cf000428614d0a080c827e022223010889803909d803c07839e1b08330692012266809896a00a050000013e00d25780a847e3b50d60ec827a3a21878e9801238701c8e2428a3ae1e48e707623900518e2875438d0000290ad23421d580042821b409f89e027610a232863c06c004,
0x40064b51078eec68a49414701b000417200401ac73a1771dc85e478a1751dc05bc75e06f1c285ec70c0001870ddc6f637c0b80e206ba3900380ee868c06c00116605c406b02e89f078247b03a01bc70a0001870ddc6ba39003805dc7723c812104fc4820ad09d803c47e3b53a98ed80001ad01e84fc7403a01a98628690039,
0x40465b401d05c475037a00d96d80d637d00996e40d837e02e16e814c2b200306bc7a0319133914424c34c03c92e005e09e000028401414200084fc74013d1d1050473c13b00788fc76a1ac1d905ec70c3c51cd0ef472c10f1d09c7c7181451d70ed07240a31c50ec47207871c20ec87223ae1c78eb071c3aa1c6800014803d,
0x42f638600000f46283791be05c00e23ba00405bc0ea17504885dc2ba17308711f414217907f92001c848c07301c0774391069173432e4c80650d7043038901b91843665c50548ca46204c002590b429435406f84200064590d8841c28c321100907460210b07d94a43a4520153043478030f1d3002470e37602096c8088378,
0x435e3d00378e1478e39b1db8e4c21e3a13c38e107623900518e2875c38f0a28eb875838e1d90e447843991df0e5c75438d38f8e300000a401e800c8982111e40d2092c28f03600082e80080358e742f23c50378e142f63860000ddc2e00700b70e482e41761e200202de0750bb81dc2ea0910b985608fa0a10bc83fc9000e4,
0x4a541d3291874021a3c01878e980123871bb0104b6404419189b88b618d1ab072c98422f19389cc8be2151ad073098c2300b78ebc0e23ba0b88ea06fc05c2dd02986f00232da00e862a14e0a1000427e3a009e8e8828239e09d803c47e3b51bd006cb6c06b1be804cb7206c04f000014200a25a00486900390d60ec8564006,
0x400213f1d004f47441411cf04ec01e23f1da86b076471f1c6084c7461451d7000014803d001913072e22a0360008b341ed03581744f83c123d81d02ec3c40b98edc7260672e788cc99416a1af086c8c62761c180b86563112df829c85e10325d010020c0031a702802161a608489708a61522158c3484e30b18d8c10a5c2ae,
0x42ee3b90ba8ee02e63b70000c386ba3821bb8dec7103900b801c077612e0360f0890c28600002907043790b88ea026248c14581b000416e00401ac73a1791e281bc70a17b1c300006ee38803805c82e81760b80e640c841917e041875451c0e7083000e2111e4083c7764b40090d200723150a7082c77e10d1e0002470e142,
0x420c3aa2988750a522ab106001c4221161078454a3809d18a02f0898397159001835e3d01058efc21a3c01878e980123870a1000427e3a009e8e8828239e09d803c47e3b50d60ec82f63861e28e6877a3961dd0e547643911d70e3c75838e1d50e3476e3930518e28e3e38c1098e8c28a3ae3c38e100000a401e800c732399,
0x42de07524308909162272418cd08fa0a10bc83fc0e03bb0b88ea07220d21c480dc70c09a1bf01706f401b1bc008c6ec0411c180b8b9a1972e282a4b840e82dd0298b6c06b2da00e8b640442df829c13c00025d010014206e1a702809900ca260012c8a61521ae08606a80df18d83588c21b322c86c483e029194880c642201,
0x428636003885e02e639700405d42b616f03a922c44e47d0508e1813437801197081d05b401d02780000a103696f805c382112121c72e2b200306bc7a017b1c30ee872a3ac1c7028c7143b71c99e1c70800005201c42f01760b805c87500080ba8a1c2de15a0bd8e180001780bb05c02e44871cb80202ee0920ba856c2e6159,
0x489e186225836c6940941a3006896c136259005421a3c00a1000427e3a009e8e8828239e09d803c47e3b50d60ec80080050018e640123870878e847643911d70e3c00e3980a28eb8e3e38c000029007a10604f8eec2fa59d04c89d00c227c1c11d4c76c0000a18d800e21780b88ee413259c0f709f07062760a01d4c76c000,
0x400213f1d004f47441411cf04ec01e23f1da86b0764004002800c7320091c38eb871e10f1d08ec47200a31c51c7c7180071cc051475c7871c2000014803d03885c02ee3791e4045842000728e0bf841e0fb20c82d44163bf1098e8ce3e38c000002000a20c18a842c784003085851421202820d8bfc82e09c18b86b8626105,
0x475654b02d0c3c74c0091c380e47125681d48eb071c0a31c5092476603b1d689187161451d71e1c7080000520cb40e23ba04296dc0364b300d0dec14434706d91f837044a0828c48138416014042000610b1e10c5077437d00996e40300a0000027c77620d1d5041c04e4150340c4417e47d0508ac800c1af1e80434780142,
0x476e3931d88e4014638a0038e604923b301d8eb448c38b0a28eb8f0e384000029065a1702da0e5c06834504f92c026a44805d02800003100db827c07447c19816d40463791e405d87501711dc85cc72e17907f8ac800c1af1e80d841c04640da850800213f1d004f47441411cf04ec01e23f1da86b076403c00200dc102342,
0x469201225804d4ba21392e28218b7e06d2dc806096a00a050000013e03a159001835e3d00868f0028400109f8e8027a3a20a08e7827600f11f8ed43583b2002001400639901e001006e0811a10eaca9605a1878e980723892b40ea40123870bc8f140e23ba0378e142f63861d70e3c21e3a138f8e3075838e1e48e7077a396,
0x48c81b50378e1400030e1968d0c07a1430380de470439418d85dc75012c0350008b0617503684cc4f83c124c070c2ec0080ba8ee02e63b70b78ebc6f401b2db021496601a1a3836c894105189027082c028084000c2163c21068ea820e02720a81a06220ba18a02f089209f22600e46880341ca834c7120371c180b86fa013,
0x401238701c8e24ad03a911f8ed43583b20a28eb84923b301d8eb448c38b1d88e40f0e3841e48e700000a419682846ec3111ce8f102e61bb0b7843090e12e24082100d80020358e740de38500001c02e037c1c10e482ec3771d381746ec3a71a2827c0d40022ce82648900ba03684cc4f83c11880f189301c323d81d06c20e0,
0x47a010f1d08eb871e71f1c60f247383c71cd8ef472c3b71c98ec47207871c2001c7302491d980ec75a2461c5851475c0000520cb42e00a11d780d068a09f2580ec08900ba1ca834cba2139159001835e3d018a02f08980391a4804896a00a0a1000427e3a009e8e8828239e09d803c07800401b82046843ab2a5816861e3a6,
0x414044c01c8e541a63930338e2406e3830170d3c08037d0098d240245d109c973c1545c504316fc0da4bb02f96e40304b5005043478014200084fc74013d1d1050473c13b00788fc76a1ac1d9001000a0031cc80f00080370408d0875654b02d0c3c74c0391c495a07520091c385e478a0711dd0de00465b41cb8ac800c1af,
0x40d044904f905004e34401a04187764b000e850800213f1d004f47441411cf04ec01e23f1da86b0764004002800c7320091c38eb071c0071cc051475c00005200f413e39704e0c4c20a416014112c1b61080018d1803410b1e112c810a20d1d516dc0361070138dec7924150340c4473a3771d385dc75031a0a90c50178452,
0x413e3970388ee80080050018e6428400109f8e8028239e09d803c07800401b82046843ab01c8e24ad03a9159001835e3d011f8ed43583b21058efc21a3c009e8e88a9605a1878e980123870038e604263a338f8e307743951d90e440de3851d88e4014638a0a28eb80763ad1248ecc48c38b3c38e100000a41968e6c174310,
0x421a3c00048e1c00e39829a0ec4e3e38c00002907123bd18f89b042000722b862841a3aa1078ef06a40c9083809c62e1ae25f08b882a0682278618b8609a1888e746940941c388946ee05d25b06500d40022dd81706280bc03682106fe3ac22600e491628a24001d88f610b1be804c6920120b80ebcb7201825a8028140000,
0x4148389000130072603c1dd0e5414838900012fc72401f1db8e4c14838900012e87221951da0e4814838900012e472003b1d90e4414838900012dc71e0251d88e4014838900012d071c0241d70e3c14838900012cc71a01e1d60e3814838900012c47140451d50e3414838900012bc70e005001836400a0381968e6c860394,
0x4f7638800000f40d63990a711340d431403b8d2005a480041961008606a00101b40bc57e0268d080844470a68c3c74c0091250df07682b100a0ddc06627c1e085d87a607100886b877c1ad04701bc70a0a41c492bc70e7bb1c4000007a1431cb866079239c0520e240004cc1cb08c878a39a0520e240004c81ca80c077a396,
0x46f60361bb80cc2ec3d30d70ef835a08e0378e141483892598e3495e38700000f47340010a0823c27e0bd09e80848b2128229884089a06a1aa019869c07d1a400b4b200a52c50394b080431be0ed05620141c4005c70401613e0f042ec3d3038804427600f11f8e9435c3be0d682382863970a28eb814838925d0e44980393,
0x4002141084915c4243531cc84ec03213d01092dc71e0a41c4850c72e1451d7000089803903689f473602c1c30cf435c3be2c705ec35a11225f8e4814838900001b44fa3531cc811c48c38b3a98ed807a39a000050c72e3c309e81c8894314223010868e11b1a18134b062202bf81780d80020358e6428639713e0f040e2011,
0x45d63880fc8e1c5ee38217b0ac800c5bb17896dc5d85b517517103f05c30fb96f83ea1af00a0d502263530890d382c634b0640d1c18a3450618ac02841ac1e985e478a7871c21eec7104c01c992fc7244ba1c892dc71e4b31c692c47140a41c480000e037d0bb0e6405637e11106b877c5860bc86b419034a106113829e13e,
0x473010f1d09c7c71800018a8c840101061078e5072810d130000086039d003883475420f1de084477a10d1e0082c77e2131d19c7c7180071cc000062a31e18b041801039c000850421213f0a7915c42444f1060d4c22434b06404ec03213d010850c72e1451d712fc7244b71c780008980390d68e2079437f1790dec5da379,
0x47224b91c813007264bf1c9029071206f1c280ec75a03d1cd00000e01772260d247280071078e5041a3aa1058efc21a3c01098e8ce3e38c0000c54642008108041874017b2c788986a41892450304ab42bc1230e2c00017713e80e40d638618f8e7861442505c001000a108001800c13a10b07d94a43a451d08a8434780007,
0x46503880bd162466c34c18e921037455415c8c603f8004002800c1ac41f014907028c1061d0084477a31f1cf002462432c1490c681243200ae926069248605212302603941518e0802c3810888e2002e38701606b877c1ad1c401a800406d1cd8c503ae55010580e000803718a89f07822461c5801c7304301ce933072c4ba,
0x40861ae1df161405a1ad0498d2472827c1e085d873203b1d680f473406f1c2932072a4b71c792c47144bf1c912bc70e0a41c492d071c0000380df489839c1cf843434e41200e10b440a0081ce041c79671f1c6043c74200018f0c5862030e18a8ca472c0982cc064c6ba21724a843caca16f1230e2c00017713e8e440da037,
0x40e037d19406bc7100020368e200d62291c8032c35c3be0d68a806ba21713e0f04aca16f24a843c0de3852640e541483891230e2c0000700bb8ca006e3941cb0ca071031403b80d80083170868c4417e31f0608c3c1204800c900e473648305191f41c448b09791ec1c206c0010e4019637f0158de406a3870160ddc06606b,
0x472e1451d712cc71a4b11c5029071203b1d680f47340000380df465039000084ec20c13d0aa11446384601958d342f435c04c16244465980c981b000406b1148e4019638108889f078213f011050406444c1ce15942de49508780e00080371ca05d87321431cb851475c06f1c2932072a4b91c800f473403b1d68918716000,
0x472e1451d701bc70a4c81ca92e87224b71c780f473403b1d689187160000380df462e1af1ca00080d6333036828c6fe02b0d70ef8b0c1790d683200de38525b8e3c14838900001c04fa4831a58e2000213d05d84ec07c44b09191242423470628d141861ac1df06bc71003800200dc7281761cc84fc0441410191130738143,
0x47821761cc84fc04414101911307381431cb851475c4c01c992e87220a41c480ec75a03d1cd09187160000380df462e38f00084ec0e613d0aa114824e46010b0d380fa35c04c16281ca5981a201a800406d0518e4019638200b0dfc05613f011050406444c1ce00d80080390c28d2c71048208689f07821761cc95483b2143,
0x47144c01c982907122461c580000e037d1888e5000213d02c04ec07c45806f112440e03600200e44103540898d1418613f01105040641431cb851475c03b1d680f47344c01c992c4714000226953435a38800084f40b013b03991601bc4520938d5022634e0b186b077c1af1ca00d80080390c28d2c71048208695483b227c,
0x40061090a1843434e10b12f841c4bc41908e90b440a10f1d080006523150048e2000213d02c04ec07c45806f112440e03600200e44103450ba0d500cc58110f164014a06a00101b41c437901a8e2002e1ae1df06b471047c05f953056a27c1e085d873213f011050406444c1ce050c72e1451d700ec75a03d1cd01bc70a4b1,
0x47264b31c6800027c14011f0c5401020e0d6841872200109e816027607322c03788a412701b001069c07d1aa019807239e2c50394b200a503500080da12f1c100587100171c380b04f83c109f80882820322260e709140c10bb0e642863970a28eb80763ad01e8e680de38525d0e4498039325f8e480000701be8c7c35e395,
0x462a38c06f11640b003600204f000203910484ec78e54e0eb0c48138416014157857c10800195a0752322101042c78432c01c001000a00304e94a83a651d08b084000e20d1d5082c77e10d1e0152c0b430f1d30d1c18a35408980ec75a03d1cd050c72e1451d7091871610f1d089247665341d8801c7302131d19c7c7184c0,
0x46fa38f00084f417613b01f112c2464491ea8d1c18a1431cb851475c0a41c480f47344b31c6800027c1402a800e435a388002800c3fe005034108c34841401384187221ac1df06bc72a31e1cb083c77830f1d3002471013f011050406444c1ce0ca07203171c788fc56654d08c0c447280071cc02907122461c580000e037d,
0x4f0e3840000df070a00109e82ec27603e225848c8921211a3846c68a1742c18880b0232e1bd80d86f20350d70ef835a38801c001006e0821a400b4b0819203600080d608324081dcaa21d718a8e3028203209f808889839c13e0f042ec3991230e2c0de38501e8e680763ad0520e2496238a2598e3428a3ae0a18e5c000070,
0x40005d01c785081483890d60e100002b01c681d890238b00005c471810c2408e2c00016f1c50ef81483890d78e280001ac1c20018f0e3840d78e280002b21c28cc86f83850380e200004811c580441483890380e200001af1c50e3c6f838500001c07101f31a4024c5601422dc85fc3583be159001835e16225a0e38148389,
0x40001751c48a4093238400005cc70e1290380e206ee38700011e870a34d0380e20728389000126470817e1590e14b663840000ddc70e2822408e2c69038700005e471a1fa1590e14ba038f0000e507122e91a18e2456038d00016cc70809325a0e383583840000d2070e2942578e1c3583840000d0c7123a40520e24358384,
0x474c0091c30c3870e0001c201d08f43850bb0e1000030e1c382cc0e03880bb0e100000091c300202f63860b78e282e63870b88e302f238d0ba8e240001761c20a44932384]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 1) (rowVec 5 9) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 3) (rowVec 6 7) (by decide) (by decide)
    (rowVec 5 3) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 33) (rowVec 7 35) (by decide) (by decide)
    (rowVec 6 7) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [5, 6], Gate.mk GateOp.and [1, 7], Gate.mk GateOp.and [2, 4], Gate.mk GateOp.and [2, 3], Gate.mk GateOp.or [8, 10], Gate.mk GateOp.or [0, 9], Gate.mk GateOp.and [11, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95291__k8

theorem PEqualNP.Outside.V_meta_95291__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946297733982553073638729779732479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946297733982553073638729779732479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95291__k8.upper, PEqualNP.Outside.V_meta_95291__k8.lower_0⟩
