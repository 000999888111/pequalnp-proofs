import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_76621__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (17215835209785330880 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (4294901672 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (65272 : ℕ).testBit (tableIndex x)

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
0x4000000000000000023a000000000000000000004722380ee826000023700002a446c00009908d43b81db00000000000000000000468000000060400000000008cc000000000076820e0a8000053c19a13104208c83b2180083033020a0000000760106231098032c19405c0eb812801c01c00780d800a00b001803000c011,
0x400000012185440561e209a84d0000000000000000000000000000000000000000000000000000000000000000000000000f080001d80b805b83380001500f001781d607004c8000484241000077c030000000000000024011f800004400002e88f82661de0c2060c00023d11e08ec30400000000000000000000000000000,
0x40be10a04d0000000000055862c3ce152043879800000000002183ca18a084879010a00012504d81741080c483403100b9000061c0001e3124892048e0000000000000000000000000000000000000002460000000000000000000000000000000000000000000000000000122800030c0aa000033c000000000091030a077,
0x40000000000000000000000000000000012b80004ac10d12a80f00000d20000950000000086042c1100d100000004a625209c07a41762510f4063c00000000000000000000000000000000128000049e000000000000024e000000000024d0000000000000000000000000000003b44981370c702b000018d12586300f009b,
0x40000d3012864007e09e00b000000000000004380581eb030800000000004500000000000aa805c00007a0000000000000044800000007900c83b80c015404e827015a0bc00007a800015300009640000000000000000000000000000000000000000000000000000000000000096000000000000000000000000000000000,
0x400000000000c02ac04200001c400000000007b40001ec03d80001180000318000000000000000004c00005f800011600000000000000000000000000000000000000000000000004ba00000009700001920000000000000000096c000000000000000000000000000000000c880004b4015000018800000005f02f400010f,
0x432c00000004e832a0f008907c44c21f006000000000000ca064c27200008884402b026000007bc00025f06a03bc2ae000000000000000000000000000000000000000000000000000000000000004bc0000000000000000000000000000000000000001ee0000000000000000000000000000000000000000000000000000,
0x411c000000000008600000002343e8000000000022800004f89a43341990cc035800026813389984ca000000000000000000000000000000000000000000132000000000000000000000000000568000263000000022615900000001e21f3000098800000000000000000000f90000000000000000000000000000001aa197,
0x400000000000000000000000000000000000000000000000000000000000000000000000137823c00015c000000000026e0ce000033626d000000022e26c06080000000000000000000000000000000000000000000000000000000000000000000000000000000004d611609d80003ea26a000045409a056026035c2b6000,
0x40000000000000000000000000000000000000000000000000000000000000000000009100004f827a0000fc09e40000c302583c80cc0c209e01940c800002206781b027800000004ee00000000b433a11a13b000000000013a800007a09003e046415c1180fb87d800027400009cc4e427113800000000000000000000000,
0x44f620000007fc3fc1fd0fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034803713d03640001fb000000000000006200003460000ae800000000002287e83f21a2033868434019f00000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000014100c800028100000000000001028810000058017080c0e61610a002840fa11b03900000ae06809f800050000013f89f81241a8000009c40427d00000004f81600af88041ea00001882801b600007a057834e1a607983680001a5,
0x400000014600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145847000028a0000a2400000014400000002870a0800050c0000000000000000000000004028510300000002840d480005060f6000000000000000000000000000000000000000,
0x40000000000a6400000000000000000000000a6000000006e882052e0000d8847823a1b001c081c52c0dc14a811835e29407c06b85260f70a1800052416214880000002900d685080001ac147800012600906280000000000d5828800028e0d500000000001468000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000540000000000000000000000000000000000000000000000083453e0000d9800053c000106037841629d00003e8000000000059041429c0d900005360f90b180000000000000000000000000000000000000000005340001048000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000006d454e000070800024200015304800d216500d011c23e0fc15282c00b4211108000000003300e86d00000001078a9000000002c80bc0000000000a8c0240e002882bc2882a2107028c1be000000000054200007d8000000000,
0x42d40e20b480000000000a280004260000000000000000000000000000000000000000000000000000000000000055c000000000000000000000000000000000000000000000000000000000006d855a0000520ab00000000b4048c00000000004885562aa0000aa418c0000b3884855007401400000001660000000000000,
0x42d800015c80e80fe2b810c8adc00000000000000000000000000000000000000000000015b000000000000000000000000000ad400000000006f056800002900004300000dd80e41622b300001a81fc1240dd00f80922b210b8000562048063839042c1460dc80000002b001a01f81fa2150dc08500462af07180842d61b7,
0x406a0410a3800000000000d8b0400004003583fc0000000df800000000000006f85802bf0000000000000000000000000000000000000000000000000000000000057c00000000000000000000000000000000000000000000000000000000000af400000002a0af057600004b014c2da000000025400021a00006f41282ba,
0x44361010e1800000016f00000000001c2080000000000000000900da0c80000000000000000000000000000000000002c4000000000000000000000002c31610000000000000000000000000005b8000000052800000000002a813829000000000ec00000000000a4026000092800000006c03a87040000000000700000000,
0x400000000000005a62d200000000002d11680b3c0000000000b3859a000000000059821c1658b285922c8059000000000000000000001c40930000000000000000000000000000000000000000b1c0000000000000000000000000000000000000000002c6000000000000000000000000000000b140000000a48000000000,
0x402821d09380105ba00016e0000000000000000000000000000000002db00000000000000000b680000000000000000000000000000000000000005b200000000000000000000b6000000000000000002d70000000000000000000000000000000000002d6000000000000000000005aa00000000000000000000b50000000,
0x42561ce0e687304402eb0bb000000000000000000000e905382981000e80e587282ea12a06484a41ce21f081072400000000000000001740e405cc38e0e60b907185d421e0278ba42e22e800f8b9c03c17000003940dc0b30e28b982500081728b905c60000000b885c22e016f80000002de003800401a0000000040014002,
0x400000003b05f02f617a0a580000002fe0ea800044e00000000005fa22617e0bec16a0000000000000000000000000002a0ea074c5f42f91128be00002f717b0bd45e80000e90bcc5e42f100000005e02241778bb84462ed0000bb00000000000000000000000000016806f0e885e444422108185e02ee1d00e7852825a12c,
0x445a0000000000000000000000000000000000000000000000000000000000000000022c0978000000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000022b000000000022a1148bfc000000000000025c17e11403a829817d000000012e0b604102040b6050,
0x4000000000000060c00000000000000000000000000000000000060a304000000000000018180000000001810000000301000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300,
0x400000000000000000000000000000000000000000000000000000000000000000000000000053829a30800000000000000000000000000117000000000000000000000000000000000000000000000000000000000001d6183800000000000000000000000000000000000000000000000000000000000000000000000000,
0x111808bc61217f0000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x46140001d68c3c436628185000075630e1721eec61200015a8c345c67bb184800036230c1711eec6120000518c2c5b87bb1848000c5030a164188858e30e00418945920060018d081be6271651c7800e03a0078dd855c62910d9d4824e06e16e8ea858078617282885c261b165987459a61f16798845a062b1690000f76309,
0x47643121d68c3cf763090001e1c54e30a16d98a06140001e40c685b4628185000078831916c98a06140001e10c605b0628185000077c31716b98a06140001de0c585ac628185000077631516a98a06140001db0c505a8628185000076831316998a06140001d90c485a2628185000076031116718a06140001d78c40598628,
0x400409f02a02840d61a9111869c4445bb10216d81221af0b806b403c1ab00e9c7800e7520938a9c6141b11860eac61c0a31858ec86243af1881eec6120003c38aa463601a25782ec1480020d1003813e05405080d03522ee0d38bb034a2eb2dd880cb680f40d785c035a01e0d58074e3c0073a9049c75630e0518c2c36230c,
0x4966074258810034e2ed050000814a01a2578c7013e0280d48bbcb7207c0d785c035a01e0d58074e3c0073a9049c36230c1d78c4075a30f3dd8c2414630b1d58c387603110001e1c55631d007069c1361a5056068c1761af0b806b403c1ab00e9c7800e75209386c46180003c386a095e31c00706941581a302792b80340a4,
0x448227011f89bc00024819695a063a2e03c38c7800027f18e0b7cf0e31e00005ec6362de3c38c7800006f1850c7035209c2570068148002050808c13e0282e106a0b720a0156075855631d1548c6c54e30a1578b985622e738f001c5662e83a9049c75630e0518c2c7763151d80c4456a30d0001e1c63c00e0d28224346088,
0x427622601e0c8028607f0a085d027e1280a2800047e31f0001d480703481a1090464209809d001089a2a409e887806c00501d803028a0002a8035827e1280a085d028607f0001d4807034812080f064001101e072088e18209d00102860e70a084a427e0e609e840428a0000001d4868423f18f803448e27312289c8486271,
0x429403b00605140000390a20d8434827c02489d43f82730fd89e43fc2770fe89ec3fe56818e892400c17b18d89fc6380003a90dd865a59c0388c8c2cc4570a800f000a14219000dc54214109900ec0181450000000ea431e01c0d4868454b2238c8800813f0ee84f430613b0c100002881400a1111c64018309e001088c011,
0x448a0a6121829448207f12382782843202a58c882821320a2800049200611f8c7c00030f3a90c780703421a9111c64a0350ba892c2e218d0b782ac2f631b00005e02e41762418c900081430c3050426413f0ee84f430613b0c1119442444605100d800a03d0748d0826a17801a85dc0ea47a01105d42f61730bd05c42f216f,
0x400030f01d05100703421a58d2488c32500204f416c13b06685040ba13f075113823e44c02c80d800a03d008850c0b84471928d20094584034920413417401a85bc31c34a04805c43ce586028920c6481770f405cc4a048a15c0d4c08803b006051400017b18d800061e7521be8dfc70e31e13e80e00da1781a1163864400d,
0x46841761a985c091e32700280dc2ca03d034115c2a044c0a78508640141099111864a3480250d2812058403496180a248104d120c64817401a85cc10e17106805ec63600018780e82883151be8dfc63c27d01c01b42f03420bb0d4c2dc48d193001027a0b609d833428205d09f83a889c11f226016406c00501e804428605c,
0x428205d09f83a88ac165226016406c00501e804488e3280a18c9807600c0a2800000075218a8c780703421a98d246403200a084c80001440a1111c65000501b859407a06822b854089814f00000e862a31e01c0d4c69214319304282e80350b980ec91a3260b783442f631b0000c3c07414418a8df46fe31e13e80e00da178,
0x40e232301c85106c21a413e01244f61ff0358af84f21fe13b87f44ea1fc13987ecad031d12480182f631b3c38c780de30a13f8c7000030f3a90dd862a37d1bf8cb472a37a1bc0e1c63c59c19380d42ea2542478c9c2f631b0000c3c07414418a8df46fe31e13e80e00da1781a105d86a61720b705c064c00409e84d0276133,
0x42f448102f01ac07a06f18500006fa2762c205cc65400b03683180e217923f02180de30a0000de84e806a0b88ca401606d03e81c429447c04201bc6140001bc09c80d416f19180d42ea09a0b782102e20860b981789000692c281286923201a907e42ee0b92c70c8868603c23e81f48fe0c62bf80808f616a0bc82cc0d800b,
0x48f61350bc0cacf0e31e00000e828837618a8df46fe31e01c0d4c4fa34203505b82e030f0b905d865800b03685a80e207523d02e40de30a0000c3c6ec27a03505dc64c022038002c8f61880368c982e80350378c282f631b0000c3c0741441bb0c546fa37f18f00e06a627d1a101a82dc1700b905e02ec32b00581b40d2071,
0x42f61730bd05c42f216f0a505ec63600013909d04ec27a13c05e00e232c15c81c016648a1291e1c63c0001c38d4c4fa1791900cb02ee3260b98ca82e23290b78c8c0d603d2c2812869232001d803028a00013986784ea19f13b86804f61a12c7011000030f3a90dd862a37d1bf8de86f031e01c0d4c4fa34219580880e00b3,
0x44f606e13c87404ee17813a88844e62200bc0be8f0e31e13f8c700001ac3a90ac04f832019205cc0bc17705c920807048002411ec36c06a00581c465817919001b404027905695f807834219589ec3422770d009d433e2730cf163808806f185000061e7521bb0c546fa37f1bd0de070e31e01c0d4c4fa32d01a85dc0ea175,
0x470e039038163864403c1a10c88afe020036002c0e232e03588604f20662c787e46a632d0378c2800030f3a909f46ec3151be8dfc6f43781c38c782f003819780d42ee18b0b9833c2e21870b782e09020b023d00882ea17b0bd8c6c00037618a8df42f02780388cb837c4980f481c016678718f00004fa3951b085e4656049,
0x400037d0bc09d80da16e0b805d8b0832d06404f800824200684ec04224102104f402e24704f050c0b8449017153c06444b00e152c15c4470a188fc63e3450160d1c08634301e091418003d0b30504054581019960c08e57f010156c0e645701381b001635302201ac430145000092400c06f185000061e75213e8dd86f4378,
0x4b020332c1811c2ee3260b88ca42de323036002c28a000124801847e31f0a1817007a011223850c48e09e2a582b80de30a0000c3cea427d1bb0df46f43780bc00e40e027213a09d84f43420350cc40aa244006954008c24306411341d42490030000ea403911f00f048c2401a484fc66009a0ba00d49000690b98ca82f631b,
0x468432219889dc3402750cf89cc33c58e19109ec0f657f047800061e75213e8dd86fa37a1bc0e1c2f00390350d080e033319205dc3d017302f122856c48201c12000900001be8dfc70e31e0bc01ac66400d12287284861c90a0001027e3301a40128b0832d09d808448204209e805c89202e2a780c889601c1a280b068e043,
0x46243b018880005661ab18789f413e3761bd0de0b8632200581c465c06d01009e415a57e01e0d0864406b19900e065e06f1850000ea427d1bb0c546fa37f1bd0de070e30f18f05e06660350ba86202e60cf0b8861c2de0b823d00880e03330bb8c984f607b2bf823c2f631b0000c3cea427d1bb0df46f43781c385e007206a,
0x42e437a1bc0e180da32b19205cc0bc17705c920807048002411ec36c06a00581c465c06d01009e415a06f185000061e37618a8df46fe1782bf8c9c6661791958d804f459c1938c7c17c4bf0638e185087530039c7c03a31401f12d002437c01696e005037e01896e80a832c0ab133024a3940d497403863bb18a8f206343b2,
0x414a0b504f8c8814202315783ccb6609f0518c2c7763150000de86ec2b32e18de04fa30f0d58ccc06a17108485d43cc16f0f2920416047e10b05ec6360000bc0df42ec1721bd01c46640350ba86202e21870b782e02f631b00005e02ec17223d8cbc06a17505d05bc108171043122c0fc47d03e91fc18c17b18d80002f0176,
0x407034b19b85cc42001b086002841a0ef1058444212130083820c41e1960858764a3a29520c836ca3e20720d8a5821e001109802400071e0040c5062c00519b00400060fa0028a8000000600414d486232c19a802821a23c08588ec21223a083860400010e2180cd0036211133883c4cc20d132882c4c800010914d0644002,
0x462406f1850eec62a78718f00002f048203805d46f437d1bb0acc6f027d1878c9401410d097842c194109064841c0b6412050800802000519b0c5c3c03150a7913c36844d03400242f803c074091801a10f000801c026245053090c14a24103f9c7c388142194111864a03b006051400024900308fc63e0003a90d2468430f,
0x41da1a9040869c1001a502d068c09e4ae00d029000409f02a16ec06237f028961c12034b19b86ac66603919889ec0f627309509d42562770960aac0f82ad05016e00ae2a904896dc0ce2a707a82840465c200f8e180fc48a05d1d4c2de34802516100d234301e15fc04006c00581ac09048104d06c46183ab187028c6163b2,
0x400813f07505041d613d05b04ec19a44c02c913823e0001a4851069614201b8ce01d024600680f4022245053090c14a24103f911c47a24900308fc63e0003a90d0861c14319b00383561530d781e035a0ed0d4820434e0800d2816834604f257006836230c1d58c380003761550ab05502a61a10c3814a33100706bc0f01ad,
0x4e3e003003802000030e18a800821633d0080014284009049105820a413064801c0100001870c4800410919e004000a1410048248828082209816c00e0080000c386200020838cec01410704b842415010d0a7042c19842606e90904124180d7000021c3151908c8c00633a00205040ba13f075000028814209e04e889a339,
0x401209221104c482612f086002821633d0848cf020e33b0018ce864408e190066c63e1162af028cab81212ad81cc6ac02f1aa01e86a60250878004e3e00300380208b218422d82a400030e260930c97c0391238c4862031509f86b467c139108006ca382061078394008010004824841a17110587148320cc2098328426009,
0x46183bb18a8f206343be18b8ef062c3b21890ec06227bb184828c61606f18500002f048203805d46f437d1bb0acc6f027d1a004c484616208600280080100858cf421233c0838cec0120de0018ce863e0be1960558644041190022c8603340878004e3e003003802000030e260930c99a4be1890c4062a1ab19f804000a162,
0x413a1a700a92fc18e4cc09293082004c007f96e80a84b602692d00241af01482780040a51988c3c64a23f18f892400c14500000ec0183450160d0c0783480250d1c0867530b7960c08e58403495fc0402ab03e0ab41405b802b8aa41225b70338a9c1ea0a1011970803e38603f122817458101981b001606b02412041341b1,
0x467810719d801c0100001870c406243150870c78004325015050000845701384fc67c35301286b001c1ab19f8c500983110460c4c11a24600689140aa243025954008c44d19c84ec04224102104f402e54d02c112405c54f019112c03803800280dc67003d008911c65014319b0d281205860288df80621a505e868c1781a9,
0x43520810d3820034a05a0d1813c95c01a0d88c3075630e0000dd8b642aa1560aa054c30e0d50294682173108006c012092107871c41a172105871882612f109802400030e38f043467e0a7083002821210608685382160cc20d04748301ae0000c5421c3170018cf80200050b10024124422098904c25e10c005042c67a109,
0x4b6609f15581f055a0a02dc015c5520912db819c54e0f5050808cb8401f1c301f89140ba036002c0d6048240826875630e0518c2c76431213f8c700de30a1dd8c54f0e31e00005e09040700ba8de86fa3761598de068633d085002821233c0838cec00030e1880c4862a10e0860008684096158836835800e0d781e0684331,
0x4a301ab20a0a38a3804520c06b86580fa2180cd021e00129a0c884260090000c4462a71e086000c6801530d50d0495c01a052000813e0542dd80c46fe0512c384f462e33e0010d0821a33f0878004e3e0e418a01946260d7188846461e07b13d01244fa3402c080cc4e612a13a84ac4ee12c13c8524b060472c201a4afe020,
0x404e54d02c00e000a03d00888fc63e03b006092400c44719405140000001889d486923521aa8d102840361a10d1800813d10f04fc2501450000000ea414201e05002742411a2851813c00225801e414a0b51d68c3c14630b0000280b6a31115706ac68804e105006c20c00a10686482121d710884e441e19408583300120de,
0x45582a82da89ec61c311211109800a20f1a488fc28000409f88f827a06f09d82608902a322681a00001441a48d1028403d1a4003448a199121866048219711f844ca940502a681600002481a2111868624601c8d1c24245903b157433413c002090801a13f198090468a13b0108914180141015091c118449017156c0e6457,
0x41781a904e869c02a4b10a312fc18e4c208013001fe4b602692d00241af01482780040a51a086ac68859306c0abc5063230d90c7c53452b0ac949c3e45b304f8a9c1ea0a101180ec018145000092400c7530039c7c1c81b11860eb461e3bb18a8ef862e3bc18b0ec86243b01889eec6120a318580002f01751bb0accb862aa,
0x462027518781ecafe0202d9827c54e0f5050808cb8401f1c301f89140ba1d58c3814630b1d90c4877631500005e09041750369608b0a3761598aa85582a82da96044f6347046091868e54d02c00e000a03d1a40d0868c03719c111c65014311789f434634500b0d5805e35403d0d4c04a34a00a0d200481ac007069417a1a3,
0x4f763090000dd8b642aa1560aa054c0a02da8d086221ab1a0054c354341257006814800204f8150b760311bf8144b0e13d18b8370a3e0d4108006c41e34910682fca360f61058138008010004824884e09721187688360a7209816c20c00a0858cf421233c0018d0021a33f109802421e0010038020e3e0e418a01946260d7,
0x41781a904e869c02a4b10a312d809a4b400906bc05209e00102946621b11860eb461e3b21890ec06227bb184828c6160001bb0acc5542ac1540a981405b51a10d1435434900706bc0f01ad07686a41021a704006940b41a302792b80341b11860eac61c0001bb0aa85582a81530d083540a51988cc41481d118783cc55c344,
0x4b6e0672dc015c8fa18913984a84ea12b13b84b04f21492c1811cb080691c301f89140ba2bf80800d800b035812090209a1dd8c5479031a1de0c587643121d80c4414630b13f8c700de30a3c38c7800017824101c02ea37a1be8dd856634b005042c2e2109174843c00200038f002020c10c1068d2801c1ad00b069417a1a3,
0x4a321ac20a8504008010004837800633e18f82f8658156190022c62c06118a00f897e0c726604949800ff25b013496801204f000814a0b52180cd055e27b109802421e001003804c62234038f80743543491a2067068603c13e01244f63472c00abcb680261bc0d0c14202315383d4552091156828055607c2d9827cb8401f,
0x421e00129a0c8842600938f80747763151de0c587643121d80c4475630e0518c2c79031a000170cb661ab083002061a1d6158874c55e1d21568be45562f8154889054e2f70d70bec56a30d3dd8c24f0e31e0000ac86800a808400288480f90858394a52112107006c41a34a10883c021a13110584e020e08229383e0846162,
0x465a0de052889c8603340878004e3e01d1e40c6814630b00002803560091a18448a500f9107006c41621d21282a04220f00840028a4e0f80858cf40080101068d2800633e0868cfc63e0be190022c62c06118a00f861e05f25f831c9800ff25b013496801225783f813c00205282c49980ee1960cd4142023003804c860334,
0x4a3c0dc29383e00080100018cf863e0be191010462c06118a00f897e0c7261040096c04d25a004813c00205282c441604e213825c8360a726603b820c30d1960cd401234329a0c88860334109802421e001003804ce3e01d050808c7763151df0c5c7643121d80c4414630b1e40c680005c32d986ac68e125266855813c002,
0x46fc0310d282f43460bc0d4827434e0152dd015096c04d25a004895e0fe0d780a413c002209816c8360a7003804c4260091058138e3e126087841082808213f8c7036230c1590d007643121d80c4475630e3dd8c2414630b00012084e427413b09e00da0a02d995fc354107004029061a01b107856441a19510883c0a541b2,
0x43540a4189041c69a07215802586920d20d6003835e10d0d4820434e0800d2816834604f25a851c9641241548244b6e06715581f055a0a00d88c307603111d78c405643400000de8b722a60d5029469801b107843c4220d41068654a2c0c428f0370008010001828462c13d18704604f404913e823c6860182c3014435800e,
0x46243b01888eac61c7bb184828c6163bb18a81bc61478718f00002f048223d01c02ea37a1be8d3c22021000d945818820f072882c38a413065084c0120001879c78010005106042c69c00a08484c021a1d808585fc83211c20b03dc00031218a843820c00918683dc01030d20b832c00048213909d04ec2780368280b6657f,
0x409227d0478d0c03058602886b001c37e018869417a1a305e06a413a1a700a96e80a84b602692d00244af07f06bc05209e00102946981ab1a395f81c45b201802840462a707a8dd86965c200f96e00ae38603f16100d258302381b001606b024120413448a05d09cc25427509589dc2582790a489fc6381b11860ac86803b2,
0x461e71e189083c6a000a085871421221d087800400010638f043041634d00d88442e620f0e388342e420b0e3084c0120000041c7821a34b00d88442e620f0e3882c38c10c005042c69c109082883417e4170a1146c1ec004008002461a1071a6800c67c213004843c0020070d68c5827a71f0720c500ca31306b8c3823027a,
0x4188004008000c354007009843c00220d1a50434696000083002061e71e28b0d40014109082842c69c4170a100100200030d5145c22021000d883c6a0007009843c002213004883469420b1a68434696000083002061e71e1890d442844160828010020108005000c35410b072945c21e007009843c00210d1a5800020c008,
0x469c2a904896dc0ce2a703886c46183af1880eac61c2b21a000006f45b81a186a86a400e0d3805435208a0d282243460880d6806096803a25f81b0966074258810095e06a0d780a414000204f80a036230c1d80c447763151d78c4075a30f1d58c38f763091590d0014630b00016e06861aa0520d38014109064842c69c412,
0x41dc32c19a882c69a20d1a514d064443019a0434696213004843c002007009827c0503b01888eb461e0a31858f206340002dc04180101ab1891c786a8074050000896406005282d455e27f1d78c4014630b00016d813c1ab1898d4c27c3460f50ac012c1ac00706bc21a1a904e069c1361a502d068c09e4b209212b80340a4,
0x46203ad1879eec6120a318580002f01760b901c06f45b80d505086280a41ab006c42213910786500002121060828a3a3551aa8c4c6a609f0140ec06220002db16e020c0080d58d5003a71e1aa000020c0082dc06ac62435500d884427220f0ca147008a0021a10c440f230f1a88c5007c4b401d12c40800a000102941624cc,
0x41485bb0188dfc07034500b0d1c0563530128d2004806a00586b001c06d195869c02a38700f86a41141a50448de404c1a304412d00745c301192fc0d84b303a16d40684b102006bc0520a0001120c64809f01408fc63e03d008911c6501450001d4c01e03b06f8d0c6a43b21890ac868006f18506c46183b01888eec62a3af,
0x42f01760b901c06f45b8083002062435800706bc21a1ad07686a41381a704d86940b41a302792c82484ae00d0aa41225b703386c46183af1880eac61c2b21a000006f42a60d50d0814a357026091866055002304f800844d19c84ec04224102104f402e141015112405c54f019112c03845701380e000a03719c0d280284b6,
0x402e141015112405c54f019112c03845701380e000a03719c00f46901450001d4c01e00001d08f86263491a90d1868834b0a10d6401410919e042c67a0030228c506ac51d1aa850c66c20b1a6883469430f1a88434696213004843c00271f001801c35a75300780ec1be0a51ab8a9c0e23431a906ac6a85b70338ac8680000,
0x434608825a00e8b8602325f81b09660742da80d09620400d780a41400020528d5c47e31f3a9803c0760df1a18d483563542418c90b6e06715381c413e0281d90c485643400378c2836230c1d80c447763151d78c4075a30f3dd8c2414630b00005e02ec1720380de8b701060040d6800813f19804ec042247046890408413d,
0x40001780bb05c80e037a2dc0d082843131ad83a048c00d01e85f048a0a6121829448207f124801847e31f3a9803c0760df00000246841431ac0070070337225090461c3360a10d6469401425b0290b760311bf80e068a0161a380ac6a60251a400900d400b1890d6035800e0368cac34e0151c3807c35208a0d282246f2026,
0x468e02b1a98094690024035002c35800e0368cac34e0151c3807c35208a0d282246f20260d1822096803a2e1808c97e06c25981d0b6a034258810035e029050000814a3570d58d4c9063242db819c54e07104f80a047e31f3a9803c0760df1d90c485643400378c2836230c1d80c447763151d78c4075a30f3dd8c2414630b,
0x421000a08788c414a356086876021617f20b03dc62635b0a18d6054e0710040d680001780bb05c80e037a2dc041868435d1ab86ac44e0001bd0a980123420528d580be4af03506a86ac0a0001027c0503ab187028c6163b018880002f01760b901c06f45b80a10c5061e0a41ae029096e0142dd80c46963591bf80e068a016,
0x46f45b81a10c4c6b835b0a18d606863520d58d4c6240f72db819c13e02820b832c20c3561d80c4456434000005e02ec1720380de8b700091ad00f862a30d25a00e821e0011898d4c14034338f80743543521a10d7401035a2db819c13e0281d80c4456434000005e02ec1720380de8b701061ab024861e35c209832462a30d,
0x42e40701bd16e06843110d50d74036211088083c21e20d05f945818851b07b0010020003050800082400610900204143121878d6c03620d0ab88444c020f0f7945818851a1490c3866c00400805086b60030b0904c0b6417065801c0262130049d4c00e20b0271c7c24c10f08210501041061ab00246b40000bc05d82e4070,
0x40d84b303a16d40684b102006bc0520a000102946ae4831920a9c0e209f01400ec01823f18f80f4022447194051400014319b1d4c00e30f1ad904c0b6007009884c01220b0271c7c24c10f08210501041061ab00246b43131ae0ec86242b21a001bc6141b11860ec06223bb18a8ebc6203ad1879eec6120a318580002f0176,
0x476031100005e02ec1720380de8b703420010d7800813f19804ec042247046090408413d00b850405444901715340b054f019112c03845701380e000a03719c0d280284b605216ec06237f01c0d1402c3470158d4c04a34801201a80161ac00701b46561a700a8e1c03e1a90450694112379013068c1104b401d170c0464bf,
0x496e06126603b89063240378c285643401d90c487763151d68c3c14630b1e40c680001780bb05c80e037a04f0cb462c1ab1ae810014000225801e414a0b50d50d7455e16018a036c62033b002004013e02820c020c61e35b209816c00e013109802441604e38f849821e10420a020820c3560048d6862635c1d68c3c14630b,
0x4a683221098024e3e12608784108280820830d5801235a2dc80b46fa34f2418c908f632f13f8c705643401df0c5c7643120378c2836230c1d80c447763151d78c4075a30f3dd8c2414630b3c38c780001780bb05c80e01751bd0d086be00b03580e00da32b1bf00c470e01f1bc8098b740a42e1808cb6a034050000814a0b1,
0x435208a0d282246f20260d1822096803a2e1808c97e06c25981d0b6a034258810035e029050000814a3570d58d746460dd18b847400435e01e804488e3280a18cd861e35b1898d7047e31f13984a84ea12b13b84b04f214915381c413e028209816c8360a7213825c07600c0a28000ea60071058138658335003804c860181,
0x46800000bc05d82e40700ba8de86b804913e80d84f60d82c9025471411b2e3052098602f1ab828cabe08e1230cc08b60a909f0010276021120810827a0170a080a889202e2a780c889601c22b809c07000501b8ce069401425b0290b760311bf80e068a0161a380ac6a60251a400900d400b0d600380da32b0d3805470e01f,
0x41623c818d0000ba20a50d58d680f24b10200c406760a0001000c23a0a50588c3c6b63161ae93301dc3131a986a86a43421af8cb066a20b02700246b4534191084c0120070099c7c24c10f08210c030241b053905010441302d84186ac09f01416e405a37d1a796dc0ce48319211ec65e3ad187828c6163c818d0ec06222b2,
0x405454f019112c03855b039915c04e03800280f402223f18f80ec422249003111c65014500000006923523a90d186ae14218980d868435a1428d543d62b004b06b001c1ab1ad06bc3d81a9040869c1001a502d068c09e4c10e1171050c1b11860ef062c2b21a0000054c2aa1560e24ba22a80528d7c5182ae05a8cb41dc4cd,
0x462278718f00002f017513c01b4b0609f25906b46c40040a0878827e24809e891c27622623285a007800501c8140a963602238ca000036101d051049014201b0d0c61c23e1b0803448e2681228664486198120865c00024818708f8a96360051916c19c55f0ad84e800824200684fc660247046890408413d00b8914180141,
0x404037701816cc1fc4ae00c0d086b403719c111c65031213b850c45e27a02489f433a249003051400003b1088d5805e34a00a0d801a63470159d4c03c3530128d2004827309509d425627709612d00244b602693082004cc09292fc18e5c200f8e180fc48a05d0ac86803ab18709fc6383bb18a8f206343be18b8ec86243b0,
0x46800a318581bc61478718f00002f01760b901c02ea3650ac883803652a0d9082c09c42704b884c01200038f0020646005106084020e36400280f402203719c111c65014319b0c3c66e03b00605140000003a90d0869234b01c0d8c2d046412300f000a13a00200e40a014109484fc1cc13d080952c1aa23e1b08c3c0f657f,
0x417a1a305e06a413a1a700a92cc3804bf06393082004b602692d00241af01482780040a51af8aa45045d0146970803e3940de8e2043238603f16085600a10358ab44fc2ab13e8a9c34e06c00596d80ac06b0a28de86b82790a492604b048c085122817447f0f306c46183af1880eec62a3be18b8ec86243b01889eec6122b2,
0x4004007009843c0022130048abc3a22b21a00ef062c3b21890ec06220a31859eec61200024105bc4e471e05206ac14035c19e8c3c6a210a005041c6c8211078042420a20d05f949c1f04170a1146c1ec004008000c67c10d1a5843c0020070098c4c0c031f05f0c880823160308c5007c0091a19c7c03a1aa00706b46c41a5,
0x40101061b3047400433c20d841800030e1890c5c21235f00d883c22421106a14a01f251e06e109415041b083042001410b066106040c51d1aa883469420b09c041c1045190d610542823111a216d004c378191801002006b01c000c67c3200458df80623160308c5007c10d1a593001fe5ba02a12d809a4b4009002468609e,
0x4b6a034258810095e06a0500d70644041087800414a2c41d90c485643401dd8c5475e3101d68c3c75630e1df0c5c0004820b789c8e3c4c30d58da023a00219d906c14e0001870c4062e1071b383e0a4c0f0002004042001b001837441e0e521388dc21400a1058d3441a34a003804c21e001109802400071e1918c78218108,
0x475a30f0518c2c0004820b789c81484b61b50c8c0d60381bc80986fc0312da8518b7405404f00081420401590d0075a30f1d90c4814630b00012082de27205212c46d20f720b85fc010366085002820e3670848d7c62c06125b0290b760311bf80e00d43230868cfc63e0be18981806f202618881e461e05f25f81b0966074,
0x44ea1f72bf8080b240532c301440d800b03580e06ee0301c5046c6fc0312d983f8b8c21a2dd015013c00205081a895c01824783444e617513f8c700de30a1590d0075630e1df0c5c7643120518c2cf0e31e00012080e016f05206b461e3431b580e00d43231bf00c46f20262dd0290b6a034050000813e04d1590d00764312,
0x463e75300780ec1be54b057000068403c226090027e00901c8d246de00409f82a42820eb09e82d88b4122227047c0001441a58d5c28413a01b8db800814118384fc60c13d18285140000000bc05bcea414209d09f06da00501b847c07202e227833489002100000e869634401e04ec6d804913e80f04f607b13b87e84f213c,
0x400230f04f1c7c164246006891418055b0398d4c04a4bf036028000409f00912d40483491b7952c15c24900308fc63e2430641d4c01e03b06f8eec62a0a31858ec06220001a100f089824009f802435a0a401c8dc019410a0050424260107041904812410d19f843c00241908e0c3c13c71f0590c50098246198154008c23f,
0x44f607b13e81284f20c12bf8080b0832d036002c4ee1cd03581202e20860b782100e202213a87304e61cb24081788fe15123e84208f60cf13f8c700de30a3c38c780003481bb0df461e1780bb05cc6e200a08583282120c9209024821a33f087800400000938f041861c36f064842001410b065041c0b6412049043467e10f,
0x428a0003a9803c0760191e20c647643121d68c3c75630e0518c2c5643400000d20b0a482240925027c1400a100e00d63741b281c42f600013c05e02ec1720ba8dcc39c27202489ec2042750e79e1c63c27f18e00004ec27813e01c02ee372002050429813f0ea851400013b04c04f40de0003a911304f81780a105c465a049,
0x4ea600f01d80644fa04a1d80c4414630b1d78c405643400378c28f0e31e0000d20b0a17103501c06322452300ab427800401b001427636c01e80446b825d1a5005068a0161a180609902c625b029096204025781a8140002052825835832015881c813e0542e68a2cb700572dd80c47222bd1be06e46fe03813e812888e328,
0x406037b1588e182d637d0580dd804407018c81ac6e803907d913065a143184050429813f0ea92544ae48b0f3920021247e0431d4c01e03b00c89f40940a31858ec06223ab1870ac86800001a416142f048223d05c46ea01204f000896a024052825835832015881c814206b2dc015cb6c0561be03f46f4329036002c4ea21f,
0x403e247181891460424318089046005b20180e182d62720a50dd804409f0140aa42342a703881c00165b901681b4246249003120013248b0c704e86da1430bf06c46180a31858eac61c2b21a00ec062206f1850000ea427c0bc11e82de06a1be0c646ae3431a902900041ab1a3827c0500a101f8a9c1b25c200f96e405a5b2,
0x4632034050000813e0122da009814a09625a80906f03230d60c804e617515881c80e20b02dc015c6f83193a9803c076019240026475a30f0518c2c7603111590d00f0e31e0000d204f817823d05bc0d437400706b42fa1a9040869c1001a502d068c09e1af09680f03900a400106ac68e23e006828407e2ad0d30aac34a5c2,
0x495e06a1a2805896c36a0500008962369052825835832015881c813e05413985d4b700572dd80c40e22b31be06e46fe0380350dd027436d2238ca028617e24002642dc0350b88dd42ea37323d8cbc9063240a28000ea600f01d80644f20c113e812875630e0518c2c7643123c38c785643400bd8c6c0003482c285e02ec172,
0x40be31103c8c880821aa00706b40481a700a86a41141a5044868c1104c00b713082904b401d12fc0d84b303a12c40804af03502800041af014843c00209f0e086c46183bc18b0ef862e3b01888eec62a3af1880eb461e3ab187028c6167bb1848ac86800001a41c7862a5c42db1718b700a41ba004468601801e0db0694014,
0x461c3360001d486844460a18dd400a03709100e405c45b067112004200001d0d1007835709d8dd06ae3431a906ac16a0a41ba0abc2c02a707a16e405a5c708d96dc0ce5c50a016d440237d0240e2c0a437b0a28e241263790db8ac86800001a411f08fc4802461238e3c3150358d4c6740021a1043467e3200458c4c6a630f,
0x46321770e705cc39627202489d46f01791bb89dc27627906089f409478718f09fc6380001a416144f437918c85dc39e1730e61e1c63c0001a416142f02751bc01244ea22113988804fe31c3c38c7800027613c09f04f41791bb8dc42e43190bb8dc80e232e13b84ec4f20c113e81280003481bb0df461e58518a85e06ec05c,
0x435618f25a809055a2f51558bd054e071154846813e0282d9827c14630b1d80c44f763091590d0000034818a96e06ec1ad1bb0dd86ee0302d980fc14000204f804896a024052825835832015881c8b700573a9803c07601913e81282f206e18a01944f43791590d0075630e0518c2c7603113c38c7800034818796146fa378,
0x4966074258810095e06a050000814a3310d7874c56032015381c455211a04f80a036230c1d80c447763151d78c4075a30f1d58c3814630b3dd8c2400075218789f0b702ae0d60de801c1a904e069c1361ab05a86940b41a302792b80341b11860eac61c0001530aa055c1ac0d702946620da1a10cc4560096052000814203a,
0x42e637800581ac1c20710bd11ec19e17218c85dc6f63761bb06b06f42af0b001b41fa5b90168df46f031403285e40dc27a1bc89f409427709d9d4c01e03b00c81bc6142b21a01e1c63c0001a40c3cb0a37c10991e81720700811e1c63c00018789ec6ee1771bd803834e0150d4822834a0890d1822035605f25a00e897e06c,
0x448e1141228664486198120865c47e0d52a88478a9405001c001406e0a21248018ea600f01d806400034818a80f06864461be80d42e21090b78264902123036002c2ea36503583842ee0b90bd8c6c0de30a0000c3c6ee37c0b905e00e047a1bd802c0da2170388ac80d60e124104d890205e23d833c0de30a0000ddc6f837e,
0x461e0a31858ac86803b01888eac61c0001a40c3c62a3772dc0e0001a247074091414c24305289040fe23f073850865003d15105140002490030000ea43432238dfc01a247074091414c24305289040fe23f07385086504461be8d081da03d0be85140002490031d4c01e03b00c92b80343ab187000069031505286b46fc00d,
0x46fe3420478d103383460ce95f82d258010a160842a06a00581b42464800c585d865e47a1bd85cc6f01790598dfc3203780aa01c425a37a08686b866227c1bd06b46fc4b70b692c82484b00df82900042af0b00df40ae09f014051400075300780ec0322a706c8aa41e40a101f96c806006f1851e1c63c3b21890ebc6203ad,
0x414a38115383645520f2155869455a1a605080fc36230c1d58c387643121d80c4414630b3dd8c245643400000c3c62a5b31be86b070400e0d5863c35e10e0d4820434e0800d2816834604f25a851c36230c1d80c440003151530aa05542ac1be86b014a38119c84ec04213d00b91302c8449107112c42003c1be850c0b8447,
0x46f438613e85c870432b036002c2f20b30378c28f0e31e00001a82ec3781bd0e184fa1720380e0000409f009029412c4b501206b07042b10390df005a5b81c0028407e5b2018028c6163b01888ac86803ab187000069030f18a8ddc70600e0d5817c34a0bd0d182f035209d0d3805495e0fe25b013496801204f000835e029,
0x46ec4b501209cc0c627503209ec1e25851be0ddc70617b18d8ac86803bb18a8ebc6203ad1878eac61c0a31858ec06220001a40c3c62a1ad1c28ddc4f21d013b85e0f0e31e00009e84f81791b885e04ec32a0bc0dc4b0a37c3c38c780003481878dd86fa1760b98e1026a17819911e80440701c000006ec37d03505d8684378,
0x496c04d25a004813c0020d780a414206b0d88c3075e3101d90c487603110518c2cf763091590d0000030f0d616dc14834f1a785d006a07119911ec65e48319205e46e227d1c105cc70817119485bc64638700f8dec0ac3790130d0c030177193170c0465b703596d40684af03501ac07a0a00010df005a09f00902946fc5b8,
0x400037615706b05542ac15402946b600e0d781e034a0ac0d582d43520810d3820034604f257006814834f153869c55e0f32d9827c55607c156828036230c1d58c385643400000c3c6ec1ac2dc96dc6a235b105813882605b0830d44426009003804c6260600048d0ce3e01d0d5003834a0bd0d182f035209d0d380549661c0,
0x401e03b00c8ac86803bb18a8eb461e0001a40c546ec37d03505d84fa1721bd028470c00204f813414207425b82f49640890518c2c7643121d78c400000a40d28df800409f02682840804b705e12c01100a31858ec86243ad18780001481a31bb003835e0780d182ec34a05a0d582d43520810d3820095c01a0d88c3075630e,
0x46b62af07996cc13e2ab03e0ab41402a9048828470c27c1901d4c01e03b00c8ac40e41731c205dc64c27b07881ac07a5851be0dec0ac5b71a88ddc7061ad1c296e00ae2b21a0028c6163b01889eec6121b1186000069030f18a8df46f038707480f06fa178199111c6fe0701c00d0870438700f8de404c5c301196d4068753,
0x4562072156828055607c03580f4b700573a9803c07601913d83c4b0a37c15783ccb6609f1bb8e0c35a3851590d0036230c1df0c5c7783161d80c4414630b3dd8c240003481878c546fa33307480f06fa178199111c6fe0701c00d0870438700f970c6661aa00706946fc1af014869c02a1a31bb06a413a4b400902780040a5,
0x4422110107843ca2c3501068d284161380838208a321ac20a85046223442da00986f0387002004000633a0868d2c426009087800400e013191010464008b0048d0ce3e01d0d5003835209d0d3805498410026003fc96801204f00081423860d28df83463760d780a414a35b1bd81585520912db8d442e638413e0c802ee326,
0x4b6609f1bb8e0c5643401d58c380003481878c5470000e0d3805435208a0d5817c96803a25f81b095e06a050000834a37e0d18dd835e02904f80a036230c1d80c447763151d58c3814630b3dd8c245643400000c3c3585b80520d440040a51ad82840682ad0af8aac2bc0a31858eb461e0001bb0ab83582a804f16d468801b,
0x46223130048e0c01410b066042446410d119841c3004180d7907053041e14c802066a3191260c6c49c32d0a9121456848715a926437a43019a043c002534191084c01271f001801c06e00018a0e507043800bb81b47003800000d2061e31519981e035c3312570068148351154846854e0712dc80b46fa3330d68e1455e0f3,
0x46442130049c7c00600701b8c546664ae00d12c037e4b209212dc2da4b916092ec5864cd0588df40ae06f1851e1c63c7bb1848ac86803c818d0ed86283b41898ec86243af1880eb461e3ab187000069030f0d60294b701af1c28028212105083820821a14e085833082e29320a8a408301af0878004e3e00300380dc000314,
0x42a456818e8cb066a0091c180dc14414302e111c6fe3420478d103383460ce8c483143100f215f82d258010a160842a47e0a291f036e06a00581b470017619791e86f61731bc05e416627c1bd0e044b438312e0dfc3203780aa01c425a2af0e90e543dc37a0868dd80f0145000092400c75300780ec03243019a043c002534,
0x43460bb25a851c95c01a00380dc62a3331590d0036230c1d80c4475630e0000d2061e1ac0528de866a32d077002468643019a043c002534191084c01271f00193341620a103512b80343ab1870f20634000003029435631300204f402e13b01085040ba13f075112c42044910711302c803c00280e42883610d2167457e498,
0x407a78718f01bc61400001d0c3cb0871e0048df455c27d0d50dd87123212bf8d40036211088083c21e5161a8082c69a20d1a5041c6f610d1a5884c01271f001801c06e0001878c5001038000800141b6003050906010641302d801c06e0001878c500101071bd80b4b703851be843835c00e0d58c4c35209c0d3826c34a0ac,
0x464075300780ec0322b103916e06a20a51bd0ddc0605b301f8de404c5b501a0e1c03e5c30118eec62a2b21a00eb461e3ab187000069030f0d60284afc37b15515704da038002891816803d07489ec0dc35512985e065e48d0b605dc29647a01100dc14414302e01c00164471bf85cc65406d0100d0811e27708b9d4c01e06b,
0x400271f001801c06e10b066043429c4180d780207002af09f8c5466606b01e96146f837c01689f064075300780ec0322b103916e06a20a51bd1e1c63c06f1850ac86803be18b8ef062c3ab187028c6163b0188800069030f0d606a834e34f1c105cc70817719309ec0f634301e0dec0ac5b71a781ac07a5851be0df005a27c,
0x40000a40d48d4055655e1370c8853c038002891816842704b80f41d227b037041801435712b05e065e109054123c5781770a591e8044037051050c0b842414e01c00164471bf85cc6543211a801b404034204789dc22e57e1bd8e282363880a00ddc0605c60a417102dc5b301f828000409f009130c0e04c103112d402a10f,
0x411e27905689dc22e27303189d40c806b01e9e1c63c06f18509fc6380002c200246843761bd0df4afe37a03502806864ae02f8eac61c000187802435634f007069c69e1af014868c6ec1a51bf06a46a00a51bd06c46187bb1848ac86800001a40c3c3581aa1bd800814206c04f804897c08a25a827414630b1dd8c54760311,
0x470817719309ec0f657f1bd01ac07a37c0168e1c03e37b02b0de404c3770180d0c0305b801d170c0465b703596d40685b301f92bc0d45851be12d40481ac1bd86ac69e0081c00c5466606f1850ac86803b01888eec62a3af1880eb461e3ab187000069030f0508e146641770a585e40dc07000589e809217319501b404027d,
0x427a06f09d826089e12022c8aa489a0fb01c001406e0a20a1817088e37f1aa87ac6962591a103b407a17d260870896e16d25700681480020508e1413e01225a809035837b0d58d3c01038018a8ccc28a0003a9803c0760191de0c587643121d58c3814630b1d80c440003481878de801606d19581c46641791b889f4704173,
0x400a36112f00dc14403d0be93341624471bf829000434207682840d456818e892400c75300780ec03232c19a94d064421300490c066810f0009c7c006007004002466630f1bd027c0244b50120f206340a31858eac61c3b018880006901ad2578d3c0b61061b7904812471f001801c010000187002466600409f82dc282243,
0x404637c01696e00740a0001027c0244b501202940344af1a781bc6143ab187028c6163b01888ac86803bb18a8ebc6203ad18780006901ad18a01a84f432a0e681c404427619511ec19e78718f00006ec37d2c205cc6f600b0368cac0e23320bc8dc44fa3820378c280003421bb0de06f43861be81a84f41760b90dbc288038,
0x40d80a0001027c0244b501202940344af1a785ec63678718f0eac61c0a31858ec06223bb18a8eb461e3af1880ac86800001a406b407206a1c108580e010223f8628f0e31e0000de862427b0bb8df001606d03481c40ea48103b85d86de1731bd96146f234300c0ddc0605b301f8de404c5b501a0dec0ac5b70358e1c03e5c3,
0x407e37901316d406837b02b16dc0d637c01696e007431508a0c4c11a54f0190d1c0564b303a0c7c22c246006892400c23f18f891418055b03989041ac55108f090c19003d008911c65013e002051400013b010912405c34500b12c408014319b1d4c01e03b00c8c3c6f434300c04f40de44d07d85040544570138d4c04a4bf,
0x404a4bf0360df005a5b801d028000409f00912d40480a500d00f4022447194051400014319b1d4c01e03b00c8c3c6f434300c12bc69e3ab187028c6163b01888ac86803bb18a8eb461e0001a406b40723731b985d006a1771be05c465216f19189e40cc1731bd89d40c8273031963c34258503285e40dc27a1950ddc0605b3,
0x47603111d78c4075a30f0000d2035a10713d96147081020bb0c640e20b00b981789000482c200f42f206e3c38c780003481be89ec0d638203289e86f258401e81a870431508a091801a24306404f8008245060050405413d03789041ac13b010956c0e645701391341f655108f112405c24900308fc63e34500b12c4080353,
0x46ee0302d980fc68a01625881006f20262da80d06f60562db81ac06c00501e804488e3280a280002863363a9803c68601801d8064072373213825c41604e38f800c00e0080048ccc61e37a0bc81b80d63821be00b4b7003a050000813e01225a809014a01a2578d3c7783161590d0077c3173c38c780de30a1d58c3814630b,
0x465c07622c03142780041aa01e827e0a926005b88b412209d8dd0b8a1401ab00bc7120942610520b221a22e3846c6421631c5814ca521582c983604183551918374a380450010d0828214d24780ec91a08718884646260d70b90c64b020332c1811c2ee102036002c0e232e18a01944fa04a13c830421e001109802421a33f,
0x42c200200800141b631507885cc6f65851c201ac704179037001c0100091998c3c6f437701816cc07e37901316d406837b02b16dc0d638700f970c04637c01696e00740a0001027c0244b501202940344af1a7905c19641804181bc61478718f0eac61c0a31858ec06222b21a00eec62a3af1880eb461e0001a406b420e27b,
0x448232101b001407a0112238ca028a0000a18cd8ea600f1878de86860182578d3c07601901c8dcc0de30a13f8c70f0e31e1d58c3814630b1d80c445643401dd8c5475e3101d68c3c0003480d6841c70a0311bf8144b740a42c3824096e0141590d0076431200006b414227d036920869438400581b465607119905dc6f8313,
0x42820eb09e82d8aa42a5227047c69438424183b062e36718882148fa07d036002c4f804903881d44f217713b85d82ec36f0b98dec0d603d13a81904e60632c28de44f632e124801847e31f1bb80c0b6603f1a280589620401bc8098b6a0341bd8158b6e06b1c3807cb860231be00b4b7003a050000813e01225a809014a01a,
0x46f20262da80d06f60562db81ac70e01f2e1808c6f802d2dc00e814000204f804896a024052806895e34f28e8d544260091058d3441a34a0868cfce3e00300380200123331878de820e3850378c2875630e0518c2c7603111590d007763151d78c4075a30f0000d2035a27a197001027636c09f832048400d123845448a13a,
0x463c2b21a00ec06223bb18a8ebc6203ad1878eac61c0a318580006901ad199033c2e433223d00880003761bd0df42f01760388dcc04407008111ec20e78718f000061c37613d85dc6540aa1890cf08fe0c608400280d800b0858cf40e207500181142ec36f18a0ca82e637b03580f4b0a37908780046860181bb80c0b6603f,
0x46f631108c8c4c1ae172195960406658302381b00160711b985dc65406b1c105e40dc27a19714746aa20b1a688346941071c28df005a38700f8dec0ac3790130ddc0605b801d170c0465b703596d40685b301f82800040a500d12bc69e09f00912d404810f000884c01210d19f9c7c006007004002466630f1bd01bc614787,
0x414834f00a869801c4b400906ac6b809e1a202840685b401306a46a01a51bf068c6ec1af0148de06460a51ad85b806a2a904885c46525b70339c7c0060070040c3c6f41ad199120c6481b11860ec06223ad1878ac86807bb18485ec6360001a405e02ec3760350aa855827213a05c82e82ae1bd0cb86840030228c500ca584,
0x40c8273031961409427c1900ac40e42ad0500aac0f806b1c116e00ae75300780ec0320070040c3c6f41ad19905e40dc1b11860eac61c3af1880ac868078718f000069027b0bb01c06ec37d1c2803835603e0d3805496801204f00083523500d28df83463760d780a436230c1d80c4414630b3dd8c2456434000006b06280a0,
0x46122b21a01e1c63c0001a409ec2ec0701bb0e1801c1af03c06a41381a704d86940b41a302786ac6264ae00d001c01030f1bd06b46641b11860eac61c0001a40dd854c2a80528e0801c1af03c06941581a9040869c1001a302786ac6264ae00d029069e0a10358a9c34e5b602b0de865c2af09f85d46ca31507885cc6f6275,
0x414a38519785cc19e0000bc05d88f63191a981a801648f01d923410e48102f11fc2a247d08401b41fa17218c96101e231401f06a801c1a700a92d00740a000106a46a01a51bf068c6ec1af014829470409f0140aa42342a703896e405a37d1c29c7c0060070040c3c6f41ad19905e40dc06f18506c46183b0188828c6167bb,
0x470e47b18c85e40dc78718f000069027b0bb0e2064027d0250ac40e458407896e00503141a782780040a51c281c00162af0ae828407e2a90790a9c1b206d07101ac2d25b20181d4c01e03b00c86b466457f08c0c3c6f43b0188828c61606f1850eac61c2b21a0000069027b23d0ddc70e12d0d70cc40001ac1530aa055c071,
0x469e09e00106a46a01a51bf068c6ec1af01485140001ad199028407e27c02489d40c827303196146f22770bb09ec70c2790bb911c6fe75300780ec0322b21a006c46183b0188828c6167bb1849e1c63c27f18e0eac61c0001a416cc2ee06d1a1829070e3871bb0ca88f61070bb0e2061e37a0000d204f638601101c070c377,
0x401243019a043c00271f001801c01000919986b466427303189d40c85851bc89ec70c2a706c8aa41e42af0ae8c3c6f45b20180f2063406f18509fc63878718f0ac86800001a40ddc2ee38819c850c2a013d09a04ec2664560b30d4c08831f09b963c07248b03f0e1c03e5c31a386a801c44c0b2069c02a03c1be92d0024314,
0x43844b70b692d428e75300780ec0321ad1990a9c1b22a90790abc2ba30f1bd16c80601771c405ec63678718f1eec6123bc18b0ec86243b01888ac86800001a40ddc0e006d0528e1c3dc1ae19893341620a41c38d0811e3940de95f81c406c00581ac1c227c02491ec20e07103a92602a42790bb89dc2ec32c19a94d0644213,
0x413c0020d48d4034a37e0d18dd835e0290528e1c28a0003a9803c0760190d68cc8b0a37913d8e1814203f2d900c02ee3881590d0036230c1d90c487603110518c2cf763091d58c380003481bb81c00da33101a85e416617508505c421216f04c85cc6f027c19012344324810918dfc3202b10e98e243d837d08706b86624c1,
0x40de30a0000d206ee070197801027a13409d84cc28205d0a1878027e0b722b059889816422786d007837d2238dfc6940901a1023c6a60442c30144afc0e22c780e490632423d8cbc70e01f0bc89282e605e18b0184b8634713e0c809000690d500386fc03115881c86f802d0d38054b7405425b0134b7002825a004862834f,
0x401e03b00c8cb066a534191084c01243019a043c00271f001801c0100091998c3c6f41ad19909cc0c627503216146f227b1c305ec6362b21a006c46183c818d0ef062c3b21890ec06220a31859eec6123ab18700006903771988ddc4fa0b313c82b44ee1170bc0c64afc16923d03840d400b0368cc44f63860bb8e20f0e31e,
0x449203d07492282d617801a8e1c03e17508505cc26c5c31a3926437c48d0b6120c3761aa0070e503523880a00df80621a700a97403865c40e096e80a84b400902780041a91a806946fc1a31bb06bc0521710bc85bc2940a51c291ec42607019785dc7102af0ae828407e2a90790a9c1b25b2018051400056818e892400c753,
0x40003762d98c7009227f18e00004e827213b09e84f8278186003836230c000069035c1ac0d4068834c1aa18d80d42f631b00005c82ec1700b705d02f030b001028c616000050027814830a00581bc61400003801a80d831d00205043c413f0f084f426813b09991944244560b280d800a0390a2050c66c3521288d843d2343,
0x46800001c5171c71a1401590d000003882e28e3003e2b21a0000070e5c21c58a045643400000dfcb7438a0188ac86800001bf16ec7120571590d0000037d2dc0e2005a2b21a000006f85b91c3815856434000016d86f63850130ac86800002da0de46fa2011590d000003782da8de00602b21a00000b64377197827c564340,
0x413e5b72598c3c37e3ad18780009600a51cb00d075a30f0000284b6a3950200eb461e00005092c47281461d68c3c00009f2da92c461c01a1d58c380004ae0528e4c07e3ab18700001425b31c901a875630e000028495e39107f0eac61c0002d992bc13e3900d48ac86800001ca174471e28a1590d0000038b2e30e382362b2,
0x413e3120520ec862400005092d8b7439e02a0ec86240002dd027c73a04d1d90c480004b604f8c4428e3b0188800096a0a51ce00e876031100016e09680a11cd80a076031100016e013e39a0090ec062200025a027c6201241d78c400004b20528e640d63af18800001425b71cc01d075e31000002849663970e00ebc620000,
0x458a3c218c000098c09f18b852077c31700002849845c61d2086877c317000171813e3a30800ef862e000261027c62c16e1de0c580000a126017107441c11de0c580005c404f8e841fe3bc18b000098009f18a808c7763150000284b863a00360eec62a00005092fc73e0c71dd8c5400009f25f970c6282c21db0c500004ba,
0x463c00013b85dc75a1cf3c38c780002750bb8eb039c78718f00004e61771d58734f0e31e00001c02e62771d50730f0e31e00009d42e63a90e59e1c63c00013985cc75021f3c38c7800007013a85c474e2ea3c38c780002730b88e982ea78718f00000e02730b78c683863c818d0000ba009f1d2849479031a000133013e318,
0x40002ad0d58edc5e27bb18480005561ab1db0bc0f763090000aa43563b51119eec61200015486a47682223dd8c240002a90d38c7816678718f00000e027d0bc8ecc0dc78718f00004f61791d90740f0e31e00009e42f23b10bc1e1c63c00013b85e47601023c38c7800027b0bb81c075e1773c38c780002790bb8eb82ec787,
0x46c023f06a892400c75300780ec03230f1bd000069054b1a00d2456434000006a85542ac1540a986ec0a02da8d0868a3090148ac86807bb18480001481af1de8748f763090000abc35e3bc1121eec61200015486bc7762f63dd8c240002af0d68ee85e67bb18480005521ad1dc8744f7630900002903562af1dc0bc8f76309,
0x466a534191084c01243019a043c00271f001801c0100091998c3c6f41ad19916146f227b1c316cc63837719880006901761a18d0065817907489cc0c627503216146f227b1c300f000a039028111c6fe037106952c68027708b89e415a57e01e09f064075300780ec0321ad1990ac41b45b318e0ddc6620001a40d0c0e2349,
0x401e03b00c8c3c6f40001a40d0864435709d0d540703491a9923c07648d04392040bc47f0a891f42101721ae8c5c6ce31401f0dec70a31103c84186a84b41cd96dc7304b11ca06a869c0a0185029470409f1cd0aa42342a703896e470e37d01e81a863a1791d981c469206d01015f807827c1900ac41b475300780ec03232c,
0x407a0112238ca028a0000a18cd8ea600f01d806461e37a1548ed455e3b818a00f835431b0d28df835e3bd0d68cc83523500d18dd834e0150000d2068407005212d42e63210e5050000824400684f40ec247047090c2b613f054916018a55e0b39168244036002890464224900308fc63e03d008911c650145000050c66c753,
0x441604e213825c0043422c080cc70e38b0830d5062606018881e46f237d2e18e80b6e3982598e5c9623942da8d1014030a04f8e680d831d2dc8e1c0d635313b8ea86fa37b24780ec91a08724081788fe15123e842049200608780044260090868cfce3e0030038020012333139818c4ea0642c28de44f63861bb8cc447e31f,
0x40c200019685d80e017805206ac2e43161a9832048400d09f001048a0c00a080a827a06f12384504820d62ad81cc8ae02722683ecaa211e01c0d246a80c32c802502763741c40e306ac0362e20e88b24053260822c71438d190858c6a60441a280b0b8c3a429485604f830c261810441835513c81986460dd28e0114b1e039,
0x44260092180cd021e00138f800c00e0080048ccc61e37a0d68cc84e606313a8190b0a37913d8e186ee3311a18d0035e3bd0d18dd834a37e0d48d400003480bb01c02f00a425a8e086843130300c440f24b31cb92c472810f000843467e71f001801c01000018706ac62a0020508d5070a5b71cc0de86ba0a0185027c6224b7,
0x40003480bb01c02f00a419087c4a442081080d9083e18010682fc20c00a28d83d821235f189818096630f2db0e146f432e03580f464404118d06446f83872610c589743122dc0e6813c30a0508d5021633d002004000633e18b0d4c2ea3650b98c8462803e1578ee055a3b71558ed835431b0d3805421a33f1960cd4a68322,
0x47662791d889dc76017819089ec70c0a519700006901760380d4c6361af03c06a41381a704d86941581a305d86ac6264ae1c9801c01030f1bd06b466437719880006900a51970dbc2e637b03580f46f83871c38e2c6f63851bc8df4b7039b2e18e80b6e3982da8e5414030a04f8c4096a3822c28de44f63861bb8cc4686340,
0x400014319b1d4c01e03b00c8c3c6f40001a40d0834e3821aa882c69a20d1a5084c01210d19f9c7c0060070040024666000187147420c3531aa883469420b131041c12e52a10590981ba213004843467e71f001801c010009199800061c00328e8c8c6801350bc0c648f40220380d4c6863401bb8cc40003480bb0c846ee27d,
0x463a06b01e8e2871a3881c60df070e3871c58dec70a3791be97187485c41d116e07365c31d016dc7305b51ca828061409f188130c0e04c103112d402a249003043c002213004843467e71f001801c010009199829465c07103a89f061827503209cc0c65851bc89dc75a27b1c309e475c17619088fc63e03d008911c650145,
0x462a349064090801a13e002091418014101504f40de24708a09041ac55b039915c04e44d07d954423c0381a48d5018659004a12342163210b194a42b020c1aa882c09c1061a984ec6e835601b16480a648f0860c8c68051c02280086843530220d140583110428c4c15431403b963c07258101991f40fa47f06312000d206c,
0x464634025b81849060ec28e011462e33e124801821e00138f800c00e0081bb8cc40e207513e0c304ea064139818cb0a37913b8eb44f638613c8eb82ec32111f8c7c07a0112238ca028a0000a18cd8ea600f01d806461e37a1548ed455e3b80d50c6c34a37e0d78ef435a3320d48d403463760528cb834e3820000d20684003,
0x40003480d58c506880c8121003427c004122830028202a09e81bc48e1141208358ab607322b809c89a0fb2a8847807000501b8db82763741a502406ac0361a9811068a02c2c30144b240532c780e4b020330360c740d60521bf0e2471438d1c38e2c6f237d2dd0e78b8c3a42e18e80b6a3440500c28986041247843013e311,
0x414a32e0000d206843b60f894884102101b2107c30071f001801c010009199800061c00518d8c8c4181071da898ca5c29f1060d908562390830d4c42213938f800c00e0080048ccc00030e0028c8c64e51d1b70c740da06903580f46f83872dc0e6c14034f25a80f89020770d68cc8b0a3790528cb80e207513d8e182ec321,
0x4a500f928f037084a0a820d841821000a0838ed441a0ef1058444a3a36e19307b4644041190022c63419118b018498c3172610c5898031525d0c4896c31104f0c281423540858cf40080100018d246283440d50c6c34e38208780044260090868cfce3e00300380200123331878de835a3320d78ef43463760d28df8352350,
0x40003221c589e80d81771908e24b7439e1bf80e096e06124183b062e33e0010d506283440500c2835434e04f8e68b723871be80f40d431d0368080afc03c1a10ed84f830c03881d44f23ae13b8eb42ec3210528cb86ee33113a81904e60632c28de44f63860878004e3e003003802061e37a0000d2066401b10784484220d4,
0x400e37719796cc72438a1c697187480a018502946260070099c7c03a09f18b130c082348199000035632d1870c8862c3431a20d8047e0d5000092061c54b19880ec91c0520b90d740d431d0bc8ecc6f63852db8e6014030a0528c4c00e01338f80740001ab196827862c38b13e81b02ec07019701480d431d24784300e2075,
0x40001ab1968c8862c3891a1050806e1761b00ddc4fa3b313d8ec84f23b113b8ec00000700bc8d2426a17818c800068417623d8cb01d217819601c065c17719081b404027b08c09d43ec2730fa89e418227709d95f807858406100f000a27c19000dc41a0390280ac41b41ad00c111c6fe03b00612bc2a654b198892400c753,
0x44f60d82c80250b1e0392c080ccb240530360c740d609313b8ea84ea3a91398ea091e03b246821c2e435d0bc8d240e202223d8cb007600c1bb8cbcb663921bc8df4b6a3951bd8e14b6e3981c38e2cb863a01c50e34b8c3a40500c2814a313003804c13e316261810407a0112238ca028a0003a9801ce3e01d2260164690332,
0x44ea3ac1398eac2ec36001b001469636301d80306ee32f2d98e4871438d2e30e906fc3892dd0e7814030a0528c4c00e01304f8c5898604125b818407a0112238ca028a0000a18cd8ea600738f80746863441a40cc80001ab1968c386443161c480e06ee07609e0ce48b00c509d8dd06a80c31a280b06ac03613e0c304f2066,
0x4abc0a31230cc08b60a909f001028202a09e805c48204222b809c89601c2a780c82763741a9811068e0431a280b06ac0362c780e4b060472c080ccb240530360c8491e10c01d803028a0001a40cc80007521910de06f43861c588f828403c01c89e84fa1771950240b0c05113e0c300d832124183b04f632a13c8eb84ee3ad,
0x468a02c24780ecb1e0392c1811cb020330b90d740d832e0bc8d240e202223d8cb02ee32a1bb8cbcb663921bc8df4b6a3951bd8e14b6e3981c38e2cb863a01c50e34b8c3a40500c2814a313003804c13e316261810447e31f01e804488e3280a28000ea600738f807469033200006ac65a32218b0d0828403913d09f46c008e,
0x44ea3a91398ea091a0870b90d740e202223d8cb06ee32f2d98e486f63852db8e6070e38b2e18e8014030a0528c4c00e01338f80742f237100006ac65a09e18b0e2468427a13e05d865c08e2af028c48c33022d82a427c0040a080a827a01712081082760211ab00d88ae0272258070a9e03222480b8b240531a9811068e043,
0x420c3531918d00ea60070528c4c00e01300483786580fa29a0c884260092180cd021e00138f80740000030d58c38a3a3711b889f46c009f18b130c0820000d58cb46443161c48d0828403913d0cb86e407103a89e475c2771d685d865c000196827862c3891a106ac4f427c1b880e4b1c0660360c744f030c035824c4ee3aa,
0x46283761bc0c486f43861be89ec65c094246821c0d831d0b90d740e202223d8cb00d60952c886882ee37c2c983602f23b213d0cb80703770a18cd86863441c40e30b883a2260822c71438d1bd8e146ee32f190858cb8c3a42db8e60b66392294856014030a1060d5462e11d189858413e31610581388360a720b832c986041,
0x414030a0528c4c00e01338f807413e31025a80f869033200006ac65a31418b01b491c27d0a10c886a60e5107006c21400a108835021235f0838d9ca3c1b00868d2c0120de19603e8a683221098024860334087800400000338f0c3841420c1880c4862e34419581b063a06b01e85cc6f60711b996140ca1771be05e4764000,
0x46be00d1208d1448e04c122815448604b0a08174aa00af226016406c00501c8d802763741ab00d8b240531c50e34b8c3a4261810407600c12480184f632e18981809663971bd8e14b6e3981c38e2cb863a01be0e1cb7039b11f8c7c68603c2bf80806ee32f2d98e4807a3480a28000ea60071a280b0b020331bc8df4b6a395,
0x46fa5b51ca8dec70a5b71cc0e1c7165c31d00df070e5b81cd8c5c68820b08888341de31103c92c472831303012cc72e0a018502946260070099c7c03a09f18812d407c31502294746e21791a48d2066400000186ac61c17603801b46c000d12089b048e04c122815448604b2ae0aa0aa00af1a40cc800024818a08f86aa037,
0x46cc10704b90981ba3221a980f469014319b08fc63e3450160d4c0883470218d0c07827c18609e40cc2771d509d47522731d4123c07648d043963c072583023960406617219595fc04003b00605140002490031d4c00e10d1a580241bc32c07d14d064421300490c066810f0008c7c17c4bf1cf89ec65c37719796cc724379,
0x422220d0778c440f24b11ca0c4c0c04b31cb82806140a5189801c02671f00e827c6204b501f0c5408a51d1b880000061ab18705d80e0353026091866055002304f800844d19c84ec04214101504f402e241021112405c457013912c03854f01900e000a0371af8d5018659004a0e207185c41d113041163211049094150108,
0x4b663921bd8e14b6e3981be0e1cb7039b0500c2814a313003804ce3e01d04f8c4096a03e18a8114a3a371000000c35630e0bb0d7c31848105805e06e634819900006f43761be85d80e235d02412040bc06a18e85c86ba06d1b005e469232c07d14d064421300490c066810f0008dec70a5b71cc0df070e5b81cd8c5c68820b,
0x42ec35f1bf0e24b7439e25b818462e34413d8cb86f83871c38e2c6f638518981806f237d18881e46ee32f2dc0e6cb863a02db8e609663972da8e549623942d98e4814030a04f8c4096a03e18a811441a0ef1058444a3a3710528c4c00e01301d803028a0003a9801ce3e01d1a40cc80000030d58c386a635d0380d4c6ee32f,
0x401210f0009c7c03a00000186ac65c04c1230cc0aa004609f001089a3390a080a827a01712081088ae0272258070a9e03209d8db007036301e8d2028633611f8c7c6940901a9811068e0431a280b068603c2c30144b1e0392c1811cb020332bf80800d831d03580e04f830c03881d49060ec13c8eb84ee3ad13a8eb04e63ab,
0x406e360026091866055002304f800844d19c84ec04214101504f402e241021112405c457013912c03854f01905140003481990000ea43141a308f828403c1a20d4807235f005043c46010d097842c194109064841c0b60002098d4c01410b065042419210702d904814230e1a9843469600906f0cb01f453419110c0668213,
0x412648002400002ec37d1c48e2c2f006b1bb8c3c96402b04f0c2835834f0508e600003142db8d1c14837300689143942430e4850000813b09704fc660145000092400c7530038d2066400038f042c47c14201e00e448013c1230dc467213d11584ec25c247026154015e44c02c85140007530038d2066400038f0c50216142,
0x43ee27313c05c06f258602885d46ca48319205e46920003a90c582ec0a40d681c00da27c1bf8e242e437a1b600f40d034a00a0d1402c44c04c12d86d44b11b484e86da27318d050c2fc16e185920c64803b00605e46923481990000ea417605206b40e027c0b805d02e437918585bc1a217106805d413417302f12380a448c,
0x46140a51a0827c7462a914386ac65c30f05096cc6384131a980000061ac1530dd85542ac2e30e1816c13c19c91381c044c023154c22a5510260d206640000a20c5062c34b0a100e42742471c10ddc71438d1c40e306f83872e30e8cb883a12dc0e680001760bc01ac13e37c0ae164012827618612341a027b09e89e4278275,
0x400030e18a0d0806e31e0278a9c1e81a218d86941584ae1c9829069e0a11cc06bc7761ad1dc86a47681a718f16d81225b510000003543141548d0468a1410ba090001a24702609140aa243025954008c13b04c092400c3481990000ea431411f05080780392260c700e01a618d93087481a91a806946fc1a31bb06bc77a0a0,
0x40187530039c7c00600700400dc63c30f050904c6a60000018c506845511b0006c41e2291068bf842222a105813820c00a084840c274345120003448e04c122815448604b0a081742163602a802bc8980590868d2c0123330878004426009124801847e31f01e804488e3280a280002863363a9801ce3e0030038020690332,
0x472a4b11ca0000ea434513e028476231225d896c13c30a0d60d3c0003141a702901403b0077883003651d14a083c452211115082c09c418041841801410b097042420613a1a2890001a24702609140aa2430258434696009199843c002213004892400c14102e913063823f18f80e000a03d008911c650145000050c66c03b,
0x42de27205006ac76c30c13a8ea44e63a800009f04ec27813d05cc76830b0ba8d942f234900001c02ec1700b705c874c30c13a8e9c4e63a600009f00e027613c09e82e23b318585dc0ee17504d05cc0bc00018a05e02dc1702408c386fa5b51870de00664b000b16000580000d6827c4fa06d1a28ec86402b113e06b402c5b5,
0x46822ab0af0ab42be00018a02803545b51578ee016824718204e86da1430bf06ac76c0a11ca96d06fa2741860de00fa27318d11f010816e1d3120c6481731da05c47662af09f96e07101771b90df01fa27b03289e418227709d9d4c00e71f001801c06e1791a4800062827c03681c0b0a3b71ae029462671f001800000c482,
0x477631b0d7843835a0d20d182ec3520810d3820034a05a25a8e7095c3931a40cc80001aa1540aa855837d0528d6c1c206a18e8dd86b61ad04b01b42460a41850ac440437d1c4027c73434819900000e047a24082805502aa1560ab8b703b918d86a41021a7040068c09e1a502d0a9c0e20a41a796e427e1af1de06b47742a9,
0x427636c01e8d200d637c13e0de46940141a2805813c30a0d60d3c96c36a2588da414a35b1be0e1cb703b901b82bcaa204c12302d055e3b8156857c55615e23d8c642ea365240026407600c0a28000ea600738f800c5523410d58ed800e0372418c902f23491398c682dc3a61a40cc80000700bb05c82e027a18a05081405b5,
0x40000700bb05c82e027a18a05086a43650520c286f614504f8df00d43231bc8df454e0f42da8eec3563b62418c902f234923f87944e631a0b70e9800e03700001c02ec1720b809e86281420500d306a45b91a60d086ae0000d5029454c37a1b28e146f40472db8dccb040431a3007089401709e0ce489804601c00140d831d,
0x407a01101c0d8c47e31f1a500506a60251a380ac68a0161a1806035831b0d58da034e0702610e90b8e38d1c581480d432325b0da835e3bd0d4822834a0891bc8df43460880528e4c97e39f2598e5cb6a3952588e5095e3910500d3088e3282418c902f234924783444e631a0b70e9828a0003a9801ce3e00300380dc690332,
0x43563680d381c09843a42e38e3471605225b0da80d431d1398c680da07d038808835e3bd0d4822834a0891bc8df43460881bb8cbc14a39325f8e7c9663972da8e549623942d98e4895e39123d82e09060ab24783442e21e30b984202ea18923e02102ee0772400264ea600738f800c00e0371a40cc800016f18a028464635f,
0x406e0000b78c50b6834118d86940b42a91a0869c1361a904e12b87261ad06912d473834819900006280a50d106b835435705801c063a37c1c381ac6f85b81cd05e449e09e1850d3876048712685dc0ee48004c82846460000b78c500d80a41a60dd4284352223850c4f606501c0d8cb080c21a5005068601813e0de435831b,
0x455e3b80d58ed84e631a03886e06f0378156857c55615e1548800b683410508c8c49200629a0c888603343a9801c4260090878004e3e0030bb81dc00e03723d82e090009924182ac2e21e30b984202ea18923e021069033200005bc62834c18986a86ae1af0aa068c09e4b01cb029069806d03e8de46fa2a707a11f0108007,
0x46f404725900acb04043000027c0da1ad13e8d1c6820e801e81a048c00d226053c48a0a6121829448207f11f839c4920061a40cc80003153a9050c6461861960cd48ca16800485f00780e8123003448a0a6121829448207f11f839c28435213d81946c00d32c2030899831813e0de413c30a0d60d3c14a35b1be0e1cb703b9,
0x407000501b8ce069401425b0da807600c01e8d2028a0001a2805896236924182ac4e631a0a18c8c62834c3a9807869033200005bc1480700d6891c61e35705484f800845a05185041d655f04711381c03231a0154c22a51c0228c5c67c0021a1000062a34b1ab851028403909d04382782471880c4821830e1a90e14b6e30f,
0x403c34819900002de0a403806b46ae71e1a30d5c6a410d19f8c3c6ae3130468c4411813b1b615340b010f000953c06413d00b912c03803800280dc67034a00a12d86d403b00600f46901450000d1402c4b11b4920c15627318d050c6463141a61d4c03c34819900002de0a403806b46ae71e1a3091c6ca0ae1a18daca9409e,
0x48f808403580e09060ab1bf0e24b7439d04f0c281423952da0df469033200005bc1483790d68d9401a24502a890c096550023091c6ca44d19c890408413d00b953c06444b00e092400c13b1b608fc22654d02c00e000a03719c0d280284b61b500ec01803d1a4051400034500b12c46d248305589cc6341431918c50698753,
0x434a37e0d48d4000016f0520de46d200d122815448604b2a8011889a33912382c848204209e805ce3c3572a780c889601c1a38d044f836d11f844ca9a05809d8db007000501b8ce007a3480a18c8c4920060a2800007600c1ab00bc68a0161a50050ea601e18a0d302f234925b0da89623691398c689843160360c740e21b8,
0x434e3471a397087165b21978e182d637601101c06b847b05c122c31c0000b781b03563651c6971874838b029130c6d00a01db01a863a27318d120c15648f068801c02671f00e80002de06c0d581c06b835c38f807435431b0d68d9434e01525a0c4013c30a1398c6814239503886e0b6837d23e02109060ab0d78ef4346376,
0x46d406a18e89cc634483055923c1a2145000050c6463141a61d4c03c1ac18d86a46a01a51bf068c6ec1ab1b281b40fa47c0420de46d21af1de869c68e34819900002de0a40380d7063a06b02901c404438a1c68ddc65e5c61d216cc7240a0185027c6204c303812d402a47b05c123c1a206d03e91f01083791b480002de0a4,
0x43460bb25a8e7095c3930520c6862834c24002648f60b81a40cc800016f1a38c2813e39a0508e48b723872d90cbc6fa0b01bb00880e035c23d82e090009900005bc14831a001801c35a71e1ab8c4c6b43560178d4c04a3470158d0c0304c21d212fc73e4b31cb92bc7220a0185027c74603719c171c71a34a00a0e2c0a44b6,
0x465e1ad06912d473834819900000e00a523d0ddc6ae31300380dc35435b18a8e040002a81560aa83580a51530df46980e438f001c4f430c3a90c804fa0c22c283f45622021be8e2069033200006b00da27213a09d84f05b818d0c740da12303583840e212d1be84386ec0780d70c6c35618f0d6834835209c0d3826c34a0ac,
0x470e47a1ab8de02a837d0870de821a37603c06b86361ab1a606b41a41a904e069c1361a5056068c1764b51ce12c87324b01cb12b87261791a48d2066400003802946260130030c4ce3e01d000029435634c1a60df070e5b818d09e415a27708b89d43ec2730fa95f81c406c18e8ab434c2ab0d28aa41e42a706c81ac1c25b2,
0x43463760d28df835235025b0c449743122600c549843162630c5c34e01525a0c4013c30a2098d4c0000a405006b06ae01b108844041e10f106855c41625f0000848a2e31a1c000247063150c58c403c83120c5120437247c0db91f828a06a18e961018406d18d09f06e430e08389e475c2771d689d47582731d585d86325b9,
0x466610f0009c7c006007004000013e30e1060840a5010a00286ac62001b10784484220d429403e4a3c0dc21282a0836106084002820e3b510683bc41611128e8db821633d1878310a2e31a002004021a34b109802421e001003804c64c1ed191010464008b18d064462c0610048d0c00632e38f807435431b18a0d3c35e3bd,
0x407000501e8d2068e3411a28ec86ac02f2610c5807600c2238ca006e3381a5005096c3110a28000ea601e1a40cc800009f0d6952862614203689f462e10b0bb0ddc9180931be0e1cb7039a1c40e30b883a11c50e34b8c3a300005e013e3200358c48014109054041c6c842407c8c88082320045930062a4c218b0434696009,
0x420613f19809e8168247046890408413d00b953c06444b00e00f40220381b188fc63e2af1dd0d280284b6188911c6501450001d4c03c4b30f505bc68e34819900002f009f0d69c7835410918985080da27c0bb09e068c3421a18dc84f23ae13b8eb400007013e05dc68238b2e18c5070c03925f0094b1c0441a90d68686050,
0x42e43a613d835c2e20862c1811c8fe0c61bd8e14b6e30f25900ac68c3430bc8d2413c30a0d60d5c14a3130bb8d042de34700001c014071e0d5042462614203689f06842781ad040c27400412387cc28212909f839827a1012a6044c28a0000001d48e3c109188050847e34f18585cc29a1710a605d46c414000216081ae13b,
0x462433c21282a083013020a875c21000a0838d9000620b0bc8d246f83872dc0e686fc3892dd0e7469401425b0c446c00d32660c6007600c0a28000a963311248018ea601e0d60d5c21a34b0048ccc21e00138f800c00e0080d58c4013c30a0528c4c69033200001c014030e1060840a30528295042800a3231a18ea84ec3b4,
0x428434203689e02e213c1bb09f06b632424101442e637b1bb8388b0e13c2c28304afe0ad1be0e1cb7039a1bf0e24b7439d23d8c6400017804f81b42ec2791ad0c909040510b98dec6ee0e22c384f0b0a0c12bf82b44f035a1a18d8447e34f23d8c642ee34113e8c5c0d831d0358c4806e3380a18c8c6420f918a036c62228f,
0x413e1ad38f06a86443110a100e40da17613e8c246fa5b51848de00663441b6160023213a00209e87661410a604fc3aa1791a48aac0f82ad05016e07342a71018aa44085ba1ce8d280284b618880ec01803d008911c6501450001d4c03c1ac1ab89dc2b859004a0e207185c41d082786140a518992341a00000380280354311,
0x42303761ad89e876613d00b912c03834701592cc61e2770ae16d870a59004a0de86522751d392341a03881c617107420381b19d4c03c34a00a12d862209e18506b06ae0a51898d20664000038028061c1aa188850868406d23d01a84f027c0b88d7016824704609ec1b054d02c16483463451d90abc774356017930862c000,
0x414a3131a40cc80000700500c38354322188850868406d18483604f43b42c9014c4ee3aa24780ec2e43a60b88d704fa30913c8d680d637c23d8c642f23491c50e34b8c3a338f800c00e00801c0d8cea601e1a5005096c31104f0c283583570528c4c2de3471a40cc80000700500c38354322188850868406d0bb0c3c1c457f,
0x42b210b072802466671f001801c01034819900000e00a0187083042020f0028c642181761bb92380a437c1c396e07343881c6171074238a1c697187460000bc027c64406b1878e2cb863141c300e497c0252c701106a43461a28ec84f83410bb0c3c6a807a2600c5406e3381a5005096c31104f0c2828a0003a98078358357,
0x445013a002091c4d414109484fc1cc13d080954c4d223e1b08d0861206c18e81ac61e03719c050c64631406d8c406ce41804184180141090ee109c53a3231a186ac62031610385e469234a00a12d8622360069933063009e18500ec018145000092400c75300f06b06ae0a5189843469610f000946432651e0cb14a422452b,
0x46640003a90d2c6aa3571b08c3841e00318a0c58284329006890c2b624708a891427455e05195481c045b067113c19a0001a58d5c49031611f00e448013b18808a020c00a09d001048e1f30848d3c28212909f839827a1012a6044c28a0000868d2c21e001085839401233338f800c00e0080001d4861c20f188050847e309,
0x40e00a0187083041420f18803a007a16812300348c818612282984860a512081fc47e0e712480180007521b08cb4286309006890c33424509d157024255207011640ec44f05b04f06722471c104ec62024106b11306385511b000f40220381b18d0c6c223f18480dc67044719400ec018145000092400c3110d59464326348,
0x462a0450000d2c28814228e147848e0390018c646883161948c4c5223150228c44356002008001463221106a147832c51b0f7946432634a00a12d862235403d130062a356017930862c1431849d4c03c360069933063009e18506b06ae0a51898cb066a00919990c066810f00094d064451d1aa884c01271f001801c010000,
0x40cc17709b963c07248b03f01b063a06b19485e469237e1c496e873a3881c6171074275300f0e1c7165c318a02786144be01286b06ae0a518980000e00a018f8d4c62c34307605d86ee48201c0df070e5b81cd0df87125ba1ce8e207185c41d08e2871a5c61d180002f009f18b01ac6520cd22703802743822a9845462e1b0,
0x48603340878004a683221098024e3e00300380200000700500c38a3851e293891c07234f04a12341a05910ae05c061c27618612000d227503209cc0c65851db89ec3f027d02209e40cc58f01c85e469237c1c396e07343881c6171074216f1a380000e009f18f8d4c70c3140368d107682771d505c86f427b0fc09f4088279,
0x46320770bb0ddc9000480350c740da34418a8cf421400a084841820e0a720d037062c3431c38e2cb8631425f00946a40732ad045863c0f800200400063190bc8d246f83872dc0e6871038c2e20e8471438d2e30e8c69401425b0c4428a0000868d2c2863093a980786c00d32660c6013c30a0d60d5c14a3131960cd4012333,
0x467a03800280dc67014500000ec0183481990000ea434b1aa850807823e12304e86b607609e00108b01210a08724aba19a121003448a13a12087d0aa40e009f82dc28a00012480180007521a58d5428403911f091827444e19e801028218509f82dc27a06f09d82608b61b522786d089a0681a40cc800034b1ab851028403d,
0x46ae0a51898cb066a00919990c066810f00094d06442130049c7c0060070040d20664000038028061c20c2938d6c01a2430ad89142742410fa1578146552070116c19c44f06684e86b624900300e000a03719c00ec01803d18c85140003481990000ea434b1aa8d5c28423e1230cf466013e002090468a14107584f416c44e,
0x441631000d883c6202130049c7c00600700408441e05271ad80000e00a0187083041434f06a147869e21000d94746aa20f0f9082c4c224619e8d500f44c018a88fc63e343028111c65054b198892400c03800280dc67003b00600f463234a00a12d8622356017930862c145000050c61275300f0d801a64cc18c02786141ac,
0x4a963310048ccc00e0080bc8d246fc3892dd0e7471038c2e20e8469401425b0c446a807a2600c546ac02f2610c586c00d32660c6013c30a01d803028a0001248018ea601e0d60d5c14a3131a40cc80000700500c386aa01000283700061b0000001801051e20d0c5c69a34d083813821a34b38f800c00e0080048ccc00030e,
0x40080100018ce864408e190066cabc0a32ae04848b60a922c861027c00418a0e082820eb09e82d82760cd0360c7489c0e00358ca4aa611518b8d348360a70830d28a3e19528d02fc41834f1058c4048c33d11f8c7c68605001c001407a31901b8ce088e3280a18c2465833529a0c88860334109802421e0010868d2ce3e003,
0x426031e0d8908c3b606c18e81ac61e1791a482786140a51898c8c4184260ee042001410f00084342e410b0b8841c44a20b09c146432400800800141885170ab800c14230e1aa801c02671f10e084c3e051a05f904c6a6000038028041a3531848c304f622d13b8ea84ea3a91398ea02e437a13c8d682ee34113e8c5c6240f6,
0x417e5190c9145c2ae34a00a12d862235403d130062a356017930862c09e185051400075300f06b06ae0a5189800c14230e1aa904c6a6000038028041a317051111c6fe0360028d0866e03b0060d206640003a90d2c61e03c01c0c406321430be00006963570a2002407a30f1c5970c6283861a212f804a1ac1ab8c54238418,
0x44681070ed10883621410150c7c22c457013956c0e610f0009c7c1640001aa8d5c28803900484202842471a90c240a034218f952c1aa44719408f867a143121091c22c457013956c0e603818800f461e3531848c783624230ed8420014107112802002010d0b9042c2e210f000801c02671f10e084c3e020b09c001418851a,
0x427e1e109e84d02761330bc8d246f83872dc0e686fc3892dd0e7428a0000a1817061c35511f8354a940502238dfcea601e1bb8cbcb6639004f0c2895c0180d60d5c14a3130b78d1c00007005000e407834322b8c6000813b06704fc30813d03b1168146458090957c11c55d0cd8c8c418321105109847042411b043001410b,
0x470e38b2e18c5097c0251a90c2421e00138f82c848c33d11f835428605c2a5014088e37f0bc8d246a807a2600c5461c35501e8c3c69401425b0c446ac02f2610c5813c30a0a28000ea601e0d60d5c14a3130848bf041a31700001c01400390048d0c64e3a60b985342e214c0bb8d044fa03c2bf8c9c62831c0a0001089a339,
0x41424131a9800061e00838f0c3c13c24619e952c15c1431ac08fc63e3431939d4c03c34a00a12d862235403d130062a356017930862c09e18506b06ae0a51898c386aa00003802800720091848c740d63120368d1064220a18a847084823520c020c20c00a085876483629708684c462c3432118a6c63c26b2ad0a9c8ae318,
0x46940143a980783583572610c5896c31104f0c2814a3131a40cc80000700500c240a034218f952c1aa23e19e891c16471e187911c6501431918c507000091848d280284b61888d500f44c018a8d5805e4c218b02786141450001d4c03c1ac1ab829462630e1aa80000e00a001c8c4818851718d0010020213004801c026003,
0x4b8c3a42c980d8b0002c26181c06883481ab8c644f83200d30c6c28605c158836835a0182238dfc0783101a10d8c35e3bd0d18dd834a37e0d48d4014a3132d98e486f237d2da8e5435605f2578e441403090a2800069033200001c007030f3a90d2c62205c0a10c6488e37f01e0c4068433701c8c4861c3550a280006ac02f,
0x43523500528c4c9663971bd8e14b6e3980d5817c95e3910500c2449200611f8c7c6860a22238ca028a0000a08174898059121812c48a0552a802bc69033200001c061e7520a100f006e13a189001027e0a90a083ac27a06f09d82608b42ac2270a9889a0681a40cc80001441a50d5828403d18802540d431d1c50e340da033,
0x47303871c5970c7401ab02f92bc7220a018480000e030f3a90d586841ac18a06f00d431d1c40e300da0472e20e88b040432c8830c98206213e0c8034c31b15884f835a02b1a306cca9c08d1890c3420e08320c847001030f087800462804c38f82c86aa0c512300348b2076225005c48234509e0ce435e3bd0d18dd834a37e,
0x465e5b31c90de46fa5b51ca8dec70a5b71cc0e1c7165c31d002806120000380c3c6ac38b0368c5407648e02985c86de06c18e85dc64c06b04a89ec0f659301b15fc11e27c1900ac451238a1c6971874837c1c3930c0e05b81a886986361af1de868c6ec1a51bf06a46a00a51898ddc65e5b31c90de46fa5b51ca8dec70a5b7,
0x40e00381879d486ac3151b905d86482770fd09f412027909e05cc07659204a961837448201c12380a406a18e81b462a38a1c68df87125c61d216e873c4c301792dc0281791a482806120000380c3c6943560d68c5806c59202989f07682771d5123c07617219589e40cc27b03d85dc17258f01c95fc04047b0b505e4692377,
0x4afc34318882e48f61b60bb0ddc0d431d03680802f23491bb8cbcb663921be0e1cb703511c40e30b883a2260818871438d2e30e909860700d30c6c3523500d28df83463760d78ef414a3130d5817c95e3910500c2400007018786b0afe31018800f000a14302e00dc1444471bf8d086281ad18b00ec0181450000d2c622000,
0x407030f18a0c40afc3110d680606843142578e44b663920500c2400007001c0c3cea431218900000e00381879d4868431418780246b071f0e2050862800001c0c3c0e07521a10c4819c13a189116824403600280f402244719400ec0181450000d5862a00003800e061e7521a1050862832013e80f05620da00016c8ea41ac,
0x462a1ab1890ed04ee3aa13c81982e432b2c780e40d831d0358ddc71438d1c40e30b8c3a42e20e886f838726181c09820622dc0d4434c31b13d83902ee06d0d680784fa16f38f001cea43120d5817c2f23490d78ef43463760d28df83523500528c4c95e3911bc8df4b6a3951bd8e14b6e3981c38e2cb863a00500c24000070,
0x44920063a9801ce3e003003802061e3140b78d1c69033200001c00701ac0368c5867213d03b04ec6e84580628d5806c35406196480a659004a0d1405827c1900ac45005ba1c50df842e48f01d923410e48209b00ec01814500011300b23481990000ea41ac036960069414201e00dc71238b0b98c546a8003197000014230e,
0x4986070260818834c31b0d58c4848a055121812c28205d18a0c78aa00af226016406c00501e804488e3280a18cd869636311f8c7c2e20861a18c448fe0c62c080cc8fa07d2bf808035e3bd0d18dd834a37e0d48d4014a3131bb8cbcb663921bc8df4b6a3951bd8e14b6e3980500c2421a34b0048ccc21e00101d803028a000,
0x46921af1de868c6ec1a51bf06a46a00a5189828061203b00605140007530039c7c0060070040c3c62806a18e81b462c34819900000e00380d60d0862a00d1208d1448e08e09d8dd0abc1671ab00d8b24053247843064634028e01140043421a280b06260aa18882144f83410bb0e982e63151c50e3471038c2e30e90b883a2,
0x463033a0010d0821a34b0048ccc21e00138f800c00e0080000c386463101890c8462a31719c84ec19c13d03b11682444580628d5806c35406189f068259204a96403781761bb8e2871a3881c60df070e5c61d217107445b81cd930c0e04c103112d402a1a618d86ac62431418f11300b203600280f4022447194050c66c179,
0x48b61b51ab00d86443212c902546f237d2da8e546f63852db8e601403090868d2c012333087800428a0003a9801ce3e00300380200d431d09d826027a06f22681a069033200001c061c06c1a180f44fa27a0bb8e2c61c03e0d50d3896839b2dc8e1c6fa0482408c382f23490528c4c1403090b78d1c0000700358d0c2e0314,
0x40c031103c8c7c17c322020800c65c1aa18d869c0e01af1de868c6ec1a51bf06a46a00a518992c47284b31cb92fc73e0a0184843469671f001801c01000919980000e030e0d6130c63034028e011400434218a0c606260aa0b882188fe0e32c1010c6220851a3083c8fa0fc2258778b0002c09f00106883480a18910282185,
0x471a5c61d2130c63013d03784ec13044d03409ec23027c19000f000a57e1888ac41b4037051111c6fe34218a81a863a06d18b06bc77a1a31bb06946fc1a91a802946265b31c912cc72e37b1c296dc7300a018480ec0181450001d4c00e71f001801c01030f18a05bc68e34819900000e00380d60c646cc10919e041c676313,
0x46fc3892dd0e7896e0141a58d8cea600738f800c00e0081878c506860182578e441403090d60c642de3471a40cc800007001c0e2c0d630e0300c484801aa18d85080081a703104fc3bc4c01d1112841e5c51c60d1c086389049960c1c61410c292341a047e043116c36a1701d30d5806c17301d85dc61c59204a92380a438a,
0x46923791be96d472a37b1c296dc7303871c5970c7402af1dd0d1c0564b31cb91300b21ab1890c5063c03600280ec01803d1a4051400034500b12c472814319b1d4c00e71f001801c01030f18a0d0c0304af1c882806121ac18c8d2066400003800e062638b18a8e982ee3410b980ec4fa0900b8863491c0522c306e8904038,
0x415e03600280ec01803d1a4051400034500b12c472814319b1d4c00e71f001801c01030f18a0d0c0304af1c882806121ac18c8d2066400003800e062631619c84ec6e813d00b8d5806c44b0d989f0768592029953811a2771d5123c07624605a05c865627b06b85dc154279033160c08e47f063163c07206c18e81ac61c179,
0x434627513b09cc4e8279033123c57459315d960c08e581019963c0721791a48de46fa5b51ca8dec70a5b71cc0e1c7165c31d002806120000380e286ae3230368c5411a54f0d9891801a44a00b890468a13c19c84ec6e835601793087485c71c68e2c62a2490030d1c0564b31cb88fc63e14102e91300b224302589140aa550,
0x42ce356017930874838b1c7092400c23f18f8df87125ba1cf12dc02834b1b185040ba44c02c890c09624502a954015e03600280ec01803d1a4051400034500b12c472814319b1d4c00e71f001801c01030f18a0d0c0304af1c882806121ac18c85bc68e34819900000e00382e30c3075417219589d861817712a89ec4f227d,
0x427637401d803007a3480a2800068a0162588e502863363a9801ce3e003003802061e3141a1806095e3910500c243583191a40cc800007001c0d5c2e63151d305dc68217304389f41201710c692301265860dd120807006a18e81b462a3881c617107444c103d0c8811c355062891801a45903b090468a13c19c84ec6e855e,
0x463431718884646401a213d0ed04fa0c32c802504ee3aa246821c62831e1898c58b020331bc8df4b6a39513c8198b1e0391c38e2cb863a00360c740d630e1c50e34b8c30c1910238abc167123003449200611f8c7c48a055121812caa00af1208d1428205d1c40e30b883a226081e86aa0c522c81d8278339226016406c005,
0x464233e18b03b00043252410e1062208518f84dc4f8341087800469636318a0c7806c00501d803007a3480a2800068a0162588e502863363a9801ce3e003003802061e3141a1806095e3910d60c6462631624581f870e38b2e18e808fa07d1bc8df4b6a3950500c240d831d0358c3871438d2e30c3069033200001c0070177,
0x407617219585dc634279033160406658f01c81b063a06b1870e2871a5c61860c4c62c31418f00d800a03d1a4050c66c34500b0d0c0301ac18c851400003b0061d4c00e10f000843469671f00180246660070040c3c6281791a492bc7224b11ca0de46fa5b51ca8dec70a5b71cc0e1c7165c31d0028061234819900000e0038,
0x49663972db8e6014030901c0c844ee3aa00001c04f017313e0c3866024711688fc22654d02c090468a03d1a40514000143117050429a1791a484ec04244901700e06423451d882806127530039c7c1c834819900000e017313e09ec27e30c1a0147008a0021a10c4423232206c09e876827d01b16480a635718a89dc75448f,
0x44f830e24780ec54e0f415686a00703212bf80806ee32f2d98e48b020331bc8df4b6a3952c1811c6f63852db8e604f20662c780e470e38b2e18e801403091a40cc800007003685cc61832015884f835a02b1a3007089401709e001027e30c09d808489202e0a0853428622e1a28ec428a0003a9801ce3e0e413d0ed02f2349,
0x46ae3520010c9421a33f087800462208c18f845862608d1878278e3e0b21a5048048c33022702dc27c00418a0d7c55607c120810827a01709d808428202a01e80442863752dc0e20a9e0322258070a9a05822480b88ae0272ad81cc88e1432a582b847e31f1be03f428a0001a3810c68a02c1a9811068603c2c20308ea616f,
0x410a31f09b8c4c15430f05c89f068227b1d79c7c0da1761d305cc618171043160c08e47f063160406647d03e963c07248b03f15fc04047b0b50ddc65e5b31c90a9c1e83791be96d472a37b1c296dc7302ad0d40e1c7165c31d002806120381908d2066416f1a380000e006d18a00bc3583862610e90b8e38d1c5814cb26036,
0x427813f0d68c3005e1ac1c313087485c71c68e2c6543571a90c8c68034a090147008a246198113816e00219284f80082ab03e0c506be24102104f402e13b01085040545b81c400f469054f019112c038449017115c04e23f18f8df01fa145000050c66c3470218d140583530220d0c078584061043467e753003843c002311,
0x46a4311046043469630f1878c4c6b254d02c00246e03530128d1c05634500b0d0c0300a518992bc7224b11ca12cc72e4bf1cf828061206a18e81b462827c1a0843c00203b00609186602410940d2824044e05b8c5063803d0ea090c09655002300e064244d19c851400023f0731d4c00e71f0368d2066400003805dc28413a,
0x461e31604a8e2871a59301b17187483571a9130c63010d19f828061206a18e81b462827c1a0843c002246198090425034a090113816e31418e00f43a8243025954008c038190913467214500008fc1cc7530039c7c0da1ad1860d2066400003805dc28413a09e04fc6203121870c5471a5c61d20e2c12a4c3017964c06c357,
0x46fa5b51ca828061206a18e81b462827c1a0890c09655002300e064244d19c85140007530039c7c0da34819900000e01770a104e827813f18d010c68c0322c1838ca9c08d23f02a86f63852db8e6014030901c0c840d431d0368c504f834100001c02ee2471898c6407834205715fc62054a04f00e064200003809f448e1ac,
0x477a1a31bb06946fc1a91a802946264bf1cf8de46fa5b51ca8dec70a5b71cc0e1c7165c31d0028061203819081a863a06d18a09ec75e27c1a085140002490031d4c00e71f0368d2066400003805dc28413a09e0c3005834402c16041f854c04611f010a31018a8c4c63230f18b06b461824619800f43a824109408fc1cc379,
0x464244a00b8d2066400003805dc28413d1238c5405834402c16041f854c04611f010a31018b8c8021648c0498e20718322195171074438a1c693040c45c61d206986364c318c06ac62430f18b0c4c6321ad012891801a31418e0d4804e03d17e89042e823f094915805414000204fc63424502a890c09655002311346721af,
0x470e5c41d116e07364c103112d402a1a618d86ac2aa3221950e2871a5c61d2130c63030f18b06bc77a1a31bb06946fc1a91a802946263791be96d472a3871c5970c74027b1d788fc2027530039c7c0da03d03411300de1ad01592cc72e31305511fc1c637b1c296dc7300a018481a863a06d18a160808627c1a08d18038038,
0x400045903b08fc20275300380f40d044c03786b40564b31cb8c4c15447f0718dec70a5b71cc028061206a18e81b462858202189f068234600e00e064244a00b842c45610d17f9c7c0da24718a8d2066400003805dc28413d1870c6805834402c16041f854c04611f010a31018b8c8021631403b92301264800240e2071837c,
0x410a037062800c67431018b8d501863200858c500ee5900de12301264800240e2071837c1c397107445b81cd93040c44b500a86986361ab0aa8c8865438a1c69718748343028130c63054b19880246661af1de868c6ec1a51bf06a46a00a51898de46fa5b51ca8e1c7165c31d009ec75e007009843c002249003111c650145,
0x46f838720b03dcb703510040c3c61c31a18982a88fe0e32c1010c35a02b1a300708940170528c4c9663971bd8e14b6e3980500c240703210350c740da31413e0d0421e00138f81b40000700bb850827a31509b922c56e31e07c16380885260780d4868c2101b2083417e345016041801451b07b16041f810919e001002047c,
0x461206a18e81b462858001609f068234401700e064244801084e861813d18a8d2066400003805dc28431218d002820e0cb08584b821210308688b082c0f71238c5801030f13e0d0421e00138f81b435a0162588e501403091a200b8070321224008427430c09e8c540000700bb850862430f18681dc62a30d240012020e0cb,
0x462e3200858c500ee48c04992000903881c60df070e5c41d116e07364c103112d402a1a618d86ac2aa3221950e2871a5c61d2130c63030f18686bc77a1a31bb06946fc1a91a8029462637b1c296dc7303871c5970c74027b1d786b402c4b11ca08fc3907530039c7c0da03d034113013031104291f41f83791be96d472a0a0,
0x419641404116e073610600512d402a10b097042420610d116069863624718c86ac0c031218d0c4410a47d07e16000581ad00b0d1005c44801084e861813d18a86bc77a1a31bb06946fc1a91a802946264b11ca12cc72e3791be96d472a0a018480e064206a18e81b462827c1a0801c02610f0009c7c0da00003805dc28430d,
0x408c55102611343be2460068c54646245053090c14a24103f88fc1ce2490031d4c00e71f0e20d2066400001c850c61a0462a8813089a1df123003462a32312282984860a512081fc47e0e70a10c344920063a9801ce3e06d01c0c8469033200001c02ee30c08e0c500ee00800812000900030b0801428237c1c39060106417,
0x435431b09d0ce434e06209e805c9803a22258070b8a38c1a3810c7120932c1838c91a0d023f02182e03a61ab00d82e603b2c9025491c0521c50e34b8c3a42618c6061e3160d78ef43463760d28df83523500528c4c6f63852db8e601403090350c740da3140bb8c3028630d01c0c842de34700001c028824722689f4358315,
0x40d044c02308fc2b455102616dc7305c31d0028061214318680e06421450001d4c00e71f001801c06e34819900000e03141238c5c6be3530128d1c05634500b12c47284b31cb92fc73e0a0184850c61a7530039c7c00600701b88fc2b403d034113008c0381908d206640000380c50aa01ad18b0238abc0a319185548b60ce,
0x41403090bb8c3028630d01c0c84e3e00300380dc48e317213825c00a0db20c020c00007018a06b04f41071870c646be3531028d1c27c2b01900d147625b71cc170c7400a0184850c61a0381909d4c00e71f001801c06e23f0ad06b462c0000380c5007855013e0c546be3531028d1c27c2b01900d1476227d18a86b462c03d,
0x46f63852db8e601403090350c740da3140bb8c3028630d01c0c8421e00138f800c00e0371238c5c2de3471a40cc800007018a00f0aa031e05a06ac0be2af07992bc7225b31c90280612177186050c61a0381909c7c00600701b891c62e0000380c504f430f18d0a2055c0b4191837435632e2e30e900040102618c60012333,
0x4ea600738f800c00e037121812c48a05500000e46282460a000f0aa230e18a8dc421400a09e805c21233c22580706260600018cb868e0430d502d0b060e315784fc8fc0862dc0d582e03a60b980ec91c0521c50e34b8c3a40838c649863180868cfc61e31a13d8194b080c213e0c5435a316120835847e15a0bc8d24966397,
0x46fa03d13e830835831013c82b4b0a0652bf01ec4f431a00182842f23492578e446f63852db8e601403090350c740da3140bb8c306903322098d4c00007018a0c3c62c00a083820c21612e084840c8320db09d0d14008010120003400636011f8c7c6860502a58cc421a33f0048ccc21e001124801888e3280a18c3428a000,
0x46301a618d85e46921af1de868c6ec1a51bf06a46a00a518981a863a06d18a05dc6181ab189028061231418700000e030e0d60c5462a14102e954063c44c18e00f402223f18f8d0c0a054b1988c3c62c24718b911c65024900305140007530039c7c00600701b850c61a03819080000e03141870d78b723871a180602e630e,
0x408413d00b84ec042457013953c06444b00e112405c3530128d1c05634500b06b062a03d00888fc63e343028152c662447194092400c1450001d4c00e71f001801c0104b11ca12cc72e4bf1cf828061214318680e064234819900000e02461870c586ee3881c60df070e38a1c697107445b81cd97187484c103112d402a4c3,
0x495e3910500c240d431d0368c502ee30c00001c048c31819804f8008141015090408413d00b84ec042457013953c06444b00e112405c03d008911c28623f18f85140003530128d1c05634500b0d0c03075300f12bc7224b11ca12cc72e4bf1cf828061214318680e064234819900000e02460d68c5c66013e0020504054241,
0x473e4b31cb92c47284af1c882806121791a485bc68e0000380c4062234205715fc62054a04f0c3862a5b31c902806120381909d4c00e71f059091863000003806b06263771c50e3471038c2e30e90b883a226181c09820621be0e1c34c31b2dc0d4435a3170d5817c61c3160bc8d2435e3bd0d18dd834a37e0d48d4014a313,
0x412a48e0290e2871a5c61d2130c05e3571a90d2824044e05b84f800844d19c843467e1410150c4c11a13d00b8c4411813b0108c3c13c457013953c06444b00e15340b0449017152c15c3530128d1c05634500b0d0c0301ac1898514000753003843c00271f0590918630314187050c61a17718601a863a06d18a00e06424bf,
0x48603340878004a6832210980240e03101a40cc80001ad38f0c3861a30b0bb85482ea10a0b984d82f218c0b884249321be24685b09061bb24082c072838f1c40e306fc3891be0e1cba03a52e20e84b7439d2dc0e682de3471a40cc80e03100000cb413e30c08385d86580001870d088f630919685c074c27d01b05cc076592,
0x42d84830dd92041603881c60df871237c1c397107425ba1ce96e073409e18502846120a51ce12d01a416f1a38d20664070188000035a17618600888f632c1bb8cbc6860182d98e4895e3910380c400001ad0bb028461202223d8c246ee32f1a18060b663922578e4414030a04f8c306583350048ccc14a39c25a034800e013,
0x470a5b718680006f630c19796cc6180001bb8c387300a01858000b6e30d1c902806160002d98c306ae1ad18482946140000500c2c6361a904e069c1361a5056068c1761af09686ac6984ae1c986b4612070188000014a30a1878c3861a0090a59c7c0da17618601c06200000d68c2461617508505cc26c1790c605c421248d,
0x462200918485d861e000185052c0e03100bb0c3c00000918480f862a3120d50d3861e35125a0e6cb723871a10cb06fa35d0500c2c14a30a0d68c248f430d0380c406f630c1bb8c380001761878c3c61c10738f81b48f430d00000202ee31101101c062037718700008f430d]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 5 1) (rowVec 5 3) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 6 16) (rowVec 6 17) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [2, 3], Gate.mk GateOp.and [1, 6], Gate.mk GateOp.or [1, 6], Gate.mk GateOp.and [5, 8], Gate.mk GateOp.or [4, 9], Gate.mk GateOp.and [0, 10], Gate.mk GateOp.or [7, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_76621__k7

theorem PEqualNP.Outside.V_meta_76621__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835209785330880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835209785330880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_76621__k7.upper, PEqualNP.Outside.V_meta_76621__k7.lower_0⟩
