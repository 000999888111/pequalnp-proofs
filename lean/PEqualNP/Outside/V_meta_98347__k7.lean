import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98347__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (339952666211626303734798132888488378368 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18196794294390489088 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4236771328 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (64648 : ℕ).testBit (tableIndex x)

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
0x40000000000000000000000017c122000000000000000000000001d0000048000000008f073839800008e0468394060000000000000000000002301c808b00000000000000000228000000000000000000007183881c20e0000000000008906f8000000000000022000005e06f006804a05d0060064002003002801000e002,
0x41e200000003c00000660000194000000000000000000000000000000000000000000000032000000000000000000000930000000000000000000012400000000000000ef01300c81dc0ed00003b00000eb0000048000000000000000000000000c40000ea074818c0c4061030000000000000000000000000000000000000,
0x400001c07f03f4000000000000000001b000000000009a00000000000000340000000000000026400000007e002813003601a80d00ce000000000000000000000000000fb00003e812e000000000012c00000003e40000f800003dc1ec00007a80cc04e0000000000000000000000000000007a02541280f30790000000000,
0x4000102000000000000000000000000000000000000101000000006e000000000020000000000001400000000000000000000000000002804f827800000000000000000000000000000000000000000000000001a40000000000000000000000000013a0000000000000000000000000009c000000013600000000001fe000,
0x400006b0000000000000000000000000000000000000000000000000000000000000010d0350000000000086042c00000000000000000a200000000000000000428000109084041c000000000000020c000000000000000000004140000a10820000000000000000000000000000e000000000000000001030000000026000,
0x4000000000000000011800000000000000000000000000000000000011701c81b4000116000029c0000000000298000000000000000000000001b00000a5000000000011508a000022611208884400000000000000000000000000000000000000000000a400000000000000000000000000051800021e0000870000000000,
0x400001400000000000000000000000000000000000000000000000000a900002a023e11e00000000000000000000000000000000023a00000000ec0740000000000000000000000000000008e000023600008d0000000000000000000000000001bc00006e0000000000000000000000000000000000000000000000232000,
0x4000000000000000000000000a40000000000490000000000000000000000000000000000000000000070000000000000000000000000000560000000000000000000000000002ac0000000000000246000000000000000d0000000244121000000000000f0000000000000000048000000000e800000000000000000000aa,
0x4000000000000000000000004c015c000000000000001000484bc000000000000007c0000000000000000000000000000000002b425c00009684b025612a094800000003d0000000000000000000000012800a8000000000000049c0000000000000000000000000000000000000000780000000000000000093000024a000,
0x400000000004d000000000002e417000003a000000000000004cc00000000001cc00000003902dc00000005b0000000000000000000000000000000000b500000000000710000000000000000000000000005a00000000000000000000000059800000000000002c8000000000000000000005884c800013100000001600af,
0x417813d09e00000ec01e00004ec0000000210058000000000000000000000001d40820000000000000011020000017613a00004e417400000000000001380000000000000000000026e000000000000000000000000000000000000000000000000000000000004d800000000004d407e00000000000000000000000000000,
0x400004502200000000000000000000000000000028600000000000000c0000050817e00000000000000000a080000000000000000000000021807c00000000000000000000000000000000000000000000000000002800770000000000000000000000013f05f0000000000000000000000000002f400000000004f8000000,
0x400000000000000f604900000000001480000000188000000000001c0220000000000000015012008e000000000000000000000840f40c3000000000001702300000400790a380000000000000000000000000000000000000000000000000a305140f000000003080000000000000000000000000000000000005100000c1,
0x4000000000000009804b0a7000000014d000000000002c00c000000000000000000000000000000298000000032400000000001f40f8000000000000014b0640000000000000000000000002500ac18e0000000000000000000000000000000000000000000000000294149063000000000000000000000000000314000000,
0x400000000000000000000670000000000000054c000000000000019a0000000000000000000000000015200000000000000a88000000000000033000000000001540fe00000001500a60cb00000000a40ca00000000a202d028013c09c1500000000000000000000000000003f000000014f000000000004d0000000000000,
0x40000240b385980000000b2816c2c8083041035c1ac1630000000000000000000000016206a85841a816006982042be0d204005780b415d004000000015c02c834405c15b00000000b015a0ac856000000002b808c00c0d000000000ac1570000558000000000055400000000000002a800000000000000cf0000000000000,
0x4000085000000000000000000000000000000000000000000000000000000000000000000ba85d00000000b985c800017106d8170000000000000000000000000001b4084017802c000000000000000000000000001b20d80b805bc2dc000000000000000000000002da16c0b580002d416900005a00000000000000000000,
0x821c1ba0000000000000000000000000000000000000000000000000000000000000000008606e00000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42ec00009a80d4266170098836825e05b1c300580d800303481240ce00d22f048c8aa1210fe0170272059100857426e0070ff857058807e167833027602d1018340bbe057035811457e02c25f013497604e12d002000c0552bd016097a04f14600fc070056260815096a051259814097205325b81480005ad0fb07e03f4175,
0x40a04b902992dc0a40002d687d82ea00009980d02620da097816c70c016036000c0d207a033803426a16c22b04888aa1200fd05d427205909b801c58807e163832c27602d2ef815c0d604515f80b097c04d25d81384b40080030154af405825e813c51803f01c015898205425a814496605025c814c96e05200016b43ec1f8,
0x40b257a02c00e00ac4b702912e40a64b302812d40a24c102a0000b5a17600004c406612f02d8e1802c06c001819c05606901484d42d61330b4919c24c45208f87e02ec13902c84dc00e2c30650b5819c13b016977c0ae06b0228afc0584be02692ec09c25a00400180aa57a02c12f409e28c01f80e00ac4c102a12d40a24b3,
0x42f200025f05e82b65ad0bb0000bbe1790ac96b42ec0000e785e02b05ad0bb000020e1770ab96b42ec00001c85d402c38703301b000612e000019c0f806901004d42d41330b404c42ce46309291401521f60ba84ec05a5df02b81ac08a2d20668b041922bf01612f809a4bb02709680104bd02784dc00e00602a8a3007e139,
0x42f4000169061c2a44be0bd00005a218606612f82f400016786142a24be0bd00005961840a812f82f4000164860c1964be0bd000058e18203f12f82f400016206041944be0bd000058618006492f82f400016085fc0584be0bd000057e17e068177c2f200010185f405a5df0bc800027617c0ad177c2f200003585ec2ac5df,
0x400a12f068834c19e08006683447fe10e1f604241a600500009704d457a00309bc32618d00c0664224197088865422019308780003344080c6000820a0e8081818820206107f81801fa05f08385dc00025a1aa85e82aa4be0bd00005b818b0aa12f82f400016d06282a64be0bd00005b018906712f82f400016b062019a4be,
0x432419413086400080cf04703341060cb0170cd00e6008000801416400305803441a83f20348fc42140d300280004c426c2bd0018324194130865c31e004066839819602e19a01cc01000100184d000a0af068858019e0d2201828c7dc0a1069801400025e13615e800c2730c9065431c07219980bc01000106500100060b8,
0x40060b7004836466e0e700000184de196002033c32400100180f801208319d817800000613986500080cd0c8800400613200480b86680e500009b000c1921fe801019618f00203441160cf06c83341060cb0170cb816800800080140e20030580fe80d43f108586600301970c7834c00a19b01100004c426613509b0af4006,
0x401000106686440060b800282c81a20d41ff82887e40690cb00603321930ca863832618d00380201a60050cd808800025a12e09784c426a13615e84e626f0c7803c01016119181741a0004067864819a191065863c00a0710cb81a47f810d1fd01a87e610c00380201a600500009684d426c2bd09cc4de1920ca0664326001,
0x4060105077040c04a1010188d6402a3570200d6817603600300d40ea1070bb80e42ea0001470a40074293130108832400100180f800a0ae004803c67605e1930220646019003802000025a12f09cc19a191000800c07c005056802401e33b0480c9010e323012001c01000012d09704e60cb0c6801019e08e06580b8668073,
0x42ee0390ba8b4830e2d60c40afc2fc2d10c30b3c30a2c70c10b0c3002c10bf80000d220109b89688cc195005872c2c81c70b1873c2f05ad0bb00000741c40e4073020619400104141ec10303204041220ff00883f406036d0600d9403c35d05e0d6402a357020041c2ee0001470a4052829c15209cc06e19300103fc0220fd,
0x42320fd07890c028236805f00d000c0370c983343220cb0c68a800764620640e6c06c26f0c789c80242a50938e7829828f00e1144040291007114c052295055115c0f429d014117c09225d0338e240f225f00d0e2c08e26304d8e3c09026b0138e5c05426d04f8e6418e0d300295ec00e03b0080d542f428d009913c03e107,
0x455003a08100d41f80fe0e20718398196053872801643903b872410237004b073c2f05ad0bb000055003a01a871038c1cc080864c00410507d04041220ff00883f40603710a20d7417835900a8d5c0801070bb800051c29014a0aa04ee10201b863c0080d1043033c10a0fe001040c3281cd08d872423410104984141e61c5,
0x459e18516d06280d617b15f85f858e182161860058217f00011a870c1380c782582000021b881dc20a02321c02a03981960e380e838a03907f80c81fa02621a01106d804301a001806e18f08385dcb5a17601c85d400028e1480a5055027701d0a94204193005872c2cc1c90b284100041010c9873c2f05ad0bb041c2ee000,
0x439205a0e282086e00f91b2019020419315200508cc19501d80406aa17a13b040c4b600915482b053a02814a82a852200e147807051a01309b000040000a227807c8a202022980a48ae07a22f812474414e09782607120790988264716047099826871e04809a827472e02a034000c0da01603381300721752d685d827617c,
0x407410201a866000c03705f80d417236804a0d540c40390ba800051a03a150040c32e17209c0028b5a17600001b440018f02e08041b01ff06b84e031e1f7054914404006800181b402c1f909487ec2541fd095819c0982030be977c2f22c10bf81ac2f62bf0bf0b683140002350e1832607701a00188700a801b8078398194,
0x454a10215084005260fe01d85d05180fb1c6851c73614b1cf85345520ac100063c0d800303481e070c1930338130b5a1760e785e020e17701c85d45b418a03585ec57e17e16b06205a4187162060400046a09c86580461cc0cb04100041c708a071422610103083fc0c00fd02f907027035405c96b42ec1070bb800055028d,
0x4af600713b82804b409709b00002721961d2853c74607d036000c0d207809a80d426603409880cc25e0661c3064c0ce04c09d85f05b818b16d06280d617b15f85f800046a0c7808c39800b08200081fa0ec0e284543960a70e4847838e11d08083d01fe0f21ad84ec84613c21c85146da0c01b482fc06c00601a8660206197,
0x4588181000080426e06712d80dc2081cc07e864c2581fe0b889dc14013600004d406a13301a04c406612f02d8e8c0fa38600b11a831e13b0be07dc3162da0c50afc2fc00009c01b4318128235063c0001f70c580101a205d067837419a019065809064403d001000400a1372040630336022069801400e13613c8414012173,
0x40422c30c00b1030200010084dc0ce25b01b84103980ff0cb80040120b100282b800603d194038064c088191806400025b00309844bc0cd0cb02b400800112e819c0120b100180f47120c2194037c64808719180908a001c065001051c040068837019e0db06682106ac030003833c1a60052bd801c4c001b1c6008458217f,
0x420a0e920e82e86aa13914900308a800d0e785e0b5a17608385dc588181000080426e06712d8a3020403a01b8658030199084065c20e1950830fa825c19303f8010002009098000c07a32706f0c8c0480ca002033432c25f00d0e2c08c4520070a4002a0d1043033c10a358008801c19e0d3002866c04457b003898003638c,
0x42080020e580e039206c08080c438e03a0e280e41fe03207e80988440751ad00748680441b6010c06800601b865852400c22a003454801423300acb5a1760e785e020e17701c85d45ac188162060400020109b819c4b628c08100e832600b0e2835439603821102ec3920810e383586b603108000081fe19707e864c39a0a4,
0x489e14622a00344b4097033000c26c00003481e026a03509980d0262033097819840000a03686300721752d685d857e17e16206040d617b09d85f00001381c3864c00410504a84040c20ff03003f40be36f0608d5002003a0c989d006e3a00250a98078468025841c2ee2d80c48000402137033896c5181020cb008c39800b,
0x404238e04d0e341f806b0bd8b1c3042c40c080000d81330cc000c0ce017034811c73e1011c502640d617b16b062058618000001b0262197001819c0f606903c8e6c1fe38804c01ac2f62d20c38b042fe00003604bc32c0ba20e029006c0060e6065006a01d01d804039205a0e282086b60251aa8188204196146804c52400c,
0x40701c903604040621c701d07140720ff01903f404c42203a8d6803a4340220db00865ad0bb073c2f01070bb80005262a508100e806a19b00300ec28403700f00d403a36804a0d900c835b01280e42ea0001498a845381030cd000c0d202a033808472c09d1c683f40d617b167861458818100001b026a19900181a4090067,
0x43361cf0bc16b42ec1070bb80e42ea0002bd0a4c54a26b14e04081980ca01d067c0080d106e033c1b60d30028000af40cc06504103980fd0cf00101a208606782141a600500015e81980ca08207301fe19d01303f000436c0a183fc2c443501d041c2ee5ad0bb000054a10201d00dc2081000e386700461cc00584100041cb,
0x40da18c0e785e059218316085fc27617c2d685d859e18516206045b0189169061c07217516b06200001380338e5c19619e00103fc1da10504a84041f00fd07b8d6c27a36f060841c2ee00014989d454e10201d86740161c9040871c1ac1c506a84000040fd0cf03fc33a1cd037072c0da10503290b408436500f00d800c035,
0x40060b5004803c4b818d19980bc658089191809000e00812d802470e193139004873c01708281946ca01e0e581b439a06e216810806c00601a866c54801423300ac07619d081866854003b23101f054c03c234012c4e80371d0012852400c22a003453a02822f831840000a135027826c00009a8664266198098865c25e196,
0x474004a09b000026a199099866026219709786580da18c15300f08d004b100002820e177165861058618001c85d459e1852d685d85b018909d85f05ac188169061c58818100004e00ce3970c6802c38e19c0e4845c20209221384f86be0bd14b82ac38a06b22c831083e0741c8027051e01c13202cc8a20c20020004710067,
0x472406814880384cc07022981180080011c500680060b5004803c1fa08412f06446660e41970228646019066067c19619e0e681b820a06521681086ca01e01b001806a19b01d867420619a14e80a04d409e22f8318af600700380204b60091c3864c52400c22a003454003b23101f04e40121cf005c54801423300ac4e8037,
0x427006701b840433e004065822419e0e3068823465a0b319781c06660b600003484d4264133033000a19e002032c11e0d1071033c1c233605b8ca026200006909844de0cc001867000200301f00140e00090078cec0bc32e0450c8c03200700400004b427313303343340631b081d820000214c81bc1fe01122d83146b2015,
0x43380cd0cd099c0d026504e0e4c18a39106211680de4580558a600ec29605e8d800c635e0490800014007004096c0123870c9834c00a57b003898003638c01089b806c39a03d89c802439e00b89ac04e3970c684d80001350cc84cc3301310cb84bc32c06d0c60b2c3082c90c184ec2f82d60c40b4830e2c40c096b42ec000,
0x430e2c40c0800027006706606780301970af86541a4193040066c0440002bd00203300cf0cd00101a205d067823019602f191003c66407212d802470e1930698014af600709b000026a199099866026219709786580da18c09d85f0000138135033001218300203441160cf046032c05e32e05a0cc80e4008000801433c003,
0x4030195051865c14440209a8ff826619303f8cec12033704783280080cf0cd06640d40d10468fec0e233305b00100020090c1800c338007004096c0123870c9834c00a19b01115ec00e26000d8e3004226e01b0e680f62720090e7802e26b0138e5c31a13600004d43321330cc04c432e12f0cb01b431813b0be0b583102d2,
0x401a2a400a119805627401b8e800942a601e11a0096291007114c08c38a00d09783220cc0cf09c802439e00b896c0123870c984d80001350cc84cc3301310cb84bc32c06d0c608000140390ba96b42ec2c30c004ec2f82d60c40b603122c40c0800027006708106681080fc001041c2ee0002bd033420410007f073020818d,
0x420419a14880388a60461c500684bc19106606784e4012149003073c01722a003440000a12d802426c00009a8664266198098865c25e196036863070e19301c85d4b5a17616186005ac188162060427617c00004e00ce189075841031a1cd05303fc0224210208d6402a1010cf80d800c0350cd80ec33a57b0038a48018454,
0x4076010146804c89e01f1aa85e84b600909b000026a1990998660262197097865870e19314880388a602914780708a2020034000c0ce189036863040000a0e785e0b5a17616085fc0d617b161860027617c15f85f858818100004e04c00370c401048400a601b001839819401a807407613a0e4816838a0821ad80946b20ea,
0x40184540618e340362a400a119832a03b0080a3402644f00f81a00060670c488000143550bd096c01213600004d43321330cc04c432e12f0cb01b43183870c980e42ea2c40c084ec2f85ad0bb0afc2fc06b0bd80002702600c6802c38a06b0e3829483e074210810439206c0e580e039a116211064852400c22a030c71a01b,
0x45a418708385dcb5a17609d85f00d617b15f85f85a21861678614596184163860858618000004e006a1920c8803c01015e19180644b60091c3864caf600709b000026a199099866026219709786580da18c09d85f00001380ca83343101940e48168b5a17600000e83881cc081860404a1020cd8d6803a03400300dc310292,
0x44e618e1f7028432819000380201a60052bd801c4be01a1c5811c4c609b1c781204ce0681c985204d60271cb80a84da09f1cc831c076010146804c89e01f1aa85e84c018d07e80981fe0321b6010c38a03921a011054801423306540d000303386244b600909b000026a199099866026219709786580da18c1c3864c40000a,
0x42f613b0be000027018203f83280080090c183441a60cf04003341a20d300295ec00e26b0138e5c054068001819c31213600004d43321330cc04c432e12f0cb01b431813b0be0b3c30a06b0bd80002701930c08004012183001867019a18813700d87340c823180ec5420be1b4824c200002081860439a11c08283d400a0af,
0x402a03600300d43221930c080ec02029f0920a740502990378a4401c28f00e0a340264610a5117c09245b0a4914c052451010113c03e068001819c3123550bd096c01213600004d43321330cc04c432e12f0cb0e1c32606d0c608000145ad0bb073c2f01070bb80e42ea2d10c30b3c30a2cb0c20b0c3002c10bf8afc2fc06b,
0x42ea1fb0bb080c2fa1f70c587fc2f000010005e81ae5df0bc84e03040000ff85e02de5df0bc84e03040000fe85dc2dc5df0bc84e03040000fd85d82da5df0bc84e03040000fc85d40461cc00584100041cb03687140d610307803f41de1c908c04040c61c705283fc02242d021107c0e83670a010a427e36103b1084082359,
0x81f45b418a1d105dc0d817600005d42081380c10aa02ea0001d105dc1b01380c1177c2f22000bd00000d817609691a831e2000bd000055017502e07f42ee1f9]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨4, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 3) (rowVec 5 19) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨4, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 35) (rowVec 6 51) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 19) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 101) (rowVec 7 103) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 51) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [1, 2], Gate.mk GateOp.and [0, 7], Gate.mk GateOp.or [3, 7], Gate.mk GateOp.or [4, 8], Gate.mk GateOp.and [5, 9], Gate.mk GateOp.and [6, 10], Gate.mk GateOp.and [11, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98347__k7

theorem PEqualNP.Outside.V_meta_98347__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (339952666211626303734798132888488378368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (339952666211626303734798132888488378368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_98347__k7.upper, PEqualNP.Outside.V_meta_98347__k7.lower_0⟩
