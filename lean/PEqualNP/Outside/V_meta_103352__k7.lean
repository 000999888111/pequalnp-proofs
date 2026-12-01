import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_103352__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282366920937254555713783579900116992 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18446742977970700288 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4293953536 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (64672 : ℕ).testBit (tableIndex x)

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
0x40000000000000000000000031418800000000000000000000000126000049000000000000002440000c300000000000000000000120000000000000008f000000018403d00c80d00000000470304000000000000018006300000000000620000000000000000018400006002f82fc06608d007007800e00c003000800a001,
0x4194000000032400000000003200000000000000000000000000008200000000000000000140000000000000000008003f01382540000000000000128000000000000000000000000d20c7000000000000000000f8000000000000000000000001a0000000063019c0cc065032000000000000000000000000000000000000,
0x40860000000000000000000000000001a000000000006c0000000000000011800000000000001ac0000000668048052022010808003e000066000000000000000000000000000000000000000000000000000000000000000000000000000000032c0000000000000000000000000000000000001a806a0000210000000000,
0x40000000000000000000000000000000000000000000d2000000001e00003980000e400000000000880000000000000000000000000002400001c400000000000001a200006800d8000000000000000000000001c00000000000000000000067800019c00803780000dc000000000000001500000000da0000000000000000,
0x40000d500000000000000000000000000000000000009700000001a8000000000000000004b0000000000000000000000000000000000000000000000000000000000000000000000000000698000000045000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000,
0x4000000070026408c00000000000000df0000000130000000000000000000000000000000000378000000000000000000006e800000000000000000000dc000036c1b40d906c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b80000000d6,
0x40000170000000000000000000000000000000001d40e9074039c00000000000000000000000000000000000000000000000003980000000000394000000000000000000000000000000e404e00001c6000071000000000004d800000000000002680000e10000000000000000000000000000000000000000000000000000,
0x40000000000000000000000012800000000003c000000000000000000740000000000000000000000002a00000000000000000000000000000002400000007780001dc000000012400000000000001da000000000009000000000000000000000000000037000000000000000003b0000000023800000000000000000000eb,
0x4000000000000000000000000000ea00000000000000380088000000000000000004a00000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000798000000000000000000000000000000000000000000000000000000002000000000001e40000788000096000,
0x40000000000000000000000000009e00000000000000a40518000000000000000000000007d03e400000000003e000000000000001ee000000000000000000000001440a1000000000001b000000000000005000001ec04e00003d400000004f82780000000000000000000000000009a00000000001e8000000000000009d,
0x4000000028800000000000000000000000800140000000000000000000000003fc0ec000000000000002b07f00001fa00000003f01f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a00000000000000000000000000000,
0x400000008200000000000000000000000000000015c000000000000010300002b403800000000000000ac0558000000000000000000000003c040800000000001dc00000000000002020000000000000000000000000002c000000000005200000001540000548000150018000000000000005382980000000000000000000,
0x4000000000000021202f02b000000000000000000000000000154000000000000000000005800b80a8000000000000000000002bc05a07900000000000040840000072107029800000010600000000001050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000010c000000000000000e8000000000000000000000000000002160000000164000000000005002600000000000000000850160000000000000000000005980c00f800000002c8000000000000000000003d80ec000000000000007400003d00000000b100000000ae000000000001a00b,
0x4000000000000000000008f80000000000000478000000000000023a000000000000011c000000000011b000000000000008d046400000008c000022e000000045822a0000000000000114000000022611200000002220b4088043c21c10d000000000000000000000b605a000000000000000000000000000000000000000,
0x400005d0458228112088043821810a08404182081020ba05c8000000000000000000008003f81f80fa0b805b82d800000009704b40b80b5001800000012c01e04ac254129000000025012709304940000000920098014031000000024612200004840000000000000000000000000000000000000000001200000000000000,
0x40000bc000000000000000000000000000000000000000000000000000000000000000000a18508000000000050400014005d823000000009f84f827a13c000000000000000004ec0000000000000000000000000006413a09c84e026e13609a80000000000000000268133099000026213000004bc0000000000000000000,
0x10a2851017c0000000000000000000000000000000000000000000000000000000000000000005e05e80000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42264be0a3000058614c08892f828c000160852c1664be0a3000057e14a095177c28a00010185242525df0a28000276148094177c28a000035851c2425df0a2800097c14608712e821a25a00812f421e0060910a301fa4bf05995e80760380918af820e5ac09581a824e4b308812d42244b708a92e422e4c108c8000bbe145,
0x4af403b15f85280d614709d85205a4154160852cbbe14500016b43ee14609012f828c00016e055823e4be0a300005ac15508f12f828c000169055023a4be0a300005a215308e12f828c00016785482364be0a3000059815108d12f828c00016585402304be0a3000059014f08b12f828c00016385382284be0a3000058a14d,
0x458e14e2ef85140005ad0fd856000c13100f84bc11638600181b000206700601a415e13509904cc26045907691481d613902d84dc00457a01d87dc28c13b0a40afc29406b0a38b2029e2c30a6177c28a0002d687e42ae0031c380780d800109700180ce01303482b826a13109984bc26212e23183c08a00ea09c816c26e002,
0x40ce00c22f03bc8b20ee0fe02303f61580fc855c3ee1460ff82d026e00210084b027205b2bd00ec27614815f85280d6147167854859014f10185240005ad0ac801826602009882e825e08b1c3000c0d8001033804c0d210809a84cc8c60f122b03b027205b09b8008af403b0fb85183f215709d852057e14a035851c5a4154,
0x42b01070ab800051a03a01a856c01a1cb07487241d01c707387141cc1cf0ac000039843a0a482303fe1390fe84e03f61370fc84d83ee13509c04e84061492ef8514b5a15900008002b41262d685640001cf0ac0494b5a159000041c2ae1242d685640000390a3001826a02109984fc2620ba097822c70c00303600040d20b2,
0x46be0a801b001006a15b15583485420d114d834052e0ce01d850874a10c1cd842872a0b11c882c05180cc03600c4b5a159083855c07214616e05585a4154166054459014f2ef851440015a0000e1c27215c02e073001a104005872c1b41c906c871c1b01c506b840c0cc10103283fc0c80fd03190701f635407d16b42b21cf,
0x41c41c507090701b642606f90d01ca430071841c2ae0390a300004b628c1328a5c4de2a113989e45561cd0ae802c20613e08084f41fe13c07e84ec20e15700007103901c60e5041007615b08280e80b837206596b42b200013c8aac39a1050a4817020800b0e6052420606907f810020203e07e82508761041b484086c6100,
0x40c032301900d80080ca00280d40360d105e833c1780cd05d8da4082356033801c0600d300495ec0042640038e400142a000791880262c10a588002b40390a30b482a82c80a7800026e25b033873020803a07e856c01610101a03f408210301f83fc04c36800d8d7802e03400200ec2b61050a480dc1f81cb022871c1c81c9,
0x4af6002132001c72000a14b00208b000c163853840015a161853058a14d0e785600721462d6856459014f00004dc4b60670e604100740ff0af80000120f400282706560c01930184198005001813419603300000181a426506703404bc262196057804425c03a0e240f0004000114008c00900d000c04828e03a8cb0066324,
0x42900001c389b00100cb0b0000000a04c001809065006219180c8194005004806819a01819605784c60141c781548ac04814a02984be01913081088480971c5814c71a0540e400348a403622a011c396045148013c52405021302a406c00401a805c1a2143067817438e0b90e282e06be0261ad01a06b003d00380c01a6009,
0x40741010b0000000a09d001809065408d191817819c005065858001201a06680604b402800380c01a60092bd800826c006099808026201f09a808425e01e09c85702761480000e1c4ca0d013109b065a16100000141440030120cd0120323019096805000701815ec00413600304cc04013100f84d404212f00f04e42b813b,
0x439a15d12d00a051a01622781484c80071c8002852c00822c00304dc00e1cd004854000f231004c4e40151cf00704f004409b0018266020098807c26a021097807827215c1d2016455404b23601685a2153163853859615010005680721460e78560b5a15916e055827614816b05545a4154164053c57e14a0000e1c0ce104,
0x470e06708200e82c200000282800120f3197023864c06106600144bc15e001813419e03c06580cc65a161136810c4c601413381bc7320571c7815472607923001288ac04822d00a453c0ab14a029453002b217026806c0040e5003406a01b06885103920820e3820438a0801b480d06c00271ae024c00e0300698024af6002,
0x410610200584042c00ff0af83f42b61cd0ae896805028d00b113c0a42640038e40014296004116001826e0070e680242a0007918802627200a8e7803827802204d800c13301004c403e13501084bc03c1390ae0e900b22aa02591b00b41cf0ac16b42b21070ab8b702ac2000ad04ec2902d60aa8b482a82c80a78afc294000,
0x40da14012d00a026c00609c85700d210609a8084266020098807c25e01e0e78560b5a15910005685b815616b05545a4154164053c57e14a035851c27614800007f870e15f005840c0cc10103283fc0c80fd0318d5005403a0b08a3402c44f029041c2ae2bf0a508002b40001c3819c20815b006872c10c1c9042871c1081c5,
0x472000a0e6003438a0870e382203920890e5822827614810005685b8156169055059014f2d6856439e15800004e020a0670ad803439608a0e4822438e0880e2821c20815b0e6857455404b13c01104e4015150003c4dc00e14b00204c800714680588d805a1d2016473c01c231004c73401222c003072000a22781480cc001,
0x402c3970178e3c05c38b0168e2405844f01c01a00020670ad80e80b81cc006872c1141c9044871c1101c504384e406206d00184ec2902000ad0b3c2a42c70a70b0c2982c10a58afc29406b0a396b42b21cf0ac177c28a0001c3041429204413c852426c006155012c26607209781c426a06e09881b48d805a1d20164734012,
0x44d40d213789942c0000001813800a07419b8244648060000097000c26f004032c2ba00000283e0012037199030864605f068057800604d06780f000e01000009684bc26213503484ca32c0ad802c20606608081941fe06407e818c20e15700004106aa156008896818a1360030d5005413503804cc0d813103584bc0d428d,
0x405e38f0170e2c05a4510570e2405844f01c04e406206d0018d542ac1050a48d580ce36902088002b42c80a78b482a80390a304ec2902cf0a90b1c29c2c30a60b042962bf0a5177c28a0001c303f40d2161000000c09c00504e8cdc12432a046833800a0cb0ae80240340d1060833403032c0ad801c02000012d09704bc262,
0x400026513483481a00ce004858806e0080ae8c8c0640ca002834417a0cf05e03341761cd04c109814e29600411600ac39100389942c026e0070e680b0463007834c0120070080a8403626b011898c02825f00c897404457b001096c02203400204d800c03703a80ec05413503804cc0d81310358a3c08c12f0350a3402c397,
0x429e06b0a38afc2945df0a2800070c0fd0b203587fa0a30cc00740080000cb82dc00604e00480dc32a0b60c982d466e092191817800e0100cd809400025a2bd09bc4d80cf0ae800000604d002813065a01819402fc198005065857401216200009944d226f00303484b826006803382c6005066823c19603319883dc65a01a,
0x401200700800d800826e00709a006a26400395ec00425b00880d403603b02884d800c2a000784cc0e412f0388a5801013503704c40da4620098e6802439401d116001839000501980020690b08da40823660640d7812835a0630d580ce13901881b40062d10a98b1429a2c10a588002b40390a304ec2902d20aa0b302a22c8,
0x42b42d10a98b482a82c80a781ac28e000036040c73216303f866003a00901b865c0fc19503e864c0f832302f866c04a00012d15e81a216103f866003a00901b865c0fc19503e864c0f832302f83402c60cf0ae89b4086261021097404439902b8e340a838903c1180094454023914008c29e0550a480a028e03a866c04a0d3,
0x45a4154166054459014f000040c26e25a136019c2ce005066831019609119d029066c04e00003481a026f139833800616600000141f200307a8fe81a83f5069800000c26500409a833216500200dc15403b05680d402e29f0250a8001e29600411840ae462009916001806600081a421235f01f8d9819236803480e428c200,
0x4198005065824066a0a200200000061660e60034396086004858806c00401d82b419e15d01a805c4e4015150003c4dc00e13400d452c008132001c73c01c231004c7340121ca00e88b000c1c800286be03f1b401a438a0830e3821039208500380401a60090688584af6002100056858614c0e78560b5a15901c85185ac155,
0x471602d1c480b089e03803400040ce167136810c1a60092bd80084b60111aa855820a1491af80fc6c80c70e2820c38e0840e48214732163036800c40015a169055059014f0e785600721462d6856459e152163853858614c160852c57e14a035851c00038608184dc2d003614803fc8a6053210037471401912f027064c061,
0x42a82c80a7977c28a2000ad00000d8136033859c00206700501a405a3910368e280d606b0a38b2029e2c30a600000d81310b1803c8c405815082b073600e218826c4de160132001c72005622c802052e0170e600340680040e5821806e10101d80a853a049135808c4c601412f80644ba02214680588be0b21cb80bc71e02e,
0x45ac155164053c072146167854858e14e161853058214b15f852800038607f81a42c600609a81c026606c09781a872e02f1c780b871202c03400040ce16709c80c426216309d852059e152163853858214b035851cbbe145100056800006c09b05a400c13303904bc0e21350370e6802439000504e40621310b184ec2902d2,
0x465815b13785804e4015132001c73c10b1c801588ce0f222c802054a10314b805c06800401b813c07602a135808c4c601414880d84be01912e808851a0161cb80bc71e02e22982bc71602d1c480b089e0381aa855820a14900380401a600906885844b60112bd800826c169036800c6b003d1af80986da0ca10005685a4154,
0x400803b03b0d8808029a03991700f403500b8d7c04c296004116001806600081b40060690b188002b42c10a581ac28e2bf0a50b2029e0390a30b302a22c30a60b1429a2d60aa8b482a80001c303fc4c426a0b380000060a400281d06760c31920180194005067817439a09b21802b054000f231016001201a066806073600e,
0x44c415b0260ca00c4004000032800a0030b3033c0ba1cd06e107c1fc28f02311440f000900d03340303880110cb02b625c0b00414292007008034c0120d10b0896c02257b001099000e39000509b801c39a00909c802a39e00e098408438d02a115008e2920280d680d025f00c84d82d238b029914806c2900278d6007a036,
0x401c39a00909c802a39e00e098408438d02a115008e2920280d680d025f00c84d82d238b029914806c2900278d6007a03600200ec0ec3620200a680e645c03d00d402e35f0130a58010458006019800206d00181a42c62000ad0b3c2a406b0a38afc2942c80a780e428c2cc0a88b0c2982c50a68b582aa2d20aa000070c0ff,
0x46be02609b05a40da0030e7856040015a1638538b5a15901c8518598151164053c0d614715f852800038607f85340c40ca0028ca40980cd00c001000032c0af000c2cc0090b1033c0ba1cd04c90b40ee29d024917c0f639601189a82ce1050a4801c0200d300483442c225b00895ec0042640038e4001426801a8e5007426e,
0x406810000584142920fd0b2040c2d01360b481b40060ff0a680e428c2000ad0b1c29c2d20aa0b2029e06b0a38afc2941070ab800070c38f0ad803439a0de0e4825c84a0a614a81208ae0551c700504c415b0e5811484c0a90e382e406c00401d81d806a01714d01cc52c00822e01e88b000c03300040d21630e282e06c4040,
0x40721462d6856459e152161853058214b15f85280d6147083855c00038601b057800803500d80ec0a22a00078a58010462009916001835e01f0da40680390a308002b42d20aa0b2029e00008080d80ce14e00200dc14a03500d80ec0a22950240a8001e296004115c0aa462009916001806600081a405c35c0498d7807c369,
0x472200713285804dc00e1cd01608c600f150806c0680040e4820807602a135808c4be01912e808851a0161cb80bc71602d1c480b089e03803400040ce14e1aa85584b60110698024af60021b480d038a0800e3820420000b08285241fa16408185a01fe14d131805026c169036800c71e15b0e7856040015a164053c5a4154,
0x406a39401d09b801c39a00909c802a39e00e099c0de39303c819800206901c91680522980158d8004e10000584142920fd0b2040c2d01360b481b40060ff0a680d82bc2d10a98b3c2a42000ad0afc2941070ab8b2c2a006b0a38b582aa2d20aa0b302a22c80a7800070c1cb0a3003439a0980e5811484c0a714b00208b0056,
0x4596150035851c5ac1551690550000386004066019c14b00e864c1aa19504b065c12a3fd0518fdc1423f304f00100001990b2800c2cc0090b1033c2ba26d02189ac04639902b8e5c0f6460025117809229e0558a700ee42e04d10b01c0007008034c01219b01283442c225b00895ec00426300a0e3c2b62640038e40014268,
0x41940050ca825819a08e0cb82547ee0a119782807e609e002000000616600380401a60090cd80941a216112d8044af6002131805071e15b1370038734012139005473c01c13381bc72607903300040d203922d00a453002b1b0009c20000b08285241fa16408185a026c169036800c1fe14d01b057857e14a083855c40015a,
0x428e2cc0a88b2029e0001c3002429601d0cb82dc32a0b60c982d419c14b0cc859400e01012d80443360252bd80084c80071c800280cc00103480e48b402914c00ac6c0027080002c20a14907e859020616809b05a40da00307f853406c15e15f852820e1571000568596150035851c59014f0000e184d40080a604b432401d,
0x429206d00188002b42cf0a9073c2b006b0a38b2c2a05ad0ac841c2ae2bf0a5000070c14e01e03382c432d00d034c0120d10b0896c02257b001099000e39000509a006a39401d019800206901c91680522980158d8004e10000584142920fd0b2040c2d01360b481b40060ff0a680d82bc2bf0a5041c2ae2000ad0b2c2a006b,
0x427214b0108e1829c00009a85280403860a7000026614900f8e1829c000098851c03c3860a7000025e1460248a700ee45f03d90b013239601189a82980090a5873001a1cb0a3019800206901c872410445a01480ec0a22980158a581500360af071c1021c50400d8004e35e01f04000160ff0a6840c2d01360b483f42c8105,
0x472214c01295ec28c0000cd852c01257b0a300001a614a01815ec28c000003852428206c0a404d829a00000485142681fe0a6177c28a1360a680000d81480140e1829c1360a680004b414705a07f82980002bd851800c13b0a404c428e1390a584d429412f0a304cc29200009b05342be3860a700003fc14c0ae0e1829c000,
0x429002419180c8004000065001400a09f06680604b4147004851400e14906785341a614a13285200000d0196853800000504f800c04832c01e0c8c0bc0090a2801c2922650a4096828e000067853419e1360a68e5429c000134853019a1360a68e4429800013285201622cc0a881b02900001ca85381602c80a781b0290000,
0x42961930a406542921970a506642980000a281fc0121452bd85181a0147000066429807e2bd85181a0147000065c29407d2bd85181a0147000065429207c2bd85181a0147000064c290033065001465a14e067853419a14806985280000d00a3800000a0f6001809066008f19182f801214500385244d214c12d051c0000cd,
0x403a19b]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 10) (rowVec 5 11) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 20) (rowVec 6 21) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 11) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 26) (rowVec 7 27) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 21) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 5], Gate.mk GateOp.or [1, 2], Gate.mk GateOp.and [7, 8], Gate.mk GateOp.and [3, 9], Gate.mk GateOp.or [4, 5], Gate.mk GateOp.or [6, 10], Gate.mk GateOp.and [11, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_103352__k7

theorem PEqualNP.Outside.V_meta_103352__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254555713783579900116992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254555713783579900116992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103352__k7.upper, PEqualNP.Outside.V_meta_103352__k7.lower_0⟩
