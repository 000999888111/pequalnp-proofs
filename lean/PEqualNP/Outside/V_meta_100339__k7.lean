import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100339__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340277173435639356757785069539062448128 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18373838743288152064 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (3972849664 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (60640 : ℕ).testBit (tableIndex x)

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
0x40000000000000000000048023c086000000000000000000000001f800007d80000000fa00003e4000000000000000000000000000000000000000000000031000000000004703e00000f7046800000000000000001ec0f5000000000006100000001e808c030022c0000f302f82280bc02400880600020030028010020002,
0x40000000000410000000000040c00000000000000000000000000000000000000000000008101980ca00008080001300970238094000000000000008c000000000000000000000002000ff00003f8000000000011400000002203f412c095032018c0000000000250126092048800000000000000000000000000000000000,
0x41420000000000000000000000000001b00000000000a0000000000010800d0124000000000027c00000004f041c13a09c04d826813200000000000000000000000000000000000000000000000000000000000000000000000041800010502400000000000000000000000000000000000000001a00ce0000000000000000,
0x4000000000000000000000000000000000000000000111000044001a0000878000000000000000009400000000000000000000000000069000029000000000000000000000000000000000000000000010e00004340180000000000218000051800021600b0850000212000000000000002600000001440000000000000000,
0x40000a7000000000000000000000000000000000000000025800014c00008d000000000008c80000000000000000000118000000000011700000000000000000294000116000045422800008980002240000000000000000000000000000000000000000000000000000000000000000000000000000000000000048000000,
0x400000009504a40d4000056000000012800000000000000000000000000000000000012700002ac000000000049800000005500a024a124091809c0001220000000000000090800024011f08f04740000000000000000000000000000000000002a42380000000000000000000000000000008d800000000000000000000a8,
0x400006b09d04e4270000000000000000009b800026c13509a04cc00000000000000000000000000000000000000000000000004c8000000098800000000000000000000000000000000130097800015e000000000015c000056800000000000004b800012d00000000000000000000000000000000000000009604ac000000,
0x4000000000000000000000001b400000000005080000000000000000000000000000000000000000001410150000280000000000016a00009f805000013e05a000016600000000a4000000000000027a00000000001640000000000000000000000000001c000000000000000004f000000000981b01620b0000000000013b,
0x400000000000000e014700002e016e00000001bc00004c016851800000000001b828a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d000000000000000000000000000000000000000000000000000000005100580000a1800016c0000000000056000,
0x40000000000000000000000054017e0000a780000000be0a70000000000000000000000005e8000000000000000000000000000000000000000000000000000000000000000001340e414d000000029800000000001780bb000052c0000000a502e80000000000000000000000052417200000000000000000000000290071,
0x40001570620000000000000055800000003981400000000000554060000061813c05e000061000000004e01700000000000000000182000000055000015300000000000000000000000000000000000000000000000000000000000000000000000000001e00000001801520a8800000000000000000000000000000000000,
0x40000000000000000000000000000000000000002ba00000000000000c900003200f200000000000000520ae00000000000000000000000063856c0000000000000000000000000000000000000002b400000000000000c600003140f007700000002b200003b00000ea07400000000000000ac01440000000000000000000,
0x400000000000000f805803d800000000000000000000000000334000000000000000000003d015c0ac000000000006600000000c80aa054000000000000a01880001980cb0000000000000000000000015e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000194053,
0x400000000000000000000000000000000000035403e0000000000000000000000000000000000001a8000000034c00000000000d402c00000000000000000af81fc000000000000000000006901f81a20000000000000000000000000000000000001a0000000033c00000000000d002a07d000000019c000000000001e00e,
0x400000000000000000dc00000000000000b08000000000000036c000000000000000000000000000000da000000000000001e820000000001e00001b200000000ec2c000000000000000d800000000740d7000000007202001c00dc06c0d600000000000000000000000000000000000000000000000000000000000000000,
0x40000e50ba85d01c80e30b985c81c4171042020c2e00e10b785b8000000000000000016d070037c1bc16c041016810204200005ac08216a00401640001690200374044168000000007e1670b3059400000001f006400e0060000000042164000058c0000000000000000000000000000000000000002c40000000000000000,
0x40001800000000000000000000000000000000000000000000000000000000000000000004405fc0000000bf017400017d043817000000007803bc1dc08600000001da08501180242f80000000000000000000000002e05b07603ac1d417b07480000000000bd00002f217807400002ee0e70bb03980000000000000000000,
0x104483c8304000000000000000000000000000000000000000000000000000000000000000000f10c080000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x40005ad0fb07e00d018300004d41361330be04c410c12f02d8e1801206c001819c01c45905987f004613902008042d413700387fc2d22c803f84ec04220306e177c07c06b0180afc03e4be01a92ec06c25a016001804057a01f92f406e28c01680e007a4c101e12d40724b301c12e40764b701d0000b5a1f60fc01a03f4182,
0x406e28c01680e007a4c101e12d40724b301c12e40764b701d0000b5a0690c1000026609a098821825e05b1c300240d800303380d026a17823182d43f418209c810026e007169036c2760212ef80f80d603015f807c97c03525d80d84b402c0030080af403f25e80dc51802d01c00f498203c25a80e496603825c80ec96e03a,
0x497603612d00b000c0202bd00fc97a03714600b407003d034860898203c25a80e496603825c80ec96e03a00016b43ec18400004d414613305084c413e12f04f0e5c0fa38f02b8e2c0ac38902a04e40801370038b041ac2c306b8b1c1b02cf06d04ec0425df01f01ac0602bf00f92f806a4bb01b096805800601015e807e4bd,
0x42760212ef80f80d6030165036457e01f25f00d497603612d00b097a03709b801c00c02014600b42720402bd00fc07003d25b80e897203b25980e096a03926080f00005ad0c18000262099097816c70c009036000c0ce00e09a85dc26617622c82c83f018309c810026e00716401fc2760212ef80f80d603015f807c97c035,
0x40002c10c6007c97c1870000afc3160dc2ef86180002030c50084bbe18600004ec3121672ef861800006b0c4058cbbe18600012f830e1682d6860c0005df0c30598b5a183000073c30a1652d6860c0001070c20590b5a18300000e43040091c382600d800309700000ce03309a839c2660e609883948b60b40fb06100d2182,
0x457e18b0358620276189165064458218c2ef86180001f70c3858897c1870000b7032c16125f061c0002d70ca836c97c1870000b4832816025f061c0002d10c9836897c1870000b3c3240d925f061c0002ca0c881fc97c1870000b203200d825f061c0002c70c7857c97c1870000b1431c0d725f061c0002c30c6835897c187,
0x43102d20ca0b1c31e2bf0c58000266199001819c01a06902b01b410c3910840e2813e06b0c40b203202c30c680003f01310cc000c0ce01403481500da05b1c9842c71009e035862059419116086303ee18700004bc32e0091c382600d800309700000ce03303480c427217a09b85e426a0e709983982620e522d82d08a013a,
0x409a03a0b68d541200fc00104141c41030b804042de0ff0b716b43061070c200005181c50ce004039a1360e584d43921340e384cc38a1320e7861400027921d066c00606903e819c01a06d0048e581463910848e1c13606b0c40b3c3242c80c80afc31600009a866800606700a81a40ae06d0048e6c21c38e0508e1c13406b,
0x433c13b0c484cc33212f0cb84d43342c80c8177c30c06b0c4000040210501d87f80d01300cf800027208709b8170276189099866425e19709a866800003b0ff04c00da19e03183f800435601783f410a03a00780d40e803703904141c61030708404104427055908024a1070c200e43045ad0c1800052e290147071038e19d,
0x42621a0000080420a03b0d0806426c0001c48150272016034067c0da19e0ff82c08a206b14785506ac04309d86242621a0099866425e19709a866858218c2ef861800020108280ec4ba1980ba81b40121f80cc0e1c1325df0c30afc31600009886800ec35e0800a5802626400504d80004580070e4001a13900b019800606d,
0x41a20dd067816419a0411fb81287d80a400380141a600600015e84b8267139064c3440170cc847c32e11e0ca847432611c00006688101a1001040c1de10107703fc1da0fd042841c3080000e5072038c1c408200ec33e1a101d0390b5a18300007344021050cc067c3fe0af03480c48a001214700bc6ae0fc12e866058218c,
0x40080cf07c83341080cb0110cd029c008000800c29e0050a483441be3ff08d0fc8230007002834c00c0002bd09bc4d82620c9065032e1a4002033411c0cb0110ce803a008000800c1760050a383441bc0cf0408fd42323ee08b001c00a0d30030000af426512f09c83241950d180746760420040004194004001813000a0b7,
0x485812d16786480001cd10080dc26e067135868c0382a4064919c03c4340988e780222d70ca800039a20101b84dc0ce2730d100101a20f606783b019a084065808865414a004000400a0bc00182ec7f40a61fa82943300170cb869032a1a30c9868800e005069801833601800015e84b826513389bc4d825e13109a84e41a5,
0x44bc1a513186984d61a313986884da04913700304cc00b132002873207e1cd00547240141c800340cc0030368170af605816186345a2193169065059419116406400d6188000073440225c03407f806e46109b869c05045703d0a502ae38e012909024e2c70c7800039a20101b84dc0ce2630d301b08be0d014e031872c068,
0x43185df0c3080c3141f70c3800039a25c09c86a40f839005101b002c13800004dc34e4600150a782b629603a80d801e03506087fc15e28e03581a406235e0120d9820641f0138b203205df0c304ec3121310d004cc33212f0cb84d43340390c10b043180000e688040740fd12e114435001b14801c88a605521002a871401a,
0x48a61a8001040c12a10104a03fc0c635606103f435028e035907c04e1050cc08000101390d4841c3085ad0c1800039a25c01d00dc8a21aa001040c12a10104a03fc0c635606100d801e0fd0d400d41824500090a3820e03b0438e2006406c00b041433020001187fc0b41fd07587ec1d41f9074907c04e1070c200e43042c1,
0x44d81a521781444be01a13700304cc00b132002853e02a1c581544c61a6135868c4e61a21cd00547240141c800348c21a7033000c0d20792bd81604000080ff83a00da0321c4812026c00009c86a458618d169065059419116406400d618809a866825e19709986642621a009d8624bbe1861608630b5a18300007344b8037,
0x434a26e00609980162640050a7c0542630d309ac3462730d10e6802a39200a0e4001a4610d3819800657b02c07fc1d006d0190e24090136000097c1544210390a440364530d408000101390d48b483282ca0c88b2032006b0c416b43061350cd04bc32e1330cc84c434013b0c4977c30c2c10c6000039a25c01b81a03560ad,
0x426a19a097865c26619909886802761892d6860c0001cd09c00d40d22640d1800820610208081146ca15a1ae814053a06c14a80a08be0d122b81ec0d01ab07f81106b204f148806c8a61a807e81886ae02e14780488a21aa082866040000809c86a420e184167864858e18f2d6860c0001cd12e00e806e1a205690bc0a226c,
0x43222d70ca8b443262cf0c90b1c31e2c30c684d433412f0cb84cc3321310d004ec3125ad0c1800039a25c01a81a434e02b23103485420c71cd803086212e100002026c000169065026a19a097865c26619909886802761892d6860c0001cd09c00d40d226e0d3004c8b00cd14b81d072200a21384a040000809b0000590190,
0x409013600004e43521070c20b483282ca0c88b2032006b0c40b043181350cd04bc32e1330cc84c434013b0c496b43060000e6897006a1a3014916819c2990620e4c016429095899c34a26e0d3099034627300889b409226b034098c04a25f00d0e7c1a83990af0e5c0fa38f02b8e2c0ac57b02c080001013600004e43522ca,
0x44c800a1cd005472000d0e2809883e02709b000020a19810000202721a916906505901902d6860c26a19a097865c266199098868027618900007344b803b033869400410103303f40c810304b83fc08c36803c0d800ee35e0398a800562980148a5802646201a116806645800701980060690d3841433020000401b4064389,
0x43040000e6897034a002081824c20209207f82446a804d14681a889e0cb034000c0ce1a507e821438a02620f809c20a19810000200da0321c4812026c00009c86a420e18415f862c0d6188160863026a19a097865c26619909886802761892d6860c0001cd12e00ec34c19f0e482b83960690e382ac86012f21304a44dc00c,
0x43282ca0c88b2032000008200d40ce2010d1805840002309c00003fa1410fd84f03f213b0ff82c026e01903680248be0d122b81ec8a607922880c47120541c38328bbe18610186283ee18709d86242621a0099866425e19709a866857e18b167864858e18f161863458218c00009740d21a200780dc34403b0d300d4346039,
0x43080000820d5434e17d09c0020b5a18300001b44001a302d07f804613800408043461fb05a87f41661f90591188068458007177c30c2030c507dc30e5ad0c18b483282c80c80000208035033869800410103303f40c810304b83fc08c36803c0d800ee35e0398a800562980148a58026458007116806646201a041c3082d2,
0x41d2138004080c3141f70c3977c30c5ad0c180004001a309c09681381fe02e04d800013904e913c27228d0600d5434e2000d18e1801206c001819c34c03400784141c80690d1097034a13b0c484c43401330cc84bc32e1350cd0afc31606b0c400e43045ad0c1800039a03601d06a000410304984041240ff04883f4120107,
0x459419116406400001cd03684dc31400e033000c8b2013036867852e0760ff84dc4b61211af009089c06a20e84801f8002146013438819f08183bc2020ee07f83b438e1220e4848c39612420f02a40d21a212e06946aa1a7082866059019003586204001a3098868020e184000073407618701187fc0b41fd07587ec1d41f9,
0x430e1070c204ec3121310d004cc33212f0cb84d43342d20ca0b283222c80c808003460000e681b433c002081819c1fe06508082581fa0241b483206c20c51af81d454214314c850052e13e23185088b613f22c84f44de10f13384304ca10a0ff017020a19801b06a00761871c881f07260cf1cd834c20e184100068c5a4194,
0x471205309c80580cc00303686788a0012147013806c1a801d861c0d21a220f02a40d6188100068cbbe186160863026a19a097865c266199098868027618900007344ba18a00103f404810303384042020ff0328d7c0ea3690640d8418a2970510a8422029908684e00001370c50e6c1a63930678e440f81050cc00d835003b,
0x400606d067816419a0411fe029c7d611300380141a600600015e84b60d013909b032618a0c5033c1d800800080141780030368fe814c3eb08a866002e1970d2001c00a0d3003066c0300002bd09bc4b60d013109a84d81940c906600080cd042032c04400006903381a01920ca002431418a12e06940001cd0c3806426c000,
0x44dc00c1cd005400e0050698018af60070e2809883e04e082810c07602f1ab80b851e012228814c710019168864c59e192100068c5ae195163863c39a1870e78614b5a18316086305a4194000019c26e03712e896c20219f002033411c0cb0110ce803a00006903404e4192067002433c01d19d8108010001065001000a0bd,
0x439e1852d6860c0001c401d040c31405d06500106441450668200008001004867800606d06782047d61140ca066032618a13681244d60681cc81f872e0d023000a88bc06c13980444c602514f01445380c61cf807871e07a21702b085812c23300708ac0280e5004054805214a01401a20880e4820c38e0821b6011c6b8045,
0x439a1870e7861458a18e1618634b5a1831608630594191164064000006709b80dc4ba0ff0d2800400607100282e065e06119403d000026700309800100cb0cc00746760420040004194004001813000a14806681047ee04a1f8045c00e005069801800057a13383381a0260139064c3240100e585c83921710e3838439a187,
0x44e60111cf80788cc01c152032486813013082804be01a0e4004071a0cc1c5815439606922a02c48a401b21305605240c3148013c1a20f106783c038e0e01af81186b40ff1ac011052c01322c00384cc00b1c9005000e0050698018af60070e2809883e04e082810c07602f1ab80b851e012228814c71001916b86544001a3,
0x40020050a6800c0e233407c0cbc0c20ca00203343240090cf001c00a0d30030000af426713789741a026213909b03240ce0cc02a08060bf0cc005c0080010cb869000606e0ca820064a05f003801433601800015e84de25d13109c84d8192004033432400100281c000606e193018064a05f06600101961980048678326192,
0x420a04307e818838a0261ab80b883e04e14780488a20531c400644cc00b1c900504dc00c1cd005400e0050698018af6007168864c4001a316b865458e18f0e6861c39e1852d6860c20e18416086305a4194165064400006709b80dc4ba19e0008014172003037002409632a0460c9411632302f000000c25d12d098819e192,
0x41a600600015e84ca26712e064c32401d19d8108010001065001000a0bd001813019a0411fe029c7ee04a0c9066019e192136812473207e23000a84e6011131809453c0511cf807871e07a21702b08cc01c22b00a0394010152014852805012d867c1a20880e4820c38e0821b6011c6b804508000081fe1a5081862807602f,
0x401a57b003841c3082000d18b5c32a2c50c70b0c31a2c80c80b2832200003384dc06e0d0067067c002003038801416c32f0308c9011400013380184b800806586600080cd02f832c04432403780001a425c0c9034019c0090c985306580f70040004194004001813000a0b7068837419e05906681047ee04a1f6029000e005,
0x41fc1c509300ec2aa10507e83fc08839e0088d6c1864230ab0d6409e27205f8a4c16229100d9008236455066114c0aa19600b8e3014038a00d066414a26005c09780e03f40a5801000200305d065410032d0468ca01ea32603003300080cb0cc0024326007002834c00c19b00c064c32425d0cf099801639200a0990014390,
0x4590190000019c26e0370c980081fe0f007e860020a10508184102020471b6814854a01c233807873c011139054400800100182f801206f19d023c66e0fb192822c4dc00c1cd005400e0052bd801c4ba19e083861039a187100068c5ae195169065000006709b80dc19e18e0238db40a41000010a940381030c5119c03c0fd,
0x433412f0cb84cc3321310d004ec3122000d180e43041070c2041431c00003401b033c1a708286380003550c900403961740e485cc38e0e30e2838839a1870e78614b5a183000041431c16c0cc005c01206f0cb837c32a0de19283cc1a019f067863832619212e86784c800a1c800344cc00b1c900503360182bd801c594191,
0x48101a10cd80601a600600380144b409c13c844401217e2bd801c70c0091d283545b819615f862c00006d09b862000410303383fc0ca10104b03f40483690ae0d842b235f03b00e801e0350d300dc3262a00158a6005229600984d800046201a116806645800704e402c06600181ac3105df0c30b203202ca0c88b48328135,
0x432c19e036864c0000680c4066c87615d13c054c06c00f003008006a0c02bd05ec51809d15584480760870ff816827000009b862074a0d51c300240721821aa864839a1870828638bbe18609d86242621a0099866425e19709a86685b819615f862c00006d0c980101a20f2067817819a0890658174644144001000400a152,
0x40d0188000097432a0d416b86540d01880000e7c31e07b163863c0d0188000115c33c057163863c0d01880000e3c31a07916186340d0188000114c33605616186340d01880000e2c31803116086300d018800011443160cb15f862c0d0188000113c3260ca15f862c0d01880000e1c30c016100068cbbe186036864c000139,
0x473e18f00009cc32e028100068c8ae19e0000a5431a02509b067c71e18d000098c32c01b100068c8a619b0000a4431801a09b067c71618c000097c316012100068c8a218b0000a3c32606a100068c89e1930000a3430c10609b067c70e186000096c31200009a866825e19709986642621a009d862427219600004d833e1a2,
0x431a00208081141fe04407e81886ba0501ac813c6ae02e082863820619c083861052a18d148863051e19300000dc31418a01d866c38a19a000040c3380182bd866400019b0c90018af6199000034c30c04d1aa864851a18600000ec33619c14686180001c50cd001c26c19f00015ec33214612e86540000070c7804426c19f,
0x454002b21403106c007723103485300291cd80308b40ce13782f872600b00100044ce19800282d801204b19b83e864808a1918174b5a18301d866c38a19a0e6861c39e185082863820619c083861006818d100068c5a4194034062026c19f165064400e18f12e86544b6189000032c30400f01d866c07218201b8628000034,
0x48b00cd1c880284ca0ba001000400a070004812c1fa17f196823464c0601918224b5a18301d866c20a18e081867020e1840e2866839a1870e7861406818d148863051e193100068c590190034062026c19f003863c4be18b12d8624af619900003343140e00e300401fc0020e482b8202066218031c6d00780e584a81fa064,
0x439a1870828638af619906806140000fd0c100101a61860668628196182067860c0000d00c282a08061500cc005c0040010cb85ac00a0b9004812c32a0810c9816467408f195023064605e139865c336192003863caf619913186584b6189000033c306083080000839001007f81183960691af01cc84c0740e3867452c013,
0x1001041c3081030ce041431c0fd0c1040430c0ff0c1800030a0880e6861c20a18e2bd86641a0185000040430c0f10e6861c20a18e2bd86641a018500003fc306181]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 9) (rowVec 5 13) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 5) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 24) (rowVec 6 26) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 13) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 48) (rowVec 7 49) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 25) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 1], Gate.mk GateOp.and [4, 5], Gate.mk GateOp.and [7, 8], Gate.mk GateOp.or [2, 9], Gate.mk GateOp.or [3, 10], Gate.mk GateOp.or [6, 8], Gate.mk GateOp.and [11, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100339__k7

theorem PEqualNP.Outside.V_meta_100339__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435639356757785069539062448128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277173435639356757785069539062448128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100339__k7.upper, PEqualNP.Outside.V_meta_100339__k7.lower_0⟩
