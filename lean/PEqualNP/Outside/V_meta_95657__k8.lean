import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95657__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (22685491128062564489147183444471910687 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (1229782998444217631 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (287249695 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (5407 : ℕ).testBit (tableIndex x)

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
0x40000000000980000000000000037c000000000000000008980000001bd12f86f022400012f00000000000000974000000000000019c1bb0aa054c00000000006e8372000000054800025c000096c4b40cd05300000000000dc096422200000000000c80000db833014a11003180d80300150018014004009000801000c00b,
0x438e000000000038c000135000000000000000000000000e280004d21c413403401041570000000230156067855409600008b899c386054133099400026400000000000000338000000000000000022c000000000000000000000000cc000000000022a0280e101940000000e0845038000013189884c202700000000001bf,
0x44f811e000000000000013d89e8000000042800000000000009e44f027713b057807c00008e89d41a40a905402101060a700000000000000e489d02380000000000000273139046c00000000000002342710ae80000000000ae056c000000000000000027006885684de00013700004da26c0e409ac0000000ac84640d0158,
0x40000001468a3051628a144874851000014380000da0000e880003a0000000000039e28602605841a828514200000000001418000158000000000000000000000000001ce0000a085020000e6800024006c0e602ac1100aa000000023e28004381ac0d4069043000039600002b000039405513f85800000000af834c4fc27d,
0x40000000ef022c3ba000000000000000003700003b829900003580000000ed800000005700007680000000568a6052e296006000011400014a804c11201f0ec87603ae0d5000000000029400000005261d6149000000000014885880001d50000a4000000000000000001d41478000000000000000000028e000074c000000,
0x40de000000048c2ce1660000000000000000000008204005702382ca1e70000000000000091000053a059000059000000000000000000000f3079400029c00000000000000000000000058014800011a08c00000003c829b000000009c03f090878c1b01e20f080002c600002680000000240f00a680001df00000000000d7,
0x400000000000005482a30000000000000000000000000000000000000000b605ac2d41ea00000000002a200001c45420000000000000000000049c0002a005805a400000000000000000000f482bc53e1680000000000000000000024c00004780000001e80000000000000000000024a12414f01c00000000000000000000,
0x400000015800003da00000000000002af000000000000015707b02dc16d15680000002ac1558aa855200000000000000000000000000000000000000000000000000000001540000000000000000054e00000000000000000000000000000000000000000000000000000000f580000000000000a9800000000000000002a5,
0x400000000007d83ea000000000000000015c07d000000000000000001290b9800000000015b85c81200000f980000001710f9000016400000000000002b60f8800000000000000000000000f8000000000001707bc0b40d9000000000017015a81c800016f00000005681280f702c400000000000000002b31590ac4000000,
0x400000009701d058e0000000b1858a00000005e40b6000162000058600000000002f007300000003f62c20fd07e400012d0fc0b0400000000000000000000bb8b00000000000000057e00000005d8258000000000000000015f000009e17515e87dc25612a0ba0af00000000000aec0002ba000000000000015c8000000000,
0x41bc2d300000005a42d100000002f817b1680b3c59c000000000000000009a80000002cd166000059600006e84d000000000004cc00000000004c82620000000b2800000000000001660dc0000000000000098000000012f02e00000002c900000002f4000000036c3f800006d0000000000000000000000000000000002c8,
0x403a13816f8b781be000000000000000000000dc5ba20016e00000000000000000302000000006c0002db000000000000000000000000b40c000003fe0000ff0000000000000000000017f000000000000000000000000000000b680ba00016c800000000000000002fc00009b80583fa2d800005f45ae2d616a84d80002d4,
0x40001820000000000000000000000000000000000002e60000000000000000000000000000002440000000000000000000000000000000017282d40000000000b90000000000000000002f1718b880002e1000000000000000000000001390000b800000000000000000000000080400000000000000000000000000000000,
0x45e420600000001c40000000bc40002f01028bbc5dc0000000bb44080000000000406000000000000013b1760bac000202175000000000000000000000000c180000000000000ba40000000000000126000049000000000002801780000e109d0ba00002e7000000000000000000001c000000000000000000000000000000,
0x430e00000000000000000000bf0000209000000000000000000000002fb00000000000000000000000000000082000000000000000002fa00006180000000000be45f0000000000016c20700000000002f700000005ec2f5000000000000000000000000000000bd0000000000000000000000006141c60001798000308000,
0x4000306182800000013d074800060813c05c063831a00007402581ce211108039800009510780e06060000000630604000107083416e000000000000018b1808830000300000000000020b0c500005fe0000c4800000000000003940002fe00000000560000720bf400000010500a800000000000001280000c40000000000,
0x43260390758000000000000000043a0000000c5c4380000000000000316000086c324000000000062a21a10c8000628313189000000013f10c0c4400000018806440000001878c3832021710b085400000000004f80002141868c30616042000084c00018f18503a8612212000000000030800000000003070000000000000,
0x4000000000000028600011400000000000000000000323191000044e2260ce00003360ba02888941e60f200003c41e019a0a103bc6420b904d82680000000a08c800ea22404c888c63e1990000c7863a0ee0cc000063822200000000002210768c6c00031a1100c640003180cb826043e21e0a003b032c0000ca825c328000,
0x400000000001d80a4025000000017800000000000320070000000000000197051c65a1460000000000000196069046032b195068c00000000000000001a200008bc000000000000000022e00008b40003290000ca00003270d088b04561a019303d8000000000051433e22a19280000000f5000067828819d19203d0176229,
0x42940fa000007800000002300b41f200000003e000000019880000000000d38114000232000000066023119780000000000110000000060010817c00000000000501ee000022008034c00000000b000000005f0000000000018010c0760000000000000000000052429003a0000000000000000000034a0bd0070000000000,
0x40002370000000000000000000000023600000000000000000000204101000000000010007f83f81fa0fc0000ccc0000000a6030035a00000000000f200000008d43581ab00000000001aa00000000000bf0d480000000780000000000000000000066423400003ec0000000d401dc296000000011c0000001198000000000,
0x400000019d0000000000000000000000019c800000000000000006700000000000000000000000066e000000000000000011d000000000000000000003360000000000000000000066a000000000000000000008e400000000000000000c108284102060000000000470000000000000000000000006680000000000000000,
0x469403c06280cc13a0c40190900062049000000000000000002700fc07d03e08fc35c0c30a681ec21a34908608f80a623d0040d2068e34603d0d1400034408581204780c21a1800000010a1a10d04680000000042467e23b19f00000001080088034014000083841867a33c0000000000000000000000033b0000000000000,
0x401e01000000000000000000000000000000028c0380a2050828013e09e0000000000000000000000000000000004980001aa8d504960001a98928000249000000000000000000000000001a90d446a034f1a7092029e1b10d806bc29c247123091448834d1a6090c6962421208000000000000000000007f013008c18c034,
0x4000000000018421c000000000000000000000000001b61ae00004a235b1ad000000000000000000000ca0000000000000000000000000000000006b200000000004a0000000093c000000009020414824e0a886d40000001ac00d400035712682000000000a803243680c80d9800000004a01e806802e0000000d583640c7,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065818821e0000000000000000000000000025200000000000000000000000000,
0x4000000000000000025812b895800000000000000000000000d886c2000000000000000000000000000000000000000000000000000000000009544a8000000000000000000000006c035f000000000000000000000000000000000000000000000000000000000004a6000000000000000000000006bc35d0000000000000,
0x46d03671b30d9400000000000000000000000d906c6000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x44981a303f92e00260a4000027c0305b316b0ab00c41af0858acc6901ad0290ac447a1ab0038abc4783aa08006c41822b511d9eec2120a307b0ed418062807d988c204318070801820a71e023989420634c07300e820e752085189c20838007781b821062b08098741fa61b07e18841fe61f07f0000f0e0a01530aa0554368,
0x434607f25b80ac14800004f80603523542d98b545543680d7842c35a0520d5801c7541001d908dc3620c13dd84241460f61da8300c500fb31184086300e10030414e3c047312840c6980e601d041cea410a31384107000ef0370420c5610130e83f4c360fc31083fcc3e0fe0001e1c1402a61540da40041a90f0869c6ac1a5,
0x434607f25980e414800004f80603523530d38d48b662d41540da435e10b0d681483560071d5040075c2360d88304f7610905183d876a0c031403ecc4610218c038400c10538f011cc4a1031a603980741073a90428c4e1041c003bc0dc1083158404c3a0fd30d83f0c420ff30f83f80007870500a986d00020d3877834a24c,
0x401a4b000582900001a2001027c0301a9125069c4921a512416cc26a2a61b406bc2161ad02906ac00e3aa0800eb046a1b10609eec2120a307b0ed418062807d988c204318070801820a71e023989420634c07300e820e752085189c20838007781b821062b08098741fa61b07e18841fe61f07f0000f0e0a01b4800834a1da,
0x467e7871b400000de36900106a43cc1a50f1869c3c01a30b113040584bb01012e403e0a01b486c41827bb084828c1ec3bd11c8edc4703b506018a01f66230810c601c262508186ac00e0060828d301cc62708206b40a471e02380e820e38007786bc21675208501b821061f07f18841fe61b07e18741fa62b0808000f0e368,
0x41806281b6800076a37611b98a06da0001d90dd46666281b6800076037411b18a06da0001d70dcc46a6281b6800075837208018a06da0001d50dc44767bb1b6000056a3700609eec6d80000d88dbc6847bb1b6000014636e19e1eec6d80003140db46867871b40000f7636c1a09e1c6d000013f8dac6807871b400002f636a,
0x40000a105d82940fe4af06a027c0300a31b70ea86e200015316c834636d19d98a06da0001e48e006746281b6800078e37f19c98a06da0001e28df86706281b6800078437d19b98a06da0001e08df066c6281b6800077c37b11c98a06da0001de8de866a6281b6800077437919a18a06da0001dc8de04706281b6800076e377,
0x4e3c324187801041420c1078e100101090df041c18c42c104002001400302784340f810b0d6945c2d2007004843c01800038f0ca061e0041050834706186217809801000a083002000604f08681ec2160c208481e8a2e1e9003802421e00c0001c7865430f002082c7040141088aac41e2aa1068aa44162a80000848a68381,
0x470620b1c1001412630e00f0cb40e032b0578ca42ce3250378c745364ae05d933417e4cb0d5932417c4c503b12f4460007004843c0185341c0884c02071f0038ea86e23c91c00f1c6fe3c51bf0f046f83b91bc0000b641ab0508e1401010b0de841c18c1090d890a040e008005000c09e10d03e945c2d4007004843c018000,
0x42ee14d0ba890c2e62420b88904f0e3680bd8da80003761398e2006a2791a789dc69c27f1b59e1c6d000013e09e84e82720bc8e1c5cc32c1500ab80684cc19902900000a11c2827c0303c91c0028c6dc3aa1b88000ba05b20d58e1801010d12e041c18c10b1aa84243624201798020014003027945c2d621000a083c70820d,
0x400075238f084420e24611f8e3400606b09f81c419047d13b01bc6d20001bc81b04f01751c6000c0d613f03886cc8fa2750378da400037903609d82e638b00181ac6400710d9121010a06f1b4800070027203616242de38a00181ac27e07106391f42ba06f1b480006f206c13a05c471219503809008f60a60b700102f2247,
0x403e09f00312e02c44af06a06880041af1c7029401a1a914b869c52c1a514a86b40a41ab0039c7808e0a31b70ed46ec3aa1b886c46de3ac1b90000ea64b11c781885660a2156828055609f154827854e09d15888f455e23c38f011c56a3703dd8db000075305206bc71c00109d8d602860330a080c827e03109e80c028a23a,
0x472009f028868c0164b11c781bc6d23ac1b906c46de3b71bb8000ea616f1c9800014202c052804c9801e625c878414636e1de8de876a3760000278352392000028403e0a501592e03c04b60ef028c6dc3b51bb0ec86ea00004f069c722000050808014a03925d078c9641da0518db876e3771d70dcc00009e0d28e400000a1,
0x40e20111bf813096e02b1c4010098001d0520e3835c0020d48e4834e3910d6814835600738f011c34a39004f814434600b2588e3c0de3691d60dc836236f1de8de87643750001d4c2e639400181ac1e206d04b921c15247c01e8de40ac0710088e080ae4ba010829071c1ae00106a47241a71c886b40a41ab0039c7808e1a5,
0x46d217b1b50ed46ec3ae1b986c46de3ac1b90000ea639601a89e448c27712289d448827d1a389ec68a07100889cc71037704492bc0480a41c706b80041a91c9069c7221ad02906ac00e71e023869472009f028868c0164b11c789fc6d67871b40eb06e41b11b78ea86e20003a985d472a00303582e80da074246834c904054,
0x46d80001a18dd856239419f1d4c72c0001248e4c4747531cb000028a38f19e9d4c72c00001d8e3800606b04d01b41d848503411f810817000205d472a1731ca05bc7263800268dec0da07100892e00264b301c829071c1ae00106a47241a71c8869472009f028868c0164b11c786ac00e17703c86b40a41791a31c7808e06f,
0x427a03023d82088fa15d24004740de3693c38da0f7636c0a28e3cea639600008fc2e22b11cb800014202004f851c97402825a877414a0801a482d88980661a703a007804822985582740010a180cc27e0310a080c827a0300518db876e3771d80dd028a38f3a98e5800023f0d68e5401c2b300a86bc0365b20fe1e1c6d07bb,
0x434a390050852c13e07515385f4b700b32e80380b6a05c159003836236f1d80dd014636e1e48e007583723c38da00001ac1bc0e546fa1ae1cc000c0e231803683b40d60381bc8b646fa0b315900386ec3942da8b60b721fe0d7806c6920b6226019868a188224019468402a01e012088e06409d000428603309f80c4282032,
0x455609f154827854e09d3dd8db076a37615a8dc00002b01c006bc7300a2052804c56406225c813455e0a1156828055609f154827854e09d0d70e606f80ed1ca05187021991bc8c5cf7636c1da8dd856a37000006b08f848124212645605882c001b47321fd15700d062a08a0d5000834607f25a80e81480000d48e4834e391,
0x425658902d16741ba27c0078ac472e17908e12603aa485034120023a47d0ae91ec10434d073914009436107511902363450c411200ca34201500f009044703204e800214301984fc06214101904f40601ad1ca86c46de3ac1b91e1c6d006f1b49d4c72c1451c7800047e1711cd028814a013159018897204d157828455a0a0,
0x42ea27c1a482d889806601e01202740010a180cc27e0310a080c827a0300b88e682de0850b981a42f636a3a98e5828a38f00008fc2ec4842408e5c0041a91c9069c7221a51c806ac70c1a31b6827c0ea2a70be97442725b300a96d40b82b200706bc7303950a28e0413437701c0de471206a00181b473207106389d45a0581,
0x47360020d58e1834636d2d98054ba21391bb80e072a14523d829cb3a0dd0ba00104f800f1b083a88c811b01e01202740010a180cc27e0310a080c827a0300d68e542e239a15900382de0850b981a434a3900d38e443523920d88dbc2f636a3a98e58f0e3680a28e3c00023f0bb06b854c2b0035921013c1781cc80102f215e,
0x46d43ac1b91d4c72c7871b4051471e00011f85d835c2a615801ac90a38600106ac70c1a31b686c46de0000d606b854c5d00d206983505b21cc8e6413e1480bc8e6cb7217f1be8c6c90239703883c056400e1d80dd0f0e36800008fc2ec1ae1530ac00d63802420e1c70e27d1a889ec6a02751a689cc48e7871b400000e0179,
0x490a38600005d835c2a611f8ac00d639c00205cc10616f05311e807037600a96c87321a91c9069c7221a51c8027c0ea5b502e174427237910e8e5428a58109596741ba27c00785e423c1750350d341ce4500250d841d446408d8d1431003c02411200ca13a000850c06613f018850406413d01806b472a1711cd0ac801c17b,
0x4b9c0df1be8c746ec0961c9068cb0a1f72bf0138b3417b13e003c0d80030bc8e6c6920b622601986bc21b231846868402a01e012088e06409d000428603309f80c428203209e80c035a395159003836236f1d50dc414636e1d80dd078e37f3a98e580de3693c38da028a38f00008fc35c2a615801a89000701c30e1c70209a,
0x426817400209f001e17912681c070c4811cb85cc0d216f0428d743224600ae00f009013a000850c06613f018850406413d01806b472a1711cd01ac73817b1b51d4c72c1451c7800047e1760d70a985604841c385f061e08815700d03540020d181fc95e0240d48e4834e3910d28e4014800004f85201422342dc85fcb64136,
0x46de3c71bf8f247003aa1b88ed46ec17b1b501bc6d27871b4051471e00012308fc2ec1ae1530ac073c1fd15700d062a08a0d5000834607f25a80e81480000d48e4834e3910d28e4036236f1d80dd014636e00006b035c2a62dc828013c39d00205cc36616f0d905ec6d40000b805d82e817813909d80e239716609e0190599,
0x428c498148828408616e00217381be5bc01b16e016617313d8e483463800770df01da4801c301b00060711cb89dc59627316516682f659909a09f001e17908f05d40d44841c381ac73834d073914009435d0c891802b835e10d80f009046308d04e800214301984fc06214101904f40601ad1ca85c47342b20071d4c72c1b1,
0x40601ad1ca86c46de3aa1b8828c6dc3b71bb8ec06e81451c79d4c72c00012308fc2ec1ae1530e1802820b1c1084471a20f127883449c00504984180105341c0843421c10b0868424192213008043c01832b0578c3803c32d0381c7c00e1aa00106a43b01a70eb86943ac1a306a132c3544cd0d612b800c09e1ce97401c0394,
0x4b661351530e1835a3951d60dc814636e0d88dbc76a3761d50dc4f7636c000091847e1760d70e1c2f830f0440ab80681aa001068c0fe4af01202900001a91c9069c7221a51c802840be09f0a416f85bc5b90ff16c83f82b01cf0d2416c44c0330d381d04530ab0d0805403c024111c0c813a000850c06613f018850406413d,
0x40480a40510ac80c42b100d8abc1422ad0500aac13e2a904f0a9c13a35d0c891802b834201500f009044703204e800214301984fc06214101904f40601ad1ca81bc6d27531cb0f146fc3aa1b89eec6d82b51b8051471e00011f86bc70c00d258002c1480000d1000814204304f806035624b0d4892834e2490d28920b78180,
0x43ae3aa1b8800034e39000302787204af0eb0ea86e20000d28e780000a10d5827c28e4ca05792d43b80a31b70f1c6fe3b01ba000065631405206ac738000050807c13e00625c058895e0d40518db876a3761d50dc40000a40d18e6800606d04b01ac45c57e027166426827c00785e47363900f40ddc11207100893203524af,
0x421610d08483244260100878030e3e0790bb0e1c35e3860d68e542740010a180cc28203209f80c427a0300d88dbc3523910d28e7834e3901d60dc8ea63960a28e3c00024611f8e700041ab1ce068c7341b11b786a47221a51cf069c7200000d606b86563140520e4800c09e1c912bc3b03aa1b8800035239100302787224af,
0x421639f1021074372002005042001000509d04344b410b12c800062800818c801821c10620c8e342744180528010014106004000c5f610d131042c4c2109130000062832b004001821c42e1c3800834600b0d5828c96200d0520e4862a202195061801010c105005042238d107893c41a24e21780988300a5083002021a10e,
0x42120cc20c8e3420e0262170e1c426010087803000e00918c035c0120a319505a062a08a38f801c3540020d1802c99407825c004c96a03a258803436236f0d48e4434a39e0d38e4078e37f1da8dd87603741d60dc800024612086b83580a51d0000427a06009d843427e0c30a083102860c50a28e3cea6396000091848271e,
0x429820c00a08446b620f1ac84f000213b064882c0f442d0df109822413f0618504188143062884c02071f003828c6dc3be1bd8f146fc1451c79d4c72c00012309041481ab0848e8800213d03084ec21c13f0618504188143062851471e7531cb000048c24138f0434742014108826c41e07d10681f041607b086002021639f,
0x402071f0038f247003b51bb000035641d21880201423a5038133417e32c0c38280000002005027c28e00509d12d43b800700494d07022130081c7c00e3c91c0028c6dc3b01ba00001481ab20c90c40103141d20e4862a20219506180001ae0d6029083242e0048e8c00009f07c828417c4c30b293202ce3230c28ca0410008,
0x495c00604f00001423a510584300123a321806fc85e02620e06e08300a5209843c20c0080848e8821a3a10858e7c426010087803000e00938f801c3540020d18e6814a3a00d38e4034a39e0d48e4436236f0518db8754371000090448c1ae0d60e980140030c380145e032d0380c643c44cd05f92e403e00700494d0702213,
0x46980e51a1838c14636e1da8dd8754371000152835a0a422311440723a7000028403e09f05e12e007c4b314c0d3012a34717f80f047e4510aa112822a0a31b70ed46ec3ae1b99d4c72c00012086b414813d1d1005042216b10785a841a16900008484145171d0005042216b10785a841a16928b024400800a001817461c01e,
0x42dc03b1c70ed46ec3ae1b9800047c2410d68e880000a105f827c00c4cc15092bc02436010e0d0c05203600280e474e03d00b1190236450025111c0c813a00084f474454b15615a057213f0618504188143062828c6dc3c91c00ea86e203b1c7051471e7531cb000047c2410d68290750000050807c13e00625c00f895e012,
0x447e39c0bd8da80de36901d8e3828a38f3a98e58f7636c15a8dc078e37f1df0dec77a37a1db8ddc7603741d70dcc00024612080f07520030368c700d60b82c204b0b1205a1a40c0069a0940378da40005512aa0e040e037c13e913406e3a800280dc1280391050d302403470ed80f41004b800992cc0720a41d415383d8555,
0x46ac13d01c001406e3a8226019827400109e88fca9c1ec2a80ac0aaa16e2af07c827e0c30a083102860c51c00e606f606d25980e46fa0d625a80e870405725d0084710040260007471606e261811872412626501e04f800f0bc8e6c0e20110520288564062156828055e0a1153827455209e155827c56201b0d70e9835a3a2,
0x471e7531cb0edc6ee3aa1b89eec6d82b51b8000048c2411cf8e1c0122e9217809882e25808300202120c90868e8421639f087803000e00918989e862a0d21950584e3e0790bb00102e60d30b881a02ea1cb0b782a490219723f8c689180ba242026892c1a224303c40d40030368510b041762c204b0b240b21a3082869018a,
0x46d03ac1b90ea86e200001e8ddc14a3a100181ac1e406d04b162c0e657e0270d3c27834201511481024470e084f000213b00b00f075227c00785e473638202b8ddc11207100892e80424af01202901442b20310ac40362af0508ab41402ab04f8aa413c2a704e86b874c1ad1d1050c18a14106204fc18623f1ce01bc6d2145,
0x428203b0a180887923801e38dfc78a37e0bd8da836236f0d48e4434a39e0d38e4076e3771e08df07643751d50dc414636e1de8de8f0e3680a28e3cea6396000091848603d0bc01b44fa3830d70e982f830f0440ab80685b209b06a80042b2007068c0161af04486b41004b100692bc0481b11b786a47221a51cf069c720787,
0x497605e2628528b7402f25b010895c00604f00001420452df0070b900902e200b856400e2c381c8696037227014c7101432c804b86a804122c819c7181a02ca04c46b019022e834034639a0528e846ec0962bf013868402a223809c2de0a90ba872c90c19a2c581cc69e13c229033c27c00109e806448239f09d805847e39c,
0x4216251001813c4200141078e10a2e3a01068e0c416382002824c65a07019582bc65216726686b09961aa26486a0ba00e02e7037cb981811ca051872422f1c8068493029224b075092828e0b90010a683810bb81ac21a0ca109804021e00c00380242e227e18d823064a06f1870078e3e00724105003540021bf006835a023,
0x42860223a98e5800024612184fce3c30f1920c806341061d4002800a183001817483c153209829000030f0030c680101091c200202121bb08586f4848206214081c00032419004382181060048dc00c42b30510ac40362af0508ab41402ab04f8aa413c2a704e8ad46e07bb1b600001481af1c1802020e0c608486c401000a,
0x40ce3580c811741a013e00084f40322411cf84ec02c23f1ce050407614301105ec6d41b11b786a47221a51cf069c7203c11be0ef46f43b21ba8eb06e43aa1b8828c6dc7871b4051471e7531cb000048c24301e85e00da27d1c2005042225110788f841a1ad10583082140080848e10012370003802421e00c109804021a0ca,
0x41583210468c940de30e00f1c7c00e4820a006a800437e00d06b40464c50a513041f05ba01792d80844b002892b800c09e00005cc154171043828408a48702817201205c40170e0c74c2b200706bc7061a31cd029474238c0d00e2028637604b1650262590097161c0e457e0270d080544470138d2c06e44e0298d50082459,
0x48601bf20f85488381b818d82309760201db8ddc0000a10d5841c728394158003c6ee3a10d68200ea639600000f468617813e029475200f1588b6835a0232dd00bc96c0423a98e587643750000d282f027c04f8e9801400517b002430400302e9090222414031904c21e1061d40c6c23e176002001c0121750e485bc2be310,
0x427a0191208e7c27601611f8e7028203b0a180882f636a0d38e4034a39e0d48e4436236f1e08df077a37a1db8ddc14636e1d90dd4f0e3680a28e3cea6396000091848603d0bc01ac1483aa0078ac45c21ad01f971408a4c101602800000a51d4827c74c7531cb0ef46f40a31b7000007a3431a50d542f027c1d283880103a5,
0x471a0901c480b835a03f2e4869c98a0762e2811498202c25d8080140000153860013e02f2e884e4b7a2dc2dd806856400e0d78e0c34639a2c804b8b281311ac06408ba0d01bf8260b0e0721c082e0b1205a1a6839c8a00ce1ca8514b3a0dd13e0e946a804122c819c696037227014c68402a223809c6c20ea232072027c001,
0x48a40cf09f000427a0191208e7c27601611f8e7028203b0a18088f0e3680d88dbc3523910d28e7834e3901db8ddc76a3761d60dc828a38f3a98e5800024612180f42f006b1d400102ee0a80b9820c8f40381878ea02e21d10ba85802de2831bb005464a06f190823463608c0838e50e3e00724888a891a3232d90e64354002,
0x40322411cf84ec02c23f1ce050407614301105ec6d406f1b4851471e7531cb000048c24301e85e07540de2df84dc63408b15700d056400e0d5000835e04d0d1802c35a08025d008497001325880341483aa1c082e07060f22c4816869a0e72280338b1607313e0e946a804122c819c696037227014c68402a223809c69e13c,
0x401420b1c100141265341c08cb45a432b1678c383ec213008001c01227a0a780242a071f03c85d800817506405cc36617106385bc36407000181ac75027909509dc2522750b989cc57606d1c216741ba59b0bd15f809c27c1d28d080544470138d2c06e44e0298d500824590338d7c62c4621390d841d44640e404f800213d,
0x455c0342df84dc354002159003835a1d90d1802c35e01125d008496200d0d88dbc3523910d28e7834e3903c38da076e3771d60dc80000711c10d1414a3ab048945c740004005082c218007004884c02000302e904c21e00038f041c61e0081d50e102f03aa000091848603d1d40e6c0e224d00000f42f2384027945c740002,
0x47563440721140094448032911c0c837f04c8e0c44a13a00092083944860e604f42ae34a0c58d3827645810900e000a037074952c2d855205815581b055d058850407614301104fc13803d1d401c07360a31b70ec86ea7871b406c46de1a91c8869473c1a71c8051471e03b1c71d4c72c000123090c2f23551d6037863408b,
0x495c00604f00001420452e200b856400e0d78e0c34639a0380e6c8300a52178098e3e10608784408280630d88dbc3523910d28e7834e3901d50dc414636e1de8de8f0e36800005e47121070520eac7280a0000041801009f017843421c10b086842419210f00616ec03471f0038ac801c1aa00106bc7061ad1d3868c7340a5,
0x465416818a82280120a30d5000835a0ad0d1802c35e01126501e098001d25a80e896200d0520eac00e00938f841821e11021780988280631c403d091a1ce0380e6c36236f0d48e4434a39e0d38e4078e37f1de8de87603741d60dc80001791aa041c75a3aa18700780123a30d5000835a0121a184708f60eb1bb0054b64018,
0x42bc487112920033038209b8df41665be06f16e473a31a0458ab80682a712586a80042b200706b415a0a100f868c01609f00306bc0224c000e92e80424b800992c401a4af01201c073603b1c71eec6d81b11b786a47221a51cf069c7207871b40ed46ec3aa1b88ef46f43b71bb8eb06e40002a8155c0781791aa0294756387,
0x41e848d0e70d547580701cd954456255205815581b05610b9050407614301104fc13803d1d4051471e3c11be00ec71c1b11b786a47221a51cf069c7203bd1bd0ec86ea3aa1b8828c6dc7871b41d4c72c000123090c2f23af004043421c10b086842419210f006000048c1420831c782763ae00280e42760371058d3c398348,
0x40f410800400246e010d030842c0c013c00084ec75c32503793142945c80480e3064e491146084c02010f0060d6442c3210469c7c00e03600286a80040390c586b402434b0e50d0c23848304c91ec1d637e00d0dd802a4c107c16e805e5b200c12b800c09e000028408a5c40170ac801c1af1c1868c7340a51d5841c75a388,
0x4ea63960a28e3c00024612186ac20c0a41d200280062ea0028d68a3a2a310700506283a4106853000e00910980408300cc218044c41607a10886d42100080868184216060087803027800109d8eb827e09c01e8ea028203b38f801c2860223a98e5828a38f00009184861ab08302900103ab00a08342982110da883c4a020b,
0x400213b1d7050407614301104fc13803d1d4001c01210f0061c7c00e3b51bb0ec06e81451c79d4c72c000123090c3561061d5800013e0f905080b0986165260023464618519008180103ab21286ec84c112084002021a061085818027800109d8eb827e09c01e8ea028203b0a1808821e00c38f801c14636e1df0dec77a37a,
0x403c4b002892b800c09e00002947480a11ca10bc04c414031841875671f0038eb06e43aa1b8828c6dc000123090c3563ac1c38ca82d031504500241464ca03c12d4074007004843c01871f0038f1c6fe3b01ba000035642e0528e9071a31806b8c5411400905192e00264b501d0290748418066042001010d030842c0c013c,
0x40504af0090d3831a343014828c6dc3b71bb8ea86e20002ab91181481ad22980dc76000005088c013e00625e079095e0121a80c1068602901b00140723a722a07108a004a0518db87723781d50dc407638e0001528ab203c223029035a13b1d6800427a1c109d819028a38f000050028413e2238eac3040081d50c4015830e,
0x475c3730001570ac61780d5029427a0391d6800013e00605082f895e01226402b86860e31ae0c5007000501b8ec08a408109e00042763ad0d6000835e3830d18e6888e3ab0518db87543711e28df807638e0a28e3c36236f0d48e4434a39e0d38e4000054a2ab9564aca1400a100f027c1aa0520ec40000a1010027c00c4ba,
0x47603741d70dcc00055c2b0158c0781780d5029420e13d1d8000c0da22003583ccb041762c8816c4f800f03880447100401bd81b456201b0d7000835a08e1aa884868c1891ad04f8966039260007498e0770d1802c96200d22504548b21570378da4ea63963dd8db036236f0d48e4434a39e0d38e407583721e10df477a37a,
0x435a0ad1a688386b22161aa8c2006c00501c8eb48b2157228855096603925a80e896e02b25c004c97e0f726000749880fa0d1802c96200d20c0294848111003802442601038f841821e11020a018c2f636a0378da4ea63963dd8db036236f0d48e4434a39e0d38e4007638e1d60dc878237c1de8de87743791da8dd8764375,
0x4a3a2eb001002841610c00284e80120b518c021864828a18a834864004b0bb00102e60540ba82ac2e20840b780f4920326246067490819924181d091614224083b48fe0ec23e825c0d800303583ccb1205a2ca84c0b2205b13e003c0e20111c4010070004d1bf81307181241c384846fa0d61bd81b46f2056158806c35c002,
0x435a0ad1af88686aa0e925980e496a03a25b80ac97e0f726000749940780d1802c96200d0038024e3e1060bd8da80de3693a98e58f7636c0d88dbc3523910d28e7834e3901d60dc878e37f1de8de87743791d90dd47603741d70dcc00055c0bc06a814a42521704388c40371d900504222a51078a9c41a2a22900bbca582f9,
0x47603740001570ac05630a0050807813e0bc06a814a1071d98e1c0120b5195058462a0d2190012c2ec0040b981502ea0ab0b882102de03d24b0cac91819d24181d091614224083b48fe0ec23e825c0d800303583ccb3617a2c8816c4f800f03880447241261c401006fe04c1c384846fa0d61bd81b46f2056158806c35c002,
0x435a08e1a406286880e41ad04f807000501b8ec88c611a226019889006509d000427a3b00038024e3e106087844085e026212044482806325a80e8978231260007498e07726501e034600b25880342f636a0378da4ea63963dd8db036236f0d48e4434a39e0d38e4007638e0a28e3c7583721e38dfc78437d1de8de8772378,
0x434e3900a28e3c7583721e10df47723781d80dd000024612180e470e38700482d465416118a834864004b0bb00102e211d0b780f42e61d20ba873492c1a224602e890219723e887892622c24408980d40030368658b2c0dc2c204b0b0017513e003c0e20111c9049871e1251c401007081e51be83586f2056158806c35c002,
0x47081e51be83586f2056158806ce3c3ae22601988900650d700082740010d6823827a3ad1ad04f896a03a25e08c498e0770d1802c96200d0838ecc1483b12b207d0ab01ef2ab0360a9616c0d58eb02f23af09f827007a3a80a1808828203b2b107ccac21722ae82c42f636a0378da4ea63963dd8db036236f0d48e4434a39e,
0x41b054b0b6051471e17b1b501bc6d27531cb1eec6d81b11b786a47221a51cf069c72003b1c70ef46f43ba1bc8ec86ea3ae1b98eb06e43aa1b8800048c2431d680102e211d0b780f42e61d20ba873490219723e887892622c24408980d40030368658b2c0dc2c204b0b0017513e003c2ee0791a406286880e4038804471e125,
0x412e47b0c981b000606b07996440b627c00781c40223880200dfc0983870908dec0da37902b0ddc1122b100d86b80041ad0568d541d203600280e470e1071d9868c0164c000e92fc1ee4b701592cc0724b100692bc0480a41d886ac7581791d784fc13803d1d4050c04414101d95903e85620f995842e455d05895603de556,
0x448239f11f8e7028a38f01d8e382f636a3a98e58492393000091827c14001c0dd86f037a1c30e286fc3830bc09f40da3870a60830028009049083c4a02110da882c0f4413052042001010d030842c0c013c00084ec75c213008043c01830f0689c7c0f217600205cc0a817505585c410816f01e920c0e848b0a111fc1d847d,
0x400a2e8004824883e15220a018c82610f0830eb863406b09d000490c19a09e871cb1607300380248b62131a7863061e0d118889e0e3e07901b00142ec00401e80a82e60541ab82c82ea0ab0b882102de03d1a181389060742c9851091614223f83b08fa09723d864cafe0962ab8164abc08f2238eac286025122005c4863ad,
0x469a09401b001407a3a82aa81c44880171218eb448239f11f8e700de3693a98e5877c37b1dd0de476e3771d90dd475c3731d60dc87543713dd8db049239301d8e3800024609f05000701ac0d78eb000213d00c84ec02c143012891002e2431d6890473e23f1ce051471e7531cb092472600012304f828003d1d40028006205,
0x4afe174159003876e3770518db87923800d88dbc3523910d28e7834e3901d50dc4f0e3680000d0868834e0d606b80d627d1c382e00d40032c481680da38713e003c71606e1c384847040571bf81306f606d1bc81586ee0890bc8e6c98604625f83dc97402125b80ac966039258803495e0241c00e600e20110520e0c56201b,
0x454e1802d98b5cba02e72df8b74b7a2db158003c13e3a61db8ddc36236f0d48e4434a39e0d38e4014636e1e48e00ea63960000d0869434c1a70d843581ae0bc09f07300de18d022c55c03425d0084148000050852c3540022e80e6434636d15385f413e0182df84dcb6a05c2d980547060f21bc88746ee1922c581ccb0212b,
0x432838300e0dd802a5bf02f16c803009e00002946da31a04586a80041a314d0ac801c17b1b50edc6ee3aa1b8828c6dc1b11b786a47221a51cf069c7207871b400003581ae0bc15f80da5c705012ec7322e3191859855c034261811877c37b000171c3560a51b6837863408b15700d09740210d500081480000d18db414214b,
0x41205c61720e5065a3920d18e3034038a0a2050c04a24400b890c75a2411cf88fc7382b20070f247003c71bf8ef86f63aa1b886c46de1a91c8869473c1a71c8028c6dc3b71bb8f046f87871b41d4c72c2491c9800048c13d0d606b82f057e2c99654b3659d0368db400817708f85d414e17304185c410416f053121c0a047a,
0x469034a1a60d3827a3521ab8d646be3610d606b82f039908904200104270c2841c18c008005000c09e5171d0082c70400504994d070210d030842c0c0213008043c0180070048cb40e032b0578c882ca30e00f1c7c00e4cd0d6132c3544c207c92b800c1aa00102780001a31cd02940424bb1cc828434e5d007017381be5c8,
0x40264af0120df03303760ca829072448113e91ec15032a1670c5458030f15e09e829e1761cb85d419017106381c000606d1b689e41b227716089d457c27315e81ac70e59c16996682f6594098964816458f06d161c0e45850fb960c57e58109595fc2e827c1cc0ac801c3b51bb0ea86e206f1b49e1c6d00001230d08688346,
0x4aaa0711a78630aae0591a98c188ae2691ab084c8b41c72af023c6b018f22e0564ac01281af0c548c42712b30ae06c021c23209cc06c00501e8ea0ad02ba122005c4863ad1208e7c47e39c1df0dec76a3763c38da049239301d8e38ea6396000091827c14001c04f435836d1ce8a9c26a0a100f827c00c5b805996c826c4b8,
0x476a3761248e4c07638e3a98e5800024609f050007013d1c38e7413e149050810c54e1352e382d0b780362dc02ccb641361c583d47000f01be06606ec1952470a1890a11e24085788f62740380e6c2f0399159003835e3ac1a180a488e3ab0a1809468a2fd2a68ab868e2fe2a78abc69220b2a88ac869620d2a987b469a094,
0x414a39200002840ec09f00302940264c409192bc0244b9090028c6dc3c11be0ea86e23b51bb000068434c1ac86b46da00005081d813e006052804c98812325780489721200d60db46b018f22e0564ac01281a180a488e3ab0a1809469a09401b001407a3a82aa81c44880171218eb448239f11f8e7014636e1e08df0754371,
0x44880171218eb448239f11f8e7007a3a81d50dc414636e0d88dbc3523910d28e7834e3900a28e3c07638e3a98e58492393000091827c14001c0e6004c1061d710b874871f00386a80041a300592c401a143012891002e2431d6890473e23f1ce06c46de1a91c8869473c1a71c80eb06e47531cb092472600012304ec3581ae,
0x441607a20b06dc8260a400380244260100001c7861e3130848e483040081d510500c600038f0c3c6221071c3807895c0061878ea813c0000048e8c14239421780988300a50830eb8e3e0070d5000834639a0528e4835e3ac0d68db46b018f22e09b827400109e8e1c69a0941a180a406c0052aa81c4ac01282238eac286025,
0x427800109d8eb82123920838e1c21e00c18903546200ac1870078e3e0070d5000835e38305280903460d425902f09600512570018286025122005c4863ad1208e7c47e39c0a28e3c36236f0d48e4434a39e0d38e407543711d70dcc7583723a98e58492393000091827c1400d6027c7320910020028a2e3a0004880400605d,
0x400a18319681c063608c26682fc9760200038024a683811098040e3e0071e48e0076e37700006ac83e431004028474637019281bc64208d004002898a07626080b000a0910018174140000187007814a024003802421e00c38f801c78237c1de8de814636e1d50dc400009e0d5841821841228b12bc73a0080868184216060,
0x41144b800992d40740a400002847460090490c3c1104af1ce945c74020b03d10c022641e0a99060198413052042001010d030842c0c013c00084ec75c143012891002e2431d6890473e23f1ce001c01210f006084c02071f0038ed46ec3b01ba028c6dc1451c79d4c72c2491c9800048c13e0a002783561061d40028006187,
0x44863ad1208e7c47e39c0a28e3c0de3693a98e58f7636c0d88dbc3523910d28e7834e3901df0dec76e3771da8dd87583721248e4c00024609f050035839a00106bc7061a31cd06c46de1a91c8869473c1a71c800003581aa0520ea00000a51d2028472842f01304187500a31b7000027c14012302783563ac1c68c601ae315,
0x4ea63961248e4c00024609f050073200109d855827a1542290c0c8a02101a701cc69805a2c503c8b100b8035000c0da1442c902c84f800f0bc8e6c7040571c0013471606e038804456201b0d7000834600b261811897402125c004c96200d0520ea03563ac04f8e64aaa0712ab81642860251ab04f40703982af023c488017,
0x476a3760518db8f0e3680000d346a43561ad05e06a80a425f0e600000a100f827c0884b801f12fc0b00a31b70ed46ec3ba1bc800069a35205206b46da3a7228084014a0f71a60db497c29c0d60e686860e31a90c1c6b030e01c0e6088e3ab2a585b4aaa0712ad07c0ac01280a180944880171218eb448239f11f8e70774379,
0x42e20c700005e04f027a13909d84e80711cd0e5c2ea0c80b8831c2ee14f038000c4f62c303685044ea12f13b84c84e6179035889c4f20d92c405e0b260db2cb84ccb2205b2c783684f800f1c304e070203615887fc6321e22e10cc0b7a04325c807c14000004f811056400e0d78e0c3543a80d68db40de3693a98e58774379,
0x411838101b0ac43fe5b21c2841c7284cd05f932c3564c503b13040584bb01016f40862b200706bc706007004843c0185341c0884c02071f0038c782c64be1cc06a87501ad1b685ec6d406f1b49d4c72c3c91c00f1c6fe3c11be0ef46f43b71bb8ed46ec7871b4000069a3521ab0d682f0354052028472e3970bb853c2ea0c8,
0x483c0e2000043864e1060840c6801238506684306e041e0710020014003027945c74020b1c10c3815017600205d414e17304185c410447a01c01a80060711cd05bc71406d0a089d425e27709909cc2f227b0fd89e41b25880bc164c1b659709996440b658f06d001412627c0078dd802a32d0380cac15e3250378c8411a31b,
0x463c16325f0e60426010087803000e00938f801c3543a80d68db456400e0d78e0c76e3770378da4ea63961e10df47743791d70dcc7583721d50dc414636e3c38da000034d1a78d486ac35a0bc0d501483ae02e904c19600200504280100050c1843419a000003043861e1060840c6801041f1d6002021625f08683348562fa,
0x441a07c10581ec21800808586e883e3ac0048e1463608c25d8178b7c01c1c102e40d80030388e684ea12f13b84c84e6179035889c4f61fb13c8364b1412d2c9836cb2e1332c8816cb1e0da13e003c2123920838e1c64c1e71c304e05622df18903546200ac187007898c2332e106989640bc258014495c00604f0000142397,
0x48a6267228855488e1140378da436236f0d48e4434a39e0d38e4078237c1d60dc8ea6396000091428239707981a800638817101c47342b200717105c027b0fb06bc1423200b20c3c1102ae01a12bc0484c000e81bc6d27871b41eec6d83bd1bd0ea86e20000bc02944e45902bf89e04ec27403606ac6da014108826c41e07d,
0x46da19f035000c718124038804435c0020d58db40da09613a84bc4ee13213c8364b2a1302bf0138b260db2cb84ccb2205b2c783684e63880d1802c4f83a91bb8e8435a08026203e896200d0520eb86b230f1aa8c2868402a0bc8e106b63121ab88506a62111a703a069809501e0d248bc15b22e09bc8b426c22c04608ac1c5,
0x407638e1248e4c0002460d505e0b2c38800280dc62003909f158856e45e0ad00f407813e1cc850472e24400b890473e23f1ce090c75a03b1c709247260001230d6870801b0d7000856000f0d682384fa0dc26381dc34600b2588034f7636c0d88dbc3523910d28e7834e3903a98e587583721e10df40001aa0bc165814a35b,
0x4282397122005c48239f11f8e704863ad0518db878a37e1d50dc407638e1248e4c0002460d502906da0be05000009900ae04f8e986b82181a5883406c00501c8e9c3583a80528db44fa0dc2a585b4aa61ed2b207d488e02722803388c011901e80f027c3990a08e5c4880171208e7c47e39c1218eb46b43841e28df814636e,
0x422441d0dc842001010b1cd0000632321003043821832218b04180103a1005000c5ea00510190944bc41a0a8800064200618b002021639a004042c3741090a9800021c10c083107873000005082f813e00626402b895e0121ae086068602901b00140723a70d60ea0a9616d2b207d488e02722803388c011901e80f027c399,
0x47583721e10df476a3761df0dec77a37a1e08df07643753dd8db049239300009183541781d4805041e2a41068a984221ea28f8bb0a562f82910bc800800a105843000e009109804000620520f854800071e18d8c8862c1070040e9c3080081d0907873000018c8c6c64200608704306443160830e6801400517b800c408426,
0x48ba0d001e80f027c3990a08e5c4880171208e7c47e39c1218eb456201b03880446fe04c25b80ac71812426203e871e1251c4010098001d1c581b89860461c001349700131c1015c35c0020d6823898e0771ad0e1034600b25880349740210520db407638e0bd8da80de3693a98e5876e3770d38e4034a39e0d48e4436236f,
0x448c1aa1c40bb40103a720d896c20c39a18b815464606c241888c91e2292c305dcb240b21a50c046ac13d086832821e00c0038024070005190012c63406b18c0218e3e07901b88542ec0041ac04c02e60d30b782a42ea06a0b881a0b2819f24602e890c0f124202680d400303688b44f800f2cb0e20abc08f0a1809489c053,
0x498001d25c004c96e02b003802421e00c0868328e3e0070d50e2027c3990a08e5c286025122005c4863ad1208e7c47e39c1df0dec77a37a1da8dd87643753a98e58492393000091814a36d1cd85e075207100886b80041ad047068c0164c703b92c401a0a41b68d687081b11b786a47221a51cf069c7203c21be8eb06e4000,
0x400024011f09184843a1004042c38010908990c47460091b810787303250378c8411a1071ca13140ec4c1016043c01810d0651c7c00e1aa1c404f87321411cb850c04a24400b890c75a2411cf88fc7383c11be0ef46f47531cb092472600012302847083a1083809864616619005906300d718b877c0120a32170e90986046,
0x46da0910020028a2e3a00048bb800605d1058308834151209832c2140080848e4820e38718b0a646240d518802b061c01e25b01089640bc258014495c00604f00001423840528db421a0ca109804021e00c0038024e3e0070d50e2027c3990a08e5c286025122005c4923933a98e5814636e1d50dc47583721d70dcc764375,
0x473800a002824400605d187007895c00604f0000a2e3a00508e8c4160c221807008260cb0038e207543710518db842639738f8e100001ab052107c01010b1c08e0442639700014d073201038f8e100002131cb8030e3e384000043c72600938f8e100000071c40d1048c36d0001c7c7083a11218eb448239f11f8e70000246,
0x470810f1c980003560a4083043073e0bc04f0e749660d52570220a2e3a0189880461c09210581e882c1b7209829075c3731098e5ce3e38400006ac20c10c0048424702392189035461c01e25902f095c00604f00001423a3218044c2100080858e0483c39838f8e1075c3731d50dc414636e0878e4c0001ab0520418218008,
0x43560a40860e7000009f02202840404bf0b192e811831f17a0c681c400804d884002820f03e88340f820b03d90884ba41f066828c6dc3ba1bc8edc6ee71f1c2084c72e0000d5829021a3811ce92b811009f119945c74030e049131c3ce20b061104c1963271c284280101091c08c6c3080081ce10787303c21be884c72e71f,
0x4646166190059063408b18c035c62e1df004828c85c3a4261811898001d25d008497001325b80ac1483941098e5ce3e3840878e4c00e3881df0dec77a37a1db8ddc76a3761d90dd40001ab1c08e7021a38100006ac1483941c38c4015830e00f12c00a24ae00302780000a11ca041873e0a31b70ea86e23ac1b91c7c708000,
0x42f636a0000c3c6ec3781bf0e282f006d1ce001406e0e901c8bf06a80ad1a18a5007a080257809098001d2a50ab461c09220986d8aba1f119082d401009b108005041e07d10581ec41a07c21206f007638e1230db4e3e3841098e5c77a37a1d50dc40000a508686b4728014108826c41e07d10681f041607b0860e6820e026,
0x40f820b03d90903784130db12bc0484b701592e00264ba010930003a4c3023068c0164b100685ec6d406f1b486ac7021b11b786a47221a51cf069c72071f1c2084c72e3ac1b90ef86f63bd1bd0edc6ee3b51bb0ec86ea3aa1b8800014a10d1ce80102e60540b780f42ee0d10ba87402e21cf24181d08fa09723d864c91e19e,
0x47383a010587a4426397000145c7301110830e6084a0b520f861021e39300004306363210048e5000817702585cc1a616f05485d40d41710341230174486078921013406a00181b47381791cd8e080ae3800268e2c0dc3880200dfc09837902b0ddc11207100886b80041ad1ca0c8416a30e049002013621000a083c0fa20d,
0x462e3a100085042aa13f06804ec23413d138114041c45c10a9188434460189851471e0001ac8d7c6ba34d0a100dc7402680a100048a613c0a0812427e03c09e80642760160a28e3c00023e1a78c6c48024412100f473e008085832c2120a4209024400800a001813c20e3aa0878e4ca2e3980038e20e3e384000043001030f,
0x49940780868e7421e3930038e20e3e38401d8e38ea63961230db42f636a3dd8db078e37f1e28df878237c1df0dec77a37a1db8ddc76a3761d90dd40000a50bc01ac35e3a4059164c45235609e92380d855e15b09186da0000358e284fa17701c8c8c7461772c3888c69418b2410154aa42b31230db400006b1bf09f42ee039,
0x42ec0041a701cc69805a0ba81a86b81340b88a102de28f1af05e82e62881ac04c0b140f224303c4b100b82420268b3022e24602e892c1a22cd0ca49203252ca067c4f800f0d68d5c7040571c001347201e81c581b87100401c904987181241bf813047e386158806c96e02b25c004c974021260007498604626203e89901a9,
0x43b235b04700f41004b100692cc0724b800993101f44c703b93203524ca03c051471e03b1c71d4c72c2461b68f1c6fe3c51bf0f086fa3c11be0ed46ec3ae1b98eb06e400005286b473e39a0838e9c6463a318b8e8407000501b8e8028607e01e8e7c01239412182c448a07112085b8ab81702aa05bc64004b18d01ac630086,
0x472871f1c2043c7260071c4000021832218b0c6c6323211d0800428607e09e845427606501e8c4428215b09f856889618922483908be2170a28e3cea63961230db40003441a30d680723a000084f422a13b03285042b613f0ad112c312449072117c42e03800280dc74014303f0d7853e35c14f0d6053a34c0900d1c3b6345,
0x40164b100692dc0562461b68ec86ea1a71c8069473c1a91c886c46de1ab1c08eb06e43be1bd8edc6ee3b51bb0ef46f400005289f40da17701b8ea40b45880cc8d3412848504315545682461b6800070227d03685dc06e3181d1816cb2019d1aa83a491a04b2ae87c448c36d0000e244fa06d0bb80dc6403941d38418734009,
0x46d47531cb1eec6d81a71c8069473c1a91c886c46de1ab1c08eb06e43be1bd8f086fa3b21ba8eb86e600005285e00da394039962833434f0c6121c0d65570f70c6c7423181d18c8072810d1ce8e200804c000e8e0009a4b80098e080ae4ba0108c8c0d848f0cf0e2c0dc4c30230c5c0aa48303a0dfc0981ae00106b473e1a3,
0x424e55f0b88c5c0aa32303605d800817302a05bc07a35b06e0d2c2ee1750e805c439e3470bb0d142ea48303a11f412e597116961c63e48f0cf160c4405810cb08fc70c37902b0dec0da4b301c8dfc0984b70158e3c24a4c703b8e2c0dc4c302309f001e2b100d86b80041a300592c401a1ad1cf851471e03b1c709186da17b,
0x47221a51cf069c7203ac1b9000014a36c1cd85e06d8071008800014a1af1c3000c0da3940358e900e20110d7000835a39f0d1802c96200d0378da434e3900d28e783523910d88dbc3563811d60dc80000a50bc0db04cc142000913860414102484fc07813d00c84ec02c03c00280dc7520391d0090c16024504789043e4553,
0x414a36c00005e47220f024284787020361a680f8b7a04325c807c0e039b1590e043583831da8dd80001790508e4074423f1b786b07060001208e1872a1ac1c1800047e36f0071e1c6d01af1b780005643811d406ac7020a51b600003583831c182946d80000d78dbc70c1ae00106b473e1a300592c401a1ab1c086c46de1a9,
0x44860b02a9849c62e05524182646fc01a2dd00bc282049122823cabe17119181b091e0f51c502d0b8c14909d805876e3770d60e0c5643810a28e3c47e36f1230db477c37b1d90dd448238600001c413e17701e8c687200eb23d04706ec0151a10048b64018257001813c0000508e400e039b1590e043583831d50dc414636e,
0x42e20680ba81a877a37a0d60e0c5643810878e4c00e38838f8e1028a38f1208e1847e36f01d8e3848c36d0bc8e442f636a1df0dec7643751d60dc80000712428d3013e39500a084413620f03e88340f820b03d884c72e71f1c2000001010d1ca01789740282df007069c0e81c1066c8a61c324381ac28400109e806427e03c,
0x46a80411c403d08b2158246812c64239a0868e5020e3a718d0e402840010a0812427e03c09e806427601601e001407220f12182c006e30c122823caa816f2a9849cabe17118c021862e05519181b00121500bb00102e60540b780f491e0f524182648fa21f1c502d06ac1221bf00686f005c2e305249840f92dd00bcb68075,
0x405a31a035921833638300e16fc0be24305895702e032002592301e8389017171408a1451c780ec71c7531cb09186da1ac1c18ef86f62b21c08ef46f43b71bb80000e20a10bb89100703231cd89b428400122d885028204909f80f027a01909d805828a38f1208e1847e36f00009104843231ab80f47340f826000fcb8802e,
0x46d8000038921469839e00084fc19e1410e104f44ca13b132114c31a44e10600d800a14303f051471e03b1c71d4c72c2461b6800069c55701c0d2c07839d000850423013d04084fc4d613b13511646124530c69168616036002850c0fc03d1cd0d582444c2119171c16838b07a92380d834f01412ec04035501f9304058556,
0x473624305880e441e24503895702e055601695502de10d1ca0c8009631a0358c6010c0090a805d800817306985bc15248c07a12183363890170e0c03834f014171408a5bf02f92ec0400a0000027c72a17103405d40d41451c7890470c23f1b786b07063b21ba8ac87022461b685e472217b1b50ef46f43b71bb828c6dc0a5,
0x46d83b51bb00000e24851c68bc4a461ea0010028420014002880c41e23e10686b44160c220d0544214008084833083238d0838e9c21a3940038e2042639738f8e1021e393000002063231418b0c8863639508b050800244f01b850409213f01e04f403213b00b00f073a34a01192d817a5bb00d0dfc13248202a8c58742323,
0x400817302a05bc07a48f07a920c13248118f11f443e47b0758e2816837e00d0df02fe37802e0dd802a34200917182925ba01796e02905b403a96c80304ae00302780000a100f92e007c34c1cf05d40d417103400ec71c7531cb09186da1791c885ec6d42b21c086b07063be1bd8ec86ea3b01ba0eb06e43aa1b8828c6dc0a5,
0x4b640181a1004895c00604f00001420432de00d87000f02428e3407638e3a98e5848c36d0d60e0c7543710528db014636e1da8dd85643810bd8da82f23911d70dcc77437900001c40783901d5850422813f01391181c6038002850c0fc03d1c80c6c72a037104952c3d63230360c5c0aa3150690c3c1a231804300242a0176,
0x42de0852428e3428a38f1208e1847e36f1230db42f23910bd8da83583831590e0476a3761dd0de47643751d70dcc14636e0528db00000711cb8eac28211409f809c88c0e301c001428607e01b8824a961eb18783442ec0040ba82ac9162281c304e0b841a60b882108fe2211bd05f8b6c1a40b782142e606923d83ac6ec015,
0x472c2461b6800063627d01e850c8f409f1c6845c284001228025428204909f80f027a01909d805807839012287c04860b02ad8ad4aa612718c89fc63e28218b81542ec0040ba82ac2e208424588a090609923f888469a03e1c304e06fc01a1bd05f89721a52e10698b7402f2db069013c000050810cb780361c003c02e6069,
0x400027d05081ac6ac37401b0e002825bd0d296202f04b801f0d3012a45108b8c6472a31708b0c544c606c0018c8c73444f01b913416c06b01c0d5824434a0118d203ba37600a93081f24b602112d028e5b200c09140b2556016890c0440090da0ac87023b51bb06b070606f1b481c472e3be1bd8ec86ea3b01ba0ea86e2753,
0x471a47b0540c3c73810d1ca002436824301109140b2556016921823e27c01a89ec29c2770d789e43602750d709cc29a2b21c08ec86ea1ac1c181bc6d20711cb8ef46f43b71bb8ed46ec0a31b702946d87531cb09fc6d67871b409186da00018d85dc07a1431bd82d07163242e308c8b260db26184885643811df0dec358383,
0x409213d00c84ec02c24502c955805a0a31b702946d83bd1bd0ec86ea1ac1c1851471e2411c308fc6de2461b6800063617701e8e4003437f04c16e817a58703912dc04634b01b913822c3161d08c8c7343561ba0c802b006a0018c6022e45802081b40a045004a8d5407e38300e0d3407c4c101616fc0be4b900f828000009f,
0x44fa03c1cd8e7407213b000155c07834b1a70e540345ba05e8dfc13058703912dc04606a0018d2c73a06d02800e427638300e0d3c0505bf02f92ec0402b21c08ec86ea1ac1c181bc6d20711cb8edc6ee0002ab921c4fa03c0508dec0000a1016027c0844c001f92dc0463540208d2c06e45903391380a613e000850c6f6141,
0x42e017213c0d3c72039b01e8e404f8035243047c4f614e13c86c04ee1af13a86b84e614d2ab00b44fe36b3c38da00e23971230db400031b0bb8dec00606b11201b417238300e16fc0bc58a09692e805034e1ca8d280464b602102780000a11bd82946d80a31b70ec86ea1ac1c18edc6ee2b21c081c472e06f1b4800090e557,
0x407827d04f8e780081750e485bc2be17104385cc1541791c885ec6d40000bb121890639d05305b800847a01c05d471806a00181b417238300e0de00b837600a96fc0bc5b403a96c803009e000028404058a09692e80501791c885ec6d406f1b481c472e2b21c08edc6ee3ac1b90ea86e20a31b702946d81ac1c180002ec27d,
0x472e3b21ba86b07063bd1bd0edc6ee3b51bb028c6dc0a51b609186da00018d80f04fa39f00205d42c016f042923433848507705e472217b1b500002ec1700b90e0071006d1c80e404f212a1a70e54afc04e1a5008c68401225b010895c0060bb8dec2e20870b982a890e39b2ab00b43583831d90dd47543711230db400031b,
0x44f85872c50e7872a34a0118d3c0504b605e92ec0400a0000027c05e1ac1c18ec86ea3b71bb828c6dc0a51b60000aae03c2dd0e6c13037e00d01a80065ba05e81b472058703912dc04634b1ca8e2405c34f0140e0406c5c502292ec0405bd021828000009f1cf05cc154171043921c73655601685dc6f62b21c081bc6d2071,
0x400031b01e0e882805871cf120c73a58b05c921c0a01771bd8df80345ba1cd8e0c0385bf1d009f473e5560168ac87022461b6800063603c0368e5405034e1ca92ec0bc34a1d302780000a102f86b07063b71bb85e47220a31b702946d80002ab80f04f85bf1d000d44f62c613b8b144e61f813a87e44f21fa13f8dac00031b,
0x403214102480f074424502c955805a1791c8851471e2461b6890470c23f1b7800063627c1cd80102ea3670b98d982e23650b78d902f23910bd8da8ea639600005d84f81431ca8890b1439e2430e74b0c09824108880d40030368e5470601c2df8e806fc01a2dd0e6c4fa39f2ab00b42ee37b0378da40e23971590e0448c36d,
0x40461771bd89f073606f1b481c472e2b21c08ec86ea3b71bb828c6dc0a51b606b070600018d8d2873e00005080b013e04226000fc96e0231aa010469603722c819c89c0530518db814a36c1de8de87643750d60e0c00003d09f8e7874a3540208d2c06e34201511640ce44e029911c04e13e000850c72a1771bd84ec02c13d,
0x421a39400486d062e11622780dc69439f0a1000427e39e0a0812448a0592ab00b427a01909d80580783a20378da40e23971590e043583831de8de876e3771da8dd828a38f11f8dbc4823861230db4ea63960000c6c14239d1ce920828048702801b000606b04c0df803438300e16e817a5bf02f828000009f021161c0e44b7,
0x427601601e0e882ee37b1228164aac02d0bc8e442f636a0518db814a36c0a28e3c48238611f8dbc48c36d0000c6c6e83900b982a82e208724381400d80030358dd06ae39a1910e8464015818c045c8b0041228025471202e1aa80fc70601c1c080d869a03e2e2811498202c2df817cb7a04325c807c2ee37b13e0e6c486022,
0x46aa39b0e2850000245710884fc73c13d00c84ec02c1451c7890470c23f1b780006a614201e8e681d04530e180f00fc31b1ba1d4c72c2461b6800069c1431bd8360aae37b000090c71a1ee1230db4636374000155c6f60040ba829c2e60830b882082de0a623d0e3413c0000508e7428400109f8e784f839b0a0812427a019,
0x427a08122c86388a60b701c001406e39d01e8e6828637b1a9016097c0440a28e3c07638e0d60e0c774379000027c69c35409f0e787561410e1111805244e1060d080244ae0030d280464b602106b07063b21ba8ea86e200004f850827c0371ce80b87101432e283e0b2012e26000fc5643811de8de8358383000027c4fa06d,
0x46fc01a2dd00bc4ea17313b84a44f212a0bc8e442f636a0378da40e23971590e047643751d60dc800009f2bf85d80d83a000280e416e037014914819e44701384f873c3551cd80f47341431bd8d3c25a58b05c8d080244ae0030d480b04be02200ec71c1ac1c18ee86f23aa1b8800013e27d1c101b473e0010a084602761c6,
0x46e63ac1b90ea86e21ac1c1800013e27d1c580140720b701b80a48a40cf223809c07a39a09f0e7828637b1a780a097605e2df007070439f1aa8e6c68401225700186a405825f011007638e0d60e0c76e3771590e047743791d50dc400009f13e81b471215f0b700109042220b88e242e638b0ba8e300d40031bc0170b68075,
0x45643811d90dd4754371000027c0d83721ce04347280091c284247241071c38c381503261468c484f231013b91e807049219411f863247c09f85d874006a00181b471257e0270d080244ae0030dd802a5b200c0de00b85b403a8de82fc5b60d20e385ca5ca1988c6c6e810f1c99c7c70806f1b481c472e2b21c08f086fa3ae,
0x40882461b69d4c72c1791c880ec71c1451c786b07063ba1bc800013e27b0b78dd406a27b0a709e43602770d789d435c2730a689fc6d67871b401c472e00013e05dc6e614e13d00d42ec3a013b84a44f21fa13a87e44e61f82bf0648b0c098035000c6ec0152d900606fc01a2dd00bc4fa38b3c38da00e239713f8dac0de369,
0x468401225700182863950bb8dcc4fa38b0d60e0c754371000027c06e38500084fc23213d0ac84ec38c46110c917461a4590c705046c41431ca85dc6e61451c789186da7531cb05e472200013e09ec2ea3541ac0d7007237d1ae00e000a13a00080dc73a14112a84fc4a613d12900f47341431ca85dc6e627d1c58d480b04be,
0x45643811dd0de407638e000027c4f61751c486047201a12e686a09281d326402b82e80041ae08642e63600b889508c01190360dc807000501b8e1407a39a0a18e542ee37313e8e2c6a405825f01102de3751590e0478a37e0d60e0c2f23910bd8da848c36d3a98e5877437901d8e3800009f13d84fc70e02709f0e7488c029,
0x43583831db8ddc76a3761590e04ea63960bc8e4477437901d8e3800009f09f05cc71837d1ae82b86b21231aa80fc9921a826285289820f82e60604b900902e200b87201a11c608ac71019c24a074c92028924605800d837201c001406e38501e8e682863950bb8dcc4fa38b1a9016097c0440d60e0c78a37e1e08df077a37a,
0x40b04be02206b07063b91bc0ac87021451c789186da7531cb05e472217b1b50ee86f203b1c7000013e27b1c9000427a08109d81288a60b7228839469e0281a680f897605e25c8694b7c01c2de00d87040501c003b828225724302a89080690360dc807000501b8e1407a39a0a18e542ee37313e8e2c6a405825f011028a38f,
0x47242731ba85dc6e627d1c589fc6d600004f95fc6f20040b789002ea2430b989082e22410bc8e442f636a3c38da00e239700005d84e63750f20d4060a4bd19711503885c010004e800238419104f46bc14112b122050217000205cc7181751c484fc70e16f1ba81b06e403800280dc70a03d1cd050c72a1771b989f4716352,
0x4b7e3790100edc6ee0a01b900009763760218ed46ec0a01b90000b7a36e00f8ed46ec0a01b9000097236c00002946d80a31b7027c70a0000500dc800817505385cc10617104105bc14c47a0ca15fc6f21771b981b06e427d1c58dd802a5b200c05e472217b1b50ac87023aa1b8800013e38501a89e425427709489d42e627b,
0x407c1ac1c192e46d80001a68e002963c91c002806e40002e88dfc4683c71bf82806e40002e78df817c3c51bf02806e40002648df034e3c11be02806e40002e48e1c0ec3c11be02806e40002628de808a3bd1bd02806e40002e28e140583bd1bd02806e40002608de065e3b91bc02806e40002e08ddc0be3b71bb82806e4000,
0x47025cf1bf000072637c05706b07064c91be00006ba3870480ac87025c91c3800071a37a09186b07064c51bd00006b23850170ac87025c51c2800071237801f86b07064c11bc00006aa3771000ac87025c11bb800070a37900e0ac87025bf1bc800070637601406b07064bb1bb000069e36e01b0ac87025bd1b7000070236c,
0x448a59c16896205842731ba8e546fc1791c885ec6d406f1b481c472e3811b61e1c6d00000bb09dc6f23212440a000d40030b700100da0b90b88d282ea2440b98d2cb182c72c50b1070a3790378da40e23970bc8e442f636a1c18dd8f0e36800005d84ea37b1bd8d3c6dc0000a18dfc1c02b21c097446fe0001ca8df81be2b2,
0x44ee3790bb8dcc28637f0a28e3c48c36d3a98e582f239113f8dac00027c03585bc6d00040b987502e21d10b78a1c92e32a24888a80d4003036850c2ea2462cd0b34b282c92c80b202f23910bd8da872637c1c68de80de3690388e5c7123783c38da000017613c8e243aa49919605c000806a00185bc71406d0a085cc698175,
0x470a35d1c389186da7531cb05e472227f1b580004f806b0ba8e1800a03701480f407844701384f87142431c680ec71c0000a000e068636f00084f403213b00b00f000a037014911c7561431bf851471e2411c308fc6de03b1c700002800381a184f871400109d8d7428225509f894c27a25213d00d44f23891398dd44ea37b,
0x406a2791c489cc6ea2751bd89dc6f21771b9850c6fe1451c78d3c6dc34d1c006b07063aa1b882806e42b21c089186da7531cb05e472227f1b580004f806b0b98df46de34200912b81765b300a8ddc0700391be85046c647b05389e806a2791c489cc6ea2751bd89dc6f21771b986b07063aa1b882806e42b21c08d546ee359,
0x427e25423d82082e00040b98df42ea3860b78da04f403513c8e244e637513a8dec4ee3790bb8dcc3583831a68e007543710500dc85643810a18dfc28a38f1230db4ea63960bc8e442f636a13f8dac00027c0358e1400213d04084ec09445305b91441ca0381b78d080244ae05d96cc02a37701c04fc6c214112b91ec10627a,
0x472e06f1b48e0c6ec38d1bd0e4c6f83951bf0e246f03811b614d07325171cc1c7c7080071c40c6c6e810f1c98000afc3771b50e402e20870b981a490e05024283b80d80030358e142ee3731c08db07123781c18dd80de3690388e5c00027c1b40dbc68401201c839495c0bb2280128b6601509d00046ee03809e8d7c282256,
0x47003421b480002803681b50dd802a5b205d95fc2e84af0090ac87023aa1b882806e427c1b406b07060001a10da419a10c1b810781c4107063002001420b1c1000c09e0050498c3815032d1498cac5203251458c8450a1761c805c410e17303491e83284990a3125c45e491115923433848702812141dc06c00181ac324071,
0x200501c8da807638e01e8da406e3680000dac31c3551bb91606d800001c8da812a34d1c011446d600001e8da40523421b4911c6d400001b8da02301401b400008b036c0aa85006d00002288dac2281401b4000088e36a00084f410213f06704ec09445305b91441ca0381b7850c6fe1451c78d3c6dc34d]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨4, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 10) (rowVec 5 26) (by decide) (by decide)
    (rowVec 4 5) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 1) (rowVec 6 9) (by decide) (by decide)
    (rowVec 5 5) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 1) (rowVec 7 5) (by decide) (by decide)
    (rowVec 6 5) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 1], Gate.mk GateOp.or [0, 6], Gate.mk GateOp.or [4, 5], Gate.mk GateOp.and [8, 9], Gate.mk GateOp.or [2, 3], Gate.mk GateOp.or [10, 11], Gate.mk GateOp.and [7, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95657__k8

theorem PEqualNP.Outside.V_meta_95657__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685491128062564489147183444471910687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685491128062564489147183444471910687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95657__k8.upper, PEqualNP.Outside.V_meta_95657__k8.lower_0⟩
