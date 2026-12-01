import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97354__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (9341104245641252503448092650633656319 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (576240847159261183 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (121067383 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (1879 : ℕ).testBit (tableIndex x)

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
0x4000000000000033009800000002822ba15c80005702b70a0065c0002b6000000032c2140348000000000000084c56a000000000000019515a00000001940c983d027e00000001bc000000000064812e2120c8800000000002e0acc0000000000ac80d000009f084427a21000e011804003600580300140080030004020015,
0x443e0000a30b1013421e0d286900000000000b0c00000000000001322c20000874438000000086c4342c107b068c28a2c00000afc3440840d08680000000041867c1840c107a80000002be0cf0674288219000086000019c10b850c180000041000017e0be10b05083362bd15e0668332000000000000021500000000002bb,
0x40e02d416980000000001128b48000000112000000000000006ac18c2230d5088818a00000000001f6147062030c1f408500000000002d11108b4059e000000000059c2cd1660b2c000000000000059400000000000000000d486a00001a700000000000f916483e01ee00004e0b204400000d30b1c00009b1630b14000000,
0x400000017286bc5c81ae1718b885c20001700b7c0822de0d680001fc2dd000000000005d00000005b800000000004580000a508ac4541490d6052000000016d8b6800000016c8b605ae000000000008e0000000b580002d500000000000fd02983f013a052064800000000011488a00000c8000000000000011388980800c7,
0x402402e07f85480e200e01606cc3640000a880005e00cb177827c000000006800000003800005400be0000270000000000015800013c00011800dc19405e0a7853829a14c0000bb80001b117688bc5d82eb0a58000000000000000045c2ea0000ba4000000000000000022d1740b9c00000000000005cc1b00000000000086,
0x402600006703342022340db800036c00000000f400015804386d400000000000000000000278000200055119855c0000000000000000000000000000006a000000000000000000000a80000ab0330368000000000000000000000000440210aa88c81420000aa000000000001780002a60a000008c40000000000000000000,
0x4000000000041437623f17a80005e8000179800000015a000000020800008188f847a23c000000047603e11d01805e4000000000000000000002904722380518000000000000000000000000000000000a20000000000000000000000002d0440564374000000000000000000000003721b800001c846e10217888d846a000,
0x400015b0e100005fe000000091c20c2460000000382000000034048a2440e0090c0002fe17e8bf05f6000000000000000000000000000000000000000000121000000000017d0000000000120800037e00000006f800000017c800019e0000000000000000000000000000000006f40000000000be05ee2f600000004801bc,
0x40000000000c34000000000000049e30c0af800061624e0000c286120a6000000000000012689301a600018400000000001838c18000000182807800015e00e8c1060630200000000003010000000000000125800060024a00000000000d20e485743901c70e300000000d1124871400000000002943880730ae070c490000,
0x400000005407380000000000000000000000073407e10918e897414e25c044800021025b000000000031c000000000010701805902c631b18d0c646300000b109680003170000c584b231500003542c200018a07304b01cb00000002c00d412b89584aa31312a0c4800031100007284a62521288000000310187800061c250,
0x4662264000098c3aa330000000065e2620000000000000000000000032e000000000000000000000000000ea022800032d0000cb000032b000074c15232a19489843a43280b280000900d61938c9864a324191898000010a0e88c8800000000000000000000e8073c4be25e0000c8464031f0000c780000000000000000000,
0x46700d90000000000000000000000000000000c44d826b0000000000000000000000000019b82a8000336000000000000000000000000391350758000000000000000000000000000000d8000000000000000000000000000000cd40ac00019a0000000000000000000000013480580003330000cc84d026713309940000d7,
0x400010b00000000000000000000000000000000015a26f1370000000000000000000000000001d067c00019e8cf0000000000000000000019d82b000033a0000000000000000000000000006d00000000000000000000000000000067205000009b4000000000000000000000002ac00000000000000000000000000000000,
0x40000000b302c00000000000d2c6942741a481dc0000000000d2000000000000000000af086800068e2731a303703b00760000000000000139000000034503a80000003441388d0c00034200000000920031a0800068000005704300000170eb89c000033f000000000000000000001b600000000000000000000000000000,
0x46b000000000000000000000d5c0003560000000000000000000000000008780006aa00000000006a827800007700000000000d4c0003521a88d4069e00000004383b600000009dc69c00000000003b42761a6800000007800000000000dd000000000000000009d40000000000d30000000000000000000000007642ce000,
0x40000000000d800000b11af80000001e50f20000000000141878c0001e206f85b450408c0f0878050235e08a8a0022800013f80006ba06208989f82d81121ae01843be27d13e00001bc0000ef00006b60000b589ec00011113d05a800035a1ac822c2200000b480000000000ee81e44f200000000000ae0000b40000000000,
0x411c06b000000000000014602d05160000000000000000000000051436f1448db800000000000000000001b6800000036c14400000002871b587a050c36a0b8000000000007080001c00001b4823450a0001b401e83ce0001b3800016636600000005081e60000d940000b21b200002de3630b700006c40000000d84000000,
0x40000000fa8a503e837808e05d400037700000005261740000000000292000000000029105a846c3e6376000038c0000e20f901b023407b08c85cc00000000005c83e23751ba0a4000006308c02442e21f0000012812028f00000000001ef1b98dc83dc3710f68000000000147045c3d81160478a343d60001b807a83d2000,
0x400000000002e80980580000000126000000000009603b0bd000000000005c81441700001c180007040000000e043f400014c800000038000000006fe1f900000000000000bc80005302971bf00001d00e70000a5800037d1be02dc0001f800003980000001bd82d81240e50bc0de852a00000000002ee0e40fb87d86f2176,
0x430206e026800000011f00000000003860fe01940000000c0000000000004a03a800000000000000001fb05d800000005900000002fe000000000070a29a00000cc00000003e80c82fc00000001900000001c2000000000007485f400000f08f00000da03c0be00000000230000000000000000000023a07c00c000000017b,
0x400029c0000000000000000000000029b0000000000000000000025212800000000001270930494248123000061400000003f819817a00000000003080000000000400122000000000000000000007101ff0c1800000000002d00000001210900e1c00000000006080000000ff01f817800000000900000000fe8000000000,
0x40000001c80000000000000000000038f00000000000000000a7800000000000000000000000e3800000000000000000001c68000000000000000000038c0000000000000000000071600000000000000000000000714000000000000000014e80000000000000000000389000000000000000000001d612c09584a8000000,
0x42641881528818262205102080c4043a200000000000000000a905462a21508e8474039f100861c30c39e0980e7403639c0218e6c734399021019c12a39809780145400ed1cb800000012e1cb0e5472800000004b4034007004807c0000ec00c801007400014f8008726392000000000000000000000003910000000000000,
0x406a3af04b000000000000000000000000000aa408a0801d70eb47583ab0150094052028013809800000000000000000001d50ea47500001d38e980003a500000000000000000000000000022062c41618a10503bc3122a809b8a9c1dc0001530e9041200000008200002071d18000000000000000000013601a04d4268133,
0x40000000000ab441e00000000000000000000ed40000000000000000000000000000000000000000002ac00000000000000000000000000000000000000000000000000000000ed0000000008805055613b0c780000000000798ecc0003b215508380003b109d08341e40f107800000b613910606382700001d80634318081,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e0edc76c00000000000000000000ab800000000000000000000000000000000,
0x400000000000000000000000eec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077400000000000000000000000000000000000000000000000000000000000000000000000000000000000000007720000000000000000000000000000000000000003b8,
0x45622b0157864000000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x45521a310692d001c0a4002827c0945b31338ab00361af0978acc73a1ad00d0ac47381ab0210abc7363aa09386c41d82b514f9eec25a0a308e8ec41d4628091188c252314086001800271e002189425434808900e81d6752097189c25637c08b81b825862b094187424861b091988424c61f0928000f0e0a01530aa05543bb,
0x434a2a90d1883496800e052001413e04a0d48ea4b662661550eec35e12f0d680683560421d5049c3620ec3dd84b414611d1d883a8c5012231184a462810c0030004e3c00431284a869011201d03acea412e31384ac6f811703704b0c5612830e8490c361233108498c3e1250001e1c1402a61540ef00141a9006869c7621a5,
0x434a00c0d18834966022052001413e04a0d48ea034e3a62d989945503bc0d784bc35a01a0d581087541271d70a6c3620ec3dd84b414611d1d883a8c5012231184a462810c0030004e3c00431284a869011201d03acea412e31384ac6f811703704b0c5612830e8490c361233108498c3e1250001e1c1402a61dd802834e02b,
0x4f0e3bb00b92c00540a4002868801409f02506a474e1a71d286947485b31320a987761af09786b40341ab0210ea824e3ac14d06c41d87bb096828c23a3b107518a02446230948c502180060009c780086250950d2022403a0759d4825c6270958df022e06e09618ac25061d092186c246621093187c24a0003c3828077800a,
0x42f63bd1c99e1c7760000378ef00141a9080869c2a61a50d9068c3624c503e92e40624b501d82807781b10761eec25a0a308e8f0453a3b514e0ec41d4628091188c25231408618942541ab0210018002348089189c2561ad00d1c7800803a0758df022e1af0979d4825c06e096187c24a621093186c24661d09218ac250000,
0x476c3ca14e18a07800001da8f247106281e000007643c807518a07800001d88f1c5366281e0000075c3c614d18a07800001d60f1424e6281e000007543c414f9eec77e00015a8f0c1d87bb1df80003623c21cb1eec77e0000518f047247bb1df8000c503c01cb9e1c7760003dd8efc72a7871dd80004fe3be1ca1e1c776000,
0x400071e1950c3c00820b1ea00d44222fd1078bf041a2fb1058be800021229a0f007226281e000007923d31c818a07800001e38f4871e6281e0000078a3d11c718a07800001e18f4053a6281e000007823cf1c698a07800001df0f387186281e000007783cd1c598a07800001dd0f307146281e000007723cb1c498a0780000,
0x428010704004243164280ed8020028003056843454451711e801c07210f0018000e3c324187801041420c1078f5800e10915d041c10042c1aa8020028003056843454210b1cf945c47800701c843c00600038f0ca061e00410508347aa3572178850010014083001c0060ad0868a8021639e0848618a2e23b00380e421e003,
0x4424107040042c3181090c590804e800800a000c15a517081084006a20f1eb08347aa20b1ea00140ac30e02e8cb40be32b0510ca41423250388c740d24ae04913340ca4cb0ff93243fc4c503e92f43f400701c843c0065341e0084c03071f0210ea87883c91e98f1c7a43c51e88f0479e3b91e58000b641ab0508f5c00e10b,
0x40e20f123e86a40de3bc0000de40d82760b98f6c00006b05b81c41de4980a501b417006f1de000072859d13905bc7b438124b8ba00e00000b7002c0d61ed0bc83b82ee0ed0ba88202e62070b88818b063140378ef02f63bd3c38eec0003921bd81b04e63d91378d804722b007913303083c91e98000ba01ad0528f6000e10d,
0x4b3a1760bc09d82dc3e000585d441817107809e43962750e505ec77a0000bb05e02dc0710b916047be00b0ba88b82e62eb0b88ba82f63bd00005d82f016e24c0f7831027a1ee01c43d427709b09cc1da47b0a31e1c7760001bb0c384f81771ee81144f22a713a8a984fe3be3c38eec00027c13d09d84e41771ee00000d608e,
0x41e049014a89d44b007000005d454a58318a81ac16e2761f012607bc06d05c05bc7c217b1de81bc7787871dd80006ec3941c60e40b3a1760bc0f887440710f509c87b447b0421e1c7760001bb0e50b3a16f1f0802c2ea0c30b88b988f41ea24a0dfc2e60f103800000d60b724c0f780da0b80bd8ef40de3bc0000dd8728390,
0x42fc3b61e500005661ad05089f40d64872df0f883f85c7055930c19838b0bb8d5c08e3be1e700005661ad05089f40d65921f081880e00432408898f0e3bb0000d206f827d0bc8f7408a27b0c509e44142770c489d441227307705e07c41771ee89f466027f1df1e1c7760001bb0e507183901b00c38b3a3e000585cc5c4171,
0x40c235305880f026245604c913433c75300f092403a55a00e028c7823b11e38ee879800012286b41481411f2807c48a03312184d048213311f84c828409515780904920193a98068f763bf00006a835a71e13d05d848c3e400f891c6202450e4890c4a424112888fc4a00001240cb4ad03e3053962c23434e0658e0c66e4ba,
0x47583c50518f047823cf1d70f180002450d68d1c7d000909f885827a1420a280182860333a9807849201d2ad00700002450a004e88923e700484fc41613d0c684ec26e23f0e0153448a24117f153c3822430e2154c490145003050c06675300f092403a55a00e000048a14001e8f9800a0a101d827c1d24b401692fc0a8348,
0x436e4c708f93140fa56005295882bc03b004051400c1430199d4c03c24900e956803803d1f30f0c7a03c11e7800048a1ad0a002847ca04b258817813c0051a2844014207d2248f9c9881b709d88606b00e0225037407000f01e8f982823e5052808806e35a2590bbca9a2452a78704ac00a501d8020ea601e1248074ab401c,
0x468e3e83a9807849201d2ad00700002450d68f9401e0391b100dc0c035307f8d201fc4bf03212d001c0a400282847ca03d1f315440e403b0041d4c03c24900e956803809f03d92cc1943471f40ee87983b11e3828c7823ae1e3000048a1ad0a00f9c01213f0d384f41ee13b07b117c3ce45d06f80d801e0390700d6c10e359,
0x47543c400009142820a50d78fa808a27b0c509e44142770c489d441227307705e075c7871dd89fc77c0000d61d4856027c1f480000da1e903587dcafc15f2ca82a00de3bc0000d0c6b038d0380dd84fa3e800a00146860090c590545620031a094642b220d179146c5e600018880184221091f389ec07813122586742803e7,
0x495e0570d68f9468410f22382f86b216f22e03e00781313a9807849201d2ad00703623c23c38eec7923d31e08f3c7623c71d70f187583c51d50f100002450a082947d63e913e8fa06ee09d03880405620441c606e035a3e51a1043c88e0be1ac85bc8b80f801e04c4ea601e1248074ab401c257815c9881813dd8efc7823cf,
0x427217307885bc1de00001e96044e427613d01c47d03de24c85e42f213a0bb84e42de0ef13d8ca44e61640380fa0b2a0a813e0fa46ee2681ca075871833d1588cf0b663312e80cf8b9033b18783246582f119208d855c3b20d500285640340d78fa835200d0d380ac34a00c0d180a8998184262060496800e2598088962017,
0x44fa5812c716484e427615813147d400b0bb86b82ea1ad0b985202e21ab0b7851c9220b624507d00d80000bc810c0e23e813d8c980d611b19208d86442331c681cc70c04f0d500285640340d38bc02f63bd0378ef0f0e3bb0d88f080001ac01e89f4b0258e2c909c84ec4c52e1930cb901a20d206a035c3df1ef85e4274177,
0x42ee32d1f6006c5662a815781fc55a3ad1558eb05523ab1538ea856a3c33dd8efc0000a415806bc7be01b1598aa055e07f0d70f7c55a2671558998552265153899035214e0d2853034614b2e482ec98406d2e1024cb6404a25700e813c00505081f456a3c33dd8efc7823cf1df0f387743cc1d50f101463c100006b007a0a4,
0x464830f003043862200410804207de007083819c21614020a81d021a3af214076c0003240870c444201080048fb800e10d109041c10010b0c610804e800800a083c37620b081800c15a1091f3947c47e5190ac945c204000187801821c31118e00104223ed00b0e500a05d105e12603604cc02f8f247a600015986ac13e06d,
0x400017902181c47d006b08d89ec4bc3860278c782ac31204f0c4009a5c204992f81d24b203d92c009600701c843c0065341e0084c03071f0210ee479617b1de81bc7787871dd8ee87983ae1e30eb078a00001e89f4b0258e2c689c84ec2b30d58c9061e38c04f8fb800e10d09e842c420107107904821600200a00247dc000,
0x40065341e0084c03071f0210eb078a17b1de81bc7787871dd8f247a63c71e90f147a23b91e58ec478e00001e89f4b0258513909d85661ab1920c3c1423f000a00240ea00308590580b641309e04207de2111f680140ac32d1f60c740d24bd05d05d80165c005505d435a1730a405c435616f0a38e1052449105b12283e806c,
0x49881ae2578fc40aa5b40bd0de411c4b102691f418a3111f685d801621001a85d418617306105c41f216f042083c7ac47a03508347aa06a00005e408620b1ea01c47d000502b01b42e027b0b10dd802a32d02f8cac1443290508c740d237d01c0c542a25b21eb93340ca4cb0ff93243fc4bd0fd16e40d84b501d801c07210f,
0x409e31e0ab0c4009a38c1f717081264be07492c009609e00282847e05341e0084c03010f001801c07230e02e8c940e271f02106a80141a70a689cc2c81a311a069446a1a90808ac80683c71e90f147a23c91e98ee479617b1de81bc7787871dd8ee87983ac1e2828c7821b11e1000035803d05209f4b285812c71614b1a276,
0x4b242761580fb87ac20e01a88347aa2111f6882c7a832b0510ca414200502b132c2424c90c10cb40be5ce06d17302144cd05e0e483f23900fc174002c31d034925845a4941160e500a04bd05d05d00164981ef170015417717185cc2901710d585bc28e38414912406f848a0fa01b000017902181c47d027b12f01ac3ee386,
0x41f216f04211e80d406a00005e40860711f409ec4aa30f06486a801406d0b80dd802a1a70a98df40705b204912e40625b9036028000a09f01d12bc7e22b201a06bc7be1a9080869446a1a311a13147d42730b205ec77a06f1de1e1c7761b11e10ea87883b51e48ec478e0a31e0800035803d05209f4b2857f2c09638b0a58d,
0x47d00a51f58d104f435b1b58d642de3570460d4c1623501b00d200c234208780f026245e0d411701f045a10f9158132455161113433c4490cd911c17c75300f092403a55a00e06b47ca00012285047d400504f824c14206c2e189b0b701d50518f047743cc1d88f1c0003491a902905623e800585dc28c17506185cc184171,
0x434e1531be80e034a1b20d186c4ba207e2e5848098e11f26281f49720312dc81b096a03b15900d02f63bd0378ef03623c21e48f4c7863d01e08f3c76a3c91d88f1cf0e3bb00006b04fa27213a09e069057e13b165cb3a1ae0508fa07dc277195964c1aa58c18e961020c58f0e716001a857e0af965c11259505409f07d22b1,
0x428a0060a180ccea601e1248074ab401c000091848a35838f0c3c62200410508447dc00b0ba88302e20f00bb84e42e60f10b783bc2f63bd00009c84e827813b09e82f00711f5802c2ea20c0b883c02ee1390b983c40e000003582346ec01513d8cb0b643d719386e42de3da0368a5835400a0bc8f7472a0161c782b0352101,
0x40ba4ae01d14d078021300c1c7c0843c11e78f1c7a43c51e885ec77a06f1de0ea87883ac1e2800048c24513909d04f03582bf09d8b3259b159827c3561781f80200010014083001c0060ad0858ab42123e728b840800e039087800c21a13b09f002427a0f709d83d88ba0df01b003c0720e001d802007a3e60a08fa8ac00a5,
0x400030f1888c4c00c10e19208400083ee0398e3016c5c905d924035c4c40388c907ac20e01a88447dc20d1ea882c7a800502b0cac1443290508cb47d84cb090932430417600597381b45cc08505d418617306105c41f216f0420e487003901bf11e86de06c00001c47d606b0468dd802a5b20250c4009a4b002589ec4ac30e,
0x41be14500300d801e0390700d643a456005280ec01075300f092403a55a00e00f47cc1411f515a03923c11e78ee47967871dd86c47843ae1e30eb078a3aa1e2028c78200012309144fa59405206b87e20070858ad02122b90838ae084234b2148d4800010e0860c706480051f78050012075001842c82c05b20984f02103ef,
0x40964ae01d027800a0a11f40ac80681ad1f289cc2c827519389e44c034903015440e43511af956460057f0698d0c3b854b12209dc63658712d0d2c4fc55312416583a635a0f3917834e5620af166065a35c1b61180592564186166865c35e1b7118859856618716701ac360145119044013e00484f41ee14301984ec1ec45d,
0x400e0020000c386320040848fc07be2b102206b87e27bb1df800048a27d12316501483ef1f708447da0051f78c940e231d03493141764bd05d17200e65c00550e3052a3841bb01c008649117212245b41781f8043427610f001801c07231204f0c4009a30e02e9c7c0841aa00506a429c1a70a686942981a30a592c80f64b0,
0x461c71e18a8c6864032218c84304203f3003842c56c1070cb109869c0081f884247e0007001043c0060001871c7862a32218c84304200041f90614414035083001c41a2f510786e821609629009cca380db20c075c004014087800c4260180001c7862a319003043042000408400207e20140018d2001204820e83cc82613c,
0x414a1450031d4c03c24900e95680384af02b92c402e4b400712dc0c64b801912ec0b04bf03213040984c301182907de17b1de81bc7787871dd8ef879c3bc1e68ee87983b61e50ed47923b21e40ec478e3ac1e28ea878800012309144fa5940d78fd006a20f0de082c5f020d0df148c3b05290ec94ac21a0041f9084c030000,
0x41c248004812341c648b0f9921c1684830f811f422c47b0f4123c12206c00001ac0921790218e2c02438901e0e1c09c3830298e0004237f0170df002237901b8ddc13a071008161405e34903015440e458901f0d341165550ae04f801213d07b850c06613b07b11741be03600780e41c003b00400f47cc1411f50d643a4560,
0x47783cd1dd0f3076c3ca1da8f247623c71d70f187583c51d50f1000024612289f4b283f5003841c1001091f8002002800506e000c1b620b081842c55a52606714742085190ac88407e610d09d843c0060070010c600a43230200c840b831f0a48c6c08c31401f9c7c08230f07d05d801617306385bc1881750d605c41fa484,
0x462807018783240122aa38f810835400a0d78fd035200d0d380ac34a00c0d180a8986023260813097e06425d816097003225a0038966022258805c95e0570520fbc27c00909e83dc2760f622e837c06c00f01c83806b21d22b002940760080a280182860333a9807849201d2ad007035a3e501e8f982823ea0d88f0877c3ce,
0x46285842c382947ec007085884020e20f000043821010c2098fd000e10d09e842c318107040104809000800a000c4e620f0dd882c20652117b947c47e5190ac843c00671f000801c0041091f8000061c00418c88447de01400283700060db2930338a3a1041080fcc21a13b00380e464610019086d063e23218d86cc6300a0,
0x403a55a00e06b47ca03d1f305047d41b11e10ea87880a31e0800048a27d13b0d6461c31409f8f7c7be2b10221eec77e00005206bc7ee00003685c40d60491bf80b86f8011038804035c00a0d581c035200d0d380ac34a00c0d180a896e06325a0038966022258805c0de3bc0d88f087643c81d88f1c75c3c61d60f140001ac,
0x400a0a11f406bc7ee0a51fb09e44b827312f89d44b057f069961820e585017962039859c06b16583a6592023960c4b23430b40d2822634913e8d302d83601458d6850c35603c8d1c1ba03800780dc6d045d16411401ea44e041913418244b0ce111c17a54b122153c38255103915781a45620af15a039203b0041d4c03c249,
0x40000a40d28fe400a0a101d827c0744b40d892bc2960a31e08ec478e3aa1e200001481a31fc001414203104f80e897015325785341463c11da8f247543c4000029034e3f600484f418013b07a051400c1430199d4c03c24900e95680381411f5000048a13e2260fa00141ab02e86a429c1a70a686942981a30a592b807409e,
0x477800012289f40e037d1c512007f800505080c413e03a25c08c495e05d0d500283523fa0d28fe43463f80d38fd835e3f70518f0476a3c91d50f103623c200006b061c3190520fec00a0a103e827c0744c408092bc29c0a31e08f0479e3aa1e200001481a91fd001414203b04f80e89681b225785301463c11d88f1c7543c4,
0x4e3e00100380089860230d180a89620170d280309660220d380ac35200d25a00381483fb0d68f94f763bf0d88f087623c71d70f187583c51df0f3800024612289f461c31918a0ff401e03703000e40f23480178d5c08e584048164c16a06c00001ac11e55103915781a403b0041d4c03c24900e956803803d1f305047d406f,
0x448c24513e8c380083191ff00d441e2a21068a844162a0109806000071e10804347f600f01b822c0721111a600f86921062c40420b0a16213d02542ee03f2400ff07160121be00440e201015781fc35c00a0d581c08983e809f8f7caaa15c01d80202860333a9807849201d2ad007007a3e60a08fa84ee1d11ac02a0b283f5,
0x435c00a0d582809700320d180a89620170d68f9435200d0d280309660220d380ac96800e261808c0de3bc1df0f387623c71d70f183623c21d60f1476a3c93dd8efc00024612289f4e3c31818a8294b083f41fa042427800008704308263f102400207e24131fa04347f63141fe88447de1091f8043c00671f000801c004000,
0x47d406f1de1eec77e1b11e10ef879c3b51e48ec478e3ae1e30eb078a00012309144fa71e18c0c546440a51ff822c06c00f1a600f80720792c403846ae0472428148b260b50bb02540d800013d858c0d60492aa8570abc0d201d80202860333a9807849201d2ad007007a3e60a08fa855e07f03880406f80111c00084716012,
0x461c31818a800c20e40008c12140a406a00005d812a06d05a89ec64a5920238d580f203800780dc0c034801796107e838b0090e000420710080abc0fe1ae00506ac1401a9006869c0561a5006068c0544c301192e00644b400712cc0444b100b95440e455e06900ec0101430199d4c03c24900e95680381ad1f280f47cc141,
0x400401400481208263f1087800c42601838f800400e00218c8ff800024612289f461c00418a84307fe005050819413e03a266017c95e05d0d500283523fa0d28fe43463f80d38fd835e3f70528ffc65816719189d8860198213865835a3e529a0f0042601838f800400e0020518f047923d31d50f103623c2000091848a27d,
0x414206504f80e899805f257817435400a0d48fe834a3f90d18fe034e3f60d78fdc1463c11e48f4c7543c40d88f080001ac1870cb414840100484fc27613d1db04ec76a145003050c06675300f092403a55a00e05047d40001230914e3c10d20004104200351068800416186084001c20e40010786e821609628e036c8301d7,
0x406a20f17b083447c32c0b3948469251d1a2882c30a4300cc109032a41c09f10603201430199d4c03c24900e95680381ad1f294d078021300c0c647fc3151ff8008028009024104c7e210d200043c00671f000801c00406f1de1eec77e1b11e10ef879c3bc1e68ec478e3ae1e30eb078a00012309144fa30e002041c804005,
0x4b283f50839008f763bf0d88f0877c3ce1d88f1c75c3c61d60f1400024612289f461c00409e8ff800006d0bb01ac09259019096142c427a04a85dc07e4801fe0e2c02438901e0df00220710080abc0fe1ae00506ac0e01a9006869c0561a5006068c0544c301193040984b400712cc0444b100b82908023201a614a037a210,
0x435c00a0d581c035200d0d380ac34a00c0d180a898602325a0038966022258805c148401196059c41a2001058618860199084001c2162ac01d80202860333a9807849201d2ad007035a3e501e8f982823ea29a0f0042601800100500120482098fc421e0032260fa027e3df18a8ffc21a40038f800400e0021ac02a04ee1d1,
0x421620e0848aac27400909e8ff820e40209f8f7c62a3ff0a280182860333a9807849201d2ad00702823ea13b87446b00a82ca0fd421e0030869000e3e001003800800024612289f461c0041f40ed042003501b003c41e2f901c8444a583511a484186483282c285884f40950bb80fc9003fc1c580486f8011038804055e07f,
0x461c24518a00147ea19220e8d2821400718c8ff421a400087800c20e190084884483227213e0fa45620440d700283560700d180a89620170d4803434a00c259808834e02b25a00381484011960158a683c01098060ea600438f800400e0020d68f94f763bf1d88f1c75c3c60d88f087583c50000c3848a31400289187be007,
0x461010f0019c7c00200700104347be56005295882bc00018709140062471fe8a8c0120481080fec82613d38f800400e0020000c3821a3df151884006a10c003883c37810b0ca148c3b041f0b30c6c4942461ef883447c20b17a04244221070c8002409051d1a310644e441319f843c00621300c1c7c002007001155c5fe000,
0x421a3df087800ce3e00100380088603ff0000c386584000cc842000e10b15d841c33010f0019c7c00200700104347be00018710c07fe00a0d581c035200d0d380ac34a00c0d180a896800e25980889620170d88f087623c71d70f187583c500006b06281ae0528ff800e1090cb841c12e10b0a010a84ee4281a80c98616324,
0x40561a900692d001c24705215440e417b1de81bc7787871dd9eec77e1b11e10ec478e3ae1e30eb078a3c31e80ef879c3b51e48000e3c245052801462a10920188908fe3720bb02540d800013d858c0d60490378ef000071e0a10c5448c3130d50ab80e037a1be9610804014001859c00a05629a0f0042601800481208263f1,
0x408e35603c80e001e0370300d2005e58420105d418c17303792007f817902189f07d238e0160e2c0243800108df002237b0a801c40202b10220abc0fe1ae00506ac5dc3220ed0c484e242609f90580b603b00415781a41ad1f2850c06675300200f47cc1411f512e00644c301193180b21a301512c402e1a500612cc0441a7,
0x40b217902185cc0de17506312007f838b009130c04637c00892d001c071008029080232c20009f07d22b10221d4c00871f000801c0041ad1f285ec77a06f1de1eec77e3b11e38ef879c7871dd8f0c7a03bc1e68ed4792000187091400a1af1a4900801616f04285c40a2177020123c1c8492073121023006a00001b416a592,
0x434417600591403c216f0428d3007c17102892343ec49207316200f448408c01a800006d05a84fc182590084964808e44c13e8d5050635603c80e001e037030043c00603b004051400c10d1ef95542b855c18295781a414301980f47cc1411f5091c14855103904248063141fa8e000424b80190e240784c10260e380584c6,
0x4ea600438f800400e00225d816097e06426081309860230d180a89620170d280309660220d380ac35200d25a0038148401196100035a3e512382906283f52a881c80de3bc3dd8efc3623c21d88f1c75c3c61d60f1477c3ce1de0f347743cc1db0f2800030e12280143543e6003841c32a10b10710944ea13a0048c840b813d,
0x4148401196100035a3e51df0f387783cd1db0f2876a3c90000c3848a0051f503384203f32938370636046191810064205c18f852491a0e324587cc90e0b424782442ec09503600006303f413d858c0d60492c280bc69240213e0fa47160121c480f070e04e1c1814c6f8011038804056204415781fc35c00a0868f7c286033,
0x40464b801912d001c4b301112c402e0a420086b47ca75300200240904131f884347be10f0019c7c0020070010cb08001b11e11eec77e3be1e70ed47923b11e38eb878c3ac1e2800061c2451f30900a5610d1080fcc64610019086d06361b318c02803543e618a0fd4e3e001003800821a3df25c00c89760582608130986023,
0x4140314038130c0464b801912d001c0a400282840ca09f01d13300be4af02e9c7c00200700104347be32c2000ef879c3b51e48ec478e0a31e08f247a63aa1e2000061c0040d58fa07e42110820c8c20031805014701b61aa0050c507fc1af0220ac07d227d1f4091c7fa00200a00147d41a9006869c0561a5006068c0544c3,
0x40c02410e108fc48e03b00409240327530021c7c00200700109147cc00018700f069234e12315407ea00b0b9831c2de0c40ba86b02e20fd24187c08fa11624782442f63bd0000de06fc38a0bb05e00da3f4003841c30a1090c300240904131f884347be10f0019c7c002007001000061c10a1058fa87e42111f78c8c200318,
0x49721ad1ff007c47e24d1208718ac42852aa022c06c00f01c8ff048615b2a80fd40760081248064ea600438f800400e0021228f9800030e01e0d2469a34e1aa0d586b62461fe807c47e3041208c1caba2832af81e44920193a98010e3e001003800848a3e60000c386a835612309080723fc0f21558492038007890803e037,
0x407000f01b822c2861352aa872048c3fd1ad05606ae0cd1aa855c6a60ff1a785546981541a585486900fe01e804c0760080a28018ea600438f800400e00225a003896e06325d816097e064260813098c059052001414203104f81b47863d01df0f381463c11da8f247783cd1dd0f3076c3ca1d90f207623c70000c38984318,
0x43c64570b680002883181a90d3868834d2aa00e48080090a184d407a2840a0887c27a1a522d879828a0060001d4848e03909f04e86ac40300585bc10a17702905c40a217506305cc0de492073121023048004785ec77a00018c0df470238f0bc01ac80400909f820c27a1a509d8878282099227844c8b61e622c87948ae16d,
0x400e0021228f9800030e123050c8082bd0a1002489427b0a084e027e20b09e863427613701e003c07240401b822c48230d121871c47e1c52b38c3caaa1c801d802028a0063a98010e3e001003800848a3e60000c3862432a18c0d4869c3461a20d3448e405004850c43213b05f84fc43813d10d85041324500f091242d2453,
0x401e0370f000f431a4510d1000007434d01c090027a4080a104f001244813d04ec26e03c00780dc11614115204fc4085550e300ec0101450030000ea43441a6850847c038120901c01213b1d9850440a13f10184f44021450031d4c00800038f083420e2460a108fc80c01f12184d048213311f84c84920193a98010e3e001,
0x478a3aa1e2028c7823b51e48ef879c00018706a841a3260838c486544c218c12e480e10f01e04c088e0bd09f002427640909e9020282187121007c48240701d802028a0061248064ea600438f800400e0021228f982864040000c386843441a68d6c48c23e01c102801e0371b480f426e45f0d3000007435b11f00e0276409,
0x405c37c0088dec2a037901b8ddc13a0710080ac40881ae00506b47fc1a7015868c0544c602c93040984bf03212ec0b04b703192d001c4b301112c402e4af02b829000a0a10189d4c00871f000801c0041a50da86a436c09f03681bc7787871dd9eec77e1b11e10f0c7a03bc1e68ee87983b61e50ec87903b11e38eb878c3ac,
0x44fa3fe12489087f85570f200e081423f203050c8082472028d5c08e59305a8d6811234c01f165852e588070924c35e4850290d5421234506a0d1c2c234f0538d4c39e3430af85d87e85910bb160451a5830f7162c52058f14995fc3d206c00001ac80417902189f07d238e0160e2c02438901e0e1c09c3830298e0004237f,
0x46f249905b91e80d40001870d5872838b2ce8ddc2dc06b1f581144f626313c89884ea32f13982204ee0a613f8ef800032d13e1620b383dd1ef05dc5ba16f16e12640a048e1bd01b00000711f589ec2c627705309cc11006b0bb89e464827519105e47ba585017962407c59306a81bc77800018a8c886ac34c1a40df072838b,
0x42f63bd0378ef0f0e3bb13f8ef800037c1ca0e2c4f827413c09e80d82721ee802c2ee0520b883f42ea0c6242038891e0e524001882f23b00b983c40e00000358fac2de3da03682e06ec3e02ce0f744ee0a613982206584000bd8ef40de3bc0000c386303561be0e007183901b00e5071627c2c410147bc1770a305e45bc48e,
0x4a380db109806021609620c075c00401400481208263f10868f7c21e00338f800400e00204f81b40de3bc0bd8ef4f0e3bb1df0f387923d31e28f447863d01e08f3c76a3c91d88f1c1463c10000c380083152610c887b400b0b981bc2e20f024001880e00000b78f680d61770bc86242ee1360ba8a94b381d42c98c8c4ec045,
0x46c203d1c8842871e0ac1c681cc7020301be80e069202d2e307f0ba207e2668194b9a3872e58480b921fd2de81f0b7206c25a80ec69a0201ab833456403405000143584010d78fdc14a03225c901c6323f219610003563e81938d4ca5e2411898d1082e2b21958d5885e214083001c21220010600d44163ea10786e8422104,
0x476e1430c7850477413f1dc84f47702461f205b801617907705dc1da17510405cc40e171103051400c75300205ec77a7871dd8000e3c1aa0d689f04f42731ee85e092608503800002dc00b03585dc2f20ee0bb83b42ea2080b9881c2e22062c9897c4e43dd03687c44f631c13c89704ea25b2c410144fa3fe1c502ac72a016,
0x44ea20913f8ef8f0e3bb00009f04e427613d05e47d600b0ba8ac02e22ae0b7863c2f63bd0001d484f81760b9050c2f03ea002827c1d00a103616ec1525b801c0dfc2e437c031120818e48103785c801617107805bc1de2b201a06bc7ee0a31e08ec87903b11e385ec77a7871dd800014827413905d02ec1780388f8001213b,
0x47ee1771ee05e47d617b1de81bc7787871dd8ef879c3ac1e28ea878800005209f04e427613d01b013e3e00d605d07c048f07281c000006b04695fc4a827802285dc7b81791f58dd802a5b20250e281565c60c00ac80681af1fb81bc77827f1df1e1c7763be1e70ea878800005209f04e427613d01b013e2741f901144f220a,
0x464403812009087fc0090a084e027e20b09e86342761370a28018ea600438f800400e0021228f9800030e11f090848014201e8fc83c403c09a91444320003a90c606982470a18f6c1fa170005923c1ca16f07781c000006b04685d474657f12989d07e41731ed8e2815637802a8dd802a5c60c016d01725b20250ac80681af,
0x47863d01d88f1c75c3c60d88f087583c51d50f1077c3ce1da8f247643c83dd8efc00003d1878294694405004850c43413f07a914450434c01f0c6080458803d000007a37d1c08e3c27413c0a005104fa1780358fc86cc036007957c49603d1f9091803e03b00409240327530021c7c00200700109147cc00018708f8284357,
0x42ec3f423d87a00d80000358fc82f204313e0fa428a2bf0a0868427a1a009d867cea60eb2270a0007635d15881100e20101bb82746f20371be00446fe02e25b818c70002125c00c8716012261808c71c02c0d700283560c9257815c34602a258805c34e02b0d6804c34a00c259808835200d25a003898c0590378ef0f0e3bb,
0x47643c81d88f1c75c3c61d60f147543c400000f461e0a520380242820f80a1886827a0c009d83d08ba16f2288a0889a35c1ac02a069803e1a400bc6304022ca07dcb1007a2c201240d400003685c4b0c1070bc810c4f83e90a2801827e083227877c0de3bc3c38eec00003d0d60ac00e037d1bf0e0471a38f1a59d4880c0fa,
0x42ee04113e8e682f239938f0010ea44061a5101471c02c1c606e07160121c000846fe02e1be00446f203703880405620440d7002835200d0d380ac34a00c0d180a83560c90d6804c98c059262060498602325c00c896e06325a0038966022258805c95e05713f8ef80de3bc3dd8efc3623c21e18f407823cf1df0f3876a3c9,
0x40161770c405e431417b1de9e1c77600003805c02e816e0b909ec7ae0050508f5c13e04a0518f047543c400002903565b220500283523fa0d28fe43463f80d38fd835e3f7052901c61c0020d5810800c0010d88f0800003d0d61c7c80a0451398ca84ea25b13c8c684ee3192cb039cb1007a2c201240d40000368fd04f6398,
0x43440000a2050827413e22890300aa5b40bd0de411c4b102691f418a3111f6884006a20f1eb08347aa20b1ea00140ac32d02f8cac1443290508c940e231d03493340ca4cb0ff93243fc4c503e92f43f400701c843c0065341e0084c0303ac1e28f247a63c71e90f147a23c11e78ee479600038f0c3c5661ab03585dc14240b,
0x488e08a0bb002c6840d30bc810c4f804513d8f5c2e60c20b782104f225413a894c2ea0c30b883e44ee3121398c448f406a2bf02340d40000a28018ea60041bb0054b6440a15900d035e3f7052901c7743cc1d90f2075c3c61d60f141463c10bd8ef4f0e3bb13f8ef80de3bc00000f4e3c30f0d581b00e040d004850458013d,
0x46f806224508a49020c615900d035e3f70518f047743cc1d88f1cf0e3bb00002900e2175207002428209909e850c27e08309d82fc8ae0b1227877c89627c22485a86a41ce1a5096868c2591a20580b1c11b2c30dccb041ed2c0045470c04f1bf02a46f40d71bc0154b840932dd03a0b6c11c2da02e413c005050902c286081,
0x42f213a15900d035e3f7052901c2f63bd1d90f2075c3c61d60f141463c13c38eec00003d1878ddc0e241000585bc10a17102885cc0de4920bc12101c44800310e3c1583810180df40705cb09016f40f85b903605ec77a3c31e80ed47923b11e380005660710bc05d82e80a1207801413e09305081b0b8604f2dc00e070e175,
0x41745c8039970015438c05b0e102e649017092205ae00701c843c00631002692c009631204f12c80f63c11e78ee47963ae1e30eb078a00038f0c3c5661ab036827c008171208802c2e60c70b8888c2de0c424185c88fe28e23e87b06fc0a91bd035c6f00552dd03a0b6c11c2da02e413c005050903c2ea40e0bb83e88f628c,
0x47201f81c205cc92c2e924a0b9c9102d80b9002c2e2411002815865a05f26682f0ba00161ca01409303de00380e421e00329a0f00426018188013496004b18b08c096c17c1e38f4878a3d11dc8f2c2f63bd1e48f4c7643c81d60f1400071e1878acc35606d0ba027c2f01760b710487dc2111f68c940e231d03493141764bd,
0x400e039087800ca683c0109806062004d258012c62409e25901ec7923d31e08f3c7723cb1d70f187583c50001c7861e2b30d581b413e16f1fd81b821400720d81d821218b0838200010014001842c8263f11068f5421a3fb1058f504223ed19582886520a118e81a4996121264860897a0ba2e70368b9810a2e002a87241f9,
0x403031002692c009631204f12c80f63b91e58eb878c3ac1e28000e3c30f15986ac0da09f0bb904c0e638c05b17241764900d713100e23c11e780005661ab036827c2ee3252088fb84223ed002815865a05f19281c463a06926682f098a0bb25e82e8ba00162e401ccb800aa1ca01407180b61c205cc93014a2480b809102d6,
0x480e27f1df0f0c7a03c11e78ed47923b11e3828c7827871dd800007a71e18786ac2e83ec20905dc82616f1fd8000e3c30f15986ac0da1780ba027c7d63eb13e810c4f618a13b86244e60ee3c38eec0000700bc8f2c1543840b9970417448816c92f00d231c1f688407dc32520880140ac32d1f6001c07210f00194d0780213,
0x43a634d0e60d2420c27c02289ec7ae27913005cc13827705305c45a616f16909d463027318b965c52c5951bd92140d65890f892043de5850b80e3c15838d0398e0406037d01c0c542a25cb09017243fa5bd03e16e40d84b501d828000a09f1f5851400c75300201b081a1791e581c482037600a96c88142b201a06bc7ee0a5,
0x44584900d685d07d806c20681c482037600a96c88141aa0050ac80681a91fd06947f21a31fc069c7ec1af1fb829480e00701c843c0065341e0084c03071f2028f247a63c71e90f147a23c11e78ee87983ae1e30eb078a0a31e086c47847871dd800007a1ac1878fac34c13a206050c10413f060917850e4500f111300c235b,
0x400e42303b842c3181070400020028003056883c7ac1091f3945c20420d1ea88407dc20b1ea00140ac32d02f8cac1443290508c940e231e0ab0c4813c31002693341784cb09093243044c505d92f81d24b203d92c009609e00282843fa5d000b17381b45cc08517200e63940280e483f23900fc0e3016c498117125845a494,
0x43623c21d60f1476a3c91db0f287743cc1de0f3477c3ce1e18f407823cf1d90f207543c400000f43580701ea00000da1f3035823c91422924083180de3bc0000df470c0700ba8f4419c2101f9949c1b83230800c8436831f1190c6c3663180500c500e00041f404347be00038f0c3896a4b925d12f89804c20d58f000d010c,
0x42821381228f986ee09d257815c6f20371be00446fe02e25b818c7000211c580487181b8262060471c02c26301644f83e9158811035c00a0d58f00986023260813097e06425d81609700320d180a89620170d380ac34a00c259808835200d25a0038148401196100061e3eb3a98010e3e4050378ef0f763bf1d88f1c75c3c6,
0x40464c102612fc0c84bb02c12e00644b400712cc0444b100b829080232c2000c3c7d671f2028eb078a3ae1e30ec478e3b51e48ed87943ba1e60ef079a3be1e706c478400001e86b07aa00909f82f42862be223043c62e2281a1857c9061f00bb0fd0afe1e903600000d63f209e868027619f2270a006964060bc8f2c28a006,
0x409e13f10e84f434813b0d197082fe17620791586c60a00028d4c1fe09f074851400c75300d0ac80362a70128ab40502b10148abc0482a90130aac04e14109c09147ca17909d05d481c0a500986b07aa3ba1e6028c7827bb1df8ad478600001e81c497c3d400801c07a81ae00506ac7801a9006869c0561a5006068c0544c3,
0x40520a50098abc0482a90130aac04e1ac1ea8ef079a7bb1df8ad478600001e81c428617705093007ce04024783946442c71c502ac8b42842e307f06ae0cd159006c54e02515680a0562029052804c55e02415480985560270d60f5477c3ce3dd8efc56a3c300000f40e21430bb82849843d60a48c7858648b0ba8508012386,
0x47e610d1ef8000e3c31e18c8c5464432018d0c387d60462438a446342c11c103608a435e2df05f869e155159006c54e02515680a0562029052804c55e02415480985560270d60f5476c3ca3dd8efc56a3c300000f40e21430bb82849743e802e12345283201628e201b24581b2971023c3550ab8ac80362a70128ab40502b1,
0x47ce32304d916c11835606613087ac3140410c607b644c0308d3404034901692e40624b501d9d4c0342b200d8a9c04a2ad0140ac40520a50098abc0482a90130aac04e71f04a09180b431f0a2915c16235202a12f87a81ac1ea8ea87883b51e48ec478e7bb1df8ad478600001e81c42861770508fb01b80041f7949819c210,
0x40604b80100e001c434c1ed92140a475300d0ac80362a70128ab40502b10148abc0482a90130aac04e24602d027800a0a11f602940261ac1ea8ed47920a31e09eec77e2b51e1800007a0710a185dc6303d601b12b812434304516cc02a4460408ddc82030e1f58c6c1304530580d381964ba1f40c841344590590d5010c4c0,
0x48b20b222982c061e4101ab03306a80861a7032c6ec01526101b49801fb25d0a64b6404a04f00141423ec159006c54e02515680a0562029052804c55e024154809855602738f825063e14522b82c46a405425f0f503583d51d88f1c77c3ce1de0f3476c3ca1d50f101463c13dd8efc56a3c300000f40e21430bb8f9c2fa5bc,
0x46f00552dd03a0b6c11c2da02e413c005050903c56401b153809455a02815880a455e02415480985560270bc84e82ea40e052804c3583d50bd8ef47643c81d70f187583c50518f04f763bf15a8f0c00003d03885d87a817b25a00b4b700381a401846f8062226820890203f18a8fac6303d6191826c64209a18d82608b608c,
0x40760a0002827c7ac0a5009851400c75300d06b07aa3b51e48ec478e0a31e0800007a14209d0fa001213f04184f428644f0ef912c4f834a04f8d181944b60be12c80f61450031d4c03414109c09147ca1ac1ea8ec87903ae1e3000007a14209d027c7ac00b0b9831c2e22230b7831090617223f8a388fa1ec1bf02a46f40d7,
0x44f22a713b84d84ea2a613983b40de3bc13f8ef8f0e3bb00001c07003191a20de42ee3d41f385d87a81421f404ec7ac00001e81c47d8005050847c13e04b263021c96205e1ad0a1c68a16a22f86988900bf052804c3583d50518f047863d01d60f1400003d09d8f5881813f06091403c444c0308d3404034901692e40624b5,
0x47b634d01012e406224602d05087d013b1eb1d4c0341ac1ea81bc7783ac1e28ed47927bb1df8ad47863c91e9800007a0a12580fb408a27b08409cc11027d0b009e439627712b89d439458908c960022a06a00001b40d627f1df01bc7780000380e006323441bc92147ce1150350000b0216003681ac4f804524203f04f6188,
0x400006d02812607bc17707e05cc13816f06405e479617b1de81bc7780000380e506323792420f5022a06a00016042c006d02809f07d44981ef05cc13816f06412147ce1771ea0de00aa5b40bd0d1429e1791e581c47d838101816f40f839500b17440fc2b200d8a9c04a2ad0140ac40520a50098abc0482a90130aac04e318,
0x40520a50098abc0482a90130aac04e3181ed8d340404b901889180b475300d0c5010444c0308d2405a4b501d8c4442e4490b50d100bc4b01f686b07aa1421f404ec7ac3bc1e68ee87983b61e50ea878817b1de89fc77c06f1de0ec478e3b51e49eec77e2b51e18f247a600001e82846f23ee00585d444417111091f011c06a,
0x409e5bf06c16cc02a45b0460e1c2e83831ba8ddc0d435606a922c28e48716a11ec1085921f085b801627c02289cc11017706285cc35227b18989e439627712b89d439458908c91f011c58008a81a800006d03585d41f617102892107a871f04a05e47960711f60e040605bd03e0e5402c5d103f0ac80362a70128ab40502b1,
0x407a0a103585cc7da0d42c087ac4f818f23e0310ea601a0a10fa02763d60bc8f2c0e23ec1a201789603ed0d60f546f23ee00000f414206b0b78fc81b23890fa971023c5910e8130410c35505911601343201f58c7c28a31b04c0c3c102457058914c1604470450d480a834e0658d0806c4be0bf92e82fc4ae0490c8c1365c3,
0x46f03870ba16f87c437703509f055e48d16d922c29048616a91ec1842b200d8a9c04a2ad0140ac40520a50098abc0482a90130aac04e71f04a05e47960711f60c607b634d01012e406224602d1d4c03431404111300c234901692d40761ac1ea85087d013b1eb0ef079a3ba1e60ea87883b11e38ed47927bb1df8ad4786000,
0x448c05a0a10fa02763d63a980683583d51d50f1076a3c93dd8efc56a3c30378ef02f63bd00000f41424851a10fac7d632104d0c7c28a31b04c0c3c102459059115c162453058111c11432304d8d5010c35202a0d3839a34201b116c1184c008f12f82fe58a0f912b812435606a97141b25c30278e081b05b300a96487c2389,
0x47de5280de88407e600038f0c5461c10c18c8c886343201f70054b640921bb823495e0362bf834c4f83dc0bb002c2e63ed0b881442ea0fb0bc8f2c2de3f213b82984e608813d8420b1211903500000da06b0388fb07020302de81f056401b153809455a02815880a414a0131578090552026155809c6303db1a68080972031,
0x42e20510ba83ec2f23cb0b78fc84ee0a613982204f61082c484640d400003681ac0e23ec1c080c0b7a07c159006c54e02515680a0562029052804c55e024154809855602718c0f6c69a02025c80c448c05a0a10fa02763d63a980683583d51de0f3476a3c93dd8efc56a3c30378ef02f63bd00000f41424851aa0fbc3b2004,
0x40e23ec1c080c0b7a07c159006c54e02515680a0562029052804c55e024154809855602718c0f6c69a02025c80c448c05a3a98068628082226018469202d25a80ec3583d50a10fa02763d60bd8ef40de3bc1d88f1c76a3c93dd8efc56a3c300000f41424851f983647121f52e20478b221d026082184f83dc0bb002c2e63ed,
0x4f763bf15a8f0c7923d31da8f2400003d0508d387c41f22c587347040d81a782c0b7c3e2229026090c04618d0fb864209a22c82c86a83ef0868f7c61e08122382286843eb191826c8b608c1ab0354b243e113e0f702ec00b0b98fb42de3f213d84204ee0a61398220b1211903500000da06b0ba83ec2e205138f82502f23cb,
0x400071e18c8c5464431a1900c387d60d82df05f87061f225d832cb161cd13e0fa82e609c03500000da05024c0f782ee0fc18c0f6c69a02025c80c448c05a0a10fa02763d63a980682de0c82428fcc2f23cb1ca8058ba207e159006c54e02515680a0562029052804c55e02415480985560270d60f540e23ec1db0f280de3bc,
0x4afe0d313e0fa82e609c03500000da05024c0f782ee0fc18c0f6c69a02025c80c448c05a0a10fa02763d63a980682de0c82428fcc2f23cb1ca8058ba207e159006c54e02515680a0562029052804c55e02415480985560270d60f540e23ec1d50f100de3bc3dd8efc56a3c31e48f4c76a3c900000f41423421f68fb821a3df,
0x41904851f98c501043181ed91300c239500b0d3404034901697440fc4b901892d407675300d0ac80362a70128ab40502b101482940262af0120aa404c2ab01386b07aa71f04a09180b41421f404ec7ac1791e581c47d83bc1e681bc7783c91e98ed47923b11e39eec77e2b51e1800007a0a11f78054b640921bb823495e036,
0x496004b04f00141423ef052804c3583d50a10fa02763d60bd8ef47583c50518f04f763bf15a8f0c7543c400000f40d63e106c8e243ea5c408f16443a04c10430d5416445804d0c807d630f040911c1143421f68c6c1304530580d387c432304d916c11835606a96487c206a00001b40a027c1f512607bc17707e05cc13816f,
0x455602704f00141423ef052804c3583d503600000d63e10388fb076a3c90378ef01463c13dd8efc56a3c300000f44fa34d1f1002c2de0840bb83142ea2220b986a42e222123d01a88f808e0bc8f2c0e23ec1bb0054b6404a1bc0154b680b9159006c54e02515680a05620291578090552026155809c62221722485a868805e,
0x453232104d116416435404313003f632304d916c11835606613080da09e00282847de0a500986b07aa1421f404ec7ac06c00001ac7c20711f60ec478e06f1de0ef879c0a31e08ef079a3b61e50ea87887bb1df8ad478600001e89f47d40301c007c4b7a17d2c40730970020159006c54e02515680a05620291578090552026,
0x4ea601a0d60f542f23cb0388fb02843e809d8f58f0e3bb0bd8ef47543c40518f0400003d0b70f6c0705b90bd8df02e04b4016961020c34803091341043151f58c607b634d1f11d4c0342b200d8a9c04a2ad0140ac40522af0120aa404c2ab0139c7c12824602d0c3c1024470450d0806c4ae01d0c6c1304530580d381964ba,
0x438a5510b595541bc00012409106902461a600e47ac40412384d407a3d70001d4861c1431ea863c2dc3db13e8fa82f23cb0388fb02843e809d8f58ea601a0d60f5400003d1eb8f704ee1361398f742ec00b13d8f5ce3e0940d5817461e081223822868403625700e813c0050508fbc14a0130b88ab82ea2b00b98abc4fa3ea,
0x419e24600f890c7ba13d06004ec1e82410e108fc48e44d08895442d614500309240321431ea8000ea42441a18c380723481f0802427e1300a0861c28a00609d83d027a0c001e8f5c0007520a111304863dd1ff090c4862410df88fc48454a0ee00d801e03d1eb80000743431ab8c3864414201c0f6c03e2410e1090c38e23f,
0x47040d81bb00545640340d78fdc6ac0cc1a100d814a0572e3060098406d2e20e14b7c3842d9012895c03a01d802028a0061248064ea600438f810448a3e51da8f247623c73c38eec7543c41df0f387783cd1db0f2800017703886b413e3e2004850417c13d10a800028814209d04f888e3dd004850417c13f05e91182d054b,
0x4a2e3e11f8843427a000087104c7b601f123833c4821bf2a505a088e3dd09f83d4276144121871c47e1c522885b0aaa0de1a6808097217d2de00c07000e224281486323eb18a00fc9000621be80e0b7217b25a00b46903e101c0f6c2863d5191810064205c18d811861e0fa247839491a2942438a448f628c1c502ac7100d9,
0x407a3d700000e8ad24651b00fa801214116804fc44013d16784ec59c0000a205088c83c30220ac00361ae01a0a9c04a2a90130aac04e2ad0140abc0487bb1df8ad47867871dd800035a2b21f0805000a340001842c00e0392098f6c21e00328b8f844260180001c7801030f1f400d442210210788f441a23c10588ec000212,
0x40ca0a5079133007a09f1f106b07d22b11f60d807d44641e18e542f24980d815a07c61431ea8cb080030f1f4002431c0700c409e87b827307689dc26c03b004051400c24900c9d4c00871f020828c7823c91e99e1c7760000bb89f07da1d615900d0ba026f0d78110f0e3bb3dd8efc0003941b08ac47d800f01b8a2807228b,
0x490428f23f0dc08f406a23e02380d40001c3013c6fc0a91bd035c6f00551bb00540e23e22e1024cb740e82db0470b680b92d9012813c00505283c85623ec03682e021e00338f8104b380d613e0fb45643e1050819499803d0378ef07743cc1d90f2075c3c61d60f147543c40518f047923d300005dc6c21ad1ca0f7000a0a1,
0x447c0381f6001c21a2bc084866421619208384f886227820e85946582ec18c100893038203500000da1e80040fa08f40fa087800ce3e0410378ef00001780bb8e546ec37d1c08e3c0e030f1f1001c21a06808581b821205b083819c84607720d81d882e07520a81d00103e818f08a862c2271890b4461c1461880314914174,
0x47923d300005e02ee3610d68fc849e56614408f87d803600780e47de2461fe850c7aa03b00400f47ae0003a90d1069234a1a68d386a83561ad8d7c61c3f120184fc10613b05f913c2264490b48000ea43441a50d5848e0391f7903027e0c122807808981de09d902406c00f01d802028a00601e8f5c0007521a48d346b6142,
0x46aa1571a785546981541a585486900fe1a2853c68622f15803c89941832630164986023260813097605825c00c896e06325a0038962017257815c14800504f82f0ba00161ca0f7014206526600f45643e13a98010e3e04113e0fb478e3d21e18f4077c3ce1de0f3476c3ca1da8f247643c81d88f1c7583c51d50f101463c1,
0x40b24b801912bc0ae0a400282840760710c700207d071f020869436a1a90db027c0da1b11e10f247a63c31e80ed47923aa1e2028c7823b11e38ef879c0000bc05dc35830f261068834c4b51f984e40e03e213d895861c3f11c709b870026b1be09a46ee2682e509b4b7826a2dc0754afe0d32d98cc86bc2371ad05606ae0cd,
0x41400050d78fdc14a00e25a8fccb380d613e0fb435a3f203886380103e838f810434a1b50d486d813e06d0378ef07923d30d38fec3623c23c38eec1463c11d88f1c77c3ce00005e02ee36118793083443f600702907ec4b50158ec478e0000d38fec7c439411d0e380583800108df002237704e86b80141ab15513303084c6,
0x421e00338f810435a3f20518f047863d01d60f143463bb0d38fec3623c21df0f380001780bb8d8461e3f8002827c2f80a101d92dc4604b40a88c5c0ec31405710680dc41904b028c7823b21e40ec478e000004829035610b1f9805c1483f825800a87583c5000068c7760b8036000072a016035902cba207e0d50028564034,
0x400017718713080e03781be8df871038a1c7841c0083fd00f890461423f126891c3862430ad958850a550030000049024418a0d246b60371fb001414211f04f812c98c1b9258813464c10e18881d085609720a019c20c0070858fcc21a2b708484fc84e34f19108cc35400a0d48fe834a3f90d78fdc14a0232610fd80103e8,
0x44861c41238fbcaa627f01c003c06e3f61ad022469002f1ab811c6aa1091a5841c68a0d42cb0a5cb080902c982d4b221762c385c4b0228d036000090203f035839862a3da24986bc64627619389dc00401400380e40760081248064ea600413e0fb448a3e600481208263db087800ce3e041213865885609701e8f5c0de3bc,
0x47b610f0019c7c08203d1eb81bc7780000bb8c389840701bc0df46fc3811c40e2871e3930838ff840413c004890003e13f041890c38844f089954c4fe14500309240322451f3050c7aa03d1eb8000ea430e01c88f848c13a0a00d287ec24f2b30a2047c3ec01b003c07600801e8f5c0007520a10d2469a35b1af80e07de3fc,
0x448c23f0e011643ca4490b495344f20381f7883448252e1aa0d5421234506a0d784c235a0448d3007c3480178c9835e5910fb16043d659a14c16581ce58803d161009249207301a800006d08b12300b847c0d50c804ea3101a100107fa20b0c290ac12e4240ca90500ce21300c051400c27c1f6850c7aa7530020024090413,
0x4b140a709e002469c3f509f84c02821872a8856c21e0030a280184f83ed0868f7c2863d53a98010e3e04101e8f5c0001771870e0820c06b18c8d2448c13a1218f6c01213f09804f434a2421fe116c3cc357023964c1c848e0200c8821a52a120084006a20f0dd947c68e317114120c6e85860838d287ec14116204ec17e247,
0x498204c25f819097605825c00c8e3e0410d280309660220d4803496800e261808c148401196100035a3f21878fe00de3bc1df0f387623c71d70f183623c20d38fec3463bb1da8f2476c3ca1dd0f307783cd1d60f147643c81e18f4078e3d200005e02ee36101c8c447de1660020fc083c2b318d811821000724384682162ac,
0x44863db09d82fc48e24611f87008921692a689e468a0d41a600f869002f2c087acb1007a2c2012463040203500000da11623e06a828a00612480644f83ed1228f982863d53a980107060530838ff87240a3265060c71c02c26301647160121c480f07000211bf80b896e0631be00446f2037258805c0e20100d700283563c0,
0x440823f10184f80121411fe04f47ec14500309240322451f3050c7aa0003a90c3848c13a1210ff403e24115208fc40a24900c8000ea424412309082823fc00f890440423f100892403203d1eb8000ea4244123090827a3f6003842c41c109155843c00600038f043028410612304ec7e040c228078427e2042aa871848001f,
0x406e4b100b81c40201ae00506ac7804c102612fc0c84bb02c12e006471f02086940184b301106a401a4b4007130c0460a42008cb08001ad1f90c3c7f006f1de00f47ae3be1e70ec478e3ae1e306c47841a71fd868c7763b51e48ed87943ba1e60ef079a3ac1e28ec87903c31e80f1c7a40000bc05dc6c23491230f9803e241,
0x42e41760ba0f0400a0a31e0800014809e0500ef000006f1de00000e006c0350fd401e03d1eb800007403801b0f6c7b631820101a800006d148162814e34e1fa95442b62421fe84ec7e027c1f684347be1431ea9d4c008383029841c7fc392051932830638e01613180b238b0090e240783800108dfc05c4b70318df0022379,
0x41425b41fe02e47583c500016d013e3fb0258eb078a000258027c7880571d50f100004af0528fe01243aa1e2000095c0a12d90fd80943aa1e20000b6409f1e100e87543c400012b813e3be02289fc77c00013a09c84ec27813e09e877600a0d88f0834e3fb0d18eec0001a80d206b035c1aa1de802c2f63bd00005b82f0170,
0x4b7440d0740ec87900002dd027c81617c1d90f200004b604f8f1c01c3b11e380009680a520501b07623c700016e414240901d8ec478e00025a828480e17b1d88f1c0004b504f96e478c0221d70f180004b305290182383ae1e30000b6c09f20281ec75c3c600012c813e3c500b8eb078a000258829480817a1d60f140004b0,
0x40c83ba1e6000097e0a520b05fc7743cc000028497c5c220a824c7743cc000170813e4140748ee879800025f027c7940581db0f280004bb0528f240643b51e480009700a520981f076a3c900016f41424120188ed479200025c828482217d1da8f2400009f2de92e47900631d90f200004b705290407063b21e400001424b6,
0x478e3d2000027cb9e4cb1e801647863d0000131814a41c0900f0c7a00002e5828483611f1e18f400004c7050906870c3c31e8000013e5cb2638f3c0fa3c11e7800098a0a11e7008c77c3ce000130c14a4190c00ef879c0002e3027c83006d1df0f380004c204f8f340983bc1e680009820a520b87ec7783cd000130013e3cc,
0x48480293dd8efc0001ad0520ac47ae13501e8f5c000752123850c84613001e8f5c00075212184fc84420201e8f5c00075212084f48423a101e8f5c00075211f84ec7a61841e48f4c0004cc05290800fc3c91e98000ba20a120f81947923d3000133414241e05e0f247a6000266827cba23d20c18f1c7a4000265029483a121,
0x407e31505200000742470380de86fa27d0bb912caa03f41e085bc10a17102885cc0de492073121023048004781a87ea06d1fa05e47960000380de06fa37e1c08e2871e1740bb10987b60370ee00e42d000001d152888c3432128ef013e3be050907895e03605283c899803d0000d845603420d68efc0887bb1df80005621af,
0x483838b0090e0004237f01712dc82037c0088de406e4b120201c40201ae1de86ac7804c120b930c8324bf20b12ec7924b820986940184b320306a401a4b4205029080232c20011282862412109d4c00871f000801c00400018706b027a315036909c7b603703000e43ba3480178d1c2c2584048160c3dc06c1fa81ac11e481,
0x47924b82099c7c00200700106940184b320306a401a4b4205132883a0a42008cb0800000187091c2741ac09e90201c258901f12140a434d2040c647dc0390ee8c6c08c3470b08c8c08032102e121c1685830f7123c12248d07184347be03b0040dec2a03830298e2407827c1f48ac484817621305d47a23870270e380584c6,
0x47ea06d2138c503865501fa04fc33823f100914843644a0a184347be10f0cd10c07fe03b004050c7aa37b0a80e0c0a627c1f48ac4848753002041c7fc17621305d47a23870270e380584c620e0e2c02438901e0e0004237f01712dc82037c0088de406e4b120201c402039205186b877a1ab1e0130482e4c320c92fc82c4bb,
0x465840022b026447e2050a000242863d509e902028a0063a98010e3e001003800800030e12384e835813e0358fd000e10b0ca04240b641f0b3105c4e20041ed0c6c08c3131120c8c08048708d11fc6e248f072162814e5820b0964808e34e0f18d183ba35620180e07d835a0448d3007c34801796581ce58803d161009206a,
0x48603ff10980606c03ea2320f0cad03e3124806407600813e0fa45624240bc8f2c20e3fe0bb10982ea3d11c3813871c02c26310707160121c480f07000211bf80b896e4101be00446f203725890100e20101c9028c35c3bd0d58f00982417261906497e41625d8f249704130d280309664060d4803496840a2651074148401,
0x4148401196100027a4080000c3848e13a0d604f87de3a0085001c41c03510686f821213f105840c4220ce295843484e1da28c89c0a4e0dc0020f6863e14919181009163772478390b1c1cf2c9011c6a416d1ab100c6223ef01c0fb06b40891a600f869002f18a00fcb2c0e72c401e8b08049240023c21a3df0878668012278,
0x48ac0992268678280009228903021a3df01d802028a0060a18f547060531c480f04f83e91589090ea60040bb10982ea3d11c3813871c02c26310707160121c000846fe02e25b90406f80111bc80dc962404038804035c3bd0d58f00982417261906497e41625d8f2497041338f800400e0020d280309664060d4803496840a,
0x464205c24382d08fa1162c385c491e091246838c42601801d8020ea600438f800400e0020000c389843781be8df87043881c509f42ee44c22781b47dc3ee18c014862803f24203849000902c480f8b0a02f1a687806921de01b0f6c07216d1a9873c636046191810064205c2c78a4c90e0b4247824491a0e30360fd40d63f4,
0x42863d53a98010e3e001003800800030e12384e83583da003842c32810909f907c2cc4270ed00107b410d1ef843c3344301ff800061c4c20830c546343221fa00d441e1bc10686f84221bd105840ca461d82958434a521d928c89c00083da18a00fc9000902c280bc6921de01b0f6c07211318d81186221aa1a5841c646040,
0x40da3ee11f880c8a421c227020c89a0c109f0fbc20e3fe0bb10982ea3d113e0fa47240a31c700b07160121c480f070e04e1c1814c7000211bf80b86f80111bc80dc0e2010158909035c3bd0d58f0035200d0d2803099441d2631070986419260905c97e41625d8f2497041325b904096840a25990189624040521004658400,
0x435a0a51f78f2c0e21790bc0fc87283dc24c06c06c03ea2320f0c2863d50a28018ad03e3124806465840001d8020ea600438f800400e0020000c3835a1771f7011c6ac0792c98390abc24c24701006443f418d811890e11a2c5029c69c1e301c0fb06b40891a600f869002f18a00fcb2c0e72c401e8b08049240023c0d43f5,
0x414a3ef0d60f686c03ea2320f0c2863d50a28018ad03e3124806465840001d8020ea600438f800400e0022a5833c00030e12384e87e23f11af08dc6b41581ab83346aa1571a785546981541a585486900fe1a2853c99441d2631070986419260905c9763c925c104c96e41025a10289624043a98010e3e001003800800030e,
0x47e254b06780ec0107530021c7c0020070010cb0800000187091c0723d70200c8849648f07215786ce592023800048e45a1c509f42ee0390358d5c77e3d71580efc14a3ef1b00fa88c83c30a18f5428a0062b40f8c49201919610000760083a98010e3e001003800800030e1a106b47b43dd09f82f488c4251a10efc5623d7,
0x47ea06d0bb16402123540f2916043c45b1630e0c0a638901e09f07d22b121205e479617621305d47a23870270e380584c620e0e2c0243800108dfc05c4b72080df002237901b92c480807100806b877a1ab1e0130482e4c320c92fc82c4bb1e492e08261a500612cc80c1a900692d08140a420086b47b4343212911c28213a,
0x497e41625d8f249704130d280309664060d4803496840a052100435a3da1a1909488e14109d0fc4a960cf19610006281c32a8018006c3db01c8f5c0760083a98010e3e001003800800030e1238d2469a3bf053962c23434e0f2121808c5561250c687d6323126157c0f23571df8c840b831401f92343ec318201120011e06a,
0x470227d0bb80dc0da34c1e98fac636046191810064205c24382d091e091246838c0d83f5035839c6301c82cb8224aa808b1ad8fb02863d511f8f4c7060531c480f04f83e915890902ec4260ba8f4470e04e1c700b098c41c1c580487000211bf80b896e4101be00446f203725890100e20100d70ef43563c0260905c986419,
0x46f203703880405624240d70ef43563c00d4803434a00c265107498c41c261906498241725f90589763c925c104c96e41025a102896640625890101484010d68f686864252318b288a014422385042743f12a5833c65840001d8020ea600438f800400e0020000c3848e3dd0290c641a2484070955450258901f000048e451,
0x400c5681f1892403232c20000ec0107530021c7c002007001091c7ba00018705dc77e09024080fcb0a02f18a8fd06923bf18d81186460401a60f4c90e0b424782440d83f50358a60b362611af8db406c3db01c8f5c20e3fe0bb10982ea3d113e0fa47240a31c700b07160121c480f070e04e1c1814c7000211bf80b86f8011,
0x430e06b02489087fa58501784ec7e03491f3041c7fc1791e58e4814638e0160e2c02438901e0e0004237f0170df002237901b81c40201ae1de86ac7801a900686940184ca20e93188384c320c930482e4bf20b12ec7924b820992dc8204b420512cc80c4b120202908021ad1f709f07da10d1ef8d807d44641e1850c7aa145,
0x48264b720812d08144b320312c48080a420086b47a632c2001c7c00200700105dc77e00018701c07143d720c02787780a120f171c1560a51f7933007a2b21f08d807d44641e1850c7aa14500315a07c624900c8cb080003b0041d4c00871f000801c0040001870e2835a3d301f920012031521384f001206c1fa84fc844141,
0x448e3dd0bb8efc00030e0380f9877a1af00906ac7801a900686940184c320c930482e4bf20b12ec7924b820992d08144b3203029080232c2001c7c002007001000061c38b0d60f7c84c38e01605d47a23870270e0004237f0170df002237901b86b877a1ab1e006a401a1a500613188384c320c930482e4bf20b12ec7924b8,
0x480003b0041d4c00871f000801c0041771df81c07cc00018706b47ae3f503682e00d608d2ce098cafe25513d0f9072a0161bb005435605d2e88f48b643c225708bc13c3bc05090786843da0528fbc99803d1590f843583df1c50f5c6c03ea2320f0c2863d50a28018ad03e3124806465840001d8020ea600438f800400e002,
0x482c4bb1e492e08264b420512cc80c0a420086b47ae0701f31c7c00232c200001c0040001870efc78217306385bc18817916f920c2e447d0f60d5819837e0548de00aa17107e930879a5ba20596d07f648f07285d481c09e1de028483c38a1e982947de4cc01e8ac87c23601f511907861431ea851400c5681f1892403232c,
0x43580a11e490982ee3e20ba8f442f23cb1ca08e871c02c1c5804870e04e1c000846fe02e1be00446f20371bb82740e20100d70ef435200d0d280303560c9266108098c41c261906497e41625c104c96e41025a1028966406258901095e3f81870efc0001ac0528f0077a1ab1e006a401a1a500606bc0204c320c930482e4bf,
0x47944b21e292c078809e1de028479210b1f980207d010f0019c7c0841aa1de86a47f41a51fc86bc7ee0a51e00c3877e0000d60f3400e10704b84241e610d0c890a821c41c057906015c3270dc8c644623150a8931c8344b920892d480e10f001842c7e60081f41c7c0841aa1de86bc7ee1a51fc86a47f40a51e00c3877e000,
0x46fa0382dc90245643c90d60f340000a405080240e23dd1ef05bc2940000bb05e09303da00c9d4c77a0001248f5c00c7531de800028a3d50041d4c77a00001d8f4c7c21ac1e680005643c91f286b079a0001228f000341ac1e68000ea63bd00384340d010902d841c0ce42303b905c0ea41503a0c782ac31204f0c4009a4be,
0x43de48b115120044a1761ed12647be386027970882a35307f8df40705b92048e5402c5d120f85e47962b21e486b079a0000508c5463c07025f0eec77627913109f439c27b12e89dc64027518f89cc63c59d05b963823606a1fa81b40a00001ca0c780e03521c392647be2260bc103c9000620ba90382ee18e1a480b496a407,
0x461c3bf000029014210d1f1807c48e15d1218c0c48230211f8c0448a3c01248f5c00031e2ad8f8801214105f04fc17a13d10a84ec2821451ea80002844471f08f6c07216b01b8d90aa00a42ae8c186280ae20c864464234d0040fa0e3e29e087884c8440682120ad40763d31870efc0003480868d5448e3df1fa81ac2e806d,
0x416634901692d480e34d01012e482236101e933483c7531de85147aa2451e009247ae1ac1e680001420391dd834448c3d62aa83780703db01b8d84ab63e21a9015097c3bb0388f7463e07718c02bc6280ae0040fa0e3e29e087884c84406820e864c8321911a480b496a4071a680809724111228f004923d701d8f4c3583cd,
0x47020302de904872a0162e8907c06c3db01c8eec21e0030040fa0e3e0661590f243583cd1870efc0763d3000028421810612381c027a3e4003842432e10b0a010a821c4280ed8c9c49c325184958c3ce56106f917835045c07c043c0060081f41c7c0cc30e1df80006b435808600dc20c2470a08f588461421e189187ac465,
0x40d43f503681409303da0bc8f2c2de0c80b982700003940380ddc9081761f28f042e60c20b782108f406a0350fd40da06b0bb81482ea0fb0b881442f23cb0000e000e037718c12147a83e72420f506300af20e83cc21000708582586f005520c02b8b683fc18a829096205e2a88d6c68a35822603008921421a480b496a407,
0x413e34b13f154c1a031703b0c5015c41a037106412c10a00384241e641c0578df40705b92048e040605bd2090e5402c5d120f843c0060081f41c7c0cc37600a96c87ec4af01b0d0c0f04471f0850c8460361ed80e47762b21e486b079a03b1e99d4c77a30e1df800014210c083091c0e03181f30f042ea0c30b883e48f406a,
0x4ea63bd0000d804823ce00484fc1ea13b0a211445025540688c607cc13d1f205047ac0711ee80207d01432119c7c0cc34d01012e48223590db931479c10d1f180d87b60391dd85147aa30e1df9d4c77a03b1e986b079a0000520d681421061238f9c7ea06b14781b43de483113920044a1761f292147a837e05496e881a4b7,
0x4158381018174483e4cd20f172c8365bd2090ac87921ac1e68c3877e7531de80ec7a60000520d681423ce00f890c26823f09905087864651f515a07ac2411e709147802491eb9d4c77a1451ea80ec7a60001b009187c601f121894847e2501228f004923d7000090048c5681eb0f0c8ca3ea0a184ccad02510a28f540763d3,
0x427a1a009d867c28a3d5000050827c1402278eec7ea06d1be81ac11c49217291f418a37802a85d87ca5b41fe12147a84b102f0dd802a3451ac96c87ec54d08292bc06c3260870c642ca31103a0d0c0f00711ee90ac12e41c09f10500ce4471f080207d01061f3850c84671f03309187c60361ed80e477639500b0d8407a38f,
0x47802491eb800048c54b1ee802427a1a409d868c8ac16e2ad8f8863e07721101a021800708581b883607618b0340aa41142278eec212197083825c85410e0a086a027e1a719389388be36a2b18a180703db01b81e088e3e10040fa021e0030a1908ce3e0660a28f540763d31870efcea63bd0000d6868634b1a9891c7ac009,
0x42843e12231094a963dd1228f004923d73a98ef40763d30000d0c48c3ce1f10d480a834a04f8d0806c4be1e512d878e4ae1df02787780a11e706b079a0000520d687ac01f12184d048213311f84c82843e12231094a963dd1238f580763d33a98ef44923d71228f000003431ad0d2c6a63e200f890c4862410df88fc484245,
0x420e06720a81d06201052a6044089219b1a201789603c4084816c82e0751890568a9c0dd225867468c0ca2590f140103e838f81980703db01b81e088e3e10a1908c48c3ce1a100d895c3be04f0ef014241a263021c6b43d61590f243583cd01d8f4cea63bd1870efc28a3d500002902820701e0007c48613412084cc47e132,
0x40da06b24c0f689083e50bc8f2c6ec0152d90f086f40d72db101470c04f2e110502ee3dc1ca8058ba23d226600f46c00b32320f0c7260da2e78f409942381af0a248c42cd18f81dc8440681c080c0b7a3c825c00806980de2aa03446300af20e864c21800708581b883607618b0340aa4114227868469409f25b0f1c21e003,
0x410c4c01e60e3c1585cb1e7843c0060081f41c7c0cc1771ee0e5402c5d11e9133007a36005980e07b603703c111c7c24641e1850c8462461e70d0806c4ae1df02787780a120d131810e35a1eb0ac87921ac1e685147aa7531de80ec7a630e1df80001481411eb8f804f625d13e83584ee1d42c7046cb3a0b71398f640d43f5,
0x481c0701e00e040605bd1e412e004037d01c0d301bc5b91e315501a24b40168c6015e3481ef907432610c003842c0dc10902d841c0ce41b03b105c0ea41503a0c581a03120ad0c4020a55208a15381ba54c088113c34244b0ce912433634402f12c078834606512c878a34a04f92d878e35202a12f87943860279708828354,
0x497c3ca1c3013cb844141c782b0b963cf0bb8f7072a0162e88f4899803d1b002cc0703db01b81e088e3e12320f0c2864231230f386840362570ef813c3bc050906898c0871ad0f583583cd0a28f54ea63bd01d8f4c5643c900002906f83800388f0078217911585bc10a17102885cc0de48b0ba92482f048407112000c4175,
0x40103e838f81982ee3dc1ca8058ba23d226600f46c00b301c0f6c06e0782238f848c83c30a1908c48c3ce1a100d895c3be04f0ef014241a263021c6b43d60a08f5c5643c90d60f3428a3d53a98ef40763d31870efc0000a409d04f87823c10bc88ac2de0850b881442e606f24585d492417824203889000620ba90386a4054,
0x482c05b084001c7260da08681a06fa038083819cb9e3d021181dcb723c620a81d021606e26508e063c15d25a00b462010520d81d86bc2892ad05b86901112a6044062c0d02310b2c8ae1a422603008921422a904502780092278eec6ec0152d90f0868805e2580f106f40d72db101469409f25b0f1c6a405425f0f2821e003,
0x40f04471f09190786143211891879c34201b12b877c09e1de02848344c60438d687ac2b21e486b079a1451ea9d4c77a03b1e98c3877e00005204fc7983e013d8c584fa0d613b8750b041ed2ce82dc4e63d90350fd40da06b24c0f689083e50bc8f2c0e23c01c080c0b7a3c825c00806980de2aa03446300af18981d483a0f3,
0x412c10a00384340d038101804240b6107033908c0ee5bd1e4105c0ea41503a0c782ba4b80100c482b431008295682dc34c0b615381ba54c088115c43a45007a912c33844910b0dd802a5b21e10d100bc4b01e20d181944b21e28d480a84be1e5043c0060081f41c7c0cc1771ee0e5402c5d11e9133007a36005980e07b6037,
0x40703db01b81e088e3e12320f0c0103e8087800c28642338f819848c3ce1a9015069409f1a303286ec0151a100d897c3ca25b0f1c9643c52d90f0895c3be04f0ef0ea63bd1870efc28a3d501d8f4c3583cd1590f240000a40500f107a84841f281c478037d01c16e478c4b40168d202d65500520c642ca3140571070324419,
0x477616518c0f5083813e2420f9420c0070388f0021a0681c080c06fa038084816c8460772de8f20b723c620b81d421606e18f057497002025a00b462415a20d81d8ab416e1a605b06901112a7037462c0d022b868c8a014422603d08962182a904502743c12278eec27e3cc0a08f5c2ee3dc1ca8058ba23d226600f46c00b3,
0x40003451dd8f603583cd0520eec0005d01e283c83583cd0520eec0002b01e210801483bb000133078641c0520eec0004c61e110641483bb000130c7824160520eec0004bf1e0104c1483bb00012e077e4100520eec0004b71df10281483bb00012d077a4040520eec0004b11de0f1014241a263021c6b43d60d60f340000a4,
0x47763331580f1068a3bb00016d478a1d61590f24ba03c50000e507862390d60f349983c30000d807841580d60f3498c3c20000d687820cd0d60f349863c10000d5c7800ff0d60f3497e3c00000d4c77e1540d60f349703bf0000d3077c1520d60f3496e3be0000d2c77a0fe0d60f349683bd0000d2077814f0d60f349623bc,
0x45643c92de0ef40003801de0cd85643c92dd8ef000037f1dd89a45643c92dc0eec00037c1e20cd05643c92da8f140003791e089b45603c41ad0f040005ca1e00ce45603c41ab8f000005c71df89b05603c41a98efc0005c31df09a85603c41a60ef80005bc1de8cd45603c41a58ef40005bb1de07545603c41a40ef00005b8,
0x40001761df0bb46c03c224c8eec0001791de85289323bb00005bc7781791ca0f0c0e03c000012647764260bb8fc82ea3d10bc8f2c7003bc1c58ef871c3bf1bf8eec6f83c41bc8f046c03c20d60f3470e3bd00001c078026e1590f24b943c00000e3877e33a1590f24b8e3bf0000e2c77c3381590f24b863be0000e1c77a26b,
0x47e41ac1e68d807841761df05e477a0001dd8f782f23bd24c8eec2de3bc]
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
    (rowVec 5 5) (rowVec 5 13) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨3, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 3) (rowVec 6 11) (by decide) (by decide)
    (rowVec 5 3) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 3) (rowVec 7 11) (by decide) (by decide)
    (rowVec 6 11) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [3, 4], Gate.mk GateOp.and [2, 5], Gate.mk GateOp.or [1, 8], Gate.mk GateOp.and [2, 6], Gate.mk GateOp.or [0, 10], Gate.mk GateOp.and [7, 11], Gate.mk GateOp.and [9, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97354__k8

theorem PEqualNP.Outside.V_meta_97354__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9341104245641252503448092650633656319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9341104245641252503448092650633656319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97354__k8.upper, PEqualNP.Outside.V_meta_97354__k8.lower_0⟩
