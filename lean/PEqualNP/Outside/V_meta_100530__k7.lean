import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100530__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282042444475370835260560936905211904 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18428906146816327680 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4173856768 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (63688 : ℕ).testBit (tableIndex x)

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
0x4000000080800000000000004001fe000000000000000000000001fc00007e800000000007e03ec00000000002ac1f4000000000000000000003e400000003c800015400000003e00000a907b82a014e00007b02981ea0f400000001e6078079000000000000002940000f103b8290092048003008c00a002002000400600a,
0x400000000000000000ae00001300000000000000000000000000000000000000002100ad08384180fe0000000000000000000000000000000000000960000000000000000056012820a07e00000000000000820060000000000000000000000000b000010308101f40f807b03d000000000000000000000000000000000000,
0x400001b0288140000000000000000000c00000000000b3000000000000000d000000000000002c8000000089006416204f027013410200000000000000000000000000111000044016010f01a800015e0000870434218000000042c00010a00000d01000000000000000000000000000000000000000001090000000000000,
0x400005300000000000000000000000000000000000000000000e00000000000000000000000000006e0000000000000000000000000002d05b02d4000000000000000000000000000000000000000000114000000001a00000000000a4000000000006c0000000000000000000000000001200000001680000000000226000,
0x40000bd0000000000000000000000000000002f000000005d800000011f000000000011e02a000000000005d02e400000000000000000b80000000000000000047400011c08d84680000000000000232000000000000000000004600000b708b80000000000000000000000000004c00000000000000001160000454048000,
0x425a000000000000000000000000000c000004b01080000000000000000041800000012b000020800000000004a8000000000000000012900004a00000bf000049c24c125092000024612209084800000000000000000000000000000000000000000000be0000000000000000000000000000000000000000000000000000,
0x400005500000000000000000000000000000000000000000000000000c5000031018613200000000000000000000262000000000026000000002201840000000000000000000000000000000004bc00000000000000000000970000000000000021c0000c10000000000000000000000000000000000000000430214000000,
0x4000000000000000000000000bc00000000004d800000000000000000000000000000000000000000000000e8000000000000000026a0000000000000000000000000000000000700000000000000268000000000000000b00000001900c7000000000000e000000000000000004cc000000017000000000000000000000c6,
0x400000000000000000000000500198000000000000008900a84fc00000000000000ac00000000000000000000000000000000032c19400009f04f427813b09d000000001400000000000000000000000139008000000000000003240000000000000000000000000000000000004e00000000000000000000000000026e000,
0x40000d3000000000000000000000000000a380000000000a30000000000000051400000006900000000000a2000000000000000000000000000000000000000050c000000000023811a00006880000000000000508000000000015c000000046050400000000003400000000000000000000045833c0000ce000000019a08a,
0x411e14e0a6800000001e000000000000002c809400000000000000000000000000060000000000000003902c00001ae14c000052c1ac000000000000014a000000000000000000002920000000000000000000000000000000000000000000000520000000000000000000000003541a800000000000000000000000000000,
0x400009101e00000000000000000000000000000000000000000000000000a8800000000000000000001500000000000000000000000000002e00ec000000000000000000000000000000000000000000000000053c0000d9000016c12000000000000000000000000000000000000000000002d00e80000000000360000000,
0x4000000000000006201f04b000000005e00000001b8000000000000e00f000000000000001f80a4050000000000000000000000f804e095000000000002602e80001280930ac0000000000000000000000000000000000000ab80000000000ab055412400001e836c00000000000000000000aa054c00000000005480000da,
0x42ba00000000000440210ae0000000061000000000002001580000000000000000000000000000000000000000002b6043000000000000000000000000000300568000000000000000000002100a81ba0000000000000000000000000000000000002b20000000104000000000017c02c00000000000000000200000000000,
0x4000000000000000016200000000000000b080000000000000388000000000000000000000000000000e100000000000000b00000000000000038000000000001a813000000001a40d00df00000000ce0de00000000cc04403281900c615f0000000000000000000000000004b800000015e00000000000620000000000000,
0x400003204e81d01da0ec039811813809b03902680e207004c83ac000000000000000017207505c41d217007405bc1ce16e07305b40de16c004000000016b037039408a16a00000000da1690b4059c000000036005c0120e400000000d61660000594000000000059000000000000002c600000000000000e30000000000000,
0x400009f0000000000000000000000000000000000000000000000000000000000000000007805fc0000000bf05f400017c07781d8000000000000000000000000001dc07502380440000000000000000000000000006609e0bd85e82f2000000000000000000000002f01770bb00002ea17400005cc0000000000000000000,
0x10c0028c144000000000000000000000000000000000000000000000000000000000000000000a105000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x430200409a813826617b09883b825e0751c300940d800003481040ce00622f04d48aa0c70fe011c27206e10085b026e0070ff85ac58809716783842760441018390bbe06c035817057e04325f018897606312d005000c06a2bd01b497a064146015c07006b26081a496a066259819497206825b819c0005ad0fb07e03f4180,
0x40ca4b903412dc0ce0002d687d830000409981342620ee09781d470c02503600000d2030033801826a17722b04cc8aa0c60fd060027206e09b801c588097163837c2760442ef81b00d605c15f810c97c06225d818c4b401400301a8af406d25e819051805701c01ac98206925a819896606525c81a096e06700016b43ec1f8,
0x40dc57a03680e00d64b703392e40d04b303292d40cc4c10348000b5a18100204c409812f03a8e1804a06c000019c03e06901f04d42ec1330ba119c19045209907e030213903704dc00e2c306f0b581c413b022177c0d806b02e0afc0864be03112ec0c625a00a00180d457a03692f40c828c02b80e00d64c103492d40cc4b3,
0x430800025f06142d45ad0c08000bbe1840b416b43020000e7860c2ce5ad0c0800020e1820b316b430200001c860004a38704001b000012e002019c0bc06901e84d42ea1330b984c42e445b09a114018a1f60c004ec0885df03601ac0b82ca0700b041ba2bf02192f80c44bb03189680284bd03204dc00e0060350a300ae139,
0x430a00016986482c04be0c280005a219107092f830a00016786401c04be0c2800059418f0af92f830a00016486381be4be0c2800058e18d04b92f830a00016206301bc4be0c2800058618b06e92f830a00016086280864be0c2800057e189072177c30800010186200885df0c200002761870b4977c30800003586182ca5df,
0x400a13f06883a019e16e06685b47ee0ba1f604701a600800009704dc57a003099c3261980110664244197090865424019308f80003344080cb800420a10108181f020207b07f81e81fa079083860800025a1aa86142c84be0c280005b81960b192f830a00016d06542c44be0c280005b019407112f830a00016b064c2c24be,
0x4324194130866c0060cf07e83340e80cb0230cd81a4008004801411600304503441d23f20298fc41700d300400004c426e2bd0018324194130865c33400306683ec19604619a0518010009001835000a0cc06885c019e0e720182f47dc0b7069802000025e13615e800c2730c906543320d219b83f0010009065000c00608d,
0x44c80060c90fd40080cb0ce000c1a20a906783b419a07406581186580d0004002400a0d1001823432e0531fd02f07ee0bb1f9847400026413500181a42670c9065033219a00183441520cf07683340e80cb0230cb01a000800480141a20030450fe81783f105c86600441970cd034c01019b00b00004c426413509b8af4006,
0x43040001470a4052829c15209cc06e19904400202de32303b03380060cd0ce832c33800504583441d23f408f0fc80a619601106643341950cc864c33000700a034c01019b00b00004b425c12f09884c826a13609b8af4273133867801200306980240e833b07f800000c2730ca001019a19d004800c2820090230cb01ee000,
0x458218a00001a440213715409688cc19d00287240e21c704c873c3065ad0c080000741c40e5073020219c03884000021c8002871c2600ff08590d82a636e0a916b43021070c1073c30600001d00d41f81c408204083941cc1538668002105085040c09610102503fc02e0fd0158db41b236501d0d740723590120d5c05e107,
0x48a203d14880348a603e14a806c8ae03014e80b88be04112e806471202612f802c716028131804471e01e13280d472203f13580b072e02913680d873205f13780dc7360422bd801c0760381aa861451a054227824c39e1832d6860420e18201c860059418f16b064c57e18916986485a2191167864059218e163863458618b,
0x40fc36c01d8d8011e03400100dc0b2105039840c08a424041841c3040390c016b430200014a00e854a10014c87243320c20e400148720910e381bc6e010e07f000420219c0e6821439608408182b020a1070e284b01fa07e21401686c008f01a000806e19914c00708b40401c980304ce19e139008c54a1381cf018051e02d,
0x400a1cb04e07240e6104000840c3401c5060871c10e1cf0c196b43021070c1000007410021a83f01fc1cc0d080143960720e4811438a0c10e3821c39e1832d6860400003a21a87302061a0000841422010302583fc02e0fd0158dc42a836501d0d64048357017841c3040001470a405382a813b840006e19f00083fc0660fd,
0x471e01e09a82d072e02903400000da025033818439e18301c8600b5a18109d861c59e19016d06540d618615f862458e18d161862c58218a00011a870c1380cf843c2040011b8824420a03121c03103981a107f80cc1fa07f21a02406d803b01a000806e19f0838608b5a18101c860000028e1480a7055027701d0a942001a0,
0x432a0002350e1833a0050e683103960c321c824406800201b80e43920710e3826438a0701b802bc6b804a080068054800f23306740760381aa86144ec11612d80605520ca14e80b852a01b148803451e02d146815026c004100004089e09322880f48a603e22b80c08be0411d1057425e0b11c480982620b21c580a02660b3,
0x41b236106c16b43021cf0c1841c30400015400e8524298152040006e1a200100dc1b003506a8d8020c35503d80e430000014680e85301010d005f42700102d6860400006d100067c08e20101907fc13a1380cf87dc18a45101e81a000006d01287e42741fb09d87f4278067030880c3105df0c20b0431406b0c30afc3122da,
0x454a11514c844c52611201d83bc5181111c681747261581cf856c5520ca100067c0d8000034824870c19d0338184b5a1810e7860c20e18201c86005b4195035861857e18916b064c59418f162063000046a09c868c0621cc00284100020fd03e87142541cb06187241841c7098840c2120ff0828d6c2984230a690e42aa36d,
0x400e14813c846001217e2bd801c4ee0b612d02c026c00409c868c74a15e1d182580d8000034824826a04e099813426204c097820070c19d033818427618716e06585b4195035861857e18900011a833e0310e600142080010e584983921250e3849038a12308181f01fe07a07e81e483814a1aa035406800201b86882021a0,
0x40fe35a00e90d012036c01d841c3045ad0c080005262a508000e806a19d09e87f82f827705b04d800813502704cc09a13102604bc0ea3a304b0e1804a46a0cf84ec30e1f70cb0b6832a2bf0c4800027006d0cb84e48d419f00007dc32c00306883c019e076066828c196048191015400400900285248101970cd80581a6008,
0x46500f419301dc6460a3000096c00c26112f03343420cb00200244ba019004833c0060551c482506500f3192029064604822800b419400314700bc1a20a1067827c19a09e1ab00ac00e0e30698020af6007130006871800e160862858818c000080426e06712d80dc2081cc07e8680002105018840c1561cc0d083fc0660fd,
0x40ce25b14604000741a1011066423619708d06542323ea09f0010012193072802419a00302a8c9c1e232302403280060cd0d0897c01638b013914801a29001203441440cf0500d6002e007071834c01019b00b15ec00e26000d0e3001c2c30c58b1031800010084dc0ce25b01b84103980ff0d100240120cf0028224006055,
0x41fa0791b783686a803801d06844e80121d0008054c013234008420e18216c065000020109b819c4b628c080068000a1cb039072408a1c704d871413410200083fc3440fd0d0073417c10508110741ac3550a580d80040350ce8a480144540030a9001e46600f873c3065ad0c0841c3040390c00b583262c40c60000402137,
0x400006c09786803381cb041073417c42204710741ac03600100d403a03b01c07140e035b0248d540f61000d00a340a8292005113c2ae454003096816006600004d800806904904d409c13302684c409812f040080002006d0cb80e43005ad0c08afc3122c40c601ac30c13b0c380002703870d0800420a0ae08181f01fe07a,
0x452626b14e00e82021a500001a40520670070e5816838d02801ac30c2cf0c80b1031800003604d434800003480780ce00e1c702cc71a04f035861858e18d162063000006c099868c00006701501a405039f0290e2816406b0c30b583262c30c580000d81310d100000ce01503480987260511c402c40d6186165063c58218a,
0x41540d107a833c14a3320a18ca019c00006909844d60ca00186a001200304600141960090440cbc0f03240520c8c09000700a00004b426712e032c34e00107f84101fa07d083860800010008104106b41a6002873410c1cb04110b40b642204700d800403500e87240e21c704c87140e035b024873c3060390c016b4302000,
0x40061aa05d86600443f60a1064c1ca32f03c03280060d10d5065c0a619505b83340ee00902b033c1ec3f30458fbc1983270448cac2800d3004066c02c0002bd099c4c425e00286ac0441990b8864c1d019b00b0000af40080ca06581a21aa001833c1e40d1054033414e3260668ca80ac00006909884bc0ca00486a40060cd,
0x40ac25b00c0e1c3420d300415ec00e13600204d43481330d184c434412f0d001b432e13b0c3800027026200486a414c0ca0d48ca80ac008004801435600700a096c0303870d0834c01057b00384d80081350d204cc3461310d104bc34006d0cb84ec30e00009c099c00426212f06a00f00ca0d40cb811800006909844ce26b,
0x4040292005115000c29d017117c1b820000809a816a13600204d43481330d184c434412f0d001b432e2c10c504ec30e5ad0c08b3c3202c40c60b603280390c00b583262ca0c780002700671cb83f434c1a608282b820610d08084306b60d71b7836800029313a8a9c0761ab001833c0ec0d1054033414e0cb0530c8811032a,
0x43040390c00b3c3202c40c604ec30e2d80ca0b583262ca0c780002700671cb86b003238904a097034e450016832800628e01783441420cf04f833413c356015896c0303870d0834c01057b003899801839200a841415a36501d073410c42d02d80d80040350ce840434a2a4007919803e03b0d58a9802646801089d00243a0,
0x415a10302590b40b636501d00d80040350ce840434a0030d50a7405c26a05a917c1b80d300415ec00e26000d0e3001c2660060e4802a29800e11680bc2a4007919803e03b0d58a9802646801089d00243a001004d80081350d204cc3461310d104bc34006d0cb8a4801445400308000202c70c68b0c3161cf0c196b4302107,
0x42080ff0e4073035400306583e819a07719a851464e08900003484bc0ce06809b000a1a6011065417a19305d066417219705c10081a83f60468fc01140000cd09844ce27300186940222620d40e3c12a25f005915803638b0138a50332452006872000a290012071c0de1c504c0d6002e0fe00083f434c1cd043072c180105,
0x473c02a1330030724015130006871800e0cd8058af60070e2826038e06f01d86ac54c01323400844e80121d0008052400a22a00184be00b1c5809c8a400d14800906b0017100004026c00409a86902661a3098868825e1a0036865c5a21910e7860c276187161862cb5a18116206305b0194165063c5ac19300004e00ce037,
0x425e1a0036865c52400a22a0018400010163863458618b2d6860458818c09d861c5b019401c86005ac193165063c00013803384002080ff0d6000c19a0aa06583e4664144004002400a1a613680d873215923004d853c14f21704b4394005068828819e0a000380504b60181c386841a600813580b072e1ac00186944e4023,
0x45262a501d00d43320bf0e606a884a0590e4866452a01b22b825471c01113106a04be00b1c5809c8a400d14800906b001714c00708b405e00186944e40231cf00a84cc00c1c900544c001a1c600383360162bd801c06c00201a867454800f233007c0761ab153004c8d002113a004874002009b001026a1a4099868c2621a2,
0x402019b00b15ec00e13600204d43481330d184c434412f0d001b432e1cf0c196b43021070c100e43002c70c68b603282d60c98b2831e2c40c604ec30e00009c09782080fe03386a800a1c7043872c1084340a890a029c1c50750db40fe36103f073c3065ad0c080005322a501d00dc3901cc07e86740921000ce8d6803a000,
0x4b5a18100000e83981c8081867400a1cb039071c1361c504d04080020fd0ce873417e1c9041840409442502c8d7407203600100d433229500d915c12a38e008898835003b0d5800c34a2a600989d00242a400789c804629800e099801829200509800344680108e8004046600f8e7805445a02f0e4802a4540030e3001c200,
0x425e0511c900542620521cf00a86ac02b1b880d058218a161862c07218009d861cbbe184235067c5ac193165063c58818c000019c2080fe1ad83f44021ad000840c0960fd0158d940743570178a7405c28f016917c08245101e841c3042cf0c80b04314000080080406e10407f01a434a0050e581c838e09b0e2826839e183,
0x43081f70cb080c3105ad0c08b583262c40c600000ce2000d7000c1a20a1067827c19a09e065869c39a08112e80648420581c4825052200d22800b48a6027069802051c02f1c5002c4cc00c2bd801c4b601801b00084bc1aa09b001070e1a101d835c06a03c09c80c852400a15403248a8006099813c26a050036817471800e,
0x426a050099813c71800e098814873c02a09781447240151d0008054c013234008452400a10006b88a80062d6860420e182161862c58818c16c065059418f16b064c2761872ef861007218000004000ce1040d686b46b407d10006b800006708203f81fa1af04e87f808e13800807ec18c1fd063915000c1f9064119803e5df,
0x40a206d02e84d40a013302791a00423a00100e7805439200a915000c38c007073c3065ad0c084ec30e5df0c20b103182d80ca0b583262ca0c780002000670cc867439204508100041fa1af0e6820484205814880348a60271c5002c4bc1aa07f86b006c00201a866454800f233007c0761ab13a004826c00409c80c80da05d,
0x40d803209c06acbbe18400001980762010c280e06aa18514681504b6018227824c26c004034000026a1a4099868c2621a2097868070e1a1036865c57e18909d861c0d6186000019807620109c06ac00a1cd018872c1381c9039871c1d81c5075841035a03b0d589d002413600204e40642a60098a480142000d704c40a412f,
0x43421a303686100001330d006880da18400004c433e1a0036861000012f0cb86842721960000e1c32a19709c865800006d0c2025874411703600c85b41951540620bbe18410006240001390cb03248d419f10006240002a80c4011c3fe09d0fe85e83f61790fc85e02700100fb86584061882ef8610b5a18100008003120ef,
0x43122c30c581ac30c06d0c200002001020e3868400a1cd018872c1381c9039871c1d81c5075873c3065ad0c080000741050d00020af6195000034c33e01412d861c0000070cb801c26c1a200015ec32a0181c3865426c1a2000096c30e004097865c26219f099868027219609d861c26a1a100004d83441a40368610000135,
0x43042a80c400e43001cf0c188003122d30c901ac30c06d0c20b3c32000008007303901a400083fc1300fd075041434003b0c2819c3321070c116b43022000c480002001020e2868c07837101a00d00040fc00080dc0b00ff0379080252291006914c07c068000041434003b0c2819c3322a80c400e43001070c116b4302200,
0x426c1a216b064c00e19710006245b01942bd865420e18215406200721802d6860427219616386340d618603686105a2191161862c0001000e6060c0020ff08403f40683690a80dc007803400100dc0b643009710b01801ca00287143461c70d0840c33a29d017117c0822a109b918c2b4068000041434003b0c2819c332107,
0x44e402319e051c73c06013a0048004009233803c74015c002869854a03b234804c1a20a206782806da03315386681fc00107e80d06e003c01a000806e0590e584ac38a127081811484808320f84a03901a412f802c71602814a806c8ae03013680d873205f00486a44c60111c780780d0000082868007618503386641a619f,
0x404c25f0058e2c050291006914c07c2630088e3c03c26501a8e4407e26b0160e5c05226d01b0e640be26f01b8e6c084068000019c3321cc0c188003122ca0c784d834457b0ca896c30e2d60c980e43002d30c901ac30c06d0c20b443222cf0c80b2431c2c70c68b0c3162c10c500002000ff0ca03f819400319d034c19a100,
0x430a0670cc834c33e57b0ca801c32e1390cb096c30e1360d10b2831e2c40c608003121070c10aa03100390c00b4c3242cf0c80b2431c2c70c68b0c3162c10c501b430806b0c3000020018300e0a640b445a02010a410a393006099c33c2720118e780c04670078a9407603400100dc04836d0198d6002e03b0c28974032389,
0x414a0d107c06503363280670cb81181930cc00083500cb0d3899801826000d0e4808038c06d916c0384550050a6411e29300e8d8415835b05584080020fd01a0dc007803400100dc34a0ff0ca04143400090d489bc06e26b016099406a263008897c01625d00c8e6c0843970148e4407e38f00f0e2c05038901301a000003b,
0x401429300e88003121360d10b5832606d0c201ac30c2c40c60d6c30a0000e680d473c1990d000ec30400008286202ac2a80c40dc033200001d860802e3590c100001fe18103816b43021000c1800038a19a05784003060001b806640941000c180006b819402484003060001ad86142061000c180006b218200183341cc0cf,
0x44c601112f802c4ba0191cd810873205f1cb80a472203f1c780787160281c480980d000003380188aa00a1498074400189165063c26c1a22bd86544b618716986485a2191167864059218e163863458618b16086280d6186036861058818c1ad86140001cd01a864c1204350978a9001e27308a11980c0068000019c00c455,
0x439a191000072830200d14801608a6027210020471400b12f06a80cc00003480c08ac01b14a00e406c00201a864c400189161862c26c1a209c865820a18807f86040d6186036861058e18d1ae065007218001d86080001cd0c8807053205a22d01008520851c980304ce19e139008c73c19913780dc4da03613580b04ca035,
0x40681830000a4c30000201d860807218001b86040000340c180000ce00603480c08aa00a22b006c52608e14a00e40d6186036861058818c1638634400189211860c6b61851ae06500000370c0821039418100010a43100820e506040004230c185fc2001830828620af61950e686440000d10c586700761820e28668200183,
0x431002916786400d01830000e5c30c03f16486380d01830000e4430a01e16386340d01830000e3c30802616086280d01830000e2430200003686100d618603386040000680c1801858818c22a86080000670c0807040018914c860400045b0c0002840018914986000004550c1016885218801a060c0002990c080746b6185,
0x40002660c4006826c1a21c606240002600c300dc26c1a21cd862000026f0c280b026c1a21cb861800026b0c200d426c1a21c886140002650c1804426c1a21c786100002630c0806426c1a21c4860400025d0c001008b6180165063c0d01830000e483040db22a860858818c034060c00038c0c481085a6192034060c00039b,
0x43060000c003980121872bd865432818000003343060e72bd8654328180000033c30219b132860c4c018613586104de1852bd865400e1971318604326189000065030019812e86004cc1882bd865400e19713786140001930c486a427219613186040000090c3869c4b618713306204ba180000032c30400c09b0688724182,
0x40060d30cf832c3040d10c5833c3020cd]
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
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 38) (rowVec 6 39) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 19) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 78) (rowVec 7 79) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 39) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.and [0, 1], Gate.mk GateOp.and [2, 3], Gate.mk GateOp.and [3, 7], Gate.mk GateOp.or [4, 8], Gate.mk GateOp.or [5, 9], Gate.mk GateOp.and [6, 11], Gate.mk GateOp.and [10, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100530__k7

theorem PEqualNP.Outside.V_meta_100530__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282042444475370835260560936905211904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282042444475370835260560936905211904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100530__k7.upper, PEqualNP.Outside.V_meta_100530__k7.lower_0⟩
