import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98338_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem getD_app_lt {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type*} (l l2 : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    (l ++ l2).getD i d = l2.getD (i - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_snoc {α : Type*} (l : List α) (v d : α) (i : ℕ) :
    (l ++ [v]).getD i d = if i < l.length then l.getD i d else if i = l.length then v else d := by
  by_cases h1 : i < l.length
  · simp only [h1, ↓reduceIte, getD_app_lt l [v] d i h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i = l.length
    · subst h2; simp [List.getD]
    · simp only [h2, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show (l ++ [v]).length ≤ i by simp; omega), Option.getD_none]

theorem getD_ge {α : Type*} (l : List α) (d : α) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> rfl

inductive WVal where
  | c0
  | c1
  | ref (i : ℕ)
deriving DecidableEq

def wvalLt (B : ℕ) : WVal → Prop
  | .c0 => True
  | .c1 => True
  | .ref i => i < B

theorem wvalLt_mono {B B' : ℕ} (h : B ≤ B') {v : WVal} (hv : wvalLt B v) : wvalLt B' v := by
  cases v with
  | c0 => trivial
  | c1 => trivial
  | ref i => exact lt_of_lt_of_le hv h

def evalWVal (v : WVal) (w : List Bool) : Bool :=
  match v with
  | .c0 => false
  | .c1 => true
  | .ref i => w.getD i false

structure BGate where
  isOr : Bool
  a : ℕ
  b : ℕ
deriving DecidableEq

def dGate : BGate := ⟨false, 0, 0⟩

def evalBGate (g : BGate) (w : List Bool) : Bool :=
  let va := w.getD g.a false
  let vb := w.getD g.b false
  if g.isOr then (va || vb) else (va && vb)

def bstep (w : List Bool) (g : BGate) : List Bool :=
  w ++ [evalBGate g w]

def BW (gs : List BGate) (w : List Bool) : List Bool :=
  gs.foldl bstep w

theorem bstep_len (w : List Bool) (g : BGate) : (bstep w g).length = w.length + 1 := by
  simp [bstep]

theorem BW_nil (w : List Bool) : BW [] w = w := rfl

theorem BW_append (a b : List BGate) (w : List Bool) : BW (a ++ b) w = BW b (BW a w) := by
  simp [BW, List.foldl_append]

theorem BW_snoc (gs : List BGate) (g : BGate) (w : List Bool) :
    BW (gs ++ [g]) w = bstep (BW gs w) g := by
  rw [BW_append]; rfl

theorem BW_len (gs : List BGate) (w : List Bool) : (BW gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [BW]
  | append_singleton gs g ih =>
    rw [BW_snoc, bstep_len, ih, List.length_append, List.length_singleton]
    omega

theorem BW_prefix (gs : List BGate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (BW gs w).getD i false = w.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [BW_snoc, bstep, getD_app_lt _ _ _ _ (by rw [BW_len]; omega), ih]

theorem BW_take_getD (gs : List BGate) (w : List Bool) (k i : ℕ)
    (hi : i < w.length + (gs.take k).length) :
    (BW gs w).getD i false = (BW (gs.take k) w).getD i false := by
  have hsp : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  conv_lhs => rw [hsp, BW_append]
  rw [BW_prefix _ _ _ (by rw [BW_len]; exact hi)]

theorem BW_gate (gs : List BGate) (w : List Bool) (j : ℕ) (hj : j < gs.length)
    (ha : (gs.getD j dGate).a < w.length + j) (hb : (gs.getD j dGate).b < w.length + j) :
    (BW gs w).getD (w.length + j) false = evalBGate (gs.getD j dGate) (BW gs w) := by
  have htk : gs.take (j + 1) = gs.take j ++ [gs.getD j dGate] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hlenj : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hlenj1 : (gs.take (j + 1)).length = j + 1 := List.length_take_of_le hj
  rw [BW_take_getD gs w (j + 1) (w.length + j) (by omega), htk, BW_snoc, bstep,
    getD_snoc, BW_len, hlenj]
  simp only [lt_irrefl, ↓reduceIte, evalBGate]
  rw [← BW_take_getD gs w j (gs.getD j dGate).a (by omega),
      ← BW_take_getD gs w j (gs.getD j dGate).b (by omega)]

structure BCirc (N : ℕ) where
  gates : List BGate
  out : WVal
  wf : ∀ j < gates.length,
    let g := gates.getD j dGate
    g.a < N + j ∧ g.b < N + j ∧ g.a ≠ g.b
  out_wf : wvalLt (N + gates.length) out

def BCirc.val {N : ℕ} (C : BCirc N) (x : List Bool) (w : ℕ) : Bool :=
  (BW C.gates x).getD w false

def BCirc.eval {N : ℕ} (C : BCirc N) (x : List Bool) : Bool :=
  evalWVal C.out (BW C.gates x)

theorem BCirc.val_input {N : ℕ} (C : BCirc N) {x : List Bool} (hx : x.length = N)
    {w : ℕ} (hw : w < N) : C.val x w = x.getD w false :=
  BW_prefix C.gates x w (by omega)

theorem BCirc.val_gate {N : ℕ} (C : BCirc N) {x : List Bool} (hx : x.length = N)
    {j : ℕ} (hj : j < C.gates.length) :
    C.val x (N + j) = evalBGate (C.gates.getD j dGate) (BW C.gates x) := by
  have hwf := C.wf j hj
  have h := BW_gate C.gates x j hj (by rw [hx]; exact hwf.1) (by rw [hx]; exact hwf.2.1)
  rwa [hx] at h

theorem evalBGate_mono (g : BGate) (w1 w2 : List Bool)
    (ha : w1.getD g.a false = true → w2.getD g.a false = true)
    (hb : w1.getD g.b false = true → w2.getD g.b false = true) :
    evalBGate g w1 = true → evalBGate g w2 = true := by
  unfold evalBGate
  cases g.isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true]
  · rintro ⟨h1, h2⟩; exact ⟨ha h1, hb h2⟩
  · rintro (h1 | h2); exact Or.inl (ha h1); exact Or.inr (hb h2)

theorem BCirc.val_mono {N : ℕ} (C : BCirc N) {x y : List Bool}
    (hx : x.length = N) (hy : y.length = N)
    (hxy : ∀ i < N, x.getD i false = true → y.getD i false = true) :
    ∀ w < N + C.gates.length, C.val x w = true → C.val y w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hxw
    by_cases hlt : w < N
    · rw [C.val_input hx hlt] at hxw
      rw [C.val_input hy hlt]
      exact hxy w hlt hxw
    · have hj : w - N < C.gates.length := by omega
      have hw_eq : w = N + (w - N) := by omega
      rw [hw_eq] at hxw ⊢
      rw [C.val_gate hx hj] at hxw
      rw [C.val_gate hy hj]
      have hwf := C.wf (w - N) hj
      exact evalBGate_mono _ _ _
        (ih _ (by omega) (by omega))
        (ih _ (by omega) (by omega)) hxw

theorem BCirc.eval_mono {N : ℕ} (C : BCirc N) {x y : List Bool}
    (hx : x.length = N) (hy : y.length = N)
    (hxy : ∀ i < N, x.getD i false = true → y.getD i false = true) :
    C.eval x = true → C.eval y = true := by
  cases h : C.out with
  | c0 => simp [BCirc.eval, evalWVal, h]
  | c1 => simp [BCirc.eval, evalWVal, h]
  | ref w =>
    have hw : w < N + C.gates.length := by
      have := C.out_wf; rw [h] at this; exact this
    simp only [BCirc.eval, evalWVal, h]
    exact C.val_mono hx hy hxy w hw

theorem BCirc.val_le_except {N : ℕ} (C : BCirc N) {x y : List Bool}
    (hx : x.length = N) (hy : y.length = N) (E : ℕ → Prop)
    (hIn : ∀ i < N, ¬ E i → x.getD i false = true → y.getD i false = true)
    (hGate : ∀ j < C.gates.length,
      C.val x (N + j) = false ∨ C.val y (N + j) = true ∨
      (¬ E (C.gates.getD j dGate).a ∧ ¬ E (C.gates.getD j dGate).b)) :
    ∀ w < N + C.gates.length, ¬ E w → C.val x w = true → C.val y w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hEw hxw
    by_cases hlt : w < N
    · rw [C.val_input hx hlt] at hxw
      rw [C.val_input hy hlt]
      exact hIn w hlt hEw hxw
    · have hj : w - N < C.gates.length := by omega
      have hw_eq : w = N + (w - N) := by omega
      rw [hw_eq] at hxw ⊢
      rcases hGate (w - N) hj with hxf | hyt | ⟨hEa, hEb⟩
      · rw [hxf] at hxw; cases hxw
      · exact hyt
      · rw [C.val_gate hx hj] at hxw
        rw [C.val_gate hy hj]
        have hwf := C.wf (w - N) hj
        exact evalBGate_mono _ _ _
          (ih _ (by omega) (by omega) hEa)
          (ih _ (by omega) (by omega) hEb) hxw

def simpBin (isOr : Bool) (va vb : WVal) (nextIdx : ℕ) : Option BGate × WVal :=
  match isOr, va, vb with
  | false, .c0, _ => (none, .c0)
  | false, _, .c0 => (none, .c0)
  | false, .c1, v => (none, v)
  | false, v, .c1 => (none, v)
  | true, .c1, _ => (none, .c1)
  | true, _, .c1 => (none, .c1)
  | true, .c0, v => (none, v)
  | true, v, .c0 => (none, v)
  | _, .ref a, .ref b =>
    if a = b then (none, .ref a)
    else (some ⟨isOr, a, b⟩, .ref nextIdx)

theorem simpBin_wf (isOr : Bool) (va vb : WVal) (B : ℕ)
    (ha : wvalLt B va) (hb : wvalLt B vb) :
    let r := simpBin isOr va vb B
    (match r.1 with
     | none => wvalLt B r.2
     | some g => g.a < B ∧ g.b < B ∧ g.a ≠ g.b ∧ r.2 = .ref B) := by
  cases isOr <;> cases va <;> cases vb <;> dsimp only [simpBin]
  all_goals try exact ha
  all_goals try exact hb
  all_goals try trivial
  all_goals
    rename_i a b
    by_cases hab : a = b
    · subst hab; simp [ha]
    · simp [hab]; exact ⟨ha, hb⟩

theorem simpBin_eval (isOr : Bool) (va vb : WVal) (w : List Bool) :
    let r := simpBin isOr va vb w.length
    let w' := match r.1 with | none => w | some g => bstep w g
    evalWVal r.2 w' = if isOr then (evalWVal va w || evalWVal vb w) else (evalWVal va w && evalWVal vb w) := by
  cases isOr <;> cases va <;> cases vb <;> dsimp only [simpBin, evalWVal]
  all_goals try (simp; done)
  all_goals
    rename_i a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, bstep, evalBGate]

theorem simpBin_none_of_c0_left (isOr : Bool) (vb : WVal) (B : ℕ) :
    (simpBin isOr .c0 vb B).1 = none := by
  cases isOr <;> cases vb <;> rfl

theorem simpBin_none_of_c0_right (isOr : Bool) (va : WVal) (B : ℕ) :
    (simpBin isOr va .c0 B).1 = none := by
  cases isOr <;> cases va <;> rfl

theorem simpBin_c0_of_both_c0 (isOr : Bool) (B : ℕ) :
    (simpBin isOr .c0 .c0 B).2 = .c0 := by
  cases isOr <;> rfl

theorem simpBin_c0_of_and_left (vb : WVal) (B : ℕ) :
    (simpBin false .c0 vb B).2 = .c0 := by
  cases vb <;> rfl

theorem simpBin_c0_of_and_right (va : WVal) (B : ℕ) :
    (simpBin false va .c0 B).2 = .c0 := by
  cases va <;> rfl

theorem simpBin_ref_of_some (isOr : Bool) (va vb : WVal) (B : ℕ) {g : BGate}
    (h : (simpBin isOr va vb B).1 = some g) : (simpBin isOr va vb B).2 = .ref B := by
  cases isOr <;> cases va <;> cases vb <;> dsimp only [simpBin] at h ⊢
  all_goals try cases h
  all_goals
    rename_i a b
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte] at h; cases h
    · simp only [hab, ↓reduceIte]

def cstep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def CW (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl cstep w

theorem CW_len (gs : List Gate) (w : List Bool) : (CW gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [CW]
  | append_singleton gs g ih =>
    simp only [CW, List.foldl_append, List.foldl_cons, List.foldl_nil, cstep, List.length_append,
      List.length_singleton]
    rw [show gs.foldl cstep w = CW gs w from rfl, ih]; omega

def normOne (N : ℕ) (st : List BGate × List WVal) (g : Gate) : List BGate × List WVal :=
  match g.op, g.inputs with
  | .and, [] => (st.1, st.2 ++ [.c1])
  | .or, [] => (st.1, st.2 ++ [.c0])
  | _, [i] => (st.1, st.2 ++ [st.2.getD i .c0])
  | .and, [i, j] =>
    let r := simpBin false (st.2.getD i .c0) (st.2.getD j .c0) (N + st.1.length)
    match r.1 with
    | none => (st.1, st.2 ++ [r.2])
    | some g' => (st.1 ++ [g'], st.2 ++ [r.2])
  | .or, [i, j] =>
    let r := simpBin true (st.2.getD i .c0) (st.2.getD j .c0) (N + st.1.length)
    match r.1 with
    | none => (st.1, st.2 ++ [r.2])
    | some g' => (st.1 ++ [g'], st.2 ++ [r.2])
  | _, _ => (st.1, st.2 ++ [.c0])

def initEnv (N : ℕ) : List WVal := List.ofFn (fun i : Fin N => WVal.ref i.val)

theorem initEnv_len (N : ℕ) : (initEnv N).length = N := by simp [initEnv]

theorem initEnv_getD (N i : ℕ) :
    (initEnv N).getD i .c0 = if i < N then .ref i else .c0 := by
  unfold initEnv; rw [getD_ofFn]; split_ifs <;> rfl

def normRun (N : ℕ) (gs : List Gate) : List BGate × List WVal :=
  gs.foldl (normOne N) ([], initEnv N)

theorem normRun_inv (N : ℕ) (gs : List Gate)
    (hM : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let st := normRun N gs
    st.1.length ≤ gs.length ∧
    st.2.length = N + gs.length ∧
    (∀ j < st.1.length, let g := st.1.getD j dGate; g.a < N + j ∧ g.b < N + j ∧ g.a ≠ g.b) ∧
    (∀ i < st.2.length, wvalLt (N + st.1.length) (st.2.getD i .c0)) ∧
    (∀ x : List Bool, x.length = N →
      ∀ i < N + gs.length, (CW gs x).getD i false = evalWVal (st.2.getD i .c0) (BW st.1 x)) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨le_rfl, by simp [normRun, initEnv_len], fun j hj => by simp [normRun] at hj, ?_, ?_⟩
    · intro i hi
      simp only [normRun, List.foldl_nil, initEnv_getD, List.length_nil, add_zero] at hi ⊢
      rw [initEnv_len] at hi
      simp only [hi, ↓reduceIte, wvalLt]
    · intro x hx i hi
      simp only [normRun, List.foldl_nil, CW, BW, initEnv_getD]
      simp only [List.length_nil, add_zero] at hi
      simp only [hi, ↓reduceIte]; rfl
  | append_singleton gs g ih =>
    have hM' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hM g' (List.mem_append_left _ hg')
    obtain ⟨hlen1, hlen2, hwf, hewf, heval⟩ := ih hM'
    obtain ⟨hop, hgin⟩ := hM g (List.mem_append_right _ List.mem_cons_self)
    set st := normRun N gs
    have hrun : normRun N (gs ++ [g]) = normOne N st g := by
      simp [normRun, st, List.foldl_append]
    rw [hrun]
    have hEnvLt : ∀ k, wvalLt (N + st.1.length) (st.2.getD k .c0) := by
      intro k
      by_cases hk : k < st.2.length
      · exact hewf k hk
      · rw [getD_ge _ _ _ (by omega)]; trivial
    have hEvalAll : ∀ (x : List Bool) (hx : x.length = N) (k : ℕ),
        (CW gs x).getD k false = evalWVal (st.2.getD k .c0) (BW st.1 x) := by
      intro x hx k
      by_cases hk : k < N + gs.length
      · exact heval x hx k hk
      · rw [getD_ge _ _ _ (by rw [CW_len, hx]; omega), getD_ge _ _ _ (by omega)]; rfl
    have hCWstep : ∀ (x : List Bool) (hx : x.length = N) (i : ℕ),
        (CW (gs ++ [g]) x).getD i false =
        if i < N + gs.length then (CW gs x).getD i false
        else if i = N + gs.length then g.op.eval (g.inputs.map fun a => (CW gs x).getD a false)
        else false := by
      intro x hx i
      simp only [CW, List.foldl_append, List.foldl_cons, List.foldl_nil, cstep]
      rw [getD_snoc, show gs.foldl cstep x = CW gs x from rfl, CW_len, hx]
    have hMonoStep : ∀ (v : WVal) (hv : wvalLt (N + st.1.length) v)
        (hv_eq : ∀ (x : List Bool), x.length = N →
          g.op.eval (g.inputs.map fun a => (CW gs x).getD a false) = evalWVal v (BW st.1 x)),
        let st' := (st.1, st.2 ++ [v])
        st'.1.length ≤ (gs ++ [g]).length ∧
        st'.2.length = N + (gs ++ [g]).length ∧
        (∀ j < st'.1.length, let gg := st'.1.getD j dGate; gg.a < N + j ∧ gg.b < N + j ∧ gg.a ≠ gg.b) ∧
        (∀ i < st'.2.length, wvalLt (N + st'.1.length) (st'.2.getD i .c0)) ∧
        (∀ x : List Bool, x.length = N →
          ∀ i < N + (gs ++ [g]).length,
            (CW (gs ++ [g]) x).getD i false = evalWVal (st'.2.getD i .c0) (BW st'.1 x)) := by
      intro v hv hv_eq
      refine ⟨by simp; omega, by simp [hlen2]; omega, hwf, ?_, ?_⟩
      · intro i hi
        rw [getD_snoc]
        split_ifs with h1 h2
        · exact hewf i h1
        · exact hv
        · trivial
      · intro x hx i hi
        rw [hCWstep x hx i, getD_snoc, hlen2]
        split_ifs with h1 h2
        · exact heval x hx i h1
        · exact hv_eq x hx
        · rfl
    have hBinStep : ∀ (isOr : Bool) (a b : ℕ)
        (hgop : g.op = if isOr then GateOp.or else GateOp.and)
        (hgin2 : g.inputs = [a, b]),
        let r := simpBin isOr (st.2.getD a .c0) (st.2.getD b .c0) (N + st.1.length)
        let st' := match r.1 with | none => (st.1, st.2 ++ [r.2]) | some g' => (st.1 ++ [g'], st.2 ++ [r.2])
        st'.1.length ≤ (gs ++ [g]).length ∧
        st'.2.length = N + (gs ++ [g]).length ∧
        (∀ j < st'.1.length, let gg := st'.1.getD j dGate; gg.a < N + j ∧ gg.b < N + j ∧ gg.a ≠ gg.b) ∧
        (∀ i < st'.2.length, wvalLt (N + st'.1.length) (st'.2.getD i .c0)) ∧
        (∀ x : List Bool, x.length = N →
          ∀ i < N + (gs ++ [g]).length,
            (CW (gs ++ [g]) x).getD i false = evalWVal (st'.2.getD i .c0) (BW st'.1 x)) := by
      intro isOr a b hgop hgin2
      have hwf_r := simpBin_wf isOr (st.2.getD a .c0) (st.2.getD b .c0) (N + st.1.length)
        (hEnvLt a) (hEnvLt b)
      dsimp only at hwf_r ⊢
      cases hr : (simpBin isOr (st.2.getD a .c0) (st.2.getD b .c0) (N + st.1.length)).1 with
      | none =>
        rw [hr] at hwf_r
        apply hMonoStep _ hwf_r
        intro x hx
        have he := simpBin_eval isOr (st.2.getD a .c0) (st.2.getD b .c0) (BW st.1 x)
        dsimp only at he
        rw [BW_len, hx, hr] at he
        rw [he, hgop, hgin2]
        cases isOr
        · simp only [Bool.false_eq_true, ↓reduceIte, GateOp.eval, List.map, List.all, id, Bool.and_true]
          rw [hEvalAll x hx a, hEvalAll x hx b]
        · simp only [↓reduceIte, GateOp.eval, List.map, List.any, id, Bool.or_false]
          rw [hEvalAll x hx a, hEvalAll x hx b]
      | some g' =>
        rw [hr] at hwf_r
        obtain ⟨hga, hgb, hgab, hr2⟩ := hwf_r
        refine ⟨by simp; omega, by simp [hlen2]; omega, ?_, ?_, ?_⟩
        · intro j hj
          rw [getD_snoc]
          split_ifs with h1 h2
          · exact hwf j h1
          · subst h2; exact ⟨hga, hgb, hgab⟩
          · simp at hj; omega
        · intro i hi
          rw [getD_snoc]
          split_ifs with h1 h2
          · exact wvalLt_mono (by simp) (hewf i h1)
          · rw [hr2]; simp [wvalLt]
          · trivial
        · intro x hx i hi
          rw [hCWstep x hx i, getD_snoc, hlen2]
          split_ifs with h1 h2
          · rw [heval x hx i h1, BW_snoc, bstep]
            have hlt_i := hewf i (by omega)
            cases hv : st.2.getD i .c0 with
            | c0 => rfl
            | c1 => rfl
            | ref w =>
              rw [hv] at hlt_i
              simp only [evalWVal]
              rw [getD_app_lt _ _ _ _ (by rw [BW_len, hx]; exact hlt_i)]
          · have he := simpBin_eval isOr (st.2.getD a .c0) (st.2.getD b .c0) (BW st.1 x)
            dsimp only at he
            rw [BW_len, hx, hr] at he
            rw [BW_snoc, he, hgop, hgin2]
            cases isOr
            · simp only [Bool.false_eq_true, ↓reduceIte, GateOp.eval, List.map, List.all, id, Bool.and_true]
              rw [hEvalAll x hx a, hEvalAll x hx b]
            · simp only [↓reduceIte, GateOp.eval, List.map, List.any, id, Bool.or_false]
              rw [hEvalAll x hx a, hEvalAll x hx b]
          · rfl
    rcases Set.mem_insert_iff.mp hop with hopA | hopO
    · match hgi : g.inputs with
      | [] =>
        simp only [normOne, hopA, hgi]
        exact hMonoStep .c1 trivial (fun x _ => by simp [hopA, hgi, GateOp.eval, evalWVal])
      | [a] =>
        simp only [normOne, hopA, hgi]
        exact hMonoStep (st.2.getD a .c0) (hEnvLt a) (fun x hx => by
          simp only [hopA, hgi, GateOp.eval, List.map, List.all, id, Bool.and_true]
          exact hEvalAll x hx a)
      | [a, b] =>
        simp only [normOne, hopA, hgi]
        exact hBinStep false a b (by simp [hopA]) hgi
      | _ :: _ :: _ :: _ => rw [hgi] at hgin; simp at hgin
    · have hopO' : g.op = GateOp.or := Set.mem_singleton_iff.mp hopO
      match hgi : g.inputs with
      | [] =>
        simp only [normOne, hopO', hgi]
        exact hMonoStep .c0 trivial (fun x _ => by simp [hopO', hgi, GateOp.eval, evalWVal])
      | [a] =>
        simp only [normOne, hopO', hgi]
        exact hMonoStep (st.2.getD a .c0) (hEnvLt a) (fun x hx => by
          simp only [hopO', hgi, GateOp.eval, List.map, List.any, id, Bool.or_false]
          exact hEvalAll x hx a)
      | [a, b] =>
        simp only [normOne, hopO', hgi]
        exact hBinStep true a b (by simp [hopO']) hgi
      | _ :: _ :: _ :: _ => rw [hgi] at hgin; simp at hgin

theorem normCircuit_exists (N : ℕ) (C : Circuit) (hM : Monotone2 C) :
    ∃ B : BCirc N, B.gates.length ≤ C.size ∧
      ∀ x : List Bool, x.length = N → B.eval x = C.eval x := by
  obtain ⟨hlen1, hlen2, hwf, hewf, heval⟩ := normRun_inv N C.gates hM
  set st := normRun N C.gates
  have hout_wf : wvalLt (N + st.1.length) (st.2.getD C.output .c0) := by
    by_cases ho : C.output < st.2.length
    · exact hewf C.output ho
    · rw [getD_ge _ _ _ (by omega)]; trivial
  refine ⟨⟨st.1, st.2.getD C.output .c0, hwf, hout_wf⟩, hlen1, fun x hx => ?_⟩
  simp only [BCirc.eval, Circuit.eval, Circuit.wires]
  change evalWVal (st.2.getD C.output .c0) (BW st.1 x) = (CW C.gates x).getD C.output false
  by_cases ho : C.output < N + C.gates.length
  · exact (heval x hx C.output ho).symm
  · rw [getD_ge st.2 .c0 C.output (by omega), getD_ge (CW C.gates x) false C.output (by rw [CW_len, hx]; omega)]
    rfl

structure SubstState where
  acc : List BGate
  env : List WVal
  kept : List Bool

def substOne (N' : ℕ) (forceZero : ℕ → Bool) (st : SubstState) (g : BGate) : SubstState :=
  let j := st.kept.length
  if forceZero j then
    ⟨st.acc, st.env ++ [.c0], st.kept ++ [false]⟩
  else
    let va := st.env.getD g.a .c0
    let vb := st.env.getD g.b .c0
    let r := simpBin g.isOr va vb (N' + st.acc.length)
    match r.1 with
    | none => ⟨st.acc, st.env ++ [r.2], st.kept ++ [false]⟩
    | some g' => ⟨st.acc ++ [g'], st.env ++ [r.2], st.kept ++ [true]⟩

theorem substOne_kept_len (N' : ℕ) (fz : ℕ → Bool) (st : SubstState) (g : BGate) :
    (substOne N' fz st g).kept.length = st.kept.length + 1 := by
  unfold substOne
  by_cases h : fz st.kept.length = true
  · simp [h]
  · simp only [h, ↓reduceIte]
    cases (simpBin g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (N' + st.acc.length)).1 <;> simp

theorem substOne_env_len (N' : ℕ) (fz : ℕ → Bool) (st : SubstState) (g : BGate) :
    (substOne N' fz st g).env.length = st.env.length + 1 := by
  unfold substOne
  by_cases h : fz st.kept.length = true
  · simp [h]
  · simp only [h, ↓reduceIte]
    cases (simpBin g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (N' + st.acc.length)).1 <;> simp

theorem substOne_env_lt (N' : ℕ) (fz : ℕ → Bool) (st : SubstState) (g : BGate)
    (i : ℕ) (hi : i < st.env.length) :
    (substOne N' fz st g).env.getD i .c0 = st.env.getD i .c0 := by
  unfold substOne
  by_cases h : fz st.kept.length = true
  · simp only [h, ↓reduceIte]; exact getD_app_lt _ _ _ _ hi
  · simp only [h, ↓reduceIte]
    cases (simpBin g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (N' + st.acc.length)).1
    <;> exact getD_app_lt _ _ _ _ hi

theorem substOne_kept_lt (N' : ℕ) (fz : ℕ → Bool) (st : SubstState) (g : BGate)
    (j : ℕ) (hj : j < st.kept.length) :
    (substOne N' fz st g).kept.getD j true = st.kept.getD j true := by
  unfold substOne
  by_cases h : fz st.kept.length = true
  · simp only [h, ↓reduceIte]; exact getD_app_lt _ _ _ _ hj
  · simp only [h, ↓reduceIte]
    cases (simpBin g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (N' + st.acc.length)).1
    <;> exact getD_app_lt _ _ _ _ hj

theorem substOne_acc_prefix (N' : ℕ) (fz : ℕ → Bool) (st : SubstState) (g : BGate) :
    ∃ tail : List BGate, (substOne N' fz st g).acc = st.acc ++ tail := by
  unfold substOne
  by_cases h : fz st.kept.length = true
  · exact ⟨[], by simp [h]⟩
  · simp only [h, ↓reduceIte]
    cases hr : (simpBin g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (N' + st.acc.length)).1 with
    | none => exact ⟨[], by simp⟩
    | some g' => exact ⟨[g'], rfl⟩

def substRun (N' : ℕ) (forceZero : ℕ → Bool) (env₀ : List WVal) (gs : List BGate) : SubstState :=
  gs.foldl (substOne N' forceZero) ⟨[], env₀, []⟩

theorem substRun_nil (N' : ℕ) (fz : ℕ → Bool) (env₀ : List WVal) :
    substRun N' fz env₀ [] = ⟨[], env₀, []⟩ := rfl

theorem substRun_snoc (N' : ℕ) (fz : ℕ → Bool) (env₀ : List WVal) (gs : List BGate) (g : BGate) :
    substRun N' fz env₀ (gs ++ [g]) = substOne N' fz (substRun N' fz env₀ gs) g := by
  simp [substRun, List.foldl_append]

theorem substRun_kept_len (N' : ℕ) (fz : ℕ → Bool) (env₀ : List WVal) (gs : List BGate) :
    (substRun N' fz env₀ gs).kept.length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [substRun_snoc, substOne_kept_len, ih]; simp

theorem substRun_env_len (N' : ℕ) (fz : ℕ → Bool) (env₀ : List WVal) (gs : List BGate) :
    (substRun N' fz env₀ gs).env.length = env₀.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [substRun]
  | append_singleton gs g ih =>
    rw [substRun_snoc, substOne_env_len, ih]; simp; omega

theorem substRun_acc_prefix (N' : ℕ) (fz : ℕ → Bool) (env₀ : List WVal) (pre post : List BGate) :
    ∃ tail : List BGate, (substRun N' fz env₀ (pre ++ post)).acc = (substRun N' fz env₀ pre).acc ++ tail := by
  induction post using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton post g ih =>
    obtain ⟨t1, ht1⟩ := ih
    rw [← List.append_assoc, substRun_snoc]
    obtain ⟨t2, ht2⟩ := substOne_acc_prefix N' fz (substRun N' fz env₀ (pre ++ post)) g
    exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc]⟩

theorem substRun_basic (N N' : ℕ) (fz : ℕ → Bool) (env₀ : List WVal) (hlen0 : env₀.length = N)
    (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0)) (gs : List BGate) :
    let st := substRun N' fz env₀ gs
    st.kept.length = gs.length ∧
    st.env.length = N + gs.length ∧
    st.acc.length = st.kept.count true ∧
    (∀ j < st.acc.length, let g := st.acc.getD j dGate; g.a < N' + j ∧ g.b < N' + j ∧ g.a ≠ g.b) ∧
    (∀ i < st.env.length, wvalLt (N' + st.acc.length) (st.env.getD i .c0)) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, by simp [substRun, hlen0], rfl, fun j hj => by simp [substRun] at hj, ?_⟩
    intro i hi
    simp only [substRun, List.foldl_nil, List.length_nil, add_zero] at hi ⊢
    exact hwf0 i (by omega)
  | append_singleton gs g ih =>
    obtain ⟨hklen, helen, halen, hwf, hewf⟩ := ih
    rw [substRun_snoc]
    generalize hst : substRun N' fz env₀ gs = st at hklen helen halen hwf hewf ⊢
    have hEnvLt : ∀ k, wvalLt (N' + st.acc.length) (st.env.getD k .c0) := by
      intro k
      by_cases hk : k < st.env.length
      · exact hewf k hk
      · rw [getD_ge _ _ _ (by omega)]; trivial
    dsimp only [substOne]
    by_cases hfz : fz st.kept.length = true
    · simp only [hfz, ↓reduceIte]
      refine ⟨by simp [hklen], by simp [helen]; omega, by simp [halen, List.count_append], hwf, ?_⟩
      intro i hi
      rw [getD_snoc]
      split_ifs with h1 h2
      · exact hewf i h1
      · trivial
      · trivial
    · simp only [hfz, Bool.false_eq_true, ↓reduceIte]
      have hwf_r := simpBin_wf g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0)
        (N' + st.acc.length) (hEnvLt g.a) (hEnvLt g.b)
      dsimp only at hwf_r ⊢
      cases hr : (simpBin g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (N' + st.acc.length)).1 with
      | none =>
        rw [hr] at hwf_r
        dsimp only
        refine ⟨by simp [hklen], by simp [helen]; omega, by simp [halen, List.count_append], hwf, ?_⟩
        intro i hi
        rw [getD_snoc]
        split_ifs with h1 h2
        · exact hewf i h1
        · exact hwf_r
        · trivial
      | some g' =>
        rw [hr] at hwf_r
        obtain ⟨hga, hgb, hgab, hr2⟩ := hwf_r
        dsimp only
        refine ⟨by simp [hklen], by simp [helen]; omega,
          by simp [halen, List.count_append], ?_, ?_⟩
        · intro j hj
          rw [getD_snoc]
          split_ifs with h1 h2
          · exact hwf j h1
          · subst h2; exact ⟨hga, hgb, hgab⟩
          · simp at hj; omega
        · intro i hi
          rw [getD_snoc]
          split_ifs with h1 h2
          · exact wvalLt_mono (by simp) (hewf i h1)
          · rw [hr2]; simp [wvalLt]
          · trivial

theorem substRun_take (N' : ℕ) (fz : ℕ → Bool) (env₀ : List WVal) (gs : List BGate) (k : ℕ) :
    let st := substRun N' fz env₀ gs
    let stk := substRun N' fz env₀ (gs.take k)
    (∀ i < stk.env.length, st.env.getD i .c0 = stk.env.getD i .c0) ∧
    (∀ j < stk.kept.length, st.kept.getD j true = stk.kept.getD j true) := by
  have haux : ∀ (pre post : List BGate),
      let st1 := substRun N' fz env₀ pre
      let st2 := substRun N' fz env₀ (pre ++ post)
      (∀ i < st1.env.length, st2.env.getD i .c0 = st1.env.getD i .c0) ∧
      (∀ j < st1.kept.length, st2.kept.getD j true = st1.kept.getD j true) := by
    intro pre post
    induction post using List.reverseRecOn with
    | nil => simp
    | append_singleton post g ih =>
      obtain ⟨ihe, ihk⟩ := ih
      rw [← List.append_assoc, substRun_snoc]
      have hle_e : (substRun N' fz env₀ pre).env.length ≤ (substRun N' fz env₀ (pre ++ post)).env.length := by
        rw [substRun_env_len, substRun_env_len]; simp
      have hle_k : (substRun N' fz env₀ pre).kept.length ≤ (substRun N' fz env₀ (pre ++ post)).kept.length := by
        rw [substRun_kept_len, substRun_kept_len]; simp
      exact ⟨fun i hi => by rw [substOne_env_lt _ _ _ _ i (lt_of_lt_of_le hi hle_e), ihe i hi],
             fun j hj => by rw [substOne_kept_lt _ _ _ _ j (lt_of_lt_of_le hj hle_k), ihk j hj]⟩
  have := haux (gs.take k) (gs.drop k)
  rwa [List.take_append_drop] at this

theorem substRun_gate_spec (N N' : ℕ) (fz : ℕ → Bool) (env₀ : List WVal) (hlen0 : env₀.length = N)
    (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0)) (gs : List BGate) (j : ℕ) (hj : j < gs.length)
    (ha : (gs.getD j dGate).a < N + j) (hb : (gs.getD j dGate).b < N + j) :
    let st := substRun N' fz env₀ gs
    let g := gs.getD j dGate
    let stj := substRun N' fz env₀ (gs.take j)
    let r := simpBin g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (N' + stj.acc.length)
    (fz j = true → st.env.getD (N + j) .c0 = .c0 ∧ st.kept.getD j true = false) ∧
    (fz j = false → st.env.getD (N + j) .c0 = r.2 ∧ st.kept.getD j true = r.1.isSome) := by
  dsimp only
  have htk : gs.take (j + 1) = gs.take j ++ [gs.getD j dGate] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hlenj : (gs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  have hlenj1 : (gs.take (j + 1)).length = j + 1 := List.length_take_of_le hj
  have htpj := substRun_take N' fz env₀ gs j
  have htpj1 := substRun_take N' fz env₀ gs (j + 1)
  have he_eq : (substRun N' fz env₀ gs).env.getD (N + j) .c0 =
      (substRun N' fz env₀ (gs.take (j + 1))).env.getD (N + j) .c0 :=
    htpj1.1 (N + j) (by rw [substRun_env_len, hlen0, hlenj1]; omega)
  have hk_eq : (substRun N' fz env₀ gs).kept.getD j true =
      (substRun N' fz env₀ (gs.take (j + 1))).kept.getD j true :=
    htpj1.2 j (by rw [substRun_kept_len, hlenj1]; omega)
  have ha_eq : (substRun N' fz env₀ gs).env.getD (gs.getD j dGate).a .c0 =
      (substRun N' fz env₀ (gs.take j)).env.getD (gs.getD j dGate).a .c0 :=
    htpj.1 _ (by rw [substRun_env_len, hlen0, hlenj]; exact ha)
  have hb_eq : (substRun N' fz env₀ gs).env.getD (gs.getD j dGate).b .c0 =
      (substRun N' fz env₀ (gs.take j)).env.getD (gs.getD j dGate).b .c0 :=
    htpj.1 _ (by rw [substRun_env_len, hlen0, hlenj]; exact hb)
  rw [he_eq, hk_eq, ha_eq, hb_eq, htk, substRun_snoc]
  have hkj : (substRun N' fz env₀ (gs.take j)).kept.length = j := by rw [substRun_kept_len, hlenj]
  have hej : (substRun N' fz env₀ (gs.take j)).env.length = N + j := by rw [substRun_env_len, hlen0, hlenj]
  generalize substRun N' fz env₀ (gs.take j) = stj at hkj hej ⊢
  constructor
  · intro hfz
    simp [substOne, hkj, hfz, getD_snoc, hej]
  · intro hfz
    simp only [substOne, hkj, hfz, Bool.false_eq_true, ↓reduceIte]
    cases hr : (simpBin (gs.getD j dGate).isOr (stj.env.getD (gs.getD j dGate).a .c0)
        (stj.env.getD (gs.getD j dGate).b .c0) (N' + stj.acc.length)).1 with
    | none =>
      simp [getD_snoc, hej, hkj]
    | some g' =>
      simp [getD_snoc, hej, hkj]

theorem substRun_eval (N N' : ℕ) (fz : ℕ → Bool) (env₀ : List WVal) (hlen0 : env₀.length = N)
    (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0))
    (gs : List BGate) (hgs_wf : ∀ j < gs.length, (gs.getD j dGate).a < N + j ∧ (gs.getD j dGate).b < N + j)
    (x x' : List Bool) (hx : x.length = N) (hx' : x'.length = N') :
    let st := substRun N' fz env₀ gs
    ((∀ i < N, evalWVal (env₀.getD i .c0) x' = true → x.getD i false = true) →
     ∀ w < N + gs.length, evalWVal (st.env.getD w .c0) (BW st.acc x') = true → (BW gs x).getD w false = true) ∧
    ((∀ i < N, x.getD i false = evalWVal (env₀.getD i .c0) x') →
     (∀ j < gs.length, fz j = true → (BW gs x).getD (N + j) false = false) →
     ∀ w < N + gs.length, (BW gs x).getD w false = evalWVal (st.env.getD w .c0) (BW st.acc x')) := by
  induction gs using List.reverseRecOn with
  | nil =>
    constructor
    · intro hle w hw h1
      simp only [substRun, List.foldl_nil, BW_nil] at h1 ⊢
      exact hle w (by simpa using hw) h1
    · intro heq _ w hw
      simp only [substRun, List.foldl_nil, BW_nil]
      exact heq w (by simpa using hw)
  | append_singleton gs g ih =>
    have hgs_wf' : ∀ j < gs.length, (gs.getD j dGate).a < N + j ∧ (gs.getD j dGate).b < N + j := by
      intro j hj
      have h := hgs_wf j (by simp; omega)
      rwa [getD_app_lt gs [g] dGate j hj] at h
    have hg_wf : g.a < N + gs.length ∧ g.b < N + gs.length := by
      have h := hgs_wf gs.length (by simp)
      rwa [getD_snoc, if_neg (lt_irrefl _), if_pos rfl] at h
    obtain ⟨ih_mono, ih_eq⟩ := ih hgs_wf'
    have hbas := substRun_basic N N' fz env₀ hlen0 hwf0 gs
    rw [substRun_snoc]
    generalize hst : substRun N' fz env₀ gs = st at ih_mono ih_eq hbas ⊢
    have hstep_w : ∀ (v : WVal) (hv : wvalLt (N' + st.acc.length) v) (og : Option BGate),
        evalWVal v (BW (match og with | none => st.acc | some g' => st.acc ++ [g']) x') =
        evalWVal v (BW st.acc x') := by
      intro v hv og
      cases og with
      | none => rfl
      | some g' =>
        cases v with
        | c0 => rfl
        | c1 => rfl
        | ref u =>
          simp only [evalWVal, BW_snoc, bstep]
          exact getD_app_lt _ _ _ _ (by rw [BW_len, hx']; exact hv)
    have hEval_r := simpBin_eval g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (BW st.acc x')
    dsimp only at hEval_r
    rw [BW_len, hx'] at hEval_r
    dsimp only [substOne]
    constructor
    · intro hle w hw h1
      rw [BW_snoc, bstep, getD_snoc, BW_len, hx]
      by_cases hfz : fz st.kept.length = true
      · simp only [hfz, ↓reduceIte] at h1
        rw [getD_snoc, hbas.2.1] at h1
        split_ifs at h1 with hlt heq
        · simp only [hlt, ↓reduceIte]; exact ih_mono hle w hlt h1
        · cases h1
        · cases h1
      · simp only [hfz, Bool.false_eq_true, ↓reduceIte] at h1
        cases hr1 : (simpBin g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (N' + st.acc.length)).1 with
        | none =>
          rw [hr1] at h1 hEval_r
          dsimp only at h1 hEval_r
          rw [getD_snoc, hbas.2.1] at h1
          split_ifs at h1 with hlt heq
          · simp only [hlt, ↓reduceIte]; exact ih_mono hle w hlt h1
          · simp only [heq, lt_irrefl, ↓reduceIte]
            rw [hEval_r] at h1
            unfold evalBGate
            cases hio : g.isOr <;> simp only [hio, Bool.false_eq_true, ↓reduceIte,
              Bool.and_eq_true, Bool.or_eq_true] at h1 ⊢
            · exact ⟨ih_mono hle g.a hg_wf.1 h1.1, ih_mono hle g.b hg_wf.2 h1.2⟩
            · rcases h1 with ha | hb
              · exact Or.inl (ih_mono hle g.a hg_wf.1 ha)
              · exact Or.inr (ih_mono hle g.b hg_wf.2 hb)
          · cases h1
        | some g' =>
          rw [hr1] at h1 hEval_r
          dsimp only at h1 hEval_r
          rw [getD_snoc, hbas.2.1] at h1
          split_ifs at h1 with hlt heq
          · simp only [hlt, ↓reduceIte]
            have hst_e := hstep_w (st.env.getD w .c0) (hbas.2.2.2.2 w (by rw [hbas.2.1]; exact hlt)) (some g')
            dsimp only at hst_e
            rw [hst_e] at h1
            exact ih_mono hle w hlt h1
          · simp only [heq, lt_irrefl, ↓reduceIte]
            rw [BW_snoc, hEval_r] at h1
            unfold evalBGate
            cases hio : g.isOr <;> simp only [hio, Bool.false_eq_true, ↓reduceIte,
              Bool.and_eq_true, Bool.or_eq_true] at h1 ⊢
            · exact ⟨ih_mono hle g.a hg_wf.1 h1.1, ih_mono hle g.b hg_wf.2 h1.2⟩
            · rcases h1 with ha | hb
              · exact Or.inl (ih_mono hle g.a hg_wf.1 ha)
              · exact Or.inr (ih_mono hle g.b hg_wf.2 hb)
          · cases h1
    · intro heq hfz0 w hw
      have hfz0' : ∀ j < gs.length, fz j = true → (BW gs x).getD (N + j) false = false := by
        intro j hj hf
        have h := hfz0 j (by simp; omega) hf
        rwa [BW_snoc, bstep, getD_app_lt _ _ _ _ (by rw [BW_len, hx]; omega)] at h
      rw [BW_snoc, bstep, getD_snoc, BW_len, hx]
      by_cases hfz : fz st.kept.length = true
      · simp only [hfz, ↓reduceIte, getD_snoc, hbas.2.1]
        split_ifs with hlt heq_w
        · exact ih_eq heq hfz0' w hlt
        · have h0 := hfz0 gs.length (by simp) (by rwa [hbas.1] at hfz)
          rw [BW_snoc, bstep, getD_snoc, BW_len, hx] at h0
          simpa [evalWVal] using h0
        · rfl
      · simp only [hfz, Bool.false_eq_true, ↓reduceIte]
        cases hr1 : (simpBin g.isOr (st.env.getD g.a .c0) (st.env.getD g.b .c0) (N' + st.acc.length)).1 with
        | none =>
          rw [hr1] at hEval_r
          dsimp only at hEval_r ⊢
          rw [getD_snoc, hbas.2.1]
          split_ifs with hlt heq_w
          · exact ih_eq heq hfz0' w hlt
          · rw [hEval_r, evalBGate, ih_eq heq hfz0' g.a hg_wf.1, ih_eq heq hfz0' g.b hg_wf.2]
          · rfl
        | some g' =>
          rw [hr1] at hEval_r
          dsimp only at hEval_r ⊢
          rw [getD_snoc, hbas.2.1]
          split_ifs with hlt heq_w
          · have hst_e := hstep_w (st.env.getD w .c0) (hbas.2.2.2.2 w (by rw [hbas.2.1]; exact hlt)) (some g')
            dsimp only at hst_e
            rw [hst_e]
            exact ih_eq heq hfz0' w hlt
          · rw [BW_snoc, hEval_r, evalBGate, ih_eq heq hfz0' g.a hg_wf.1, ih_eq heq hfz0' g.b hg_wf.2]
          · rfl

theorem count_true_eq_card_filter (l : List Bool) :
    l.count true = (Finset.univ.filter (fun j : Fin l.length => l.getD j.val true = true)).card := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    rw [List.count_cons, ih]
    let T := Finset.univ.filter (fun j : Fin (b :: bs).length => (b :: bs).getD j.val true = true)
    let f : Fin bs.length ↪ Fin (b :: bs).length := ⟨Fin.succ, Fin.succ_injective _⟩
    have hmap : T.erase 0 = (Finset.univ.filter (fun j : Fin bs.length => bs.getD j.val true = true)).map f := by
      ext j
      simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, f, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hj0, hjb⟩
        refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
        have hv : j.val = (j.pred hj0).val + 1 := by
          have h := congrArg Fin.val (Fin.succ_pred j hj0)
          simp only [Fin.val_succ] at h
          exact h.symm
        rw [hv] at hjb
        exact hjb
      · rintro ⟨i, hib, rfl⟩
        exact ⟨Fin.succ_ne_zero i, hib⟩
    change (Finset.univ.filter (fun j : Fin bs.length => bs.getD j.val true = true)).card +
      (if (b == true) = true then 1 else 0) = T.card
    by_cases hb : b = true
    · have h0 : (0 : Fin (b :: bs).length) ∈ T := by simp [T, hb]
      rw [← Finset.card_erase_add_one h0, hmap, Finset.card_map]; simp [hb]
    · have h0 : (0 : Fin (b :: bs).length) ∉ T := by simp [T, hb]
      rw [← Finset.erase_eq_of_notMem h0, hmap, Finset.card_map]; simp [hb]

theorem count_true_add_false_set (l : List Bool) (S : Finset (Fin l.length))
    (hS : ∀ j ∈ S, l.getD j.val true = false) :
    l.count true + S.card ≤ l.length := by
  rw [count_true_eq_card_filter l]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin l.length => l.getD j.val true = true)) S := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2
    have h2 := hS j hj2
    rw [h1] at h2; cases h2
  have hunion := Finset.card_union_of_disjoint hdisj
  have hle : (Finset.univ.filter (fun j : Fin l.length => l.getD j.val true = true) ∪ S).card ≤
      (Finset.univ : Finset (Fin l.length)).card := Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

def mkSubstBCirc {N N' : ℕ} (C : BCirc N) (fz : ℕ → Bool) (env₀ : List WVal)
    (hlen0 : env₀.length = N) (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0)) : BCirc N' :=
  let st := substRun N' fz env₀ C.gates
  let hbas := substRun_basic N N' fz env₀ hlen0 hwf0 C.gates
  ⟨st.acc,
   match C.out with
   | .c0 => .c0
   | .c1 => .c1
   | .ref w => st.env.getD w .c0,
   hbas.2.2.2.1,
   by
     cases ho : C.out with
     | c0 => trivial
     | c1 => trivial
     | ref w =>
       have hw : w < N + C.gates.length := by have := C.out_wf; rw [ho] at this; exact this
       exact hbas.2.2.2.2 w (by rw [hbas.2.1]; exact hw)⟩

theorem mkSubstBCirc_gates {N N' : ℕ} (C : BCirc N) (fz : ℕ → Bool) (env₀ : List WVal)
    (hlen0 : env₀.length = N) (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0)) :
    (mkSubstBCirc C fz env₀ hlen0 hwf0).gates = (substRun N' fz env₀ C.gates).acc := rfl

theorem mkSubstBCirc_out {N N' : ℕ} (C : BCirc N) (fz : ℕ → Bool) (env₀ : List WVal)
    (hlen0 : env₀.length = N) (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0)) :
    (mkSubstBCirc C fz env₀ hlen0 hwf0).out =
      match C.out with
      | .c0 => .c0
      | .c1 => .c1
      | .ref w => (substRun N' fz env₀ C.gates).env.getD w .c0 := rfl

theorem mkSubstBCirc_eval_eq {N N' : ℕ} (C : BCirc N) (fz : ℕ → Bool) (env₀ : List WVal)
    (hlen0 : env₀.length = N) (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0))
    (x x' : List Bool) (hx : x.length = N) (hx' : x'.length = N')
    (heq : ∀ i < N, x.getD i false = evalWVal (env₀.getD i .c0) x')
    (hfz0 : ∀ j < C.gates.length, fz j = true → C.val x (N + j) = false) :
    (mkSubstBCirc C fz env₀ hlen0 hwf0).eval x' = C.eval x := by
  have hev := (substRun_eval N N' fz env₀ hlen0 hwf0 C.gates
    (fun j hj => ⟨(C.wf j hj).1, (C.wf j hj).2.1⟩) x x' hx hx').2 heq hfz0
  simp only [BCirc.eval, mkSubstBCirc_out, mkSubstBCirc_gates]
  cases ho : C.out with
  | c0 => rfl
  | c1 => rfl
  | ref w =>
    have hw : w < N + C.gates.length := by have := C.out_wf; rw [ho] at this; exact this
    exact (hev w hw).symm

theorem mkSubstBCirc_eval_mono {N N' : ℕ} (C : BCirc N) (fz : ℕ → Bool) (env₀ : List WVal)
    (hlen0 : env₀.length = N) (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0))
    (x x' : List Bool) (hx : x.length = N) (hx' : x'.length = N')
    (hle : ∀ i < N, evalWVal (env₀.getD i .c0) x' = true → x.getD i false = true) :
    (mkSubstBCirc C fz env₀ hlen0 hwf0).eval x' = true → C.eval x = true := by
  have hmo := (substRun_eval N N' fz env₀ hlen0 hwf0 C.gates
    (fun j hj => ⟨(C.wf j hj).1, (C.wf j hj).2.1⟩) x x' hx hx').1 hle
  simp only [BCirc.eval, mkSubstBCirc_out, mkSubstBCirc_gates]
  cases ho : C.out with
  | c0 => intro h; cases h
  | c1 => intro _; rfl
  | ref w =>
    have hw : w < N + C.gates.length := by have := C.out_wf; rw [ho] at this; exact this
    exact hmo w hw

theorem mkSubstBCirc_size_le {N N' : ℕ} (C : BCirc N) (fz : ℕ → Bool) (env₀ : List WVal)
    (hlen0 : env₀.length = N) (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0))
    (S : Finset (Fin C.gates.length))
    (hS : ∀ j ∈ S, (substRun N' fz env₀ C.gates).kept.getD j.val true = false) :
    (mkSubstBCirc C fz env₀ hlen0 hwf0).gates.length + S.card ≤ C.gates.length := by
  have hbas := substRun_basic N N' fz env₀ hlen0 hwf0 C.gates
  set st := substRun N' fz env₀ C.gates
  change st.acc.length + S.card ≤ C.gates.length
  rw [hbas.2.2.1]
  have hlenk : st.kept.length = C.gates.length := hbas.1
  let e : Fin C.gates.length ≃ Fin st.kept.length := finCongr hlenk.symm
  have hcard : (S.map e.toEmbedding).card = S.card := Finset.card_map _
  have hcnt := count_true_add_false_set st.kept (S.map e.toEmbedding) (by
    intro j hj
    rcases Finset.mem_map.mp hj with ⟨j0, hj0, rfl⟩
    exact hS j0 hj0)
  rw [hcard, hlenk] at hcnt
  exact hcnt

def forceZeroAt {N : ℕ} (C : BCirc N) (j0 : ℕ) : BCirc N :=
  mkSubstBCirc C (fun j => decide (j = j0)) (initEnv N) (initEnv_len N)
    (fun i hi => by rw [initEnv_getD]; simp [hi, wvalLt])

theorem forceZeroAt_size {N : ℕ} (C : BCirc N) {j0 : ℕ} (hj0 : j0 < C.gates.length) :
    (forceZeroAt C j0).gates.length + 1 ≤ C.gates.length := by
  unfold forceZeroAt
  have h := mkSubstBCirc_size_le (N' := N) C (fun j => decide (j = j0)) (initEnv N) (initEnv_len N)
    (fun i hi => by rw [initEnv_getD]; simp [hi, wvalLt])
    {⟨j0, hj0⟩} (by
      intro j hj
      rw [Finset.mem_singleton.mp hj]
      have hsp := substRun_gate_spec N N (fun j => decide (j = j0)) (initEnv N) (initEnv_len N)
        (fun i hi => by rw [initEnv_getD]; simp [hi, wvalLt])
        C.gates j0 hj0 (C.wf j0 hj0).1 (C.wf j0 hj0).2.1
      exact (hsp.1 (by simp)).2)
  simpa using h

theorem forceZeroAt_mono {N : ℕ} (C : BCirc N) (j0 : ℕ) {x : List Bool} (hx : x.length = N) :
    (forceZeroAt C j0).eval x = true → C.eval x = true :=
  mkSubstBCirc_eval_mono C _ _ _ _ x x hx hx (fun i hi => by
    rw [initEnv_getD]; simp only [hi, ↓reduceIte, evalWVal]; exact id)

theorem forceZeroAt_eq_of_val_false {N : ℕ} (C : BCirc N) (j0 : ℕ)
    {x : List Bool} (hx : x.length = N) (h0 : C.val x (N + j0) = false) :
    (forceZeroAt C j0).eval x = C.eval x :=
  mkSubstBCirc_eval_eq C _ _ _ _ x x hx hx
    (fun i hi => by rw [initEnv_getD]; simp only [hi, ↓reduceIte, evalWVal])
    (fun j _ hfz => by
      have : j = j0 := of_decide_eq_true hfz
      subst this; exact h0)

theorem forceZeroAt_eq_of_dead {N : ℕ} (C : BCirc N) {j0 : ℕ} (hj0 : j0 < C.gates.length)
    (hout : C.out ≠ .ref (N + j0))
    (hdead : ∀ k < C.gates.length, j0 < k →
      (C.gates.getD k dGate).a ≠ N + j0 ∧ (C.gates.getD k dGate).b ≠ N + j0)
    {x : List Bool} (hx : x.length = N) :
    (forceZeroAt C j0).eval x = C.eval x := by
  let fz := fun j => decide (j = j0)
  let st := substRun N fz (initEnv N) C.gates
  have hwf0 : ∀ i < N, wvalLt N ((initEnv N).getD i .c0) := fun i hi => by
    rw [initEnv_getD]; simp [hi, wvalLt]
  have hwire : ∀ w < N + C.gates.length, w ≠ N + j0 →
      evalWVal (st.env.getD w .c0) (BW st.acc x) = C.val x w := by
    intro w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw hne
      by_cases hlt : w < N
      · have htp := (substRun_take N fz (initEnv N) C.gates 0).1 w
          (by simp [substRun, initEnv_len, hlt])
        simp only [List.take_zero, substRun_nil] at htp
        change evalWVal ((substRun N fz (initEnv N) C.gates).env.getD w .c0) _ = _
        rw [htp, initEnv_getD]; simp only [hlt, ↓reduceIte, evalWVal, BCirc.val]
        rw [BW_prefix _ _ _ (by omega), BW_prefix _ _ _ (by omega)]
      · have hj : w - N < C.gates.length := by omega
        have hw_eq : w = N + (w - N) := by omega
        have hne_j : w - N ≠ j0 := by omega
        rw [hw_eq]
        have hwf := C.wf (w - N) hj
        have hsp := (substRun_gate_spec N N fz (initEnv N) (initEnv_len N) hwf0 C.gates
          (w - N) hj hwf.1 hwf.2.1).2 (by simp [fz, hne_j])
        have hlenj : (C.gates.take (w - N)).length = w - N := List.length_take_of_le (Nat.le_of_lt hj)
        have hbasj := substRun_basic N N fz (initEnv N) (initEnv_len N) hwf0 (C.gates.take (w - N))
        have hsp_tk : C.gates.take (w - N + 1) = C.gates.take (w - N) ++ [C.gates.getD (w - N) dGate] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        obtain ⟨tail1, htail1⟩ := substRun_acc_prefix N fz (initEnv N)
          (C.gates.take (w - N + 1)) (C.gates.drop (w - N + 1))
        rw [List.take_append_drop] at htail1
        obtain ⟨tail0, htail0⟩ := substRun_acc_prefix N fz (initEnv N)
          (C.gates.take (w - N)) (C.gates.drop (w - N))
        rw [List.take_append_drop] at htail0
        have ha_t := (substRun_take N fz (initEnv N) C.gates (w - N)).1 (C.gates.getD (w - N) dGate).a
          (by rw [hbasj.2.1, hlenj]; exact hwf.1)
        have hb_t := (substRun_take N fz (initEnv N) C.gates (w - N)).1 (C.gates.getD (w - N) dGate).b
          (by rw [hbasj.2.1, hlenj]; exact hwf.2.1)
        have hst1_eq : (substRun N fz (initEnv N) (C.gates.take (w - N + 1))).acc =
            match (simpBin (C.gates.getD (w - N) dGate).isOr
              (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
              (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
              (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1 with
            | none => (substRun N fz (initEnv N) (C.gates.take (w - N))).acc
            | some g' => (substRun N fz (initEnv N) (C.gates.take (w - N))).acc ++ [g'] := by
          rw [hsp_tk, substRun_snoc]
          dsimp only [substOne]
          rw [hbasj.1, hlenj]
          simp only [fz, decide_eq_true_eq, hne_j, ↓reduceIte]
          rw [← ha_t, ← hb_t]
          cases (simpBin (C.gates.getD (w - N) dGate).isOr
            (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
            (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
            (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1 <;> rfl
        have hga_ne : (C.gates.getD (w - N) dGate).a ≠ N + j0 := by
          by_cases hgt : j0 < w - N
          · exact (hdead (w - N) hj hgt).1
          · omega
        have hgb_ne : (C.gates.getD (w - N) dGate).b ≠ N + j0 := by
          by_cases hgt : j0 < w - N
          · exact (hdead (w - N) hj hgt).2
          · omega
        have hval_a := ih (C.gates.getD (w - N) dGate).a (by omega) (by omega) hga_ne
        have hval_b := ih (C.gates.getD (w - N) dGate).b (by omega) (by omega) hgb_ne
        have ha_lt_j : wvalLt (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)
            (st.env.getD (C.gates.getD (w - N) dGate).a .c0) := by
          change wvalLt _ ((substRun N fz (initEnv N) C.gates).env.getD _ .c0)
          rw [ha_t]; exact hbasj.2.2.2.2 _ (by rw [hbasj.2.1, hlenj]; exact hwf.1)
        have hb_lt_j : wvalLt (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)
            (st.env.getD (C.gates.getD (w - N) dGate).b .c0) := by
          change wvalLt _ ((substRun N fz (initEnv N) C.gates).env.getD _ .c0)
          rw [hb_t]; exact hbasj.2.2.2.2 _ (by rw [hbasj.2.1, hlenj]; exact hwf.2.1)
        have hEval_r := simpBin_eval (C.gates.getD (w - N) dGate).isOr
          (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
          (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
          (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x)
        dsimp only at hEval_r
        rw [BW_len, hx] at hEval_r
        have hpref_j : ∀ (v : WVal)
            (hv : wvalLt (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length) v),
            evalWVal v (BW st.acc x) =
            evalWVal v (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x) := by
          intro v hv
          cases v with
          | c0 => rfl
          | c1 => rfl
          | ref u =>
            simp only [evalWVal, show st.acc = _ ++ tail0 from htail0, BW_append]
            exact BW_prefix _ _ _ (by rw [BW_len, hx]; exact hv)
        have hpref_j1 : ∀ (v : WVal)
            (hv : wvalLt (N + (substRun N fz (initEnv N) (C.gates.take (w - N + 1))).acc.length) v),
            evalWVal v (BW st.acc x) =
            evalWVal v (BW (substRun N fz (initEnv N) (C.gates.take (w - N + 1))).acc x) := by
          intro v hv
          cases v with
          | c0 => rfl
          | c1 => rfl
          | ref u =>
            simp only [evalWVal, show st.acc = _ ++ tail1 from htail1, BW_append]
            exact BW_prefix _ _ _ (by rw [BW_len, hx]; exact hv)
        have hwf_r := simpBin_wf (C.gates.getD (w - N) dGate).isOr
          (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
          (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
          (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length) ha_lt_j hb_lt_j
        dsimp only at hwf_r
        change evalWVal ((substRun N fz (initEnv N) C.gates).env.getD (N + (w - N)) .c0) (BW st.acc x) = _
        rw [hsp.1, hpref_j1 _ (by
          rw [hst1_eq]
          cases hr1 : (simpBin (C.gates.getD (w - N) dGate).isOr
            (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
            (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
            (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1 with
          | none => rw [hr1] at hwf_r; exact hwf_r
          | some g' => rw [hr1] at hwf_r; rw [hwf_r.2.2.2]; simp [wvalLt])]
        rw [hst1_eq]
        have hEval_r' : evalWVal (simpBin (C.gates.getD (w - N) dGate).isOr
            (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
            (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
            (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).2
            (BW (match (simpBin (C.gates.getD (w - N) dGate).isOr
                (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
                (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
                (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1 with
              | none => (substRun N fz (initEnv N) (C.gates.take (w - N))).acc
              | some g' => (substRun N fz (initEnv N) (C.gates.take (w - N))).acc ++ [g']) x) =
            if (C.gates.getD (w - N) dGate).isOr then
              (evalWVal (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
                (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x) ||
               evalWVal (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
                (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x))
            else
              (evalWVal (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
                (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x) &&
               evalWVal (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
                (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x)) := by
          cases hr1 : (simpBin (C.gates.getD (w - N) dGate).isOr
            (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
            (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
            (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1
          <;> (rw [hr1] at hEval_r; simpa [BW_snoc] using hEval_r)
        rw [hEval_r', ← hpref_j _ ha_lt_j, ← hpref_j _ hb_lt_j, hval_a, hval_b, C.val_gate hx hj]
        rfl
  simp only [forceZeroAt, BCirc.eval, mkSubstBCirc_out, mkSubstBCirc_gates]
  cases ho : C.out with
  | c0 => rfl
  | c1 => rfl
  | ref w =>
    have hw : w < N + C.gates.length := by have := C.out_wf; rw [ho] at this; exact this
    have hne : w ≠ N + j0 := fun h => hout (by rw [ho, h])
    exact hwire w hw hne

theorem val_indep {N : ℕ} (C : BCirc N) {x y : List Bool} (hx : x.length = N) (hy : y.length = N)
    (i p : ℕ) (hp : p ≤ C.gates.length)
    (hnr : ∀ j < p, (C.gates.getD j dGate).a ≠ i ∧ (C.gates.getD j dGate).b ≠ i)
    (hxy : ∀ k < N, k ≠ i → x.getD k false = y.getD k false) :
    ∀ w < N + p, w ≠ i → C.val x w = C.val y w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hwi
    by_cases hwN : w < N
    · rw [C.val_input hx hwN, C.val_input hy hwN]; exact hxy w hwN hwi
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - N, by omega⟩
      have hj : j < C.gates.length := by omega
      rw [C.val_gate hx hj, C.val_gate hy hj]
      obtain ⟨hwa, hwb, -⟩ := C.wf j hj
      have hnj := hnr j (by omega)
      have ha := ih _ (by omega) (by omega) hnj.1
      have hb := ih _ (by omega) (by omega) hnj.2
      simp only [BCirc.val] at ha hb
      simp only [evalBGate, ha, hb]

theorem val_ones {N : ℕ} (C : BCirc N) {x : List Bool} (hx : x.length = N)
    (h1 : ∀ k < N, x.getD k false = true) : ∀ w < N + C.gates.length, C.val x w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hwN : w < N
    · rw [C.val_input hx hwN]; exact h1 w hwN
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - N, by omega⟩
      have hj : j < C.gates.length := by omega
      rw [C.val_gate hx hj]
      obtain ⟨hwa, hwb, -⟩ := C.wf j hj
      have ha := ih (C.gates.getD j dGate).a (by omega) (by omega)
      have hb := ih (C.gates.getD j dGate).b (by omega) (by omega)
      simp only [BCirc.val] at ha hb
      simp only [evalBGate, ha, hb]
      split <;> rfl

theorem val_agree_of_reader {N : ℕ} (C : BCirc N) {x y : List Bool} (hx : x.length = N)
    (hy : y.length = N) (S : ℕ → Prop) [DecidablePred S] (r : ℕ)
    (hsole : ∀ j < C.gates.length, j ≠ r →
      ¬ S (C.gates.getD j dGate).a ∧ ¬ S (C.gates.getD j dGate).b)
    (hxy : ∀ k < N, ¬ S k → x.getD k false = y.getD k false)
    (hR : C.val x (N + r) = C.val y (N + r)) :
    ∀ w < N + C.gates.length, ¬ S w → C.val x w = C.val y w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hwi
    by_cases hwN : w < N
    · rw [C.val_input hx hwN, C.val_input hy hwN]; exact hxy w hwN hwi
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - N, by omega⟩
      have hj : j < C.gates.length := by omega
      by_cases hjr : j = r
      · subst hjr; exact hR
      rw [C.val_gate hx hj, C.val_gate hy hj]
      obtain ⟨hwa, hwb, -⟩ := C.wf j hj
      have hnj := hsole j hj hjr
      have ha := ih (C.gates.getD j dGate).a (by omega) (by omega) hnj.1
      have hb := ih (C.gates.getD j dGate).b (by omega) (by omega) hnj.2
      simp only [BCirc.val] at ha hb
      simp only [evalBGate, ha, hb]

def pat (m : ℕ) (on : ℕ → Prop) [DecidablePred on] : List Bool :=
  List.ofFn (fun i : Fin (2 * m + 1) => decide (on i.val))

theorem pat_len (m : ℕ) (on : ℕ → Prop) [DecidablePred on] : (pat m on).length = 2 * m + 1 := by
  simp [pat]

theorem pat_getD (m : ℕ) (on : ℕ → Prop) [DecidablePred on] (i : ℕ) :
    (pat m on).getD i false = decide (i < 2 * m + 1 ∧ on i) := by
  rw [pat, getD_ofFn]; split_ifs with h <;> simp [h]

def chainF (m : ℕ) (l : List Bool) (base : Bool) : Bool :=
  (List.range m).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) base

theorem chainF_zero (l : List Bool) (base : Bool) : chainF 0 l base = base := rfl

theorem chainF_succ (m : ℕ) (l : List Bool) (base : Bool) :
    chainF (m + 1) l base = (l.getD (2 * m + 1) false || (l.getD (2 * m + 2) false && chainF m l base)) := by
  simp [chainF, List.range_succ, List.foldl_append]

theorem chainF_allA_false (m : ℕ) (l : List Bool) (h : ∀ j < m, l.getD (2 * j + 1) false = false) :
    chainF m l false = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chainF_succ, h m (by omega), ih (fun j hj => h j (by omega))]; simp

theorem chainF_a_true (m : ℕ) (l : List Bool) (base : Bool) (j : ℕ) (hj : j < m)
    (ha : l.getD (2 * j + 1) false = true) (hb : ∀ k < m, j < k → l.getD (2 * k + 2) false = true) :
    chainF m l base = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [chainF_succ]
    by_cases hjm : j = m
    · subst hjm; rw [ha]; rfl
    · rw [ih (by omega) (fun k hk hjk => hb k (by omega) hjk), hb m (by omega) (by omega)]; simp

theorem chainF_cut (m : ℕ) (l : List Bool) (base : Bool) (t : ℕ) (ht : t < m)
    (ha : ∀ k < m, t ≤ k → l.getD (2 * k + 1) false = false) (hb : l.getD (2 * t + 2) false = false) :
    chainF m l base = false := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [chainF_succ, ha m (by omega) (by omega)]
    by_cases htm : t = m
    · subst htm; rw [hb]; rfl
    · rw [ih (by omega) (fun k hk htk => ha k (by omega) htk)]; simp

theorem chainF_b_false (m : ℕ) (l : List Bool) (base : Bool)
    (hb : l.getD (2 * m + 2) false = false) :
    chainF (m + 1) l base = l.getD (2 * m + 1) false := by
  rw [chainF_succ, hb]; simp

theorem G_not_input (n i : ℕ) (hi : i < 2 * (n + 2) + 1)
    (h : ∀ x : List Bool, x.length = 2 * (n + 2) + 1 → x.getD i false = chainF (n + 2) x false) :
    False := by
  by_cases htop : i = 2 * (n + 1) + 1
  · have h1 := h (pat (n + 2) (fun k => k = 2 * n + 1 ∨ k = 2 * (n + 1) + 2)) (pat_len _ _)
    rw [chainF_a_true (n + 2) _ false n (by omega) (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) (fun k hk hnk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at h1
    have h2 : (pat (n + 2) (fun k => k = 2 * n + 1 ∨ k = 2 * (n + 1) + 2)).getD i false = false := by
      subst htop; (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
    rw [h2] at h1; exact absurd h1 (by simp)
  · have h1 := h (pat (n + 2) (fun k => k = i)) (pat_len _ _)
    have hv : (pat (n + 2) (fun k => k = i)).getD i false = true := by
      (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
    rw [hv] at h1
    by_cases hb : i = 2 * (n + 1) + 2
    · rw [chainF_cut (n + 2) _ false n (by omega)
        (fun k hk hnk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
        (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at h1
      exact absurd h1 (by simp)
    · rw [chainF_cut (n + 2) _ false (n + 1) (by omega)
        (fun k hk hnk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
        (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at h1
      exact absurd h1 (by simp)

theorem exists_step (f : ℕ → Bool) (m : ℕ) (h0 : f 0 = false) (hm : f m = true) :
    ∃ t < m, f t = false ∧ f (t + 1) = true := by
  induction m with
  | zero => rw [h0] at hm; exact absurd hm (by simp)
  | succ m ih =>
    by_cases hfm : f m = true
    · obtain ⟨t, ht, h1, h2⟩ := ih hfm; exact ⟨t, by omega, h1, h2⟩
    · exact ⟨m, by omega, by simpa using hfm, hm⟩

theorem no_all_bad (m : ℕ) (hm : 2 ≤ m) (C : BCirc (2 * m + 1)) (o : ℕ)
    (hG : ∀ x : List Bool, x.length = 2 * m + 1 → C.val x o = chainF m x false)
    (r : ℕ → ℕ)
    (hr : ∀ j < m, r j < C.gates.length ∧ (C.gates.getD (r j) dGate).isOr = true ∧
      ((C.gates.getD (r j) dGate).a = 2 * j + 1 ∨ (C.gates.getD (r j) dGate).b = 2 * j + 1) ∧
      ∀ k < C.gates.length, k ≠ r j →
        (C.gates.getD k dGate).a ≠ 2 * j + 1 ∧ (C.gates.getD k dGate).b ≠ 2 * j + 1) : False := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩

  have ho_lt : o < 2 * (n + 2) + 1 + C.gates.length := by
    by_contra hc
    have h1 := hG (pat (n + 2) (fun i => i % 2 = 0 ∨ i = 1)) (pat_len _ _)
    rw [chainF_a_true (n + 2) _ false 0 (by omega)
      (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
      (fun k hk _ => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at h1
    simp only [BCirc.val] at h1
    rw [getD_ge _ _ _ (by rw [BW_len, pat_len]; omega)] at h1
    exact absurd h1 (by simp)
  have ho_in : ∀ j < n + 2, o ≠ 2 * j + 1 := by
    intro j hj hoj
    apply G_not_input n o (by omega)
    intro x hx
    rw [← hG x hx, C.val_input hx (by omega)]

  let u : ℕ → ℕ := fun j => if (C.gates.getD (r j) dGate).a = 2 * j + 1
    then (C.gates.getD (r j) dGate).b else (C.gates.getD (r j) dGate).a
  have hu_lt : ∀ j < n + 2, u j < 2 * (n + 2) + 1 + r j := by
    intro j hj
    obtain ⟨hrj, -, -, -⟩ := hr j hj
    obtain ⟨hwa, hwb, -⟩ := C.wf (r j) hrj
    simp only [u]; split_ifs <;> omega
  have hu_ne : ∀ j < n + 2, u j ≠ 2 * j + 1 := by
    intro j hj
    obtain ⟨hrj, -, hread, -⟩ := hr j hj
    obtain ⟨-, -, hab⟩ := C.wf (r j) hrj
    simp only [u]; split_ifs with h
    · intro hb; exact hab (h.trans hb.symm)
    · exact h
  have hgate : ∀ j < n + 2, ∀ x : List Bool, x.length = 2 * (n + 2) + 1 →
      C.val x (2 * (n + 2) + 1 + r j) = (x.getD (2 * j + 1) false || C.val x (u j)) := by
    intro j hj x hx
    obtain ⟨hrj, hor, hread, -⟩ := hr j hj
    rw [C.val_gate hx hrj]
    simp only [evalBGate, hor, ite_true, u, BCirc.val]
    split_ifs with h
    · rw [h, BW_prefix C.gates x (2 * j + 1) (by omega)]
    · rcases hread with h' | h'
      · exact absurd h' h
      · rw [h', BW_prefix C.gates x (2 * j + 1) (by omega), Bool.or_comm]

  have hdist : ∀ j < n + 2, ∀ t < n + 2, j < t → r j ≠ r t := by
    intro j hj t ht hjt hrr
    have hdiff : ∀ k < 2 * (n + 2) + 1, ¬ (k = 2 * j + 1 ∨ k = 2 * t + 1) →
        (pat (n + 2) (fun i => (i % 2 = 0 ∧ i ≠ 2 * t + 2) ∨ i = 2 * j + 1)).getD k false =
        (pat (n + 2) (fun i => (i % 2 = 0 ∧ i ≠ 2 * t + 2) ∨ i = 2 * t + 1)).getD k false := by
      intro k hk hks; (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
    have hR : C.val (pat (n + 2) (fun i => (i % 2 = 0 ∧ i ≠ 2 * t + 2) ∨ i = 2 * j + 1))
          (2 * (n + 2) + 1 + r j) =
        C.val (pat (n + 2) (fun i => (i % 2 = 0 ∧ i ≠ 2 * t + 2) ∨ i = 2 * t + 1))
          (2 * (n + 2) + 1 + r j) := by
      have hv1 : (pat (n + 2) (fun i => (i % 2 = 0 ∧ i ≠ 2 * t + 2) ∨ i = 2 * j + 1)).getD
          (2 * j + 1) false = true := by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
      have hv2 : (pat (n + 2) (fun i => (i % 2 = 0 ∧ i ≠ 2 * t + 2) ∨ i = 2 * t + 1)).getD
          (2 * t + 1) false = true := by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
      rw [hgate j hj _ (pat_len _ _), hv1, hrr, hgate t ht _ (pat_len _ _), hv2]; rfl
    obtain ⟨hrj, -, -, hsj⟩ := hr j hj
    obtain ⟨-, -, -, hst⟩ := hr t ht
    have hall := val_agree_of_reader C (pat_len _ _) (pat_len _ _)
      (fun k => k = 2 * j + 1 ∨ k = 2 * t + 1) (r j)
      (fun k hk hkr => by
        have h1 := hsj k hk hkr
        have h2 := hst k hk (hrr ▸ hkr)
        constructor
        · rintro (h | h); exact h1.1 h; exact h2.1 h
        · rintro (h | h); exact h1.2 h; exact h2.2 h)
      hdiff hR
    have := hall o ho_lt (by rintro (h | h); exact ho_in j hj h; exact ho_in t ht h)
    rw [hG _ (pat_len _ _), hG _ (pat_len _ _),
      chainF_cut (n + 2) _ false t ht (fun k hk htk => by
        (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
        (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)),
      chainF_a_true (n + 2) _ false t ht (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
        (fun k hk htk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at this
    exact absurd this (by simp)

  have hindep : ∀ k < n + 2, ∀ x y : List Bool, x.length = 2 * (n + 2) + 1 →
      y.length = 2 * (n + 2) + 1 →
      (∀ i < 2 * (n + 2) + 1, i ≠ 2 * k + 1 → x.getD i false = y.getD i false) →
      ∀ w < 2 * (n + 2) + 1 + r k, w ≠ 2 * k + 1 → C.val x w = C.val y w := by
    intro k hk x y hx hy hxy w hw hwk
    obtain ⟨hrk, -, -, hsole⟩ := hr k hk
    exact val_indep C hx hy (2 * k + 1) (r k) hrk.le
      (fun j hj => hsole j (by omega) (by omega)) hxy w hw hwk

  have hz0 : ∀ j < n + 2, C.val (pat (n + 2) (fun i => i % 2 = 0 ∨ i < 2 * 0)) (u j) = false := by
    intro j hj
    by_contra hc
    have hc' : C.val (pat (n + 2) (fun i => i % 2 = 0 ∨ i < 2 * 0)) (u j) = true := by simpa using hc
    have hdiff : ∀ i < 2 * (n + 2) + 1, i ≠ 2 * j + 1 →
        (pat (n + 2) (fun i => i % 2 = 0 ∨ i < 2 * 0)).getD i false =
        (pat (n + 2) (fun i => i % 2 = 0 ∨ i = 2 * j + 1)).getD i false := by
      intro i hi hij; (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
    have hu_eq := hindep j hj _ _ (pat_len _ _) (pat_len _ _) hdiff (u j) (hu_lt j hj) (hu_ne j hj)
    have hR : C.val (pat (n + 2) (fun i => i % 2 = 0 ∨ i < 2 * 0)) (2 * (n + 2) + 1 + r j) =
        C.val (pat (n + 2) (fun i => i % 2 = 0 ∨ i = 2 * j + 1)) (2 * (n + 2) + 1 + r j) := by
      have hv : (pat (n + 2) (fun i => i % 2 = 0 ∨ i = 2 * j + 1)).getD (2 * j + 1) false = true := by
        (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
      rw [hgate j hj _ (pat_len _ _), hgate j hj _ (pat_len _ _), ← hu_eq, hc', hv]; simp
    obtain ⟨hrj, -, -, hsole⟩ := hr j hj
    have hall := val_agree_of_reader C (pat_len _ _) (pat_len _ _) (fun k => k = 2 * j + 1) (r j)
      (fun k hk hkr => ⟨(hsole k hk hkr).1, (hsole k hk hkr).2⟩) hdiff hR
    have := hall o ho_lt (ho_in j hj)
    rw [hG _ (pat_len _ _), hG _ (pat_len _ _),
      chainF_allA_false (n + 2) _ (fun k hk => by
        (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)),
      chainF_a_true (n + 2) _ false j hj (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
        (fun k hk hjk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at this
    exact absurd this (by simp)

  have hstep : ∀ j < n + 2, ∃ t < n + 2, r t < r j := by
    intro j hj
    have hones : C.val (pat (n + 2) (fun i => i % 2 = 0 ∨ i < 2 * (n + 2))) (u j) = true := by
      apply val_ones C (pat_len _ _) (fun k hk => by
        (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
      have := hu_lt j hj; have := (hr j hj).1; omega
    obtain ⟨t, ht, hf, htt⟩ := exists_step
      (fun t => C.val (pat (n + 2) (fun i => i % 2 = 0 ∨ i < 2 * t)) (u j)) (n + 2)
      (hz0 j hj) hones
    have hdt : ∀ i < 2 * (n + 2) + 1, i ≠ 2 * t + 1 →
        (pat (n + 2) (fun i => i % 2 = 0 ∨ i < 2 * t)).getD i false =
        (pat (n + 2) (fun i => i % 2 = 0 ∨ i < 2 * (t + 1))).getD i false := by
      intro i hi hit; (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
    refine ⟨t, ht, ?_⟩
    by_contra hle
    push_neg at hle
    have hne : u j ≠ 2 * t + 1 := by
      by_cases htj : t = j
      · subst htj; exact hu_ne t hj
      · intro hut

        obtain ⟨hrj, -, hread, -⟩ := hr j hj
        obtain ⟨-, -, -, hst⟩ := hr t ht
        by_cases hrt : r j = r t
        · rcases Nat.lt_or_gt_of_ne htj with h | h
          · exact hdist t ht j hj h hrt.symm
          · exact hdist j hj t ht h hrt
        · have := hst (r j) hrj hrt
          simp only [u] at hut
          split_ifs at hut with h
          · exact this.2 hut
          · exact this.1 hut
    have hagree := hindep t ht _ _ (pat_len _ _) (pat_len _ _) hdt (u j)
      (by have := hu_lt j hj; omega) hne
    try dsimp only at hf htt
    rw [hagree] at hf; rw [hf] at htt; exact absurd htt (by simp)

  have hmin : ∀ v, ∀ j < n + 2, r j = v → False := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro j hj hjv
      obtain ⟨t, ht, hlt⟩ := hstep j hj
      exact ih (r t) (by omega) t ht rfl
  exact hmin (r 0) 0 (by omega) rfl

def liftIn (j : ℕ) (x' : List Bool) : List Bool :=
  x'.take (2 * j + 1) ++ ([false, true] ++ x'.drop (2 * j + 1))

theorem liftIn_len (j : ℕ) (x' : List Bool) (h : 2 * j + 1 ≤ x'.length) :
    (liftIn j x').length = x'.length + 2 := by
  simp [liftIn]; omega

theorem liftIn_getD (j : ℕ) (x' : List Bool) (h : 2 * j + 1 ≤ x'.length) (i : ℕ) :
    (liftIn j x').getD i false =
      if i < 2 * j + 1 then x'.getD i false
      else if i = 2 * j + 1 then false else if i = 2 * j + 2 then true
      else x'.getD (i - 2) false := by
  have ht : (x'.take (2 * j + 1)).length = 2 * j + 1 := by simp; omega
  unfold liftIn
  by_cases h1 : i < 2 * j + 1
  · rw [getD_app_lt _ _ _ _ (by omega), if_pos h1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; simp [h1]
  · rw [getD_app_right _ _ _ _ (by omega), if_neg h1, ht]
    by_cases h2 : i = 2 * j + 1
    · subst h2; simp
    · by_cases h3 : i = 2 * j + 2
      · subst h3; simp
      · rw [if_neg h2, if_neg h3]
        have h4 : i - (2 * j + 1) = (i - (2 * j + 1) - 2) + 2 := by omega
        rw [h4]
        simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_drop]
        congr 2; omega

theorem chainF_lift (j : ℕ) (x' : List Bool) (h : 2 * j + 1 ≤ x'.length) (b : Bool) :
    ∀ k, chainF (j + 1 + k) (liftIn j x') b = chainF (j + k) x' b := by
  have hlow : ∀ k ≤ j, chainF k (liftIn j x') b = chainF k x' b := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [chainF_succ, chainF_succ, ih (by omega), liftIn_getD j x' h, liftIn_getD j x' h,
        if_pos (by omega), if_pos (by omega)]
  intro k
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, chainF_succ, hlow j le_rfl, liftIn_getD j x' h,
      liftIn_getD j x' h]
    simp
  | succ k ih =>
    rw [show j + 1 + (k + 1) = (j + 1 + k) + 1 by omega, show j + (k + 1) = (j + k) + 1 by omega,
      chainF_succ, chainF_succ, ih, liftIn_getD j x' h, liftIn_getD j x' h]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    congr 2 <;> [congr 1; congr 1] <;> omega

def envLvl (N j : ℕ) : List WVal :=
  List.ofFn (fun i : Fin N => if i.val < 2 * j + 1 then WVal.ref i.val
    else if i.val = 2 * j + 1 then WVal.c0 else if i.val = 2 * j + 2 then WVal.c1
    else WVal.ref (i.val - 2))

theorem envLvl_len (N j : ℕ) : (envLvl N j).length = N := by simp [envLvl]

theorem envLvl_getD (N j i : ℕ) (hi : i < N) :
    (envLvl N j).getD i .c0 = if i < 2 * j + 1 then WVal.ref i
      else if i = 2 * j + 1 then WVal.c0 else if i = 2 * j + 2 then WVal.c1 else WVal.ref (i - 2) := by
  rw [envLvl, getD_ofFn, dif_pos hi]

theorem envLvl_wf (N j : ℕ) (hj : 2 * j + 3 ≤ N) :
    ∀ i < N, wvalLt (N - 2) ((envLvl N j).getD i .c0) := by
  intro i hi
  rw [envLvl_getD N j i hi]
  split_ifs <;> simp [wvalLt] <;> omega

theorem envLvl_heq (N j : ℕ) (hj : 2 * j + 3 ≤ N) (x' : List Bool) (hx' : x'.length = N - 2) :
    ∀ i < N, (liftIn j x').getD i false = evalWVal ((envLvl N j).getD i .c0) x' := by
  intro i hi
  rw [envLvl_getD N j i hi, liftIn_getD j x' (by omega)]
  split_ifs <;> simp [evalWVal]

theorem simpBin_none_a (isOr : Bool) (va vb : WVal) (n : ℕ) (h : va = .c0 ∨ va = .c1) :
    (simpBin isOr va vb n).1 = none := by
  rcases h with rfl | rfl <;> cases isOr <;> cases vb <;> rfl

theorem simpBin_none_b (isOr : Bool) (va vb : WVal) (n : ℕ) (h : vb = .c0 ∨ vb = .c1) :
    (simpBin isOr va vb n).1 = none := by
  rcases h with rfl | rfl <;> cases isOr <;> cases va <;> rfl

theorem simpBin_const_both (isOr : Bool) (va vb : WVal) (n : ℕ) (ha : va = .c0 ∨ va = .c1)
    (hb : vb = .c0 ∨ vb = .c1) : (simpBin isOr va vb n).2 = .c0 ∨ (simpBin isOr va vb n).2 = .c1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases isOr <;> simp [simpBin]

theorem simpBin_and_c0_a (va vb : WVal) (n : ℕ) (h : va = .c0) : (simpBin false va vb n).2 = .c0 := by
  subst h; rfl

theorem simpBin_and_c0_b (va vb : WVal) (n : ℕ) (h : vb = .c0) : (simpBin false va vb n).2 = .c0 := by
  subst h; cases va <;> rfl

theorem simpBin_or_c1_a (va vb : WVal) (n : ℕ) (h : va = .c1) : (simpBin true va vb n).2 = .c1 := by
  subst h; rfl

theorem simpBin_or_c1_b (va vb : WVal) (n : ℕ) (h : vb = .c1) : (simpBin true va vb n).2 = .c1 := by
  subst h; cases va <;> rfl

theorem subst_env_input {N N' : ℕ} (env₀ : List WVal) (hlen0 : env₀.length = N) (gs : List BGate)
    (i : ℕ) (hi : i < N) :
    (substRun N' (fun _ => false) env₀ gs).env.getD i .c0 = env₀.getD i .c0 := by
  have htp := (substRun_take N' (fun _ => false) env₀ gs 0).1 i (by simp [substRun, hlen0, hi])
  simp only [List.take_zero, substRun_nil] at htp
  exact htp

theorem subst_gate {N N' : ℕ} (C : BCirc N) (env₀ : List WVal) (hlen0 : env₀.length = N)
    (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0)) (k : ℕ) (hk : k < C.gates.length) :
    ∃ n0 : ℕ,
      (substRun N' (fun _ => false) env₀ C.gates).env.getD (N + k) .c0 =
        (simpBin (C.gates.getD k dGate).isOr
          ((substRun N' (fun _ => false) env₀ C.gates).env.getD (C.gates.getD k dGate).a .c0)
          ((substRun N' (fun _ => false) env₀ C.gates).env.getD (C.gates.getD k dGate).b .c0) n0).2 ∧
      (substRun N' (fun _ => false) env₀ C.gates).kept.getD k true =
        (simpBin (C.gates.getD k dGate).isOr
          ((substRun N' (fun _ => false) env₀ C.gates).env.getD (C.gates.getD k dGate).a .c0)
          ((substRun N' (fun _ => false) env₀ C.gates).env.getD (C.gates.getD k dGate).b .c0) n0).1.isSome := by
  have hwf := C.wf k hk
  have hsp := (substRun_gate_spec N N' (fun _ => false) env₀ hlen0 hwf0 C.gates k hk hwf.1 hwf.2.1).2 rfl
  exact ⟨_, hsp.1, hsp.2⟩

theorem subst_drop {N N' : ℕ} (C : BCirc N) (env₀ : List WVal) (hlen0 : env₀.length = N)
    (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0)) (k : ℕ) (hk : k < C.gates.length)
    (h : ((substRun N' (fun _ => false) env₀ C.gates).env.getD (C.gates.getD k dGate).a .c0 = .c0 ∨
          (substRun N' (fun _ => false) env₀ C.gates).env.getD (C.gates.getD k dGate).a .c0 = .c1) ∨
         ((substRun N' (fun _ => false) env₀ C.gates).env.getD (C.gates.getD k dGate).b .c0 = .c0 ∨
          (substRun N' (fun _ => false) env₀ C.gates).env.getD (C.gates.getD k dGate).b .c0 = .c1)) :
    (substRun N' (fun _ => false) env₀ C.gates).kept.getD k true = false := by
  obtain ⟨n0, -, hkp⟩ := subst_gate C env₀ hlen0 hwf0 k hk
  rw [hkp]
  rcases h with h | h
  · rw [simpBin_none_a _ _ _ _ h]; rfl
  · rw [simpBin_none_b _ _ _ _ h]; rfl

theorem chainF_base_true (m : ℕ) (l : List Bool) (hb : ∀ k < m, l.getD (2 * k + 2) false = true) :
    chainF m l true = true := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chainF_succ, ih (fun k hk => hb k (by omega)), hb m (by omega)]; simp

theorem size_three {N N' : ℕ} (C : BCirc N) (env₀ : List WVal) (hlen0 : env₀.length = N)
    (hwf0 : ∀ i < N, wvalLt N' (env₀.getD i .c0)) (k1 k2 k3 : ℕ)
    (h1 : k1 < C.gates.length) (h2 : k2 < C.gates.length) (h3 : k3 < C.gates.length)
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (d1 : (substRun N' (fun _ => false) env₀ C.gates).kept.getD k1 true = false)
    (d2 : (substRun N' (fun _ => false) env₀ C.gates).kept.getD k2 true = false)
    (d3 : (substRun N' (fun _ => false) env₀ C.gates).kept.getD k3 true = false) :
    (mkSubstBCirc C (fun _ => false) env₀ hlen0 hwf0).gates.length + 3 ≤ C.gates.length := by
  have hS := mkSubstBCirc_size_le C (fun _ => false) env₀ hlen0 hwf0
    {⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩} (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> assumption)
  have hc : ({⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩} : Finset (Fin C.gates.length)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Fin.mk.injEq]; exact h23
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, not_or]; exact ⟨h12, h13⟩
  rw [hc] at hS; exact hS

theorem three_dropped (size : ℕ) (reads : ℕ → ℕ → Prop) (rg : ℕ → ℕ → Prop)
    (dropped isConst : ℕ → Prop) (ia ib : ℕ)
    (hA : ∃ A < size, reads A ia) (hB : ∃ B < size, reads B ib)
    (hdropA : ∀ k < size, reads k ia → dropped k) (hdropB : ∀ k < size, reads k ib → dropped k)
    (hboth : ∀ k < size, reads k ia → reads k ib → isConst k)
    (hcasc : ∀ c < size, isConst c → ∃ d < size, c < d ∧ rg d c ∧ dropped d)
    (hcasc2 : ∀ c < size, ∀ d < size, isConst c → rg d c → (reads d ia ∨ reads d ib) → isConst d)
    (hsole : ¬ ∃ A < size, ∀ k < size, (reads k ia ∨ reads k ib) → k = A)
    (hgood : ∀ A < size, ∀ B < size, A ≠ B → (∀ k < size, reads k ia → k = A) →
      (∀ k < size, reads k ib → k = B) → reads A ia → reads B ib → isConst A ∨ isConst B) :
    ∃ k1 k2 k3, k1 < size ∧ k2 < size ∧ k3 < size ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 ∧
      dropped k1 ∧ dropped k2 ∧ dropped k3 := by
  obtain ⟨A, hA, hrA⟩ := hA
  obtain ⟨B, hB, hrB⟩ := hB
  have hdrop : ∀ k < size, (reads k ia ∨ reads k ib) → dropped k := by
    intro k hk h; rcases h with h | h; exact hdropA k hk h; exact hdropB k hk h

  have hpair : ∀ c < size, ∀ c' < size, c ≠ c' → (reads c ia ∨ reads c ib) →
      (reads c' ia ∨ reads c' ib) → isConst c →
      ∃ k1 k2 k3, k1 < size ∧ k2 < size ∧ k3 < size ∧ k1 ≠ k2 ∧ k1 ≠ k3 ∧ k2 ≠ k3 ∧
        dropped k1 ∧ dropped k2 ∧ dropped k3 := by
    intro c hc c' hc' hcc' hrc hrc' hkc
    obtain ⟨d, hd, hcd, hrgd, hdd⟩ := hcasc c hc hkc
    by_cases hdc' : d = c'
    · subst hdc'
      have hkd := hcasc2 c hc d hd hkc hrgd hrc'
      obtain ⟨d2, hd2, hdd2, -, hdd2'⟩ := hcasc d hd hkd
      exact ⟨c, d, d2, hc, hd, hd2, by omega, by omega, by omega, hdrop c hc hrc, hdd, hdd2'⟩
    · exact ⟨c, c', d, hc, hc', hd, hcc', by omega, Ne.symm hdc', hdrop c hc hrc,
        hdrop c' hc' hrc', hdd⟩
  by_cases h3 : ∃ E < size, (reads E ia ∨ reads E ib) ∧ E ≠ A ∧ E ≠ B
  · obtain ⟨E, hE, hrE, hEA, hEB⟩ := h3
    by_cases hAB : A = B
    · subst hAB
      exact hpair A hA E hE (Ne.symm hEA) (Or.inl hrA) hrE (hboth A hA hrA hrB)
    · exact ⟨A, B, E, hA, hB, hE, hAB, Ne.symm hEA, Ne.symm hEB, hdrop A hA (Or.inl hrA),
        hdrop B hB (Or.inr hrB), hdrop E hE hrE⟩
  · push_neg at h3
    by_cases hAB : A = B
    · subst hAB
      exact absurd ⟨A, hA, fun k hk hr => by
        by_contra hne; exact hne (h3 k hk hr hne)⟩ hsole
    · by_cases hAb : reads A ib
      · exact hpair A hA B hB hAB (Or.inl hrA) (Or.inr hrB) (hboth A hA hrA hAb)
      by_cases hBa : reads B ia
      · exact hpair B hB A hA (Ne.symm hAB) (Or.inr hrB) (Or.inl hrA) (hboth B hB hBa hrB)
      have hsa : ∀ k < size, reads k ia → k = A := by
        intro k hk hr
        by_contra hne
        have h := h3 k hk (Or.inl hr) hne
        subst h; exact hBa hr
      have hsb : ∀ k < size, reads k ib → k = B := by
        intro k hk hr
        by_cases hka : k = A
        · subst hka; exact absurd hr hAb
        · exact h3 k hk (Or.inr hr) hka
      rcases hgood A hA B hB hAB hsa hsb hrA hrB with hc | hc
      · exact hpair A hA B hB hAB (Or.inl hrA) (Or.inr hrB) hc
      · exact hpair B hB A hA (Ne.symm hAB) (Or.inr hrB) (Or.inl hrA) hc

def readsW {N : ℕ} (C : BCirc N) (k i : ℕ) : Prop :=
  (C.gates.getD k dGate).a = i ∨ (C.gates.getD k dGate).b = i

theorem gate_val_inputs {N : ℕ} (C : BCirc N) {x : List Bool} (hx : x.length = N) (k : ℕ)
    (hk : k < C.gates.length) (i1 i2 : ℕ) (hi1 : i1 < N) (hi2 : i2 < N)
    (hab : ((C.gates.getD k dGate).a = i1 ∧ (C.gates.getD k dGate).b = i2) ∨
      ((C.gates.getD k dGate).a = i2 ∧ (C.gates.getD k dGate).b = i1)) :
    C.val x (N + k) = if (C.gates.getD k dGate).isOr then (x.getD i1 false || x.getD i2 false)
      else (x.getD i1 false && x.getD i2 false) := by
  rw [C.val_gate hx hk]
  simp only [evalBGate]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb, BW_prefix C.gates x i1 (by omega), BW_prefix C.gates x i2 (by omega)]
  · rw [ha, hb, BW_prefix C.gates x i2 (by omega), BW_prefix C.gates x i1 (by omega)]
    cases (C.gates.getD k dGate).isOr <;> simp [Bool.or_comm, Bool.and_comm]

theorem good_step (n : ℕ) (C : BCirc (2 * (n + 2) + 1)) (o : ℕ)
    (hF : ∀ x : List Bool, x.length = 2 * (n + 2) + 1 → C.eval x = chainF (n + 2) x (x.getD 0 false))
    (hG : ∀ x : List Bool, x.length = 2 * (n + 2) + 1 → C.val x o = chainF (n + 2) x false)
    (hlive : ∀ k < C.gates.length,
      (∃ k' < C.gates.length, readsW C k' (2 * (n + 2) + 1 + k)) ∨
      C.out = .ref (2 * (n + 2) + 1 + k) ∨ o = 2 * (n + 2) + 1 + k)
    (j : ℕ) (hj : j < n + 2)
    (hgood : ∀ A < C.gates.length, ∀ B < C.gates.length, A ≠ B →
      (∀ k < C.gates.length, readsW C k (2 * j + 1) → k = A) →
      (∀ k < C.gates.length, readsW C k (2 * j + 2) → k = B) →
      readsW C A (2 * j + 1) → readsW C B (2 * j + 2) →
      (C.gates.getD A dGate).isOr = false ∨ (C.gates.getD B dGate).isOr = true) :
    ∃ (C' : BCirc (2 * (n + 1) + 1)) (o' : ℕ), C'.gates.length + 3 ≤ C.gates.length ∧
      (∀ x', x'.length = 2 * (n + 1) + 1 → C'.eval x' = chainF (n + 1) x' (x'.getD 0 false)) ∧
      (∀ x', x'.length = 2 * (n + 1) + 1 → C'.val x' o' = chainF (n + 1) x' false) := by
  have hN3 : 2 * j + 3 ≤ 2 * (n + 2) + 1 := by omega
  have hwf0 : ∀ i < 2 * (n + 2) + 1,
      wvalLt (2 * (n + 1) + 1) ((envLvl (2 * (n + 2) + 1) j).getD i .c0) := by
    intro i hi; rw [envLvl_getD _ j i hi]; split_ifs <;> simp [wvalLt] <;> omega
  have hlen0 : (envLvl (2 * (n + 2) + 1) j).length = 2 * (n + 2) + 1 := envLvl_len _ j

  have hheq : ∀ x' : List Bool, x'.length = 2 * (n + 1) + 1 →
      ∀ i < 2 * (n + 2) + 1, (liftIn j x').getD i false =
        evalWVal ((envLvl (2 * (n + 2) + 1) j).getD i .c0) x' :=
    fun x' hx' => envLvl_heq _ j hN3 x' (by omega)
  have hlift_len : ∀ x' : List Bool, x'.length = 2 * (n + 1) + 1 →
      (liftIn j x').length = 2 * (n + 2) + 1 :=
    fun x' hx' => by rw [liftIn_len j x' (by omega)]; omega
  have hval : ∀ x' : List Bool, x'.length = 2 * (n + 1) + 1 →
      ∀ w < 2 * (n + 2) + 1 + C.gates.length,
      C.val (liftIn j x') w = evalWVal ((substRun (2 * (n + 1) + 1) (fun _ => false)
        (envLvl (2 * (n + 2) + 1) j) C.gates).env.getD w .c0)
        (BW (substRun (2 * (n + 1) + 1) (fun _ => false) (envLvl (2 * (n + 2) + 1) j) C.gates).acc x') := by
    intro x' hx' w hw
    exact (substRun_eval _ _ (fun _ => false) _ hlen0 hwf0 C.gates
      (fun k hk => ⟨(C.wf k hk).1, (C.wf k hk).2.1⟩) (liftIn j x') x' (hlift_len x' hx') hx').2
      (hheq x' hx') (fun _ _ h => absurd h (by simp)) w hw
  have hchain : ∀ x' : List Bool, x'.length = 2 * (n + 1) + 1 → ∀ b,
      chainF (n + 2) (liftIn j x') b = chainF (n + 1) x' b := by
    intro x' hx' b
    have := chainF_lift j x' (by omega) b (n + 1 - j)
    rwa [show j + 1 + (n + 1 - j) = n + 2 by omega, show j + (n + 1 - j) = n + 1 by omega] at this
  have hlift0 : ∀ x' : List Bool, x'.length = 2 * (n + 1) + 1 →
      (liftIn j x').getD 0 false = x'.getD 0 false := by
    intro x' hx'; rw [liftIn_getD j x' (by omega), if_pos (by omega)]
  set st := substRun (2 * (n + 1) + 1) (fun _ => false) (envLvl (2 * (n + 2) + 1) j) C.gates with hst

  have ho_lt : o < 2 * (n + 2) + 1 + C.gates.length := by
    by_contra hc
    have h1 := hG (pat (n + 2) (fun i => i % 2 = 0 ∨ i = 1)) (pat_len _ _)
    rw [chainF_a_true (n + 2) _ false 0 (by omega) (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) (fun k hk _ => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at h1
    simp only [BCirc.val] at h1
    rw [getD_ge _ _ _ (by rw [BW_len, pat_len]; omega)] at h1
    exact absurd h1 (by simp)
  have ho_in : ∀ i < 2 * (n + 2) + 1, o ≠ i := by
    intro i hi hoi
    apply G_not_input n i hi
    intro x hx
    rw [← hG x hx, hoi, C.val_input hx hi]
  have hGo : ∀ x' : List Bool, x'.length = 2 * (n + 1) + 1 →
      evalWVal (st.env.getD o .c0) (BW st.acc x') = chainF (n + 1) x' false := by
    intro x' hx'; rw [← hval x' hx' o ho_lt, hG _ (hlift_len x' hx'), hchain x' hx']
  have hGon : chainF (n + 1) (pat (n + 1) (fun i => i % 2 = 0 ∨ i = 1)) false = true :=
    chainF_a_true (n + 1) _ false 0 (by omega) (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) (fun k hk _ => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
  have hGoff : chainF (n + 1) (pat (n + 1) (fun _ => False)) false = false :=
    chainF_allA_false (n + 1) _ (fun k hk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
  obtain ⟨o', ho'⟩ : ∃ o', st.env.getD o .c0 = .ref o' := by
    cases hv : st.env.getD o .c0 with
    | c0 =>
      exfalso; have := hGo _ (pat_len (n + 1) (fun i => i % 2 = 0 ∨ i = 1))
      rw [hv, hGon] at this; simp [evalWVal] at this
    | c1 =>
      exfalso; have := hGo _ (pat_len (n + 1) (fun _ => False))
      rw [hv, hGoff] at this; simp [evalWVal] at this
    | ref w => exact ⟨w, rfl⟩

  let C' := mkSubstBCirc C (fun _ => false) (envLvl (2 * (n + 2) + 1) j) hlen0 hwf0
  have heval' : ∀ x' : List Bool, x'.length = 2 * (n + 1) + 1 →
      C'.eval x' = chainF (n + 1) x' (x'.getD 0 false) := by
    intro x' hx'
    rw [mkSubstBCirc_eval_eq C (fun _ => false) _ hlen0 hwf0 (liftIn j x') x' (hlift_len x' hx') hx'
      (hheq x' hx') (fun _ _ h => absurd h (by simp)), hF _ (hlift_len x' hx'), hlift0 x' hx',
      hchain x' hx']
  have hval' : ∀ x' : List Bool, x'.length = 2 * (n + 1) + 1 →
      C'.val x' o' = chainF (n + 1) x' false := by
    intro x' hx'
    have := hGo x' hx'
    rw [ho'] at this
    simpa [evalWVal, BCirc.val, C', mkSubstBCirc_gates] using this
  have hFon : chainF (n + 1) (pat (n + 1) (fun i => i % 2 = 0 ∨ i = 1))
      ((pat (n + 1) (fun i => i % 2 = 0 ∨ i = 1)).getD 0 false) = true :=
    chainF_a_true (n + 1) _ _ 0 (by omega) (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) (fun k hk _ => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
  have hFoff : chainF (n + 1) (pat (n + 1) (fun _ => False))
      ((pat (n + 1) (fun _ => False)).getD 0 false) = false := by
    have h0 : (pat (n + 1) (fun _ => False)).getD 0 false = false := by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
    rw [h0]; exact hGoff
  have hout_nc : ∀ c < C.gates.length, C.out = .ref (2 * (n + 2) + 1 + c) →
      ¬ (st.env.getD (2 * (n + 2) + 1 + c) .c0 = .c0 ∨
         st.env.getD (2 * (n + 2) + 1 + c) .c0 = .c1) := by
    intro c hc hout hconst
    have hC'out : C'.out = st.env.getD (2 * (n + 2) + 1 + c) .c0 := by
      simp only [C', mkSubstBCirc_out, hout, hst]
    rcases hconst with h | h
    · have := heval' _ (pat_len (n + 1) (fun i => i % 2 = 0 ∨ i = 1))
      rw [hFon] at this; simp only [BCirc.eval, hC'out, h, evalWVal] at this
      exact absurd this (by simp)
    · have := heval' _ (pat_len (n + 1) (fun _ => False))
      rw [hFoff] at this; simp only [BCirc.eval, hC'out, h, evalWVal] at this
      exact absurd this (by simp)

  have hEnvA : st.env.getD (2 * j + 1) .c0 = .c0 := by
    rw [hst, subst_env_input _ hlen0 _ _ (by omega), envLvl_getD _ j _ (by omega)]; simp
  have hEnvB : st.env.getD (2 * j + 2) .c0 = .c1 := by
    rw [hst, subst_env_input _ hlen0 _ _ (by omega), envLvl_getD _ j _ (by omega)]; simp

  have hdropA : ∀ k < C.gates.length, readsW C k (2 * j + 1) → st.kept.getD k true = false := by
    intro k hk hr
    apply subst_drop C _ hlen0 hwf0 k hk
    rcases hr with h | h
    · left; rw [h, hEnvA]; left; rfl
    · right; rw [h, hEnvA]; left; rfl
  have hdropB : ∀ k < C.gates.length, readsW C k (2 * j + 2) → st.kept.getD k true = false := by
    intro k hk hr
    apply subst_drop C _ hlen0 hwf0 k hk
    rcases hr with h | h
    · left; rw [h, hEnvB]; right; rfl
    · right; rw [h, hEnvB]; right; rfl
  have hboth : ∀ k < C.gates.length, readsW C k (2 * j + 1) → readsW C k (2 * j + 2) →
      (st.env.getD (2 * (n + 2) + 1 + k) .c0 = .c0 ∨ st.env.getD (2 * (n + 2) + 1 + k) .c0 = .c1) := by
    intro k hk h1 h2
    obtain ⟨n0, hE, -⟩ := subst_gate C _ hlen0 hwf0 k hk
    rw [hE]
    obtain ⟨-, -, hab⟩ := C.wf k hk
    apply simpBin_const_both
    · rcases h1 with h | h
      · rw [h, hEnvA]; left; rfl
      · rcases h2 with h' | h'
        · rw [h', hEnvB]; right; rfl
        · exact absurd (h.symm.trans h') (by omega)
    · rcases h2 with h' | h'
      · rcases h1 with h | h
        · exact absurd (h.symm.trans h') (by omega)
        · rw [h, hEnvA]; left; rfl
      · rw [h', hEnvB]; right; rfl
  have hcasc : ∀ c < C.gates.length,
      (st.env.getD (2 * (n + 2) + 1 + c) .c0 = .c0 ∨ st.env.getD (2 * (n + 2) + 1 + c) .c0 = .c1) →
      ∃ d < C.gates.length, c < d ∧ readsW C d (2 * (n + 2) + 1 + c) ∧ st.kept.getD d true = false := by
    intro c hc hconst
    rcases hlive c hc with ⟨d, hd, hrd⟩ | hout | ho
    · refine ⟨d, hd, ?_, hrd, ?_⟩
      · obtain ⟨hwa, hwb, -⟩ := C.wf d hd
        rcases hrd with h | h <;> omega
      · apply subst_drop C _ hlen0 hwf0 d hd
        rcases hrd with h | h
        · left; rw [h]; exact hconst
        · right; rw [h]; exact hconst
    · exact absurd hconst (hout_nc c hc hout)
    · exfalso; rw [← ho, ho'] at hconst; rcases hconst with h | h <;> cases h
  have hcasc2 : ∀ c < C.gates.length, ∀ d < C.gates.length,
      (st.env.getD (2 * (n + 2) + 1 + c) .c0 = .c0 ∨ st.env.getD (2 * (n + 2) + 1 + c) .c0 = .c1) →
      readsW C d (2 * (n + 2) + 1 + c) → (readsW C d (2 * j + 1) ∨ readsW C d (2 * j + 2)) →
      (st.env.getD (2 * (n + 2) + 1 + d) .c0 = .c0 ∨ st.env.getD (2 * (n + 2) + 1 + d) .c0 = .c1) := by
    intro c hc d hd hkc hrg hr
    obtain ⟨n0, hE, -⟩ := subst_gate C _ hlen0 hwf0 d hd
    rw [hE]
    obtain ⟨-, -, hab⟩ := C.wf d hd
    have hcA : ∀ w, w = 2 * j + 1 ∨ w = 2 * j + 2 → (st.env.getD w .c0 = .c0 ∨ st.env.getD w .c0 = .c1) := by
      rintro w (rfl | rfl)
      · rw [hEnvA]; left; rfl
      · rw [hEnvB]; right; rfl
    rcases hrg with hg | hg
    · apply simpBin_const_both
      · rw [hg]; exact hkc
      · rcases hr with (h | h) | (h | h)
        · exact absurd (hg.symm.trans h) (by omega)
        · rw [h]; exact hcA _ (Or.inl rfl)
        · exact absurd (hg.symm.trans h) (by omega)
        · rw [h]; exact hcA _ (Or.inr rfl)
    · apply simpBin_const_both
      · rcases hr with (h | h) | (h | h)
        · rw [h]; exact hcA _ (Or.inl rfl)
        · exact absurd (hg.symm.trans h) (by omega)
        · rw [h]; exact hcA _ (Or.inr rfl)
        · exact absurd (hg.symm.trans h) (by omega)
      · rw [hg]; exact hkc

  have hGX : chainF (n + 2) (pat (n + 2) (fun i => (i % 2 = 0 ∧ 2 * j + 2 < i) ∨ i = 2 * j + 1)) false = true :=
    chainF_a_true (n + 2) _ false j hj (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) (fun k hk hjk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
  have hGY : chainF (n + 2) (pat (n + 2) (fun i => i % 2 = 0 ∧ 2 * j + 2 < i)) false = false :=
    chainF_allA_false (n + 2) _ (fun k hk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
  have hGY2 : chainF (n + 2) (pat (n + 2) (fun i => (i % 2 = 0 ∧ 2 * j + 2 < i) ∨ i = 2 * j + 2)) false = false :=
    chainF_allA_false (n + 2) _ (fun k hk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
  have hA : ∃ A < C.gates.length, readsW C A (2 * j + 1) := by
    by_contra hno
    push_neg at hno
    have hall := val_indep C (pat_len (n + 2) (fun i => (i % 2 = 0 ∧ 2 * j + 2 < i) ∨ i = 2 * j + 1))
      (pat_len (n + 2) (fun i => i % 2 = 0 ∧ 2 * j + 2 < i)) (2 * j + 1) C.gates.length le_rfl
      (fun k hk => by
        have := hno k hk; simp only [readsW, not_or] at this; exact this)
      (fun i hi hne => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) o ho_lt (ho_in _ (by omega))
    rw [hG _ (pat_len _ _), hG _ (pat_len _ _), hGX, hGY] at hall
    exact absurd hall (by simp)
  have hB : ∃ B < C.gates.length, readsW C B (2 * j + 2) := by
    by_contra hno
    push_neg at hno
    have hall := val_indep C (pat_len (n + 2) (fun i => i % 2 = 0))
      (pat_len (n + 2) (fun i => i % 2 = 0 ∧ i ≠ 2 * j + 2)) (2 * j + 2) C.gates.length le_rfl
      (fun k hk => by
        have := hno k hk; simp only [readsW, not_or] at this; exact this)
      (fun i hi hne => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
    have hFX := hF (pat (n + 2) (fun i => i % 2 = 0)) (pat_len _ _)
    have hFY := hF (pat (n + 2) (fun i => i % 2 = 0 ∧ i ≠ 2 * j + 2)) (pat_len _ _)
    have hx0 : (pat (n + 2) (fun i => i % 2 = 0)).getD 0 false = true := by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
    rw [hx0, chainF_base_true (n + 2) _ (fun k hk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at hFX
    rw [chainF_cut (n + 2) _ _ j hj (fun k hk hjk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at hFY
    simp only [BCirc.eval] at hFX hFY
    cases hout : C.out with
    | c0 => rw [hout] at hFX; exact absurd hFX (by simp [evalWVal])
    | c1 => rw [hout] at hFY; exact absurd hFY (by simp [evalWVal])
    | ref w =>
      rw [hout] at hFX hFY
      have hw : w < 2 * (n + 2) + 1 + C.gates.length := by
        have := C.out_wf; rw [hout] at this; exact this
      by_cases hwb : w = 2 * j + 2
      · subst hwb
        have hZ := hF (pat (n + 2) (fun i => i = 2 * j + 2)) (pat_len _ _)
        simp only [BCirc.eval, hout, evalWVal] at hZ
        rw [BW_prefix _ _ _ (by rw [pat_len]; omega)] at hZ
        have hz1 : (pat (n + 2) (fun i => i = 2 * j + 2)).getD (2 * j + 2) false = true := by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
        have hz0 : (pat (n + 2) (fun i => i = 2 * j + 2)).getD 0 false = false := by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
        rw [hz1, hz0, chainF_allA_false (n + 2) _ (fun k hk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))] at hZ
        exact absurd hZ (by simp)
      · have := hall w hw hwb
        simp only [evalWVal, BCirc.val] at hFX hFY this
        rw [this] at hFX; rw [hFX] at hFY; exact absurd hFY (by simp)
  have hsole : ¬ ∃ A < C.gates.length, ∀ k < C.gates.length,
      (readsW C k (2 * j + 1) ∨ readsW C k (2 * j + 2)) → k = A := by
    rintro ⟨A, hAl, hAs⟩
    obtain ⟨A1, hA1, hrA1⟩ := hA
    obtain ⟨B1, hB1, hrB1⟩ := hB
    have e1 := hAs A1 hA1 (Or.inl hrA1)
    have e2 := hAs B1 hB1 (Or.inr hrB1)
    rw [e1] at hrA1; rw [e2] at hrB1
    obtain ⟨-, -, hab⟩ := C.wf A hAl
    have hio : ((C.gates.getD A dGate).a = 2 * j + 1 ∧ (C.gates.getD A dGate).b = 2 * j + 2) ∨
        ((C.gates.getD A dGate).a = 2 * j + 2 ∧ (C.gates.getD A dGate).b = 2 * j + 1) := by
      rcases hrA1 with h | h <;> rcases hrB1 with h' | h'
      · exact absurd (h.symm.trans h') (by omega)
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h', h⟩
      · exact absurd (h.symm.trans h') (by omega)
    have hsoleS : ∀ k < C.gates.length, k ≠ A →
        ¬ (fun i => i = 2 * j + 1 ∨ i = 2 * j + 2) (C.gates.getD k dGate).a ∧
        ¬ (fun i => i = 2 * j + 1 ∨ i = 2 * j + 2) (C.gates.getD k dGate).b := by
      intro k hk hkA
      constructor
      · rintro (h | h)
        · exact hkA (hAs k hk (Or.inl (Or.inl h)))
        · exact hkA (hAs k hk (Or.inr (Or.inl h)))
      · rintro (h | h)
        · exact hkA (hAs k hk (Or.inl (Or.inr h)))
        · exact hkA (hAs k hk (Or.inr (Or.inr h)))
    cases hor : (C.gates.getD A dGate).isOr
    ·
      have hR : C.val (pat (n + 2) (fun i => (i % 2 = 0 ∧ 2 * j + 2 < i) ∨ i = 2 * j + 1))
            (2 * (n + 2) + 1 + A) =
          C.val (pat (n + 2) (fun i => i % 2 = 0 ∧ 2 * j + 2 < i)) (2 * (n + 2) + 1 + A) := by
        rw [gate_val_inputs C (pat_len _ _) A hAl _ _ (by omega) (by omega) hio,
          gate_val_inputs C (pat_len _ _) A hAl _ _ (by omega) (by omega) hio, hor]
        have h1 : (pat (n + 2) (fun i => (i % 2 = 0 ∧ 2 * j + 2 < i) ∨ i = 2 * j + 1)).getD
          (2 * j + 2) false = false := by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
        have h2 : (pat (n + 2) (fun i => i % 2 = 0 ∧ 2 * j + 2 < i)).getD (2 * j + 2) false = false := by
          (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
        rw [h1, h2]; simp
      have hall := val_agree_of_reader C (pat_len _ _) (pat_len _ _)
        (fun i => i = 2 * j + 1 ∨ i = 2 * j + 2) A hsoleS (fun i hi hne => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) hR
      have := hall o ho_lt (by rintro (h | h); exact ho_in _ (by omega) h; exact ho_in _ (by omega) h)
      rw [hG _ (pat_len _ _), hG _ (pat_len _ _), hGX, hGY] at this
      exact absurd this (by simp)
    ·
      have hR : C.val (pat (n + 2) (fun i => (i % 2 = 0 ∧ 2 * j + 2 < i) ∨ i = 2 * j + 1))
            (2 * (n + 2) + 1 + A) =
          C.val (pat (n + 2) (fun i => (i % 2 = 0 ∧ 2 * j + 2 < i) ∨ i = 2 * j + 2))
            (2 * (n + 2) + 1 + A) := by
        rw [gate_val_inputs C (pat_len _ _) A hAl _ _ (by omega) (by omega) hio,
          gate_val_inputs C (pat_len _ _) A hAl _ _ (by omega) (by omega) hio, hor]
        have h1 : (pat (n + 2) (fun i => (i % 2 = 0 ∧ 2 * j + 2 < i) ∨ i = 2 * j + 1)).getD
          (2 * j + 1) false = true := by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
        have h2 : (pat (n + 2) (fun i => (i % 2 = 0 ∧ 2 * j + 2 < i) ∨ i = 2 * j + 2)).getD
          (2 * j + 2) false = true := by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)
        rw [h1, h2]; simp
      have hall := val_agree_of_reader C (pat_len _ _) (pat_len _ _)
        (fun i => i = 2 * j + 1 ∨ i = 2 * j + 2) A hsoleS (fun i hi hne => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) hR
      have := hall o ho_lt (by rintro (h | h); exact ho_in _ (by omega) h; exact ho_in _ (by omega) h)
      rw [hG _ (pat_len _ _), hG _ (pat_len _ _), hGX, hGY2] at this
      exact absurd this (by simp)
  have hgood' : ∀ A < C.gates.length, ∀ B < C.gates.length, A ≠ B →
      (∀ k < C.gates.length, readsW C k (2 * j + 1) → k = A) →
      (∀ k < C.gates.length, readsW C k (2 * j + 2) → k = B) →
      readsW C A (2 * j + 1) → readsW C B (2 * j + 2) →
      (st.env.getD (2 * (n + 2) + 1 + A) .c0 = .c0 ∨ st.env.getD (2 * (n + 2) + 1 + A) .c0 = .c1) ∨
      (st.env.getD (2 * (n + 2) + 1 + B) .c0 = .c0 ∨ st.env.getD (2 * (n + 2) + 1 + B) .c0 = .c1) := by
    intro A hAl B hBl hAB hsa hsb hrA hrB
    rcases hgood A hAl B hBl hAB hsa hsb hrA hrB with hand | hor
    · left; left
      obtain ⟨n0, hE, -⟩ := subst_gate C _ hlen0 hwf0 A hAl
      rw [hE, hand]
      rcases hrA with h | h
      · exact simpBin_and_c0_a _ _ _ (by rw [h, hEnvA])
      · exact simpBin_and_c0_b _ _ _ (by rw [h, hEnvA])
    · right; right
      obtain ⟨n0, hE, -⟩ := subst_gate C _ hlen0 hwf0 B hBl
      rw [hE, hor]
      rcases hrB with h | h
      · exact simpBin_or_c1_a _ _ _ (by rw [h, hEnvB])
      · exact simpBin_or_c1_b _ _ _ (by rw [h, hEnvB])
  obtain ⟨k1, k2, k3, h1, h2, h3, h12, h13, h23, d1, d2, d3⟩ := three_dropped C.gates.length
    (readsW C) (fun d c => readsW C d (2 * (n + 2) + 1 + c))
    (fun k => st.kept.getD k true = false)
    (fun k => st.env.getD (2 * (n + 2) + 1 + k) .c0 = .c0 ∨ st.env.getD (2 * (n + 2) + 1 + k) .c0 = .c1)
    (2 * j + 1) (2 * j + 2) hA hB hdropA hdropB hboth hcasc hcasc2 hsole hgood'
  exact ⟨C', o', size_three C _ hlen0 hwf0 k1 k2 k3 h1 h2 h3 h12 h13 h23 d1 d2 d3, heval', hval'⟩

theorem forceZeroAt_wire {N : ℕ} (C : BCirc N) {j0 : ℕ} (hj0 : j0 < C.gates.length)
    (hdead : ∀ k < C.gates.length, j0 < k →
      (C.gates.getD k dGate).a ≠ N + j0 ∧ (C.gates.getD k dGate).b ≠ N + j0)
    {x : List Bool} (hx : x.length = N) :
    ∀ w < N + C.gates.length, w ≠ N + j0 →
      evalWVal ((substRun N (fun j => decide (j = j0)) (initEnv N) C.gates).env.getD w .c0)
        (BW (forceZeroAt C j0).gates x) = C.val x w := by
  show ∀ w < N + C.gates.length, w ≠ N + j0 →
    evalWVal ((substRun N (fun j => decide (j = j0)) (initEnv N) C.gates).env.getD w .c0)
      (BW (substRun N (fun j => decide (j = j0)) (initEnv N) C.gates).acc x) = C.val x w
  let fz := fun j => decide (j = j0)
  let st := substRun N fz (initEnv N) C.gates
  have hwf0 : ∀ i < N, wvalLt N ((initEnv N).getD i .c0) := fun i hi => by
    rw [initEnv_getD]; simp [hi, wvalLt]
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hne
    by_cases hlt : w < N
    · have htp := (substRun_take N fz (initEnv N) C.gates 0).1 w
        (by simp [substRun, initEnv_len, hlt])
      simp only [List.take_zero, substRun_nil] at htp
      change evalWVal ((substRun N fz (initEnv N) C.gates).env.getD w .c0) _ = _
      rw [htp, initEnv_getD]; simp only [hlt, ↓reduceIte, evalWVal, BCirc.val]
      rw [BW_prefix _ _ _ (by omega), BW_prefix _ _ _ (by omega)]
    · have hj : w - N < C.gates.length := by omega
      have hw_eq : w = N + (w - N) := by omega
      have hne_j : w - N ≠ j0 := by omega
      rw [hw_eq]
      have hwf := C.wf (w - N) hj
      have hsp := (substRun_gate_spec N N fz (initEnv N) (initEnv_len N) hwf0 C.gates
        (w - N) hj hwf.1 hwf.2.1).2 (by simp [fz, hne_j])
      have hlenj : (C.gates.take (w - N)).length = w - N := List.length_take_of_le (Nat.le_of_lt hj)
      have hbasj := substRun_basic N N fz (initEnv N) (initEnv_len N) hwf0 (C.gates.take (w - N))
      have hsp_tk : C.gates.take (w - N + 1) = C.gates.take (w - N) ++ [C.gates.getD (w - N) dGate] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      obtain ⟨tail1, htail1⟩ := substRun_acc_prefix N fz (initEnv N)
        (C.gates.take (w - N + 1)) (C.gates.drop (w - N + 1))
      rw [List.take_append_drop] at htail1
      obtain ⟨tail0, htail0⟩ := substRun_acc_prefix N fz (initEnv N)
        (C.gates.take (w - N)) (C.gates.drop (w - N))
      rw [List.take_append_drop] at htail0
      have ha_t := (substRun_take N fz (initEnv N) C.gates (w - N)).1 (C.gates.getD (w - N) dGate).a
        (by rw [hbasj.2.1, hlenj]; exact hwf.1)
      have hb_t := (substRun_take N fz (initEnv N) C.gates (w - N)).1 (C.gates.getD (w - N) dGate).b
        (by rw [hbasj.2.1, hlenj]; exact hwf.2.1)
      have hst1_eq : (substRun N fz (initEnv N) (C.gates.take (w - N + 1))).acc =
          match (simpBin (C.gates.getD (w - N) dGate).isOr
            (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
            (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
            (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1 with
          | none => (substRun N fz (initEnv N) (C.gates.take (w - N))).acc
          | some g' => (substRun N fz (initEnv N) (C.gates.take (w - N))).acc ++ [g'] := by
        rw [hsp_tk, substRun_snoc]
        dsimp only [substOne]
        rw [hbasj.1, hlenj]
        simp only [fz, decide_eq_true_eq, hne_j, ↓reduceIte]
        rw [← ha_t, ← hb_t]
        cases (simpBin (C.gates.getD (w - N) dGate).isOr
          (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
          (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
          (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1 <;> rfl
      have hga_ne : (C.gates.getD (w - N) dGate).a ≠ N + j0 := by
        by_cases hgt : j0 < w - N
        · exact (hdead (w - N) hj hgt).1
        · omega
      have hgb_ne : (C.gates.getD (w - N) dGate).b ≠ N + j0 := by
        by_cases hgt : j0 < w - N
        · exact (hdead (w - N) hj hgt).2
        · omega
      have hval_a := ih (C.gates.getD (w - N) dGate).a (by omega) (by omega) hga_ne
      have hval_b := ih (C.gates.getD (w - N) dGate).b (by omega) (by omega) hgb_ne
      have ha_lt_j : wvalLt (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)
          (st.env.getD (C.gates.getD (w - N) dGate).a .c0) := by
        change wvalLt _ ((substRun N fz (initEnv N) C.gates).env.getD _ .c0)
        rw [ha_t]; exact hbasj.2.2.2.2 _ (by rw [hbasj.2.1, hlenj]; exact hwf.1)
      have hb_lt_j : wvalLt (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)
          (st.env.getD (C.gates.getD (w - N) dGate).b .c0) := by
        change wvalLt _ ((substRun N fz (initEnv N) C.gates).env.getD _ .c0)
        rw [hb_t]; exact hbasj.2.2.2.2 _ (by rw [hbasj.2.1, hlenj]; exact hwf.2.1)
      have hEval_r := simpBin_eval (C.gates.getD (w - N) dGate).isOr
        (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
        (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
        (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x)
      dsimp only at hEval_r
      rw [BW_len, hx] at hEval_r
      have hpref_j : ∀ (v : WVal)
          (hv : wvalLt (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length) v),
          evalWVal v (BW st.acc x) =
          evalWVal v (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x) := by
        intro v hv
        cases v with
        | c0 => rfl
        | c1 => rfl
        | ref u =>
          simp only [evalWVal, show st.acc = _ ++ tail0 from htail0, BW_append]
          exact BW_prefix _ _ _ (by rw [BW_len, hx]; exact hv)
      have hpref_j1 : ∀ (v : WVal)
          (hv : wvalLt (N + (substRun N fz (initEnv N) (C.gates.take (w - N + 1))).acc.length) v),
          evalWVal v (BW st.acc x) =
          evalWVal v (BW (substRun N fz (initEnv N) (C.gates.take (w - N + 1))).acc x) := by
        intro v hv
        cases v with
        | c0 => rfl
        | c1 => rfl
        | ref u =>
          simp only [evalWVal, show st.acc = _ ++ tail1 from htail1, BW_append]
          exact BW_prefix _ _ _ (by rw [BW_len, hx]; exact hv)
      have hwf_r := simpBin_wf (C.gates.getD (w - N) dGate).isOr
        (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
        (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
        (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length) ha_lt_j hb_lt_j
      dsimp only at hwf_r
      change evalWVal ((substRun N fz (initEnv N) C.gates).env.getD (N + (w - N)) .c0) (BW st.acc x) = _
      rw [hsp.1, hpref_j1 _ (by
        rw [hst1_eq]
        cases hr1 : (simpBin (C.gates.getD (w - N) dGate).isOr
          (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
          (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
          (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1 with
        | none => rw [hr1] at hwf_r; exact hwf_r
        | some g' => rw [hr1] at hwf_r; rw [hwf_r.2.2.2]; simp [wvalLt])]
      rw [hst1_eq]
      have hEval_r' : evalWVal (simpBin (C.gates.getD (w - N) dGate).isOr
          (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
          (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
          (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).2
          (BW (match (simpBin (C.gates.getD (w - N) dGate).isOr
              (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
              (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
              (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1 with
            | none => (substRun N fz (initEnv N) (C.gates.take (w - N))).acc
            | some g' => (substRun N fz (initEnv N) (C.gates.take (w - N))).acc ++ [g']) x) =
          if (C.gates.getD (w - N) dGate).isOr then
            (evalWVal (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
              (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x) ||
             evalWVal (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
              (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x))
          else
            (evalWVal (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
              (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x) &&
             evalWVal (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
              (BW (substRun N fz (initEnv N) (C.gates.take (w - N))).acc x)) := by
        cases hr1 : (simpBin (C.gates.getD (w - N) dGate).isOr
          (st.env.getD (C.gates.getD (w - N) dGate).a .c0)
          (st.env.getD (C.gates.getD (w - N) dGate).b .c0)
          (N + (substRun N fz (initEnv N) (C.gates.take (w - N))).acc.length)).1
        <;> (rw [hr1] at hEval_r; simpa [BW_snoc] using hEval_r)
      rw [hEval_r', ← hpref_j _ ha_lt_j, ← hpref_j _ hb_lt_j, hval_a, hval_b, C.val_gate hx hj]
      rfl

theorem normCircuit_exists2 (N : ℕ) (C : Circuit) (hM : Monotone2 C) (o : ℕ)
    (ho : o < N + C.gates.length) :
    ∃ B : BCirc N, B.gates.length ≤ C.size ∧
      (∀ x : List Bool, x.length = N → B.eval x = C.eval x) ∧
      ∃ v : WVal, wvalLt (N + B.gates.length) v ∧
        ∀ x : List Bool, x.length = N → evalWVal v (BW B.gates x) = (C.wires x).getD o false := by
  obtain ⟨hlen1, hlen2, hwf, hewf, heval⟩ := normRun_inv N C.gates hM
  set st := normRun N C.gates
  have hout_wf : wvalLt (N + st.1.length) (st.2.getD C.output .c0) := by
    by_cases ho' : C.output < st.2.length
    · exact hewf C.output ho'
    · rw [getD_ge _ _ _ (by omega)]; trivial
  refine ⟨⟨st.1, st.2.getD C.output .c0, hwf, hout_wf⟩, hlen1, fun x hx => ?_, st.2.getD o .c0,
    hewf o (by rw [hlen2]; exact ho), fun x hx => (heval x hx o ho).symm⟩
  simp only [BCirc.eval, Circuit.eval, Circuit.wires]
  change evalWVal (st.2.getD C.output .c0) (BW st.1 x) = (CW C.gates x).getD C.output false
  by_cases ho' : C.output < N + C.gates.length
  · exact (heval x hx C.output ho').symm
  · rw [getD_ge st.2 .c0 C.output (by omega),
      getD_ge (CW C.gates x) false C.output (by rw [CW_len, hx]; omega)]
    rfl

theorem base_case (C : BCirc 3)
    (hF : ∀ x : List Bool, x.length = 3 → C.eval x = chainF 1 x (x.getD 0 false)) :
    2 ≤ C.gates.length := by

  have hout_ne : ∀ i < 3, C.out ≠ .ref i := by
    intro i hi hout
    have key : ∀ x : List Bool, x.length = 3 → C.eval x = x.getD i false := by
      intro x hx
      simp only [BCirc.eval, hout, evalWVal]
      exact BW_prefix _ _ _ (by omega)
    interval_cases i
    · have h := (key [true, false, false] rfl).symm.trans (hF _ rfl); revert h; decide
    · have h := (key [true, false, true] rfl).symm.trans (hF _ rfl); revert h; decide
    · have h := (key [false, false, true] rfl).symm.trans (hF _ rfl); revert h; decide

  have hread : ∀ i < 3, ∃ k < C.gates.length, readsW C k i := by
    intro i hi
    by_contra hno
    push_neg at hno
    have hnr : ∀ k < C.gates.length, (C.gates.getD k dGate).a ≠ i ∧ (C.gates.getD k dGate).b ≠ i := by
      intro k hk; have := hno k hk; simp only [readsW, not_or] at this; exact this

    obtain ⟨x, y, hx, hy, hxy, hFxy⟩ : ∃ x y : List Bool, x.length = 3 ∧ y.length = 3 ∧
        (∀ k < 3, k ≠ i → x.getD k false = y.getD k false) ∧
        chainF 1 x (x.getD 0 false) ≠ chainF 1 y (y.getD 0 false) := by
      interval_cases i
      · exact ⟨[true, false, true], [false, false, true], rfl, rfl, by decide, by decide⟩
      · exact ⟨[false, true, false], [false, false, false], rfl, rfl, by decide, by decide⟩
      · exact ⟨[true, false, true], [true, false, false], rfl, rfl, by decide, by decide⟩
    have hall := val_indep C hx hy i C.gates.length le_rfl hnr hxy
    apply hFxy
    rw [← hF x hx, ← hF y hy]
    simp only [BCirc.eval]
    cases hout : C.out with
    | c0 => rfl
    | c1 => rfl
    | ref w =>
      have hw : w < 3 + C.gates.length := by have := C.out_wf; rw [hout] at this; exact this
      have hwi : w ≠ i := fun h => hout_ne i hi (by rw [hout, h])
      exact hall w hw hwi
  by_contra hlt
  push_neg at hlt
  obtain ⟨k0, hk0, h0⟩ := hread 0 (by omega)
  obtain ⟨k1, hk1, h1⟩ := hread 1 (by omega)
  obtain ⟨k2, hk2, h2⟩ := hread 2 (by omega)
  have e0 : k0 = 0 := by omega
  have e1 : k1 = 0 := by omega
  have e2 : k2 = 0 := by omega
  subst e0; subst e1; subst e2
  simp only [readsW] at h0 h1 h2
  omega

theorem ofFn_getD_eq (N : ℕ) (x : List Bool) (hx : x.length = N) :
    List.ofFn (fun i : Fin N => x.getD i.val false) = x := by
  apply List.ext_getElem
  · simp [hx]
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

theorem chainF_set0 (m : ℕ) (l : List Bool) (b : Bool) : chainF m (l.set 0 false) b = chainF m l b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chainF_succ, chainF_succ, ih]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : (0 : ℕ) ≠ 2 * m + 1),
      List.getElem?_set_ne (by omega : (0 : ℕ) ≠ 2 * m + 2)]

theorem getD_set0 (l : List Bool) : (l.set 0 false).getD 0 false = false := by
  cases l <;> simp

theorem main_bc : ∀ n : ℕ, ∀ (C : BCirc (2 * (n + 1) + 1)) (o : ℕ),
    (∀ x : List Bool, x.length = 2 * (n + 1) + 1 → C.eval x = chainF (n + 1) x (x.getD 0 false)) →
    (∀ x : List Bool, x.length = 2 * (n + 1) + 1 → C.val x o = chainF (n + 1) x false) →
    3 * (n + 1) - 1 ≤ C.gates.length := by
  intro n
  induction n with
  | zero =>
    intro C o hF hG
    exact base_case C hF
  | succ n ih =>
    suffices h : ∀ s, ∀ (C : BCirc (2 * (n + 2) + 1)) (o : ℕ), C.gates.length = s →
        (∀ x : List Bool, x.length = 2 * (n + 2) + 1 → C.eval x = chainF (n + 2) x (x.getD 0 false)) →
        (∀ x : List Bool, x.length = 2 * (n + 2) + 1 → C.val x o = chainF (n + 2) x false) →
        3 * (n + 2) - 1 ≤ s by
      intro C o hF hG; exact h _ C o rfl hF hG
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ihs =>
      intro C o hs hF hG
      have hGon : chainF (n + 2) (pat (n + 2) (fun i => i % 2 = 0 ∨ i = 1)) false = true :=
        chainF_a_true (n + 2) _ false 0 (by omega) (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) (fun k hk _ => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
      have hGoff : chainF (n + 2) (pat (n + 2) (fun _ => False)) false = false :=
        chainF_allA_false (n + 2) _ (fun k hk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
      have ho_lt : o < 2 * (n + 2) + 1 + C.gates.length := by
        by_contra hc
        have h1 := hG (pat (n + 2) (fun i => i % 2 = 0 ∨ i = 1)) (pat_len _ _)
        rw [hGon] at h1
        simp only [BCirc.val] at h1
        rw [getD_ge _ _ _ (by rw [BW_len, pat_len]; omega)] at h1
        exact absurd h1 (by simp)
      by_cases hdead : ∃ j0 < C.gates.length,
          (∀ k < C.gates.length, ¬ readsW C k (2 * (n + 2) + 1 + j0)) ∧
          C.out ≠ .ref (2 * (n + 2) + 1 + j0) ∧ o ≠ 2 * (n + 2) + 1 + j0
      · obtain ⟨j0, hj0, hnr, hout, hoj⟩ := hdead
        have hdead' : ∀ k < C.gates.length, j0 < k →
            (C.gates.getD k dGate).a ≠ 2 * (n + 2) + 1 + j0 ∧
            (C.gates.getD k dGate).b ≠ 2 * (n + 2) + 1 + j0 := by
          intro k hk _; have := hnr k hk; simp only [readsW, not_or] at this; exact this
        have hsz := forceZeroAt_size C hj0
        have hvG : ∀ x : List Bool, x.length = 2 * (n + 2) + 1 →
            evalWVal ((substRun (2 * (n + 2) + 1) (fun j => decide (j = j0))
              (initEnv (2 * (n + 2) + 1)) C.gates).env.getD o .c0)
              (BW (forceZeroAt C j0).gates x) = chainF (n + 2) x false := by
          intro x hx; rw [forceZeroAt_wire C hj0 hdead' hx o ho_lt hoj, hG x hx]
        obtain ⟨o0, ho0⟩ : ∃ o0, (substRun (2 * (n + 2) + 1) (fun j => decide (j = j0))
            (initEnv (2 * (n + 2) + 1)) C.gates).env.getD o .c0 = .ref o0 := by
          cases hc : (substRun (2 * (n + 2) + 1) (fun j => decide (j = j0))
              (initEnv (2 * (n + 2) + 1)) C.gates).env.getD o .c0 with
          | c0 =>
            exfalso; have := hvG _ (pat_len (n + 2) (fun i => i % 2 = 0 ∨ i = 1))
            rw [hc, hGon] at this; simp [evalWVal] at this
          | c1 =>
            exfalso; have := hvG _ (pat_len (n + 2) (fun _ => False))
            rw [hc, hGoff] at this; simp [evalWVal] at this
          | ref w => exact ⟨w, rfl⟩
        have := ihs (forceZeroAt C j0).gates.length (by omega) (forceZeroAt C j0) o0 rfl
          (fun x hx => by rw [forceZeroAt_eq_of_dead C hj0 hout hdead' hx, hF x hx])
          (fun x hx => by
            have := hvG x hx; rw [ho0] at this; simpa [evalWVal, BCirc.val] using this)
        omega
      · have hlive : ∀ k < C.gates.length,
            (∃ k' < C.gates.length, readsW C k' (2 * (n + 2) + 1 + k)) ∨
            C.out = .ref (2 * (n + 2) + 1 + k) ∨ o = 2 * (n + 2) + 1 + k := by
          intro k hk
          by_contra hc
          simp only [not_or, not_exists, not_and] at hc
          exact hdead ⟨k, hk, fun k' hk' => hc.1 k' hk', hc.2.1, hc.2.2⟩
        have hgoodj : ∃ j < n + 2, ∀ A < C.gates.length, ∀ B < C.gates.length, A ≠ B →
            (∀ k < C.gates.length, readsW C k (2 * j + 1) → k = A) →
            (∀ k < C.gates.length, readsW C k (2 * j + 2) → k = B) →
            readsW C A (2 * j + 1) → readsW C B (2 * j + 2) →
            (C.gates.getD A dGate).isOr = false ∨ (C.gates.getD B dGate).isOr = true := by
          by_contra hnone
          have hbad : ∀ j < n + 2, ∃ r < C.gates.length, (C.gates.getD r dGate).isOr = true ∧
              ((C.gates.getD r dGate).a = 2 * j + 1 ∨ (C.gates.getD r dGate).b = 2 * j + 1) ∧
              ∀ k < C.gates.length, k ≠ r →
                (C.gates.getD k dGate).a ≠ 2 * j + 1 ∧ (C.gates.getD k dGate).b ≠ 2 * j + 1 := by
            intro j hj
            by_contra hnr
            apply hnone
            refine ⟨j, hj, fun A hA B hB hAB hsa hsb hrA hrB => ?_⟩
            by_contra hor
            apply hnr
            refine ⟨A, hA, ?_, hrA, ?_⟩
            · revert hor
              cases (C.gates.getD A dGate).isOr <;> simp
            · intro k hk hkA
              have : ¬ readsW C k (2 * j + 1) := fun hr => hkA (hsa k hk hr)
              simp only [readsW, not_or] at this; exact this
          choose! r hr using hbad
          exact no_all_bad (n + 2) (by omega) C o hG r hr
        obtain ⟨j, hj, hgood⟩ := hgoodj
        obtain ⟨C', o', hsz, hF', hG'⟩ := good_step n C o hF hG hlive j hj hgood
        have := ih C' o' hF' hG'
        omega

theorem final : (∀ m : ℕ, 1 ≤ m → let F : List Bool → Bool := fun l => (List.range m).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (2 * m + 1) → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) → o < 2 * m + 1 + C.size → (∀ x : Fin (2 * m + 1) → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) → 3 * m - 1 ≤ C.size) := by
  intro m hm F C o hM hF ho hG
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨B, hBsize, hBeval, v, -, hv⟩ := normCircuit_exists2 (2 * (n + 1) + 1) C hM o ho
  have hFl : ∀ x : List Bool, x.length = 2 * (n + 1) + 1 →
      C.eval x = chainF (n + 1) x (x.getD 0 false) := by
    intro x hx
    have := hF (fun i => x.getD i.val false)
    rw [ofFn_getD_eq _ x hx] at this
    exact this
  have hGl : ∀ x : List Bool, x.length = 2 * (n + 1) + 1 →
      (C.wires x).getD o false = chainF (n + 1) x false := by
    intro x hx
    have := hG (fun i => x.getD i.val false)
    rw [ofFn_getD_eq _ x hx] at this
    rw [this]
    show chainF (n + 1) (x.set 0 false) ((x.set 0 false).getD 0 false) = _
    rw [getD_set0, chainF_set0]
  have hvG : ∀ x : List Bool, x.length = 2 * (n + 1) + 1 →
      evalWVal v (BW B.gates x) = chainF (n + 1) x false := fun x hx => by rw [hv x hx, hGl x hx]
  have hGon : chainF (n + 1) (pat (n + 1) (fun i => i % 2 = 0 ∨ i = 1)) false = true :=
    chainF_a_true (n + 1) _ false 0 (by omega) (by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega)) (fun k hk _ => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
  have hGoff : chainF (n + 1) (pat (n + 1) (fun _ => False)) false = false :=
    chainF_allA_false (n + 1) _ (fun k hk => by (simp only [pat_getD, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide, true_or, or_true, true_and, and_true, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, false_and, not_and, not_or] <;> omega))
  obtain ⟨o', ho'⟩ : ∃ o', v = .ref o' := by
    cases hc : v with
    | c0 =>
      exfalso; have := hvG _ (pat_len (n + 1) (fun i => i % 2 = 0 ∨ i = 1))
      rw [hc, hGon] at this; simp [evalWVal] at this
    | c1 =>
      exfalso; have := hvG _ (pat_len (n + 1) (fun _ => False))
      rw [hc, hGoff] at this; simp [evalWVal] at this
    | ref w => exact ⟨w, rfl⟩
  have hmain := main_bc n B o' (fun x hx => by rw [hBeval x hx, hFl x hx])
    (fun x hx => by have := hvG x hx; rw [ho'] at this; simpa [evalWVal, BCirc.val] using this)
  have : C.size = C.gates.length := rfl
  omega

end PEqualNP.Outside.L_meta_98338_aux

theorem PEqualNP.Outside.L_meta_98338 : (∀ m : ℕ, 1 ≤ m → let F : List Bool → Bool := fun l => (List.range m).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (2 * m + 1) → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) → o < 2 * m + 1 + C.size → (∀ x : Fin (2 * m + 1) → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) → 3 * m - 1 ≤ C.size) :=
  PEqualNP.Outside.L_meta_98338_aux.final
