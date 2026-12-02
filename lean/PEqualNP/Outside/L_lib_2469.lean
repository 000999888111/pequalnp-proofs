import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.TopForm
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_lib_2469_aux
open PEqualNP.CircuitLowerBounds

def stepF (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma fold_len (gs : List Gate) (w0 : List Bool) :
    (gs.foldl stepF w0).length = w0.length + gs.length := by
  induction gs generalizing w0 with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, stepF]; omega

lemma fold_lt (gs : List Gate) (w0 : List Bool) (i : ℕ) (hi : i < w0.length) :
    (gs.foldl stepF w0).getD i false = w0.getD i false := by
  induction gs generalizing w0 with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp [stepF]; omega)]
    simp [stepF, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma fold_ge (gs : List Gate) (w0 : List Bool) (i : ℕ) (hi : w0.length + gs.length ≤ i) :
    (gs.foldl stepF w0).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [fold_len]; omega)]; rfl

lemma fold_gate (gs : List Gate) (w0 : List Bool) (j : ℕ) (hj : j < gs.length)
    (hin : ∀ i ∈ (gs[j]).inputs, i < w0.length + j) :
    (gs.foldl stepF w0).getD (w0.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (gs.foldl stepF w0).getD i false) := by
  induction gs generalizing w0 j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hin ⊢
      rw [List.foldl_cons, fold_lt _ _ _ (by simp [stepF])]
      have e1 : (stepF w0 g).getD (w0.length + 0) false =
          g.op.eval (g.inputs.map fun i => w0.getD i false) := by
        simp [stepF, List.getD_eq_getElem?_getD]
      rw [e1]; congr 1
      apply List.map_congr_left
      intro i hi
      rw [fold_lt _ _ _ (by simp [stepF]; have := hin i hi; omega)]
      have := hin i hi
      simp [stepF, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < w0.length by omega)]
    | succ j =>
      simp only [List.getElem_cons_succ] at hin ⊢
      rw [List.foldl_cons]
      have hl : (stepF w0 g).length = w0.length + 1 := by simp [stepF]
      have := ih (stepF w0 g) j (by simpa using hj) (by intro i hi; have := hin i hi; omega)
      rw [hl] at this
      rw [show w0.length + (j+1) = w0.length + 1 + j by omega, this]

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl stepF x := rfl

inductive Fm (n : ℕ) where
  | var (i : Fin n)
  | cst (b : Bool)
  | and (p q : Fm n)
  | or (p q : Fm n)

namespace Fm
variable {n : ℕ}

def ev (z : Fin n → Bool) : Fm n → Bool
  | var i => z i
  | cst b => b
  | and p q => ev z p && ev z q
  | or p q => ev z p || ev z q

def vc (i : Fin n) : Fm n → ℕ
  | var j => if j = i then 1 else 0
  | cst _ => 0
  | and p q => vc i p + vc i q
  | or p q => vc i p + vc i q

def NC : Fm n → Prop
  | var _ => True
  | cst _ => False
  | and p q => NC p ∧ NC q
  | or p q => NC p ∧ NC q

lemma ev_mono (z z' : Fin n → Bool) : ∀ f : Fm n, (∀ i, vc i f ≠ 0 → z i = true → z' i = true) →
    ev z f = true → ev z' f = true
  | var j, h, e => h j (by simp [vc]) e
  | cst b, _, e => e
  | and p q, h, e => by
      simp only [ev, Bool.and_eq_true] at e ⊢
      exact ⟨ev_mono z z' p (fun i hi => h i (by simp [vc]; omega)) e.1,
        ev_mono z z' q (fun i hi => h i (by simp [vc]; omega)) e.2⟩
  | or p q, h, e => by
      simp only [ev, Bool.or_eq_true] at e ⊢
      rcases e with e | e
      · exact Or.inl (ev_mono z z' p (fun i hi => h i (by simp [vc]; omega)) e)
      · exact Or.inr (ev_mono z z' q (fun i hi => h i (by simp [vc]; omega)) e)

def mkAnd (p q : Fm n) : Fm n :=
  match p with
  | cst b => if b then q else cst false
  | p => match q with
    | cst b => if b then p else cst false
    | q => and p q

def mkOr (p q : Fm n) : Fm n :=
  match p with
  | cst b => if b then cst true else q
  | p => match q with
    | cst b => if b then cst true else p
    | q => or p q

lemma mkAnd_ev (z : Fin n → Bool) (p q : Fm n) : ev z (mkAnd p q) = (ev z p && ev z q) := by
  unfold mkAnd; split
  · rename_i b; cases b <;> simp [ev]
  · split
    · split <;> simp_all [ev]
    · rfl

lemma mkOr_ev (z : Fin n → Bool) (p q : Fm n) : ev z (mkOr p q) = (ev z p || ev z q) := by
  unfold mkOr; split
  · rename_i b; cases b <;> simp [ev]
  · split
    · split <;> simp_all [ev]
    · rfl

lemma mkAnd_vc (i : Fin n) (p q : Fm n) : vc i (mkAnd p q) ≤ vc i p + vc i q := by
  unfold mkAnd; split
  · rename_i b; cases b <;> simp [vc]
  · split
    · split <;> simp_all [vc]
    · simp [vc]

lemma mkOr_vc (i : Fin n) (p q : Fm n) : vc i (mkOr p q) ≤ vc i p + vc i q := by
  unfold mkOr; split
  · rename_i b; cases b <;> simp [vc]
  · split
    · split <;> simp_all [vc]
    · simp [vc]

def Good (f : Fm n) : Prop := (∃ b, f = cst b) ∨ NC f

lemma mkAnd_good (p q : Fm n) (hp : Good p) (hq : Good q) : Good (mkAnd p q) := by
  unfold mkAnd; split
  · split
    · exact hq
    · exact Or.inl ⟨false, rfl⟩
  · split
    · split
      · exact hp
      · exact Or.inl ⟨false, rfl⟩
    · rename_i h1 _ h2
      right; refine ⟨?_, ?_⟩
      · rcases hp with ⟨b, rfl⟩ | hp
        · exact absurd rfl (h1 b)
        · exact hp
      · rcases hq with ⟨b, rfl⟩ | hq
        · exact absurd rfl (h2 b)
        · exact hq

lemma mkOr_good (p q : Fm n) (hp : Good p) (hq : Good q) : Good (mkOr p q) := by
  unfold mkOr; split
  · split
    · exact Or.inl ⟨true, rfl⟩
    · exact hq
  · split
    · split
      · exact Or.inl ⟨true, rfl⟩
      · exact hp
    · rename_i h1 _ h2
      right; refine ⟨?_, ?_⟩
      · rcases hp with ⟨b, rfl⟩ | hp
        · exact absurd rfl (h1 b)
        · exact hp
      · rcases hq with ⟨b, rfl⟩ | hq
        · exact absurd rfl (h2 b)
        · exact hq

def sm : Fm n → Fm n
  | var i => var i
  | cst b => cst b
  | and p q => mkAnd (sm p) (sm q)
  | or p q => mkOr (sm p) (sm q)

lemma sm_ev (z : Fin n → Bool) : ∀ f : Fm n, ev z (sm f) = ev z f
  | var i => rfl
  | cst b => rfl
  | and p q => by simp [sm, mkAnd_ev, sm_ev z p, sm_ev z q, ev]
  | or p q => by simp [sm, mkOr_ev, sm_ev z p, sm_ev z q, ev]

lemma sm_vc (i : Fin n) : ∀ f : Fm n, vc i (sm f) ≤ vc i f
  | var j => le_refl _
  | cst b => le_refl _
  | and p q => by
      have := mkAnd_vc i (sm p) (sm q); have := sm_vc i p; have := sm_vc i q
      simp only [sm, vc]; omega
  | or p q => by
      have := mkOr_vc i (sm p) (sm q); have := sm_vc i p; have := sm_vc i q
      simp only [sm, vc]; omega

lemma sm_good : ∀ f : Fm n, Good (sm f)
  | var i => Or.inr trivial
  | cst b => Or.inl ⟨b, rfl⟩
  | and p q => mkAnd_good _ _ (sm_good p) (sm_good q)
  | or p q => mkOr_good _ _ (sm_good p) (sm_good q)

end Fm

def comp {n : ℕ} : Fm n → ℕ → List Gate × ℕ
  | Fm.var i, _ => ([], i.val)
  | Fm.cst _, _ => ([], 0)
  | Fm.and p q, b =>
      ((comp p b).1 ++ (comp q (b + (comp p b).1.length)).1 ++
        [⟨GateOp.and, [(comp p b).2, (comp q (b + (comp p b).1.length)).2]⟩],
       b + (comp p b).1.length + (comp q (b + (comp p b).1.length)).1.length)
  | Fm.or p q, b =>
      ((comp p b).1 ++ (comp q (b + (comp p b).1.length)).1 ++
        [⟨GateOp.or, [(comp p b).2, (comp q (b + (comp p b).1.length)).2]⟩],
       b + (comp p b).1.length + (comp q (b + (comp p b).1.length)).1.length)

def RB (b : ℕ) (gs : List Gate) : Prop := ∀ k (h : k < gs.length), ∀ i ∈ (gs[k]).inputs, i < b + k

lemma RB_append (b : ℕ) (g1 g2 : List Gate) (h1 : RB b g1) (h2 : RB (b + g1.length) g2) :
    RB b (g1 ++ g2) := by
  intro k hk i hi
  rw [List.getElem_append] at hi
  split at hi
  · exact h1 k _ i hi
  · have := h2 (k - g1.length) _ i hi; omega

variable {n : ℕ}

lemma comp_ops : ∀ (f : Fm n) (b : ℕ), ∀ g ∈ (comp f b).1,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2
  | .var i, b => by simp [comp]
  | .cst _, b => by simp [comp]
  | .and p q, b => by
      intro g hg
      simp only [comp, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | rfl
      · exact comp_ops p b g hg
      · exact comp_ops q _ g hg
      · simp
  | .or p q, b => by
      intro g hg
      simp only [comp, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | rfl
      · exact comp_ops p b g hg
      · exact comp_ops q _ g hg
      · simp

lemma comp_rb : ∀ (f : Fm n) (b : ℕ), n ≤ b → 0 < b →
    RB b (comp f b).1 ∧ (comp f b).2 < b + (comp f b).1.length
  | .var i, b, hb, _ => by simp [comp, RB]; omega
  | .cst _, b, hb, hb0 => by simp [comp, RB]; omega
  | .and p q, b, hb, hb0 => by
      obtain ⟨h1, o1⟩ := comp_rb p b hb hb0
      obtain ⟨h2, o2⟩ := comp_rb q (b + (comp p b).1.length) (by omega) (by omega)
      refine ⟨?_, by simp [comp]; omega⟩
      simp only [comp]
      refine RB_append _ _ _ (RB_append _ _ _ h1 h2) ?_
      intro k hk i hi
      simp at hk; subst hk
      simp at hi
      rcases hi with rfl | rfl <;> simp only [List.length_append] at * <;> omega
  | .or p q, b, hb, hb0 => by
      obtain ⟨h1, o1⟩ := comp_rb p b hb hb0
      obtain ⟨h2, o2⟩ := comp_rb q (b + (comp p b).1.length) (by omega) (by omega)
      refine ⟨?_, by simp [comp]; omega⟩
      simp only [comp]
      refine RB_append _ _ _ (RB_append _ _ _ h1 h2) ?_
      intro k hk i hi
      simp at hk; subst hk
      simp at hi
      rcases hi with rfl | rfl <;> simp only [List.length_append] at * <;> omega

lemma stepF_last (W : List Bool) (g : Gate) :
    (stepF W g).getD W.length false = g.op.eval (g.inputs.map fun i => W.getD i false) := by
  simp [stepF, List.getD_eq_getElem?_getD]

lemma comp_ev (z : Fin n → Bool) : ∀ (f : Fm n) (b : ℕ) (W0 : List Bool), f.NC → W0.length = b → n ≤ b →
    0 < b → (∀ i : Fin n, W0.getD i false = z i) →
    ((comp f b).1.foldl stepF W0).getD (comp f b).2 false = f.ev z
  | .var i, b, W0, _, hl, hb, _, hz => by simpa [comp, Fm.ev] using hz i
  | .cst _, b, W0, hf, _, _, _, _ => by simp [Fm.NC] at hf
  | .and p q, b, W0, hf, hl, hb, hb0, hz => by
      have e1 := comp_ev z p b W0 hf.1 hl hb hb0 hz
      have l1 : ((comp p b).1.foldl stepF W0).length = b + (comp p b).1.length := by
        rw [fold_len, hl]
      have z1 : ∀ i : Fin n, ((comp p b).1.foldl stepF W0).getD i false = z i := by
        intro i; rw [fold_lt _ _ _ (by omega), hz]
      have e2 := comp_ev z q _ _ hf.2 l1 (by omega) (by omega) z1
      have o1 := (comp_rb p b hb hb0).2
      have l2 := fold_len (comp q (b + (comp p b).1.length)).1 ((comp p b).1.foldl stepF W0)
      have v1 := fold_lt (comp q (b + (comp p b).1.length)).1 ((comp p b).1.foldl stepF W0)
        (comp p b).2 (by omega)
      rw [e1] at v1
      simp only [comp, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [l1] at l2
      generalize (comp q (b + (comp p b).1.length)).1.foldl stepF
        ((comp p b).1.foldl stepF W0) = W2 at *
      rw [← l2, stepF_last]
      simp only [GateOp.eval, List.map_cons, List.map_nil, v1, e2, Fm.ev]; simp
  | .or p q, b, W0, hf, hl, hb, hb0, hz => by
      have e1 := comp_ev z p b W0 hf.1 hl hb hb0 hz
      have l1 : ((comp p b).1.foldl stepF W0).length = b + (comp p b).1.length := by
        rw [fold_len, hl]
      have z1 : ∀ i : Fin n, ((comp p b).1.foldl stepF W0).getD i false = z i := by
        intro i; rw [fold_lt _ _ _ (by omega), hz]
      have e2 := comp_ev z q _ _ hf.2 l1 (by omega) (by omega) z1
      have o1 := (comp_rb p b hb hb0).2
      have l2 := fold_len (comp q (b + (comp p b).1.length)).1 ((comp p b).1.foldl stepF W0)
      have v1 := fold_lt (comp q (b + (comp p b).1.length)).1 ((comp p b).1.foldl stepF W0)
        (comp p b).2 (by omega)
      rw [e1] at v1
      simp only [comp, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [l1] at l2
      generalize (comp q (b + (comp p b).1.length)).1.foldl stepF
        ((comp p b).1.foldl stepF W0) = W2 at *
      rw [← l2, stepF_last]
      simp only [GateOp.eval, List.map_cons, List.map_nil, v1, e2, Fm.ev]; simp

lemma comp_cnt : ∀ (f : Fm n) (b : ℕ), f.NC → n ≤ b → 0 < b → ∀ w : ℕ,
    ((comp f b).1.flatMap (fun g => g.inputs) ++ [(comp f b).2]).count w =
      (if h : w < n then f.vc ⟨w, h⟩ else if b ≤ w ∧ w < b + (comp f b).1.length then 1 else 0)
  | .var i, b, _, hb, _, w => by
      simp only [comp, List.flatMap_nil, List.nil_append, List.count_singleton, Fm.vc]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  | .cst _, b, hf, _, _, _ => by simp [Fm.NC] at hf
  | .and p q, b, hf, hb, hb0, w => by
      have h1 := comp_cnt p b hf.1 hb hb0 w
      have h2 := comp_cnt q (b + (comp p b).1.length) hf.2 (by omega) (by omega) w
      simp only [comp, List.flatMap_append, List.count_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.count_cons, List.count_nil, List.length_append, List.length_singleton,
        Fm.vc] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> simp_all <;> omega
  | .or p q, b, hf, hb, hb0, w => by
      have h1 := comp_cnt p b hf.1 hb hb0 w
      have h2 := comp_cnt q (b + (comp p b).1.length) hf.2 (by omega) (by omega) w
      simp only [comp, List.flatMap_append, List.count_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.count_cons, List.count_nil, List.length_append, List.length_singleton,
        Fm.vc] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> simp_all <;> omega

section crown
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

def opd (C : Circuit) (j k : ℕ) : ℕ := (gateAt C j).inputs.getD k 0

def mk (op : GateOp) (p q : Fm n) : Fm n := match op with
  | GateOp.and => Fm.and p q
  | _ => Fm.or p q

def opv (op : GateOp) (p q : Bool) : Bool := match op with
  | GateOp.and => p && q
  | _ => p || q

lemma mk_ev (z : Fin n → Bool) (op : GateOp) (p q : Fm n) :
    (mk op p q).ev z = opv op (p.ev z) (q.ev z) := by
  cases op <;> rfl

lemma mk_vc (i : Fin n) (op : GateOp) (p q : Fm n) : (mk op p q).vc i = p.vc i + q.vc i := by
  cases op <;> rfl

def inLeaf (n : ℕ) (B : Finset (Fin n)) (w : ℕ) : Fm n :=
  if h : w < n then (if (⟨w, h⟩ : Fin n) ∈ B then Fm.var ⟨w, h⟩ else Fm.cst false)
  else if h' : w - n < n then
    (if (⟨w - n, h'⟩ : Fin n) ∈ B then Fm.var ⟨w - n, h'⟩ else Fm.cst false)
  else Fm.cst false

def tr (n : ℕ) (C : Circuit) (B : Finset (Fin n)) (cut : ℕ → Option Bool) (w : ℕ) : Fm n :=
  if w < n + n then inLeaf n B w else
  match cut (w - (n + n)) with
  | some b => Fm.cst b
  | none => mk (gateAt C (w - (n + n))).op
      (if h : opd C (w - (n + n)) 0 < w then tr n C B cut (opd C (w - (n + n)) 0) else Fm.cst false)
      (if h : opd C (w - (n + n)) 1 < w then tr n C B cut (opd C (w - (n + n)) 1) else Fm.cst false)
termination_by w

def ex (n : ℕ) (C : Circuit) (B : Finset (Fin n)) (cut : ℕ → Option Bool) (w : ℕ) : Fm n :=
  mk (gateAt C (w - (n + n))).op
      (if opd C (w - (n + n)) 0 < w then tr n C B cut (opd C (w - (n + n)) 0) else Fm.cst false)
      (if opd C (w - (n + n)) 1 < w then tr n C B cut (opd C (w - (n + n)) 1) else Fm.cst false)

lemma tr_eq (C : Circuit) (B : Finset (Fin n)) (cut : ℕ → Option Bool) (w : ℕ) :
    tr n C B cut w = if w < n + n then inLeaf n B w else
      match cut (w - (n + n)) with
      | some b => Fm.cst b
      | none => ex n C B cut w := by
  rw [tr]; simp only [ex, dite_eq_ite]

lemma inputs_two (l : List ℕ) (h : l.length = 2) : l = [l.getD 0 0, l.getD 1 0] := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h; rfl

lemma gateAt_mem (C : Circuit) (j : ℕ) (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  unfold gateAt; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

lemma opd_lt (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (j k : ℕ) (hj : j < C.gates.length)
    (hk : k < 2) : opd C j k < n + n + j := by
  have h2 := hC.2.2 _ (gateAt_mem C j hj)
  apply hC.2.1 j hj
  unfold opd
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

lemma wval (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (x : List Bool)
    (hx : x.length = n + n) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (n + n + j) false =
      opv (gateAt C j).op ((C.wires x).getD (opd C j 0) false) ((C.wires x).getD (opd C j 1) false) := by
  have hg : gateAt C j = C.gates[j] := by unfold gateAt; rw [List.getD_eq_getElem _ _ hj]
  have h2 := hC.2.2 _ (gateAt_mem C j hj)
  have hin : ∀ i ∈ (C.gates[j]).inputs, i < x.length + j := by
    intro i hi; rw [hx]; rw [← hg] at hi; exact hC.2.1 j hj i hi
  rw [wires_eq, ← hx, fold_gate _ _ _ hj hin, ← hg, inputs_two _ h2]
  rcases hC.1 _ (gateAt_mem C j hj) with h | h <;> simp [opv, h, GateOp.eval, opd]

lemma mono (C : Circuit) (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (x y : List Bool)
    (hx : x.length = n + n) (hy : y.length = n + n)
    (hxy : ∀ k, x.getD k false = true → y.getD k false = true) :
    ∀ w, (C.wires x).getD w false = true → (C.wires y).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases h1 : w < n + n
    · rw [wires_eq, fold_lt _ _ _ (by omega)] at hw ⊢; exact hxy w hw
    by_cases h2 : w < n + n + C.gates.length
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
      have hj : j < C.gates.length := by omega
      rw [wval C hC x hx j hj] at hw
      rw [wval C hC y hy j hj]
      have a0 := ih _ (opd_lt C hC j 0 hj (by omega))
      have a1 := ih _ (opd_lt C hC j 1 hj (by omega))
      generalize (gateAt C j).op = op at *
      cases op <;> simp_all [opv] <;> tauto
    · rw [wires_eq, fold_ge _ _ _ (by omega)] at hw; exact absurd hw (by simp)


def inp (n : ℕ) (B : Finset (Fin n)) (z : Fin n → Bool) : List Bool :=
  List.ofFn (fun i : Fin n => decide (i ∈ B) && z i) ++ List.ofFn (fun i : Fin n => decide (i ∈ B) && z i)

lemma inp_len (B : Finset (Fin n)) (z : Fin n → Bool) : (inp n B z).length = n + n := by
  simp [inp]

lemma inLeaf_ev (B : Finset (Fin n)) (z : Fin n → Bool) (w : ℕ) (hw : w < n + n) :
    (inLeaf n B w).ev z = (inp n B z).getD w false := by
  unfold inLeaf inp
  rw [List.getD_eq_getElem?_getD]
  by_cases h : w < n
  · rw [dif_pos h, List.getElem?_append_left (by simpa using h)]
    by_cases hb : (⟨w, h⟩ : Fin n) ∈ B <;> simp [hb, Fm.ev, h]
  · rw [dif_neg h, dif_pos (by omega), List.getElem?_append_right (by simp; omega)]
    have h' : w - n < n := by omega
    by_cases hb : (⟨w - n, h'⟩ : Fin n) ∈ B <;> simp [hb, Fm.ev, h']

variable (C : Circuit) (B : Finset (Fin n)) (cut : ℕ → Option Bool)

lemma ex_eq (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (j : ℕ) (hj : j < C.gates.length) :
    ex n C B cut (n + n + j) = mk (gateAt C j).op (tr n C B cut (opd C j 0)) (tr n C B cut (opd C j 1)) := by
  unfold ex
  simp only [show n + n + j - (n + n) = j by omega, if_pos (opd_lt C hC j 0 hj (by omega)),
    if_pos (opd_lt C hC j 1 hj (by omega))]

lemma evex_of (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (z : Fin n → Bool) (j : ℕ) (hj : j < C.gates.length)
    (ih : ∀ a < n + n + j, (tr n C B cut a).ev z = (C.wires (inp n B z)).getD a false) :
    (ex n C B cut (n + n + j)).ev z = (C.wires (inp n B z)).getD (n + n + j) false := by
  rw [ex_eq C B cut hC j hj, mk_ev, wval C hC _ (inp_len B z) j hj,
    ih _ (opd_lt C hC j 0 hj (by omega)), ih _ (opd_lt C hC j 1 hj (by omega))]

lemma evtr (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (z : Fin n → Bool) (w0 : ℕ)
    (H : ∀ j b, cut j = some b → n + n + j < w0 → (C.wires (inp n B z)).getD (n + n + j) false = b) :
    ∀ w, w < w0 → w < n + n + C.gates.length →
      (tr n C B cut w).ev z = (C.wires (inp n B z)).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw0 hws
    rw [tr_eq]
    by_cases h1 : w < n + n
    · rw [if_pos h1, inLeaf_ev B z w h1, wires_eq, fold_lt _ _ _ (by rw [inp_len]; exact h1)]
    rw [if_neg h1]
    obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
    simp only [show n + n + j - (n + n) = j by omega]
    cases hc : cut j with
    | some b => simp only [Fm.ev]; exact (H j b hc hw0).symm
    | none =>
      simp only
      exact evex_of C B cut hC z j (by omega) (fun a ha => ih a ha (by omega) (by omega))

lemma inLeaf_vc (i : Fin n) (w : ℕ) (hw : w < n + n) :
    (inLeaf n B w).vc i = if i ∈ B then (if w = i.val then 1 else 0) + (if w = n + i.val then 1 else 0) else 0 := by
  unfold inLeaf
  have hi := i.isLt
  by_cases h : w < n
  · rw [dif_pos h]
    by_cases e : (⟨w, h⟩ : Fin n) = i
    · subst e
      have v1 : (if w = ((⟨w, h⟩ : Fin n) : ℕ) then 1 else 0) = 1 := if_pos rfl
      have v2 : (if w = n + ((⟨w, h⟩ : Fin n) : ℕ) then 1 else 0) = 0 := if_neg (by simp; omega)
      rw [v1, v2]
      by_cases hb : (⟨w, h⟩ : Fin n) ∈ B <;> simp [hb, Fm.vc]
    · have e1 : w ≠ i.val := fun h1 => e (Fin.ext h1)
      have e2 : w ≠ n + i.val := by omega
      split_ifs <;> simp_all [Fm.vc]
  · rw [dif_neg h, dif_pos (by omega)]
    have h' : w - n < n := by omega
    by_cases e : (⟨w - n, h'⟩ : Fin n) = i
    · subst e
      have v1 : (if w = ((⟨w - n, h'⟩ : Fin n) : ℕ) then 1 else 0) = 0 := if_neg (by simp; omega)
      have v2 : (if w = n + ((⟨w - n, h'⟩ : Fin n) : ℕ) then 1 else 0) = 1 := if_pos (by simp; omega)
      rw [v1, v2]
      by_cases hb : (⟨w - n, h'⟩ : Fin n) ∈ B <;> simp [hb, Fm.vc]
    · have e1 : w ≠ i.val := by omega
      have e2 : w ≠ n + i.val := fun h1 => e (Fin.ext (by simp; omega))
      split_ifs <;> simp_all [Fm.vc]

lemma vc_tr_notB (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (i : Fin n) (hi : i ∉ B) :
    ∀ w, (tr n C B cut w).vc i = 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rw [tr_eq]
    by_cases h1 : w < n + n
    · rw [if_pos h1, inLeaf_vc B i w h1, if_neg hi]
    rw [if_neg h1]
    cases hc : cut (w - (n + n)) with
    | some b => rfl
    | none =>
      have h0 : ∀ a, (if a < w then tr n C B cut a else Fm.cst false).vc i = 0 := by
        intro a; split_ifs with ha
        · exact ih a ha
        · rfl
      simp only [ex, mk_vc, h0]


lemma sum_count (L : List ℕ) (M : ℕ) (hL : ∀ a ∈ L, a < M) (φ : ℕ → ℕ) :
    (L.map φ).sum = ∑ u ∈ Finset.range M, φ u * L.count u := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih (fun b hb => hL b (List.mem_cons_of_mem a hb))]
    simp only [List.count_cons, mul_add, Finset.sum_add_distrib, beq_iff_eq]
    have ha : a ∈ Finset.range M := Finset.mem_range.mpr (hL a List.mem_cons_self)
    simp [ha, add_comm]

lemma sum_flatMap (gs : List Gate) (φ : ℕ → ℕ) :
    ((gs.flatMap (fun g => g.inputs)).map φ).sum =
      ∑ j ∈ Finset.range gs.length, ((gs.getD j ⟨GateOp.or, []⟩).inputs.map φ).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons,
      Finset.sum_range_succ']
    simp [add_comm]

lemma key (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (i : Fin n) (hi : i ∈ B)
    (htrim : ∀ j < C.gates.length,
      0 < (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))
    (hcut : ∀ j < C.gates.length,
      (cut j = none ↔ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j) < 2)) :
    ∑ j ∈ Finset.range C.gates.length,
      (if cut j ≠ none ∨ C.output = n + n + j then (ex n C B cut (n + n + j)).vc i else 0) =
      (C.gates.flatMap (fun g => g.inputs)).count i.val +
        (C.gates.flatMap (fun g => g.inputs)).count (n + i.val) := by
  set L := C.gates.flatMap (fun g => g.inputs) with hLdef
  set φ : ℕ → ℕ := fun u => (tr n C B cut u).vc i with hφ
  have hL : ∀ a ∈ L, a < n + n + C.gates.length := by
    intro a ha
    rw [hLdef, List.mem_flatMap] at ha
    obtain ⟨g, hg, ha⟩ := ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have : gateAt C j = C.gates[j] := by unfold gateAt; rw [List.getD_eq_getElem _ _ hj]
    have := hC.2.1 j hj a (by rw [this]; exact ha)
    omega
  have h1 := sum_count L _ hL φ
  have h2 := sum_flatMap C.gates φ
  rw [← hLdef] at h2
  have h3 : ∀ j ∈ Finset.range C.gates.length,
      ((C.gates.getD j ⟨GateOp.or, []⟩).inputs.map φ).sum = (ex n C B cut (n + n + j)).vc i := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h2' := hC.2.2 _ (gateAt_mem C j hj)
    rw [ex_eq C B cut hC j hj, mk_vc]
    change ((gateAt C j).inputs.map φ).sum = _
    rw [inputs_two _ h2']
    simp [φ, opd]
  rw [Finset.sum_congr rfl h3] at h2
  rw [Finset.sum_range_add] at h1
  have h5 : ∑ u ∈ Finset.range (n + n), φ u * L.count u = L.count i.val + L.count (n + i.val) := by
    have e : ∀ u ∈ Finset.range (n + n), φ u * L.count u =
        (if i.val = u then L.count u else 0) + (if n + i.val = u then L.count u else 0) := by
      intro u hu
      rw [Finset.mem_range] at hu
      simp only [φ]
      rw [tr_eq, if_pos hu, inLeaf_vc B i u hu, if_pos hi]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    have := i.isLt
    simp only [Finset.mem_range]
    rw [if_pos (by omega), if_pos (by omega)]
  have h6 : ∀ j ∈ Finset.range C.gates.length, (ex n C B cut (n + n + j)).vc i =
      φ (n + n + j) * L.count (n + n + j) +
        (if cut j ≠ none ∨ C.output = n + n + j then (ex n C B cut (n + n + j)).vc i else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have ht := htrim j hj
    have hc := hcut j hj
    rw [List.count_append] at ht hc
    simp only [φ]
    rw [tr_eq, if_neg (by omega), show n + n + j - (n + n) = j by omega]
    cases hcj : cut j with
    | some b => simp [Fm.vc]
    | none =>
      simp only [hcj, true_iff] at hc
      simp only [List.count_cons, List.count_nil, beq_iff_eq] at hc ht
      by_cases ho : C.output = n + n + j
      · rw [if_pos ho] at hc ht
        rw [if_pos (Or.inr ho)]
        have : L.count (n + n + j) = 0 := by omega
        rw [this]; simp
      · rw [if_neg ho] at hc ht
        rw [if_neg (by simp [ho])]
        have : L.count (n + n + j) = 1 := by omega
        rw [this]; simp
  rw [Finset.sum_congr rfl h6, Finset.sum_add_distrib] at h2
  omega


lemma vc_ex_notB (hC : PEqualNP.TopForm.IsAO2 (n + n) C) (i : Fin n) (hi : i ∉ B) (w : ℕ) :
    (ex n C B cut w).vc i = 0 := by
  have h0 : ∀ a, (if a < w then tr n C B cut a else Fm.cst false).vc i = 0 := by
    intro a; split_ifs with ha
    · exact vc_tr_notB C B cut hC i hi a
    · rfl
  simp only [ex, mk_vc, h0]

end crown

def orL {n : ℕ} : List (Fm n) → Fm n
  | [] => Fm.cst false
  | f :: L => Fm.or f (orL L)

lemma orL_ev {n : ℕ} (z : Fin n → Bool) : ∀ L : List (Fm n), (orL L).ev z = L.any (fun f => f.ev z)
  | [] => rfl
  | f :: L => by simp [orL, Fm.ev, orL_ev z L]

lemma orL_vc {n : ℕ} (i : Fin n) : ∀ L : List (Fm n), (orL L).vc i = (L.map (Fm.vc i)).sum
  | [] => rfl
  | f :: L => by simp [orL, Fm.vc, orL_vc i L]

lemma sum_filter_range (p : ℕ → Bool) (h : ℕ → ℕ) : ∀ m,
    (((List.range m).filter p).map h).sum = ∑ j ∈ Finset.range m, if p j = true then h j else 0
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
        sum_filter_range p h m, Finset.sum_range_succ]
      by_cases hp : p m <;> simp [hp]

lemma oneEach_lo {n : ℕ} (u v : Fin n) (w : ℕ) (hw : w < n) :
    (PEqualNP.Represents.oneEach u v).getD w false = decide (w = u.val) := by
  unfold PEqualNP.Represents.oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hw)]
  simp [hw, Fin.ext_iff]

lemma oneEach_hi {n : ℕ} (u v : Fin n) (w : ℕ) (hw : n ≤ w) (hw2 : w < n + n) :
    (PEqualNP.Represents.oneEach u v).getD w false = decide (w - n = v.val) := by
  unfold PEqualNP.Represents.oneEach
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; exact hw)]
  simp [show w - n < n by omega, Fin.ext_iff]

lemma oneEach_len {n : ℕ} (u v : Fin n) : (PEqualNP.Represents.oneEach u v).length = n + n := by
  simp [PEqualNP.Represents.oneEach]

lemma inp_lo {n : ℕ} (B : Finset (Fin n)) (z : Fin n → Bool) (w : ℕ) (hw : w < n) :
    (inp n B z).getD w false = (decide ((⟨w, hw⟩ : Fin n) ∈ B) && z ⟨w, hw⟩) := by
  unfold inp
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; exact hw)]
  simp [hw]

lemma inp_hi {n : ℕ} (B : Finset (Fin n)) (z : Fin n → Bool) (w : ℕ) (hw : n ≤ w) (hw2 : w - n < n) :
    (inp n B z).getD w false = (decide ((⟨w - n, hw2⟩ : Fin n) ∈ B) && z ⟨w - n, hw2⟩) := by
  unfold inp
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; exact hw)]
  simp [hw2]

lemma inp_diag {n : ℕ} (B : Finset (Fin n)) (i : Fin n) (hi : i ∈ B) :
    inp n B (fun k => decide (k = i)) = PEqualNP.Represents.oneEach i i := by
  unfold inp PEqualNP.Represents.oneEach
  have : (fun k : Fin n => decide (k ∈ B) && decide (k = i)) = (fun k => decide (k = i)) := by
    funext k; by_cases h : k = i
    · subst h; simp [hi]
    · simp [h]
  rw [this]

open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership in
theorem main (n : ℕ) (C : Circuit) (hn : 2 ≤ n) (hC : PEqualNP.TopForm.IsAO2 (n + n) C)
    (hout : C.output < n + n + C.gates.length)
    (htrim : ∀ j < C.gates.length,
      0 < (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + j))
    (hrep : PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C)
    (B : Finset (Fin n)) (hB : 2 ≤ B.card)
    (hsig : ∀ i ∈ B, ∀ i' ∈ B, ∀ k < C.gates.length,
      2 ≤ (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + n + k) →
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + k) false =
      (C.wires (PEqualNP.Represents.oneEach i' i')).getD (n + n + k) false) :
    ∃ D : Circuit, PEqualNP.TopForm.IsAO2 n D ∧ D.output < n + D.size ∧
      (∀ j : Fin D.size, (D.gates.flatMap (fun g => g.inputs) ++ [D.output]).count (n + j.val) = 1) ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) =
        decide (2 ≤ (B.filter (fun i => x i = true)).card)) ∧
      ∀ i : Fin n, (D.gates.flatMap (fun g => g.inputs) ++ [D.output]).count i.val ≤
        (if i ∈ B then (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count i.val +
          (C.gates.flatMap (fun g => g.inputs) ++ [C.output]).count (n + i.val) else 0) := by
  classical
  set P := C.gates.flatMap (fun g => g.inputs) ++ [C.output] with hP
  obtain ⟨i0, hi0⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  let s : ℕ → Bool := fun k => (C.wires (PEqualNP.Represents.oneEach i0 i0)).getD (n + n + k) false
  let cut : ℕ → Option Bool := fun k =>
    if k < C.gates.length ∧ 2 ≤ P.count (n + n + k) then some (s k) else none
  have hcut : ∀ j < C.gates.length, (cut j = none ↔ P.count (n + n + j) < 2) := by
    intro j hj; simp only [cut]; split_ifs with h <;> simp_all <;> omega
  have hcut_lt : ∀ j b, cut j = some b → j < C.gates.length := by
    intro j b h; simp only [cut] at h; split_ifs at h with h1; exact h1.1
  have hcut_val : ∀ j b, cut j = some b → ∀ i ∈ B,
      (C.wires (PEqualNP.Represents.oneEach i i)).getD (n + n + j) false = b := by
    intro j b h i hi; simp only [cut] at h; split_ifs at h with h1
    cases h
    exact hsig i hi i0 hi0 j h1.1 h1.2
  have hout2 : n + n ≤ C.output := by
    by_contra hlt; push_neg at hlt
    by_cases h1 : C.output < n
    · have h := hrep ⟨C.output, h1⟩ ⟨C.output, h1⟩
      unfold Circuit.eval at h
      rw [wires_eq, fold_lt _ _ _ (by rw [oneEach_len]; omega), oneEach_lo _ _ _ h1] at h
      simp at h
    · have h1' : C.output - n < n := by omega
      have h := hrep ⟨C.output - n, h1'⟩ ⟨C.output - n, h1'⟩
      unfold Circuit.eval at h
      rw [wires_eq, fold_lt _ _ _ (by rw [oneEach_len]; omega), oneEach_hi _ _ _ (by omega) hlt] at h
      simp at h
  let rt : ℕ → Bool := fun j => decide (cut j = some false ∨ C.output = n + n + j)
  let Rl := (List.range C.gates.length).filter rt
  let F : Fm n := orL (Rl.map fun j => ex n C B cut (n + n + j))
  have hroot_diag : ∀ i ∈ B, ∀ j, j < C.gates.length → rt j = true →
      (ex n C B cut (n + n + j)).ev (fun k => decide (k = i)) = false := by
    intro i hi j hj hr
    have H : ∀ k b, cut k = some b → n + n + k < n + n + j →
        (C.wires (inp n B (fun k => decide (k = i)))).getD (n + n + k) false = b := by
      intro k b hk _; rw [inp_diag B i hi]; exact hcut_val k b hk i hi
    rw [evex_of C B cut hC _ j hj (fun a ha => evtr C B cut hC _ _ H a ha (by omega)), inp_diag B i hi]
    simp only [rt, decide_eq_true_eq] at hr
    rcases hr with hr | hr
    · exact hcut_val j false hr i hi
    · rw [← hr]; have := hrep i i; unfold Circuit.eval at this; rw [this]; simp
  have hF : ∀ z : Fin n → Bool, F.ev z = decide (2 ≤ (B.filter (fun i => z i = true)).card) := by
    intro z
    simp only [F]
    rw [orL_ev]
    by_cases hc : 2 ≤ (B.filter (fun i => z i = true)).card
    · rw [decide_eq_true hc]
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (B.filter (fun i => z i = true)).card)
      rw [Finset.mem_filter] at ha hb
      have hmono : ∀ u v : Fin n, (u = a ∨ u = b) → (v = a ∨ v = b) → ∀ w,
          (C.wires (PEqualNP.Represents.oneEach u v)).getD w false = true →
          (C.wires (inp n B z)).getD w false = true := by
        intro u v hu hv
        apply mono C hC _ _ (oneEach_len u v) (inp_len B z)
        intro k hk
        by_cases k1 : k < n
        · rw [oneEach_lo _ _ _ k1] at hk
          simp only [decide_eq_true_eq] at hk
          rw [inp_lo B z k k1]
          have e : (⟨k, k1⟩ : Fin n) = u := Fin.ext hk
          rw [e]; rcases hu with rfl | rfl <;> simp [ha, hb]
        · by_cases k2 : k < n + n
          · rw [oneEach_hi _ _ _ (by omega) k2] at hk
            simp only [decide_eq_true_eq] at hk
            rw [inp_hi B z k (by omega) (by omega)]
            have e : (⟨k - n, by omega⟩ : Fin n) = v := Fin.ext hk
            rw [e]; rcases hv with rfl | rfl <;> simp [ha, hb]
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [oneEach_len]; omega)] at hk
            simp at hk
      have hout_true : (C.wires (inp n B z)).getD C.output false = true := by
        apply hmono a b (Or.inl rfl) (Or.inr rfl)
        have := hrep a b; unfold Circuit.eval at this; rw [this]; simp [hab]
      have hs1 : ∀ k, cut k = some true → (C.wires (inp n B z)).getD (n + n + k) false = true := by
        intro k hk; apply hmono a a (Or.inl rfl) (Or.inl rfl); rw [hcut_val k true hk a ha.1]
      rw [List.any_eq_true]
      by_cases hex : ∃ k, cut k = some false ∧ (C.wires (inp n B z)).getD (n + n + k) false = true
      · have hk := Nat.find_spec hex
        have hklt := hcut_lt _ _ hk.1
        refine ⟨ex n C B cut (n + n + Nat.find hex), List.mem_map.mpr ⟨Nat.find hex, ?_, rfl⟩, ?_⟩
        · rw [List.mem_filter, List.mem_range]; exact ⟨hklt, by simp only [rt, decide_eq_true_eq]; exact Or.inl hk.1⟩
        · have H : ∀ k' b', cut k' = some b' → n + n + k' < n + n + Nat.find hex →
              (C.wires (inp n B z)).getD (n + n + k') false = b' := by
            intro k' b' hk' hlt
            cases b'
            · by_contra hne
              simp only [Bool.not_eq_false] at hne
              exact Nat.find_min hex (by omega) ⟨hk', hne⟩
            · exact hs1 k' hk'
          rw [evex_of C B cut hC z _ hklt (fun a ha => evtr C B cut hC z _ H a ha (by omega))]
          exact hk.2
      · push_neg at hex
        have hjo : C.output = n + n + (C.output - (n + n)) := by omega
        refine ⟨ex n C B cut (n + n + (C.output - (n + n))),
          List.mem_map.mpr ⟨C.output - (n + n), ?_, rfl⟩, ?_⟩
        · rw [List.mem_filter, List.mem_range]; exact ⟨by omega, by simp [rt]; omega⟩
        · have H : ∀ k' b', cut k' = some b' → n + n + k' < n + n + (C.output - (n + n)) →
              (C.wires (inp n B z)).getD (n + n + k') false = b' := by
            intro k' b' hk' _
            cases b'
            · by_contra hne
              simp only [Bool.not_eq_false] at hne
              exact hex k' hk' hne
            · exact hs1 k' hk'
          rw [evex_of C B cut hC z _ (by omega) (fun a ha => evtr C B cut hC z _ H a ha (by omega)),
            ← hjo]
          exact hout_true
    · rw [decide_eq_false hc]
      rw [List.any_eq_false]
      intro f hf
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
      rw [List.mem_filter, List.mem_range] at hj
      obtain ⟨i, hi, hzi⟩ : ∃ i ∈ B, ∀ k ∈ B, z k = true → k = i := by
        by_cases hne : (B.filter (fun i => z i = true)).Nonempty
        · obtain ⟨i, hi⟩ := hne
          refine ⟨i, (Finset.mem_filter.mp hi).1, fun k hk hzk => ?_⟩
          exact Finset.card_le_one.mp (by omega) k (Finset.mem_filter.mpr ⟨hk, hzk⟩) i hi
        · exact ⟨i0, hi0, fun k hk hzk => absurd ⟨k, Finset.mem_filter.mpr ⟨hk, hzk⟩⟩ hne⟩
      intro hev
      have := Fm.ev_mono z (fun k => decide (k = i)) _ (fun k hk hzk => by
          have hkB : k ∈ B := by
            by_contra h; exact hk (vc_ex_notB C B cut hC k h _)
          simp [hzi k hkB hzk]) hev
      rw [hroot_diag i hi j hj.1 hj.2] at this
      exact absurd this (by simp)
  have hNC : (Fm.sm F).NC := by
    rcases Fm.sm_good F with ⟨b, hb⟩ | h
    · exfalso
      have e1 := hF (fun _ => false)
      have e2 := hF (fun _ => true)
      rw [← Fm.sm_ev, hb] at e1 e2
      simp only [Fm.ev] at e1 e2
      simp at e1 e2
      rw [e1] at e2
      have := e2.symm
      simp at this
      omega
    · exact h
  have hrb := comp_rb (Fm.sm F) n le_rfl (by omega)
  refine ⟨⟨(comp (Fm.sm F) n).1, (comp (Fm.sm F) n).2⟩, ⟨?_, ?_, ?_⟩, hrb.2, ?_, ?_, ?_⟩
  · intro g hg; exact (comp_ops _ _ g hg).1
  · intro j hj i hi
    have e : gateAt ⟨(comp (Fm.sm F) n).1, (comp (Fm.sm F) n).2⟩ j = (comp (Fm.sm F) n).1[j] := by
      unfold gateAt; rw [List.getD_eq_getElem _ _ hj]
    rw [e] at hi; exact hrb.1 j hj i hi
  · intro g hg; exact (comp_ops _ _ g hg).2
  · intro j
    have hj := j.isLt
    simp only [Circuit.size] at hj
    rw [comp_cnt _ n hNC le_rfl (by omega) (n + j.val), dif_neg (by omega), if_pos ⟨by omega, by omega⟩]
  · intro x
    unfold Circuit.eval
    rw [wires_eq]
    simp only
    rw [comp_ev x _ n _ hNC (by simp) le_rfl (by omega)
      (fun i => by simp [List.getD_eq_getElem?_getD]), Fm.sm_ev, hF]
  · intro i
    rw [comp_cnt _ n hNC le_rfl (by omega) i.val, dif_pos i.isLt]
    have h1 := Fm.sm_vc i F
    simp only [F] at h1
    simp only [F, Fin.eta]
    rw [orL_vc, List.map_map, sum_filter_range] at h1
    split_ifs with hi
    · have hk := key C B cut hC i hi htrim hcut
      have hle : (∑ j ∈ Finset.range C.gates.length,
          if rt j = true then (Fm.vc i ∘ fun j => ex n C B cut (n + n + j)) j else 0) ≤
          ∑ j ∈ Finset.range C.gates.length,
          (if cut j ≠ none ∨ C.output = n + n + j then (ex n C B cut (n + n + j)).vc i else 0) := by
        apply Finset.sum_le_sum; intro j _
        by_cases h1 : rt j = true
        · have h2 : cut j ≠ none ∨ C.output = n + n + j := by
            simp only [rt, decide_eq_true_eq] at h1
            rcases h1 with h1 | h1
            · left; rw [h1]; simp
            · right; exact h1
          rw [if_pos h1, if_pos h2]; rfl
        · rw [if_neg h1]; exact Nat.zero_le _
      have hP1 : (C.gates.flatMap (fun g => g.inputs)).count i.val ≤ P.count i.val := by
        simp [hP, List.count_append]
      have hP2 : (C.gates.flatMap (fun g => g.inputs)).count (n + i.val) ≤ P.count (n + i.val) := by
        simp [hP, List.count_append]
      omega
    · have h0 : ∀ j ∈ Finset.range C.gates.length,
          (if rt j = true then (Fm.vc i ∘ fun j => ex n C B cut (n + n + j)) j else 0) = 0 := by
        intro j _; split_ifs
        · exact vc_ex_notB C B cut hC i hi _
        · rfl
      rw [Finset.sum_eq_zero h0] at h1
      omega

end PEqualNP.Outside.L_lib_2469_aux

theorem PEqualNP.Outside.L_lib_2469 :
(
let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let sig := fun (i : Fin n) => forks.filter (fun j =>
    (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
  ∀ B : Finset (Fin n), 2 ≤ B.card →
    (∀ i ∈ B, ∀ j ∈ B, sig i = sig j) →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.TopForm.IsAO2 n D ∧ D.output < n+D.size ∧
      (∀ j : Fin D.size, (pins D).count (n+j.val) = 1) ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) =
        decide (2 ≤ (B.filter (fun i => x i = true)).card)) ∧
      ∀ i : Fin n, (pins D).count i.val ≤
        (if i ∈ B then (pins C).count i.val + (pins C).count (n+i.val) else 0)
) := by
  intro pins n C hn hC hout htrim hrep forks sig B hB hsig
  refine PEqualNP.Outside.L_lib_2469_aux.main n C hn hC hout (fun j hj => htrim ⟨j, hj⟩) hrep B hB ?_
  intro i hi i' hi' k hk h2k
  have e := hsig i hi i' hi'
  have h1 : k ∈ sig i ↔ k ∈ sig i' := by rw [e]
  have hkf : k ∈ forks := by
    simp only [forks, Finset.mem_filter, Finset.mem_range]; exact ⟨hk, h2k⟩
  simp only [sig, Finset.mem_filter, hkf, true_and] at h1
  exact Bool.eq_iff_iff.mpr h1
