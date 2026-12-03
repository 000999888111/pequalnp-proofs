import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135922_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev BGate := Bool × ℕ × ℕ
abbrev BDag := List BGate

def evalOp (op : Bool) (a b : Bool) : Bool :=
  if op then a && b else a || b

def bstep (w : List Bool) (g : BGate) : List Bool :=
  w ++ [evalOp g.1 (w.getD g.2.1 false) (w.getD g.2.2 false)]

def evalBDag (D : BDag) (x : List Bool) : List Bool :=
  D.foldl bstep x

lemma bstep_length (w : List Bool) (g : BGate) : (bstep w g).length = w.length + 1 := by
  simp [bstep]

lemma evalBDag_length (D : BDag) (x : List Bool) :
    (evalBDag D x).length = x.length + D.length := by
  induction D generalizing x with
  | nil => simp [evalBDag]
  | cons g gs ih =>
    simp only [evalBDag, List.foldl_cons] at ih ⊢
    rw [ih, bstep_length, List.length_cons]
    omega

lemma evalBDag_getD_lt (D : BDag) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (evalBDag D x).getD i false = x.getD i false := by
  induction D generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalBDag, List.foldl_cons] at ih ⊢
    rw [ih (bstep x g) (by rw [bstep_length]; omega)]
    simp only [bstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma evalBDag_append (D1 D2 : BDag) (x : List Bool) :
    evalBDag (D1 ++ D2) x = evalBDag D2 (evalBDag D1 x) := by
  simp [evalBDag, List.foldl_append]

lemma evalBDag_gate (D : BDag) (x : List Bool) (j : ℕ) (hj : j < D.length) :
    (evalBDag D x).getD (x.length + j) false =
      evalOp (D[j]).1 ((evalBDag D x).getD (D[j]).2.1 false)
        ((evalBDag D x).getD (D[j]).2.2 false) → True := fun _ => trivial

def WellFormed (m : ℕ) (D : BDag) : Prop :=
  ∀ j (hj : j < D.length), (D[j]).2.1 < m + j ∧ (D[j]).2.2 < m + j ∧ (D[j]).2.1 ≠ (D[j]).2.2

lemma evalBDag_at_gate {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x : List Bool)
    (hx : x.length = m) (j : ℕ) (hj : j < D.length) :
    (evalBDag D x).getD (m + j) false =
      evalOp (D[j]).1 ((evalBDag D x).getD (D[j]).2.1 false)
        ((evalBDag D x).getD (D[j]).2.2 false) := by
  have hsplit : D = D.take j ++ [D[j]] ++ D.drop (j + 1) := by
    have h2 : D.drop j = D[j] :: D.drop (j + 1) := List.drop_eq_getElem_cons hj
    calc D = D.take j ++ D.drop j := (List.take_append_drop j D).symm
      _ = D.take j ++ (D[j] :: D.drop (j + 1)) := by rw [h2]
      _ = D.take j ++ [D[j]] ++ D.drop (j + 1) := by simp
  have hlen : (evalBDag (D.take j) x).length = m + j := by
    rw [evalBDag_length, hx, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hpref : ∀ i < m + j, (evalBDag D x).getD i false = (evalBDag (D.take j) x).getD i false := by
    intro i hi
    conv_lhs => rw [hsplit]
    rw [evalBDag_append, evalBDag_append,
        evalBDag_getD_lt _ _ i (by rw [evalBDag_length, hlen]; simp; omega),
        evalBDag_getD_lt _ _ i (by rw [hlen]; exact hi)]
  obtain ⟨ha, hb, _⟩ := hWF j hj
  rw [hpref _ ha, hpref _ hb]
  conv_lhs => rw [hsplit]
  rw [evalBDag_append, evalBDag_append,
      evalBDag_getD_lt _ _ (m + j) (by rw [evalBDag_length, hlen]; simp)]
  simp only [evalBDag, List.foldl_cons, List.foldl_nil, bstep]
  rw [← hlen]
  simp only [evalBDag, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma evalBDag_mono (D : BDag) (x y : List Bool) (hlen : x.length = y.length)
    (hle : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (evalBDag D x).getD i false = true → (evalBDag D y).getD i false = true := by
  induction D generalizing x y with
  | nil => exact hle
  | cons g gs ih =>
    simp only [evalBDag, List.foldl_cons] at ih ⊢
    apply ih (bstep x g) (bstep y g) (by simp [bstep, hlen])
    intro i hi
    by_cases hlt : i < x.length
    · rw [bstep, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hi
      rw [bstep, List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen ▸ hlt)]
      exact hle i (by simpa [List.getD_eq_getElem?_getD] using hi)
    · by_cases heq : i = x.length
      · subst heq
        simp only [bstep, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hi
        rw [bstep, hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        cases h1 : g.1 <;> simp only [evalOp, h1, Bool.false_eq_true, ite_true, ite_false] at hi ⊢
        · rw [Bool.or_eq_true] at hi ⊢
          exact hi.imp (hle _) (hle _)
        · rw [Bool.and_eq_true] at hi ⊢
          exact ⟨hle _ hi.1, hle _ hi.2⟩
      · have hge : (bstep x g).length ≤ i := by simp [bstep]; omega
        rw [List.getD_eq_default _ _ hge] at hi
        exact Bool.noConfusion hi

inductive WireRef
  | cFalse
  | cTrue
  | wire (idx : ℕ)
  deriving DecidableEq

def evalRef (w : List Bool) : WireRef → Bool
  | .cFalse => false
  | .cTrue => true
  | .wire i => w.getD i false

def refOk (lim : ℕ) : WireRef → Prop
  | .cFalse => True
  | .cTrue => True
  | .wire i => i < lim

def foldBin (m : ℕ) (D : BDag) (op : Bool) (r1 r2 : WireRef) : BDag × WireRef :=
  if op then
    match r1, r2 with
    | .cFalse, _ => (D, .cFalse)
    | _, .cFalse => (D, .cFalse)
    | .cTrue, r => (D, r)
    | r, .cTrue => (D, r)
    | .wire a, .wire b =>
      if a = b then (D, .wire a) else (D ++ [(true, a, b)], .wire (m + D.length))
  else
    match r1, r2 with
    | .cTrue, _ => (D, .cTrue)
    | _, .cTrue => (D, .cTrue)
    | .cFalse, r => (D, r)
    | r, .cFalse => (D, r)
    | .wire a, .wire b =>
      if a = b then (D, .wire a) else (D ++ [(false, a, b)], .wire (m + D.length))

lemma foldBin_spec (m : ℕ) (D : BDag) (hWF : WellFormed m D) (op : Bool) (r1 r2 : WireRef)
    (hr1 : refOk (m + D.length) r1) (hr2 : refOk (m + D.length) r2) :
    let res := foldBin m D op r1 r2
    WellFormed m res.1 ∧
    (D.length ≤ res.1.length ∧ res.1.length ≤ D.length + 1) ∧
    refOk (m + res.1.length) res.2 ∧
    (∀ (x : List Bool), x.length = m →
      (∀ i < m + D.length, (evalBDag res.1 x).getD i false = (evalBDag D x).getD i false) ∧
      evalRef (evalBDag res.1 x) res.2 =
        evalOp op (evalRef (evalBDag D x) r1) (evalRef (evalBDag D x) r2)) := by
  dsimp only
  unfold foldBin
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases r1 <;> cases r2 <;> dsimp only
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr2, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · rename_i a b
      split_ifs with hab
      · subst hab; dsimp only
        exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
      · refine ⟨?_, ⟨by simp, by simp⟩, by simp [refOk], fun x hx => ?_⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < D.length
          · simpa [List.getElem_append_left hlt] using hWF j hlt
          · have heq : j = D.length := by omega
            subst heq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hr1, hr2, hab⟩
        · have hlen : (evalBDag D x).length = m + D.length := by rw [evalBDag_length, hx]
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [evalBDag_append, evalBDag_getD_lt _ _ i (by rw [hlen]; exact hi)]
          · rw [evalBDag_append]
            simp only [evalRef, evalBDag, List.foldl_cons, List.foldl_nil, bstep]
            rw [← hlen]
            simp only [evalBDag, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · simp only [↓reduceIte]
    cases r1 <;> cases r2 <;> dsimp only
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, rfl⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr2, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, trivial, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
    · rename_i a b
      split_ifs with hab
      · subst hab; dsimp only
        exact ⟨hWF, ⟨le_rfl, by omega⟩, hr1, fun x _ => ⟨fun _ _ => rfl, by simp [evalRef, evalOp]⟩⟩
      · refine ⟨?_, ⟨by simp, by simp⟩, by simp [refOk], fun x hx => ?_⟩
        · intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < D.length
          · simpa [List.getElem_append_left hlt] using hWF j hlt
          · have heq : j = D.length := by omega
            subst heq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            exact ⟨hr1, hr2, hab⟩
        · have hlen : (evalBDag D x).length = m + D.length := by rw [evalBDag_length, hx]
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [evalBDag_append, evalBDag_getD_lt _ _ i (by rw [hlen]; exact hi)]
          · rw [evalBDag_append]
            simp only [evalRef, evalBDag, List.foldl_cons, List.foldl_nil, bstep]
            rw [← hlen]
            simp only [evalBDag, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma foldBin_ne_cTrue (m : ℕ) (D : BDag) (op : Bool) (r1 r2 : WireRef)
    (hr1 : r1 ≠ .cTrue) (hr2 : r2 ≠ .cTrue) : (foldBin m D op r1 r2).2 ≠ .cTrue := by
  unfold foldBin
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 with | cTrue => exact (hr2 rfl).elim | _ => simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp
  · simp only [↓reduceIte]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 <;> simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp

lemma foldBin_eq_cFalse_iff (m : ℕ) (D : BDag) (op : Bool) (r1 r2 : WireRef)
    (hr1 : r1 ≠ .cTrue) (hr2 : r2 ≠ .cTrue) :
    (foldBin m D op r1 r2).2 = .cFalse ↔
      (op = true ∧ (r1 = .cFalse ∨ r2 = .cFalse)) ∨
      (op = false ∧ r1 = .cFalse ∧ r2 = .cFalse) := by
  unfold foldBin
  cases op
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 <;> simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp
  · simp only [↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false]
    cases r1 with
    | cTrue => exact (hr1 rfl).elim
    | cFalse => cases r2 <;> simp
    | wire a =>
      cases r2 with
      | cTrue => exact (hr2 rfl).elim
      | cFalse => simp
      | wire b => dsimp only; split_ifs <;> simp

lemma foldBin_len_of_cFalse (m : ℕ) (D : BDag) (op : Bool) (r1 r2 : WireRef)
    (h : r1 = .cFalse ∨ r2 = .cFalse) : (foldBin m D op r1 r2).1.length = D.length := by
  unfold foldBin
  cases op <;> rcases h with rfl | rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; cases r2 <;> rfl
  · simp only [Bool.false_eq_true, ↓reduceIte]; cases r1 <;> rfl
  · simp only [↓reduceIte]
  · simp only [↓reduceIte]; cases r1 <;> rfl

lemma refOk_mono {a b : ℕ} (h : a ≤ b) {r : WireRef} (hr : refOk a r) : refOk b r := by
  cases r with
  | cFalse => trivial
  | cTrue => trivial
  | wire i => exact Nat.lt_of_lt_of_le hr h

lemma evalRef_congr {w1 w2 : List Bool} {lim : ℕ} (r : WireRef) (hr : refOk lim r)
    (heq : ∀ i < lim, w1.getD i false = w2.getD i false) :
    evalRef w1 r = evalRef w2 r := by
  cases r with
  | cFalse => rfl
  | cTrue => rfl
  | wire i => exact heq i hr

lemma compile_monotone2 (m : ℕ) (C : Circuit) (hmono : Monotone2 C) :
    ∃ (D : BDag) (r : WireRef),
      WellFormed m D ∧ D.length ≤ C.gates.length ∧ refOk (m + D.length) r ∧
      ∀ x : List Bool, x.length = m → evalRef (evalBDag D x) r = C.eval x := by
  suffices h : ∀ (gs : List Gate), (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∃ (D : BDag) (env : List WireRef),
        WellFormed m D ∧ D.length ≤ gs.length ∧ env.length = m + gs.length ∧
        (∀ r ∈ env, refOk (m + D.length) r) ∧
        ∀ x : List Bool, x.length = m → ∀ i,
          evalRef (evalBDag D x) (env.getD i .cFalse) =
            (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD i false by
    obtain ⟨D, env, hWF, hlen, _, hok, hev⟩ := h C.gates hmono
    refine ⟨D, env.getD C.output .cFalse, hWF, hlen, ?_, fun x hx => hev x hx C.output⟩
    by_cases ho : C.output < env.length
    · rw [List.getD_eq_getElem _ _ ho]; exact hok _ (List.getElem_mem ho)
    · rw [List.getD_eq_default _ _ (by omega)]; trivial
  intro gs hgs
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨[], List.ofFn (fun i : Fin m => WireRef.wire i.val), fun j hj => by simp at hj,
      le_rfl, by simp, ?_, ?_⟩
    · intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      simp [refOk]
    · intro x hx i
      by_cases hi : i < m
      · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]; rfl
      · simp only [List.foldl_nil]
        rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by rw [hx]; omega)]; rfl
  | append_singleton gs g ih =>
    obtain ⟨D, env, hWF, hlen, helen, hok, hev⟩ :=
      ih (fun g' hg' => hgs g' (List.mem_append_left _ hg'))
    obtain ⟨hgop, hgin⟩ := hgs g (List.mem_append_right _ (List.mem_singleton_self _))
    have hgetOk : ∀ k, refOk (m + D.length) (env.getD k .cFalse) := by
      intro k
      by_cases hk : k < env.length
      · rw [List.getD_eq_getElem _ _ hk]; exact hok _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (by omega)]; trivial
    have hfoldlen : ∀ x : List Bool, x.length = m →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).length = m + gs.length := by
      intro x hx
      have : ∀ (ls : List Gate) (w : List Bool),
          (ls.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) w).length = w.length + ls.length := by
        intro ls
        induction ls with
        | nil => intro w; simp
        | cons a as iha =>
          intro w; rw [List.foldl_cons, iha]; simp; omega
      rw [this, hx]
    have hstepRef : ∀ (op : Bool) (r1 r2 : WireRef),
        refOk (m + D.length) r1 → refOk (m + D.length) r2 →
        (∀ x : List Bool, x.length = m →
          g.op.eval (g.inputs.map fun k =>
            (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD k false) =
          evalOp op (evalRef (evalBDag D x) r1) (evalRef (evalBDag D x) r2)) →
        ∃ (D' : BDag) (env' : List WireRef),
          WellFormed m D' ∧ D'.length ≤ (gs ++ [g]).length ∧ env'.length = m + (gs ++ [g]).length ∧
          (∀ r ∈ env', refOk (m + D'.length) r) ∧
          ∀ x : List Bool, x.length = m → ∀ i,
            evalRef (evalBDag D' x) (env'.getD i .cFalse) =
              ((gs ++ [g]).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD i false := by
      intro op r1 r2 hr1 hr2 hgeval
      obtain ⟨hWF', ⟨hDle, hDle1⟩, hrOk', hspec⟩ := foldBin_spec m D hWF op r1 r2 hr1 hr2
      set res := foldBin m D op r1 r2
      refine ⟨res.1, env ++ [res.2], hWF', by simp; omega, by simp [helen]; omega, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact refOk_mono (by omega) (hok r hr)
        · rw [List.mem_singleton.mp hr]; exact hrOk'
      · intro x hx i
        obtain ⟨hpref, hval⟩ := hspec x hx
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set W := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x
        have hWlen : W.length = m + gs.length := hfoldlen x hx
        by_cases hi : i < m + gs.length
        · rw [List.getD_append _ _ _ _ (by rw [helen]; exact hi),
              List.getD_append _ _ _ _ (by rw [hWlen]; exact hi)]
          rw [evalRef_congr _ (hgetOk i) hpref, hev x hx i]
        · by_cases heq : i = m + gs.length
          · subst heq
            rw [List.getD_append_right _ _ _ _ (by rw [helen]), helen, Nat.sub_self,
                List.getD_cons_zero,
                List.getD_append_right _ _ _ _ (by rw [hWlen]), hWlen, Nat.sub_self,
                List.getD_cons_zero]
            rw [hval, hgeval x hx]
          · rw [List.getD_eq_default _ _ (by simp [helen]; omega),
                List.getD_eq_default _ _ (by simp [hWlen]; omega)]
            rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgop
    rcases hgop with hop | hop
    · cases hli : g.inputs with
      | nil =>
        exact hstepRef true .cTrue .cTrue trivial trivial (fun x hx => by simp [hop, hli, GateOp.eval, evalOp, evalRef])
      | cons a rest =>
        cases rest with
        | nil =>
          exact hstepRef true (env.getD a .cFalse) .cTrue (hgetOk a) trivial
            (fun x hx => by
              rw [hop, hli, GateOp.eval]
              simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
                Bool.and_true, evalOp, evalRef, ite_true]
              exact (hev x hx a).symm)
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            exact hstepRef true (env.getD a .cFalse) (env.getD b .cFalse) (hgetOk a) (hgetOk b)
              (fun x hx => by
                rw [hop, hli, GateOp.eval]
                simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
                  Bool.and_true, evalOp, ite_true]
                rw [hev x hx a, hev x hx b])
          | cons _ _ => simp [hli] at hgin
    · cases hli : g.inputs with
      | nil =>
        exact hstepRef false .cFalse .cFalse trivial trivial (fun x hx => by simp [hop, hli, GateOp.eval, evalOp, evalRef])
      | cons a rest =>
        cases rest with
        | nil =>
          exact hstepRef false (env.getD a .cFalse) .cFalse (hgetOk a) trivial
            (fun x hx => by
              rw [hop, hli, GateOp.eval]
              simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
                Bool.or_false, evalOp, evalRef, Bool.false_eq_true, ite_false]
              exact (hev x hx a).symm)
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            exact hstepRef false (env.getD a .cFalse) (env.getD b .cFalse) (hgetOk a) (hgetOk b)
              (fun x hx => by
                rw [hop, hli, GateOp.eval]
                simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
                  Bool.or_false, evalOp, Bool.false_eq_true, ite_false]
                rw [hev x hx a, hev x hx b])
          | cons _ _ => simp [hli] at hgin

def fanout (D : BDag) (w : ℕ) : ℕ :=
  ((Finset.range D.length).filter fun j =>
    if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false).card

lemma sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (t.filter fun b => P a b).card = ∑ b ∈ t, (s.filter fun a => P a b).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

lemma sum_fanout (m : ℕ) (D : BDag) (hWF : WellFormed m D) :
    ∑ w ∈ Finset.range (m + D.length), fanout D w = 2 * D.length := by
  unfold fanout
  rw [sum_card_filter_comm]
  have hterm : ∀ j ∈ Finset.range D.length,
      ((Finset.range (m + D.length)).filter fun w =>
        if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false).card = 2 := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    obtain ⟨ha, hb, hab⟩ := hWF j hj'
    have heq : (Finset.range (m + D.length)).filter (fun w =>
        if hj : j < D.length then (D[j]).2.1 = w ∨ (D[j]).2.2 = w else false) =
        {(D[j]).2.1, (D[j]).2.2} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_range, hj', ↓reduceDIte, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl | rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨by omega, Or.inr rfl⟩
    rw [heq, Finset.card_pair hab]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

def shiftW (cut w : ℕ) : ℕ := if cut < w then w - 1 else w

def eraseGate (m : ℕ) (D : BDag) (idx : ℕ) : BDag :=
  D.take idx ++ (D.drop (idx + 1)).map fun g => (g.1, shiftW (m + idx) g.2.1, shiftW (m + idx) g.2.2)

lemma eraseGate_spec (m : ℕ) (D : BDag) (hWF : WellFormed m D) (idx : ℕ) (hidx : idx < D.length)
    (hdead : fanout D (m + idx) = 0) :
    let D' := eraseGate m D idx
    WellFormed m D' ∧ D'.length = D.length - 1 ∧
    ∀ (x : List Bool), x.length = m → ∀ w < m + D.length, w ≠ m + idx →
      (evalBDag D' x).getD (shiftW (m + idx) w) false = (evalBDag D x).getD w false := by
  have hnoRead : ∀ j (hj : j < D.length), (D[j]).2.1 ≠ m + idx ∧ (D[j]).2.2 ≠ m + idx := by
    intro j hj
    have h0 : j ∉ (Finset.range D.length).filter (fun j =>
        if hj : j < D.length then (D[j]).2.1 = m + idx ∨ (D[j]).2.2 = m + idx else false) := by
      intro hm
      have := Finset.card_pos.mpr ⟨j, hm⟩
      unfold fanout at hdead; omega
    rw [Finset.mem_filter, Finset.mem_range] at h0
    simp only [hj, ↓reduceDIte, not_and, not_or] at h0
    exact h0 trivial
  set D' := eraseGate m D idx
  have hlenD' : D'.length = D.length - 1 := by
    simp only [D', eraseGate, List.length_append, List.length_take, List.length_map, List.length_drop]
    omega
  have hWFD' : WellFormed m D' := by
    intro j hj
    have hj_len : j < D.length - 1 := hlenD' ▸ hj
    simp only [D', eraseGate]
    have htk : (D.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
    by_cases hlt : j < idx
    · simp only [List.getElem_append_left (by rw [htk]; exact hlt), List.getElem_take]
      exact hWF j (by omega)
    · have hj1 : j + 1 < D.length := by omega
      have hsub : idx + 1 + (j - idx) = j + 1 := by omega
      rw [List.getElem_append_right (by rw [htk]; omega)]
      simp only [htk, List.getElem_map, List.getElem_drop, hsub]
      obtain ⟨ha, hb, hab⟩ := hWF (j + 1) hj1
      obtain ⟨hna, hnb⟩ := hnoRead (j + 1) hj1
      refine ⟨?_, ?_, ?_⟩
      · simp only [shiftW]; split_ifs <;> omega
      · simp only [shiftW]; split_ifs <;> omega
      · intro heq; simp only [shiftW] at heq; split_ifs at heq <;> omega
  refine ⟨hWFD', hlenD', ?_⟩
  intro x hx w hw hne
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hlt : w < m + idx
    · have hsh : shiftW (m + idx) w = w := by simp [shiftW, show ¬ m + idx < w by omega]
      rw [hsh]
      have h1 : D = D.take idx ++ D.drop idx := (List.take_append_drop idx D).symm
      have hlen1 : (evalBDag (D.take idx) x).length = m + idx := by
        rw [evalBDag_length, hx, List.length_take_of_le (Nat.le_of_lt hidx)]
      conv_lhs => simp only [D', eraseGate]
      rw [evalBDag_append, evalBDag_getD_lt _ (evalBDag (D.take idx) x) w (by rw [hlen1]; exact hlt)]
      conv_rhs => rw [h1]
      rw [evalBDag_append, evalBDag_getD_lt (D.drop idx) (evalBDag (D.take idx) x) w (by rw [hlen1]; exact hlt)]
    · have hgt : m + idx < w := by omega
      have hsh : shiftW (m + idx) w = w - 1 := by simp [shiftW, hgt]
      rw [hsh]
      let j := w - 1 - m
      have hjD' : j < D'.length := by omega
      have hj1 : j + 1 < D.length := by omega
      have hw1 : w - 1 = m + j := by omega
      have hw2 : w = m + (j + 1) := by omega
      rw [hw1, evalBDag_at_gate hWFD' x hx j hjD', hw2, evalBDag_at_gate hWF x hx (j + 1) hj1]
      have htk : (D.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
      have hge : idx ≤ j := by omega
      have hsub : idx + 1 + (j - idx) = j + 1 := by omega
      have hget : D'[j] = ((D[j + 1]).1, shiftW (m + idx) (D[j + 1]).2.1, shiftW (m + idx) (D[j + 1]).2.2) := by
        simp only [D', eraseGate]
        rw [List.getElem_append_right (by rw [htk]; exact hge)]
        simp only [htk, List.getElem_map, List.getElem_drop, hsub]
      rw [hget]
      obtain ⟨ha, hb, _⟩ := hWF (j + 1) hj1
      obtain ⟨hna, hnb⟩ := hnoRead (j + 1) hj1
      rw [ih (D[j + 1]).2.1 (by omega) (by omega) hna,
          ih (D[j + 1]).2.2 (by omega) (by omega) hnb]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (x : List Bool) : List Bool := gs.foldl step x

theorem run_len (gs : List Gate) : ∀ x : List Bool, (run gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [run]
  | cons g t ih =>
    intro x
    have h := ih (step x g)
    simp only [run, List.foldl_cons] at h ⊢
    rw [h]
    simp [step]
    omega

theorem run_get (gs : List Gate) :
    ∀ (x : List Bool) (i : ℕ), i < x.length → (run gs x).getD i false = x.getD i false := by
  induction gs with
  | nil => intro x i _; rfl
  | cons g t ih =>
    intro x i hi
    have h := ih (step x g) i (by simp [step]; omega)
    simp only [run, List.foldl_cons] at h ⊢
    rw [h]
    unfold step
    rw [List.getD_append _ _ _ _ hi]

theorem run_append (gs hs : List Gate) (x : List Bool) :
    run (gs ++ hs) x = run hs (run gs x) := by
  simp [run, List.foldl_append]

def Has (L : ℕ) (gs : List Gate) (F : List Bool → Bool) : Prop :=
  ∃ i, i < L + gs.length ∧ ∀ x : List Bool, x.length = L → (run gs x).getD i false = F x

theorem has_ext {L : ℕ} {gs : List Gate} {F : List Bool → Bool} (hs : List Gate)
    (h : Has L gs F) : Has L (gs ++ hs) F := by
  obtain ⟨i, hi, hF⟩ := h
  refine ⟨i, by simp; omega, fun x hx => ?_⟩
  rw [run_append, run_get hs (run gs x) i (by rw [run_len, hx]; exact hi)]
  exact hF x hx

theorem has_in (L a : ℕ) (gs : List Gate) (ha : a < L) : Has L gs (fun x => x.getD a false) := by
  refine ⟨a, by omega, fun x hx => ?_⟩
  exact run_get gs x a (by omega)

theorem has_gate {L : ℕ} (o : GateOp) (f : Bool → Bool → Bool) (ho : ∀ a b, o.eval [a, b] = f a b)
    {gs : List Gate} {F G : List Bool → Bool} (hF : Has L gs F) (hG : Has L gs G) :
    ∃ g : Gate, g.op = o ∧ g.inputs.length = 2 ∧ Has L (gs ++ [g]) (fun x => f (F x) (G x)) := by
  obtain ⟨i, _, hi⟩ := hF
  obtain ⟨j, _, hj⟩ := hG
  refine ⟨⟨o, [i, j]⟩, rfl, rfl, L + gs.length, by simp, fun x hx => ?_⟩
  have hl : (run gs x).length = L + gs.length := by rw [run_len, hx]
  rw [run_append]
  show (step (run gs x) ⟨o, [i, j]⟩).getD (L + gs.length) false = _
  unfold step
  rw [List.getD_append_right _ _ _ _ (by omega), hl]
  simp only [Nat.sub_self, List.map_cons, List.map_nil, List.getD_cons_zero, ho, hi x hx, hj x hx]

theorem fam {L : ℕ} (o : GateOp) (f : Bool → Bool → Bool) (ho : ∀ a b, o.eval [a, b] = f a b)
    (gs : List Gate) (P Q : ℕ → List Bool → Bool) :
    ∀ m : ℕ, (∀ a, a < m → Has L gs (P a)) → (∀ a, a < m → Has L gs (Q a)) →
      ∃ hs : List Gate, hs.length = m ∧ (∀ g ∈ hs, g.op = o ∧ g.inputs.length = 2) ∧
        ∀ a, a < m → Has L (gs ++ hs) (fun x => f (P a x) (Q a x)) := by
  intro m
  induction m with
  | zero => intro _ _; exact ⟨[], rfl, by simp, by intro a ha; omega⟩
  | succ m ih =>
    intro hP hQ
    obtain ⟨hs, hl, hg, hh⟩ := ih (fun a ha => hP a (by omega)) (fun a ha => hQ a (by omega))
    obtain ⟨g, go, gl, gh⟩ :=
      has_gate o f ho (has_ext hs (hP m (by omega))) (has_ext hs (hQ m (by omega)))
    refine ⟨hs ++ [g], by simp [hl], ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_append.1 hg' with h | h
      · exact hg g' h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        exact ⟨go, gl⟩
    · intro a ha
      rw [← List.append_assoc]
      by_cases h : a < m
      · exact has_ext [g] (hh a h)
      · have e : a = m := by omega
        subst e
        exact gh

theorem orAll {L : ℕ} (T : ℕ → List Bool → Bool) :
    ∀ (m : ℕ) (gs : List Gate), (∀ a, a < m + 1 → Has L gs (T a)) →
      ∃ hs : List Gate, hs.length = m ∧ (∀ g ∈ hs, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
        Has L (gs ++ hs) (fun x => (List.range (m + 1)).any (fun a => T a x)) := by
  intro m
  induction m with
  | zero =>
    intro gs h
    refine ⟨[], rfl, by simp, ?_⟩
    have e : (fun x => (List.range (0 + 1)).any (fun a => T a x)) = T 0 := by
      funext x; simp
    rw [e, List.append_nil]
    exact h 0 (by omega)
  | succ m ih =>
    intro gs h
    obtain ⟨hs, hl, hg, hh⟩ := ih gs (fun a ha => h a (by omega))
    obtain ⟨g, go, gl, gh⟩ :=
      has_gate GateOp.or (fun a b => a || b) (by intro a b; simp [GateOp.eval]) hh
        (has_ext hs (h (m + 1) (by omega)))
    refine ⟨hs ++ [g], by simp [hl], ?_, ?_⟩
    · intro g' hg'
      rcases List.mem_append.1 hg' with h' | h'
      · exact hg g' h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        subst h'
        exact ⟨go, gl⟩
    · have e : (fun x => (List.range (m + 1 + 1)).any (fun a => T a x)) =
          (fun x => (List.range (m + 1)).any (fun a => T a x) || T (m + 1) x) := by
        funext x
        rw [List.range_succ, List.any_append]
        simp
      rw [e, ← List.append_assoc]
      exact gh

theorem build {n m s : ℕ} (A : Fin n → Fin m → Bool) (gs : List Gate) (F : List Bool → Bool)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2)
    (hs : gs.length ≤ s) (h : Has (n + m) gs F) (hA : ∀ u v, F (oneEach u v) = A u v) :
    RepSizeAtMost A s := by
  obtain ⟨i, _, hF⟩ := h
  refine ⟨⟨gs, i⟩, ?_, hs, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := hm g hg
    refine ⟨?_, by omega⟩
    rcases h1 with h | h <;> simp [h]
  · intro u v
    have h1 := hF (oneEach u v) (by simp [oneEach])
    rw [← hA u v, ← h1]
    rfl

theorem xval {n m : ℕ} (u : Fin n) (v : Fin m) (a : ℕ) (ha : a < n) :
    (oneEach u v).getD a false = decide (a = u.val) := by
  unfold oneEach
  rw [List.getD_append _ _ _ _ (by simpa using ha)]
  simp [List.getD_eq_getElem?_getD, ha, Fin.ext_iff]

theorem yval {n m : ℕ} (u : Fin n) (v : Fin m) (b : ℕ) (hb : b < m) :
    (oneEach u v).getD (n + b) false = decide (b = v.val) := by
  unfold oneEach
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hb, Fin.ext_iff]

theorem andOp : ∀ a b : Bool, GateOp.and.eval [a, b] = (a && b) := by
  intro a b; simp [GateOp.eval]

theorem orOp : ∀ a b : Bool, GateOp.or.eval [a, b] = (a || b) := by
  intro a b; simp [GateOp.eval]


def sh (n h a : ℕ) : ℕ := if a + h < n then a + h else a + h - n

def Zf (n h a : ℕ) : List Bool → Bool :=
  fun x => x.getD a false || x.getD (n + sh n h a) false

def Of (n h j : ℕ) : List Bool → Bool :=
  fun x => Zf n h (sh n h (j + 1)) x || Zf n h (j + 1 + n - h) x

def Tf (n h a : ℕ) : List Bool → Bool :=
  fun x => Zf n h a x && (if a = 0 then Zf n h h else Of n h (a - 1)) x

theorem oddHas (n h : ℕ) (hn : n + 1 = 2 * h) (hh : 2 ≤ h) :
    ∃ gs : List Gate, gs.length = n + (h - 1) + h + (h - 1) ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      Has (n + n) gs (fun x => (List.range (h - 1 + 1)).any (fun a => Tf n h a x)) := by
  have shlt : ∀ a, a < n → sh n h a < n := by
    intro a ha; unfold sh; split_ifs <;> omega
  obtain ⟨g1, l1, m1, h1⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp []
    (fun a x => x.getD a false) (fun a x => x.getD (n + sh n h a) false) n
    (fun a ha => has_in _ _ _ (by omega))
    (fun a ha => has_in _ _ _ (by have := shlt a ha; omega))
  rw [List.nil_append] at h1
  have z1 : ∀ a, a < n → Has (n + n) g1 (Zf n h a) := h1
  obtain ⟨g2, l2, m2, h2⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp g1
    (fun j => Zf n h (sh n h (j + 1))) (fun j => Zf n h (j + 1 + n - h)) (h - 1)
    (fun j hj => z1 _ (shlt _ (by omega)))
    (fun j hj => z1 _ (by omega))
  have o2 : ∀ j, j < h - 1 → Has (n + n) (g1 ++ g2) (Of n h j) := h2
  obtain ⟨g3, l3, m3, h3⟩ := fam (L := n + n) GateOp.and (fun a b => a && b) andOp (g1 ++ g2)
    (fun a => Zf n h a) (fun a => if a = 0 then Zf n h h else Of n h (a - 1)) h
    (fun a ha => has_ext g2 (z1 a (by omega)))
    (fun a ha => by
      by_cases h0 : a = 0
      · rw [ite_eq_left h0]; exact has_ext g2 (z1 h (by omega))
      · rw [ite_eq_right h0]; exact o2 (a - 1) (by omega))
  have t3 : ∀ a, a < h - 1 + 1 → Has (n + n) (g1 ++ g2 ++ g3) (Tf n h a) :=
    fun a ha => h3 a (by omega)
  obtain ⟨g4, l4, m4, h4⟩ := orAll (L := n + n) (Tf n h) (h - 1) (g1 ++ g2 ++ g3) t3
  refine ⟨g1 ++ g2 ++ g3 ++ g4, by simp [l1, l2, l3, l4]; omega, ?_, h4⟩
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact ⟨Or.inr (m1 g hg).1, (m1 g hg).2⟩
  · exact ⟨Or.inr (m2 g hg).1, (m2 g hg).2⟩
  · exact ⟨Or.inl (m3 g hg).1, (m3 g hg).2⟩
  · exact ⟨Or.inr (m4 g hg).1, (m4 g hg).2⟩

theorem zIff (n h : ℕ) (u v : Fin n) (a : ℕ) (ha : a < n) (hs : sh n h a < n) :
    Zf n h a (oneEach u v) = true ↔ (a = u.val ∨ sh n h a = v.val) := by
  unfold Zf
  rw [xval u v a ha, yval u v _ hs]
  simp

theorem oddSem (n h : ℕ) (hn : n + 1 = 2 * h) (hh : 2 ≤ h) (u v : Fin n) :
    (List.range (h - 1 + 1)).any (fun a => Tf n h a (oneEach u v)) =
      decide (v.val = u.val ∨ v.val = (u.val + 1) % n) := by
  have shlt : ∀ a, a < n → sh n h a < n := by
    intro a ha; unfold sh; split_ifs <;> omega
  have hu := u.isLt
  have hv := v.isLt
  have hmod : (u.val + 1) % n = if u.val + 1 < n then u.val + 1 else 0 := by
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · have e : u.val + 1 = n := by omega
      rw [e, Nat.mod_self]
  have tI : ∀ a, a < h → (Tf n h a (oneEach u v) = true ↔
      ((a = u.val ∨ sh n h a = v.val) ∧
        (if a = 0 then (h = u.val ∨ sh n h h = v.val) else
          ((sh n h (a - 1 + 1) = u.val ∨ sh n h (sh n h (a - 1 + 1)) = v.val) ∨
            (a - 1 + 1 + n - h = u.val ∨ sh n h (a - 1 + 1 + n - h) = v.val))))) := by
    intro a ha
    unfold Tf
    rw [Bool.and_eq_true, zIff n h u v a (by omega) (shlt a (by omega))]
    by_cases h0 : a = 0
    · rw [ite_eq_left h0, ite_eq_left h0, zIff n h u v h (by omega) (shlt h (by omega))]
    · rw [ite_eq_right h0, ite_eq_right h0]
      unfold Of
      rw [Bool.or_eq_true, zIff n h u v _ (shlt _ (by omega)) (shlt _ (shlt _ (by omega))),
        zIff n h u v _ (by omega) (shlt _ (by omega))]
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, hmod]
  constructor
  · rintro ⟨a, ha, hT⟩
    rw [List.mem_range] at ha
    have hT' := (tI a (by omega)).1 hT
    obtain ⟨p1, p2⟩ := hT'
    unfold sh at p1 p2
    by_cases h0 : a = 0
    · rw [ite_eq_left h0] at p2
      split_ifs at p1 p2 ⊢ <;> omega
    · rw [ite_eq_right h0] at p2
      split_ifs at p1 p2 ⊢ <;> omega
  · intro hE
    have key : ∃ a, a < h ∧ ((a = u.val ∨ sh n h a = v.val) ∧
        (if a = 0 then (h = u.val ∨ sh n h h = v.val) else
          ((sh n h (a - 1 + 1) = u.val ∨ sh n h (sh n h (a - 1 + 1)) = v.val) ∨
            (a - 1 + 1 + n - h = u.val ∨ sh n h (a - 1 + 1 + n - h) = v.val)))) := by
      by_cases hvu : v.val = u.val
      · by_cases c1 : u.val = 0
        · refine ⟨h - 1, by omega, ?_⟩
          rw [ite_eq_right (by omega)]
          unfold sh
          split_ifs <;> omega
        · by_cases c2 : u.val < h
          · refine ⟨u.val, by omega, ?_⟩
            rw [ite_eq_right (by omega)]
            unfold sh
            split_ifs <;> omega
          · by_cases c3 : u.val = h
            · refine ⟨0, by omega, ?_⟩
              rw [ite_eq_left rfl]
              unfold sh
              split_ifs <;> omega
            · refine ⟨u.val - h, by omega, ?_⟩
              rw [ite_eq_right (by omega)]
              unfold sh
              split_ifs <;> omega
      · have hv2 : v.val = if u.val + 1 < n then u.val + 1 else 0 := by
          rcases hE with h | h
          · exact absurd h hvu
          · exact h
        by_cases c1 : u.val = 0
        · refine ⟨0, by omega, ?_⟩
          rw [ite_eq_left rfl]
          unfold sh
          split_ifs at hv2 ⊢ <;> omega
        · by_cases c2 : u.val < h
          · refine ⟨u.val, by omega, ?_⟩
            rw [ite_eq_right (by omega)]
            unfold sh
            split_ifs at hv2 ⊢ <;> omega
          · obtain ⟨a, ha⟩ : ∃ a, a + h = u.val + 1 := ⟨u.val - h + 1, by omega⟩
            refine ⟨a, by omega, ?_⟩
            rw [ite_eq_right (by omega)]
            unfold sh
            split_ifs at hv2 ⊢ <;> omega
    obtain ⟨a, ha, hk⟩ := key
    exact ⟨a, List.mem_range.2 (by omega), (tI a ha).2 hk⟩

theorem oddMain (n : ℕ) (h3 : 3 ≤ n) (ho : n % 2 = 1) :
    RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n))
      ((5 * n - 1) / 2) := by
  obtain ⟨h, hn⟩ : ∃ h, n + 1 = 2 * h := ⟨(n + 1) / 2, by omega⟩
  obtain ⟨gs, gl, gm, gh⟩ := oddHas n h hn (by omega)
  refine build (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) gs
    (fun x => (List.range (h - 1 + 1)).any (fun a => Tf n h a x)) gm ?_ gh ?_
  · rw [gl]; omega
  · intro u v
    exact oddSem n h hn (by omega) u v

def w0 (n j : ℕ) : ℕ := if j = 0 then 0 else n - j

def N0f (n k j : ℕ) : List Bool → Bool :=
  fun x => x.getD (w0 n j) false || x.getD (n + (k + 1 - j)) false

def N1f (n k j : ℕ) : List Bool → Bool :=
  fun x => x.getD (k - j) false || x.getD (n + w0 n j) false

def O2 (n k j : ℕ) : List Bool → Bool :=
  fun x => (if j + 1 < k then N0f n k j else fun y => y.getD 0 false) x ||
    (if j + 1 < k then N0f n k (j + 1) else fun y => y.getD 1 false) x

def Te (n k a : ℕ) : List Bool → Bool :=
  fun x => (if a < k then N1f n k a else fun y => y.getD (n + 1) false) x &&
    (if a + 1 < k then O2 n k a else if a + 1 = k then N0f n k (k - 1) else O2 n k (k - 1)) x

theorem evenHas (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) :
    ∃ gs : List Gate, gs.length = k + k + k + (k + 1) + k ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      Has (n + n) gs (fun x => (List.range (k + 1)).any (fun a => Te n k a x)) := by
  have wlt : ∀ j, j < k → w0 n j < n := by
    intro j hj; unfold w0; split_ifs <;> omega
  obtain ⟨g1, l1, m1, h1⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp []
    (fun j x => x.getD (w0 n j) false) (fun j x => x.getD (n + (k + 1 - j)) false) k
    (fun j hj => has_in _ _ _ (by have := wlt j hj; omega))
    (fun j hj => has_in _ _ _ (by omega))
  rw [List.nil_append] at h1
  have a1 : ∀ j, j < k → Has (n + n) g1 (N0f n k j) := h1
  obtain ⟨g2, l2, m2, h2⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp g1
    (fun j x => x.getD (k - j) false) (fun j x => x.getD (n + w0 n j) false) k
    (fun j hj => has_in _ _ _ (by omega))
    (fun j hj => has_in _ _ _ (by have := wlt j hj; omega))
  have b2 : ∀ j, j < k → Has (n + n) (g1 ++ g2) (N1f n k j) := h2
  have a2 : ∀ j, j < k → Has (n + n) (g1 ++ g2) (N0f n k j) := fun j hj => has_ext g2 (a1 j hj)
  obtain ⟨g3, l3, m3, h3⟩ := fam (L := n + n) GateOp.or (fun a b => a || b) orOp (g1 ++ g2)
    (fun j => if j + 1 < k then N0f n k j else fun y => y.getD 0 false)
    (fun j => if j + 1 < k then N0f n k (j + 1) else fun y => y.getD 1 false) k
    (fun j hj => by
      by_cases c : j + 1 < k
      · rw [ite_eq_left c]; exact a2 j hj
      · rw [ite_eq_right c]; exact has_in _ _ _ (by omega))
    (fun j hj => by
      by_cases c : j + 1 < k
      · rw [ite_eq_left c]; exact a2 (j + 1) c
      · rw [ite_eq_right c]; exact has_in _ _ _ (by omega))
  have o3 : ∀ j, j < k → Has (n + n) (g1 ++ g2 ++ g3) (O2 n k j) := h3
  have a3 : ∀ j, j < k → Has (n + n) (g1 ++ g2 ++ g3) (N0f n k j) := fun j hj => has_ext g3 (a2 j hj)
  have b3 : ∀ j, j < k → Has (n + n) (g1 ++ g2 ++ g3) (N1f n k j) := fun j hj => has_ext g3 (b2 j hj)
  obtain ⟨g4, l4, m4, h4⟩ := fam (L := n + n) GateOp.and (fun a b => a && b) andOp (g1 ++ g2 ++ g3)
    (fun a => if a < k then N1f n k a else fun y => y.getD (n + 1) false)
    (fun a => if a + 1 < k then O2 n k a else if a + 1 = k then N0f n k (k - 1) else O2 n k (k - 1))
    (k + 1)
    (fun a ha => by
      by_cases c : a < k
      · rw [ite_eq_left c]; exact b3 a c
      · rw [ite_eq_right c]; exact has_in _ _ _ (by omega))
    (fun a ha => by
      by_cases c : a + 1 < k
      · rw [ite_eq_left c]; exact o3 a (by omega)
      · rw [ite_eq_right c]
        by_cases d : a + 1 = k
        · rw [ite_eq_left d]; exact a3 (k - 1) (by omega)
        · rw [ite_eq_right d]; exact o3 (k - 1) (by omega))
  have t4 : ∀ a, a < k + 1 → Has (n + n) (g1 ++ g2 ++ g3 ++ g4) (Te n k a) := h4
  obtain ⟨g5, l5, m5, h5⟩ := orAll (L := n + n) (Te n k) k (g1 ++ g2 ++ g3 ++ g4) t4
  refine ⟨g1 ++ g2 ++ g3 ++ g4 ++ g5, by simp [l1, l2, l3, l4, l5]; omega, ?_, h5⟩
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with (((hg | hg) | hg) | hg) | hg
  · exact ⟨Or.inr (m1 g hg).1, (m1 g hg).2⟩
  · exact ⟨Or.inr (m2 g hg).1, (m2 g hg).2⟩
  · exact ⟨Or.inr (m3 g hg).1, (m3 g hg).2⟩
  · exact ⟨Or.inl (m4 g hg).1, (m4 g hg).2⟩
  · exact ⟨Or.inr (m5 g hg).1, (m5 g hg).2⟩

theorem n0Iff (n k : ℕ) (u v : Fin n) (j : ℕ) (h1 : w0 n j < n) (h2 : k + 1 - j < n) :
    N0f n k j (oneEach u v) = true ↔ (w0 n j = u.val ∨ k + 1 - j = v.val) := by
  unfold N0f
  rw [xval u v _ h1, yval u v _ h2]
  simp

theorem n1Iff (n k : ℕ) (u v : Fin n) (j : ℕ) (h1 : k - j < n) (h2 : w0 n j < n) :
    N1f n k j (oneEach u v) = true ↔ (k - j = u.val ∨ w0 n j = v.val) := by
  unfold N1f
  rw [xval u v _ h1, yval u v _ h2]
  simp

theorem teA (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) (u v : Fin n) (a : ℕ) (ha : a + 1 < k) :
    Te n k a (oneEach u v) = true ↔
      ((k - a = u.val ∨ w0 n a = v.val) ∧
        ((w0 n a = u.val ∨ k + 1 - a = v.val) ∨ (w0 n (a + 1) = u.val ∨ k + 1 - (a + 1) = v.val))) := by
  have wlt : ∀ j, j < k → w0 n j < n := by
    intro j hj; unfold w0; split_ifs <;> omega
  unfold Te
  rw [ite_eq_left (show a < k by omega), ite_eq_left ha]
  unfold O2
  rw [ite_eq_left ha, ite_eq_left ha, Bool.and_eq_true, Bool.or_eq_true,
    n1Iff n k u v a (by omega) (wlt a (by omega)),
    n0Iff n k u v a (wlt a (by omega)) (by omega),
    n0Iff n k u v (a + 1) (wlt _ (by omega)) (by omega)]

theorem teB (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) (u v : Fin n) (a : ℕ) (ha : a + 1 = k) :
    Te n k a (oneEach u v) = true ↔
      ((k - a = u.val ∨ w0 n a = v.val) ∧ (w0 n (k - 1) = u.val ∨ k + 1 - (k - 1) = v.val)) := by
  have wlt : ∀ j, j < k → w0 n j < n := by
    intro j hj; unfold w0; split_ifs <;> omega
  unfold Te
  rw [ite_eq_left (show a < k by omega), ite_eq_right (show ¬ a + 1 < k by omega), ite_eq_left ha,
    Bool.and_eq_true, n1Iff n k u v a (by omega) (wlt a (by omega)),
    n0Iff n k u v (k - 1) (wlt _ (by omega)) (by omega)]

theorem teC (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) (u v : Fin n) :
    Te n k k (oneEach u v) = true ↔ (1 = v.val ∧ (0 = u.val ∨ 1 = u.val)) := by
  unfold Te
  rw [ite_eq_right (show ¬ k < k by omega), ite_eq_right (show ¬ k + 1 < k by omega),
    ite_eq_right (show ¬ k + 1 = k by omega)]
  unfold O2
  rw [ite_eq_right (show ¬ k - 1 + 1 < k by omega), ite_eq_right (show ¬ k - 1 + 1 < k by omega),
    Bool.and_eq_true, Bool.or_eq_true, yval u v 1 (by omega), xval u v 0 (by omega),
    xval u v 1 (by omega)]
  simp

theorem evenSem (n k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k) (u v : Fin n) :
    (List.range (k + 1)).any (fun a => Te n k a (oneEach u v)) =
      decide (v.val = u.val ∨ v.val = (u.val + 1) % n) := by
  have hu := u.isLt
  have hv := v.isLt
  have hmod : (u.val + 1) % n = if u.val + 1 < n then u.val + 1 else 0 := by
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · have e : u.val + 1 = n := by omega
      rw [e, Nat.mod_self]
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq, hmod]
  constructor
  · rintro ⟨a, ha, hT⟩
    rw [List.mem_range] at ha
    by_cases c1 : a + 1 < k
    · have p := (teA n k hn hk u v a c1).1 hT
      unfold w0 at p
      split_ifs at p ⊢ <;> first | omega | (exfalso; assumption)
    · by_cases c2 : a + 1 = k
      · have p := (teB n k hn hk u v a c2).1 hT
        unfold w0 at p
        split_ifs at p ⊢ <;> omega
      · have e : a = k := by omega
        subst e
        have p := (teC n a hn hk u v).1 hT
        split_ifs <;> omega
  · intro hE
    by_cases hvu : v.val = u.val
    · by_cases c0 : u.val = 0
      · refine ⟨0, List.mem_range.2 (by omega), (teA n k hn hk u v 0 (by omega)).2 ?_⟩
        unfold w0; split_ifs <;> omega
      · by_cases c1 : u.val = 1
        · exact ⟨k, List.mem_range.2 (by omega), (teC n k hn hk u v).2 (by omega)⟩
        · by_cases c2 : u.val ≤ k
          · obtain ⟨a, ha⟩ : ∃ a, a + u.val = k := ⟨k - u.val, by omega⟩
            refine ⟨a, List.mem_range.2 (by omega), (teA n k hn hk u v a (by omega)).2 ?_⟩
            unfold w0; split_ifs <;> omega
          · obtain ⟨a, ha⟩ : ∃ a, a + u.val = n := ⟨n - u.val, by omega⟩
            by_cases c3 : a + 1 < k
            · refine ⟨a, List.mem_range.2 (by omega), (teA n k hn hk u v a c3).2 ?_⟩
              unfold w0; split_ifs <;> omega
            · refine ⟨a, List.mem_range.2 (by omega), (teB n k hn hk u v a (by omega)).2 ?_⟩
              unfold w0; split_ifs <;> omega
    · have hv2 : v.val = if u.val + 1 < n then u.val + 1 else 0 := by
        rcases hE with h | h
        · exact absurd h hvu
        · exact h
      by_cases c0 : u.val = 0
      · refine ⟨k, List.mem_range.2 (by omega), (teC n k hn hk u v).2 ?_⟩
        split_ifs at hv2 <;> omega
      · by_cases c1 : u.val = 1
        · refine ⟨k - 1, List.mem_range.2 (by omega), (teB n k hn hk u v (k - 1) (by omega)).2 ?_⟩
          unfold w0; split_ifs at hv2 ⊢ <;> omega
        · by_cases c2 : u.val ≤ k
          · obtain ⟨a, ha⟩ : ∃ a, a + u.val = k := ⟨k - u.val, by omega⟩
            refine ⟨a, List.mem_range.2 (by omega), (teA n k hn hk u v a (by omega)).2 ?_⟩
            unfold w0; split_ifs at hv2 ⊢ <;> omega
          · obtain ⟨a, ha⟩ : ∃ a, a + u.val + 1 = n := ⟨n - 1 - u.val, by omega⟩
            refine ⟨a, List.mem_range.2 (by omega), (teA n k hn hk u v a (by omega)).2 ?_⟩
            unfold w0; split_ifs at hv2 ⊢ <;> first | omega | (exfalso; assumption)

theorem evenMain (n : ℕ) (h4 : 4 ≤ n) (he : n % 2 = 0) :
    RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n))
      ((5 * n + 2) / 2) := by
  obtain ⟨k, hn⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  obtain ⟨gs, gl, gm, gh⟩ := evenHas n k hn (by omega)
  refine build (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) gs
    (fun x => (List.range (k + 1)).any (fun a => Te n k a x)) gm ?_ gh ?_
  · rw [gl]; omega
  · intro u v
    exact evenSem n k hn (by omega) u v

theorem both (n : ℕ) (h3 : 3 ≤ n) :
    RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n))
      (5 * n / 2 + (n + 1) % 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have e : 5 * n / 2 + (n + 1) % 2 = (5 * n + 2) / 2 := by omega
    rw [e]
    exact evenMain n (by omega) h
  · have e : 5 * n / 2 + (n + 1) % 2 = (5 * n - 1) / 2 := by omega
    rw [e]
    exact oddMain n h3 h

def vl (D : BDag) (x : List Bool) (w : ℕ) : Bool := (evalBDag D x).getD w false

theorem vl_in {m : ℕ} (D : BDag) (x : List Bool) (hx : x.length = m) (w : ℕ) (hw : w < m) :
    vl D x w = x.getD w false := by
  unfold vl
  exact evalBDag_getD_lt D x w (by omega)

theorem vl_gate {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x : List Bool) (hx : x.length = m)
    (j : ℕ) (hj : j < D.length) :
    vl D x (m + j) = evalOp (D[j]).1 (vl D x (D[j]).2.1) (vl D x (D[j]).2.2) := by
  unfold vl
  exact evalBDag_at_gate hWF x hx j hj

theorem vl_mono (D : BDag) (x y : List Bool) (hlen : x.length = y.length)
    (hle : ∀ i, x.getD i false = true → y.getD i false = true) (w : ℕ)
    (h : vl D x w = true) : vl D y w = true := by
  unfold vl at h ⊢
  exact evalBDag_mono D x y hlen hle w h

theorem vl_congr (D : BDag) (x y : List Bool) (hlen : x.length = y.length)
    (he : ∀ i, x.getD i false = y.getD i false) (w : ℕ) : vl D x w = vl D y w := by
  rw [Bool.eq_iff_iff]
  constructor
  · exact vl_mono D x y hlen (fun i h => by rw [← he i]; exact h) w
  · exact vl_mono D y x hlen.symm (fun i h => by rw [he i]; exact h) w

inductive Reach (m : ℕ) (D : BDag) : ℕ → ℕ → Prop
  | refl (w : ℕ) : Reach m D w w
  | step {a w : ℕ} (j : ℕ) (hj : j < D.length) (hor : (D[j]).1 = false)
      (hrd : (D[j]).2.1 = w ∨ (D[j]).2.2 = w) (h : Reach m D a w) : Reach m D a (m + j)

theorem reach_inv {m : ℕ} {D : BDag} {a x : ℕ} (h : Reach m D a x) :
    x = a ∨ ∃ j, ∃ hj : j < D.length, x = m + j ∧ (D[j]).1 = false ∧
      (Reach m D a (D[j]).2.1 ∨ Reach m D a (D[j]).2.2) := by
  cases h with
  | refl => exact Or.inl rfl
  | step j hj hor hrd h' =>
    refine Or.inr ⟨j, hj, rfl, hor, ?_⟩
    rcases hrd with e | e
    · exact Or.inl (e ▸ h')
    · exact Or.inr (e ▸ h')

theorem reach_le {m : ℕ} {D : BDag} (hWF : WellFormed m D) {a x : ℕ} (h : Reach m D a x) :
    a ≤ x := by
  induction h with
  | refl => exact le_rfl
  | step j hj hor hrd h' ih =>
    obtain ⟨h1, h2, _⟩ := hWF j hj
    rcases hrd with e | e <;> omega

theorem reach_true {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x : List Bool) (hx : x.length = m)
    {a w : ℕ} (h : Reach m D a w) (ha : vl D x a = true) : vl D x w = true := by
  induction h with
  | refl => exact ha
  | step j hj hor hrd h' ih =>
    rw [vl_gate hWF x hx j hj, hor]
    simp only [evalOp, Bool.false_eq_true, ite_false, Bool.or_eq_true]
    rcases hrd with e | e
    · exact Or.inl (e ▸ ih)
    · exact Or.inr (e ▸ ih)

theorem reach_trans1 {m : ℕ} {D : BDag} {w x : ℕ} (j : ℕ) (hj : j < D.length)
    (hor : (D[j]).1 = false) (hrd : (D[j]).2.1 = w ∨ (D[j]).2.2 = w)
    (h : Reach m D (m + j) x) : Reach m D w x := by
  generalize hg : m + j = g at h
  induction h with
  | refl => subst hg; exact Reach.step j hj hor hrd (Reach.refl w)
  | step j' hj' hor' hrd' h' ih => exact Reach.step j' hj' hor' hrd' ih

theorem reach_first {m : ℕ} {D : BDag} {w x : ℕ} (h : Reach m D w x) :
    x = w ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = false ∧
      ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧ Reach m D (m + j) x := by
  induction h with
  | refl => exact Or.inl rfl
  | step j hj hor hrd h' ih =>
    rcases ih with e | ⟨j', hj', hor', hrd', hr'⟩
    · subst e
      exact Or.inr ⟨j, hj, hor, hrd, Reach.refl _⟩
    · exact Or.inr ⟨j', hj', hor', hrd', Reach.step j hj hor hrd hr'⟩

theorem diffP {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false) :
    ∀ w, w < m + D.length → vl D x w ≠ vl D y w →
      Reach m D a w ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D x (m + j) ≠ vl D y (m + j) ∧ Reach m D (m + j) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hne
    by_cases hwm : w < m
    · rw [vl_in D x hx w hwm, vl_in D y hy w hwm] at hne
      by_cases hwa : w = a
      · subst hwa; exact Or.inl (Reach.refl _)
      · exact absurd (hag w hwm hwa) hne
    · obtain ⟨j, rfl⟩ : ∃ j, w = m + j := ⟨w - m, by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨h1, h2, _⟩ := hWF j hj
      cases hop : (D[j]).1 with
      | true => exact Or.inr ⟨j, hj, hop, hne, Reach.refl _⟩
      | false =>
        rw [vl_gate hWF x hx j hj, vl_gate hWF y hy j hj, hop] at hne
        simp only [evalOp, Bool.false_eq_true, ite_false] at hne
        by_cases hp : vl D x (D[j]).2.1 = vl D y (D[j]).2.1
        · have hq : vl D x (D[j]).2.2 ≠ vl D y (D[j]).2.2 := by
            intro hq; apply hne; rw [hp, hq]
          rcases ih _ (by omega) (by omega) hq with r | ⟨j', hj', hop', hne', r⟩
          · exact Or.inl (Reach.step j hj hop (Or.inr rfl) r)
          · exact Or.inr ⟨j', hj', hop', hne', Reach.step j hj hop (Or.inr rfl) r⟩
        · rcases ih _ (by omega) (by omega) hp with r | ⟨j', hj', hop', hne', r⟩
          · exact Or.inl (Reach.step j hj hop (Or.inl rfl) r)
          · exact Or.inr ⟨j', hj', hop', hne', Reach.step j hj hop (Or.inl rfl) r⟩

theorem diffOut {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false)
    (hle : ∀ i, y.getD i false = true → x.getD i false = true)
    (out : ℕ) (hout : out < m + D.length) (h1 : vl D x out = true) (h0 : vl D y out = false) :
    Reach m D a out ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧ vl D x (m + j) = true ∧
      ((Reach m D a (D[j]).2.1 ∧ vl D y (D[j]).2.1 = false ∧
          (vl D y (D[j]).2.2 = true ∨ Reach m D a (D[j]).2.2)) ∨
        (Reach m D a (D[j]).2.2 ∧ vl D y (D[j]).2.2 = false ∧
          (vl D y (D[j]).2.1 = true ∨ Reach m D a (D[j]).2.1))) := by
  classical
  have hne : vl D x out ≠ vl D y out := by rw [h1, h0]; exact Bool.noConfusion
  rcases diffP hWF x y hx hy a hag out hout hne with r | hex
  · exact Or.inl r
  · right
    have hP : ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧ vl D x (m + j) ≠ vl D y (m + j) := by
      obtain ⟨j, hj, hop, hd, _⟩ := hex
      exact ⟨j, hj, hop, hd⟩
    obtain ⟨hj, hop, hd⟩ := Nat.find_spec hP
    have hmin : ∀ j', j' < Nat.find hP →
        ¬ ∃ hj : j' < D.length, (D[j']).1 = true ∧ vl D x (m + j') ≠ vl D y (m + j') :=
      fun j' h => Nat.find_min hP h
    generalize Nat.find hP = j0 at hj hop hd hmin
    obtain ⟨hw1, hw2, _⟩ := hWF j0 hj
    have hmo : ∀ w, vl D y w = true → vl D x w = true := fun w => vl_mono D y x (by omega) hle w
    have hxt : vl D x (m + j0) = true := by
      cases hc : vl D x (m + j0) with
      | true => rfl
      | false =>
        cases hc' : vl D y (m + j0) with
        | true => rw [hmo _ hc'] at hc; exact Bool.noConfusion hc
        | false => rw [hc, hc'] at hd; exact absurd rfl hd
    have hyf : vl D y (m + j0) = false := by
      cases hc' : vl D y (m + j0) with
      | false => rfl
      | true => rw [hxt, hc'] at hd; exact absurd rfl hd
    have hop' := hop
    rw [vl_gate hWF x hx j0 hj, hop] at hxt
    rw [vl_gate hWF y hy j0 hj, hop] at hyf
    simp only [evalOp, ite_true, Bool.and_eq_true] at hxt
    simp only [evalOp, ite_true, Bool.and_eq_false_iff] at hyf
    have key : ∀ r, r < m + j0 → vl D x r = true → vl D y r = false → Reach m D a r := by
      intro r hr hrx hry
      have hner : vl D x r ≠ vl D y r := by rw [hrx, hry]; exact Bool.noConfusion
      rcases diffP hWF x y hx hy a hag r (by omega) hner with r1 | ⟨j', hj', hopj, hdj, rj⟩
      · exact r1
      · have := reach_le hWF rj
        exact absurd ⟨hj', hopj, hdj⟩ (hmin j' (by omega))
    refine ⟨j0, hj, hop', ?_, ?_⟩
    · rw [vl_gate hWF x hx j0 hj, hop']
      simp only [evalOp, ite_true, Bool.and_eq_true]
      exact hxt
    · cases hp : vl D y (D[j0]).2.1 with
      | false =>
        left
        refine ⟨key _ hw1 hxt.1 hp, rfl, ?_⟩
        cases hq : vl D y (D[j0]).2.2 with
        | true => exact Or.inl rfl
        | false => exact Or.inr (key _ hw2 hxt.2 hq)
      | true =>
        right
        have hq : vl D y (D[j0]).2.2 = false := by
          rcases hyf with h | h
          · rw [hp] at h; exact Bool.noConfusion h
          · exact h
        exact ⟨key _ hw2 hxt.2 hq, hq, Or.inl rfl⟩

theorem alone {m : ℕ} {D : BDag} (hWF : WellFormed m D) (y : List Bool) (hy : y.length = m)
    (a : ℕ) (hya : ∀ i, i < m → y.getD i false = true → i = a)
    (hno : ∀ j, ∀ hj : j < D.length, (D[j]).1 = true →
      ¬ (Reach m D a (D[j]).2.1 ∧ Reach m D a (D[j]).2.2)) :
    ∀ w, w < m + D.length → vl D y w = true → Reach m D a w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    by_cases hwm : w < m
    · rw [vl_in D y hy w hwm] at hv
      rw [hya w hwm hv]
      exact Reach.refl _
    · obtain ⟨j, rfl⟩ : ∃ j, w = m + j := ⟨w - m, by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨h1, h2, _⟩ := hWF j hj
      rw [vl_gate hWF y hy j hj] at hv
      cases hop : (D[j]).1 with
      | true =>
        rw [hop] at hv
        simp only [evalOp, ite_true, Bool.and_eq_true] at hv
        exact absurd ⟨ih _ (by omega) (by omega) hv.1, ih _ (by omega) (by omega) hv.2⟩
          (hno j hj hop)
      | false =>
        rw [hop] at hv
        simp only [evalOp, Bool.false_eq_true, ite_false, Bool.or_eq_true] at hv
        rcases hv with h | h
        · exact Reach.step j hj hop (Or.inl rfl) (ih _ (by omega) (by omega) h)
        · exact Reach.step j hj hop (Or.inr rfl) (ih _ (by omega) (by omega) h)

def rdw (D : BDag) (out : ℕ) : Option (ℕ × Bool) → ℕ
  | none => out
  | some (j, b) => if b then (D.getD j (false, 0, 0)).2.2 else (D.getD j (false, 0, 0)).2.1

def okp (D : BDag) : Option (ℕ × Bool) → Prop
  | none => True
  | some (j, _) => j < D.length ∧ (D.getD j (false, 0, 0)).1 = true

def Dm (m : ℕ) (D : BDag) (out a : ℕ) (p : Option (ℕ × Bool)) : Prop :=
  okp D p ∧ Reach m D a (rdw D out p)

theorem getD_get (D : BDag) (j : ℕ) (hj : j < D.length) : D.getD j (false, 0, 0) = D[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem rdw_f (D : BDag) (out j : ℕ) (hj : j < D.length) :
    rdw D out (some (j, false)) = (D[j]).2.1 := by
  show (D.getD j (false, 0, 0)).2.1 = _
  rw [getD_get D j hj]

theorem rdw_t (D : BDag) (out j : ℕ) (hj : j < D.length) :
    rdw D out (some (j, true)) = (D[j]).2.2 := by
  show (D.getD j (false, 0, 0)).2.2 = _
  rw [getD_get D j hj]

theorem diffPos {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false)
    (hle : ∀ i, y.getD i false = true → x.getD i false = true)
    (out : ℕ) (hout : out < m + D.length) (h1 : vl D x out = true) (h0 : vl D y out = false) :
    ∃ p, Dm m D out a p ∧ vl D y (rdw D out p) = false ∧
      (p = none ∨ ∃ j b, p = some (j, b) ∧
        (vl D y (rdw D out (some (j, !b))) = true ∨ Dm m D out a (some (j, !b)))) := by
  rcases diffOut hWF x y hx hy a hag hle out hout h1 h0 with r | ⟨j, hj, hop, _, hc⟩
  · exact ⟨none, ⟨trivial, r⟩, h0, Or.inl rfl⟩
  · have hk : okp D (some (j, false)) := ⟨hj, by rw [getD_get D j hj]; exact hop⟩
    have hk' : okp D (some (j, true)) := ⟨hj, by rw [getD_get D j hj]; exact hop⟩
    rcases hc with ⟨r, hf, hm⟩ | ⟨r, hf, hm⟩
    · refine ⟨some (j, false), ⟨hk, by rw [rdw_f D out j hj]; exact r⟩,
        by rw [rdw_f D out j hj]; exact hf, Or.inr ⟨j, false, rfl, ?_⟩⟩
      show vl D y (rdw D out (some (j, true))) = true ∨ Dm m D out a (some (j, true))
      rcases hm with h | h
      · exact Or.inl (by rw [rdw_t D out j hj]; exact h)
      · exact Or.inr ⟨hk', by rw [rdw_t D out j hj]; exact h⟩
    · refine ⟨some (j, true), ⟨hk', by rw [rdw_t D out j hj]; exact r⟩,
        by rw [rdw_t D out j hj]; exact hf, Or.inr ⟨j, true, rfl, ?_⟩⟩
      show vl D y (rdw D out (some (j, false))) = true ∨ Dm m D out a (some (j, false))
      rcases hm with h | h
      · exact Or.inl (by rw [rdw_f D out j hj]; exact h)
      · exact Or.inr ⟨hk, by rw [rdw_f D out j hj]; exact h⟩

def inp (n : ℕ) (f : ℕ → Bool) : List Bool := (List.range (n + n)).map f

theorem inp_len (n : ℕ) (f : ℕ → Bool) : (inp n f).length = n + n := by simp [inp]

theorem inp_get (n : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (inp n f).getD i false = (decide (i < n + n) && f i) := by
  unfold inp
  by_cases h : i < n + n
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem one_len {n : ℕ} (u v : Fin n) : (oneEach u v).length = n + n := by simp [oneEach]

theorem one_get {n : ℕ} (u v : Fin n) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases h1 : i < n
  · rw [xval u v i h1]
    have : i ≠ n + v.val := by omega
    simp [this]
  · by_cases h2 : i < n + n
    · obtain ⟨b, rfl⟩ : ∃ b, i = n + b := ⟨i - n, by omega⟩
      rw [yval u v b (by omega)]
      have : n + b ≠ u.val := by omega
      simp [this]
    · rw [List.getD_eq_default _ _ (by rw [one_len]; omega)]
      have e1 : i ≠ u.val := by omega
      have e2 : i ≠ n + v.val := by omega
      simp [e1, e2]

def RepD {n : ℕ} (A : Fin n → Fin n → Bool) (D : BDag) (out : ℕ) : Prop :=
  WellFormed (n + n) D ∧ out < n + n + D.length ∧ ∀ u v, vl D (oneEach u v) out = A u v

theorem subsume {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (out : ℕ)
    (hout : out < n + n + D.length) (a a' : ℕ) (ha' : a' < n + n)
    (hsub : ∀ p, Dm (n + n) D out a p → Dm (n + n) D out a' p)
    (f : ℕ → Bool) (hfa' : f a' = true)
    (h1 : vl D (inp n (fun i => f i || decide (i = a))) out = true) :
    vl D (inp n f) out = true := by
  cases h0 : vl D (inp n f) out with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨p, hp, hpf, _⟩ := diffPos hWF (inp n (fun i => f i || decide (i = a))) (inp n f)
      (inp_len _ _) (inp_len _ _) a
      (by intro i hi hne; rw [inp_get, inp_get]; simp [hne])
      (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout h1 h0
    have hr := (hsub p hp).2
    have hv : vl D (inp n f) a' = true := by
      rw [vl_in D _ (inp_len _ _) a' ha', inp_get]
      simp [ha', hfa']
    rw [reach_true hWF (inp n f) (inp_len _ _) hr hv] at hpf
    exact Bool.noConfusion hpf

theorem antiRow {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (u u' : Fin n) (hsub : ∀ p, Dm (n + n) D out u.val p → Dm (n + n) D out u'.val p)
    (c : Fin n) (hA : A u c = true) : A u' c = true := by
  obtain ⟨hWF, hout, hrep⟩ := hR
  have h1 : vl D (inp n (fun i => (decide (i = u'.val ∨ i = n + c.val)) || decide (i = u.val))) out
      = true := by
    apply vl_mono D (oneEach u c) _ (by rw [one_len, inp_len]) _ out (by rw [hrep]; exact hA)
    intro i h
    rw [one_get] at h
    rw [inp_get]
    have hu := u.isLt
    have hc := c.isLt
    simp only [decide_eq_true_eq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rcases h with h | h
    · exact ⟨by omega, Or.inr h⟩
    · exact ⟨by omega, Or.inl (Or.inr h)⟩
  have h2 := subsume hWF out hout u.val u'.val (by have := u'.isLt; omega) hsub
    (fun i => decide (i = u'.val ∨ i = n + c.val)) (by simp) h1
  rw [← hrep u' c]
  rw [vl_congr D (oneEach u' c) (inp n (fun i => decide (i = u'.val ∨ i = n + c.val)))
    (by rw [one_len, inp_len]) _ out]
  · exact h2
  · intro i
    rw [one_get, inp_get]
    have hu := u'.isLt
    have hc := c.isLt
    by_cases hi : i < n + n
    · simp [hi]
    · have e1 : i ≠ u'.val := by omega
      have e2 : i ≠ n + c.val := by omega
      simp [hi, e1, e2]

theorem antiCol {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (v v' : Fin n)
    (hsub : ∀ p, Dm (n + n) D out (n + v.val) p → Dm (n + n) D out (n + v'.val) p)
    (r : Fin n) (hA : A r v = true) : A r v' = true := by
  obtain ⟨hWF, hout, hrep⟩ := hR
  have h1 : vl D (inp n (fun i => (decide (i = r.val ∨ i = n + v'.val)) ||
      decide (i = n + v.val))) out = true := by
    apply vl_mono D (oneEach r v) _ (by rw [one_len, inp_len]) _ out (by rw [hrep]; exact hA)
    intro i h
    rw [one_get] at h
    rw [inp_get]
    have hu := r.isLt
    have hc := v.isLt
    simp only [decide_eq_true_eq] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rcases h with h | h
    · exact ⟨by omega, Or.inl (Or.inl h)⟩
    · exact ⟨by omega, Or.inr h⟩
  have h2 := subsume hWF out hout (n + v.val) (n + v'.val) (by have := v'.isLt; omega) hsub
    (fun i => decide (i = r.val ∨ i = n + v'.val)) (by simp) h1
  rw [← hrep r v']
  rw [vl_congr D (oneEach r v') (inp n (fun i => decide (i = r.val ∨ i = n + v'.val)))
    (by rw [one_len, inp_len]) _ out]
  · exact h2
  · intro i
    rw [one_get, inp_get]
    have hu := r.isLt
    have hc := v'.isLt
    by_cases hi : i < n + n
    · simp [hi]
    · have e1 : i ≠ r.val := by omega
      have e2 : i ≠ n + v'.val := by omega
      simp [hi, e1, e2]

theorem one_inp {n : ℕ} (D : BDag) (u v : Fin n) (w : ℕ) :
    vl D (oneEach u v) w = vl D (inp n (fun i => decide (i = u.val ∨ i = n + v.val))) w := by
  apply vl_congr D _ _ (by rw [one_len, inp_len])
  intro i
  rw [one_get, inp_get]
  have hu := u.isLt
  have hc := v.isLt
  by_cases hi : i < n + n
  · simp [hi]
  · have e1 : i ≠ u.val := by omega
    have e2 : i ≠ n + v.val := by omega
    simp [hi, e1, e2]

theorem inp_mono (n : ℕ) (D : BDag) (f g : ℕ → Bool) (h : ∀ i, f i = true → g i = true) (w : ℕ)
    (hv : vl D (inp n f) w = true) : vl D (inp n g) w = true := by
  apply vl_mono D (inp n f) (inp n g) (by rw [inp_len, inp_len]) _ w hv
  intro i hi
  rw [inp_get] at hi ⊢
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

theorem noOutRow {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (u u1 : Fin n) (hne : u1 ≠ u) : ¬ Reach (n + n) D u.val out := by
  intro h
  obtain ⟨hWF, hout, hrep⟩ := hR
  apply hne
  apply hr u1 u
  intro c _
  rw [← hrep u c]
  apply reach_true hWF (oneEach u c) (one_len u c) h
  rw [vl_in D _ (one_len u c) u.val (by have := u.isLt; omega), one_get]
  simp

theorem noOutCol {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (v v1 : Fin n) (hne : v1 ≠ v) : ¬ Reach (n + n) D (n + v.val) out := by
  intro h
  obtain ⟨hWF, hout, hrep⟩ := hR
  apply hne
  apply hc v1 v
  intro r _
  rw [← hrep r v]
  apply reach_true hWF (oneEach r v) (one_len r v) h
  rw [vl_in D _ (one_len r v) (n + v.val) (by have := v.isLt; omega), one_get]
  simp

theorem adj {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hR : RepD A D out)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (u v v2 u1 : Fin n) (hv : v2 ≠ v) (hu1 : u1 ≠ u) (hA : A u v = true) (hA2 : A u v2 = true)
    (q1 q2 : Option (ℕ × Bool))
    (h1 : ∀ p, Dm (n + n) D out u.val p → p = q1)
    (h2 : ∀ p, Dm (n + n) D out (n + v.val) p → p = q2) : False := by
  have hR' := hR
  obtain ⟨hWF, hout, hrep⟩ := hR
  have hul := u.isLt
  have colF : ∀ w w' : Fin n, w' ≠ w →
      vl D (inp n (fun i => decide (i = n + w.val))) out = false := by
    intro w w' hne
    cases hcase : vl D (inp n (fun i => decide (i = n + w.val))) out with
    | false => rfl
    | true =>
      exfalso
      apply hne
      apply hc w' w
      intro r _
      rw [← hrep r w, one_inp]
      apply inp_mono n D _ _ _ out hcase
      intro i hi
      simp only [decide_eq_true_eq] at hi ⊢
      exact Or.inr hi
  have stepU : ∀ w w' : Fin n, w' ≠ w → A u w = true →
      ∃ j b, q1 = some (j, b) ∧ okp D (some (j, b)) ∧
        vl D (inp n (fun i => decide (i = n + w.val))) (rdw D out (some (j, !b))) = true := by
    intro w w' hne hAw
    have hx1 : vl D (inp n (fun i => decide (i = n + w.val) || decide (i = u.val))) out = true := by
      have h := hrep u w
      rw [hAw, one_inp] at h
      apply inp_mono n D _ _ _ out h
      intro i hi
      simp only [decide_eq_true_eq] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hi with hi | hi
      · exact Or.inr hi
      · exact Or.inl hi
    obtain ⟨p, hp, _, halt⟩ := diffPos hWF _ (inp n (fun i => decide (i = n + w.val)))
      (inp_len _ _) (inp_len _ _) u.val
      (by intro i hi hne'; rw [inp_get, inp_get]; simp [hne'])
      (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout hx1 (colF w w' hne)
    have hpq := h1 p hp
    rcases halt with hn | ⟨j, b, hjb, hm⟩
    · subst hn
      exact absurd hp.2 (noOutRow hR' hr u u1 hu1)
    · refine ⟨j, b, by rw [← hpq, hjb], by rw [← hjb]; exact hp.1, ?_⟩
      rcases hm with h | h
      · exact h
      · exfalso
        have e := h1 _ h
        rw [← hpq, hjb] at e
        cases b <;> simp at e
  obtain ⟨j, b, hq1, hok, hT1⟩ := stepU v2 v (Ne.symm hv) hA2
  obtain ⟨j', b', hq1', _, hT2'⟩ := stepU v v2 hv hA
  have hjj : (j', b') = (j, b) := by
    rw [hq1] at hq1'
    exact (Option.some.inj hq1').symm
  have hT2 : vl D (inp n (fun i => decide (i = n + v.val))) (rdw D out (some (j, !b))) = true := by
    have e1 : j' = j := congrArg Prod.fst hjj
    have e2 : b' = b := congrArg Prod.snd hjj
    rw [e1, e2] at hT2'
    exact hT2'
  have hj : j < D.length := hok.1
  have hand : (D[j]).1 = true := by
    have := hok.2
    rw [getD_get D j hj] at this
    exact this
  obtain ⟨hw1, hw2, _⟩ := hWF j hj
  have htlt : rdw D out (some (j, !b)) < n + n + D.length := by
    cases b
    · show rdw D out (some (j, true)) < _
      rw [rdw_t D out j hj]; omega
    · show rdw D out (some (j, false)) < _
      rw [rdw_f D out j hj]; omega
  have hreach : Reach (n + n) D (n + v.val) (rdw D out (some (j, !b))) := by
    apply alone hWF (inp n (fun i => decide (i = n + v.val))) (inp_len _ _) (n + v.val) _ _ _ htlt hT2
    · intro i hi hget
      rw [inp_get] at hget
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hget
      exact hget.2
    · intro j0 hj0 hop0 hboth
      have ea := h2 (some (j0, false)) ⟨⟨hj0, by rw [getD_get D j0 hj0]; exact hop0⟩,
        by rw [rdw_f D out j0 hj0]; exact hboth.1⟩
      have eb := h2 (some (j0, true)) ⟨⟨hj0, by rw [getD_get D j0 hj0]; exact hop0⟩,
        by rw [rdw_t D out j0 hj0]; exact hboth.2⟩
      rw [← eb] at ea
      simp at ea
  have hok2 : okp D (some (j, !b)) := ⟨hj, hok.2⟩
  have hq2 : q2 = some (j, !b) := (h2 (some (j, !b)) ⟨hok2, hreach⟩).symm
  apply hv
  apply (hc v v2 _).symm
  intro r hAr
  cases hcase : A r v2 with
  | true => rfl
  | false =>
    exfalso
    have hy0 : vl D (inp n (fun i => decide (i = r.val ∨ i = n + v2.val))) out = false := by
      rw [← one_inp, hrep, hcase]
    have hx1 : vl D (inp n (fun i => decide (i = r.val ∨ i = n + v2.val) ||
        decide (i = n + v.val))) out = true := by
      have h := hrep r v
      rw [hAr, one_inp] at h
      apply inp_mono n D _ _ _ out h
      intro i hi
      simp only [decide_eq_true_eq] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases hi with hi | hi
      · exact Or.inl (Or.inl hi)
      · exact Or.inr hi
    obtain ⟨p, hp, hpf, _⟩ := diffPos hWF _ (inp n (fun i => decide (i = r.val ∨ i = n + v2.val)))
      (inp_len _ _) (inp_len _ _) (n + v.val)
      (by intro i hi hne'; rw [inp_get, inp_get]; simp [hne'])
      (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout hx1 hy0
    rw [h2 p hp, hq2] at hpf
    have ht : vl D (inp n (fun i => decide (i = r.val ∨ i = n + v2.val)))
        (rdw D out (some (j, !b))) = true := by
      apply inp_mono n D _ _ _ _ hT1
      intro i hi
      simp only [decide_eq_true_eq] at hi ⊢
      exact Or.inr hi
    rw [ht] at hpf
    exact Bool.noConfusion hpf

theorem fan_one (D : BDag) (w j : ℕ) (hj : j < D.length)
    (h : (D[j]).2.1 = w ∨ (D[j]).2.2 = w) : 1 ≤ fanout D w := by
  unfold fanout
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, hj, ↓reduceDIte, true_and]
  exact h

theorem fan_two (D : BDag) (w j1 j2 : ℕ) (hj1 : j1 < D.length) (hj2 : j2 < D.length)
    (hne : j1 ≠ j2) (h1 : (D[j1]).2.1 = w ∨ (D[j1]).2.2 = w)
    (h2 : (D[j2]).2.1 = w ∨ (D[j2]).2.2 = w) : 2 ≤ fanout D w := by
  unfold fanout
  apply Finset.one_lt_card.mpr
  refine ⟨j1, ?_, j2, ?_, hne⟩
  · simp only [Finset.mem_filter, Finset.mem_range, hj1, ↓reduceDIte, true_and]
    exact h1
  · simp only [Finset.mem_filter, Finset.mem_range, hj2, ↓reduceDIte, true_and]
    exact h2

def IsMin {n : ℕ} (A : Fin n → Fin n → Bool) (D : BDag) (out : ℕ) : Prop :=
  RepD A D out ∧ ∀ D' out', RepD A D' out' → D.length ≤ D'.length

theorem minLast {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hM : IsMin A D out)
    (hge : n + n ≤ out) : out + 1 = n + n + D.length ∧ fanout D out = 0 := by
  obtain ⟨⟨hWF, hlt, hrep⟩, hmin⟩ := hM
  have hlast : out + 1 = n + n + D.length := by
    by_contra hne_last
    have hklt : out - (n + n) + 1 < D.length := by omega
    have hWF' : WellFormed (n + n) (D.take (out - (n + n) + 1)) := fun j hj => by
      have hj' : j < D.length := by simp only [List.length_take] at hj; omega
      have h := hWF j hj'
      simpa [List.getElem_take] using h
    have hR' : RepD A (D.take (out - (n + n) + 1)) out := by
      refine ⟨hWF', by simp only [List.length_take]; omega, fun u v => ?_⟩
      have h1 : D = D.take (out - (n + n) + 1) ++ D.drop (out - (n + n) + 1) :=
        (List.take_append_drop _ D).symm
      have hlen : (evalBDag (D.take (out - (n + n) + 1)) (oneEach u v)).length =
          n + n + (out - (n + n) + 1) := by
        rw [evalBDag_length, one_len, List.length_take_of_le (Nat.le_of_lt hklt)]
      have heq := hrep u v
      unfold vl at heq ⊢
      conv_lhs at heq => rw [h1]
      rw [evalBDag_append, evalBDag_getD_lt _ _ out (by rw [hlen]; omega)] at heq
      exact heq
    have := hmin _ out hR'
    simp only [List.length_take] at this
    omega
  refine ⟨hlast, ?_⟩
  by_contra hf
  have hpos : 0 < fanout D out := Nat.pos_of_ne_zero hf
  unfold fanout at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨hjl, hrd⟩ := hj
  simp only [hjl, ↓reduceDIte] at hrd
  obtain ⟨ha, hb, _⟩ := hWF j hjl
  rcases hrd with e | e <;> omega

theorem minLive {n : ℕ} {A : Fin n → Fin n → Bool} {D : BDag} {out : ℕ} (hM : IsMin A D out)
    (j : ℕ) (hj : j < D.length) (hne : n + n + j ≠ out) : 1 ≤ fanout D (n + n + j) := by
  by_contra h0
  have hdead : fanout D (n + n + j) = 0 := by omega
  obtain ⟨⟨hWF, hlt, hrep⟩, hmin⟩ := hM
  obtain ⟨hWF', hlen', hev'⟩ := eraseGate_spec (n + n) D hWF j hj hdead
  have hR' : RepD A (eraseGate (n + n) D j) (shiftW (n + n + j) out) := by
    refine ⟨hWF', ?_, fun u v => ?_⟩
    · rw [hlen']; simp only [shiftW]; split_ifs <;> omega
    · have := hev' (oneEach u v) (one_len u v) out hlt hne.symm
      unfold vl
      rw [this]
      exact hrep u v
  have := hmin _ _ hR'
  omega

theorem chain {m : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed m D)
    (hf0 : fanout D out = 0) :
    ∀ d w, m + D.length - w = d → w < m + D.length →
      (∃ p1 p2, p1 ≠ p2 ∧ Dm m D out w p1 ∧ Dm m D out w p2) →
      ∃ w', w' < m + D.length ∧ 2 ≤ fanout D w' ∧ ∀ p, Dm m D out w' p ↔ Dm m D out w p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hd hw ⟨p1, p2, hne, hp1, hp2⟩
    by_cases hf : 2 ≤ fanout D w
    · exact ⟨w, hw, hf, fun p => Iff.rfl⟩
    · have noRd : ∀ j, ∀ hj : j < D.length, ¬ ((D[j]).2.1 = out ∨ (D[j]).2.2 = out) := by
        intro j hj h
        have := fan_one D out j hj h
        omega
      have cls : ∀ p, Dm m D out w p → (p = none ∧ w = out) ∨
          ∃ j, ∃ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧
            (((D[j]).1 = true ∧ ∃ b, p = some (j, b) ∧ rdw D out p = w) ∨
              ((D[j]).1 = false ∧ Reach m D (m + j) (rdw D out p))) := by
        intro p hp
        rcases reach_first hp.2 with e | ⟨j, hj, hor, hrd, hr⟩
        · cases p with
          | none => exact Or.inl ⟨rfl, e.symm⟩
          | some jb =>
            obtain ⟨j, b⟩ := jb
            have hj : j < D.length := hp.1.1
            have hand : (D[j]).1 = true := by
              have := hp.1.2
              rw [getD_get D j hj] at this
              exact this
            refine Or.inr ⟨j, hj, ?_, Or.inl ⟨hand, b, rfl, e⟩⟩
            cases b
            · rw [rdw_f D out j hj] at e; exact Or.inl e
            · rw [rdw_t D out j hj] at e; exact Or.inr e
        · exact Or.inr ⟨j, hj, hrd, Or.inr ⟨hor, hr⟩⟩
      have notOut : w ≠ out := by
        intro hwo
        have allNone : ∀ p, Dm m D out w p → p = none := by
          intro p hp
          rcases cls p hp with ⟨e, _⟩ | ⟨j, hj, hrd, _⟩
          · exact e
          · rw [hwo] at hrd
            exact absurd hrd (noRd j hj)
        exact hne ((allNone p1 hp1).trans (allNone p2 hp2).symm)
      have rd : ∀ p, Dm m D out w p →
          ∃ j, ∃ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧
            (((D[j]).1 = true ∧ ∃ b, p = some (j, b) ∧ rdw D out p = w) ∨
              ((D[j]).1 = false ∧ Reach m D (m + j) (rdw D out p))) := by
        intro p hp
        rcases cls p hp with ⟨_, e⟩ | h
        · exact absurd e notOut
        · exact h
      obtain ⟨j1, hj1, hrd1, hk1⟩ := rd p1 hp1
      have uniq : ∀ j, ∀ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) → j = j1 := by
        intro j hj hrdj
        by_contra hjne
        exact hf (fan_two D w j j1 hj hj1 hjne hrdj hrd1)
      obtain ⟨hw1, hw2, hdist⟩ := hWF j1 hj1
      cases hop : (D[j1]).1 with
      | true =>
        exfalso
        rcases hk1 with ⟨_, b1, e1, r1⟩ | ⟨hfalse, _⟩
        · obtain ⟨j2, hj2, hrd2, hk2⟩ := rd p2 hp2
          have e := uniq j2 hj2 hrd2
          subst e
          rcases hk2 with ⟨_, b2, e2, r2⟩ | ⟨hfalse, _⟩
          · rw [e1] at r1
            rw [e2] at r2
            have hb : b1 ≠ b2 := by
              intro hb
              apply hne
              rw [e1, e2, hb]
            cases b1 <;> cases b2
            · exact hb rfl
            · rw [rdw_f D out j2 hj1] at r1
              rw [rdw_t D out j2 hj1] at r2
              exact hdist (r1.trans r2.symm)
            · rw [rdw_t D out j2 hj1] at r1
              rw [rdw_f D out j2 hj1] at r2
              exact hdist (r2.trans r1.symm)
            · exact hb rfl
          · rw [hop] at hfalse
            exact Bool.noConfusion hfalse
        · rw [hop] at hfalse
          exact Bool.noConfusion hfalse
      | false =>
        have hiff : ∀ p, Dm m D out w p ↔ Dm m D out (m + j1) p := by
          intro p
          constructor
          · intro hp
            obtain ⟨j, hj, hrdj, hk⟩ := rd p hp
            have e := uniq j hj hrdj
            subst e
            rcases hk with ⟨htrue, _⟩ | ⟨_, hr⟩
            · rw [hop] at htrue
              exact Bool.noConfusion htrue
            · exact ⟨hp.1, hr⟩
          · intro hp
            exact ⟨hp.1, reach_trans1 j1 hj1 hop hrd1 hp.2⟩
        have hwlt : w < m + j1 := by rcases hrd1 with e | e <;> omega
        obtain ⟨w', hw', hf', hi'⟩ := ih (m + D.length - (m + j1)) (by omega) (m + j1) rfl
          (by omega) ⟨p1, p2, hne, (hiff p1).1 hp1, (hiff p2).1 hp2⟩
        exact ⟨w', hw', hf', fun p => (hi' p).trans (hiff p).symm⟩

theorem single {m : ℕ} {D : BDag} {out a : ℕ}
    (h : ¬ ∃ p1 p2, p1 ≠ p2 ∧ Dm m D out a p1 ∧ Dm m D out a p2) :
    ∃ q, ∀ p, Dm m D out a p → p = q := by
  classical
  by_cases he : ∃ q, Dm m D out a q
  · obtain ⟨q, hq⟩ := he
    refine ⟨q, fun p hp => ?_⟩
    by_contra hne
    exact h ⟨p, q, hne, hp, hq⟩
  · exact ⟨none, fun p hp => absurd ⟨p, hp⟩ he⟩

theorem fanBound {m : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed m D) (hout : out < m + D.length)
    (hpos : ∀ w, w < m + D.length → w ≠ out → 1 ≤ fanout D w) :
    ((Finset.range (m + D.length)).filter (fun w => 2 ≤ fanout D w)).card + (m + D.length - 1)
      ≤ 2 * D.length := by
  have hsum := sum_fanout m D hWF
  have h1 : ∑ w ∈ Finset.range (m + D.length),
      ((if 2 ≤ fanout D w then 1 else 0) + (if w ≠ out then 1 else 0)) ≤
      ∑ w ∈ Finset.range (m + D.length), fanout D w := by
    apply Finset.sum_le_sum
    intro w hw
    rw [Finset.mem_range] at hw
    by_cases ho : w = out
    · split_ifs <;> omega
    · have := hpos w hw ho
      split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, hsum] at h1
  have h2 : ((Finset.range (m + D.length)).filter (fun w => w ≠ out)).card = m + D.length - 1 := by
    rw [Finset.filter_ne' (Finset.range (m + D.length)) out,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hout), Finset.card_range]
  rw [h2] at h1
  exact h1

def NS (m : ℕ) (D : BDag) (out a : ℕ) : Prop :=
  ∃ p1 p2, p1 ≠ p2 ∧ Dm m D out a p1 ∧ Dm m D out a p2

theorem coreCover {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (D : BDag) (out : ℕ) (hM : IsMin A D out) :
    ∃ R C : Finset (Fin n), (∀ u v, A u v = true → u ∈ R ∨ v ∈ C) ∧
      n + n + R.card ≤ D.length + 1 ∧ n + n + C.card ≤ D.length + 1 := by
  classical
  have hR := hM.1
  obtain ⟨hWF, hout, hrep⟩ := hM.1
  have other : ∀ x : Fin n, ∃ x1 : Fin n, x1 ≠ x := by
    intro x
    by_cases hx : x.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
  have hge : n + n ≤ out := by
    by_contra hlt
    by_cases h1 : out < n
    · obtain ⟨u1, hu1⟩ := other ⟨out, h1⟩
      exact noOutRow hR hr ⟨out, h1⟩ u1 hu1 (Reach.refl _)
    · obtain ⟨v1, hv1⟩ := other ⟨out - n, by omega⟩
      apply noOutCol hR hc ⟨out - n, by omega⟩ v1 hv1
      have e : n + (out - n) = out := by omega
      show Reach (n + n) D (n + (out - n)) out
      rw [e]
      exact Reach.refl _
  obtain ⟨hlast, hf0⟩ := minLast hM hge
  have dmEmpty : ∀ a, a < n + n → fanout D a = 0 → ∀ p, ¬ Dm (n + n) D out a p := by
    intro a ha hfa p hp
    have noRd : ∀ j, ∀ hj : j < D.length, ¬ ((D[j]).2.1 = a ∨ (D[j]).2.2 = a) := by
      intro j hj h
      have := fan_one D a j hj h
      omega
    rcases reach_first hp.2 with e | ⟨j, hj, _, hrd, _⟩
    · cases p with
      | none =>
        have e' : out = a := e
        omega
      | some jb =>
        obtain ⟨j, b⟩ := jb
        have hj : j < D.length := hp.1.1
        cases b
        · rw [rdw_f D out j hj] at e; exact noRd j hj (Or.inl e)
        · rw [rdw_t D out j hj] at e; exact noRd j hj (Or.inr e)
    · exact noRd j hj hrd
  have hpos : ∀ w, w < n + n + D.length → w ≠ out → 1 ≤ fanout D w := by
    intro w hw hwo
    by_cases hwi : w < n + n
    · by_contra hz
      have hz' : fanout D w = 0 := by omega
      by_cases h1 : w < n
      · obtain ⟨u1, hu1⟩ := other ⟨w, h1⟩
        exact hu1 (hr ⟨w, h1⟩ u1 (fun c hA => antiRow hR ⟨w, h1⟩ u1
          (fun p hp => absurd hp (dmEmpty w hwi hz' p)) c hA)).symm
      · obtain ⟨v1, hv1⟩ := other ⟨w - n, by omega⟩
        have e : n + (w - n) = w := by omega
        exact hv1 (hc ⟨w - n, by omega⟩ v1 (fun r hA => antiCol hR ⟨w - n, by omega⟩ v1
          (fun p hp => by
            have hp' : Dm (n + n) D out (n + (w - n)) p := hp
            rw [e] at hp'
            exact absurd hp' (dmEmpty w hwi hz' p)) r hA)).symm
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
      exact minLive hM j (by omega) hwo
  have hB := fanBound hWF hout hpos
  have hchain : ∀ a, a < n + n → NS (n + n) D out a →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ fanout D w') ∧
        ∀ p, Dm (n + n) D out w' p ↔ Dm (n + n) D out a p := by
    intro a ha h
    obtain ⟨w', h1, h2', h3⟩ := chain hWF hf0 _ a rfl (by omega) h
    exact ⟨w', ⟨h1, h2'⟩, h3⟩
  have hchR : ∀ u : Fin n, NS (n + n) D out u.val →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ fanout D w') ∧
        ∀ p, Dm (n + n) D out w' p ↔ Dm (n + n) D out u.val p :=
    fun u h => hchain u.val (by have := u.isLt; omega) h
  have hchC : ∀ v : Fin n, NS (n + n) D out (n + v.val) →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ fanout D w') ∧
        ∀ p, Dm (n + n) D out w' p ↔ Dm (n + n) D out (n + v.val) p :=
    fun v h => hchain (n + v.val) (by have := v.isLt; omega) h
  choose! gR hgR using hchR
  choose! gC hgC using hchC
  have hrows : (Finset.univ.filter (fun u : Fin n => NS (n + n) D out u.val)).card ≤
      ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ fanout D w)).card := by
    apply Finset.card_le_card_of_injOn gR
    · intro u hu
      have hu' : NS (n + n) D out u.val := by simpa using hu
      have := (hgR u hu').1
      simpa using this
    · intro u hu u' hu' he
      have h1 : NS (n + n) D out u.val := by simpa using hu
      have h1' : NS (n + n) D out u'.val := by simpa using hu'
      have s1 := (hgR u h1).2
      have s2 := (hgR u' h1').2
      rw [he] at s1
      exact hr u u' (fun c hA => antiRow hR u u' (fun p hp => (s2 p).1 ((s1 p).2 hp)) c hA)
  have hcols : (Finset.univ.filter (fun v : Fin n => NS (n + n) D out (n + v.val))).card ≤
      ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ fanout D w)).card := by
    apply Finset.card_le_card_of_injOn gC
    · intro v hv
      have hv' : NS (n + n) D out (n + v.val) := by simpa using hv
      have := (hgC v hv').1
      simpa using this
    · intro v hv v' hv' he
      have h1 : NS (n + n) D out (n + v.val) := by simpa using hv
      have h1' : NS (n + n) D out (n + v'.val) := by simpa using hv'
      have s1 := (hgC v h1).2
      have s2 := (hgC v' h1').2
      rw [he] at s1
      exact hc v v' (fun r hA => antiCol hR v v' (fun p hp => (s2 p).1 ((s1 p).2 hp)) r hA)
  have hdich : ∀ u v : Fin n, A u v = true →
      NS (n + n) D out u.val ∨ NS (n + n) D out (n + v.val) := by
    intro u v hA
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨q1, hq1⟩ := single hcon.1
    obtain ⟨q2, hq2⟩ := single hcon.2
    obtain ⟨v2, hv2, hA2⟩ := h2 u v hA
    obtain ⟨u1, hu1⟩ := other u
    exact adj hR hr hc u v v2 u1 hv2 hu1 hA hA2 q1 q2 hq1 hq2
  refine ⟨Finset.univ.filter (fun u : Fin n => NS (n + n) D out u.val),
    Finset.univ.filter (fun v : Fin n => NS (n + n) D out (n + v.val)), ?_, by omega, by omega⟩
  intro u v hA
  rw [Finset.mem_filter, Finset.mem_filter]
  rcases hdich u v hA with h | h
  · exact Or.inl ⟨Finset.mem_univ _, h⟩
  · exact Or.inr ⟨Finset.mem_univ _, h⟩

theorem coverG {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ R C : Finset (Fin n), (∀ u v, A u v = true → u ∈ R ∨ v ∈ C) ∧
      n + n + R.card ≤ s + 1 ∧ n + n + C.card ≤ s + 1 := by
  classical
  obtain ⟨C, hmono, hsz, hrepC⟩ := h
  obtain ⟨D, r, hWF, hDle, hrok, hev⟩ := compile_monotone2 (n + n) C hmono
  have hval : ∀ u v, evalRef (evalBDag D (oneEach u v)) r = A u v := by
    intro u v
    rw [hev _ (one_len u v)]
    exact hrepC u v
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  cases hr' : r with
  | cFalse =>
    exfalso
    apply h01
    apply hr
    intro c hA
    have := hval ⟨0, by omega⟩ c
    rw [hr', hA] at this
    simp [evalRef] at this
  | cTrue =>
    exfalso
    apply h01
    apply hc
    intro r' _
    have := hval r' ⟨1, by omega⟩
    rw [hr'] at this
    simpa [evalRef] using this.symm
  | wire out =>
    rw [hr'] at hrok
    have hR : RepD A D out := by
      refine ⟨hWF, hrok, fun u v => ?_⟩
      have := hval u v
      rw [hr'] at this
      exact this
    have hex : ∃ k, ∃ D' out', RepD A D' out' ∧ D'.length = k := ⟨D.length, D, out, hR, rfl⟩
    obtain ⟨D0, out0, hR0, hlen0⟩ := Nat.find_spec hex
    have hmin : ∀ D' out', RepD A D' out' → D0.length ≤ D'.length := by
      intro D' out' hR'
      rw [hlen0]
      exact Nat.find_min' hex ⟨D', out', hR', rfl⟩
    obtain ⟨R, C', hcov, hRc, hCc⟩ := coreCover A hn2 hr hc h2 D0 out0 ⟨hR0, hmin⟩
    have h6 : D0.length ≤ D.length := hmin D out hR
    have h7 : C.gates.length ≤ s := hsz
    exact ⟨R, C', hcov, by omega, by omega⟩

theorem floorG {n : ℕ} (A : Fin n → Fin n → Bool)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (μ : Fin n → Fin n) (hμi : Function.Injective μ) (hμ : ∀ u, A u (μ u) = true)
    (s : ℕ) (h : RepSizeAtMost A s) : 5 * n ≤ 2 * s + 2 := by
  classical
  by_cases hn0 : n = 0
  · omega
  obtain ⟨v0', hv0', _⟩ := h2 ⟨0, by omega⟩ (μ ⟨0, by omega⟩) (hμ ⟨0, by omega⟩)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    apply hv0'
    apply Fin.ext
    have h1 := v0'.isLt
    have h2' := (μ ⟨0, by omega⟩).isLt
    omega
  obtain ⟨R, C, hcov, hRc, hCc⟩ := coverG A hn2 hr hc h2 s h
  have hpre : (Finset.univ.filter (fun u : Fin n => μ u ∈ C)).card ≤ C.card := by
    apply Finset.card_le_card_of_injOn μ
    · intro u hu
      have hu' : μ u ∈ C := by simpa using hu
      simpa using hu'
    · intro u _ u' _ he
      exact hμi he
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ R ∪ Finset.univ.filter (fun u : Fin n => μ u ∈ C) := by
    intro u _
    rw [Finset.mem_union, Finset.mem_filter]
    rcases hcov u (μ u) (hμ u) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_univ _, h⟩
  have h1 := Finset.card_le_card hsub
  have h2' := Finset.card_union_le R (Finset.univ.filter (fun u : Fin n => μ u ∈ C))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem mdS (n x : ℕ) (hx : x < n) : (x + 1) % n = if x + 1 < n then x + 1 else 0 := by
  split_ifs with hc
  · exact Nat.mod_eq_of_lt hc
  · have e : x + 1 = n := by omega
    rw [e, Nat.mod_self]

theorem cycFloor (n s : ℕ) (h3 : 3 ≤ n)
    (h : RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) s) :
    5 * n ≤ 2 * s + 1 := by
  have sx : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val + 1 < n then x.val + 1 else 0 := by
    intro x
    refine ⟨⟨if x.val + 1 < n then x.val + 1 else 0, ?_⟩, rfl⟩
    split_ifs <;> omega
  have px : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val = 0 then n - 1 else x.val - 1 := by
    intro x
    have := x.isLt
    refine ⟨⟨if x.val = 0 then n - 1 else x.val - 1, ?_⟩, rfl⟩
    split_ifs <;> omega
  classical
  have hrA : ∀ u u' : Fin n, (∀ c : Fin n, decide (c.val = u.val ∨ c.val = (u.val + 1) % n) = true →
      decide (c.val = u'.val ∨ c.val = (u'.val + 1) % n) = true) → u = u' := by
    intro u u' hsub
    obtain ⟨c1, hc1⟩ := sx u
    have eu := mdS n u.val u.isLt
    have eu' := mdS n u'.val u'.isLt
    have a1 := hsub u (by simp)
    have a2 := hsub c1 (by
      simp only [decide_eq_true_eq]
      rw [eu]
      exact Or.inr hc1)
    simp only [decide_eq_true_eq] at a1 a2
    rw [eu'] at a1 a2
    have hu := u.isLt
    have hu' := u'.isLt
    apply Fin.ext
    split_ifs at hc1 a1 a2 <;> omega
  have hcA : ∀ v v' : Fin n, (∀ r : Fin n, decide (v.val = r.val ∨ v.val = (r.val + 1) % n) = true →
      decide (v'.val = r.val ∨ v'.val = (r.val + 1) % n) = true) → v = v' := by
    intro v v' hsub
    obtain ⟨r1, hr1⟩ := px v
    have er := mdS n r1.val r1.isLt
    have ev := mdS n v.val v.isLt
    have a1 := hsub v (by simp)
    have a2 := hsub r1 (by
      simp only [decide_eq_true_eq]
      rw [er]
      have := v.isLt
      split_ifs at hr1 ⊢ <;> omega)
    simp only [decide_eq_true_eq] at a1 a2
    rw [ev] at a1
    rw [er] at a2
    have hv := v.isLt
    have hv' := v'.isLt
    apply Fin.ext
    split_ifs at hr1 a1 a2 <;> omega
  have h2A : ∀ u v : Fin n, decide (v.val = u.val ∨ v.val = (u.val + 1) % n) = true →
      ∃ v2 : Fin n, v2 ≠ v ∧ decide (v2.val = u.val ∨ v2.val = (u.val + 1) % n) = true := by
    intro u v hA
    simp only [decide_eq_true_eq] at hA
    obtain ⟨c1, hc1⟩ := sx u
    have eu := mdS n u.val u.isLt
    have hu := u.isLt
    by_cases hvu : v.val = u.val
    · refine ⟨c1, ?_, ?_⟩
      · intro h
        have := congrArg Fin.val h
        split_ifs at hc1 <;> omega
      · simp only [decide_eq_true_eq]
        rw [eu]
        exact Or.inr hc1
    · refine ⟨u, ?_, by simp⟩
      intro h
      exact hvu (congrArg Fin.val h).symm
  obtain ⟨R, C, hcov, hRc, hCc⟩ := coverG
    (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) (by omega) hrA hcA h2A s h
  by_contra hlt
  have hsubC : Finset.univ \ R ⊆ C := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    rcases hcov u u (by simp) with h' | h'
    · exact absurd h' hu.2
    · exact h'
  have hcardc : (Finset.univ \ R).card = n - R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
  have hCeq : Finset.univ \ R = C := Finset.eq_of_subset_of_card_le hsubC (by omega)
  have hcl : ∀ u c : Fin n, u ∉ R → c.val = (if u.val + 1 < n then u.val + 1 else 0) → c ∉ R := by
    intro u c hu hcv
    have hA : decide (c.val = u.val ∨ c.val = (u.val + 1) % n) = true := by
      simp only [decide_eq_true_eq]
      rw [mdS n u.val u.isLt]
      exact Or.inr hcv
    rcases hcov u c hA with h' | h'
    · exact absurd h' hu
    · rw [← hCeq, Finset.mem_sdiff] at h'
      exact h'.2
  have hup : ∀ d (y : Fin n), y ∉ R → ∀ hd : y.val + d < n, (⟨y.val + d, hd⟩ : Fin n) ∉ R := by
    intro d
    induction d with
    | zero => intro y hy _; exact hy
    | succ d ih =>
      intro y hy hd
      exact hcl ⟨y.val + d, by omega⟩ ⟨y.val + (d + 1), hd⟩ (ih y hy (by omega)) (by
        show y.val + (d + 1) = if y.val + d + 1 < n then y.val + d + 1 else 0
        rw [ite_eq_left (by omega)]
        omega)
  have hex : ∃ x : Fin n, x ∉ R := by
    by_contra hne
    have hall : R = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact hne ⟨x, hx⟩
    rw [hall, Finset.card_univ, Fintype.card_fin] at hRc
    omega
  obtain ⟨x0, hx0⟩ := hex
  have hlastR : (⟨n - 1, by omega⟩ : Fin n) ∉ R := by
    have := hup (n - 1 - x0.val) x0 hx0 (by have := x0.isLt; omega)
    have e : x0.val + (n - 1 - x0.val) = n - 1 := by have := x0.isLt; omega
    simpa [e] using this
  have hzero : (⟨0, by omega⟩ : Fin n) ∉ R :=
    hcl ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hlastR (by
      show 0 = if n - 1 + 1 < n then n - 1 + 1 else 0
      rw [ite_eq_right (by omega)])
  have hnone : ∀ y : Fin n, y ∉ R := by
    intro y
    have := hup y.val ⟨0, by omega⟩ hzero (by have := y.isLt; simp)
    simpa using this
  have hRe : R = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    exact hnone x
  subst hRe
  rw [hCeq] at hcardc
  simp only [Finset.card_empty, Nat.sub_zero] at hcardc
  omega

theorem cycFloor2 (n s : ℕ) (h3 : 3 ≤ n) (h4 : n ≠ 4)
    (h : RepSizeAtMost
      (fun u v : Fin n => decide (v.val = (u.val + 1) % n ∨ u.val = (v.val + 1) % n)) s) :
    5 * n ≤ 2 * s + 2 := by
  have sx : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val + 1 < n then x.val + 1 else 0 := by
    intro x
    refine ⟨⟨if x.val + 1 < n then x.val + 1 else 0, ?_⟩, rfl⟩
    split_ifs <;> omega
  have px : ∀ x : Fin n, ∃ c : Fin n, c.val = if x.val = 0 then n - 1 else x.val - 1 := by
    intro x
    have := x.isLt
    refine ⟨⟨if x.val = 0 then n - 1 else x.val - 1, ?_⟩, rfl⟩
    split_ifs <;> omega
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → Fin n,
      ∀ x, (μ x).val = if x.val + 1 < n then x.val + 1 else 0 := by
    choose μ hμ using sx
    exact ⟨μ, hμ⟩
  refine floorG _ ?_ ?_ ?_ μ ?_ ?_ s h
  · intro u u' hsub
    obtain ⟨c1, hc1⟩ := sx u
    obtain ⟨c2, hc2⟩ := px u
    have eu := mdS n u.val u.isLt
    have eu' := mdS n u'.val u'.isLt
    have e1 := mdS n c1.val c1.isLt
    have e2 := mdS n c2.val c2.isLt
    have hu := u.isLt
    have hu' := u'.isLt
    have a1 := hsub c1 (by
      simp only [decide_eq_true_eq]
      rw [eu]
      exact Or.inl hc1)
    have a2 := hsub c2 (by
      simp only [decide_eq_true_eq]
      rw [e2]
      right
      split_ifs at hc2 ⊢ <;> omega)
    simp only [decide_eq_true_eq] at a1 a2
    rw [eu', e1] at a1
    rw [eu', e2] at a2
    apply Fin.ext
    split_ifs at hc1 hc2 a1 a2 <;> omega
  · intro v v' hsub
    obtain ⟨r1, hr1⟩ := sx v
    obtain ⟨r2, hr2⟩ := px v
    have ev := mdS n v.val v.isLt
    have ev' := mdS n v'.val v'.isLt
    have e1 := mdS n r1.val r1.isLt
    have e2 := mdS n r2.val r2.isLt
    have hv := v.isLt
    have hv' := v'.isLt
    have a1 := hsub r1 (by
      simp only [decide_eq_true_eq]
      rw [ev]
      exact Or.inr hr1)
    have a2 := hsub r2 (by
      simp only [decide_eq_true_eq]
      rw [e2]
      left
      split_ifs at hr2 ⊢ <;> omega)
    simp only [decide_eq_true_eq] at a1 a2
    rw [ev', e1] at a1
    rw [ev', e2] at a2
    apply Fin.ext
    split_ifs at hr1 hr2 a1 a2 <;> omega
  · intro u v hA
    simp only [decide_eq_true_eq] at hA
    obtain ⟨c1, hc1⟩ := sx u
    obtain ⟨c2, hc2⟩ := px u
    have eu := mdS n u.val u.isLt
    have ev := mdS n v.val v.isLt
    have e2 := mdS n c2.val c2.isLt
    have hu := u.isLt
    have hv := v.isLt
    by_cases hvc : v.val = c1.val
    · refine ⟨c2, ?_, ?_⟩
      · intro h
        have := congrArg Fin.val h
        split_ifs at hc1 hc2 <;> omega
      · simp only [decide_eq_true_eq]
        rw [e2]
        right
        split_ifs at hc2 ⊢ <;> omega
    · refine ⟨c1, ?_, ?_⟩
      · intro h
        exact hvc (congrArg Fin.val h).symm
      · simp only [decide_eq_true_eq]
        rw [eu]
        exact Or.inl hc1
  · intro a b hab
    have h1 := hμ a
    have h2 := hμ b
    have ha := a.isLt
    have hb := b.isLt
    have := congrArg Fin.val hab
    apply Fin.ext
    split_ifs at h1 h2 <;> omega
  · intro u
    simp only [decide_eq_true_eq]
    rw [mdS n u.val u.isLt]
    exact Or.inl (hμ u)

theorem repMono {n m s t : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) (hst : s ≤ t) :
    RepSizeAtMost A t := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, by omega, h3⟩

theorem cycExactOdd (n s : ℕ) (h3 : 3 ≤ n) (ho : n % 2 = 1) :
    RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) s ↔
      (5 * n - 1) / 2 ≤ s := by
  constructor
  · intro h
    have := cycFloor n s h3 h
    omega
  · intro h
    exact repMono _ (oddMain n h3 ho) h

theorem rdw_lt {m : ℕ} {D : BDag} (hWF : WellFormed m D) (out : ℕ) (hout : out < m + D.length)
    (p : Option (ℕ × Bool)) (hp : okp D p) : rdw D out p < m + D.length := by
  cases p with
  | none => exact hout
  | some jb =>
    obtain ⟨j, b⟩ := jb
    have hj : j < D.length := hp.1
    obtain ⟨h1, h2, _⟩ := hWF j hj
    cases b
    · rw [rdw_f D out j hj]; omega
    · rw [rdw_t D out j hj]; omega

theorem noChange {m : ℕ} {D : BDag} (hWF : WellFormed m D) (x y : List Bool) (hx : x.length = m)
    (hy : y.length = m) (a : ℕ)
    (hag : ∀ i, i < m → i ≠ a → x.getD i false = y.getD i false)
    (hle : ∀ i, y.getD i false = true → x.getD i false = true)
    (out : ℕ) (hout : out < m + D.length)
    (hpos : ∀ p, Dm m D out a p → vl D y (rdw D out p) = true) :
    ∀ p, okp D p → vl D x (rdw D out p) = vl D y (rdw D out p) := by
  classical
  have hmo : ∀ w, vl D y w = true → vl D x w = true := fun w => vl_mono D y x (by omega) hle w
  have hand : ∀ j, ∀ hj : j < D.length, (D[j]).1 = true → vl D x (m + j) = vl D y (m + j) := by
    by_contra hcon
    have hP : ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧ vl D x (m + j) ≠ vl D y (m + j) := by
      by_contra hne
      apply hcon
      intro j hj hop
      by_contra hd
      exact hne ⟨j, hj, hop, hd⟩
    obtain ⟨hj, hop, hd⟩ := Nat.find_spec hP
    have hmin : ∀ j', j' < Nat.find hP →
        ¬ ∃ hj : j' < D.length, (D[j']).1 = true ∧ vl D x (m + j') ≠ vl D y (m + j') :=
      fun j' h => Nat.find_min hP h
    generalize Nat.find hP = j0 at hj hop hd hmin
    obtain ⟨hw1, hw2, _⟩ := hWF j0 hj
    have key : ∀ b : Bool, vl D x (rdw D out (some (j0, b))) = vl D y (rdw D out (some (j0, b))) := by
      intro b
      by_contra hne
      have hlt : rdw D out (some (j0, b)) < m + j0 := by
        cases b
        · rw [rdw_f D out j0 hj]; exact hw1
        · rw [rdw_t D out j0 hj]; exact hw2
      rcases diffP hWF x y hx hy a hag _ (by omega) hne with r1 | ⟨j', hj', hopj, hdj, rj⟩
      · have ht := hpos (some (j0, b)) ⟨⟨hj, by rw [getD_get D j0 hj]; exact hop⟩, r1⟩
        rw [ht, hmo _ ht] at hne
        exact hne rfl
      · have := reach_le hWF rj
        exact absurd ⟨hj', hopj, hdj⟩ (hmin j' (by omega))
    apply hd
    rw [vl_gate hWF x hx j0 hj, vl_gate hWF y hy j0 hj]
    have k0 := key false
    have k1 := key true
    rw [rdw_f D out j0 hj] at k0
    rw [rdw_t D out j0 hj] at k1
    rw [k0, k1]
  intro p hp
  by_contra hne
  rcases diffP hWF x y hx hy a hag _ (rdw_lt hWF out hout p hp) hne with r1 | ⟨j', hj', hopj, hdj, _⟩
  · have ht := hpos p ⟨hp, r1⟩
    rw [ht, hmo _ ht] at hne
    exact hne rfl
  · exact hdj (hand j' hj' hopj)

def Kp (n : ℕ) (D : BDag) (out a : ℕ) (p : Option (ℕ × Bool)) : Prop :=
  okp D p ∧ vl D (inp n (fun i => decide (i = a))) (rdw D out p) = true

theorem dm_k {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (out a : ℕ) (ha : a < n + n)
    (p : Option (ℕ × Bool)) (hp : Dm (n + n) D out a p) : Kp n D out a p := by
  refine ⟨hp.1, ?_⟩
  apply reach_true hWF _ (inp_len _ _) hp.2
  rw [vl_in D _ (inp_len _ _) a ha, inp_get]
  simp [ha]

theorem addPort {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (out : ℕ)
    (hout : out < n + n + D.length) (a : ℕ) (f : ℕ → Bool)
    (hpos : ∀ p, Dm (n + n) D out a p → vl D (inp n f) (rdw D out p) = true) :
    ∀ p, okp D p → vl D (inp n (fun i => f i || decide (i = a))) (rdw D out p) =
      vl D (inp n f) (rdw D out p) := by
  apply noChange hWF _ _ (inp_len _ _) (inp_len _ _) a _ _ out hout hpos
  · intro i hi hne
    rw [inp_get, inp_get]
    simp [hne]
  · intro i h
    rw [inp_get] at h ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1, Or.inl h.2⟩

theorem subK {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (out : ℕ)
    (hout : out < n + n + D.length) (a b : ℕ)
    (hsub : ∀ p, Dm (n + n) D out a p → Kp n D out b p) (f : ℕ → Bool) (hfb : f b = true) :
    ∀ p, okp D p → vl D (inp n (fun i => f i || decide (i = a))) (rdw D out p) =
      vl D (inp n f) (rdw D out p) := by
  apply addPort hWF out hout a f
  intro p hp
  apply inp_mono n D _ _ _ _ (hsub p hp).2
  intro i hi
  simp only [decide_eq_true_eq] at hi
  rw [hi]
  exact hfb

theorem eqvOut {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (out : ℕ)
    (hout : out < n + n + D.length) (a b : ℕ)
    (hab : ∀ p, Dm (n + n) D out a p → Kp n D out b p)
    (hba : ∀ p, Dm (n + n) D out b p → Kp n D out a p) (g : ℕ → Bool) :
    vl D (inp n (fun i => g i || decide (i = a))) out =
      vl D (inp n (fun i => g i || decide (i = b))) out := by
  have h1 := subK hWF out hout b a hba (fun i => g i || decide (i = a)) (by simp) none trivial
  have h2 := subK hWF out hout a b hab (fun i => g i || decide (i = b)) (by simp) none trivial
  have h3 : vl D (inp n (fun i => (g i || decide (i = a)) || decide (i = b))) out =
      vl D (inp n (fun i => (g i || decide (i = b)) || decide (i = a))) out := by
    apply vl_congr D _ _ (by rw [inp_len, inp_len])
    intro i
    rw [inp_get, inp_get]
    congr 1
    cases g i <;> cases decide (i = a) <;> cases decide (i = b) <;> rfl
  have e1 : rdw D out none = out := rfl
  rw [e1] at h1 h2
  rw [← h1, h3, h2]

theorem eqvK {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (out : ℕ)
    (hout : out < n + n + D.length) (a b : ℕ)
    (hab : ∀ p, Dm (n + n) D out a p → Kp n D out b p)
    (hba : ∀ p, Dm (n + n) D out b p → Kp n D out a p) (p : Option (ℕ × Bool)) :
    Kp n D out a p ↔ Kp n D out b p := by
  have key : ∀ hp : okp D p, vl D (inp n (fun i => decide (i = a))) (rdw D out p) =
      vl D (inp n (fun i => decide (i = b))) (rdw D out p) := by
    intro hp
    have h1 := subK hWF out hout b a hba (fun i => decide (i = a)) (by simp) p hp
    have h2 := subK hWF out hout a b hab (fun i => decide (i = b)) (by simp) p hp
    have h3 : vl D (inp n (fun i => decide (i = a) || decide (i = b))) (rdw D out p) =
        vl D (inp n (fun i => decide (i = b) || decide (i = a))) (rdw D out p) := by
      apply vl_congr D _ _ (by rw [inp_len, inp_len])
      intro i
      rw [inp_get, inp_get]
      congr 1
      cases decide (i = a) <;> cases decide (i = b) <;> rfl
    rw [← h1, h3, h2]
  constructor
  · intro h
    exact ⟨h.1, by rw [← key h.1]; exact h.2⟩
  · intro h
    exact ⟨h.1, by rw [key h.1]; exact h.2⟩

theorem firedDecomp {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (a : ℕ) :
    ∀ w, w < n + n + D.length → vl D (inp n (fun i => decide (i = a))) w = true →
      Reach (n + n) D a w ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true ∧ Reach (n + n) D (n + n + j) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    by_cases hwm : w < n + n
    · rw [vl_in D _ (inp_len _ _) w hwm, inp_get] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [hv.2]
      exact Or.inl (Reach.refl _)
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨h1, h2, _⟩ := hWF j hj
      cases hop : (D[j]).1 with
      | true => exact Or.inr ⟨j, hj, hop, hv, Reach.refl _⟩
      | false =>
        rw [vl_gate hWF _ (inp_len _ _) j hj, hop] at hv
        simp only [evalOp, Bool.false_eq_true, ite_false, Bool.or_eq_true] at hv
        rcases hv with h | h
        · rcases ih _ (by omega) (by omega) h with r | ⟨j', hj', hop', hv', r⟩
          · exact Or.inl (Reach.step j hj hop (Or.inl rfl) r)
          · exact Or.inr ⟨j', hj', hop', hv', Reach.step j hj hop (Or.inl rfl) r⟩
        · rcases ih _ (by omega) (by omega) h with r | ⟨j', hj', hop', hv', r⟩
          · exact Or.inl (Reach.step j hj hop (Or.inr rfl) r)
          · exact Or.inr ⟨j', hj', hop', hv', Reach.step j hj hop (Or.inr rfl) r⟩

theorem mateG {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (out : ℕ)
    (hout : out < n + n + D.length) (a b : ℕ)
    (hx1 : vl D (inp n (fun i => decide (i = b) || decide (i = a))) out = true)
    (hy0 : vl D (inp n (fun i => decide (i = b))) out = false)
    (hnoOut : ¬ Reach (n + n) D a out)
    (q1 : Option (ℕ × Bool)) (h1 : ∀ p, Dm (n + n) D out a p → p = q1) :
    ∃ j s, q1 = some (j, s) ∧ Dm (n + n) D out a (some (j, s)) ∧ okp D (some (j, !s)) ∧
      Kp n D out b (some (j, !s)) := by
  obtain ⟨p, hp, _, halt⟩ := diffPos hWF _ (inp n (fun i => decide (i = b)))
    (inp_len _ _) (inp_len _ _) a
    (by intro i hi hne'; rw [inp_get, inp_get]; simp [hne'])
    (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
        exact ⟨h.1, Or.inl h.2⟩)
    out hout hx1 hy0
  have hpq := h1 p hp
  rcases halt with hn | ⟨j, s, hjs, hm⟩
  · subst hn
    exact absurd hp.2 hnoOut
  · have hok : okp D (some (j, s)) := by rw [← hjs]; exact hp.1
    have hok' : okp D (some (j, !s)) := ⟨hok.1, hok.2⟩
    refine ⟨j, s, by rw [← hpq, hjs], by rw [← hjs]; exact hp, hok', ?_⟩
    rcases hm with h | h
    · exact ⟨hok', h⟩
    · exfalso
      have e := h1 _ h
      rw [← hpq, hjs] at e
      cases s <;> simp at e

theorem crossFree {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (a b : ℕ)
    (hH : ∀ j, ∀ hj : j < D.length, (D[j]).1 = true →
      ¬ (vl D (inp n (fun i => decide (i = a))) (D[j]).2.1 = true ∧
          vl D (inp n (fun i => decide (i = a))) (D[j]).2.2 = false ∧
          vl D (inp n (fun i => decide (i = b))) (D[j]).2.2 = true ∧
          vl D (inp n (fun i => decide (i = b))) (D[j]).2.1 = false) ∧
      ¬ (vl D (inp n (fun i => decide (i = a))) (D[j]).2.2 = true ∧
          vl D (inp n (fun i => decide (i = a))) (D[j]).2.1 = false ∧
          vl D (inp n (fun i => decide (i = b))) (D[j]).2.1 = true ∧
          vl D (inp n (fun i => decide (i = b))) (D[j]).2.2 = false)) :
    ∀ w, w < n + n + D.length → vl D (inp n (fun i => decide (i = a) || decide (i = b))) w = true →
      vl D (inp n (fun i => decide (i = a))) w = true ∨
        vl D (inp n (fun i => decide (i = b))) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    by_cases hwm : w < n + n
    · rw [vl_in D _ (inp_len _ _) w hwm, inp_get] at hv
      rw [vl_in D _ (inp_len _ _) w hwm, inp_get, vl_in D _ (inp_len _ _) w hwm, inp_get]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv ⊢
      rcases hv.2 with h | h
      · exact Or.inl ⟨hv.1, h⟩
      · exact Or.inr ⟨hv.1, h⟩
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨h1, h2, _⟩ := hWF j hj
      rw [vl_gate hWF _ (inp_len _ _) j hj] at hv
      rw [vl_gate hWF _ (inp_len _ _) j hj, vl_gate hWF _ (inp_len _ _) j hj]
      cases hop : (D[j]).1 with
      | false =>
        rw [hop] at hv
        simp only [evalOp, Bool.false_eq_true, ite_false, Bool.or_eq_true] at hv ⊢
        rcases hv with h | h
        · rcases ih _ (by omega) (by omega) h with r | r
          · exact Or.inl (Or.inl r)
          · exact Or.inr (Or.inl r)
        · rcases ih _ (by omega) (by omega) h with r | r
          · exact Or.inl (Or.inr r)
          · exact Or.inr (Or.inr r)
      | true =>
        rw [hop] at hv
        simp only [evalOp, ite_true, Bool.and_eq_true] at hv ⊢
        obtain ⟨hH1, hH2⟩ := hH j hj hop
        have c1 := ih _ (by omega) (by omega) hv.1
        have c2 := ih _ (by omega) (by omega) hv.2
        cases ha1 : vl D (inp n (fun i => decide (i = a))) (D[j]).2.1 <;>
        cases ha2 : vl D (inp n (fun i => decide (i = a))) (D[j]).2.2 <;>
        cases hb1 : vl D (inp n (fun i => decide (i = b))) (D[j]).2.1 <;>
        cases hb2 : vl D (inp n (fun i => decide (i = b))) (D[j]).2.2 <;>
        simp_all

theorem tbound {n : ℕ} {D : BDag} (hWF : WellFormed (n + n) D) (out : ℕ)
    (hout : out < n + n + D.length) (a : ℕ)
    (hle2 : ∀ w p1 p2 p3, Dm (n + n) D out w p1 → Dm (n + n) D out w p2 → Dm (n + n) D out w p3 →
      p1 = p2 ∨ p1 = p3 ∨ p2 = p3)
    (t1 t2 t3 : Option (ℕ × Bool)) (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (hk1 : Kp n D out a t1) (hk2 : Kp n D out a t2) (hk3 : Kp n D out a t3)
    (hu1 : ∀ j s, t1 = some (j, s) → ¬ Kp n D out a (some (j, !s)))
    (hu2 : ∀ j s, t2 = some (j, s) → ¬ Kp n D out a (some (j, !s)))
    (hu3 : ∀ j s, t3 = some (j, s) → ¬ Kp n D out a (some (j, !s))) : False := by
  classical
  have memAll : ∀ p, okp D p → p ∈ (insert none
      ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℕ × Bool))) := by
    intro p hp
    cases p with
    | none => exact Finset.mem_insert_self _ _
    | some jb =>
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      exact ⟨jb, Finset.mem_product.2 ⟨Finset.mem_range.2 hp.1, Finset.mem_univ _⟩, rfl⟩
  have fired : ∀ j, ∀ hj : j < D.length, (D[j]).1 = true →
      vl D (inp n (fun i => decide (i = a))) (n + n + j) = true →
      ∀ s : Bool, Kp n D out a (some (j, s)) := by
    intro j hj hop hv s
    rw [vl_gate hWF _ (inp_len _ _) j hj, hop] at hv
    simp only [evalOp, ite_true, Bool.and_eq_true] at hv
    refine ⟨⟨hj, by rw [getD_get D j hj]; exact hop⟩, ?_⟩
    cases s
    · rw [rdw_f D out j hj]; exact hv.1
    · rw [rdw_t D out j hj]; exact hv.2
  have hDc : ∀ w, ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Dm (n + n) D out w p)).card ≤ 2 := by
    intro w
    by_contra hgt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hgt)
    rw [Finset.mem_filter] at hx hy hz
    rcases hle2 w x y z hx.2 hy.2 hz.2 with e | e | e
    · exact hxy e
    · exact hxz e
    · exact hyz e
  have hsub : ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Kp n D out a p)) ⊆
      ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℕ × Bool))).filter (fun p => Dm (n + n) D out a p)) ∪
      ((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true)).biUnion
        (fun j => (insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
          Finset (Option (ℕ × Bool))).filter (fun p => Dm (n + n) D out (n + n + j) p)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union]
    rcases firedDecomp hWF a _ (rdw_lt hWF out hout p hp.2.1) hp.2.2 with r | ⟨j, hj, hop, hv, r⟩
    · left
      rw [Finset.mem_filter]
      exact ⟨hp.1, hp.2.1, r⟩
    · right
      rw [Finset.mem_biUnion]
      refine ⟨j, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hj, hj, hop, hv⟩
      · rw [Finset.mem_filter]
        exact ⟨hp.1, hp.2.1, r⟩
  have hK := Finset.card_le_card hsub
  have hU := Finset.card_union_le
    ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Dm (n + n) D out a p))
    (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true)).biUnion
        (fun j => (insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
          Finset (Option (ℕ × Bool))).filter (fun p => Dm (n + n) D out (n + n + j) p)))
  have hBi := Finset.card_biUnion_le
    (s := (Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true))
    (t := fun j => (insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
          Finset (Option (ℕ × Bool))).filter (fun p => Dm (n + n) D out (n + n + j) p))
  have hSum := Finset.sum_le_card_nsmul
    ((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true))
    (fun j => ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
          Finset (Option (ℕ × Bool))).filter (fun p => Dm (n + n) D out (n + n + j) p)).card) 2
    (fun j _ => hDc (n + n + j))
  have hDa := hDc a
  have hCn : (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true) ×ˢ
        (Finset.univ : Finset Bool)).image (fun jb => (some jb : Option (ℕ × Bool)))).card =
      ((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true)).card * 2 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_product,
      Finset.card_univ, Fintype.card_bool]
  have hCsub : (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true) ×ˢ
        (Finset.univ : Finset Bool)).image (fun jb => (some jb : Option (ℕ × Bool)))) ⊆
      ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Kp n D out a p)) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨⟨j, s⟩, hjs, rfl⟩ := hp
    rw [Finset.mem_product, Finset.mem_filter] at hjs
    obtain ⟨hj, hop, hv⟩ := hjs.1.2
    have hk := fired j hj hop hv s
    rw [Finset.mem_filter]
    exact ⟨memAll _ hk.1, hk⟩
  have hnot : ∀ t, Kp n D out a t → (∀ j s, t = some (j, s) → ¬ Kp n D out a (some (j, !s))) →
      t ∈ ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Kp n D out a p)) \
      (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true) ×ˢ
        (Finset.univ : Finset Bool)).image (fun jb => (some jb : Option (ℕ × Bool)))) := by
    intro t hk hu
    rw [Finset.mem_sdiff, Finset.mem_filter]
    refine ⟨⟨memAll _ hk.1, hk⟩, ?_⟩
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨⟨j, s⟩, hjs, rfl⟩ := hmem
    rw [Finset.mem_product, Finset.mem_filter] at hjs
    obtain ⟨hj, hop, hv⟩ := hjs.1.2
    exact hu j s rfl (fired j hj hop hv (!s))
  have h3 : 2 < (((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Kp n D out a p)) \
      (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp n (fun i => decide (i = a))) (n + n + j) = true) ×ˢ
        (Finset.univ : Finset Bool)).image (fun jb => (some jb : Option (ℕ × Bool))))).card :=
    Finset.two_lt_card.mpr ⟨t1, hnot t1 hk1 hu1, t2, hnot t2 hk2 hu2, t3, hnot t3 hk3 hu3,
      h12, h13, h23⟩
  rw [Finset.card_sdiff_of_subset hCsub, hCn] at h3
  simp only [smul_eq_mul] at hSum
  omega

theorem fan_three (D : BDag) (w j1 j2 j3 : ℕ) (hj1 : j1 < D.length) (hj2 : j2 < D.length)
    (hj3 : j3 < D.length) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (h1 : (D[j1]).2.1 = w ∨ (D[j1]).2.2 = w) (h2 : (D[j2]).2.1 = w ∨ (D[j2]).2.2 = w)
    (h3 : (D[j3]).2.1 = w ∨ (D[j3]).2.2 = w) : 3 ≤ fanout D w := by
  unfold fanout
  apply Finset.two_lt_card.mpr
  refine ⟨j1, ?_, j2, ?_, j3, ?_, h12, h13, h23⟩
  · simp only [Finset.mem_filter, Finset.mem_range, hj1, ↓reduceDIte, true_and]
    exact h1
  · simp only [Finset.mem_filter, Finset.mem_range, hj2, ↓reduceDIte, true_and]
    exact h2
  · simp only [Finset.mem_filter, Finset.mem_range, hj3, ↓reduceDIte, true_and]
    exact h3

theorem fan_lt {m : ℕ} {D : BDag} (hWF : WellFormed m D) (w : ℕ) (h : 1 ≤ fanout D w) :
    w < m + D.length := by
  unfold fanout at h
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨hjl, hrd⟩ := hj
  simp only [hjl, ↓reduceDIte] at hrd
  obtain ⟨ha, hb, _⟩ := hWF j hjl
  rcases hrd with e | e <;> omega

theorem fanBound3 {m : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed m D) (hout : out < m + D.length)
    (hpos : ∀ w, w < m + D.length → w ≠ out → 1 ≤ fanout D w)
    (w0 : ℕ) (hw0 : 3 ≤ fanout D w0) :
    ((Finset.range (m + D.length)).filter (fun w => 2 ≤ fanout D w)).card + (m + D.length)
      ≤ 2 * D.length := by
  have hw0lt : w0 < m + D.length := fan_lt hWF w0 (by omega)
  have hsum := sum_fanout m D hWF
  have h1 : ∑ w ∈ Finset.range (m + D.length),
      (((if 2 ≤ fanout D w then 1 else 0) + (if w ≠ out then 1 else 0)) +
        (if w = w0 then 1 else 0)) ≤
      ∑ w ∈ Finset.range (m + D.length), fanout D w := by
    apply Finset.sum_le_sum
    intro w hw
    rw [Finset.mem_range] at hw
    by_cases hw' : w = w0
    · subst hw'
      split_ifs <;> omega
    · by_cases ho : w = out
      · split_ifs <;> omega
      · have := hpos w hw ho
        split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter,
    ← Finset.card_filter, hsum] at h1
  have h2 : ((Finset.range (m + D.length)).filter (fun w => w ≠ out)).card = m + D.length - 1 := by
    rw [Finset.filter_ne' (Finset.range (m + D.length)) out,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hout), Finset.card_range]
  have h3 : ((Finset.range (m + D.length)).filter (fun w => w = w0)).card = 1 := by
    rw [Finset.filter_eq' (Finset.range (m + D.length)) w0, ite_eq_left (Finset.mem_range.mpr hw0lt),
      Finset.card_singleton]
  rw [h2, h3] at h1
  omega

theorem chainGe {m : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed m D)
    (hf0 : fanout D out = 0) :
    ∀ d w, m + D.length - w = d → w < m + D.length →
      (∃ p1 p2, p1 ≠ p2 ∧ Dm m D out w p1 ∧ Dm m D out w p2) →
      ∃ w', w ≤ w' ∧ w' < m + D.length ∧ 2 ≤ fanout D w' ∧ ∀ p, Dm m D out w' p ↔ Dm m D out w p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro w hd hw ⟨p1, p2, hne, hp1, hp2⟩
    by_cases hf : 2 ≤ fanout D w
    · exact ⟨w, le_rfl, hw, hf, fun p => Iff.rfl⟩
    · have noRd : ∀ j, ∀ hj : j < D.length, ¬ ((D[j]).2.1 = out ∨ (D[j]).2.2 = out) := by
        intro j hj h
        have := fan_one D out j hj h
        omega
      have cls : ∀ p, Dm m D out w p → (p = none ∧ w = out) ∨
          ∃ j, ∃ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧
            (((D[j]).1 = true ∧ ∃ b, p = some (j, b) ∧ rdw D out p = w) ∨
              ((D[j]).1 = false ∧ Reach m D (m + j) (rdw D out p))) := by
        intro p hp
        rcases reach_first hp.2 with e | ⟨j, hj, hor, hrd, hr⟩
        · cases p with
          | none => exact Or.inl ⟨rfl, e.symm⟩
          | some jb =>
            obtain ⟨j, b⟩ := jb
            have hj : j < D.length := hp.1.1
            have hand : (D[j]).1 = true := by
              have := hp.1.2
              rw [getD_get D j hj] at this
              exact this
            refine Or.inr ⟨j, hj, ?_, Or.inl ⟨hand, b, rfl, e⟩⟩
            cases b
            · rw [rdw_f D out j hj] at e; exact Or.inl e
            · rw [rdw_t D out j hj] at e; exact Or.inr e
        · exact Or.inr ⟨j, hj, hrd, Or.inr ⟨hor, hr⟩⟩
      have notOut : w ≠ out := by
        intro hwo
        have allNone : ∀ p, Dm m D out w p → p = none := by
          intro p hp
          rcases cls p hp with ⟨e, _⟩ | ⟨j, hj, hrd, _⟩
          · exact e
          · rw [hwo] at hrd
            exact absurd hrd (noRd j hj)
        exact hne ((allNone p1 hp1).trans (allNone p2 hp2).symm)
      have rd : ∀ p, Dm m D out w p →
          ∃ j, ∃ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) ∧
            (((D[j]).1 = true ∧ ∃ b, p = some (j, b) ∧ rdw D out p = w) ∨
              ((D[j]).1 = false ∧ Reach m D (m + j) (rdw D out p))) := by
        intro p hp
        rcases cls p hp with ⟨_, e⟩ | h
        · exact absurd e notOut
        · exact h
      obtain ⟨j1, hj1, hrd1, hk1⟩ := rd p1 hp1
      have uniq : ∀ j, ∀ hj : j < D.length, ((D[j]).2.1 = w ∨ (D[j]).2.2 = w) → j = j1 := by
        intro j hj hrdj
        by_contra hjne
        exact hf (fan_two D w j j1 hj hj1 hjne hrdj hrd1)
      obtain ⟨hw1, hw2, hdist⟩ := hWF j1 hj1
      cases hop : (D[j1]).1 with
      | true =>
        exfalso
        rcases hk1 with ⟨_, b1, e1, r1⟩ | ⟨hfalse, _⟩
        · obtain ⟨j2, hj2, hrd2, hk2⟩ := rd p2 hp2
          have e := uniq j2 hj2 hrd2
          subst e
          rcases hk2 with ⟨_, b2, e2, r2⟩ | ⟨hfalse, _⟩
          · rw [e1] at r1
            rw [e2] at r2
            have hb : b1 ≠ b2 := by
              intro hb
              apply hne
              rw [e1, e2, hb]
            cases b1 <;> cases b2
            · exact hb rfl
            · rw [rdw_f D out j2 hj1] at r1
              rw [rdw_t D out j2 hj1] at r2
              exact hdist (r1.trans r2.symm)
            · rw [rdw_t D out j2 hj1] at r1
              rw [rdw_f D out j2 hj1] at r2
              exact hdist (r2.trans r1.symm)
            · exact hb rfl
          · rw [hop] at hfalse
            exact Bool.noConfusion hfalse
        · rw [hop] at hfalse
          exact Bool.noConfusion hfalse
      | false =>
        have hiff : ∀ p, Dm m D out w p ↔ Dm m D out (m + j1) p := by
          intro p
          constructor
          · intro hp
            obtain ⟨j, hj, hrdj, hk⟩ := rd p hp
            have e := uniq j hj hrdj
            subst e
            rcases hk with ⟨htrue, _⟩ | ⟨_, hr⟩
            · rw [hop] at htrue
              exact Bool.noConfusion htrue
            · exact ⟨hp.1, hr⟩
          · intro hp
            exact ⟨hp.1, reach_trans1 j1 hj1 hop hrd1 hp.2⟩
        have hwlt : w < m + j1 := by rcases hrd1 with e | e <;> omega
        obtain ⟨w', hge', hw', hf', hi'⟩ := ih (m + D.length - (m + j1)) (by omega) (m + j1) rfl
          (by omega) ⟨p1, p2, hne, (hiff p1).1 hp1, (hiff p2).1 hp2⟩
        exact ⟨w', by omega, hw', hf', fun p => (hi' p).trans (hiff p).symm⟩

theorem tight {m : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed m D)
    (hout : out < m + D.length) (hf0 : fanout D out = 0)
    (hmax : ∀ w, fanout D w ≤ 2) (S : Finset ℕ) (hSlt : ∀ a ∈ S, a < m + D.length)
    (hNS : ∀ a ∈ S, NS m D out a)
    (hanti : ∀ a ∈ S, ∀ b ∈ S, (∀ p, Dm m D out b p → Dm m D out a p) → a = b)
    (hcard : ((Finset.range (m + D.length)).filter (fun w => 2 ≤ fanout D w)).card ≤ S.card) :
    (∀ w, w < m + D.length → NS m D out w → ∃ a ∈ S, ∀ p, Dm m D out a p ↔ Dm m D out w p) ∧
    (∀ w p1 p2 p3, Dm m D out w p1 → Dm m D out w p2 → Dm m D out w p3 →
      p1 = p2 ∨ p1 = p3 ∨ p2 = p3) := by
  classical
  have hch : ∀ a, a ∈ S → ∃ w', (a ≤ w' ∧ w' < m + D.length ∧ 2 ≤ fanout D w') ∧
      ∀ p, Dm m D out w' p ↔ Dm m D out a p := by
    intro a ha
    obtain ⟨w', h1, h2, h3, h4⟩ := chainGe hWF hf0 _ a rfl (hSlt a ha) (hNS a ha)
    exact ⟨w', ⟨h1, h2, h3⟩, h4⟩
  choose! g hg using hch
  have hginj : Set.InjOn g (S : Set ℕ) := by
    intro a ha b hb he
    have s1 := (hg a ha).2
    have s2 := (hg b hb).2
    rw [he] at s1
    exact hanti a ha b hb (fun p hp => (s1 p).1 ((s2 p).2 hp))
  have himg : S.image g = (Finset.range (m + D.length)).filter (fun w => 2 ≤ fanout D w) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨a, ha, rfl⟩ := hw
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨(hg a ha).1.2.1, (hg a ha).1.2.2⟩
    · rw [Finset.card_image_of_injOn hginj]
      exact hcard
  have hsurj : ∀ w, w < m + D.length → 2 ≤ fanout D w → ∃ a ∈ S, g a = w := by
    intro w hw hf
    have : w ∈ S.image g := by
      rw [himg, Finset.mem_filter, Finset.mem_range]
      exact ⟨hw, hf⟩
    rw [Finset.mem_image] at this
    exact this
  have part1 : ∀ w, w < m + D.length → NS m D out w →
      ∃ a ∈ S, (w ≤ g a) ∧ ∀ p, Dm m D out a p ↔ Dm m D out w p := by
    intro w hw hns
    obtain ⟨w', h1, h2, h3, h4⟩ := chainGe hWF hf0 _ w rfl hw hns
    obtain ⟨a, ha, hga⟩ := hsurj w' h2 h3
    refine ⟨a, ha, by omega, fun p => ?_⟩
    have := (hg a ha).2 p
    rw [hga] at this
    exact this.symm.trans (h4 p)
  refine ⟨fun w hw hns => by
    obtain ⟨a, ha, _, h⟩ := part1 w hw hns
    exact ⟨a, ha, h⟩, ?_⟩
  intro w p1 p2 p3 hp1 hp2 hp3
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨h12, h13, h23⟩ := hcon
  have hwlt : w < m + D.length := by
    have h1 := reach_le hWF hp1.2
    have h2 := rdw_lt hWF out hout p1 hp1.1
    omega
  obtain ⟨a, ha, hwa, hDa⟩ := part1 w hwlt ⟨p1, p2, h12, hp1, hp2⟩
  have hgD := (hg a ha).2
  have hgf := (hg a ha).1
  have q1 : Dm m D out (g a) p1 := (hgD p1).2 ((hDa p1).2 hp1)
  have q2 : Dm m D out (g a) p2 := (hgD p2).2 ((hDa p2).2 hp2)
  have q3 : Dm m D out (g a) p3 := (hgD p3).2 ((hDa p3).2 hp3)
  have noRd : ∀ j, ∀ hj : j < D.length, ¬ ((D[j]).2.1 = out ∨ (D[j]).2.2 = out) := by
    intro j hj h
    have := fan_one D out j hj h
    omega
  have notOut : g a ≠ out := by
    intro hwo
    rw [hwo] at hgf
    omega
  have rd : ∀ p, Dm m D out (g a) p →
      ∃ j, ∃ hj : j < D.length, ((D[j]).2.1 = g a ∨ (D[j]).2.2 = g a) ∧
        (((D[j]).1 = true ∧ ∃ s, p = some (j, s) ∧ rdw D out p = g a) ∨
          ((D[j]).1 = false ∧ Reach m D (m + j) (rdw D out p))) := by
    intro p hp
    rcases reach_first hp.2 with e | ⟨j, hj, hor, hrd, hr⟩
    · cases p with
      | none => exact absurd e.symm notOut
      | some jb =>
        obtain ⟨j, s⟩ := jb
        have hj : j < D.length := hp.1.1
        have hand : (D[j]).1 = true := by
          have := hp.1.2
          rw [getD_get D j hj] at this
          exact this
        refine ⟨j, hj, ?_, Or.inl ⟨hand, s, rfl, e⟩⟩
        cases s
        · rw [rdw_f D out j hj] at e; exact Or.inl e
        · rw [rdw_t D out j hj] at e; exact Or.inr e
    · exact ⟨j, hj, hrd, Or.inr ⟨hor, hr⟩⟩
  have same : ∀ pa pb, pa ≠ pb → Dm m D out (g a) pa → Dm m D out (g a) pb →
      ∀ j, ∀ hj : j < D.length, ((D[j]).2.1 = g a ∨ (D[j]).2.2 = g a) →
      (((D[j]).1 = true ∧ ∃ s, pa = some (j, s) ∧ rdw D out pa = g a) ∨
          ((D[j]).1 = false ∧ Reach m D (m + j) (rdw D out pa))) →
      (((D[j]).1 = true ∧ ∃ s, pb = some (j, s) ∧ rdw D out pb = g a) ∨
          ((D[j]).1 = false ∧ Reach m D (m + j) (rdw D out pb))) → False := by
    intro pa pb hne hpa hpb j hj hrdj ka kb
    obtain ⟨hw1, hw2, hdist⟩ := hWF j hj
    rcases ka with ⟨hta, sa, ea, ra⟩ | ⟨hfa, ra⟩
    · rcases kb with ⟨_, sb, eb, rb⟩ | ⟨hfb, _⟩
      · rw [ea] at ra
        rw [eb] at rb
        have hb : sa ≠ sb := by
          intro hb
          apply hne
          rw [ea, eb, hb]
        cases sa <;> cases sb
        · exact hb rfl
        · rw [rdw_f D out j hj] at ra
          rw [rdw_t D out j hj] at rb
          exact hdist (ra.trans rb.symm)
        · rw [rdw_t D out j hj] at ra
          rw [rdw_f D out j hj] at rb
          exact hdist (rb.trans ra.symm)
        · exact hb rfl
      · rw [hta] at hfb
        exact Bool.noConfusion hfb
    · rcases kb with ⟨htb, _⟩ | ⟨_, rb⟩
      · rw [hfa] at htb
        exact Bool.noConfusion htb
      · have hlt : g a < m + j := by rcases hrdj with e | e <;> omega
        obtain ⟨a', ha', hga', hDa'⟩ := part1 (m + j) (by omega) ⟨pa, pb, hne, ⟨hpa.1, ra⟩, ⟨hpb.1, rb⟩⟩
        have hsubD : ∀ p, Dm m D out a' p → Dm m D out a p := by
          intro p hp
          have h1 := (hDa' p).1 hp
          exact (hgD p).1 ⟨h1.1, reach_trans1 j hj hfa hrdj h1.2⟩
        have e := hanti a ha a' ha' hsubD
        rw [← e] at hga'
        omega
  obtain ⟨j1, hj1, hrd1, k1⟩ := rd p1 q1
  obtain ⟨j2, hj2, hrd2, k2⟩ := rd p2 q2
  obtain ⟨j3, hj3, hrd3, k3⟩ := rd p3 q3
  by_cases e12 : j1 = j2
  · subst e12
    exact same p1 p2 h12 q1 q2 j1 hj1 hrd1 k1 k2
  · by_cases e13 : j1 = j3
    · subst e13
      exact same p1 p3 h13 q1 q3 j1 hj1 hrd1 k1 k3
    · by_cases e23 : j2 = j3
      · subst e23
        exact same p2 p3 h23 q2 q3 j2 hj2 hrd2 k2 k3
      · have := fan_three D (g a) j1 j2 j3 hj1 hj2 hj3 e12 e13 e23 hrd1 hrd2 hrd3
        have := hmax (g a)
        omega

def Gen (n : ℕ) (D : BDag) (out : ℕ) (ws wo : Fin n → ℕ) (Adj : Fin n → Fin n → Bool) : Prop :=
  WellFormed (n + n) D ∧ out < n + n + D.length ∧ 2 ≤ n ∧ (∀ i, ws i < n + n) ∧
  (∀ j, wo j < n + n) ∧
  (∀ i j, vl D (inp n (fun t => decide (t = ws i) || decide (t = wo j))) out = Adj i j) ∧
  (∀ i i' : Fin n, (∀ j, Adj i j = true → Adj i' j = true) → i = i') ∧
  (∀ j j' : Fin n, (∀ i, Adj i j = true → Adj i j' = true) → j = j')

theorem otherFin {n : ℕ} (hn2 : 2 ≤ n) (x : Fin n) : ∃ x1 : Fin n, x1 ≠ x := by
  by_cases hx : x.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega

theorem aloneFs {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (i : Fin n) :
    vl D (inp n (fun t => decide (t = ws i))) out = false := by
  obtain ⟨hWF, hout, hn2, hws, hwo, hsem, hbig, hoth⟩ := hG
  cases hc : vl D (inp n (fun t => decide (t = ws i))) out with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨i', hi'⟩ := otherFin hn2 i
    apply hi'
    apply hbig i' i
    intro j _
    rw [← hsem i j]
    apply inp_mono n D _ _ _ out hc
    intro t ht
    simp only [Bool.or_eq_true]
    exact Or.inl ht

theorem aloneFo {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (j : Fin n) :
    vl D (inp n (fun t => decide (t = wo j))) out = false := by
  obtain ⟨hWF, hout, hn2, hws, hwo, hsem, hbig, hoth⟩ := hG
  cases hc : vl D (inp n (fun t => decide (t = wo j))) out with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨j', hj'⟩ := otherFin hn2 j
    apply hj'
    apply hoth j' j
    intro i _
    rw [← hsem i j]
    apply inp_mono n D _ _ _ out hc
    intro t ht
    simp only [Bool.or_eq_true]
    exact Or.inr ht

theorem antiKs {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (i i' : Fin n)
    (hsub : ∀ p, Dm (n + n) D out (ws i) p → Kp n D out (ws i') p) : i = i' := by
  obtain ⟨hWF, hout, hn2, hws, hwo, hsem, hbig, hoth⟩ := hG
  apply hbig i i'
  intro j hA
  have h1 := subK hWF out hout (ws i) (ws i') hsub
    (fun t => decide (t = ws i') || decide (t = wo j)) (by simp) none trivial
  have e1 : rdw D out none = out := rfl
  rw [e1, hsem i' j] at h1
  rw [← h1]
  have h2 := hsem i j
  rw [hA] at h2
  apply inp_mono n D _ _ _ out h2
  intro t ht
  simp only [Bool.or_eq_true] at ht ⊢
  rcases ht with h | h
  · exact Or.inr h
  · exact Or.inl (Or.inr h)

theorem antiKo {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (j j' : Fin n)
    (hsub : ∀ p, Dm (n + n) D out (wo j) p → Kp n D out (wo j') p) : j = j' := by
  obtain ⟨hWF, hout, hn2, hws, hwo, hsem, hbig, hoth⟩ := hG
  apply hoth j j'
  intro i hA
  have h1 := subK hWF out hout (wo j) (wo j') hsub
    (fun t => decide (t = ws i) || decide (t = wo j')) (by simp) none trivial
  have e1 : rdw D out none = out := rfl
  rw [e1, hsem i j'] at h1
  rw [← h1]
  have h2 := hsem i j
  rw [hA] at h2
  apply inp_mono n D _ _ _ out h2
  intro t ht
  simp only [Bool.or_eq_true] at ht ⊢
  rcases ht with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

theorem mateS {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (i j : Fin n) (hA : Adj i j = true)
    (q : Option (ℕ × Bool)) (hq : ∀ p, Dm (n + n) D out (ws i) p → p = q) :
    ∃ g s, q = some (g, s) ∧ Dm (n + n) D out (ws i) (some (g, s)) ∧
      Kp n D out (wo j) (some (g, !s)) := by
  have hF := aloneFs hG i
  have hFo := aloneFo hG j
  obtain ⟨hWF, hout, hn2, hws, hwo, hsem, hbig, hoth⟩ := hG
  have hx1 : vl D (inp n (fun t => decide (t = wo j) || decide (t = ws i))) out = true := by
    have h := hsem i j
    rw [hA] at h
    rw [← h]
    apply vl_congr D _ _ (by rw [inp_len, inp_len])
    intro t
    rw [inp_get, inp_get]
    congr 1
    cases decide (t = wo j) <;> cases decide (t = ws i) <;> rfl
  obtain ⟨g, s, h1, h2, _, h4⟩ := mateG hWF out hout (ws i) (wo j) hx1 hFo (by
    intro hr
    have := reach_true hWF (inp n (fun t => decide (t = ws i))) (inp_len _ _) hr (by
      rw [vl_in D _ (inp_len _ _) (ws i) (hws i), inp_get]
      simp [hws i])
    rw [hF] at this
    exact Bool.noConfusion this) q hq
  exact ⟨g, s, h1, h2, h4⟩

theorem mateO {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (i j : Fin n) (hA : Adj i j = true)
    (q : Option (ℕ × Bool)) (hq : ∀ p, Dm (n + n) D out (wo j) p → p = q) :
    ∃ g s, q = some (g, s) ∧ Dm (n + n) D out (wo j) (some (g, s)) ∧
      Kp n D out (ws i) (some (g, !s)) := by
  have hF := aloneFs hG i
  have hFo := aloneFo hG j
  obtain ⟨hWF, hout, hn2, hws, hwo, hsem, hbig, hoth⟩ := hG
  have hx1 : vl D (inp n (fun t => decide (t = ws i) || decide (t = wo j))) out = true := by
    have h := hsem i j
    rw [hA] at h
    exact h
  obtain ⟨g, s, h1, h2, _, h4⟩ := mateG hWF out hout (wo j) (ws i) hx1 hF (by
    intro hr
    have := reach_true hWF (inp n (fun t => decide (t = wo j))) (inp_len _ _) hr (by
      rw [vl_in D _ (inp_len _ _) (wo j) (hwo j), inp_get]
      simp [hwo j])
    rw [hFo] at this
    exact Bool.noConfusion this) q hq
  exact ⟨g, s, h1, h2, h4⟩

theorem prK {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (i j : Fin n)
    (hP : ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) (p : Option (ℕ × Bool)) :
    Kp n D out (ws i) p ↔ Kp n D out (wo j) p := by
  obtain ⟨hWF, hout, hn2, hws, hwo, hsem, hbig, hoth⟩ := hG
  exact eqvK hWF out hout (ws i) (wo j)
    (fun p hp => dm_k hWF out (wo j) (hwo j) p ((hP p).1 hp))
    (fun p hp => dm_k hWF out (ws i) (hws i) p ((hP p).2 hp)) p

theorem prAut {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (i j i' j' : Fin n)
    (hP : ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)
    (hP' : ∀ p, Dm (n + n) D out (ws i') p ↔ Dm (n + n) D out (wo j') p) :
    Adj i j' = Adj i' j := by
  obtain ⟨hWF, hout, hn2, hws, hwo, hsem, hbig, hoth⟩ := hG
  have e1 := eqvOut hWF out hout (wo j') (ws i')
    (fun p hp => dm_k hWF out (ws i') (hws i') p ((hP' p).2 hp))
    (fun p hp => dm_k hWF out (wo j') (hwo j') p ((hP' p).1 hp))
    (fun t => decide (t = ws i))
  have e2 := eqvOut hWF out hout (ws i) (wo j)
    (fun p hp => dm_k hWF out (wo j) (hwo j) p ((hP p).1 hp))
    (fun p hp => dm_k hWF out (ws i) (hws i) p ((hP p).2 hp))
    (fun t => decide (t = ws i'))
  have e3 : vl D (inp n (fun t => decide (t = ws i) || decide (t = ws i'))) out =
      vl D (inp n (fun t => decide (t = ws i') || decide (t = ws i))) out := by
    apply vl_congr D _ _ (by rw [inp_len, inp_len])
    intro t
    rw [inp_get, inp_get]
    congr 1
    cases decide (t = ws i) <;> cases decide (t = ws i') <;> rfl
  rw [← hsem i j', e1, e3, e2, hsem i' j]

theorem prNon {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (i j : Fin n)
    (hP : ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) :
    Adj i j = false := by
  have hF := aloneFs hG i
  obtain ⟨hWF, hout, hn2, hws, hwo, hsem, hbig, hoth⟩ := hG
  have e1 := eqvOut hWF out hout (wo j) (ws i)
    (fun p hp => dm_k hWF out (ws i) (hws i) p ((hP p).2 hp))
    (fun p hp => dm_k hWF out (wo j) (hwo j) p ((hP p).1 hp))
    (fun t => decide (t = ws i))
  have e3 : vl D (inp n (fun t => decide (t = ws i) || decide (t = ws i))) out =
      vl D (inp n (fun t => decide (t = ws i))) out := by
    apply vl_congr D _ _ (by rw [inp_len, inp_len])
    intro t
    rw [inp_get, inp_get]
    congr 1
    cases decide (t = ws i) <;> rfl
  rw [← hsem i j, e1, e3, hF]

theorem bnot_inj (a b : Bool) (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem uncG {n : ℕ} {D : BDag} {out a : ℕ} (j : ℕ) (b : Bool)
    (h : ¬ Kp n D out a (some (j, !b))) :
    ∀ j' s', (some (j, b) : Option (ℕ × Bool)) = some (j', s') → ¬ Kp n D out a (some (j', !s')) := by
  intro j' s' e
  have e' := Option.some.inj e
  have e1 : j = j' := congrArg Prod.fst e'
  have e2 : b = s' := congrArg Prod.snd e'
  subst e1
  subst e2
  exact h

theorem localPair {n : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj)
    (hdeg : ∀ j i1 i2 i3, Adj i1 j = true → Adj i2 j = true → Adj i3 j = true →
      i1 = i2 ∨ i1 = i3 ∨ i2 = i3)
    (hnb : ∀ i, ∃ j1 j2, j1 ≠ j2 ∧ ∀ j, Adj i j = true ↔ (j = j1 ∨ j = j2))
    (hadj : ∀ i j, Adj i j = true → NS (n + n) D out (ws i) ∨ NS (n + n) D out (wo j))
    (hle2 : ∀ w p1 p2 p3, Dm (n + n) D out w p1 → Dm (n + n) D out w p2 → Dm (n + n) D out w p3 →
      p1 = p2 ∨ p1 = p3 ∨ p2 = p3)
    (hpair : ∀ j, NS (n + n) D out (wo j) →
      ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)
    (i : Fin n) (hi : ¬ NS (n + n) D out (ws i)) :
    ∃ j, ¬ NS (n + n) D out (wo j) ∧ ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p := by
  classical
  have hWF := hG.1
  have hout := hG.2.1
  have hws := hG.2.2.2.1
  have hwo := hG.2.2.2.2.1
  have hsem := hG.2.2.2.2.2.1
  have nsPr : ∀ z y, (∀ p, Dm (n + n) D out (ws z) p ↔ Dm (n + n) D out (wo y) p) →
      NS (n + n) D out (wo y) → NS (n + n) D out (ws z) := by
    intro z y hz ⟨p1, p2, hne, h1, h2⟩
    exact ⟨p1, p2, hne, (hz p1).2 h1, (hz p2).2 h2⟩
  obtain ⟨q, hq⟩ := single hi
  obtain ⟨j1, j2, hj12, hnbi⟩ := hnb i
  have hA1 : Adj i j1 = true := (hnbi j1).2 (Or.inl rfl)
  have hNS1 : NS (n + n) D out (wo j1) := by
    rcases hadj i j1 hA1 with h | h
    · exact absurd h hi
    · exact h
  obtain ⟨x, hx⟩ := hpair j1 hNS1
  have hNSx := nsPr x j1 hx hNS1
  obtain ⟨g, s, hqe, hDq, hKm⟩ := mateS hG i j1 hA1 q hq
  have hKx := prK hG x j1 hx
  have hma : Kp n D out (ws x) (some (g, !s)) := (hKx _).2 hKm
  have hua : ¬ Kp n D out (ws x) (some (g, s)) := by
    intro hk
    have e : i = x := antiKs hG i x (fun p hp => by rw [hq p hp, hqe]; exact hk)
    rw [e] at hi
    exact hi hNSx
  have hua' : ¬ Kp n D out (ws x) (some (g, !(!s))) := by
    rw [Bool.not_not]; exact hua
  have sn : ∀ y, Adj x y = true → ¬ NS (n + n) D out (wo y) →
      (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo y) p) ∨
      ∃ gy sy, (gy, sy) ≠ (g, s) ∧ Kp n D out (ws x) (some (gy, !sy)) ∧
        ¬ Kp n D out (ws x) (some (gy, sy)) ∧
        (∀ p, Dm (n + n) D out (wo y) p → p = some (gy, sy)) ∧
        Dm (n + n) D out (wo y) (some (gy, sy)) := by
    intro y hAy hy
    obtain ⟨qy, hqy⟩ := single hy
    obtain ⟨gy, sy, hqye, hDqy, hKmy⟩ := mateO hG x y hAy qy hqy
    by_cases he : (gy, sy) = (g, s)
    · left
      have e1 : gy = g := congrArg Prod.fst he
      have e2 : sy = s := congrArg Prod.snd he
      rw [e1, e2] at hDqy hqye
      intro p
      constructor
      · intro hp; rw [hq p hp, hqe]; exact hDqy
      · intro hp; rw [hqy p hp, hqye]; exact hDq
    · right
      refine ⟨gy, sy, he, hKmy, ?_, fun p hp => by rw [hqy p hp, hqye], hDqy⟩
      intro hk
      have e : y = j1 := antiKo hG y j1 (fun p hp => by
        rw [hqy p hp, hqye]; exact (hKx _).1 hk)
      rw [e] at hy
      exact hy hNS1
  have crossC : ∀ (ys yn : Fin n) (gy : ℕ) (sy : Bool), ys ≠ yn → Adj x yn = true →
      NS (n + n) D out (wo yn) → (gy, sy) ≠ (g, s) → Kp n D out (ws x) (some (gy, !sy)) →
      ¬ Kp n D out (ws x) (some (gy, sy)) →
      (∀ p, Dm (n + n) D out (wo ys) p → p = some (gy, sy)) → False := by
    intro ys yn gy sy hne hAn hNSn he hKmy huy hqy
    obtain ⟨z, hz⟩ := hpair yn hNSn
    have hNSz := nsPr z yn hz hNSn
    have hKz := prK hG z yn hz
    have huy' : ¬ Kp n D out (ws x) (some (gy, !(!sy))) := by
      rw [Bool.not_not]; exact huy
    have hd12 : (some (g, !s) : Option (ℕ × Bool)) ≠ some (gy, !sy) := by
      intro e
      have e' := Option.some.inj e
      have e1 : g = gy := congrArg Prod.fst e'
      have e2 : (!s) = (!sy) := congrArg Prod.snd e'
      apply he
      rw [e1, bnot_inj s sy e2]
    have badA : ∀ (j : ℕ) (b : Bool), Kp n D out (ws x) (some (j, b)) →
        ¬ Kp n D out (ws x) (some (j, !b)) → Kp n D out (wo yn) (some (j, !b)) → False := by
      intro j b hπ hπu hmate
      by_cases e1 : (some (j, b) : Option (ℕ × Bool)) = some (g, !s)
      · have e' := Option.some.inj e1
        have ea : j = g := congrArg Prod.fst e'
        have eb : b = !s := congrArg Prod.snd e'
        rw [ea, eb, Bool.not_not] at hmate
        have hk : Kp n D out (ws z) (some (g, s)) := (hKz _).2 hmate
        have e : i = z := antiKs hG i z (fun p hp => by rw [hq p hp, hqe]; exact hk)
        rw [e] at hi
        exact hi hNSz
      · by_cases e2 : (some (j, b) : Option (ℕ × Bool)) = some (gy, !sy)
        · have e' := Option.some.inj e2
          have ea : j = gy := congrArg Prod.fst e'
          have eb : b = !sy := congrArg Prod.snd e'
          rw [ea, eb, Bool.not_not] at hmate
          exact hne (antiKo hG ys yn (fun p hp => by rw [hqy p hp]; exact hmate))
        · exact tbound hWF out hout (ws x) hle2 (some (g, !s)) (some (gy, !sy)) (some (j, b))
            hd12 (Ne.symm e1) (Ne.symm e2) hma hKmy hπ
            (uncG g (!s) hua') (uncG gy (!sy) huy') (uncG j b hπu)
    have hval : vl D (inp n (fun t => decide (t = ws x) || decide (t = wo yn))) out = true := by
      rw [hsem x yn]; exact hAn
    have hcf := crossFree hWF (ws x) (wo yn) (by
      intro j hj hop
      have hok : ∀ b : Bool, okp D (some (j, b)) :=
        fun b => ⟨hj, by rw [getD_get D j hj]; exact hop⟩
      constructor
      · rintro ⟨a1, a2, b2, _⟩
        refine badA j false ⟨hok false, by rw [rdw_f D out j hj]; exact a1⟩ ?_
          (show Kp n D out (wo yn) (some (j, true)) from
            ⟨hok true, by rw [rdw_t D out j hj]; exact b2⟩)
        intro hk
        have hk' : Kp n D out (ws x) (some (j, true)) := hk
        have := hk'.2
        rw [rdw_t D out j hj, a2] at this
        exact Bool.noConfusion this
      · rintro ⟨a1, a2, b2, _⟩
        refine badA j true ⟨hok true, by rw [rdw_t D out j hj]; exact a1⟩ ?_
          (show Kp n D out (wo yn) (some (j, false)) from
            ⟨hok false, by rw [rdw_f D out j hj]; exact b2⟩)
        intro hk
        have hk' : Kp n D out (ws x) (some (j, false)) := hk
        have := hk'.2
        rw [rdw_f D out j hj, a2] at this
        exact Bool.noConfusion this) out hout hval
    rcases hcf with h | h
    · rw [aloneFs hG x] at h; exact Bool.noConfusion h
    · rw [aloneFo hG yn] at h; exact Bool.noConfusion h
  obtain ⟨y1, y2, hy12, hnbx⟩ := hnb x
  have hAy1 : Adj x y1 = true := (hnbx y1).2 (Or.inl rfl)
  have hAy2 : Adj x y2 = true := (hnbx y2).2 (Or.inr rfl)
  by_cases n1 : NS (n + n) D out (wo y1)
  · by_cases n2 : NS (n + n) D out (wo y2)
    · exfalso
      obtain ⟨z1, hz1⟩ := hpair y1 n1
      obtain ⟨z2, hz2⟩ := hpair y2 n2
      have a1 : Adj z1 j1 = true := by rw [← prAut hG x j1 z1 y1 hx hz1]; exact hAy1
      have a2 : Adj z2 j1 = true := by rw [← prAut hG x j1 z2 y2 hx hz2]; exact hAy2
      rcases hdeg j1 i z1 z2 hA1 a1 a2 with e | e | e
      · rw [e] at hi; exact hi (nsPr z1 y1 hz1 n1)
      · rw [e] at hi; exact hi (nsPr z2 y2 hz2 n2)
      · apply hy12
        apply antiKo hG y1 y2
        intro p hp
        have h1 := (hz1 p).2 hp
        rw [e] at h1
        exact dm_k hWF out (wo y2) (hwo y2) p ((hz2 p).1 h1)
    · rcases sn y2 hAy2 n2 with h | ⟨gy, sy, he, hk, hu, hun, _⟩
      · exact ⟨y2, n2, h⟩
      · exact absurd (crossC y2 y1 gy sy (Ne.symm hy12) hAy1 n1 he hk hu hun) id
  · by_cases n2 : NS (n + n) D out (wo y2)
    · rcases sn y1 hAy1 n1 with h | ⟨gy, sy, he, hk, hu, hun, _⟩
      · exact ⟨y1, n1, h⟩
      · exact absurd (crossC y1 y2 gy sy hy12 hAy2 n2 he hk hu hun) id
    · rcases sn y1 hAy1 n1 with h | ⟨g1, s1, he1, hk1, hu1, hun1, hd1⟩
      · exact ⟨y1, n1, h⟩
      · rcases sn y2 hAy2 n2 with h | ⟨g2, s2, he2, hk2, hu2, hun2, hd2⟩
        · exact ⟨y2, n2, h⟩
        · exfalso
          have hu1' : ¬ Kp n D out (ws x) (some (g1, !(!s1))) := by rw [Bool.not_not]; exact hu1
          have hu2' : ¬ Kp n D out (ws x) (some (g2, !(!s2))) := by rw [Bool.not_not]; exact hu2
          have d1 : (some (g, !s) : Option (ℕ × Bool)) ≠ some (g1, !s1) := by
            intro e
            have e' := Option.some.inj e
            have ea : g = g1 := congrArg Prod.fst e'
            have eb : (!s) = (!s1) := congrArg Prod.snd e'
            apply he1
            rw [ea, bnot_inj s s1 eb]
          have d2 : (some (g, !s) : Option (ℕ × Bool)) ≠ some (g2, !s2) := by
            intro e
            have e' := Option.some.inj e
            have ea : g = g2 := congrArg Prod.fst e'
            have eb : (!s) = (!s2) := congrArg Prod.snd e'
            apply he2
            rw [ea, bnot_inj s s2 eb]
          have d3 : (some (g1, !s1) : Option (ℕ × Bool)) ≠ some (g2, !s2) := by
            intro e
            have e' := Option.some.inj e
            have ea : g1 = g2 := congrArg Prod.fst e'
            have eb : (!s1) = (!s2) := congrArg Prod.snd e'
            have es : s1 = s2 := bnot_inj s1 s2 eb
            apply hy12
            apply antiKo hG y1 y2
            intro p hp
            rw [hun1 p hp, ea, es]
            exact dm_k hWF out (wo y2) (hwo y2) _ hd2
          exact tbound hWF out hout (ws x) hle2 (some (g, !s)) (some (g1, !s1)) (some (g2, !s2))
            d1 d2 d3 hma hk1 hk2 (uncG g (!s) hua') (uncG g1 (!s1) hu1') (uncG g2 (!s2) hu2')

def par2 (n : ℕ) (x : ZMod (2 * n)) : Bool := decide (x.val % 2 = 1)

theorem par_succ (n : ℕ) (hn : 1 ≤ n) (x : ZMod (2 * n)) : par2 n (x + 1) = !par2 n x := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have h1 : (1 : ZMod (2 * n)).val = 1 := by
    have h := ZMod.val_natCast (2 * n) 1
    rw [Nat.cast_one] at h
    rw [h]
    exact Nat.mod_eq_of_lt (by omega)
  have hx := ZMod.val_lt x
  unfold par2
  rw [ZMod.val_add, h1]
  by_cases hlt : x.val + 1 < 2 * n
  · rw [Nat.mod_eq_of_lt hlt]
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h
    · have h' : (x.val + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (x.val + 1) % 2 = 0 := by omega
      simp [h, h']
  · have e : x.val + 1 = 2 * n := by omega
    rw [e, Nat.mod_self]
    have e2 : x.val % 2 = 1 := by omega
    simp [e2]

theorem par_add (n : ℕ) (hn : 1 ≤ n) (x : ZMod (2 * n)) (k : ℕ) :
    par2 n (x + (k : ZMod (2 * n))) = (par2 n x != decide (k % 2 = 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x + ((k + 1 : ℕ) : ZMod (2 * n)) = (x + (k : ZMod (2 * n))) + 1 := by
      push_cast; ring
    rw [e, par_succ n hn, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : ¬ ((k + 1) % 2 = 1) := by omega
      simp [h, h']

theorem two_ne (n : ℕ) (hn : 2 ≤ n) : (2 : ZMod (2 * n)) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod (2 * n)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by omega) h'
  omega

theorem cast_inj (n : ℕ) (k l : ℕ) (hk : k < 2 * n) (hl : l < 2 * n)
    (h : (k : ZMod (2 * n)) = (l : ZMod (2 * n))) : k = l := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
  exact h

theorem two_mul_zero (n : ℕ) (hn : 1 ≤ n) (y : ZMod (2 * n)) (h : 2 * y = 0) :
    y = 0 ∨ y = ((n : ℕ) : ZMod (2 * n)) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hy := ZMod.val_lt y
  have hc := ZMod.natCast_zmod_val y
  rw [← hc] at h
  have h' : ((2 * y.val : ℕ) : ZMod (2 * n)) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have hd : n ∣ y.val := (Nat.mul_dvd_mul_iff_left (by omega)).mp h'
  obtain ⟨c, hcv⟩ := hd
  have hc2 : c = 0 ∨ c = 1 := by
    rcases Nat.lt_or_ge c 2 with h2 | h2
    · omega
    · exfalso
      have : n * 2 ≤ n * c := Nat.mul_le_mul_left n h2
      omega
  rcases hc2 with e | e
  · left
    rw [← hc, hcv, e]
    simp
  · right
    rw [← hc, hcv, e]
    simp

theorem prog (n : ℕ) (h2 : (2 : ZMod (2 * n)) ≠ 0) (φ : ZMod (2 * n) → ZMod (2 * n))
    (Dom : ZMod (2 * n) → Prop)
    (hinj : ∀ x y, Dom x → Dom y → φ x = φ y → x = y)
    (hstep : ∀ x, Dom x → Dom (x + 1) → φ (x + 1) = φ x + 1 ∨ φ x = φ (x + 1) + 1)
    (a c ε : ZMod (2 * n)) (hε : ε = 1 ∨ ε = -1) (L : ℕ)
    (hDom : ∀ k, k < L → Dom (a + (k : ZMod (2 * n)))) (h0 : φ a = c)
    (h1 : 1 < L → φ (a + 1) = c + ε) :
    ∀ k, k < L → φ (a + (k : ZMod (2 * n))) = c + ε * (k : ZMod (2 * n)) := by
  have key : ∀ k, (k < L → φ (a + (k : ZMod (2 * n))) = c + ε * (k : ZMod (2 * n))) ∧
      (k + 1 < L → φ (a + ((k + 1 : ℕ) : ZMod (2 * n))) = c + ε * ((k + 1 : ℕ) : ZMod (2 * n))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => by simp [h0], fun h => ?_⟩
      have := h1 (by omega)
      simpa using this
    | succ k ih =>
      refine ⟨ih.2, fun h => ?_⟩
      have e0 := ih.1 (by omega)
      have e1 := ih.2 (by omega)
      have d0 := hDom k (by omega)
      have d1 := hDom (k + 1) (by omega)
      have d2 := hDom (k + 1 + 1) h
      have hx1 : a + ((k + 1 + 1 : ℕ) : ZMod (2 * n)) = (a + ((k + 1 : ℕ) : ZMod (2 * n))) + 1 := by
        push_cast; ring
      rw [hx1] at d2 ⊢
      rcases hstep _ d1 d2 with hs | hs
      · rcases hε with he | he
        · rw [hs, e1, he]; push_cast; ring
        · exfalso
          have : φ ((a + ((k + 1 : ℕ) : ZMod (2 * n))) + 1) = φ (a + (k : ZMod (2 * n))) := by
            rw [hs, e1, e0, he]; push_cast; ring
          have e := hinj _ _ d2 d0 this
          apply h2
          have e' : (a + ((k + 1 : ℕ) : ZMod (2 * n))) + 1 - (a + (k : ZMod (2 * n))) = 0 := by
            rw [e]; ring
          have : (2 : ZMod (2 * n)) = (a + ((k + 1 : ℕ) : ZMod (2 * n))) + 1 - (a + (k : ZMod (2 * n))) := by
            push_cast; ring
          rw [this, e']
      · rcases hε with he | he
        · exfalso
          have : φ ((a + ((k + 1 : ℕ) : ZMod (2 * n))) + 1) = φ (a + (k : ZMod (2 * n))) := by
            have hs' : φ ((a + ((k + 1 : ℕ) : ZMod (2 * n))) + 1) =
                φ (a + ((k + 1 : ℕ) : ZMod (2 * n))) - 1 := by rw [hs]; ring
            rw [hs', e1, e0, he]; push_cast; ring
          have e := hinj _ _ d2 d0 this
          apply h2
          have e' : (a + ((k + 1 : ℕ) : ZMod (2 * n))) + 1 - (a + (k : ZMod (2 * n))) = 0 := by
            rw [e]; ring
          have : (2 : ZMod (2 * n)) = (a + ((k + 1 : ℕ) : ZMod (2 * n))) + 1 - (a + (k : ZMod (2 * n))) := by
            push_cast; ring
          rw [this, e']
        · have hs' : φ ((a + ((k + 1 : ℕ) : ZMod (2 * n))) + 1) =
              φ (a + ((k + 1 : ℕ) : ZMod (2 * n))) - 1 := by rw [hs]; ring
          rw [hs', e1, he]; push_cast; ring
  intro k hk
  exact (key k).1 hk

theorem bne_not (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

theorem cycBasics (n : ℕ) (h4 : 4 ≤ n) (φ : ZMod (2 * n) → ZMod (2 * n))
    (Dom : ZMod (2 * n) → Prop)
    (hD1 : ∀ x, Dom x → Dom (φ x) ∧ φ (φ x) = x ∧ par2 n (φ x) = !par2 n x)
    (hD2 : ∀ x y, Dom x → Dom y → par2 n x ≠ par2 n y →
      ((y = x + 1 ∨ x = y + 1) ↔ (φ x = φ y + 1 ∨ φ y = φ x + 1))) :
    (∀ x y, Dom x → Dom y → φ x = φ y → x = y) ∧
    (∀ x, Dom x → Dom (x + 1) → φ (x + 1) = φ x + 1 ∨ φ x = φ (x + 1) + 1) ∧
    (∀ a, Dom a → (¬ Dom (a + 1) ∨ ¬ Dom (a - 1)) → ¬ Dom (φ a + 1) ∨ ¬ Dom (φ a - 1)) := by
  have h2 := two_ne n (by omega)
  have hinj : ∀ x y, Dom x → Dom y → φ x = φ y → x = y := by
    intro x y hx hy h
    rw [← (hD1 x hx).2.1, h, (hD1 y hy).2.1]
  have psn : ∀ x : ZMod (2 * n), par2 n x ≠ par2 n (x + 1) := by
    intro x
    rw [par_succ n (by omega)]
    cases par2 n x <;> decide
  have hstep : ∀ x, Dom x → Dom (x + 1) → φ (x + 1) = φ x + 1 ∨ φ x = φ (x + 1) + 1 := by
    intro x hx hx1
    have := (hD2 x (x + 1) hx hx1 (psn x)).1 (Or.inl rfl)
    rcases this with h | h
    · exact Or.inr h
    · exact Or.inl h
  refine ⟨hinj, hstep, ?_⟩
  intro a ha hmiss
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨d1, d2⟩ := hc
  have dz := (hD1 a ha).1
  have hza := (hD1 a ha).2.1
  have ka := (hD2 (φ a) (φ a + 1) dz d1 (psn (φ a))).1 (Or.inl rfl)
  have psn' : par2 n (φ a) ≠ par2 n (φ a - 1) := by
    have := psn (φ a - 1)
    have e : φ a - 1 + 1 = φ a := by ring
    rw [e] at this
    exact Ne.symm this
  have kb := (hD2 (φ a) (φ a - 1) dz d2 psn').1 (Or.inr (by ring))
  rw [hza] at ka kb
  have e1 := (hD1 _ d1).1
  have e2 := (hD1 _ d2).1
  have fin : φ (φ a + 1) = φ (φ a - 1) → False := by
    intro h
    have := hinj _ _ d1 d2 h
    apply h2
    have e : (2 : ZMod (2 * n)) = (φ a + 1) - (φ a - 1) := by ring
    rw [e, this]
    ring
  rcases hmiss with hm | hm
  · have c1 : a = φ (φ a + 1) + 1 := by
      rcases ka with h | h
      · exact h
      · rw [h] at e1; exact absurd e1 hm
    have c2 : a = φ (φ a - 1) + 1 := by
      rcases kb with h | h
      · exact h
      · rw [h] at e2; exact absurd e2 hm
    apply fin
    have : φ (φ a + 1) + 1 = φ (φ a - 1) + 1 := by rw [← c1, ← c2]
    exact add_right_cancel this
  · have c1 : φ (φ a + 1) = a + 1 := by
      rcases ka with h | h
      · exfalso
        have : φ (φ a + 1) = a - 1 := eq_sub_of_add_eq h.symm
        rw [this] at e1
        exact hm e1
      · exact h
    have c2 : φ (φ a - 1) = a + 1 := by
      rcases kb with h | h
      · exfalso
        have : φ (φ a - 1) = a - 1 := eq_sub_of_add_eq h.symm
        rw [this] at e2
        exact hm e2
      · exact h
    exact fin (by rw [c1, c2])

theorem arcLemma (n : ℕ) (h4 : 4 ≤ n) (he : n % 2 = 0) (φ : ZMod (2 * n) → ZMod (2 * n))
    (Dom : ZMod (2 * n) → Prop)
    (hD1 : ∀ x, Dom x → Dom (φ x) ∧ φ (φ x) = x ∧ par2 n (φ x) = !par2 n x)
    (hD2 : ∀ x y, Dom x → Dom y → par2 n x ≠ par2 n y →
      ((y = x + 1 ∨ x = y + 1) ↔ (φ x = φ y + 1 ∨ φ y = φ x + 1)))
    (hD3 : ∀ x, Dom x → ¬ (φ x = x + 1 ∨ x = φ x + 1))
    (U V : ZMod (2 * n)) (hpar : par2 n U ≠ par2 n V) (hU : ¬ Dom U) (hV : ¬ Dom V)
    (hall : ∀ x, x ≠ U → x ≠ V → Dom x) (hne : V + 1 ≠ U) : False := by
  have hNZ : NeZero (2 * n) := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have h2 := two_ne n (by omega)
  obtain ⟨hinj, hstep, hendp⟩ := cycBasics n h4 φ Dom hD1 hD2
  have hpU : par2 n U = !par2 n V := bne_not _ _ hpar
  have hmissUV : ∀ w, ¬ Dom w → w = U ∨ w = V := by
    intro w hw
    by_contra hc
    rw [not_or] at hc
    exact hw (hall w hc.1 hc.2)
  have ppred : ∀ x : ZMod (2 * n), par2 n (x - 1) = !par2 n x := by
    intro x
    have := par_succ n hn1 (x - 1)
    have e : x - 1 + 1 = x := by ring
    rw [e] at this
    rw [this]
    cases par2 n (x - 1) <;> rfl
  have hLlt := ZMod.val_lt (U - V - 1)
  have hLc := ZMod.natCast_zmod_val (U - V - 1)
  generalize hLdef : (U - V - 1).val = L at hLlt hLc
  have hL : U = V + 1 + (L : ZMod (2 * n)) := by rw [hLc]; ring
  have hL0 : L ≠ 0 := by
    intro h0
    apply hne
    rw [hL, h0]
    simp
  have hLeven : L % 2 = 0 := by
    have h := par_add n hn1 (V + 1) L
    rw [← hL, par_succ n hn1, hpU] at h
    rcases Nat.mod_two_eq_zero_or_one L with h' | h'
    · exact h'
    · exfalso
      rw [h'] at h
      cases hv : par2 n V <;> rw [hv] at h <;> simp at h
  have domArc : ∀ k, k < L → Dom (V + 1 + (k : ZMod (2 * n))) := by
    intro k hk
    apply hall
    · intro h
      rw [hL] at h
      have := add_left_cancel h
      exact absurd (cast_inj n k L (by omega) hLlt this) (by omega)
    · intro h
      have h' : ((k + 1 : ℕ) : ZMod (2 * n)) = 0 := by
        push_cast
        have e : V + 1 + (k : ZMod (2 * n)) - V = 0 := by rw [h]; ring
        rw [← e]; ring
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by omega) h'
      omega
  have da : Dom (V + 1) := by
    have := domArc 0 (by omega)
    simpa using this
  have hz := hendp (V + 1) da (Or.inr (by
    have e : V + 1 - 1 = V := by ring
    rw [e]; exact hV))
  have pz : par2 n (φ (V + 1)) = par2 n V := by
    rw [(hD1 _ da).2.2, par_succ n hn1]
    cases par2 n V <;> rfl
  have hzU : φ (V + 1) + 1 = U ∨ φ (V + 1) - 1 = U := by
    rcases hz with h | h
    · rcases hmissUV _ h with e | e
      · exact Or.inl e
      · exfalso
        have := par_succ n hn1 (φ (V + 1))
        rw [e, pz] at this
        cases hv : par2 n V <;> rw [hv] at this <;> exact Bool.noConfusion this
    · rcases hmissUV _ h with e | e
      · exact Or.inr e
      · exfalso
        have := ppred (φ (V + 1))
        rw [e, pz] at this
        cases hv : par2 n V <;> rw [hv] at this <;> exact Bool.noConfusion this
  have dom1 : 1 < L → Dom (V + 1 + 1) := by
    intro h
    have := domArc 1 h
    simpa using this
  rcases hzU with hzu | hzu
  · have hp := prog n h2 φ Dom hinj hstep (V + 1) (φ (V + 1)) (-1) (Or.inr rfl) L domArc rfl (by
      intro h1L
      rcases hstep (V + 1) da (dom1 h1L) with hs | hs
      · exfalso
        have := (hD1 _ (dom1 h1L)).1
        rw [hs, hzu] at this
        exact hU this
      · rw [hs]; ring)
    obtain ⟨k0, hk0⟩ : ∃ k0, L = 2 * k0 + 2 := ⟨L / 2 - 1, by omega⟩
    have hx := hp k0 (by omega)
    have hLcast : (L : ZMod (2 * n)) = 2 * (k0 : ZMod (2 * n)) + 2 := by
      rw [hk0]; push_cast; ring
    apply hD3 _ (domArc k0 (by omega))
    left
    rw [hx]
    have hzv : φ (V + 1) = U - 1 := by rw [← hzu]; ring
    rw [hzv, hL, hLcast]
    ring
  · have hzv : φ (V + 1) = U + 1 := by rw [← hzu]; ring
    have hp := prog n h2 φ Dom hinj hstep (V + 1) (φ (V + 1)) 1 (Or.inl rfl) L domArc rfl (by
      intro h1L
      rcases hstep (V + 1) da (dom1 h1L) with hs | hs
      · exact hs
      · exfalso
        have := (hD1 _ (dom1 h1L)).1
        have e : φ (V + 1 + 1) = U := by
          have : φ (V + 1 + 1) = φ (V + 1) - 1 := by rw [hs]; ring
          rw [this, hzv]; ring
        rw [e] at this
        exact hU this)
    obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hb := hp L' (by omega)
    have db := domArc L' (by omega)
    have hLcast : (L : ZMod (2 * n)) = (L' : ZMod (2 * n)) + 1 := by
      rw [hL']; push_cast; ring
    have hbU : V + 1 + (L' : ZMod (2 * n)) + 1 = U := by rw [hL, hLcast]; ring
    have hzb := hendp _ db (Or.inl (by rw [hbU]; exact hU))
    have pb : par2 n (V + 1 + (L' : ZMod (2 * n))) = par2 n V := by
      have := par_succ n hn1 (V + 1 + (L' : ZMod (2 * n)))
      rw [hbU, hpU] at this
      exact (bnot_inj _ _ this).symm
    have pzb : par2 n (φ (V + 1 + (L' : ZMod (2 * n)))) = par2 n U := by
      rw [(hD1 _ db).2.2, pb, hpU]
    have hzV : φ (V + 1 + (L' : ZMod (2 * n))) + 1 = V ∨ φ (V + 1 + (L' : ZMod (2 * n))) - 1 = V := by
      rcases hzb with h | h
      · rcases hmissUV _ h with e | e
        · exfalso
          have := par_succ n hn1 (φ (V + 1 + (L' : ZMod (2 * n))))
          rw [e, pzb] at this
          cases hv : par2 n U <;> rw [hv] at this <;> exact Bool.noConfusion this
        · exact Or.inl e
      · rcases hmissUV _ h with e | e
        · exfalso
          have := ppred (φ (V + 1 + (L' : ZMod (2 * n))))
          rw [e, pzb] at this
          cases hv : par2 n U <;> rw [hv] at this <;> exact Bool.noConfusion this
        · exact Or.inr e
    rcases hzV with hv | hv
    · have h2z : 2 * (U - V) = 0 := by
        have e1 : φ (V + 1 + (L' : ZMod (2 * n))) = V - 1 := eq_sub_of_add_eq hv
        rw [hb, hzv] at e1
        have e2 : (L' : ZMod (2 * n)) = U - V - 2 := by rw [← hbU]; ring
        rw [e2] at e1
        have : 2 * (U - V) = (U + 1 + 1 * (U - V - 2)) - (V - 1) := by ring
        rw [this, e1]; ring
      rcases two_mul_zero n hn1 _ h2z with e | e
      · apply hpar
        have : U = V := by
          have : U = (U - V) + V := by ring
          rw [this, e]; ring
        rw [this]
      · apply hpar
        have hUV : U = V + ((n : ℕ) : ZMod (2 * n)) := by
          have : U = (U - V) + V := by ring
          rw [this, e]; ring
        rw [hUV, par_add n hn1 V n, he]
        cases par2 n V <;> rfl
    · have e1 : φ (V + 1 + (L' : ZMod (2 * n))) = V + 1 := sub_eq_iff_eq_add.mp hv
      have e2 := (hD1 _ db).2.1
      rw [e1, hzv] at e2
      apply h2
      have : (2 : ZMod (2 * n)) = (U + 1) - (V + 1 + (L' : ZMod (2 * n))) + (V + 1 + (L' : ZMod (2 * n)) + 1 - U) := by
        ring
      rw [this, e2, hbU]
      ring

theorem clnum (n : ℕ) (h4 : 4 ≤ n) (he : n % 2 = 0) (φ : ZMod (2 * n) → ZMod (2 * n))
    (Dom : ZMod (2 * n) → Prop)
    (hD1 : ∀ x, Dom x → Dom (φ x) ∧ φ (φ x) = x ∧ par2 n (φ x) = !par2 n x)
    (hD2 : ∀ x y, Dom x → Dom y → par2 n x ≠ par2 n y →
      ((y = x + 1 ∨ x = y + 1) ↔ (φ x = φ y + 1 ∨ φ y = φ x + 1)))
    (hD3 : ∀ x, Dom x → ¬ (φ x = x + 1 ∨ x = φ x + 1))
    (hcase : (∀ x, Dom x) ∨ ∃ U V, par2 n U ≠ par2 n V ∧ ¬ Dom U ∧ ¬ Dom V ∧
      ∀ x, x ≠ U → x ≠ V → Dom x) : False := by
  have hNZ : NeZero (2 * n) := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have h2 := two_ne n (by omega)
  rcases hcase with hall | ⟨U, V, hpar, hU, hV, hall⟩
  · obtain ⟨hinj, hstep, _⟩ := cycBasics n h4 φ Dom hD1 hD2
    have p0 : par2 n (0 : ZMod (2 * n)) = false := by simp [par2]
    have pz : par2 n (φ 0) = true := by rw [(hD1 0 (hall 0)).2.2, p0]; rfl
    rcases hstep 0 (hall 0) (hall _) with hs | hs
    · have hp := prog n h2 φ Dom hinj hstep 0 (φ 0) 1 (Or.inl rfl) (2 * n) (fun k _ => hall _) rfl
        (fun _ => hs)
      have hzz := hp (φ 0).val (ZMod.val_lt _)
      rw [ZMod.natCast_zmod_val, zero_add, (hD1 0 (hall 0)).2.1] at hzz
      have h2z : 2 * φ 0 = 0 := by
        have e : 2 * φ 0 = φ 0 + 1 * φ 0 := by ring
        rw [e, ← hzz]
      rcases two_mul_zero n hn1 _ h2z with e | e
      · rw [e, p0] at pz
        exact Bool.noConfusion pz
      · have := par_add n hn1 0 n
        rw [zero_add, ← e, pz, p0, he] at this
        simp at this
    · have hs' : φ (0 + 1) = φ 0 + -1 := by
        have h' := eq_sub_of_add_eq hs.symm
        rw [h']; ring
      have hp := prog n h2 φ Dom hinj hstep 0 (φ 0) (-1) (Or.inr rfl) (2 * n) (fun k _ => hall _) rfl
        (fun _ => hs')
      have hzodd : (φ 0).val % 2 = 1 := by
        unfold par2 at pz
        simpa using pz
      obtain ⟨t, ht⟩ : ∃ t, (φ 0).val = 2 * t + 1 := ⟨(φ 0).val / 2, by omega⟩
      have hzl := ZMod.val_lt (φ 0)
      have hx := hp t (by omega)
      have hzc : φ 0 = 2 * (t : ZMod (2 * n)) + 1 := by
        have := ZMod.natCast_zmod_val (φ 0)
        rw [ht] at this
        rw [← this]; push_cast; ring
      apply hD3 _ (hall (0 + (t : ZMod (2 * n))))
      left
      rw [hx, hzc]
      ring
  · by_cases hne : V + 1 = U
    · apply arcLemma n h4 he φ Dom hD1 hD2 hD3 V U (Ne.symm hpar) hV hU
        (fun x h1 h2' => hall x h2' h1)
      intro h
      apply h2
      have : (2 : ZMod (2 * n)) = (U + 1 - V) + (V + 1 - U) := by ring
      rw [this, h, hne]
      ring
    · exact arcLemma n h4 he φ Dom hD1 hD2 hD3 U V hpar hU hV hall hne

theorem evenCore {n r : ℕ} {D : BDag} {out : ℕ} {ws wo : Fin n → ℕ} {Adj : Fin n → Fin n → Bool}
    (hG : Gen n D out ws wo Adj) (hn : n = 2 * r) (hr : 2 ≤ r)
    (hf0 : fanout D out = 0) (hmax : ∀ w, fanout D w ≤ 2)
    (hdeg : ∀ j i1 i2 i3, Adj i1 j = true → Adj i2 j = true → Adj i3 j = true →
      i1 = i2 ∨ i1 = i3 ∨ i2 = i3)
    (hnb : ∀ i, ∃ j1 j2, j1 ≠ j2 ∧ ∀ j, Adj i j = true ↔ (j = j1 ∨ j = j2))
    (hadj : ∀ i j, Adj i j = true → NS (n + n) D out (ws i) ∨ NS (n + n) D out (wo j))
    (Rs Co : Finset (Fin n)) (hRs : ∀ i, i ∈ Rs ↔ NS (n + n) D out (ws i))
    (hCo : ∀ j, j ∈ Co ↔ NS (n + n) D out (wo j))
    (hB : ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ fanout D w)).card ≤ Rs.card)
    (hRc : Rs.card ≤ r + 1) (hCc : r ≤ Co.card)
    (ps po : Fin n → ZMod (2 * n)) (c : Bool) (hpsi : Function.Injective ps)
    (hpoi : Function.Injective po)
    (hpps : ∀ i, par2 n (ps i) = c) (hppo : ∀ j, par2 n (po j) = !c)
    (hcov : ∀ x, (∃ i, ps i = x) ∨ ∃ j, po j = x)
    (hAdjP : ∀ i j, Adj i j = true ↔ (po j = ps i + 1 ∨ ps i = po j + 1)) : False := by
  classical
  have hWF := hG.1
  have hout := hG.2.1
  have hws := hG.2.2.2.1
  have hwo := hG.2.2.2.2.1
  have f2 : ∀ i i' j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) →
      (∀ p, Dm (n + n) D out (ws i') p ↔ Dm (n + n) D out (wo j) p) → i = i' := by
    intro i i' j h h'
    exact antiKs hG i i' (fun p hp => dm_k hWF out (ws i') (hws i') p ((h' p).2 ((h p).1 hp)))
  have f1 : ∀ i j j', (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) →
      (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j') p) → j = j' := by
    intro i j j' h h'
    exact antiKo hG j j' (fun p hp => dm_k hWF out (wo j') (hwo j') p ((h' p).1 ((h p).2 hp)))
  have hwsInj : ∀ i i', ws i = ws i' → i = i' := by
    intro i i' e
    exact antiKs hG i i' (fun p hp => by rw [← e]; exact dm_k hWF out (ws i) (hws i) p hp)
  obtain ⟨hT1, hle2⟩ := tight hWF hout hf0 hmax (Rs.image ws)
    (by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨i, _, rfl⟩ := ha
      have := hws i
      omega)
    (by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      exact (hRs i).1 hi)
    (by
      intro a ha b hb hsub
      rw [Finset.mem_image] at ha hb
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨i', _, rfl⟩ := hb
      have e : i' = i := antiKs hG i' i (fun p hp => dm_k hWF out (ws i) (hws i) p (hsub p hp))
      rw [e])
    (by
      rw [Finset.card_image_of_injOn (fun i _ i' _ e => hwsInj i i' e)]
      exact hB)
  have hpair : ∀ j, NS (n + n) D out (wo j) →
      ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p := by
    intro j hj
    obtain ⟨a, ha, hD⟩ := hT1 (wo j) (by have := hwo j; omega) hj
    rw [Finset.mem_image] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact ⟨i, hD⟩
  have hloc := localPair hG hdeg hnb hadj hle2 hpair
  have nsPr : ∀ i j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) →
      (NS (n + n) D out (ws i) ↔ NS (n + n) D out (wo j)) := by
    intro i j h
    constructor
    · rintro ⟨p1, p2, hne, h1, h2⟩
      exact ⟨p1, p2, hne, (h p1).1 h1, (h p2).1 h2⟩
    · rintro ⟨p1, p2, hne, h1, h2⟩
      exact ⟨p1, p2, hne, (h p1).2 h1, (h p2).2 h2⟩
  have hinjS : ((Finset.univ : Finset (Fin n)).filter
      (fun i => ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)).card ≤
      ((Finset.univ : Finset (Fin n)).filter
      (fun j => ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)).card := by
    have hch : ∀ i : Fin n, (∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) →
        ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p := fun i h => h
    choose! F hF using hch
    apply Finset.card_le_card_of_injOn F
    · intro i hi
      have hi' : ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p := by
        simpa using hi
      have : ∃ i', ∀ p, Dm (n + n) D out (ws i') p ↔ Dm (n + n) D out (wo (F i)) p :=
        ⟨i, hF i hi'⟩
      simpa using this
    · intro i hi i' hi' e
      have h1 : ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p := by
        simpa using hi
      have h2 : ∃ j, ∀ p, Dm (n + n) D out (ws i') p ↔ Dm (n + n) D out (wo j) p := by
        simpa using hi'
      have a1 := hF i h1
      have a2 := hF i' h2
      rw [e] at a1
      exact f2 i i' _ a1 a2
  have hinjO : ((Finset.univ : Finset (Fin n)).filter
      (fun j => ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)).card ≤
      ((Finset.univ : Finset (Fin n)).filter
      (fun i => ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)).card := by
    have hch : ∀ j : Fin n, (∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) →
        ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p := fun j h => h
    choose! F hF using hch
    apply Finset.card_le_card_of_injOn F
    · intro j hj
      have hj' : ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p := by
        simpa using hj
      have : ∃ j', ∀ p, Dm (n + n) D out (ws (F j)) p ↔ Dm (n + n) D out (wo j') p :=
        ⟨j, hF j hj'⟩
      simpa using this
    · intro j hj j' hj' e
      have h1 : ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p := by
        simpa using hj
      have h2 : ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j') p := by
        simpa using hj'
      have a1 := hF j h1
      have a2 := hF j' h2
      rw [e] at a1
      exact f1 _ j j' a1 a2
  have hUS : ((Finset.univ : Finset (Fin n)).filter
      (fun i => ¬ ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)).card ≤ 1 := by
    have hch : ∀ j : Fin n, j ∈ Co →
        ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p :=
      fun j hj => hpair j ((hCo j).1 hj)
    choose! H hH using hch
    have himgsub : Co.image H ⊆ Rs := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      exact (hRs _).2 ((nsPr _ j (hH j hj)).2 ((hCo j).1 hj))
    have himgcard : (Co.image H).card = Co.card := by
      apply Finset.card_image_of_injOn
      intro j hj j' hj' e
      have a1 := hH j hj
      have a2 := hH j' hj'
      rw [e] at a1
      exact f1 _ j j' a1 a2
    have hsub : ((Finset.univ : Finset (Fin n)).filter
        (fun i => ¬ ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)) ⊆
        Rs \ Co.image H := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_sdiff]
      constructor
      · rw [hRs]
        by_contra hns
        obtain ⟨j, _, hj⟩ := hloc i hns
        exact hi.2 ⟨j, hj⟩
      · intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨j, hj, rfl⟩ := hmem
        exact hi.2 ⟨j, hH j hj⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset himgsub, himgcard] at this
    omega
  have hPSO := Nat.le_antisymm hinjS hinjO
  have hsplitS := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)
  have hsplitO := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)
  have hUeq : ((Finset.univ : Finset (Fin n)).filter
      (fun i => ¬ ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)).card =
      ((Finset.univ : Finset (Fin n)).filter
      (fun j => ¬ ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)).card := by
    omega
  have hparne : ∀ i j, ps i ≠ po j := by
    intro i j e
    have h1 := hpps i
    rw [e, hppo j] at h1
    cases c <;> exact Bool.noConfusion h1
  have hQfun : ∀ x y y', ((∃ i j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) ∧
        ps i = x ∧ po j = y) ∨ (∃ i j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) ∧
        po j = x ∧ ps i = y)) →
      ((∃ i j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) ∧
        ps i = x ∧ po j = y') ∨ (∃ i j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) ∧
        po j = x ∧ ps i = y')) → y = y' := by
    intro x y y' h h'
    rcases h with ⟨i, j, hP, hx, hy⟩ | ⟨i, j, hP, hx, hy⟩
    · rcases h' with ⟨i', j', hP', hx', hy'⟩ | ⟨i', j', hP', hx', hy'⟩
      · have e : i = i' := hpsi (hx.trans hx'.symm)
        rw [← e] at hP'
        rw [← hy, ← hy', f1 i j j' hP hP']
      · exact absurd (hx.trans hx'.symm) (hparne i j')
    · rcases h' with ⟨i', j', hP', hx', hy'⟩ | ⟨i', j', hP', hx', hy'⟩
      · exact absurd (hx'.trans hx.symm) (hparne i' j)
      · have e : j = j' := hpoi (hx.trans hx'.symm)
        rw [← e] at hP'
        rw [← hy, ← hy', f2 i i' j hP hP']
  have hNZ : NeZero (2 * n) := ⟨by omega⟩
  have hφs : ∀ i j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) →
      Classical.epsilon (fun y => (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔
        Dm (n + n) D out (wo j') p) ∧ ps i' = ps i ∧ po j' = y) ∨
        (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔ Dm (n + n) D out (wo j') p) ∧
        po j' = ps i ∧ ps i' = y)) = po j := by
    intro i j hP
    have hex : ∃ y, (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔
        Dm (n + n) D out (wo j') p) ∧ ps i' = ps i ∧ po j' = y) ∨
        (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔ Dm (n + n) D out (wo j') p) ∧
        po j' = ps i ∧ ps i' = y) := ⟨po j, Or.inl ⟨i, j, hP, rfl, rfl⟩⟩
    exact hQfun (ps i) _ _ (Classical.epsilon_spec hex) (Or.inl ⟨i, j, hP, rfl, rfl⟩)
  have hφo : ∀ i j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) →
      Classical.epsilon (fun y => (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔
        Dm (n + n) D out (wo j') p) ∧ ps i' = po j ∧ po j' = y) ∨
        (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔ Dm (n + n) D out (wo j') p) ∧
        po j' = po j ∧ ps i' = y)) = ps i := by
    intro i j hP
    have hex : ∃ y, (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔
        Dm (n + n) D out (wo j') p) ∧ ps i' = po j ∧ po j' = y) ∨
        (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔ Dm (n + n) D out (wo j') p) ∧
        po j' = po j ∧ ps i' = y) := ⟨ps i, Or.inr ⟨i, j, hP, rfl, rfl⟩⟩
    exact hQfun (po j) _ _ (Classical.epsilon_spec hex) (Or.inr ⟨i, j, hP, rfl, rfl⟩)
  apply clnum n (by omega) (by omega)
    (fun x => Classical.epsilon (fun y => (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔
        Dm (n + n) D out (wo j') p) ∧ ps i' = x ∧ po j' = y) ∨
        (∃ i' j', (∀ p, Dm (n + n) D out (ws i') p ↔ Dm (n + n) D out (wo j') p) ∧
        po j' = x ∧ ps i' = y)))
    (fun x => (∃ i j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) ∧ ps i = x) ∨
      (∃ i j, (∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p) ∧ po j = x))
  · intro x hx
    rcases hx with ⟨i, j, hP, rfl⟩ | ⟨i, j, hP, rfl⟩
    · show _ ∧ _ ∧ _
      rw [hφs i j hP]
      refine ⟨Or.inr ⟨i, j, hP, rfl⟩, hφo i j hP, ?_⟩
      rw [hppo j, hpps i]
    · show _ ∧ _ ∧ _
      rw [hφo i j hP]
      refine ⟨Or.inl ⟨i, j, hP, rfl⟩, hφs i j hP, ?_⟩
      rw [hppo j, hpps i, Bool.not_not]
  · intro x y hx hy hpar
    rcases hx with ⟨i, j, hP, rfl⟩ | ⟨i, j, hP, rfl⟩
    · rcases hy with ⟨i', j', hP', rfl⟩ | ⟨i', j', hP', rfl⟩
      · exfalso
        apply hpar
        rw [hpps i, hpps i']
      · rw [hφs i j hP, hφo i' j' hP', ← hAdjP i j', ← hAdjP i' j, prAut hG i j i' j' hP hP']
    · rcases hy with ⟨i', j', hP', rfl⟩ | ⟨i', j', hP', rfl⟩
      · rw [hφo i j hP, hφs i' j' hP', or_comm (a := ps i' = po j + 1),
          or_comm (a := ps i = po j' + 1), ← hAdjP i' j, ← hAdjP i j', prAut hG i j i' j' hP hP']
      · exfalso
        apply hpar
        rw [hppo j, hppo j']
  · intro x hx
    rcases hx with ⟨i, j, hP, rfl⟩ | ⟨i, j, hP, rfl⟩
    · rw [hφs i j hP]
      intro h
      have := (hAdjP i j).2 h
      rw [prNon hG i j hP] at this
      exact Bool.noConfusion this
    · rw [hφo i j hP]
      intro h
      have := (hAdjP i j).2 (Or.symm h)
      rw [prNon hG i j hP] at this
      exact Bool.noConfusion this
  · by_cases h0 : ((Finset.univ : Finset (Fin n)).filter
        (fun i => ¬ ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)).card = 0
    · left
      have h0' := h0
      rw [hUeq] at h0'
      rw [Finset.card_eq_zero] at h0 h0'
      intro x
      rcases hcov x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have : i ∉ ((Finset.univ : Finset (Fin n)).filter
            (fun i => ¬ ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)) := by
          rw [h0]; exact Finset.notMem_empty _
        rw [Finset.mem_filter, not_and, not_not] at this
        obtain ⟨j, hP⟩ := this (Finset.mem_univ _)
        exact Or.inl ⟨i, j, hP, rfl⟩
      · have : j ∉ ((Finset.univ : Finset (Fin n)).filter
            (fun j => ¬ ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)) := by
          rw [h0']; exact Finset.notMem_empty _
        rw [Finset.mem_filter, not_and, not_not] at this
        obtain ⟨i, hP⟩ := this (Finset.mem_univ _)
        exact Or.inr ⟨i, j, hP, rfl⟩
    · right
      have h1 : ((Finset.univ : Finset (Fin n)).filter
        (fun i => ¬ ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)).card = 1 := by
        omega
      have h1' := h1
      rw [hUeq] at h1'
      obtain ⟨X, hX⟩ := Finset.card_eq_one.mp h1
      obtain ⟨Y, hY⟩ := Finset.card_eq_one.mp h1'
      have hXm : ¬ ∃ j, ∀ p, Dm (n + n) D out (ws X) p ↔ Dm (n + n) D out (wo j) p := by
        have : X ∈ ((Finset.univ : Finset (Fin n)).filter
            (fun i => ¬ ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)) := by
          rw [hX]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.1 this).2
      have hYm : ¬ ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo Y) p := by
        have : Y ∈ ((Finset.univ : Finset (Fin n)).filter
            (fun j => ¬ ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)) := by
          rw [hY]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.1 this).2
      refine ⟨ps X, po Y, ?_, ?_, ?_, ?_⟩
      · rw [hpps, hppo]
        cases c <;> decide
      · rintro (⟨i, j, hP, e⟩ | ⟨i, j, hP, e⟩)
        · have := hpsi e
          rw [this] at hP
          exact hXm ⟨j, hP⟩
        · exact hparne X j e.symm
      · rintro (⟨i, j, hP, e⟩ | ⟨i, j, hP, e⟩)
        · exact hparne i Y e
        · have := hpoi e
          rw [this] at hP
          exact hYm ⟨i, hP⟩
      · intro x hxU hxV
        rcases hcov x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · have hne : i ≠ X := fun e => hxU (by rw [e])
          have : i ∉ ((Finset.univ : Finset (Fin n)).filter
              (fun i => ¬ ∃ j, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)) := by
            rw [hX, Finset.mem_singleton]; exact hne
          rw [Finset.mem_filter, not_and, not_not] at this
          obtain ⟨j, hP⟩ := this (Finset.mem_univ _)
          exact Or.inl ⟨i, j, hP, rfl⟩
        · have hne : j ≠ Y := fun e => hxV (by rw [e])
          have : j ∉ ((Finset.univ : Finset (Fin n)).filter
              (fun j => ¬ ∃ i, ∀ p, Dm (n + n) D out (ws i) p ↔ Dm (n + n) D out (wo j) p)) := by
            rw [hY, Finset.mem_singleton]; exact hne
          rw [Finset.mem_filter, not_and, not_not] at this
          obtain ⟨i, hP⟩ := this (Finset.mem_univ _)
          exact Or.inr ⟨i, j, hP, rfl⟩

theorem coreInfo {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (h2 : ∀ u v, A u v = true → ∃ v2, v2 ≠ v ∧ A u v2 = true)
    (D : BDag) (out : ℕ) (hM : IsMin A D out) :
    fanout D out = 0 ∧ (∀ w, w < n + n + D.length → w ≠ out → 1 ≤ fanout D w) ∧
    ∃ Rs Co : Finset (Fin n), (∀ u, u ∈ Rs ↔ NS (n + n) D out u.val) ∧
      (∀ v, v ∈ Co ↔ NS (n + n) D out (n + v.val)) ∧
      Rs.card ≤ ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ fanout D w)).card ∧
      Co.card ≤ ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ fanout D w)).card ∧
      (∀ u v, A u v = true → NS (n + n) D out u.val ∨ NS (n + n) D out (n + v.val)) := by
  classical
  have hR := hM.1
  obtain ⟨hWF, hout, hrep⟩ := hM.1
  have other : ∀ x : Fin n, ∃ x1 : Fin n, x1 ≠ x := by
    intro x
    by_cases hx : x.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
  have hge : n + n ≤ out := by
    by_contra hlt
    by_cases h1 : out < n
    · obtain ⟨u1, hu1⟩ := other ⟨out, h1⟩
      exact noOutRow hR hr ⟨out, h1⟩ u1 hu1 (Reach.refl _)
    · obtain ⟨v1, hv1⟩ := other ⟨out - n, by omega⟩
      apply noOutCol hR hc ⟨out - n, by omega⟩ v1 hv1
      have e : n + (out - n) = out := by omega
      show Reach (n + n) D (n + (out - n)) out
      rw [e]
      exact Reach.refl _
  obtain ⟨hlast, hf0⟩ := minLast hM hge
  have dmEmpty : ∀ a, a < n + n → fanout D a = 0 → ∀ p, ¬ Dm (n + n) D out a p := by
    intro a ha hfa p hp
    have noRd : ∀ j, ∀ hj : j < D.length, ¬ ((D[j]).2.1 = a ∨ (D[j]).2.2 = a) := by
      intro j hj h
      have := fan_one D a j hj h
      omega
    rcases reach_first hp.2 with e | ⟨j, hj, _, hrd, _⟩
    · cases p with
      | none =>
        have e' : out = a := e
        omega
      | some jb =>
        obtain ⟨j, b⟩ := jb
        have hj : j < D.length := hp.1.1
        cases b
        · rw [rdw_f D out j hj] at e; exact noRd j hj (Or.inl e)
        · rw [rdw_t D out j hj] at e; exact noRd j hj (Or.inr e)
    · exact noRd j hj hrd
  have hpos : ∀ w, w < n + n + D.length → w ≠ out → 1 ≤ fanout D w := by
    intro w hw hwo
    by_cases hwi : w < n + n
    · by_contra hz
      have hz' : fanout D w = 0 := by omega
      by_cases h1 : w < n
      · obtain ⟨u1, hu1⟩ := other ⟨w, h1⟩
        exact hu1 (hr ⟨w, h1⟩ u1 (fun c hA => antiRow hR ⟨w, h1⟩ u1
          (fun p hp => absurd hp (dmEmpty w hwi hz' p)) c hA)).symm
      · obtain ⟨v1, hv1⟩ := other ⟨w - n, by omega⟩
        have e : n + (w - n) = w := by omega
        exact hv1 (hc ⟨w - n, by omega⟩ v1 (fun r hA => antiCol hR ⟨w - n, by omega⟩ v1
          (fun p hp => by
            have hp' : Dm (n + n) D out (n + (w - n)) p := hp
            rw [e] at hp'
            exact absurd hp' (dmEmpty w hwi hz' p)) r hA)).symm
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + n + j := ⟨w - (n + n), by omega⟩
      exact minLive hM j (by omega) hwo
  have hB := fanBound hWF hout hpos
  have hchain : ∀ a, a < n + n → NS (n + n) D out a →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ fanout D w') ∧
        ∀ p, Dm (n + n) D out w' p ↔ Dm (n + n) D out a p := by
    intro a ha h
    obtain ⟨w', h1, h2', h3⟩ := chain hWF hf0 _ a rfl (by omega) h
    exact ⟨w', ⟨h1, h2'⟩, h3⟩
  have hchR : ∀ u : Fin n, NS (n + n) D out u.val →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ fanout D w') ∧
        ∀ p, Dm (n + n) D out w' p ↔ Dm (n + n) D out u.val p :=
    fun u h => hchain u.val (by have := u.isLt; omega) h
  have hchC : ∀ v : Fin n, NS (n + n) D out (n + v.val) →
      ∃ w', (w' < n + n + D.length ∧ 2 ≤ fanout D w') ∧
        ∀ p, Dm (n + n) D out w' p ↔ Dm (n + n) D out (n + v.val) p :=
    fun v h => hchain (n + v.val) (by have := v.isLt; omega) h
  choose! gR hgR using hchR
  choose! gC hgC using hchC
  have hrows : (Finset.univ.filter (fun u : Fin n => NS (n + n) D out u.val)).card ≤
      ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ fanout D w)).card := by
    apply Finset.card_le_card_of_injOn gR
    · intro u hu
      have hu' : NS (n + n) D out u.val := by simpa using hu
      have := (hgR u hu').1
      simpa using this
    · intro u hu u' hu' he
      have h1 : NS (n + n) D out u.val := by simpa using hu
      have h1' : NS (n + n) D out u'.val := by simpa using hu'
      have s1 := (hgR u h1).2
      have s2 := (hgR u' h1').2
      rw [he] at s1
      exact hr u u' (fun c hA => antiRow hR u u' (fun p hp => (s2 p).1 ((s1 p).2 hp)) c hA)
  have hcols : (Finset.univ.filter (fun v : Fin n => NS (n + n) D out (n + v.val))).card ≤
      ((Finset.range (n + n + D.length)).filter (fun w => 2 ≤ fanout D w)).card := by
    apply Finset.card_le_card_of_injOn gC
    · intro v hv
      have hv' : NS (n + n) D out (n + v.val) := by simpa using hv
      have := (hgC v hv').1
      simpa using this
    · intro v hv v' hv' he
      have h1 : NS (n + n) D out (n + v.val) := by simpa using hv
      have h1' : NS (n + n) D out (n + v'.val) := by simpa using hv'
      have s1 := (hgC v h1).2
      have s2 := (hgC v' h1').2
      rw [he] at s1
      exact hc v v' (fun r hA => antiCol hR v v' (fun p hp => (s2 p).1 ((s1 p).2 hp)) r hA)
  have hdich : ∀ u v : Fin n, A u v = true →
      NS (n + n) D out u.val ∨ NS (n + n) D out (n + v.val) := by
    intro u v hA
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨q1, hq1⟩ := single hcon.1
    obtain ⟨q2, hq2⟩ := single hcon.2
    obtain ⟨v2, hv2, hA2⟩ := h2 u v hA
    obtain ⟨u1, hu1⟩ := other u
    exact adj hR hr hc u v v2 u1 hv2 hu1 hA hA2 q1 q2 hq1 hq2
  exact ⟨hf0, hpos, Finset.univ.filter (fun u : Fin n => NS (n + n) D out u.val),
    Finset.univ.filter (fun v : Fin n => NS (n + n) D out (n + v.val)),
    fun u => by simp, fun v => by simp, hrows, hcols, hdich⟩

theorem minDag {n : ℕ} (A : Fin n → Fin n → Bool) (hn2 : 2 ≤ n)
    (hr : ∀ u u' : Fin n, (∀ c, A u c = true → A u' c = true) → u = u')
    (hc : ∀ v v' : Fin n, (∀ r, A r v = true → A r v' = true) → v = v')
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ D out, IsMin A D out ∧ D.length ≤ s := by
  classical
  obtain ⟨C, hmono, hsz, hrepC⟩ := h
  obtain ⟨D, r, hWF, hDle, hrok, hev⟩ := compile_monotone2 (n + n) C hmono
  have hval : ∀ u v, evalRef (evalBDag D (oneEach u v)) r = A u v := by
    intro u v
    rw [hev _ (one_len u v)]
    exact hrepC u v
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only at this
    omega
  cases hr' : r with
  | cFalse =>
    exfalso
    apply h01
    apply hr
    intro c hA
    have := hval ⟨0, by omega⟩ c
    rw [hr', hA] at this
    simp [evalRef] at this
  | cTrue =>
    exfalso
    apply h01
    apply hc
    intro r' _
    have := hval r' ⟨1, by omega⟩
    rw [hr'] at this
    simpa [evalRef] using this.symm
  | wire out =>
    rw [hr'] at hrok
    have hR : RepD A D out := by
      refine ⟨hWF, hrok, fun u v => ?_⟩
      have := hval u v
      rw [hr'] at this
      exact this
    have hex : ∃ k, ∃ D' out', RepD A D' out' ∧ D'.length = k := ⟨D.length, D, out, hR, rfl⟩
    obtain ⟨D0, out0, hR0, hlen0⟩ := Nat.find_spec hex
    have hmin : ∀ D' out', RepD A D' out' → D0.length ≤ D'.length := by
      intro D' out' hR'
      rw [hlen0]
      exact Nat.find_min' hex ⟨D', out', hR', rfl⟩
    have h6 : D0.length ≤ D.length := hmin D out hR
    have h7 : C.gates.length ≤ s := hsz
    exact ⟨D0, out0, ⟨hR0, hmin⟩, by omega⟩

abbrev cyc (n : ℕ) : Fin n → Fin n → Bool :=
  fun u v => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)

theorem cyc_iff (n : ℕ) (u v : Fin n) :
    cyc n u v = true ↔ (v.val = u.val ∨ v.val = (if u.val + 1 < n then u.val + 1 else 0)) := by
  show decide (v.val = u.val ∨ v.val = (u.val + 1) % n) = true ↔ _
  rw [decide_eq_true_eq, mdS n u.val u.isLt]

theorem succFin {n : ℕ} (x : Fin n) :
    ∃ c : Fin n, c.val = if x.val + 1 < n then x.val + 1 else 0 := by
  have := x.isLt
  refine ⟨⟨if x.val + 1 < n then x.val + 1 else 0, ?_⟩, rfl⟩
  split_ifs <;> omega

theorem predFin {n : ℕ} (x : Fin n) :
    ∃ c : Fin n, c.val = if x.val = 0 then n - 1 else x.val - 1 := by
  have := x.isLt
  refine ⟨⟨if x.val = 0 then n - 1 else x.val - 1, ?_⟩, rfl⟩
  split_ifs <;> omega

theorem cycHr (n : ℕ) (h3 : 3 ≤ n) (u u' : Fin n)
    (hsub : ∀ c, cyc n u c = true → cyc n u' c = true) : u = u' := by
  obtain ⟨c1, hc1⟩ := succFin u
  have a1 := (cyc_iff n u' u).1 (hsub u ((cyc_iff n u u).2 (Or.inl rfl)))
  have a2 := (cyc_iff n u' c1).1 (hsub c1 ((cyc_iff n u c1).2 (Or.inr hc1)))
  have hu := u.isLt
  have hu' := u'.isLt
  apply Fin.ext
  split_ifs at hc1 a1 a2 <;> omega

theorem cycHc (n : ℕ) (h3 : 3 ≤ n) (v v' : Fin n)
    (hsub : ∀ r, cyc n r v = true → cyc n r v' = true) : v = v' := by
  obtain ⟨r1, hr1⟩ := predFin v
  have hv := v.isLt
  have hv' := v'.isLt
  have a1 := (cyc_iff n v v').1 (hsub v ((cyc_iff n v v).2 (Or.inl rfl)))
  have a2 := (cyc_iff n r1 v').1 (hsub r1 ((cyc_iff n r1 v).2 (by
    right
    split_ifs at hr1 ⊢ <;> omega)))
  apply Fin.ext
  split_ifs at hr1 a1 a2 <;> omega

theorem cycH2 (n : ℕ) (h3 : 3 ≤ n) (u v : Fin n) (_hA : cyc n u v = true) :
    ∃ v2, v2 ≠ v ∧ cyc n u v2 = true := by
  obtain ⟨c1, hc1⟩ := succFin u
  have hu := u.isLt
  by_cases hvu : v.val = u.val
  · refine ⟨c1, ?_, (cyc_iff n u c1).2 (Or.inr hc1)⟩
    intro h
    have := congrArg Fin.val h
    split_ifs at hc1 <;> omega
  · refine ⟨u, ?_, (cyc_iff n u u).2 (Or.inl rfl)⟩
    intro h
    exact hvu (congrArg Fin.val h).symm

theorem cycNbR (n : ℕ) (h3 : 3 ≤ n) (u : Fin n) :
    ∃ j1 j2 : Fin n, j1 ≠ j2 ∧ ∀ j, cyc n u j = true ↔ (j = j1 ∨ j = j2) := by
  obtain ⟨c1, hc1⟩ := succFin u
  have hu := u.isLt
  refine ⟨u, c1, ?_, fun j => ?_⟩
  · intro h
    have := congrArg Fin.val h
    split_ifs at hc1 <;> omega
  · rw [cyc_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by rw [h, hc1]))
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, hc1])

theorem cycNbC (n : ℕ) (h3 : 3 ≤ n) (v : Fin n) :
    ∃ i1 i2 : Fin n, i1 ≠ i2 ∧ ∀ i, cyc n i v = true ↔ (i = i1 ∨ i = i2) := by
  obtain ⟨r1, hr1⟩ := predFin v
  have hv := v.isLt
  refine ⟨v, r1, ?_, fun i => ?_⟩
  · intro h
    have := congrArg Fin.val h
    split_ifs at hr1 <;> omega
  · rw [cyc_iff]
    have hi := i.isLt
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext h.symm)
      · right
        apply Fin.ext
        split_ifs at hr1 h <;> omega
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · right
        rw [h]
        split_ifs at hr1 ⊢ <;> omega

theorem degOfNb {α : Type} (P : α → Prop) (a b : α) (h : ∀ x, P x ↔ (x = a ∨ x = b))
    (x1 x2 x3 : α) (h1 : P x1) (h2 : P x2) (h3 : P x3) : x1 = x2 ∨ x1 = x3 ∨ x2 = x3 := by
  rcases (h x1).1 h1 with e1 | e1 <;> rcases (h x2).1 h2 with e2 | e2 <;>
    rcases (h x3).1 h3 with e3 | e3
  · exact Or.inl (e1.trans e2.symm)
  · exact Or.inl (e1.trans e2.symm)
  · exact Or.inr (Or.inl (e1.trans e3.symm))
  · exact Or.inr (Or.inr (e2.trans e3.symm))
  · exact Or.inr (Or.inr (e2.trans e3.symm))
  · exact Or.inr (Or.inl (e1.trans e3.symm))
  · exact Or.inl (e1.trans e2.symm)
  · exact Or.inl (e1.trans e2.symm)

theorem cycCoverCard (n : ℕ) (h3 : 3 ≤ n) (R C : Finset (Fin n))
    (hcov : ∀ u v, cyc n u v = true → u ∈ R ∨ v ∈ C) :
    n + 1 ≤ R.card + C.card ∨ R.card = n ∨ C.card = n := by
  classical
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨hsum, hRn, hCn⟩ := hcon
  have hsubC : Finset.univ \ R ⊆ C := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    rcases hcov u u ((cyc_iff n u u).2 (Or.inl rfl)) with h' | h'
    · exact absurd h' hu.2
    · exact h'
  have hcardc : (Finset.univ \ R).card = n - R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
  have hRle : R.card ≤ n := by
    have := Finset.card_le_card (Finset.subset_univ R)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hCeq : Finset.univ \ R = C := Finset.eq_of_subset_of_card_le hsubC (by omega)
  have hcl : ∀ u c : Fin n, u ∉ R → c.val = (if u.val + 1 < n then u.val + 1 else 0) → c ∉ R := by
    intro u c hu hcv
    rcases hcov u c ((cyc_iff n u c).2 (Or.inr hcv)) with h' | h'
    · exact absurd h' hu
    · rw [← hCeq, Finset.mem_sdiff] at h'
      exact h'.2
  have hup : ∀ d (y : Fin n), y ∉ R → ∀ hd : y.val + d < n, (⟨y.val + d, hd⟩ : Fin n) ∉ R := by
    intro d
    induction d with
    | zero => intro y hy _; exact hy
    | succ d ih =>
      intro y hy hd
      exact hcl ⟨y.val + d, by omega⟩ ⟨y.val + (d + 1), hd⟩ (ih y hy (by omega)) (by
        show y.val + (d + 1) = if y.val + d + 1 < n then y.val + d + 1 else 0
        rw [ite_eq_left (by omega)]
        omega)
  have hex : ∃ x : Fin n, x ∉ R := by
    by_contra hne
    have hall : R = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact hne ⟨x, hx⟩
    rw [hall, Finset.card_univ, Fintype.card_fin] at hRn
    exact hRn rfl
  obtain ⟨x0, hx0⟩ := hex
  have hlastR : (⟨n - 1, by omega⟩ : Fin n) ∉ R := by
    have := hup (n - 1 - x0.val) x0 hx0 (by have := x0.isLt; omega)
    have e : x0.val + (n - 1 - x0.val) = n - 1 := by have := x0.isLt; omega
    simpa [e] using this
  have hzero : (⟨0, by omega⟩ : Fin n) ∉ R :=
    hcl ⟨n - 1, by omega⟩ ⟨0, by omega⟩ hlastR (by
      show 0 = if n - 1 + 1 < n then n - 1 + 1 else 0
      rw [ite_eq_right (by omega)])
  have hnone : ∀ y : Fin n, y ∉ R := by
    intro y
    have := hup y.val ⟨0, by omega⟩ hzero (by have := y.isLt; simp)
    simpa using this
  have hRe : R = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    exact hnone x
  subst hRe
  rw [hCeq] at hcardc
  simp only [Finset.card_empty, Nat.sub_zero] at hcardc
  exact hCn hcardc

def pr (n : ℕ) (u : Fin n) : ZMod (2 * n) := ((2 * u.val + 1 : ℕ) : ZMod (2 * n))

def pc (n : ℕ) (v : Fin n) : ZMod (2 * n) := ((2 * v.val : ℕ) : ZMod (2 * n))

theorem pr_inj (n : ℕ) : Function.Injective (pr n) := by
  intro u u' h
  have hu := u.isLt
  have hu' := u'.isLt
  have := cast_inj n (2 * u.val + 1) (2 * u'.val + 1) (by omega) (by omega) h
  exact Fin.ext (by omega)

theorem pc_inj (n : ℕ) : Function.Injective (pc n) := by
  intro u u' h
  have hu := u.isLt
  have hu' := u'.isLt
  have := cast_inj n (2 * u.val) (2 * u'.val) (by omega) (by omega) h
  exact Fin.ext (by omega)

theorem par_pr (n : ℕ) (u : Fin n) : par2 n (pr n u) = true := by
  have hu := u.isLt
  unfold par2 pr
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show 2 * u.val + 1 < 2 * n by omega)]
  have : (2 * u.val + 1) % 2 = 1 := by omega
  simp [this]

theorem par_pc (n : ℕ) (v : Fin n) : par2 n (pc n v) = false := by
  have hv := v.isLt
  unfold par2 pc
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show 2 * v.val < 2 * n by omega)]
  have : (2 * v.val) % 2 = 0 := by omega
  simp [this]

theorem pos_cover (n : ℕ) (hn : 1 ≤ n) (x : ZMod (2 * n)) :
    (∃ u, pr n u = x) ∨ ∃ v, pc n v = x := by
  have hNZ : NeZero (2 * n) := ⟨by omega⟩
  have hx := ZMod.val_lt x
  have hc := ZMod.natCast_zmod_val x
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h
  · right
    refine ⟨⟨x.val / 2, by omega⟩, ?_⟩
    unfold pc
    have e : 2 * (x.val / 2) = x.val := by omega
    show ((2 * (x.val / 2) : ℕ) : ZMod (2 * n)) = x
    rw [e, hc]
  · left
    refine ⟨⟨x.val / 2, by omega⟩, ?_⟩
    unfold pr
    have e : 2 * (x.val / 2) + 1 = x.val := by omega
    show ((2 * (x.val / 2) + 1 : ℕ) : ZMod (2 * n)) = x
    rw [e, hc]

theorem pos_adj (n : ℕ) (u v : Fin n) :
    cyc n u v = true ↔ (pc n v = pr n u + 1 ∨ pr n u = pc n v + 1) := by
  have hu := u.isLt
  have hv := v.isLt
  have e1 : pr n u + 1 = ((2 * u.val + 2 : ℕ) : ZMod (2 * n)) := by
    unfold pr; push_cast; ring
  have e2 : pc n v + 1 = ((2 * v.val + 1 : ℕ) : ZMod (2 * n)) := by
    unfold pc; push_cast; ring
  rw [cyc_iff, e1, e2]
  unfold pr pc
  constructor
  · rintro (h | h)
    · right; rw [h]
    · left
      by_cases hlt : u.val + 1 < n
      · rw [ite_eq_left hlt] at h
        have e3 : 2 * v.val = 2 * u.val + 2 := by omega
        rw [e3]
      · rw [ite_eq_right hlt] at h
        have e : 2 * u.val + 2 = 2 * n := by omega
        have e3 : 2 * v.val = 0 := by omega
        rw [e3, e, ZMod.natCast_self, Nat.cast_zero]
  · rintro (h | h)
    · right
      by_cases hlt : u.val + 1 < n
      · rw [ite_eq_left hlt]
        have := cast_inj n (2 * v.val) (2 * u.val + 2) (by omega) (by omega) h
        omega
      · rw [ite_eq_right hlt]
        have e : 2 * u.val + 2 = 2 * n := by omega
        rw [e, ZMod.natCast_self] at h
        have h' : ((2 * v.val : ℕ) : ZMod (2 * n)) = ((0 : ℕ) : ZMod (2 * n)) := by
          rw [h]; simp
        have := cast_inj n (2 * v.val) 0 (by omega) (by omega) h'
        omega
    · left
      have := cast_inj n (2 * u.val + 1) (2 * v.val + 1) (by omega) (by omega) h
      omega

theorem one_inp2 {n : ℕ} (D : BDag) (u v : Fin n) (w : ℕ) :
    vl D (oneEach u v) w =
      vl D (inp n (fun t => decide (t = u.val) || decide (t = n + v.val))) w := by
  rw [one_inp]
  apply vl_congr D _ _ (by rw [inp_len, inp_len])
  intro t
  rw [inp_get, inp_get, Bool.decide_or]

theorem evenTight (n r : ℕ) (hn : n = 2 * r) (hr : 2 ≤ r) (D : BDag) (out : ℕ)
    (hM : IsMin (cyc n) D out) (hlen : D.length ≤ 5 * r) : False := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨hf0, hpos, Rs, Co, hRs, hCo, hRB, hCB, hdich⟩ :=
    coreInfo (cyc n) (by omega) (cycHr n h3) (cycHc n h3) (cycH2 n h3) D out hM
  obtain ⟨hWF, hout, hrep⟩ := hM.1
  have hB := fanBound hWF hout hpos
  have hcov := cycCoverCard n h3 Rs Co (fun u v hA => by
    rcases hdich u v hA with h | h
    · exact Or.inl ((hRs u).2 h)
    · exact Or.inr ((hCo v).2 h))
  have hsum : n + 1 ≤ Rs.card + Co.card := by
    rcases hcov with h | h | h
    · exact h
    · omega
    · omega
  have hmax : ∀ w, fanout D w ≤ 2 := by
    intro w
    by_contra hgt
    have := fanBound3 hWF hout hpos w (by omega)
    omega
  have hsemR : ∀ u v : Fin n,
      vl D (inp n (fun t => decide (t = u.val) || decide (t = n + v.val))) out = cyc n u v := by
    intro u v
    rw [← one_inp2]
    exact hrep u v
  by_cases hbig : Rs.card = r + 1
  · apply evenCore (ws := fun u : Fin n => u.val) (wo := fun v : Fin n => n + v.val)
      (Adj := cyc n) (D := D) (out := out)
      ⟨hWF, hout, by omega, fun i => by have := i.isLt; show i.val < n + n; omega,
        fun j => by have := j.isLt; show n + j.val < n + n; omega,
        hsemR, cycHr n h3, cycHc n h3⟩ hn hr hf0 hmax
      (fun j i1 i2 i3 a1 a2 a3 => by
        obtain ⟨x1, x2, _, hx⟩ := cycNbC n h3 j
        exact degOfNb (fun i => cyc n i j = true) x1 x2 hx i1 i2 i3 a1 a2 a3)
      (cycNbR n h3) hdich Rs Co hRs hCo (by omega) (by omega) (by omega)
      (pr n) (pc n) true (pr_inj n) (pc_inj n) (par_pr n) (par_pc n) (pos_cover n (by omega))
      (pos_adj n)
  · have hCbig : Co.card = r + 1 := by omega
    apply evenCore (ws := fun v : Fin n => n + v.val) (wo := fun u : Fin n => u.val)
      (Adj := fun v u => cyc n u v) (D := D) (out := out)
      ⟨hWF, hout, by omega, fun i => by have := i.isLt; show n + i.val < n + n; omega,
        fun j => by have := j.isLt; show j.val < n + n; omega,
        fun v u => by
          show vl D (inp n (fun t => decide (t = n + v.val) || decide (t = u.val))) out = cyc n u v
          rw [← hsemR u v]
          apply vl_congr D _ _ (by rw [inp_len, inp_len])
          intro t
          rw [inp_get, inp_get]
          congr 1
          cases decide (t = n + v.val) <;> cases decide (t = u.val) <;> rfl,
        cycHc n h3, cycHr n h3⟩ hn hr hf0 hmax
      (fun j i1 i2 i3 a1 a2 a3 => by
        obtain ⟨x1, x2, _, hx⟩ := cycNbR n h3 j
        exact degOfNb (fun i => cyc n j i = true) x1 x2 hx i1 i2 i3 a1 a2 a3)
      (cycNbC n h3) (fun v u hA => Or.symm (hdich u v hA)) Co Rs hCo hRs (by omega) (by omega)
      (by omega)
      (pc n) (pr n) false (pc_inj n) (pr_inj n) (par_pc n) (par_pr n)
      (fun x => Or.symm (pos_cover n (by omega) x))
      (fun v u => by rw [pos_adj n u v, or_comm])

theorem cycFloorEven (n s : ℕ) (h4 : 4 ≤ n) (he : n % 2 = 0)
    (h : RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) s) :
    5 * n / 2 + 1 ≤ s := by
  obtain ⟨D, out, hM, hlen⟩ := minDag (cyc n) (by omega) (cycHr n (by omega)) (cycHc n (by omega)) s h
  by_contra hlt
  exact evenTight n (n / 2) (by omega) (by omega) D out hM (by omega)

theorem cycExact (n s : ℕ) (h3 : 3 ≤ n) :
    RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) s ↔
      5 * n / 2 + (n + 1) % 2 ≤ s := by
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have := cycFloorEven n s (by omega) he h
      omega
    · have := cycFloor n s h3 h
      omega
  · intro h
    exact repMono _ (both n h3) h


theorem old :
∀ n s : ℕ, 3 ≤ n → (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val + 1) % n)) s ↔ 5 * n / 2 + (n + 1) % 2 ≤ s) := by
  exact PEqualNP.Outside.L_meta_135922_aux.cycExact

end PEqualNP.Outside.L_meta_135922_aux

theorem PEqualNP.Outside.L_meta_135922 :
∀ n s : Nat, 3 ≤ n →
  (PEqualNP.Represents.RepSizeAtMost
    (fun u v : Fin n => decide (v.val = u.val ∨ v.val = (u.val+1) % n)) s ↔
    5*n/2 + (n+1)%2 ≤ s) := by
  intro n s hn
  exact PEqualNP.Outside.L_meta_135922_aux.old n s hn
