import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135926_aux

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

def inp (N : ℕ) (f : ℕ → Bool) : List Bool := (List.range N).map f

theorem inp_len (N : ℕ) (f : ℕ → Bool) : (inp N f).length = N := by simp [inp]

theorem inp_get (N : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (inp N f).getD i false = (decide (i < N) && f i) := by
  unfold inp
  by_cases h : i < N
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem one_len {n m : ℕ} (u : Fin n) (v : Fin m) : (oneEach u v).length = n + m := by simp [oneEach]

theorem one_get {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  have hu := u.isLt
  have hv := v.isLt
  by_cases h1 : i < n
  · rw [xval u v i h1]
    have : i ≠ n + v.val := by omega
    simp [this]
  · by_cases h2 : i < n + m
    · obtain ⟨b, rfl⟩ : ∃ b, i = n + b := ⟨i - n, by omega⟩
      rw [yval u v b (by omega)]
      have : n + b ≠ u.val := by omega
      simp [this]
    · rw [List.getD_eq_default _ _ (by rw [one_len]; omega)]
      have e1 : i ≠ u.val := by omega
      have e2 : i ≠ n + v.val := by omega
      simp [e1, e2]

def RepD {n m : ℕ} (A : Fin n → Fin m → Bool) (D : BDag) (out : ℕ) : Prop :=
  WellFormed (n + m) D ∧ out < n + m + D.length ∧ ∀ u v, vl D (oneEach u v) out = A u v

theorem subsume {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (out : ℕ)
    (hout : out < N + D.length) (a a' : ℕ) (ha' : a' < N)
    (hsub : ∀ p, Dm (N) D out a p → Dm (N) D out a' p)
    (f : ℕ → Bool) (hfa' : f a' = true)
    (h1 : vl D (inp N (fun i => f i || decide (i = a))) out = true) :
    vl D (inp N f) out = true := by
  cases h0 : vl D (inp N f) out with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨p, hp, hpf, _⟩ := diffPos hWF (inp N (fun i => f i || decide (i = a))) (inp N f)
      (inp_len _ _) (inp_len _ _) a
      (by intro i hi hne; rw [inp_get, inp_get]; simp [hne])
      (by intro i h; rw [inp_get] at h ⊢; simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
          exact ⟨h.1, Or.inl h.2⟩)
      out hout h1 h0
    have hr := (hsub p hp).2
    have hv : vl D (inp N f) a' = true := by
      rw [vl_in D _ (inp_len _ _) a' ha', inp_get]
      simp [ha', hfa']
    rw [reach_true hWF (inp N f) (inp_len _ _) hr hv] at hpf
    exact Bool.noConfusion hpf

theorem inp_mono (N : ℕ) (D : BDag) (f g : ℕ → Bool) (h : ∀ i, f i = true → g i = true) (w : ℕ)
    (hv : vl D (inp N f) w = true) : vl D (inp N g) w = true := by
  apply vl_mono D (inp N f) (inp N g) (by rw [inp_len, inp_len]) _ w hv
  intro i hi
  rw [inp_get] at hi ⊢
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

theorem one_inp2 {n m : ℕ} (D : BDag) (u : Fin n) (v : Fin m) (w : ℕ) :
    vl D (oneEach u v) w =
      vl D (inp (n + m) (fun t => decide (t = u.val) || decide (t = n + v.val))) w := by
  apply vl_congr D _ _ (by rw [one_len, inp_len])
  intro i
  rw [one_get, inp_get]
  have hu := u.isLt
  have hc := v.isLt
  by_cases hi : i < n + m
  · simp [hi]
  · have e1 : i ≠ u.val := by omega
    have e2 : i ≠ n + v.val := by omega
    simp [hi, e1, e2]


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

def IsMin {n m : ℕ} (A : Fin n → Fin m → Bool) (D : BDag) (out : ℕ) : Prop :=
  RepD A D out ∧ ∀ D' out', RepD A D' out' → D.length ≤ D'.length

theorem minLast {n m : ℕ} {A : Fin n → Fin m → Bool} {D : BDag} {out : ℕ} (hM : IsMin A D out)
    (hge : n + m ≤ out) : out + 1 = n + m + D.length ∧ fanout D out = 0 := by
  obtain ⟨⟨hWF, hlt, hrep⟩, hmin⟩ := hM
  have hlast : out + 1 = n + m + D.length := by
    by_contra hne_last
    have hklt : out - (n + m) + 1 < D.length := by omega
    have hWF' : WellFormed (n + m) (D.take (out - (n + m) + 1)) := fun j hj => by
      have hj' : j < D.length := by simp only [List.length_take] at hj; omega
      have h := hWF j hj'
      simpa [List.getElem_take] using h
    have hR' : RepD A (D.take (out - (n + m) + 1)) out := by
      refine ⟨hWF', by simp only [List.length_take]; omega, fun u v => ?_⟩
      have h1 : D = D.take (out - (n + m) + 1) ++ D.drop (out - (n + m) + 1) :=
        (List.take_append_drop _ D).symm
      have hlen : (evalBDag (D.take (out - (n + m) + 1)) (oneEach u v)).length =
          n + m + (out - (n + m) + 1) := by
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

theorem minLive {n m : ℕ} {A : Fin n → Fin m → Bool} {D : BDag} {out : ℕ} (hM : IsMin A D out)
    (j : ℕ) (hj : j < D.length) (hne : n + m + j ≠ out) : 1 ≤ fanout D (n + m + j) := by
  by_contra h0
  have hdead : fanout D (n + m + j) = 0 := by omega
  obtain ⟨⟨hWF, hlt, hrep⟩, hmin⟩ := hM
  obtain ⟨hWF', hlen', hev'⟩ := eraseGate_spec (n + m) D hWF j hj hdead
  have hR' : RepD A (eraseGate (n + m) D j) (shiftW (n + m + j) out) := by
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

def Kp (N : ℕ) (D : BDag) (out a : ℕ) (p : Option (ℕ × Bool)) : Prop :=
  okp D p ∧ vl D (inp N (fun i => decide (i = a))) (rdw D out p) = true

theorem dm_k {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (out a : ℕ) (ha : a < N)
    (p : Option (ℕ × Bool)) (hp : Dm (N) D out a p) : Kp N D out a p := by
  refine ⟨hp.1, ?_⟩
  apply reach_true hWF _ (inp_len _ _) hp.2
  rw [vl_in D _ (inp_len _ _) a ha, inp_get]
  simp [ha]

theorem addPort {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (out : ℕ)
    (hout : out < N + D.length) (a : ℕ) (f : ℕ → Bool)
    (hpos : ∀ p, Dm (N) D out a p → vl D (inp N f) (rdw D out p) = true) :
    ∀ p, okp D p → vl D (inp N (fun i => f i || decide (i = a))) (rdw D out p) =
      vl D (inp N f) (rdw D out p) := by
  apply noChange hWF _ _ (inp_len _ _) (inp_len _ _) a _ _ out hout hpos
  · intro i hi hne
    rw [inp_get, inp_get]
    simp [hne]
  · intro i h
    rw [inp_get] at h ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1, Or.inl h.2⟩

theorem subK {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (out : ℕ)
    (hout : out < N + D.length) (a b : ℕ)
    (hsub : ∀ p, Dm (N) D out a p → Kp N D out b p) (f : ℕ → Bool) (hfb : f b = true) :
    ∀ p, okp D p → vl D (inp N (fun i => f i || decide (i = a))) (rdw D out p) =
      vl D (inp N f) (rdw D out p) := by
  apply addPort hWF out hout a f
  intro p hp
  apply inp_mono N D _ _ _ _ (hsub p hp).2
  intro i hi
  simp only [decide_eq_true_eq] at hi
  rw [hi]
  exact hfb

theorem eqvOut {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (out : ℕ)
    (hout : out < N + D.length) (a b : ℕ)
    (hab : ∀ p, Dm (N) D out a p → Kp N D out b p)
    (hba : ∀ p, Dm (N) D out b p → Kp N D out a p) (g : ℕ → Bool) :
    vl D (inp N (fun i => g i || decide (i = a))) out =
      vl D (inp N (fun i => g i || decide (i = b))) out := by
  have h1 := subK hWF out hout b a hba (fun i => g i || decide (i = a)) (by simp) none trivial
  have h2 := subK hWF out hout a b hab (fun i => g i || decide (i = b)) (by simp) none trivial
  have h3 : vl D (inp N (fun i => (g i || decide (i = a)) || decide (i = b))) out =
      vl D (inp N (fun i => (g i || decide (i = b)) || decide (i = a))) out := by
    apply vl_congr D _ _ (by rw [inp_len, inp_len])
    intro i
    rw [inp_get, inp_get]
    congr 1
    cases g i <;> cases decide (i = a) <;> cases decide (i = b) <;> rfl
  have e1 : rdw D out none = out := rfl
  rw [e1] at h1 h2
  rw [← h1, h3, h2]

theorem eqvK {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (out : ℕ)
    (hout : out < N + D.length) (a b : ℕ)
    (hab : ∀ p, Dm (N) D out a p → Kp N D out b p)
    (hba : ∀ p, Dm (N) D out b p → Kp N D out a p) (p : Option (ℕ × Bool)) :
    Kp N D out a p ↔ Kp N D out b p := by
  have key : ∀ hp : okp D p, vl D (inp N (fun i => decide (i = a))) (rdw D out p) =
      vl D (inp N (fun i => decide (i = b))) (rdw D out p) := by
    intro hp
    have h1 := subK hWF out hout b a hba (fun i => decide (i = a)) (by simp) p hp
    have h2 := subK hWF out hout a b hab (fun i => decide (i = b)) (by simp) p hp
    have h3 : vl D (inp N (fun i => decide (i = a) || decide (i = b))) (rdw D out p) =
        vl D (inp N (fun i => decide (i = b) || decide (i = a))) (rdw D out p) := by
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

theorem firedDecomp {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (a : ℕ) :
    ∀ w, w < N + D.length → vl D (inp N (fun i => decide (i = a))) w = true →
      Reach (N) D a w ∨ ∃ j, ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true ∧ Reach (N) D (N + j) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    by_cases hwm : w < N
    · rw [vl_in D _ (inp_len _ _) w hwm, inp_get] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      rw [hv.2]
      exact Or.inl (Reach.refl _)
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - (N), by omega⟩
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

theorem mateG {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (out : ℕ)
    (hout : out < N + D.length) (a b : ℕ)
    (hx1 : vl D (inp N (fun i => decide (i = b) || decide (i = a))) out = true)
    (hy0 : vl D (inp N (fun i => decide (i = b))) out = false)
    (hnoOut : ¬ Reach (N) D a out)
    (q1 : Option (ℕ × Bool)) (h1 : ∀ p, Dm (N) D out a p → p = q1) :
    ∃ j s, q1 = some (j, s) ∧ Dm (N) D out a (some (j, s)) ∧ okp D (some (j, !s)) ∧
      Kp N D out b (some (j, !s)) := by
  obtain ⟨p, hp, _, halt⟩ := diffPos hWF _ (inp N (fun i => decide (i = b)))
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

theorem crossFree {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (a b : ℕ)
    (hH : ∀ j, ∀ hj : j < D.length, (D[j]).1 = true →
      ¬ (vl D (inp N (fun i => decide (i = a))) (D[j]).2.1 = true ∧
          vl D (inp N (fun i => decide (i = a))) (D[j]).2.2 = false ∧
          vl D (inp N (fun i => decide (i = b))) (D[j]).2.2 = true ∧
          vl D (inp N (fun i => decide (i = b))) (D[j]).2.1 = false) ∧
      ¬ (vl D (inp N (fun i => decide (i = a))) (D[j]).2.2 = true ∧
          vl D (inp N (fun i => decide (i = a))) (D[j]).2.1 = false ∧
          vl D (inp N (fun i => decide (i = b))) (D[j]).2.1 = true ∧
          vl D (inp N (fun i => decide (i = b))) (D[j]).2.2 = false)) :
    ∀ w, w < N + D.length → vl D (inp N (fun i => decide (i = a) || decide (i = b))) w = true →
      vl D (inp N (fun i => decide (i = a))) w = true ∨
        vl D (inp N (fun i => decide (i = b))) w = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw hv
    by_cases hwm : w < N
    · rw [vl_in D _ (inp_len _ _) w hwm, inp_get] at hv
      rw [vl_in D _ (inp_len _ _) w hwm, inp_get, vl_in D _ (inp_len _ _) w hwm, inp_get]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv ⊢
      rcases hv.2 with h | h
      · exact Or.inl ⟨hv.1, h⟩
      · exact Or.inr ⟨hv.1, h⟩
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - (N), by omega⟩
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
        cases ha1 : vl D (inp N (fun i => decide (i = a))) (D[j]).2.1 <;>
        cases ha2 : vl D (inp N (fun i => decide (i = a))) (D[j]).2.2 <;>
        cases hb1 : vl D (inp N (fun i => decide (i = b))) (D[j]).2.1 <;>
        cases hb2 : vl D (inp N (fun i => decide (i = b))) (D[j]).2.2 <;>
        simp_all

theorem tbound {N : ℕ} {D : BDag} (hWF : WellFormed (N) D) (out : ℕ)
    (hout : out < N + D.length) (a : ℕ)
    (hle2 : ∀ w p1 p2 p3, Dm (N) D out w p1 → Dm (N) D out w p2 → Dm (N) D out w p3 →
      p1 = p2 ∨ p1 = p3 ∨ p2 = p3)
    (t1 t2 t3 : Option (ℕ × Bool)) (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (hk1 : Kp N D out a t1) (hk2 : Kp N D out a t2) (hk3 : Kp N D out a t3)
    (hu1 : ∀ j s, t1 = some (j, s) → ¬ Kp N D out a (some (j, !s)))
    (hu2 : ∀ j s, t2 = some (j, s) → ¬ Kp N D out a (some (j, !s)))
    (hu3 : ∀ j s, t3 = some (j, s) → ¬ Kp N D out a (some (j, !s))) : False := by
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
      vl D (inp N (fun i => decide (i = a))) (N + j) = true →
      ∀ s : Bool, Kp N D out a (some (j, s)) := by
    intro j hj hop hv s
    rw [vl_gate hWF _ (inp_len _ _) j hj, hop] at hv
    simp only [evalOp, ite_true, Bool.and_eq_true] at hv
    refine ⟨⟨hj, by rw [getD_get D j hj]; exact hop⟩, ?_⟩
    cases s
    · rw [rdw_f D out j hj]; exact hv.1
    · rw [rdw_t D out j hj]; exact hv.2
  have hDc : ∀ w, ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Dm (N) D out w p)).card ≤ 2 := by
    intro w
    by_contra hgt
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_le hgt)
    rw [Finset.mem_filter] at hx hy hz
    rcases hle2 w x y z hx.2 hy.2 hz.2 with e | e | e
    · exact hxy e
    · exact hxz e
    · exact hyz e
  have hsub : ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Kp N D out a p)) ⊆
      ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℕ × Bool))).filter (fun p => Dm (N) D out a p)) ∪
      ((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true)).biUnion
        (fun j => (insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
          Finset (Option (ℕ × Bool))).filter (fun p => Dm (N) D out (N + j) p)) := by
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
      Finset (Option (ℕ × Bool))).filter (fun p => Dm (N) D out a p))
    (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true)).biUnion
        (fun j => (insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
          Finset (Option (ℕ × Bool))).filter (fun p => Dm (N) D out (N + j) p)))
  have hBi := Finset.card_biUnion_le
    (s := (Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true))
    (t := fun j => (insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
          Finset (Option (ℕ × Bool))).filter (fun p => Dm (N) D out (N + j) p))
  have hSum := Finset.sum_le_card_nsmul
    ((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true))
    (fun j => ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
          Finset (Option (ℕ × Bool))).filter (fun p => Dm (N) D out (N + j) p)).card) 2
    (fun j _ => hDc (N + j))
  have hDa := hDc a
  have hCn : (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true) ×ˢ
        (Finset.univ : Finset Bool)).image (fun jb => (some jb : Option (ℕ × Bool)))).card =
      ((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true)).card * 2 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_product,
      Finset.card_univ, Fintype.card_bool]
  have hCsub : (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true) ×ˢ
        (Finset.univ : Finset Bool)).image (fun jb => (some jb : Option (ℕ × Bool)))) ⊆
      ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Kp N D out a p)) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨⟨j, s⟩, hjs, rfl⟩ := hp
    rw [Finset.mem_product, Finset.mem_filter] at hjs
    obtain ⟨hj, hop, hv⟩ := hjs.1.2
    have hk := fired j hj hop hv s
    rw [Finset.mem_filter]
    exact ⟨memAll _ hk.1, hk⟩
  have hnot : ∀ t, Kp N D out a t → (∀ j s, t = some (j, s) → ¬ Kp N D out a (some (j, !s))) →
      t ∈ ((insert none ((Finset.range D.length ×ˢ (Finset.univ : Finset Bool)).image some) :
      Finset (Option (ℕ × Bool))).filter (fun p => Kp N D out a p)) \
      (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true) ×ˢ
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
      Finset (Option (ℕ × Bool))).filter (fun p => Kp N D out a p)) \
      (((Finset.range D.length).filter (fun j => ∃ hj : j < D.length, (D[j]).1 = true ∧
        vl D (inp N (fun i => decide (i = a))) (N + j) = true) ×ˢ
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

def Gen2 (N a b : ℕ) (D : BDag) (out : ℕ) (ws : Fin a → ℕ) (wo : Fin b → ℕ)
    (Adj : Fin a → Fin b → Bool) : Prop :=
  WellFormed N D ∧ out < N + D.length ∧ (∀ i, ws i < N) ∧ (∀ j, wo j < N) ∧
  (∀ i j, vl D (inp N (fun t => decide (t = ws i) || decide (t = wo j))) out = Adj i j) ∧
  (∀ i, ∃ j, Adj i j = false) ∧ (∀ j, ∃ i, Adj i j = false)

theorem orSwap {N : ℕ} (D : BDag) (a b : ℕ) (w : ℕ) :
    vl D (inp N (fun t => decide (t = a) || decide (t = b))) w =
      vl D (inp N (fun t => decide (t = b) || decide (t = a))) w := by
  apply vl_congr D _ _ (by rw [inp_len, inp_len])
  intro t
  rw [inp_get, inp_get]
  congr 1
  cases decide (t = a) <;> cases decide (t = b) <;> rfl

theorem genSwap {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) :
    Gen2 N b a D out wo ws (fun j i => Adj i j) := by
  obtain ⟨hWF, hout, hws, hwo, hsem, hns, hno⟩ := hG
  refine ⟨hWF, hout, hwo, hws, ?_, hno, hns⟩
  intro j i
  rw [orSwap D (wo j) (ws i) out]
  exact hsem i j

theorem aloneS {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (i : Fin a) :
    vl D (inp N (fun t => decide (t = ws i))) out = false := by
  obtain ⟨hWF, hout, hws, hwo, hsem, hns, hno⟩ := hG
  cases hc : vl D (inp N (fun t => decide (t = ws i))) out with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨j, hj⟩ := hns i
    have h1 : vl D (inp N (fun t => decide (t = ws i) || decide (t = wo j))) out = true := by
      apply inp_mono N D _ _ _ out hc
      intro t ht
      simp only [Bool.or_eq_true]
      exact Or.inl ht
    rw [hsem i j, hj] at h1
    exact Bool.noConfusion h1

theorem aloneO {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (j : Fin b) :
    vl D (inp N (fun t => decide (t = wo j))) out = false :=
  aloneS (genSwap hG) j

theorem antiS {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (i i' : Fin a)
    (hsub : ∀ p, Dm N D out (ws i) p → Kp N D out (ws i') p) (j : Fin b)
    (hA : Adj i j = true) : Adj i' j = true := by
  obtain ⟨hWF, hout, hws, hwo, hsem, hns, hno⟩ := hG
  have h1 := subK hWF out hout (ws i) (ws i') hsub
    (fun t => decide (t = ws i') || decide (t = wo j)) (by simp) none trivial
  have e1 : rdw D out none = out := rfl
  rw [e1, hsem i' j] at h1
  rw [← h1]
  have h2 := hsem i j
  rw [hA] at h2
  apply inp_mono N D _ _ _ out h2
  intro t ht
  simp only [Bool.or_eq_true] at ht ⊢
  rcases ht with h | h
  · exact Or.inr h
  · exact Or.inl (Or.inr h)

theorem antiO {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (j j' : Fin b)
    (hsub : ∀ p, Dm N D out (wo j) p → Kp N D out (wo j') p) (i : Fin a)
    (hA : Adj i j = true) : Adj i j' = true :=
  antiS (genSwap hG) j j' hsub i hA

theorem mateS {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (i : Fin a) (j : Fin b)
    (hA : Adj i j = true)
    (q : Option (ℕ × Bool)) (hq : ∀ p, Dm N D out (ws i) p → p = q) :
    ∃ g s, q = some (g, s) ∧ Dm N D out (ws i) (some (g, s)) ∧
      Kp N D out (wo j) (some (g, !s)) ∧ ¬ Kp N D out (wo j) (some (g, s)) := by
  have hF := aloneS hG i
  have hFo := aloneO hG j
  obtain ⟨hWF, hout, hws, hwo, hsem, hns, hno⟩ := hG
  have hx1 : vl D (inp N (fun t => decide (t = wo j) || decide (t = ws i))) out = true := by
    have h := hsem i j
    rw [hA] at h
    rw [← h]
    exact orSwap D (wo j) (ws i) out
  obtain ⟨g, s, h1, h2, _, h4⟩ := mateG hWF out hout (ws i) (wo j) hx1 hFo (by
    intro hr
    have := reach_true hWF (inp N (fun t => decide (t = ws i))) (inp_len _ _) hr (by
      rw [vl_in D _ (inp_len _ _) (ws i) (hws i), inp_get]
      simp [hws i])
    rw [hF] at this
    exact Bool.noConfusion this) q hq
  refine ⟨g, s, h1, h2, h4, ?_⟩
  intro hk
  have h5 := subK hWF out hout (ws i) (wo j) (fun p hp => by rw [hq p hp, h1]; exact hk)
    (fun t => decide (t = wo j)) (by simp) none trivial
  have e1 : rdw D out none = out := rfl
  rw [e1, hFo, hx1] at h5
  exact Bool.noConfusion h5

theorem mateO {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (i : Fin a) (j : Fin b)
    (hA : Adj i j = true)
    (q : Option (ℕ × Bool)) (hq : ∀ p, Dm N D out (wo j) p → p = q) :
    ∃ g s, q = some (g, s) ∧ Dm N D out (wo j) (some (g, s)) ∧
      Kp N D out (ws i) (some (g, !s)) ∧ ¬ Kp N D out (ws i) (some (g, s)) :=
  mateS (genSwap hG) j i hA q hq

theorem prK {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (i : Fin a) (j : Fin b)
    (hP : ∀ p, Dm N D out (ws i) p ↔ Dm N D out (wo j) p) (p : Option (ℕ × Bool)) :
    Kp N D out (ws i) p ↔ Kp N D out (wo j) p := by
  obtain ⟨hWF, hout, hws, hwo, hsem, hns, hno⟩ := hG
  exact eqvK hWF out hout (ws i) (wo j)
    (fun p hp => dm_k hWF out (wo j) (hwo j) p ((hP p).1 hp))
    (fun p hp => dm_k hWF out (ws i) (hws i) p ((hP p).2 hp)) p

theorem prAut {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (i : Fin a) (j : Fin b)
    (i' : Fin a) (j' : Fin b)
    (hP : ∀ p, Dm N D out (ws i) p ↔ Dm N D out (wo j) p)
    (hP' : ∀ p, Dm N D out (ws i') p ↔ Dm N D out (wo j') p) :
    Adj i j' = Adj i' j := by
  obtain ⟨hWF, hout, hws, hwo, hsem, hns, hno⟩ := hG
  have e1 := eqvOut hWF out hout (wo j') (ws i')
    (fun p hp => dm_k hWF out (ws i') (hws i') p ((hP' p).2 hp))
    (fun p hp => dm_k hWF out (wo j') (hwo j') p ((hP' p).1 hp))
    (fun t => decide (t = ws i))
  have e2 := eqvOut hWF out hout (ws i) (wo j)
    (fun p hp => dm_k hWF out (wo j) (hwo j) p ((hP p).1 hp))
    (fun p hp => dm_k hWF out (ws i) (hws i) p ((hP p).2 hp))
    (fun t => decide (t = ws i'))
  have e3 := orSwap (N := N) D (ws i) (ws i') out
  rw [← hsem i j', e1, e3, e2, hsem i' j]

theorem prNon {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (i : Fin a) (j : Fin b)
    (hP : ∀ p, Dm N D out (ws i) p ↔ Dm N D out (wo j) p) :
    Adj i j = false := by
  have hF := aloneS hG i
  obtain ⟨hWF, hout, hws, hwo, hsem, hns, hno⟩ := hG
  have e1 := eqvOut hWF out hout (wo j) (ws i)
    (fun p hp => dm_k hWF out (ws i) (hws i) p ((hP p).2 hp))
    (fun p hp => dm_k hWF out (wo j) (hwo j) p ((hP p).1 hp))
    (fun t => decide (t = ws i))
  have e3 : vl D (inp N (fun t => decide (t = ws i) || decide (t = ws i))) out =
      vl D (inp N (fun t => decide (t = ws i))) out := by
    apply vl_congr D _ _ (by rw [inp_len, inp_len])
    intro t
    rw [inp_get, inp_get]
    congr 1
    cases decide (t = ws i) <;> rfl
  rw [← hsem i j, e1, e3, hF]

theorem bnot_inj (a b : Bool) (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem uncG {N : ℕ} {D : BDag} {out a : ℕ} (j : ℕ) (b : Bool)
    (h : ¬ Kp N D out a (some (j, !b))) :
    ∀ j' s', (some (j, b) : Option (ℕ × Bool)) = some (j', s') → ¬ Kp N D out a (some (j', !s')) := by
  intro j' s' e
  have e' := Option.some.inj e
  have e1 : j = j' := congrArg Prod.fst e'
  have e2 : b = s' := congrArg Prod.snd e'
  subst e1
  subst e2
  exact h

theorem localPair {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj)
    (hdeg : ∀ j i1 i2 i3, Adj i1 j = true → Adj i2 j = true → Adj i3 j = true →
      i1 = i2 ∨ i1 = i3 ∨ i2 = i3)
    (hnb : ∀ x, NS N D out (ws x) → ∃ y1 y2, y1 ≠ y2 ∧ ∀ y, Adj x y = true ↔ (y = y1 ∨ y = y2))
    (hothK : ∀ y y', (∀ p, Dm N D out (wo y) p → Kp N D out (wo y') p) → y = y')
    (hle2 : ∀ w p1 p2 p3, Dm N D out w p1 → Dm N D out w p2 → Dm N D out w p3 →
      p1 = p2 ∨ p1 = p3 ∨ p2 = p3)
    (hpair : ∀ j, NS N D out (wo j) →
      ∃ i, ∀ p, Dm N D out (ws i) p ↔ Dm N D out (wo j) p)
    (i : Fin a) (hi : ¬ NS N D out (ws i)) (j1 : Fin b) (hA1 : Adj i j1 = true)
    (hNS1 : NS N D out (wo j1)) :
    (∃ j, ¬ NS N D out (wo j) ∧ ∀ p, Dm N D out (ws i) p ↔ Dm N D out (wo j) p) ∨
    (∃ z, NS N D out (ws z) ∧ ∀ p, Dm N D out (ws i) p → Kp N D out (ws z) p) := by
  classical
  by_contra hcon
  have hWF := hG.1
  have hout := hG.2.1
  have hws := hG.2.2.1
  have hwo := hG.2.2.2.1
  have hsem := hG.2.2.2.2.1
  have nsPr : ∀ z y, (∀ p, Dm N D out (ws z) p ↔ Dm N D out (wo y) p) →
      NS N D out (wo y) → NS N D out (ws z) := by
    intro z y hz ⟨p1, p2, hne, h1, h2⟩
    exact ⟨p1, p2, hne, (hz p1).2 h1, (hz p2).2 h2⟩
  obtain ⟨q, hq⟩ := single hi
  obtain ⟨x, hx⟩ := hpair j1 hNS1
  have hNSx := nsPr x j1 hx hNS1
  obtain ⟨g, s, hqe, hDq, hKm, _⟩ := mateS hG i j1 hA1 q hq
  have hKx := prK hG x j1 hx
  have hma : Kp N D out (ws x) (some (g, !s)) := (hKx _).2 hKm
  have hua : ¬ Kp N D out (ws x) (some (g, s)) := by
    intro hk
    exact hcon (Or.inr ⟨x, hNSx, fun p hp => by rw [hq p hp, hqe]; exact hk⟩)
  have hua' : ¬ Kp N D out (ws x) (some (g, !(!s))) := by
    rw [Bool.not_not]; exact hua
  have sn : ∀ y, Adj x y = true → ¬ NS N D out (wo y) →
      (∀ p, Dm N D out (ws i) p ↔ Dm N D out (wo y) p) ∨
      ∃ gy sy, (gy, sy) ≠ (g, s) ∧ Kp N D out (ws x) (some (gy, !sy)) ∧
        ¬ Kp N D out (ws x) (some (gy, sy)) ∧
        (∀ p, Dm N D out (wo y) p → p = some (gy, sy)) ∧
        Dm N D out (wo y) (some (gy, sy)) := by
    intro y hAy hy
    obtain ⟨qy, hqy⟩ := single hy
    obtain ⟨gy, sy, hqye, hDqy, hKmy, hnk⟩ := mateO hG x y hAy qy hqy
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
      exact ⟨gy, sy, he, hKmy, hnk, fun p hp => by rw [hqy p hp, hqye], hDqy⟩
  have crossC : ∀ (ys yn : Fin b) (gy : ℕ) (sy : Bool), ys ≠ yn → Adj x yn = true →
      NS N D out (wo yn) → (gy, sy) ≠ (g, s) → Kp N D out (ws x) (some (gy, !sy)) →
      ¬ Kp N D out (ws x) (some (gy, sy)) →
      (∀ p, Dm N D out (wo ys) p → p = some (gy, sy)) → False := by
    intro ys yn gy sy hne hAn hNSn he hKmy huy hqy
    obtain ⟨z, hz⟩ := hpair yn hNSn
    have hNSz := nsPr z yn hz hNSn
    have hKz := prK hG z yn hz
    have huy' : ¬ Kp N D out (ws x) (some (gy, !(!sy))) := by
      rw [Bool.not_not]; exact huy
    have hd12 : (some (g, !s) : Option (ℕ × Bool)) ≠ some (gy, !sy) := by
      intro e
      have e' := Option.some.inj e
      have e1 : g = gy := congrArg Prod.fst e'
      have e2 : (!s) = (!sy) := congrArg Prod.snd e'
      apply he
      rw [e1, bnot_inj s sy e2]
    have badA : ∀ (j : ℕ) (b : Bool), Kp N D out (ws x) (some (j, b)) →
        ¬ Kp N D out (ws x) (some (j, !b)) → Kp N D out (wo yn) (some (j, !b)) → False := by
      intro j b hπ hπu hmate
      by_cases e1 : (some (j, b) : Option (ℕ × Bool)) = some (g, !s)
      · have e' := Option.some.inj e1
        have ea : j = g := congrArg Prod.fst e'
        have eb : b = !s := congrArg Prod.snd e'
        rw [ea, eb, Bool.not_not] at hmate
        have hk : Kp N D out (ws z) (some (g, s)) := (hKz _).2 hmate
        exact hcon (Or.inr ⟨z, hNSz, fun p hp => by rw [hq p hp, hqe]; exact hk⟩)
      · by_cases e2 : (some (j, b) : Option (ℕ × Bool)) = some (gy, !sy)
        · have e' := Option.some.inj e2
          have ea : j = gy := congrArg Prod.fst e'
          have eb : b = !sy := congrArg Prod.snd e'
          rw [ea, eb, Bool.not_not] at hmate
          exact hne (hothK ys yn (fun p hp => by rw [hqy p hp]; exact hmate))
        · exact tbound hWF out hout (ws x) hle2 (some (g, !s)) (some (gy, !sy)) (some (j, b))
            hd12 (Ne.symm e1) (Ne.symm e2) hma hKmy hπ
            (uncG g (!s) hua') (uncG gy (!sy) huy') (uncG j b hπu)
    have hval : vl D (inp N (fun t => decide (t = ws x) || decide (t = wo yn))) out = true := by
      rw [hsem x yn]; exact hAn
    have hcf := crossFree hWF (ws x) (wo yn) (by
      intro j hj hop
      have hok : ∀ b : Bool, okp D (some (j, b)) :=
        fun b => ⟨hj, by rw [getD_get D j hj]; exact hop⟩
      constructor
      · rintro ⟨a1, a2, b2, _⟩
        refine badA j false ⟨hok false, by rw [rdw_f D out j hj]; exact a1⟩ ?_
          (show Kp N D out (wo yn) (some (j, true)) from
            ⟨hok true, by rw [rdw_t D out j hj]; exact b2⟩)
        intro hk
        have hk' : Kp N D out (ws x) (some (j, true)) := hk
        have := hk'.2
        rw [rdw_t D out j hj, a2] at this
        exact Bool.noConfusion this
      · rintro ⟨a1, a2, b2, _⟩
        refine badA j true ⟨hok true, by rw [rdw_t D out j hj]; exact a1⟩ ?_
          (show Kp N D out (wo yn) (some (j, false)) from
            ⟨hok false, by rw [rdw_f D out j hj]; exact b2⟩)
        intro hk
        have hk' : Kp N D out (ws x) (some (j, false)) := hk
        have := hk'.2
        rw [rdw_f D out j hj, a2] at this
        exact Bool.noConfusion this) out hout hval
    rcases hcf with h | h
    · rw [aloneS hG x] at h; exact Bool.noConfusion h
    · rw [aloneO hG yn] at h; exact Bool.noConfusion h
  obtain ⟨y1, y2, hy12, hnbx⟩ := hnb x hNSx
  have hAy1 : Adj x y1 = true := (hnbx y1).2 (Or.inl rfl)
  have hAy2 : Adj x y2 = true := (hnbx y2).2 (Or.inr rfl)
  by_cases n1 : NS N D out (wo y1)
  · by_cases n2 : NS N D out (wo y2)
    · exfalso
      obtain ⟨z1, hz1⟩ := hpair y1 n1
      obtain ⟨z2, hz2⟩ := hpair y2 n2
      have a1 : Adj z1 j1 = true := by rw [← prAut hG x j1 z1 y1 hx hz1]; exact hAy1
      have a2 : Adj z2 j1 = true := by rw [← prAut hG x j1 z2 y2 hx hz2]; exact hAy2
      rcases hdeg j1 i z1 z2 hA1 a1 a2 with e | e | e
      · rw [e] at hi; exact hi (nsPr z1 y1 hz1 n1)
      · rw [e] at hi; exact hi (nsPr z2 y2 hz2 n2)
      · apply hy12
        apply hothK y1 y2
        intro p hp
        have h1 := (hz1 p).2 hp
        rw [e] at h1
        exact dm_k hWF out (wo y2) (hwo y2) p ((hz2 p).1 h1)
    · rcases sn y2 hAy2 n2 with h | ⟨gy, sy, he, hk, hu, hun, _⟩
      · exact hcon (Or.inl ⟨y2, n2, h⟩)
      · exact absurd (crossC y2 y1 gy sy (Ne.symm hy12) hAy1 n1 he hk hu hun) id
  · by_cases n2 : NS N D out (wo y2)
    · rcases sn y1 hAy1 n1 with h | ⟨gy, sy, he, hk, hu, hun, _⟩
      · exact hcon (Or.inl ⟨y1, n1, h⟩)
      · exact absurd (crossC y1 y2 gy sy hy12 hAy2 n2 he hk hu hun) id
    · rcases sn y1 hAy1 n1 with h | ⟨g1, s1, he1, hk1, hu1, hun1, hd1⟩
      · exact hcon (Or.inl ⟨y1, n1, h⟩)
      · rcases sn y2 hAy2 n2 with h | ⟨g2, s2, he2, hk2, hu2, hun2, hd2⟩
        · exact hcon (Or.inl ⟨y2, n2, h⟩)
        · exfalso
          have hu1' : ¬ Kp N D out (ws x) (some (g1, !(!s1))) := by rw [Bool.not_not]; exact hu1
          have hu2' : ¬ Kp N D out (ws x) (some (g2, !(!s2))) := by rw [Bool.not_not]; exact hu2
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
            apply hothK y1 y2
            intro p hp
            rw [hun1 p hp, ea, es]
            exact dm_k hWF out (wo y2) (hwo y2) _ hd2
          exact tbound hWF out hout (ws x) hle2 (some (g, !s)) (some (g1, !s1)) (some (g2, !s2))
            d1 d2 d3 hma hk1 hk2 (uncG g (!s) hua') (uncG g1 (!s1) hu1') (uncG g2 (!s2) hu2')

theorem cardNS {N : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed N D) (hf0 : fanout D out = 0)
    {ι : Type} (S : Finset ι) (w : ι → ℕ) (hlt : ∀ i ∈ S, w i < N + D.length)
    (hNS : ∀ i ∈ S, NS N D out (w i))
    (hinj : ∀ i ∈ S, ∀ i' ∈ S, (∀ p, Dm N D out (w i) p ↔ Dm N D out (w i') p) → i = i') :
    S.card ≤ ((Finset.range (N + D.length)).filter (fun w => 2 ≤ fanout D w)).card := by
  classical
  have hch : ∀ i, ∃ w', i ∈ S → (w' < N + D.length ∧ 2 ≤ fanout D w') ∧
      ∀ p, Dm N D out w' p ↔ Dm N D out (w i) p := by
    intro i
    by_cases h : i ∈ S
    · obtain ⟨w', h1, h2, h3⟩ := chain hWF hf0 _ (w i) rfl (hlt i h) (hNS i h)
      exact ⟨w', fun _ => ⟨⟨h1, h2⟩, h3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hch
  apply Finset.card_le_card_of_injOn g
  · intro i hi
    have := (hg i (Finset.mem_coe.1 hi)).1
    simpa using this
  · intro i hi i' hi' he
    have s1 := (hg i (Finset.mem_coe.1 hi)).2
    have s2 := (hg i' (Finset.mem_coe.1 hi')).2
    rw [he] at s1
    exact hinj i (Finset.mem_coe.1 hi) i' (Finset.mem_coe.1 hi') (fun p => (s1 p).symm.trans (s2 p))

theorem oneK {N : ℕ} {D : BDag} {out : ℕ} (hWF : WellFormed N D) (a : ℕ)
    (h : ¬ NS N D out a) (p : Option (ℕ × Bool)) (hk : Kp N D out a p) : Dm N D out a p := by
  refine ⟨hk.1, ?_⟩
  have hok := hk.1
  have hlt : rdw D out p < N + D.length ∨ ¬ rdw D out p < N + D.length := Classical.em _
  apply alone hWF (inp N (fun i => decide (i = a))) (inp_len _ _) a
  · intro i hi ht
    rw [inp_get] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.2
  · intro j hj hop hboth
    apply h
    have hokf : okp D (some (j, false)) := ⟨hj, by rw [getD_get D j hj]; exact hop⟩
    have hokt : okp D (some (j, true)) := ⟨hj, by rw [getD_get D j hj]; exact hop⟩
    refine ⟨some (j, false), some (j, true), by simp, ⟨hokf, ?_⟩, ⟨hokt, ?_⟩⟩
    · rw [rdw_f D out j hj]; exact hboth.1
    · rw [rdw_t D out j hj]; exact hboth.2
  · by_contra hge
    have h0 : vl D (inp N (fun i => decide (i = a))) (rdw D out p) = false := by
      unfold vl
      rw [List.getD_eq_default _ _ (by rw [evalBDag_length, inp_len]; omega)]
    rw [hk.2] at h0
    exact Bool.noConfusion h0
  · exact hk.2

theorem coverEdge {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (i : Fin a) (j j' : Fin b)
    (hA : Adj i j = true) (hA' : Adj i j' = true) (h1 : ¬ NS N D out (ws i))
    (h2 : ¬ NS N D out (wo j)) (i' : Fin a) (hB : Adj i' j = true) : Adj i' j' = true := by
  obtain ⟨q1, hq1⟩ := single h1
  obtain ⟨q2, hq2⟩ := single h2
  obtain ⟨g, s, e1, _, hk, _⟩ := mateS hG i j hA q1 hq1
  obtain ⟨g', s', e1', _, hk', _⟩ := mateS hG i j' hA' q1 hq1
  have ee : (some (g, s) : Option (ℕ × Bool)) = some (g', s') := by rw [← e1, ← e1']
  have e' := Option.some.inj ee
  have eg : g = g' := congrArg Prod.fst e'
  have es : s = s' := congrArg Prod.snd e'
  rw [← eg, ← es] at hk'
  have hd := oneK hG.1 (wo j) h2 _ hk
  apply antiO hG j j' _ i' hB
  intro p hp
  rw [hq2 p hp, ← hq2 _ hd]
  exact hk'

theorem tightPair {N a b : ℕ} {D : BDag} {out : ℕ} {ws : Fin a → ℕ} {wo : Fin b → ℕ}
    {Adj : Fin a → Fin b → Bool} (hG : Gen2 N a b D out ws wo Adj) (hf0 : fanout D out = 0)
    (hpos : ∀ w, w < N + D.length → w ≠ out → 1 ≤ fanout D w) (k : ℕ)
    (hlen : D.length + 1 ≤ N + k)
    (Rs : Finset (Fin a)) (Co : Finset (Fin b)) (hRs : ∀ i, i ∈ Rs ↔ NS N D out (ws i))
    (hCo : ∀ j, j ∈ Co ↔ NS N D out (wo j)) (hRk : k ≤ Rs.card) (hCk : k ≤ Co.card)
    (hantiO : ∀ j ∈ Co, ∀ j' ∈ Co, (∀ i, Adj i j' = true → Adj i j = true) → j = j')
    (hinjS : ∀ i ∈ Rs, ∀ i' ∈ Rs, (∀ j, Adj i j = Adj i' j) → i = i') :
    (∀ w p1 p2 p3, Dm N D out w p1 → Dm N D out w p2 → Dm N D out w p3 →
      p1 = p2 ∨ p1 = p3 ∨ p2 = p3) ∧
    (∀ i, NS N D out (ws i) → ∃ j, ∀ p, Dm N D out (ws i) p ↔ Dm N D out (wo j) p) ∧
    (∀ j, NS N D out (wo j) → ∃ i, ∀ p, Dm N D out (ws i) p ↔ Dm N D out (wo j) p) := by
  classical
  have hWF := hG.1
  have hout := hG.2.1
  have hws := hG.2.2.1
  have hwo := hG.2.2.2.1
  have hB := fanBound hWF hout hpos
  have subO : ∀ j ∈ Co, ∀ j' ∈ Co, (∀ p, Dm N D out (wo j') p → Dm N D out (wo j) p) → j = j' := by
    intro j hj j' hj' h
    exact hantiO j hj j' hj' (fun i hA =>
      antiO hG j' j (fun p hp => dm_k hWF out (wo j) (hwo j) p (h p hp)) i hA)
  have hCM : Co.card ≤ ((Finset.range (N + D.length)).filter (fun w => 2 ≤ fanout D w)).card := by
    apply cardNS hWF hf0 Co wo
    · intro j _; have := hwo j; omega
    · intro j hj; exact (hCo j).1 hj
    · intro j hj j' hj' h
      exact subO j hj j' hj' (fun p hp => (h p).2 hp)
  have hmax : ∀ w, fanout D w ≤ 2 := by
    intro w
    by_contra h
    have := fanBound3 hWF hout hpos w (by omega)
    omega
  have injO : Set.InjOn wo (Co : Set (Fin b)) := by
    intro j hj j' hj' he
    exact subO j (Finset.mem_coe.1 hj) j' (Finset.mem_coe.1 hj') (fun p hp => by rw [he]; exact hp)
  have t1 := tight hWF hout hf0 hmax (Co.image wo)
    (by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      have := hwo j; omega)
    (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact (hCo j).1 hj)
    (by
      intro x hx y hy h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.1 hy
      rw [subO j hj j' hj' h])
    (by rw [Finset.card_image_of_injOn injO]; omega)
  obtain ⟨hA1, hle2⟩ := t1
  have pS : ∀ i, NS N D out (ws i) → ∃ j ∈ Co, ∀ p, Dm N D out (wo j) p ↔ Dm N D out (ws i) p := by
    intro i h
    obtain ⟨x, hx, hD⟩ := hA1 (ws i) (by have := hws i; omega) h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨j, hj, hD⟩
  have subS : ∀ i ∈ Rs, ∀ i' ∈ Rs, (∀ p, Dm N D out (ws i') p → Dm N D out (ws i) p) → i = i' := by
    intro i hi i' hi' h
    obtain ⟨j, hj, hD⟩ := pS i ((hRs i).1 hi)
    obtain ⟨j', hj', hD'⟩ := pS i' ((hRs i').1 hi')
    have e := subO j hj j' hj' (fun p hp => (hD p).2 (h p ((hD' p).1 hp)))
    rw [← e] at hD'
    apply hinjS i hi i' hi'
    intro y
    rw [Bool.eq_iff_iff]
    constructor
    · exact antiS hG i i' (fun p hp => dm_k hWF out (ws i') (hws i') p ((hD' p).1 ((hD p).2 hp))) y
    · exact antiS hG i' i (fun p hp => dm_k hWF out (ws i) (hws i) p ((hD p).1 ((hD' p).2 hp))) y
  have injS : Set.InjOn ws (Rs : Set (Fin a)) := by
    intro i hi i' hi' he
    exact subS i (Finset.mem_coe.1 hi) i' (Finset.mem_coe.1 hi') (fun p hp => by rw [he]; exact hp)
  have t2 := tight hWF hout hf0 hmax (Rs.image ws)
    (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      have := hws i; omega)
    (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact (hRs i).1 hi)
    (by
      intro x hx y hy h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hy
      rw [subS i hi i' hi' h])
    (by rw [Finset.card_image_of_injOn injS]; omega)
  refine ⟨hle2, ?_, ?_⟩
  · intro i h
    obtain ⟨j, _, hD⟩ := pS i h
    exact ⟨j, fun p => (hD p).symm⟩
  · intro j h
    obtain ⟨x, hx, hD⟩ := t2.1 (wo j) (by have := hwo j; omega) h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨i, hD⟩

theorem endProp (a b : ℕ) (pi : ℕ → ℕ)
    (hp : ∀ i, a ≤ i → i ≤ b → (pi i + i) % 2 = 1 ∧ pi i ≠ i + 1 ∧ pi i + 1 ≠ i)
    (hs : ∀ i, a ≤ i → i + 1 ≤ b → pi (i + 1) = pi i + 1 ∨ pi (i + 1) + 1 = pi i)
    (h0 : a + 3 ≤ pi a) :
    ∀ d, a + d ≤ b → a + d + 3 ≤ pi (a + d) ∧ pi (a + d) + a ≤ pi a + (a + d) := by
  intro d
  induction d with
  | zero => intro _; exact ⟨h0, le_refl _⟩
  | succ d ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hpp := hp (a + d + 1) (by omega) (by omega)
    have hss := hs (a + d) (by omega) (by omega)
    show a + d + 1 + 3 ≤ pi (a + d + 1) ∧ pi (a + d + 1) + a ≤ pi a + (a + d + 1)
    omega

theorem endPropN (a b : ℕ) (pi : ℕ → ℕ)
    (hp : ∀ i, a ≤ i → i ≤ b → (pi i + i) % 2 = 1 ∧ pi i ≠ i + 1 ∧ pi i + 1 ≠ i)
    (hs : ∀ i, a ≤ i → i + 1 ≤ b → pi (i + 1) = pi i + 1 ∨ pi (i + 1) + 1 = pi i)
    (h0 : pi b + 3 ≤ b) :
    ∀ d, a + d ≤ b → pi (b - d) + 3 ≤ b - d ∧ pi b + (b - d) ≤ pi (b - d) + b := by
  intro d
  induction d with
  | zero => intro _; exact ⟨h0, le_refl _⟩
  | succ d ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hpp := hp (b - (d + 1)) (by omega) (by omega)
    have hss := hs (b - (d + 1)) (by omega) (by omega)
    have e : b - (d + 1) + 1 = b - d := by omega
    rw [e] at hss
    omega

theorem endOne (a b : ℕ) (pi : ℕ → ℕ) (hab : a ≤ b)
    (hd : ∀ i, a ≤ i → i ≤ b → a ≤ pi i ∧ pi i ≤ b ∧ (pi i + i) % 2 = 1 ∧ pi i ≠ i + 1 ∧
      pi i + 1 ≠ i)
    (hs : ∀ i, a ≤ i → i + 1 ≤ b → pi (i + 1) = pi i + 1 ∨ pi (i + 1) + 1 = pi i) : False := by
  have da := hd a (le_refl _) hab
  have db := hd b hab (le_refl _)
  have h1 := (endProp a b pi (fun i x y => (hd i x y).2.2) hs (by omega) (b - a) (by omega)).1
  have e : a + (b - a) = b := by omega
  rw [e] at h1
  omega

theorem endTwo (lo hi c : ℕ) (pi : ℕ → ℕ) (h1 : lo < c) (h2 : c < hi)
    (hd : ∀ i, lo ≤ i → i ≤ hi → i ≠ c → lo ≤ pi i ∧ pi i ≤ hi ∧ pi i ≠ c ∧ pi (pi i) = i ∧
      (pi i + i) % 2 = 1 ∧ pi i ≠ i + 1 ∧ pi i + 1 ≠ i)
    (hs : ∀ i, lo ≤ i → i + 1 ≤ hi → i ≠ c → i + 1 ≠ c →
      pi (i + 1) = pi i + 1 ∨ pi (i + 1) + 1 = pi i)
    (hpar : (lo + hi) % 2 = 0) (hne : lo + hi ≠ 2 * c) : False := by
  have dlo := hd lo (le_refl _) (by omega) (by omega)
  have dhi := hd hi (by omega) (le_refl _) (by omega)
  have A := endProp lo (c - 1) pi (fun i x y => (hd i x (by omega) (by omega)).2.2.2.2)
    (fun i x y => hs i x (by omega) (by omega) (by omega)) (by omega)
  have B := endPropN (c + 1) hi pi (fun i x y => (hd i (by omega) y (by omega)).2.2.2.2)
    (fun i x y => hs i (by omega) y (by omega) (by omega)) (by omega)
  have A' : ∀ i, lo ≤ i → i < c → i + 3 ≤ pi i ∧ pi i + lo ≤ pi lo + i := by
    intro i hi1 hi2
    have h := A (i - lo) (by omega)
    have e : lo + (i - lo) = i := by omega
    rw [e] at h
    exact h
  have B' : ∀ i, c < i → i ≤ hi → pi i + 3 ≤ i ∧ pi hi + i ≤ pi i + hi := by
    intro i hi1 hi2
    have h := B (hi - i) (by omega)
    have e : hi - (hi - i) = i := by omega
    rw [e] at h
    exact h
  have ilo := dlo.2.2.2.1
  have ihi := dhi.2.2.2.1
  have hp : pi lo = c + 1 := by
    by_contra hne'
    by_cases hlt : pi lo < c
    · have h := (A' (pi lo) dlo.1 hlt).1
      rw [ilo] at h
      omega
    · have s1 := hs (pi lo - 1) (by omega) (by omega) (by omega) (by omega)
      have e : pi lo - 1 + 1 = pi lo := by omega
      rw [e, ilo] at s1
      have s2 := hs (pi lo) (by omega) (by omega) (by omega) (by omega)
      rw [ilo] at s2
      have d1 := hd (pi lo - 1) (by omega) (by omega) (by omega)
      have d2 := hd (pi lo + 1) (by omega) (by omega) (by omega)
      have e1 : pi (pi lo - 1) = lo + 1 := by omega
      have e2 : pi (pi lo + 1) = lo + 1 := by omega
      have f1 := d1.2.2.2.1
      have f2 := d2.2.2.2.1
      rw [e1] at f1
      rw [e2] at f2
      omega
  have hq : pi hi + 1 = c := by
    by_contra hne'
    by_cases hgt : c < pi hi
    · have h := (B' (pi hi) hgt dhi.2.1).1
      rw [ihi] at h
      omega
    · have s1 := hs (pi hi - 1) (by omega) (by omega) (by omega) (by omega)
      have e : pi hi - 1 + 1 = pi hi := by omega
      rw [e, ihi] at s1
      have s2 := hs (pi hi) (by omega) (by omega) (by omega) (by omega)
      rw [ihi] at s2
      have d1 := hd (pi hi - 1) (by omega) (by omega) (by omega)
      have d2 := hd (pi hi + 1) (by omega) (by omega) (by omega)
      have e1 : pi (pi hi - 1) + 1 = hi := by omega
      have e2 : pi (pi hi + 1) + 1 = hi := by omega
      have f1 := d1.2.2.2.1
      have f2 := d2.2.2.2.1
      have e3 : pi (pi hi - 1) = pi (pi hi + 1) := by omega
      rw [e3, f2] at f1
      omega
  have a1 := (A' (c - 1) (by omega) (by omega)).2
  have b1 := (B' (c + 1) (by omega) (by omega)).2
  have g1 : pi (c + 1) = lo := by rw [← hp]; exact ilo
  have e4 : c - 1 = pi hi := by omega
  have g2 : pi (c - 1) = hi := by rw [e4]; exact ihi
  omega

noncomputable def cnt (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | x + 1 => cnt P x + @ite ℕ (P x) (Classical.propDecidable (P x)) 1 0

theorem cnt_succ_t (P : ℕ → Prop) (x : ℕ) (h : P x) : cnt P (x + 1) = cnt P x + 1 := by
  show cnt P x + @ite ℕ (P x) (Classical.propDecidable (P x)) 1 0 = cnt P x + 1
  rw [ite_eq_left h]

theorem cnt_succ_f (P : ℕ → Prop) (x : ℕ) (h : ¬ P x) : cnt P (x + 1) = cnt P x := by
  show cnt P x + @ite ℕ (P x) (Classical.propDecidable (P x)) 1 0 = cnt P x
  rw [ite_eq_right h]
  rfl

theorem cnt_step (P : ℕ → Prop) (x : ℕ) : cnt P x ≤ cnt P (x + 1) ∧ cnt P (x + 1) ≤ cnt P x + 1 := by
  by_cases h : P x
  · rw [cnt_succ_t P x h]; omega
  · rw [cnt_succ_f P x h]; omega

theorem cnt_mono (P : ℕ → Prop) (x : ℕ) : ∀ d, cnt P x ≤ cnt P (x + d) := by
  intro d
  induction d with
  | zero => exact le_refl _
  | succ d ih => exact le_trans ih (cnt_step P (x + d)).1

theorem cnt_shift (P : ℕ → Prop) : ∀ x, (P 0 → cnt P (x + 1) = cnt (fun v => P (v + 1)) x + 1) ∧
    (¬ P 0 → cnt P (x + 1) = cnt (fun v => P (v + 1)) x) := by
  intro x
  induction x with
  | zero =>
    constructor
    · intro h; rw [cnt_succ_t P 0 h]; rfl
    · intro h; rw [cnt_succ_f P 0 h]; rfl
  | succ x ih =>
    by_cases h : P (x + 1)
    · rw [cnt_succ_t P (x + 1) h, cnt_succ_t (fun v => P (v + 1)) x h]
      constructor
      · intro h0; rw [ih.1 h0]
      · intro h0; rw [ih.2 h0]
    · rw [cnt_succ_f P (x + 1) h, cnt_succ_f (fun v => P (v + 1)) x h]
      exact ih

theorem cnt_card (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    cnt P x = ((Finset.range x).filter P).card := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : P x
    · rw [cnt_succ_t P x h, ite_eq_left h, Finset.card_insert_of_notMem (by simp), ih]
    · rw [cnt_succ_f P x h, ite_eq_right h, ih]

theorem pairsLemma (T : ℕ → Prop) : ∀ t : ℕ,
    (∀ u, u < t → T (2 * u + 1) ∨ T (2 * u + 2)) →
    (∀ u, 1 ≤ u → u < t → T (2 * u) ∨ T (2 * u + 1)) →
    t ≤ cnt (fun u => T (2 * u + 1)) t + cnt (fun u => T (2 * u + 2)) t ∧
    (cnt (fun u => T (2 * u + 1)) t + cnt (fun u => T (2 * u + 2)) t = t →
      ∃ r, r ≤ t ∧ cnt (fun u => T (2 * u + 2)) t = r ∧ cnt (fun u => T (2 * u + 1)) t + r = t ∧
        (∀ u, u < t → (T (2 * u + 2) ↔ u < r)) ∧ (∀ u, u < t → (T (2 * u + 1) ↔ r ≤ u))) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    exact ⟨Nat.zero_le _, fun _ => ⟨0, le_refl _, rfl, rfl,
      fun u hu => absurd hu (Nat.not_lt_zero u), fun u hu => absurd hu (Nat.not_lt_zero u)⟩⟩
  | succ t ih =>
    intro hp hl
    obtain ⟨i1, i2⟩ := ih (fun u hu => hp u (by omega)) (fun u h1 hu => hl u h1 (by omega))
    have hpt := hp t (by omega)
    by_cases ha : T (2 * t + 1)
    · by_cases hb : T (2 * t + 2)
      · rw [cnt_succ_t (fun u => T (2 * u + 1)) t ha, cnt_succ_t (fun u => T (2 * u + 2)) t hb]
        exact ⟨by omega, fun h => absurd h (by omega)⟩
      · rw [cnt_succ_t (fun u => T (2 * u + 1)) t ha, cnt_succ_f (fun u => T (2 * u + 2)) t hb]
        refine ⟨by omega, fun h => ?_⟩
        obtain ⟨r, r1, r2, r3, r4, r5⟩ := i2 (by omega)
        refine ⟨r, by omega, r2, by omega, fun u hu => ?_, fun u hu => ?_⟩
        · by_cases hut : u < t
          · exact r4 u hut
          · have e : u = t := by omega
            rw [e]
            exact ⟨fun h' => absurd h' hb, fun h' => absurd h' (by omega)⟩
        · by_cases hut : u < t
          · exact r5 u hut
          · have e : u = t := by omega
            rw [e]
            exact ⟨fun _ => r1, fun _ => ha⟩
    · have hb : T (2 * t + 2) := by
        rcases hpt with h | h
        · exact absurd h ha
        · exact h
      rw [cnt_succ_f (fun u => T (2 * u + 1)) t ha, cnt_succ_t (fun u => T (2 * u + 2)) t hb]
      refine ⟨by omega, fun h => ?_⟩
      obtain ⟨r, r1, r2, r3, r4, r5⟩ := i2 (by omega)
      have hrt : r = t := by
        by_cases h0 : t = 0
        · omega
        · rcases hl t (by omega) (by omega) with h' | h'
          · have h4 := r4 (t - 1) (by omega)
            have e : 2 * (t - 1) + 2 = 2 * t := by omega
            rw [e] at h4
            have := h4.1 h'
            omega
          · exact absurd h' ha
      refine ⟨t + 1, le_refl _, by omega, by omega, fun u hu => ?_, fun u hu => ?_⟩
      · by_cases hut : u < t
        · exact ⟨fun _ => by omega, fun _ => (r4 u hut).2 (by omega)⟩
        · have e : u = t := by omega
          rw [e]
          exact ⟨fun _ => by omega, fun _ => hb⟩
      · by_cases hut : u < t
        · exact ⟨fun h' => absurd ((r5 u hut).1 h') (by omega), fun h' => absurd h' (by omega)⟩
        · have e : u = t := by omega
          rw [e]
          exact ⟨fun h' => absurd h' ha, fun h' => absurd h' (by omega)⟩

theorem cntFin (n : ℕ) (P : ℕ → Prop) (S : Finset (Fin n)) (hS : ∀ u, u ∈ S ↔ P u.val) :
    S.card = cnt P n := by
  classical
  rw [cnt_card]
  apply Finset.card_bij (fun u _ => u.val)
  · intro u hu
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 u.isLt, (hS u).1 hu⟩
  · intro u _ u' _ h
    exact Fin.ext h
  · intro b hb
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
    exact ⟨⟨b, Finset.mem_range.1 h1⟩, (hS _).2 h2, rfl⟩

abbrev pth (n m : ℕ) : Fin n → Fin m → Bool :=
  fun u v => decide (v.val = u.val ∨ v.val = u.val + 1)

def W (n i : ℕ) : ℕ := if i % 2 = 1 then i / 2 else n + i / 2

theorem W_odd (n i : ℕ) (h : i % 2 = 1) : W n i = i / 2 := by
  unfold W
  rw [ite_eq_left h]

theorem W_even (n i : ℕ) (h : i % 2 = 0) : W n i = n + i / 2 := by
  unfold W
  rw [ite_eq_right (by omega)]

theorem W_o (n u : ℕ) : W n (2 * u + 1) = u := by
  rw [W_odd n _ (by omega)]
  omega

theorem W_e (n v : ℕ) : W n (2 * v) = n + v := by
  rw [W_even n _ (by omega)]
  omega

theorem Wlt {n m : ℕ} (hm : m = n ∨ m = n + 1) (i : ℕ) (hi : i < n + m) : W n i < n + m := by
  unfold W
  split_ifs <;> omega

def PFrame (n m : ℕ) (D : BDag) (out : ℕ) : Prop :=
  Gen2 (n + m) n m D out (fun u => u.val) (fun v => n + v.val) (pth n m) ∧ fanout D out = 0 ∧
  (∀ w, w < n + m + D.length → w ≠ out → 1 ≤ fanout D w)

theorem pathFrame {n m : ℕ} (hm : m = n ∨ m = n + 1) (hL : 6 ≤ n + m) (D : BDag) (out : ℕ)
    (hM : IsMin (pth n m) D out) : PFrame n m D out := by
  obtain ⟨hWF, hout, hrep⟩ := hM.1
  have hG : Gen2 (n + m) n m D out (fun u => u.val) (fun v => n + v.val) (pth n m) := by
    refine ⟨hWF, hout, fun i => by have := i.isLt; show i.val < n + m; omega,
      fun j => by have := j.isLt; show n + j.val < n + m; omega, ?_, ?_, ?_⟩
    · intro u v
      show vl D (inp (n + m) (fun t => decide (t = u.val) || decide (t = n + v.val))) out
        = pth n m u v
      rw [← one_inp2]
      exact hrep u v
    · intro u
      have hu := u.isLt
      by_cases h : u.val + 2 < m
      · refine ⟨⟨u.val + 2, h⟩, ?_⟩
        apply decide_eq_false
        show ¬ (u.val + 2 = u.val ∨ u.val + 2 = u.val + 1)
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        apply decide_eq_false
        show ¬ (0 = u.val ∨ 0 = u.val + 1)
        omega
    · intro v
      have hv := v.isLt
      by_cases h : v.val + 1 < n
      · refine ⟨⟨v.val + 1, h⟩, ?_⟩
        apply decide_eq_false
        show ¬ (v.val = v.val + 1 ∨ v.val = v.val + 1 + 1)
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        apply decide_eq_false
        show ¬ (v.val = 0 ∨ v.val = 0 + 1)
        omega
  have hge : n + m ≤ out := by
    by_contra hlt
    have h2 : (decide (out < n + m) && decide (out = out)) = true := by
      simp
      omega
    by_cases h1 : out < n
    · have h' : vl D (inp (n + m) (fun t => decide (t = out))) out = false := aloneS hG ⟨out, h1⟩
      rw [vl_in D _ (inp_len _ _) out (by omega), inp_get, h2] at h'
      exact Bool.noConfusion h'
    · have e : n + (out - n) = out := by omega
      have h' : vl D (inp (n + m) (fun t => decide (t = n + (out - n)))) out = false :=
        aloneO hG ⟨out - n, by omega⟩
      rw [e, vl_in D _ (inp_len _ _) out (by omega), inp_get, h2] at h'
      exact Bool.noConfusion h'
  obtain ⟨hlast, hf0⟩ := minLast hM hge
  have dmEmpty : ∀ a, a < n + m → fanout D a = 0 → ∀ p, ¬ Dm (n + m) D out a p := by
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
  have hpos : ∀ w, w < n + m + D.length → w ≠ out → 1 ≤ fanout D w := by
    intro w hw hwo
    by_cases hwi : w < n + m
    · by_contra hz
      have hz' : fanout D w = 0 := by omega
      by_cases h1 : w < n
      · have key : ∀ u' : Fin n, pth n m u' ⟨w, by omega⟩ = true := fun u' =>
          antiS hG ⟨w, h1⟩ u' (fun p hp => absurd hp (dmEmpty w hwi hz' p)) ⟨w, by omega⟩
            (decide_eq_true (Or.inl rfl))
        by_cases h2 : w + 1 < n
        · have h3 : w = w + 1 ∨ w = w + 1 + 1 := of_decide_eq_true (key ⟨w + 1, h2⟩)
          omega
        · have h3 : w = 0 ∨ w = 0 + 1 := of_decide_eq_true (key ⟨0, by omega⟩)
          omega
      · have e : n + (w - n) = w := by omega
        have dm0 : ∀ p, ¬ Dm (n + m) D out (n + (w - n)) p := by
          rw [e]
          exact dmEmpty w hwi hz'
        have key : ∀ (u0 : Fin n) (v' : Fin m), pth n m u0 ⟨w - n, by omega⟩ = true →
            pth n m u0 v' = true := fun u0 v' hA =>
          antiO hG ⟨w - n, by omega⟩ v' (fun p hp => absurd hp (dm0 p)) u0 hA
        by_cases h2 : w - n < n
        · by_cases h3 : w - n + 2 < m
          · have h4 : w - n + 2 = w - n ∨ w - n + 2 = w - n + 1 :=
              of_decide_eq_true (key ⟨w - n, h2⟩ ⟨w - n + 2, h3⟩ (decide_eq_true (Or.inl rfl)))
            omega
          · have h4 : 0 = w - n ∨ 0 = w - n + 1 :=
              of_decide_eq_true (key ⟨w - n, h2⟩ ⟨0, by omega⟩ (decide_eq_true (Or.inl rfl)))
            omega
        · have h4 : 0 = w - n - 1 ∨ 0 = w - n - 1 + 1 :=
            of_decide_eq_true (key ⟨w - n - 1, by omega⟩ ⟨0, by omega⟩
              (decide_eq_true (Or.inr (by show w - n = w - n - 1 + 1; omega))))
          omega
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + m + j := ⟨w - (n + m), by omega⟩
      exact minLive hM j (by omega) hwo
  exact ⟨hG, hf0, hpos⟩

theorem vVal {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (i j : ℕ) (hi : i < n + m) (hj : j < n + m) (h1 : i % 2 = 1) (h0 : j % 2 = 0) :
    vl D (inp (n + m) (fun t => decide (t = W n i) || decide (t = W n j))) out =
      decide (j = i + 1 ∨ j + 1 = i) := by
  have hsem := F.1.2.2.2.2.1
  have h := hsem ⟨i / 2, by omega⟩ ⟨j / 2, by omega⟩
  rw [W_odd n i h1, W_even n j h0]
  refine Eq.trans h ?_
  show decide (j / 2 = i / 2 ∨ j / 2 = i / 2 + 1) = decide (j = i + 1 ∨ j + 1 = i)
  apply decide_eq_decide.2
  constructor <;> intro h' <;> omega

theorem vValS {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (i j : ℕ) (hi : i < n + m) (hj : j < n + m) (hp : i % 2 ≠ j % 2) :
    vl D (inp (n + m) (fun t => decide (t = W n i) || decide (t = W n j))) out =
      decide (j = i + 1 ∨ j + 1 = i) := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [orSwap D (W n i) (W n j) out, vVal F hm j i hj hi (by omega) h]
    apply decide_eq_decide.2
    constructor <;> intro h' <;> omega
  · exact vVal F hm i j hi hj h (by omega)

theorem vAlone {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (i : ℕ) (hi : i < n + m) : vl D (inp (n + m) (fun t => decide (t = W n i))) out = false := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [W_even n i h]
    exact aloneO F.1 ⟨i / 2, by omega⟩
  · rw [W_odd n i h]
    exact aloneS F.1 ⟨i / 2, by omega⟩

theorem vSub {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (i j x : ℕ) (hi : i < n + m) (hj : j < n + m) (hx : x < n + m) (hp : i % 2 = j % 2)
    (hpx : x % 2 ≠ i % 2)
    (hsub : ∀ p, Dm (n + m) D out (W n i) p → Kp (n + m) D out (W n j) p)
    (hadj : x = i + 1 ∨ x + 1 = i) : x = j + 1 ∨ x + 1 = j := by
  have hpj : x % 2 ≠ j % 2 := fun e => hpx (e.trans hp.symm)
  have hWF := F.1.1
  have hout := F.1.2.1
  have h1 := subK hWF out hout (W n i) (W n j) hsub
    (fun t => decide (t = W n j) || decide (t = W n x)) (by simp) none trivial
  have e1 : rdw D out none = out := rfl
  rw [e1, vValS F hm j x hj hx (by omega)] at h1
  have h2 : vl D (inp (n + m) (fun t => decide (t = W n i) || decide (t = W n x))) out = true := by
    rw [vValS F hm i x hi hx (by omega)]
    exact decide_eq_true hadj
  have h3 : vl D (inp (n + m)
      (fun t => (decide (t = W n j) || decide (t = W n x)) || decide (t = W n i))) out = true := by
    apply inp_mono (n + m) D _ _ _ out h2
    intro t ht
    simp only [Bool.or_eq_true] at ht ⊢
    rcases ht with h | h
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  rw [h1] at h3
  exact of_decide_eq_true h3

theorem vSubNb {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (hL : 6 ≤ n + m) (i j : ℕ) (hi : i < n + m) (hj : j < n + m) (hp : i % 2 = j % 2)
    (hsub : ∀ p, Dm (n + m) D out (W n i) p → Kp (n + m) D out (W n j) p) :
    i = j ∨ (i = 0 ∧ j = 2) ∨ (i + 1 = n + m ∧ j + 3 = n + m) := by
  rcases Nat.lt_or_ge (i + 1) (n + m) with h1 | h1
  · have b1 := vSub F hm i j (i + 1) hi hj h1 hp (by omega) hsub (Or.inl rfl)
    rcases Nat.eq_zero_or_pos i with h2 | h2
    · omega
    · have b2 := vSub F hm i j (i - 1) hi hj (by omega) hp (by omega) hsub (Or.inr (by omega))
      omega
  · have b2 := vSub F hm i j (i - 1) hi hj (by omega) hp (by omega) hsub (Or.inr (by omega))
    omega

theorem vSame {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (hL : 6 ≤ n + m) (i j : ℕ) (hi : i < n + m) (hj : j < n + m) (hp : i % 2 = j % 2)
    (hE : ∀ p, Dm (n + m) D out (W n i) p ↔ Dm (n + m) D out (W n j) p) : i = j := by
  have hWF := F.1.1
  have s1 := vSubNb F hm hL i j hi hj hp
    (fun p h => dm_k hWF out (W n j) (Wlt hm j hj) p ((hE p).1 h))
  have s2 := vSubNb F hm hL j i hj hi hp.symm
    (fun p h => dm_k hWF out (W n i) (Wlt hm i hi) p ((hE p).2 h))
  omega

theorem vCong {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (a a' : ℕ) (ha : a < n + m)
    (ha' : a' < n + m) (hE : ∀ p, Dm (n + m) D out a p ↔ Dm (n + m) D out a' p) (c : ℕ) :
    vl D (inp (n + m) (fun t => decide (t = c) || decide (t = a))) out =
      vl D (inp (n + m) (fun t => decide (t = c) || decide (t = a'))) out :=
  eqvOut F.1.1 out F.1.2.1 a a' (fun p hp => dm_k F.1.1 out a' ha' p ((hE p).1 hp))
    (fun p hp => dm_k F.1.1 out a ha p ((hE p).2 hp)) (fun t => decide (t = c))

theorem vAut {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (a a' b b' : ℕ) (ha : a < n + m) (ha' : a' < n + m) (hb : b < n + m) (hb' : b' < n + m)
    (hp : a % 2 ≠ b % 2) (hp' : a' % 2 ≠ b' % 2)
    (hEa : ∀ p, Dm (n + m) D out (W n a) p ↔ Dm (n + m) D out (W n a') p)
    (hEb : ∀ p, Dm (n + m) D out (W n b) p ↔ Dm (n + m) D out (W n b') p)
    (hadj : b = a + 1 ∨ b + 1 = a) : b' = a' + 1 ∨ b' + 1 = a' := by
  have s1 : vl D (inp (n + m) (fun t => decide (t = W n b) || decide (t = W n a))) out = true := by
    rw [orSwap D (W n b) (W n a) out, vValS F hm a b ha hb hp]
    exact decide_eq_true hadj
  rw [vCong F (W n a) (W n a') (Wlt hm a ha) (Wlt hm a' ha') hEa (W n b),
    orSwap D (W n b) (W n a') out,
    vCong F (W n b) (W n b') (Wlt hm b hb) (Wlt hm b' hb') hEb (W n a'),
    vValS F hm a' b' ha' hb' hp'] at s1
  exact of_decide_eq_true s1

theorem vNon {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (a b : ℕ) (ha : a < n + m) (hb : b < n + m) (hp : a % 2 ≠ b % 2)
    (hE : ∀ p, Dm (n + m) D out (W n a) p ↔ Dm (n + m) D out (W n b) p) :
    ¬ (b = a + 1 ∨ b + 1 = a) := by
  intro hadj
  have s1 : vl D (inp (n + m) (fun t => decide (t = W n a) || decide (t = W n b))) out = true := by
    rw [vValS F hm a b ha hb hp]
    exact decide_eq_true hadj
  rw [vCong F (W n b) (W n a) (Wlt hm b hb) (Wlt hm a ha) (fun p => (hE p).symm) (W n a)] at s1
  have e3 : vl D (inp (n + m) (fun t => decide (t = W n a) || decide (t = W n a))) out =
      vl D (inp (n + m) (fun t => decide (t = W n a))) out := by
    apply vl_congr D _ _ (by rw [inp_len, inp_len])
    intro t
    rw [inp_get, inp_get]
    congr 1
    cases decide (t = W n a) <;> rfl
  rw [e3, vAlone F hm a ha] at s1
  exact Bool.noConfusion s1

theorem vCover {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (i : ℕ) (h1 : 1 ≤ i) (h2 : i + 2 < n + m) :
    NS (n + m) D out (W n i) ∨ NS (n + m) D out (W n (i + 1)) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨c1, c2⟩ := hcon
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [W_even n i h] at c1
    rw [W_odd n (i + 1) (by omega)] at c2
    have e : (i + 1) / 2 = i / 2 := by omega
    rw [e] at c2
    have hc := coverEdge F.1 (⟨i / 2, by omega⟩ : Fin n) (⟨i / 2, by omega⟩ : Fin m)
      (⟨i / 2 + 1, by omega⟩ : Fin m) (decide_eq_true (Or.inl rfl)) (decide_eq_true (Or.inr rfl))
      c2 c1 (⟨i / 2 - 1, by omega⟩ : Fin n)
      (decide_eq_true (Or.inr (by show i / 2 = i / 2 - 1 + 1; omega)))
    have h5 : i / 2 + 1 = i / 2 - 1 ∨ i / 2 + 1 = i / 2 - 1 + 1 := of_decide_eq_true hc
    omega
  · rw [W_odd n i h] at c1
    rw [W_even n (i + 1) (by omega)] at c2
    have e : (i + 1) / 2 = i / 2 + 1 := by omega
    rw [e] at c2
    have hc := coverEdge F.1 (⟨i / 2, by omega⟩ : Fin n) (⟨i / 2 + 1, by omega⟩ : Fin m)
      (⟨i / 2, by omega⟩ : Fin m) (decide_eq_true (Or.inr rfl)) (decide_eq_true (Or.inl rfl))
      c1 c2 (⟨i / 2 + 1, by omega⟩ : Fin n) (decide_eq_true (Or.inl rfl))
    have h5 : i / 2 = i / 2 + 1 ∨ i / 2 = i / 2 + 1 + 1 := of_decide_eq_true hc
    omega

theorem vCount {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (hL : 6 ≤ n + m) :
    cnt (fun u => NS (n + m) D out (W n (2 * u + 1))) n ≤
      ((Finset.range (n + m + D.length)).filter (fun w => 2 ≤ fanout D w)).card ∧
    cnt (fun v => NS (n + m) D out (W n (2 * v))) m ≤
      ((Finset.range (n + m + D.length)).filter (fun w => 2 ≤ fanout D w)).card := by
  classical
  have hWF := F.1.1
  have hRc : (Finset.univ.filter (fun u : Fin n => NS (n + m) D out u.val)).card =
      cnt (fun u => NS (n + m) D out (W n (2 * u + 1))) n :=
    cntFin n _ _ (fun u => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, W_o])
  have hCc : (Finset.univ.filter (fun v : Fin m => NS (n + m) D out (n + v.val))).card =
      cnt (fun v => NS (n + m) D out (W n (2 * v))) m :=
    cntFin m _ _ (fun v => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, W_e])
  constructor
  · rw [← hRc]
    apply cardNS hWF F.2.1 _ (fun u : Fin n => u.val)
    · intro u _
      have := u.isLt
      omega
    · intro u hu
      exact (Finset.mem_filter.1 hu).2
    · intro u _ u' _ h
      have hu := u.isLt
      have hu' := u'.isLt
      have := vSame F hm hL (2 * u.val + 1) (2 * u'.val + 1) (by omega) (by omega) (by omega)
        (by rw [W_o, W_o]; exact h)
      exact Fin.ext (by omega)
  · rw [← hCc]
    apply cardNS hWF F.2.1 _ (fun v : Fin m => n + v.val)
    · intro v _
      have := v.isLt
      omega
    · intro v hv
      exact (Finset.mem_filter.1 hv).2
    · intro v _ v' _ h
      have hv := v.isLt
      have hv' := v'.isLt
      have := vSame F hm hL (2 * v.val) (2 * v'.val) (by omega) (by omega) (by omega)
        (by rw [W_e, W_e]; exact h)
      exact Fin.ext (by omega)

theorem vTight {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (hL : 6 ≤ n + m) (k : ℕ) (hlen : D.length + 1 ≤ n + m + k)
    (hO : k ≤ cnt (fun u => NS (n + m) D out (W n (2 * u + 1))) n)
    (hE : k ≤ cnt (fun v => NS (n + m) D out (W n (2 * v))) m)
    (h0 : ¬ NS (n + m) D out (W n 0))
    (hlast : m = n + 1 → ¬ NS (n + m) D out (W n (2 * n))) :
    (∀ w p1 p2 p3, Dm (n + m) D out w p1 → Dm (n + m) D out w p2 → Dm (n + m) D out w p3 →
      p1 = p2 ∨ p1 = p3 ∨ p2 = p3) ∧
    (∀ i, i < n + m → NS (n + m) D out (W n i) → ∃ j, j < n + m ∧ j % 2 ≠ i % 2 ∧
      ∀ p, Dm (n + m) D out (W n i) p ↔ Dm (n + m) D out (W n j) p) := by
  classical
  have hG := F.1
  have hn3 : 3 ≤ n := by
    rcases hm with h | h <;> omega
  have e0 : W n 0 = n := by
    unfold W
    simp
  rw [e0] at h0
  have hlast' : m = n + 1 → ¬ NS (n + m) D out (n + n) := fun h => by
    have := hlast h
    rw [W_e] at this
    exact this
  have hRc : (Finset.univ.filter (fun u : Fin n => NS (n + m) D out u.val)).card =
      cnt (fun u => NS (n + m) D out (W n (2 * u + 1))) n :=
    cntFin n _ _ (fun u => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, W_o])
  have hCc : (Finset.univ.filter (fun v : Fin m => NS (n + m) D out (n + v.val))).card =
      cnt (fun v => NS (n + m) D out (W n (2 * v))) m :=
    cntFin m _ _ (fun v => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, W_e])
  obtain ⟨hle2, pS, pO⟩ := tightPair hG F.2.1 F.2.2 k hlen
    (Finset.univ.filter (fun u : Fin n => NS (n + m) D out u.val))
    (Finset.univ.filter (fun v : Fin m => NS (n + m) D out (n + v.val)))
    (fun u => by simp) (fun v => by simp)
    (by rw [hRc]; exact hO) (by rw [hCc]; exact hE)
    (by
      intro j hj j' hj' h
      have hj'N : NS (n + m) D out (n + j'.val) := (Finset.mem_filter.1 hj').2
      have hjl := j.isLt
      have hjl' := j'.isLt
      have z0 : j'.val ≠ 0 := by
        intro e
        rw [e] at hj'N
        exact h0 hj'N
      have zn : j'.val < n := by
        by_contra hge
        have e : j'.val = n := by omega
        rw [e] at hj'N
        exact hlast' (by omega) hj'N
      have a1 : j.val = j'.val - 1 ∨ j.val = j'.val - 1 + 1 :=
        of_decide_eq_true (h ⟨j'.val - 1, by omega⟩
          (decide_eq_true (Or.inr (by show j'.val = j'.val - 1 + 1; omega))))
      have a2 : j.val = j'.val ∨ j.val = j'.val + 1 :=
        of_decide_eq_true (h ⟨j'.val, zn⟩ (decide_eq_true (Or.inl rfl)))
      exact Fin.ext (by omega))
    (by
      intro i _ i' _ h
      have hil := i.isLt
      have hil' := i'.isLt
      have t1 : pth n m i' ⟨i.val, by omega⟩ = true := by
        rw [← h]
        exact decide_eq_true (Or.inl rfl)
      have t2 : pth n m i ⟨i'.val, by omega⟩ = true := by
        rw [h]
        exact decide_eq_true (Or.inl rfl)
      have a1 : i.val = i'.val ∨ i.val = i'.val + 1 := of_decide_eq_true t1
      have a2 : i'.val = i.val ∨ i'.val = i.val + 1 := of_decide_eq_true t2
      exact Fin.ext (by omega))
  refine ⟨hle2, ?_⟩
  intro i hi hT
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [W_even n i h] at hT
    obtain ⟨u, hu⟩ := pO ⟨i / 2, by omega⟩ hT
    refine ⟨2 * u.val + 1, by have := u.isLt; omega, by omega, fun p => ?_⟩
    rw [W_o, W_even n i h]
    exact (hu p).symm
  · rw [W_odd n i h] at hT
    obtain ⟨v, hv⟩ := pS ⟨i / 2, by omega⟩ hT
    refine ⟨2 * v.val, by have := v.isLt; omega, by omega, fun p => ?_⟩
    rw [W_e, W_odd n i h]
    exact hv p

theorem vLocal {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm1 : m = n + 1)
    (hL : 6 ≤ n + m)
    (hle2 : ∀ w p1 p2 p3, Dm (n + m) D out w p1 → Dm (n + m) D out w p2 → Dm (n + m) D out w p3 →
      p1 = p2 ∨ p1 = p3 ∨ p2 = p3)
    (hpair : ∀ i, i < n + m → NS (n + m) D out (W n i) → ∃ j, j < n + m ∧ j % 2 ≠ i % 2 ∧
      ∀ p, Dm (n + m) D out (W n i) p ↔ Dm (n + m) D out (W n j) p)
    (h0 : ¬ NS (n + m) D out (W n 0)) (hlast : ¬ NS (n + m) D out (W n (2 * n)))
    (i : ℕ) (hi : i < n + m) (hev : i % 2 = 0) (hT : ¬ NS (n + m) D out (W n i))
    (b : ℕ) (hb : b < n + m) (hadj : b = i + 1 ∨ b + 1 = i) (hTb : NS (n + m) D out (W n b)) :
    (∃ j, j < n + m ∧ j % 2 = 1 ∧ ∀ p, Dm (n + m) D out (W n i) p ↔ Dm (n + m) D out (W n j) p) ∨
      i = 0 ∨ i + 1 = n + m := by
  have hm : m = n ∨ m = n + 1 := Or.inr hm1
  have hG := F.1
  have e0 : W n 0 = n := by
    unfold W
    simp
  rw [e0] at h0
  rw [W_e] at hlast
  have hbo : b % 2 = 1 := by omega
  have hT' := hT
  rw [W_even n i hev] at hT'
  rw [W_odd n b hbo] at hTb
  have key := localPair (genSwap hG)
    (by
      intro j i1 i2 i3 a1 a2 a3
      have b1 : i1.val = j.val ∨ i1.val = j.val + 1 := of_decide_eq_true a1
      have b2 : i2.val = j.val ∨ i2.val = j.val + 1 := of_decide_eq_true a2
      have b3 : i3.val = j.val ∨ i3.val = j.val + 1 := of_decide_eq_true a3
      by_cases e12 : i1.val = i2.val
      · exact Or.inl (Fin.ext e12)
      · by_cases e13 : i1.val = i3.val
        · exact Or.inr (Or.inl (Fin.ext e13))
        · exact Or.inr (Or.inr (Fin.ext (by omega))))
    (by
      intro x hx
      have hxl := x.isLt
      have hx' : NS (n + m) D out (n + x.val) := hx
      have z0 : x.val ≠ 0 := by
        intro e
        rw [e] at hx'
        exact h0 hx'
      have zn : x.val ≠ n := by
        intro e
        rw [e] at hx'
        exact hlast hx'
      refine ⟨⟨x.val - 1, by omega⟩, ⟨x.val, by omega⟩, ?_, fun y => ?_⟩
      · intro e
        have := congrArg Fin.val e
        simp only at this
        omega
      · constructor
        · intro hA
          have b1 : x.val = y.val ∨ x.val = y.val + 1 := of_decide_eq_true hA
          rcases b1 with b1 | b1
          · exact Or.inr (Fin.ext b1.symm)
          · exact Or.inl (Fin.ext (by show y.val = x.val - 1; omega))
        · intro hy
          apply decide_eq_true
          rcases hy with hy | hy
          · subst hy
            right
            show x.val = x.val - 1 + 1
            omega
          · subst hy
            left
            rfl)
    (by
      intro y y' hsub
      have hyl := y.isLt
      have a1 : y.val = y'.val ∨ y.val = y'.val + 1 :=
        of_decide_eq_true (antiS hG y y' hsub ⟨y.val, by omega⟩ (decide_eq_true (Or.inl rfl)))
      have a2 : y.val + 1 = y'.val ∨ y.val + 1 = y'.val + 1 :=
        of_decide_eq_true (antiS hG y y' hsub ⟨y.val + 1, by omega⟩ (decide_eq_true (Or.inr rfl)))
      exact Fin.ext (by omega))
    hle2
    (by
      intro j hj
      have hjl := j.isLt
      have hj' : NS (n + m) D out (W n (2 * j.val + 1)) := by
        rw [W_o]
        exact hj
      obtain ⟨j', h1, h2, h3⟩ := hpair (2 * j.val + 1) (by omega) hj'
      refine ⟨⟨j' / 2, by omega⟩, fun p => ?_⟩
      have h4 := h3 p
      rw [W_o, W_even n j' (by omega)] at h4
      exact h4.symm)
    (⟨i / 2, by omega⟩ : Fin m) hT' (⟨b / 2, by omega⟩ : Fin n)
    (decide_eq_true (by show i / 2 = b / 2 ∨ i / 2 = b / 2 + 1; omega)) hTb
  rcases key with ⟨j, hj1, hj2⟩ | ⟨z, hz1, hz2⟩
  · left
    refine ⟨2 * j.val + 1, by have := j.isLt; omega, by omega, fun p => ?_⟩
    rw [W_even n i hev, W_o]
    exact hj2 p
  · right
    have hzl := z.isLt
    have s := vSubNb F hm hL i (2 * z.val) hi (by omega) (by omega)
      (by rw [W_even n i hev, W_e]; exact hz2)
    rcases s with s | s | s
    · exfalso
      apply hT'
      have e : i / 2 = z.val := by omega
      rw [e]
      exact hz1
    · exact Or.inl s.1
    · exact Or.inr s.1

theorem cnt_le (P : ℕ → Prop) : ∀ x, cnt P x ≤ x := by
  intro x
  induction x with
  | zero => exact le_refl _
  | succ x ih =>
    have := (cnt_step P x).2
    omega

theorem cntAll (P : ℕ → Prop) : ∀ x, (∀ u, u < x → P u) → cnt P x = x := by
  intro x
  induction x with
  | zero => intro _; rfl
  | succ x ih =>
    intro h
    rw [cnt_succ_t P x (h x (by omega)), ih (fun u hu => h u (by omega))]

theorem cntSub (P Q : ℕ → Prop) : ∀ x, (∀ u, u < x → P u → Q u) → cnt P x ≤ cnt Q x := by
  intro x
  induction x with
  | zero => intro _; exact le_refl _
  | succ x ih =>
    intro h
    have ih' := ih (fun u hu => h u (by omega))
    by_cases hp : P x
    · rw [cnt_succ_t P x hp, cnt_succ_t Q x (h x (by omega) hp)]
      omega
    · rw [cnt_succ_f P x hp]
      have := (cnt_step Q x).1
      omega

theorem cntCompl (P : ℕ → Prop) : ∀ x, cnt P x + cnt (fun u => ¬ P u) x = x := by
  intro x
  induction x with
  | zero => rfl
  | succ x ih =>
    by_cases hp : P x
    · rw [cnt_succ_t P x hp, cnt_succ_f (fun u => ¬ P u) x (fun h => h hp)]
      omega
    · rw [cnt_succ_f P x hp, cnt_succ_t (fun u => ¬ P u) x hp]
      omega

theorem cntOr (P Q : ℕ → Prop) : ∀ x, cnt (fun u => P u ∨ Q u) x ≤ cnt P x + cnt Q x := by
  intro x
  induction x with
  | zero => exact Nat.zero_le _
  | succ x ih =>
    by_cases hp : P x
    · rw [cnt_succ_t (fun u => P u ∨ Q u) x (Or.inl hp), cnt_succ_t P x hp]
      have := (cnt_step Q x).1
      omega
    · by_cases hq : Q x
      · rw [cnt_succ_t (fun u => P u ∨ Q u) x (Or.inr hq), cnt_succ_f P x hp, cnt_succ_t Q x hq]
        omega
      · rw [cnt_succ_f (fun u => P u ∨ Q u) x (fun h => h.elim hp hq), cnt_succ_f P x hp,
          cnt_succ_f Q x hq]
        exact ih

theorem cntEq1 (v0 : ℕ) : ∀ x, cnt (fun u => u = v0) x ≤ 1 ∧
    (x ≤ v0 → cnt (fun u => u = v0) x = 0) := by
  intro x
  induction x with
  | zero => exact ⟨Nat.zero_le _, fun _ => rfl⟩
  | succ x ih =>
    obtain ⟨i1, i2⟩ := ih
    by_cases h : x = v0
    · rw [cnt_succ_t (fun u => u = v0) x h]
      have := i2 (by omega)
      exact ⟨by omega, fun h' => absurd h' (by omega)⟩
    · rw [cnt_succ_f (fun u => u = v0) x h]
      exact ⟨i1, fun h' => i2 (by omega)⟩

theorem cntLow2 (P : ℕ → Prop) (x v0 v1 : ℕ) (h : ∀ u, u < x → u ≠ v0 → u ≠ v1 → P u) :
    x ≤ cnt P x + 2 := by
  have c := cntCompl P x
  have s := cntSub (fun u => ¬ P u) (fun u => u = v0 ∨ u = v1) x (fun u hu hn => by
    by_contra hc
    rw [not_or] at hc
    exact hn (h u hu hc.1 hc.2))
  have o := cntOr (fun u => u = v0) (fun u => u = v1) x
  have e0 := (cntEq1 v0 x).1
  have e1 := (cntEq1 v1 x).1
  omega

theorem cntLow1 (P : ℕ → Prop) (x v0 : ℕ) (h : ∀ u, u < x → u ≠ v0 → P u) :
    x ≤ cnt P x + 1 := by
  have c := cntCompl P x
  have s := cntSub (fun u => ¬ P u) (fun u => u = v0) x (fun u hu hn => by
    by_contra hc
    exact hn (h u hu hc))
  have e0 := (cntEq1 v0 x).1
  omega

theorem cntPos (Q : ℕ → Prop) (u0 x : ℕ) (h0 : u0 < x) (hQ : Q u0) : 1 ≤ cnt Q x := by
  obtain ⟨d, rfl⟩ : ∃ d, x = u0 + 1 + d := ⟨x - (u0 + 1), by omega⟩
  have a := cnt_mono Q (u0 + 1) d
  rw [cnt_succ_t Q u0 hQ] at a
  omega

theorem cntPos2 (Q : ℕ → Prop) (u0 u1 x : ℕ) (h01 : u0 < u1) (h1 : u1 < x) (hQ0 : Q u0)
    (hQ1 : Q u1) : 2 ≤ cnt Q x := by
  obtain ⟨d1, rfl⟩ : ∃ d1, u1 = u0 + 1 + d1 := ⟨u1 - (u0 + 1), by omega⟩
  obtain ⟨d2, rfl⟩ : ∃ d2, x = u0 + 1 + d1 + 1 + d2 := ⟨x - (u0 + 1 + d1 + 1), by omega⟩
  have a := cnt_mono Q (u0 + 1) d1
  rw [cnt_succ_t Q u0 hQ0] at a
  have b := cnt_mono Q (u0 + 1 + d1 + 1) d2
  rw [cnt_succ_t Q (u0 + 1 + d1) hQ1] at b
  omega

theorem cntMiss1 (P : ℕ → Prop) (u0 x : ℕ) (h0 : u0 < x) (hP : ¬ P u0) : cnt P x + 1 ≤ x := by
  have c := cntCompl P x
  have p := cntPos (fun u => ¬ P u) u0 x h0 hP
  omega

theorem cntMiss2 (P : ℕ → Prop) (u0 u1 x : ℕ) (h01 : u0 < u1) (h1 : u1 < x) (hP0 : ¬ P u0)
    (hP1 : ¬ P u1) : cnt P x + 2 ≤ x := by
  have c := cntCompl P x
  have p := cntPos2 (fun u => ¬ P u) u0 u1 x h01 h1 hP0 hP1
  omega

theorem cntInj (P Q : ℕ → Prop) (x y : ℕ) (f : ℕ → ℕ)
    (hf : ∀ u, u < x → P u → f u < y ∧ Q (f u))
    (hinj : ∀ u, u < x → ∀ u', u' < x → P u → P u' → f u = f u' → u = u') :
    cnt P x ≤ cnt Q y := by
  classical
  rw [cnt_card, cnt_card]
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
    have h := hf u (Finset.mem_range.1 hu'.1) hu'.2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h.1, h.2⟩)
  · intro u hu u' hu' he
    have h1 := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
    have h2 := Finset.mem_filter.1 (Finset.mem_coe.1 hu')
    exact hinj u (Finset.mem_range.1 h1.1) u' (Finset.mem_range.1 h2.1) h1.2 h2.2 he

theorem pairCnt (Pd : ℕ → Prop) (pi : ℕ → ℕ) (a b : ℕ)
    (h : ∀ i, Pd i → Pd (pi i) ∧ pi (pi i) = i ∧ (pi i + i) % 2 = 1 ∧ pi i < a + b)
    (hab : a = b ∨ a = b + 1) :
    cnt (fun v => Pd (2 * v)) a = cnt (fun u => Pd (2 * u + 1)) b := by
  apply Nat.le_antisymm
  · apply cntInj _ _ a b (fun v => pi (2 * v) / 2)
    · intro v hv hP
      obtain ⟨q1, q2, q3, q4⟩ := h (2 * v) hP
      have e : 2 * (pi (2 * v) / 2) + 1 = pi (2 * v) := by omega
      refine ⟨by omega, ?_⟩
      show Pd (2 * (pi (2 * v) / 2) + 1)
      rw [e]
      exact q1
    · intro v hv v' hv' hP hP' he
      obtain ⟨q1, q2, q3, q4⟩ := h (2 * v) hP
      obtain ⟨r1, r2, r3, r4⟩ := h (2 * v') hP'
      have he' : pi (2 * v) / 2 = pi (2 * v') / 2 := he
      have e : pi (2 * v) = pi (2 * v') := by omega
      have e2 := congrArg pi e
      rw [q2, r2] at e2
      omega
  · apply cntInj _ _ b a (fun u => pi (2 * u + 1) / 2)
    · intro u hu hP
      obtain ⟨q1, q2, q3, q4⟩ := h (2 * u + 1) hP
      have e : 2 * (pi (2 * u + 1) / 2) = pi (2 * u + 1) := by omega
      refine ⟨by omega, ?_⟩
      show Pd (2 * (pi (2 * u + 1) / 2))
      rw [e]
      exact q1
    · intro u hu u' hu' hP hP' he
      obtain ⟨q1, q2, q3, q4⟩ := h (2 * u + 1) hP
      obtain ⟨r1, r2, r3, r4⟩ := h (2 * u' + 1) hP'
      have he' : pi (2 * u + 1) / 2 = pi (2 * u' + 1) / 2 := he
      have e : pi (2 * u + 1) = pi (2 * u' + 1) := by omega
      have e2 := congrArg pi e
      rw [q2, r2] at e2
      omega

theorem endComb (Pd : ℕ → Prop) (pi : ℕ → ℕ) (lo hi c : ℕ)
    (hdom : ∀ i, Pd i ↔ (lo ≤ i ∧ i ≤ hi ∧ i ≠ c))
    (h1 : ∀ i, Pd i → Pd (pi i) ∧ pi (pi i) = i ∧ (pi i + i) % 2 = 1 ∧ pi i ≠ i + 1 ∧
      pi i + 1 ≠ i)
    (h2 : ∀ i, Pd i → Pd (i + 1) → pi (i + 1) = pi i + 1 ∨ pi (i + 1) + 1 = pi i)
    (hcase : ((c < lo ∨ hi < c) ∧ lo ≤ hi) ∨ ((c = lo ∨ c = hi) ∧ lo + 1 ≤ hi) ∨
      (lo < c ∧ c < hi ∧ (lo + hi) % 2 = 0 ∧ lo + hi ≠ 2 * c)) : False := by
  rcases hcase with ⟨hc, hl⟩ | ⟨hc, hl⟩ | ⟨hc1, hc2, hpar, hne⟩
  · apply endOne lo hi pi hl
    · intro i a b
      have hP := (hdom i).2 ⟨a, b, by omega⟩
      obtain ⟨q1, q2, q3, q4, q5⟩ := h1 i hP
      have q6 := (hdom (pi i)).1 q1
      exact ⟨q6.1, q6.2.1, q3, q4, q5⟩
    · intro i a b
      exact h2 i ((hdom i).2 ⟨a, by omega, by omega⟩) ((hdom (i + 1)).2 ⟨by omega, b, by omega⟩)
  · rcases hc with hc | hc
    · apply endOne (lo + 1) hi pi hl
      · intro i a b
        have hP := (hdom i).2 ⟨by omega, b, by omega⟩
        obtain ⟨q1, q2, q3, q4, q5⟩ := h1 i hP
        have q6 := (hdom (pi i)).1 q1
        exact ⟨by omega, q6.2.1, q3, q4, q5⟩
      · intro i a b
        exact h2 i ((hdom i).2 ⟨by omega, by omega, by omega⟩)
          ((hdom (i + 1)).2 ⟨by omega, b, by omega⟩)
    · apply endOne lo (hi - 1) pi (by omega)
      · intro i a b
        have hP := (hdom i).2 ⟨a, by omega, by omega⟩
        obtain ⟨q1, q2, q3, q4, q5⟩ := h1 i hP
        have q6 := (hdom (pi i)).1 q1
        exact ⟨q6.1, by omega, q3, q4, q5⟩
      · intro i a b
        exact h2 i ((hdom i).2 ⟨a, by omega, by omega⟩)
          ((hdom (i + 1)).2 ⟨by omega, by omega, by omega⟩)
  · refine endTwo lo hi c pi hc1 hc2 ?_ ?_ hpar hne
    · intro i a b d
      have hP := (hdom i).2 ⟨a, b, d⟩
      obtain ⟨q1, q2, q3, q4, q5⟩ := h1 i hP
      have q6 := (hdom (pi i)).1 q1
      exact ⟨q6.1, q6.2.1, q6.2.2, q2, q3, q4, q5⟩
    · intro i a b d e
      exact h2 i ((hdom i).2 ⟨a, by omega, d⟩) ((hdom (i + 1)).2 ⟨by omega, b, e⟩)

theorem pairsOf (T : ℕ → Prop) (L t : ℕ) (hc : ∀ i, 1 ≤ i → i + 2 < L → T i ∨ T (i + 1))
    (ht : 2 * t + 1 < L) :
    t ≤ cnt (fun u => T (2 * u + 1)) t + cnt (fun u => T (2 * u + 2)) t ∧
    (cnt (fun u => T (2 * u + 1)) t + cnt (fun u => T (2 * u + 2)) t = t →
      ∃ r, r ≤ t ∧ cnt (fun u => T (2 * u + 2)) t = r ∧ cnt (fun u => T (2 * u + 1)) t + r = t ∧
        (∀ u, u < t → (T (2 * u + 2) ↔ u < r)) ∧ (∀ u, u < t → (T (2 * u + 1) ↔ r ≤ u))) :=
  pairsLemma T t (fun u hu => hc (2 * u + 1) (by omega) (by omega))
    (fun u h1 hu => hc (2 * u) (by omega) (by omega))

theorem evShift (T : ℕ → Prop) : ∀ x,
    cnt (fun u => T (2 * u + 2)) x ≤ cnt (fun v => T (2 * v)) (x + 1) ∧
    (T 0 → cnt (fun u => T (2 * u + 2)) x + 1 ≤ cnt (fun v => T (2 * v)) (x + 1)) := by
  intro x
  induction x with
  | zero =>
    constructor
    · exact Nat.zero_le _
    · intro h
      rw [cnt_succ_t (fun v => T (2 * v)) 0 h]
      exact le_refl _
  | succ x ih =>
    have e : 2 * (x + 1) = 2 * x + 2 := by omega
    by_cases h : T (2 * x + 2)
    · have h' : T (2 * (x + 1)) := by
        rw [e]
        exact h
      rw [cnt_succ_t (fun u => T (2 * u + 2)) x h, cnt_succ_t (fun v => T (2 * v)) (x + 1) h']
      exact ⟨by omega, fun h0 => by have := ih.2 h0; omega⟩
    · have h' : ¬ T (2 * (x + 1)) := by
        rw [e]
        exact h
      rw [cnt_succ_f (fun u => T (2 * u + 2)) x h, cnt_succ_f (fun v => T (2 * v)) (x + 1) h']
      exact ih

theorem caseG (T : ℕ → Prop) (k : ℕ) (hk : 2 ≤ k) (M : ℕ)
    (hc : ∀ i, 1 ≤ i → i + 2 < 4 * k → T i ∨ T (i + 1))
    (hO : cnt (fun u => T (2 * u + 1)) (2 * k) ≤ M) (hE : cnt (fun v => T (2 * v)) (2 * k) ≤ M)
    (hM : M + 1 ≤ k) : False := by
  have e1 : 2 * k - 1 + 1 = 2 * k := by omega
  obtain ⟨p1, _⟩ := pairsOf T (4 * k) (2 * k - 1) hc (by omega)
  have so := cnt_step (fun u => T (2 * u + 1)) (2 * k - 1)
  have se := evShift T (2 * k - 1)
  rw [e1] at so se
  omega

theorem caseH (T : ℕ → Prop) (k : ℕ) (hk : 1 ≤ k) (M : ℕ)
    (hc : ∀ i, 1 ≤ i → i + 2 < 4 * k + 3 → T i ∨ T (i + 1))
    (hO : cnt (fun u => T (2 * u + 1)) (2 * k + 1) ≤ M)
    (hE : cnt (fun v => T (2 * v)) (2 * k + 2) ≤ M) (hM : M ≤ k) : False := by
  obtain ⟨p1, p2⟩ := pairsOf T (4 * k + 3) (2 * k) hc (by omega)
  have so := cnt_step (fun u => T (2 * u + 1)) (2 * k)
  have se := evShift T (2 * k)
  have sl := cnt_step (fun v => T (2 * v)) (2 * k + 1)
  have e0 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [e0] at sl
  have ht : ¬ T (2 * (2 * k) + 1) := by
    intro h
    have := cnt_succ_t (fun u => T (2 * u + 1)) (2 * k) h
    omega
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := p2 (by omega)
  have hcv := hc (4 * k) (by omega) (by omega)
  have e2 : 4 * k + 1 = 2 * (2 * k) + 1 := by omega
  have e3 : 4 * k = 2 * (2 * k - 1) + 2 := by omega
  rw [e2] at hcv
  rcases hcv with h | h
  · rw [e3] at h
    have := (r4 (2 * k - 1) (by omega)).1 h
    omega
  · exact ht h

theorem caseI (T : ℕ → Prop) (k : ℕ) (hk : 1 ≤ k) (M : ℕ)
    (hc : ∀ i, 1 ≤ i → i + 2 < 4 * k + 2 → T i ∨ T (i + 1))
    (hO : cnt (fun u => T (2 * u + 1)) (2 * k + 1) ≤ M)
    (hE : cnt (fun v => T (2 * v)) (2 * k + 1) ≤ M) (hM : M ≤ k) :
    cnt (fun u => T (2 * u + 1)) (2 * k + 1) = k ∧ cnt (fun v => T (2 * v)) (2 * k + 1) = k ∧
    ¬ T 0 ∧ T (2 * k) ∧ T (2 * k + 1) ∧ (∀ v, v ≤ 2 * k → T (2 * v) → v ≤ k) ∧
    (∀ u, u ≤ 2 * k → T (2 * u + 1) → k ≤ u) := by
  obtain ⟨p1, p2⟩ := pairsOf T (4 * k + 2) (2 * k) hc (by omega)
  have so := cnt_step (fun u => T (2 * u + 1)) (2 * k)
  have se := evShift T (2 * k)
  have ht : ¬ T (2 * (2 * k) + 1) := by
    intro h
    have := cnt_succ_t (fun u => T (2 * u + 1)) (2 * k) h
    omega
  have h0 : ¬ T 0 := by
    intro h
    have := se.2 h
    omega
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := p2 (by omega)
  have hr : r = k := by omega
  rw [hr] at r2 r3 r4 r5
  refine ⟨by omega, by omega, h0, ?_, ?_, ?_, ?_⟩
  · have h := (r4 (k - 1) (by omega)).2 (by omega)
    have e : 2 * (k - 1) + 2 = 2 * k := by omega
    rw [e] at h
    exact h
  · exact (r5 k (by omega)).2 (le_refl _)
  · intro v hv hT
    rcases Nat.eq_zero_or_pos v with h | h
    · omega
    · have e : 2 * v = 2 * (v - 1) + 2 := by omega
      rw [e] at hT
      have := (r4 (v - 1) (by omega)).1 hT
      omega
  · intro u hu hT
    by_cases h : u < 2 * k
    · exact (r5 u h).1 hT
    · have e : u = 2 * k := by omega
      rw [e] at hT
      exact absurd hT ht

theorem caseJ (T : ℕ → Prop) (k : ℕ) (hk : 2 ≤ k) (M : ℕ)
    (hc : ∀ i, 1 ≤ i → i + 2 < 4 * k + 1 → T i ∨ T (i + 1))
    (hO : cnt (fun u => T (2 * u + 1)) (2 * k) ≤ M)
    (hE : cnt (fun v => T (2 * v)) (2 * k + 1) ≤ M) (hM : M ≤ k) :
    cnt (fun u => T (2 * u + 1)) (2 * k) = k ∧ cnt (fun v => T (2 * v)) (2 * k + 1) = k ∧
    ¬ T 0 ∧ ¬ T (2 * (2 * k)) := by
  have e1 : 2 * k - 1 + 1 = 2 * k := by omega
  obtain ⟨p1, p2⟩ := pairsOf T (4 * k + 1) (2 * k - 1) hc (by omega)
  have so := cnt_step (fun u => T (2 * u + 1)) (2 * k - 1)
  have se := evShift T (2 * k - 1)
  have sl := cnt_step (fun v => T (2 * v)) (2 * k)
  rw [e1] at so se
  have key : 2 * k ≤ cnt (fun u => T (2 * u + 1)) (2 * k) +
      cnt (fun u => T (2 * u + 2)) (2 * k - 1) := by
    by_cases ht : T (2 * (2 * k - 1) + 1)
    · have h := cnt_succ_t (fun u => T (2 * u + 1)) (2 * k - 1) ht
      rw [e1] at h
      omega
    · have h := cnt_succ_f (fun u => T (2 * u + 1)) (2 * k - 1) ht
      rw [e1] at h
      by_contra hcon
      obtain ⟨r, r1, r2, r3, r4, r5⟩ := p2 (by omega)
      have hcv := hc (4 * k - 2) (by omega) (by omega)
      have e2 : 4 * k - 2 + 1 = 2 * (2 * k - 1) + 1 := by omega
      have e3 : 4 * k - 2 = 2 * (2 * k - 2) + 2 := by omega
      rw [e2] at hcv
      rcases hcv with h' | h'
      · rw [e3] at h'
        have := (r4 (2 * k - 2) (by omega)).1 h'
        omega
      · exact ht h'
  have h0 : ¬ T 0 := by
    intro h
    have := se.2 h
    omega
  have hl : ¬ T (2 * (2 * k)) := by
    intro h
    have := cnt_succ_t (fun v => T (2 * v)) (2 * k) h
    omega
  exact ⟨by omega, by omega, h0, hl⟩

theorem nsEq {N : ℕ} {D : BDag} {out a b : ℕ}
    (h : ∀ p, Dm N D out a p ↔ Dm N D out b p) (ha : NS N D out a) : NS N D out b := by
  obtain ⟨p1, p2, hne, h1, h2⟩ := ha
  exact ⟨p1, p2, hne, (h p1).1 h1, (h p2).1 h2⟩

def EqV (n N : ℕ) (D : BDag) (out i j : ℕ) : Prop :=
  ∀ p, Dm N D out (W n i) p ↔ Dm N D out (W n j) p

def Pd (n N : ℕ) (D : BDag) (out i : ℕ) : Prop :=
  i < N ∧ ∃ j, j < N ∧ j % 2 ≠ i % 2 ∧ EqV n N D out i j

theorem pairFn {n m : ℕ} {D : BDag} {out : ℕ} (F : PFrame n m D out) (hm : m = n ∨ m = n + 1)
    (hL : 6 ≤ n + m) : ∃ pi : ℕ → ℕ, ∀ i, Pd n (n + m) D out i →
      (Pd n (n + m) D out (pi i) ∧ pi (pi i) = i ∧ (pi i + i) % 2 = 1 ∧ pi i ≠ i + 1 ∧
        pi i + 1 ≠ i ∧ pi i < n + m) ∧
      (Pd n (n + m) D out (i + 1) → pi (i + 1) = pi i + 1 ∨ pi (i + 1) + 1 = pi i) := by
  classical
  have hch : ∀ i, ∃ j, Pd n (n + m) D out i →
      (j < n + m ∧ j % 2 ≠ i % 2 ∧ EqV n (n + m) D out i j) := by
    intro i
    by_cases h : Pd n (n + m) D out i
    · obtain ⟨j, hj⟩ := h.2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose pi hpi using hch
  refine ⟨pi, fun i hP => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hpi i hP
  have hP' : Pd n (n + m) D out (pi i) := ⟨a1, i, hP.1, fun e => a2 e.symm, fun p => (a3 p).symm⟩
  obtain ⟨b1, b2, b3⟩ := hpi (pi i) hP'
  have inv : pi (pi i) = i := vSame F hm hL (pi (pi i)) i b1 hP.1 (by omega)
    (fun p => (b3 p).symm.trans (a3 p).symm)
  have hn := vNon F hm i (pi i) hP.1 a1 (fun e => a2 e.symm) a3
  refine ⟨⟨hP', inv, by omega, fun e => hn (Or.inl e), fun e => hn (Or.inr e), a1⟩, ?_⟩
  intro hP1
  obtain ⟨c1, c2, c3⟩ := hpi (i + 1) hP1
  exact vAut F hm i (pi i) (i + 1) (pi (i + 1)) hP.1 a1 hP1.1 c1 (by omega) (by omega) a3 c3
    (Or.inl rfl)

theorem lbG {n m : ℕ} (k : ℕ) (hn : n = 2 * k) (hm' : m = 2 * k) (hk : 2 ≤ k) (D : BDag)
    (out : ℕ) (hM : IsMin (pth n m) D out) (hlen : D.length + 2 ≤ 5 * k) : False := by
  subst hn
  subst hm'
  have hm : 2 * k = 2 * k ∨ 2 * k = 2 * k + 1 := Or.inl rfl
  have hL : 6 ≤ 2 * k + 2 * k := by omega
  have F := pathFrame hm hL D out hM
  obtain ⟨cO, cE⟩ := vCount F hm hL
  have hB := fanBound F.1.1 F.1.2.1 F.2.2
  exact caseG (fun i => NS (2 * k + 2 * k) D out (W (2 * k) i)) k hk _
    (fun i a b => vCover F hm i a (by omega)) cO cE (by omega)

theorem lbH {n m : ℕ} (k : ℕ) (hn : n = 2 * k + 1) (hm' : m = 2 * k + 2) (hk : 1 ≤ k) (D : BDag)
    (out : ℕ) (hM : IsMin (pth n m) D out) (hlen : D.length ≤ 5 * k + 2) : False := by
  subst hn
  subst hm'
  have hm : 2 * k + 2 = 2 * k + 1 ∨ 2 * k + 2 = 2 * k + 1 + 1 := Or.inr rfl
  have hL : 6 ≤ 2 * k + 1 + (2 * k + 2) := by omega
  have F := pathFrame hm hL D out hM
  obtain ⟨cO, cE⟩ := vCount F hm hL
  have hB := fanBound F.1.1 F.1.2.1 F.2.2
  exact caseH (fun i => NS (2 * k + 1 + (2 * k + 2)) D out (W (2 * k + 1) i)) k hk _
    (fun i a b => vCover F hm i a (by omega)) cO cE (by omega)

theorem lbI {n m : ℕ} (k : ℕ) (hn : n = 2 * k + 1) (hm' : m = 2 * k + 1) (hk : 1 ≤ k) (D : BDag)
    (out : ℕ) (hM : IsMin (pth n m) D out) (hlen : D.length ≤ 5 * k + 1) : False := by
  subst hn
  subst hm'
  have hm : 2 * k + 1 = 2 * k + 1 ∨ 2 * k + 1 = 2 * k + 1 + 1 := Or.inl rfl
  have hL : 6 ≤ 2 * k + 1 + (2 * k + 1) := by omega
  have F := pathFrame hm hL D out hM
  obtain ⟨cO, cE⟩ := vCount F hm hL
  have hB := fanBound F.1.1 F.1.2.1 F.2.2
  obtain ⟨jO, jE, j0, tA, tB, tE, tO⟩ :=
    caseI (fun i => NS (2 * k + 1 + (2 * k + 1)) D out (W (2 * k + 1) i)) k hk _
      (fun i a b => vCover F hm i a (by omega)) cO cE (by omega)
  obtain ⟨hle2, hpair⟩ := vTight F hm hL k (by omega) (le_of_eq jO.symm) (le_of_eq jE.symm) j0
    (fun h => absurd h (by omega))
  obtain ⟨b, b1, b2, b3⟩ := hpair (2 * k) (by omega) tA
  obtain ⟨a', a1, a2, a3⟩ := hpair (2 * k + 1) (by omega) tB
  have nsb := nsEq b3 tA
  have nsa := nsEq a3 tB
  have eb : b = 2 * (b / 2) + 1 := by omega
  have ea : a' = 2 * (a' / 2) := by omega
  rw [eb] at nsb
  rw [ea] at nsa
  have hb := tO (b / 2) (by omega) nsb
  have ha := tE (a' / 2) (by omega) nsa
  have hadj := vAut F hm (2 * k) b (2 * k + 1) a' (by omega) b1 (by omega) a1 (by omega) (by omega)
    b3 a3 (Or.inl rfl)
  apply vNon F hm (2 * k) b (by omega) b1 (by omega) b3
  omega

theorem lbJ {n m : ℕ} (k : ℕ) (hn : n = 2 * k) (hm' : m = 2 * k + 1) (hk : 2 ≤ k) (D : BDag)
    (out : ℕ) (hM : IsMin (pth n m) D out) (hlen : D.length ≤ 5 * k) : False := by
  subst hn
  subst hm'
  have hm : 2 * k + 1 = 2 * k ∨ 2 * k + 1 = 2 * k + 1 := Or.inr rfl
  have hL : 6 ≤ 2 * k + (2 * k + 1) := by omega
  have F := pathFrame hm hL D out hM
  obtain ⟨cO, cE⟩ := vCount F hm hL
  have hB := fanBound F.1.1 F.1.2.1 F.2.2
  obtain ⟨jO, jE, j0, jl⟩ :=
    caseJ (fun i => NS (2 * k + (2 * k + 1)) D out (W (2 * k) i)) k hk _
      (fun i a b => vCover F hm i a (by omega)) cO cE (by omega)
  obtain ⟨hle2, hpair⟩ := vTight F hm hL k (by omega) (le_of_eq jO.symm) (le_of_eq jE.symm) j0
    (fun _ => jl)
  obtain ⟨pi, hpi⟩ := pairFn F hm hL
  have hin : ∀ i, i % 2 = 0 → 2 ≤ i → i + 2 < 4 * k + 1 →
      Pd (2 * k) (2 * k + (2 * k + 1)) D out i := by
    intro i hev h2 h3
    by_cases hT : NS (2 * k + (2 * k + 1)) D out (W (2 * k) i)
    · obtain ⟨j, j1, j2, j3⟩ := hpair i (by omega) hT
      exact ⟨by omega, j, j1, j2, j3⟩
    · have hcv := vCover F hm (i - 1) (by omega) (by omega)
      have e : i - 1 + 1 = i := by omega
      rw [e] at hcv
      rcases hcv with h | h
      · rcases vLocal F rfl hL hle2 hpair j0 jl i (by omega) hev hT (i - 1) (by omega)
          (Or.inr e) h with ⟨j, j1, j2, j3⟩ | h' | h'
        · exact ⟨by omega, j, j1, by omega, j3⟩
        · omega
        · omega
      · exact absurd h hT
  have hprops : ∀ i, Pd (2 * k) (2 * k + (2 * k + 1)) D out i →
      Pd (2 * k) (2 * k + (2 * k + 1)) D out (pi i) ∧ pi (pi i) = i ∧ (pi i + i) % 2 = 1 ∧
        pi i ≠ i + 1 ∧ pi i + 1 ≠ i :=
    fun i h => ⟨(hpi i h).1.1, (hpi i h).1.2.1, (hpi i h).1.2.2.1, (hpi i h).1.2.2.2.1,
      (hpi i h).1.2.2.2.2.1⟩
  have hstep : ∀ i, Pd (2 * k) (2 * k + (2 * k + 1)) D out i →
      Pd (2 * k) (2 * k + (2 * k + 1)) D out (i + 1) →
      pi (i + 1) = pi i + 1 ∨ pi (i + 1) + 1 = pi i := fun i h h' => (hpi i h).2 h'
  have hcnt := pairCnt (Pd (2 * k) (2 * k + (2 * k + 1)) D out) pi (2 * k + 1) (2 * k)
    (fun i h => ⟨(hpi i h).1.1, (hpi i h).1.2.1, (hpi i h).1.2.2.1, by
      have := (hpi i h).1.2.2.2.2.2
      omega⟩) (Or.inr rfl)
  have hE : ∀ v, 1 ≤ v → v < 2 * k → Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * v) :=
    fun v a b => hin (2 * v) (by omega) (by omega) (by omega)
  have hlt : ∀ i, Pd (2 * k) (2 * k + (2 * k + 1)) D out i → i < 4 * k + 1 := fun i h => by
    have := h.1
    omega
  have hle := cnt_le (fun u => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * u + 1)) (2 * k)
  by_cases q0 : Pd (2 * k) (2 * k + (2 * k + 1)) D out 0
  · by_cases ql : Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * (2 * k))
    · have hall := cntAll (fun v => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * v)) (2 * k + 1)
        (fun v hv => by
          rcases Nat.eq_zero_or_pos v with h | h
          · rw [h]
            exact q0
          · by_cases h' : v < 2 * k
            · exact hE v h h'
            · have e : v = 2 * k := by omega
              rw [e]
              exact ql)
      omega
    · have lowE := cntLow1 (fun v => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * v)) (2 * k + 1)
        (2 * k) (fun v hv hne => by
          rcases Nat.eq_zero_or_pos v with h | h
          · rw [h]
            exact q0
          · exact hE v h (by omega))
      have allO : ∀ u, u < 2 * k → Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * u + 1) := by
        intro u hu
        by_contra hn
        have := cntMiss1 (fun u => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * u + 1)) u (2 * k)
          hu hn
        omega
      refine endComb (Pd (2 * k) (2 * k + (2 * k + 1)) D out) pi 0 (4 * k - 1) (4 * k) ?_ hprops
        hstep (Or.inl ⟨Or.inr (by omega), by omega⟩)
      intro i
      constructor
      · intro h
        have h4 := hlt i h
        have hne : i ≠ 4 * k := by
          intro e
          have e' : i = 2 * (2 * k) := by omega
          rw [e'] at h
          exact ql h
        exact ⟨Nat.zero_le _, by omega, hne⟩
      · rintro ⟨_, h2, h3⟩
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · rcases Nat.eq_zero_or_pos i with h' | h'
          · rw [h']
            exact q0
          · exact hin i h (by omega) (by omega)
        · have e : i = 2 * (i / 2) + 1 := by omega
          rw [e]
          exact allO (i / 2) (by omega)
  · by_cases ql : Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * (2 * k))
    · have lowE := cntLow1 (fun v => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * v)) (2 * k + 1)
        0 (fun v hv hne => by
          by_cases h' : v < 2 * k
          · exact hE v (by omega) h'
          · have e : v = 2 * k := by omega
            rw [e]
            exact ql)
      have allO : ∀ u, u < 2 * k → Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * u + 1) := by
        intro u hu
        by_contra hn
        have := cntMiss1 (fun u => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * u + 1)) u (2 * k)
          hu hn
        omega
      refine endComb (Pd (2 * k) (2 * k + (2 * k + 1)) D out) pi 1 (4 * k) 0 ?_ hprops
        hstep (Or.inl ⟨Or.inl (by omega), by omega⟩)
      intro i
      constructor
      · intro h
        have h4 := hlt i h
        have hne : i ≠ 0 := by
          intro e
          rw [e] at h
          exact q0 h
        exact ⟨by omega, by omega, hne⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · by_cases h' : i = 4 * k
          · have e' : i = 2 * (2 * k) := by omega
            rw [e']
            exact ql
          · exact hin i h (by omega) (by omega)
        · have e : i = 2 * (i / 2) + 1 := by omega
          rw [e]
          exact allO (i / 2) (by omega)
    · have m2 := cntMiss2 (fun v => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * v)) 0 (2 * k)
        (2 * k + 1) (by omega) (by omega) q0 ql
      have l2 := cntLow2 (fun v => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * v)) (2 * k + 1) 0
        (2 * k) (fun v hv h0 h1 => hE v (by omega) (by omega))
      have hex : ∃ c, c < 2 * k ∧ ¬ Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * c + 1) := by
        by_contra hn
        have hall := cntAll (fun u => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * u + 1)) (2 * k)
          (fun u hu => by
            by_contra h'
            exact hn ⟨u, hu, h'⟩)
        omega
      obtain ⟨c, c1, c2⟩ := hex
      have huniq : ∀ u, u < 2 * k → u ≠ c →
          Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * u + 1) := by
        intro u hu hne
        by_contra hn
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have := cntMiss2 (fun u => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * u + 1)) u c
            (2 * k) h c1 hn c2
          omega
        · have := cntMiss2 (fun u => Pd (2 * k) (2 * k + (2 * k + 1)) D out (2 * u + 1)) c u
            (2 * k) h hu c2 hn
          omega
      refine endComb (Pd (2 * k) (2 * k + (2 * k + 1)) D out) pi 1 (4 * k - 1) (2 * c + 1) ?_
        hprops hstep (by omega)
      intro i
      constructor
      · intro h
        have h4 := hlt i h
        have hne0 : i ≠ 0 := by
          intro e
          rw [e] at h
          exact q0 h
        have hne4 : i ≠ 4 * k := by
          intro e
          have e' : i = 2 * (2 * k) := by omega
          rw [e'] at h
          exact ql h
        have hnec : i ≠ 2 * c + 1 := by
          intro e
          rw [e] at h
          exact c2 h
        exact ⟨by omega, by omega, hnec⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · exact hin i h (by omega) (by omega)
        · have e : i = 2 * (i / 2) + 1 := by omega
          rw [e]
          exact huniq (i / 2) (by omega) (by omega)

theorem minDagR {n m : ℕ} (A : Fin n → Fin m → Bool) (u1 : Fin n) (v1 : Fin m)
    (h1 : A u1 v1 = true) (u0 : Fin n) (v0 : Fin m) (h0 : A u0 v0 = false)
    (s : ℕ) (h : RepSizeAtMost A s) :
    ∃ D out, IsMin A D out ∧ D.length ≤ s := by
  classical
  obtain ⟨C, hmono, hsz, hrepC⟩ := h
  obtain ⟨D, r, hWF, hDle, hrok, hev⟩ := compile_monotone2 (n + m) C hmono
  have hval : ∀ u v, evalRef (evalBDag D (oneEach u v)) r = A u v := by
    intro u v
    rw [hev _ (one_len u v)]
    exact hrepC u v
  cases hr' : r with
  | cFalse =>
    exfalso
    have := hval u1 v1
    rw [hr', h1] at this
    simp [evalRef] at this
  | cTrue =>
    exfalso
    have := hval u0 v0
    rw [hr', h0] at this
    simp [evalRef] at this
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

theorem pathFloor (L s : ℕ) (hL : 6 ≤ L)
    (h : RepSizeAtMost (pth (L / 2) ((L + 1) / 2)) s) : L - 1 + (L + 3) / 4 ≤ s := by
  obtain ⟨D, out, hM, hlen⟩ := minDagR (pth (L / 2) ((L + 1) / 2)) ⟨0, by omega⟩ ⟨0, by omega⟩
    (decide_eq_true (Or.inl rfl)) ⟨0, by omega⟩ ⟨2, by omega⟩
    (decide_eq_false (by show ¬ (2 = 0 ∨ 2 = 0 + 1); omega)) s h
  by_contra hlt
  have h4 : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · exact lbG (L / 4) (by omega) (by omega) (by omega) D out hM (by omega)
  · exact lbJ (L / 4) (by omega) (by omega) (by omega) D out hM (by omega)
  · exact lbI (L / 4) (by omega) (by omega) (by omega) D out hM (by omega)
  · exact lbH (L / 4) (by omega) (by omega) (by omega) D out hM (by omega)

theorem repMono {n m s t : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) (hst : s ≤ t) :
    RepSizeAtMost A t := by
  obtain ⟨C, h1, h2, h3⟩ := h
  exact ⟨C, h1, by omega, h3⟩

def vx (n i : ℕ) : List Bool → Bool := fun x => x.getD (W n i) false

def ZP (a d i P Q : ℕ) : Prop := (a + i = P ∨ a + i = Q) ∨ (a + i + d = P ∨ a + i + d = Q)

def Zf (n a d i : ℕ) : List Bool → Bool := fun x => vx n (a + i) x || vx n (a + i + d) x

def starF (n a h t : ℕ) : List Bool → Bool :=
  fun x => Zf n a (2 * h + 1) (2 * t + 1) x &&
    (Zf n a (2 * h + 1) (2 * t) x || Zf n a (2 * h + 1) (2 * t + 2) x)

def lastF (n a h pd : ℕ) : List Bool → Bool :=
  fun x => Zf n a (2 * h + 1) (2 * h + 1) x &&
    (Zf n a (2 * h + 1) (2 * h) x || (decide (pd = 1) && vx n (a + 2 * (2 * h + 1) + 1) x))

def frontF (n a : ℕ) : List Bool → Bool :=
  fun x => vx n (a - 1) x && ((decide (a = 2) && vx n 0 x) || vx n a x)

def Tm (n a h pd t : ℕ) : List Bool → Bool :=
  if t < h then starF n a h t else if t = h then lastF n a h pd else frontF n a

theorem vxIff {n m : ℕ} (hm : m = n ∨ m = n + 1) (u : Fin n) (v : Fin m) (i : ℕ) (hi : i < n + m) :
    vx n i (oneEach u v) = true ↔ (i = 2 * u.val + 1 ∨ i = 2 * v.val) := by
  have hu := u.isLt
  have hv := v.isLt
  unfold vx
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · rw [W_even n i h0, yval u v (i / 2) (by omega), decide_eq_true_eq]
    constructor <;> intro h' <;> omega
  · rw [W_odd n i h1, xval u v (i / 2) (by omega), decide_eq_true_eq]
    constructor <;> intro h' <;> omega

theorem pathHas (n m a h pd fr : ℕ) (hm : m = n ∨ m = n + 1)
    (hLen : n + m = a + 2 * (2 * h + 1) + pd + 1) (hpd : pd ≤ 1)
    (hfr : (a = 0 ∧ fr = 0) ∨ (a = 1 ∧ fr = 1) ∨ (a = 2 ∧ fr = 1)) :
    ∃ gs : List Gate, gs.length = 5 * h + 3 + pd + a + fr ∧
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      Has (n + m) gs (fun x => (List.range (h + fr + 1)).any (fun t => Tm n a h pd t x)) := by
  have hin : ∀ i, i < n + m → ∀ gs : List Gate, Has (n + m) gs (vx n i) :=
    fun i hi gs => has_in (n + m) (W n i) gs (Wlt hm i hi)
  obtain ⟨g1, l1, m1, h1⟩ := fam (L := n + m) GateOp.or (fun a b => a || b) orOp []
    (fun i => vx n (a + i)) (fun i => vx n (a + i + (2 * h + 1))) (2 * h + 2)
    (fun i hi => hin _ (by omega) _) (fun i hi => hin _ (by omega) _)
  rw [List.nil_append] at h1
  have z1 : ∀ i, i < 2 * h + 2 → Has (n + m) g1 (Zf n a (2 * h + 1) i) := h1
  obtain ⟨g2, l2, m2, h2⟩ := fam (L := n + m) GateOp.or (fun a b => a || b) orOp g1
    (fun t => Zf n a (2 * h + 1) (2 * t)) (fun t => Zf n a (2 * h + 1) (2 * t + 2)) h
    (fun t ht => z1 _ (by omega)) (fun t ht => z1 _ (by omega))
  obtain ⟨g3, l3, m3, h3⟩ := fam (L := n + m) GateOp.and (fun a b => a && b) andOp (g1 ++ g2)
    (fun t => Zf n a (2 * h + 1) (2 * t + 1))
    (fun t x => Zf n a (2 * h + 1) (2 * t) x || Zf n a (2 * h + 1) (2 * t + 2) x) h
    (fun t ht => has_ext g2 (z1 _ (by omega))) (fun t ht => h2 t ht)
  have s3 : ∀ t, t < h → Has (n + m) (g1 ++ g2 ++ g3) (starF n a h t) := h3
  have zd : Has (n + m) (g1 ++ g2 ++ g3) (Zf n a (2 * h + 1) (2 * h + 1)) := by
    have h' := has_ext (g2 ++ g3) (z1 (2 * h + 1) (by omega))
    rw [← List.append_assoc] at h'
    exact h'
  have zd1 : Has (n + m) (g1 ++ g2 ++ g3) (Zf n a (2 * h + 1) (2 * h)) := by
    have h' := has_ext (g2 ++ g3) (z1 (2 * h) (by omega))
    rw [← List.append_assoc] at h'
    exact h'
  have hlast : ∃ g4 : List Gate, g4.length = 1 + pd ∧
      (∀ g ∈ g4, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      Has (n + m) (g1 ++ g2 ++ g3 ++ g4) (lastF n a h pd) := by
    rcases Nat.eq_zero_or_pos pd with hp | hp
    · obtain ⟨g, go, gl, gh⟩ := has_gate GateOp.and (fun a b => a && b) andOp zd zd1
      refine ⟨[g], by simp [hp], ?_, ?_⟩
      · intro g' hg'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        subst hg'
        exact ⟨Or.inl go, gl⟩
      · have e : lastF n a h pd = (fun x => Zf n a (2 * h + 1) (2 * h + 1) x &&
            Zf n a (2 * h + 1) (2 * h) x) := by
          funext x
          unfold lastF
          simp [hp]
        rw [e]
        exact gh
    · have hp1 : pd = 1 := by omega
      obtain ⟨g, go, gl, gh⟩ := has_gate GateOp.or (fun a b => a || b) orOp zd1
        (hin (a + 2 * (2 * h + 1) + 1) (by omega) _)
      obtain ⟨g', go', gl', gh'⟩ := has_gate GateOp.and (fun a b => a && b) andOp
        (has_ext [g] zd) gh
      refine ⟨[g, g'], by simp [hp1], ?_, ?_⟩
      · intro g'' hg''
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg''
        rcases hg'' with e | e
        · subst e
          exact ⟨Or.inr go, gl⟩
        · subst e
          exact ⟨Or.inl go', gl'⟩
      · have e : lastF n a h pd = (fun x => Zf n a (2 * h + 1) (2 * h + 1) x &&
            (Zf n a (2 * h + 1) (2 * h) x || vx n (a + 2 * (2 * h + 1) + 1) x)) := by
          funext x
          unfold lastF
          simp [hp1]
        rw [e]
        have e2 : g1 ++ g2 ++ g3 ++ [g, g'] = g1 ++ g2 ++ g3 ++ [g] ++ [g'] := by simp
        rw [e2]
        exact gh'
  obtain ⟨g4, l4, m4, h4⟩ := hlast
  have hfront : ∃ g5 : List Gate, g5.length = a ∧
      (∀ g ∈ g5, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
      (fr = 1 → Has (n + m) (g1 ++ g2 ++ g3 ++ g4 ++ g5) (frontF n a)) := by
    rcases hfr with ⟨ha, hf⟩ | ⟨ha, hf⟩ | ⟨ha, hf⟩
    · exact ⟨[], by simp [ha], by simp, fun h' => absurd h' (by omega)⟩
    · obtain ⟨g, go, gl, gh⟩ := has_gate GateOp.and (fun a b => a && b) andOp
        (hin 0 (by omega) (g1 ++ g2 ++ g3 ++ g4)) (hin 1 (by omega) _)
      refine ⟨[g], by simp [ha], ?_, fun _ => ?_⟩
      · intro g' hg'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
        subst hg'
        exact ⟨Or.inl go, gl⟩
      · have e : frontF n a = (fun x => vx n 0 x && vx n 1 x) := by
          funext x
          unfold frontF
          simp [ha]
        rw [e]
        exact gh
    · obtain ⟨g, go, gl, gh⟩ := has_gate GateOp.or (fun a b => a || b) orOp
        (hin 0 (by omega) (g1 ++ g2 ++ g3 ++ g4)) (hin 2 (by omega) _)
      obtain ⟨g', go', gl', gh'⟩ := has_gate GateOp.and (fun a b => a && b) andOp
        (hin 1 (by omega) _) gh
      refine ⟨[g, g'], by simp [ha], ?_, fun _ => ?_⟩
      · intro g'' hg''
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg''
        rcases hg'' with e | e
        · subst e
          exact ⟨Or.inr go, gl⟩
        · subst e
          exact ⟨Or.inl go', gl'⟩
      · have e : frontF n a = (fun x => vx n 1 x && (vx n 0 x || vx n 2 x)) := by
          funext x
          unfold frontF
          simp [ha]
        rw [e]
        have e2 : g1 ++ g2 ++ g3 ++ g4 ++ [g, g'] = g1 ++ g2 ++ g3 ++ g4 ++ [g] ++ [g'] := by simp
        rw [e2]
        exact gh'
  obtain ⟨g5, l5, m5, h5⟩ := hfront
  have hall : ∀ t, t < h + fr + 1 → Has (n + m) (g1 ++ g2 ++ g3 ++ g4 ++ g5) (Tm n a h pd t) := by
    intro t ht
    unfold Tm
    by_cases c1 : t < h
    · rw [ite_eq_left c1]
      have h' := has_ext (g4 ++ g5) (s3 t c1)
      rw [← List.append_assoc] at h'
      exact h'
    · rw [ite_eq_right c1]
      by_cases c2 : t = h
      · rw [ite_eq_left c2]
        exact has_ext g5 h4
      · rw [ite_eq_right c2]
        exact h5 (by omega)
  obtain ⟨g6, l6, m6, h6⟩ := orAll (L := n + m) (Tm n a h pd) (h + fr)
    (g1 ++ g2 ++ g3 ++ g4 ++ g5) hall
  refine ⟨g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6, ?_, ?_, h6⟩
  · simp only [List.length_append, l1, l2, l3, l4, l5, l6]
    omega
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · exact ⟨Or.inr (m1 g hg).1, (m1 g hg).2⟩
    · exact ⟨Or.inr (m2 g hg).1, (m2 g hg).2⟩
    · exact ⟨Or.inl (m3 g hg).1, (m3 g hg).2⟩
    · exact m4 g hg
    · exact m5 g hg
    · exact ⟨Or.inr (m6 g hg).1, (m6 g hg).2⟩

theorem pathSem (n m a h pd fr : ℕ) (hm : m = n ∨ m = n + 1)
    (hLen : n + m = a + 2 * (2 * h + 1) + pd + 1) (hh : 1 ≤ h) (hpd : pd ≤ 1)
    (hfr : (a = 0 ∧ fr = 0) ∨ (a = 1 ∧ fr = 1) ∨ (a = 2 ∧ fr = 1)) (u : Fin n) (v : Fin m) :
    (List.range (h + fr + 1)).any (fun t => Tm n a h pd t (oneEach u v)) = pth n m u v := by
  have hu := u.isLt
  have hv := v.isLt
  have vI := vxIff hm u v
  have zI : ∀ i, a + i + (2 * h + 1) < n + m → (Zf n a (2 * h + 1) i (oneEach u v) = true ↔
      ZP a (2 * h + 1) i (2 * u.val + 1) (2 * v.val)) := by
    intro i hi
    unfold Zf ZP
    rw [Bool.or_eq_true, vI (a + i) (by omega), vI (a + i + (2 * h + 1)) hi]
  have sI : ∀ t, t < h → (starF n a h t (oneEach u v) = true ↔
      (ZP a (2 * h + 1) (2 * t + 1) (2 * u.val + 1) (2 * v.val) ∧
        (ZP a (2 * h + 1) (2 * t) (2 * u.val + 1) (2 * v.val) ∨
          ZP a (2 * h + 1) (2 * t + 2) (2 * u.val + 1) (2 * v.val)))) := by
    intro t ht
    unfold starF
    rw [Bool.and_eq_true, Bool.or_eq_true, zI (2 * t + 1) (by omega), zI (2 * t) (by omega),
      zI (2 * t + 2) (by omega)]
  have lI : lastF n a h pd (oneEach u v) = true ↔
      (ZP a (2 * h + 1) (2 * h + 1) (2 * u.val + 1) (2 * v.val) ∧
        (ZP a (2 * h + 1) (2 * h) (2 * u.val + 1) (2 * v.val) ∨
          (pd = 1 ∧ (a + 2 * (2 * h + 1) + 1 = 2 * u.val + 1 ∨
            a + 2 * (2 * h + 1) + 1 = 2 * v.val)))) := by
    unfold lastF
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      zI (2 * h + 1) (by omega), zI (2 * h) (by omega)]
    by_cases hp : pd = 1
    · rw [vI _ (by omega)]
    · simp only [hp, false_and]
  have fI : 1 ≤ a → (frontF n a (oneEach u v) = true ↔
      ((a - 1 = 2 * u.val + 1 ∨ a - 1 = 2 * v.val) ∧
        ((a = 2 ∧ (0 = 2 * u.val + 1 ∨ 0 = 2 * v.val)) ∨ (a = 2 * u.val + 1 ∨ a = 2 * v.val)))) := by
    intro ha
    unfold frontF
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      vI (a - 1) (by omega), vI 0 (by omega), vI a (by omega)]
  rw [Bool.eq_iff_iff, List.any_eq_true]
  have hpth : pth n m u v = true ↔ (v.val = u.val ∨ v.val = u.val + 1) := decide_eq_true_iff
  rw [hpth]
  have lastW : ∀ lo : ℕ, ((lo = 2 * u.val + 1 ∧ lo + 1 = 2 * v.val) ∨
      (lo = 2 * v.val ∧ lo + 1 = 2 * u.val + 1)) →
      (lo = a + 2 * h ∨ lo = a + 2 * h + (2 * h + 1) ∨ (pd = 1 ∧ lo = a + 2 * (2 * h + 1))) →
      ∃ t, t ∈ List.range (h + fr + 1) ∧ Tm n a h pd t (oneEach u v) = true := by
    intro lo hlo hw
    refine ⟨h, List.mem_range.2 (by omega), ?_⟩
    unfold Tm
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    apply lI.2
    unfold ZP
    omega
  constructor
  · rintro ⟨t, ht, hT⟩
    rw [List.mem_range] at ht
    have hT' : Tm n a h pd t (oneEach u v) = true := hT
    unfold Tm at hT'
    by_cases c1 : t < h
    · rw [ite_eq_left c1] at hT'
      have h1 := (sI t c1).1 hT'
      unfold ZP at h1
      omega
    · rw [ite_eq_right c1] at hT'
      by_cases c2 : t = h
      · rw [ite_eq_left c2] at hT'
        have h1 := lI.1 hT'
        unfold ZP at h1
        omega
      · rw [ite_eq_right c2] at hT'
        have h1 := (fI (by omega)).1 hT'
        omega
  · intro hE
    obtain ⟨lo, hlo⟩ : ∃ lo, (lo = 2 * u.val + 1 ∧ lo + 1 = 2 * v.val) ∨
        (lo = 2 * v.val ∧ lo + 1 = 2 * u.val + 1) := by
      rcases hE with h' | h'
      · exact ⟨2 * v.val, Or.inr ⟨rfl, by omega⟩⟩
      · exact ⟨2 * u.val + 1, Or.inl ⟨rfl, by omega⟩⟩
    by_cases cA : lo < a
    · refine ⟨h + 1, List.mem_range.2 (by omega), ?_⟩
      show Tm n a h pd (h + 1) (oneEach u v) = true
      unfold Tm
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      apply (fI (by omega)).2
      omega
    · by_cases cB : a + 2 * (2 * h + 1) ≤ lo
      · exact lastW lo hlo (by omega)
      · by_cases cC : lo - a < 2 * h + 1
        · by_cases c4 : (lo - a) / 2 < h
          · refine ⟨(lo - a) / 2, List.mem_range.2 (by omega), ?_⟩
            show Tm n a h pd ((lo - a) / 2) (oneEach u v) = true
            unfold Tm
            rw [ite_eq_left c4]
            apply (sI _ c4).2
            unfold ZP
            omega
          · exact lastW lo hlo (by omega)
        · by_cases c4 : (lo - a - (2 * h + 1)) / 2 < h
          · refine ⟨(lo - a - (2 * h + 1)) / 2, List.mem_range.2 (by omega), ?_⟩
            show Tm n a h pd ((lo - a - (2 * h + 1)) / 2) (oneEach u v) = true
            unfold Tm
            rw [ite_eq_left c4]
            apply (sI _ c4).2
            unfold ZP
            omega
          · exact lastW lo hlo (by omega)

theorem pathUpper (L : ℕ) (hL : 7 ≤ L) :
    RepSizeAtMost (pth (L / 2) ((L + 1) / 2)) (L - 1 + (L + 3) / 4) := by
  have key : ∀ a h pd fr, (L / 2) + ((L + 1) / 2) = a + 2 * (2 * h + 1) + pd + 1 → 1 ≤ h →
      pd ≤ 1 → ((a = 0 ∧ fr = 0) ∨ (a = 1 ∧ fr = 1) ∨ (a = 2 ∧ fr = 1)) →
      5 * h + 3 + pd + a + fr ≤ L - 1 + (L + 3) / 4 →
      RepSizeAtMost (pth (L / 2) ((L + 1) / 2)) (L - 1 + (L + 3) / 4) := by
    intro a h pd fr e1 e2 e3 e4 e5
    have hm : (L + 1) / 2 = L / 2 ∨ (L + 1) / 2 = L / 2 + 1 := by omega
    obtain ⟨gs, gl, gm, gh⟩ := pathHas (L / 2) ((L + 1) / 2) a h pd fr hm e1 e3 e4
    exact build (pth (L / 2) ((L + 1) / 2)) gs _ gm (by rw [gl]; exact e5) gh
      (fun u v => pathSem (L / 2) ((L + 1) / 2) a h pd fr hm e1 e2 e3 e4 u v)
  have h4 : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · exact key 0 (L / 4 - 1) 1 0 (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩) (by omega)
  · exact key 1 (L / 4 - 1) 1 1 (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (by omega)
  · exact key 2 (L / 4 - 1) 1 1 (by omega) (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (by omega)
  · exact key 0 (L / 4) 0 0 (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩) (by omega)

theorem path6 : RepSizeAtMost (pth 3 3) 7 := by
  have hm : (3 : ℕ) = 3 ∨ (3 : ℕ) = 3 + 1 := Or.inl rfl
  have hin : ∀ i, i < 3 + 3 → ∀ gs : List Gate, Has (3 + 3) gs (vx 3 i) :=
    fun i hi gs => has_in (3 + 3) (W 3 i) gs (Wlt hm i hi)
  obtain ⟨g1, o1, l1, h1⟩ := has_gate GateOp.or (fun a b => a || b) orOp
    (hin 0 (by omega) []) (hin 2 (by omega) [])
  obtain ⟨g2, o2, l2, h2⟩ := has_gate GateOp.or (fun a b => a || b) orOp
    (hin 2 (by omega) ([] ++ [g1])) (hin 4 (by omega) _)
  obtain ⟨g3, o3, l3, h3⟩ := has_gate GateOp.or (fun a b => a || b) orOp
    (hin 4 (by omega) ([] ++ [g1] ++ [g2])) (hin 1 (by omega) _)
  obtain ⟨g4, o4, l4, h4⟩ := has_gate GateOp.or (fun a b => a || b) orOp
    (hin 5 (by omega) ([] ++ [g1] ++ [g2] ++ [g3])) (has_ext [g3] (has_ext [g2] h1))
  obtain ⟨g5, o5, l5, h5⟩ := has_gate GateOp.and (fun a b => a && b) andOp
    (hin 3 (by omega) ([] ++ [g1] ++ [g2] ++ [g3] ++ [g4])) (has_ext [g4] (has_ext [g3] h2))
  obtain ⟨g6, o6, l6, h6⟩ := has_gate GateOp.and (fun a b => a && b) andOp
    (has_ext [g5] (has_ext [g4] h3)) (has_ext [g5] h4)
  obtain ⟨g7, o7, l7, h7⟩ := has_gate GateOp.or (fun a b => a || b) orOp (has_ext [g6] h5) h6
  refine build (pth 3 3) _ _ ?_ ?_ h7 ?_
  · intro g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hg
    rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
    · subst hg; exact ⟨Or.inr o1, l1⟩
    · subst hg; exact ⟨Or.inr o2, l2⟩
    · subst hg; exact ⟨Or.inr o3, l3⟩
    · subst hg; exact ⟨Or.inr o4, l4⟩
    · subst hg; exact ⟨Or.inl o5, l5⟩
    · subst hg; exact ⟨Or.inl o6, l6⟩
    · subst hg; exact ⟨Or.inr o7, l7⟩
  · simp
  · intro u v
    have hu := u.isLt
    have hv := v.isLt
    rw [Bool.eq_iff_iff]
    have hp : pth 3 3 u v = true ↔ (v.val = u.val ∨ v.val = u.val + 1) := decide_eq_true_iff
    rw [hp]
    show ((vx 3 3 (oneEach u v) && (vx 3 2 (oneEach u v) || vx 3 4 (oneEach u v))) ||
      ((vx 3 4 (oneEach u v) || vx 3 1 (oneEach u v)) &&
        (vx 3 5 (oneEach u v) || (vx 3 0 (oneEach u v) || vx 3 2 (oneEach u v))))) = true ↔ _
    simp only [Bool.or_eq_true, Bool.and_eq_true, vxIff hm u v 0 (by omega),
      vxIff hm u v 1 (by omega), vxIff hm u v 2 (by omega), vxIff hm u v 3 (by omega),
      vxIff hm u v 4 (by omega), vxIff hm u v 5 (by omega)]
    omega

theorem pathExact (L s : ℕ) (hL : 6 ≤ L) :
    RepSizeAtMost (pth (L / 2) ((L + 1) / 2)) s ↔ L - 1 + (L + 3) / 4 ≤ s := by
  constructor
  · exact pathFloor L s hL
  · intro h
    by_cases h6 : L = 6
    · subst h6
      exact repMono _ path6 (by omega)
    · exact repMono _ (pathUpper L (by omega)) h

theorem pathExactNM (n m s : ℕ) (hm : m = n ∨ m = n + 1) (h6 : 6 ≤ n + m) :
    RepSizeAtMost (pth n m) s ↔ n + m - 1 + (n + m + 3) / 4 ≤ s := by
  have e1 : (n + m) / 2 = n := by omega
  have e2 : (n + m + 1) / 2 = m := by omega
  have h := pathExact (n + m) s h6
  rw [e1, e2] at h
  exact h


theorem old :
∀ L s : ℕ, 6 ≤ L → (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin (L / 2)) (v : Fin ((L + 1) / 2)) => decide (v.val = u.val ∨ v.val = u.val + 1)) s ↔ L - 1 + (L + 3) / 4 ≤ s) := by
  exact PEqualNP.Outside.L_meta_135926_aux.pathExact

end PEqualNP.Outside.L_meta_135926_aux

theorem PEqualNP.Outside.L_meta_135926 :
∀ L s : Nat, 6 ≤ L →
  (PEqualNP.Represents.RepSizeAtMost
    (fun (u : Fin (L/2)) (v : Fin ((L+1)/2)) =>
      decide (v.val = u.val ∨ v.val = u.val+1)) s ↔
    L-1+(L+3)/4 ≤ s) := by
  intro L s hL
  exact PEqualNP.Outside.L_meta_135926_aux.old L s hL
