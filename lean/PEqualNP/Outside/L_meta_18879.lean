import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18879_aux

namespace SourceDAG
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gop : Bool → Bool → Bool → Bool
  | true, a, b => a && b
  | false, a, b => a || b

@[simp] theorem gop_true (a b : Bool) : gop true a b = (a && b) := rfl

@[simp] theorem gop_false (a b : Bool) : gop false a b = (a || b) := rfl

abbrev Dag := List (Bool × ℕ × ℕ)

def tag (D : Dag) (j : ℕ) : Bool := (D.getD j (false, 0, 0)).1

def opA (D : Dag) (j : ℕ) : ℕ := (D.getD j (false, 0, 0)).2.1

def opB (D : Dag) (j : ℕ) : ℕ := (D.getD j (false, 0, 0)).2.2

def wstep (w : List Bool) (g : Bool × ℕ × ℕ) : List Bool :=
  w ++ [gop g.1 (w.getD g.2.1 false) (w.getD g.2.2 false)]

def wl (D : Dag) (w : List Bool) : List Bool := D.foldl wstep w

def val (D : Dag) {n : ℕ} (x : Fin n → Bool) (w : ℕ) : Bool :=
  (wl D (List.ofFn x)).getD w false

def Strict (n : ℕ) (D : Dag) : Prop :=
  ∀ j, j < D.length → opA D j < n + j ∧ opB D j < n + j ∧ opA D j ≠ opB D j

def readers (D : Dag) (w : ℕ) : Finset ℕ :=
  (Finset.range D.length).filter (fun j => opA D j = w ∨ opB D j = w)

def fanout (D : Dag) (w : ℕ) : ℕ := (readers D w).card

def Live (n : ℕ) (D : Dag) : Prop := ∀ w, w + 1 < n + D.length → 1 ≤ fanout D w

def StrictLive (n : ℕ) (D : Dag) : Prop := Strict n D ∧ Live n D ∧ D ≠ []

def outW (n : ℕ) (D : Dag) : ℕ := n + D.length - 1

def single {n : ℕ} (v : Fin n) : Fin n → Bool := fun i => decide (i = v)

def supp (n : ℕ) (D : Dag) (w : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => val D (single v) w = true)

def surplusOn (D : Dag) (K : Finset ℕ) : ℕ := ∑ w ∈ K, (fanout D w - 1)

def inner (n : ℕ) (D : Dag) : Finset ℕ := Finset.range (n + D.length - 1)

def totalSurplus (n : ℕ) (D : Dag) : ℕ := surplusOn D (inner n D)

def Bplus (n : ℕ) (D : Dag) : ℕ :=
  surplusOn D ((inner n D).filter (fun w => (supp n D w).Nonempty))

def Bzero (n : ℕ) (D : Dag) : ℕ :=
  surplusOn D ((inner n D).filter (fun w => ¬ (supp n D w).Nonempty))

def branchW (n : ℕ) (D : Dag) : Finset ℕ :=
  (Finset.range (n + D.length)).filter (fun w => 2 ≤ fanout D w)

def eligSet (n : ℕ) (D : Dag) : Finset (Fin n) := (branchW n D).biUnion (supp n D)

def ineligSet (n : ℕ) (D : Dag) : Finset (Fin n) := Finset.univ \ eligSet n D

def units (n : ℕ) (D : Dag) : Finset (Σ _ : ℕ, ℕ) :=
  (inner n D).sigma (fun w => Finset.range (fanout D w - 1))

def unitsPlus (n : ℕ) (D : Dag) : Finset (Σ _ : ℕ, ℕ) :=
  (units n D).filter (fun u => (supp n D u.1).Nonempty)

def arcs (D : Dag) : Finset (ℕ × Bool) := Finset.range D.length ×ˢ Finset.univ

def src (D : Dag) (e : ℕ × Bool) : ℕ := if e.2 = true then opB D e.1 else opA D e.1

def exitArcs (n : ℕ) (D : Dag) (K : Finset ℕ) : Finset (ℕ × Bool) :=
  (arcs D).filter (fun e => src D e ∈ K ∧ n + e.1 ∉ K)

def merges (n : ℕ) (D : Dag) (K : Finset ℕ) : Finset ℕ :=
  (Finset.range D.length).filter (fun j => n + j ∈ K ∧ opA D j ∈ K ∧ opB D j ∈ K)

def sources (n : ℕ) (K : Finset ℕ) : Finset ℕ := K.filter (fun w => w < n)

def carrierT (n : ℕ) (D : Dag) (T : Finset (Fin n)) : Finset ℕ :=
  (Finset.range (n + D.length)).filter (fun w => (supp n D w ∩ T).Nonempty)

def PureBranch (n : ℕ) (D : Dag) (b : Fin n → ℕ) : Prop :=
  ∀ v ∈ eligSet n D, 2 ≤ fanout D (b v) ∧ supp n D (b v) = {v}

def reservedUnits (n : ℕ) (D : Dag) (b : Fin n → ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (eligSet n D).image (fun v => (⟨b v, 0⟩ : Σ _ : ℕ, ℕ))

def residualUnits (n : ℕ) (D : Dag) (b : Fin n → ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  unitsPlus n D \ reservedUnits n D b

theorem tag_eq (D : Dag) (j : ℕ) (h : j < D.length) : tag D j = (D[j]).1 := by
  simp [tag, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem opA_eq (D : Dag) (j : ℕ) (h : j < D.length) : opA D j = (D[j]).2.1 := by
  simp [opA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem opB_eq (D : Dag) (j : ℕ) (h : j < D.length) : opB D j = (D[j]).2.2 := by
  simp [opB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem wl_cons (g : Bool × ℕ × ℕ) (D : Dag) (w : List Bool) :
    wl (g :: D) w = wl D (wstep w g) := rfl

theorem wl_append (D E : Dag) (w : List Bool) : wl (D ++ E) w = wl E (wl D w) := by
  simp [wl, List.foldl_append]

theorem wstep_length (w : List Bool) (g : Bool × ℕ × ℕ) : (wstep w g).length = w.length + 1 := by
  simp [wstep]

theorem wl_length (D : Dag) : ∀ w : List Bool, (wl D w).length = w.length + D.length := by
  induction D with
  | nil => intro w; simp [wl]
  | cons g D ih => intro w; rw [wl_cons, ih, wstep_length]; simp; omega

theorem wstep_getD_lt (w : List Bool) (g : Bool × ℕ × ℕ) (i : ℕ) (h : i < w.length) :
    (wstep w g).getD i false = w.getD i false := by
  simp [wstep, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem wl_getD_lt (D : Dag) : ∀ (w : List Bool) (i : ℕ), i < w.length →
    (wl D w).getD i false = w.getD i false := by
  induction D with
  | nil => intro w i _; rfl
  | cons g D ih =>
    intro w i h
    rw [wl_cons, ih _ _ (by rw [wstep_length]; omega), wstep_getD_lt _ _ _ h]

theorem getD_ge (w : List Bool) (i : ℕ) (h : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem wstep_getD_last (w : List Bool) (g : Bool × ℕ × ℕ) :
    (wstep w g).getD w.length false = gop g.1 (w.getD g.2.1 false) (w.getD g.2.2 false) := by
  simp [wstep, List.getD_eq_getElem?_getD]

theorem wl_getD_gate (D : Dag) (w : List Bool) (j : ℕ) (hj : j < D.length) :
    (wl D w).getD (w.length + j) false =
      gop (tag D j) ((wl (D.take j) w).getD (opA D j) false)
        ((wl (D.take j) w).getD (opB D j) false) := by
  have hsplit : D = D.take j ++ D[j] :: D.drop (j + 1) := by simp
  have hlen : (wl (D.take j) w).length = w.length + j := by
    rw [wl_length, List.length_take]; omega
  rw [tag_eq D j hj, opA_eq D j hj, opB_eq D j hj]
  conv_lhs => rw [hsplit, wl_append, wl_cons]
  rw [wl_getD_lt _ _ _ (by rw [wstep_length, hlen]; omega), ← hlen, wstep_getD_last]

theorem wl_take_getD (D : Dag) (w : List Bool) (j i : ℕ) (hi : i < w.length + j)
    (hj : j ≤ D.length) :
    (wl (D.take j) w).getD i false = (wl D w).getD i false := by
  have hsplit : D = D.take j ++ D.drop j := by simp
  have hlen : (wl (D.take j) w).length = w.length + j := by
    rw [wl_length, List.length_take]; omega
  conv_rhs => rw [hsplit, wl_append]
  rw [wl_getD_lt (D.drop j) (wl (D.take j) w) i (by rw [hlen]; exact hi)]

theorem val_input (D : Dag) {n : ℕ} (x : Fin n → Bool) (i : ℕ) (h : i < n) :
    val D x i = x ⟨i, h⟩ := by
  unfold val
  rw [wl_getD_lt _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem?_getD, h]

theorem val_ge (D : Dag) {n : ℕ} (x : Fin n → Bool) (w : ℕ) (h : n + D.length ≤ w) :
    val D x w = false := by
  unfold val
  exact getD_ge _ _ (by rw [wl_length]; simpa using h)

theorem val_take (D : Dag) {n : ℕ} (x : Fin n → Bool) (k w : ℕ) (hw : w < n + k)
    (hk : k ≤ D.length) : val (D.take k) x w = val D x w := by
  unfold val
  exact wl_take_getD D _ k w (by simpa using hw) hk

theorem val_gate {n : ℕ} {D : Dag} (hS : Strict n D) (x : Fin n → Bool) (j : ℕ)
    (hj : j < D.length) :
    val D x (n + j) = gop (tag D j) (val D x (opA D j)) (val D x (opB D j)) := by
  obtain ⟨ha, hb, -⟩ := hS j hj
  have h := wl_getD_gate D (List.ofFn x) j hj
  simp only [List.length_ofFn] at h
  unfold val
  rw [h, wl_take_getD D _ j _ (by simpa using ha) hj.le,
    wl_take_getD D _ j _ (by simpa using hb) hj.le]

theorem val_unique {n : ℕ} {D : Dag} (hS : Strict n D) (x : Fin n → Bool) (f : ℕ → Bool)
    (hin : ∀ i (h : i < n), f i = x ⟨i, h⟩)
    (hg : ∀ j, j < D.length → f (n + j) = gop (tag D j) (f (opA D j)) (f (opB D j))) :
    ∀ w, w < n + D.length → val D x w = f w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    by_cases hn : w < n
    · rw [val_input D x w hn, hin w hn]
    · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
      have hj : j < D.length := by omega
      obtain ⟨ha, hb, -⟩ := hS j hj
      rw [val_gate hS x j hj, hg j hj, ih _ ha (by omega), ih _ hb (by omega)]

abbrev Ref := Bool ⊕ ℕ

def refVal (W : List Bool) : Ref → Bool
  | Sum.inl b => b
  | Sum.inr k => W.getD k false

def na_look (m : List Ref) (i : ℕ) : Ref := m.getD i (Sum.inl false)

def na_comb (t : Bool) : Ref → Ref → Ref ⊕ (ℕ × ℕ)
  | Sum.inl a, r => Sum.inl (if a = t then r else Sum.inl a)
  | Sum.inr i, Sum.inl b => Sum.inl (if b = t then Sum.inr i else Sum.inl b)
  | Sum.inr i, Sum.inr j => if i = j then Sum.inl (Sum.inr i) else Sum.inr (i, j)

def na_isAnd : GateOp → Bool
  | GateOp.and => true
  | _ => false

def na_step (n : ℕ) (st : List Ref × Dag) (g : Gate) : List Ref × Dag :=
  match g.inputs with
  | [] => (st.1 ++ [Sum.inl (na_isAnd g.op)], st.2)
  | [a] => (st.1 ++ [na_look st.1 a], st.2)
  | a :: b :: _ =>
    match na_comb (na_isAnd g.op) (na_look st.1 a) (na_look st.1 b) with
    | Sum.inl r => (st.1 ++ [r], st.2)
    | Sum.inr p => (st.1 ++ [Sum.inr (n + st.2.length)], st.2 ++ [(na_isAnd g.op, p.1, p.2)])

def na_ok (B : ℕ) : Ref → Prop
  | Sum.inl _ => True
  | Sum.inr k => k < B

def na_Good (n : ℕ) (st : List Ref × Dag) : Prop :=
  Strict n st.2 ∧ ∀ r ∈ st.1, na_ok (n + st.2.length) r

theorem na_ok_mono {B B' : ℕ} (h : B ≤ B') (r : Ref) (hr : na_ok B r) : na_ok B' r := by
  rcases r with b | k
  · trivial
  · exact lt_of_lt_of_le hr h

theorem na_look_val (W : List Bool) (m : List Ref) (i : ℕ) :
    refVal W (na_look m i) = (m.map (refVal W)).getD i false := by
  simp only [na_look, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases m[i]? <;> rfl

theorem na_look_ok (B : ℕ) (m : List Ref) (hm : ∀ r ∈ m, na_ok B r) (i : ℕ) :
    na_ok B (na_look m i) := by
  simp only [na_look, List.getD_eq_getElem?_getD]
  rcases h : m[i]? with _ | r
  · trivial
  · exact hm r (List.mem_of_getElem? h)

theorem na_refVal_wstep (W : List Bool) (g : Bool × ℕ × ℕ) (r : Ref) (hr : na_ok W.length r) :
    refVal (wstep W g) r = refVal W r := by
  rcases r with b | k
  · rfl
  · exact wstep_getD_lt W g k hr

theorem na_comb_inl (t : Bool) (W : List Bool) (a b r : Ref) (h : na_comb t a b = Sum.inl r) :
    refVal W r = gop t (refVal W a) (refVal W b) := by
  rcases a with a | i
  · simp only [na_comb, Sum.inl.injEq] at h
    subst h
    cases t <;> cases a <;> simp [refVal]
  · rcases b with b | j
    · simp only [na_comb, Sum.inl.injEq] at h
      subst h
      cases t <;> cases b <;> simp [refVal]
    · simp only [na_comb] at h
      split_ifs at h with hij
      simp only [Sum.inl.injEq] at h
      subst h; subst hij
      cases t <;> simp [refVal]

theorem na_comb_ok (B : ℕ) (t : Bool) (a b r : Ref) (ha : na_ok B a) (hb : na_ok B b)
    (h : na_comb t a b = Sum.inl r) : na_ok B r := by
  rcases a with a | i
  · simp only [na_comb, Sum.inl.injEq] at h
    subst h; split_ifs
    · exact hb
    · trivial
  · rcases b with b | j
    · simp only [na_comb, Sum.inl.injEq] at h
      subst h; split_ifs
      · exact ha
      · trivial
    · simp only [na_comb] at h
      split_ifs at h
      simp only [Sum.inl.injEq] at h
      subst h; exact ha

theorem na_comb_inr (t : Bool) (a b : Ref) (p : ℕ × ℕ) (h : na_comb t a b = Sum.inr p) :
    a = Sum.inr p.1 ∧ b = Sum.inr p.2 ∧ p.1 ≠ p.2 := by
  rcases a with a | i
  · simp [na_comb] at h
  · rcases b with b | j
    · simp [na_comb] at h
    · simp only [na_comb] at h
      split_ifs at h with hij
      cases h
      exact ⟨rfl, rfl, hij⟩

theorem na_eval0 (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    op.eval [] = na_isAnd op := by
  rcases hop with rfl | rfl <;> rfl

theorem na_eval1 (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (u : Bool) :
    op.eval [u] = u := by
  rcases hop with rfl | rfl <;> simp [GateOp.eval]

theorem na_eval2 (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (u v : Bool) : op.eval [u, v] = gop (na_isAnd op) u v := by
  rcases hop with rfl | rfl <;> simp [GateOp.eval, na_isAnd]

theorem na_getD_append_lt (D E : Dag) (k : ℕ) (h : k < D.length) :
    (D ++ E).getD k (false, 0, 0) = D.getD k (false, 0, 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem na_getD_snoc (D : Dag) (g : Bool × ℕ × ℕ) :
    (D ++ [g]).getD D.length (false, 0, 0) = g := by
  simp [List.getD_eq_getElem?_getD]

theorem na_strict_snoc {n : ℕ} {D : Dag} (hS : Strict n D) (t : Bool) (i j : ℕ)
    (hi : i < n + D.length) (hj : j < n + D.length) (hij : i ≠ j) :
    Strict n (D ++ [(t, i, j)]) := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hk' : k < D.length
  · simp only [opA, opB, na_getD_append_lt D _ k hk']
    exact hS k hk'
  · have hkD : k = D.length := by omega
    subst hkD
    simp only [opA, opB, na_getD_snoc]
    exact ⟨hi, hj, hij⟩

theorem na_strict_take {n : ℕ} {D : Dag} (hS : Strict n D) (k : ℕ) : Strict n (D.take k) := by
  intro j hj
  simp only [List.length_take] at hj
  have hj1 : j < k := by omega
  have hj2 : j < D.length := by omega
  have e : (D.take k).getD j (false, 0, 0) = D.getD j (false, 0, 0) := by
    simp [List.getD_eq_getElem?_getD, hj1]
  simp only [opA, opB, e]
  exact hS j hj2

theorem na_step_spec (n : ℕ) (st : List Ref × Dag) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : na_Good n st) :
    na_Good n (na_step n st g) ∧ (na_step n st g).2.length ≤ st.2.length + 1 ∧
    ∀ (x : Fin n → Bool) (w : List Bool), st.1.map (refVal (wl st.2 (List.ofFn x))) = w →
      (na_step n st g).1.map (refVal (wl (na_step n st g).2 (List.ofFn x))) =
        w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := by
  obtain ⟨m, D⟩ := st
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  obtain ⟨hS, hok⟩ := h
  dsimp only at hS hok hop hlen ⊢
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · refine ⟨⟨hS, ?_⟩, by simp [na_step], fun x w hw => ?_⟩
    · intro r hr
      simp only [na_step, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hok r hr
      · trivial
    · subst hw
      simp only [na_step, List.map_append, List.map_cons, List.map_nil, refVal, na_eval0 op hop]
  · refine ⟨⟨hS, ?_⟩, by simp [na_step], fun x w hw => ?_⟩
    · intro r hr
      simp only [na_step, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hok r hr
      · exact na_look_ok _ m hok a
    · subst hw
      simp only [na_step, List.map_append, List.map_cons, List.map_nil, na_eval1 op hop,
        na_look_val]
  · have hla := na_look_ok _ m hok a
    have hlb := na_look_ok _ m hok b
    rcases hc : na_comb (na_isAnd op) (na_look m a) (na_look m b) with r | p
    · refine ⟨⟨by simpa only [na_step, hc] using hS, ?_⟩, by simp [na_step, hc],
        fun x w hw => ?_⟩
      · intro r' hr
        simp only [na_step, hc, List.mem_append, List.mem_singleton] at hr ⊢
        rcases hr with hr | rfl
        · exact hok r' hr
        · exact na_comb_ok _ _ _ _ _ hla hlb hc
      · subst hw
        simp only [na_step, hc, List.map_append, List.map_cons, List.map_nil, na_eval2 op hop,
          na_comb_inl _ (wl D (List.ofFn x)) _ _ _ hc, na_look_val]
    · obtain ⟨ea, eb, hne⟩ := na_comb_inr _ _ _ _ hc
      rw [ea] at hla
      rw [eb] at hlb
      have hS' := na_strict_snoc hS (na_isAnd op) p.1 p.2 hla hlb hne
      refine ⟨⟨by simpa only [na_step, hc] using hS', ?_⟩, by simp [na_step, hc],
        fun x w hw => ?_⟩
      · intro r' hr
        simp only [na_step, hc, List.mem_append, List.mem_singleton, List.length_append,
          List.length_singleton] at hr ⊢
        rcases hr with hr | rfl
        · exact na_ok_mono (by omega) r' (hok r' hr)
        · show n + D.length < n + (D.length + 1)
          omega
      · subst hw
        have hWlen : (wl D (List.ofFn x)).length = n + D.length := by
          rw [wl_length, List.length_ofFn]
        have hW' : wl (D ++ [(na_isAnd op, p.1, p.2)]) (List.ofFn x) =
            wstep (wl D (List.ofFn x)) (na_isAnd op, p.1, p.2) := by
          rw [wl_append]; rfl
        have h1 : m.map (refVal (wstep (wl D (List.ofFn x)) (na_isAnd op, p.1, p.2))) =
            m.map (refVal (wl D (List.ofFn x))) :=
          List.map_congr_left (fun r hr => na_refVal_wstep _ _ r (by rw [hWlen]; exact hok r hr))
        have h2 : (wstep (wl D (List.ofFn x)) (na_isAnd op, p.1, p.2)).getD (n + D.length) false =
            gop (na_isAnd op) ((m.map (refVal (wl D (List.ofFn x)))).getD a false)
              ((m.map (refVal (wl D (List.ofFn x)))).getD b false) := by
          rw [← hWlen, wstep_getD_last, ← na_look_val, ← na_look_val, ea, eb]; rfl
        simp only [na_step, hc, hW', List.map_append, List.map_cons, List.map_nil, h1, refVal,
          h2, na_eval2 op hop]
  · simp at hlen

theorem na_fold_spec (n : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ st : List Ref × Dag, na_Good n st →
      na_Good n (gs.foldl (na_step n) st) ∧
      (gs.foldl (na_step n) st).2.length ≤ st.2.length + gs.length ∧
      ∀ (x : Fin n → Bool) (w : List Bool), st.1.map (refVal (wl st.2 (List.ofFn x))) = w →
        (gs.foldl (na_step n) st).1.map
            (refVal (wl (gs.foldl (na_step n) st).2 (List.ofFn x))) =
          gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w := by
  induction gs with
  | nil => intro st h; exact ⟨h, by simp, fun x w hw => hw⟩
  | cons g gs ih =>
    intro st h
    obtain ⟨h1, h2, h3⟩ := na_step_spec n st g (hgs g (by simp)) h
    obtain ⟨i1, i2, i3⟩ := ih (fun g' hg' => hgs g' (by simp [hg'])) _ h1
    refine ⟨i1, ?_, fun x w hw => ?_⟩
    · simp only [List.foldl_cons, List.length_cons]; omega
    · simp only [List.foldl_cons]; exact i3 x _ (h3 x w hw)

theorem na_init (n : ℕ) (x : Fin n → Bool) :
    ((List.range n).map Sum.inr).map (refVal (wl ([] : Dag) (List.ofFn x))) = List.ofFn x := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [refVal, wl, List.getD_eq_getElem?_getD, h1]

theorem exists_strict_of_monotone2 {n : ℕ} (C : Circuit) (hmono : Monotone2 C) :
    (∃ b : Bool, ∀ x : Fin n → Bool, C.eval (List.ofFn x) = b) ∨
    (∃ i : Fin n, ∀ x : Fin n → Bool, C.eval (List.ofFn x) = x i) ∨
    (∃ D : Dag, Strict n D ∧ D ≠ [] ∧ D.length ≤ C.size ∧
      ∀ x : Fin n → Bool, val D x (outW n D) = C.eval (List.ofFn x)) := by
  have h0 : na_Good n ((List.range n).map Sum.inr, ([] : Dag)) := by
    refine ⟨fun j hj => absurd hj (by simp), fun r hr => ?_⟩
    simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    simpa [na_ok] using hk
  obtain ⟨⟨hS, hok⟩, hlen, hsem⟩ := na_fold_spec n C.gates hmono _ h0
  generalize C.gates.foldl (na_step n) ((List.range n).map Sum.inr, ([] : Dag)) = st
    at hS hok hlen hsem
  obtain ⟨m, D⟩ := st
  dsimp only at hS hok hlen hsem
  have hev : ∀ x : Fin n → Bool,
      C.eval (List.ofFn x) = refVal (wl D (List.ofFn x)) (na_look m C.output) := by
    intro x
    rw [na_look_val, hsem x (List.ofFn x) (na_init n x)]
    rfl
  have hk := na_look_ok _ m hok C.output
  rcases hr : na_look m C.output with b | k
  · exact Or.inl ⟨b, fun x => by rw [hev x, hr]; rfl⟩
  · rw [hr] at hk
    have hk' : k < n + D.length := hk
    by_cases hkn : k < n
    · exact Or.inr (Or.inl ⟨⟨k, hkn⟩, fun x => by rw [hev x, hr]; exact val_input D x k hkn⟩)
    · have hl : (D.take (k - n + 1)).length = k - n + 1 := by
        rw [List.length_take]; omega
      refine Or.inr (Or.inr ⟨D.take (k - n + 1), na_strict_take hS _, ?_, ?_, fun x => ?_⟩)
      · intro h
        rw [h] at hl
        simp at hl
      · rw [hl]
        simp only [List.length_nil, Nat.zero_add] at hlen
        unfold Circuit.size
        omega
      · have ho : outW n (D.take (k - n + 1)) = k := by unfold outW; rw [hl]; omega
        rw [ho, val_take D x (k - n + 1) k (by omega) (by omega), hev x, hr]
        rfl

theorem na_no_reader {D : Dag} {w : ℕ} (h : fanout D w = 0) (j : ℕ) (hj : j < D.length) :
    opA D j ≠ w ∧ opB D j ≠ w := by
  unfold fanout readers at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have := h (Finset.mem_range.mpr hj)
  tauto

def na_sh (c a : ℕ) : ℕ := if c < a then a - 1 else a

def na_up (c w : ℕ) : ℕ := if w < c then w else w + 1

def na_del (n j : ℕ) (D : Dag) : Dag :=
  (D.eraseIdx j).map (fun g => (g.1, na_sh (n + j) g.2.1, na_sh (n + j) g.2.2))

theorem na_del_length (n j : ℕ) (D : Dag) (hj : j < D.length) :
    (na_del n j D).length = D.length - 1 := by
  simp [na_del, List.length_eraseIdx, hj]

theorem na_del_ops (n j : ℕ) (D : Dag) (k : ℕ) (hk : na_up j k < D.length) :
    tag (na_del n j D) k = tag D (na_up j k) ∧
    opA (na_del n j D) k = na_sh (n + j) (opA D (na_up j k)) ∧
    opB (na_del n j D) k = na_sh (n + j) (opB D (na_up j k)) := by
  have e : (na_del n j D).getD k (false, 0, 0) =
      ((D.getD (na_up j k) (false, 0, 0)).1, na_sh (n + j) (D.getD (na_up j k) (false, 0, 0)).2.1,
        na_sh (n + j) (D.getD (na_up j k) (false, 0, 0)).2.2) := by
    simp only [na_del, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eraseIdx]
    unfold na_up at hk ⊢
    split_ifs at hk ⊢ <;> simp [List.getElem?_eq_getElem hk]
  unfold tag opA opB
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

theorem na_del_strict {n : ℕ} {D : Dag} (hS : Strict n D) (j : ℕ) (hj : j < D.length)
    (hf : fanout D (n + j) = 0) : Strict n (na_del n j D) := by
  intro k hk
  rw [na_del_length n j D hj] at hk
  have hk' : na_up j k < D.length := by unfold na_up; split_ifs <;> omega
  have hk2 : (k < j ∧ na_up j k = k) ∨ (j ≤ k ∧ na_up j k = k + 1) := by
    unfold na_up; split_ifs <;> omega
  obtain ⟨ha, hb, hab⟩ := hS _ hk'
  obtain ⟨ra, rb⟩ := na_no_reader hf _ hk'
  obtain ⟨-, ea, eb⟩ := na_del_ops n j D k hk'
  rw [ea, eb]
  generalize na_up j k = k' at *
  generalize opA D k' = a at *
  generalize opB D k' = b at *
  refine ⟨?_, ?_, ?_⟩ <;> unfold na_sh <;> split_ifs <;> omega

theorem na_del_val {n : ℕ} {D : Dag} (hS : Strict n D) (j : ℕ) (hj : j < D.length)
    (hf : fanout D (n + j) = 0) (x : Fin n → Bool) (w : ℕ) (hw : w < n + (D.length - 1)) :
    val (na_del n j D) x w = val D x (na_up (n + j) w) := by
  refine val_unique (na_del_strict hS j hj hf) x (fun u => val D x (na_up (n + j) u))
    (fun i hi => ?_) (fun k hk => ?_) w (by rw [na_del_length n j D hj]; exact hw)
  · have e : na_up (n + j) i = i := by unfold na_up; split_ifs <;> omega
    show val D x (na_up (n + j) i) = x ⟨i, hi⟩
    rw [e]; exact val_input D x i hi
  · rw [na_del_length n j D hj] at hk
    have hk' : na_up j k < D.length := by unfold na_up; split_ifs <;> omega
    obtain ⟨et, ea, eb⟩ := na_del_ops n j D k hk'
    obtain ⟨ra, rb⟩ := na_no_reader hf _ hk'
    have e1 : na_up (n + j) (n + k) = n + na_up j k := by unfold na_up; split_ifs <;> omega
    have e2 : ∀ a, a ≠ n + j → na_up (n + j) (na_sh (n + j) a) = a := by
      intro a ha; unfold na_up na_sh; split_ifs <;> omega
    show val D x (na_up (n + j) (n + k)) = gop (tag (na_del n j D) k)
      (val D x (na_up (n + j) (opA (na_del n j D) k)))
      (val D x (na_up (n + j) (opB (na_del n j D) k)))
    rw [e1, et, ea, eb, e2 _ ra, e2 _ rb]
    exact val_gate hS x _ hk'

theorem na_live_aux {n : ℕ} (F : (Fin n → Bool) → Bool)
    (hess : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ k, k ≠ i → x k = y k) ∧ F x ≠ F y) :
    ∀ (s : ℕ) (D : Dag), D.length = s → Strict n D → D ≠ [] →
      (∀ x : Fin n → Bool, val D x (outW n D) = F x) →
      ∃ D' : Dag, StrictLive n D' ∧ D'.length ≤ s ∧
        ∀ x : Fin n → Bool, val D' x (outW n D') = F x := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro D hlen hS hne hD
    have hpos : 0 < D.length := List.length_pos_iff.mpr hne
    by_cases hL : Live n D
    · exact ⟨D, ⟨hS, hL, hne⟩, hlen.le, hD⟩
    · obtain ⟨w, hw, hf0⟩ : ∃ w, w + 1 < n + D.length ∧ fanout D w = 0 := by
        by_contra hcon
        exact hL (fun w hw => by
          by_contra h0
          exact hcon ⟨w, hw, by omega⟩)
      by_cases hwn : w < n
      · exfalso
        obtain ⟨x, y, hxy, hFne⟩ := hess ⟨w, hwn⟩
        apply hFne
        rw [← hD x, ← hD y]
        have hout : outW n D ≠ w := by unfold outW; omega
        have key := val_unique hS y (fun u => if u = w then y ⟨w, hwn⟩ else val D x u)
          (fun i hi => by
            by_cases hiw : i = w
            · subst hiw; simp
            · simp only [hiw, ite_false]
              rw [val_input D x i hi]
              exact hxy ⟨i, hi⟩ (fun h => hiw (congrArg Fin.val h)))
          (fun j hj => by
            obtain ⟨ha, hb⟩ := na_no_reader hf0 j hj
            have hnj : n + j ≠ w := by omega
            simp only [hnj, ha, hb, ite_false]
            exact val_gate hS x j hj)
          (outW n D) (by unfold outW; omega)
        simp only [hout, ite_false] at key
        exact key.symm
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        have hj : j < D.length := by omega
        have hl := na_del_length n j D hj
        obtain ⟨D', h1, h2, h3⟩ := ih (D.length - 1) (by omega) (na_del n j D) hl
          (na_del_strict hS j hj hf0)
          (fun h => by rw [h] at hl; simp at hl; omega)
          (fun x => by
            have ho : outW n (na_del n j D) = n + (D.length - 1) - 1 := by unfold outW; rw [hl]
            have hu : na_up (n + j) (n + (D.length - 1) - 1) = outW n D := by
              unfold na_up outW; split_ifs <;> omega
            rw [ho, na_del_val hS j hj hf0 x _ (by omega), hu]
            exact hD x)
        exact ⟨D', h1, by omega, h3⟩

theorem exists_strictLive_of_strict {n : ℕ} (F : (Fin n → Bool) → Bool)
    (hess : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ k, k ≠ i → x k = y k) ∧ F x ≠ F y)
    (D : Dag) (hS : Strict n D) (hne : D ≠ [])
    (hD : ∀ x : Fin n → Bool, val D x (outW n D) = F x) :
    ∃ D' : Dag, StrictLive n D' ∧ D'.length ≤ D.length ∧
      ∀ x : Fin n → Bool, val D' x (outW n D') = F x :=
  na_live_aux F hess D.length D rfl hS hne hD

theorem normalize_strictLive {n : ℕ} (C : Circuit) (hmono : Monotone2 C)
    (hnc : ∀ b : Bool, ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ b)
    (hnp : ∀ i : Fin n, ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ x i)
    (hess : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ k, k ≠ i → x k = y k) ∧
      C.eval (List.ofFn x) ≠ C.eval (List.ofFn y)) :
    ∃ D : Dag, StrictLive n D ∧ D.length ≤ C.size ∧
      ∀ x : Fin n → Bool, val D x (outW n D) = C.eval (List.ofFn x) := by
  rcases exists_strict_of_monotone2 (n := n) C hmono with
    ⟨b, hb⟩ | ⟨i, hi⟩ | ⟨D, hS, hne, hlen, hD⟩
  · obtain ⟨x, hx⟩ := hnc b
    exact absurd (hb x) hx
  · obtain ⟨x, hx⟩ := hnp i
    exact absurd (hi x) hx
  · obtain ⟨D', h1, h2, h3⟩ :=
      exists_strictLive_of_strict (fun x => C.eval (List.ofFn x)) hess D hS hne hD
    exact ⟨D', h1, by omega, h3⟩

section SurplusFlow

variable {n : ℕ} {D : Dag}

theorem sb_mem_inner {w : ℕ} : w ∈ inner n D ↔ w + 1 < n + D.length := by
  unfold inner; rw [Finset.mem_range]; omega

theorem sb_src_false (j : ℕ) : src D (j, false) = opA D j := by simp [src]

theorem sb_src_true (j : ℕ) : src D (j, true) = opB D j := by simp [src]

theorem fanout_eq_zero_of_ge (hS : Strict n D) (w : ℕ) (h : n + D.length ≤ w + 1) :
    fanout D w = 0 := by
  unfold fanout readers
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  have hj2 := Finset.mem_range.mp hj
  have := hS j hj2
  omega

theorem lt_of_fanout_pos (hS : Strict n D) {w : ℕ} (h : 1 ≤ fanout D w) :
    w + 1 < n + D.length := by
  by_contra hc
  have := fanout_eq_zero_of_ge hS w (by omega)
  omega

theorem sb_card_arcs_filter (P : ℕ × Bool → Prop) [DecidablePred P] :
    ((arcs D).filter P).card = ∑ j ∈ Finset.range D.length,
      ((if P (j, false) then 1 else 0) + (if P (j, true) then 1 else 0)) := by
  rw [Finset.card_filter, arcs, Finset.sum_product]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_bool, add_comm]

theorem sb_card_arcs : (arcs D).card = 2 * D.length := by
  simp [arcs, Finset.card_product, Nat.mul_comm]

theorem sb_src_lt (hS : Strict n D) (e : ℕ × Bool) (he : e ∈ arcs D) :
    src D e + 1 < n + D.length := by
  obtain ⟨j, c⟩ := e
  have hj : j < D.length := by simpa [arcs] using he
  have := hS j hj
  cases c
  · rw [sb_src_false]; omega
  · rw [sb_src_true]; omega

theorem sb_fanout_arcs (hS : Strict n D) (w : ℕ) :
    fanout D w = ((arcs D).filter (fun e => src D e = w)).card := by
  rw [sb_card_arcs_filter, fanout, readers, Finset.card_filter]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have := (hS j (Finset.mem_range.mp hj)).2.2
  rw [sb_src_false, sb_src_true]
  split_ifs <;> omega

theorem sb_sum_fanout_eq (hS : Strict n D) (K : Finset ℕ) :
    ∑ w ∈ K, fanout D w = ((arcs D).filter (fun e => src D e ∈ K)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := src D)
    (s := (arcs D).filter (fun e => src D e ∈ K)) (t := K)
    (fun e he => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)]
  refine Finset.sum_congr rfl (fun w hw => ?_)
  rw [sb_fanout_arcs hS, Finset.filter_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, rfl⟩; exact ⟨he, hw, rfl⟩
  · rintro ⟨he, -, h⟩; exact ⟨he, h⟩

theorem sb_surplus_add_card {K : Finset ℕ} (hL : ∀ w ∈ K, 1 ≤ fanout D w) :
    surplusOn D K + K.card = ∑ w ∈ K, fanout D w := by
  rw [surplusOn, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun w hw => Nat.sub_add_cancel (hL w hw))

theorem surplus_identity (h : StrictLive n D) : totalSurplus n D + n = D.length + 1 := by
  obtain ⟨hS, hL, hne⟩ := h
  have hpos : 0 < D.length := List.length_pos_iff.mpr hne
  have h1 : surplusOn D (inner n D) + (inner n D).card = ∑ w ∈ inner n D, fanout D w :=
    sb_surplus_add_card (fun w hw => hL w (sb_mem_inner.mp hw))
  have h2 : ∑ w ∈ inner n D, fanout D w = 2 * D.length := by
    rw [sb_sum_fanout_eq hS, Finset.filter_true_of_mem, sb_card_arcs]
    intro e he
    exact sb_mem_inner.mpr (sb_src_lt hS e he)
  have h3 : (inner n D).card = n + D.length - 1 := Finset.card_range _
  unfold totalSurplus
  omega

theorem totalSurplus_split (n : ℕ) (D : Dag) : totalSurplus n D = Bplus n D + Bzero n D := by
  unfold totalSurplus Bplus Bzero surplusOn
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem live_reaches_out (h : StrictLive n D) (w : ℕ) (hw : w < n + D.length) :
    Relation.ReflTransGen (fun a b => b < n + D.length ∧ n ≤ b ∧
      (opA D (b - n) = a ∨ opB D (b - n) = a)) w (outW n D) := by
  obtain ⟨hS, hL, -⟩ := h
  generalize hk : n + D.length - w = k
  induction k using Nat.strong_induction_on generalizing w with
  | _ k ih =>
    by_cases hlast : w + 1 = n + D.length
    · have hw2 : w = outW n D := by unfold outW; omega
      rw [hw2]
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (hL w (by omega))
      simp only [readers, Finset.mem_filter, Finset.mem_range] at hj
      have hs := hS j hj.1
      refine Relation.ReflTransGen.head (b := n + j) ⟨by omega, by omega, ?_⟩
        (ih (n + D.length - (n + j)) (by omega) (n + j) (by omega) rfl)
      simpa using hj.2

theorem mem_supp {v : Fin n} {w : ℕ} : v ∈ supp n D w ↔ val D (single v) w = true := by
  simp [supp]

theorem val_mono (hS : Strict n D) (x y : Fin n → Bool) (hxy : ∀ i, x i = true → y i = true)
    (w : ℕ) : val D x w = true → val D y w = true := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hn : w < n
    · rw [val_input D x w hn, val_input D y w hn]; exact hxy _
    · by_cases hw : w < n + D.length
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        have hj : j < D.length := by omega
        obtain ⟨ha, hb, -⟩ := hS j hj
        rw [val_gate hS x j hj, val_gate hS y j hj]
        have h1 := ih _ ha
        have h2 := ih _ hb
        cases tag D j <;>
          simp only [gop_true, gop_false, Bool.and_eq_true, Bool.or_eq_true] <;> tauto
      · rw [val_ge D x w (by omega)]; simp

theorem supp_input (D : Dag) (i : Fin n) : supp n D i.val = {i} := by
  ext v
  rw [mem_supp, val_input D (single v) i.val i.isLt]
  simp [single, eq_comm]

theorem supp_ge (D : Dag) (w : ℕ) (h : n + D.length ≤ w) : supp n D w = ∅ := by
  ext v
  simp [mem_supp, val_ge D (single v) w h]

theorem supp_gate (hS : Strict n D) (j : ℕ) (hj : j < D.length) :
    supp n D (n + j) = if tag D j = true then supp n D (opA D j) ∩ supp n D (opB D j)
      else supp n D (opA D j) ∪ supp n D (opB D j) := by
  ext v
  rw [mem_supp, val_gate hS _ j hj]
  cases tag D j <;> simp [mem_supp]

theorem carrier_flow (h : StrictLive n D) (K : Finset ℕ) (hK : K ⊆ inner n D)
    (hpred : ∀ j, j < D.length → n + j ∈ K → opA D j ∈ K ∨ opB D j ∈ K) :
    (exitArcs n D K).card + (merges n D K).card = (sources n K).card + surplusOn D K := by
  obtain ⟨hS, hL, -⟩ := h
  have hKlt : ∀ w ∈ K, w + 1 < n + D.length := fun w hw => sb_mem_inner.mp (hK hw)
  have h1 : surplusOn D K + K.card = ((arcs D).filter (fun e => src D e ∈ K)).card := by
    rw [← sb_sum_fanout_eq hS, sb_surplus_add_card (fun w hw => hL w (hKlt w hw))]
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (arcs D).filter (fun e => src D e ∈ K)) (fun e : ℕ × Bool => n + e.1 ∈ K)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have h3 : ((arcs D).filter (fun e => src D e ∈ K ∧ n + e.1 ∈ K)).card =
      ((Finset.range D.length).filter (fun j => n + j ∈ K)).card + (merges n D K).card := by
    rw [sb_card_arcs_filter, merges, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := hpred j (Finset.mem_range.mp hj)
    rw [sb_src_false, sb_src_true]
    by_cases hj2 : n + j ∈ K <;> by_cases ha : opA D j ∈ K <;> by_cases hb : opB D j ∈ K <;>
      simp_all
  have h4 : K.card = (sources n K).card +
      ((Finset.range D.length).filter (fun j => n + j ∈ K)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := K) (fun w => w < n), sources]
    congr 1
    have himg : K.filter (fun w => ¬ w < n) =
        ((Finset.range D.length).filter (fun j => n + j ∈ K)).image (fun j => n + j) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hw, hn⟩
        have := hKlt w hw
        exact ⟨w - n, ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩, by omega⟩
      · rintro ⟨j, ⟨-, hj⟩, rfl⟩
        exact ⟨hj, by omega⟩
    rw [himg, Finset.card_image_of_injective _ (add_right_injective n)]
  unfold exitArcs
  omega

theorem sb_carrierT_sub (T : Finset (Fin n))
    (hout : supp n D (outW n D) ∩ T = ∅) : carrierT n D T ⊆ inner n D := by
  intro w hw
  simp only [carrierT, Finset.mem_filter, Finset.mem_range] at hw
  rw [sb_mem_inner]
  by_contra hc
  have hw2 : w = outW n D := by unfold outW; omega
  rw [hw2, hout] at hw
  exact Finset.not_nonempty_empty hw.2

theorem sb_sources_carrierT (D : Dag) (T : Finset (Fin n)) :
    (sources n (carrierT n D T)).card = T.card := by
  have himg : sources n (carrierT n D T) = T.image (fun v : Fin n => v.val) := by
    ext w
    simp only [sources, carrierT, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨-, v, hv⟩, hw⟩
      have hs : supp n D w = {⟨w, hw⟩} := supp_input D ⟨w, hw⟩
      rw [hs, Finset.mem_inter, Finset.mem_singleton] at hv
      exact ⟨v, hv.2, by rw [hv.1]⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨by have := v.isLt; omega, v, ?_⟩, v.isLt⟩
      rw [supp_input]; simp [hv]
  rw [himg, Finset.card_image_of_injective _ Fin.val_injective]

theorem carrier_flow_union (h : StrictLive n D) (T : Finset (Fin n))
    (hout : supp n D (outW n D) ∩ T = ∅) :
    (exitArcs n D (carrierT n D T)).card + (merges n D (carrierT n D T)).card =
      T.card + surplusOn D (carrierT n D T) := by
  rw [← sb_sources_carrierT D T]
  refine carrier_flow h _ (sb_carrierT_sub T hout) (fun j hj hK => ?_)
  obtain ⟨ha, hb, -⟩ := h.1 j hj
  simp only [carrierT, Finset.mem_filter, Finset.mem_range] at hK ⊢
  obtain ⟨v, hv⟩ := hK.2
  rw [Finset.mem_inter, supp_gate h.1 j hj] at hv
  split_ifs at hv with ht
  · rw [Finset.mem_inter] at hv
    exact Or.inl ⟨by omega, v, Finset.mem_inter.mpr ⟨hv.1.1, hv.2⟩⟩
  · rw [Finset.mem_union] at hv
    rcases hv.1 with h1 | h1
    · exact Or.inl ⟨by omega, v, Finset.mem_inter.mpr ⟨h1, hv.2⟩⟩
    · exact Or.inr ⟨by omega, v, Finset.mem_inter.mpr ⟨h1, hv.2⟩⟩

theorem mem_units {u : Σ _ : ℕ, ℕ} :
    u ∈ units n D ↔ u.1 ∈ inner n D ∧ u.2 + 1 < fanout D u.1 := by
  rw [units, Finset.mem_sigma, Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem sb_card_units_filter (n : ℕ) (D : Dag) (p : ℕ → Prop) [DecidablePred p] :
    ((units n D).filter (fun u => p u.1)).card = surplusOn D ((inner n D).filter p) := by
  have hs : (units n D).filter (fun u => p u.1) =
      ((inner n D).filter p).sigma (fun w => Finset.range (fanout D w - 1)) := by
    ext u; simp only [units, Finset.mem_filter, Finset.mem_sigma]; tauto
  rw [hs, Finset.card_sigma, surplusOn]
  simp

theorem card_unitsPlus (n : ℕ) (D : Dag) : (unitsPlus n D).card = Bplus n D := by
  unfold unitsPlus Bplus
  exact sb_card_units_filter n D (fun w => (supp n D w).Nonempty)

theorem mem_eligSet {v : Fin n} :
    v ∈ eligSet n D ↔ ∃ w, 2 ≤ fanout D w ∧ v ∈ supp n D w := by
  simp only [eligSet, branchW, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨w, ⟨-, h2⟩, hv⟩; exact ⟨w, h2, hv⟩
  · rintro ⟨w, h2, hv⟩
    refine ⟨w, ⟨?_, h2⟩, hv⟩
    by_contra hc
    rw [supp_ge D w (by omega)] at hv
    exact Finset.notMem_empty v hv

theorem mem_ineligSet {v : Fin n} :
    v ∈ ineligSet n D ↔ ∀ w, v ∈ supp n D w → fanout D w ≤ 1 := by
  rw [ineligSet, Finset.mem_sdiff, mem_eligSet]
  constructor
  · rintro ⟨-, h⟩ w hw
    by_contra hc
    exact h ⟨w, by omega, hw⟩
  · intro h
    refine ⟨Finset.mem_univ v, ?_⟩
    rintro ⟨w, hw, hv⟩
    have := h w hv
    omega

theorem sb_singleton_inter_nonempty {v : Fin n} {T : Finset (Fin n)} :
    (({v} : Finset (Fin n)) ∩ T).Nonempty ↔ v ∈ T := by
  constructor
  · rintro ⟨u, hu⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hu
    exact hu.1 ▸ hu.2
  · intro h
    exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, h⟩⟩

theorem sb_reserved_inj (b : Fin n → ℕ) (hb : PureBranch n D b) :
    Set.InjOn (fun v => (⟨b v, 0⟩ : Σ _ : ℕ, ℕ)) (eligSet n D : Set (Fin n)) := by
  intro v hv v2 hv2 he
  have hbv : b v = b v2 := congrArg Sigma.fst he
  have h1 := (hb v hv).2
  rw [hbv, (hb v2 hv2).2] at h1
  exact (Finset.singleton_injective h1).symm

theorem reserved_subset (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b) :
    reservedUnits n D b ⊆ unitsPlus n D := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨h2, hs⟩ := hb v hv
  have h1 : 1 ≤ fanout D (b v) := by omega
  rw [unitsPlus, Finset.mem_filter, mem_units]
  refine ⟨⟨sb_mem_inner.mpr (lt_of_fanout_pos hS h1), ?_⟩, ?_⟩
  · show 0 + 1 < fanout D (b v)
    omega
  · show (supp n D (b v)).Nonempty
    rw [hs]; exact Finset.singleton_nonempty v

theorem card_reserved (b : Fin n → ℕ) (hb : PureBranch n D b) :
    (reservedUnits n D b).card = (eligSet n D).card :=
  Finset.card_image_of_injOn (sb_reserved_inj b hb)

theorem elig_le_Bplus (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b) :
    (eligSet n D).card ≤ Bplus n D := by
  rw [← card_reserved b hb, ← card_unitsPlus]
  exact Finset.card_le_card (reserved_subset hS b hb)

theorem card_residual (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b) :
    (residualUnits n D b).card + (eligSet n D).card = Bplus n D := by
  rw [← card_reserved b hb, ← card_unitsPlus]
  exact Finset.card_sdiff_add_card_eq_card (reserved_subset hS b hb)

theorem surplus_carrierT_eq (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b)
    (T : Finset (Fin n)) :
    surplusOn D (carrierT n D T) = (T ∩ eligSet n D).card +
      ((residualUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty)).card := by
  have h1 : surplusOn D (carrierT n D T) =
      ((units n D).filter (fun u => (supp n D u.1 ∩ T).Nonempty)).card := by
    rw [sb_card_units_filter n D (fun w => (supp n D w ∩ T).Nonempty)]
    symm
    refine Finset.sum_subset (fun w hw => ?_) (fun w hw hnot => ?_)
    · rw [Finset.mem_filter] at hw
      have := sb_mem_inner.mp hw.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw.2⟩
    · rw [carrierT, Finset.mem_filter] at hw
      have hni : w ∉ inner n D := fun hc => hnot (Finset.mem_filter.mpr ⟨hc, hw.2⟩)
      rw [sb_mem_inner] at hni
      simp [fanout_eq_zero_of_ge hS w (by omega)]
  have h2 : (units n D).filter (fun u => (supp n D u.1 ∩ T).Nonempty) =
      (reservedUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty) ∪
        (residualUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty) := by
    ext u
    have hsub := reserved_subset hS b hb
    simp only [residualUnits, unitsPlus, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · intro hu
      by_cases hr : u ∈ reservedUnits n D b
      · exact Or.inl ⟨hr, hu.2⟩
      · exact Or.inr ⟨⟨⟨hu.1, hu.2.mono Finset.inter_subset_left⟩, hr⟩, hu.2⟩
    · rintro (hu | hu)
      · exact ⟨(Finset.mem_filter.mp (hsub hu.1)).1, hu.2⟩
      · exact ⟨hu.1.1.1, hu.2⟩
  have h3 : Disjoint ((reservedUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty))
      ((residualUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty)) :=
    Finset.disjoint_filter_filter Finset.disjoint_sdiff
  have h4 : (reservedUnits n D b).filter (fun u => (supp n D u.1 ∩ T).Nonempty) =
      (T ∩ eligSet n D).image (fun v => (⟨b v, 0⟩ : Σ _ : ℕ, ℕ)) := by
    rw [reservedUnits, Finset.filter_image]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hv, hne⟩
      rw [(hb v hv).2, sb_singleton_inter_nonempty] at hne
      exact ⟨hne, hv⟩
    · rintro ⟨hT, hv⟩
      refine ⟨hv, ?_⟩
      rw [(hb v hv).2, sb_singleton_inter_nonempty]
      exact hT
  rw [h1, h2, Finset.card_union_of_disjoint h3, h4,
    Finset.card_image_of_injOn ((sb_reserved_inj b hb).mono
      (Finset.coe_subset.mpr Finset.inter_subset_right))]

theorem surplus_carrierT_le (hS : Strict n D) (b : Fin n → ℕ) (hb : PureBranch n D b)
    (T : Finset (Fin n)) :
    surplusOn D (carrierT n D T) + (eligSet n D).card ≤
      (T ∩ eligSet n D).card + Bplus n D := by
  have h1 := surplus_carrierT_eq hS b hb T
  have h2 := card_residual hS b hb
  have h3 := Finset.card_filter_le (residualUnits n D b)
    (fun u => (supp n D u.1 ∩ T).Nonempty)
  omega

end SurplusFlow

def edgeList : List (ℕ × ℕ) :=
  [(0, 7), (0, 8), (0, 10), (1, 7), (1, 9), (1, 13), (2, 8), (2, 12), (2, 13), (3, 7), (3, 11),
    (3, 12), (4, 10), (4, 11), (4, 13), (5, 9), (5, 10), (5, 12), (6, 8), (6, 9), (6, 11)]

abbrev Adj (u v : Fin 14) : Prop := (u.val, v.val) ∈ edgeList ∨ (v.val, u.val) ∈ edgeList

def inc (p l : Fin 7) : Bool :=
  (([11, 69, 98, 49, 88, 44, 22] : List ℕ).getD l.val 0).testBit p.val

def sem_Gr {n : ℕ} (G : Fin n → Fin n → Prop) : Prop :=
  (∀ u v, G u v → G v u) ∧ (∀ u, ¬ G u u) ∧ (∀ v w, v ≠ w → ∃ z, G v z ∧ ¬ G w z) ∧
    (∀ u v, ∃ a, G u a ∧ a ≠ v)

def sem_step (n : ℕ) (D : Dag) (a b : ℕ) : Prop :=
  b < n + D.length ∧ n ≤ b ∧ (opA D (b - n) = a ∨ opB D (b - n) = a)

def sem_two {n : ℕ} (u z : Fin n) : Fin n → Bool := fun i => decide (i = u) || decide (i = z)

def sem_ins {n : ℕ} (v : Fin n) (x : Fin n → Bool) : Fin n → Bool := fun i => decide (i = v) || x i

def sem_ind {n : ℕ} (A : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ A)

theorem sem_rtg_mono {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (h _ _ hbc)

section SemCore

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem sem_ins_agree (v : Fin n) (x : Fin n → Bool) : ∀ k, k ≠ v → x k = sem_ins v x k := by
  intro k hk; simp [sem_ins, hk]

theorem sem_ins_self (v : Fin n) (x : Fin n → Bool) : sem_ins v x v = true := by simp [sem_ins]

theorem sem_ins_ge (v : Fin n) (x : Fin n → Bool) : ∀ i, x i = true → sem_ins v x i = true := by
  intro i hi; simp [sem_ins, hi]

theorem sem_single_le {x : Fin n → Bool} {u : Fin n} (hu : x u = true) :
    ∀ i, single u i = true → x i = true := by
  intro i hi
  simp only [single, decide_eq_true_eq] at hi
  rw [hi]; exact hu

theorem sem_val_of_supp (hS : Strict n D) {u : Fin n} {w : ℕ} (hu : u ∈ supp n D w)
    {x : Fin n → Bool} (hx : x u = true) : val D x w = true :=
  val_mono hS (single u) x (sem_single_le hx) w (mem_supp.mp hu)

theorem sem_supp_lt {v : Fin n} {w : ℕ} (hv : v ∈ supp n D w) : w < n + D.length := by
  by_contra hc
  rw [supp_ge D w (by omega)] at hv
  exact Finset.notMem_empty v hv

theorem sem_supp_and (hS : Strict n D) {j : ℕ} (hj : j < D.length) (ht : tag D j = true) :
    supp n D (n + j) = supp n D (opA D j) ∩ supp n D (opB D j) := by
  rw [supp_gate hS j hj]; simp [ht]

theorem sem_supp_or (hS : Strict n D) {j : ℕ} (hj : j < D.length) (ht : tag D j = false) :
    supp n D (n + j) = supp n D (opA D j) ∪ supp n D (opB D j) := by
  rw [supp_gate hS j hj]; simp [ht]

theorem sem_supp_and_sub (hS : Strict n D) {j : ℕ} (hj : j < D.length) (ht : tag D j = true)
    (s : Bool) : supp n D (n + j) ⊆ supp n D (src D (j, s)) := by
  rw [sem_supp_and hS hj ht]
  cases s
  · rw [sb_src_false]; exact Finset.inter_subset_left
  · rw [sb_src_true]; exact Finset.inter_subset_right

theorem sem_src_lt (hS : Strict n D) {j : ℕ} (hj : j < D.length) (s : Bool) :
    src D (j, s) < n + j := by
  obtain ⟨ha, hb, -⟩ := hS j hj
  cases s
  · rw [sb_src_false]; exact ha
  · rw [sb_src_true]; exact hb

theorem sem_src_ne (hS : Strict n D) {j : ℕ} (hj : j < D.length) (s : Bool) :
    src D (j, s) ≠ src D (j, !s) := by
  obtain ⟨-, -, hne⟩ := hS j hj
  cases s
  · simpa [src] using hne
  · simpa [src] using hne.symm

theorem sem_step_src {j : ℕ} (hj : j < D.length) (s : Bool) :
    sem_step n D (src D (j, s)) (n + j) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.add_sub_cancel_left]
  cases s
  · exact Or.inl (sb_src_false j).symm
  · exact Or.inr (sb_src_true j).symm

theorem sem_step_iff {a b : ℕ} : sem_step n D a b ↔
    ∃ j s, j < D.length ∧ b = n + j ∧ src D (j, s) = a := by
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact ⟨b - n, false, by omega, by omega, by rw [sb_src_false]; exact h3⟩
    · exact ⟨b - n, true, by omega, by omega, by rw [sb_src_true]; exact h3⟩
  · rintro ⟨j, s, hj, rfl, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.add_sub_cancel_left]
    cases s
    · exact Or.inl (sb_src_false j).symm
    · exact Or.inr (sb_src_true j).symm

theorem sem_step_lt (hS : Strict n D) {a b : ℕ} (h : sem_step n D a b) : a < b := by
  obtain ⟨h1, h2, h3⟩ := h
  have := hS (b - n) (by omega)
  omega

theorem sem_step_reader {a c : ℕ} (h : sem_step n D a c) : c - n ∈ readers D a := by
  unfold readers
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by have := h.1; have := h.2.1; omega, h.2.2⟩

theorem sem_step_fanout {a c : ℕ} (h : sem_step n D a c) : 1 ≤ fanout D a :=
  Finset.card_pos.mpr ⟨_, sem_step_reader h⟩

theorem sem_step_unique {a c c' : ℕ} (h1 : sem_step n D a c) (h2 : sem_step n D a c')
    (hf : fanout D a = 1) : c = c' := by
  have m1 := sem_step_reader h1
  have m2 := sem_step_reader h2
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show (readers D a).card = 1 from hf)
  rw [hr, Finset.mem_singleton] at m1 m2
  have := h1.2.1
  have := h2.2.1
  omega

theorem sem_changed_path (hS : Strict n D) (x y : Fin n → Bool) (v : Fin n)
    (hxy : ∀ k, k ≠ v → x k = y k) (w : ℕ) (hw : val D x w ≠ val D y w) :
    Relation.ReflTransGen (fun a b => sem_step n D a b ∧ val D x b ≠ val D y b) v.val w := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases hn : w < n
    · rw [val_input D x w hn, val_input D y w hn] at hw
      have hwv : (⟨w, hn⟩ : Fin n) = v := by
        by_contra hc; exact hw (hxy _ hc)
      rw [← hwv]
    · by_cases hlt : w < n + D.length
      · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
        have hj : j < D.length := by omega
        obtain ⟨ha, hb, -⟩ := hS j hj
        have hg := hw
        rw [val_gate hS x j hj, val_gate hS y j hj] at hg
        by_cases h1 : val D x (opA D j) = val D y (opA D j)
        · have h2 : val D x (opB D j) ≠ val D y (opB D j) := by
            intro h2; apply hg; rw [h1, h2]
          exact Relation.ReflTransGen.tail (ih _ hb h2)
            ⟨⟨hlt, by omega, Or.inr (by rw [Nat.add_sub_cancel_left])⟩, hw⟩
        · exact Relation.ReflTransGen.tail (ih _ ha h1)
            ⟨⟨hlt, by omega, Or.inl (by rw [Nat.add_sub_cancel_left])⟩, hw⟩
      · exfalso; apply hw; rw [val_ge D x w (by omega), val_ge D y w (by omega)]

def sem_Dom (n : ℕ) (D : Dag) (b v : ℕ) : Prop :=
  b = v ∨ ¬ Relation.ReflTransGen (fun a c => sem_step n D a c ∧ c ≠ b) v (outW n D)

theorem sem_dom_eq (hS : Strict n D) (x y : Fin n → Bool) (v : Fin n)
    (hxy : ∀ k, k ≠ v → x k = y k) (b : ℕ) (hdom : sem_Dom n D b v.val)
    (hb : val D x b = val D y b) : val D x (outW n D) = val D y (outW n D) := by
  by_contra hne
  rcases hdom with rfl | hdom
  · rw [val_input D x _ v.isLt, val_input D y _ v.isLt] at hb
    have hxy2 : x = y := by
      funext k
      by_cases hk : k = v
      · rw [hk]; exact hb
      · exact hxy k hk
    exact hne (by rw [hxy2])
  · exact hdom (sem_rtg_mono
      (fun a c h => ⟨h.1, fun hc => h.2 (by rw [hc]; exact hb)⟩)
      (sem_changed_path hS x y v hxy _ hne))

def sem_Chain (n : ℕ) (D : Dag) (a b : ℕ) : Prop :=
  Relation.ReflTransGen (fun a c => sem_step n D a c ∧ fanout D a = 1) a b

theorem sem_chain_dom (hS : Strict n D) {v b : ℕ} (h : sem_Chain n D v b) :
    sem_Dom n D b v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head a c hstep _ ih =>
    by_cases hba : b = a
    · exact Or.inl hba
    · right
      intro hp
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c', hs, hrest⟩
      · have h0 := fanout_eq_zero_of_ge hS a (by rw [heq]; unfold outW; omega)
        have h1 := hstep.2
        omega
      · have hcc : c = c' := sem_step_unique hstep.1 hs.1 hstep.2
        subst hcc
        rcases ih with rfl | ih
        · exact hs.2 rfl
        · exact ih hrest

theorem sem_carrier_chain (hS : Strict n D) (v : Fin n) : ∀ w, v ∈ supp n D w →
    (∀ u, u < w → v ∈ supp n D u → fanout D u ≤ 1) → sem_Chain n D v.val w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hv hlow
    by_cases hn : w < n
    · have hs : supp n D w = {⟨w, hn⟩} := supp_input D ⟨w, hn⟩
      rw [hs, Finset.mem_singleton] at hv
      rw [hv]; exact Relation.ReflTransGen.refl
    · have hlt := sem_supp_lt hv
      obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
      have hj : j < D.length := by omega
      have key : ∀ s : Bool, v ∈ supp n D (src D (j, s)) → sem_Chain n D v.val (n + j) := by
        intro s hva
        have hstep : sem_step n D (src D (j, s)) (n + j) := sem_step_src hj s
        have hlt' := sem_src_lt hS hj s
        have h1 := sem_step_fanout hstep
        have h2 := hlow _ hlt' hva
        exact Relation.ReflTransGen.tail (ih _ hlt' hva (fun u hu => hlow u (by omega)))
          ⟨hstep, by omega⟩
      rw [supp_gate hS j hj] at hv
      split_ifs at hv with ht
      · exact key false (by rw [sb_src_false]; exact (Finset.mem_inter.mp hv).1)
      · rcases Finset.mem_union.mp hv with h1 | h1
        · exact key false (by rw [sb_src_false]; exact h1)
        · exact key true (by rw [sb_src_true]; exact h1)

def sem_FirstBranch (n : ℕ) (D : Dag) (b : Fin n → ℕ) : Prop :=
  ∀ v ∈ eligSet n D, 2 ≤ fanout D (b v) ∧ supp n D (b v) = {v} ∧ sem_Chain n D v.val (b v)

theorem sem_firstBranch_pure {b : Fin n → ℕ} (hb : sem_FirstBranch n D b) : PureBranch n D b :=
  fun v hv => ⟨(hb v hv).1, (hb v hv).2.1⟩

theorem sem_mem_inelig {v : Fin n} : v ∈ ineligSet n D ↔ v ∉ eligSet n D := by
  simp [ineligSet]

theorem sem_inelig_chain (hS : Strict n D) {v : Fin n} (hv : v ∈ ineligSet n D) {w : ℕ}
    (hw : v ∈ supp n D w) : sem_Chain n D v.val w :=
  sem_carrier_chain hS v w hw (fun u _ hu => mem_ineligSet.mp hv u hu)

theorem sem_mem_carrier1 {v : Fin n} {w : ℕ} : w ∈ carrierT n D {v} ↔ v ∈ supp n D w := by
  simp only [carrierT, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, u, hu⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hu
    exact hu.2 ▸ hu.1
  · intro h
    exact ⟨sem_supp_lt h, v, Finset.mem_inter.mpr ⟨h, Finset.mem_singleton_self v⟩⟩

theorem sem_mem_exit1 {v : Fin n} {e : ℕ × Bool} : e ∈ exitArcs n D (carrierT n D {v}) ↔
    e.1 < D.length ∧ v ∈ supp n D (src D e) ∧ v ∉ supp n D (n + e.1) := by
  simp only [exitArcs, arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, sem_mem_carrier1]

theorem sem_inelig_surplus {v : Fin n} (hv : v ∈ ineligSet n D) :
    surplusOn D (carrierT n D {v}) = 0 := by
  unfold surplusOn
  refine Finset.sum_eq_zero (fun w hw => ?_)
  have := mem_ineligSet.mp hv w (sem_mem_carrier1.mp hw)
  omega

theorem sem_first_mask (hS : Strict n D) (T M : Finset (Fin n)) (hM : 2 ≤ M.card) (w : ℕ)
    (hw : supp n D w ∩ T = M) :
    ∃ j, j < D.length ∧ n + j ≤ w ∧ supp n D (n + j) ∩ T = M ∧
      j ∈ merges n D (carrierT n D T) ∧ (∀ u, u < n + j → supp n D u ∩ T ≠ M) ∧
      ((tag D j = true ∧ M ⊂ supp n D (opA D j) ∩ T ∧ M ⊂ supp n D (opB D j) ∩ T) ∨
        (tag D j = false ∧ supp n D (opA D j) ∩ T ⊂ M ∧ supp n D (opB D j) ∩ T ⊂ M ∧
          (supp n D (opA D j) ∩ T) ∪ (supp n D (opB D j) ∩ T) = M ∧
          (supp n D (opA D j) ∩ T).Nonempty ∧ (supp n D (opB D j) ∩ T).Nonempty)) := by
  classical
  have hex : ∃ u, supp n D u ∩ T = M := ⟨w, hw⟩
  have hle : Nat.find hex ≤ w := Nat.find_min' hex hw
  have hmin : ∀ u, u < Nat.find hex → supp n D u ∩ T ≠ M := fun u hu => Nat.find_min hex hu
  have hspec := Nat.find_spec hex
  generalize Nat.find hex = f at hle hmin hspec
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  have hmem : ∀ {u : ℕ}, (supp n D u ∩ T).Nonempty → u ∈ carrierT n D T := by
    intro u hu
    obtain ⟨v, hv⟩ := hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (sem_supp_lt (Finset.mem_inter.mp hv).1), v, hv⟩
  have hflt : f < n + D.length := by
    obtain ⟨v, hv⟩ := hMne
    rw [← hspec] at hv
    exact sem_supp_lt (Finset.mem_inter.mp hv).1
  have hfn : n ≤ f := by
    by_contra hc
    have hc' : f < n := by omega
    have hs : supp n D f = {⟨f, hc'⟩} := supp_input D ⟨f, hc'⟩
    have h1 : M.card ≤ 1 := by
      rw [← hspec, hs]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
    omega
  obtain ⟨j, rfl⟩ : ∃ j, f = n + j := ⟨f - n, by omega⟩
  have hj : j < D.length := by omega
  obtain ⟨ha, hb, -⟩ := hS j hj
  have hna := hmin _ ha
  have hnb := hmin _ hb
  refine ⟨j, hj, hle, hspec, ?_, hmin, ?_⟩
  · have hAB : (supp n D (opA D j) ∩ T).Nonempty ∧ (supp n D (opB D j) ∩ T).Nonempty := by
      cases ht : tag D j
      · rw [sem_supp_or hS hj ht, Finset.union_inter_distrib_right] at hspec
        constructor
        · rw [Finset.nonempty_iff_ne_empty]
          intro he
          rw [he, Finset.empty_union] at hspec
          exact hnb hspec
        · rw [Finset.nonempty_iff_ne_empty]
          intro he
          rw [he, Finset.union_empty] at hspec
          exact hna hspec
      · rw [sem_supp_and hS hj ht] at hspec
        obtain ⟨v, hv⟩ := hMne
        rw [← hspec] at hv
        simp only [Finset.mem_inter] at hv
        exact ⟨⟨v, Finset.mem_inter.mpr ⟨hv.1.1, hv.2⟩⟩, ⟨v, Finset.mem_inter.mpr ⟨hv.1.2, hv.2⟩⟩⟩
    rw [merges, Finset.mem_filter, Finset.mem_range]
    exact ⟨hj, hmem (by rw [hspec]; exact hMne), hmem hAB.1, hmem hAB.2⟩
  · cases ht : tag D j
    · right
      rw [sem_supp_or hS hj ht, Finset.union_inter_distrib_right] at hspec
      have hsa : supp n D (opA D j) ∩ T ⊆ M := by rw [← hspec]; exact Finset.subset_union_left
      have hsb : supp n D (opB D j) ∩ T ⊆ M := by rw [← hspec]; exact Finset.subset_union_right
      refine ⟨rfl, Finset.ssubset_iff_subset_ne.mpr ⟨hsa, hna⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨hsb, hnb⟩, hspec, ?_, ?_⟩
      · rw [Finset.nonempty_iff_ne_empty]
        intro he
        rw [he, Finset.empty_union] at hspec
        exact hnb hspec
      · rw [Finset.nonempty_iff_ne_empty]
        intro he
        rw [he, Finset.union_empty] at hspec
        exact hna hspec
    · left
      rw [sem_supp_and hS hj ht] at hspec
      have hsa : M ⊆ supp n D (opA D j) ∩ T := by
        rw [← hspec]
        intro v hv
        simp only [Finset.mem_inter] at hv ⊢
        exact ⟨hv.1.1, hv.2⟩
      have hsb : M ⊆ supp n D (opB D j) ∩ T := by
        rw [← hspec]
        intro v hv
        simp only [Finset.mem_inter] at hv ⊢
        exact ⟨hv.1.2, hv.2⟩
      exact ⟨rfl, Finset.ssubset_iff_subset_ne.mpr ⟨hsa, Ne.symm hna⟩,
        Finset.ssubset_iff_subset_ne.mpr ⟨hsb, Ne.symm hnb⟩⟩

end SemCore

section SemCodes

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

end SemCodes

section SemArms

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem sem_rtg_le (hS : Strict n D) {R : ℕ → ℕ → Prop} (hR : ∀ a b, R a b → sem_step n D a b)
    {a b : ℕ} (h : Relation.ReflTransGen R a b) : a ≤ b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (le_of_lt (sem_step_lt hS (hR _ _ hbc)))

end SemArms

section SemPaths

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem sem_ind_single (a : Fin n) : sem_ind ({a} : Finset (Fin n)) = single a := by
  funext k; simp [sem_ind, single]

theorem sem_val_gate_src (hS : Strict n D) (x : Fin n → Bool) {j : ℕ} (hj : j < D.length)
    (s : Bool) : val D x (n + j) =
      gop (tag D j) (val D x (src D (j, s))) (val D x (src D (j, !s))) := by
  rw [val_gate hS x j hj]
  cases s
  · simp [src]
  · cases tag D j <;> simp [src, Bool.and_comm, Bool.or_comm]

theorem sem_chain_dom_at (hS : Strict n D) {v b t : ℕ} (h : sem_Chain n D v b) (hbt : b ≤ t) :
    b = v ∨ ¬ Relation.ReflTransGen (fun a c => sem_step n D a c ∧ c ≠ b) v t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head a c hstep hrest ih =>
    by_cases hba : b = a
    · exact Or.inl hba
    · right
      intro hp
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c', hs, hrest'⟩
      · have h1 := sem_step_lt hS hstep.1
        have h2 := sem_rtg_le hS (fun _ _ hab => hab.1) hrest
        omega
      · have hcc : c = c' := sem_step_unique hstep.1 hs.1 hstep.2
        subst hcc
        rcases ih with rfl | ih
        · exact hs.2 rfl
        · exact ih hrest'

theorem sem_dom_eq_at (hS : Strict n D) (x y : Fin n → Bool) (v : Fin n)
    (hxy : ∀ k, k ≠ v → x k = y k) (b t : ℕ)
    (hdom : b = v.val ∨ ¬ Relation.ReflTransGen (fun a c => sem_step n D a c ∧ c ≠ b) v.val t)
    (hb : val D x b = val D y b) : val D x t = val D y t := by
  by_contra hne
  rcases hdom with rfl | hdom
  · rw [val_input D x _ v.isLt, val_input D y _ v.isLt] at hb
    have hxy2 : x = y := by
      funext k
      by_cases hk : k = v
      · rw [hk]; exact hb
      · exact hxy k hk
    exact hne (by rw [hxy2])
  · exact hdom (sem_rtg_mono
      (fun a c h => ⟨h.1, fun hc => h.2 (by rw [hc]; exact hb)⟩)
      (sem_changed_path hS x y v hxy _ hne))

theorem sem_chain_fork (hS : Strict n D) {a c q : ℕ} (hc : sem_Chain n D a c)
    (hq : Relation.ReflTransGen (sem_step n D) a q) :
    Relation.ReflTransGen (sem_step n D) c q ∨ (sem_Chain n D q c ∧ q ≠ c) := by
  revert hq
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hq => Or.inl hq
  | @head a a' hstep hrest ih =>
    intro hq
    rcases Relation.ReflTransGen.cases_head hq with heq | ⟨a'', hs, hrest'⟩
    · right
      have h1 := sem_step_lt hS hstep.1
      have h2 := sem_rtg_le hS (fun _ _ hab => hab.1) hrest
      refine ⟨?_, by omega⟩
      rw [← heq]
      exact Relation.ReflTransGen.head hstep hrest
    · have hcc : a' = a'' := sem_step_unique hstep.1 hs hstep.2
      subst hcc
      exact ih hrest'

theorem sem_sibling_indep (hS : Strict n D) (v : Fin n) {j : ℕ} (hj : j < D.length) (s : Bool)
    (hch : sem_Chain n D v.val (src D (j, !s))) (hf : fanout D (src D (j, !s)) = 1)
    (x y : Fin n → Bool) (hxy : ∀ k, k ≠ v → x k = y k) :
    val D x (src D (j, s)) = val D y (src D (j, s)) := by
  by_contra hne
  have hp : Relation.ReflTransGen (sem_step n D) v.val (src D (j, s)) :=
    sem_rtg_mono (fun _ _ h => h.1) (sem_changed_path hS x y v hxy _ hne)
  have hstepc : sem_step n D (src D (j, !s)) (n + j) := sem_step_src hj (!s)
  have hstepq : sem_step n D (src D (j, s)) (n + j) := sem_step_src hj s
  have hlt1 := sem_src_lt hS hj s
  have hlt2 := sem_src_lt hS hj (!s)
  rcases sem_chain_fork hS hch hp with h1 | ⟨h1, h2⟩
  · rcases Relation.ReflTransGen.cases_head h1 with heq | ⟨c', hs, hrest⟩
    · exact sem_src_ne hS hj s heq.symm
    · have hcc : n + j = c' := sem_step_unique hstepc hs hf
      subst hcc
      have := sem_rtg_le hS (fun _ _ h => h) hrest
      omega
  · rcases Relation.ReflTransGen.cases_head h1 with heq | ⟨q', hs, hrest⟩
    · exact h2 heq
    · have hcc : n + j = q' := sem_step_unique hstepq hs.1 hs.2
      subst hcc
      have := sem_rtg_le hS (fun _ _ h => h.1) hrest
      omega

theorem sem_factor (hS : Strict n D) (i : Fin n) (w : ℕ) (hch : sem_Chain n D i.val w)
    (Bs N : Finset (Fin n)) (hN : N ⊆ Bs)
    (h0 : val D (sem_ins i (sem_ind (Bs \ N))) w = false)
    (h1 : ∀ a ∈ N, val D (sem_ins i (sem_ind {a})) w = true)
    (hz : ∀ a ∈ N, val D (sem_ind {a}) w = false) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ w ∧
      sem_Chain n D i.val (src D (j, !s)) ∧ supp n D (src D (j, s)) ∩ Bs = N := by
  have hJ : ∀ c, sem_Chain n D i.val c → (val D (sem_ins i (sem_ind (Bs \ N))) c = true ∨
      ∃ j s, j < D.length ∧ tag D j = true ∧ n + j ≤ c ∧ sem_Chain n D i.val (src D (j, !s)) ∧
        fanout D (src D (j, !s)) = 1 ∧ val D (sem_ind (Bs \ N)) (src D (j, s)) = false) := by
    intro c hc
    induction hc with
    | refl => left; rw [val_input D _ _ i.isLt]; exact sem_ins_self i _
    | tail hab hbc ih =>
      obtain ⟨j, s, hj, rfl, rfl⟩ := sem_step_iff.mp hbc.1
      have hlt := sem_src_lt hS hj s
      rcases ih with hy | ⟨j', s', hj', ht', hle, hc', hf', hv'⟩
      · cases ht : tag D j
        · left
          rw [sem_val_gate_src hS _ hj s, ht, gop_false, hy]
          rfl
        · by_cases hq : val D (sem_ins i (sem_ind (Bs \ N))) (src D (j, !s)) = true
          · left
            rw [sem_val_gate_src hS _ hj s, ht, gop_true, hy, hq]
            rfl
          · right
            refine ⟨j, !s, hj, ht, le_refl _, by rw [Bool.not_not]; exact hab,
              by rw [Bool.not_not]; exact hbc.2, ?_⟩
            by_contra hc2
            rw [Bool.not_eq_false] at hc2
            exact hq (val_mono hS _ _ (sem_ins_ge i _) _ hc2)
      · right
        exact ⟨j', s', hj', ht', by omega, hc', hf', hv'⟩
  rcases hJ w hch with hy | ⟨j, s, hj, ht, hle, hc, hf, hv⟩
  · rw [h0] at hy
    exact absurd hy Bool.false_ne_true
  · refine ⟨j, s, hj, ht, hle, hc, ?_⟩
    have hchg : sem_Chain n D i.val (n + j) :=
      Relation.ReflTransGen.tail hc ⟨sem_step_src hj (!s), hf⟩
    ext a
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨ha1, ha2⟩
      by_contra haN
      have := sem_val_of_supp hS ha1 (x := sem_ind (Bs \ N))
        (by simp [sem_ind, ha2, haN])
      rw [hv] at this
      exact Bool.false_ne_true this
    · intro haN
      refine ⟨?_, hN haN⟩
      have hgne : val D (sem_ind {a}) (n + j) ≠ val D (sem_ins i (sem_ind {a})) (n + j) := by
        intro heq
        have h2 := sem_dom_eq_at hS _ _ i (sem_ins_agree i (sem_ind {a})) (n + j) w
          (sem_chain_dom_at hS hchg hle) heq
        rw [hz a haN, h1 a haN] at h2
        exact Bool.false_ne_true h2
      have hgy : val D (sem_ins i (sem_ind {a})) (n + j) = true := by
        by_contra hc2
        rw [Bool.not_eq_true] at hc2
        apply hgne
        rw [hc2]
        by_contra hc3
        rw [Bool.not_eq_false] at hc3
        rw [val_mono hS _ _ (sem_ins_ge i _) _ hc3] at hc2
        exact Bool.noConfusion hc2
      rw [sem_val_gate_src hS _ hj s, ht, gop_true, Bool.and_eq_true] at hgy
      have hind := sem_sibling_indep hS i hj s hc hf _ _ (sem_ins_agree i (sem_ind {a}))
      rw [hgy.1, sem_ind_single] at hind
      exact mem_supp.mpr hind

theorem sem_path_chain {a t : ℕ} (hp : Relation.ReflTransGen (sem_step n D) a t) :
    sem_Chain n D a t ∨ ∃ b, sem_Chain n D a b ∧ 2 ≤ fanout D b := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @head a a' hstep _ ih =>
    by_cases hf : fanout D a = 1
    · rcases ih with h1 | ⟨b, h1, h2⟩
      · exact Or.inl (Relation.ReflTransGen.head ⟨hstep, hf⟩ h1)
      · exact Or.inr ⟨b, Relation.ReflTransGen.head ⟨hstep, hf⟩ h1, h2⟩
    · have := sem_step_fanout hstep
      exact Or.inr ⟨a, Relation.ReflTransGen.refl, by omega⟩

theorem sem_bzero_mem (hS : Strict n D) {b : ℕ} (hf : 2 ≤ fanout D b) (he : supp n D b = ∅) :
    b ∈ (inner n D).filter (fun w => ¬ (supp n D w).Nonempty) :=
  Finset.mem_filter.mpr ⟨sb_mem_inner.mpr (lt_of_fanout_pos hS (w := b) (by omega)),
    by rw [he]; exact Finset.not_nonempty_empty⟩

theorem sem_bzero_branch (hS : Strict n D) (hB0 : Bzero n D = 0) {b : ℕ} (hf : 2 ≤ fanout D b) :
    (supp n D b).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have h1 : fanout D b - 1 ≤ ∑ w ∈ (inner n D).filter (fun w => ¬ (supp n D w).Nonempty),
      (fanout D w - 1) :=
    Finset.single_le_sum (f := fun w => fanout D w - 1) (fun _ _ => Nat.zero_le _)
      (sem_bzero_mem hS hf hne)
  unfold Bzero surplusOn at hB0
  omega

end SemPaths

section SemDiff

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

end SemDiff

def sup_Occ (n : ℕ) (D : Dag) (P M : Finset (Fin n)) : Prop := ∃ w, supp n D w ∩ P = M

def sup_big (n : ℕ) (D : Dag) (P : Finset (Fin n)) : Finset ℕ :=
  (merges n D (carrierT n D P)).filter (fun j => 2 ≤ (supp n D (n + j) ∩ P).card)

section SupMask

variable {n : ℕ} {D : Dag}

theorem sup_mem_carrier {P : Finset (Fin n)} {w : ℕ} :
    w ∈ carrierT n D P ↔ (supp n D w ∩ P).Nonempty := by
  simp only [carrierT, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨v, hv⟩ := h
    exact ⟨sem_supp_lt (Finset.mem_inter.mp hv).1, v, hv⟩

theorem sup_occ_big (hS : Strict n D) {P M : Finset (Fin n)} (hM : 2 ≤ M.card)
    (h : sup_Occ n D P M) : ∃ j ∈ sup_big n D P, supp n D (n + j) ∩ P = M := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨j, -, -, hj, hmer, -, -⟩ := sem_first_mask hS P M hM w hw
  exact ⟨j, Finset.mem_filter.mpr ⟨hmer, by rw [hj]; exact hM⟩, hj⟩

theorem sup_card_le_big (hS : Strict n D) (P : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hF : ∀ M ∈ F, 2 ≤ M.card ∧ sup_Occ n D P M) : F.card ≤ (sup_big n D P).card := by
  have hsub : F ⊆ (sup_big n D P).image (fun j => supp n D (n + j) ∩ P) := by
    intro M hM
    obtain ⟨j, hj, hjM⟩ := sup_occ_big hS (hF M hM).1 (hF M hM).2
    exact Finset.mem_image.mpr ⟨j, hj, hjM⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end SupMask

section K4Generic

variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

theorem k4_mem_carrier {T : Finset (Fin n)} {w : ℕ} :
    w ∈ carrierT n D T ↔ (supp n D w ∩ T).Nonempty := by
  simp only [carrierT, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨v, hv⟩
  exact sem_supp_lt (Finset.mem_inter.mp hv).1

theorem k4_mem_exit {T : Finset (Fin n)} {e : ℕ × Bool} : e ∈ exitArcs n D (carrierT n D T) ↔
    e.1 < D.length ∧ (supp n D (src D e) ∩ T).Nonempty ∧
      ¬ (supp n D (n + e.1) ∩ T).Nonempty := by
  simp only [exitArcs, arcs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, k4_mem_carrier]

def k4_Pos (n : ℕ) (G : Fin n → Fin n → Prop) (D : Dag) (pos : Fin n → ℕ × Bool) : Prop :=
  (∀ i ∈ ineligSet n D, (pos i).1 < D.length ∧ supp n D (n + (pos i).1) = ∅ ∧
    (∀ a, G i a → a ∈ supp n D (src D (pos i))) ∧
    supp n D (src D ((pos i).1, !(pos i).2)) = {i}) ∧
  ∀ i ∈ ineligSet n D, ∀ i' ∈ ineligSet n D, pos i = pos i' → i = i'

theorem k4_pos_exit {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) {i a : Fin n}
    {T : Finset (Fin n)} (hi : i ∈ ineligSet n D) (hia : G i a) (haT : a ∈ T) :
    pos i ∈ exitArcs n D (carrierT n D T) := by
  obtain ⟨h1, h2, h3, -⟩ := hpos.1 i hi
  rw [k4_mem_exit]
  refine ⟨h1, ⟨a, Finset.mem_inter.mpr ⟨h3 a hia, haT⟩⟩, ?_⟩
  rw [h2, Finset.empty_inter]
  exact Finset.not_nonempty_empty

theorem k4_exits_ge {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos) (T J : Finset (Fin n))
    (hJ : ∀ i ∈ J, i ∈ ineligSet n D ∧ ∃ a ∈ T, G i a) :
    J.image pos ⊆ exitArcs n D (carrierT n D T) ∧ (J.image pos).card = J.card := by
  constructor
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hi1, a, haT, hia⟩ := hJ i hi
    exact k4_pos_exit hpos hi1 hia haT
  · exact Finset.card_image_of_injOn
      (fun i hi i' hi' he => hpos.2 i (hJ i hi).1 i' (hJ i' hi').1 he)

end K4Generic

end SourceDAG

namespace ProjectiveSliceGivenTests

def positives : List Nat := [65, 80, 129, 130, 160, 257, 260, 514, 520, 1026, 1028, 2052, 2056, 2064, 4097, 4104, 8208, 8224, 16386, 16400, 32772, 32800, 65544, 65568]

def rows : List Nat := [71, 282, 564, 1128, 417, 1666]

def packed : List Nat := [281543717167105, 651160092454932, 985600698181675, 1267221783511097, 1760052214155338, 2305685010485361, 2692893580236939, 3537610689826982, 4523391793434826, 4875373125320963, 5790441807626534, 6265860495411532, 7110594856223088, 9081967958958530, 9346005670588934, 10437219664876067, 11264241484087890, 11968461732612741, 13569900619899585, 14115679579419397, 18022236323324712, 18269601219499016, 18692019943695382, 19501647178892338, 20698483063532672, 21472925960184992, 23672903176834307, 25907935866160450, 27597954511547904, 31556677642882593, 7654115080]

def negativeInput (t : Fin 153) (i : Fin 17) : Bool :=
  let y := (packed.getD (t.val / 5) 0 >>> (11 * (t.val % 5))) % 2048
  if i.val < 6 then decide (rows.getD i.val 0 &&& y = 0) else y.testBit (i.val - 6)

end ProjectiveSliceGivenTests

namespace ProjectiveSlicePartialFlow
open SourceDAG
variable {n : ℕ} {G : Fin n → Fin n → Prop} {D : Dag}

structure Observations {n : ℕ} (G : Fin n → Fin n → Prop) (D : Dag) : Prop where
  clear : supp n D (outW n D) = ∅
  edge : ∀ {u v}, G u v → val D (sem_two u v) (outW n D) = true
  distinguish : ∀ v u : Fin n, v ≠ u → ∃ x y : Fin n → Bool, x u = true ∧ y u = true ∧
    (∀ k, k ≠ v → x k = y k) ∧ val D x (outW n D) ≠ val D y (outW n D)

theorem partial_dom_pure (_hG : sem_Gr G) (hS : Strict n D) (hC : Observations G D)
    (v : Fin n) (b : ℕ) (hdom : sem_Dom n D b v.val) : supp n D b ⊆ {v} := by
  intro u hu
  rw [Finset.mem_singleton]
  by_contra huv
  obtain ⟨x, y, hx, hy, hagree, hne⟩ := hC.distinguish v u (Ne.symm huv)
  exact hne (sem_dom_eq hS x y v hagree b hdom
    ((sem_val_of_supp hS hu hx).trans (sem_val_of_supp hS hu hy).symm))

theorem partial_first_branch (hG : sem_Gr G) (hS : Strict n D) (hC : Observations G D) (v : Fin n)
    (hv : v ∈ eligSet n D) :
    ∃ b, 2 ≤ fanout D b ∧ supp n D b = {v} ∧ sem_Chain n D v.val b := by
  classical
  have hex : ∃ w, 2 ≤ fanout D w ∧ v ∈ supp n D w := mem_eligSet.mp hv
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hch : sem_Chain n D v.val (Nat.find hex) :=
    sem_carrier_chain hS v _ h2 (fun u hu huv => by
      have := Nat.find_min hex hu
      by_contra hc
      exact this ⟨by omega, huv⟩)
  exact ⟨Nat.find hex, h1, Finset.Subset.antisymm
    (partial_dom_pure hG hS hC v _ (sem_chain_dom hS hch)) (Finset.singleton_subset_iff.mpr h2), hch⟩

theorem partial_exists_firstBranch (hG : sem_Gr G) (hS : Strict n D) (hC : Observations G D) :
    ∃ b : Fin n → ℕ, sem_FirstBranch n D b := by
  classical
  have h : ∀ v : Fin n, ∃ b, v ∈ eligSet n D →
      2 ≤ fanout D b ∧ supp n D b = {v} ∧ sem_Chain n D v.val b := by
    intro v
    by_cases hv : v ∈ eligSet n D
    · obtain ⟨b, hb⟩ := partial_first_branch hG hS hC v hv
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose b hb using h
  exact ⟨b, fun v hv => hb v hv⟩

theorem partial_exists_pureBranch (hG : sem_Gr G) (hS : Strict n D) (hC : Observations G D) :
    ∃ b : Fin n → ℕ, PureBranch n D b := by
  obtain ⟨b, hb⟩ := partial_exists_firstBranch hG hS hC
  exact ⟨b, sem_firstBranch_pure hb⟩

theorem partial_inelig_pure (hG : sem_Gr G) (hS : Strict n D) (hC : Observations G D) {v : Fin n}
    (hv : v ∈ ineligSet n D) {w : ℕ} (hw : v ∈ supp n D w) : supp n D w = {v} :=
  Finset.Subset.antisymm (partial_dom_pure hG hS hC v w (sem_chain_dom hS (sem_inelig_chain hS hv hw)))
    (Finset.singleton_subset_iff.mpr hw)

theorem partial_joint_meeting (_hG : sem_Gr G) (hS : Strict n D) (hC : Observations G D)
    {u v : Fin n} (huv : G u v) :
    ∃ j, j < D.length ∧ tag D j = true ∧ val D (sem_two u v) (n + j) = true ∧
      u ∉ supp n D (n + j) ∧ v ∉ supp n D (n + j) ∧
      ∃ s : Bool, u ∈ supp n D (src D (j, s)) ∧ v ∉ supp n D (src D (j, s)) ∧
        v ∈ supp n D (src D (j, !s)) ∧ u ∉ supp n D (src D (j, !s)) := by
  classical
  have hex : ∃ w, val D (sem_two u v) w = true ∧ u ∉ supp n D w ∧ v ∉ supp n D w :=
    ⟨outW n D, hC.edge huv, by rw [hC.clear]; simp,
      by rw [hC.clear]; simp⟩
  obtain ⟨hw1, hw2, hw3⟩ := Nat.find_spec hex
  have hmin : ∀ a, a < Nat.find hex → val D (sem_two u v) a = true →
      u ∈ supp n D a ∨ v ∈ supp n D a := by
    intro a ha hva
    by_contra hc
    rw [not_or] at hc
    exact Nat.find_min hex ha ⟨hva, hc.1, hc.2⟩
  generalize Nat.find hex = w at hw1 hw2 hw3 hmin
  have hlt : w < n + D.length := by
    by_contra hc
    rw [val_ge D _ w (by omega)] at hw1
    exact Bool.false_ne_true hw1
  have hn : n ≤ w := by
    by_contra hc
    have hc' : w < n := by omega
    rw [val_input D _ w hc'] at hw1
    have hs : supp n D w = {⟨w, hc'⟩} := supp_input D ⟨w, hc'⟩
    rw [hs, Finset.mem_singleton] at hw2 hw3
    simp only [sem_two, Bool.or_eq_true, decide_eq_true_eq] at hw1
    rcases hw1 with h | h
    · exact hw2 h.symm
    · exact hw3 h.symm
  obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
  have hj : j < D.length := by omega
  obtain ⟨ha, hb, -⟩ := hS j hj
  have hval := hw1
  rw [val_gate hS _ j hj] at hw1
  rw [supp_gate hS j hj] at hw2 hw3
  cases ht : tag D j
  · exfalso
    rw [ht] at hw1 hw2 hw3
    simp only [gop_false, Bool.or_eq_true] at hw1
    simp only [Bool.false_eq_true, ite_false, Finset.mem_union, not_or] at hw2 hw3
    rcases hw1 with h | h
    · rcases hmin _ ha h with h' | h'
      · exact hw2.1 h'
      · exact hw3.1 h'
    · rcases hmin _ hb h with h' | h'
      · exact hw2.2 h'
      · exact hw3.2 h'
  · rw [ht] at hw1 hw2 hw3
    simp only [gop_true, Bool.and_eq_true] at hw1
    simp only [ite_true, Finset.mem_inter, not_and] at hw2 hw3
    have hsupp : u ∉ supp n D (n + j) ∧ v ∉ supp n D (n + j) := by
      rw [sem_supp_and hS hj ht]
      simp only [Finset.mem_inter, not_and]
      exact ⟨hw2, hw3⟩
    refine ⟨j, hj, ht, hval, hsupp.1, hsupp.2, ?_⟩
    rcases hmin _ ha hw1.1 with hA | hA
    · have hB : u ∉ supp n D (opB D j) := hw2 hA
      have hBv : v ∈ supp n D (opB D j) := (hmin _ hb hw1.2).resolve_left hB
      exact ⟨false, by simpa [src] using hA, by simpa [src] using fun h => hw3 h hBv,
        by simpa [src] using hBv, by simpa [src] using hB⟩
    · have hB : v ∉ supp n D (opB D j) := hw3 hA
      have hBu : u ∈ supp n D (opB D j) := (hmin _ hb hw1.2).resolve_right hB
      exact ⟨true, by simpa [src] using hBu, by simpa [src] using hB,
        by simpa [src] using hA, by simpa [src] using fun h => hw2 h hBu⟩

theorem partial_inelig_consumer (hG : sem_Gr G) (h : StrictLive n D) (hC : Observations G D)
    {v : Fin n} (hv : v ∈ ineligSet n D) :
    ∃ e : ℕ × Bool, e.1 < D.length ∧ tag D e.1 = true ∧ supp n D (src D e) = {v} ∧
      supp n D (n + e.1) = ∅ ∧ (∀ a, G v a → a ∈ supp n D (src D (e.1, !e.2))) ∧
      exitArcs n D (carrierT n D {v}) = {e} ∧ merges n D (carrierT n D {v}) = ∅ := by
  have hS := h.1
  have hfl := carrier_flow_union h {v} (by rw [hC.clear]; simp)
  rw [sem_inelig_surplus hv, Finset.card_singleton] at hfl
  have hmeet : ∀ a, G v a → ∃ j s, j < D.length ∧ tag D j = true ∧
      (j, s) ∈ exitArcs n D (carrierT n D {v}) ∧ a ∈ supp n D (src D (j, !s)) := by
    intro a hva
    obtain ⟨j, hj, ht, -, hju, -, s, h1, -, h3, -⟩ := partial_joint_meeting hG hS hC hva
    exact ⟨j, s, hj, ht, sem_mem_exit1.mpr ⟨hj, h1, hju⟩, h3⟩
  obtain ⟨a0, ha0, -⟩ := hG.2.2.2 v v
  obtain ⟨j0, s0, hj0, ht0, hm0, -⟩ := hmeet a0 ha0
  have hcard : (exitArcs n D (carrierT n D {v})).card = 1 := by
    have := Finset.card_pos.mpr ⟨_, hm0⟩
    omega
  have hmer : merges n D (carrierT n D {v}) = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  rw [he, Finset.mem_singleton] at hm0
  subst hm0
  have hsrc : supp n D (src D (j0, s0)) = {v} :=
    partial_inelig_pure hG hS hC hv
      (sem_mem_exit1.mp (by rw [he]; exact Finset.mem_singleton_self _)).2.1
  have hnot : v ∉ supp n D (n + j0) :=
    (sem_mem_exit1.mp (by rw [he]; exact Finset.mem_singleton_self _)).2.2
  refine ⟨(j0, s0), hj0, ht0, hsrc, ?_, ?_, he, hmer⟩
  · refine Finset.eq_empty_of_forall_notMem (fun x hx => ?_)
    have hx2 := sem_supp_and_sub hS hj0 ht0 s0 hx
    rw [hsrc, Finset.mem_singleton] at hx2
    exact hnot (hx2 ▸ hx)
  · intro a hva
    obtain ⟨j, s, -, -, hm, ha⟩ := hmeet a hva
    rw [he, Finset.mem_singleton] at hm
    rw [Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ha

theorem partial_elig_cover (hG : sem_Gr G) (h : StrictLive n D) (hC : Observations G D)
    {u v : Fin n} (huv : G u v) : u ∈ eligSet n D ∨ v ∈ eligSet n D := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨eu, -, -, -, -, hnu, hxu, -⟩ := partial_inelig_consumer hG h hC (sem_mem_inelig.mpr hc.1)
  obtain ⟨ev, -, -, hsv, -, -, hxv, -⟩ := partial_inelig_consumer hG h hC (sem_mem_inelig.mpr hc.2)
  obtain ⟨j, hj, -, -, hju, hjv, s, h1, -, h3, -⟩ := partial_joint_meeting hG h.1 hC huv
  have m1 : (j, s) ∈ exitArcs n D (carrierT n D {u}) := sem_mem_exit1.mpr ⟨hj, h1, hju⟩
  have m2 : (j, !s) ∈ exitArcs n D (carrierT n D {v}) := sem_mem_exit1.mpr ⟨hj, h3, hjv⟩
  rw [hxu, Finset.mem_singleton] at m1
  rw [hxv, Finset.mem_singleton] at m2
  subst m1
  subst m2
  obtain ⟨a, hua, hav⟩ := hG.2.2.2 u v
  have h5 : a ∈ supp n D (src D (j, !s)) := hnu a hua
  rw [hsv, Finset.mem_singleton] at h5
  exact hav h5

theorem partial_assigned (hG : sem_Gr G) (h : StrictLive n D) (hC : Observations G D) :
    ∃ pos : Fin n → ℕ × Bool, k4_Pos n G D pos := by
  classical
  have hex : ∀ i : Fin n, ∃ e : ℕ × Bool, i ∈ ineligSet n D → (e.1 < D.length ∧
      supp n D (n + e.1) = ∅ ∧ (∀ a, G i a → a ∈ supp n D (src D e)) ∧
      supp n D (src D (e.1, !e.2)) = {i}) := by
    intro i
    by_cases hi : i ∈ ineligSet n D
    · obtain ⟨e, h1, -, h3, h4, h5, -, -⟩ := partial_inelig_consumer hG h hC hi
      exact ⟨(e.1, !e.2), fun _ => ⟨h1, h4, h5, by simpa using h3⟩⟩
    · exact ⟨(0, false), fun hc => absurd hc hi⟩
  choose pos hpos using hex
  refine ⟨pos, hpos, fun i hi i' hi' he => ?_⟩
  have h1 := (hpos i hi).2.2.2
  rw [he, (hpos i' hi').2.2.2] at h1
  exact (Finset.singleton_injective h1).symm

theorem partial_branch_empty (hG : sem_Gr G) (hS : Strict n D) (hC : Observations G D) {i : Fin n}
    (hi : i ∈ ineligSet n D) {b : ℕ} (hch : sem_Chain n D i.val b) (hf : 2 ≤ fanout D b) :
    supp n D b = ∅ := by
  have hsub := partial_dom_pure hG hS hC i b (sem_chain_dom hS hch)
  refine Finset.eq_empty_of_forall_notMem (fun x hx => ?_)
  have h1 := hsub hx
  rw [Finset.mem_singleton] at h1
  have h2 := mem_ineligSet.mp hi b (h1 ▸ hx)
  omega

theorem partial_inelig_reach (hG : sem_Gr G) (h : StrictLive n D) (hC : Observations G D)
    {i : Fin n} (hi : i ∈ ineligSet n D) :
    sem_Chain n D i.val (outW n D) ∨
      ∃ b, sem_Chain n D i.val b ∧ 2 ≤ fanout D b ∧ supp n D b = ∅ := by
  have hlt : i.val < n + D.length := by have := i.isLt; omega
  have hp : Relation.ReflTransGen (sem_step n D) i.val (outW n D) := live_reaches_out h i.val hlt
  rcases sem_path_chain hp with h1 | ⟨b, h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨b, h1, h2, partial_branch_empty hG h.1 hC hi h1 h2⟩

theorem partial_budget (_hG : sem_Gr G) (h : StrictLive n D) (hC : Observations G D) (b : Fin n → ℕ)
    (hb : PureBranch n D b) (T : Finset (Fin n)) :
    (exitArcs n D (carrierT n D T)).card + (merges n D (carrierT n D T)).card +
      (eligSet n D).card ≤ 2 * T.card + Bplus n D := by
  have h1 := carrier_flow_union h T (by rw [hC.clear, Finset.empty_inter])
  have h2 := surplus_carrierT_le h.1 b hb T
  have h3 := Finset.card_le_card (Finset.inter_subset_left : T ∩ eligSet n D ⊆ T)
  omega

theorem partial_chain (hG : sem_Gr G) (h : StrictLive n D) (hC : Observations G D)
    (hB0 : Bzero n D = 0) {i : Fin n} (hi : i ∈ ineligSet n D) :
    sem_Chain n D i.val (outW n D) := by
  rcases partial_inelig_reach hG h hC hi with hc | ⟨b, _, hf, he⟩
  · exact hc
  · have hh := sem_bzero_branch h.1 hB0 hf
    rw [he] at hh
    exact absurd hh Finset.not_nonempty_empty

theorem partial_exposure (hS : Strict n D) (hC : Observations G D)
    (A : Finset (Fin n)) (x : Fin n)
    (h0 : val D (sem_ind A) (outW n D) = false)
    (h1 : val D (sem_ins x (sem_ind A)) (outW n D) = true) :
    ∃ j s, j < D.length ∧ tag D j = true ∧ x ∈ supp n D (src D (j, s)) ∧
      x ∉ supp n D (n + j) ∧ Disjoint (supp n D (src D (j, s))) A := by
  by_contra hcon
  have hmask : ∀ j s, j < D.length → tag D j = true → x ∈ supp n D (src D (j, s)) →
      x ∉ supp n D (n + j) → val D (sem_ind A) (src D (j, s)) = true ∧
        val D (sem_ins x (sem_ind A)) (src D (j, s)) = true := by
    intro j s hj ht h1 h2
    have hnd : ¬ Disjoint (supp n D (src D (j, s))) A :=
      fun hd => hcon ⟨j, s, hj, ht, h1, h2, hd⟩
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨a, ha1, ha2⟩ := hnd
    exact ⟨sem_val_of_supp hS ha1 (by simp [sem_ind, ha2]),
      sem_val_of_supp hS ha1 (by simp [sem_ins, sem_ind, ha2])⟩
  have key : ∀ w, x ∉ supp n D w → val D (sem_ind A) w = val D (sem_ins x (sem_ind A)) w := by
    intro w
    induction w using Nat.strong_induction_on with
    | _ w ih =>
      intro hw
      by_cases hn : w < n
      · rw [val_input D _ w hn, val_input D _ w hn]
        have hs : supp n D w = {⟨w, hn⟩} := supp_input D ⟨w, hn⟩
        rw [hs, Finset.mem_singleton] at hw
        exact sem_ins_agree x _ _ (fun hc => hw hc.symm)
      · by_cases hlt : w < n + D.length
        · obtain ⟨j, rfl⟩ : ∃ j, w = n + j := ⟨w - n, by omega⟩
          have hj : j < D.length := by omega
          obtain ⟨ha, hb, -⟩ := hS j hj
          rw [val_gate hS _ j hj, val_gate hS _ j hj]
          cases ht : tag D j
          · rw [sem_supp_or hS hj ht, Finset.mem_union, not_or] at hw
            rw [ih _ ha hw.1, ih _ hb hw.2]
          · have hw2 := hw
            rw [sem_supp_and hS hj ht, Finset.mem_inter, not_and] at hw2
            by_cases hxa : x ∈ supp n D (opA D j)
            · have h1 := hmask j false hj ht (by rw [sb_src_false]; exact hxa) hw
              rw [sb_src_false] at h1
              rw [ih _ hb (hw2 hxa), h1.1, h1.2]
            · by_cases hxb : x ∈ supp n D (opB D j)
              · have h1 := hmask j true hj ht (by rw [sb_src_true]; exact hxb) hw
                rw [sb_src_true] at h1
                rw [ih _ ha hxa, h1.1, h1.2]
              · rw [ih _ ha hxa, ih _ hb hxb]
        · rw [val_ge D _ w (by omega), val_ge D _ w (by omega)]
  have hout := key (outW n D) (by rw [hC.clear]; exact Finset.notMem_empty x)
  rw [← hout, h0] at h1
  contradiction

theorem partial_exits (hS : Strict n D) (hC : Observations G D)
    {pos : Fin n → ℕ × Bool} (hpos : k4_Pos n G D pos)
    (T J W : Finset (Fin n)) (hWT : W ⊆ T) (A : Fin n → Finset (Fin n))
    (hJ : ∀ i ∈ J, i ∈ ineligSet n D ∧ (∃ a ∈ T, G i a) ∧ ∀ f ∈ W, ∃ a ∈ A f, G i a)
    (hA : ∀ f ∈ W, val D (sem_ind (A f)) (outW n D) = false ∧ T.erase f ⊆ A f ∧
      val D (sem_ins f (sem_ind (A f))) (outW n D) = true) :
    J.card + W.card ≤ (exitArcs n D (carrierT n D T)).card := by
  classical
  obtain ⟨hsub, hcard⟩ := k4_exits_ge hpos T J (fun i hi => ⟨(hJ i hi).1, (hJ i hi).2.1⟩)
  have hex : ∀ f ∈ W, ∃ e : ℕ × Bool, e.1 < D.length ∧ tag D e.1 = true ∧
      f ∈ supp n D (src D e) ∧ f ∉ supp n D (n + e.1) ∧ Disjoint (supp n D (src D e)) (A f) := by
    intro f hf
    obtain ⟨j, s, h1, h2, h4, h5, h6⟩ := partial_exposure hS hC (A f) f (hA f hf).1 (hA f hf).2.2
    exact ⟨(j, s), h1, h2, h4, h5, h6⟩
  choose! w hw using hex
  have hinj : Set.InjOn w W := by
    intro f hf g hg hfg
    by_contra hne
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2 (hfg ▸ (hw g hg).2.2.1)
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => hne h.symm, hWT hg⟩))
  have hdis : Disjoint (J.image pos) (W.image w) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.1 he2
    obtain ⟨a, ha, hia⟩ := (hJ i hi).2.2 f hf
    exact Finset.disjoint_left.1 (hw f hf).2.2.2.2
      (hfe ▸ (hpos.1 i (hJ i hi).1).2.2.1 a hia) ha
  have hsub2 : W.image w ⊆ exitArcs n D (carrierT n D T) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨h1, h2, h4, h5, h6⟩ := hw f hf
    refine k4_mem_exit.2 ⟨h1, ⟨f, Finset.mem_inter.2 ⟨h4, hWT hf⟩⟩, ?_⟩
    rintro ⟨g, hg⟩
    rw [Finset.mem_inter] at hg
    have hgs : g ∈ supp n D (src D (w f)) := sem_supp_and_sub hS h1 h2 (w f).2 hg.1
    exact Finset.disjoint_left.1 h6 hgs
      ((hA f hf).2.1 (Finset.mem_erase.2 ⟨fun h => h5 (h ▸ hg.1), hg.2⟩))
  have := Finset.card_le_card (Finset.union_subset hsub hsub2)
  rw [Finset.card_union_of_disjoint hdis, hcard, Finset.card_image_of_injOn hinj] at this
  exact this

end ProjectiveSlicePartialFlow

namespace ProjectiveSliceIncidence
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity SourceDAG
open ProjectiveSlicePartialFlow ProjectiveSliceGivenTests

abbrev Label := Fin 17
def rowMasks : List ℕ := [4544, 18048, 36096, 72192, 26688, 106624, 17, 35, 5, 10, 6, 28, 9, 48, 18, 36, 40]
def Adj (u v : Label) : Prop := (rowMasks.getD u.val 0).testBit v.val = true
instance (u v : Label) : Decidable (Adj u v) := inferInstanceAs (Decidable (_ = true))
theorem graph : sem_Gr Adj :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def pick (i : Label) : Fin 153 := ([3,0,0,0,1,0,0,6,1,3,4,9,16,27,43,68,104] : List (Fin 153)).getD i.val 0
private theorem singleton_guard : ∀ i : Label, negativeInput (pick i) i = true := by decide +kernel

private def pairMask (u v : Label) : ℕ := 2^u.val ||| 2^v.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem pair_index : ∀ u v : Label, Adj u v →
  pairMask u v ∈ positives ∧ ∀ i : Label, (pairMask u v).testBit i.val = sem_two u v i := by
  decide +kernel

private def other (i : Label) : Label := if i=0 then 1 else 0
private theorem other_ne : ∀ i : Label, i ≠ other i := by decide +kernel

def negativeMasks : List ℕ := [110, 314, 362, 565, 1081, 1336, 1432, 1585, 1888, 2402, 2752, 2912, 2944, 3264, 3617, 3680, 4150, 4198, 4402, 4660, 4756, 5728, 5936, 6242, 6434, 7264, 7296, 8207, 8270, 8396, 8900, 9416, 9544, 9608, 9792, 10624, 10880, 11392, 11777, 12868, 12932, 14464, 14594, 16429, 16492, 16588, 16933, 17248, 17449, 17768, 18816, 18977, 19232, 19489, 21092, 21280, 21600, 21792, 22656, 22816, 23584, 24589, 24716, 24968, 25864, 28804, 28928, 29188, 32795, 33050, 33176, 33680, 33817, 33944, 33992, 35008, 35456, 37520, 37648, 37952, 38032, 38416, 38978, 39040, 40971, 41290, 42056, 42497, 43011, 43521, 45122, 45314, 45568, 47106, 49352, 49480, 49544, 49920, 50248, 51328, 51713, 57608, 57857, 58377, 65559, 66069, 66196, 66244, 66368, 66448, 66960, 67344, 67776, 67906, 67968, 68736, 69654, 69780, 70800, 70928, 73735, 74050, 74308, 75008, 75265, 75779, 76034, 76801, 77894, 78082, 82116, 82500, 84096, 84993, 86084, 86148, 87040, 90629, 91137, 94212, 98323, 98626, 99088, 99857, 100355, 100418, 102466, 102674, 103440, 114752, 115201, 115713, 116737]
def negative (j : Fin 153) : Finset Label :=
  Finset.univ.filter (fun i => (negativeMasks.getD j.val 0).testBit i.val = true)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem negative_data : ∀ (j : Fin 153) (i : Label),
  (negativeMasks.getD j.val 0).testBit i.val = negativeInput j i := by decide +kernel

theorem negative_eq (j : Fin 153) : sem_ind (negative j) = negativeInput j := by
  funext i
  simpa [sem_ind,negative] using negative_data j i

abbrev NegativeObs (D : Dag) := ∀ j : Fin 153, val D (sem_ind (negative j)) (outW 17 D) = false

private def nonedgeSlot (u z : Label) : Fin 153 :=
  let slots : List (List (Fin 153)) := [[3, 27, 3, 4, 3, 3, 0, 0, 0, 3, 4, 14, 0, 27, 43, 68, 104], [27, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 9, 16, 27, 0, 68, 104], [3, 0, 0, 0, 3, 0, 0, 20, 0, 3, 0, 0, 16, 27, 43, 0, 104], [4, 0, 0, 0, 1, 0, 0, 6, 1, 0, 4, 0, 0, 27, 43, 68, 0], [3, 1, 3, 1, 1, 1, 0, 6, 1, 3, 4, 0, 16, 0, 0, 68, 104], [3, 0, 0, 0, 1, 0, 0, 0, 1, 3, 4, 9, 16, 0, 43, 0, 0], [0, 0, 0, 0, 0, 0, 0, 10, 2, 8, 8, 9, 17, 28, 44, 74, 107], [0, 0, 20, 6, 6, 0, 10, 6, 6, 10, 6, 10, 20, 29, 45, 70, 106], [0, 1, 0, 1, 1, 1, 2, 6, 1, 8, 5, 9, 18, 32, 47, 69, 108], [3, 0, 3, 0, 3, 3, 8, 10, 8, 3, 7, 10, 19, 30, 46, 71, 105], [4, 0, 0, 4, 4, 4, 8, 6, 5, 7, 4, 13, 21, 31, 48, 72, 110], [14, 9, 0, 0, 0, 9, 9, 10, 9, 10, 13, 9, 23, 35, 50, 75, 112], [0, 16, 16, 0, 16, 16, 17, 20, 18, 19, 21, 23, 16, 39, 54, 77, 116], [27, 27, 27, 27, 0, 0, 28, 29, 32, 30, 31, 35, 39, 27, 61, 84, 120], [43, 0, 43, 43, 0, 43, 44, 45, 47, 46, 48, 50, 54, 61, 43, 94, 130], [68, 68, 0, 68, 68, 0, 74, 70, 69, 71, 72, 75, 77, 84, 94, 68, 140], [104, 104, 104, 0, 104, 0, 107, 106, 108, 105, 110, 112, 116, 120, 130, 140, 104]]
  (slots.getD u.val []).getD z.val 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem nonedge_data : ∀ u z : Label, ¬ Adj u z →
    negativeInput (nonedgeSlot u z) u = true ∧ negativeInput (nonedgeSlot u z) z = true := by decide +kernel

private theorem eval_mono (C : Circuit) (hm : Monotone2 C) (x y : Label → Bool)
    (hxy : ∀ k, x k = true → y k = true) (h : C.eval (List.ofFn x) = true) :
    C.eval (List.ofFn y) = true := by
  rcases exists_strict_of_monotone2 (n:=17) C hm with ⟨b,hb⟩ | ⟨i,hi⟩ | ⟨D,hd,_,_,he⟩
  · rw [hb] at h ⊢
    exact h
  · rw [hi] at h ⊢
    exact hxy i h
  · rw [← he] at h ⊢
    exact val_mono hd x y hxy _ h

theorem instance_dag (C : Circuit) (hm : Monotone2 C)
    (hp : ∀ p ∈ positives, C.eval (List.ofFn fun i : Label => p.testBit i.val) = true)
    (hn : ∀ j : Fin 153, C.eval (List.ofFn (negativeInput j)) = false) :
    ∃ D : Dag, StrictLive 17 D ∧ D.length ≤ C.size ∧ Observations Adj D ∧ NegativeObs D := by
  have pair (v u : Label) (hv : v ≠ u) : ∃ x y : Label → Bool, x u = true ∧ y u = true ∧
      (∀ k, k ≠ v → x k = y k) ∧ C.eval (List.ofFn x) = true ∧ C.eval (List.ofFn y) = false := by
    obtain ⟨z,hvz,huz⟩ := graph.2.2.1 v u hv
    let x := sem_two u z
    let y := sem_ins v x
    have hu : x u = true := by simp [x,sem_two]
    have hz : y u = true := by simp [y,sem_ins,hu]
    have he : C.eval (List.ofFn (sem_two v z)) = true := by
      obtain ⟨hmemb,hmask⟩ := pair_index v z hvz
      rw [← funext hmask]
      exact hp _ hmemb
    have yes : C.eval (List.ofFn y) = true := eval_mono C hm _ _ (by
      intro k hk
      simp only [sem_two,Bool.or_eq_true,decide_eq_true_eq] at hk
      rcases hk with rfl | rfl
      · exact sem_ins_self _ _
      · simp [y,x,sem_ins,sem_two]) he
    have no : C.eval (List.ofFn x) = false := by
      cases h : C.eval (List.ofFn x)
      · rfl
      · have d := nonedge_data u z huz
        have bad := eval_mono C hm x (negativeInput (nonedgeSlot u z)) (by
          intro k hk
          simp only [x,sem_two,Bool.or_eq_true,decide_eq_true_eq] at hk
          rcases hk with rfl | rfl
          · exact d.1
          · exact d.2) h
        rw [hn] at bad
        contradiction
    exact ⟨y,x,hz,hu,fun k h => (sem_ins_agree v x k h).symm,yes,no⟩
  obtain ⟨D,hsl,hs,hEq⟩ := normalize_strictLive (n:=17) C hm
    (by
      intro b
      obtain ⟨x,y,_,_,_,hx,hy⟩ := pair 0 1 (by decide)
      cases b
      · exact ⟨x, by rw [hx]; decide⟩
      · exact ⟨y, by rw [hy]; decide⟩)
    (by
      intro i
      obtain ⟨_,y,_,hu,_,_,hy⟩ := pair (other i) i (Ne.symm (other_ne i))
      exact ⟨y, by rw [hu,hy]; decide⟩)
    (by
      intro i
      obtain ⟨x,y,_,_,ha,hx,hy⟩ := pair i (other i) (other_ne i)
      exact ⟨x,y,ha, by rw [hx,hy]; decide⟩)
  refine ⟨D,hsl,hs,⟨?_,?_,?_⟩,fun j => by rw [negative_eq,hEq,hn]⟩
  · apply Finset.eq_empty_of_forall_notMem
    intro v hv
    have hh := sem_val_of_supp hsl.1 hv (singleton_guard v)
    rw [hEq,hn] at hh
    contradiction
  · intro u v huv
    obtain ⟨hmemb,hmask⟩ := pair_index u v huv
    rw [hEq,← funext hmask]
    exact hp _ hmemb
  · intro v u huv
    obtain ⟨x,y,hx,hy,ha,ht,hf⟩ := pair v u huv
    exact ⟨x,y,hx,hy,ha,by rw [hEq,hEq,ht,hf]; decide⟩

theorem positive_extension {D : Dag} (hs : Strict 17 D) (hc : Observations Adj D)
    {f a : Label} {A : Finset Label} (ha : a ∈ A) (hf : Adj f a) :
    val D (sem_ins f (sem_ind A)) (outW 17 D) = true := by
  apply val_mono hs (sem_two f a) _ _ _ (hc.edge hf)
  intro k hk
  simp only [sem_two, Bool.or_eq_true, decide_eq_true_eq] at hk
  rcases hk with rfl | rfl
  · exact sem_ins_self _ _
  · simp [sem_ins,sem_ind,ha]

end ProjectiveSliceIncidence

namespace ProjectiveSliceMerges
open SourceDAG
variable {n : ℕ} {D : Dag}

theorem merge_mono {U T : Finset (Fin n)} (h : U ⊆ T) :
    merges n D (carrierT n D U) ⊆ merges n D (carrierT n D T) := by
  have hc : carrierT n D U ⊆ carrierT n D T := by
    intro w hw
    obtain ⟨a,ha⟩ := sup_mem_carrier.mp hw
    exact sup_mem_carrier.mpr ⟨a,Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp ha).1,h (Finset.mem_inter.mp ha).2⟩⟩
  intro j hj
  obtain ⟨hj,hout,hl,hr⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj,hc hout,hc hl,hc hr⟩

theorem peel {T : Finset (Fin n)} (hs : Strict n D) (centre : Fin n)
    (hex : ∃ w, 2 ≤ (supp n D w ∩ T).card) :
    ∃ a ∈ T, a ≠ centre ∧ (merges n D (carrierT n D (T.erase a))).card <
      (merges n D (carrierT n D T)).card := by
  classical
  have hx := Nat.find_spec hex
  obtain ⟨j,hj,hjw,hm,hmer,_,_⟩ := sem_first_mask hs T _ hx (Nat.find hex) rfl
  have leOne (w : ℕ) (hw : w < n+j) : (supp n D w ∩ T).card ≤ 1 := by
    have hh := Nat.find_min hex (lt_of_lt_of_le hw hjw)
    omega
  have two : 1 < (supp n D (n+j) ∩ T).card := by rw [hm]; exact hx
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp two
  obtain ⟨v,hv,hne⟩ : ∃ v ∈ supp n D (n+j) ∩ T, v ≠ centre := by
    by_cases h : a = centre
    · exact ⟨b,hb,fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨ho,ht⟩ := Finset.mem_inter.mp hv
  obtain ⟨s,hp⟩ : ∃ s : Bool, v ∈ supp n D (src D (j,s)) := by
    cases tg : tag D j
    · rw [sem_supp_or hs hj tg,Finset.mem_union] at ho
      rcases ho with h | h
      · exact ⟨false,by simpa [src] using h⟩
      · exact ⟨true,by simpa [src] using h⟩
    · exact ⟨false,sem_supp_and_sub hs hj tg false ho⟩
  have zero : src D (j,s) ∉ carrierT n D (T.erase v) := by
    intro hh
    obtain ⟨u,hu⟩ := sup_mem_carrier.mp hh
    obtain ⟨hu1,hu2⟩ := Finset.mem_inter.mp hu
    obtain ⟨hne', huT⟩ := Finset.mem_erase.mp hu2
    exact hne' (Finset.card_le_one.mp (leOne _ (sem_src_lt hs hj s)) u
      (Finset.mem_inter.mpr ⟨hu1,huT⟩) v (Finset.mem_inter.mpr ⟨hp,ht⟩))
  have no : j ∉ merges n D (carrierT n D (T.erase v)) := by
    intro hh
    obtain ⟨_,_,hl,hr⟩ := Finset.mem_filter.mp hh
    cases s
    · exact zero (by simpa [src] using hl)
    · exact zero (by simpa [src] using hr)
  refine ⟨v,ht,hne,Finset.card_lt_card ?_⟩
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨merge_mono (Finset.erase_subset _ _),fun eq => no (eq ▸ hmer)⟩

theorem star (hs : Strict n D) (T : Finset (Fin n)) (c : Fin n) (hc : c ∈ T)
    (pairs : ∀ a ∈ T, a ≠ c → ∃ w, c ∈ supp n D w ∧ a ∈ supp n D w) :
    T.card ≤ (merges n D (carrierT n D T)).card + 1 := by
  classical
  generalize he : T.card = k
  induction k using Nat.strong_induction_on generalizing T with
  | _ k ih =>
    by_cases hk : k ≤ 1
    · omega
    obtain ⟨a,ha,hac⟩ : ∃ a ∈ T, a ≠ c := by
      by_contra! h
      have sub : T ⊆ {c} := fun a ha => Finset.mem_singleton.mpr (h a ha)
      have := Finset.card_le_card sub
      simp only [Finset.card_singleton] at this
      omega
    obtain ⟨w,hwc,hwa⟩ := pairs a ha hac
    have hex : ∃ w, 2 ≤ (supp n D w ∩ T).card :=
      ⟨w,Finset.one_lt_card.mpr ⟨a,Finset.mem_inter.mpr ⟨hwa,ha⟩,c,Finset.mem_inter.mpr ⟨hwc,hc⟩,hac⟩⟩
    obtain ⟨v,hv,hvc,hlt⟩ := peel hs c hex
    have card := Finset.card_erase_of_mem hv
    have hc' : c ∈ T.erase v := Finset.mem_erase.mpr ⟨Ne.symm hvc,hc⟩
    have hh := ih (T.erase v).card (by omega) (T.erase v) hc'
      (fun a ha hne => pairs a (Finset.mem_erase.mp ha).2 hne) rfl
    omega

end ProjectiveSliceMerges

namespace ProjectiveSliceIncidence
open SourceDAG ProjectiveSlicePartialFlow

def maskSet (m : ℕ) : Finset Label := Finset.univ.filter (fun v => m.testBit v.val = true)
def rows : Finset Label := maskSet 63
def pairColumns : Finset Label := maskSet 128832
def rowNeighbors (i : Label) : Finset Label := maskSet (rowMasks.getD i.val 0)
private def solo (i : Label) : Fin 153 := ([0,0,0,0,0,0,0,0,1,3,4,0,16,27,43,68,104] : List (Fin 153)).getD i.val 0

private theorem rows_card : rows.card = 6 := by decide +kernel
private theorem column_facts : ∀ i ∈ pairColumns, rowNeighbors i ⊆ rows ∧
    2 ≤ (rowNeighbors i).card ∧ (∀ a ∈ rowNeighbors i, Adj i a) := by decide +kernel
private theorem distinguish_columns : ∀ i ∈ pairColumns, ∀ j ∈ pairColumns,
    rowNeighbors i = rowNeighbors j → i=j := by decide +kernel
private theorem column_neighbor : ∀ i : Label, i ∉ rows → ∃ a ∈ rows, Adj i a := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem solo_data : ∀ i ∈ pairColumns, ∀ k : Label,
    sem_ins i (sem_ind (rows \ rowNeighbors i)) k = sem_ind (negative (solo i)) k := by decide +kernel

theorem elig_card (D : Dag) : (eligSet 17 D).card + (ineligSet 17 D).card = 17 := by
  have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (eligSet 17 D))
  simpa [ineligSet,Nat.add_comm] using hh

theorem size_surplus {D : Dag} (hl : StrictLive 17 D) (hs : D.length ≤ 28) : Bplus 17 D + Bzero 17 D ≤ 12 := by
  have h := surplus_identity hl
  rw [totalSurplus_split] at h
  omega

theorem tight_contradiction {D : Dag} (hl : StrictLive 17 D) (hs : D.length ≤ 28)
    (hc : Observations Adj D) (hn : NegativeObs D)
    (hb : 12 ≤ Bplus 17 D) (hr : rows ⊆ eligSet 17 D)
    (h8 : 8 ≤ (pairColumns ∩ ineligSet 17 D).card) : False := by
  have su := size_surplus hl hs
  have zero : Bzero 17 D = 0 := by omega
  obtain ⟨b,hb'⟩ := partial_exists_pureBranch graph hl.1 hc
  obtain ⟨pos,hpos⟩ := partial_assigned graph hl hc
  have flow := partial_budget graph hl hc b hb' rows
  have exit := k4_exits_ge hpos rows (ineligSet 17 D) (fun i hi => ⟨hi,
    column_neighbor i (fun hirow => sem_mem_inelig.mp hi (hr hirow))⟩)
  have ex := Finset.card_le_card exit.1
  rw [exit.2] at ex
  let S := pairColumns ∩ ineligSet 17 D
  have occ (i : Label) (h : i ∈ S) : sup_Occ 17 D rows (rowNeighbors i) := by
    obtain ⟨hp,hi⟩ := Finset.mem_inter.mp h
    obtain ⟨sub,_,adj⟩ := column_facts i hp
    have chain := partial_chain graph hl hc zero hi
    have hz (a : Label) : val D (sem_ind {a}) (outW 17 D) = false := by
      have funEq : sem_ind {a} = single a := by funext x; simp [sem_ind,single]
      rw [funEq]
      cases ha : val D (single a) (outW 17 D)
      · rfl
      · have bad := mem_supp.mpr ha
        rw [hc.clear] at bad
        exact absurd bad (Finset.notMem_empty _)
    have hpos' (a : Label) (ha : a ∈ rowNeighbors i) : val D (sem_ins i (sem_ind {a})) (outW 17 D) = true :=
      positive_extension hl.1 hc (Finset.mem_singleton_self a) (adj a ha)
    obtain ⟨j,s,_,_,_,_,eq⟩ := sem_factor hl.1 i (outW 17 D) chain rows (rowNeighbors i) sub
      (by rw [funext (solo_data i hp)]; exact hn (solo i)) hpos' (fun a _ => hz a)
    exact ⟨src D (j,s),eq⟩
  have count := sup_card_le_big hl.1 rows (S.image rowNeighbors) (by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨(column_facts i (Finset.mem_inter.mp hi).1).2.1,occ i hi⟩)
  have distinct : (S.image rowNeighbors).card = S.card := Finset.card_image_of_injOn
    (fun i hi j hj eq => distinguish_columns i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1 eq)
  rw [distinct] at count
  have big : (sup_big 17 D rows).card ≤ (merges 17 D (carrierT 17 D rows)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have total := elig_card D
  rw [rows_card] at flow
  change 8 ≤ S.card at h8
  omega

end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
open SourceDAG ProjectiveSlicePartialFlow ProjectiveSliceMerges

structure Pattern where
  t : ℕ
  j : ℕ
  centre : Label
  u : ℕ
  witnesses : List (Label × Fin 153)
  charge : ℕ
deriving Inhabited

def Pattern.W (p : Pattern) : Finset Label := (p.witnesses.map Prod.fst).toFinset
def Pattern.A (p : Pattern) (f : Label) : Finset Label := negative ((p.witnesses.lookup f).getD 0)
def touches (i : Label) (S : Finset Label) : Prop := ∃ a ∈ S, Adj i a
instance (i : Label) (S : Finset Label) : Decidable (touches i S) := by unfold touches; infer_instance

def Pattern.Valid (p : Pattern) : Prop :=
  p.W ⊆ maskSet p.t ∧ p.centre ∈ maskSet p.u ∧ maskSet p.u ⊆ maskSet p.t ∧
  (∀ i ∈ maskSet p.j, touches i (maskSet p.t) ∧ ∀ f ∈ p.W, touches i (p.A f)) ∧
  (∀ f ∈ p.W, (maskSet p.t).erase f ⊆ p.A f ∧ touches f (p.A f)) ∧
  (∀ a ∈ maskSet p.u, a ≠ p.centre → ∃ i ∈ maskSet p.j, Adj i p.centre ∧ Adj i a) ∧
  2 * (maskSet p.t).card + 1 + p.charge ≤ (maskSet p.j).card + p.W.card + (maskSet p.u).card
instance (p : Pattern) : Decidable p.Valid := by unfold Pattern.Valid; infer_instance

theorem charge_bound {D : Dag} (hl : StrictLive 17 D) (hc : Observations Adj D) (hn : NegativeObs D)
    {b : Label → ℕ} (hb : PureBranch 17 D b) {pos : Label → ℕ × Bool} (hpos : k4_Pos 17 Adj D pos)
    (p : Pattern) (hv : p.Valid) (hj : maskSet p.j ⊆ ineligSet 17 D) :
    (eligSet 17 D).card + p.charge ≤ Bplus 17 D := by
  obtain ⟨hwt,hcu,hut,ht,ha,hu,hcost⟩ := hv
  have ex := partial_exits hl.1 hc hpos (maskSet p.t) (maskSet p.j) p.W hwt p.A
    (fun i hi => ⟨hj hi,(ht i hi).1,(ht i hi).2⟩) (by
      intro f hf
      obtain ⟨hedge,a,hmem,hfa⟩ := ha f hf
      exact ⟨hn _,hedge,positive_extension hl.1 hc hmem hfa⟩)
  have st := star hl.1 (maskSet p.u) p.centre hcu (by
    intro a ha hne
    obtain ⟨i,hi,hic,hia⟩ := hu a ha hne
    have H := (hpos.1 i (hj hi)).2.2.1
    exact ⟨src D (pos i),H _ hic,H _ hia⟩)
  have inc : (merges 17 D (carrierT 17 D (maskSet p.u))).card ≤
    (merges 17 D (carrierT 17 D (maskSet p.t))).card := Finset.card_le_card (merge_mono hut)
  have flow := partial_budget graph hl hc b hb (maskSet p.t)
  omega

inductive CoverTree where
  | edge (u v : Label)
  | over
  | pay (p : ℕ) (saturated : Bool)
  | split (v : Label) (inside outside : CoverTree)
deriving Inhabited

def CoverTree.valid (patterns : Array Pattern) : CoverTree → Finset Label → Finset Label → Bool
  | .edge u v, i, _ => decide (u ∈ i ∧ v ∈ i ∧ Adj u v)
  | .over, _, e => decide (13 ≤ e.card)
  | .pay q sat, i, e =>
    let p := patterns[q]?.getD default
    decide (q < patterns.size ∧ maskSet p.j ⊆ i ∧
      (if sat then 12 ≤ e.card + p.charge ∧ rows ⊆ e ∧ 8 ≤ (pairColumns ∩ i).card
       else 13 ≤ e.card + p.charge))
  | .split v a b, i, e => a.valid patterns (insert v i) e && b.valid patterns i (insert v e)

theorem CoverTree.sound {D : Dag} (hl : StrictLive 17 D) (hs : D.length ≤ 28)
    (hc : Observations Adj D) (hn : NegativeObs D) (patterns : Array Pattern)
    (hp : ∀ q : ℕ, q < patterns.size → (patterns[q]?.getD default).Valid)
    (tree : CoverTree) (lo ex : Finset Label) (vfy : tree.valid patterns lo ex = true)
    (hlo : lo ⊆ ineligSet 17 D) (hex : ex ⊆ eligSet 17 D) : False := by
  obtain ⟨b,hb⟩ := partial_exists_pureBranch graph hl.1 hc
  obtain ⟨pos,hpos⟩ := partial_assigned graph hl hc
  have b12 := size_surplus hl hs
  have e12 := elig_le_Bplus hl.1 b hb
  induction tree generalizing lo ex with
  | edge u v =>
    obtain ⟨hu,hv,adj⟩ := of_decide_eq_true vfy
    rcases partial_elig_cover graph hl hc adj with hu' | hv'
    · exact sem_mem_inelig.mp (hlo hu) hu'
    · exact sem_mem_inelig.mp (hlo hv) hv'
  | over =>
    have h13 : 13 ≤ ex.card := of_decide_eq_true vfy
    have := Finset.card_le_card hex
    omega
  | pay q sat =>
    let p := patterns[q]?.getD default
    change decide (q < patterns.size ∧ maskSet p.j ⊆ lo ∧
      (if sat then 12 ≤ ex.card+p.charge ∧ rows ⊆ ex ∧ 8 ≤ (pairColumns ∩ lo).card
       else 13 ≤ ex.card+p.charge)) = true at vfy
    obtain ⟨hq,hj,hcst⟩ := of_decide_eq_true vfy
    have cost := charge_bound hl hc hn hb hpos p (hp q hq) (Finset.Subset.trans hj hlo)
    have count := Finset.card_le_card hex
    cases sat
    · simp only [Bool.false_eq_true,ite_false] at hcst
      omega
    · simp only [ite_true] at hcst
      obtain ⟨h12,hr,h8⟩ := hcst
      exact tight_contradiction hl hs hc hn (by omega) (Finset.Subset.trans hr hex)
        (h8.trans (Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl hlo)))
  | split v a b iha ihb =>
    simp only [CoverTree.valid, Bool.and_eq_true] at vfy
    obtain ⟨ha,hb'⟩ := vfy
    by_cases vi : v ∈ eligSet 17 D
    · exact ihb lo (insert v ex) hb' hlo (Finset.insert_subset_iff.mpr ⟨vi,hex⟩)
    · exact iha (insert v lo) ex ha (Finset.insert_subset_iff.mpr ⟨sem_mem_inelig.mpr vi,hlo⟩) hex

theorem join_checks {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  simp [ha,hb]

end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def book : Array Pattern := #[
  ⟨1,320,0,1,[(0,16)],1⟩,
  ⟨8,66048,3,8,[(3,16)],1⟩,
  ⟨2,17408,1,2,[(1,3)],1⟩,
  ⟨5,37120,0,5,[(0,0),(2,4)],2⟩,
  ⟨17,12352,0,17,[(0,1),(4,43)],2⟩,
  ⟨36,41984,2,36,[(2,1),(5,104)],2⟩,
  ⟨2,17024,1,2,[(1,4)],2⟩,
  ⟨8,71680,3,8,[(3,3)],2⟩,
  ⟨6,1792,1,6,[(1,43),(2,68)],2⟩,
  ⟨32,32896,5,32,[(5,27)],1⟩,
  ⟨48,90112,4,48,[(4,0),(5,68)],2⟩,
  ⟨16,10240,4,16,[(4,0)],1⟩,
  ⟨16,18496,4,16,[(4,27)],2⟩,
  ⟨8,4608,3,8,[(3,104)],1⟩,
  ⟨36,99328,2,36,[(2,1),(5,27)],2⟩,
  ⟨1,448,0,1,[(0,16)],2⟩,
  ⟨8,69632,3,8,[(3,3)],1⟩,
  ⟨32,73856,5,32,[(5,68)],2⟩,
  ⟨20,43328,2,20,[(2,4)],3⟩,
  ⟨6,19840,1,6,[(1,3)],3⟩,
  ⟨3,21184,0,3,[(0,1)],3⟩,
  ⟨12,101888,2,12,[(2,1)],3⟩,
  ⟨33,102784,0,33,[(0,0)],3⟩,
  ⟨9,4672,0,9,[(0,1),(3,104)],2⟩,
  ⟨16,24576,4,16,[(4,0)],1⟩,
  ⟨24,79936,3,24,[(3,3)],3⟩,
  ⟨34,58496,1,34,[(1,3)],3⟩,
  ⟨12,7936,2,12,[(2,68)],3⟩,
  ⟨24,92672,3,24,[(3,16)],3⟩,
  ⟨36,98560,2,36,[(2,4),(5,27)],2⟩,
  ⟨5,5376,0,5,[(0,0),(2,68)],2⟩,
  ⟨128,3,7,128,[(7,5)],1⟩,
  ⟨1,192,0,1,[(0,1)],1⟩,
  ⟨8,6656,3,8,[(3,104)],2⟩,
  ⟨3,6016,0,3,[(0,0)],3⟩,
  ⟨3,17856,0,3,[(0,16)],3⟩,
  ⟨12,104704,2,12,[(2,4)],3⟩,
  ⟨20,19776,2,20,[(2,68)],3⟩,
  ⟨20,60416,2,20,[(2,1)],3⟩,
  ⟨24,23104,3,24,[(3,104)],3⟩,
  ⟨33,41408,0,33,[(0,16)],3⟩,
  ⟨33,78016,0,33,[(0,1)],3⟩,
  ⟨34,90752,1,34,[(1,4)],3⟩,
  ⟨34,99968,1,34,[(1,43)],3⟩,
  ⟨36,43392,2,36,[(2,4)],3⟩,
  ⟨8,68096,3,8,[(3,16)],2⟩,
  ⟨2048,24,11,2048,[(11,17)],1⟩,
  ⟨48,43200,4,48,[(4,43)],3⟩,
  ⟨2,17536,1,2,[(1,3)],2⟩,
  ⟨4,34816,2,4,[(2,1)],1⟩,
  ⟨5,3520,0,5,[(0,16)],3⟩,
  ⟨10,7808,1,10,[(1,43)],3⟩,
  ⟨17,18880,0,17,[(0,16)],3⟩,
  ⟨18,19648,1,18,[(1,3)],3⟩,
  ⟨40,104576,3,40,[(3,3)],3⟩,
  ⟨9,7040,0,9,[(0,0)],3⟩,
  ⟨48,41024,4,48,[(4,43),(5,104)],2⟩,
  ⟨4,2304,2,4,[(2,4)],1⟩,
  ⟨128,33,7,128,[(7,28)],1⟩,
  ⟨16,26624,4,16,[(4,0)],2⟩,
  ⟨128,34,7,128,[(7,61)],1⟩,
  ⟨13,101312,2,13,[(2,4)],4⟩,
  ⟨25,96640,3,25,[(3,3)],4⟩,
  ⟨26,77504,3,26,[(3,16)],4⟩,
  ⟨28,24384,2,28,[(2,68)],4⟩,
  ⟨28,112960,2,28,[(2,4)],4⟩,
  ⟨28,126464,2,28,[(2,1)],4⟩,
  ⟨35,58816,0,35,[(0,16)],4⟩,
  ⟨35,94912,0,35,[(0,1)],4⟩,
  ⟨35,104320,0,35,[(0,0)],4⟩,
  ⟨42,64128,1,42,[(1,4)],4⟩,
  ⟨5,40384,0,5,[],4⟩,
  ⟨6,53120,1,6,[],4⟩,
  ⟨10,89728,1,10,[],4⟩,
  ⟨36,109952,2,36,[],4⟩,
  ⟨48,125120,4,48,[],4⟩,
  ⟨2,1664,1,2,[(1,43)],2⟩,
  ⟨7,22336,2,7,[(2,68)],3⟩,
  ⟨13,104192,0,13,[(0,0)],3⟩,
  ⟨21,58688,0,21,[(0,16)],3⟩,
  ⟨25,94784,0,25,[(0,1)],3⟩,
  ⟨28,48960,2,28,[(3,104)],5⟩,
  ⟨28,94016,4,28,[(2,68)],5⟩,
  ⟨28,121664,3,28,[(2,4)],5⟩,
  ⟨28,130112,4,28,[(2,1)],5⟩,
  ⟨28,130816,2,28,[(4,0)],6⟩,
  ⟨35,62400,0,35,[(1,4)],5⟩,
  ⟨35,79808,0,35,[(1,43)],5⟩,
  ⟨35,116672,1,35,[(0,16)],5⟩,
  ⟨35,128384,5,35,[(0,0)],5⟩,
  ⟨37,110912,2,37,[(2,4)],3⟩,
  ⟨38,124416,2,38,[(2,1)],3⟩,
  ⟨5,1344,0,5,[(0,16),(2,68)],2⟩,
  ⟨3,22464,0,3,[],4⟩,
  ⟨9,72640,0,9,[],4⟩,
  ⟨12,106240,2,12,[],4⟩,
  ⟨17,31168,0,17,[],4⟩,
  ⟨18,28352,1,18,[],4⟩,
  ⟨20,60736,2,20,[],4⟩,
  ⟨24,96832,3,24,[],4⟩,
  ⟨33,111040,0,33,[],4⟩,
  ⟨34,124544,1,34,[],4⟩,
  ⟨40,113280,3,40,[],4⟩,
  ⟨1,4288,0,1,[(0,1)],2⟩,
  ⟨16,16448,4,16,[(4,27)],1⟩,
  ⟨9,70272,0,9,[(0,0)],2⟩,
  ⟨7,40640,1,7,[(1,43)],4⟩,
  ⟨11,89280,0,11,[(0,1)],4⟩,
  ⟨14,117632,3,14,[(3,16)],4⟩,
  ⟨35,63168,1,35,[(0,1)],5⟩,
  ⟨37,81280,0,37,[(0,0)],4⟩,
  ⟨50,117440,1,50,[(1,4)],4⟩,
  ⟨1,384,0,1,[(0,0)],1⟩,
  ⟨2,1536,1,2,[(1,43)],1⟩,
  ⟨16,8256,4,16,[(4,43)],1⟩,
  ⟨6,19968,2,6,[(2,1)],2⟩,
  ⟨40,76416,3,40,[(3,16)],3⟩,
  ⟨7,52160,0,7,[(0,16)],4⟩,
  ⟨11,84928,1,11,[(1,4)],4⟩,
  ⟨14,121984,2,14,[(2,1)],4⟩,
  ⟨19,12224,0,19,[(0,16)],4⟩,
  ⟨19,32128,1,19,[(1,3)],4⟩,
  ⟨21,48320,4,21,[(4,43)],4⟩,
  ⟨28,65280,2,28,[(3,104)],5⟩,
  ⟨28,97600,4,28,[(2,68)],5⟩,
  ⟨28,98048,3,28,[(2,68)],5⟩,
  ⟨28,110400,2,28,[(3,16)],5⟩,
  ⟨28,114240,3,28,[(2,1)],5⟩,
  ⟨28,122176,2,28,[(3,3)],5⟩,
  ⟨28,122432,3,28,[(2,1)],5⟩,
  ⟨28,125760,4,28,[(2,4)],5⟩,
  ⟨28,129792,3,28,[(2,4)],5⟩,
  ⟨35,63424,0,35,[(5,104)],6⟩,
  ⟨38,93568,1,38,[(1,3)],4⟩,
  ⟨41,48000,0,41,[(0,0)],4⟩,
  ⟨49,117184,0,49,[(0,16)],4⟩,
  ⟨29,63296,0,29,[(3,104)],4⟩,
  ⟨36,41216,2,36,[(2,4),(5,104)],2⟩,
  ⟨2176,63,7,128,[],2⟩,
  ⟨7,57280,0,7,[],5⟩,
  ⟨11,90048,0,11,[],5⟩,
  ⟨13,106432,0,13,[],5⟩,
  ⟨14,122752,1,14,[],5⟩,
  ⟨19,32704,0,19,[],5⟩,
  ⟨21,64960,0,21,[],5⟩,
  ⟨22,61376,1,22,[],5⟩,
  ⟨25,97216,0,25,[],5⟩,
  ⟨26,97408,4,26,[],3⟩,
  ⟨26,97984,1,26,[],5⟩,
  ⟨28,48704,2,28,[],3⟩,
  ⟨28,64256,2,28,[],3⟩,
  ⟨28,64320,4,28,[],4⟩,
  ⟨28,65088,4,28,[],4⟩,
  ⟨28,77632,2,28,[],3⟩,
  ⟨28,81728,3,28,[],4⟩,
  ⟨28,97536,2,28,[],3⟩,
  ⟨28,117568,2,28,[],3⟩,
  ⟨28,118592,2,28,[],4⟩,
  ⟨28,121920,2,28,[],3⟩,
  ⟨28,130304,2,28,[],4⟩,
  ⟨35,46784,0,35,[],3⟩,
  ⟨35,47040,0,35,[],4⟩,
  ⟨35,62336,0,35,[],3⟩,
  ⟨35,63360,1,35,[],4⟩,
  ⟨35,75712,0,35,[],3⟩,
  ⟨35,92096,1,35,[],4⟩,
  ⟨35,95616,0,35,[],3⟩,
  ⟨35,95680,0,35,[],4⟩,
  ⟨35,96128,1,35,[],4⟩,
  ⟨35,108480,5,35,[],4⟩,
  ⟨35,112320,5,35,[],4⟩,
  ⟨35,115648,0,35,[],3⟩,
  ⟨35,119744,0,35,[],4⟩,
  ⟨35,120000,0,35,[],3⟩,
  ⟨35,120256,0,35,[],4⟩,
  ⟨35,120512,1,35,[],4⟩,
  ⟨35,123840,5,35,[],4⟩,
  ⟨35,127872,5,35,[],4⟩,
  ⟨35,128192,5,35,[],4⟩,
  ⟨37,114112,0,37,[],5⟩,
  ⟨38,126848,1,38,[],5⟩,
  ⟨41,113600,0,41,[],5⟩,
  ⟨42,130688,1,42,[],5⟩,
  ⟨44,114560,2,44,[],5⟩,
  ⟨49,129472,0,49,[],5⟩,
  ⟨50,126656,1,50,[],5⟩,
  ⟨52,126400,2,52,[],5⟩,
  ⟨56,129728,3,56,[],5⟩,
  ⟨1,4160,0,1,[(0,1)],1⟩,
  ⟨16,10304,4,16,[(4,43)],2⟩,
  ⟨5,6464,2,5,[(2,4)],2⟩,
  ⟨5,34176,0,5,[(0,0)],2⟩,
  ⟨17,24768,0,17,[(0,1)],2⟩,
  ⟨36,108544,2,36,[(2,1)],2⟩,
  ⟨7,38720,2,7,[(1,43)],3⟩,
  ⟨7,51008,2,7,[(0,16)],3⟩,
  ⟨7,54592,2,7,[(1,3)],3⟩,
  ⟨7,55040,2,7,[(0,0)],3⟩,
  ⟨11,71488,3,11,[(1,43)],3⟩,
  ⟨11,86848,3,11,[(1,4)],3⟩,
  ⟨11,87616,3,11,[(0,1)],3⟩,
  ⟨11,87808,3,11,[(0,0)],3⟩,
  ⟨19,26432,4,19,[(0,16)],3⟩,
  ⟨19,29504,4,19,[(1,4)],3⟩,
  ⟨19,30016,4,19,[(1,3)],3⟩,
  ⟨19,30272,4,19,[(0,1)],3⟩,
  ⟨28,98112,3,28,[(2,68)],6⟩,
  ⟨28,114496,2,28,[(4,43)],6⟩,
  ⟨28,122688,2,28,[(4,27)],6⟩,
  ⟨28,126784,2,28,[(3,16)],6⟩,
  ⟨28,129856,3,28,[(2,4)],6⟩,
  ⟨28,130368,2,28,[(3,3)],6⟩,
  ⟨28,130624,3,28,[(2,1)],6⟩,
  ⟨37,107840,2,37,[(0,16)],3⟩,
  ⟨37,111872,2,37,[(0,0)],3⟩,
  ⟨41,111168,3,41,[(0,1)],3⟩,
  ⟨41,111360,3,41,[(0,0)],3⟩,
  ⟨49,123200,4,49,[(0,16)],3⟩,
  ⟨49,127040,4,49,[(0,1)],3⟩,
  ⟨29,96064,0,29,[(2,68)],4⟩,
  ⟨29,112448,0,29,[(4,43)],4⟩,
  ⟨29,120640,0,29,[(4,27)],4⟩,
  ⟨29,127808,0,29,[(2,4)],4⟩,
  ⟨29,128320,0,29,[(3,3)],4⟩,
  ⟨30,124736,1,30,[(3,16)],4⟩,
  ⟨30,128576,1,30,[(2,1)],4⟩,
  ⟨30,128768,1,30,[(4,0)],4⟩]
theorem book_size : book.size = 227 := by rfl
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tags0 : ∀ q : Fin 30, (book[0 + q.val]?.getD default).Valid := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tags1 : ∀ q : Fin 30, (book[30 + q.val]?.getD default).Valid := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tags2 : ∀ q : Fin 30, (book[60 + q.val]?.getD default).Valid := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tags3 : ∀ q : Fin 30, (book[90 + q.val]?.getD default).Valid := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tags4 : ∀ q : Fin 30, (book[120 + q.val]?.getD default).Valid := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tags5 : ∀ q : Fin 30, (book[150 + q.val]?.getD default).Valid := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tags6 : ∀ q : Fin 30, (book[180 + q.val]?.getD default).Valid := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tags7 : ∀ q : Fin 17, (book[210 + q.val]?.getD default).Valid := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
theorem valid_book (q : ℕ) (hq : q < book.size) : (book[q]?.getD default).Valid := by
  rw [book_size] at hq
  by_cases hh0 : q < 30
  · have h := tags0 ⟨q-0,by omega⟩
    simpa only [show 0+(q-0)=q by omega] using h
  by_cases hh30 : q < 60
  · have h := tags1 ⟨q-30,by omega⟩
    simpa only [show 30+(q-30)=q by omega] using h
  by_cases hh60 : q < 90
  · have h := tags2 ⟨q-60,by omega⟩
    simpa only [show 60+(q-60)=q by omega] using h
  by_cases hh90 : q < 120
  · have h := tags3 ⟨q-90,by omega⟩
    simpa only [show 90+(q-90)=q by omega] using h
  by_cases hh120 : q < 150
  · have h := tags4 ⟨q-120,by omega⟩
    simpa only [show 120+(q-120)=q by omega] using h
  by_cases hh150 : q < 180
  · have h := tags5 ⟨q-150,by omega⟩
    simpa only [show 150+(q-150)=q by omega] using h
  by_cases hh180 : q < 210
  · have h := tags6 ⟨q-180,by omega⟩
    simpa only [show 180+(q-180)=q by omega] using h
  have h := tags7 ⟨q-210,by omega⟩
  simpa only [show 210+(q-210)=q by omega] using h
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part0 : CoverTree :=
  (.edge 0 6)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart0 : part0.valid book {6,0} ∅ = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part1 : CoverTree :=
  (.edge 0 7)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart1 : part1.valid book {7,0} {6} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part2 : CoverTree :=
  (.edge 0 8)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart2 : part2.valid book {8,0} {7,6} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part3 : CoverTree :=
  (.edge 0 12)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart3 : part3.valid book {12,0} {8,7,6} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part4 : CoverTree :=
  (.split 9 (.edge 1 9) (.split 10 (.edge 1 10) (.split 14 (.edge 1 14) (.split 2 (.split 11 (.edge 2 11) (.split 15 (.edge 2 15) (.split 3 (.split 16 (.edge 3 16) (.split 4 (.split 13 (.edge 4 13) (.split 5 (.pay 138 false) (.pay 31 false))) (.split 5 (.split 13 (.edge 5 13) (.pay 31 false)) (.pay 31 false)))) (.split 4 (.split 13 (.edge 4 13) (.split 5 (.split 16 (.edge 5 16) (.pay 31 false)) (.pay 31 false))) (.split 5 (.split 13 (.edge 5 13) (.pay 31 false)) (.pay 31 false)))))) (.split 3 (.split 11 (.edge 3 11) (.split 16 (.edge 3 16) (.split 4 (.split 13 (.edge 4 13) (.split 5 (.split 15 (.edge 5 15) (.pay 31 false)) (.pay 31 false))) (.split 5 (.split 13 (.edge 5 13) (.pay 31 false)) (.pay 31 false))))) (.split 4 (.split 11 (.edge 4 11) (.split 13 (.edge 4 13) (.split 5 (.split 15 (.edge 5 15) (.pay 31 false)) (.pay 31 false)))) (.split 5 (.split 13 (.edge 5 13) (.split 15 (.edge 5 15) (.pay 31 false))) (.split 11 (.split 13 (.split 15 (.split 16 (.pay 193 false) (.pay 11 false)) (.pay 11 false)) (.pay 31 false)) (.pay 31 false)))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart4 : part4.valid book {1,0} {12,8,7,6} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part5 : CoverTree :=
  (.split 2 (.split 10 (.edge 2 10) (.split 11 (.edge 2 11) (.split 15 (.edge 2 15) (.split 3 (.split 9 (.edge 3 9) (.split 16 (.edge 3 16) (.split 4 (.split 13 (.edge 4 13) (.split 14 (.edge 4 14) (.pay 46 false))) (.split 5 (.split 13 (.edge 5 13) (.pay 58 false)) (.split 13 (.split 14 (.pay 24 false) .over) .over))))) (.split 4 (.split 13 (.edge 4 13) (.split 14 (.edge 4 14) (.split 5 (.split 16 (.edge 5 16) (.pay 58 false)) (.split 9 (.split 16 (.pay 1 false) .over) .over)))) (.split 5 (.split 13 (.edge 5 13) (.split 16 (.edge 5 16) (.pay 58 false))) (.split 9 (.split 13 (.split 14 (.split 16 (.pay 10 false) (.pay 24 false)) (.split 16 (.pay 1 false) .over)) (.split 14 (.split 16 (.pay 1 false) .over) .over)) (.split 13 (.split 14 (.pay 24 false) .over) .over)))))))) (.split 3 (.split 9 (.edge 3 9) (.split 11 (.edge 3 11) (.split 16 (.edge 3 16) (.split 4 (.split 13 (.edge 4 13) (.split 14 (.edge 4 14) (.split 5 (.split 15 (.edge 5 15) (.pay 46 false)) (.pay 46 false)))) (.split 5 (.split 13 (.edge 5 13) (.split 15 (.edge 5 15) (.pay 58 false))) (.split 10 (.split 13 (.split 14 (.split 15 (.pay 5 false) (.pay 2 false)) (.split 15 (.pay 5 false) .over)) (.split 14 (.pay 2 false) .over)) (.split 13 (.split 14 (.pay 24 false) .over) .over))))))) (.split 4 (.split 11 (.edge 4 11) (.split 13 (.edge 4 13) (.split 14 (.edge 4 14) (.split 5 (.split 15 (.edge 5 15) (.split 16 (.edge 5 16) (.pay 58 false))) (.split 9 (.split 10 (.split 15 (.split 16 (.pay 14 false) (.pay 113 false)) (.pay 113 false)) (.split 15 (.split 16 (.pay 1 false) .over) .over)) (.split 10 (.split 15 (.split 16 (.pay 14 false) .over) .over) .over)))))) (.split 5 (.split 13 (.edge 5 13) (.split 15 (.edge 5 15) (.split 16 (.edge 5 16) (.split 9 (.split 10 (.split 11 (.split 14 (.pay 115 false) (.pay 58 false)) (.pay 58 false)) (.pay 58 false)) (.pay 58 false))))) (.split 9 (.split 10 (.split 11 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 66 false) (.pay 38 false)) (.split 16 (.pay 28 false) (.pay 59 false))) (.split 15 (.split 16 (.pay 21 false) (.pay 5 false)) (.split 16 (.pay 45 false) (.pay 11 false)))) (.split 14 (.split 15 (.split 16 (.pay 21 false) (.pay 115 false)) (.pay 115 false)) (.split 15 (.split 16 (.pay 21 false) (.pay 49 false)) (.pay 113 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 91 false) (.pay 5 false)) (.split 16 (.pay 10 false) (.pay 2 false))) (.split 15 (.pay 5 false) (.pay 113 false))) (.split 14 (.split 15 (.split 16 (.pay 14 false) (.pay 2 false)) (.pay 2 false)) (.pay 113 false)))) (.split 11 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 28 false) (.pay 59 false)) (.pay 59 false)) (.split 15 (.split 16 (.pay 45 false) (.pay 11 false)) (.pay 11 false))) (.split 14 (.split 15 (.split 16 (.pay 45 false) (.pay 49 false)) (.split 16 (.pay 45 false) .over)) (.split 15 (.pay 49 false) .over))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 10 false) (.pay 24 false)) (.pay 24 false)) (.split 15 (.split 16 (.pay 1 false) .over) .over)) (.split 14 (.split 15 (.split 16 (.pay 1 false) .over) .over) .over)))) (.split 10 (.split 11 (.split 13 (.split 14 (.split 15 (.pay 38 false) (.pay 59 false)) (.split 15 (.pay 5 false) (.pay 11 false))) (.split 14 (.split 15 (.split 16 (.pay 14 false) (.pay 2 false)) (.pay 2 false)) (.split 15 (.pay 49 false) .over))) (.split 13 (.split 14 (.split 15 (.pay 5 false) (.pay 2 false)) (.split 15 (.pay 5 false) .over)) (.split 14 (.pay 2 false) .over))) (.split 11 (.split 13 (.split 14 (.pay 59 false) (.pay 11 false)) (.split 14 (.split 15 (.pay 49 false) .over) .over)) (.split 13 (.split 14 (.pay 24 false) .over) .over))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart5 : part5.valid book {0} {1,12,8,7,6} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part6 : CoverTree :=
  (.split 7 (.edge 1 7) (.split 9 (.edge 1 9) (.split 10 (.edge 1 10) (.split 14 (.edge 1 14) (.split 2 (.split 8 (.edge 2 8) (.split 11 (.edge 2 11) (.split 15 (.edge 2 15) (.split 3 (.split 12 (.edge 3 12) (.split 16 (.edge 3 16) (.split 4 (.split 6 (.edge 4 6) (.split 13 (.edge 4 13) (.pay 46 false))) (.split 5 (.split 13 (.edge 5 13) (.pay 60 false)) (.split 6 (.split 13 (.pay 114 false) .over) .over))))) (.split 4 (.split 6 (.edge 4 6) (.split 13 (.edge 4 13) (.split 5 (.split 16 (.edge 5 16) (.pay 60 false)) (.split 12 (.split 16 (.pay 16 false) .over) .over)))) (.split 5 (.split 13 (.edge 5 13) (.split 16 (.edge 5 16) (.pay 60 false))) (.split 6 (.split 12 (.split 13 (.pay 4 false) (.pay 188 false)) (.split 13 (.pay 114 false) .over)) (.split 12 (.split 13 (.split 16 (.pay 16 false) .over) .over) .over)))))))) (.split 3 (.split 11 (.edge 3 11) (.split 12 (.edge 3 12) (.split 16 (.edge 3 16) (.split 4 (.split 6 (.edge 4 6) (.split 13 (.edge 4 13) (.split 5 (.split 15 (.edge 5 15) (.pay 46 false)) (.pay 46 false)))) (.split 5 (.split 13 (.edge 5 13) (.split 15 (.edge 5 15) (.pay 60 false))) (.split 6 (.split 8 (.split 13 (.split 15 (.pay 56 false) (.pay 0 false)) (.pay 0 false)) (.split 13 (.pay 114 false) .over)) (.split 8 (.split 13 (.split 15 (.pay 137 false) .over) .over) .over))))))) (.split 4 (.split 6 (.edge 4 6) (.split 11 (.edge 4 11) (.split 13 (.edge 4 13) (.split 5 (.split 15 (.edge 5 15) (.split 16 (.edge 5 16) (.pay 60 false))) (.split 8 (.split 12 (.split 15 (.pay 3 false) (.split 16 (.pay 16 false) .over)) (.split 15 (.split 16 (.pay 29 false) .over) .over)) (.split 12 (.split 15 (.split 16 (.pay 16 false) .over) .over) .over)))))) (.split 5 (.split 13 (.edge 5 13) (.split 15 (.edge 5 15) (.split 16 (.edge 5 16) (.split 6 (.split 8 (.split 11 (.split 12 (.pay 190 false) (.pay 0 false)) (.pay 0 false)) (.pay 60 false)) (.pay 60 false))))) (.split 6 (.split 8 (.split 11 (.split 12 (.split 13 (.split 15 (.split 16 (.pay 65 false) (.pay 18 false)) (.split 16 (.pay 25 false) (.pay 4 false))) (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.pay 190 false))) (.split 13 (.split 15 (.pay 18 false) (.pay 189 false)) (.split 15 (.split 16 (.pay 29 false) (.pay 0 false)) (.pay 0 false)))) (.split 12 (.split 13 (.split 15 (.split 16 (.pay 90 false) (.pay 3 false)) (.pay 4 false)) (.split 15 (.pay 3 false) (.pay 0 false))) (.split 13 (.split 15 (.pay 56 false) (.pay 0 false)) (.pay 0 false)))) (.split 11 (.split 12 (.split 13 (.split 15 (.split 16 (.pay 25 false) (.pay 4 false)) (.pay 4 false)) (.split 15 (.split 16 (.pay 7 false) (.pay 49 false)) (.pay 188 false))) (.split 13 (.pay 189 false) (.split 15 (.pay 49 false) .over))) (.split 12 (.split 13 (.pay 4 false) (.pay 188 false)) (.split 13 (.pay 114 false) .over)))) (.split 8 (.split 11 (.split 12 (.split 13 (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.split 16 (.pay 7 false) (.pay 11 false))) (.split 15 (.pay 3 false) (.pay 57 false))) (.split 13 (.split 15 (.pay 137 false) (.pay 11 false)) (.pay 57 false))) (.split 12 (.split 13 (.split 15 (.pay 3 false) (.split 16 (.pay 16 false) .over)) (.split 15 (.pay 3 false) .over)) (.split 13 (.split 15 (.pay 137 false) .over) .over))) (.split 11 (.split 12 (.split 13 (.split 15 (.split 16 (.pay 7 false) (.pay 11 false)) (.pay 11 false)) (.split 15 (.pay 49 false) .over)) (.split 13 (.pay 11 false) .over)) (.split 12 (.split 13 (.split 15 (.split 16 (.pay 16 false) .over) .over) .over) .over))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart6 : part6.valid book {1} {0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part7 : CoverTree :=
  (.split 8 (.edge 2 8) (.split 10 (.edge 2 10) (.split 11 (.edge 2 11) (.split 15 (.edge 2 15) (.split 3 (.split 9 (.edge 3 9) (.split 12 (.edge 3 12) (.split 16 (.edge 3 16) (.split 4 (.split 6 (.edge 4 6) (.split 13 (.edge 4 13) (.split 14 (.edge 4 14) (.pay 46 false)))) (.split 5 (.split 7 (.edge 5 7) (.split 13 (.edge 5 13) (.split 6 (.split 14 (.pay 104 false) .over) .over))) (.split 6 (.split 7 (.split 13 (.split 14 (.pay 192 false) (.pay 32 false)) (.pay 32 false)) (.split 13 (.pay 114 false) .over)) (.split 7 (.split 13 (.split 14 (.pay 24 false) .over) .over) .over))))))) (.split 4 (.split 6 (.edge 4 6) (.split 13 (.edge 4 13) (.split 14 (.edge 4 14) (.split 5 (.split 7 (.edge 5 7) (.split 16 (.edge 5 16) (.split 9 (.split 12 (.pay 13 false) .over) .over))) (.split 7 (.split 9 (.split 12 (.split 16 (.pay 105 false) (.pay 13 false)) (.split 16 (.pay 1 false) .over)) (.split 12 (.split 16 (.pay 16 false) .over) .over)) (.split 9 (.split 12 (.pay 13 false) .over) .over)))))) (.split 5 (.split 7 (.edge 5 7) (.split 13 (.edge 5 13) (.split 16 (.edge 5 16) (.split 6 (.split 9 (.split 12 (.pay 23 false) (.split 14 (.pay 104 false) .over)) (.split 12 (.pay 188 false) .over)) (.split 9 (.split 12 (.pay 13 false) .over) .over))))) (.split 6 (.split 7 (.split 9 (.split 12 (.split 13 (.split 14 (.split 16 (.pay 68 false) (.pay 20 false)) (.split 16 (.pay 41 false) (.pay 4 false))) (.split 14 (.pay 20 false) (.pay 23 false))) (.split 13 (.split 14 (.split 16 (.pay 42 false) (.pay 6 false)) (.split 16 (.pay 17 false) (.pay 32 false))) (.split 14 (.pay 6 false) (.pay 32 false)))) (.split 12 (.split 13 (.split 14 (.split 16 (.pay 41 false) (.pay 4 false)) (.pay 4 false)) (.pay 103 false)) (.split 13 (.split 14 (.pay 192 false) (.pay 32 false)) (.pay 32 false)))) (.split 9 (.split 12 (.split 13 (.split 14 (.split 16 (.pay 80 false) (.pay 4 false)) (.pay 4 false)) (.pay 23 false)) (.split 13 (.split 14 (.split 16 (.pay 10 false) (.pay 24 false)) (.pay 114 false)) (.split 14 (.pay 104 false) .over))) (.split 12 (.split 13 (.pay 4 false) (.pay 188 false)) (.split 13 (.pay 114 false) .over)))) (.split 7 (.split 9 (.split 12 (.split 13 (.split 14 (.split 16 (.pay 42 false) (.pay 6 false)) (.split 16 (.pay 17 false) (.pay 13 false))) (.split 14 (.pay 6 false) (.pay 13 false))) (.split 13 (.split 14 (.pay 6 false) (.split 16 (.pay 17 false) .over)) (.split 14 (.pay 6 false) .over))) (.split 12 (.split 13 (.split 14 (.split 16 (.pay 10 false) (.pay 24 false)) (.split 16 (.pay 17 false) .over)) (.split 14 (.split 16 (.pay 16 false) .over) .over)) (.split 13 (.split 14 (.pay 24 false) .over) .over))) (.split 9 (.split 12 (.split 13 (.split 14 (.split 16 (.pay 10 false) (.pay 13 false)) (.pay 13 false)) (.pay 13 false)) (.split 13 (.split 14 (.pay 24 false) .over) .over)) (.split 12 (.split 13 (.split 14 (.pay 24 false) .over) .over) .over)))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart7 : part7.valid book {2} {1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part8 : CoverTree :=
  (.split 9 (.edge 3 9) (.split 11 (.edge 3 11) (.split 12 (.edge 3 12) (.split 16 (.edge 3 16) (.split 4 (.split 6 (.edge 4 6) (.split 13 (.edge 4 13) (.split 14 (.edge 4 14) (.split 5 (.split 7 (.edge 5 7) (.split 15 (.edge 5 15) (.pay 46 false))) (.split 7 (.split 8 (.split 10 (.split 15 (.pay 191 false) (.pay 46 false)) (.pay 46 false)) (.pay 46 false)) (.pay 46 false)))))) (.split 5 (.split 7 (.edge 5 7) (.split 13 (.edge 5 13) (.split 15 (.edge 5 15) (.split 6 (.split 8 (.split 10 (.pay 92 false) (.pay 0 false)) (.split 10 (.split 14 (.pay 2 false) .over) .over)) (.split 8 (.split 10 (.split 14 (.pay 2 false) .over) .over) .over))))) (.split 6 (.split 7 (.split 8 (.split 10 (.split 13 (.split 14 (.split 15 (.pay 67 false) (.pay 35 false)) (.split 15 (.pay 40 false) (.pay 15 false))) (.split 14 (.pay 35 false) (.pay 15 false))) (.split 13 (.split 14 (.split 15 (.pay 40 false) (.pay 15 false)) (.pay 15 false)) (.pay 15 false))) (.split 10 (.split 13 (.split 14 (.split 15 (.pay 26 false) (.pay 48 false)) (.split 15 (.pay 5 false) (.pay 32 false))) (.split 14 (.pay 48 false) (.pay 32 false))) (.split 13 (.split 14 (.pay 192 false) (.pay 32 false)) (.pay 32 false)))) (.split 8 (.split 10 (.split 13 (.split 14 (.split 15 (.pay 79 false) (.pay 92 false)) (.pay 92 false)) (.pay 92 false)) (.split 13 (.split 14 (.split 15 (.pay 56 false) (.pay 0 false)) (.pay 0 false)) (.pay 0 false))) (.split 10 (.split 13 (.split 14 (.split 15 (.pay 5 false) (.pay 2 false)) (.pay 114 false)) (.split 14 (.pay 2 false) .over)) (.split 13 (.pay 114 false) .over)))) (.split 7 (.split 8 (.split 10 (.split 13 (.split 14 (.split 15 (.pay 26 false) (.pay 48 false)) (.split 15 (.pay 5 false) (.pay 112 false))) (.split 14 (.pay 48 false) (.pay 112 false))) (.split 13 (.split 14 (.split 15 (.pay 137 false) (.pay 24 false)) (.pay 112 false)) (.pay 112 false))) (.split 10 (.split 13 (.split 14 (.pay 48 false) (.split 15 (.pay 5 false) .over)) (.split 14 (.pay 48 false) .over)) (.split 13 (.split 14 (.pay 24 false) .over) .over))) (.split 8 (.split 10 (.split 13 (.split 14 (.split 15 (.pay 5 false) (.pay 2 false)) (.split 15 (.pay 5 false) .over)) (.split 14 (.pay 2 false) .over)) (.split 13 (.split 14 (.pay 24 false) .over) .over)) (.split 10 (.split 13 (.split 14 (.pay 2 false) .over) .over) .over))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart8 : part8.valid book {3} {2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part9 : CoverTree :=
  (.split 6 (.edge 4 6) (.split 11 (.edge 4 11) (.split 13 (.edge 4 13) (.split 14 (.edge 4 14) (.split 5 (.split 7 (.edge 5 7) (.split 15 (.edge 5 15) (.split 16 (.edge 5 16) (.split 8 (.split 9 (.split 10 (.pay 8 false) (.split 12 (.pay 13 false) .over)) (.split 10 (.split 12 (.pay 30 false) .over) .over)) (.split 9 (.split 10 (.pay 113 false) .over) .over))))) (.split 7 (.split 8 (.split 9 (.split 10 (.split 12 (.split 15 (.split 16 (.pay 69 false) (.pay 34 false)) (.pay 34 false)) (.split 15 (.split 16 (.pay 43 false) (.pay 8 false)) (.pay 8 false))) (.split 12 (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.split 16 (.pay 105 false) (.pay 13 false))) (.split 15 (.split 16 (.pay 29 false) (.pay 9 false)) (.pay 112 false)))) (.split 10 (.split 12 (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.pay 30 false)) (.split 15 (.pay 191 false) (.pay 112 false))) (.split 12 (.split 15 (.pay 3 false) (.pay 112 false)) (.pay 112 false)))) (.split 9 (.split 10 (.split 12 (.split 15 (.split 16 (.pay 43 false) (.pay 76 false)) (.pay 76 false)) (.pay 76 false)) (.split 12 (.split 15 (.split 16 (.pay 105 false) (.pay 9 false)) (.pay 13 false)) (.split 15 (.pay 9 false) .over))) (.split 10 (.split 12 (.split 15 (.split 16 (.pay 14 false) (.pay 9 false)) (.split 16 (.pay 16 false) .over)) (.split 15 (.pay 9 false) .over)) (.split 12 (.split 15 (.pay 9 false) .over) .over)))) (.split 8 (.split 9 (.split 10 (.split 12 (.split 15 (.split 16 (.pay 78 false) (.pay 3 false)) (.pay 8 false)) (.pay 8 false)) (.split 12 (.split 15 (.pay 3 false) (.pay 13 false)) (.split 15 (.split 16 (.pay 29 false) .over) .over))) (.split 10 (.split 12 (.pay 30 false) (.split 15 (.split 16 (.pay 14 false) .over) .over)) (.split 12 (.split 15 (.pay 3 false) .over) .over))) (.split 9 (.split 10 (.split 12 (.split 15 (.split 16 (.pay 14 false) (.pay 13 false)) (.pay 13 false)) (.pay 113 false)) (.split 12 (.pay 13 false) .over)) (.split 10 (.split 12 (.split 15 (.split 16 (.pay 14 false) .over) .over) .over) .over)))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart9 : part9.valid book {4} {3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part10 : CoverTree :=
  (.split 7 (.edge 5 7) (.split 13 (.edge 5 13) (.split 15 (.edge 5 15) (.split 16 (.edge 5 16) (.split 6 (.split 8 (.split 9 (.split 10 (.split 11 (.split 12 (.split 14 (.pay 64 false) (.pay 27 false)) (.split 14 (.pay 37 false) (.pay 8 false))) (.split 12 (.split 14 (.pay 77 false) (.pay 8 false)) (.pay 8 false))) (.split 11 (.split 12 (.split 14 (.pay 39 false) (.pay 23 false)) (.split 14 (.pay 12 false) (.pay 0 false))) (.split 12 (.pay 23 false) (.pay 0 false)))) (.split 10 (.split 11 (.split 12 (.split 14 (.pay 37 false) (.pay 30 false)) (.pay 92 false)) (.pay 92 false)) (.split 11 (.split 12 (.pay 190 false) (.pay 0 false)) (.pay 0 false)))) (.split 9 (.split 10 (.split 11 (.split 12 (.split 14 (.pay 39 false) (.pay 23 false)) (.split 14 (.pay 12 false) (.pay 113 false))) (.split 12 (.pay 23 false) (.pay 113 false))) (.split 11 (.split 12 (.pay 23 false) (.split 14 (.pay 12 false) .over)) (.split 12 (.pay 23 false) .over))) (.split 10 (.split 11 (.split 12 (.split 14 (.pay 12 false) (.pay 188 false)) (.split 14 (.pay 12 false) .over)) (.split 12 (.pay 188 false) .over)) (.split 11 (.split 12 (.pay 188 false) .over) .over)))) (.split 8 (.split 9 (.split 10 (.split 11 (.split 12 (.pay 27 false) (.pay 8 false)) (.pay 8 false)) (.split 11 (.split 12 (.pay 33 false) (.pay 57 false)) (.split 12 (.pay 13 false) .over))) (.split 10 (.split 11 (.split 12 (.pay 30 false) (.pay 57 false)) (.split 12 (.pay 30 false) .over)) (.split 11 (.pay 57 false) .over))) (.split 9 (.split 10 (.split 11 (.split 12 (.pay 33 false) (.pay 113 false)) (.pay 113 false)) (.split 11 (.split 12 (.pay 33 false) .over) .over)) (.split 10 (.split 11 (.split 12 (.split 14 (.pay 2 false) .over) .over) .over) .over))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart10 : part10.valid book {5} {4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part11 : CoverTree :=
  (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.pay 132 true) (.split 16 (.pay 206 false) (.pay 143 false))) (.split 15 (.split 16 (.pay 207 false) (.pay 81 false)) (.split 16 (.pay 87 false) (.pay 120 false)))) (.split 14 (.split 15 (.split 16 (.pay 208 false) (.pay 139 false)) (.split 16 (.pay 140 false) (.pay 64 false))) (.split 15 (.split 16 (.pay 141 false) (.pay 71 false)) (.split 16 (.pay 94 false) (.pay 27 false))))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 209 false) (.pay 145 false)) (.split 16 (.pay 82 false) (.pay 97 false))) (.split 15 (.split 16 (.pay 126 false) (.pay 120 false)) (.pay 120 false))) (.split 14 (.split 15 (.split 16 (.pay 88 false) (.pay 72 false)) (.split 16 (.pay 118 false) (.pay 19 false))) (.split 15 (.split 16 (.pay 61 false) (.pay 50 false)) (.pay 50 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.pay 132 false) (.split 16 (.pay 87 false) (.pay 93 false))) (.split 15 (.split 16 (.pay 87 false) (.pay 161 false)) (.split 16 (.pay 87 false) (.pay 34 false)))) (.split 14 (.split 15 (.split 16 (.pay 88 false) (.pay 93 false)) (.pay 93 false)) (.split 15 (.split 16 (.pay 69 false) (.pay 34 false)) (.pay 34 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 88 false) (.pay 67 false)) (.split 16 (.pay 165 false) (.pay 35 false))) (.split 15 (.split 16 (.pay 169 false) (.pay 40 false)) (.split 16 (.pay 164 false) (.pay 8 false)))) (.split 14 (.split 15 (.split 16 (.pay 88 false) (.pay 35 false)) (.pay 35 false)) (.split 15 (.split 16 (.pay 43 false) (.pay 8 false)) (.pay 8 false)))))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 210 false) (.pay 86 false)) (.split 16 (.pay 146 false) (.pay 96 false))) (.split 15 (.split 16 (.pay 181 false) (.pay 134 false)) (.split 16 (.pay 94 false) (.pay 55 false)))) (.split 14 (.split 15 (.split 16 (.pay 83 false) (.pay 117 false)) (.split 16 (.pay 94 false) (.pay 20 false))) (.split 15 (.split 16 (.pay 61 false) (.pay 55 false)) (.pay 55 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 130 false) (.pay 117 false)) (.split 16 (.pay 118 false) (.pay 52 false))) (.split 15 (.split 16 (.pay 61 false) (.pay 18 false)) (.split 16 (.pay 116 false) (.pay 15 false)))) (.split 14 (.split 15 (.pay 117 false) (.pay 52 false)) (.split 15 (.split 16 (.pay 61 false) (.pay 15 false)) (.pay 15 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.pay 86 false) (.split 16 (.pay 68 false) (.pay 20 false))) (.split 15 (.split 16 (.pay 100 false) (.pay 40 false)) (.split 16 (.pay 41 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 172 false) (.pay 20 false)) (.pay 20 false)) (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.pay 15 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 176 false) (.pay 40 false)) (.split 16 (.pay 42 false) (.pay 6 false))) (.split 15 (.pay 40 false) (.pay 15 false))) (.split 14 (.split 15 (.split 16 (.pay 171 false) (.pay 6 false)) (.pay 6 false)) (.pay 15 false))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart11 : part11.valid book {9,8,7,6} {5,4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part12 : CoverTree :=
  (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 211 false) (.pay 144 false)) (.split 16 (.pay 124 false) (.pay 96 false))) (.split 15 (.split 16 (.pay 179 false) (.pay 71 false)) (.split 16 (.pay 110 false) (.pay 50 false)))) (.split 14 (.split 15 (.split 16 (.pay 128 false) (.pay 71 false)) (.split 16 (.pay 107 false) (.pay 19 false))) (.split 15 (.pay 71 false) (.pay 50 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 186 false) (.pay 67 false)) (.split 16 (.pay 133 false) (.pay 19 false))) (.split 15 (.split 16 (.pay 74 false) (.pay 18 false)) (.pay 50 false))) (.split 14 (.split 15 (.split 16 (.pay 135 false) (.pay 19 false)) (.pay 19 false)) (.pay 50 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 89 false) (.pay 67 false)) (.split 16 (.pay 167 false) (.pay 35 false))) (.split 15 (.split 16 (.pay 100 false) (.pay 40 false)) (.split 16 (.pay 41 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 174 false) (.pay 35 false)) (.pay 35 false)) (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.pay 15 false)))) (.split 13 (.split 14 (.split 15 (.pay 67 false) (.pay 35 false)) (.split 15 (.pay 40 false) (.pay 15 false))) (.split 14 (.pay 35 false) (.pay 15 false))))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 184 false) (.pay 96 false)) (.pay 96 false)) (.split 15 (.split 16 (.pay 65 false) (.pay 18 false)) (.split 16 (.pay 25 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 135 false) (.pay 52 false)) (.pay 52 false)) (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.pay 15 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 75 false) (.pay 18 false)) (.pay 52 false)) (.split 15 (.pay 18 false) (.pay 15 false))) (.split 14 (.pay 52 false) (.pay 15 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 100 false) (.pay 40 false)) (.split 16 (.pay 41 false) (.pay 4 false))) (.split 15 (.pay 40 false) (.pay 4 false))) (.split 14 (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.pay 15 false)) (.pay 15 false))) (.split 13 (.split 14 (.split 15 (.pay 40 false) (.pay 15 false)) (.pay 15 false)) (.pay 15 false)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart12 : part12.valid book {8,7,6} {9,5,4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part13 : CoverTree :=
  (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 212 false) (.pay 109 false)) (.split 16 (.pay 148 false) (.pay 97 false))) (.split 15 (.split 16 (.pay 127 false) (.pay 106 false)) (.split 16 (.pay 63 false) (.pay 51 false)))) (.split 14 (.split 15 (.split 16 (.pay 129 false) (.pay 106 false)) (.split 16 (.pay 73 false) (.pay 20 false))) (.split 15 (.pay 106 false) (.pay 51 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 185 false) (.pay 97 false)) (.pay 97 false)) (.split 15 (.split 16 (.pay 63 false) (.pay 47 false)) (.split 16 (.pay 63 false) (.pay 76 false)))) (.split 14 (.split 15 (.split 16 (.pay 111 false) (.pay 53 false)) (.pay 53 false)) (.split 15 (.split 16 (.pay 21 false) (.pay 76 false)) (.pay 76 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.pay 109 false) (.split 16 (.pay 68 false) (.pay 20 false))) (.split 15 (.split 16 (.pay 170 false) (.pay 160 false)) (.split 16 (.pay 41 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 175 false) (.pay 20 false)) (.pay 20 false)) (.split 15 (.split 16 (.pay 43 false) (.pay 23 false)) (.pay 23 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 101 false) (.pay 26 false)) (.split 16 (.pay 42 false) (.pay 6 false))) (.split 15 (.split 16 (.pay 43 false) (.pay 5 false)) (.pay 76 false))) (.split 14 (.split 15 (.split 16 (.pay 43 false) (.pay 6 false)) (.pay 6 false)) (.pay 76 false))))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 187 false) (.pay 70 false)) (.split 16 (.pay 68 false) (.pay 20 false))) (.split 15 (.split 16 (.pay 102 false) (.pay 47 false)) (.split 16 (.pay 25 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 111 false) (.pay 20 false)) (.pay 20 false)) (.split 15 (.split 16 (.pay 54 false) (.pay 23 false)) (.pay 23 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 75 false) (.pay 47 false)) (.split 16 (.pay 28 false) (.pay 6 false))) (.split 15 (.pay 47 false) (.pay 189 false))) (.split 14 (.split 15 (.split 16 (.pay 111 false) (.pay 6 false)) (.pay 6 false)) (.split 15 (.split 16 (.pay 45 false) (.pay 9 false)) (.pay 32 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 68 false) (.pay 20 false)) (.pay 20 false)) (.split 15 (.split 16 (.pay 41 false) (.pay 4 false)) (.pay 4 false))) (.split 14 (.pay 20 false) (.pay 23 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 42 false) (.pay 6 false)) (.pay 6 false)) (.split 15 (.pay 56 false) (.pay 32 false))) (.split 14 (.pay 6 false) (.pay 32 false)))))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 84 false) (.pay 122 false)) (.split 16 (.pay 107 false) (.pay 53 false))) (.split 15 (.pay 122 false) (.split 16 (.pay 25 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 107 false) (.pay 53 false)) (.pay 53 false)) (.split 15 (.split 16 (.pay 54 false) (.pay 103 false)) (.pay 103 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 75 false) (.pay 26 false)) (.pay 53 false)) (.split 15 (.pay 47 false) (.pay 189 false))) (.split 14 (.pay 53 false) (.split 15 (.split 16 (.pay 14 false) (.pay 9 false)) (.pay 32 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 178 false) (.pay 26 false)) (.split 16 (.pay 41 false) (.pay 4 false))) (.split 15 (.split 16 (.pay 41 false) (.pay 4 false)) (.pay 4 false))) (.split 14 (.split 15 (.split 16 (.pay 173 false) (.pay 48 false)) (.pay 48 false)) (.pay 103 false))) (.split 13 (.split 14 (.split 15 (.pay 26 false) (.pay 48 false)) (.split 15 (.pay 5 false) (.pay 32 false))) (.split 14 (.pay 48 false) (.pay 32 false))))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 75 false) (.pay 47 false)) (.split 16 (.pay 25 false) (.pay 4 false))) (.split 15 (.pay 47 false) (.pay 4 false))) (.split 14 (.split 15 (.split 16 (.pay 54 false) (.pay 12 false)) (.pay 12 false)) (.pay 103 false))) (.split 13 (.split 14 (.split 15 (.pay 47 false) (.pay 12 false)) (.pay 189 false)) (.split 14 (.pay 12 false) (.pay 32 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 41 false) (.pay 4 false)) (.pay 4 false)) (.pay 4 false)) (.pay 103 false)) (.split 13 (.split 14 (.pay 192 false) (.pay 32 false)) (.pay 32 false))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart13 : part13.valid book {7,6} {8,5,4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part14 : CoverTree :=
  (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.pay 81 true) (.split 16 (.pay 206 false) (.pay 64 false))) (.split 15 (.pay 81 false) (.split 16 (.pay 154 false) (.pay 27 false)))) (.split 14 (.split 15 (.split 16 (.pay 208 false) (.pay 64 false)) (.pay 64 false)) (.split 15 (.split 16 (.pay 95 false) (.pay 27 false)) (.pay 27 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 209 false) (.pay 98 false)) (.split 16 (.pay 82 false) (.pay 37 false))) (.split 15 (.split 16 (.pay 126 false) (.pay 18 false)) (.split 16 (.pay 153 false) (.pay 8 false)))) (.split 14 (.split 15 (.split 16 (.pay 157 false) (.pay 37 false)) (.pay 37 false)) (.split 15 (.split 16 (.pay 21 false) (.pay 8 false)) (.pay 8 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.pay 136 true) (.split 16 (.pay 219 false) (.pay 77 false))) (.split 15 (.split 16 (.pay 220 false) (.pay 194 false)) (.split 16 (.pay 198 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 221 false) (.pay 77 false)) (.pay 77 false)) (.split 15 (.pay 194 false) (.pay 8 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 224 false) (.pay 79 false)) (.pay 202 false)) (.split 15 (.split 16 (.pay 213 false) (.pay 5 false)) (.pay 8 false))) (.split 14 (.split 15 (.pay 195 false) (.pay 8 false)) (.pay 8 false))))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 210 false) (.pay 151 false)) (.split 16 (.pay 99 false) (.pay 39 false))) (.split 15 (.split 16 (.pay 65 false) (.pay 18 false)) (.split 16 (.pay 25 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 83 false) (.pay 39 false)) (.pay 39 false)) (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.pay 23 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 130 false) (.pay 18 false)) (.split 16 (.pay 28 false) (.pay 12 false))) (.split 15 (.pay 18 false) (.pay 189 false))) (.split 14 (.split 15 (.split 16 (.pay 156 false) (.pay 12 false)) (.pay 12 false)) (.split 15 (.split 16 (.pay 29 false) (.pay 0 false)) (.pay 0 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 222 false) (.pay 203 false)) (.pay 203 false)) (.split 15 (.split 16 (.pay 90 false) (.pay 3 false)) (.pay 4 false))) (.split 14 (.split 15 (.split 16 (.pay 199 false) (.pay 3 false)) (.pay 23 false)) (.pay 23 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 217 false) (.pay 56 false)) (.split 16 (.pay 10 false) (.pay 0 false))) (.split 15 (.pay 56 false) (.pay 0 false))) (.split 14 (.split 15 (.split 16 (.pay 29 false) (.pay 0 false)) (.pay 0 false)) (.pay 0 false)))))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 211 false) (.pay 98 false)) (.split 16 (.pay 124 false) (.pay 37 false))) (.split 15 (.split 16 (.pay 65 false) (.pay 18 false)) (.split 16 (.pay 25 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 128 false) (.pay 37 false)) (.pay 37 false)) (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.pay 30 false)))) (.split 13 (.split 14 (.split 15 (.pay 98 false) (.pay 37 false)) (.split 15 (.pay 18 false) (.pay 92 false))) (.split 14 (.pay 37 false) (.pay 92 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 223 false) (.pay 79 false)) (.pay 204 false)) (.split 15 (.split 16 (.pay 90 false) (.pay 3 false)) (.pay 4 false))) (.split 14 (.split 15 (.pay 196 false) (.pay 30 false)) (.pay 30 false))) (.split 13 (.split 14 (.split 15 (.pay 79 false) (.pay 92 false)) (.pay 92 false)) (.pay 92 false)))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 65 false) (.pay 18 false)) (.split 16 (.pay 25 false) (.pay 4 false))) (.split 15 (.pay 18 false) (.pay 4 false))) (.split 14 (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.pay 12 false)) (.pay 190 false))) (.split 13 (.split 14 (.split 15 (.pay 18 false) (.pay 12 false)) (.pay 189 false)) (.split 14 (.pay 12 false) (.pay 0 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 90 false) (.pay 3 false)) (.pay 4 false)) (.pay 4 false)) (.split 14 (.split 15 (.pay 3 false) (.pay 0 false)) (.pay 0 false))) (.split 13 (.split 14 (.split 15 (.pay 56 false) (.pay 0 false)) (.pay 0 false)) (.pay 0 false))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart14 : part14.valid book {8,6} {7,5,4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part15 : CoverTree :=
  (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 212 false) (.pay 152 false)) (.split 16 (.pay 99 false) (.pay 39 false))) (.split 15 (.split 16 (.pay 127 false) (.pay 149 false)) (.split 16 (.pay 25 false) (.pay 4 false)))) (.split 14 (.split 15 (.split 16 (.pay 129 false) (.pay 39 false)) (.pay 39 false)) (.split 15 (.split 16 (.pay 21 false) (.pay 23 false)) (.pay 23 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 66 false) (.pay 38 false)) (.split 16 (.pay 28 false) (.pay 12 false))) (.split 15 (.split 16 (.pay 21 false) (.pay 5 false)) (.pay 189 false))) (.split 14 (.split 15 (.split 16 (.pay 21 false) (.pay 12 false)) (.pay 12 false)) (.split 15 (.split 16 (.pay 21 false) (.pay 49 false)) (.pay 113 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 225 false) (.pay 205 false)) (.pay 205 false)) (.split 15 (.split 16 (.pay 215 false) (.pay 4 false)) (.pay 4 false))) (.split 14 (.split 15 (.split 16 (.pay 200 false) (.pay 23 false)) (.pay 23 false)) (.pay 23 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 91 false) (.pay 5 false)) (.split 16 (.pay 10 false) (.pay 2 false))) (.split 15 (.pay 5 false) (.pay 113 false))) (.split 14 (.split 15 (.split 16 (.pay 14 false) (.pay 2 false)) (.pay 2 false)) (.pay 113 false))))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 99 false) (.pay 39 false)) (.pay 39 false)) (.split 15 (.split 16 (.pay 25 false) (.pay 4 false)) (.pay 4 false))) (.split 14 (.pay 39 false) (.pay 23 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 28 false) (.pay 12 false)) (.pay 12 false)) (.pay 189 false)) (.split 14 (.pay 12 false) (.split 15 (.pay 49 false) .over)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 80 false) (.pay 4 false)) (.pay 4 false)) (.pay 4 false)) (.pay 23 false)) (.split 13 (.split 14 (.split 15 (.pay 56 false) (.pay 24 false)) (.pay 114 false)) (.split 14 (.pay 104 false) .over))))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 84 false) (.pay 38 false)) (.split 16 (.pay 25 false) (.pay 4 false))) (.split 15 (.split 16 (.pay 25 false) (.pay 4 false)) (.pay 4 false))) (.split 14 (.split 15 (.split 16 (.pay 158 false) (.pay 12 false)) (.pay 12 false)) (.split 15 (.split 16 (.pay 7 false) (.pay 49 false)) (.pay 188 false)))) (.split 13 (.split 14 (.split 15 (.pay 38 false) (.pay 12 false)) (.pay 189 false)) (.split 14 (.pay 12 false) (.split 15 (.pay 49 false) .over)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 218 false) (.pay 4 false)) (.pay 4 false)) (.pay 4 false)) (.split 14 (.split 15 (.split 16 (.pay 14 false) (.pay 2 false)) (.pay 2 false)) (.pay 188 false))) (.split 13 (.split 14 (.split 15 (.pay 5 false) (.pay 2 false)) (.pay 114 false)) (.split 14 (.pay 2 false) .over)))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 25 false) (.pay 4 false)) (.pay 4 false)) (.pay 4 false)) (.split 14 (.pay 12 false) (.pay 188 false))) (.split 13 (.pay 189 false) (.split 14 (.pay 12 false) .over))) (.split 12 (.split 13 (.pay 4 false) (.pay 188 false)) (.split 13 (.pay 114 false) .over)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart15 : part15.valid book {6} {8,7,5,4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part16 : CoverTree :=
  (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 85 false) (.pay 123 false)) (.split 16 (.pay 125 false) (.pay 121 false))) (.split 15 (.split 16 (.pay 183 false) (.pay 134 false)) (.split 16 (.pay 110 false) (.pay 27 false)))) (.split 14 (.split 15 (.split 16 (.pay 142 false) (.pay 72 false)) (.split 16 (.pay 73 false) (.pay 19 false))) (.split 15 (.split 16 (.pay 69 false) (.pay 27 false)) (.pay 27 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 180 false) (.pay 72 false)) (.split 16 (.pay 133 false) (.pay 19 false))) (.split 15 (.split 16 (.pay 74 false) (.pay 44 false)) (.split 16 (.pay 116 false) (.pay 8 false)))) (.split 14 (.split 15 (.pay 72 false) (.pay 19 false)) (.split 15 (.split 16 (.pay 21 false) (.pay 8 false)) (.pay 8 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 89 false) (.pay 163 false)) (.split 16 (.pay 168 false) (.pay 34 false))) (.split 15 (.split 16 (.pay 69 false) (.pay 34 false)) (.pay 34 false))) (.split 14 (.split 15 (.split 16 (.pay 69 false) (.pay 34 false)) (.pay 34 false)) (.pay 34 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 101 false) (.pay 26 false)) (.split 16 (.pay 42 false) (.pay 6 false))) (.split 15 (.split 16 (.pay 43 false) (.pay 5 false)) (.pay 8 false))) (.split 14 (.split 15 (.split 16 (.pay 43 false) (.pay 6 false)) (.pay 6 false)) (.pay 8 false))))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 131 false) (.pay 70 false)) (.split 16 (.pay 62 false) (.pay 55 false))) (.split 15 (.pay 134 false) (.pay 55 false))) (.split 14 (.split 15 (.split 16 (.pay 108 false) (.pay 55 false)) (.pay 55 false)) (.pay 55 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 108 false) (.pay 44 false)) (.split 16 (.pay 28 false) (.pay 6 false))) (.split 15 (.pay 44 false) (.split 16 (.pay 116 false) (.pay 11 false)))) (.split 14 (.split 15 (.split 16 (.pay 108 false) (.pay 6 false)) (.pay 6 false)) (.split 15 (.split 16 (.pay 29 false) (.pay 9 false)) (.pay 57 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 177 false) (.pay 162 false)) (.split 16 (.pay 42 false) (.pay 6 false))) (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.split 16 (.pay 17 false) (.pay 13 false)))) (.split 14 (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.pay 6 false)) (.split 15 (.pay 3 false) (.pay 13 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 42 false) (.pay 6 false)) (.pay 6 false)) (.split 15 (.pay 137 false) (.pay 112 false))) (.split 14 (.pay 6 false) (.pay 112 false)))))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 89 false) (.pay 121 false)) (.pay 121 false)) (.split 15 (.split 16 (.pay 74 false) (.pay 44 false)) (.split 16 (.pay 110 false) (.pay 30 false)))) (.split 14 (.split 15 (.split 16 (.pay 119 false) (.pay 19 false)) (.pay 19 false)) (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.pay 30 false)))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 74 false) (.pay 19 false)) (.pay 19 false)) (.split 15 (.pay 44 false) (.split 16 (.pay 17 false) (.pay 11 false)))) (.split 14 (.pay 19 false) (.split 15 (.pay 191 false) (.pay 57 false))))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 89 false) (.pay 26 false)) (.split 16 (.pay 166 false) (.pay 30 false))) (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.pay 30 false))) (.split 14 (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.pay 30 false)) (.pay 30 false))) (.split 13 (.split 14 (.split 15 (.pay 26 false) (.pay 48 false)) (.split 15 (.pay 5 false) (.pay 112 false))) (.split 14 (.pay 48 false) (.pay 112 false))))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 62 false) (.pay 44 false)) (.split 16 (.pay 62 false) (.pay 59 false))) (.split 15 (.pay 44 false) (.split 16 (.pay 7 false) (.pay 11 false)))) (.split 14 (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.split 16 (.pay 7 false) (.pay 57 false))) (.split 15 (.pay 3 false) (.pay 57 false)))) (.split 13 (.split 14 (.split 15 (.pay 44 false) (.pay 59 false)) (.split 15 (.pay 44 false) (.pay 11 false))) (.split 14 (.split 15 (.split 16 (.pay 29 false) (.pay 9 false)) (.pay 57 false)) (.pay 57 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 22 false) (.pay 3 false)) (.split 16 (.pay 10 false) (.pay 24 false))) (.split 15 (.pay 3 false) (.pay 112 false))) (.split 14 (.split 15 (.pay 3 false) (.pay 112 false)) (.pay 112 false))) (.split 13 (.split 14 (.split 15 (.pay 137 false) (.pay 24 false)) (.pay 112 false)) (.pay 112 false))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart16 : part16.valid book {8,7} {6,5,4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part17 : CoverTree :=
  (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 182 false) (.pay 70 false)) (.split 16 (.pay 73 false) (.pay 51 false))) (.split 15 (.split 16 (.pay 102 false) (.pay 51 false)) (.pay 51 false))) (.split 14 (.split 15 (.split 16 (.pay 73 false) (.pay 51 false)) (.pay 51 false)) (.pay 51 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 66 false) (.pay 26 false)) (.split 16 (.pay 28 false) (.pay 6 false))) (.split 15 (.split 16 (.pay 21 false) (.pay 5 false)) (.pay 76 false))) (.split 14 (.split 15 (.split 16 (.pay 21 false) (.pay 6 false)) (.pay 6 false)) (.pay 76 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 101 false) (.pay 26 false)) (.split 16 (.pay 42 false) (.pay 6 false))) (.split 15 (.split 16 (.pay 43 false) (.pay 5 false)) (.pay 76 false))) (.split 14 (.split 15 (.split 16 (.pay 43 false) (.pay 6 false)) (.pay 6 false)) (.pay 76 false))) (.split 13 (.split 14 (.split 15 (.pay 26 false) (.pay 6 false)) (.pay 76 false)) (.pay 76 false)))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.pay 70 false) (.split 16 (.pay 28 false) (.pay 6 false))) (.split 15 (.split 16 (.pay 102 false) (.pay 33 false)) (.pay 33 false))) (.split 14 (.split 15 (.split 16 (.pay 54 false) (.pay 6 false)) (.pay 6 false)) (.pay 33 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 28 false) (.pay 6 false)) (.pay 6 false)) (.split 15 (.split 16 (.pay 116 false) (.pay 9 false)) (.pay 11 false))) (.split 14 (.pay 6 false) (.split 15 (.pay 9 false) .over)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 42 false) (.pay 6 false)) (.pay 6 false)) (.split 15 (.split 16 (.pay 17 false) (.pay 9 false)) (.pay 13 false))) (.split 14 (.pay 6 false) (.pay 13 false))) (.split 13 (.split 14 (.pay 6 false) (.split 15 (.pay 9 false) .over)) (.split 14 (.pay 6 false) .over))))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 119 false) (.pay 26 false)) (.split 16 (.pay 147 false) (.pay 48 false))) (.split 15 (.split 16 (.pay 54 false) (.pay 5 false)) (.split 16 (.pay 7 false) (.pay 11 false)))) (.split 14 (.split 15 (.split 16 (.pay 119 false) (.pay 48 false)) (.pay 48 false)) (.split 15 (.split 16 (.pay 54 false) (.pay 9 false)) (.split 16 (.pay 7 false) .over)))) (.split 13 (.split 14 (.split 15 (.pay 26 false) (.pay 48 false)) (.split 15 (.pay 5 false) (.pay 11 false))) (.split 14 (.pay 48 false) (.split 15 (.pay 9 false) .over)))) (.split 12 (.split 13 (.split 14 (.split 15 (.pay 26 false) (.pay 48 false)) (.split 15 (.pay 5 false) (.split 16 (.pay 17 false) .over))) (.split 14 (.pay 48 false) (.split 15 (.pay 9 false) .over))) (.split 13 (.split 14 (.pay 48 false) (.split 15 (.pay 5 false) .over)) (.split 14 (.pay 48 false) .over)))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 54 false) (.pay 59 false)) (.pay 59 false)) (.split 15 (.split 16 (.pay 54 false) (.pay 9 false)) (.pay 11 false))) (.split 14 (.split 15 (.split 16 (.pay 54 false) (.pay 9 false)) (.split 16 (.pay 7 false) .over)) (.split 15 (.pay 9 false) .over))) (.split 13 (.split 14 (.pay 59 false) (.pay 11 false)) (.split 14 (.split 15 (.pay 9 false) .over) .over))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 10 false) (.pay 9 false)) (.pay 24 false)) (.split 15 (.pay 9 false) .over)) (.split 14 (.split 15 (.pay 9 false) .over) .over)) (.split 13 (.split 14 (.pay 24 false) .over) .over)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart17 : part17.valid book {7} {8,6,5,4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part18 : CoverTree :=
  (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.pay 123 false) (.split 16 (.pay 125 false) (.pay 27 false))) (.split 15 (.split 16 (.pay 95 false) (.pay 27 false)) (.pay 27 false))) (.split 14 (.split 15 (.split 16 (.pay 95 false) (.pay 27 false)) (.pay 27 false)) (.pay 27 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 66 false) (.pay 38 false)) (.split 16 (.pay 28 false) (.pay 8 false))) (.split 15 (.split 16 (.pay 21 false) (.pay 5 false)) (.pay 8 false))) (.split 14 (.split 15 (.split 16 (.pay 21 false) (.pay 8 false)) (.pay 8 false)) (.pay 8 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 226 false) (.pay 197 false)) (.split 16 (.pay 201 false) (.pay 8 false))) (.split 15 (.split 16 (.pay 78 false) (.pay 3 false)) (.pay 8 false))) (.split 14 (.split 15 (.pay 197 false) (.pay 8 false)) (.pay 8 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 91 false) (.pay 5 false)) (.pay 8 false)) (.pay 8 false)) (.pay 8 false)))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 131 false) (.pay 150 false)) (.split 16 (.pay 28 false) (.pay 33 false))) (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.pay 33 false))) (.split 14 (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.pay 33 false)) (.pay 33 false))) (.split 13 (.split 14 (.split 15 (.split 16 (.pay 28 false) (.pay 59 false)) (.pay 59 false)) (.split 15 (.pay 137 false) (.pay 11 false))) (.split 14 (.split 15 (.split 16 (.pay 29 false) (.pay 49 false)) (.pay 57 false)) (.pay 57 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 216 false) (.pay 3 false)) (.split 16 (.pay 10 false) (.pay 13 false))) (.split 15 (.pay 3 false) (.pay 13 false))) (.split 14 (.split 15 (.pay 3 false) (.pay 13 false)) (.pay 13 false))) (.split 13 (.split 14 (.split 15 (.pay 137 false) (.pay 24 false)) (.split 15 (.pay 137 false) .over)) (.split 14 (.split 15 (.split 16 (.pay 29 false) .over) .over) .over))))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 159 false) (.pay 38 false)) (.split 16 (.pay 155 false) (.pay 30 false))) (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.pay 30 false))) (.split 14 (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.pay 30 false)) (.pay 30 false))) (.split 13 (.split 14 (.split 15 (.pay 38 false) (.pay 59 false)) (.split 15 (.pay 5 false) (.pay 11 false))) (.split 14 (.split 15 (.split 16 (.pay 14 false) (.pay 2 false)) (.pay 2 false)) (.pay 57 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 214 false) (.pay 3 false)) (.pay 30 false)) (.pay 30 false)) (.pay 30 false)) (.split 13 (.split 14 (.split 15 (.pay 5 false) (.pay 2 false)) (.split 15 (.pay 5 false) .over)) (.split 14 (.pay 2 false) .over)))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 36 false) (.pay 3 false)) (.pay 59 false)) (.split 15 (.pay 3 false) (.pay 11 false))) (.split 14 (.split 15 (.pay 3 false) (.pay 57 false)) (.pay 57 false))) (.split 13 (.split 14 (.pay 59 false) (.pay 11 false)) (.pay 57 false))) (.split 12 (.split 13 (.split 14 (.split 15 (.pay 3 false) (.pay 24 false)) (.split 15 (.pay 3 false) .over)) (.split 14 (.split 15 (.pay 3 false) .over) .over)) (.split 13 (.split 14 (.pay 24 false) .over) .over)))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart18 : part18.valid book {8} {7,6,5,4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
def part19 : CoverTree :=
  (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 66 false) (.pay 38 false)) (.split 16 (.pay 28 false) (.pay 33 false))) (.split 15 (.split 16 (.pay 21 false) (.pay 5 false)) (.pay 33 false))) (.split 14 (.split 15 (.split 16 (.pay 21 false) (.pay 33 false)) (.pay 33 false)) (.pay 33 false))) (.split 13 (.split 14 (.split 15 (.pay 38 false) (.pay 59 false)) (.split 15 (.pay 5 false) (.pay 11 false))) (.split 14 (.pay 115 false) (.pay 113 false)))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 91 false) (.pay 5 false)) (.split 16 (.pay 10 false) (.pay 2 false))) (.split 15 (.pay 5 false) (.pay 13 false))) (.split 14 (.split 15 (.split 16 (.pay 14 false) (.pay 2 false)) (.pay 2 false)) (.pay 13 false))) (.split 13 (.split 14 (.split 15 (.pay 5 false) (.pay 2 false)) (.pay 113 false)) (.pay 113 false)))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 28 false) (.pay 33 false)) (.pay 33 false)) (.pay 33 false)) (.pay 33 false)) (.split 13 (.split 14 (.pay 59 false) (.pay 11 false)) (.split 14 (.split 15 (.pay 49 false) .over) .over))) (.split 12 (.split 13 (.split 14 (.split 15 (.split 16 (.pay 10 false) (.pay 13 false)) (.pay 13 false)) (.pay 13 false)) (.pay 13 false)) (.split 13 (.split 14 (.pay 24 false) .over) .over)))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.pay 38 false) (.pay 59 false)) (.split 15 (.pay 5 false) (.pay 11 false))) (.split 14 (.split 15 (.split 16 (.pay 7 false) (.pay 2 false)) (.pay 2 false)) (.split 15 (.pay 49 false) .over))) (.split 13 (.split 14 (.pay 59 false) (.pay 11 false)) (.split 14 (.pay 2 false) .over))) (.split 12 (.split 13 (.split 14 (.split 15 (.pay 5 false) (.pay 2 false)) (.split 15 (.pay 5 false) .over)) (.split 14 (.pay 2 false) .over)) (.split 13 (.split 14 (.pay 2 false) .over) .over))) (.split 11 (.split 12 (.split 13 (.split 14 (.pay 59 false) (.pay 11 false)) (.split 14 (.split 15 (.pay 49 false) .over) .over)) (.split 13 (.pay 11 false) .over)) (.split 12 (.split 13 (.split 14 (.pay 24 false) .over) .over) .over))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem checkPart19 : part19.valid book ∅ {8,7,6,5,4,3,2,1,0} = true := by decide +kernel
end ProjectiveSliceIncidence

namespace ProjectiveSliceIncidence
open SourceDAG ProjectiveSlicePartialFlow
def classification : CoverTree := (.split 0 (.split 6 part0 (.split 7 part1 (.split 8 part2 (.split 12 part3 (.split 1 part4 part5))))) (.split 1 part6 (.split 2 part7 (.split 3 part8 (.split 4 part9 (.split 5 part10 (.split 6 (.split 7 (.split 8 (.split 9 part11 part12) part13) (.split 8 part14 part15)) (.split 7 (.split 8 part16 part17) (.split 8 part18 part19)))))))))
theorem checked_tree : classification.valid book ∅ ∅ = true :=
  (join_checks (join_checks checkPart0 (join_checks checkPart1 (join_checks checkPart2 (join_checks checkPart3 (join_checks checkPart4 checkPart5))))) (join_checks checkPart6 (join_checks checkPart7 (join_checks checkPart8 (join_checks checkPart9 (join_checks checkPart10 (join_checks (join_checks (join_checks (join_checks checkPart11 checkPart12) checkPart13) (join_checks checkPart14 checkPart15)) (join_checks (join_checks checkPart16 checkPart17) (join_checks checkPart18 checkPart19)))))))))

theorem excludes {D : Dag} (hl : StrictLive 17 D) (hs : D.length ≤ 28)
    (hc : Observations Adj D) (hn : NegativeObs D) : False :=
  CoverTree.sound hl hs hc hn book valid_book classification ∅ ∅ checked_tree
    (Finset.empty_subset _) (Finset.empty_subset _)
end ProjectiveSliceIncidence

end PEqualNP.Outside.L_meta_18879_aux

theorem PEqualNP.Outside.L_meta_18879 : ¬ (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x1 ∧     x1.output < (17 : ℕ) + x1.size ∧       x1.size ≤ (28 : ℕ) ∧         (∀ x2 ∈ [(65 : ℕ), (80 : ℕ), (129 : ℕ), (130 : ℕ), (160 : ℕ), (257 : ℕ), (260 : ℕ), (514 : ℕ), (520 : ℕ), (1026 : ℕ), (1028 : ℕ), (2052 : ℕ), (2056 : ℕ), (2064 : ℕ), (4097 : ℕ), (4104 : ℕ), (8208 : ℕ), (8224 : ℕ), (16386 : ℕ), (16400 : ℕ), (32772 : ℕ), (32800 : ℕ), (65544 : ℕ), (65568 : ℕ)], x1.eval (List.ofFn fun (x4 : Fin (17 : ℕ)) => x2.testBit ↑x4) = Bool.true) ∧           ∀ (x2 : Fin (153 : ℕ)),             x1.eval                 (have x3 : ℕ := [(281543717167105 : ℕ), (651160092454932 : ℕ), (985600698181675 : ℕ), (1267221783511097 : ℕ), (1760052214155338 : ℕ), (2305685010485361 : ℕ), (2692893580236939 : ℕ), (3537610689826982 : ℕ), (4523391793434826 : ℕ), (4875373125320963 : ℕ), (5790441807626534 : ℕ), (6265860495411532 : ℕ), (7110594856223088 : ℕ), (9081967958958530 : ℕ), (9346005670588934 : ℕ), (10437219664876067 : ℕ), (11264241484087890 : ℕ), (11968461732612741 : ℕ), (13569900619899585 : ℕ), (14115679579419397 : ℕ), (18022236323324712 : ℕ), (18269601219499016 : ℕ), (18692019943695382 : ℕ), (19501647178892338 : ℕ), (20698483063532672 : ℕ), (21472925960184992 : ℕ), (23672903176834307 : ℕ), (25907935866160450 : ℕ), (27597954511547904 : ℕ), (31556677642882593 : ℕ), (7654115080 : ℕ)].getD (↑x2 / (5 : ℕ)) (0 : ℕ) >>> ((11 : ℕ) * (↑x2 % (5 : ℕ))) % (2048 : ℕ);                 List.ofFn fun (x4 : Fin (17 : ℕ)) => if ↑x4 < (6 : ℕ) then Decidable.decide ([(71 : ℕ), (282 : ℕ), (564 : ℕ), (1128 : ℕ), (417 : ℕ), (1666 : ℕ)].getD ↑x4 (0 : ℕ) &&& x3 = (0 : ℕ)) else x3.testBit (↑x4 - (6 : ℕ))) =               Bool.false) := by
  rintro ⟨C,hm,_,size,hp,hn⟩
  obtain ⟨D,hl,le,hc,hneg⟩ := PEqualNP.Outside.L_meta_18879_aux.ProjectiveSliceIncidence.instance_dag C hm hp hn
  exact PEqualNP.Outside.L_meta_18879_aux.ProjectiveSliceIncidence.excludes hl (le.trans size) hc hneg

