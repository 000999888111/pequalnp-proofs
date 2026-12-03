import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60921

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (x y : List Bool)
    (hl : x.length = y.length) (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ j, (W gs x).getD j false = true → (W gs y).getD j false = true := by
  induction gs using List.reverseRecOn with
  | nil => intro j; simpa [W_nil] using h j
  | append_singleton gs g ih =>
    have ih' := ih (fun g' h' => hm g' (by simp [h']))
    have hlx : (W gs x).length = (W gs y).length := by rw [W_length, W_length, hl]
    intro j
    rw [W_snoc, W_snoc]
    rcases Nat.lt_trichotomy j (W gs x).length with hlt | heq | hgt
    · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (by omega)]
      exact ih' j
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      have e1 : j - (W gs x).length = 0 := by omega
      have e2 : j - (W gs y).length = 0 := by omega
      rw [e1, e2]
      simp only [List.getD_cons_zero]
      rcases hm g (by simp) with ho | ho
      · rw [ho]
        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
        rintro hx b ⟨a, ha, rfl⟩
        exact ih' a (hx _ ⟨a, ha, rfl⟩)
      · rw [ho]
        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
        rintro ⟨b, ⟨a, ha, rfl⟩, hb⟩
        exact ⟨_, ⟨a, ha, rfl⟩, ih' a hb⟩
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      intro hf; exact absurd hf (by simp)

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (k : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD k false = true ↔ k = u.val ∨ k = n + v.val := by
  unfold PEqualNP.Represents.oneEach
  by_cases hk : k < n
  · rw [List.getD_append _ _ _ _ (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, hk]
    constructor
    · intro h; left; rw [← h]
    · rintro (h | h)
      · subst h; rfl
      · omega
  · rw [List.getD_append_right _ _ _ _ (by simpa using hk)]
    simp only [List.length_ofFn]
    have hu := u.isLt
    have hv := v.isLt
    by_cases h2 : k - n < m
    · simp [List.getD_eq_getElem?_getD, h2, Fin.ext_iff]
      omega
    · simp [List.getD_eq_getElem?_getD, h2]
      omega

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

def sv (s : Option ℕ) (ws : List Bool) : Bool :=
  match s with
  | none => false
  | some j => ws.getD j false

def rn (N B : ℕ) (f : ℕ → Option ℕ) (gs : List Gate) : List Gate :=
  gs.foldl (fun acc g => acc ++ [⟨g.op, g.inputs.map
    (fun j => if j < N then (f j).getD (B + acc.length) else j - N + B)⟩]) []

theorem rn_snoc (N B : ℕ) (f : ℕ → Option ℕ) (gs : List Gate) (g : Gate) :
    rn N B f (gs ++ [g]) = rn N B f gs ++ [⟨g.op, g.inputs.map
      (fun j => if j < N then (f j).getD (B + (rn N B f gs).length) else j - N + B)⟩] := by
  simp [rn, List.foldl_append]

theorem rn_length (N B : ℕ) (f : ℕ → Option ℕ) (gs : List Gate) : (rn N B f gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => rw [rn_snoc]; simp [ih]

theorem rn_mono (N B : ℕ) (f : ℕ → Option ℕ) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ rn N B f gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  induction gs using List.reverseRecOn with
  | nil => intro g hg; simp [rn] at hg
  | append_singleton gs g0 ih =>
    intro g hg
    rw [rn_snoc] at hg
    rcases List.mem_append.mp hg with h | h
    · exact ih (fun g' h' => hm g' (by simp [h'])) g h
    · rw [List.mem_singleton] at h
      subst h
      have := hm g0 (by simp)
      exact ⟨this.1, by simpa using this.2⟩

theorem ren_main (N N' : ℕ) (f : ℕ → Option ℕ) (pre : List Gate)
    (hf : ∀ i s, f i = some s → s < N' + pre.length) (x x' : List Bool)
    (hx : x.length = N) (hx' : x'.length = N')
    (hin : ∀ i, i < N → x.getD i false = sv (f i) (W pre x')) :
    ∀ (gs : List Gate) (k : ℕ), (W (pre ++ rn N (N' + pre.length) f gs) x').getD (N' + pre.length + k) false
      = (W gs x).getD (N + k) false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro k
    rw [List.getD_eq_default _ _ (by simp [rn, W_length, hx']), List.getD_eq_default _ _ (by simp [W_nil, hx])]
  | append_singleton gs g ih =>
    intro k
    have hl1 : (W (pre ++ rn N (N' + pre.length) f gs) x').length = N' + pre.length + gs.length := by
      rw [W_length, hx', List.length_append, rn_length]; omega
    have hl2 : (W gs x).length = N + gs.length := by rw [W_length, hx]
    rw [rn_snoc, ← List.append_assoc, W_snoc, W_snoc]
    rcases Nat.lt_trichotomy k gs.length with hlt | heq | hgt
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      exact ih k
    · subst heq
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      simp only [hl1, hl2, Nat.sub_self, List.getD_cons_zero, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp]
      by_cases hj : j < N
      · simp only [hj, ite_true]
        rw [W_input gs x j (by omega), hin j hj, rn_length]
        cases hfj : f j with
        | none =>
          simp only [Option.getD_none, sv]
          exact List.getD_eq_default _ _ (by omega)
        | some s =>
          simp only [Option.getD_some, sv]
          exact W_stable pre _ x' s (by rw [hx']; exact hf j s hfj)
      · simp only [hj, ite_false]
        have e1 : j - N + (N' + pre.length) = N' + pre.length + (j - N) := by omega
        rw [e1, ih (j - N)]
        congr 1
        omega
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem ren_out (N N' : ℕ) (f : ℕ → Option ℕ) (pre : List Gate)
    (hf : ∀ i s, f i = some s → s < N' + pre.length) (x x' : List Bool)
    (hx : x.length = N) (hx' : x'.length = N')
    (hin : ∀ i, i < N → x.getD i false = sv (f i) (W pre x')) (gs : List Gate) (o : ℕ) :
    (W (pre ++ rn N (N' + pre.length) f gs) x').getD
      (if o < N then (f o).getD (N' + pre.length + gs.length) else o - N + (N' + pre.length)) false
      = (W gs x).getD o false := by
  by_cases ho : o < N
  · simp only [ho, ite_true]
    rw [W_input gs x o (by omega), hin o ho]
    cases hfo : f o with
    | none =>
      simp only [Option.getD_none, sv]
      exact List.getD_eq_default _ _ (by rw [W_length, hx', List.length_append, rn_length]; omega)
    | some s =>
      simp only [Option.getD_some, sv]
      exact W_stable pre _ x' s (by rw [hx']; exact hf o s hfo)
  · simp only [ho, ite_false]
    have e1 : o - N + (N' + pre.length) = N' + pre.length + (o - N) := by omega
    rw [e1, ren_main N N' f pre hf x x' hx hx' hin gs (o - N)]
    congr 1
    omega

theorem and_val (V : List Bool) : ∀ srcs : List (Option ℕ),
    (srcs.map (fun s => sv s V)).all id
      = (decide (none ∉ srcs) && ((srcs.filterMap id).map (fun j => V.getD j false)).all id) := by
  intro srcs
  induction srcs with
  | nil => simp
  | cons a t ih =>
    cases a with
    | none => simp [sv]
    | some j =>
      have e : (some j :: t).filterMap id = j :: t.filterMap id := rfl
      have e2 : decide (none ∉ some j :: t) = decide (none ∉ t) := by simp
      have e3 : sv (some j) V = V.getD j false := rfl
      rw [e, e2]
      simp only [List.map_cons, List.all_cons, ih, e3, id]
      rw [Bool.and_left_comm]

theorem or_val (V : List Bool) : ∀ srcs : List (Option ℕ),
    (srcs.map (fun s => sv s V)).any id
      = ((srcs.filterMap id).map (fun j => V.getD j false)).any id := by
  intro srcs
  induction srcs with
  | nil => simp
  | cons a t ih =>
    cases a with
    | none => simpa [sv] using ih
    | some j =>
      have e : (some j :: t).filterMap id = j :: t.filterMap id := rfl
      have e3 : sv (some j) V = V.getD j false := rfl
      rw [e]
      simp only [List.map_cons, List.any_cons, ih, e3, id]

theorem head_val (V : List Bool) (l : List ℕ) (hl : l.length ≤ 1) :
    (l.map (fun j => V.getD j false)).any id = sv l.head? V := by
  cases l with
  | nil => simp [sv]
  | cons a t =>
    cases t with
    | nil => simp [sv]
    | cons b t' => simp at hl

theorem none_len : ∀ l : List (Option ℕ), none ∈ l → (l.filterMap id).length + 1 ≤ l.length := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro h
    cases a with
    | none =>
      have := List.length_filterMap_le id t
      have e : (none :: t).filterMap id = t.filterMap id := rfl
      rw [e]
      simp only [List.length_cons]; omega
    | some j =>
      have h' : none ∈ t := by simpa using h
      have := ih h'
      have e : (some j :: t).filterMap id = j :: t.filterMap id := rfl
      rw [e]
      simp only [List.length_cons]; omega

def estepAnd (N : ℕ) (st : List Gate × List (Option ℕ)) (ins : List ℕ) : List Gate × List (Option ℕ) :=
  if none ∈ ins.map (fun j => st.2.getD j none) then (st.1, st.2 ++ [none])
  else (st.1 ++ [⟨GateOp.and, (ins.map (fun j => st.2.getD j none)).filterMap id⟩],
    st.2 ++ [some (N + st.1.length)])

def estepOr (N : ℕ) (st : List Gate × List (Option ℕ)) (ins : List ℕ) : List Gate × List (Option ℕ) :=
  if ((ins.map (fun j => st.2.getD j none)).filterMap id).length ≤ 1 then
    (st.1, st.2 ++ [((ins.map (fun j => st.2.getD j none)).filterMap id).head?])
  else (st.1 ++ [⟨GateOp.or, (ins.map (fun j => st.2.getD j none)).filterMap id⟩],
    st.2 ++ [some (N + st.1.length)])

def estep (N : ℕ) (st : List Gate × List (Option ℕ)) (g : Gate) : List Gate × List (Option ℕ) :=
  match g.op with
  | GateOp.and => estepAnd N st g.inputs
  | _ => estepOr N st g.inputs

theorem estep_spec (N : ℕ) (st : List Gate × List (Option ℕ)) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) :
    (∃ src, estep N st g = (st.1, st.2 ++ [src]) ∧
      (∀ s, src = some s → ∃ j, st.2.getD j none = some s) ∧
      ∀ V : List Bool, g.op.eval ((g.inputs.map (fun j => st.2.getD j none)).map (fun s => sv s V)) = sv src V)
    ∨ (∃ g', estep N st g = (st.1 ++ [g'], st.2 ++ [some (N + st.1.length)]) ∧
      (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ g.inputs.length ∧
      ∀ V : List Bool, g'.op.eval (g'.inputs.map (fun j => V.getD j false))
        = g.op.eval ((g.inputs.map (fun j => st.2.getD j none)).map (fun s => sv s V))) := by
  rcases hg with hg | hg
  · by_cases hn : none ∈ g.inputs.map (fun j => st.2.getD j none)
    · left
      have he : estep N st g = (st.1, st.2 ++ [none]) := by
        simp only [estep, hg, estepAnd, hn, ite_true]
      refine ⟨none, he, (fun s h => by cases h), ?_⟩
      intro V
      rw [hg]
      have hd : decide (none ∉ g.inputs.map (fun j => st.2.getD j none)) = false := by simpa using hn
      simp only [GateOp.eval, and_val, hd, Bool.false_and]
      rfl
    · right
      have he : estep N st g = (st.1 ++ [⟨GateOp.and, (g.inputs.map (fun j => st.2.getD j none)).filterMap id⟩],
          st.2 ++ [some (N + st.1.length)]) := by
        simp only [estep, hg, estepAnd, hn, ite_false]
      refine ⟨⟨GateOp.and, (g.inputs.map (fun j => st.2.getD j none)).filterMap id⟩, he, Or.inl rfl, ?_, ?_⟩
      · have := List.length_filterMap_le id (g.inputs.map (fun j => st.2.getD j none))
        simpa using this
      · intro V
        rw [hg]
        have hd : decide (none ∉ g.inputs.map (fun j => st.2.getD j none)) = true := by simpa using hn
        simp only [GateOp.eval, and_val, hd, Bool.true_and]
  · by_cases hl : ((g.inputs.map (fun j => st.2.getD j none)).filterMap id).length ≤ 1
    · left
      have he : estep N st g = (st.1, st.2 ++ [((g.inputs.map (fun j => st.2.getD j none)).filterMap id).head?]) := by
        simp only [estep, hg, estepOr, hl, ite_true]
      refine ⟨((g.inputs.map (fun j => st.2.getD j none)).filterMap id).head?, he, ?_, ?_⟩
      · intro s hs
        have hmem : s ∈ (g.inputs.map (fun j => st.2.getD j none)).filterMap id := List.mem_of_mem_head? hs
        rw [List.mem_filterMap] at hmem
        obtain ⟨a, ha, ha'⟩ := hmem
        simp only [id] at ha'
        subst ha'
        obtain ⟨j, _, hj⟩ := List.mem_map.mp ha
        exact ⟨j, hj⟩
      · intro V
        rw [hg]
        simp only [GateOp.eval, or_val]
        exact head_val V _ hl
    · right
      have he : estep N st g = (st.1 ++ [⟨GateOp.or, (g.inputs.map (fun j => st.2.getD j none)).filterMap id⟩],
          st.2 ++ [some (N + st.1.length)]) := by
        simp only [estep, hg, estepOr, hl, ite_false]
      refine ⟨⟨GateOp.or, (g.inputs.map (fun j => st.2.getD j none)).filterMap id⟩, he, Or.inr rfl, ?_, ?_⟩
      · have := List.length_filterMap_le id (g.inputs.map (fun j => st.2.getD j none))
        simpa using this
      · intro V
        rw [hg]
        simp only [GateOp.eval, or_val]

theorem estep_skip (N : ℕ) (st : List Gate × List (Option ℕ)) (g : Gate)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (hl : g.inputs.length ≤ 2) (w : ℕ) (hw : w ∈ g.inputs)
    (hn : st.2.getD w none = none) : (estep N st g).1 = st.1 := by
  have hmem : none ∈ g.inputs.map (fun j => st.2.getD j none) := List.mem_map.mpr ⟨w, hw, hn⟩
  rcases hg with hg | hg
  · simp only [estep, hg, estepAnd, hmem, ite_true]
  · have h1 := none_len _ hmem
    have h2 : (g.inputs.map (fun j => st.2.getD j none)).length ≤ 2 := by simpa using hl
    have h3 : ((g.inputs.map (fun j => st.2.getD j none)).filterMap id).length ≤ 1 := by omega
    simp only [estep, hg, estepOr, h3, ite_true]

def elim (N w : ℕ) (gs : List Gate) : List Gate × List (Option ℕ) :=
  gs.foldl (estep N) ([], (List.range N).map (fun j => if j = w then none else some j))

theorem elim_snoc (N w : ℕ) (gs : List Gate) (g : Gate) :
    elim N w (gs ++ [g]) = estep N (elim N w gs) g := by
  simp [elim, List.foldl_append]

theorem init_getD (N w j : ℕ) :
    ((List.range N).map (fun j => if j = w then none else some j)).getD j none
      = if j < N then (if j = w then none else some j) else none := by
  by_cases hj : j < N
  · simp [List.getD_eq_getElem?_getD, hj]
  · simp [List.getD_eq_getElem?_getD, hj]

theorem elim_struct (N w : ℕ) (hw : w < N) : ∀ gs : List Gate,
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    (∀ g ∈ (elim N w gs).1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
    (elim N w gs).1.length ≤ gs.length ∧
    ((∃ g ∈ gs, w ∈ g.inputs) → (elim N w gs).1.length + 1 ≤ gs.length) ∧
    (elim N w gs).2.getD w none = none ∧
    (elim N w gs).2.length = N + gs.length ∧
    (∀ j s, (elim N w gs).2.getD j none = some s → s < N + (elim N w gs).1.length) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨by intro g hg; simp [elim] at hg, by simp [elim], by rintro ⟨g, hg, _⟩; simp at hg, ?_, by simp [elim], ?_⟩
    · show ((List.range N).map (fun j => if j = w then none else some j)).getD w none = none
      rw [init_getD]; simp [hw]
    · intro j s' h
      have h' : ((List.range N).map (fun j => if j = w then none else some j)).getD j none = some s' := h
      rw [init_getD] at h'
      by_cases hj : j < N
      · by_cases hjw : j = w
        · simp [hjw] at h'
        · simp only [hj, hjw, ite_true, ite_false, Option.some.injEq] at h'
          show s' < N + 0
          omega
      · simp [hj] at h'
  | append_singleton gs g ih =>
    intro hm
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih (fun g' h' => hm g' (by simp [h']))
    have hg := hm g (by simp)
    rw [elim_snoc]
    rcases estep_spec N (elim N w gs) g hg.1 with ⟨src, he, hsrc, _⟩ | ⟨g', he, hg'1, hg'2, _⟩
    · rw [he]
      refine ⟨i1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_, ?_, ?_⟩
      · rintro ⟨g0, hg0, hw0⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hg0 with h | h
        · have := i3 ⟨g0, h, hw0⟩; omega
        · omega
      · show ((elim N w gs).2 ++ [src]).getD w none = none
        rw [List.getD_append _ _ _ _ (by omega)]; exact i4
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro j s' h
        have h' : ((elim N w gs).2 ++ [src]).getD j none = some s' := h
        show s' < N + (elim N w gs).1.length
        rcases Nat.lt_trichotomy j (elim N w gs).2.length with hlt | heq | hgt
        · rw [List.getD_append _ _ _ _ hlt] at h'
          exact i6 j s' h'
        · rw [List.getD_append_right _ _ _ _ (by omega), heq, Nat.sub_self, List.getD_cons_zero] at h'
          obtain ⟨j', hj'⟩ := hsrc s' h'
          exact i6 j' s' hj'
        · rw [List.getD_eq_default _ _ (by simp; omega)] at h'
          cases h'
    · rw [he]
      refine ⟨?_, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_append.mp hg0 with h | h
        · exact i1 g0 h
        · rw [List.mem_singleton] at h; subst h
          exact ⟨hg'1, by omega⟩
      · rintro ⟨g0, hg0, hw0⟩
        simp only [List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hg0 with h | h
        · have := i3 ⟨g0, h, hw0⟩; omega
        · rw [List.mem_singleton] at h; subst h
          have hs := estep_skip N (elim N w gs) g0 hg.1 hg.2 w hw0 i4
          rw [he] at hs
          have hl := congrArg List.length hs
          simp at hl
      · show ((elim N w gs).2 ++ [some (N + (elim N w gs).1.length)]).getD w none = none
        rw [List.getD_append _ _ _ _ (by omega)]; exact i4
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro j s' h
        have h' : ((elim N w gs).2 ++ [some (N + (elim N w gs).1.length)]).getD j none = some s' := h
        show s' < N + ((elim N w gs).1 ++ [g']).length
        simp only [List.length_append, List.length_cons, List.length_nil]
        rcases Nat.lt_trichotomy j (elim N w gs).2.length with hlt | heq | hgt
        · rw [List.getD_append _ _ _ _ hlt] at h'
          have := i6 j s' h'; omega
        · rw [List.getD_append_right _ _ _ _ (by omega), heq, Nat.sub_self, List.getD_cons_zero] at h'
          cases h'; omega
        · rw [List.getD_eq_default _ _ (by simp; omega)] at h'
          cases h'

theorem elim_val (N w : ℕ) (hw : w < N) (x : List Bool) (hx : x.length = N) (hxw : x.getD w false = false) :
    ∀ gs : List Gate, (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    ∀ j, (W gs x).getD j false = sv ((elim N w gs).2.getD j none) (W (elim N w gs).1 x) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ j
    show x.getD j false = sv (((List.range N).map (fun j => if j = w then none else some j)).getD j none) (W [] x)
    rw [init_getD, W_nil]
    by_cases hj : j < N
    · by_cases hjw : j = w
      · subst hjw
        simp only [hj, ite_true, sv]; exact hxw
      · simp only [hj, hjw, ite_true, ite_false, sv]
    · simp only [hj, ite_false, sv]
      exact List.getD_eq_default _ _ (by omega)
  | append_singleton gs g ih =>
    intro hm j
    have hm' : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 :=
      fun g' h' => hm g' (by simp [h'])
    have ih' := ih hm'
    obtain ⟨_, _, _, _, i5, i6⟩ := elim_struct N w hw gs hm'
    have hg := hm g (by simp)
    have hvals : g.inputs.map (fun i => (W gs x).getD i false)
        = (g.inputs.map (fun j => (elim N w gs).2.getD j none)).map (fun s => sv s (W (elim N w gs).1 x)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      exact ih' i
    have hl1 : (W gs x).length = N + gs.length := by rw [W_length, hx]
    have hl2 : (W (elim N w gs).1 x).length = N + (elim N w gs).1.length := by rw [W_length, hx]
    rw [elim_snoc, W_snoc, hvals]
    rcases estep_spec N (elim N w gs) g hg.1 with ⟨src, he, _, hv⟩ | ⟨g', he, _, _, hv⟩
    · rw [he]
      show _ = sv (((elim N w gs).2 ++ [src]).getD j none) (W (elim N w gs).1 x)
      rcases Nat.lt_trichotomy j (N + gs.length) with hlt | heq | hgt
      · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        exact ih' j
      · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
        have e1 : j - (W gs x).length = 0 := by omega
        have e2 : j - (elim N w gs).2.length = 0 := by omega
        rw [e1, e2, List.getD_cons_zero, List.getD_cons_zero]
        exact hv _
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
        rfl
    · rw [he]
      show _ = sv (((elim N w gs).2 ++ [some (N + (elim N w gs).1.length)]).getD j none)
        (W ((elim N w gs).1 ++ [g']) x)
      rw [W_snoc, hv]
      rcases Nat.lt_trichotomy j (N + gs.length) with hlt | heq | hgt
      · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega), ih' j]
        cases hs : (elim N w gs).2.getD j none with
        | none => rfl
        | some s' =>
          have := i6 j s' hs
          show (W (elim N w gs).1 x).getD s' false = List.getD (_ ++ _) s' false
          rw [List.getD_append _ _ _ _ (by omega)]
      · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
        have e1 : j - (W gs x).length = 0 := by omega
        have e2 : j - (elim N w gs).2.length = 0 := by omega
        rw [e1, e2, List.getD_cons_zero, List.getD_cons_zero]
        show _ = List.getD (_ ++ _) (N + (elim N w gs).1.length) false
        rw [List.getD_append_right _ _ _ _ (by omega)]
        have e3 : N + (elim N w gs).1.length - (W (elim N w gs).1 x).length = 0 := by omega
        rw [e3, List.getD_cons_zero]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
        rfl

theorem indep (w : ℕ) (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, i ≠ w → x.getD i false = y.getD i false) :
    ∀ gs : List Gate, (∀ g ∈ gs, w ∉ g.inputs) →
    ∀ j, j ≠ w → (W gs x).getD j false = (W gs y).getD j false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _ j hj; simpa [W_nil] using h j hj
  | append_singleton gs g ih =>
    intro hg j hj
    have ih' := ih (fun g' h' => hg g' (by simp [h']))
    have hlx : (W gs x).length = (W gs y).length := by rw [W_length, W_length, hl]
    rw [W_snoc, W_snoc]
    rcases Nat.lt_trichotomy j (W gs x).length with hlt | heq | hgt
    · rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ (by omega)]
      exact ih' j hj
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      have e1 : j - (W gs x).length = 0 := by omega
      have e2 : j - (W gs y).length = 0 := by omega
      rw [e1, e2, List.getD_cons_zero, List.getD_cons_zero]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact ih' i (fun hiw => hg g (by simp) (hiw ▸ hi))
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def jointW {n m : ℕ} (A : Fin n → Fin m → Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (o t : ℕ),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gs.length ≤ s ∧
    (∀ u v, (W gs (PEqualNP.Represents.oneEach u v)).getD o false = A u v) ∧
    (∀ u v, (W gs (PEqualNP.Represents.oneEach u v)).getD t false = !(A u v))

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (PEqualNP.Represents.oneEach u v).length = n + m := by
  simp [PEqualNP.Represents.oneEach]

theorem transferX {n' m' : ℕ} (B : Fin n' → Fin m' → Bool) (N : ℕ) (gs : List Gate) (o t : ℕ)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (pre : List Gate) (hpre : ∀ g ∈ pre, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (f : ℕ → Option ℕ) (hf : ∀ i s, f i = some s → s < n' + m' + pre.length)
    (h : ∀ (a : Fin n') (b : Fin m'), ∃ x : List Bool, x.length = N ∧
      (W gs x).getD o false = B a b ∧ (W gs x).getD t false = !(B a b) ∧
      ∀ i, i < N → x.getD i false = sv (f i) (W pre (PEqualNP.Represents.oneEach a b))) :
    jointW B (gs.length + pre.length) := by
  refine ⟨pre ++ rn N (n' + m' + pre.length) f gs,
    (if o < N then (f o).getD (n' + m' + pre.length + gs.length) else o - N + (n' + m' + pre.length)),
    (if t < N then (f t).getD (n' + m' + pre.length + gs.length) else t - N + (n' + m' + pre.length)),
    ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h1
    · exact hpre g h1
    · exact rn_mono _ _ _ gs hm g h1
  · rw [List.length_append, rn_length]; omega
  · intro a b
    obtain ⟨x, hx, h1, _, h3⟩ := h a b
    rw [ren_out N (n' + m') f pre hf x _ hx (oneEach_len a b) h3 gs o, h1]
  · intro a b
    obtain ⟨x, hx, _, h2, h3⟩ := h a b
    rw [ren_out N (n' + m') f pre hf x _ hx (oneEach_len a b) h3 gs t, h2]

theorem inj_f {n m n' m' : ℕ} (p : Fin n' → Fin n) (q : Fin m' → Fin m)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ f : ℕ → Option ℕ, (∀ i s, f i = some s → s < n' + m') ∧
      ∀ (a : Fin n') (b : Fin m') (i : ℕ), i < n + m →
        (PEqualNP.Represents.oneEach (p a) (q b)).getD i false
          = sv (f i) (PEqualNP.Represents.oneEach a b) := by
  classical
  refine ⟨fun i => if h : ∃ a : Fin n', (p a).val = i then some (Classical.choose h).val
    else if h2 : ∃ b : Fin m', n + (q b).val = i then some (n' + (Classical.choose h2).val) else none, ?_, ?_⟩
  · intro i s hs
    by_cases h1 : ∃ a : Fin n', (p a).val = i
    · simp only [h1, ↓reduceDIte, Option.some.injEq] at hs
      have := (Classical.choose h1).isLt; omega
    · by_cases h2 : ∃ b : Fin m', n + (q b).val = i
      · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hs
        have := (Classical.choose h2).isLt; omega
      · simp [h1, h2] at hs
  · intro a b i _
    apply Bool.eq_iff_iff.mpr
    rw [oneEach_getD]
    by_cases h1 : ∃ a : Fin n', (p a).val = i
    · have hc := Classical.choose_spec h1
      simp only [h1, ↓reduceDIte, sv]
      rw [oneEach_getD]
      have hlt := (Classical.choose h1).isLt
      have hpl := (p (Classical.choose h1)).isLt
      constructor
      · rintro (h | h)
        · left
          have : p (Classical.choose h1) = p a := Fin.ext (hc.trans h)
          rw [hp this]
        · omega
      · rintro (h | h)
        · left
          have : Classical.choose h1 = a := Fin.ext h
          rw [← hc, this]
        · omega
    · by_cases h2 : ∃ b : Fin m', n + (q b).val = i
      · have hc := Classical.choose_spec h2
        simp only [h1, h2, ↓reduceDIte, sv]
        rw [oneEach_getD]
        have hal := a.isLt
        have hpl := (p a).isLt
        constructor
        · rintro (h | h)
          · omega
          · right
            have : q (Classical.choose h2) = q b := Fin.ext (by omega)
            rw [hq this]
        · rintro (h | h)
          · omega
          · right
            have : Classical.choose h2 = b := Fin.ext (by omega)
            rw [← hc, this]
      · simp only [h1, h2, ↓reduceDIte, sv]
        constructor
        · rintro (h | h)
          · exact absurd ⟨a, h.symm⟩ h1
          · exact absurd ⟨b, h.symm⟩ h2
        · intro h; cases h

theorem reindex {n m n' m' : ℕ} (A : Fin n → Fin m → Bool) (p : Fin n' → Fin n) (q : Fin m' → Fin m)
    (hp : Function.Injective p) (hq : Function.Injective q) (s : ℕ) :
    jointW A s → jointW (fun a b => A (p a) (q b)) s := by
  rintro ⟨gs, o, t, hm, hlen, ho, ht⟩
  obtain ⟨f, hf1, hf2⟩ := inj_f p q hp hq
  obtain ⟨gs', o', t', hm', hlen', ho', ht'⟩ := transferX (fun a b => A (p a) (q b)) (n + m) gs o t hm []
    (by intro g hg; simp at hg) f (by simpa using hf1)
    (fun a b => ⟨PEqualNP.Represents.oneEach (p a) (q b), oneEach_len _ _, ho _ _, ht _ _,
      fun i hi => by rw [W_nil]; exact hf2 a b i hi⟩)
  exact ⟨gs', o', t', hm', by simp at hlen'; omega, ho', ht'⟩

theorem transpose {n m : ℕ} (A : Fin n → Fin m → Bool) (s : ℕ) :
    jointW A s → jointW (fun (j : Fin m) (i : Fin n) => A i j) s := by
  rintro ⟨gs, o, t, hm, hlen, ho, ht⟩
  obtain ⟨gs', o', t', hm', hlen', ho', ht'⟩ := transferX (fun (j : Fin m) (i : Fin n) => A i j) (n + m) gs o t hm []
    (by intro g hg; simp at hg)
    (fun i => if i < n then some (m + i) else if i < n + m then some (i - n) else none)
    (by
      intro i s' hs
      by_cases hi : i < n
      · simp only [hi, ite_true, Option.some.injEq] at hs
        simp only [List.length_nil]; omega
      · by_cases hi2 : i < n + m
        · simp only [hi, hi2, ite_true, ite_false, Option.some.injEq] at hs
          simp only [List.length_nil]; omega
        · simp [hi, hi2] at hs)
    (fun a b => ⟨PEqualNP.Represents.oneEach b a, oneEach_len _ _, ho _ _, ht _ _, by
      intro i hi
      rw [W_nil]
      apply Bool.eq_iff_iff.mpr
      have ha := a.isLt
      have hb := b.isLt
      by_cases hin : i < n
      · simp only [hin, ite_true, sv]
        rw [oneEach_getD, oneEach_getD]; omega
      · simp only [hin, hi, ite_true, ite_false, sv]
        rw [oneEach_getD, oneEach_getD]; omega⟩)
  exact ⟨gs', o', t', hm', by simp at hlen'; omega, ho', ht'⟩

theorem del_row {n m : ℕ} (B : Fin (n + 1) → Fin m → Bool) (u u' : Fin (n + 1)) (hne : u ≠ u')
    (hrow : ∀ v, B u v = B u' v) (v0 : Fin m) (hvar : ∃ u1 u2 v, B u1 v ≠ B u2 v) (s : ℕ) :
    jointW B s → ∃ s', s' + 1 ≤ s ∧ jointW (fun a v => B (u.succAbove a) v) s' := by
  rintro ⟨gs, o, t, hm, hlen, ho, ht⟩
  have hw : u.val < n + 1 + m := by have := u.isLt; omega
  have t1 : (PEqualNP.Represents.oneEach u v0).getD u.val false = true :=
    (oneEach_getD u v0 u.val).mpr (Or.inl rfl)
  have t2 : (PEqualNP.Represents.oneEach u' v0).getD u.val false = false := by
    cases hc : (PEqualNP.Represents.oneEach u' v0).getD u.val false
    · rfl
    · rcases (oneEach_getD u' v0 u.val).mp hc with h | h
      · exact absurd (Fin.ext h) hne
      · have := u.isLt; omega
  have hread : ∃ g ∈ gs, u.val ∈ g.inputs := by
    by_contra hno
    have hno' : ∀ g ∈ gs, u.val ∉ g.inputs := fun g hg hin => hno ⟨g, hg, hin⟩
    by_cases hou : o = u.val
    · have h1 := ho u v0
      have h2 := ho u' v0
      rw [hou, W_input gs _ _ (by rw [oneEach_len]; exact hw)] at h1 h2
      rw [t1] at h1; rw [t2] at h2
      rw [hrow v0] at h1; rw [← h1] at h2; cases h2
    · by_cases htu : t = u.val
      · have h1 := ht u v0
        have h2 := ht u' v0
        rw [htu, W_input gs _ _ (by rw [oneEach_len]; exact hw)] at h1 h2
        rw [t1] at h1; rw [t2] at h2
        rw [hrow v0] at h1; rw [← h1] at h2; cases h2
      · have key : ∀ (u'' : Fin (n + 1)) (v : Fin m), B u v = B u'' v := by
          intro u'' v
          have hy : ∀ k, (List.ofFn (fun k : Fin (n + 1 + m) => decide (k.val = n + 1 + v.val))).getD k false
              = decide (k = n + 1 + v.val) := by
            intro k
            have hv := v.isLt
            by_cases hk : k < n + 1 + m
            · simp [List.getD_eq_getElem?_getD, hk]
            · simp [List.getD_eq_getElem?_getD, hk]; omega
          have hyl : (List.ofFn (fun k : Fin (n + 1 + m) => decide (k.val = n + 1 + v.val))).length = n + 1 + m := by
            simp
          have hind := indep u.val (PEqualNP.Represents.oneEach u v)
            (List.ofFn (fun k : Fin (n + 1 + m) => decide (k.val = n + 1 + v.val)))
            (by rw [oneEach_len, hyl])
            (by
              intro i hi
              apply Bool.eq_iff_iff.mpr
              rw [oneEach_getD, hy]
              simp only [decide_eq_true_eq]
              constructor
              · rintro (h | h)
                · exact absurd h hi
                · exact h
              · exact Or.inr) gs hno'
          have hmo := mono gs (fun g hg => (hm g hg).1)
            (List.ofFn (fun k : Fin (n + 1 + m) => decide (k.val = n + 1 + v.val)))
            (PEqualNP.Represents.oneEach u'' v) (by rw [hyl, oneEach_len])
            (by
              intro i
              rw [hy, oneEach_getD]
              simp only [decide_eq_true_eq]
              exact Or.inr)
          have a1 : B u v = true → B u'' v = true := by
            intro h
            rw [← ho u'' v]
            apply hmo
            rw [← hind o hou, ho u v]
            exact h
          have a2 : B u v = false → B u'' v = false := by
            intro h
            have h3 : (W gs (PEqualNP.Represents.oneEach u'' v)).getD t false = true := by
              apply hmo
              rw [← hind t htu, ht u v, h]
              rfl
            rw [ht u'' v] at h3
            simpa using h3
          cases hb : B u v
          · exact (a2 hb).symm
          · exact (a1 hb).symm
        obtain ⟨u1, u2, v, hne'⟩ := hvar
        exact hne' ((key u1 v).symm.trans (key u2 v))
  obtain ⟨e1, _, e3, _, _, _⟩ := elim_struct (n + 1 + m) u.val hw gs hm
  have hx0 : ∀ (a : Fin n) (v : Fin m),
      (PEqualNP.Represents.oneEach (u.succAbove a) v).getD u.val false = false := by
    intro a v
    cases hc : (PEqualNP.Represents.oneEach (u.succAbove a) v).getD u.val false
    · rfl
    · rcases (oneEach_getD _ _ _).mp hc with h | h
      · exact absurd (Fin.ext h).symm (Fin.succAbove_ne u a)
      · have := u.isLt; omega
  have hsv : ∀ (src : Option ℕ) (V : List Bool), V.length = n + 1 + m + (elim (n + 1 + m) u.val gs).1.length →
      sv src V = V.getD (src.getD (n + 1 + m + (elim (n + 1 + m) u.val gs).1.length)) false := by
    intro src V hV
    cases src with
    | none => exact (List.getD_eq_default _ _ (by simp only [Option.getD_none]; omega)).symm
    | some j => rfl
  have hWl : ∀ (a : Fin n) (v : Fin m),
      (W (elim (n + 1 + m) u.val gs).1 (PEqualNP.Represents.oneEach (u.succAbove a) v)).length
        = n + 1 + m + (elim (n + 1 + m) u.val gs).1.length := by
    intro a v; rw [W_length, oneEach_len]
  obtain ⟨f, hf1, hf2⟩ := inj_f u.succAbove (id : Fin m → Fin m) Fin.succAbove_right_injective
    Function.injective_id
  have hfin := transferX (fun a v => B (u.succAbove a) v) (n + 1 + m) (elim (n + 1 + m) u.val gs).1
    (((elim (n + 1 + m) u.val gs).2.getD o none).getD (n + 1 + m + (elim (n + 1 + m) u.val gs).1.length))
    (((elim (n + 1 + m) u.val gs).2.getD t none).getD (n + 1 + m + (elim (n + 1 + m) u.val gs).1.length))
    e1 [] (by intro g hg; simp at hg) f (by simpa using hf1)
    (fun a b => ⟨PEqualNP.Represents.oneEach (u.succAbove a) b, oneEach_len _ _,
      by rw [← hsv _ _ (hWl a b), ← elim_val (n + 1 + m) u.val hw _ (oneEach_len _ _) (hx0 a b) gs hm o, ho],
      by rw [← hsv _ _ (hWl a b), ← elim_val (n + 1 + m) u.val hw _ (oneEach_len _ _) (hx0 a b) gs hm t, ht],
      fun i hi => by rw [W_nil]; exact hf2 a b i hi⟩)
  have h3 := e3 hread
  exact ⟨(elim (n + 1 + m) u.val gs).1.length, by omega, by simpa using hfin⟩

theorem add_row {n m : ℕ} (B : Fin (n + 1) → Fin m → Bool) (u u' : Fin (n + 1)) (hne : u ≠ u')
    (hrow : ∀ v, B u v = B u' v) (s : ℕ) :
    jointW (fun a v => B (u.succAbove a) v) s → jointW B (s + 1) := by
  classical
  rintro ⟨gs, o, t, hm, hlen, ho, ht⟩
  have hfin := transferX B (n + m) gs o t hm [⟨GateOp.or, [u.val, u'.val]⟩]
    (by intro g hg; rw [List.mem_singleton] at hg; subst hg; simp)
    (fun i => if h : i < n then (if u.succAbove ⟨i, h⟩ = u' then some (n + 1 + m) else some (u.succAbove ⟨i, h⟩).val)
      else if i < n + m then some (i + 1) else none)
    (by
      intro i s' hs
      simp only [List.length_cons, List.length_nil]
      by_cases hin : i < n
      · by_cases hu' : u.succAbove ⟨i, hin⟩ = u'
        · simp only [hin, hu', ↓reduceDIte, ite_true, Option.some.injEq] at hs; omega
        · simp only [hin, hu', ↓reduceDIte, ite_false, Option.some.injEq] at hs
          have := (u.succAbove ⟨i, hin⟩).isLt; omega
      · by_cases hi2 : i < n + m
        · simp only [hin, hi2, ↓reduceDIte, ite_true, Option.some.injEq] at hs; omega
        · simp [hin, hi2] at hs)
    (by
      intro a b
      obtain ⟨a', ha'⟩ : ∃ a', u.succAbove a' = (if a = u then u' else a) :=
        Fin.exists_succAbove_eq (by
          by_cases hau : a = u
          · simp only [hau, ite_true]; exact hne.symm
          · simp only [hau, ite_false]; exact hau)
      have hB : B (u.succAbove a') b = B a b := by
        rw [ha']
        by_cases hau : a = u
        · simp only [hau, ite_true]; exact (hrow b).symm
        · simp only [hau, ite_false]
      refine ⟨PEqualNP.Represents.oneEach a' b, oneEach_len _ _, (ho a' b).trans hB,
        (ht a' b).trans (congrArg (fun z => !z) hB), ?_⟩
      intro i hi
      have hxl : (PEqualNP.Represents.oneEach a b).length = n + 1 + m := oneEach_len a b
      have hW : W [⟨GateOp.or, [u.val, u'.val]⟩] (PEqualNP.Represents.oneEach a b)
          = PEqualNP.Represents.oneEach a b ++ [((PEqualNP.Represents.oneEach a b).getD u.val false
            || (PEqualNP.Represents.oneEach a b).getD u'.val false)] := by
        have e : ([⟨GateOp.or, [u.val, u'.val]⟩] : List Gate) = [] ++ [⟨GateOp.or, [u.val, u'.val]⟩] := rfl
        rw [e, W_snoc, W_nil]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
      have hal := a.isLt
      have hal' := a'.isLt
      have hbl := b.isLt
      have hul := u.isLt
      have hul' := u'.isLt
      apply Bool.eq_iff_iff.mpr
      by_cases hin : i < n
      · by_cases hu' : u.succAbove ⟨i, hin⟩ = u'
        · simp only [hin, hu', ↓reduceDIte, ite_true, sv]
          rw [hW, List.getD_append_right _ _ _ _ (by omega)]
          have e0 : n + 1 + m - (PEqualNP.Represents.oneEach a b).length = 0 := by omega
          rw [e0, List.getD_cons_zero, Bool.or_eq_true, oneEach_getD, oneEach_getD, oneEach_getD]
          constructor
          · rintro (h | h)
            · have ea : a' = ⟨i, hin⟩ := Fin.ext h.symm
              rw [ea, hu'] at ha'
              by_cases hau : a = u
              · left; left; rw [hau]
              · simp only [hau, ite_false] at ha'
                right; left; rw [ha']
            · omega
          · rintro ((h | h) | (h | h))
            · have hau : a = u := Fin.ext h.symm
              simp only [hau, ite_true] at ha'
              have := Fin.succAbove_right_injective (ha'.trans hu'.symm)
              left; rw [this]
            · omega
            · have hau' : a = u' := Fin.ext h.symm
              have hau : a ≠ u := by rw [hau']; exact hne.symm
              simp only [hau, ite_false] at ha'
              have := Fin.succAbove_right_injective (ha'.trans (hau'.trans hu'.symm))
              left; rw [this]
            · omega
        · simp only [hin, hu', ↓reduceDIte, ite_false, sv]
          have hsl := (u.succAbove ⟨i, hin⟩).isLt
          rw [hW, List.getD_append _ _ _ _ (by omega), oneEach_getD, oneEach_getD]
          constructor
          · rintro (h | h)
            · have ea : a' = ⟨i, hin⟩ := Fin.ext h.symm
              rw [ea] at ha'
              by_cases hau : a = u
              · simp only [hau, ite_true] at ha'
                exact absurd ha' hu'
              · simp only [hau, ite_false] at ha'
                left; rw [ha']
            · omega
          · rintro (h | h)
            · have hsa : u.succAbove ⟨i, hin⟩ = a := Fin.ext h
              have hau : a ≠ u := by rw [← hsa]; exact Fin.succAbove_ne u _
              simp only [hau, ite_false] at ha'
              have := Fin.succAbove_right_injective (ha'.trans hsa.symm)
              left; rw [this]
            · omega
      · simp only [hin, hi, ↓reduceDIte, ite_true, sv]
        rw [hW, List.getD_append _ _ _ _ (by omega), oneEach_getD, oneEach_getD]
        omega)
  obtain ⟨gs', o', t', hm', hlen', ho', ht'⟩ := hfin
  exact ⟨gs', o', t', hm', by simp only [List.length_cons, List.length_nil] at hlen'; omega, ho', ht'⟩

theorem jointW_mono {n m : ℕ} (A : Fin n → Fin m → Bool) (s s' : ℕ) (h : s ≤ s') :
    jointW A s → jointW A s' := by
  rintro ⟨gs, o, t, hm, hlen, ho, ht⟩
  exact ⟨gs, o, t, hm, by omega, ho, ht⟩

theorem row_iff {n m : ℕ} (B : Fin (n + 1) → Fin m → Bool) (u u' : Fin (n + 1)) (hne : u ≠ u')
    (hrow : ∀ v, B u v = B u' v) (v0 : Fin m) (hvar : ∃ u1 u2 v, B u1 v ≠ B u2 v) (s : ℕ) :
    jointW B s ↔ ∃ s', s' + 1 ≤ s ∧ jointW (fun a v => B (u.succAbove a) v) s' := by
  constructor
  · exact del_row B u u' hne hrow v0 hvar s
  · rintro ⟨s', hs, h⟩
    exact jointW_mono B _ _ hs (add_row B u u' hne hrow s' h)

theorem row_case (k : ℕ)
    (ih : ∀ (n m r c : ℕ) (A : Fin r → Fin c → Bool) (p : Fin n → Fin r) (q : Fin m → Fin c),
      (∃ u v j, A u j ≠ A v j) → (∃ i u v, A i u ≠ A i v) →
      Function.Surjective p → Function.Surjective q → (n - r) + (m - c) = k →
      ∀ s, jointW (fun i j => A (p i) (q j)) s ↔ ∃ t, jointW A t ∧ t + k ≤ s)
    (n m r c : ℕ) (A : Fin r → Fin c → Bool) (p : Fin n → Fin r) (q : Fin m → Fin c)
    (hrow : ∃ u v j, A u j ≠ A v j) (hcol : ∃ i u v, A i u ≠ A i v)
    (hp : Function.Surjective p) (hq : Function.Surjective q) (hrn : r < n)
    (hk : (n - r) + (m - c) = k + 1) (s : ℕ) :
    jointW (fun i j => A (p i) (q j)) s ↔ ∃ t, jointW A t ∧ t + (k + 1) ≤ s := by
  have hninj : ¬ Function.Injective p := by
    intro hinj
    have := Fintype.card_le_of_injective p hinj
    simp only [Fintype.card_fin] at this
    omega
  have hex : ∃ u u', p u = p u' ∧ u ≠ u' := by
    by_contra h
    apply hninj
    intro a b hab
    by_contra hne
    exact h ⟨a, b, hab, hne⟩
  obtain ⟨u, u', hpu, hne⟩ := hex
  obtain ⟨n0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hv0 : ∃ v0 : Fin m, True := by
    obtain ⟨_, j, _, _⟩ := hcol
    obtain ⟨b, _⟩ := hq j
    exact ⟨b, trivial⟩
  obtain ⟨v0, _⟩ := hv0
  have hvarB : ∃ u1 u2 v, (fun i j => A (p i) (q j)) u1 v ≠ (fun i j => A (p i) (q j)) u2 v := by
    obtain ⟨u1, u2, j, h⟩ := hrow
    obtain ⟨a1, rfl⟩ := hp u1
    obtain ⟨a2, rfl⟩ := hp u2
    obtain ⟨b, rfl⟩ := hq j
    exact ⟨a1, a2, b, h⟩
  have hp' : Function.Surjective (fun a => p (u.succAbove a)) := by
    intro i
    obtain ⟨a, ha⟩ := hp i
    by_cases hau : a = u
    · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      exact ⟨z, by simp only [hz]; rw [← hpu, ← hau, ha]⟩
    · obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hau
      exact ⟨z, by simp only [hz]; exact ha⟩
  have hI := ih n0 m r c A (fun a => p (u.succAbove a)) q hrow hcol hp' hq (by omega)
  rw [row_iff (fun i j => A (p i) (q j)) u u' hne (fun v => by simp only [hpu]) v0 hvarB s]
  constructor
  · rintro ⟨s', hs, h⟩
    obtain ⟨t, ht, hle⟩ := (hI s').mp h
    exact ⟨t, ht, by omega⟩
  · rintro ⟨t, ht, hle⟩
    exact ⟨t + k, by omega, (hI (t + k)).mpr ⟨t, ht, le_refl _⟩⟩

theorem main_k : ∀ (k n m r c : ℕ) (A : Fin r → Fin c → Bool) (p : Fin n → Fin r) (q : Fin m → Fin c),
    (∃ u v j, A u j ≠ A v j) → (∃ i u v, A i u ≠ A i v) →
    Function.Surjective p → Function.Surjective q → (n - r) + (m - c) = k →
    ∀ s, jointW (fun i j => A (p i) (q j)) s ↔ ∃ t, jointW A t ∧ t + k ≤ s := by
  intro k
  induction k with
  | zero =>
    intro n m r c A p q _ _ hp hq hk s
    have h1 := Fintype.card_le_of_surjective p hp
    have h2 := Fintype.card_le_of_surjective q hq
    simp only [Fintype.card_fin] at h1 h2
    have hn : n = r := by omega
    have hmc : m = c := by omega
    subst hn; subst hmc
    constructor
    · intro h
      have h' := reindex (fun i j => A (p i) (q j)) (Function.surjInv hp) (Function.surjInv hq)
        (Function.injective_surjInv hp) (Function.injective_surjInv hq) s h
      have e : (fun a b => (fun i j => A (p i) (q j)) (Function.surjInv hp a) (Function.surjInv hq b)) = A := by
        funext a b
        simp only [Function.surjInv_eq]
      rw [e] at h'
      exact ⟨s, h', by omega⟩
    · rintro ⟨t, ht, hle⟩
      exact reindex A p q (Finite.injective_iff_surjective.mpr hp) (Finite.injective_iff_surjective.mpr hq) s
        (jointW_mono A _ _ (by omega) ht)
  | succ k ih =>
    intro n m r c A p q hrow hcol hp hq hk s
    by_cases hrn : r < n
    · exact row_case k ih n m r c A p q hrow hcol hp hq hrn hk s
    · have hcm : c < m := by omega
      have hrow' : ∃ u v j, (fun (j : Fin c) (i : Fin r) => A i j) u j ≠ (fun (j : Fin c) (i : Fin r) => A i j) v j := by
        obtain ⟨i, u, v, h⟩ := hcol
        exact ⟨u, v, i, h⟩
      have hcol' : ∃ i u v, (fun (j : Fin c) (i : Fin r) => A i j) i u ≠ (fun (j : Fin c) (i : Fin r) => A i j) i v := by
        obtain ⟨u, v, j, h⟩ := hrow
        exact ⟨j, u, v, h⟩
      have hT := row_case k ih m n c r (fun (j : Fin c) (i : Fin r) => A i j) q p hrow' hcol' hq hp hcm
        (by omega) s
      constructor
      · intro h
        obtain ⟨t, ht, hle⟩ := hT.mp (transpose _ s h)
        exact ⟨t, transpose _ t ht, hle⟩
      · rintro ⟨t, ht, hle⟩
        exact transpose _ s (hT.mpr ⟨t, transpose A t ht, hle⟩)

theorem joint_iff {n m : ℕ} (A : Fin n → Fin m → Bool)
    (hrow : ∃ u v j, A u j ≠ A v j) (s : ℕ) :
    (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : ℕ),
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      C.output < n + m + C.size ∧ tap < n + m + C.size ∧
      PEqualNP.Represents.Represents A C ∧
      PEqualNP.Represents.Represents (fun i j => !(A i j)) ⟨C.gates, tap⟩) ↔ jointW A s := by
  constructor
  · rintro ⟨C, tap, hM, hsz, _, _, hA, hT⟩
    refine ⟨C.gates, C.output, tap, ?_, hsz, hA, hT⟩
    intro g hg
    have := hM g hg
    exact ⟨by simpa using this.1, this.2⟩
  · rintro ⟨gs, o, t, hm, hlen, ho, ht⟩
    obtain ⟨u0, v0, j0, hne⟩ := hrow
    have hl : ∀ (u : Fin n) (v : Fin m), (W gs (PEqualNP.Represents.oneEach u v)).length = n + m + gs.length := by
      intro u v; rw [W_length, oneEach_len]
    refine ⟨⟨gs, o⟩, t, ?_, hlen, ?_, ?_, ho, ht⟩
    · intro g hg
      have := hm g hg
      exact ⟨by simpa using this.1, this.2⟩
    · by_contra hge
      have hz : ∀ u v, A u v = false := by
        intro u v
        rw [← ho u v]
        exact List.getD_eq_default _ _ (by rw [hl]; show n + m + gs.length ≤ o; simp only [Circuit.size] at hge; omega)
      exact hne ((hz u0 j0).trans (hz v0 j0).symm)
    · by_contra hge
      have hz : ∀ u v, A u v = true := by
        intro u v
        have h1 : (W gs (PEqualNP.Represents.oneEach u v)).getD t false = false :=
          List.getD_eq_default _ _ (by rw [hl]; show n + m + gs.length ≤ t; simp only [Circuit.size] at hge; omega)
        rw [ht u v] at h1
        simpa using h1
      exact hne ((hz u0 j0).trans (hz v0 j0).symm)

end PEqualNP.Outside.L_meta_60921

theorem PEqualNP.Outside.L_meta_60921 :
let joint := fun {r c : ℕ} (A : Fin r → Fin c → Bool) (s : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : ℕ),
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
    C.output < r + c + C.size ∧ tap < r + c + C.size ∧
    PEqualNP.Represents.Represents A C ∧
    PEqualNP.Represents.Represents (fun i j => !(A i j)) ⟨C.gates, tap⟩
let varying := fun {r c : ℕ} (A : Fin r → Fin c → Bool) =>
  (∃ u v j, A u j ≠ A v j) ∧ (∃ i u v, A i u ≠ A i v)
∀ (r c n m s : ℕ) (A : Fin r → Fin c → Bool)
    (p : Fin n → Fin r) (q : Fin m → Fin c),
  varying A → Function.Surjective p → Function.Surjective q →
  (joint (fun i j => A (p i) (q j)) s ↔
    ∃ t : ℕ, joint A t ∧ t + (n - r) + (m - c) ≤ s) := by
  intro joint varying r c n m s A p q hvar hp hq
  have hrowB : ∃ u v j, (fun i j => A (p i) (q j)) u j ≠ (fun i j => A (p i) (q j)) v j := by
    obtain ⟨u1, u2, j, h⟩ := hvar.1
    obtain ⟨a1, rfl⟩ := hp u1
    obtain ⟨a2, rfl⟩ := hp u2
    obtain ⟨b, rfl⟩ := hq j
    exact ⟨a1, a2, b, h⟩
  have h1 := PEqualNP.Outside.L_meta_60921.joint_iff (fun i j => A (p i) (q j)) hrowB s
  have h2 := PEqualNP.Outside.L_meta_60921.main_k ((n - r) + (m - c)) n m r c A p q hvar.1 hvar.2 hp hq rfl s
  constructor
  · intro h
    obtain ⟨t, ht, hle⟩ := h2.mp (h1.mp h)
    exact ⟨t, (PEqualNP.Outside.L_meta_60921.joint_iff A hvar.1 t).mpr ht, by omega⟩
  · rintro ⟨t, ht, hle⟩
    exact h1.mpr (h2.mpr ⟨t, (PEqualNP.Outside.L_meta_60921.joint_iff A hvar.1 t).mp ht, by omega⟩)
