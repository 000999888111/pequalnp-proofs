import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60929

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

theorem killW {ι κ : Type} (N w : ℕ) (hw : w < N) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : ι → ℕ) (X : κ → List Bool) (al : κ → Prop) (F : ι → κ → Bool)
    (hX : ∀ k, (X k).length = N)
    (hc : ∀ h k, al k → (W gs (X k)).getD (out h) false = F h k)
    (h0 h1 : ι) (hneg : ∀ k, F h1 k = !F h0 k)
    (D1 : ∃ k k', al k ∧ al k' ∧ (X k).getD w false = true ∧
      (∀ i, i ≠ w → (X k).getD i false = true → (X k').getD i false = true) ∧ F h0 k ≠ F h0 k')
    (D2 : ∃ k, al k ∧ (X k).getD w false ≠ F h0 k)
    (D3 : ∃ k, al k ∧ (X k).getD w false ≠ F h1 k) :
    ∃ (gs' : List Gate) (out' : ι → ℕ),
      (∀ g ∈ gs', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gs'.length + 1 ≤ gs.length ∧
      ∀ h k, al k → (X k).getD w false = false → (W gs' (X k)).getD (out' h) false = F h k := by
  have hread : ∃ g ∈ gs, w ∈ g.inputs := by
    by_contra hno
    have hno' : ∀ g ∈ gs, w ∉ g.inputs := fun g hg hin => hno ⟨g, hg, hin⟩
    by_cases hou : out h0 = w
    · obtain ⟨k, hk, hne⟩ := D2
      apply hne
      rw [← hc h0 k hk, hou, W_input gs _ _ (by rw [hX]; exact hw)]
    · by_cases htu : out h1 = w
      · obtain ⟨k, hk, hne⟩ := D3
        apply hne
        rw [← hc h1 k hk, htu, W_input gs _ _ (by rw [hX]; exact hw)]
      · obtain ⟨k, k', hk, hk', hlit, hle, hne⟩ := D1
        have hy : ∀ j, (List.ofFn (fun j : Fin N => if j.val = w then false else (X k).getD j.val false)).getD j false
            = if j = w then false else (X k).getD j false := by
          intro j
          by_cases hj : j < N
          · simp [List.getD_eq_getElem?_getD, hj]
          · have : (X k).getD j false = false := List.getD_eq_default _ _ (by rw [hX]; omega)
            rw [this, List.getD_eq_default _ _ (by simp; omega)]
            simp
        have hyl : (List.ofFn (fun j : Fin N => if j.val = w then false else (X k).getD j.val false)).length = N := by
          simp
        have hind := indep w (X k) (List.ofFn (fun j : Fin N => if j.val = w then false else (X k).getD j.val false)) ((hX k).trans hyl.symm)
          (by intro i hi; rw [hy]; simp only [hi, ite_false]) gs hno'
        have hmo := mono gs (fun g hg => (hm g hg).1) (List.ofFn (fun j : Fin N => if j.val = w then false else (X k).getD j.val false)) (X k') (hyl.trans (hX k').symm)
          (by
            intro i
            rw [hy]
            by_cases hi : i = w
            · simp [hi]
            · simp only [hi, ite_false]; exact hle i hi)
        apply hne
        have a1 : F h0 k = true → F h0 k' = true := by
          intro h
          rw [← hc h0 k' hk']
          apply hmo
          rw [← hind _ hou, hc h0 k hk]
          exact h
        have a2 : F h0 k = false → F h0 k' = false := by
          intro h
          have h3 : (W gs (X k')).getD (out h1) false = true := by
            apply hmo
            rw [← hind _ htu, hc h1 k hk, hneg, h]
            rfl
          rw [hc h1 k' hk', hneg] at h3
          simpa using h3
        cases hb : F h0 k
        · exact (a2 hb).symm
        · exact (a1 hb).symm
  obtain ⟨e1, _, e3, _, _, _⟩ := elim_struct N w hw gs hm
  have hsv : ∀ (src : Option ℕ) (V : List Bool), V.length = N + (elim N w gs).1.length →
      sv src V = V.getD (src.getD (N + (elim N w gs).1.length)) false := by
    intro src V hV
    cases src with
    | none => exact (List.getD_eq_default _ _ (by simp only [Option.getD_none]; omega)).symm
    | some j => rfl
  refine ⟨(elim N w gs).1, fun h => ((elim N w gs).2.getD (out h) none).getD (N + (elim N w gs).1.length),
    e1, e3 hread, ?_⟩
  intro h k hk hkw
  rw [← hsv _ _ (by rw [W_length, hX]), ← elim_val N w hw _ (hX k) hkw gs hm (out h), hc h k hk]

theorem count_lb {ι κ : Type} [Fintype ι] (N : ℕ) (gs : List Gate) (out : ι → ℕ) (X : κ → List Bool)
    (al : κ → Prop) (F : ι → κ → Bool) (hX : ∀ k, (X k).length = N)
    (hc : ∀ h k, al k → (W gs (X k)).getD (out h) false = F h k)
    (hdist : ∀ h h', h ≠ h' → ∃ k, al k ∧ F h k ≠ F h' k)
    (hnz : ∀ h, ∃ k, al k ∧ F h k = true)
    (hnin : ∀ h i, i < N → ∃ k, al k ∧ F h k ≠ (X k).getD i false) :
    Fintype.card ι ≤ gs.length ∧
      (gs.length ≤ Fintype.card ι → ∀ j, N ≤ j → j < N + gs.length → ∃ h, out h = j) := by
  classical
  have hge : ∀ h, N ≤ out h := by
    intro h
    by_contra hlt
    obtain ⟨k, hk, hne⟩ := hnin h (out h) (by omega)
    apply hne
    rw [← hc h k hk, W_input gs _ _ (by rw [hX]; omega)]
  have hlt : ∀ h, out h < N + gs.length := by
    intro h
    by_contra hge'
    obtain ⟨k, hk, hne⟩ := hnz h
    rw [← hc h k hk, List.getD_eq_default _ _ (by rw [W_length, hX]; omega)] at hne
    cases hne
  have hinj : Function.Injective out := by
    intro h h' he
    by_contra hne
    obtain ⟨k, hk, hd⟩ := hdist h h' hne
    apply hd
    rw [← hc h k hk, ← hc h' k hk, he]
  have hsub : Finset.univ.image out ⊆ Finset.Ico N (N + gs.length) := by
    intro j hj
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Ico.mpr ⟨hge h, hlt h⟩
  have hcard : (Finset.univ.image out).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj]; rfl
  have hle := Finset.card_le_card hsub
  rw [hcard, Nat.card_Ico] at hle
  refine ⟨by omega, ?_⟩
  intro hlen j hj1 hj2
  have heq : Finset.univ.image out = Finset.Ico N (N + gs.length) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Nat.card_Ico]; omega)
  have : j ∈ Finset.univ.image out := by rw [heq]; exact Finset.mem_Ico.mpr ⟨hj1, hj2⟩
  obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp this
  exact ⟨h, rfl⟩

theorem oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) : (PEqualNP.Represents.oneEach u v).length = n + m := by
  simp [PEqualNP.Represents.oneEach]

theorem bne_t (a b : Bool) (h : a ≠ b) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

theorem bne_f (a b : Bool) (h : a ≠ b) : a = false ∨ b = false := by
  cases a <;> cases b <;> simp_all

theorem bne3 (a b c : Bool) (h : b ≠ c) : a ≠ b ∨ a ≠ c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem lit_off {n m : ℕ} (u : Fin n) (v : Fin m) (w : ℕ) (h1 : w ≠ u.val) (h2 : w ≠ n + v.val) :
    (PEqualNP.Represents.oneEach u v).getD w false = false := by
  cases hc : (PEqualNP.Represents.oneEach u v).getD w false
  · rfl
  · rcases (oneEach_getD u v w).mp hc with h | h
    · exact absurd h h1
    · exact absurd h h2

theorem down {ι : Type} {n m : ℕ} (Ws : ι → Fin n → Fin m → Bool) (h0 h1 : ι)
    (hneg : ∀ i j, Ws h1 i j = !Ws h0 i j) (Rk : Finset (Fin n)) (Ck : Finset (Fin m))
    (hrv : ∃ u ∈ Rk, ∃ u' ∈ Rk, ∃ v ∈ Ck, Ws h0 u v ≠ Ws h0 u' v)
    (hcv : ∃ u ∈ Rk, ∃ v ∈ Ck, ∃ v' ∈ Ck, Ws h0 u v ≠ Ws h0 u v')
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : ι → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false = Ws h u v) :
    ∀ D : Finset ℕ, (∀ w ∈ D, (∃ u : Fin n, u ∉ Rk ∧ w = u.val) ∨ (∃ v : Fin m, v ∉ Ck ∧ w = n + v.val)) →
    ∃ (gs' : List Gate) (out' : ι → ℕ),
      (∀ g ∈ gs', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gs'.length + D.card ≤ gs.length ∧
      ∀ h u v, u.val ∉ D → n + v.val ∉ D →
        (W gs' (PEqualNP.Represents.oneEach u v)).getD (out' h) false = Ws h u v := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; exact ⟨gs, out, hm, by simp, fun h u v _ _ => hc h u v⟩
  | insert w D hwD ih =>
    intro hD
    obtain ⟨gs1, out1, hm1, hlen1, hc1⟩ := ih (fun w' hw' => hD w' (Finset.mem_insert_of_mem hw'))
    have kr : ∀ u ∈ Rk, u.val ∉ insert w D := by
      intro u hu hmem
      rcases hD u.val hmem with ⟨u', hu', he⟩ | ⟨v', _, he⟩
      · exact hu' (Fin.ext he ▸ hu)
      · have := u.isLt; omega
    have kc : ∀ v ∈ Ck, n + v.val ∉ insert w D := by
      intro v hv hmem
      rcases hD (n + v.val) hmem with ⟨u', _, he⟩ | ⟨v', hv', he⟩
      · have := u'.isLt; omega
      · exact hv' ((Fin.ext (by omega) : v = v') ▸ hv)
    have alr : ∀ u ∈ Rk, ∀ v ∈ Ck, u.val ∉ D ∧ n + v.val ∉ D := fun u hu v hv =>
      ⟨fun h => kr u hu (Finset.mem_insert_of_mem h), fun h => kc v hv (Finset.mem_insert_of_mem h)⟩
    have hwr : ∀ u ∈ Rk, w ≠ u.val := fun u hu h => kr u hu (h ▸ Finset.mem_insert_self w D)
    have hwc : ∀ v ∈ Ck, w ≠ n + v.val := fun v hv h => kc v hv (h ▸ Finset.mem_insert_self w D)
    obtain ⟨r1, hr1, r2, hr2, vv, hvv, hne⟩ := hrv
    obtain ⟨ii, hii, v1, hv1, v2, hv2, hne2⟩ := hcv
    have key : ∃ (gs' : List Gate) (out' : ι → ℕ),
        (∀ g ∈ gs', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        gs'.length + 1 ≤ gs1.length ∧
        ∀ h (k : Fin n × Fin m), (k.1.val ∉ D ∧ n + k.2.val ∉ D) →
          (PEqualNP.Represents.oneEach k.1 k.2).getD w false = false →
          (W gs' (PEqualNP.Represents.oneEach k.1 k.2)).getD (out' h) false = Ws h k.1 k.2 := by
      rcases hD w (Finset.mem_insert_self w D) with ⟨u0, hu0, hw0⟩ | ⟨v0, hv0, hw0⟩
      · refine killW (n + m) w (by have := u0.isLt; omega) gs1 hm1 out1
          (fun k : Fin n × Fin m => PEqualNP.Represents.oneEach k.1 k.2)
          (fun k => k.1.val ∉ D ∧ n + k.2.val ∉ D) (fun h k => Ws h k.1 k.2)
          (fun k => oneEach_len _ _) (fun h k hk => hc1 h k.1 k.2 hk.1 hk.2) h0 h1 (fun k => hneg _ _)
          ?_ ?_ ?_
        · have hal0 : u0.val ∉ D ∧ n + vv.val ∉ D := ⟨hw0 ▸ hwD, (alr r1 hr1 vv hvv).2⟩
          have hmono : ∀ (r : Fin n) (i : ℕ), i ≠ w →
              (PEqualNP.Represents.oneEach u0 vv).getD i false = true →
              (PEqualNP.Represents.oneEach r vv).getD i false = true := by
            intro r i hi
            rw [oneEach_getD, oneEach_getD]
            rintro (h | h)
            · exact absurd (h.trans hw0.symm) hi
            · exact Or.inr h
          rcases bne3 (Ws h0 u0 vv) _ _ hne with h | h
          · exact ⟨(u0, vv), (r1, vv), hal0, alr r1 hr1 vv hvv,
              (oneEach_getD u0 vv w).mpr (Or.inl hw0), hmono r1, h⟩
          · exact ⟨(u0, vv), (r2, vv), hal0, alr r2 hr2 vv hvv,
              (oneEach_getD u0 vv w).mpr (Or.inl hw0), hmono r2, h⟩
        · rcases bne_t _ _ hne2 with h | h
          · exact ⟨(ii, v1), alr ii hii v1 hv1, by
              show (PEqualNP.Represents.oneEach ii v1).getD w false ≠ Ws h0 ii v1
              rw [lit_off ii v1 w (hwr ii hii) (hwc v1 hv1), h]; decide⟩
          · exact ⟨(ii, v2), alr ii hii v2 hv2, by
              show (PEqualNP.Represents.oneEach ii v2).getD w false ≠ Ws h0 ii v2
              rw [lit_off ii v2 w (hwr ii hii) (hwc v2 hv2), h]; decide⟩
        · rcases bne_f _ _ hne2 with h | h
          · exact ⟨(ii, v1), alr ii hii v1 hv1, by
              show (PEqualNP.Represents.oneEach ii v1).getD w false ≠ Ws h1 ii v1
              rw [lit_off ii v1 w (hwr ii hii) (hwc v1 hv1), hneg, h]; decide⟩
          · exact ⟨(ii, v2), alr ii hii v2 hv2, by
              show (PEqualNP.Represents.oneEach ii v2).getD w false ≠ Ws h1 ii v2
              rw [lit_off ii v2 w (hwr ii hii) (hwc v2 hv2), hneg, h]; decide⟩
      · refine killW (n + m) w (by have := v0.isLt; omega) gs1 hm1 out1
          (fun k : Fin n × Fin m => PEqualNP.Represents.oneEach k.1 k.2)
          (fun k => k.1.val ∉ D ∧ n + k.2.val ∉ D) (fun h k => Ws h k.1 k.2)
          (fun k => oneEach_len _ _) (fun h k hk => hc1 h k.1 k.2 hk.1 hk.2) h0 h1 (fun k => hneg _ _)
          ?_ ?_ ?_
        · have hal0 : ii.val ∉ D ∧ n + v0.val ∉ D := ⟨(alr ii hii v1 hv1).1, hw0 ▸ hwD⟩
          have hmono : ∀ (c : Fin m) (i : ℕ), i ≠ w →
              (PEqualNP.Represents.oneEach ii v0).getD i false = true →
              (PEqualNP.Represents.oneEach ii c).getD i false = true := by
            intro c i hi
            rw [oneEach_getD, oneEach_getD]
            rintro (h | h)
            · exact Or.inl h
            · exact absurd (h.trans hw0.symm) hi
          rcases bne3 (Ws h0 ii v0) _ _ hne2 with h | h
          · exact ⟨(ii, v0), (ii, v1), hal0, alr ii hii v1 hv1,
              (oneEach_getD ii v0 w).mpr (Or.inr hw0), hmono v1, h⟩
          · exact ⟨(ii, v0), (ii, v2), hal0, alr ii hii v2 hv2,
              (oneEach_getD ii v0 w).mpr (Or.inr hw0), hmono v2, h⟩
        · rcases bne_t _ _ hne with h | h
          · exact ⟨(r1, vv), alr r1 hr1 vv hvv, by
              show (PEqualNP.Represents.oneEach r1 vv).getD w false ≠ Ws h0 r1 vv
              rw [lit_off r1 vv w (hwr r1 hr1) (hwc vv hvv), h]; decide⟩
          · exact ⟨(r2, vv), alr r2 hr2 vv hvv, by
              show (PEqualNP.Represents.oneEach r2 vv).getD w false ≠ Ws h0 r2 vv
              rw [lit_off r2 vv w (hwr r2 hr2) (hwc vv hvv), h]; decide⟩
        · rcases bne_f _ _ hne with h | h
          · exact ⟨(r1, vv), alr r1 hr1 vv hvv, by
              show (PEqualNP.Represents.oneEach r1 vv).getD w false ≠ Ws h1 r1 vv
              rw [lit_off r1 vv w (hwr r1 hr1) (hwc vv hvv), hneg, h]; decide⟩
          · exact ⟨(r2, vv), alr r2 hr2 vv hvv, by
              show (PEqualNP.Represents.oneEach r2 vv).getD w false ≠ Ws h1 r2 vv
              rw [lit_off r2 vv w (hwr r2 hr2) (hwc vv hvv), hneg, h]; decide⟩
    obtain ⟨gs2, out2, hm2, hlen2, hc2⟩ := key
    refine ⟨gs2, out2, hm2, by rw [Finset.card_insert_of_notMem hwD]; omega, ?_⟩
    intro h u v hu hv
    exact hc2 h (u, v) ⟨fun hh => hu (Finset.mem_insert_of_mem hh), fun hh => hv (Finset.mem_insert_of_mem hh)⟩
      (lit_off u v w (fun e => hu (e ▸ Finset.mem_insert_self w D)) (fun e => hv (e ▸ Finset.mem_insert_self w D)))

theorem down_kept {ι : Type} {n m : ℕ} (Ws : ι → Fin n → Fin m → Bool) (h0 h1 : ι)
    (hneg : ∀ i j, Ws h1 i j = !Ws h0 i j) (Rk : Finset (Fin n)) (Ck : Finset (Fin m))
    (hrv : ∃ u ∈ Rk, ∃ u' ∈ Rk, ∃ v ∈ Ck, Ws h0 u v ≠ Ws h0 u' v)
    (hcv : ∃ u ∈ Rk, ∃ v ∈ Ck, ∃ v' ∈ Ck, Ws h0 u v ≠ Ws h0 u v')
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : ι → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false = Ws h u v) :
    ∃ (gs' : List Gate) (out' : ι → ℕ),
      (∀ g ∈ gs', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gs'.length + (n - Rk.card) + (m - Ck.card) ≤ gs.length ∧
      ∀ h, ∀ u ∈ Rk, ∀ v ∈ Ck,
        (W gs' (PEqualNP.Represents.oneEach u v)).getD (out' h) false = Ws h u v := by
  classical
  obtain ⟨gs', out', hm', hlen, hc'⟩ := down Ws h0 h1 hneg Rk Ck hrv hcv gs hm out hc
    (Rkᶜ.image (fun u => u.val) ∪ Ckᶜ.image (fun v => n + v.val))
    (by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        exact Or.inl ⟨u, Finset.mem_compl.mp hu, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        exact Or.inr ⟨v, Finset.mem_compl.mp hv, rfl⟩)
  have hcard : (Rkᶜ.image (fun u => u.val) ∪ Ckᶜ.image (fun v => n + v.val)).card
      = (n - Rk.card) + (m - Ck.card) := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective,
      Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]
    · intro a b h; exact Fin.ext (by simpa using h)
    · intro a b h; exact Fin.ext h
    · rw [Finset.disjoint_left]
      intro w h1' h2'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp h2'
      have := u.isLt; omega
  refine ⟨gs', out', hm', by rw [hcard] at hlen; omega, ?_⟩
  intro h u hu v hv
  apply hc' h u v
  · intro hmem
    rcases Finset.mem_union.mp hmem with h | h
    · obtain ⟨u', hu', he⟩ := Finset.mem_image.mp h
      exact Finset.mem_compl.mp hu' ((Fin.ext he : u' = u) ▸ hu)
    · obtain ⟨v', _, he⟩ := Finset.mem_image.mp h
      have := u.isLt; omega
  · intro hmem
    rcases Finset.mem_union.mp hmem with h | h
    · obtain ⟨u', _, he⟩ := Finset.mem_image.mp h
      have := u'.isLt; omega
    · obtain ⟨v', hv', he⟩ := Finset.mem_image.mp h
      exact Finset.mem_compl.mp hv' ((Fin.ext (by omega) : v' = v) ▸ hv)

def stripeT {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) : Fin n → Fin m → Bool :=
  fun i j => decide (Sum.inl i ∈ F ∨ Sum.inr j ∈ F)

def rectT {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) : Fin n → Fin m → Bool :=
  fun i j => decide (i ∈ S ∧ j ∈ T)

def pinIdx {n m : ℕ} (z : Fin n ⊕ Fin m) : ℕ :=
  match z with
  | Sum.inl i => i.val
  | Sum.inr j => n + j.val

theorem pinIdx_inj {n m : ℕ} (z z' : Fin n ⊕ Fin m) (h : pinIdx z = pinIdx z') : z = z' := by
  cases z with
  | inl i =>
    cases z' with
    | inl i' => exact congrArg Sum.inl (Fin.ext h)
    | inr j' => simp only [pinIdx] at h; have := i.isLt; omega
  | inr j =>
    cases z' with
    | inl i' => simp only [pinIdx] at h; have := i'.isLt; omega
    | inr j' => exact congrArg Sum.inr (Fin.ext (by simp only [pinIdx] at h; omega))

def ptU {n m : ℕ} (s0 : Fin n) (t0 : Fin m) (z : Fin n ⊕ Fin m) : Fin n × Fin m :=
  match z with
  | Sum.inl i => (i, t0)
  | Sum.inr j => (s0, j)

theorem lit_pt {n m : ℕ} (s0 : Fin n) (t0 : Fin m) (z : Fin n ⊕ Fin m) (i : ℕ)
    (h1 : i ≠ s0.val) (h2 : i ≠ n + t0.val) :
    (PEqualNP.Represents.oneEach (ptU s0 t0 z).1 (ptU s0 t0 z).2).getD i false = true ↔ i = pinIdx z := by
  cases z with
  | inl i' =>
    simp only [ptU, pinIdx]
    rw [oneEach_getD]
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd h h2
    · exact Or.inl
  | inr j' =>
    simp only [ptU, pinIdx]
    rw [oneEach_getD]
    constructor
    · rintro (h | h)
      · exact absurd h h1
      · exact h
    · exact Or.inr

theorem sig_count {n m q : ℕ} (gs : List Gate) (out : Fin 4 → ℕ) (Ws : Fin 4 → Fin n → Fin m → Bool)
    (al : Fin n × Fin m → Prop)
    (hc : ∀ h k, al k → (W gs (PEqualNP.Represents.oneEach k.1 k.2)).getD (out h) false = Ws h k.1 k.2)
    (P : Fin q → Fin n × Fin m) (hal : ∀ p, al (P p)) (M : Fin 4 → Fin q → Bool)
    (hsig : ∀ h p, Ws h (P p).1 (P p).2 = M h p)
    (hd : ∀ h h', h ≠ h' → ∃ p, M h p ≠ M h' p) (hz : ∀ h, ∃ p, M h p = true)
    (hnin : ∀ h i, i < n + m → ∃ p, M h p ≠ (PEqualNP.Represents.oneEach (P p).1 (P p).2).getD i false) :
    4 ≤ gs.length ∧ (gs.length ≤ 4 → ∀ j, n + m ≤ j → j < n + m + gs.length → ∃ h, out h = j) := by
  have := count_lb (n + m) gs out (fun k : Fin n × Fin m => PEqualNP.Represents.oneEach k.1 k.2) al
    (fun h k => Ws h k.1 k.2) (fun k => oneEach_len _ _) hc
    (by
      intro h h' hne
      obtain ⟨p, hp⟩ := hd h h' hne
      exact ⟨P p, hal p, by rw [hsig, hsig]; exact hp⟩)
    (by
      intro h
      obtain ⟨p, hp⟩ := hz h
      exact ⟨P p, hal p, by rw [hsig]; exact hp⟩)
    (by
      intro h i hi
      obtain ⟨p, hp⟩ := hnin h i hi
      exact ⟨P p, hal p, by rw [hsig]; exact hp⟩)
  simpa using this

theorem mix_lb {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (s0 : Fin n) (t0 : Fin m)
    (hs0 : s0 ∈ S) (ht0 : t0 ∈ T) (X Y : Finset (Fin n ⊕ Fin m)) (a b c : Fin n ⊕ Fin m)
    (hXU : ∀ z ∈ X, (∀ i, z = Sum.inl i → i ∉ S) ∧ (∀ j, z = Sum.inr j → j ∉ T))
    (hYU : ∀ z ∈ Y, (∀ i, z = Sum.inl i → i ∉ S) ∧ (∀ j, z = Sum.inr j → j ∉ T))
    (haX : a ∈ X) (haY : a ∈ Y) (hbX : b ∈ X) (hbY : b ∉ Y) (hcX : c ∉ X) (hcY : c ∈ Y)
    (hrp : ∃ z, (z = a ∨ z = b ∨ z = c) ∧ ∃ i, z = Sum.inl i)
    (hcp : ∃ z, (z = a ∨ z = b ∨ z = c) ∧ ∃ j, z = Sum.inr j)
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : Fin 4 → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false
      = (![rectT S T, fun i j => !(rectT S T i j), stripeT X, stripeT Y] : Fin 4 → Fin n → Fin m → Bool) h u v) :
    n + m ≤ gs.length + 1 := by
  classical
  have hab : a ≠ b := fun h => hbY (h ▸ haY)
  have hac : a ≠ c := fun h => hcX (h ▸ haX)
  have hbc : b ≠ c := fun h => hcX (h ▸ hbX)
  have hU : ∀ z, (z = a ∨ z = b ∨ z = c) → (∀ i, z = Sum.inl i → i ∉ S) ∧ (∀ j, z = Sum.inr j → j ∉ T) := by
    rintro z (rfl | rfl | rfl)
    · exact hXU _ haX
    · exact hXU _ hbX
    · exact hYU _ hcY
  have hs0X : ∀ F : Finset (Fin n ⊕ Fin m),
      (∀ z ∈ F, (∀ i, z = Sum.inl i → i ∉ S) ∧ (∀ j, z = Sum.inr j → j ∉ T)) →
      Sum.inl s0 ∉ F ∧ Sum.inr t0 ∉ F :=
    fun F hF => ⟨fun h => (hF _ h).1 s0 rfl hs0, fun h => (hF _ h).2 t0 rfl ht0⟩
  obtain ⟨gs', out', hm', hlen, hc'⟩ := down_kept
    (![rectT S T, fun i j => !(rectT S T i j), stripeT X, stripeT Y] : Fin 4 → Fin n → Fin m → Bool) 0 1
    (fun i j => rfl)
    (insert s0 (Finset.univ.filter (fun i : Fin n => Sum.inl i = a ∨ Sum.inl i = b ∨ Sum.inl i = c)))
    (insert t0 (Finset.univ.filter (fun j : Fin m => Sum.inr j = a ∨ Sum.inr j = b ∨ Sum.inr j = c)))
    (by
      obtain ⟨z, hz, i, rfl⟩ := hrp
      refine ⟨s0, Finset.mem_insert_self _ _, i, Finset.mem_insert_of_mem (by simpa using hz), t0,
        Finset.mem_insert_self _ _, ?_⟩
      have := (hU _ hz).1 i rfl
      simp [rectT, hs0, ht0, this])
    (by
      obtain ⟨z, hz, j, rfl⟩ := hcp
      refine ⟨s0, Finset.mem_insert_self _ _, t0, Finset.mem_insert_self _ _, j,
        Finset.mem_insert_of_mem (by simpa using hz), ?_⟩
      have := (hU _ hz).2 j rfl
      simp [rectT, hs0, ht0, this])
    gs hm out hc
  have hcards : (insert s0 (Finset.univ.filter (fun i : Fin n => Sum.inl i = a ∨ Sum.inl i = b ∨ Sum.inl i = c))).card
      + (insert t0 (Finset.univ.filter (fun j : Fin m => Sum.inr j = a ∨ Sum.inr j = b ∨ Sum.inr j = c))).card ≤ 5 := by
    have h1 := Finset.card_insert_le s0 (Finset.univ.filter (fun i : Fin n => Sum.inl i = a ∨ Sum.inl i = b ∨ Sum.inl i = c))
    have h2 := Finset.card_insert_le t0 (Finset.univ.filter (fun j : Fin m => Sum.inr j = a ∨ Sum.inr j = b ∨ Sum.inr j = c))
    have hsub : (Finset.univ.filter (fun i : Fin n => Sum.inl i = a ∨ Sum.inl i = b ∨ Sum.inl i = c)).image Sum.inl
        ∪ (Finset.univ.filter (fun j : Fin m => Sum.inr j = a ∨ Sum.inr j = b ∨ Sum.inr j = c)).image Sum.inr
        ⊆ ({a, b, c} : Finset (Fin n ⊕ Fin m)) := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        simpa using hi
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        simpa using hj
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective] at h3
    · have h4 : ({a, b, c} : Finset (Fin n ⊕ Fin m)).card ≤ 3 := Finset.card_le_three
      omega
    · rw [Finset.disjoint_left]
      intro z h1' h2'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2'
      cases hj
  have halq : ∀ z, (z = a ∨ z = b ∨ z = c) →
      (ptU s0 t0 z).1 ∈ insert s0 (Finset.univ.filter (fun i : Fin n => Sum.inl i = a ∨ Sum.inl i = b ∨ Sum.inl i = c)) ∧
      (ptU s0 t0 z).2 ∈ insert t0 (Finset.univ.filter (fun j : Fin m => Sum.inr j = a ∨ Sum.inr j = b ∨ Sum.inr j = c)) := by
    intro z hz
    cases z with
    | inl i => exact ⟨Finset.mem_insert_of_mem (by simpa [ptU] using hz), Finset.mem_insert_self _ _⟩
    | inr j => exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (by simpa [ptU] using hz)⟩
  have vA : ∀ z, (z = a ∨ z = b ∨ z = c) → rectT S T (ptU s0 t0 z).1 (ptU s0 t0 z).2 = false := by
    intro z hz
    cases z with
    | inl i => have := (hU _ hz).1 i rfl; simp [rectT, ptU, this]
    | inr j => have := (hU _ hz).2 j rfl; simp [rectT, ptU, this]
  have vS : ∀ (F : Finset (Fin n ⊕ Fin m)), Sum.inl s0 ∉ F → Sum.inr t0 ∉ F → ∀ z,
      stripeT F (ptU s0 t0 z).1 (ptU s0 t0 z).2 = decide (z ∈ F) := by
    intro F h1 h2 z
    cases z with
    | inl i => simp [stripeT, ptU, h2]
    | inr j => simp [stripeT, ptU, h1]
  obtain ⟨hX1, hX2⟩ := hs0X X hXU
  obtain ⟨hY1, hY2⟩ := hs0X Y hYU
  have hcnt := sig_count gs' out'
    (![rectT S T, fun i j => !(rectT S T i j), stripeT X, stripeT Y] : Fin 4 → Fin n → Fin m → Bool)
    (fun k => k.1 ∈ insert s0 (Finset.univ.filter (fun i : Fin n => Sum.inl i = a ∨ Sum.inl i = b ∨ Sum.inl i = c)) ∧
      k.2 ∈ insert t0 (Finset.univ.filter (fun j : Fin m => Sum.inr j = a ∨ Sum.inr j = b ∨ Sum.inr j = c)))
    (fun h k hk => hc' h k.1 hk.1 k.2 hk.2)
    (![(s0, t0), ptU s0 t0 a, ptU s0 t0 b, ptU s0 t0 c] : Fin 4 → Fin n × Fin m)
    (by
      intro p
      fin_cases p
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      · exact halq a (Or.inl rfl)
      · exact halq b (Or.inr (Or.inl rfl))
      · exact halq c (Or.inr (Or.inr rfl)))
    (![![true, false, false, false], ![false, true, true, true], ![false, true, true, false],
      ![false, true, false, true]] : Fin 4 → Fin 4 → Bool)
    (by
      intro h p
      have A0 : rectT S T s0 t0 = true := by simp [rectT, hs0, ht0]
      have Aa := vA a (Or.inl rfl)
      have Ab := vA b (Or.inr (Or.inl rfl))
      have Ac := vA c (Or.inr (Or.inr rfl))
      have X0 : stripeT X s0 t0 = false := by simp [stripeT, hX1, hX2]
      have Y0 : stripeT Y s0 t0 = false := by simp [stripeT, hY1, hY2]
      have Xa : stripeT X (ptU s0 t0 a).1 (ptU s0 t0 a).2 = true := by rw [vS X hX1 hX2]; simp [haX]
      have Xb : stripeT X (ptU s0 t0 b).1 (ptU s0 t0 b).2 = true := by rw [vS X hX1 hX2]; simp [hbX]
      have Xc : stripeT X (ptU s0 t0 c).1 (ptU s0 t0 c).2 = false := by rw [vS X hX1 hX2]; simp [hcX]
      have Ya : stripeT Y (ptU s0 t0 a).1 (ptU s0 t0 a).2 = true := by rw [vS Y hY1 hY2]; simp [haY]
      have Yb : stripeT Y (ptU s0 t0 b).1 (ptU s0 t0 b).2 = false := by rw [vS Y hY1 hY2]; simp [hbY]
      have Yc : stripeT Y (ptU s0 t0 c).1 (ptU s0 t0 c).2 = true := by rw [vS Y hY1 hY2]; simp [hcY]
      fin_cases h <;> fin_cases p <;> simp [A0, Aa, Ab, Ac, X0, Y0, Xa, Xb, Xc, Ya, Yb, Yc])
    (by decide) (by decide)
    (by
      intro h i hi
      by_contra hno
      have hall : ∀ p : Fin 4, (![![true, false, false, false], ![false, true, true, true],
          ![false, true, true, false], ![false, true, false, true]] : Fin 4 → Fin 4 → Bool) h p
          = (PEqualNP.Represents.oneEach
            ((![(s0, t0), ptU s0 t0 a, ptU s0 t0 b, ptU s0 t0 c] : Fin 4 → Fin n × Fin m) p).1
            ((![(s0, t0), ptU s0 t0 a, ptU s0 t0 b, ptU s0 t0 c] : Fin 4 → Fin n × Fin m) p).2).getD i false := by
        intro p
        by_contra hp
        exact hno ⟨p, hp⟩
      have e0 := hall 0
      have ea := hall 1
      have eb := hall 2
      have ec := hall 3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] at e0 ea eb ec
      have two : ∀ z z' : Fin n ⊕ Fin m, z ≠ z' → i ≠ s0.val → i ≠ n + t0.val →
          (PEqualNP.Represents.oneEach (ptU s0 t0 z).1 (ptU s0 t0 z).2).getD i false = true →
          (PEqualNP.Represents.oneEach (ptU s0 t0 z').1 (ptU s0 t0 z').2).getD i false = true → False := by
        intro z z' hne h1 h2 l1 l2
        exact hne (pinIdx_inj z z' (((lit_pt s0 t0 z i h1 h2).mp l1).symm.trans ((lit_pt s0 t0 z' i h1 h2).mp l2)))
      have q0off : (PEqualNP.Represents.oneEach s0 t0).getD i false = false → i ≠ s0.val ∧ i ≠ n + t0.val := by
        intro hf
        constructor
        · intro e; rw [(oneEach_getD s0 t0 i).mpr (Or.inl e)] at hf; cases hf
        · intro e; rw [(oneEach_getD s0 t0 i).mpr (Or.inr e)] at hf; cases hf
      fin_cases h
      · simp only [Fin.zero_eta, Matrix.cons_val_zero] at e0 ea eb ec
        have hq := (oneEach_getD s0 t0 i).mp e0.symm
        have offz : ∀ z, (z = a ∨ z = b ∨ z = c) →
            (PEqualNP.Represents.oneEach (ptU s0 t0 z).1 (ptU s0 t0 z).2).getD i false = false := by
          rintro z (rfl | rfl | rfl)
          · exact ea.symm
          · exact eb.symm
          · exact ec.symm
        rcases hq with hq | hq
        · obtain ⟨z, hz, j, rfl⟩ := hcp
          have := offz _ hz
          have h' := (oneEach_getD (ptU s0 t0 (Sum.inr j)).1 (ptU s0 t0 (Sum.inr j)).2 i).mpr (Or.inl hq)
          rw [h'] at this
          cases this
        · obtain ⟨z, hz, i', rfl⟩ := hrp
          have := offz _ hz
          have h' := (oneEach_getD (ptU s0 t0 (Sum.inl i')).1 (ptU s0 t0 (Sum.inl i')).2 i).mpr (Or.inr hq)
          rw [h'] at this
          cases this
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at e0 ea eb ec
        obtain ⟨h1, h2⟩ := q0off e0.symm
        exact two a b hab h1 h2 ea.symm eb.symm
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_zero, Matrix.cons_val_one] at e0 ea eb ec
        obtain ⟨h1, h2⟩ := q0off e0.symm
        exact two a b hab h1 h2 ea.symm eb.symm
      · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at e0 ea eb ec
        obtain ⟨h1, h2⟩ := q0off e0.symm
        exact two a c hac h1 h2 ea.symm ec.symm)
  omega

def candL (Cl : List (List Bool)) (v : List Bool) : Bool :=
  v.all id || Cl.any (fun x => Cl.any (fun y =>
    (List.zipWith (fun a b => a && b) x y == v) || (List.zipWith (fun a b => a || b) x y == v)))

theorem candL_intro (Cl : List (List Bool)) (x y v : List Bool) (hx : x ∈ Cl) (hy : y ∈ Cl)
    (h : List.zipWith (fun a b => a && b) x y = v ∨ List.zipWith (fun a b => a || b) x y = v) :
    candL Cl v = true := by
  unfold candL
  rw [Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  refine ⟨x, hx, ?_⟩
  rw [List.any_eq_true]
  refine ⟨y, hy, ?_⟩
  rw [Bool.or_eq_true]
  rcases h with h | h
  · left; simpa using h
  · right; simpa using h

theorem zip_self (l : List Bool) : List.zipWith (fun a b => a && b) l l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp

theorem zip_map {α : Type} (f : Bool → Bool → Bool) (xs : List α) (a b : α → Bool) :
    List.zipWith f (xs.map a) (xs.map b) = xs.map (fun x => f (a x) (b x)) := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp [ih]

theorem gateCand (xs : List (List Bool)) (gs : List Gate) (Cl : List (List Bool))
    (hall : ∀ j, xs.map (fun x => (W gs x).getD j false) ∈ Cl)
    (hz : xs.map (fun _ => false) ∈ Cl) (g : Gate)
    (hg : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    candL Cl (xs.map (fun x => g.op.eval (g.inputs.map fun i => (W gs x).getD i false))) = true := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hl⟩ := hg
  simp only at hop hl ⊢
  match ins, hl with
  | [], _ =>
    rcases hop with hop | hop
    · subst hop
      simp [candL, GateOp.eval]
    · subst hop
      simp only [GateOp.eval, List.map_nil, List.any_nil]
      exact candL_intro Cl _ _ _ hz hz (Or.inl (zip_self _))
  | [i], _ =>
    rcases hop with hop | hop
    · subst hop
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      exact candL_intro Cl _ _ _ (hall i) (hall i) (Or.inl (zip_self _))
    · subst hop
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
      exact candL_intro Cl _ _ _ (hall i) (hall i) (Or.inl (zip_self _))
  | [i, j], _ =>
    rcases hop with hop | hop
    · subst hop
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      exact candL_intro Cl _ _ _ (hall i) (hall j) (Or.inl (zip_map _ xs _ _))
    · subst hop
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
      exact candL_intro Cl _ _ _ (hall i) (hall j) (Or.inr (zip_map _ xs _ _))
  | _ :: _ :: _ :: _, h => simp at h

theorem closure (N : ℕ) (xs : List (List Bool)) (hxl : ∀ x ∈ xs, x.length = N) (Cl : List (List Bool))
    (hz : xs.map (fun _ => false) ∈ Cl) (hin : ∀ j, xs.map (fun x => x.getD j false) ∈ Cl)
    (Z : List Bool) (hZ : candL Cl Z = false) :
    ∀ gs : List Gate, (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
    (∀ j, xs.map (fun x => (W gs x).getD j false) ∈ Cl ∨ xs.map (fun x => (W gs x).getD j false) = Z) →
    ∀ j, xs.map (fun x => (W gs x).getD j false) ∈ Cl := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ _ j
    have := hin j
    simp only [W_nil]
    exact this
  | append_singleton gs g ih =>
    intro hm H j
    have hm' : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 :=
      fun g' h' => hm g' (by simp [h'])
    have hstab : ∀ j, j < N + gs.length →
        xs.map (fun x => (W (gs ++ [g]) x).getD j false) = xs.map (fun x => (W gs x).getD j false) := by
      intro j hj
      apply List.map_congr_left
      intro x hx
      exact W_stable gs [g] x j (by rw [hxl x hx]; exact hj)
    have hzero : ∀ (gs' : List Gate) j, N + gs'.length ≤ j →
        xs.map (fun x => (W gs' x).getD j false) = xs.map (fun _ => false) := by
      intro gs' j hj
      apply List.map_congr_left
      intro x hx
      exact List.getD_eq_default _ _ (by rw [W_length, hxl x hx]; exact hj)
    have ihall := ih hm' (by
      intro j
      rcases Nat.lt_or_ge j (N + gs.length) with hlt | hge
      · have := H j
        rw [hstab j hlt] at this
        exact this
      · left; rw [hzero gs j hge]; exact hz)
    rcases Nat.lt_trichotomy j (N + gs.length) with hlt | heq | hgt
    · rw [hstab j hlt]; exact ihall j
    · have hv : xs.map (fun x => (W (gs ++ [g]) x).getD j false)
          = xs.map (fun x => g.op.eval (g.inputs.map fun i => (W gs x).getD i false)) := by
        apply List.map_congr_left
        intro x hx
        rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, hxl x hx]; omega)]
        have e0 : j - (W gs x).length = 0 := by rw [W_length, hxl x hx]; omega
        rw [e0, List.getD_cons_zero]
      have hcand := gateCand xs gs Cl ihall hz g (hm g (by simp))
      rcases H j with h | h
      · exact h
      · rw [hv] at h
        rw [h, hZ] at hcand
        cases hcand
    · rw [hzero (gs ++ [g]) j (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      exact hz

def L8 (f : Fin 4 → Fin 2 → Bool) : List Bool :=
  [f 0 0, f 0 1, f 1 0, f 1 1, f 2 0, f 2 1, f 3 0, f 3 1]

def inp7 : List (List Bool) :=
  [L8 (fun r _ => decide (r = 0)), L8 (fun r _ => decide (r = 1)), L8 (fun r _ => decide (r = 2)),
    L8 (fun r _ => decide (r = 3)), L8 (fun _ k => decide (k = 0)), L8 (fun _ k => decide (k = 1)),
    L8 (fun _ _ => false)]

theorem pure_core (N : ℕ) (w4 : Fin 4 → ℕ) (w2 : Fin 2 → ℕ) (h4 : Function.Injective w4)
    (h2 : Function.Injective w2) (hd : ∀ r k, w4 r ≠ w2 k)
    (X : Fin 4 → Fin 2 → List Bool) (hXl : ∀ r k, (X r k).length = N)
    (hlit : ∀ r k i, (X r k).getD i false = decide (i = w4 r ∨ i = w2 k))
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hlen : gs.length ≤ 4) (out : Fin 4 → ℕ) (pat : Fin 4 → Fin 4 → Fin 2 → Bool)
    (hc : ∀ h r k, (W gs (X r k)).getD (out h) false = pat h r k)
    (hpd : ∀ h h', h ≠ h' → ∃ r k, pat h r k ≠ pat h' r k)
    (hpz : ∀ h, ∃ r k, pat h r k = true)
    (hpr : ∀ h r0, ∃ r k, pat h r k ≠ decide (r = r0))
    (hpk : ∀ h k0, ∃ r k, pat h r k ≠ decide (k = k0))
    (z0 : Fin 4)
    (hZ : candL (inp7 ++ ((List.finRange 4).filter (fun h => h ≠ z0)).map (fun h => L8 (pat h)))
      (L8 (pat z0)) = false) : False := by
  have hclass : ∀ i : ℕ, (∃ r0, (fun (r : Fin 4) (k : Fin 2) => decide (i = w4 r ∨ i = w2 k)) = fun r _ => decide (r = r0)) ∨
      (∃ k0, (fun (r : Fin 4) (k : Fin 2) => decide (i = w4 r ∨ i = w2 k)) = fun _ k => decide (k = k0)) ∨
      (fun (r : Fin 4) (k : Fin 2) => decide (i = w4 r ∨ i = w2 k)) = fun _ _ => false := by
    intro i
    by_cases hr : ∃ r0, i = w4 r0
    · obtain ⟨r0, rfl⟩ := hr
      left
      refine ⟨r0, ?_⟩
      funext r k
      have : ¬ w4 r0 = w2 k := hd r0 k
      simp [h4.eq_iff, this, eq_comm]
    · by_cases hk : ∃ k0, i = w2 k0
      · obtain ⟨k0, rfl⟩ := hk
        right; left
        refine ⟨k0, ?_⟩
        funext r k
        have : ¬ w2 k0 = w4 r := fun e => hd r k0 e.symm
        simp [h2.eq_iff, this, eq_comm]
      · right; right
        funext r k
        have h1 : ¬ i = w4 r := fun e => hr ⟨r, e⟩
        have h2' : ¬ i = w2 k := fun e => hk ⟨k, e⟩
        simp [h1, h2']
  have hcnt := count_lb N gs out (fun k : Fin 4 × Fin 2 => X k.1 k.2) (fun _ => True)
    (fun h k => pat h k.1 k.2) (fun k => hXl _ _) (fun h k _ => hc h k.1 k.2)
    (by
      intro h h' hne
      obtain ⟨r, k, hrk⟩ := hpd h h' hne
      exact ⟨(r, k), trivial, hrk⟩)
    (by
      intro h
      obtain ⟨r, k, hrk⟩ := hpz h
      exact ⟨(r, k), trivial, hrk⟩)
    (by
      intro h i _
      rcases hclass i with ⟨r0, e⟩ | ⟨k0, e⟩ | e
      · obtain ⟨r, k, hrk⟩ := hpr h r0
        refine ⟨(r, k), trivial, ?_⟩
        show pat h r k ≠ (X r k).getD i false
        rw [hlit]
        rw [show decide (i = w4 r ∨ i = w2 k) = _ from congrFun (congrFun e r) k]; exact hrk
      · obtain ⟨r, k, hrk⟩ := hpk h k0
        refine ⟨(r, k), trivial, ?_⟩
        show pat h r k ≠ (X r k).getD i false
        rw [hlit]
        rw [show decide (i = w4 r ∨ i = w2 k) = _ from congrFun (congrFun e r) k]; exact hrk
      · obtain ⟨r, k, hrk⟩ := hpz h
        refine ⟨(r, k), trivial, ?_⟩
        show pat h r k ≠ (X r k).getD i false
        rw [hlit]
        rw [show decide (i = w4 r ∨ i = w2 k) = _ from congrFun (congrFun e r) k, hrk]; decide)
  simp only [Fintype.card_fin] at hcnt
  obtain ⟨_, hsur⟩ := hcnt
  have hsur' := hsur hlen
  have hmap : ∀ f : List Bool → Bool,
      [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1].map f = L8 (fun r k => f (X r k)) := fun f => rfl
  have hin7 : ∀ v ∈ inp7, v ∈ inp7 ++ ((List.finRange 4).filter (fun h => h ≠ z0)).map (fun h => L8 (pat h)) :=
    fun v hv => List.mem_append_left _ hv
  have hz : [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1].map (fun _ => false)
      ∈ inp7 ++ ((List.finRange 4).filter (fun h => h ≠ z0)).map (fun h => L8 (pat h)) := by
    apply hin7
    simp [inp7, L8]
  have hin : ∀ j, [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1].map (fun x => x.getD j false)
      ∈ inp7 ++ ((List.finRange 4).filter (fun h => h ≠ z0)).map (fun h => L8 (pat h)) := by
    intro j
    apply hin7
    rw [hmap]
    have e : (fun (r : Fin 4) (k : Fin 2) => (X r k).getD j false)
        = fun r k => decide (j = w4 r ∨ j = w2 k) := by
      funext r k; exact hlit r k j
    rw [e]
    rcases hclass j with ⟨r0, e'⟩ | ⟨k0, e'⟩ | e'
    · rw [e']; fin_cases r0 <;> simp [inp7]
    · rw [e']; fin_cases k0 <;> simp [inp7]
    · rw [e']; simp [inp7]
  have hall := closure N [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1]
    (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hXl _ _)
    _ hz hin (L8 (pat z0)) hZ gs hm
    (by
      intro j
      rcases Nat.lt_or_ge j N with hlt | hge
      · left
        have e : [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1].map (fun x => (W gs x).getD j false)
            = [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1].map (fun x => x.getD j false) := by
          rw [hmap, hmap]
          congr 1
          funext r k
          exact W_input gs _ j (by rw [hXl]; exact hlt)
        rw [e]; exact hin j
      · rcases Nat.lt_or_ge j (N + gs.length) with hlt2 | hge2
        · obtain ⟨h, rfl⟩ := hsur' j hge hlt2
          have e : [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1].map (fun x => (W gs x).getD (out h) false)
              = L8 (pat h) := by
            rw [hmap]
            congr 1
            funext r k
            exact hc h r k
          rw [e]
          by_cases hz0 : h = z0
          · right; rw [hz0]
          · left
            apply List.mem_append_right
            exact List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨List.mem_finRange h, by simpa using hz0⟩, rfl⟩
        · left
          have e : [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1].map (fun x => (W gs x).getD j false)
              = [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1].map (fun _ => false) := by
            rw [hmap, hmap]
            congr 1
            funext r k
            exact List.getD_eq_default _ _ (by rw [W_length, hXl]; exact hge2)
          rw [e]; exact hz)
  have hzin := hall (out z0)
  have e : [X 0 0, X 0 1, X 1 0, X 1 1, X 2 0, X 2 1, X 3 0, X 3 1].map (fun x => (W gs x).getD (out z0) false)
      = L8 (pat z0) := by
    rw [hmap]
    congr 1
    funext r k
    exact hc z0 r k
  rw [e] at hzin
  have := candL_intro _ _ _ (L8 (pat z0)) hzin hzin (Or.inl (zip_self _))
  rw [hZ] at this
  cases this

theorem pure_rows {n m : ℕ} (r4 : Fin 4 → Fin n) (c2 : Fin 2 → Fin m) (hr4 : Function.Injective r4) (hc2 : Function.Injective c2)
    (Ws : Fin 4 → Fin n → Fin m → Bool) (hneg : ∀ i j, Ws 1 i j = !Ws 0 i j)
    (pat : Fin 4 → Fin 4 → Fin 2 → Bool) (hpat : ∀ h r k, Ws h (r4 r) (c2 k) = pat h r k)
    (hvr : ∃ r r' k, pat 0 r k ≠ pat 0 r' k) (hvc : ∃ r k k', pat 0 r k ≠ pat 0 r k')
    (hpd : ∀ h h', h ≠ h' → ∃ r k, pat h r k ≠ pat h' r k)
    (hpz : ∀ h, ∃ r k, pat h r k = true)
    (hpr : ∀ h r0, ∃ r k, pat h r k ≠ decide (r = r0))
    (hpk : ∀ h k0, ∃ r k, pat h r k ≠ decide (k = k0))
    (z0 : Fin 4)
    (hZ : candL (inp7 ++ ((List.finRange 4).filter (fun h => h ≠ z0)).map (fun h => L8 (pat h)))
      (L8 (pat z0)) = false)
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : Fin 4 → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false = Ws h u v) :
    n + m ≤ gs.length + 1 := by
  classical
  obtain ⟨gs', out', hm', hlen, hc'⟩ := down_kept Ws 0 1 hneg (Finset.univ.image r4) (Finset.univ.image c2)
    (by
      obtain ⟨r, r', k, hrk⟩ := hvr
      exact ⟨r4 r, Finset.mem_image_of_mem _ (Finset.mem_univ _), r4 r', Finset.mem_image_of_mem _ (Finset.mem_univ _), c2 k, Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [hpat, hpat]; exact hrk⟩)
    (by
      obtain ⟨r, k, k', hrk⟩ := hvc
      exact ⟨r4 r, Finset.mem_image_of_mem _ (Finset.mem_univ _), c2 k, Finset.mem_image_of_mem _ (Finset.mem_univ _), c2 k', Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [hpat, hpat]; exact hrk⟩)
    gs hm out hc
  have k1 := Fintype.card_le_of_injective r4 hr4
  have k2 := Fintype.card_le_of_injective c2 hc2
  simp only [Fintype.card_fin] at k1 k2
  rw [Finset.card_image_of_injective _ hr4, Finset.card_image_of_injective _ hc2] at hlen
  simp only [Finset.card_univ, Fintype.card_fin] at hlen
  by_contra hcon
  have hl4 : gs'.length ≤ 4 := by omega
  exact pure_core (n + m) (fun r => (r4 r).val) (fun k => n + (c2 k).val) (fun a b h => hr4 (Fin.ext h)) (fun a b h => hc2 (Fin.ext (by simpa using h))) (fun r k h => by have := (r4 r).isLt; have h' : (r4 r).val = n + (c2 k).val := h; omega)
    (fun r k => PEqualNP.Represents.oneEach (r4 r) (c2 k)) (fun r k => oneEach_len _ _)
    (by
      intro r k i
      apply Bool.eq_iff_iff.mpr
      rw [oneEach_getD]
      simp)
    gs' hm' hl4 out' pat (fun h r k => by rw [← hpat]; exact hc' h (r4 r) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (c2 k) (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hpd hpz hpr hpk z0 hZ

theorem pure_cols {n m : ℕ} (c4 : Fin 4 → Fin m) (r2 : Fin 2 → Fin n) (hc4 : Function.Injective c4) (hr2 : Function.Injective r2)
    (Ws : Fin 4 → Fin n → Fin m → Bool) (hneg : ∀ i j, Ws 1 i j = !Ws 0 i j)
    (pat : Fin 4 → Fin 4 → Fin 2 → Bool) (hpat : ∀ h r k, Ws h (r2 k) (c4 r) = pat h r k)
    (hvr : ∃ r k k', pat 0 r k ≠ pat 0 r k') (hvc : ∃ r r' k, pat 0 r k ≠ pat 0 r' k)
    (hpd : ∀ h h', h ≠ h' → ∃ r k, pat h r k ≠ pat h' r k)
    (hpz : ∀ h, ∃ r k, pat h r k = true)
    (hpr : ∀ h r0, ∃ r k, pat h r k ≠ decide (r = r0))
    (hpk : ∀ h k0, ∃ r k, pat h r k ≠ decide (k = k0))
    (z0 : Fin 4)
    (hZ : candL (inp7 ++ ((List.finRange 4).filter (fun h => h ≠ z0)).map (fun h => L8 (pat h)))
      (L8 (pat z0)) = false)
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : Fin 4 → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false = Ws h u v) :
    n + m ≤ gs.length + 1 := by
  classical
  obtain ⟨gs', out', hm', hlen, hc'⟩ := down_kept Ws 0 1 hneg (Finset.univ.image r2) (Finset.univ.image c4)
    (by
      obtain ⟨r, k, k', hrk⟩ := hvr
      exact ⟨r2 k, Finset.mem_image_of_mem _ (Finset.mem_univ _), r2 k', Finset.mem_image_of_mem _ (Finset.mem_univ _), c4 r, Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [hpat, hpat]; exact hrk⟩)
    (by
      obtain ⟨r, r', k, hrk⟩ := hvc
      exact ⟨r2 k, Finset.mem_image_of_mem _ (Finset.mem_univ _), c4 r, Finset.mem_image_of_mem _ (Finset.mem_univ _), c4 r', Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [hpat, hpat]; exact hrk⟩)
    gs hm out hc
  have k1 := Fintype.card_le_of_injective c4 hc4
  have k2 := Fintype.card_le_of_injective r2 hr2
  simp only [Fintype.card_fin] at k1 k2
  rw [Finset.card_image_of_injective _ hr2, Finset.card_image_of_injective _ hc4] at hlen
  simp only [Finset.card_univ, Fintype.card_fin] at hlen
  by_contra hcon
  have hl4 : gs'.length ≤ 4 := by omega
  exact pure_core (n + m) (fun r => n + (c4 r).val) (fun k => (r2 k).val) (fun a b h => hc4 (Fin.ext (by simpa using h))) (fun a b h => hr2 (Fin.ext h)) (fun r k h => by have := (r2 k).isLt; have h' : n + (c4 r).val = (r2 k).val := h; omega)
    (fun r k => PEqualNP.Represents.oneEach (r2 k) (c4 r)) (fun r k => oneEach_len _ _)
    (by
      intro r k i
      apply Bool.eq_iff_iff.mpr
      rw [oneEach_getD]
      simp [or_comm])
    gs' hm' hl4 out' pat (fun h r k => by rw [← hpat]; exact hc' h (r2 k) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (c4 r) (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hpd hpz hpr hpk z0 hZ

def patR : Fin 4 → Fin 4 → Fin 2 → Bool := fun h r k =>
  if h = 0 then decide (r ≠ 3 ∧ k = 0) else if h = 1 then !(decide (r ≠ 3 ∧ k = 0))
  else if h = 2 then decide (r = 0 ∨ r = 1) else decide (r = 0 ∨ r = 2)

def patU : Fin 4 → Fin 4 → Fin 2 → Bool := fun h r k =>
  if h = 0 then decide (r = 0 ∧ k = 0) else if h = 1 then !(decide (r = 0 ∧ k = 0))
  else if h = 2 then decide (r = 1 ∨ r = 2) else decide (r = 1 ∨ r = 3)

theorem patR_facts : (∃ r r' k, patR 0 r k ≠ patR 0 r' k) ∧ (∃ r k k', patR 0 r k ≠ patR 0 r k') ∧
    (∀ h h', h ≠ h' → ∃ r k, patR h r k ≠ patR h' r k) ∧ (∀ h, ∃ r k, patR h r k = true) ∧
    (∀ h r0, ∃ r k, patR h r k ≠ decide (r = r0)) ∧ (∀ h k0, ∃ r k, patR h r k ≠ decide (k = k0)) ∧
    candL (inp7 ++ ((List.finRange 4).filter (fun h => h ≠ (0 : Fin 4))).map (fun h => L8 (patR h)))
      (L8 (patR 0)) = false := by decide

theorem patU_facts : (∃ r r' k, patU 0 r k ≠ patU 0 r' k) ∧ (∃ r k k', patU 0 r k ≠ patU 0 r k') ∧
    (∀ h h', h ≠ h' → ∃ r k, patU h r k ≠ patU h' r k) ∧ (∀ h, ∃ r k, patU h r k = true) ∧
    (∀ h r0, ∃ r k, patU h r k ≠ decide (r = r0)) ∧ (∀ h k0, ∃ r k, patU h r k ≠ decide (k = k0)) ∧
    candL (inp7 ++ ((List.finRange 4).filter (fun h => h ≠ (1 : Fin 4))).map (fun h => L8 (patU h)))
      (L8 (patU 1)) = false := by decide

theorem inj4 {α : Type} (x0 x1 x2 x3 : α) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) : Function.Injective ![x0, x1, x2, x3] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; first | exact h01 h | exact h02 h | exact h03 h | exact h12 h | exact h13 h | exact h23 h | exact h01 h.symm | exact h02 h.symm | exact h03 h.symm | exact h12 h.symm | exact h13 h.symm | exact h23 h.symm)

theorem inj2 {α : Type} (x0 x1 : α) (h01 : x0 ≠ x1) : Function.Injective ![x0, x1] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; first | exact h01 h | exact h01 h.symm)

theorem lb_R {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (X Y : Finset (Fin n ⊕ Fin m))
    (a b c u0 : Fin n) (t0 k0 : Fin m)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hu0 : u0 ∉ S) (ht0 : t0 ∈ T) (hk0 : k0 ∉ T)
    (hXR : ∀ z ∈ X, ∃ i ∈ S, z = Sum.inl i) (hYR : ∀ z ∈ Y, ∃ i ∈ S, z = Sum.inl i)
    (haX : Sum.inl a ∈ X) (haY : Sum.inl a ∈ Y) (hbX : Sum.inl b ∈ X) (hbY : Sum.inl b ∉ Y)
    (hcX : Sum.inl c ∉ X) (hcY : Sum.inl c ∈ Y)
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : Fin 4 → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false
      = (![rectT S T, fun i j => !(rectT S T i j), stripeT X, stripeT Y] : Fin 4 → Fin n → Fin m → Bool) h u v) :
    n + m ≤ gs.length + 1 := by
  have hab : a ≠ b := fun h => hbY (h ▸ haY)
  have hac : a ≠ c := fun h => hcX (h ▸ haX)
  have hbc : b ≠ c := fun h => hcX (h ▸ hbX)
  have hau : a ≠ u0 := fun h => hu0 (h ▸ haS)
  have hbu : b ≠ u0 := fun h => hu0 (h ▸ hbS)
  have hcu : c ≠ u0 := fun h => hu0 (h ▸ hcS)
  have htk : t0 ≠ k0 := fun h => hk0 (h ▸ ht0)
  have nX : ∀ j : Fin m, Sum.inr j ∉ X := fun j h => by obtain ⟨i, _, e⟩ := hXR _ h; cases e
  have nY : ∀ j : Fin m, Sum.inr j ∉ Y := fun j h => by obtain ⟨i, _, e⟩ := hYR _ h; cases e
  have uX : Sum.inl u0 ∉ X := fun h => by
    obtain ⟨i, hi, e⟩ := hXR _ h
    exact hu0 (Sum.inl_injective e ▸ hi)
  have uY : Sum.inl u0 ∉ Y := fun h => by
    obtain ⟨i, hi, e⟩ := hYR _ h
    exact hu0 (Sum.inl_injective e ▸ hi)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := patR_facts
  exact pure_rows ![a, b, c, u0] ![t0, k0] (inj4 _ _ _ _ hab hac hau hbc hbu hcu) (inj2 _ _ htk)
    _ (fun i j => rfl) patR
    (by
      intro h r k
      fin_cases h <;> fin_cases r <;> fin_cases k <;>
        simp [patR, rectT, stripeT, haS, hbS, hcS, hu0, ht0, hk0, nX, nY, uX, uY, haX, haY, hbX, hbY, hcX, hcY])
    f1 f2 f3 f4 f5 f6 0 f7 gs hm out hc

theorem lb_K {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (X Y : Finset (Fin n ⊕ Fin m))
    (a b c u0 : Fin m) (t0 k0 : Fin n)
    (haS : a ∈ T) (hbS : b ∈ T) (hcS : c ∈ T) (hu0 : u0 ∉ T) (ht0 : t0 ∈ S) (hk0 : k0 ∉ S)
    (hXR : ∀ z ∈ X, ∃ j ∈ T, z = Sum.inr j) (hYR : ∀ z ∈ Y, ∃ j ∈ T, z = Sum.inr j)
    (haX : Sum.inr a ∈ X) (haY : Sum.inr a ∈ Y) (hbX : Sum.inr b ∈ X) (hbY : Sum.inr b ∉ Y)
    (hcX : Sum.inr c ∉ X) (hcY : Sum.inr c ∈ Y)
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : Fin 4 → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false
      = (![rectT S T, fun i j => !(rectT S T i j), stripeT X, stripeT Y] : Fin 4 → Fin n → Fin m → Bool) h u v) :
    n + m ≤ gs.length + 1 := by
  have hab : a ≠ b := fun h => hbY (h ▸ haY)
  have hac : a ≠ c := fun h => hcX (h ▸ haX)
  have hbc : b ≠ c := fun h => hcX (h ▸ hbX)
  have hau : a ≠ u0 := fun h => hu0 (h ▸ haS)
  have hbu : b ≠ u0 := fun h => hu0 (h ▸ hbS)
  have hcu : c ≠ u0 := fun h => hu0 (h ▸ hcS)
  have htk : t0 ≠ k0 := fun h => hk0 (h ▸ ht0)
  have nX : ∀ i : Fin n, Sum.inl i ∉ X := fun i h => by obtain ⟨j, _, e⟩ := hXR _ h; cases e
  have nY : ∀ i : Fin n, Sum.inl i ∉ Y := fun i h => by obtain ⟨j, _, e⟩ := hYR _ h; cases e
  have uX : Sum.inr u0 ∉ X := fun h => by
    obtain ⟨j, hj, e⟩ := hXR _ h
    exact hu0 (Sum.inr_injective e ▸ hj)
  have uY : Sum.inr u0 ∉ Y := fun h => by
    obtain ⟨j, hj, e⟩ := hYR _ h
    exact hu0 (Sum.inr_injective e ▸ hj)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := patR_facts
  exact pure_cols ![a, b, c, u0] ![t0, k0] (inj4 _ _ _ _ hab hac hau hbc hbu hcu) (inj2 _ _ htk)
    _ (fun i j => rfl) patR
    (by
      intro h r k
      fin_cases h <;> fin_cases r <;> fin_cases k <;>
        simp [patR, rectT, stripeT, haS, hbS, hcS, hu0, ht0, hk0, nX, nY, uX, uY, haX, haY, hbX, hbY, hcX, hcY])
    f2 f1 f3 f4 f5 f6 0 f7 gs hm out hc

theorem lb_Ur {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (X Y : Finset (Fin n ⊕ Fin m))
    (s0 a b c : Fin n) (t0 k0 : Fin m)
    (hs0 : s0 ∈ S) (haS : a ∉ S) (hbS : b ∉ S) (hcS : c ∉ S) (ht0 : t0 ∈ T) (hk0 : k0 ∉ T)
    (hXU : ∀ z ∈ X, (∀ i, z = Sum.inl i → i ∉ S) ∧ (∀ j, z = Sum.inr j → j ∉ T))
    (hYU : ∀ z ∈ Y, (∀ i, z = Sum.inl i → i ∉ S) ∧ (∀ j, z = Sum.inr j → j ∉ T))
    (hkX : Sum.inr k0 ∉ X) (hkY : Sum.inr k0 ∉ Y)
    (haX : Sum.inl a ∈ X) (haY : Sum.inl a ∈ Y) (hbX : Sum.inl b ∈ X) (hbY : Sum.inl b ∉ Y)
    (hcX : Sum.inl c ∉ X) (hcY : Sum.inl c ∈ Y)
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : Fin 4 → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false
      = (![rectT S T, fun i j => !(rectT S T i j), stripeT X, stripeT Y] : Fin 4 → Fin n → Fin m → Bool) h u v) :
    n + m ≤ gs.length + 1 := by
  have hab : a ≠ b := fun h => hbY (h ▸ haY)
  have hac : a ≠ c := fun h => hcX (h ▸ haX)
  have hbc : b ≠ c := fun h => hcX (h ▸ hbX)
  have hsa : s0 ≠ a := fun h => haS (h ▸ hs0)
  have hsb : s0 ≠ b := fun h => hbS (h ▸ hs0)
  have hsc : s0 ≠ c := fun h => hcS (h ▸ hs0)
  have htk : t0 ≠ k0 := fun h => hk0 (h ▸ ht0)
  have sX : Sum.inl s0 ∉ X := fun h => (hXU _ h).1 s0 rfl hs0
  have sY : Sum.inl s0 ∉ Y := fun h => (hYU _ h).1 s0 rfl hs0
  have tX : Sum.inr t0 ∉ X := fun h => (hXU _ h).2 t0 rfl ht0
  have tY : Sum.inr t0 ∉ Y := fun h => (hYU _ h).2 t0 rfl ht0
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := patU_facts
  exact pure_rows ![s0, a, b, c] ![t0, k0] (inj4 _ _ _ _ hsa hsb hsc hab hac hbc) (inj2 _ _ htk)
    _ (fun i j => rfl) patU
    (by
      intro h r k
      fin_cases h <;> fin_cases r <;> fin_cases k <;>
        simp [patU, rectT, stripeT, hs0, haS, hbS, hcS, ht0, hk0, sX, sY, tX, tY, hkX, hkY, haX, haY, hbX, hbY, hcX, hcY])
    f1 f2 f3 f4 f5 f6 1 f7 gs hm out hc

theorem lb_Uc {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) (X Y : Finset (Fin n ⊕ Fin m))
    (s0 a b c : Fin m) (t0 k0 : Fin n)
    (hs0 : s0 ∈ T) (haS : a ∉ T) (hbS : b ∉ T) (hcS : c ∉ T) (ht0 : t0 ∈ S) (hk0 : k0 ∉ S)
    (hXU : ∀ z ∈ X, (∀ i, z = Sum.inl i → i ∉ S) ∧ (∀ j, z = Sum.inr j → j ∉ T))
    (hYU : ∀ z ∈ Y, (∀ i, z = Sum.inl i → i ∉ S) ∧ (∀ j, z = Sum.inr j → j ∉ T))
    (hkX : Sum.inl k0 ∉ X) (hkY : Sum.inl k0 ∉ Y)
    (haX : Sum.inr a ∈ X) (haY : Sum.inr a ∈ Y) (hbX : Sum.inr b ∈ X) (hbY : Sum.inr b ∉ Y)
    (hcX : Sum.inr c ∉ X) (hcY : Sum.inr c ∈ Y)
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : Fin 4 → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false
      = (![rectT S T, fun i j => !(rectT S T i j), stripeT X, stripeT Y] : Fin 4 → Fin n → Fin m → Bool) h u v) :
    n + m ≤ gs.length + 1 := by
  have hab : a ≠ b := fun h => hbY (h ▸ haY)
  have hac : a ≠ c := fun h => hcX (h ▸ haX)
  have hbc : b ≠ c := fun h => hcX (h ▸ hbX)
  have hsa : s0 ≠ a := fun h => haS (h ▸ hs0)
  have hsb : s0 ≠ b := fun h => hbS (h ▸ hs0)
  have hsc : s0 ≠ c := fun h => hcS (h ▸ hs0)
  have htk : t0 ≠ k0 := fun h => hk0 (h ▸ ht0)
  have sX : Sum.inr s0 ∉ X := fun h => (hXU _ h).2 s0 rfl hs0
  have sY : Sum.inr s0 ∉ Y := fun h => (hYU _ h).2 s0 rfl hs0
  have tX : Sum.inl t0 ∉ X := fun h => (hXU _ h).1 t0 rfl ht0
  have tY : Sum.inl t0 ∉ Y := fun h => (hYU _ h).1 t0 rfl ht0
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := patU_facts
  exact pure_cols ![s0, a, b, c] ![t0, k0] (inj4 _ _ _ _ hsa hsb hsc hab hac hbc) (inj2 _ _ htk)
    _ (fun i j => rfl) patU
    (by
      intro h r k
      fin_cases h <;> fin_cases r <;> fin_cases k <;>
        simp [patU, rectT, stripeT, hs0, haS, hbS, hcS, ht0, hk0, sX, sY, tX, tY, hkX, hkY, haX, haY, hbX, hbY, hcX, hcY])
    f2 f1 f3 f4 f5 f6 1 f7 gs hm out hc

theorem lb {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hT : T.Nonempty) (hTc : Tᶜ.Nonempty)
    (X Y : Finset (Fin n ⊕ Fin m))
    (hX : X ⊆ S.image Sum.inl ∨ X ⊆ T.image Sum.inr ∨ X ⊆ (S.image Sum.inl ∪ T.image Sum.inr)ᶜ)
    (hY : Y ⊆ S.image Sum.inl ∨ Y ⊆ T.image Sum.inr ∨ Y ⊆ (S.image Sum.inl ∪ T.image Sum.inr)ᶜ)
    (hcross : ¬ Disjoint X Y ∧ ¬ X ⊆ Y ∧ ¬ Y ⊆ X)
    (gs : List Gate) (hm : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (out : Fin 4 → ℕ)
    (hc : ∀ h u v, (W gs (PEqualNP.Represents.oneEach u v)).getD (out h) false
      = (![rectT S T, fun i j => !(rectT S T i j), stripeT X, stripeT Y] : Fin 4 → Fin n → Fin m → Bool) h u v) :
    n + m ≤ gs.length + 1 := by
  classical
  obtain ⟨hd, hxy, hyx⟩ := hcross
  obtain ⟨a, haX, haY⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨b, hbX, hbY⟩ := Finset.not_subset.mp hxy
  obtain ⟨c, hcY, hcX⟩ := Finset.not_subset.mp hyx
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨u0, hu0'⟩ := hSc
  obtain ⟨t0, ht0⟩ := hT
  obtain ⟨k0, hk0'⟩ := hTc
  have hu0 : u0 ∉ S := Finset.mem_compl.mp hu0'
  have hk0 : k0 ∉ T := Finset.mem_compl.mp hk0'
  have toR : ∀ F : Finset (Fin n ⊕ Fin m), F ⊆ S.image Sum.inl → ∀ z ∈ F, ∃ i ∈ S, z = Sum.inl i := by
    intro F h z hz
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp (h hz)
    exact ⟨i, hi, e.symm⟩
  have toK : ∀ F : Finset (Fin n ⊕ Fin m), F ⊆ T.image Sum.inr → ∀ z ∈ F, ∃ j ∈ T, z = Sum.inr j := by
    intro F h z hz
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp (h hz)
    exact ⟨j, hj, e.symm⟩
  have toU : ∀ F : Finset (Fin n ⊕ Fin m), F ⊆ (S.image Sum.inl ∪ T.image Sum.inr)ᶜ →
      ∀ z ∈ F, (∀ i, z = Sum.inl i → i ∉ S) ∧ (∀ j, z = Sum.inr j → j ∉ T) := by
    intro F h z hz
    have := Finset.mem_compl.mp (h hz)
    rw [Finset.mem_union, not_or] at this
    constructor
    · intro i e hi
      exact this.1 (e ▸ Finset.mem_image_of_mem _ hi)
    · intro j e hj
      exact this.2 (e ▸ Finset.mem_image_of_mem _ hj)
  rcases hX with hXR | hXK | hXU <;> rcases hY with hYR | hYK | hYU
  · obtain ⟨a', ha', rfl⟩ := toR X hXR a haX
    obtain ⟨b', hb', rfl⟩ := toR X hXR b hbX
    obtain ⟨c', hc', rfl⟩ := toR Y hYR c hcY
    exact lb_R S T X Y a' b' c' u0 t0 k0 ha' hb' hc' hu0 ht0 hk0 (toR X hXR) (toR Y hYR)
      haX haY hbX hbY hcX hcY gs hm out hc
  · obtain ⟨a', _, e1⟩ := toR X hXR a haX
    obtain ⟨a'', _, e2⟩ := toK Y hYK a haY
    rw [e1] at e2; cases e2
  · obtain ⟨a', ha', e1⟩ := toR X hXR a haX
    exact absurd ha' ((toU Y hYU a haY).1 a' e1)
  · obtain ⟨a', _, e1⟩ := toK X hXK a haX
    obtain ⟨a'', _, e2⟩ := toR Y hYR a haY
    rw [e1] at e2; cases e2
  · obtain ⟨a', ha', rfl⟩ := toK X hXK a haX
    obtain ⟨b', hb', rfl⟩ := toK X hXK b hbX
    obtain ⟨c', hc', rfl⟩ := toK Y hYK c hcY
    exact lb_K S T X Y a' b' c' k0 s0 u0 ha' hb' hc' hk0 hs0 hu0 (toK X hXK) (toK Y hYK)
      haX haY hbX hbY hcX hcY gs hm out hc
  · obtain ⟨a', ha', e1⟩ := toK X hXK a haX
    exact absurd ha' ((toU Y hYU a haY).2 a' e1)
  · obtain ⟨a', ha', e1⟩ := toR Y hYR a haY
    exact absurd ha' ((toU X hXU a haX).1 a' e1)
  · obtain ⟨a', ha', e1⟩ := toK Y hYK a haY
    exact absurd ha' ((toU X hXU a haX).2 a' e1)
  · have hXU' := toU X hXU
    have hYU' := toU Y hYU
    by_cases hrp : ∃ z, (z = a ∨ z = b ∨ z = c) ∧ ∃ i, z = Sum.inl i
    · by_cases hcp : ∃ z, (z = a ∨ z = b ∨ z = c) ∧ ∃ j, z = Sum.inr j
      · exact mix_lb S T s0 t0 hs0 ht0 X Y a b c hXU' hYU' haX haY hbX hbY hcX hcY hrp hcp gs hm out hc
      · have allL : ∀ z, (z = a ∨ z = b ∨ z = c) → ∃ i, z = Sum.inl i := by
          intro z hz
          cases z with
          | inl i => exact ⟨i, rfl⟩
          | inr j => exact absurd ⟨_, hz, j, rfl⟩ hcp
        obtain ⟨a', rfl⟩ := allL a (Or.inl rfl)
        obtain ⟨b', rfl⟩ := allL b (Or.inr (Or.inl rfl))
        obtain ⟨c', rfl⟩ := allL c (Or.inr (Or.inr rfl))
        by_cases hkX : Sum.inr k0 ∈ X
        · by_cases hkY : Sum.inr k0 ∈ Y
          · exact mix_lb S T s0 t0 hs0 ht0 X Y (Sum.inr k0) (Sum.inl b') (Sum.inl c') hXU' hYU'
              hkX hkY hbX hbY hcX hcY ⟨_, Or.inr (Or.inl rfl), b', rfl⟩ ⟨_, Or.inl rfl, k0, rfl⟩ gs hm out hc
          · exact mix_lb S T s0 t0 hs0 ht0 X Y (Sum.inl a') (Sum.inr k0) (Sum.inl c') hXU' hYU'
              haX haY hkX hkY hcX hcY ⟨_, Or.inl rfl, a', rfl⟩ ⟨_, Or.inr (Or.inl rfl), k0, rfl⟩ gs hm out hc
        · by_cases hkY : Sum.inr k0 ∈ Y
          · exact mix_lb S T s0 t0 hs0 ht0 X Y (Sum.inl a') (Sum.inl b') (Sum.inr k0) hXU' hYU'
              haX haY hbX hbY hkX hkY ⟨_, Or.inl rfl, a', rfl⟩ ⟨_, Or.inr (Or.inr rfl), k0, rfl⟩ gs hm out hc
          · exact lb_Ur S T X Y s0 a' b' c' t0 k0 hs0 ((hXU' _ haX).1 a' rfl) ((hXU' _ hbX).1 b' rfl)
              ((hYU' _ hcY).1 c' rfl) ht0 hk0 hXU' hYU' hkX hkY haX haY hbX hbY hcX hcY gs hm out hc
    · have allR : ∀ z, (z = a ∨ z = b ∨ z = c) → ∃ j, z = Sum.inr j := by
        intro z hz
        cases z with
        | inl i => exact absurd ⟨_, hz, i, rfl⟩ hrp
        | inr j => exact ⟨j, rfl⟩
      obtain ⟨a', rfl⟩ := allR a (Or.inl rfl)
      obtain ⟨b', rfl⟩ := allR b (Or.inr (Or.inl rfl))
      obtain ⟨c', rfl⟩ := allR c (Or.inr (Or.inr rfl))
      by_cases hkX : Sum.inl u0 ∈ X
      · by_cases hkY : Sum.inl u0 ∈ Y
        · exact mix_lb S T s0 t0 hs0 ht0 X Y (Sum.inl u0) (Sum.inr b') (Sum.inr c') hXU' hYU'
            hkX hkY hbX hbY hcX hcY ⟨_, Or.inl rfl, u0, rfl⟩ ⟨_, Or.inr (Or.inl rfl), b', rfl⟩ gs hm out hc
        · exact mix_lb S T s0 t0 hs0 ht0 X Y (Sum.inr a') (Sum.inl u0) (Sum.inr c') hXU' hYU'
            haX haY hkX hkY hcX hcY ⟨_, Or.inr (Or.inl rfl), u0, rfl⟩ ⟨_, Or.inl rfl, a', rfl⟩ gs hm out hc
      · by_cases hkY : Sum.inl u0 ∈ Y
        · exact mix_lb S T s0 t0 hs0 ht0 X Y (Sum.inr a') (Sum.inr b') (Sum.inl u0) hXU' hYU'
            haX haY hbX hbY hkX hkY ⟨_, Or.inr (Or.inr rfl), u0, rfl⟩ ⟨_, Or.inl rfl, a', rfl⟩ gs hm out hc
        · exact lb_Uc S T X Y t0 a' b' c' s0 u0 ht0 ((hXU' _ haX).2 a' rfl) ((hXU' _ hbX).2 b' rfl)
            ((hYU' _ hcY).2 c' rfl) hs0 hu0 hXU' hYU' hkX hkY haX haY hbX hbY hcX hcY gs hm out hc

theorem LR (N : ℕ) : ∀ (k : ℕ) (G : Finset ℕ), G.card = k + 1 → ∀ (LL : Finset (Finset ℕ)),
    (∀ F ∈ LL, F.Nonempty ∧ F ⊆ G) → (∀ F ∈ LL, ∀ H ∈ LL, Disjoint F H ∨ F ⊆ H ∨ H ⊆ F) →
    (∀ i ∈ G, i < N) → ∀ gs : List Gate, ∃ ex : List Gate, ex.length = k ∧
      (∀ g ∈ ex, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      ∀ F, (F = G ∨ F ∈ LL) → ∃ w, w < N + gs.length + ex.length ∧
        ∀ x : List Bool, x.length = N →
          (W (gs ++ ex) x).getD w false = decide (∃ i ∈ F, x.getD i false = true) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hG LL hLL hlam hGN gs
    cases k with
    | zero =>
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hG
      refine ⟨[], rfl, by intro g' h'; simp at h', ?_⟩
      intro F hF
      have hFG : F = {g} := by
        rcases hF with h | h
        · rw [h, hg]
        · obtain ⟨hne, hsub⟩ := hLL F h
          rw [hg] at hsub
          exact (Finset.subset_singleton_iff.mp hsub).resolve_left (Finset.nonempty_iff_ne_empty.mp hne)
      refine ⟨g, by have := hGN g (by rw [hg]; simp); omega, ?_⟩
      intro x hx
      rw [List.append_nil, W_input gs x g (by rw [hx]; exact hGN g (by rw [hg]; simp)), hFG]
      simp
    | succ k =>
      classical
      have hex : ∃ F0 : Finset ℕ, F0.Nonempty ∧ F0 ⊆ G ∧ F0 ≠ G ∧
          ∀ F ∈ LL, F ≠ G → F ⊆ F0 ∨ Disjoint F F0 := by
        by_cases hP : (LL.filter (fun F => F ≠ G)).Nonempty
        · obtain ⟨F0, hF0, hmax⟩ := Finset.exists_max_image _ Finset.card hP
          have hF0' := Finset.mem_filter.mp hF0
          refine ⟨F0, (hLL F0 hF0'.1).1, (hLL F0 hF0'.1).2, hF0'.2, ?_⟩
          intro F hF hFG
          rcases hlam F hF F0 hF0'.1 with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · have hc := hmax F (Finset.mem_filter.mpr ⟨hF, hFG⟩)
            have := Finset.eq_of_subset_of_card_le h hc
            exact Or.inl (this ▸ Finset.Subset.refl _)
        · obtain ⟨g, hg⟩ : G.Nonempty := Finset.card_pos.mp (by omega)
          refine ⟨{g}, Finset.singleton_nonempty g, Finset.singleton_subset_iff.mpr hg, ?_, ?_⟩
          · intro h
            rw [← h, Finset.card_singleton] at hG
            omega
          · intro F hF hFG
            exact absurd ⟨F, Finset.mem_filter.mpr ⟨hF, hFG⟩⟩ hP
      obtain ⟨F0, hF0ne, hF0G, hF0neG, hstar⟩ := hex
      have hc1 : 0 < F0.card := Finset.card_pos.mpr hF0ne
      have hcs : F0.card < G.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF0G, hF0neG⟩)
      have hc2 : (G \ F0).card = G.card - F0.card := Finset.card_sdiff_of_subset hF0G
      obtain ⟨ex1, hl1, hm1, hw1⟩ := ih (F0.card - 1) (by omega) F0 (by omega) (LL.filter (fun F => F ⊆ F0))
        (fun F hF => ⟨(hLL F (Finset.mem_filter.mp hF).1).1, (Finset.mem_filter.mp hF).2⟩)
        (fun F hF H hH => hlam F (Finset.mem_filter.mp hF).1 H (Finset.mem_filter.mp hH).1)
        (fun i hi => hGN i (hF0G hi)) gs
      obtain ⟨ex2, hl2, hm2, hw2⟩ := ih ((G \ F0).card - 1) (by omega) (G \ F0) (by omega)
        (LL.filter (fun F => F ⊆ G \ F0))
        (fun F hF => ⟨(hLL F (Finset.mem_filter.mp hF).1).1, (Finset.mem_filter.mp hF).2⟩)
        (fun F hF H hH => hlam F (Finset.mem_filter.mp hF).1 H (Finset.mem_filter.mp hH).1)
        (fun i hi => hGN i (Finset.sdiff_subset hi)) (gs ++ ex1)
      obtain ⟨wa, hwa, hva⟩ := hw1 F0 (Or.inl rfl)
      obtain ⟨wb, hwb, hvb⟩ := hw2 (G \ F0) (Or.inl rfl)
      refine ⟨ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩], by simp [hl1, hl2]; omega, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (h | h) | h
        · exact hm1 g h
        · exact hm2 g h
        · subst h; simp
      · have hstab1 : ∀ w, w < N + gs.length + ex1.length → ∀ x : List Bool, x.length = N →
            (W (gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩])) x).getD w false
              = (W (gs ++ ex1) x).getD w false := by
          intro w hw x hx
          have e : gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩]) = (gs ++ ex1) ++ (ex2 ++ [⟨GateOp.or, [wa, wb]⟩]) := by
            simp
          rw [e]
          exact W_stable _ _ x w (by rw [hx, List.length_append]; omega)
        have hstab2 : ∀ w, w < N + (gs ++ ex1).length + ex2.length → ∀ x : List Bool, x.length = N →
            (W (gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩])) x).getD w false
              = (W (gs ++ ex1 ++ ex2) x).getD w false := by
          intro w hw x hx
          have e : gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩]) = (gs ++ ex1 ++ ex2) ++ [⟨GateOp.or, [wa, wb]⟩] := by
            simp
          rw [e]
          exact W_stable _ _ x w (by rw [hx]; simp only [List.length_append] at hw ⊢; omega)
        intro F hF
        by_cases hFG : F = G
        · refine ⟨N + gs.length + ex1.length + ex2.length, by simp; omega, ?_⟩
          intro x hx
          have e : gs ++ (ex1 ++ ex2 ++ [⟨GateOp.or, [wa, wb]⟩]) = (gs ++ ex1 ++ ex2) ++ [⟨GateOp.or, [wa, wb]⟩] := by
            simp
          rw [e, W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, hx]; simp; omega)]
          have e0 : N + gs.length + ex1.length + ex2.length - (W (gs ++ ex1 ++ ex2) x).length = 0 := by
            rw [W_length, hx]; simp; omega
          rw [e0, List.getD_cons_zero]
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
          have e1 : (W (gs ++ ex1 ++ ex2) x).getD wa false = decide (∃ i ∈ F0, x.getD i false = true) := by
            rw [W_stable (gs ++ ex1) ex2 x wa (by rw [hx, List.length_append]; omega)]
            exact hva x hx
          have e2 : (W (gs ++ ex1 ++ ex2) x).getD wb false = decide (∃ i ∈ G \ F0, x.getD i false = true) :=
            hvb x hx
          rw [e1, e2, hFG]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
            · exact ⟨i, hF0G hi, h⟩
            · exact ⟨i, Finset.sdiff_subset hi, h⟩
          · rintro ⟨i, hi, h⟩
            by_cases hiF : i ∈ F0
            · exact Or.inl ⟨i, hiF, h⟩
            · exact Or.inr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hiF⟩, h⟩
        · have hFL : F ∈ LL := hF.resolve_left hFG
          rcases hstar F hFL hFG with h | h
          · obtain ⟨w, hw, hv⟩ := hw1 F (Or.inr (Finset.mem_filter.mpr ⟨hFL, h⟩))
            refine ⟨w, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
            intro x hx
            rw [hstab1 w hw x hx]
            exact hv x hx
          · obtain ⟨w, hw, hv⟩ := hw2 F (Or.inr (Finset.mem_filter.mpr
              ⟨hFL, Finset.subset_sdiff.mpr ⟨(hLL F hFL).2, h⟩⟩))
            refine ⟨w, by simp only [List.length_append, List.length_cons, List.length_nil] at hw ⊢; omega, ?_⟩
            intro x hx
            rw [hstab2 w hw x hx]
            exact hv x hx

theorem lam_split {α : Type} [DecidableEq α] (L : Finset (Finset α)) (X Y : Finset α)
    (hd : ¬ Disjoint X Y) (hxy : ¬ X ⊆ Y) (hyx : ¬ Y ⊆ X)
    (hlam : ∀ F ∈ L, ∀ G ∈ L, (F = X ∧ G = Y) ∨ (F = Y ∧ G = X) ∨ Disjoint F G ∨ F ⊆ G ∨ G ⊆ F) (hXL : X ∈ L) (hYL : Y ∈ L) :
    ∀ F ∈ insert (X ∩ Y) (insert (Y \ X) (L.erase Y)), ∀ G ∈ insert (X ∩ Y) (insert (Y \ X) (L.erase Y)),
      Disjoint F G ∨ F ⊆ G ∨ G ⊆ F := by
  have sym : ∀ F G : Finset α, (Disjoint F G ∨ F ⊆ G ∨ G ⊆ F) → (Disjoint G F ∨ G ⊆ F ∨ F ⊆ G) := by
    rintro F G (h | h | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have P : ∀ F ∈ L.erase Y, (Disjoint F (X ∩ Y) ∨ F ⊆ X ∩ Y ∨ X ∩ Y ⊆ F) ∧
      (Disjoint F (Y \ X) ∨ F ⊆ Y \ X ∨ Y \ X ⊆ F) := by
    intro F hF
    obtain ⟨hFY, hFL⟩ := Finset.mem_erase.mp hF
    by_cases hFX : F = X
    · subst hFX
      exact ⟨Or.inr (Or.inr Finset.inter_subset_left), Or.inl Finset.disjoint_sdiff⟩
    · have lX : Disjoint F X ∨ F ⊆ X ∨ X ⊆ F := by
        rcases hlam F hFL X hXL with h | h | h
        · exact absurd h.1 hFX
        · exact absurd h.1 hFY
        · exact h
      have lY : Disjoint F Y ∨ F ⊆ Y ∨ Y ⊆ F := by
        rcases hlam F hFL Y hYL with h | h | h
        · exact absurd h.1 hFX
        · exact absurd h.1 hFY
        · exact h
      constructor
      · rcases lX with h | h | h
        · exact Or.inl (Finset.disjoint_of_subset_right Finset.inter_subset_left h)
        · rcases lY with h' | h' | h'
          · exact Or.inl (Finset.disjoint_of_subset_right Finset.inter_subset_right h')
          · exact Or.inr (Or.inl (Finset.subset_inter h h'))
          · exact absurd (h'.trans h) hyx
        · rcases lY with h' | h' | h'
          · exact absurd (Finset.disjoint_of_subset_left h h') hd
          · exact absurd (h.trans h') hxy
          · exact Or.inr (Or.inr (Finset.inter_subset_right.trans h'))
      · rcases lY with h | h | h
        · exact Or.inl (Finset.disjoint_of_subset_right Finset.sdiff_subset h)
        · rcases lX with h' | h' | h'
          · exact Or.inr (Or.inl (Finset.subset_sdiff.mpr ⟨h, h'⟩))
          · exact Or.inl (Finset.disjoint_of_subset_left h' Finset.disjoint_sdiff)
          · exact absurd (h'.trans h) hxy
        · exact Or.inr (Or.inr (Finset.sdiff_subset.trans h))
  have Q : ∀ F ∈ L.erase Y, ∀ G ∈ L.erase Y, Disjoint F G ∨ F ⊆ G ∨ G ⊆ F := by
    intro F hF G hG
    obtain ⟨hFY, hFL⟩ := Finset.mem_erase.mp hF
    obtain ⟨hGY, hGL⟩ := Finset.mem_erase.mp hG
    rcases hlam F hFL G hGL with h | h | h
    · exact absurd h.2 hGY
    · exact absurd h.1 hFY
    · exact h
  have dnew : Disjoint (X ∩ Y) (Y \ X) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left Finset.disjoint_sdiff
  intro F hF G hG
  rcases Finset.mem_insert.mp hF with rfl | hF
  · rcases Finset.mem_insert.mp hG with rfl | hG
    · exact Or.inr (Or.inl (Finset.Subset.refl _))
    · rcases Finset.mem_insert.mp hG with rfl | hG
      · exact Or.inl dnew
      · exact sym _ _ (P G hG).1
  · rcases Finset.mem_insert.mp hF with rfl | hF
    · rcases Finset.mem_insert.mp hG with rfl | hG
      · exact Or.inl dnew.symm
      · rcases Finset.mem_insert.mp hG with rfl | hG
        · exact Or.inr (Or.inl (Finset.Subset.refl _))
        · exact sym _ _ (P G hG).2
    · rcases Finset.mem_insert.mp hG with rfl | hG
      · exact (P F hF).1
      · rcases Finset.mem_insert.mp hG with rfl | hG
        · exact (P F hF).2
        · exact Q F hF G hG

theorem pinIdx_lt {n m : ℕ} (z : Fin n ⊕ Fin m) : pinIdx z < n + m := by
  cases z with
  | inl i => simp only [pinIdx]; have := i.isLt; omega
  | inr j => simp only [pinIdx]; have := j.isLt; omega

theorem stripe_val {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) (u : Fin n) (v : Fin m) :
    decide (∃ i ∈ F.image pinIdx, (PEqualNP.Represents.oneEach u v).getD i false = true) = stripeT F u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [stripeT, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hlit⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    rcases (oneEach_getD u v _).mp hlit with h | h
    · left
      have : z = Sum.inl u := pinIdx_inj z (Sum.inl u) h
      rw [← this]; exact hz
    · right
      have : z = Sum.inr v := pinIdx_inj z (Sum.inr v) h
      rw [← this]; exact hz
  · rintro (h | h)
    · exact ⟨_, Finset.mem_image_of_mem _ h, (oneEach_getD u v _).mpr (Or.inl rfl)⟩
    · exact ⟨_, Finset.mem_image_of_mem _ h, (oneEach_getD u v _).mpr (Or.inr rfl)⟩

def Has (N : ℕ) (gs : List Gate) (F : Finset ℕ) : Prop :=
  ∃ w, w < N + gs.length ∧ ∀ x : List Bool, x.length = N →
    (W gs x).getD w false = decide (∃ i ∈ F, x.getD i false = true)

theorem Has_ext (N : ℕ) (gs ex : List Gate) (F : Finset ℕ) : Has N gs F → Has N (gs ++ ex) F := by
  rintro ⟨w, hw, hv⟩
  refine ⟨w, by rw [List.length_append]; omega, ?_⟩
  intro x hx
  rw [W_stable gs ex x w (by rw [hx]; exact hw)]
  exact hv x hx

theorem region_tree {n m : ℕ} (Q : Finset (Fin n ⊕ Fin m)) (hQ : Q.Nonempty)
    (L' : Finset (Finset (Fin n ⊕ Fin m))) (hne : ∀ F ∈ L', F.Nonempty)
    (hlam : ∀ F ∈ L', ∀ G ∈ L', Disjoint F G ∨ F ⊆ G ∨ G ⊆ F) (gs : List Gate) :
    ∃ ex : List Gate, ex.length + 1 = Q.card ∧
      (∀ g ∈ ex, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      Has (n + m) (gs ++ ex) (Q.image pinIdx) ∧
      ∀ F ∈ L', F ⊆ Q → Has (n + m) (gs ++ ex) (F.image pinIdx) := by
  classical
  have hinj : Function.Injective (pinIdx : Fin n ⊕ Fin m → ℕ) := fun a b h => pinIdx_inj a b h
  have hcard : (Q.image pinIdx).card = (Q.card - 1) + 1 := by
    rw [Finset.card_image_of_injective _ hinj]
    have := Finset.card_pos.mpr hQ
    omega
  obtain ⟨ex, hl, hm, hw⟩ := LR (n + m) (Q.card - 1) (Q.image pinIdx) hcard
    ((L'.filter (fun F => F ⊆ Q)).image (fun F => F.image pinIdx))
    (by
      intro F' hF'
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hF'
      obtain ⟨hFL, hFQ⟩ := Finset.mem_filter.mp hF
      exact ⟨(hne F hFL).image _, Finset.image_subset_image hFQ⟩)
    (by
      intro F' hF' G' hG'
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hF'
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hG'
      rcases hlam F (Finset.mem_filter.mp hF).1 G (Finset.mem_filter.mp hG).1 with h | h | h
      · exact Or.inl ((Finset.disjoint_image hinj).mpr h)
      · exact Or.inr (Or.inl (Finset.image_subset_image h))
      · exact Or.inr (Or.inr (Finset.image_subset_image h)))
    (by
      intro i hi
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
      exact pinIdx_lt z)
    gs
  have hpos := Finset.card_pos.mpr hQ
  refine ⟨ex, by omega, hm, ?_, ?_⟩
  · obtain ⟨w, hw', hv⟩ := hw _ (Or.inl rfl)
    exact ⟨w, by rw [List.length_append]; omega, hv⟩
  · intro F hF hFQ
    obtain ⟨w, hw', hv⟩ := hw (F.image pinIdx)
      (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hF, hFQ⟩)))
    exact ⟨w, by rw [List.length_append]; omega, hv⟩

theorem ub {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (hT : T.Nonempty) (_hTc : Tᶜ.Nonempty)
    (L : Finset (Finset (Fin n ⊕ Fin m)))
    (hL : ∀ F ∈ L, F.Nonempty ∧ (F ⊆ (S.image Sum.inl : Finset (Fin n ⊕ Fin m)) ∨ F ⊆ (T.image Sum.inr : Finset (Fin n ⊕ Fin m)) ∨ F ⊆ ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ)))
    (X Y : Finset (Fin n ⊕ Fin m)) (hXL : X ∈ L) (hYL : Y ∈ L)
    (hd : ¬ Disjoint X Y) (hxy : ¬ X ⊆ Y) (hyx : ¬ Y ⊆ X)
    (huniq : ∀ F ∈ L, ∀ G ∈ L, (¬ Disjoint F G ∧ ¬ F ⊆ G ∧ ¬ G ⊆ F) → (F = X ∧ G = Y) ∨ (F = Y ∧ G = X)) :
    ∃ gs : List Gate, (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gs.length + 1 = n + m ∧
      (∃ o, o < n + m + gs.length ∧ ∀ u v,
        (W gs (PEqualNP.Represents.oneEach u v)).getD o false = rectT S T u v) ∧
      (∃ neg, neg < n + m + gs.length ∧ ∀ u v,
        (W gs (PEqualNP.Represents.oneEach u v)).getD neg false = !(rectT S T u v)) ∧
      ∀ F ∈ L, ∃ w, w < n + m + gs.length ∧ ∀ u v,
        (W gs (PEqualNP.Represents.oneEach u v)).getD w false = stripeT F u v := by
  classical
  have hlam0 : ∀ F ∈ L, ∀ G ∈ L, (F = X ∧ G = Y) ∨ (F = Y ∧ G = X) ∨ Disjoint F G ∨ F ⊆ G ∨ G ⊆ F := by
    intro F hF G hG
    by_cases h1 : Disjoint F G
    · exact Or.inr (Or.inr (Or.inl h1))
    · by_cases h2 : F ⊆ G
      · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      · by_cases h3 : G ⊆ F
        · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
        · rcases huniq F hF G hG ⟨h1, h2, h3⟩ with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
  have hlam' := lam_split L X Y hd hxy hyx hlam0 hXL hYL
  have hne' : ∀ F ∈ (insert (X ∩ Y) (insert (Y \ X) (L.erase Y))), F.Nonempty := by
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF
    · exact Finset.not_disjoint_iff_nonempty_inter.mp hd
    · rcases Finset.mem_insert.mp hF with rfl | hF
      · exact Finset.sdiff_nonempty.mpr hyx
      · exact (hL F (Finset.mem_erase.mp hF).2).1
  have hsubY : ∀ F : Finset (Fin n ⊕ Fin m), F ⊆ Y → (F ⊆ (S.image Sum.inl : Finset (Fin n ⊕ Fin m)) ∨ F ⊆ (T.image Sum.inr : Finset (Fin n ⊕ Fin m)) ∨ F ⊆ ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ)) := by
    intro F hF
    rcases (hL Y hYL).2 with h | h | h
    · exact Or.inl (hF.trans h)
    · exact Or.inr (Or.inl (hF.trans h))
    · exact Or.inr (Or.inr (hF.trans h))
  have hreg' : ∀ F ∈ (insert (X ∩ Y) (insert (Y \ X) (L.erase Y))), (F ⊆ (S.image Sum.inl : Finset (Fin n ⊕ Fin m)) ∨ F ⊆ (T.image Sum.inr : Finset (Fin n ⊕ Fin m)) ∨ F ⊆ ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ)) := by
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF
    · exact hsubY _ Finset.inter_subset_right
    · rcases Finset.mem_insert.mp hF with rfl | hF
      · exact hsubY _ Finset.sdiff_subset
      · exact (hL F (Finset.mem_erase.mp hF).2).2
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨u0, hu0'⟩ := hSc
  obtain ⟨t0, ht0⟩ := hT
  have hu0 : u0 ∉ S := Finset.mem_compl.mp hu0'
  have hRne : (S.image Sum.inl : Finset (Fin n ⊕ Fin m)).Nonempty := ⟨Sum.inl s0, Finset.mem_image_of_mem _ hs0⟩
  have hKne : (T.image Sum.inr : Finset (Fin n ⊕ Fin m)).Nonempty := ⟨Sum.inr t0, Finset.mem_image_of_mem _ ht0⟩
  have hUne : ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ).Nonempty := ⟨Sum.inl u0, by
    rw [Finset.mem_compl, Finset.mem_union, not_or]
    constructor
    · intro h
      obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
      exact hu0 (Sum.inl_injective e ▸ hi)
    · intro h
      obtain ⟨j, _, e⟩ := Finset.mem_image.mp h
      cases e⟩
  obtain ⟨ex1, l1, m1, hR, t1⟩ := region_tree (S.image Sum.inl : Finset (Fin n ⊕ Fin m)) hRne (insert (X ∩ Y) (insert (Y \ X) (L.erase Y))) hne' hlam' []
  obtain ⟨ex2, l2, m2, hK, t2⟩ := region_tree (T.image Sum.inr : Finset (Fin n ⊕ Fin m)) hKne (insert (X ∩ Y) (insert (Y \ X) (L.erase Y))) hne' hlam' ([] ++ ex1)
  obtain ⟨ex3, l3, m3, hU, t3⟩ := region_tree ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ) hUne (insert (X ∩ Y) (insert (Y \ X) (L.erase Y))) hne' hlam' ([] ++ ex1 ++ ex2)
  have hall3 : ∀ F ∈ (insert (X ∩ Y) (insert (Y \ X) (L.erase Y))), Has (n + m) ([] ++ ex1 ++ ex2 ++ ex3) (F.image pinIdx) := by
    intro F hF
    rcases hreg' F hF with h | h | h
    · exact Has_ext _ _ ex3 _ (Has_ext _ _ ex2 _ (t1 F hF h))
    · exact Has_ext _ _ ex3 _ (t2 F hF h)
    · exact t3 F hF h
  obtain ⟨wR, hwR, vR⟩ := Has_ext _ _ ex3 _ (Has_ext _ _ ex2 _ hR)
  obtain ⟨wK, hwK, vK⟩ := Has_ext _ _ ex3 _ hK
  obtain ⟨wU, hwU, vU⟩ := hU
  obtain ⟨wa, hwa, va⟩ := hall3 (X ∩ Y) (Finset.mem_insert_self _ _)
  obtain ⟨wb, hwb, vb⟩ := hall3 (Y \ X) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have vA : ∀ x : List Bool, x.length = n + m →
      (W (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)]) x).getD (n + m + ([] ++ ex1 ++ ex2 ++ ex3).length) false
        = (decide (∃ i ∈ (S.image Sum.inl : Finset (Fin n ⊕ Fin m)).image pinIdx, x.getD i false = true) &&
          decide (∃ i ∈ (T.image Sum.inr : Finset (Fin n ⊕ Fin m)).image pinIdx, x.getD i false = true)) := by
    intro x hx
    rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, hx])]
    have e0 : n + m + ([] ++ ex1 ++ ex2 ++ ex3).length - (W ([] ++ ex1 ++ ex2 ++ ex3) x).length = 0 := by rw [W_length, hx]; omega
    rw [e0, List.getD_cons_zero]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
    rw [vR x hx, vK x hx]
  have vY : ∀ x : List Bool, x.length = n + m →
      (W (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)] ++ [(⟨GateOp.or, [wa, wb]⟩ : Gate)]) x).getD (n + m + (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)]).length) false
        = decide (∃ i ∈ Y.image pinIdx, x.getD i false = true) := by
    intro x hx
    rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length, hx])]
    have e0 : n + m + (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)]).length - (W (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)]) x).length = 0 := by
      rw [W_length, hx]; omega
    rw [e0, List.getD_cons_zero]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
    rw [W_stable ([] ++ ex1 ++ ex2 ++ ex3) [(⟨GateOp.and, [wR, wK]⟩ : Gate)] x wa (by rw [hx]; exact hwa), W_stable ([] ++ ex1 ++ ex2 ++ ex3) [(⟨GateOp.and, [wR, wK]⟩ : Gate)] x wb (by rw [hx]; exact hwb),
      va x hx, vb x hx]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_inter.mp hz).2, h⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hz).1, h⟩
    · rintro ⟨i, hi, h⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
      by_cases hzX : z ∈ X
      · exact Or.inl ⟨_, Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hzX, hz⟩), h⟩
      · exact Or.inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hz, hzX⟩), h⟩
  have hlen5 : (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)] ++ [(⟨GateOp.or, [wa, wb]⟩ : Gate)]).length = ex1.length + ex2.length + ex3.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hlen3 : ([] ++ ex1 ++ ex2 ++ ex3).length = ex1.length + ex2.length + ex3.length := by
    simp only [List.length_append, List.length_nil]; omega
  have hext5 : ∀ F : Finset ℕ, Has (n + m) ([] ++ ex1 ++ ex2 ++ ex3) F → Has (n + m) (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)] ++ [(⟨GateOp.or, [wa, wb]⟩ : Gate)]) F :=
    fun F h => Has_ext _ _ _ _ (Has_ext _ _ _ _ h)
  refine ⟨([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)] ++ [(⟨GateOp.or, [wa, wb]⟩ : Gate)], ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at hg
    rcases hg with (((h | h) | h) | h) | h
    · exact m1 g h
    · exact m2 g h
    · exact m3 g h
    · subst h; simp
    · subst h; simp
  · rw [hlen5]
    have c1 : (S.image Sum.inl : Finset (Fin n ⊕ Fin m)).card = S.card := Finset.card_image_of_injective _ Sum.inl_injective
    have c2 : (T.image Sum.inr : Finset (Fin n ⊕ Fin m)).card = T.card := Finset.card_image_of_injective _ Sum.inr_injective
    have c3 : (S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m)).card = S.card + T.card := by
      rw [Finset.card_union_of_disjoint, c1, c2]
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, e⟩ := Finset.mem_image.mp h2
      cases e
    have c4 : ((S.image Sum.inl ∪ T.image Sum.inr : Finset (Fin n ⊕ Fin m))ᶜ).card = n + m - (S.card + T.card) := by
      rw [Finset.card_compl, c3]; simp
    have b1 : S.card ≤ n := by have := Finset.card_le_univ S; simpa using this
    have b2 : T.card ≤ m := by have := Finset.card_le_univ T; simpa using this
    omega
  · refine ⟨n + m + ([] ++ ex1 ++ ex2 ++ ex3).length, by rw [hlen5, hlen3]; omega, ?_⟩
    intro u v
    rw [W_stable (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)]) [(⟨GateOp.or, [wa, wb]⟩ : Gate)] _ _ (by
      rw [oneEach_len]; simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      vA _ (oneEach_len u v), stripe_val, stripe_val]
    simp [stripeT, rectT]
  · obtain ⟨w, hw, hv⟩ := hext5 _ ⟨wU, hwU, vU⟩
    refine ⟨w, hw, ?_⟩
    intro u v
    rw [hv _ (oneEach_len u v), stripe_val]
    by_cases hu : u ∈ S <;> by_cases hv' : v ∈ T <;> simp [stripeT, rectT, hu, hv']
  · intro F hF
    by_cases hFY : F = Y
    · refine ⟨n + m + (([] ++ ex1 ++ ex2 ++ ex3) ++ [(⟨GateOp.and, [wR, wK]⟩ : Gate)]).length, by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
      intro u v
      rw [vY _ (oneEach_len u v), stripe_val, hFY]
    · obtain ⟨w, hw, hv⟩ := hext5 _ (hall3 F (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hFY, hF⟩))))
      refine ⟨w, hw, ?_⟩
      intro u v
      rw [hv _ (oneEach_len u v), stripe_val]

end PEqualNP.Outside.L_meta_60929

theorem PEqualNP.Outside.L_meta_60929 :
∀ (n m s : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m))
    (L : Finset (Finset (Fin n ⊕ Fin m))),
  S.Nonempty → Sᶜ.Nonempty → T.Nonempty → Tᶜ.Nonempty →
  let R : Finset (Fin n ⊕ Fin m) := S.image Sum.inl
  let K : Finset (Fin n ⊕ Fin m) := T.image Sum.inr
  let U := (R ∪ K)ᶜ
  let cross := fun (F G : Finset (Fin n ⊕ Fin m)) =>
    ¬ Disjoint F G ∧ ¬ F ⊆ G ∧ ¬ G ⊆ F
  let A := fun (i : Fin n) (j : Fin m) => decide (i ∈ S ∧ j ∈ T)
  let stripe := fun (F : Finset (Fin n ⊕ Fin m)) (i : Fin n) (j : Fin m) =>
    decide (Sum.inl i ∈ F ∨ Sum.inr j ∈ F)
  (∀ F ∈ L, F.Nonempty ∧ (F ⊆ R ∨ F ⊆ K ∨ F ⊆ U)) →
  (∃ X ∈ L, ∃ Y ∈ L, cross X Y ∧
    ∀ F ∈ L, ∀ G ∈ L, cross F G → (F = X ∧ G = Y) ∨ (F = Y ∧ G = X)) →
  ((∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (neg : ℕ)
      (out : Finset (Fin n ⊕ Fin m) → ℕ),
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
    C.output < n + m + C.size ∧ neg < n + m + C.size ∧
    PEqualNP.Represents.Represents A C ∧
    PEqualNP.Represents.Represents (fun i j => !(A i j)) ⟨C.gates, neg⟩ ∧
    ∀ F ∈ L, out F < n + m + C.size ∧
      PEqualNP.Represents.Represents (stripe F) ⟨C.gates, out F⟩) ↔ n + m - 1 ≤ s) := by
  intro n m s S T L hS hSc hT hTc R K U cross A stripe hL hex
  obtain ⟨X, hXL, Y, hYL, hcr, huniq⟩ := hex
  constructor
  · rintro ⟨C, neg, out, hM, hsz, _, _, hA, hN, hout⟩
    have hmono : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      have := hM g hg
      exact ⟨by simpa using this.1, this.2⟩
    have := PEqualNP.Outside.L_meta_60929.lb S T hS hSc hT hTc X Y (hL X hXL).2 (hL Y hYL).2 hcr
      C.gates hmono ![C.output, neg, out X, out Y]
      (by
        intro h u v
        fin_cases h
        · exact hA u v
        · exact hN u v
        · exact (hout X hXL).2 u v
        · exact (hout Y hYL).2 u v)
    have hsz' : C.gates.length ≤ s := hsz
    omega
  · intro hle
    obtain ⟨gs, hm, hlen, ⟨o, ho, vo⟩, ⟨ng, hng, vn⟩, hF⟩ :=
      PEqualNP.Outside.L_meta_60929.ub S T hS hSc hT hTc L hL X Y hXL hYL hcr.1 hcr.2.1 hcr.2.2 huniq
    classical
    refine ⟨⟨gs, o⟩, ng, fun F => if h : F ∈ L then Classical.choose (hF F h) else 0, ?_, ?_, ho, hng, vo, vn, ?_⟩
    · intro g hg
      have := hm g hg
      exact ⟨by simpa using this.1, this.2⟩
    · show gs.length ≤ s
      omega
    · intro F hFL
      simp only [hFL, ↓reduceDIte]
      exact Classical.choose_spec (hF F hFL)
