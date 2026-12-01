import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97467__k7

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def insertBit {α : Type} {n : ℕ} (i : Fin (n + 1)) (c : α) (x : Fin n → α) : Fin (n + 1) → α :=
  fun k =>
    if h : k.val < i.val then x ⟨k.val, by have := i.isLt; omega⟩
    else if h2 : k.val = i.val then c
    else x ⟨k.val - 1, by have := k.isLt; omega⟩

theorem insertBit_ne {α : Type} {n : ℕ} (i : Fin (n + 1)) (c d : α) (x : Fin n → α)
    (k : Fin (n + 1)) (hk : k.val ≠ i.val) : insertBit i c x k = insertBit i d x k := by
  unfold insertBit
  split_ifs <;> first | rfl | omega

theorem rgetD_snoc {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  by_cases h1 : k < l.length
  · rw [if_pos h1, List.getD_append _ _ _ _ h1]
  · rw [if_neg h1, List.getD_append_right _ _ _ _ (by omega)]
    by_cases h2 : k = l.length
    · subst h2
      simp
    · rw [if_neg h2]
      obtain ⟨j, hj⟩ : ∃ j, k - l.length = j + 1 := ⟨k - l.length - 1, by omega⟩
      rw [hj]
      simp

theorem rgetD_pre {α : Type} (l e : List α) (d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ e).getD k d = l.getD k d := List.getD_append _ _ _ _ hk

theorem rgetD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (k : ℕ) (hk : k < n) (d : α) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem rgetD_out {α : Type} (l : List α) (d : α) (k : ℕ) (hk : l.length ≤ k) :
    l.getD k d = d := List.getD_eq_default _ _ hk

def gval (w : List Bool) (g : Gate) : Bool := g.op.eval (g.inputs.map fun j => w.getD j false)

def wl (gs : List Gate) (x : List Bool) : List Bool := gs.foldl (fun w g => w ++ [gval w g]) x

theorem wl_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wl (gs ++ [g]) x = wl gs x ++ [gval (wl gs x) g] := by
  unfold wl
  rw [List.foldl_append]
  rfl

theorem wl_length (gs : List Gate) (x : List Bool) : (wl gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [wl_snoc, List.length_append, ih]
    simp only [List.length_singleton, List.length_append]
    omega

theorem wires_wl (C : Circuit) (x : List Bool) : C.wires x = wl C.gates x := rfl

def okFan (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

theorem fan_iff (C : Circuit) : FanInTwo C ↔ ∀ g ∈ C.gates, okFan g := by
  unfold FanInTwo okFan
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

def reads (k : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ g.inputs.head? = some k) ∨ (g.op ≠ GateOp.not ∧ k ∈ g.inputs)

def rdV (w : List Bool) : Bool ⊕ ℕ → Bool
  | Sum.inl b => b
  | Sum.inr k => w.getD k false

def rights : List (Bool ⊕ ℕ) → List ℕ
  | [] => []
  | Sum.inl _ :: vs => rights vs
  | Sum.inr a :: vs => a :: rights vs

theorem rights_length (vs : List (Bool ⊕ ℕ)) : (rights vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [rights]
  | cons v vs ih =>
    cases v with
    | inl b => simp [rights]; omega
    | inr a => simp [rights]; omega

theorem rights_lt (vs : List (Bool ⊕ ℕ)) (b : Bool) (h : Sum.inl b ∈ vs) :
    (rights vs).length < vs.length := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    have := rights_length vs
    rcases List.mem_cons.1 h with h' | h'
    · subst h'
      simp [rights]
      omega
    · cases v with
      | inl b => simp [rights]; omega
      | inr a => simp [rights]; have := ih h'; omega

theorem mem_rights (vs : List (Bool ⊕ ℕ)) (a : ℕ) (h : a ∈ rights vs) : Sum.inr a ∈ vs := by
  induction vs with
  | nil => simp [rights] at h
  | cons v vs ih =>
    cases v with
    | inl b => simp only [rights] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr c =>
      simp only [rights, List.mem_cons] at h
      rcases h with h | h
      · subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem all_rights (w : List Bool) (vs : List (Bool ⊕ ℕ)) (h : Sum.inl false ∉ vs) :
    (vs.map (rdV w)).all id = ((rights vs).map fun j => w.getD j false).all id := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h' : Sum.inl false ∉ vs := fun hm => h (List.mem_cons_of_mem _ hm)
    cases v with
    | inl b =>
      cases b
      · exact absurd List.mem_cons_self h
      · simp [rights, rdV, ih h']
    | inr a => simp [rights, rdV, ih h']

theorem any_rights (w : List Bool) (vs : List (Bool ⊕ ℕ)) (h : Sum.inl true ∉ vs) :
    (vs.map (rdV w)).any id = ((rights vs).map fun j => w.getD j false).any id := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h' : Sum.inl true ∉ vs := fun hm => h (List.mem_cons_of_mem _ hm)
    cases v with
    | inl b =>
      cases b
      · simp [rights, rdV, ih h']
      · exact absurd List.mem_cons_self h
    | inr a => simp [rights, rdV, ih h']

def collapse (d : Bool) (op : GateOp) : List ℕ → (Bool ⊕ ℕ) ⊕ Gate
  | [] => Sum.inl (Sum.inl d)
  | [a] => Sum.inl (Sum.inr a)
  | a :: b :: r => Sum.inr ⟨op, a :: b :: r⟩

def redAnd (vs : List (Bool ⊕ ℕ)) : (Bool ⊕ ℕ) ⊕ Gate :=
  if Sum.inl false ∈ vs then Sum.inl (Sum.inl false) else collapse true GateOp.and (rights vs)

def redOr (vs : List (Bool ⊕ ℕ)) : (Bool ⊕ ℕ) ⊕ Gate :=
  if Sum.inl true ∈ vs then Sum.inl (Sum.inl true) else collapse false GateOp.or (rights vs)

def redNot : List (Bool ⊕ ℕ) → (Bool ⊕ ℕ) ⊕ Gate
  | [] => Sum.inl (Sum.inl true)
  | Sum.inl b :: _ => Sum.inl (Sum.inl (!b))
  | Sum.inr a :: _ => Sum.inr ⟨GateOp.not, [a]⟩

def redG (op : GateOp) (vs : List (Bool ⊕ ℕ)) : (Bool ⊕ ℕ) ⊕ Gate :=
  match op with
  | GateOp.and => redAnd vs
  | GateOp.or => redOr vs
  | GateOp.not => redNot vs
  | op => Sum.inr ⟨op, rights vs⟩

def outVal (w : List Bool) : (Bool ⊕ ℕ) ⊕ Gate → Bool
  | Sum.inl v => rdV w v
  | Sum.inr h => gval w h

theorem collapse_and (w : List Bool) (ws : List ℕ) :
    outVal w (collapse true GateOp.and ws) = (ws.map fun j => w.getD j false).all id := by
  rcases ws with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [collapse, outVal, rdV, gval, GateOp.eval]

theorem collapse_or (w : List Bool) (ws : List ℕ) :
    outVal w (collapse false GateOp.or ws) = (ws.map fun j => w.getD j false).any id := by
  rcases ws with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [collapse, outVal, rdV, gval, GateOp.eval]

theorem collapse_gate (d : Bool) (op : GateOp) (ws : List ℕ) (h : Gate)
    (hr : collapse d op ws = Sum.inr h) : h.op = op ∧ h.inputs = ws := by
  rcases ws with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [collapse] at hr
  subst hr
  exact ⟨rfl, rfl⟩

theorem collapse_copy (d : Bool) (op : GateOp) (ws : List ℕ) (a : ℕ)
    (hr : collapse d op ws = Sum.inl (Sum.inr a)) : a ∈ ws := by
  rcases ws with _ | ⟨c, _ | ⟨b, r⟩⟩ <;> simp [collapse] at hr
  simp [hr]

theorem collapse_short (d : Bool) (op : GateOp) (ws : List ℕ) (hl : ws.length ≤ 1) :
    ∃ v, collapse d op ws = Sum.inl v := by
  rcases ws with _ | ⟨c, _ | ⟨b, r⟩⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · simp at hl

theorem redG_sound (w : List Bool) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (vs : List (Bool ⊕ ℕ)) :
    outVal w (redG op vs) = op.eval (vs.map (rdV w)) := by
  rcases hop with rfl | rfl | rfl
  · simp only [redG, redAnd]
    by_cases h : Sum.inl false ∈ vs
    · rw [if_pos h]
      simp only [outVal, rdV, GateOp.eval]
      symm
      rw [List.all_eq_false]
      exact ⟨false, List.mem_map.2 ⟨_, h, rfl⟩, by simp⟩
    · rw [if_neg h, GateOp.eval, all_rights w vs h, collapse_and]
  · simp only [redG, redOr]
    by_cases h : Sum.inl true ∈ vs
    · rw [if_pos h]
      simp only [outVal, rdV, GateOp.eval]
      symm
      rw [List.any_eq_true]
      exact ⟨true, List.mem_map.2 ⟨_, h, rfl⟩, by simp⟩
    · rw [if_neg h, GateOp.eval, any_rights w vs h, collapse_or]
  · simp only [redG]
    rcases vs with _ | ⟨v, vs⟩
    · simp [redNot, outVal, rdV, GateOp.eval]
    · cases v <;> simp [redNot, outVal, rdV, gval, GateOp.eval]

theorem redG_fan (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (vs : List (Bool ⊕ ℕ)) (hl : vs.length ≤ 2) (h : Gate) (hr : redG op vs = Sum.inr h) :
    okFan h := by
  have hrl := rights_length vs
  rcases hop with rfl | rfl | rfl
  · simp only [redG, redAnd] at hr
    split_ifs at hr
    obtain ⟨h1, h2⟩ := collapse_gate _ _ _ _ hr
    exact ⟨Or.inl h1, by rw [h2]; omega⟩
  · simp only [redG, redOr] at hr
    split_ifs at hr
    obtain ⟨h1, h2⟩ := collapse_gate _ _ _ _ hr
    exact ⟨Or.inr (Or.inl h1), by rw [h2]; omega⟩
  · simp only [redG] at hr
    rcases vs with _ | ⟨v, vs⟩
    · simp [redNot] at hr
    · cases v <;> simp [redNot] at hr
      subst hr
      exact ⟨Or.inr (Or.inr rfl), by simp⟩

theorem redG_copy (op : GateOp) (vs : List (Bool ⊕ ℕ)) (a : ℕ)
    (hr : redG op vs = Sum.inl (Sum.inr a)) : Sum.inr a ∈ vs := by
  cases op with
  | and =>
    simp only [redG, redAnd] at hr
    split_ifs at hr
    · simp at hr
    · exact mem_rights vs _ (collapse_copy _ _ _ _ hr)
  | or =>
    simp only [redG, redOr] at hr
    split_ifs at hr
    · simp at hr
    · exact mem_rights vs _ (collapse_copy _ _ _ _ hr)
  | not =>
    simp only [redG] at hr
    rcases vs with _ | ⟨v, vs⟩
    · simp [redNot] at hr
    · cases v <;> simp [redNot] at hr
  | mod m => simp [redG] at hr
  | maj => simp [redG] at hr

theorem redG_elim (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (vs : List (Bool ⊕ ℕ)) (hl : vs.length ≤ 2) (b : Bool)
    (hb : (op = GateOp.not ∧ vs.head? = some (Sum.inl b)) ∨ (op ≠ GateOp.not ∧ Sum.inl b ∈ vs)) :
    ∃ v, redG op vs = Sum.inl v := by
  rcases hop with rfl | rfl | rfl
  · have hm : Sum.inl b ∈ vs := by simpa using hb
    have hlt := rights_lt vs b hm
    simp only [redG, redAnd]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact collapse_short _ _ _ (by omega)
  · have hm : Sum.inl b ∈ vs := by simpa using hb
    have hlt := rights_lt vs b hm
    simp only [redG, redOr]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact collapse_short _ _ _ (by omega)
  · have hh : vs.head? = some (Sum.inl b) := by simpa using hb
    simp only [redG]
    rcases vs with _ | ⟨v, vs⟩
    · simp at hh
    · simp at hh
      subst hh
      exact ⟨_, rfl⟩

def ctrl (g : Gate) : Bool :=
  match g.op with
  | GateOp.or => true
  | _ => false

theorem redG_ctrl (g : Gate) (hop : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (vs : List (Bool ⊕ ℕ))
    (hb : (g.op = GateOp.not ∧ vs.head? = some (Sum.inl (ctrl g))) ∨
      (g.op ≠ GateOp.not ∧ Sum.inl (ctrl g) ∈ vs)) :
    ∃ b, redG g.op vs = Sum.inl (Sum.inl b) := by
  unfold ctrl at hb
  rcases hop with h | h | h <;> rw [h] at hb ⊢
  · have hm : Sum.inl false ∈ vs := by simpa using hb
    simp only [redG, redAnd]
    rw [if_pos hm]
    exact ⟨_, rfl⟩
  · have hm : Sum.inl true ∈ vs := by simpa using hb
    simp only [redG, redOr]
    rw [if_pos hm]
    exact ⟨_, rfl⟩
  · have hh : vs.head? = some (Sum.inl false) := by simpa using hb
    simp only [redG]
    rcases vs with _ | ⟨v, vs⟩
    · simp at hh
    · simp at hh
      subst hh
      exact ⟨_, rfl⟩

def vsOf (m : List (Bool ⊕ ℕ)) (g : Gate) : List (Bool ⊕ ℕ) :=
  g.inputs.map fun j => m.getD j (Sum.inl false)

theorem reads_sees (g : Gate) (m : List (Bool ⊕ ℕ)) (k : ℕ) (b : Bool)
    (hk : m.getD k (Sum.inl false) = Sum.inl b) (hr : reads k g) :
    (g.op = GateOp.not ∧ (vsOf m g).head? = some (Sum.inl b)) ∨
      (g.op ≠ GateOp.not ∧ Sum.inl b ∈ vsOf m g) := by
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1, ?_⟩
    rw [vsOf, List.head?_map, h2]
    exact congrArg some hk
  · right
    exact ⟨h1, List.mem_map.2 ⟨k, h2, hk⟩⟩

def sstep (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) : List Gate × List (Bool ⊕ ℕ) :=
  match redG g.op (vsOf acc.2 g) with
  | Sum.inl v => (acc.1, acc.2 ++ [v])
  | Sum.inr h => (acc.1 ++ [h], acc.2 ++ [Sum.inr (n + acc.1.length)])

theorem sstep_pre (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) :
    ∃ v, (sstep n acc g).2 = acc.2 ++ [v] := by
  unfold sstep
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem sstep_len1 (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) :
    (sstep n acc g).1.length ≤ acc.1.length + 1 := by
  unfold sstep
  split <;> simp

theorem sstep_elim (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) (v : Bool ⊕ ℕ)
    (hv : redG g.op (vsOf acc.2 g) = Sum.inl v) : sstep n acc g = (acc.1, acc.2 ++ [v]) := by
  unfold sstep
  rw [hv]

theorem fold_pre (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ)) :
    ∃ e, (gs.foldl (sstep n) acc).2 = acc.2 ++ e ∧ e.length = gs.length := by
  induction gs generalizing acc with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    obtain ⟨v, hv⟩ := sstep_pre n acc g
    obtain ⟨e, he, hl⟩ := ih (sstep n acc g)
    refine ⟨v :: e, ?_, by simp [hl]⟩
    rw [List.foldl_cons, he, hv]
    simp

theorem fold_len1 (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ)) :
    (gs.foldl (sstep n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons]
    have := ih (sstep n acc g)
    have := sstep_len1 n acc g
    simp
    omega

theorem fold_getD (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ)) (k : ℕ)
    (hk : k < acc.2.length) :
    (gs.foldl (sstep n) acc).2.getD k (Sum.inl false) = acc.2.getD k (Sum.inl false) := by
  obtain ⟨e, he, -⟩ := fold_pre n gs acc
  rw [he]
  exact rgetD_pre _ _ _ _ hk

theorem fold_len2 (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ)) :
    (gs.foldl (sstep n) acc).2.length = acc.2.length + gs.length := by
  obtain ⟨e, he, hl⟩ := fold_pre n gs acc
  rw [he, List.length_append, hl]

theorem fold_fan (n : ℕ) (gs : List Gate) (acc : List Gate × List (Bool ⊕ ℕ))
    (hacc : ∀ h ∈ acc.1, okFan h) (hgs : ∀ g ∈ gs, okFan g) :
    ∀ h ∈ (gs.foldl (sstep n) acc).1, okFan h := by
  induction gs generalizing acc with
  | nil => exact hacc
  | cons g gs ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    have hg := hgs g List.mem_cons_self
    unfold sstep
    split
    · exact hacc
    · rename_i h hr
      intro h' hh'
      rcases List.mem_append.1 hh' with hh' | hh'
      · exact hacc h' hh'
      · simp at hh'
        subst hh'
        exact redG_fan g.op hg.1 _ (by simpa [vsOf] using hg.2) _ hr

def m0 {n : ℕ} (i : Fin (n + 1)) (c : Bool) : List (Bool ⊕ ℕ) :=
  List.ofFn (insertBit i (Sum.inl c) (fun k : Fin n => Sum.inr k.val))

theorem m0_length {n : ℕ} (i : Fin (n + 1)) (c : Bool) : (m0 i c).length = n + 1 := by
  simp [m0]

theorem m0_at {n : ℕ} (i : Fin (n + 1)) (c : Bool) :
    (m0 i c).getD i.val (Sum.inl false) = Sum.inl c := by
  rw [m0, rgetD_ofFn _ _ i.isLt]
  simp [insertBit]

def simR (n : ℕ) (i : Fin (n + 1)) (c : Bool) (gs : List Gate) : List Gate × List (Bool ⊕ ℕ) :=
  gs.foldl (sstep n) ([], m0 i c)

theorem simR_snoc (n : ℕ) (i : Fin (n + 1)) (c : Bool) (gs : List Gate) (g : Gate) :
    simR n i c (gs ++ [g]) = sstep n (simR n i c gs) g := by
  unfold simR
  rw [List.foldl_append]
  rfl

theorem simR_at (n : ℕ) (i : Fin (n + 1)) (c : Bool) (gs : List Gate) :
    (simR n i c gs).2.getD i.val (Sum.inl false) = Sum.inl c := by
  unfold simR
  rw [fold_getD n gs _ _ (by have := i.isLt; simp [m0_length]; omega)]
  exact m0_at i c

theorem simR_inv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) (gs : List Gate)
    (hgs : ∀ g ∈ gs, okFan g) :
    (simR n i c gs).2.length = (wl gs (List.ofFn (insertBit i c x))).length ∧
    (∀ k, (wl gs (List.ofFn (insertBit i c x))).getD k false =
      rdV (wl (simR n i c gs).1 (List.ofFn x)) ((simR n i c gs).2.getD k (Sum.inl false))) ∧
    (∀ k a, (simR n i c gs).2.getD k (Sum.inl false) = Sum.inr a →
      a < (wl (simR n i c gs).1 (List.ofFn x)).length) := by
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [simR, m0_length, wl], ?_, ?_⟩
    · intro k
      simp only [simR, List.foldl_nil, wl]
      by_cases hk : k < n + 1
      · rw [rgetD_ofFn _ _ hk, m0, rgetD_ofFn _ _ hk]
        have hi := i.isLt
        unfold insertBit
        dsimp only
        split_ifs with h1 h2
        · simp only [rdV]
          rw [rgetD_ofFn _ _ (by omega)]
        · rfl
        · simp only [rdV]
          rw [rgetD_ofFn _ _ (by omega)]
      · rw [rgetD_out _ _ _ (by simp; omega), m0, rgetD_out _ _ _ (by simp; omega)]
        rfl
    · intro k a h
      simp only [simR, List.foldl_nil, wl] at h ⊢
      rw [List.length_ofFn]
      by_cases hk : k < n + 1
      · rw [m0, rgetD_ofFn _ _ hk] at h
        have hi := i.isLt
        unfold insertBit at h
        dsimp only at h
        split_ifs at h with h1 h2
        · cases h
          omega
        · cases h
          omega
      · rw [m0, rgetD_out _ _ _ (by simp; omega)] at h
        simp at h
  | append_singleton gs g ih =>
    have hg := hgs g (List.mem_append_right _ (List.mem_singleton_self g))
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun g' hg' => hgs g' (List.mem_append_left _ hg'))
    rw [simR_snoc, wl_snoc]
    have hval : gval (wl gs (List.ofFn (insertBit i c x))) g =
        g.op.eval ((vsOf (simR n i c gs).2 g).map (rdV (wl (simR n i c gs).1 (List.ofFn x)))) := by
      unfold gval vsOf
      rw [List.map_map]
      congr 1
      exact List.map_congr_left (fun j _ => ih2 j)
    have hsound := redG_sound (wl (simR n i c gs).1 (List.ofFn x)) g.op hg.1
      (vsOf (simR n i c gs).2 g)
    unfold sstep
    split
    · rename_i v hv
      rw [hv] at hsound
      simp only [outVal] at hsound
      refine ⟨by simp [ih1], ?_, ?_⟩
      · intro k
        rw [rgetD_snoc, rgetD_snoc, ← ih1]
        split_ifs with h1 h2
        · exact ih2 k
        · rw [hval, hsound]
        · rfl
      · intro k a h
        rw [rgetD_snoc] at h
        split_ifs at h with h1 h2
        · exact ih3 k a h
        · subst h
          obtain ⟨j, -, hj⟩ := List.mem_map.1 (redG_copy _ _ _ hv)
          exact ih3 j a hj
    · rename_i h hv
      rw [hv] at hsound
      simp only [outVal] at hsound
      have hlen : (wl (simR n i c gs).1 (List.ofFn x)).length = n + (simR n i c gs).1.length := by
        rw [wl_length]; simp
      have hlift : ∀ k, rdV (wl ((simR n i c gs).1 ++ [h]) (List.ofFn x))
          ((simR n i c gs).2.getD k (Sum.inl false)) =
          rdV (wl (simR n i c gs).1 (List.ofFn x)) ((simR n i c gs).2.getD k (Sum.inl false)) := by
        intro k
        rcases hm : (simR n i c gs).2.getD k (Sum.inl false) with b | a
        · rfl
        · simp only [rdV]
          rw [wl_snoc]
          exact rgetD_pre _ _ _ _ (ih3 k a hm)
      refine ⟨by simp [ih1], ?_, ?_⟩
      · intro k
        rw [rgetD_snoc, rgetD_snoc, ← ih1]
        split_ifs with h1 h2
        · rw [ih2 k, hlift k]
        · simp only [rdV]
          rw [wl_snoc, ← hlen, rgetD_snoc]
          simp only [lt_irrefl, if_false, if_true]
          rw [hval, hsound]
        · rfl
      · intro k a hk
        rw [wl_snoc, List.length_append, List.length_singleton]
        rw [rgetD_snoc] at hk
        split_ifs at hk with h1 h2
        · have := ih3 k a hk; omega
        · simp at hk; omega

theorem simR_out {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (c : Bool)
    (C : Circuit) (hok : ∀ g ∈ C.gates, okFan g)
    (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) (x : Fin n → Bool) :
    f (insertBit i c x) = rdV (wl (simR n i c C.gates).1 (List.ofFn x))
      ((simR n i c C.gates).2.getD C.output (Sum.inl false)) := by
  rw [← hev, Circuit.eval, wires_wl]
  exact (simR_inv n i c x C.gates hok).2.1 C.output

theorem simR_bound {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1)) (c : Bool)
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2)) (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t')
    (C : Circuit) (hfan : FanInTwo C)
    (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) :
    lb ≤ (simR n i c C.gates).1.length ∧
      ∃ a, (simR n i c C.gates).2.getD C.output (Sum.inl false) = Sum.inr a := by
  have hok := (fan_iff C).1 hfan
  rcases hm : (simR n i c C.gates).2.getD C.output (Sum.inl false) with b | a
  · exfalso
    obtain ⟨x1, x2, hx⟩ := hnc
    apply hx
    rw [simR_out f i c C hok hev x1, simR_out f i c C hok hev x2, hm]
    rfl
  · refine ⟨?_, a, rfl⟩
    apply hsub
    refine ⟨⟨(simR n i c C.gates).1, a⟩, ?_, le_refl _, ?_⟩
    · rw [fan_iff]
      exact fold_fan n C.gates _ (by simp) hok
    · intro x
      show _ = f (insertBit i c x)
      rw [simR_out f i c C hok hev x, hm]
      rfl

theorem agree (S : ℕ → Prop) (X Y : List Bool) (hl : X.length = Y.length)
    (hxy : ∀ k, ¬ S k → X.getD k false = Y.getD k false) (gs : List Gate)
    (hfree : ∀ j (hj : j < gs.length), ¬ S (X.length + j) →
      ∀ k, S k → k < X.length + j → ¬ reads k gs[j]) :
    ∀ k, ¬ S k → (wl gs X).getD k false = (wl gs Y).getD k false := by
  induction gs using List.reverseRecOn with
  | nil => exact hxy
  | append_singleton gs g ih =>
    have ih' := ih (fun j hj hS k hk hlt => by
      have := hfree j (by simp; omega) hS k hk hlt
      rwa [List.getElem_append_left hj] at this)
    have hlast := hfree gs.length (by simp)
    simp only [List.getElem_concat_length] at hlast
    have hlx := wl_length gs X
    have hly := wl_length gs Y
    intro k hk
    rw [wl_snoc, wl_snoc, rgetD_snoc, rgetD_snoc, hlx, hly, ← hl]
    split_ifs with h1 h2
    · rw [← hlx, ← hly] at *
      exact ih' k hk
    · subst h2
      have hS := hlast hk
      have hin : ∀ k', ¬ reads k' g → (¬ S k' ∨ X.length + gs.length ≤ k') →
          (wl gs X).getD k' false = (wl gs Y).getD k' false := by
        intro k' _ hk'
        rcases hk' with hk' | hk'
        · exact ih' k' hk'
        · rw [rgetD_out _ _ _ (by omega), rgetD_out _ _ _ (by omega)]
      have hgood : ∀ k', reads k' g → (wl gs X).getD k' false = (wl gs Y).getD k' false := by
        intro k' hr
        by_cases hs : S k'
        · by_cases hlt : k' < X.length + gs.length
          · exact absurd hr (hS k' hs hlt)
          · rw [rgetD_out _ _ _ (by omega), rgetD_out _ _ _ (by omega)]
        · exact ih' k' hs
      unfold gval
      by_cases hnot : g.op = GateOp.not
      · rw [hnot]
        simp only [GateOp.eval]
        rcases hin2 : g.inputs with _ | ⟨k', r⟩
        · rfl
        · have hr : reads k' g := Or.inl ⟨hnot, by rw [hin2]; rfl⟩
          simp only [List.map_cons, List.headD_cons]
          rw [hgood k' hr]
      · congr 1
        apply List.map_congr_left
        intro k' hk'
        exact hgood k' (Or.inr ⟨hnot, hk'⟩)
    · rfl

theorem nodep {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (C : Circuit) (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x)
    (S : ℕ → Prop) (hSi : S i.val) (hout : ¬ S C.output)
    (hfree : ∀ j (hj : j < C.gates.length), ¬ S (n + 1 + j) →
      ∀ k, S k → k < n + 1 + j → ¬ reads k C.gates[j]) : False := by
  obtain ⟨x, hx⟩ := hdep
  apply hx
  rw [← hev, ← hev, Circuit.eval, Circuit.eval, wires_wl, wires_wl]
  refine agree S _ _ (by simp) ?_ C.gates (by simpa using hfree) C.output hout
  intro k hk
  by_cases hkn : k < n + 1
  · rw [rgetD_ofFn _ _ hkn, rgetD_ofFn _ _ hkn]
    apply insertBit_ne
    intro h
    apply hk
    simp only at h
    rw [h]
    exact hSi
  · rw [rgetD_out _ _ _ (by simp; omega), rgetD_out _ _ _ (by simp; omega)]

theorem get_mem_left (A B : List Gate) (g : Gate) (j : ℕ) (hj : j < (A ++ g :: B).length)
    (hlt : j < A.length) : (A ++ g :: B)[j] ∈ A := by
  rw [List.getElem_append_left hlt]
  exact List.getElem_mem hlt

theorem get_mem_right (A B : List Gate) (g : Gate) :
    ∀ (j : ℕ) (hj : j < (A ++ g :: B).length), A.length < j → (A ++ g :: B)[j] ∈ B := by
  induction A with
  | nil =>
    intro j hj hgt
    cases j with
    | zero => simp at hgt
    | succ j => simp
  | cons a A ih =>
    intro j hj hgt
    cases j with
    | zero => simp at hgt
    | succ j =>
      simp only [List.cons_append, List.getElem_cons_succ]
      exact ih j _ (by simp at hgt; omega)

theorem first_reads (k : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, reads k g) :
    ∃ A g B, gs = A ++ g :: B ∧ reads k g ∧ ∀ g' ∈ A, ¬ reads k g' := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    by_cases hg : reads k g
    · exact ⟨[], g, gs, rfl, hg, by simp⟩
    · obtain ⟨g', hg', hr⟩ := h
      rcases List.mem_cons.1 hg' with rfl | hm
      · exact absurd hr hg
      · obtain ⟨A, g2, B, hAB, hr2, hA⟩ := ih ⟨g', hm, hr⟩
        refine ⟨g :: A, g2, B, by rw [hAB]; rfl, hr2, ?_⟩
        intro g3 hg3
        rcases List.mem_cons.1 hg3 with rfl | hm3
        · exact hg
        · exact hA g3 hm3

theorem elim_at (n : ℕ) (acc : List Gate × List (Bool ⊕ ℕ)) (g : Gate) (hg : okFan g)
    (k : ℕ) (b : Bool) (hk : acc.2.getD k (Sum.inl false) = Sum.inl b) (hr : reads k g) :
    (sstep n acc g).1 = acc.1 := by
  obtain ⟨v, hv⟩ := redG_elim g.op hg.1 (vsOf acc.2 g) (by simpa [vsOf] using hg.2) b
    (reads_sees g acc.2 k b hk hr)
  rw [sstep_elim n acc g v hv]

theorem reads_exists {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (C : Circuit) (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x)
    (hout : C.output ≠ i.val) : ∃ g ∈ C.gates, reads i.val g := by
  by_contra hno
  refine nodep f i hdep C hev (fun k => k = i.val) rfl hout ?_
  intro j hj _ k hk _ hr
  exact hno ⟨_, List.getElem_mem hj, hk ▸ hr⟩

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hok := (fan_iff C).1 hfan
  obtain ⟨hlb, a, ha⟩ := simR_bound f i c hnc lb hsub C hfan hev
  have hout : C.output ≠ i.val := by
    intro h
    rw [h, simR_at] at ha
    simp at ha
  obtain ⟨g, hg, hr⟩ := reads_exists f i hdep C hev hout
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hg
  have hcnt : (simR n i c C.gates).1.length + 1 ≤ C.gates.length := by
    unfold simR
    rw [hAB, List.foldl_append, List.foldl_cons]
    have h1 := fold_len1 n A ([], m0 i c)
    have h2 := fold_len1 n B (sstep n (A.foldl (sstep n) ([], m0 i c)) g)
    have h3 := elim_at n (A.foldl (sstep n) ([], m0 i c)) g (hok g hg) i.val c
      (by rw [fold_getD n A _ _ (by have := i.isLt; simp [m0_length]; omega)]; exact m0_at i c) hr
    rw [h3] at h2
    simp at h1 h2 ⊢
    omega
  unfold Circuit.size at hsz
  omega

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hok := (fan_iff C).1 hfan
  unfold Circuit.size at hsz
  have hout0 : C.output ≠ i.val := by
    intro h
    obtain ⟨-, a, ha⟩ := simR_bound f i false hnc0 lb hsub0 C hfan hev
    rw [h, simR_at] at ha
    simp at ha
  obtain ⟨A, g1, B, hAB, hr1, hA⟩ := first_reads i.val C.gates (reads_exists f i hdep C hev hout0)
  have hg1 : okFan g1 := hok g1 (by rw [hAB]; simp)
  have hmA : ∀ c, (A.foldl (sstep n) ([], m0 i c)).2.getD i.val (Sum.inl false) = Sum.inl c := by
    intro c
    rw [fold_getD n A _ _ (by have := i.isLt; simp [m0_length]; omega)]
    exact m0_at i c
  by_cases hB : ∃ g ∈ B, reads i.val g
  · obtain ⟨hlb, -⟩ := simR_bound f i false hnc0 lb hsub0 C hfan hev
    obtain ⟨g2, hg2, hr2⟩ := hB
    obtain ⟨B1, B2, hB12⟩ := List.append_of_mem hg2
    have hg2' : okFan g2 := hok g2 (by rw [hAB, hB12]; simp)
    have hcnt : (simR n i false C.gates).1.length + 2 ≤ C.gates.length := by
      unfold simR
      rw [hAB, hB12, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
      have e1 := elim_at n (A.foldl (sstep n) ([], m0 i false)) g1 hg1 i.val false (hmA false) hr1
      have h1 := fold_len1 n A ([], m0 i false)
      have h2 := fold_len1 n B1 (sstep n (A.foldl (sstep n) ([], m0 i false)) g1)
      obtain ⟨v1, hv1⟩ := redG_elim g1.op hg1.1 _ (by simpa [vsOf] using hg1.2) false
        (reads_sees g1 _ i.val false (hmA false) hr1)
      have e2 := elim_at n (B1.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i false)) g1))
        g2 hg2' i.val false (by
          have hi := i.isLt
          have hlA := fold_len2 n A ([], m0 i false)
          rw [m0_length] at hlA
          rw [fold_getD, sstep_elim n _ g1 v1 hv1]
          · simp only
            rw [rgetD_pre _ _ _ _ (by omega)]
            exact hmA false
          · rw [sstep_elim n _ g1 v1 hv1]
            simp only [List.length_append, List.length_singleton]
            omega) hr2
      have h3 := fold_len1 n B2
        (sstep n (B1.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i false)) g1)) g2)
      rw [e2] at h3
      rw [e1] at h2
      simp at h1 h2 h3 ⊢
      omega
    omega
  · have key : ∀ c, (∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2)) →
        (∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') →
        c = ctrl g1 → lb + 2 ≤ t := by
      intro c hnc hsub hc
      obtain ⟨hlb, a, ha⟩ := simR_bound f i c hnc lb hsub C hfan hev
      have hsA := fold_len2 n A ([], m0 i c)
      rw [m0_length] at hsA
      obtain ⟨b, hb⟩ := redG_ctrl g1 hg1.1 (vsOf (A.foldl (sstep n) ([], m0 i c)).2 g1)
        (by rw [← hc]; exact reads_sees g1 _ i.val c (hmA c) hr1)
      have hs1 := sstep_elim n (A.foldl (sstep n) ([], m0 i c)) g1 _ hb
      have hw1 : ∀ D : List Gate,
          (D.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i c)) g1)).2.getD
            (n + 1 + A.length) (Sum.inl false) = Sum.inl b := by
        intro D
        rw [fold_getD, hs1]
        · simp only
          rw [rgetD_snoc, if_neg (by omega), if_pos hsA.symm]
        · rw [hs1]; simp only [List.length_append, List.length_singleton]; omega
      by_cases hB' : ∃ g ∈ B, reads (n + 1 + A.length) g
      · obtain ⟨g2, hg2, hr2⟩ := hB'
        obtain ⟨B1, B2, hB12⟩ := List.append_of_mem hg2
        have hg2' : okFan g2 := hok g2 (by rw [hAB, hB12]; simp)
        have hcnt : (simR n i c C.gates).1.length + 2 ≤ C.gates.length := by
          unfold simR
          rw [hAB, hB12, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
          have h1 := fold_len1 n A ([], m0 i c)
          have h2 := fold_len1 n B1 (sstep n (A.foldl (sstep n) ([], m0 i c)) g1)
          have e2 := elim_at n (B1.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i c)) g1))
            g2 hg2' _ b (hw1 B1) hr2
          have h3 := fold_len1 n B2
            (sstep n (B1.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i c)) g1)) g2)
          have e1 : (sstep n (A.foldl (sstep n) ([], m0 i c)) g1).1 =
              (A.foldl (sstep n) ([], m0 i c)).1 := by rw [hs1]
          rw [e2] at h3
          rw [e1] at h2
          simp at h1 h2 h3 ⊢
          omega
        omega
      · exfalso
        have hfin : (simR n i c C.gates).2 =
            (B.foldl (sstep n) (sstep n (A.foldl (sstep n) ([], m0 i c)) g1)).2 := by
          unfold simR
          rw [hAB, List.foldl_append, List.foldl_cons]
        have hoi : C.output ≠ i.val := by
          intro h
          rw [h, simR_at] at ha
          simp at ha
        have how : C.output ≠ n + 1 + A.length := by
          intro h
          rw [hfin, h, hw1 B] at ha
          simp at ha
        refine nodep f i hdep C hev (fun k => k = i.val ∨ k = n + 1 + A.length) (Or.inl rfl)
          (fun h => h.elim hoi how) ?_
        intro j hj hSj k hk hlt hr
        have hj' : j < (A ++ g1 :: B).length := by rw [← hAB]; exact hj
        have e : C.gates[j] = (A ++ g1 :: B)[j] := List.getElem_of_eq hAB hj
        rw [e] at hr
        rcases lt_trichotomy j A.length with hjl | hje | hjg
        · have hm := get_mem_left A B g1 j hj' hjl
          rcases hk with hk | hk
          · exact hA _ hm (hk ▸ hr)
          · omega
        · exact hSj (Or.inr (by rw [hje]))
        · have hm := get_mem_right A B g1 j hj' hjg
          rcases hk with hk | hk
          · exact hB ⟨_, hm, hk ▸ hr⟩
          · exact hB' ⟨_, hm, hk ▸ hr⟩
    cases hcg : ctrl g1
    · exact key false hnc0 hsub0 hcg.symm
    · exact key true hnc1 hsub1 hcg.symm

def f_m5s3_4291620864 (x : Fin 5 → Bool) : Bool := (4291620864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4291620864 : List ℕ := [0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0000000000000000000000000000000000000000089446210f87000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058800000000000000000000000000000000049000000000000000000000000000000000000000007d3f0000000000000000000000000000000000000000000000000000000000000000000000000009e0000138d200000000000000000000000000000004d800000000000c50000000000000000000000000000000000000000000000000000000000000000000000000000250000000000000000000000000150a7534640000808018200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c400000000000000000000000000000000000000000000000000000000000000066009280000000000000000000000000000000000000000000000000000000206000003401208f800000000000000000000000000000000000000000000000000000000000000000000000000000000164000000000000000000008b0000000000000204000006e3c00004763800000000000000000000000000000ac00000000000000000000190000000000000000000002880001240000000000000000000000000000000000009a80000000000000000000000000000000000000000002a0000000918000000000007c000000000000000000002149c0000004880000000011c000000000009080000fd0c17c74391c0dc6c00840000000000020e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b057abe00000000000000000000000000000000000000000012000b08012e0000000000000000000000000000000000000000000e6b73f9c87e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b8016c71382d400000000000000000000000000001530000000000000001520000000000000000640000000000000000000000000000000000009580000000000000000000000000000000006c8000000000000000000000000000000000952ee7e000000000000000000000058d42a04f9b8da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002340057a08000000000000000000000000000000000000ce0000000000000000000000000000000000014d260009a00000000000000000000000000000000000000000000150001dc00000000000008a000007b8b31164000000000000000000000000000000000000000000000d2000000000000000000000000000004cc0000000000000000000000a480000000000001188b8000000931866200000000000000029caa172a4529e110444e1307010120b,
0x100000000000000000000000000000000000000000000000338680000000000000000000000000000000000000000000000040000000000418015c0e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078000000001050052d6800000000000000000000000000000005540000000000000002eaa800000000000000000063000000000000000000000000000000000000004b000000000000000000000000000000000000000db000000000000000000000000000002cc00005cae0000000000000000000000000000002b73800000000001f800000000032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023600002c00000000010e000000000000000000000000000000000000000000000000024cd0000000000000000000000000000000000000000000000000000000600000000001500000000000000000000000000000000000000000000000000000000000003b00000000000000000044c000000000000000000ac00001880000003591e00000000000000000000000000000000000000000000000004e00000000000000000018cd3000000000000000000000000000000000000004d0000000000000000000000000000000000000014a0000000790000000001d8000000ac8000129003540000000000000000000000000000015741e00000001e948000030c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000950000000000000000000000000000000000000000000000000000000000000001280000007c00000007680000000000000000000000000000000000000000000000000100000000f378800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400001ee00003bdd80000000000000000000000002ac0000000000000000000065000000000000000000000ca000000000f200000000000000000000000000000001060000000000000000000000000000000000000000001b40000000000078000000099000000000000000000000a000000000000003b800000000000000000000000000058000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d8029e00004f00000000000000000000000000000000000000000665740086428019a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065d310800004e800000000000000000000000000000000000000009c800012d000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504000000000000000000000000000000000000000000000000000000000000002b4d000000000000000000000000000000000000000000000000000000000000015b6780000000000000000000000000000000000000000000000000000000000005f8000000000000000000000000a280000000050c0000005080144000000000800bc00000000000000000000000042e190d8528c00000000001157c80000000000000000000144fa7da7134994c0000000000000000000000000000000000000000000000000000000000000001288a462392092be004ba8ebd46b5112880051a7d489ed000000000000000572b558ab3e1acd491330014a52001d0eaf57a3d804000038c6a9d1300c000071084240800001ca0c0782800007300400550000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000005800000000000000000000000000000000000000050000000000000000000000000000000000000000000002c00000000000114000000000e10380000e0000000000000000000a880000000030000000000040000037c0000000000000408000000000000000000005000003787a0000000001700001ba5b00001b80674ba9d66f00000000000001840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250000000000ae000000000000000000000000000000000000000000000000010cbc400000000000000000000000000000000000000000000007f800004100000001a0a00000000000000000000000000000000000000000000000000000000000000000000000000000002d000000000000000000231fc0000344000000078380000000000000000000000000000000002ae000000000000000000c900000000000000d85d6380000000000000000000000000000000006c0026e0000000000000000000000000000000001364bb1000000000000000029cc000000000000002208e5e0000000000000000b80000000001f720005a19000000109000000000820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c00,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4291620864 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4291620864

def c_Sw_m5s3_4291620864 : List ℕ := [0x101a60e01360201b0aa0030b101e56704c55b0b15eb05e15200d3f30770ad0221570261550602ad00b15d00e9330012040254be0044b200649f01649b0050af0027f00009db0db0005ef5462a215a1580050351286971273f61262aa0102a50a45471252a907c2a70b06b605f6c20af00400a00302942203041600c61a05660e0130aa0030b101e5eb05e0090143f30770ad0225730ae56704b54302d2ad00b0070099330012040254ca02f4be00449f01649b0050af0027f00009db0db0005ef2a21570260262070982030392010381ff0371fd0361fb0355ea01e0b007949b0052090257f00009db0db0002040251242020262011231ff1221fd1211fb12061505d5fb05c5f304a5ef0225ed05b0ac0030ab0792070a13560974c50154ab01f4a302749f01649d05a2090250af0027f00009db0db0002040b007911f2000261ff11e20311d1fd11c1fb11b60e01360201b4be0044b20062090257f00009db0db0002062040ab0790596070580aa00340f0dc0b102e00800a00503a3f90a65480de15b0a71590770030791570dd6930a50ad0182ad00b15d00e0070095ea0179330014b605749b0050af0027f00009db0db0003f32a220507711a57211942203061a0560aa0030b102e0080ad2aa0100ad0182a90ac2a70ab2a50aa2a307b2ad00b5ea0179330014ca02f49b0050af0027f00009db0db0006923f320515b0a701b60301a0aa00340b0550b102e00800a0050770ad0180070095ea01793300100307955a07a5430a94b200649b0050af0027f00009db0db0006923f320515907700d1550a815302854207700400a0030790090786930a55480de2ad00b15d00e0070091570dd9330010003f93f32a220515a1580a60a72aa0102a90a62a70a52a51180006932ac2a20a511715400d15311600054815c15a1581560de01b60301a0aa00340b0550b102e0080dd55a1150ad0185ea0179330014b200649b0050af0027f00009db0db0003f32a22051570dd0102ab0a72a90a62a70a569207700400a2a50a42ad00b0070090030a354302d0009323f32a21570080dd11415200d15507655f07500040f2a215c15a1581560090dc11355d11200807415200d15507315d00e00093240d3f83f32a315a15815609d1112aa0102a91102a710f2a510e2a310d0006d02ac09c10c1aa0121ad10b1af10a1a91091a70a21b30119870340002fe2fc2fa2f82f61b005d09b1085d410705c0499870340004854313011b10990213010492f70482f90472fb0462fd0452ff0441b00121a71061af0721a90715bb1051ad0701ab06f5af1045d510346b10245f10105800805709848510005d0ff60f0fe6030fd4460fc62906e0b00a13560973030201b301105b0079870344d80544be0044b20067f00009db0db0005eb2070980213010492f70482f90472fb0462fd0452ff0441b00121af0a01ad09f1ab09e1a906d1a706c5960fb3030201b301198703400044705c05709809d34d09834f09935109b3530fa3550f934b0972060f898703435909c9db0db0003560970262030392010381ff0371fd0361fb0355ea01e0b00030ad0427640f70ab01d7530f635209d3550f53510df34f0de34d0dd34b0dc3570f42070f32050019320344c50154b200649b00535909c2090250af0027f00009db0db0009870340262030392010381ff0371fd0361fb0355ea01e0b00030ab01975f0f20ad06b74a0f120500193203420709b4be0044ab01f49b0052090250af0027f00009db0db0009873510df0262030392010381ff0371fd0361fb0355ea01e0b00030ab01975f0f00ad09a7420ef2050019320342070994be0044a302749b0052090250af0027f00009db0db00098734f0de0262030392010381ff0371fd0361fb0355ea01e0b00030ab01d7530ee0ad04373e0ed2050019320342070984b200649f01649b0052090250af0027f00009db0db00098734d0dd0262030392010381ff0371fd0361fb0355ea01e0b00030ad0427640ec0ab01d7530eb2050019320342070974c50154b200649b0052090250af0027f00009db0db00098734b0dc0ea7ed0e97ef0e83f20e74460e60060e505a0e47f100549a0e39320349860e20ae0e17f30e07eb0df7e90de7e70dd7e50dc7e30db0009db0db,
0x100a0090145430a90050d25520d10070099330012040250004174023f215906d14b3000212ff0836fe14a45e0237520d060301a2040253560973030209870344b20067f00009db0db00040a2fc2fa2f82f60ad05705e14954a14800400a00302900901456704b54302d0070099330012040250004173fa3f21570540705af03b45e02375201d0aa0030ad02c73a02b44602a59709f1ac06d0b101e3560974b200649b0050af0027f00009db0db0001b01aa1a605d02e07315400d1530285420a300200a0050314310c015b07b1590651570512a20773f205e62906e00902e5ea01e6d009c2ad00b15d00e0070099330012040254d805449b0057f00009db0db0000b101e07f5ba07246a00f75e0190aa0030ad02c73a02b44602a5970a01ae0121a906d3560971b30119870344be00449b0050af0027f00009db0db0001b01ac1aa1a60b005d06d0715bb07f46a00f75e0190aa0030ad02c73a02b44602a59706d3560974be00449b0050af0027f00009db0db0001a90b005d06d08115400d15304c56602957208600200a00907400503a2a30565480de15d00e0070099330012040250004234173f83f63f415a1581560790a815400d1530285420143f307715d00e9330012040250003f42a215a15815600907408b0aa00360508a0ad01840d09d5ea0173f20140b102e00807454302815200d15507315d00e9330012040254b408949b0050af0027f00009db0db0003f83f62a315a15815605614705d02a59706d1a80121a70390590b81af1461ab1456ea0bb2f70381ad0881b301198703400044a4463002f91b00390185ea0170ac0033f20140b102e0080742a20102ab1442a51432a91420ab01975f00f46b01c05600805d0a22a714154302815200d1550be15b1401590cf1570ce5bb03e2ad00b15d00e93300120402535609705b0079870344be00449b0050af0027f00009db0db0003002f92f61b01a70580390b205c13f59b13e1a60121af0bc1ab13d1a913c1ad0871b301198703400044a2f71b003803e1a60375ba01c05600805d09b1b10994840c22f70cc2f913b2ff0836fe0ca7780c12fd0852fb08470a0cb0590cd71013a47102446a00f40a01a76503f75e01960201b61403220402535609705b0079870344d80544c50154be0044b20067f00009db0db00043141d4173011aa0ab03500d15508115304c57208656602900200a0090dc42203061a05615702600503541600c40e05860e0136060590aa0030b101e5eb05e3f30770ad02215d00e0070099330012040254ca02f4be0044b605749f01649b0050af0027f00009db0db0005ef2a215a15802603e1a60375ba01c05600805d09b2f91390590b96f81382fd0852fb0842f70cc2ff0831b109970a0cb6fe0ca3000384590c974d0c85fc0c74041371ab0364530827471366a41355f613445706474b0c65fa0504020c56a20c42a80102a70b03fe1336c20af54e13244d1312ab04e2a504d6aa06157308155b0c315400d15313074112f44b04f73f12e5460354840c242203046a00f41600c40a01a7780c161a05675e01960e01360201b5f003d0aa0033f803a0b106e5480de6280c00ad0221570264300316d009c2ad00b15d00e93300120402535609705b0079870344d80544ca02f4be0044b20064ad0bf4ab01f4a70804a103c49f0160af0027f00009db0db0005ef2a215a1580050350212f70482f90472fb0462fd0452ff0441b003830302098703400045845645244c44a3001550ab0380121af0721a90711ad0705bb07f5af03b05c0380570371ab03646a00f45e02375e01975201d1a70be9330012040253560971b30119870344be0044b20067f00009db0db00045845645244c44a3001b01550ab03812d2fa0212fd12c2ff0bd2f70bc1ae0122f90bb1a90ba1ad0636f90b96eb0b859b0b75a70620580083030201b301105b00798703400045845645244c44a3001b01aa1a605c0560380121ad0b61af0b51a90b45ba01c5ae0b346a00f45e02375e01975201d3560971b30119870344be0044b20067f00009db0db0001b01aa1a60ab05703712b5a212a05800805d0b259b12905701c5bb07e05b00798703400046b45244a1ab0360102a907c2a707d2ab04e2a504d6b605f6aa06141600c40a,
0x176503f30103561403241c06743003100400a0090143f30770030292a305156c06656704b54302d41600c05d02e15600e1ad05760e0136d009c2ad00b0070099330012040253560971b301105b0079870344c50154be0047f00009db0db0001b01aa1a60ab0261591a80121af08f5c103330103547102405800841600c76503f05703760e0130aa0030ad05d61403241c0926bc0912aa0102a906a2a70692a50902a306543003115807000400a55a00d00305e00902840a01a60205905d02e1ad0570b101e6d009c2ad00b0070099330012040253560971b301105b0079870344c50154be0040af0027f00009db0db0001b01aa1a615600e07c2a80102a707d6b605f56704c15200d1550605470d43f70415ef02641600c60e0130aa0030ad0525f003d3f803a2ab04e2a504d2a30685480de6aa06115907a00400a00305e00902815b06e0b101e2ad00b15d00e0070099330012040254be0044a103c0af0027f00009db0db00055a40b15600d09d40c08a3f201454302860408b15200d1550605471580aa0032a20260ad0225ee0413f60563f90785480de15907a55b05500305e15b06e0b101e15d00e9330012040254b408949f0160af0027f00009db0db00040b1560090280102a906a2a706915807000905555a08e2ab04e2a504d2a30686aa0d52ad00b93300120402500040b15600305e0b35af05945e0237520d00560080590580ac00305d02e0ab01b0b101e35609705b0079870344b20060af0027f00009db0db0006021b01aa1a60590b51ae0121a90b41ad0571b30119870340005af1b01aa1a60590ba59b0b71a80121af08f5c103347102444b04f1ad05776504273f0433560971b30119870344c501549f0167f00009db0db0001b01aa1a60ad05905806d3f30771580702a306855a08e6aa0d500200a0050734071574050c75ff1565fd0c84030505fb0c600907474e15574c0c974a06440e05845a15445815345606260605905800840c08a05703760408b0aa0030ad07240a05e41600c60e06b1570712fd08c5aa1525a81515a606305d02e0b101e00700993300120402535609705b0079870344b60574b40894af1504ad0bf4ab01f0af0027f00009db0db0001b01ad1aa1a605709d2a20773f20145430283f907815200d5480de15914f15507655f07515b06e15d00e93300120402500040f40d15600907400d15304c15506056605f5470d46b707d3f70412a60105ef0262ab04e2a504d2a30686aa06141600c40a01a60e01360201b0aa0030ad0525f003d3f803a55b0705480de1590d12a90c45530d26a30c515b06e0b101e2ad00b15d00e9330012040254be0044b20064a103c0af0027f00009db0db00040640440215600507307100400a00302941600c00901460e06b3f307705d02e2a305156704b54302d0070099330012040250001b01ad1aa1a615707108e00205655b07015906d1570544030503fb0533f903d3f70413f30175fb05c5f304a5f10525ef0225eb0182040254ab01f4a30274a103c49f01649b0057f00009db0db00041740b2fc1b01ad1aa0ad07206b74a06445606205800805701c5bb0b646a00f75e0400ac0035a60630ab0130b101e35609705b0079870344be0044ab01f0af0027f00009db0db00060e1ad05c06b14e7110cd2fe0212fb0d32f90882f708730103547102405800841600c76503f05703760e0130aa0030ad05d6140322fd08c41c06705d02e43003156c0660b101e6d009c2ad00b93300120402535609730302005b0079870344c50154be0040af0027f00009db0db0001b01ad1aa1a61570050710743f508d5ed05b0ac0030ab05960705840f07555e07615400d1530285420143f30772a305600800a00503a5480de15b06e0b101e15d00e0070099330012040254b605749d05a0af0027f00009db0db0003f83f61581560020560c315400d1530b115b06e15d00e93300120402500055b15815607005e05600805906245706474b06b0ac0030ab01b2fb0d32f90882f70875a60632fd08c60301a0b101e20402535609705b0079870344b20064ab01f0af0027f00009db0db00040a1ad05c05e0ad2aa0102a90ac2a70ab2a50aa0090143f30772a307b54314d2ad00b93300120402500015b06e14c566029002,
0x102a59716244702b3f301773b02c5eb0180ac0030ab00405c0493000212f70482f90472fb0462fd0452ff0441b000e1ab0010b101e20402535609730302098703449b0050af0027f00009db0db00000003b5ae0d645e02340a01a75201d60201b05c0493000212f70482f90472fb0462fd0452ff0441b000e1ab0012040253560973030209870344b20067f00009db0db0000ab00404060f00c75f00f41705446b0364530823fb05344b04f7470d75f304a73f0431560093f30175eb0180ac0030ab0010b101e2040253560974be0044a70804a302749f01649b0050af0027f00009db0db0001ab0010d944e0da7431610580085f20533fa0543f307705701c2a30515bb07e05d03b5ae06f59e0d846a00f75e01941600c60e01345e02315600975201d93300120402535609705b0079870344be0044b20064a30277f00009db0db0001ab0ab0010926bc09141d0322aa01061503f2a906a2a70692a50902a306576402400400a15807047003300305e55a00d00902805800805701c05d03b46a00f45e02340a01a75e01975201d60201b0aa0030ad0115c01605bb07e5ae06f0b101e2ad00b00700993300120402535609705b0079870344c50154be0044b20060af0027f00009db0db0001ab15600903061a09342307976b09415906d4770954030503f903d3f70413f508d5c715f05600805d02a59709e5fb05c0590da44f0d974309a5f10525ef0225ed05b41600c60e04075f00f46b03645308244b04f44702b3f301759e0d87470d773f04373b02c5eb01815b06e20402535609705b0079870344ca02f4be0044ab01f4a70804a30274a103c49f01649d05a49b0057f00009db0db0001ab1560ad01107915906d42203041600c61a09360e04076b09475f00f47709546b01c05600805903347102476504205d02a4030503f903d3f70413f508d44702b3f30175fb05c5f10525ef0225ed05b73b02c5eb0180ac0030ab0125c715e5c00965bb03e59706c1570111a600e15b06e0b101e20402535609705b0079870344ca02f4c50154be0044ab01f4a103c49f01649d05a49b0050af0027f00009db0db0001b01aa00e0354300313000cf1b10d65af03b05c00805903347102476503f61403241c0926bc0912aa0102a906a2a70692a50902a306500400a15807005701c00305e55a00d00902846a00f41600c45e02340a01a5c00965bb03e75e01960e01375201d60201b6d009c2ad00b00700993300120402535609705b0079870344c50154be0044b20067f00009db0db0001aa1a71560ab01206741d03543003100400a0030290090143000ce41600c60e0130aa0030ad01156c06656704b54302d3f30771a600e2a30510b101e6d009c2ad00b0070099330012040254be0040af0027f00009db0db0001b01aa15701100f46b01c75e04005600860f00c05903341705405d02a4710243fb05344702b3f30175c00965bb03e59706c7650425f304a73b02c5eb01820402535609705b0079870344c50154be0044a302749b0057f00009db0db0001a71570ad0110bd1ae0122fe0212f90391a915d30115c2fd0852fb0845c609547609476a09361b03042308670a15b5730ae2f703800200a00506741d03261505d46a00f75e04060f00c00901441705456c06654302d15600e05600805d02e0590583fb05344b04f44702b3f30175f304a73f04373b02c5eb0180ac0030ab0261ad0570b101e0070099330012040253560973030201b301105b0079870344ca02f4c50154be0044a302749f01649b0050af0027f00009db0db0001b01aa1a600e08f1ae0121a915a5c1033058008057037471024]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4291620864 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4291620864) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4291620864 12 c_Sw_m5s3_4291620864 (by decide +kernel)

theorem lb_m5s3_4291620864 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4291620864 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4291620864 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4291620864

def f_m5s3_4293851818 (x : Fin 5 → Bool) : Bool := (4293851818 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4293851818 : List ℕ := [0x100000000000000000000000018d000000000885f800006b002ea0000000018c003c400000060401a00018400004bb3476331d179180037704008876bb178000000000cf960020501800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c00000000000000000000000000000de000000000000000000000fa00000000000000000000000000000000000000000000000000024a000048c000000000000000000007e006e40000006a80000000000170000000000000000000000000000bc80000000000000000061000001b8000000000000000000000000bc18c000090439b1090000353a88d69f4c000000198950000000000000000004f000000000000000000000000000000000000000000000000000000000000000000000000000000000002aa009494c000000003740000000000000000000000002b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b800840020800000000000000000000000000002b0000000000000000088000000000000000000000000000003b800000000000000000000000000000000000000000000000000000000000000000000000000000000002ae000049000000000092000000000000000000000000000006a800004300000000000000011f000000000000000000580000000000000000000000000000000000000000000c1800000000000000000000019e0000000000000000002a4500000000000000ab000019d000000000000000000310000000001000000aa0011e3dd268f45a1000037d4e228f044211007c3800b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca800e6000000000000000000000000000f3ca62606000000000000000000000000000000000000000000000007a002ca00000016c005a8000000000000000000000000000017e704d2f8b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013200791bc58000000000000000000000000000b7006200000000000000898000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000006b1f8fb46a49160000458ce2f149984600000000000000000000000000000000000000000000000000000000000000000000000000da800f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036200000000000000000000006dc0000005d00000000000000000000000000000000000000000005f0000000002de0000000000000000000000000016d000000000000000000000000000000023d1d412045ae90b8a01c050980c100c,
0x100000000000000000000000000000000000000308000000000000068000000000000cab200000000000000000000000000065000006900578007f2f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240015dcb6189800000000000000000000000000000952cf1400000000000000000000004480000000015a00000000000000000000000000000000000000000000000000000000000000000c8800000000001540000000000000000015c000032000000000000532c4000000001ea002e56914002796c001a9c271319f003ae9a000000000ce0000000000000000005280000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e000000000000000000000000000000000000000000001bd00000000000000000000000000091000f400000000000000000000000000000000000000000000000000000000000000000000000000006c000000037800000000000000000000000000000003e0036c00005c80000006ac000000000000000002e20000000000000000000000000000000000000000002f600005b80000000000000000000000000008c0000000016c0000000000000000000000174003d80000000000000000000000001c00000190047000000046d4800002580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050cb80000000000000000000000000000000000000000740000000a900000000000000000000000000000000000000000000000000000000160000000001a800000008e0000000000000000000000000000000000000000000001100001a600003480000000000000000000000000030e00000029200000000000000000000000000000000000000000000000000000000000000000000000000000000027000000000000027600000000000000000000000010800000000000000000000004440000000000000000015c0000002114483c1a0a000000000000000000000000000000000000000000000000064c0000000000000000015600000000000a1800000000648000000000000000000c0000000000000050400004706c00f7a42ee8540688005635390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dfc6000f0e000242000000000000000000000000000000000000000000000000000000000000000000000000000000001040059c00006fe08c8005c0000000000000000000000000006ec005a488000000000000000000000000000000000000000000000000000000000000000000000005980000000000000000000000004a1f58f003e4000000000000000000000095800018e000000000000000000000000000d6e0000ac000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019c0028c00000000000000000000000000000000000000000000000000000000000066c00a1000000000000000000000000000000000000000000000000000000000000000510000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000a7a7f4a00003d800000000000000058ac6002b8c40000005ce1ad7a5000000000000000000000554ba639dcce4711db708672b8dc20000000013f00000013e000027a009e0000000000000000000c1126d603f9fa0026800d8c964000d6c7001a98cc5623e000000000000000043db50bb5ed1b30cb55ea1569d7da0e346a2d1c3c80004d1c0e8068080000998580807000026c240583f0a005c804004e00000009b000000000000000000000000000000000000000000000130000000000000000000000000778000000000000000000000000000000000000018200000000018000000000000000000000000010000000000000000000000000000258000000000000000000000000000000000000000000000002800000000132000000000000004a000000000006d8000000000007200000000000000000000be80000000000316000000000000e8000000003b80000000000015004dc013104800013097cba5a069d00272cb0000000000000128934e80000000000000000000000000000000000000000000000000000000000000000000000000000005e8000052000000000e1000000000000000000002a6000000000000070c000000000000000000000000000000000000000000000000000000000061800000000000aa36d98000000000000000000000000a9000003f00000003400000000000000000000000000000001d47500000000000000000000000000000000000000000000000000000000000000000002a20000158000000121ba00000000000000000000000000000418f80000000000000cc0000000bb6c80000000010edcd70000000000000000000000000000000000005fc0000000000000cd0000000000000115000010a51bb8000150000033200000000000000000000250b80000001a0000057800000009174000a9a80065647f8000160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000119ad800000054000000000000000000003880000000015f000014e00,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4293851818 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4293851818

def c_Sw_m5s3_4293851818 : List ℕ := [0x101d20400d2070e52030212010201ff01f1fd01e1fb01b5ed0676290ca62709c5ea0090b00020ab0c27650574710c15c016405c0070570ea0ad03105909b73a02a4460bf5970221a60041af0c81ad0c61ab0c51a90c36e70bb6e808b3560e11b300305b0069870df4d804d4d609a4c40c049c00849b00520900c0af0017f00009db12c0002f71b00bb0f705d0195970221a60041af0c81ad0c61ab0c51a90c31b30039870df0004462f71b00bf0882fe0162fb0bf2f90fd2f70fc2fd06c3030159870df0003001b10880041ad06f1ab0991af0981a906e1a702b5ba05e5ae04b05600705d0e70590972f70bb2ff03a2fd0322fb0392f905d6e606d6e80961b10e630012d44702a48409543009446a01045e02644801a3f403c73b0fe77809362809275e03375204773c0115ec05c0aa0020ad1630b10f53f203b20400d2070e52030212010201ff01f1fd01e1fb01b3560e11b300305b0069870df4d804d4be00f4b201349c00849b00520900c0af0017f00009db12c0005eb3540f50162ff0882fd06c2fb0bf2f90fd2f70fc1b012d3030159870df00046b45f44944630012d0041ad02e1ab0281a70221af0be1a90bd5960195bb0c905c0e81b30039870df00046b45f4494463001b012d0162ff03a2fb0396e805b05800705705a2fd04c2f906b2f70c85990fb1ae0041a912d1ab12e1a70e81ad12f3030151b300305b0069870df00046b45f4493001b005c0e80162ff03a2fb0396e805b05800705705a2fd0c72f906a2f70c65990fa30301505b0069870df0004493001ad05c12f0162ff03a2fd0322fb0396e805b05800705705a2f90692f70c559908c30301505b0069870df0004493001ab05c12e0162ff03a2fd0322fb0396e805b05800705705a2f90c42f70c359909130301505b0069870df0004493001a905c12d0162fd0592fb0902ff0f92f90f870a0686fe08f05800705704b2f70f75bb0585af02b30301505b0069870df00046b45f3001a705c0e80f63f508e3540f520400d2070e52030212010201ff01f1fd01e1fb01b5ed0675ea0090b00020ab0c20ad03176505773c08d73a02a4710c14480f44460195c00f359908c5970281aa0041ad1621af1611a90561a70303560e11b30039870df4c40c049c00849b00520900c0af0017f00009db12c0002fe2fc2fa2f82f61b005d0e71605d515f05c02f9870df0004854313011b10e601630102f2ff0882fb0bf1b00041ad0f25c715e1af0be1a90bd5bb15d1ab0f15af15c2f90f06ed15b2fd0ef71b15a2f708b6e915947715846b15745f15644d15547b1541a708a59908944915361b15260f1516031505f114f0580070570e305d14e44614d61f0bc5ed0670b00293560e13030151b300305b0069870df4ce0254ca0ee4be00f4b20134a00ed49c0087f00009db12c0005eb2070e501630102f2ff0881b00041af0661ad02e1ab0281a90651a702259614c2fd0872fb0ec2f90eb2f70bb6e60ea3030151b30039870df00044705c0570e30e834d0e334f0e53510e635314b35514a34b0e12061499870df3590e79db12c0003560e100d2030212010201ff01f1fd01e1fb01b5ea0090b00020ad0e975a1480ab01173d1473520e835514635113034f12f34d12e34b12d35714520714420501d9320df4bb04a49c00849b0053590e720900c0af0017f00009db12c0009870df00d2030212010201ff01f1fd01e1fb01b5ea0090b00020ad08674a1430ab0112070e620508573d0ba4ab03849c00849b00520900c0af0017f00009db12c00098735113000d2030212010201ff01f1fd01e1fb01b5ea0090b00020ad0847421420ab01173d1412070e52050e44a301c49c00849b00520900c0af0017f00009db12c00098734f12f00d2030212010201ff01f1fd01e1fb01b5ea0090b00020ad04973e1400ab01173d13f2070e32050e249f01449c00849b00520900c0af0017f00009db12c00098734d12e0020ad0550b10096030485eb01b1fa00d20313e20113d1ff13c1fd13b0ab04775313a2070e12050e04b201349b00520900c0af0017f00009db12c00098734b12d1397ee1384461377ed13605a1357f100549a1343f60b90060b89320df9861330ae1327e31317f31307eb12f7e912e7e712d7e512c0009db12c,
0x14560ac44808905800705709b73b03444706b05d0302f70bb70b0596f60ab6e70875bb05859808a5970223560e105b0069870df4be00f4ab0380af0017f00009db12c0003002fd1b01a709b0272a907d2a50622a70362ab07c6a707b69707a69b0456b307900400b2a307000307800901857707754302c1520121590a015b0a24070d41570a115509f3f30445eb0f52ad02315d00a00700e4130763fb0533f706135507542605293301d20400d1fb0432010422030411ff0401fd03f61e05160e03e5ff03d60b0745f30506130355ef02d0ac0022070290b10c33510a876b0734770a65c710273b03434f0d33530d234d0d10ab01134b0d044706b76f04f76505775f01073d01a05d03047b0a74710cf46b07e44904e2f70bb5cb07259702271110370b0596e90326e70873560e14ce0254c30174be00f4bb04a4af0244a301c49f01449c00820900c0af0017f00009db12c0003002fd1b01a705709b09b0580070570e305b0069870df0006e659644705c06b00705909b0570e344606a6e70ec05d0302f70bb59702205b0069870df0003002fb1b01a706a03b3f307120400d2070e53540f52030212010201ff01f1fd01e1fb01b5ea0090b006a73b0343560e149b00520900c7f00009db12c0004463002fb1b01a706a0272a907d2a50622a70362ab07c6a707b69707a69b0456b307900400b2a307000307800901857707754302c3f30441520125eb0f51570a115509f1590a015b0a22ad02315d00a00700e4130763fb0533f70613550754070d442605293301d20400d1fb04361e05160e03e2010422030411ff0401fd03f76f04f75f0105ff03d60b0745f30506130355ef02d47b0a746b07e0ac0020560070ab01105908973d01a44906a05d0195cb07259808a59702270b0902070293560e105b0069870df4ce0254c30174be00f4bb04a4af0244a301c49f01449c00820900c0af0017f00009db12c0004463002fb1b01a70b006a0020ab0330ad08475f0107420aa46b06844e0a905800705704e05d01970b0906ee0d56e90395bb0585970223560e105b0069870df4be00f4a301c0af0017f00009db12c0004494462fb1b01a70b006a0bd4460195970651a80041af06b1ad06a1ab0691a703005c0bf2f708b1b10886e905d1b30039870df0003002f90690272a907d2a50622a70362ab07c6a707b69707a69b0456b307900400b2a307000307800901857707754302c3f30441520125eb0f51570a115509f1590a015b0a22ad02315d00a00700e4130763fb0533f70613550754070d442605293301d20400d1fb0432010422030411ff0401fd03f61e05160e03e5ff03d60b0745f30506130355ef02d0ac0022070290b10c334f0d33510a83530d234d0d10ab01134b0d076505776f04f76b07375f01073d01a4710cf47b0a74770a646b05e44904e0560070590bf7111667021656ff0f86ec0f05cb0725c71025bb0581a60041a90c473b0344470bd1b10881af06b1ad06a1ab0696ea0606e905d3560e11b300305b0069870df4ce0254c30174be00f4bb04a4af0244a301c49f01449c00820900c0af0017f00009db12c0003002f905c0bf03b3f307120400d2070e53540f52030212010201ff01f1fd01e1fb01b5ea00949b00520900c7f00009db12c00073a35235034e34c34a0b10c303b3f307120400d2070e53540f52030212010201ff01f1fd01e1fb01b5ea0090b00020ab0477530260ad04945f08f73e05f5af02b44a0a53560e14b201349f01449b00520900c0af0017f00009db12c00073a7036fe6ed6eb1a70590bf09b5970220580071a60040570e31a90c405d0bd6e70eb1af06b1ad06a1ab06973a02a3560e11b300305b0069870df0004472f91b00bd0f673c08d4480f43f508e20400d2070e53540f52030212010201ff01f1fd01e1fb01b5ed0675ea0090b00020ab03375f01046b0c95ba0bd5990911a80041a70302f70bb1af06b1ad06a1ab0690ad0313560e11b30039870df4be00f49c00849b00520900c0af0017f00009db12c00073b2f91b005d0bd0272a50ce2ab1012a91002a70ff6d10cd6cf0a400400b0030a32a307054302c15201215b0a21570a11590a015509f3010cc2ad02315d00a00700e00909e3f203b42f09d4310cb3f508e933,
0x173b0341af04c70b0596e90321b10883560e11b30039870df4ce0254c30174bb04a4af0244ac0da4ab0384a418a4a301c4a00ed49f01449c00820900c0af0017f00009db12c0004463002fd05702018945b08374f0820ac0020b10c33510a876b0734770a65c71885aa1873560e14af0240af0017f00009db12c00073a6fb35234e34c34a1a90aa0570210041ad02e1ab0281a90651af04c1a709b1b10885960191b30039870df0004463002fd05d0200041ad02e1ab0281a905659601905c00705707e0590ac1a709b1af04c70b0596f60ab2fc01f46718675b0e946a01044f0aa4570ad75e03e74308474b0860ac0020ab0dc2f90691b108860f0436030483560e11b300305b0069870df4be00f4bb04a4b20134ab0384a301c0af0017f00009db12c00045f4463001fb0b001f0713f203b20401b3540f55ea0090b00020ad05476204646e06470e0632fe0162fb0d56ef0a905801f0ab01173d01a2f70bb44912d2f90691b108873b0343560e13030159870df4c301749c00849b0050af0017f00009db12c00046b46645f44e4463002fc01f0041af0661ad02e1ab0281a70301a905659601905c0070571856ff0f92fe01f2f70bb2f90691b10881b300305b0069870df00046b45f4463002fc05801f0041af0661ad02e1ab0281a905659601905c00705707e70b0901a706a2fa0162f70bb2f90691b10883030151b300305b0069870df00046b4463002fe2fc05801f01215b11d15911c15708115508015302c54211b00400b15d00a00700e93318400311a2ad18369311969a0360003f32a700801e0e520600d2030212010201ff01f1fd01e1fb01b20900c9db12c0005eb20401b00b0050a400311a42f09d3f203b00909e62709c5ea0090b00020ad0505f20533fa0756ce0ff0ab05c5ed03c3f506700700e69311993307f4d609a4a301c49c00849b0050af0017f00009db12c0003012a720506704f47b11876e05171b11761f05242707800200b00901857707754302c15208e3ff1825cb0721a60041ad0b61af0b51ab0b41a90b35ab0b25bf0b159b0b01b102f05800705d0a22ff06370f1812f90606eb1802fd0ab6f717f5f717e3f30445eb0f535507505704e44801a45b08341b11646f04644b05f3f70614030af44702a73c0ae74f08261303576305473f0495ef02d5fb0db73b0310ac0020b11142f708b2fb0d56ef17d5f31130ab05c5ed03c6e90cc00700e0050453f506793301d69a0363560e11b300305b0069870df4ce0254c30174af0244ab0384a717c4a301c49f01449c00849b0050af0017f00009db12c0003fa3012a72050751151b00e75960190004463f22fe2fc2fa2f82f605d0a217b54f17a15401215717900200b00908e15b0d91590d869e1782a506269717715d00a00700e0009323fe3f22a715200408e0121570811550805420180003f22a415c15a15815200908e01215708115508015302c5420183f30445eb0f535507500800b0b11140050455f31133fb06700303715b0d91590d815d00a00700e69a0366950d793307f4a301c7f00009db12c0003f53012a72050670041ad06f1ab1121af0981a906e1a702b5ba05e5a81115ae04b0560070590a944f0aa74317645811074c17505d0e71b10e648409543009446a01045e02677809362809275e0337520470aa0020b10672f71745ec08e2ff03a2fd0322fb0392f905d0ad0506e80966ee10f5f20533560e11b300305b0069870df4d804d4be00f4b20134ac0da4a301c49c0080af0017f00009db12c0003fb3f53012050671731580121530d615510c15717255517100800b0051706a216f00303715d00a00700e15b10e69510d0009324054023f52a92a62a42a20a116e54d16d1560121530d615510c00800b00303715d00a00700e00504515b0d91590d869a0366950d70009323fd3fa3f52a72a42a20a016c54916b1540121530d600800b00507a00303715d00a0070b915910b15b10a1571096960626951080009323f93f63f52a52a209f07000901854302c15201215b16a15916915716815516715d00a0009323f22a307006a2fa0163030159870df0003002fe2fc2f82f61b01a706a0020b10c30ab0330ad08635310734f10634d10534b1043510ba75f01074a0ad73c08d46b068,
0x104e4130763fb0533f70613f403960b0745f30504030af5fb0db00901854302c15d00a00700e93301d5ef02d4bb04a4ab0384a301c49f0147f00009db12c0003f22fc2050ad0570370162ff0632fb0b770f06405800705701f2fd02005d01946f04644702a76305473b0310ac0022f70bb0ab0212f90691b108820501d30107f93200a15c02c54201800800b00507a0070b96960620030376951082070290b10095eb03b3560e130301505b0069870df4c301749b0050af0017f00009db12c0003f63f53f22a504e0cc3000162fb0392f70bb1b11ab2ff03a2f905d6e804e59805a44801a73c0ae5ed03c3560e13030159870df49c0087f00009db12c0003f42fc2050ad0570391aa6a41a900400b00303769510d4050a10090182a802754302c2a30702ad02315d00a9330b82ab05b0071210004124023f53f22a62a405b0796b207c00400b00303769511f00901854302c15d00a9330b80071210004123f53f22ab05b06f1ac0041ab0991af0981a906e5ba05e1b102f30001f1a702b5ae04b46a01045e02675e03e75205560f0436030481fa00d2010422030411ff0401fd03f5ff03d6130355ef02d0ac0020ab0212070290b10095eb01b05d0193560e11b30039870df4c30174be00f4b20134af02449f01449b00520900c0af0017f00009db12c00044620405701f0041ad06f1ab0991af0981a906e1a702b1b102f5ba05e5ae04b30001f46a01045e02675e03e75205560f0436030481fa00d2010422030411ff0401fd03f5ff03d6130355ef02d0ac0020ab0212070292050440b10095eb0f535507173b03405d0193560e11b30039870df4c30174be00f4b20134af02449f01449b00520900c0af0017f00009db12c0004463f30570591a82aa0272a91a72a51a62a31a569211b00400b2a701e0091a40030a33f211554302c2ad02315d00a00700e93307f3000881b00041af0661ad02e1ab0281a90651a70225960191b30039870df00044605d01911d15a01215911c15708115508015302c00054315c02c1012aa0272a91000006ce2ac2a62a42a204c1a320200d2011a21ff1a11fd1a01fb0486020dc5ec05c4b201349c00820900c7f00009db12c0002062040ab0210041ad02e1ab0281a90561a703059601905c0070570201b106c1af04c0590212f712071a0ef2f90606eb19f1b300305b0069870df0004462fd0200041ad06f1ab0991a906e1a702b5ba05e5ae04b46a01045e02675e03e75205560f0436030481fa00d20503c2010422030411ff0401fd03f5ec0ae5ff03d6130355ef02d0ac0022070290b10095eb03b3f306d3f50963000206e70870ab01173d01a44904e1b106c1af04c6e90323560e11b30039870df4c30174be00f4b20134af02449f01449c00849b00520900c0af0017f00009db12c0004462fd05702003b20401b0005eb3f203b0020b10c30ab0333510ba75f01073c08d46b0684480895bb05859808a1a60041ab0211a905b0ad08635310734f10634d10534b10474a0ad1ad0c74560ac05d01973b0341b106c1af04c70b0596f60ab6e903259719e3560e11b30039870df4be00f4ab0380af0017f00009db12c0004462fd05902108520401b3500c35ea0090b00020ab01173d01a44905b5990913560e149c00849b0050af0017f00009db12c00073a6e835234e34c34a1a90ac05905b08520401b3500c35ea0090b00020ab01173d01a44905b59908c3560e149c00849b0050af0017f00009db12c00073a6e835234e34c34a1ab0ac05902101215708115508015302c54201800800b0050790030376b207c69511f2aa0272a90a12a70a02a509f3fc19d3f819c15b19b15919a5f41995f019840411e5fc1972a30703f30445eb0f53551962ad02315d00a00700e4030af3f70613f403c3fb05341307642605293301d20400d2010422030411ff0401fd03f61e0515ec0ae5ff03d60b0745f30506130355ef02d5fb0db1fb01f0ac0022070290b10c33510a874d11076f04f47b0a776b0734770a645e1954591115cb1945c71935ae0f15a91121aa0041a902134f0d37451927411917650574710cf45119044d18f3530d234d0d134b0d07111036fe18e6fa18d6f118c6ed18b75f01046b07e1ad0c705d0201a709b0ab01173d01a44904e,
0x12040074d804d4d609a49b0057f00009db12c0000b100704c2a50ce2a312b6cf0a46d10cd00400b0030a342f09d4310cb3f203b62709c6290ca00909e5ea0090b00020ab1c161f05242700c2a706754302c2ad02315d00a00700e93301d2040070ad03173a02a4460063560e14d804d4d609a4ce02549b0050af0017f00009db12c00030100c0661ae0041ad02e1ab0281a90651a702259606b05d0e72ff03a2fd0322f905d6e71c01b10e66e80963f30444840954300943f403c5eb0fe7780936280925ec05c2fb1bf2f71200aa0020b10bc71a1be61e1282040070ad03173a02a4460063560e11b30039870df4d804d4ce02549c00849b0050af0017f00009db12c00042730100c0212071bd0aa0020b10095eb01b0ad03173a02a4460063560e149b0050af0017f00009db12c0002040071bc00200b0050456b71bb69a0362a60124161ba40a12770a0686fe08f4260392a30700090185bb0585af02b47a04f3fb10f41b0de3f306d1a60041b102f40712a54302c15d00a00700e93307f76e05146a01075e03e45e0267520553000151ad0b661f1b960f0436030482ff0632fb0b71af0b51ab0b41a90b32f90605ab0b26fb1296ef0a91fa00d70f0645bf0b159b0b06eb0a520104245b08344f0aa2030411ff04046f04644b05f1fd03f6e70975ff03d74f08274308461303576305473f0495ef02d0580070ac0020ab02120702905701f05d0192fd0200b10095eb01b2050163560e11b300305b0069870df4ce0254c30174be00f4b20134af0244a301c49f01449b00520900c0af0017f00009db12c0004460060165af02b40b0122a30700090181a60042a706741b0de3f306d1b102f40712a3000151ad0b62ff0632fb0b71af0b51ab0b41a90b32f90605ab0b26fb12970f0645bf0b159b0b06eb0a545b08346f04644b05f74f08276305473f0490ac0020ab0370b10bc61e1284260346e709754302c05800715d00a05d0192fd02005701f93301d3560e11b300305b0069870df4ce0254c30174af02449f0140af0017f00009db12c0004462050161b82a40386a707b00400b0030122ad02300700e00093242741a40b4062a62a20080120272ab1242a51222a90126aa0dd5760782ad02300093242740b4062a62a20080030120152ff0632fb0b72f906030103970f0646eb0a547a04f46f04644b05f76e05176305473f0490ac0020b10c373b03434d0e234f0e43510853531b734b0e005800705d0192fd02005701f0ab03761f0523560e105b0069870df4ce0254c301749f0140af0017f00009db12c00044642620503412360205575302645f08f6ff1273560e14b20137f00009db12c0005ae40a3012050ad0590161b61540125571b51571b415307715b10e1591b36a607d15d00a0009325774062a90080030120162f70bb1b10883030159870df0003002fe2fc2fa2f80151185cb07271b1171a60041ad0b61af0b51ab0b41a90b35ab0b25bf0b159b0b01b102f05800745b08346f04644b05f05d01905701f74f08276305473f0493560e11b300305b0069870df4c30174af02449f0147f00009db12c00047b4464263010ad0391256bb1262aa0272a907d6a707b00041a4062ac2a62a42a20050381b261211676204646e06470e0de41a12600400b0030dd6ba1256ab1242aa0272a90a12a503840303740411e2a30700090183f306d2a706730012d40a1236020dc5fc1b16e709754302c0580072ad02315d00a00700e46a01045e02644801a3f403c05d01905701f93301d75e03375204773c0115ec05c3560e105b0069870df4c30174be00f4b20134ac0da49c0087f00009db12c0004462050ab0371b055a1af15201215b10a15910b1571091551ae00400b0030dd15d00a00700e6ab12200093240b3f52a50080380ad4560ac74b1ad6f61ac5fa0af3560e14ab0387f00009db12c0004033012050ab0590370fb1ae0041ad0fa1ab08c1a90911a702b5ae04b59805a1b10e630012d48409543009446a01045e02644801a77809362809275e03375204773c0110aa0020ad03720401f0b10095eb03b3f30592fd0203560e11b30039870df4d804d4be00f4b201349c00849b0050af0017f00009db12c00044605701f0376950d700200b00504569a0362a605b2a5,
0x10041ad0f21ab0f31af0be1a90561a70305c71c35c10c15bb0c905c0e847607347005746a01045e02644801a76a1c27640c275e03375204773c0110aa0020b10072f70bb2f90691b108830100c0ad03173a02a4460063560e11b30039870df4ca0ee4c40c04be00f4b201349c00849b0050af0017f00009db12c00000004c2a50ce2a312b6cf0a46d10cd00400b2a701e0030a342f09d4310cb3f203b62709c6290ca00909e5ea00954302c2ad02315d00a00700e93301d]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4293851818 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4293851818) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4293851818 12 c_Sw_m5s3_4293851818 (by decide +kernel)

theorem lb_m5s3_4293851818 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4293851818 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4293851818 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4293851818

def f_2 (x : Fin 5 → Bool) : Bool := (4291620864 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4291620864

def f_3 (x : Fin 5 → Bool) : Bool := (4293851818 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4293851818

def f_1 (x : Fin 6 → Bool) : Bool := (18446736347055556744 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920784927541546911979890835584 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ true x)) t' → 6 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [10, 12]⟩], 13⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 7 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97467__k7

theorem PEqualNP.Outside.V_meta_97467__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920784927541546911979890835584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920784927541546911979890835584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97467__k7.upper, PEqualNP.Outside.V_meta_97467__k7.lower_0⟩
