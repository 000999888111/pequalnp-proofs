import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98564__k8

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

def f_m5s4_4278123520 (x : Fin 5 → Bool) : Bool := (4278123520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4278123520 : List ℕ := [0x10000000000000000000000000000000000000000000000000004c001dc000000000000000aa000000240007c00aa400000000000045cda00336002ab0000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0000000000000000cb002c40f8001040000000a9400000eb0000000000000000000000000000950009f028d108aaac66a7c62a300000000570002d0000000000000000000045825b283000000aa00000000000000000000000000000000000000000000017600000000000000000000000000024d00000000000000000000000003a431b644900000002a60000000000002c100000000000000000000000003a032000dd0000000000a9000000004542fb62fc0000000000002a2000002ada654616838340903308c38001a4000e554accb22c7b0a12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d6387a21c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff4cc00874004a6e3000000000000000000000000000000000006f000904000000000000000003c69c164a11d4000000000000002100000000000000000000000000000000000000000000000000000000000000000000000cb400000000000000000002d3295370029a11565000000029f000000000000298000000011223035a6c2ca642700000000b80000043000000fd00000000b9a4c00118000000000000000000000000000000000000000000000000024b924000000000000000000024a0000000000002367b800000640000000000000000000000000002e800000001717b400000002180000000001c27b00000000000ac00000696ff3198a6258861d86001a9002d247ad1b42cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a29000000000000000000000000000000000000000000000000000000000000000000000000000000c0c0073000000000000000000000000000000000c0800000f300000b99b8194fa35cf2000000008a00000000000000000000000000000000000000000000000000000000000000000ca400003340033890233416080000000000000000000000255000784d48b4684d00000000005b4000008400000cc5c02de546fd6800000000000000090c000000000000001cf724000000000000000000024f00000002fabe62fbe000000000000000000002be0000000000d000012c00000000021a3e52586442000006e9a16819f6795400000661976594d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f1b5e39cfc0000000000000000000000000000000000000000000000000000b5b3dbc16a00000000000000000000002b50025000127409cd1a0bb000000000000000000000000000000000000000000000000000000000000000005e00056af10000000000002a100297338723b8ec00000bf400000dc00000610000000000000000000000000000000000000000000000000000000000000c500000000000000000000002af002ae512ac00000000000017f002f36519352d4a7647e05c1b084190200f038120140b,
0x100000000000000089c00000dbb2e1300000000009e000000000000000000000000000000000000000030a00000000000000000000000000030900000000000000000000000000009b000000000000000001d59d400002ea00000000000000000000000000011b000000000000000000009d000000d20025600000000008980000273000700000000000000000000000000001aaa5400001fc7edfa7e5fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e00300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d4008fc008700000000000000000000000000000000000000ce800c1400000000000000317142ec8f00087eee88000002dd00000002f700000000000000000000000000000000000000000000000000000000000000000cac0000000000000000000000234005cd7200000580000000000000000000000000000003240ec003fcfbb88d8b9000001030025f000000000000000000520025a0000058800000000031600000000000000000000002460000000000000000000000000000000000000000000000013bb6a6000290a3c00a3a9100000000000000000000000000010b00345000000000059000000be0025d0000000292000000033200000000000000000000002b00019981a05812030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012f001749200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009700000000000003831d2c4665780000000002dc0000000000000000000000000000000000000000000000000000000000000000000000000004e1ca00000acc0000000000000000000000001d1298540006900253000a3000004f400ac8ef0013fd10005dc00000000000000000000000000000000000000031f0000000000000000000000000001cb91c000026200000000000000000000000000025e0000000000ca00000000003410000000000000004855855d565540000287a1a85a12830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f0000000000000000000000000000000000000000000000000000000001f46473cbc80000000000000000000000ad80000000000001785c4e8000025700000000000000000000000000000000000000000032e000000000000081001900012d0000000000a7800001f30020b63c00002960000000148000005ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e64414560400000ea0011169c0085c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062c370013e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f8000008d00016c00,
0x100000000000000000000000000000000000000008f931000000009c0029d0009a0fc00000000021e83c0000000000000000000000000000000000000000000000000000000000032c000000000000000b0c0013c007d8003645d0000000000001f500000000006740019daf32000100140000000000410486dc00002c9000000007414d320028c0000000000000000000000000000000000073b270000000000000000024c000000000000000000bd1631b7adea0000000000002e9000000000000000000b4215c8001e900000000002386f0028b7a0002780000333bf800a346a6d80086000b391f688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc0daf5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c600000000000000000000000000000096c00000000011d2b40000043c7000000d61cc0000000002db224000000000000000000000000000000000000000000000000000000000000000000000000ca9700000033c00c2000c122e00000000000000000000000990000017c00914002e84e00000000001e4638f400000004ac00d0ce137800000000000000000002440000000000000000031e428000000000000000000024e000000000000000c693c8c000000000000000000002c0000000000000000001d01440000000001060034200047000006a0006e66c4800000000001535740000000a5202654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d8e1d20009000000000000000000000000000000000000000000000000000000000000000000000000000000000b54008b200cec00001c4000000000000000000000000000000adc00000000025149800844a200000001390e800000000025800000000000000000000000000000000000000000000000000000000000000000000000032f00179b50006d66100000426ef000000000000000a8000001086480082a01670000006e0000000000cf9019480000288000000017a8ac000000000000000000000000000000000000000000000000000000000000000000000000001e600000000004b0000000000000000000000000000001e446400000008a800000007840000000002ad0000000000070003240000000438cc0021518400850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000000000005b800ce400000000000000000000001d8003f800000009e80000000000e4002f4000000027f000000000000000000000000000000000000000000000000000000000000000000000000000c2c0000000000000000000000002c62c800b140000000000009dc00000000000000000000000000000000000ae1680028000c947b9e4c19d8bf000b600259,
0x10022200000000000000000000002e7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bec008ddb000000000000000000000cdc000000000000000000000000000000000000000000001754d92800000000000000000000000000000000000000000000000000000000000000000001c36c4000000000000000000000000000000000000000000000000000000000000000000059c000000000000000000000000000003230000000000c880000000c840000320000001acaf7bcf57c96c000003d00024c00248001f00000000000000000000000000000033500209000007c1835190fa0221c98000000000000000000000031ddaa0a8175dd6751d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f97d77ddb779dd771475715b6b1ab6b63b8a5b48eaed6b800002e1002e5b8000b7ede000000000000000002bcaeebaae607835593dda3538f84a96f66922002b434eb1350f6000000000000000525e7795e27820c609e33119b50cc3ae0946027b9f27d0767e130002c0b5200d5342693880276020030000026a1f418044000026b05803010000017c0540601c0000140004000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000609c8009b400000000000000000000000000000000000000000000000000000000015400000000000000000000000000000000000880000000000000000001e0000000000000000f000000000000000000000000000000000000000000000312000000000000000098000000000000000002a00000000000009a00d0000000267000001100000000000000a400000009980000000000000000071c000000000000c340000000000000a00000000996bd00000000000002e00000002640ac000000098c1000270002711fc00000000000000062490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006166e0014f90a310000000000000000000000000000000000000000000000000000000000000000000000001f700000704000000057d6900000000000000000000000000000071400000006cd5025c000013400000000c220c0053000001423b5610000000000000000000000000000000000000000000000000000000003130000000000000a90000041c0000000434cd32800000000000000000bac3d0000037c00000002448200000000006c8f040000000004500000141159300000000000000000000000000000000000000311c430f00000000000000000000c38000000039c00000a7261be00000000000000000000afc000000044c00000e31b70c0000000096000003006c8a00000000068000007148c0000000276cd00000a2518a28006ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026f002f60e56b0018c00000000000000000000000000000000000000000000000000000000000000000000000000058c007f80086cb3,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022500000000000000000000c040000000000000000000000000000000000000000000000000000000000000000306c57078900000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f632598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c52230000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4278123520 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4278123520

def c_Sw_m5s4_4278123520 : List ℕ := [0x12651d85cd0945cf0ea5f70e95d10ca5e11f75d81165db0a95c81155c00e85bc0e75ba1148a61d40b506a7d103c7d30c97fb07e7d50a87e51f67dc14b7df0967cc1137c40e67c01127be0953690141bb00500700610a0c646e1d226b0170b3010c710e164c02963605463001d62f03b6260256240a762200c61f02861702761302d61102aa26000cc7262000bc45b93672c110d29c78829b0b00110af0697671890b3010c710e10005da5b92650b41d829a77b0c70b00110af0697671880b3010c710e10005cc5b92630b41d729977f1f50b00110af0697671870b3010c710e10005d05b92610b41d629877b0c70b00110af0697671860b3010c710e10005cc5b925f0b41d529777d1f40b00110af0697671850b3010c710e10005ce5b925d0b418207d41717d41517c41907cc710e100041241040e40c40a2690b414500e1b71931b51921b314a1b11496ba0c800400a00310d1b914800910e1bb0050070068690e550c0c5000bc47673672c126710d1f06eb18c53c18d79618b0ae0110b10c777a1115201916cf2961b800e1b110e1b71ef35f14787b2951b51821b31455cd0945e818a7d103c7ec18436519036318f36118e10a0c68901f388108087d1f20b51f146e1d20b3010c710e163f05f62200ca26000cc72620003672c12671ba00910e18d53d18c79618b6ea1f05e818a1b800e2c00201b71ef1b110e2bd1ee1b51821b314500800a00310d8690e536601a3651d83631d73611d635f1d52bf1105a029400529351c2928a61d441607d3690141bb00500700654b0e45141ed5101ec50c0c550e1eb415146bc507f2660182691d340f29140b29041328f41128e40d28d91428c77628b91628a7a528926518926318826118725f18625d18591c1ea76e1e976a1e87660697681e70ae0110b12882bb0332b90232b70322b50222b30377fb07e7ec1847bc01910a00d1050611071419a906098a0e346e1d241907c26b0170b3010c710e164c02963f05f62f03b60f00f2c301f10900ba26000cc72620009535f65d95c95c15bd5bb5b90b41d32876ca1831b600e1b51821b110e1b314500800a00310d1bb0050070061b91e686910f000bc451d50d36536236035e0041d80c41b400e6c31e51b110e1b314500800a00310d1bb0050070061b91e41b7181869144000bc451550d36336035e0041d700e1b31431b110e6bf1e300800a00310d1bb0050070061b71e21b51421b91e1869180000bc451150d36135e0041d61e000817f6bc17e1b000e1bb0051b91df1b70c31b50c21b3093000bc450f50d35f0041d528636601a36528536328436128335f2820008a63681d407d41717d41517c4131de40f1dd40d1dc40b1db4111da41907cc710e10009152690b41d31d846b2814692804671d64631d34651d54611d246d1d92c027fc710e14711d7cc726200046e1d20202bb0332b90232b50222b307b2b70917bc01910a00d10714198a27e10509097f07a4681d846b27d46d27c2bd04b2bf01cbc4001c1a0e12c127b46f27a4612634632644651d446726562f03b62200c60f00f4711d72c301f10900ba26000cc7262000c710e10202b90232b50222bb0922b307b2b70917bc01910a00d1050c198d27946907a97e27810714097a2772bd04b2bf01cbc4001c1a0e14612634651d42c11d663001d61f02860f00f2c301f10900ba26000cc7262000c714672650202bb0332b90232b70322b50222b307b7bc01910a00d1070a69721d42bd04b2bf01cbc4001105090c1a0e14612632c11d597f0c062200c61702760f00f2c301f10900ba26000cc7262000c714651d40202b90232b50222bb0922b70912b307b7bc01910a00d10510c98327646907a97e2754651d49732741070e296e2732bd04b2bf01cbc4001c1a0e14612632c11d362602561302d60f00f2c301f10900ba26000cc7262000c714632640202bb0332b90232b70322b50222b30377bc01910a00d1070bf96c2722bd04b2bf01cbc4001105090c1a0e12c11d297f0be62200c61102a60f00f2c301f10900ba26000cc7262000c71461263271a24270a2326f5e826ea2705f63e26da2126c56226b0b226a10826953c1d100613fbc400105c17bc1a0e1c70268a29267a1f266a1d265a1b264a19263a17262000cc7262,
0x100858601205d0032be020c1b0012bd01ebc513f7e014f7de0820072107350f27320f110400d2bb1e62b91e42b71e12b51e02b31df2c10c646e1d263208763001d6152bc2c301f10900ba26000cc726200097152e20710a1061db0182670f025d0ab26308626520f26106325f08578809b76906e79703878720e76f05776b0840b00115d90e35c109a5e911b5bd11a5bb0d126917c0af09998b1419730a699b14e96f0e296d0bf46e1d226b0170b3010c710e163f05f62f03b61702761302d61102aa26000cc72620009365db52e1070b41da00a00519b0030cb6ce0ed6bb14a1b21f41b117f1b91480091ee5210d050c20d0070067d103c7bc019bc504b62200c60f00fa26000cc72620002bd10b17d17d41607d41517c4131de40f1dd40d1dc40b1db4111da41907cc710e10002690b417c2bb3be0163bd2ba3bb2b93b72063b92b83b520c3c1015c1b001bc50cf00021105e18018036001a35f17f3670e536510f3631448680c800400a0030cb3690140070066bb149000bc450d1b100817f14836610e000bc41b90081480c88690e500400a36601a0030cb35f0c336520b3631816bb1933611e21b600e1b51f33690141bb005007006000bc450d1b81b21b00081f401a3670e536510f8680c800400a0030cb36901400700636319a36114235f0c26bb192000bc450d1b50081f30202bb1e62b71e12b31df2c10c646e1d22c301fcc72620002be2bc2b82b410a1f21e21b600e1b32b71bb005000bc43611b81b41b00081e22b688d2b56df2b436401a3611421b400e1b910e3671f236320a3690141bb0051b70cd1b30ed87c209000bc46ce53152135e1b00051f000d1070ef1050cc7ce0567d503d57406257b0ce05a00405904d05f20872920772504c72208320600720b2b32091ef8d72b23b50ee8d12b121120620f14d20d19921300205d003c1b01c62602562104310900ba26000cc72620005773b72bf10a1ef2b005f098724119000c1a5773b72091ef2af3be0163bd1983bb2053b92043b72033b52020008fc54b3c01eb2ae1b800e1b52ad1b70cd1b30ed0006ce6bf1ba1b01e72ac00400a0091186bf2ab6bc17e00306d6cf0eb00052151050e1b100617e2aa7dd0ec10600d1050817d12a962f03b62200c10900ba26000cc72620002bb10a1e62a87de08210400d1070557cc2a763001d61f02810900ba26000cc72620002b910a1e42a67d008110400d1070977c42a562200c61702710900ba26000cc72620002b710a1e12a47d40cc10400d10706c7c02a362602561302d10900ba26000cc72620002b510a1e02a27d008110400d10706b7be2a162200c61102a10900ba26000cc72620002b310a1df0110af0690b11177670c57a40e450d0cb54a19400200a0051e48691e13611e035f17f0091df26601826914540b1fc4131fb4111fa40f1f940d1f86d02a02631d725f1d525d1822611d69531d32651d836710d5cd0945cf0ea5f70e95d10ca5d81165db0a95c81155c00e85bc0e75ba1145b80aa8a61d40b506a7d103c7d30c97fb07e7d50a87dc14b7df0967cc1137c40e67c01127be0957bc0196f814c6bb14936901400700610a0c646e1d226b0170b3010c710e164c02963001d62f03b6260256240a762200c61f02861702761302d61102a60f00fa26000cc7262000bc42c11b114514836610e1b800e1b71971b51961b31951b114c6f920154b0e47a51170b00110af0691bb0057670c500901bbc507f50d0c80b3010c710e10008a78686ba5f65b92670b40051e401a36510f36314400086936836636035e1e100a0030cb0050c850c0c57660690ae0110b11e00070068691800b3010c710e1000bc46d16ba5ce5cc5bd5b936135e2670b40081e029f52329e87e29d77d1f400200a00520052111187c18e77b0c70006d15ce5cc3612670b10080061e01eb7681e750f1e00ae0110b10c777a1115201916cf0eb6bc17e0b3010c710e10005cc5bb2671b10b40091df1e636401a3631e43611e135f1df369014000bc43661b910e00e1b71971b51961b31951b114c6f91941b914800200a00910e0051ff54b0e45351fe7a511778f1fd0b00110af06976710d8901f326601826914540b1fc4131fb4111fa40f1f940d1f825f1d52631d725d1822611d69531d3,
0x101825d18525f1862611872631882651892670cb46e1d226b017c710e164c02960f00f10900ba26000cc72620000b505b10f1102be0202bb0332b90232b70322b50222b30372c106a7fb07e2bd17d7bc01964c02960f00f2c301fa26000cc72620005a110b0b511f0202bf1502bb0332b90232b70322b50222b30372c106a2bd17d7bc01910a00d10707096a06f5b809d7671a456310f1050619a90605f709c7a41a35a011e74e0e521118021300205f0f4c1b0af26801825f1862611872631882651892670cb25d18546e1d226b017c710e164c02960f00f2c301f10900ba26000cc726200050c0b505b10f1208be11f3be0163b50f73bd1583b714d3bb0f63b91a27111a020e00720b10f20d14420917f2071542111803c101521300205f0f4c1b0af26801825f1862611872631882651892670cb25d18526b017c710e100056350c0b505b10f1573bc0163bb1563b91553b71543b50f53c101505f0f4c1b0af3bf1202680188be11f25f1862611872631882651892670cb25d18571115326b017c710e100056350c2070b505b1540163b50d33c1015c1b0af3bf1203bd1573bb1563b91553b71542680188be11f25f1862611872631882651892670cb25d18571119d26b017c710e100056350c2090b505b17f0163b51213c1015c1b0af3bf1203bd1573bb1563b91553b71542680188be11f25f1862611872631882651892670cb25d18571119f26b017c710e100056350c20d0b505b1440163bf1203bd1573bb1563b91553b71548be11f3c10153b50d271119e000c1a56350c20b05e05b10f00405b11e0591a10008fd74f5a005e05c0f32d120e00720b2d02092cf2072ce20d11d00074e2122100e50f32be0202bb0332b90232b70322b50222b30372c106a2bd17d7bc01910a00d1050619a90601070705f709c96a06f7a40e45b809d54a1947670c56f814c50d0c81b91480091f18a61d43690141bb005007006bc507f46e1d264c02960f00f2c301f10900ba26000cc72620002670b50cb0e536601a36510f3631448680c800400a0030cb35f0936bb14a1b21f43611e21b117f1b51f33690140070061b9148000bc450d0080c819400200a0052010008a76f954a0080061941971b600e1b51961b31951b114c0006f81ba1b814c00720f1a020d19f20b19e20919d20715371015205800405b2cd8fc1eb54a1517a42cc5f72149a921346c0f35a11105621502111803c101521300205d0037fb07e7bc01905f0aec1b01c46e1d264c02960f00fa26000cc72620002bf26710b0b50f319c5cd0ad97f09f46c0f357709e2be0202bb0332b90232b70322b50222b30372c106a7d103c2bd17d7bc01910a00d1050619a90605f709c7a42cb10707096a06f5b809d76718977b03446e1d264c02962200c60f00f2c301f10900ba26000cc72620002650b51892ca97a2125722c95c92c846c0f32be0202bb0332b90232b70322b50222b30372c106a2bd17d7cc1137bc01910a00d1050619a90605f709c7a42c710707096a06f5b809d76718877604546e1d264c02961f02860f00f2c301f10900ba26000cc72620002630b518809f46c0f357709e2be0202b90232b50222bb0922b70912b307b2c106a7d103c2bd17d7bc01910a00d1050619a90605f709c7a42c610707096a06f5b809d76718746907a4650c04610be97e0ad5cc19c77b02b46e1d264c02962200c60f00f2c301f10900ba26000cc72620002610b51872c59832c457b2c35d02c246c0f32be0202bb0332b90232b70322b50222b30372c106a7d50a82bd17d7bc01910a00d1050619a90605f709c7a42c110707096a06f5b809d76718677f04446e1d264c02962602560f00f2c301f10900ba26000cc726200025f0b518609f46c0f357709e2be0202b90232b50222bb0922b70912b307b2c106a7d103c2bd17d7bc01910a00d10707096a06f5b809d76718510506146907a4650c04610be9a906097e0ad5f709c5cc19c7a421177b02646e1d264c02962200c60f00f2c301f10900ba26000cc726200025d0b518520f78720e0b00110af01377b0340b3010c710e10005d85cd2650b41dd0110b10380af03e7960867890580b3010c710e10005e85db2630b41dc2c05682bf7c32be7162bd05a00405f0ac05911c584,
0x116126917c0b506a46e1d226b017c710e163605463001d61f02860f00f2c301f10900ba26000cc72620005dd5db4112640b11452e02620182612df25f2de25d2dd2671ac26917c0b506a26b017c710e100040b2641442dc93521d5d90e398b1607dc0d946e1d262f03ba26000cc72620005834172bf1050b11202db8df2da3bc0163bb1293b512120c00720f0892070413c1015213002731088713046000c1a5825643be3b83b621020a20805e05b11f1ea91d2d941607d40b1ac41514626601840d15f26321c25f12841121b92c0d878e0b293c21a5d00b15e00fb98210c99215e10400d10b0e67c52d84130fa40f0d726503426102b25d0261070a692803f77a01397209a26917c0b506a46e1d241907c26b017c710e163605462602561702710900ba26000cc72620005cd5c156a2bf0af1101105a011e05a00405f0ae7fb07e05909d64c029a26000cc726200074f2bf10b05c10f0163b50f73bd15820e0072071272111803c10152130023bb0b03b90653b715d05f0ac20d06420b0f92090d6c1b0018e00d5732072000bc45853be1b70590f40af7bc21500050d2bd10a0af00e1b71931b51921b314a1b11490006bb1ba1b80cb21654b15c6f814c1b91266dd1250080c850c20d52e01e7de0827fa1231bb00510400dbc504b10712264c02963001d60f00f10900ba26000cc72620007bd2bd10a0af07d40b1ac41514641315b41115a40f1ab40d1aa4171a92660182611d625d1829531d32631d725f1d52651d85d10ca5f70e95cd0945cf0ea5d81165db0a95c81155c00e85bc0e75ba1145b80aa2c00202bf1105a009d2bb0332b90232b70322b50222b30377d103c7d30c97fb07e7d50a82bd17d7dc14b7df0967cc1137c40e67c01127be0957bc01926917c0b506a41907c26b017c710e164c02963001d62f03b6260256240a762200c61f02861702761302d61102a60f00f2c301fa26000cc726200010b05909d0202c109c2bf0ae54b1a805e180bc50cf2100e5213002c1b17b74f09d05d2172bb0332b90232b70322b50222b30372bd17d7bc01960f00f2c301fa26000cc72620005a010b05909d15371015220600720f21920d0f820b1242092187121a75642d756215021118005f0ae2be0202c109c54b1ebbc50d43be0163bb2053b92043b72033b52023bd1988fd1a13c1015213002c1b17b2bb0332b90232b70322b50222b303705d2172bd17d7be0957bc01961102a60f00f2c301fa26000cc726200074f5a010b05909d1e976f1ed0ae0110b10c777a1115201915151e56cf0716c20c41b409c5e818a5e11f77ec1847e51f61b11450081946f814c1b910e26601825d1822611d636710d2631d725f1d52651d85cd0945cf0ea5d10ca5db0a95c00e85bc0e75b80aa8a61d47d103c7d30c97d50a87df0967c40e67c01127bc0193690141bb00500700626917c0b506a26b0170b3010c710e163f05f63605463001d6260256240a762200c61702761302d60f00fa26000cc7262000bc454a2c110b09c2d61b600e1b31436bf1e36eb18c5101ec53c18d76a1e879618b0ae0110b109c0b506a0b3010c710e10005e95e05d05bd2671ba1b81b41b000909c2d56e22d41b600e1b31596d22d35351fe5252d278f1fd77f1f50005e05d02671ba1b81b41b00b100909c00405915205d00305f0ae562150c1b01c2be0202c106a05b10f71111f2bb0332b90232b70322b50222b30372bd17d7bc01910a09c60f00f2c301fa26000cc72620000b506a2162bc02054b1eb2bf1a68fd1a15a11a37a509c5f60607fa1239a806110400d10707096a06f5b809d7671a456315274e0e505800421118005f0f43c101521300205d003c1b0af26801825d18525f1862611872631882651892670cb05b10f71111f2bb1e62b91e42b71e12b51e02b31df2c10c646e1d226b017c710e164c02960f00f2c301f10900ba26000cc726200010a0b509c1a020e00720d19f20b19e20919d21118021300205f0f4c1b0af26801825d18525f1862611872631882651892670cb20715326b017c710e10007110b511f1a45631a576609d2be1f25b906f2bd21596b0707bd12210600d2b91e42b51e010b11f50c10f1050619a90605f709c7a41a35a011e74e0e521118021300205f0f4c1b0af268,
0x105e05c15a2f26ba01b00814850d0af10b17dbc504b0002bd1b915720a36201a3651903612f187c20936708035f12c8801b46d32f089022b52404052002153405a7d40cc7d00817e416810400d1070ef7ce02c51e1006e31696cf0eb6cc0db1b014300400a00901b6bb0cb3690141bb00500700650d0af10b17dbc504b63605462602562200c62104310900ba26000cc72620002bd1b81b61b400214301a36305b36708036519088a0a18801b489022b52e01e52404053405a7de0827d40cc7e416810400d10706c7c00dc5102296e32ef6be1433611e235f0936dd0676d315900901b1b200e6bb0cb3690141bb00550d0af10b17dbc504b63605463001d62602561302d10900ba26000cc72620002bd1b81b61b41b000514300a00522a0030396dd1016ca18300052f51c1b700800615600d10514f1070977e10767c40485311f051412b35f0c26c20c41b400e1b914800400a0091186bf1e71b117e1bb005007006bc504b10b03c00306d1b70cd1b30ed63208762200c61702710900ba26000cc72620007d16ce52151050e2bd1552ee00200a0052296d31596be1430005255101b300800615414641407d41115a40f1ab40d1aa40b1440b506a41907cc710e100041641226714621920e00720921820d0f820b12400071321221020615301825d0ab2610a025f07476906e78809b0b00110af09993721e26715a2652282631ad26917c0b506a26b0170b3010c710e10005db5ba41115201826305825f07478809b9372ed26102b25d02677a0660b00110af03f2671ab2651b39290d726917c0b506a26b0170b3010c710e10005db5cd40f1502ec264144c710e100040b1441529362eb2bf15352e14a7d22ea9702e97bf22798e1b298c0c198210c7d008110400d10b1509a82145be2e846722546322620600720f22374e0e521122420b2222092215f61177a421176c2e71071b196c0d197c0b55ba06e5ca04720d16521300205d0030b0011c1b0010af01397e0adbc50b477b0267780fc7680ab26917c0b506a46e1d20b3010c710e163208763001d6260256240a762200c62104361102a10900ba26000cc72620005cd46841641525d14a00d1050821070557df0087cc0245850ac57212a05e00405b04605904d7320f172504c72116771204110b0c956502e57600963001d6240a761f02810900ba26000cc72620007d37d17be2bf20705c15300a00306d0051006cf0eb6cc0db00901b1b000e6bb0cb1b71271b51b01b91af1b31663bf2e651f02c7cf0ff50d0af10400d2bc1f22b91e42b51e005a00410b15005f0ac05904d4632261070bf4672257320f172504c97c0b596c0d15200fe74e0e520600757609f5840fd5ca0475ba06e92806620d16521122420f22320b22220922146c22021300205d0030b0011c1b0011bb0050070060af013bc50b45cc05946907a77b0267780fc7680ab26917c0b506a46e1d20b3010c710e162104361102a10900ba26000cc726200098f98d98397f9374164152be25d1520202c10942b90232b70322b50222b30372bb0922bf10f7d103c2bd17d7bc01962200c60f00f2c301fa26000cc726200074f5cd46846646210b05c1500202c10a92b90232b50222b70912b307b2bb0922bf10f2bd17d7df0967bc01910a1db74e0e52112e521300205d003c1b001bc513f0072104650c04610be5da07597e0ad7320f146e1d263001d60f00f2c301fa26000cc72620009a998d9715cd52e46846646220710614a0e574f10f21118021300205d00305f0aec1b01c2be0202c10ca2b90232b50222b307b2bb0922b70917d50a82bd17d7bc01910a00d1050c198d0755db09b7890582620182612e446907a4650c04610be97e0ad5cc1ae9282e31070e225f04425d16496e11a77e04e5bc0b32671aa93721f92d15f91816326917c0b506a46e1d226b017c710e163001d62602561302d60f00f2c301f10900ba26000cc72620005d140d2640b11490e574f10f21118021300205d00305f0aec1b01c2be0202c10a92b90232b50222b307b2bb0922b70912bd17d7df0967bc01910a00d10515e9930fb5e116278f2e293d21b46907a4650c04610be97e0ad5cc1ae9282e110714025c01897a0da2610a025f0745c807378809b26715a2631ad93721e924,
0x10e163001d61702710900ba26000cc72620002bf26120d05e1850110b10730af0135c90da5cc05997b12f97e09010400d10705577b02b9240517cc0240b506a46e1d20b3010c710e162200c61f02810900ba26000cc72620005734172bf26110a1850110af03e0b10527890587760452620182611bc25f23125d16526714641718441309c2651dd5d90e35c90da5da0755cc05998b16097b12f98c0c197e09010400d1070557dc0d97cc02458211f10b10f5720dd05d0033b916e74e11d7200b6211180c1b01c26917c0b506a46e1d226b0170b3010c710e163001d62f03b62200c61f02810900ba26000cc72620005643be3b62bf20d20a20805e05b18400a0051f000306d35f0c26cf0711b41171b71561b115900915c6f814c1b92fa1bb00500700651f0b751d0b85301bb52e0f05240a452008b53413254a151bc507f26601825f07426308626102b25d02677713177e05c7a41ba78e0b278a1307791b678803e79716a77a0132651dd0ae0115d90e35e911b5cb0b55c90da5dc16d5da0755d00b15cc0595e00fb5f60600b112098b16099b23097d0ff97b12f98e1b298c0c198210c97e09099215e9a806110400d10b10f94412d7ec0369261027ce0569240517cc02405d0035920355740625720dd1070ecc1b01c74e11d7400a372216c7200b67dc0d926917c0b506a46e1d226b0170b3010c710e164c02963f05f63605463208763001d62f03b62602562200c62104361f02810900ba26000cc72620005834173be2bf21020d05b18400a00306d0051006cf0eb6cc0db00052151e1b10080061591b46d315988108036601a36505d36305b88a0a100400a00303935f0936dd0671b200e3690141bb0050070063611e2000bc453552f5251b81b61b41b00081172f920e00720d2f82092f700071921221020a20610e1946f814c8a61d41b91483690141bb00500700654b1a800916bbc50cf2100e574f1b505e10d5a01a67fa12310400d1071227bc1a556210e21300257600910b03cc1b01c64c02962200c60f00f10900ba26000cc72620007d158558257b57256a5665642bf10d0c850c1b900916bbc50cf2101532070f17330ac7101b871210505e10d213002c1b01c00058558257b57757256a5665645622bf10a10e00405b08805904d73008972507720e0c520b0e420d15a21300205d003211180000c1a58558257b57757256a56656405e10d00405904d05b22f72508a71822e00057756a20b05e05c0e422d05800405b05072910471404a2080072070c500057b56656421221020e20c20a05e05c0c520772822d05800405b04671204100057b56420705e05c0c522c26601826106325d0ab25f08526308676f05776906e76b08479703826917c0b506a26b017c710e10005e85c85c05bc5ba53d2640b10ae21d9342f60b00110af03f9290fa0b506a0b3010c710e10005d85cd41309c0697670c50ae0110b111750d0c800915c6f814c1b910e7a40e436710d54a09c2660182611d62631d725d18225f1d52651d85d10ca5f70e95cd0945cf0ea5db0a95b80aa2c00202bf0ae2bb0332b90232b70322b50222b30371bb0057d103c7d30c97fb07e7d50a82bd17d7df0967bc01926917c0b506a26b0170b3010c710e164c02963001d6260256240a762200c60f00f2c301fa26000cc7262000bc410b05f0690182670b725d0fc2610a025f07477904778809b0b00110af09993704f5850ac05e17f2631dc7321b75da07526917c0b506a46e1d226b0170b3010c710e1000c1a98d5e85d15cd5ca53d51f4172be26420f17f01825f04426102b25d0fc26722c77e05c77a0137791b679716a0ae0110b110394412d92610259203557407805a00405917f8ee12e8d00a23be0163c101505d0033b50f73bb0f63b91a23b714d7400493bd15826917c0b506a26b0170b3010c710e1000c1a5e85d15cd5ca53d51f41726426220f05e17f2f594412d5922f40b00110af03f92903a57704d7400497250770b506a0b3010c710e10008ef5e85cd41720f05917f2f358208805a00405904d73008972507720e00720d15a57321205f1b55a021374e0e521300205d0035840fd57609f000c1a9a998d98a97f97a46d21020a20820617b00405907205b0dd7330647200b600058557220d,
0x15bd11a5670315bb0d110b0955b906f98210605d0031bb00500700698c1337e523341315b97d1b19730a696f0e27c106c96d0bf7bf06b96b0707d503dc1b01c7330d671404a0b506a46e1d20b3010c710e163605463001d62602562104361702761302d61102a60f00fa26000cc7262000bc48d37de58a57a2bf2672102091071861e71b117e6be1186cf1071bb00500700600816b000bc453552f52552151e51451050e1851100070061b4117000bc453552f52552151e51400816b00720d0642090d620f07720b08a20704c21300221118073207272404d000c1a58557757205e0591550b15d10d898210692d08c7d503d57b10d7d012358404f9360995da0755830d956b03057302456703156502e98c1337dd0ec7c50977cd0557c106c7bf06b46e1d263001d62f03b62602561f02861702761302d61102aa26000cc72620007de4172bf1070af12303f92903a5cc05957709e97e0de46e1d262200ca26000cc72620007d04172bf1070af12311d0ae0110b10475cb0b597d0ff7ce05657407805a00405912221118005f0c821300205d00358601258400857600910b03c8d00a2c1b01c7780b77e014f7de0827d00810b506a46e1d20b3010c710e163208763001d62200c621043a26000cc726200051f3bf2bf26710511d00720f0772070f220d06420b0f92090d672404d73411c7320720005875855772122100591221b65cb0b597d0ff9261027ce05641614657407841315b7780b78d00a246e1d2c710e1621043a26000cc726200051f3bf2bf2671050af05b11d2fc6cd10000400a0030396dd1011b61171b11590070061b9148000bc453552f52552151e1b400811700a00306d00512b6cf0716c20c40005215141b500800611011056b0305cc0597c51bd97e09097209a46e1d262200c617027a26000cc72620005c12bf1050af0f11a854a19474f1b58a61d46f814c1b914800916b5a01a63690141bb005007006bc50cf2100072070f17fa12320f1b720b23220d1342091197330ac72916f72509858400857a03d5760097de0827d40cc7d008110400d1070c8213002c1b01c64c02963001d62602562200c10900ba26000cc72620002bf10a05f0c81a55621b87111b950d0c87bd122bc50cf00916b21000720f1bf2091be20716720d0f820b12472012a71210521300257302456502ec1b01c7cd0557bf06b61f02861102a60f00fa26000cc72620002bf10705f0c800d10508110706b7d10097be02e57709856410505e18510b10f05d003c1b01c2be0ca74e11d7241347130f862200c61102a10900ba26000cc726200026120d0ca00a00306d00512b6cf0716c20c41b41171b11591b715651f02c51d02f7cf0ff7cd12f97c0b597a0da5ca1035c807392610292405157406257215a05a00405f09805907257603a58404f4161bc5150487c51bd97209a05d0039280665c005793609b00901b6bb0cbc1b0011bb0050070060b001153405a52e01e52404052002150d0af1b9157bc504b0af0132bc1f22b91e42b51e05da0755cc05910b07e98c0c17de0827d40cc97e0907d00817e41687fa1237890a077b02b76e06373306472413472216c1040a826917c0b506a46e1d20b3010c710e164c02963605463001d62602562200c62104361f028617027a26000cc72620002be26120d0ca155bc504b10600d2bc1f22b91e42b51e010b0a810900bcc72620002be2611040a81d65d10ca7d50a85b80aa2c00202bb0332b90232b70322b50222b30372bd17d7bc0190b506a62602560f00f2c301fa26000cc72620002be26110b0a80676dc0391b200e0021431b50716ce15550f2fb1b71561b115952e01e5200217de1337d00de98d07597f0595db03e5cd01300901b6bb0cb0ae01151d02f5110dc51f02c50d0af1b91570b10572bc1f22b91e42b51e05c109a10b0191bb0050070067890a077b02b76e0637cf0ef9730a67cd0557c106c7bf06b7bd1220b506a46e1d20b3010c710e163001d62200c62104361f02861702761302d61102a60f00fa26000cc7262000bc42be2611071041550110af03e0b10575da0755c109a98c1339730a610600d1050827df00858515a57318510b10f05d0037890a076e0634161bc74e11dc1b01c26917c0b506a46e1d20b3010c71,
0x158557752020b05e05b0ec16541703a26102b92803f77a0135cc05997e0de7d100957704d05800405b03574004972507720e0d905f0c859303605d00310b0967ed24158400846e1d263f05f63001d62200ca26000cc7262000c1a7df41040e40c2bf26626425c1070af0d91305dc16d78b24098e1c42620187e101226102b58711c77a0137350f25cc05920600797e0de2090d67d100973207257715505800405b18b5830d97dd0ec52417241407d41708c41317125f04492c0d877e05c5d00b19821067d503d57b0c521118020b18a20d15a05f0c856b03057302456703156502e10b09521300205d0037c50977cd0557c106c7bf06b40b14426917c0b506a46e1d241907c26b017c710e163208762f03b62602562200c61f02861702761302d61102aa26000cc7262000c1a58541040e40c2bf26626425c20e1070af0d930772823f20c00720f08920904a207041213002211180731088715050713046000c1a58257a56656452520a05e05b18b22f71822e05a0040590727330f900058556a20b05e05c18a30625e01826330526917c0b506a26b017c710e1000c1a41626626426025c20f16500405b08805904d73008972507720e0c520d16541704f58510d20b0e42111805830d956b03056703156502e57600957302457a03d05f0c82be1837d41067d00de9830b197f0595d105c5cd01377f16477b02625c01826518a2630582610a025f07441115278803e9360995bb0d110b09521300205d0030ae0117dd0ec7c50977cd0557c106c96d0bf7bf06bc1b0010b118726917c0b506a46e1d226b0170b3010c710e162f03b62602562200c61f02861702761302d61102aa26000cc7262000bc45db26610710d00a0051f000306d35f0c26cf0711b411753423e93c21a5e00fb9921c07e52335303045241378d630358b1c573930293823d5dc16d98e1c47e101258711c7353011b11590091895200a551f0a28d20b98d123c05800405b0dd72216c7200b620c0c520f30053d2ff52e23b41407d41704f20b0e458510d21118056b0305830d956502e57600957505657302457a03d05f0c85670313be1882be1837d41067d00de94516a9830b197f05921300205d0035e911b10b0955d105c5cd013c1b0011bb0050070067cf0ef7dd0ec7c509799b14e7cd0557c106c7bf06b41323a40f1b340d23979607977f13677b03440b14426917c0b506a46e1d241907cc710e163f05f63605463208762f03b62602562200c62104361f02861702761302d61102aa26000cc7262000bc49374102651070af18a00e1b52381b70cd1b30ed1b91261b10ba6ea2376cf1076dd12500053c52f5211ba0091891811b115900901b6bb0cb51f02c51504851d02f5110dc52404052002150d0af1b91572bc1f22b91e42b51e01bb0050070067cf0ef7c50977cd0557c106c10b03c62200c62104361f02861702761302da26000cc7262000bc47d57d12be10718322a00400a00310888108036601a36520b3631816ca18335f0c31b600e3611e21b31541b51103690141bb0050070061b9148000bc452552151c5145101b00081810b98d30530580043bc01605b0dd3b916e3b51217200b620c0c520f1583bb18820b0e421118056b03057302456703156502e05f0c83b71ef7c50977cd0557c106c7bf06b10b03c3c101521300205d00357a03d57600962200c61f02861702761302d61102aa26000cc7262000c1a7d57d13be2bf1071881583bc0163b91a23c10153b50f7000c1a3be3ba3b620f05e1580c521300205d00320d12920f0f6000c1a57b5665643bb21020a05e18801826106326507925f08525d0ab26304576f05779703876b08476906e7770525c109a5e911b5bd11a5bb0d15c90da9730a699b14e96f0e296d0bf97b14026917c0b506a46e1d226b017c710e163f05f61f02861702761302d61102aa26000cc72620005db2661070b118700a0031c30051006e31696cc0db1b000e1b315400901b50d2fe7672fd6bb0cb1b92361b71351b51c23bf0a552118552e1da5240a453413251f0b751523551117050f1c193704f77e04e78e16277904776f05776b08476906e5850720b00110580045e00fb0af12392d08c93d23405b05005f0c85d00b15da0759921c04161465cb0b55c109a,
0x10ae01026506a0b10b35cc0595d90da5e911a5bd02097e0de98b10c99b05f96f0e22610a810600b10b17d2bf09e5210d01050810009459239219197d05772bd16a1dd0b506a0005d85cd26506a1da0b506a0009365db52e1071951d80b506a0005da5b92651941d70b506a0005cc5b92631931d50b506a0005cc5b925f1921820b506a0005ce5b925d1821d30b506a0009535f65d95c95c15bd5bb5b919131426917c0b506a000c1a41626120f17c0ca000c1a41626120d19023126917c0b506a000c1a41625f20d18d31326917c0b506a000c1a41625f20b18c22026917c0b506a000c1a46c4162be18b0c646e1d2cc72620002c110a0c61d9cc726200046d2c115b15bc710e10004132670e123a0b506ac710e1000413265168228c710e10004112651601b3c710e100040f26514e239c710e100040d26507e1ad0b506ac710e100041126302907e64c029a26000cc72620007fb10b00006164c029a26000cc72620009a810506114e63f05fa26000cc726200099b10705f24163f05fa26000cc72620007ed10715e23063f05fa26000cc726200099b7ed10514f1c0636054a26000cc72620009927e410705415e636054a26000cc726200099210514b168636054a26000cc72620007e41051411c4632087a26000cc726200098e7e01070871b2632087a26000cc726200098e10513314f632087a26000cc72620007e010509609663001da26000cc72620007df10b01d13363001da26000cc726200098c7de1071130c163001da26000cc726200098c1050c108263001da26000cc72620007de10508214b62f03ba26000cc72620007dc10b03b14162f03ba26000cc726200098b10710c16062f03ba26000cc726200098b7dd105106312628311a26000cc72620009847d61070cc106626025a26000cc72620009827d410702510c626025a26000cc72620009821050c90cc626025a26000cc72620007d41050a70c96240a7a26000cc72620007d310b03c03c62200ca26000cc72620007d110b00c0de62200ca26000cc726200097e7d01070de09062200ca26000cc726200097e10509008162200ca26000cc72620007d01050811b1621043a26000cc726200097d1070430ef621043a26000cc72620007cf1070ef0ff621043a26000cc726200097d7cf1050ff11361f028a26000cc72620007cc10b02814061f028a26000cc726200097b10714005561f028a26000cc72620007cd10705512f61f028a26000cc726200097b7cd10512f31061b1c6a26000cc726200097710716d30f61b1c6a26000cc72620007c910714430e61b1c6a26000cc72620009777c910511b30d61930ca26000cc72620009757c71050e60e6617027a26000cc72620007c410b0270a6617027a26000cc72620009731070a6097617027a26000cc72620007c51070971bd617027a26000cc72620009737c510511211261302da26000cc72620007c010b02d0e261302da26000cc726200096f1070e206c61302da26000cc72620007c110706c30b61302da26000cc726200096f7c110509509561102aa26000cc72620007be10b02a0bf61102aa26000cc726200096d1070bf06b61102aa26000cc72620007bf10706b22761102aa26000cc726200096d7bf10501901960f00fa26000cc72620007bc10b00f07060f00fa26000cc726200096b10707006046e1d20009a95f606011b46e1d200099a5e911a0fb46e1d20009935e00fb16d46e1d200098f5dc0e307546e1d200098d5da0750e346e1d200098a5d90da30a46e1d20009855d20d10b146e1d20009835d00b10ad46e1d200097e5cd0ad05946e1d200097f5cc0590b546e1d200097c5cb0b50da46e1d200097a5c909a30946e1d20009765c507d30846e1d20009745c307c09a46e1d20009725c106f11a46e1d200096e5bd0200d146e1d200096c5bb01f06f46e1d200096a5b901807d40b14441907cc710e100041641441241040e40c0170202c301fcc72620002c02be2bc2ba2b82b62b42b201101826917c0b506a26b017c710e100026626426226025e25c00d00d10900bcc726200010a10610400b0110b506a0b3010c710e10000b00ae0100163bb0b03b715d3bf0a53bd0533b90688e00423c10158d205e3b50d27330f972508a000c1a,
0x10ae53c1d126506a41309c5cc0595d90da5c106f56b0305e911a5730245bd0205670315bb01f56502e5c909a97e0de98b10c9730a67c509799b05f7cd05596f0e27c106c96d0bf7bf06b97b14010600b05f0c810b10f74e0e52110cf00613f21300205d00357709ec1b01c2be01d4150b426707f105081000bc57d003c21f40c0174111529360990005db5ba41641441240e0af03c19426400d25d1825db0a925f1922631935cf0ea7d303c7df01d5cd0945b80aa2610a82c00111050812bb0332b90232b70322b50222b30377d100c7bc00f10a0c62bd04b26707f000bc52be01d1e62ba0112b91e42b71e12b51e02b31df2c10c60002be2bc10a0c61f000400a1b10ba00306d00700635f0c26dd1cc6cf071000bc45315211b50080f10a452515477e04e1b200e5d00b11b117e00918998202551117050f1c152008b92d08c7d503d26610d52e19577a06653d0ae76b08476906e26506a57b0c55da0750b00105cc0595d90da5c106f5e911a5bd0205670315bb01f5c909a98c1130af12397e0de98b10c9730a699b05f96f0e27c106c96d0bf97b14010600b10508193704f7df00892903a7d10095651a75850725770b905800405b0eb9521a95a00f38fc1988e031c1b51c21b923671e24271910e8d30533bc0161b71353b50d37391cb72910472411971404a7330d620800720f15805f0c810b10f71315374e0e53c101521300205d003c1b0011bb005007006000bc44173be3ba3b83b62bf21020c20a2060eb0eb2bc0f158431b3c1015c1b00120f077000bc49538e173872872571f7187154173be3ba3b63b420c20605e05b0eb0f15762445702435660500009538e173872872571f7187154173c03b63b42bc05b0f10d620d06473204221300220f0f68e10b0000c1a5853bb21020605b12d14c6f915c1b91266dd12500054b52f1ba0090f91e71b10ba6be1186cf1076dd12500816b5151ca8c713b56b12d5c10f151f11d51117053413252008b26600d1bb00526305826503426102b25d02625f08552413752e0dfbc50d478e0b278803e77a01376b1c73be0160ae0103bd1c90b10b38d60ce5bd0205da07557a03d5cc0595e00fb96f09598c0c17d40a797e09099214b10400b10706c7c00312be0112bb1e62b91e42b71e12b51e02b31df2c10c610b00c7d00f991810a3bb0b03b90650009538e17387287185775715674173c03b63b42bc05b0f123576f31a5142468c631991c13a0007185c056b4173bf2670af05b12d1915d81165f70e95c81155c00e85bc0e75ba1145b80aa2c00112bb0332b70322b30377fb0007dc03b7cc0287c40277c002d7be02a7bc00f10a1f22b93182b53172bf09e0009537d05772bc0f90f920a0072090d600073321221020e20c2060d60100af03f0b10bc5cc0595c106f97e0de9730a610600b1050817d116a94412d93631692903a5920bb57705e8ee1738d30533bc0163b906591c13a8e00421b71743b50d256a18a7330f972508a20a0072090eb3c101521300205d003c1b00121118010b17d000bc45854173be3ba3b62bd20e20c20605e05b0eb01a36708035f12c36505d36305b36113988010888a1380021431b51105150487c511297206f5c00bc0b00100af03f52e01e5240405cc0597de0827d40a797e09010400b10716a00901b6bb0cb50d0af3690141bb0050070061b91575200212bf00910b00c000bc494593792891d7d15762bd1b616a0396dd0670021431b200e1b715652e01e7de11398d0755db10d2670a452518177e05c1b51101b11590ae01000901b5d00b10b10bc6bb0cb50d0af98202551f02c5c106f51504851d02f5110dc1bb0050070065200211b915710b17d7d51837cf0ef9730a67c50977cd0557c106c000bc494593791d7d12be2bd10716a03e7890f00ae01026610d0b10b35da0755bd02098c11396f0e210600b1050827df01e52f0396dd0671b200e1b10eb6ce06d5200217d016a92231594412d5920bb8ee1733bc0163b906592024591810a3b50d33c10150021438e004257624457024356e109566050c1b0011bb0051b915710b17d1b71351b51c27330d672411971e24271c1c871404a000bc45854173be3ba3b62bd21020905b0eb16a79608626200d25f08526708b25d02676b1c777a013,
0x17bf06b3b501d5760093c101521300205d003c1b001bc501c0007d13be3b83b62bf10705e05904b09d05800405f06905d003c1b001bc501c00010b05a03c32236601a36532136332036131f35f14787b25151f02c7cf0ef10600b1050967e10765312500021436df24f6cc0db2bc0c61b000e2bf0c810b0691b31661b51b01b91af05e0f51b712720600721120c20f0f720d12120b0d22090d3213002c1b0013690141bb005bc501c0003be3b501d00d26513625d16477e05c5d00b19820257d5188c1b01c2630582610a025f07478803e0ae0100b11875da07598c04b10600b10b00c7d003c2be01d10509097f0595cd0a926707f3bf0d4000bc501c0072070f520b0d22090d33b40163bd1733bb24720d0a37410358ef0bb20f0895930367310887ed14f58312099a11a4160175e803841316841116040d07e7960792640ea0b00100af0cf05a0040591225860125840087e00967de08210400b1070a93b90f34150b421118040f1503b71ef05f0c83c101521300205d0035da07557600910b00cc1b01c98c04b7d003c2be01d3bf0d4000bc55cd0a90d620704c20f08973204272405e73108858400805a0042111805831207de0820590b905f0c820d16e21300205d0034160170b001010400b57600910b00cc1b01c41316841116040f14e40d07e0af0cf1070a97d003c2be01d2640ea4150b48e10658d3068000bc55cd3b90f300720910420b08a7280ce72405e8d71c98d30533bc0163b90658e00427330d620d16c20f0893bb13c3b50ee2070417310887230628d107871304658312057505656502e4160177cf0ff7bf0194130fa97c0b596c01f9280665ca0475ba06e77b0267780fc7680ab25c00d26110e25f0f32630ea05a00441114505912240d1495dc0e35860125840085d00b157a03d21118098e1337e00967de0829820c97d40a740f1503b71ef05f0c83c101521300205d0030b001010400b5da07557600910b00cc1b01c0af0cf1070a998c04b7d003c2be01d4150b426707f3bf0d4000bc55cd2640ea00720f0892091c820724e73108871d10971b24d20b0e458312056f17556d24c56b03005a0044160177c911b7c70e67c511241114505912240d1494130fa97607d97407c97206f5dc0e35860125840085d00b12111809280665c41cd5c224b5c005798e1337e00967de0829820c940f15005f0c821300205d0030b001010400b5da07557600910b00cc1b01c0af0cf1070a998c04b7d003c2be01d4150b420d0ca77b02b77224a77024976e063000bc55cd26426110e01f5ba08d96d0199160bd7be02e56411f3b931e8cb31d20b1ce20904a58312071d10971505041601756f17556703105a0044131717c911b7c109541114505912292c04e40d14997607d96e0205dc0e35860125840085d00b12111805c41cd5bc08498e1337e00967de0829820c940f1503b71ef05f0c821300205d0030b001010400b5da07557600910b00cc1b01c0af0cf1070a998c04b7d003c2be01d4150b43bf0d477f04477224876a085000bc55cd26425f0f30428e10657330d63b80162070833b50ee20f0493bd1733bb24720d15a7230628d10787410358ef0bb05a0045730245750565930360591227cd12f7cf0ff7ed14f58601258400821118097a09a97c0b599a11a7e00967de0823b71ef05f0c83c101521300205d0035c80525ca0475e803810400b57600910b00cc1b01c0b00101070a97d003c2be01d0af0cf3bf0d479608677810b776045000bc55cd2630ea00d26305825f07478803e5da07526503426102b25d02698c04b26707f77a013000bc55cd0af0cf00d26305825f07426102b25d02678803e77a0130ae0100b118726506a5da0755d90da98c04b26707f98b10c000bc55cd1070a900720904a20f04920704171505074103571304605a00420d15a05915520b0e458400856b03057302456703159303656502e7de1137c50977cd0557c106c7ed15e7bf06b21118021300205d00310600b05f0c8c1b01c57600910b00c2be01d7d003c1050c1000bc598c04b02941001726200d40d15f25f04492c0d877e05c5d00b19820257d503d57b0c520d15a20b18a5840087de11398d0755db03c20f16526102b25d02641703a40f0d777a01392803f0ae0100b1,
0x120605e0590280163bf0a53bd0533b90688d205e3b50f572504c20600720b02220f0283b73275c507d97716d20d0b63bb17620904a7210dd8cf0e08c31cf71505057603a57305156710a4160174150fe40f0d792800f26506a41309c5d90da5c106f5e911a5bd0205bb01f5c909a98b10c9730a699b05f96f0e296d0bf97b1402610a810600b5210d040d1634111611050812111802bc0c691901192502710b00c5cc0003c1015213002c1b001bc501c0007d02be05e05b0220223b50d2c1b001bc501c0005e85c45c05775204173b626426020b05e05b0220a58d205e3be158725077c1b001bc501c0005775203ba3b620f05e05b0281696e21c353405a1b009d0021437e40541b71561b50239930fb52e01e5e10b27de11378f12898d07525e00d5db10d26304526708b25d02677713177a0130ae01026506a0b107300901b51d02f5d90da5150485c909a6bb0cb7cd05598b10c7c509797b1402610a81b915750d0af5210d010600b1050812bc0c610b00c5cc0001bb005007006bc501c0009257d02be02712b00400a0030396dd1cc6c20c4007006bc501c00052f5141b500802332677224892024525e00d2630457771315c909a97b14010600b10b00c2bf09e7d10212bc32546b32456e10971c1ce1050c192405198d07526708b25d0264150fe5720e05db09977a01392803f8ce1760ae0103ba0160b10bc3bf0a53bd0533b906893704f91c13a8d205e2111805850ec56a0e472508a97e0ad5cc0003c101505d003c1b001bc501c0005e85c45c05775204173b63b426426020b05e05b02200a00303900512b6dd1cc6c20c41b40115300767e008798f0e35dd13078b24026200d25f08576b1c752e01e7de11398d0755db10d26708b25d02677a0130ae01026506a0b10b300901b51d02f5d90da5150485bd0206bb0cb7cd05598b10c7c509796f0e22610a81b91575210d050d0af10600b1050812bc0c610b00c5cc0001bb005007006bc501c0009197d02be0112506df24f0021431b009d1b715600901b6bb0cb1b915750d0af2bc0c610b00c1bb005007006bc501c00053152f51c2be1b401100d25f08526304526708b25d02676b08477705277a0660b00100af03f5cc0000009285c85bc5ba52026426000f0112c10942b90232b50222bb0927d100c2b70912b307b2bd17d7bc00f46907a4650c04610be97e0ad5cc0000002be10b00c1a99531915a011e5d81165f70e95c81155c00e841618b46d15b5bc0e75ba1145b80aa74e0e52c00112bb0332b70322b30377fb0007dc03b21118005f0697cc0287c40277c002d7be02a2b90232b50222bd17d7bc00f10a0a92bf05905a03c213002c1b001bc501c0005cc00009097f05910400b1070b410b0c70005cc2bf05910f74e0e521118005f06921300205d003c1b001bc501c0002bf10b0c71447c817556e10971c1ce20a00720904a20f04920d0a320704121118071505074103571304605f0c856703159303656502e10b02a05a03c7c106c7ed15e7bf06b213002c1b001bc501c0005cc2bf1070b41ae9283230b00100af1234161464130e126610d5da07598c1137df0085851555760097d00de5730247cd05505800410600b05f0c82be0a910b03c10509097f05905d003c1b001bc501c0005cc05a03c0c777a1110b00100af03e7890f026610d5da07598c1137df01e52f09d1b11591b511052002151d02f51f02c5150487d00de7cd0557cf0ef7c509700901b10600b6bb0cb10509050d0af1b915797f0592bc0c61bb005007006bc501c0005cc2be10a0a90d620f15820716620d0643bb0b01b200e7320728e00d51b70f458407f52f09d1b11591b511000901b6bb0cb51d02f51f02c51504852002150d0af1b91572bc0c62bf04b7cd0557cf0ef7c5097211180213002c1b0011bb005007006bc501c0007d13be3b83b610a10705e05904b0676dc0391b200e0021431b91571b71561bb005007006bc501c00052f51c2bd1b41b000809d04f41618b93619546d0fd5da07598c1137df01ec1b001bc501c00058452e2be2bd10707f18658b1c526610d7391cb5da07557b0c520800798c11320d1297df0083ba0165851553bd05320f07720b08a20704c57302456703156502e8d20b972404d2111807cd0557c106c,
0x10b105f01810b00c1b602298c0c17de0829820c97d40a77d00817e41419a806197e0ad5cc0003c1015213002c1b001369014007006bc501c0003be2be20610502316f57a08c92c04e77f04425e00d2670b82630457770525c909a97b12f7cc02f51c15652e01e5d00b11b60227de0829820c910400b1070bf26503425d02696c01f77a0665ba08d0b00100af03f92903a9160bd41618b46d09f5770985641052610ca72823f7241347130f820c01820720820f02820b02300901b6bb0cb3b501d1b915750d0af5200212bc0c67d001110b00c97e0ad5cc000c1b0011bb005007006bc501c0002be05f01801d3bf1d08d32520005213b501d0730b00105c909a0af09997b12f92405193704f7cc02f41618b51c15646d0fd5da07552e01e1b602298c0c17de08210400b1070275850ac57212a7321b77211bf00901b6bb0cb1b915750d0af2bc0c610b00cc1b0011bb005007006bc501c0002be20f05f02804f41618b93619546d0fd5da07598c1137df01e52f09d1b11591b511000901b6bb0cb51d02f51f02c5150481b915750d0af5200212bc0c67d001110b00c7cd0557cf0ef7c5097c1b0011bb005007006bc501c0005842be1070270100af0d80b108d92d08c9160bd5d00b141618b98202546d2555bb01f7d518396d0bf10600b1050221b71742112543bf1d08d30683b833457b16f7282325200212bc0c65641057d001110b00c72508a713124c1b001bc501c0002be20b05f02301a36708035f12c36505d36305b36113988010888a1380021431b50f100901b6bb0cb53007652e01e5240401b915750d0af5200212bc0c610b00c7e00967de0827d40a77d00813690141bb005bc501c0002be1b610502201841618b46d09f5770987240225200212bc0c67d001110b00c97e0ad5cc000c1b001bc501c0002be20e20c20a20605f01833372916f57a08c92c04e77f04425e00d2670b726310b7790475cb0b597d0ff7ce02c51e1171b50f153007652e01e5d00b152404053405a7e00967de0829820c97d40a77e414110400b10707096a0185b83329143315621b87111b921002326503426102b25d02677a0660b00100af03f92903a00901b5770986bb0cb7240221b915750d0af5200212bc0c67d001110b00c5cc0001bb005bc501c0004172be20e20c20a20605f01801a36708035f12c36505d36305b36113988010888a1380021431b715651d02f7cd12f97a09a5c807392405157212a7211be1b50f153007652e01e5240407e00967de0827d40a710400b1070bf96c01f5ba08d9160bd5641057131530b00100af03f92903a00901b5770986bb0cb7240221b915750d0af5200212bc0c67d001110b00c2080075cc000213002c1b0013690141bb005007006bc501c0004172be21020e20c20a20605f023119208007211254213002c1b001bc501c00072452120e20c20a20602233021000720d13420f1bf20b2532091be20716772509872012a57603a57305141601741116140d1634150fe40f0d792800f5210d02610a892502791901105e02226506a41309c5c909a51d02f5d90da5bd0205bb01f97b1407cd05598b10c96f0e296d0bf2bc0c610600b10b00c1050815cc000213002c1b001bc501c0007d02be0110163bb1293b719920c0285d20d19840cc7d732f5e00fb99205452732e7e505a5351c388332d6e31695d00b19820257d504052510888108036601a35f14787b25136505d36305b3611396cc0db88a1381b009d0021431b502320f0771b715652e07f20b08a20704c3bf0a53bd0533b90683b525272404d5851558d20b905800405b02257603a57305156710a4160174150fe40f0d792800f26506a41309c00901b51d02f51f02c5d90da5150485bd0205bb01f5c909a6bb0cb7cd0557cf0ef98b10c7c509796f0e296d0bf97b1401b915750d0af5210d02610a810600b40d1634111612bc0c610508191901192502710b00c5cc0003c101505d003c1b0013690141bb005007006bc501c0007d02be05e02232c26600d26321c78032b78e16293d23492f32a58b1c557d32925d1647391cb72b32825f04477e04e0b00100af0d892d08c57b0c55651a771315320800721118021300205d003c1b001bc501c0005e15d35d156652641726426020e20c20a,
0x1005007006bc501c0002be05b02a1317760b826600d26305825f12826503426102b25d02678803e78e0b277a0130ae0100b11039240515c909a5cb0b55720e097b12f97d0ff8ce13e7cc02f7ce02c51c15692610251e1170091073be12757406252e01e52404053405a5200211b507121118072208341618b2bc0c66ce0cd5da0755e00fb05f01820602346d02810b00c1b602298c0c17de0827d40a77d008199214b7e41415cc000c1b001007006bc501c0002be10505b02a25897d0ff7ce02c51e1171b50f153007652e01e52404053405a7e00967de0827d40a77e414110400b1070bf96c25557406256404605a00405904d57609f00901b6bb0cb1b915750d0af52002172504c7220837120412bc0c605f0182060237d001110b00c97e0ad5cc00005d003c1b0011bb005bc501c00046d2be0283385871225840fd05800405b0788d00a23be02357525857609f46c18b41702a97d0ff7ce02c51e1171b50f153007652e01e52404053405a98e1337e009698c0c17de0827d40a77e414110400b10702800901b6bb0cb1b915750d0af5200212111802bc0c605f0187d001110b00c97e0ad5cc00021300205d003c1b0011bb005bc501c0002be2060230100b10380af01379607977b03426417f20e0d620d06473202a5e911a99b14f7ec13d53c08f89808e5cb0b536601a97d0ff36505d36305b7ce02c88a0a151e1173611e200400a1b10ba1b50f100303900917835f0c36dd1016d217753007652e01e5d00b152404053405a1b91575200211b60227e009698c0c17de0829820c97d40a77e41412111802bc0c610400b05f0187d001110b00c1070285cc000213002c1b001369014007006bc501c0004172be20602a09993704f58515505800405b0e05730519251317760b826600d26305825f12826503426102b25d02657603a78803e78e0b277a01392803f0ae0100b102a5c909a97b12f8ce13e7cc02f51c1560091786d21775da07552e01e5240405e00fb1b602298c0c17de0827d40a799214b2bc0c610400b05f0183be02310b00c1070285cc00005d003c1b001007006bc501c0007324172be20602a0a026000d25f07478809b93704f58507225d0fc2650797970385e911a99b14f0580047ec13d05b0e053c08f2670b826304557305177904789808e7770529250735cb0b536601a5c909a97d0ff36505d36305b97b12f7ce02c88a0a18ce13e7cc02f51e1173611e200400a51c1561b10ba1b50f100303900917835f0c36dd1016d21775300765da07552e01e52404053405a1b91575200211b60227e009698c0c17de0827d40a77e41412bc0c610400b05f0183be0237d001110b00c10702805d003c1b001369014007006bc501c0007324172be2060b102a08c57b0ce72933792c04e0b001020e0d60af05c20d06441614677f0a473204226610d05a0045da0750590d598c1138e10df7df01e52f09d8d71375251811b51101b115900901b5d00b16bb0cb98202551d02f51f02c5150485110dc1b915750d0af52002141309c2111807d51832bc0c65d90da05f0183be0237d001110b00c5840277cd0557cf0ef98b10c7c50977c106c5cc00021300205d003c1b0011bb005007006bc501c0002be20610702814d3b61583bb0f620e0c520d15a20b18a57a08c57305156b13a56710a5650bd92c04e92507391d0bc9190b391708d0b00100af03e41614677f0a47890f026610d5da07598c1137df01e5251815d00b152f09d1b115941309c1b51109820255c909a51d02f51f02c5d90da5c106f5150485bd0205110dc5bb01f7d518397b1407cd0557cf0ef98b10c9730a67c509796f0e27c106c96d0bf58402710600b10502300901b6bb0cb1b915750d0af5200212111802bc0c605f0187d001110b00c5cc00021300205d003c1b0011bb005007006bc501c0003be2be2060233363bc0163bb1293b916e3b719920c00720f17f41618b46d17b26506a5d90da98b1067dc3355e911a99b14f7ec13d53c08f52c25789808e88825636601a5cb0b536505d36305b97d0ff97b12f88a0a17ce02c7cc02f00400a3611e251e11751c09d0030390091073b501d20913520b17452e01e52404053405a5200211b91261b10ba1b50712111802bc0c635f0c36dd1016ce0cd5d0,
0x1006bc501c00053c52151c1b50080271c820800720724e71d10971b24d56f17556d24c7c911b7c70e697607d97407c5c41cd5c224b20f17c20d19077224a77024920b18a56b03005a0047c511205912297206f5860125840085760095c00577e00967de0827d008176e06321118005f0c810b0c72be00c21300205d003c1b001bc501c0004162611050b102311297206f7c40305c00bc56a13b91c25f8c61ca51418553423e52e23b93c16293609b51f25e92710351125d5200a55cb0b550f25c3be01697d0ff91708d3bb25b3bd0533b90687ce0565bb01f8e225a8d205e57406296d0193b50f57350f272504c7220837be02e2060075640c520d18d20b18c78f12878907420904a8c31cf7150505670317c109552417296e02092c04e5bc08477f04476a08520f16525e00d25d14a41401740f15041114540d14926714641302205a0040591223b71ef5dc0e35860125da0755840085d00b157a03d5760095e00fb98e1337e009698c0c17de0829820c97d40a77d008199214b21118005f0c810b0c72be00c46907a97e0ad5cc0003c101521300205d003c1b001bc501c0004162642622601050b10220e126600d25f04477e04e92d17126102b25d02677a0669290fa5cc0000005d14132642620b10220163bd0533b90688d205e72504c20601e3bf13e3bb1768cf0e005a00405915520d15a3b71ef5840085760097de0827d008105f0c810b0c72be00c3c101505d003c1b001bc501c00057251d3b41050211c93bc0168d60ce3b90657291048e00422080077330d620f15805a0040591223b71ef58601258400857a03d5760097e00967de0827d40a77d008120b01b21118005f0c810b0c72be00c3c101521300205d003c1b001bc501c0003be3ba3b420c20610501e08a72405e8d30533bc0163b90658e00427330d620d0b672125320704171312405a00420f1580591223b71ef5860125840085760097e00967de0827d008121118005f0c810b0c72be00c3c101521300205d003c1b001bc501c0003be3ba3b420b10501b0a188b05d36401a35f0936dd0671b200e3611e21b533c36333b6e333a8911ff1b91483690141bb005bc501c00053452f3661b61b00080050180163bd0533b90688d205e72504c20600720b17420913520f1583bf13e3bb17620d15a8cf0e05730247cd12f97a09a5c801152c25788825636601a35f0c336505d36305b3b501d88a0a152019b00400a3611e20030391b10ba6dd1011b50716ce0cd05a0040591223b71ef5860125840085760097e00967de0827d008110400b51c1561b914821118005f0c810b0c72be00c3c101521300205d003c1b001369014007006bc501c00052f41641040c1b71060b100801100d25f04426102b25d02677e04e77a06626516892d1719290fa41201740f1505da0755d00b198c0c19820c94152592670b826304510400b92507377705210b0c72be00c5cc0000005c852d51d41641040c1060b101100c10a0110002be00c1039261025cb0b557423c97d0ff0b00108d00a27ce02c0af23d51e1171b50f19393395dc0e353007652e01e52404053405a00901b58711c3be1271b602298e1337e00967de0827d40a77e41416bb0cb0580042111807350f272208341618b10400b5200211b915750d0af7d001105f01820602346d02805b02a1070272bc0c605d003c1b0011bb005bc501c0002be10a01101a36708e36505d36305b89908f88a0a100400a00303935f0936dd0671b200e1b715651d02f3611e21b511051504853d13d52e0df3be04b3b90653b715d8e00d55840271b115951f02c7cf0ef00901b6bb0cb5200211b915750d0af2bc0c60580047d001110b00c05f01805b02a7cd0557c50977ed15e05d003c1b0013690141bb005007006bc501c0002be10702701a36708e36505d36305b89908f88a0a100400a00303935f0936dd0671b200e1b715652e01e7de11398d0755db10d2670a45251815110dc77e05c5d00b19820257d51833611e20ae0101b11591b51100b108d51d02f51f02c51504853d13d5bb01f7cd0557cf0ef7c50977c106c7ed15e96d0bf10600b10502a00901b9160bd6bb0cb5640465200211b915750d0af71204141618b2bc0c620602346d0287d001110b00cc1b0013690141bb,
0x101c0005653be3b83b420d10502718420904a71533f20c01e3bb12d20704171304605a0040591223b71ef5860125840085760097e00967de0827d008121118005f0c810b0c72be00c21300205d003c1b001bc501c0005643be3b420a1050220519250735c909a97b12f7cc02457215a20c01420f08973108858312020b18a56b01820702356502841602205a0040591225860125840085760097e00967de0827d008110400b21118005f0c810b0c72be00c21300205d003c1b001bc501c0002641060b101a13a91d0bc5c106f9731127c40302be00c00056b4171050b10180f11b41170090f951f11d52008b5240a45301bb53413254a15126600d26305826102b25d02626513625f04478a13078803e78e0b27a41ba77a01377e05c0ae0100b10b391810a5bd02052e0df96f0953be01e7c00318e00423bb12d56605005a0040591225dc0e35860125da0755840085d00b15760095e00fb5f606098e1337e009698c0c17de0829820c97d008199214b9a80613b50d371404a10400b2080077330d621118005f0c810b0c72be00c5cc00021300205d003c1b0011bb005bc501c00056441720e20c20a20610601401a36708e36318f36517a89908f88126087917900400a00303935f0936dd0675250183611e21b200e1b50271b71561b91481b11590091893690141bb005007006bc501c00053c52f52151e51c00a0bd91708d5bb01f96d0197be02e2be00c0005654171050b102801f5ba08d96d0199160bd7be02e56404605a0040591225860125840085760097e00967de0827d008171204121118005f0c810b0c72be00c21300205d003c1b001bc501c0004172071050b10230df8e00423be01e7330d62070833bb13c3b50ee72306220f0497410355930367ed14f99a11a5e80387960868d10785750567cf0ff97c0b55ca04777810b20d15a5730247cd12f97a09a5c805277604526202252f02826102305a0040591225860125840085760097e00967de0827d008110400b21118005f0c810b0c72be00c21300205d003c1b001bc501c0004162641060b10221375251788d60ce6d21777291041b600e1b52381b333e1b91261b10ba20800720b0ec6ea2376dd12557a03d7d40a752118900802853d12e3be01e20f0492070833bb13c3b50ee8ef0bb7410357230628d107820d15a5930365750565730247ed14f7cf0ff7cd12f99a11a97c0b597a09a05a0045e80385ca0475c805205912279608677810b7760455860125840085760092620227e00967de0827d008126102310400b21118005f0c810b0c72be00c21300205d003c1b0011bb005bc501c00052f4162641060b102808036601a35f12c36505d36305b36113988010888a13800200a00502a5241378d60ce72910420800720b0ec52102853d12e51f0a21b71563be01e51d02120f0492070833bb13c3b50ee8ef0bb7410357230628d107820d15a5930365750565730247ed14f7cf0ff7cd12f99a11a97c0b597a09a05a0045e80385ca0475c805205912279608677810b77604558601258400857a03d5760092620227e00967de0827d40a77d008126102310400b21118005f0c810b0c72be00c21300205d003c1b001369014007006bc501c00052f4162641060b100802819a1b400e1b10db36201a35f1471b30ed36118e6cd10087b33d6cf19b87d20036708e36517a1b914889908f8791793690141bb005bc501c00053c52051e51c1b600800502a01a36517a36708e36318f87917989908f88126000400a00303935f0936dd0675250181b200e3611e21b50271b115953d12e51f0a23be01e2070833bb13c8ef0bb7230628d107851d02120d15a5930365750565730247ed14f7cf0ff7cd12f99a11a97c0b597a09a5e80385ca0475c805205a00479608677810b7760450591222620225860125840085760092610231b91487e00967de0827d00813b501d21118005f0c810b0c72be00c21300205d003c1b0013690141bb005007006bc501c00052f5214162641b61050b100802801836708e89908f00400a0030396dd0671b200e1b11591b91485351171bb005007006bc501c00053c52f52552151e1b61b400801801a36517a36708e87917989908f00400a00306d36114235f0c26cf07136319a369014007,
0x17410355930367ed14f05a00405912241401799a11a5e803892806658601257600941316841116040f14e40d07e7960790b00100af01377b0347e00965840087de0827d008141701426401610400b21118005f0c810b0c72be00c5cc00021300205d003c1b001bc501c0003b410600901420b18a56b01856502820702320f04920d0a37410355930367ed14f99a11a5e803805a0040b00100591220af01358601258400857600979607977b0347e00967de0827d008126401610400b21118005f0c810b0c72be00c5cc00021300205d003c1b001bc501c0004171060140111b600e1b51101b91481b11591b315400918952e0df8e00427330d652417220701992c04e53d12e51101e5151ca51f01a8ef0bb77f1365d00b19820c98c701b3be01520f04920d0a37410355930367ed14f99a11a5e803805a0040b00100591224140170af01358601258400857600941316841116040f14e40d07e79607977b0347e00967de0827d008126401610400b21118005f0c810b0c72be00c5cc00021300205d003c1b0011bb005007006bc501c0005214163b83b41060110221b117e50f25c51d02191708d57301d5bb01f96d01972116751101e3be01520d0a37410355930367ed14f7be02e52417299a11a56404692c04e5e803805a0040b00100591220af0135860125840085d00b157600979607977f13677b0347e00967de0829820c97d008126401610400b71204121118005f0c810b0c72be00c5cc00021300205d003c1b001007006bc501c0005215144153b42071060191e76be1186cf1070081811bb005bc501c00052552151c5145101b002209596e0205bc0b37c00315661cf9183448c225d05a0040b00100591220af01358601258400857600977b0347e00967de0827d008126401610400b21118005f0c810b0c72be00c5cc00021300205d003c1b001bc501c0005114153bf10601e25992507351c3435c909a97b12f8ce34205a0040b00100591220af01358601258400857600977b0347e00967de0827d008126401610400b7cc02421118005f0c810b0c72be00c5cc00021300205d003c1b001bc501c0007205734153bf10601d0bc91c25f5c106f9731125142463be01520d0a37410355930367ed14f7c403099a11a56a13b5e803805a0040b00100591220af01358601258400857600979607977b0347e00967de0827d008126401610400b21118005f0c810b0c72be00c5cc00021300205d003c1b001bc501c0008c74153b83b410601b18a20a01456b01856502820702341601741525e9271035cb0b597d0ff7ce0565740788d00a220f04920d0a37410355930367ed14f99a11a5e803805a0040b00100591220af01358601258400857600941316841116040f14e40d07e79607977b0347e00967de0827d008126401610400b21118005f0c810b0c72be00c5cc00021300205d003c1b001bc501c00051f3bf10601a0225650273b90658e004273306420b01b20c0153bf11d51e1171b50f13b501d0090f952008b5240a452e0f05301bb53413254a15178a13026600d26305878e0b27a41ba5dc0e378803e5e00fb5f60603bb01698e1335da07598c0c199214b9a806125f04426102b25d02677e05c77a0130ae0100b101a05a0040591225860125840085d00b15760097e00967de0829820c97d008110400b21118005f0c810b0c72be00c5cc00021300205d003c1b0011bb005bc501c00026410601605e72504c8d30683b801520601e05a0040591225860125840085760093bb0167e00967de0827d008121118005f0c810b0c72be00c21300205d003c1b001bc501c0003be3b420c1050150f273425a2060d620f0f68e325b20d06473204205a0040590d55860125840087e00967de0828e10b021118005f0c810b0c72be00c21300205d003c1b001bc501c0003bb1050160533bc0168d205e05a0040591223b71ef58601258400857600972504c7e00967de0827d008120601e21118005f0c810b0c72be00c3c101521300205d003c1b001bc501c0003be3ba3b83b420c1050153418c13407130f83bc0163bb0b08e004205a0040591223b71ef5860125840085760097e00967de0827d008173306421118005f0c810b0c72be00c3c101521300205d003c1b001bc5,
0x10040590b905b13b8d30688c62613b800257603a92800f52100526106376f0570b00100af01241600d26506a5c909a5d90da5c106f56b0305bd0205bb01f97b14098b10c9730a67c509796f0e296d0bf10600905f0c810b0c72be00c5cc00005d003c1b001bc501c00000000720f04920d0b620904a2070417410357210dd71505071304605a00405900620b0e457603a92800f52100526106376f0570b00100af01241600d26506a5c909a5730245d90da5c106f56b0305bd0205670315930365bb01f56502e97b1407cd05598b10c9730a67c509796f0e27c106c7ed15e96d0bf7bf06b10600921118005f0c810b0c72be00c5cc00021300205d003c1b001bc501c0003b80020a53be04b8d20b93b71ef7d009e57603a92800f52100526106376f0570b00100af01241600d26506a5c909a5d90da5c106f5bd0205bb01f97b14098b10c9730a696f0e296d0bf10600905f0c810b0c72be00c5cc0000003b805900600b3b800558400652f00a51f0b751d0b853d0ae2660117790477770520b00100af01226506a5c909a5d90da5cb0b55c106f5e911a5bd0205bb01f97b14098b10c97d0439730a699b05f96f0e296d0bf1060095cc0000005210050755db19598c11393704f7df00841600d1060092be00c00058452e00600e1b91af1b51b01b31661b70f42060eb3bf0df3bb0b03b715d8e00d51b117e20d15a20b18a05800405b01352f00a51f0b751d0b851117050f1c153d0ae26601177904777705276b08476906e0b00100af01241600d26506a5c909a5730245d90da5cb0b55c106f56b0305e911a5bd0205bb01f97b1407cd05598b10c97d0439730a67c509799b05f96f0e296d0bf10600921118005f0c810b0c72be00c5cc00005d003c1b0011bb005007006bc501c0005855213b800500720f04920904a20704120b18a20d15a74103571505071304657302456b03056703159303656502e7cd0557c50977c106c7ed15e7bf06b10600921118005f0c810b0c72be00c21300205d003c1b001bc501c00058505b01300720f04920904a20704174103571505071304605a00405915520d15a5840087de12320b0e457603a92803f41600d57302456b03056703159303656502e7cd0557c50977c106c7ed15e7bf06b10600921118005f0c810b0c72be00c5cc00021300205d003c1b001bc501c0000af0120294100d926200d40d15f25f04492c0d877e05c5d00b19820257d503d57b0c520f16526102b25d02640f0d777a01320b18a20d15a5840087de11398d0755db10d92803f0ae0100b101126714626506a41309c5730245d90da56b03056703156502e7cd05598b10c7c50977c106c7bf06b10600921118005f0c810b0c72be00c5cc00021300205d003c1b001bc501c00041600d04526200d25f08525d0ab26106377705276f05776b08476906e26506a5c909a5d90da5c106f5bd0205bb01f97b14098b10c9730a696f0e296d0bf1060095cc0000002660b10110658e00d505800405b13b8c626156b0307c509710600905f0c810b0c72be00c05d003c1b001bc501c0005853b900b0f720e00720d12120b0d22090d32070f53b400921118005f0c810b0c72be00c213002c1b001bc501c0001060091d03be0158d30683b801120d0a35200fe]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4278123520 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4278123520) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4278123520 12 c_Sw_m5s4_4278123520 (by decide +kernel)

theorem lb_m5s4_4278123520 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4278123520 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4278123520 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4278123520

def f_m5s4_4294900736 (x : Fin 5 → Bool) : Bool := (4294900736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4294900736 : List ℕ := [0x10000000000000000000000000cf800000000000000000000001d40030c000000000000000ea000d8035a205400c0800000000000062c2b7e035c670400000000000000000000000000000000000000000000000000000000000000000000000000000000ec400b300000000000000015000322040001980000000bf800001510000040400a700000000000000018c0000002df605b0300300002fc00000000a8000e10000000000000000000079c27000a6d4000c04000000000000000000000000000000000000000000000000020f000000000000000000009e08ec7132000000000000000000007981e0000000000002ff0000000000000000023b000000000000000000007941d000da0000000000bf4000000097818000730000000000002fb0000065813c8448c4c57158551505300332000af00000000000038900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000341000008e220000000028a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e400700000038e001b9001111758f558f7472a2002071a1241ea6987ca95b090000000000000000000000000000000000000000000000000000000000000f2abc0000000000001650037aa5dffcb10ec29bf0028d002f800000000000018e000c100062170881ac4c21863000000000000000c94000012e00000002c662400c300000000000000000000000000000000000000003b50000000000a14000000083000000000028400000000000021a95ca3df30b8116100000000000000000000000000000086ec0530000014bc2400000000013f1e4000020d003080000080dfe248ae95af6955df0022700000000009f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344001f33f19900000000000000000000000000000000000003bc00000000000000000000000000000074c008de2d0000000000000000000000000000005023a000fb001290003a2e45a0c0500000038c4d2284710c5b00000000000000000000000000000000000000000000000000000000000000000003bb9ec72354df000000000000000cba1600177e6da529c4f5483b000000000031400002c500000000005600000000000000000000000000000000000000000000000000000c5f16c5400c5170000000000000100c400000000000000000000000000009d4000030f2866a0000000000000000009700000b0d2b8b93173db800000651939919200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea6c78bcdc00000000000000000000000000023c000000000000000003a500000c1ec80000000000000000000000155d2c800017434cdb1c4bb2787b3d91b3d51f00000000000000000000000000000000000000008c40000000e768b6992f0026600000002fa0fcc80481c09417003a35bba7001c2003a42b7cbad3a8000000000000000000000031867c0000000e8223e7e17002b8e7188acc00000000000000346003053bdea61995003513790381878001f04358d32cca915470b80f18042010060a41b01408,
0x100000000000000000000001bb000000000000000b940000000000000000000000000000000000000002810000000000000000000000000001270000000000000000000000000001b6003c90000000000002e300000000000000000000000000000000000001b2003c4000000000000000b84000020e00000000000000000000002e000125002ac0000000000000000000000000000000026398a619825f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000808000000000000e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000efc0000000e3c0000000000000f0005bf82479ce474000006c001c600081a58000029500000000000000000000000000000000000000000000000000000000000000000000000000000000a20000038100000000000000000000000000000000000002a617b888709de1c9ce187d002cb0000000000000000017f0013500394000005f8000000000000000000000000000000000000000000000000037d000000031d003950000000000000000017a0000000000000000000000000000000000000000000000023e0039200000f1800003c50017900396000000000000000000e4c6f9300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005767400000c1800000000000000000000000000000000000000000000000000000000000000000005d400000000000000000000000000000000000005f400c900000000001b519dfb55def3452a00037234461fc9f9e8be000000000000000000000000000000000000000000000eb4000000000000000004e6247f1ab0000000000000000000000000000341a43d5a86d3c07c001040000000000000000013600000e8400000000000000000000000000000000000000000000000001730000000000cd8000013d00000002b0ed8000000000000000000000000222358008a80022c000013bb34000000000000001387132aca728c9f26002f3bcaf1bc2ef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa002bab240000000000000000000000cec0000000000000000000000003b79a000f080000000ce800000000029f26aca00000001918415ba61590006ab09d60018a000000000000000000000000000000000000000000000002a5003b38d8000029900000bdc00000612c4b631cb7000005a40000000000007c80000000000000000000000000000034e00000002590025a0000000000002be000000000000000d24000017beb80000000000ff8d2bd00000001e042987614000014f003238966e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260008540000000000000000000000000000000000000000000000000000ef8006f800000000000000000000000000000000000000000000000000003180038000,
0x1000000000000000000000000000000ab80000000001342e8000031200190e0cf4192080e6dd0003233ea9001de000000000000000000000000000000000000000000000000000000000000000008ccc2dec000000097000800f359000000000025b000000002aed000388003a2a71381f00000000004192d00000000009b400000dd7b4000025100000000000000000000000000000000000a0f7e000000020b000009ca8200000000001440000178670000025400000000000000000000000003e800001c97b000001dd000a4000004f0f200000948001f800c68c46b80094c8489800000000027c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055342d0c00000f80000000000000000000000000000000000000000003bd0000000000000000000000000000005d80000000001d40000000000000000000000000000004b00000000001d00cc000009b5795fd3c590c40005024484232253e7e5fa000000000000000000000000000000000000000000000000000000000000003af000bccac005c5aa580008a0a2aac00000000028c0000000096000002f5c358f2d0d8260000000000001d24140000000000000016b9aeb600000000000000000000000000000000000000000000000000002c10033587a21ad400cd000c3800001375b6b20000000000000000000000000000007b800e453a3039ef3000000000000072cf18a6ce0000012800a82af00000001a9000000000024c0033400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074400003ac000fe0000000000000000000000000000000000000000cf63d00000000000000000000003a6000007afba00000003c00000000000000000033c0000000000267b90034da4968295a3c7d203ad9ed16111d10b23c6575470000000002f000000000000000000000000000000000000000000000000000000000000000008ca0500000717b200000eacf9003a20000000000be69a000b8214492d4ec34b4a46438002b9000008d502a78000025073000001f14880000000000000000000000000000000000000000007d34c00000002b7003b8001cad1c00aeddb5c800002bf9bc0000000000000000000000d2000001da65c005f000c7800ec1e9931305048200115000008c00021c003240000000520b200000a3c000000000000003330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000804000000000000000000000000000000000000000000000000000000000a50000000000000000000000000000000000000000000000000000000000d5c000000000000000000000000000d0000000000000000000000000000084c0000000000000000000000000004cc00b400000000b980000000000d4824d90000000183000000000000000000000000000000000000000000000000000000000000000000000000000d5800000000000000000000000028759c006cc000000000000b880000000828000000000000cc400cc32f000002338db1000002eb002e4001d700280003c3,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b0007362b00000000000000000000f36cf00000000000000000000000000000000000000000023fa93520000000000000000000000000000000000000000000000000000000000000000000354d5400000000000000000000000000000000000000000000000000000000000000000005700000000000000000000000f2000f1c00000000000000000000000000000000000003a679000fd2c0d70000068000000000000000000000000033700000ce000c359d341a74a19a00320961dc52949bb05271c000000000000000000000043184bb6ee90e4290542de77800000000000000000000000000000000000000000000000000000000000000000000000000000000000007654691a479224992a6cddf76dd774dcf72dc770dbf6edb76cdaf6a0000000000da4000000000000000000011a7d5fd6855348ea18635346273589ad45da800198c4516691ac0000000000000007864f93a4d92de82b1092455a2ad08994e62aae7ba2e900eea03800002ad16044ac6d741c0c9105f0a000002d85144106800002d90640101e7600240028090479a0f845008002540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033800000000000000000000000000000000a400000000000000000000000000000000086400000000000000000ce400000000000000166000000000000000000220000000000000000b2dfb6800000000000000000000000000000000000000036000000000000000010000000000000000000250000000000000b582100000002d5000006c00000000000001bc0000000b50000000000000000006bc0000000000002fc00000000000020c0000000b4f5a00000000000006e00000002d21d800002dbb442000000002de33000000000000000368d9c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6c0000000a259b000000000000000000000000000000a4c000000000000000000000000000000000000000000d980000000d9764000000033f000000000000000000008480000000d8f6212c00001bd00000001823b800536dc000e52d1f700000000000000000000000000000000000000000000000000000000036100000000000010f000006f0000000076113538000029d000000028ed7ce70000085000000001dcb300000000009fb5ed7400000007900000181452a3000000000000000000000000000000000000027fa44000000000277000006c5ba9c4000000078c000014499f5c0000000000000000035b0000000000788000014344b59000000025d00000600edd6000000000b4000012628270000006dc0000000bd110bd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1000006d00000000003c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1399e038a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aae62a8e30000000000000000000000000385000000000000000000000000000000000000000000000000000000000000e5e1d720000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dff8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000286]

noncomputable def c_K_m5s4_4294900736 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4294900736

def c_Sw_m5s4_4294900736 : List ℕ := [0x136400e3690090090863630ab35f0903611086bb10c000bc450c3661b72632636f90cc0020070050928a62423690090070100090866bb0ca000bc454a50c1b31480051b71931b51921b32631b11916f90cc0020070050ea54b0ae52f1107a510f78918f0b001a0af0837671471b91e00091482660412691db41326241126140f26040d25f40b25e26325525f25425d2442612572652d19532435cd18b5cf1505d114f5f714e5db0e95d818a5c81e65c01e55bc1e45ba25d8a62427d10e67d314d7d510e7fb0cb7df04a7dc14c0b50e87cc1e37c41e27c01e17be25c3690091bb00800701010a10b88a19046e24026b0400b3019c7110664c09463002162f02b62603f62409362202061f06e61708261306d611075a26001cc72d0000bc45b93672c114701a0b118f0af08378818e7670ad0b3019c711060005da5b92650b42d12557660830ae01a0b10e777a06a0b3019c711060005cc5b92630b42552f57660830ae01a0b125b77e10d0b3019c711060005d05b92610b42572547660830ae01a0b10e777a0850b3019c711060005cc5b925f0b425401a0b125a0af08377c18d7671de0b3019c711060005ce5b925d0b42441464171d8415145419144c7110600041241040e40c40a2690b41db0051b710c1b518c1b30ca1b10c96ba0c80040070031471b91e00091481bb0080070108691df50c091000bc47673672c126714701a0af1dd0b10e778707977a06152d10a5200846da07a6cf0c71b80051b11481b51db1b72575cd18b5d818a1b31497d10e67dc14c35f1893650b03610c636325910a10b88806987d0608732580b50af46e2400b3019c7110662f02b622020a26001cc72d00003672c12671ba0091480051b907a1b31491b11486db10a1b51db1b72570080070031478691df36600e3652d23632d136124435f24300509254b0ae7a52f48a62423690091bb00800701051425652c07950c09150e07851014b51c188bc50572660412650ad26325525f25425d1de26924126114a76e2537861dd76608391425276825176a1dc7762500ae01a0b12f326b0400b3019c711060009535f65d95c95c15bd5bb5b90b42430051b70ac1b11486cb24f1b51db1b31490080070031471bb0080070101b924e869109000bc451d50d36536236035e0042d20051b51871b11486c31da1b31490080070031471bb0080070101b924d1b70ab869186000bc451550d36336035e0042d10051b31851b11486bf1d90080070031471bb0080070101b924c1b71081b50aa869184000bc451150d36135e00424424b0080a96bc0771b00051bb0081b924a1b70901b51071b30e5000bc450f50d35f0042432f236600e3652f13632f03612ef35f2ee0008a63682421464171d840b24940d24840f247411246413245415145419144c711060009152690b42412444632404652414672424692ed46b2ec46114146d1832c02ebc71106471243cc72d000046e24005f2bb0562b90552b70542b50532b30527bc02c10a02810507697f2ea1070e498a18246824446b2e946d2e82bd00d2bf002bc400bc1a1062c12e746f2e64612d14632d24652d34672d462f02b62202060f01f4712432c305e109027a26001cc72d0000c7110605f2bb0562b90552b70542b50532b30527bc02c10a02810518198d2e510718097a2e42bd00d2bf002bc400bc1a1062c124263002161f06e60f01f2c305e109027a26001cc72d0000c714672d405f2bb0562b90552b70542b50532b30527bc02c10a02810507697f2e31071439722e22bd00d2bf002bc400bc1a1062c124162202061708260f01f2c305e109027a26001cc72d0000c714652d305f2bb0562b90552b70542b50532b30527bc02c10a0281051d79832e110714296e2e02bd00d2bf002bc400bc1a1062c124062603f61306d60f01f2c305e109027a26001cc72d0000c714632d205f2bb0562b90552b70542b50532b30527bc02c10a02810717f96c2df2bd00d2bf002bc400b105076c1a1062c114197f1d662202061107560f01f2c305e109027a26001cc72d0000c714612d12dea242dd5d82dca2702b62e2dba212daa232d90b22d81082d750e140006044582023bc400b05c23fc1a106c702d6a292d5a1f2d4a1d2d3a1b2d2a192d1a172d0000cc72d0,
0x106341914426b040c711060005db5cd5840af24100405903005b26a7330b872015700058557220d05e05c1dd0051b70f51b511a1b30f41b924a6da02e3671471b11db1bb00852c079bc50572660412692417861dd9142525d818a25d2442612572652d125f2542632555cf1505d114f5db0e95b81950b50e87d314d7d510e7df04a7dc14c7bc02c26b040c7110663002162f02b62603f62409360f01fa26001cc72d00005cc2c110b0af00318a0051b91ef1b710c1b518c1b30ca1b10c96ba0b150c3121bb008bc500d0007bd2bd0032d53110b001a0af0f30b3019c711060009367885db0b42d43103b402d3c1018c1b23f3bd0453bb1563b91ee3b70d08df0228e009a05a00405903005d0237330590005855823be20b05e23f30f20800320b30e71830d21130c20726920d0cf7141ed20f19c00056a5663be3bc3ba21205f2d300320d0b820b05920902f20f04c20709673209a7310887130f005a00421300005905805d023211119000c1a8e05855825643bf05e2d225a6be1966cf0b70005215101ba1b000925a25f36000e1b501b3630b535f0b66ce03787c1180020071b924a369009007010000bc45213663641b000800426401a0b10ce0af01e78626877b0870b3019c711060005d85cd2650b426230b7771ec0b001a0af0637891550b3019c711060005db5c82630b426130a76f19b0b001a0af01e77b04b0b3019c711060005cd5c02610b426030977e0f20ae01a0b11eb76a3080b3019c711060005d15bc25f0b424e3077690f10b001a0af01e77b0620b3019c711060005cd5ba25d0b424c24e2ba05f2b724c2b32432c110b46e2402c305ecc72d00002be2bc2b82b410a2432641b20051bb0081b7108000bc43611b81b41b000825f3061b20051bb0086e21ea1b71e7891267000bc45353651b81b41b000800525e09936400e88c0983610aa6df1541b40051b924a3670603630b53690091bb00887c0b41b70111b3024000bc46ce53152135e1b000525d02810519a1070ec7ed0977be0175931535640f005a00405902505f19974119872503a71209620600320925c8ef30521115220f11720d11620b19721300005d0063b507bc1b0028d20ef63e0cd611075109027a26001cc72d00005773b72bf10a25c09505e115724151000c1a5773b720925c3041b80051b30241b70ee1b51e90006ce6bf1ba1b025a0070091960051140030376cf0166bf1946bc07700052151050e1b10062513037dd0b31060281050b27d130262f02b622020109027a26001cc72d00002bb10a24e3017de0ed1040281071137cc30063002161f06e109027a26001cc72d00002b910a24d2ff7d00b21040281072667c42fe622020617082109027a26001cc72d00002b710a24c2fd7d41121040281071117c02fc62603f61306d109027a26001cc72d00002b510a24b2fb7d00b21040281070ec7be2fa622020611075109027a26001cc72d00002b310a24301a0b110f0af0837a40ae76709154a0cc50d0b100200700524e86924d36124c35f0a900924b2660412691db41326241126140f26040d25f40b25e9532435ba25d7be25c6d02f926325525f25425d2442612572652d13671475cd18b5cf1505d114f5f714e5db0e95d818a5c81e65c01e55bc1e45b81958a62420b50e87d10e67d314d7d510e7fb0cb7df04a7dc14c7cc1e37c41e27c01e17bc02c6f81916bb0c936900900701010a10b46e24026b0400b3019c7110664c09463002162f02b62603f62409362202061f06e61708261306d61107560f01fa26001cc72d0000bc42c11b11db01a0af0830b110f7670917a40ae50d0c854a0920b3019c711060008a78686ba5f65b92670b400524e00e36510936318600086936836636035e24d0070050c80031e850c09151014b76608376a1dc0ae01a0b124c6bf1941b00051bb0080070101b92651b32641b71081b50aa8691840b3019c71106000bc46d16ba5ce5cc5bd5b936135e2670b400824c2f85232f787e2f677d25a0020070050eb52106187c0c677b0e70006d15ce5cc3612670b100800624c25176907850f24b0ae01a0b10e777a0615200846cf0166bc0770b3019c711060005cc5bb2671b10b400924b24e36400e36324d36124c35f24a369009000bc43661b924a1e7,
0x10005834172bf1050b118f15b20600321300021112220f2722091a3c1b00b000bc43be3b520c20a1b314931c56c31b91f2715c312697527046e2406190bea26001cc72d00007c74172bf1050b114831a9143195630122be2432bd0657bd26f7d41121040281071252b924d2b524b96a12446e24062603f60f01f109027a26001cc72d00007665b952441710a0b110b14850d0b16bb0ca1b20051b71936f90cc54b0ae7a510f0b001a0af18a0020070091495c81e67cc1e33611085cd18b5f714e5db0e910709f2bf19f0b50e87d10e67fb0cb7df04a7bc02c10a10b8a62423690091bb0080070101b11db46114146d18346e2400b3019c7110664c09463002162202061f06e60f01fa26001cc72d0000bc42c12671b81b400410818f0b001a0af25078811052e1a277718851d24f6dd0d26ca0ac1b60051b31490b3019c711060005da5c93602671ba1b81b41b00b40091491e45bd1dc7c01e10ae01a0b118f78811076b14b52e1a25111d96dd0706be1851b20051b71085db0e900825f0b50e87df04a1bb0081b11db10a10b46e2400b3019c7110663002161306da26001cc72d0000bc43612c12671b81b41080ca1b20056ba0c81b71088691843602da1b518c50c0917660830ae01a0b110f7a40ae54a0928a62423690091bb0081b924abc50570b3019c711060005f65c35b93662671b00b400508310936400e8680c83630ab35f0906bb10c1b60051b32da3690091bb0081b924a1b518c000bc450d3663601b00052da00e3651093631868680c836900935f0e56bb0ca000bc450d3663601b30052da18c6ba0c886910936400e3631590091da51426e36900935f1073610aa6c2187000bc450d3661b500518c00e36315935f1071b40053650b03610c61b70111b30243690091bb0081b924a87d0eb6cf0d1000bc45203661b00080052d90051b70d21b30701b90c71b501b1b10166dc1a26ce08400800700509254b26d8a62425211f552f1a10032d53690091bb0080070107d10e67fb0cb7df04a7bc02cbc500d64c09463002162202060f01fa26001cc72d00002bd10b26d31852d1237870ce5d90d398b1f646e24062f02ba26001cc72d00007dd2bd2671050b12490051b70d21b30701b90c71b501b1b10166dc1a26ce0840080070050928a62423690091bb00800701054b26d52f1a10032d55211f5bc500d2bc05f2c118b2bb0562b90552b70542b50532b30527fb0cb7df04a7bc02c10a0281050b264c09463002162202060f01f2c305e109027a26001cc72d00007d05cd4602be10618b02d3b91a03bd1f43b51223bf1192100033c101821300020d089209042000c1a7313ba3b620e20a20605e0592480281070b31050b27dc02a10b19f7d100a62f02b622020109027a26001cc72d000058357646c2bf2473171b40051b70ac1b319e6cb1216c71f300051c5181ba1b81b000524631621000320f31520d31420931300071b51621220a2062451d841614640b24940d24840f247411246413245415145419144c711060002690b41d802d3bd03c3bb07e3b909e3b50bd8d20bc8de12005a00458223f05f0bb0590f758400c57a00f57600a5920973c101805d0067de0ed7d41127d00b27ec19a3b71977411f273104672807172504e63e0cd63002162603f622020a26001cc72d0000c1a3be2bf20b1052d823f05f0137310460005855823be20b23f00e36315a3651f136706988a11f8791f088906f36125f00400700908635f0e56dd0706bb0ca1b20051b52d73690091bb008007064000bc452f52c51c50c1b81b61b00022d700e3651f13670698791f088906f36315900400700908636900900706435f1073610aa6bb18c000bc452c51c50c1b50022d71591b400536200e1b30243650b03610c636719035f1581b10ba6cf0d187d0eb88b0ea6dd19d00400700325250c09151c18852f11052c0795210613690091bb00800701076607d77626c0090af7890b978603877b029000bc45e15db5d85cd5c85b82671b81b60b52d60051b91ef1bb09d1b70f51b511a1b30f41b111e6ba0b16da02e00052d51d50d36800325204126726b26914541414641703b41111d40d11c41309c40f09b40b07c26508725d0620b50b92631552610f625f11b9360f392804d77a01e788,
0x12862b924d2b524b2691d87410fb7290d446e24026b0400b3019c7110663e0cd63002162603f622020109027a26001cc72d0000c1a5db5d85d158457a26626220910a0b414c0412610f62651fe78806377e0f225f24e0ae01a5bd1b10b114196f1421060281051127d500f25d2852be0512691d846e24026b0400b3019c7110662603f61306d109027a26001cc72d0000c1a5db5d157a46c41626626220910a0b414c1a620a10e20f19c3bd32920d0cf3bb3283b93273b73263b53250008bf21221005f14726826404126332425f28426128325d12d7870ce77328277128177912c5d90d35c52805c31265cb27f98b0e497727e9751b097d27d46e24026b040c7110662f02b6211af61b1ae6190bea26001cc72d00002682661070b11411fd7671ad2660410b001a25f24e2691d82632610af24126126026526225d24c26b0400b3019c711060005db5d85d15cd5c85c05bc5ba5b858450d0b410f1992060032091270003b63b421221020e20c20a05f10e3238e212b7350fa20600320902f73209a20d1612111fc8e11563ba10805f01320f04c3bd0452130007310888df022000c1a5875855825773be3b620a05b10902d3b91ac3b51a720c1083c1018000c1a5855773be3bc3ba3b620e20a05e05b1080032111222091a32071ab3b402d3b91083c1018213000000c1a5855773be3bc3ba3b620e20c20a05e05b1081ee8e009a73302f20800320703a7240bc2130002111a08d306c000c1a5855773b920e20c20a05b10800320912720d0cf20b1a62071992110d60003ba3b83b63b421220e05f0090e90412650a225d16026114a2690c026306a25f08576e05076a0f977b0292670af26b040c711060005cd5c05bc5770b50090e81df36600e36510936318636118400086936835e0e602d3b71523bf11921000320927c74f27b5a132220d27a20b0713bb1fb3b91aa72915f8d71a957b3213bd1fa3b512920f03920704f8e115d73315e05a00405f2787d510e7fb0cb0590e63c101821300005d006c1b0022be05f2bb0562b90552b70542b50532b30522bd26d2c10837bc02c64c09462603f60f01f2c305ea26001cc72d000058410b0cb3205631a871112a20e24820b04620705a3bb07e3b72797301f98de1f85821f77dc14c05f2782be05f2bb0562b90552b70542b50532b30522bd26d2c10837bc02c62f02b60f01f2c305ea26001cc72d0000c1a10b0590e625676e2535151da0ae01a0b10e777a0615200846cf01b6c21871b41081b931f0080070050833671471b11db007010bc505726604125d2442612572652d126325525f2545cf1505c22775c01e55cd18b2bf19f5d114f5db0e95b81952691d80b50e87d10e67d314d00310f7c62767c41e25f714e46114146d18310709f7d510e7fb0cb7df04a7bc02c26b0400b3019c7110664c09463002162603f6240936220206190be61708260f01fa26001cc72d00002c110b08310f7a40ae54a0cc6f81921b41081b924a0b001a0af18a0050838a62423671471b11db369009bc505726604126325525f2545cd18b25d2442612572652d12bf19f2691d85cf1505d114f5db0e95c227710709f5b81955f714e46114146d1830b50e87d10e67d314d7d510e7fb0cb7df04a7c62767bc02c26b0400b3019c7110664c09463002162603f6240936220206190be60f01fa26001cc72d00002c110b00310f31e0060070050ea00311888a19087d06000052e52136700824f00321112220d1a72091a33b402d21300020b23f20f04c3bd045207096c1b27558415d3bb1563b91ee3b70d07310888df0227130f00008e15825643c03be05b1e600320d08921127420912773001320b1a620719920f19c7141ed3b906c3b708a3b51293bd27321300005e2d28d20338c30d58e10668ef15c000c1a58558256656453c52e5215103bf1e41e036624a000bc41b90081e000320b1a621112820f03920704f20d0cf3b906c7330322091270008d358552f3ba3b621205f1e331d0040070030f86d31a56be1850005255101b30080061e10040590a105b0bf05f1277290d47140a000057b5663b620905c1dc00405b08805902505f19c73004c7251a40005825773bc20f05c1a20d35d803198b1f67dc02a93406b46e24062f02ba26001cc72d0,
0x10090866bc0776bb0c91b02d7007140000bc452f52c51c50e50c1b81b600219f0412610f62672962651fe25d1be78806377e0f225f24e2632610ae01a0b519c0b103141129540b29493406b4160512691995de33f99033e7e333d5e42939962927e91bd53933c53333b89533a88f3395dc2125da13298e21198c1bc5d01667e10c27df0149821bb53129152f2107d506588d09988b20f52514f3642641b72633670601b501b87c1186ce0370020070052461b91e000925a1b1251c1b00b1bb0080070105110d951d0a551713151920e50f07250d047bc500d2bc2432b924d2b524b46d0d85d90d32bf02a5c31265c91ba5bd1b15bb20d5b912410b02c98b0e47dd0b37c92909751b07c71b997b1807cd11396f1427c111196d17f7bf0ec96b1257bd09f46e24026b0400b3019c7110663a28f63433863216563002162f02b62603f61f06e61b1ae6190be61306d61107560f01fa26001cc72d000058352110719905f2bf0d72bb0562b90552b70542b50532b30527df04a2bd26d2c10835840cb7bc02c10a02810507610714397f08b9721b55cd0295c005077a08576f20325e04125d33726333626707826120c2650ad7680a376607d46e24026b040c7110663002162202061708260f01f2c305e109027a26001cc72d00005ba5b850e41040a2680b519c00320918a2111193be02d3b73358c83343bb1fb20d27a71b24520f03920704f3bd1fa3b51293b91aa20b07173315e8e115d8d71a972915f05a00405919556c20b57b1645851b83c101821300005d00677020a77f0c156214e7890b905f0fc0b41d8000c1a5e55df5dd5db5d15c25ba5b851650e26919933371b24520b1302071b77101a800056d5635162120591952432bd0342bf01c7dd0b37c11111060282b924d2b524b10b1954653329a928e5f71b67a433146733046332f46132e5a027b10528d9812095cf16377c28c52c08c46d0d84691825660bf57828b8de12098b20805a0045d92070591f978620658218a74e27c72632d05d00605f0fcc1b00b0b41d8bc50437310427140a046e24062f02b62409361306d109027a26001cc72d00003bf26920918a05f2bf0d72bb0562b90552b70542b50532b30527df04a2bd26d2c10835840cb7bc02c63002160f01f2c305ea26001cc72d000046c46846646446246010b19532c8d20335770c052001577b0292bc2435cc08b2bf09797e0767d00b27ec19a1040282b924d2b524b10b0cb5930f75850301070e405800498a0d305f0fc5d80387410fb73302f7241510b41d878706705b18605d02346e24063e0cd62f02b622020109027a26001cc72d00005823bf26920918a05f2bf0d72bb0562b90552b70542b50532b30527df04a2bd26d2c10835840cb7bc02c10a02810507697f08b5cd0291070e477a0c098a0d35761625d80387241510b41d878706746e24063002162f02b62202060f01f2c305e109027a26001cc72d000058226920905b1861410b001a2691d80b3019c711060002661070b40ae1840070030f80051146d312e6bc07700052550e1b10080061830281050ed10709f7df0147bc04752f0a450c0866dc0ba6bb0c91b00051bb0081b32051b528abc500d10b26d6bc12f6d320463002160f01f109027a26001cc72d000052550e2bd1b81b60091500070030f80051146d312e6bc0771b00051b31e11bb008007140000bc452551050e1b81b61b400814f05f2bf0d72bb0562b90552b70542b50532b30527df04a2bd26d2c10835840cb7bc02c10a02810507610714397f08b9721b55cd0295c005077a08576f20325e04125d1de26332b2670782692022650ad26110d7680a376607d77f0c146e24026b040c7110663002162202061708260f01f2c305e109027a26001cc72d00005d15ba5b856250e0b514e28741605146d1b298228692c1ff0ae01a0b11412691d846e2400b3019c71106000c1a5d157a2be2661070b414d02d3bf1b43bb1fb3b91aa3bd0458e115d8d71a98df02205a0040590f75922019441b379728952e01425c0412bc2432652622bf00f5cc08b5e82007de0ed7d411297e07699a28810402858306b1071419350312610f625f11b0b001a7882d40af1ff93703b92d28741614c3b711505f32a3b51a346d1b23c101805d006982,
0x104126110d26518e25d2a126706126306a25f08577f0c17890b977b02926b040c711060005db5d15cf5cd5212680b51511512081957251625770c077b0295cc08b97e07610402810b19946918246d0d898b2085d920705a0040591b078620605f0fc05d00610715d0b41d846e240622020109027a26001cc72d0000c1a5832690fc34e8e01b43be02d3bd2a073203920e2485851b83b727920b04620705a7301f952e0142bc2432bf2475770c07890b977b0295da1325cc08b98c1817de0ed97e0761040282b924d2b524b10b19946d0d846918298b2085d92073bb07e3b909e3b50bd3c101878620605f0fc0b41d810715d8de1f846e240630021622020109027a26001cc72d0000c1a5832690591b005f2bf0d72bb0562b90552b70542b50532b30527df04a2bd26d2c10835840cb7bc02c63002160f01f2c305ea26001cc72d000046c46810b19912821000352e01420f03920704f20b07120d0a62bc24373315e72915f7251622bf00a5851b857b1645770c07890b92b924d2b524b77f0c177b0295da13210b04a5d01665cc08b21300098c1817de0ed9821d797e0767d00b20b41d846e24063002162603f622020a26001cc72d0000c1a26920810505b19502d3b909e3bf1c38de1208be29f73104671113020a0032111193bd1fa3b51298e115d20f03920704f73315e5851b87890b95da13298c1bc7df01452f1a93bb1693b70ef20d0a62091518d31c272516205a00405919556c20b56220277020a5770c076607d77b02905f0fc0b41d82681de5cc08b97e2137d10155211995c31269751b03c101821300005d006c1b00b50d047517131bc500d2bc2432b924d2b524b2bf02a5b912410b02c7dd0b37c71b996b1257bd09f46e24063002162f02b6220206190be60f01fa26001cc72d000058310715d1193be02d3c10183b91a0000c1a3bc3ba3b63b421105e11934d36200e36729e88d34c87534b6de34a3650b087d34935f0e56ce0246c619e1b20053690091bb00836125f000bc45305205181b81b61b41b00080031aa34836000e36325986f3473671908733466c034588b34436516835f0a987b29d00908650d0b16cc1c16c42166bb0c91b0005bc503d1b50da1b30700006dd52e51e5165123681ba1b81b600319002d3b51223bf11921000320f3433bd27320721572728b7413428ef3413b91aa57928c5933408d71a977d16320b0715ce20972915f7971c098029c57b1645e82007d329b77f0c199a29a5232995d01667ed21487f2989821bb53d0fd36600e7d50656eb0db05a00435f0a952514f1b00050591950090a41b50da1b307036520f36315a36129756c20b5622026dc07388a2103c101821300005d00677020a76607d00219f1b71a31b91a6c1b00b3690091bb0080070105c31265b912405f0fc0b41d85110d951d0a551713150f07250d04752d034bc500d7dd0b39751b07c71b97cd1137c11117bf0ec96b1257bd09f46e24063e0cd62f02b62603f62409361f06e6190be61306d61107560f01fa26001cc72d000052f3ba3b62bd26920c2081071a91da1b71a352e0147de1bc98d1325db1db26705b77a01e26126025d24c2652620ae01a0b519c41129540b2940b10315cc08b93406b97e2134160517d101551d0a550f07250d047c1b00b2bc2432b924d2b524bbc504446d0d85d90d32bf02a5c91ba5c11b55bb20d5b912410b02c00704898b0e47dd0b397b1809731437cd11396d17f7bf0ec96b1257bd09f52119946e2400b3019c7110663002162f02b62202061f06e61708261107560f01fa26001cc72d00005832681071de04125f11b26326178806326b040c711060005db5c826826626426025c0b40af1db1bf78a1332620415dc21225f24e98e2115d01667e10c29821bb5311677d50656df07f52514f1b00050090a41b50da1b30706dc07300219f1b91a61bb0085bd1b15110d951d0a550f07250d04752d034bc500d7dd0b37cd11396f1427c11117bf0ec7bd09f46e24026b040c7110663216562f02b62603f61f06e61306d61107560f01fa26001cc72d000052f2bd26826626426025c1b61070b40af1da1ef6ba0860081e0000bc450c1b91a60070030730051210090866dd0d26ca0ac6bb10c00052f51c50c1b70061a3007005114,
0x1c7110600040b26320d368c7110600040b25f09436764c094a26001cc72d00009a810500136664c094a26001cc72d00007fa10520b29a63e0cda26001cc72d000099a7ec1070cd28863e0cda26001cc72d000099a10520a19a63e0cda26001cc72d00007ec10519a29263a28fa26001cc72d00009967e8107209365636218a26001cc72d00009927e4107208364636218a26001cc72d0000992105207363636218a26001cc72d00007e4105206211632165a26001cc72d000098e7e0107165362632165a26001cc72d000098e1051bc361632165a26001cc72d00007e010504a04a630021a26001cc72d00007df10b0211bc630021a26001cc72d000098c7de107181181630021a26001cc72d000098c1050ed0ed630021a26001cc72d00007de1050e40e462f02ba26001cc72d000098b10702b0b362f02ba26001cc72d00007dd1070b31f662f02ba26001cc72d000098b7dd1051f636062835fa26001cc72d00009847d61071bb1bb62603fa26001cc72d00009827d410703f1d762603fa26001cc72d00009821051d711262603fa26001cc72d00007d410511229c624093a26001cc72d00009807d210709328d624093a26001cc72d000098010520235e624093a26001cc72d00007d21052000282bf0d72bb0562b90552b70542b50532b30527df04a2bd26d2c10835840cb7bc01f630021a26001cc72d00007d110b1fb213622020a26001cc72d000097e7d0107020076622020a26001cc72d000097e1050760b2622020a26001cc72d00007d01050b227d6211afa26001cc72d000097d1071af35d6211afa26001cc72d00007cf1071fa35c6211afa26001cc72d000097d7cf10518018061f06ea26001cc72d000097b10706e11361f06ea26001cc72d00007cd1071132a261f06ea26001cc72d000097b7cd1051f927e61b1aea26001cc72d00009771071ae29061b1aea26001cc72d00007c91071b91b96190bea26001cc72d00007c71070be2706190bea26001cc72d00009757c7105143143617082a26001cc72d0000973107082266617082a26001cc72d00007c51071ef35b617082a26001cc72d00009737c51051ee35a615359a26001cc72d00007c310714214261306da26001cc72d000096f10706d11161306da26001cc72d00007c110711135861306da26001cc72d000096f7c110517f17f611075a26001cc72d000096d1070750ec611075a26001cc72d00007bf1070ec357611075a26001cc72d000096d7bf10502c02c60f01fa26001cc72d00007bc10b01f12560f01fa26001cc72d000096b10712509f60f01fa26001cc72d00007bd10709f26f60f01fa26001cc72d000096b7bd1051e528e46e2400009a95f61e220046e24000099b5e81e129346e2400009975e41df35646e2400009935e01ba21246e24000098f5dc1b513246e24000098d5da1320d346e24000098a5d90d335546e2400009855d21b116646e2400009835d016620946e2400009815ce18308b46e24000097f5cc08b27f46e24000097c5cb1501ba46e24000097a5c914628046e2400009765c514412646e2400009745c31261b546e2400009725c11241b146e24000096e5bd05f20d46e24000096c5bb05e12446e24000096a5b9041146419144c7110600041641441241040e40c40a04005f2c305ecc72d00002c02be2bc2ba2b82b62b42b202804126b040c7110600026826626426226025e25c027028109027cc72d000010a10610401a01a0b3019c711060000b40b00ae01900700525d00303735f1076cf01b1b41de1b11830091501b9195007140000bc453553152f52552150e2bd1b61221223b41193bd1f43b71523bb1fc000c1a21105e11900e36315a3672a488a11f36525e8801c40040070030f835f0e56dd0706d31a51b20053690091bb00800701036125f000bc453553152f5251b81b61b41b00081de354206003209353213000c1b00b000bc43be21020e20c20a1b51b82a03bc02d3b93523b52723c10183bb2173b7117000c1a3be20f05e1b0351206003213000c1b00b2092a3000bc43be21020e20c20a1b71993506bc12f0081e0000bc450e1b919534f51d1358cf16a5731349250dc5c91ba97b2a246e24061f06ea26001cc72d00007cd4173bf2bd1050b105b182,
0x10ff71113020a05520d3843b507b8d20333be1c621138320f2a926202725d2a125f0547893822091dc57a00f7d403f9831665d11ff93638192d38026524a0b50387872a85d90d356b01d56701c56501756301205d00698b02b7c51ef7c11117bf0ec7bd09f46b145c1b002934080000bc45da5775214164144133b62bf2bc2682662601070af05410e05e00405902505b0f072503a71209620600321300005d006000c1a5775643b63b421020e20c20a20805500405f10e0590a105b0f03b507b7290de7120968d20332060033be1c621137f20b37e20d21c20f2a721300005d006c1b00b000bc457b56452146a4164143b62bc26826625f20805437d77228492037c25e0272632120005c440f26826626426025c0af0530e70b00190af2a69282a54160404152570b50e677a06141325641125540f25440d25340b250000bc45cc5775212671070520282bb0562b90552b70542b50532b30522bd26d2c10832bf0217bc01f00097e10b0280051b70dd1b32056bc08186b0fe3662da36125f1b501b1b10166ce0c800400700325251c18877626c1b91e050e07850c09152c0790090af52005b26602726906726321e25f16b7860387680a376607d5d90d35c91465bb05e5b904198b02b97b06e96d07558315d96b12526508726104b25d0623690091bb008007010000bc477b1070b50e60c88690e66bb0c91b00051b518c36706035f0b63690091bb00887c0b41b70111b3024000bc46ce52150d1b80050c810e20f03920b07120d0cf7330327290bb05e14058400c57a00f2130007de0e47d411225d24c3bb07e000c1a8df8d28c98c75cd5ba57752d5205153b83b63b42bf2101050b41400804120409350314171480b00190af06341121340f21240d21140b20d78915526202725f24e5bd05f96f17f7c001c5661dc20800320d2032671402612604151f42652625c11245d90d39731ee98b1f67c401d7c608d7dc02a20f1a420b04e20703a56a13656c21d5820227240bc05a0045da1325d016657a00f21300005d00605903598c0ed9821d77d41122691d8000c1a8df8d28c98c75cd57752d5205153b62bf25c2101050b405e14021c41714825e0270b00192632610af1db5c914697b1f97cc0265721dd5da13258400c05d00698c0ed7de0e42691d8000c1a7c72bf26626426025c20d1050b405e2031b820d1dd20f1b005d006c1b00b000bc45855723be21020a1b505e1b80190b10ce0af01e78612377b05b2661c64151f4000bc45d85cd52d52046a3be2bc2100b41fc0190af04d0b103192921b9341c50005d85cd52d5204150b41f41f43bc02d3b91a03bb1fc3c1018000c1a3be3b63b42111a037b26202725f20300076f26826626426025c1410190af01e0b119b77b05b76e2190005cd5c05205152670b41400282bb0562b90552b70542b50532b30522bd26d2c10832bf0217bc01f10a01a10702b98a0d35d80387870675830fc26802725d1be77e37a26120cc1b00bbc50440071401051d726306a25f0852650ad98316626707877b02976607d5d114e7680a30005cd5ba5b856250e0b50d702725d16026921a2650ad26306a25f08526707826120c76e05076a0f976607d77b0297680a30b40190b114157a00f7d403f9831665d10cb0af2415850d75da1325d90d35c91465c11245bd05f56701c5bb05e5b904156301298c18198b02b97b06e97308296f06d7c111196d07596b1257bd09f0007de5cd52551550e2bf1070cb37977f25b2661412691d80b507d7671ad5b904196b1250005d057b5251070b114121976f19b26602725f24e0b001925d24c2691d82632612612602652620b514e0005db5d85d15cd5c85c05bc5ba5b856251550e0ae0cb0217de0d75840cb0002bf10b021378cc72d000046d2bf10a259377cc72d000046b2bf145145c7110600041526910626bc711060004152670b4257376c71106000413267256375c71106000411267255374c7110600040f267254373c7110600040d267253372c7110600040b267250371c711060004132650b424a370c7110600041126524836fc7110600040f26524436ec7110600040d26524036dc7110600040b26521836cc711060004112630b421336bc7110600040f26321236ac7110600040d263211369,
0x10091bb00800701005e1193b41a0bc52b021000320708320d0e720f0852090563b725c20b2d821300005d00658400c57a00f57810057600a5a0224c1b0027de0e47d41127d22007d00b27fa20b10b01f0003be2bf10505a08300405903005f0957330b87240a600058557720d05c05a0e703205e1b0732039000c1a5853be3b620f0852aa72621505e00405902572503a00057957720705c05a08312705e0040590a17290d400057b3b620905c05a05602d3bb07e3b50bd3bd2238de1208d61707310427290d420800320716f71b22056d08d7c71439741265c228121139820f39720d3967702833b92af8c713656b01d7c51ee9721245c026026002725f0852652625d90d398b1f67dc02a58210920b2d83bf0540b00190af01e3b725c58607458400c57a00f5cc08b57600a3c10182130000b505326306a7e004a7de0e47d411297e0767d00b2c1b00210b01f00077a4162bf26826625c10505b05439591713b5bb05e96d02c7be0175641ca8c013a50e05452d0560b00190af01e4140285cc08b0b505397e07600077a4163bf2bf26826625c10505b0541f698a0d37dc02a5d80315820229341c58de03600052d4153bf2bf1050b105b0560070030370051c96cf01b6c42221b414f1b726336724f00925a1b12515173945112218c313956705491f2717152695c31269751435241387c608d8d617056c2207290de71a16f20600320f1a258302a7dd1f698a0d35d82622640272111192610f605f03220d0b820b05920902f7882d473209a93716e8e106652f0e651d08350d05652021b9280e10b00190af01e41402821300005d0061b91951bb0085da13258400c57a00f5cc08b57600a3bd0450b505326306a25f085c1b002bc504398c0ed7de0e47d411297e0767d00b28df08c00706400077a52c50e4163bf2bf26826625c10505b0540051b30701b501b1b10166dc0736ce03700219f1b71a31bb0081b91a6007064000bc452f52c52151c50e50c0e63939250dc5c914697b1f97cc02657216a8ce13500051d4153bf2bf1050b105b0833929150c35b904196b1e57bc0125622ae8be13700050d4153bf2bf1050b105b0563915100d58c23909191c85bd05f96f17f7c001c0007145674153bf2bf1050b105b05402726110d25d18d26521f77f0c177d1637971c05d01665ce1835e81e19821d798020299a20a26306a25f08500077a2682661050b505304041111d40d11c9362d47890f626002726505341309c40f09b40b07c9280e10b00190af01e5da1325cc08b98c0ed97e07626306a25f08500077a41641426826625c1050b402838f40c04041138e4150549441b37972899382ad78b38d41309c40f09b40b07c9280e10b00190b51630af01e5dc1b55ce1835cc08b5e81e198e1bc98020297e07699a20a77c18d10b01f00077a57741626826625d10502118b4611d67d11fb2bf0215cc08b97e02810709f7bc01f00010b01f00700307300510100912f6dd0d26cc16d6bd0dd51f0e01b61227cf18050f07297c1507bf02c5ca12c96c05e0b00195ba24c0b51515340df5300c25da13252e0145d01665240655ce1835200157e42067e004a98c0ed7de0e49821d77d41129802027d018b10401a1070560af01e5cc08b4611d697e38c2bc24346c0512bf054c1b00b0070102b924d2b524b77b06277812dbc52ac00057741641526826625d10a0540d75bb05e50f0725632ab5b90410b418496d0757bf0ec96b1250005cd46d2bd2661070ae0560177bf02c56405596c05e3b51ab5ba24c05f2aa0b51b65781005cc08b5f61e27d220097e0769a800110401a10705472621520600320f38b20b38a2092852113897a438820d1c72130003b725cc1b0020005774164152bf26825d10a05404905e1ab7111b73b40552060035650175630122130007bf0ec7bd09f000c1a5773b62bf21020e20c20a20810705424841004040f24440d24040b21800041641441226505302726320d25f09440a0404130544172a541538741138640d3859292a640f0535db1db0ae1842670522691d80b50e63b725c57600a2be2432b924d2b524b5c51445c91467d002010b0289771ae97b06e97f08b26508726104b25d062000bc477b5cc5212bc10705200405902505b16c05f04972504e718,
0x11811b20057df00c1b719958505820d16120f2172130000b510f05800450e12fbc5044c1b0025d90d35c91465c11245bd05f56701c5bb05e05d0236bd1471bb03e1b90c71b501b1b10163b708a0070482be24398b02b97b06e97308296f06d7c111196d07558315d6ce0848e11568c32292b924d2b524b10b01f0005203be3bb2bc21020a10705e05a0091453a03ba02d3b92af3b51298e11e63bd0458cf16a8c71368df02200058257256a5643c03be3b605b1061fc5d90d398b10646b1450b50afc1b002bc50442be2430070482bd1272b924d2b524b10b01f0005cd52d5203be2100090af1093b725c58302a58607458400c57600a7dd1f605a08320b2d87e004a7de0e47d00b210401a10702b10b01f000c1a98b3be2bf10610f5c11245bd05f56701c97308296f06d7c111110601a1050532691064141c62670afbc504446b1450070482be24377b0292b924d2b524b10b01f0005cd5203be2bc2100b50090af05377b0292670af0b41fc5d90d398b1f62690fc7dc02a5820225cc08b05a08397e07610401a1071498de0453bc02d2111a03c101846b145c1b002bc50442be2430070482bd1272b924d2b524b10b01f00052d5203be3ba3b83b63b400914912a20e0e971004905e00405903557600a7d002005b02297f08b8de0458d303c5cd1fc3bc02d0b510f2111a03c101821300056701c56301246b145c1b002bc50442be2435d90d35c11245bd05f05d0230070482bd12798b02b97308296f06d7c111158315d7bd09f2b924d2b524b10b01f00052d5203be3ba3b83b63b410700914921a26814126114a25d1602650a276a0f976e0502670af0005c05bc5660b500910f10f21111905f1268c81728be1378c013a5162b650c08650e12f2130006c51436bb0ca6bd147c1b00b6ce084bc50430005cd52d5203bf10700910c10c1b60051b30ca1bb03e1b90c71b501b1b10160006cf6bb0ca2051b20051bb03e1b90c71b10161b70dd1b51020006cf6bd14739f1b60051b339e1bb03e1b90c71b501b1b10160006cf6c514302725f16b26306a26114a2650a225d16078603877b02976a0f976e0502670af0b410f5da1325d016698c18198203f7df00c7d500f58503026918a57b1dc73302f20800320b0ff7192b120d1577212b520716f20f04c8ce1358c613c71b2b473113d51c1cb5141710580046cb2b36c32b205f1261b200521300056d08d56b01d57302656701c1b70ee1b501b1b10165d90d35c91465c11245bd05f5bb05e05d0235b90413b70ef05b022c1b00b1bb0082be2431b907a6be1966ce08498b02b7c70be97b06e9730827c51ef7cd11396f06d7c111196d07558315d96b1258d30688de036bc50432bd1276db10a5110e850c1c32b924d2b524b10b01f0008c98c18bf5cd52d5203bf21010700910f02725f16b26306a26921a26114a2650a225d16078603877b02976a0f976e0502670af0b410f5da13298c1817df00c5851dd20c0032090a071539d20b0ff2070967192b171322820f04c5cc08b5d01665d90d35c91465c112456b01d5730265bd05f56701c5bb05e56501773113d5b904197e02098203f98b02b97b06e9730827c51ef7cd11396f06d7c111196d0757bf0ec58315d96b12510601a1051127d100a7d500f57703557b22705800405b0e88d71385252046d239c8c613c5141716c339b1b60051b31856bf1d921111905f12621300005d0061b501b1b10163b70ef3b909e3b50bdc1b00b1bb0082be2431b907a6ce0848d30688de036bc50432bd1276db10a50c1c38c22212b924d2b524b10b01f0008c98c18bf52d5205113bf0090e801a1050b21070b37d10157dc03410b01f00052d5202bd1271472110d60008bf21205f0091260e80b41405c11245bd05f5bb05e5cc08b21139a9731ee96f17f96d02c97e0767240bc10401a57624710715d7be0177c001c7c401d46d2595820225641ca56613956a13610b01f000c1a8df8d28c98c78c38c152d5205153b83b63b42bf05b0090e820f36400e36315a00088b36836636035e10e0c91b00051b91e01bb008bc53990090a41b70d21b50da1b30706ba0b16dc07300052f50d3680030c91491b20051b71931b51921b11916f90cc00200700509254b2261b91e08a624274f2250090d6369,
0x100852f0a45200846dc1736da07a107086c1b002bc504310b01f0003bf2bf1b900902c03b9362d441604078905c41525741325641125540f25440d25340b25026614c5d016698203f7d500f26326157b0565da13220805598c18120b04e20d0c47df00c7240257231045852d205800421111920f1a205f12605b1363bd03c3b507b8d01038be1378c613c8e10668d20333be0af3b725c57608652d10a51e2b86cd3a250c1a6bc503d0b510f1bb09d5141712130005d90d35750a75c91465c112456b01d5bd05f56701c56501705d02352f0a45200846dc1736da07a6c32b7c1b00298b02b7cf1fa97b06e9730827c51ef96f06d7c11117bf0ec58315d10b01f0002bf1b910700908604e20a00372402520d22b20722a2091cc20f1b005800421111905f0af05b106bc503d56b01d5730265650171bb09d3c101821300005d0067c51ef7cd1137bf0ec58315d6da07ac1b0023b725c10b01f0005773be2bf1b91070af0d621000320f12a0081e020b04620904220705a710049bc503d7300135630121bb09d21300020d0a658315d7bd09f6da07ac1b0027250950005773be2bf1b910705f0af00320d22b2091cc20f03920704f2110d673303205e0c720b23f3bf0af5840865223a16d12650b510f52f0a45c11245730265bd05f56701c56501750e1956dc17397e0209730827cd11396f06d7c11117bf0ec58315d1b800510601a1bb09d1b70f51b511a1b30f41b111e213000bc50441050b26da08ec1b0020070647d100a10b01f00057652c2bf00908600320722a2091cc20d1dd20f1b021111921300005d006c1b00b000bc45855723be20a1b905e0c72d205f1268e10668be13752f0a450c1a66dc1731b80052130001b70f51b511a1b30f41b111ec1b00b1bb0086da08ebc504300058558256452c3bf0090af13e7690f12661840b00190af2415da13298c1817df00c2be2435bb05e2bd07296d0757bf0ec5cc08b10601a2b924d2b524b10b01f00097f58452e52350f1040b40860c71b80051b70f51b30f46da08e52d0861b501b1b10166ce0841bb008bc504400704800052000908410c3be0af5cc08b97e02010601a1050b27d100a2be2432bd1275770862b924d2b524b10b01f00052d5200090860532672d677b0290b41405c914697b1f97cc02657216a8ce13551c1cb6cb2b38c613c5141716c32b25b904196b1e51b20051b70ee6be1965e01ba9922077bc0125622ae5110e88c81725162b65bb05e5da1325cc08b5d90d396d02c98c0ed97e07698b1f610401a2690fc7dc02a10715d7be0175820225641ca21111905a00405f1268be13750c0868c013a50e12f21300005d0063b909e3b50bd0590353b725cc1b0028de0368d3068bc50436c51436bb0ca6bd1471bb03e1b501b1b10162be2431b907a3be0af6ce0842bd1276db10a2b924d2b524b10b01f00057752d5200090860d605e1192100afc1b0022be2432bd1272b924d2b524b10b01f00052d5203be0090af1453b725c57600a7d002010601a10507697f08b5cd0af2be2432bd1272b924d2b524b10b01f00052d5203be2100090af2d305e0043bd0450590353bb1698df0bd8d307b3b41453b914905b10657600a56b01d57302656701c5650177d00207c51ef7cd1137c11117bf0ec58315d10601a3c101821300005d006105076c1b00297f08b2be2435cd0af2bd1272b924d2b524b10b01f00052d5203be3b62100091452d305e0043bd0450590353bb16921300005d0068df09e8d306c000c1a57756a5663be3b905a14900405902505f04972504e71113020a1453ba14905b10657600a56b01d5730265650175630127d00207c51ef7cd1137bf0ec58315d7bd09f10601a3c101805d006105076c1b00297f08b2be2435cd0af2bd1272b924d2b524b10b01f00052d5203be3b83b63b421000914500320d08920904220705a73001305e14505b1063c101821300020f1a2c1b00256b01d57302656501705d0233bd03c2be2437c51ef7cd1137bf0ec58315d8d21692b924d2b524b10b01f0005775203be3bb3b63b42bc21020a1070091450f30ae01993703b0b10f141604076813e41525741325641125540f25440d25340b25026614c5d016698203f7d500f57b0562632612080035da13220715b98c,
0x11263b914905b10656b01d57302656701c5650175630123c10182130003b725c7c51ef7cd1137c11117bf0ec58315d7bd09fc1b00210b01f00057752d5213be2bf20a1070b41272410ae0195cc0520b10ce77a061786123bc505726614c5d016698203f2632617d500f5da13257b1dc98c1812080553b507b7df00c20d1268d203558510c3b914905800405b1065d90d32bd0345c914656b01d57302656701c56501756301220f1b02111193c101805d00698b02b7dd0b397b06e7c51ef7cd1137c11117bf0ec58315d7bd09fc1b0023b725c10b01f00057752d5213be2bf20a1070b405e12703c8d20353bc02d0580043bb16105f0493c101805d0063b51a771122d000c1a5775623be3b83b620d05a1263a76ca1cb1b00051b53a651d1356cc2b88cf2b551f1038d11047220c472015720c05520912620b04e72402521111905800405f0e905b0223bb07e8de0365750a757302656501720f1a252c08e7cf1fa7cd1137bf0ec58315d3bd03c3b906c3b507b6db0851b70111b302410601a8d203321300005d0061bb0086cf0b710510a1b902c520084c1b0023b725cbc504310b01f0005773bf2bf0090e92410ae0195cc0520b10ce77a06178612326614c2632610b510f5d01665d90d32bd0345c91465c11245bd05f56701c5da13298203f52c08e98b02b7dd0b397b06e97308296f06d7c111198c1817d500f6db08510601a7df00c57b0a16cf0b710510a1b902c520084bc5043c1b00258503073302f7290d410b01f0003bf2bf20905900912605556501720d0b820902f3b507b20b04e7bf0ecc1b0027320308d20357240253b725c10b01f0005855772bf21020e10705a05910c00320719820b0597400f773203005800421111905f0e920f1a220d0e72090563bd03c05b0223bb07e3b909e3b50bd8d20338de0363be10a58302852c08e3b725c21300005d0066db08558400c57a00f57600a592097c1b0026cf0b71b902c5200847de0e47d41127d00b27ec19a10b01f0002bf10500910a04041121340f21240d21140b20d26202726104b77a02825f0944151c541308025d02193503141718f0b00190af0c72652622670af0b51515d90d35da1325d01665ce1835cc08b57600a2690fc98b1f698c0ed9821d798020297e0767d00b2c1b0027dc02a00058352d5212bf10502804041121340f21240d21140b20d2620e825f09425d0214151c541308041718f9350310b00190af0c72670af2652625d90d30b515198b1f62690fc7dc02a58210920b2d83b725c5860745da13258400c5d01665ce1835cc08b57600a7e004a98c0ed7de0e49821d798020297e0767d00b2c1b00205a08310b01f00052d5213be2bf10510a02177b06200057741626826625d10502104b77a0542600270004162bf26826626426225e25c10505b0e809440a04041111d40f1cd40d11c9362d478911b0005db41641441225f0b409402726315525f11b26104b25d06278806377a01e5da1325cc08b98c0ed97e0760002682662641050af0c72a80ae01993406b0b10ce41604078612341525741325641125540f25440d25340b2500005d858352d2670b40af29677e0f20ae0190b118f5d01664160409821d741525741325641125540f25440d25340b25000058352f5242bf2671050b40860051bb09d1b70f51b511a1b30f41b111e0006db6ce1b80850d605e1192100af20f08520b2d83bf02c3b725c58400c57600a7de0e47d00b210401a107086213000c1b00210b01f0002bf1b900902c1cc20800320722a20d22bbc503d1bb09d6da07a0003be21221020e20a1b90af0190b10f10af06376813e78905c26602725d24c5bb05e96d02c2612605c11249731ee25f24e5bd05f96f17f2632615c914697b1f97cc02657216a7be0175641ca7c401d56a1362652625d90d30b515198b1f62690fc7dc02a5821a220e00320722c20d0b820b05920902f7c001c73817573209a56613905a00421111905f1268c22218be1378e71745353a58c613c51417151025a50c1a66e23a48ce13551c1cb6cb3a36c32b705905858a0c55da13258400c5d01665ce1835cc08b57600a3bd03c7e420698c0ed7de0e49821d798020297e0767d00b28c013a8e10668d20331b111e10401a21300005d00650e1951bb,
0x10535211512690c08a624277b0297a51b63690090070105da1325d01665ce1835cc08b5f61e2bc503d98c0ed9821d798020297e0769a80011bb03e00902c0006f96cf5771050b50b707926605377b0297860380b408552f0730020070050b72690fc5821f75cc08b5d90d300706497e0766dd070c1b00298b1f600902c0007dd6cf52c2bf1b310509d04b77a0e126002792907c25f09440a04041516e41111d40f1cd40d11c9362d47890a426309d25d02141308041718f9350310b00190af0c72670852652625da1325cc08b57600a98c0ed97e0767d00b22691d80005d858352e2bf1050b408504b77a0e126002792907c25f09440a04041516e41111d40f1cd40d11c9362d47890a426309d25d02141308041718f9350310b00190af0c726708552f11f26526288b10e0b515136125f35f0e53690095d90d32690fc5da1325d01665ce1835cc08b57600abc503d36706998b1f65821f798c0ed9821d798020297e0767d00b26dd070c1b0021bb03e1b501b1b10165200d188906f1b907a00902c0007dd6cf52c2bf1b31050050b70f626002725f11b00078926826626426225c0a41557882d493716e41404041121340f21240d21140b20d0005db52e4164122630b409d21c25e0272632615c914697b1f926104b7cc02677a0545721dd05f09505a0e75da13258400c57600a25d1c705d00698c0ed7de0e47d00b2c1b0027240a60004162bf26826626420d1050b408e0190af0630b118f5da13241604098c0ed41525778905c41325641125540f25440d25340b25000058352e2bf2671050b408509d1ba0051b70f51b511a1b30f41b111e1b907a0006db0841e0bc503d1bb09d6da07a00902c0001b907a0a452e0147de0e410401a1070ec7be07250e1956dc1732bc2432bf02cbc503d1bb09d6da07a1b80842b924d2b524b10b01f00000902c28a6d32041b40051b10ba6dd0a452e0145240657de0e47d411210401a1070b37dc03452c08e6db0851b70111b30246cf0b75200841bb008bc500d2bc2432bf02c2b924d2b524b10b01f0001b800908400320904220705a73001305e0040590585841230ae0ce0b510f05b13921115220f11720d11620b1978e10d08c208a3b60d65cc08b97e0207d100a5770e95c11245bd05f56701c97308296f06d7c111158315d10601a10510a52c08e6db0851b902c6cf0b721300005d006520084c1b00210b01f0002bf00902c0d621000320f03920d08920b04620904220705a73303273001305e12f5841230ae0ce0b510f5cc08b5c11245bd05f56701c97e02097308296f06d7c111158315d52c08e7d100a10601a6db0852130006cf0b75770e910510a1b902cc1b00252008410b01f0003b62bf0090d604041525741125540d2532660272631bf78a13325f24e5dc1b55d016698e16598203f7e10747d500f5871cf57b0a17350fa7290de20600320f04c20b05920902f73113d73203005800405b1c28de0368d20333be12720d1dd41705d41309c40f09b40b07c58412392804d2652620ae0ce26126025d24c2691d80b510f52c08e5cc08b5d90d35c11245730265bd05f56701c5bb05e6db08597e02098b02b9730827cd11396f06d7c111196d07558315d6cf0b77d100a10601a21111921300005d0065200845770e910510a1b902cc1b00210b01f0003b62bf05e00912f04041525741125540d2532660272631bf78a13325f24e5dc1b55d016698e16598203f7e10747d500f5871cf57b0a17350fa7290de20600320902f73203005800420d1dd05b10656b01d5730265bd05f56501720b23f20f1b02111193c101821300005d0062691d87c51ef7cd11396f06d7bf0ec58315dc1b00200058541641240e40a3be3b62bf26426025c1070b40af05e12713298c1815db2417df00c0005cd5842bf1070af1231237870ce5d90d398b02b2661840b001900052d1070b40ae0ce00405902505f04972504e71113020a12705b1063bf0e90b510f5c112456b01d5730265bd05f56701c56501756301252c08e9730827c51ef7cd11396f06d7c11117bf0ec58315d7bd09f6db0853c101805d00610601a6cf0b7c1b00210510a1b902c5200843b725c10b01f0005772bf0090e900321117620f12a2091ce2071b772509571004905e12720d,
0x10f605e2d256b1795651785630e358403b91d17791713b9150c34160402110b70b00199362d441525752d0ce20f1a20b50f92130003bd03c5c11245bd05f5bb05e05d0235b90410af063c1b00b8e10668d203397308296f06d96d07558315d96b12576b14b78905c41325641125540f25440d25340b250000bc45e15db57752e5215103bf3b62671b610711a03b4160409362d441525778905c41325641125540f25440d25340b25026614c2632610b514e5d016698203f7d500f57b1dc5da1325d90d35c914656701c5bb05e5b904156301205d00698c18198b02b97b06e7c111196d07596b1257bd09fc1b0027df00c10b01f00058452e50e3b62bf20910710f00320b04620904220705a20f0f573001356301221300020d0a658315d7bd09fc1b0027250950005772bf21010705f10a00320d0c42090a02070967231d120b0f67150bf7130f020f0f55750a756b01d56701c56501756301221300005d0067cf1fa7c51ef7c11117bf0ec58315d7bd09fc1b0020005772bf21010705b10900405b0bf05f0497140a07111ce20805520d0f43bb1693b51290590358d30688e10663be0b820b0f620f0f556b01d57302656701c56501756301205d00652124f7c51ef7cd1137c11117bf0ec58315d7bd09f3b725cc1b00236626300902c10b01f000bc457752e50c2bf2101b71070030b813071004905e00405902505b16c72504e7180ff00057756a56220b05c0f600405b08805902505f04905d02373004c7251a471112a000c1a58257756220f0f526a05a00405f0cf7201570005723ba20d05c0580f410605a1263b91ac3c101820c199000c1abc458257757256a5665645623be3b621020e20a1b70b801305e1197310e2000c1a58252c3b62110b71f698a0d37dc02a5d80855820b853c3ab5253aa8983a98812a40b50b75172ba52f07300200700506f88806936600e3651e76f81936ea3a83630ab35f0906dd0d21b60051b309d36125f369009bc503d57600a0070646c51431bb03e1b501b1b10167d00b21b907a00902c0006cf52c2bf10509d0032110e220b04620705a73001320905620d0e705e00405b0b820f1a23b725c3bd04505905858400c57a00f57600a2130008d71388df08c8e10667de0e47d41127d00b2c1b0023be0d605d02310b01f00058253d52e52c5245162bf1050b80032110e220b04620705a73001320905620d0e705e00405b0b88d71385250f80020070050f420f1a20590583bd0458e10668df08c3be0d658302a7dd09d3b725c58400c57a00f57600a21300005d0060070647de0e47d41127d00b2c1b00252f0706d31a500902c10b01f0006cf52c2bf1b310509d0b820c00321111920b05905f0bb2090d42070de73209a72817058400c57a00f2130007de0e47d4112c1b0020008e08d652e2bf20e10505b0b82b936200e8981d036525e53c15c5341748ee1538e617574119873922c20600321111905f03220d0b820b05920902f73209a05a0e520f1a23bd03c3b906c0590588d20338e10663be0d636125f36900935f15858302abc503d58a0c558400c57810057600a59209721300005d00688b0ea3670697dd09d1bb03e1b501b1b10167e42067de0e47d22007d00b27ec19ac1b00252f0706eb22e5200d188906f1b907a00902c0006cf52c2bf1b31050050f400320b04620904220705a21117620d0a673001372509505e00421300005d023000c1a5825795775213b820e05a0580e50e535e10e36706988a11f88906f0040070030736dd07036125f369009bc503d0070641bb03e1b501b1b10161b907a00902c0006cf52f52c1b30700032110e220b04620705a73001320d0e720905605e00405b0e956d08d7c714820f1a20b00193bd0450590580af0633b725c8df08c8e10662130005da13258400c57a00f57600a41604005d0233be0d6c1b00298c0ed7de0e47d41127d00b241525778905c41325641125540f25440d25340b25010b01f00058252e52c2bf2671050b40e922071a16f20600321111921300005f03220d0b820b05920902fc1b00273209a0008e058556c52e2bf20e05b0e910920b23f3b725c58607458400c57600a7e004a7de0e47d00b2c1b00205a08310b01f0005823be2bf1050d60cc00200754b0ae0050d1266,
0x107a00902c10b01f0006cf57652c2bf0050c02d33bf13c05e00405b1393bb2298c73b50590583bd03c21300005d0068e10d08d20ef8c208a000c1a58556a5665153b711a0137310e205e11921010c3b710f51c1f08781f141705d92804d5841230ae0c00b50d750f08186b2335181f36c619e1b20051b726356b01d56701c5bb05e5b904156301250d2da5cc08b7c51ef7c111196d07558315d96b1257bd09f36125f36900997e02010601abc503d3670607d100a52f07010509dc1b0026bd1471bb03e1b501b1b101687c0b01b907a00902c10b01f0006cf57652c3652bf00510f00a57725c2be2432bd0147de0e47d00b210401a10715d58201373104220800321115220b19752f1b420704f3be2d373303205e0040590583bd03c05b1393bb22921300005d00620f11720d1168e10d08d20ef8c208a2b924d2b524b10b01f000c1a58556a56651d3b710f00320904220f03920704f73001373303205e12720b23f3bf0d226508726104b25d06241309c40f09b40b07c2130005bb05e56501777a01e92804d58412320d0b8c1b00296d0757bf0ec58315d0005cd52e4163b63682bf2101070b40af00510c00320d08920b04620904220f03920704f73001373303205e2d22130008e1066000c1a5cd5ba58558256452e3bf3b62100b40d204041525741125540d25300041641240e40a2670b40cb2825c51447723b49771ae2661840b00190005191070b40ae0c003b9362d441604078905c41525741325641125540f25440d25340b2505da13226618498c1810af1237df00c5851dd05d02305f0495630125730267cd11358315d7bd09f71122d0005cd52e2bf20d1070b40b806936610e88906f88a11f0040070030736dd0d235f0901b60051b307036125f369009bc503d0070641bb03e1b501b1b10161b907a00902c0006cf52f52c0701a51b20051b70b82110b76d20f850d0b10020070050c052411a58315d10601abc504410509d3b725cc1b0026bb0ca1bb03e1b501b1b10160070642be2431b907a00902c2b924d2b524b10b01f0006cf57752e52c2bc0b724a41204040b21841516e41111d40f1cd40d11c2640a425d1c741703b9360f37880630ae1840b53b32690c026706126306a77b0525cd0cb20c00320910f5da13298c1817df00c58510c5142be50f0818702bd86b2bc36200e36511b20703a72402505800420b0f605b10905f10a20f0f556b01d2110b75630127c51ef58315d7bd09f10601a21300005d00636125f36900952411a10509d3b725cc1b002bc503d35f1583670692be2436bd1471bb03e1b501b1b101688b0ea5200d188906f1b907a00902c2b924d2b524b10b01f0006cf57752e52c2bc0050c01038d11043be1267220c420c00320703a3b906c20910f7240258d203558510c20b0f620f0f50580045750a756b01d56301221300005d00651e23450f08105f10a05b1097cf1fa7c51ef58315d7bd09f3b725cc1b00287a16886b23310b01f0006bc57752e3652bf21010700511b1038d11043be1267220c420c00320910f51e23450f08187a16886b23336400e3633b28813b135f15836706988b0ea88906f00400700311a20703a3b906c7240258d203558510c05800420b0f605f10a05b10920f0f55750a756b01d2110b75630127cf1fa7c51ef58315d7bd09f36125f36900921300005d00610601abc503d0070643b725cc1b00210509d6bd1471bb03e1b501b1b10161b907a00902c10b01f0006cf57752e52c5242bf11a0a425d1be2652bb77e0f27802327880630ae18426711a5d21b19841bb7d73b05113af57d3ae2632612691d80b514e86d3ad8d93ac5d016698203f36400e5e01ba7d500f3630b535f0b699220857b22787c11836724f7e50c58d713852006858b1d33be1267391d25da13252723120c00398c1816d523020703a3b906c20910f7df00c1b20057240258d203558510c20b0f620f0f51b70b836125f3690090580045c914656b01d5bb05e5b904156301250d0b150f22fbc503d21300005d00697b06e7c51ef96d07558315d96b1257bd09f6bb0ca6bd1471bb03e1b501b1b10163b725cc1b00205b10905f10a1b907a00902c10b01f0006cf57752e5242bf21010700311a00320d08920904220704f73001373303220b,
0x11038d11043be1267220c441703b20c0557880639360f33b906c3b507b5da1328d203598c1810580047df00c2090cb05b1095850b121111905f0c020b0f620f0f53b725c57600a26706126306a7d002077b05297f08b5cd0b75343b95303b85173b78903b688c29e8732586c51435750a756d08d56b01d5650175630120ae0ce7cf1fa7c70be7c51ef7bf0ec58315d7bd09f10601a1050ca52e24f36600e3652c13631d535f1898881d45200d100400721300005d00636125f36900900701000302ec1b002bc503d52c09d2be2431bb03e1b501b1b10162691d86db0841b907a00902c2b924d2b524b10b01f0006cf2bc0b40b703f9831667d500f5d114c57b1dc5da1325d90d356701c05d02398c181c1b00298b02b7c111158315d7df00c10b01f0005843b62bf2662622091070b40cb00320b04e20703a72402521111920f1a220d0e720905605800405f1e33bd03c05b0223bb07e3b725c2130008d20338de03605d02358400c57a00f57600ac1b0023be0d65830287de0e47d41127d00b210b01f00052f52d5212bf1050ca0b741705d05b0b85770b121111941309c40f09b40b07c26508726104b25d06205f0c056d08d56b01d57302656501792804d77a01e5841233c10182130007c70be7c51ef7cd1137bf0ec58315d0ae0cec1b0020005cd52d5215162bf1ba1b41b01070b40b724571a2c020b04620705a73001300058256c51621205f0c00b705800405d02358315d00058552d41641240e40a2bf26426025c2101ba1b41b01070b405e05a0b7003209115213000c1b2752070967130f03b61063bf0338d31c221117620d0a672516220b0ff05f01320f04c71916c73108800058257657256a5645213c005b0b81bf2620272670cb78a13325f24e5dc1b55d016698e16598203f7e10747d500f5871cf57b0a17350fa7290de20600320f04c73113d8de0363be12720d1dd20b05920902f3b70d02130005730265bd05f05d0237320308e0058c1b0027cd11396f06d58315d0ae0ce2691d800058552d41641240e40a2bf26426025c2101ba1b41b01070b405e0590b700320703a20902f72402573203020b0f620d0e705800420f0f521300056b01d05d023563012c1b0027c51ef58315d7bd09f05b10905f10a0005855772bf2101070b103b9362d44160cb78905c41325640f25440b2502661840b50d750f22f5da13298c1810af1237df00c5850b10020070050c05cc08b97e0207d100a5770b75bb05e2110ef5b904156301296d07558315d96b1257bd09f10601a10509dc1b0026bd1472be24352f07000706400902c2b924d2b524b10b01f0006cf52c2bc09d00405903005b0bf73302f7140a020800320f1b005f2c071b24520715b20b23f3bf1e453d0fd6eb22e1b20051b726336724f52005b77a0e192905d4160cb5112bf41325640f25440b25076b1eb2661840b00190af0ea20d0b850d0b15172ba6bb0ca0b50d750f22f0020075cc08b00701097e02056d08d5bd05f56701c5bb05e5650175b9041563012bc503d21300005d0067d100a7c70be96f06d7c111196d0757bf0ec58315d96b1257bd09f6c51436bd1471bb03e1b501b1b1016c1b0021b907a00902c0006cf58557652e2bf2101070040b10ea41705d92804d5cc08b97e0207d100a0006cf58557652e2bf2101070b40af0ea0137310e205e119000c1a58252c2110ef00320b04620904220705a73001305e00405b1c28d20ef05905857725c20f1178e10d03b60ea21300005d00620d0b858315dc1b00210b01f0006cf5cd58552e4162bf2101070b40af0ea00320f03920904220705a73303273001305e12720b23f3bf0d25bb05e56501721300041309c40f09b40b07c26508726104b25d06296d0757bf0ec58315dc1b00292804d77a01e20d0b80006cf5cd58552e4163b62bf2101070b40af0ea0137310e205e11921010c3b711a41705d92804d5841230ae0c05142be5181f38702bd0b50d750f08186b2bc6c619e36200e35f1581b20051b726350d2da36510f88b0ea56b01d56701c5bb05e5b90415630125cc08b7c51ef7c111196d07558315d96b1257bd09f36125f36900997e02010601abc50443670697d100a52f0706bd1471bb03e1b501b1b1016c1b00210509d00706488906f1b9,
0x12bc21110705209572417657600a7d002097f08b5cd01e0ae0ce05e11952c0ef2100610b503e77b052563012c1b00258315d7bd09f2be2432b924d2b524b10b01f0005212bc10703e23487a16836400e3610aa1b40053670603630b535f0b61b11c187c0b46cd1010040073690091bb00800701051f103bc50438d11043be1267220c420c0552090cb3b906c3b507b8d203505800405f10a5850b105b10920f0f520b0f63b725c57600a7d002097f08b5cd01e0ae18426706126306a0b503e0030371b70111b302456501756b01d5630125750a7c1b00205d0236cf03d2be24377b0527cf1fa7c51ef7bf0ec58315d7bd09f1b907a00902c2b924d2b524b10b01f0005212bc21010706104041121340d21126202725f24e5d016698203f7d500f57b0a105800405f0497290de7110c02060032090d105b0b820d0ea4152ac20f0d741705d41309c40f09b40b07c92804d5cc08b97e0207d100a5770b12112b020b23f58400c7de18198d1325db1db0ae1842670573bf043bc40522650872691d80b503e3c101821300056501757302656b01d563012c1b0025c91465bd05f5bb05e05d0232be24397b06e7c51ef7cd11396f06d96d0757bf0ec58315d7bd09f26104b25d0622b924d2b524b10b01f00077b5212bc10705200405903005f01373305973104620a0d020f0d72090d141705d05b0b85770b12110b720d0ea58400c7de18141309c40f09b40b07c98d13292804d5db1db0ae18426709d50d0c85cc0522691d80040070b503e00303756501757302656b01d5630125c91465bb05e3c101805d00626508726104b25d0626cf03d2be24397b06e7c51ef7cd11396d0757bf0ec58315d7bd09fc1b00b1bb0080070101b907a00902c2b924d2b524b10b01f000bc477b5212bc10705200e36509936123588c0988801c46df07f6d312e1b025d3670603630b535f0b687c0b40040070030376cf07052d0347dd1f698a0d35d80310b00190af04d93406b92905d416051c1b00b3690090070105300c252e014524065520015bc500d2bc24346d2c32bf00a7e004a7de0e47d411297e0767d00b210401a10715d5770955820132691d805e1dd7310897240a600902c2b924d2b524b10b01f0005cd5ba58557220d0b405c0ea00405903005f04973302f7111ce00058556220905c05a0d10d03b61273bf0d18e005805800405f0492060037110c021300056501756301256d08dc1b00205d0236cf03d2be24326508726104b25d0627c70be7bf0ec58315d7bd09f2b924d2b524b10b01f00077b58541641240e40a2bc21020e20c20a2081ba1070b40af05a0050d02a926202725f2a726508726104b25d062000c1a77b41626826620f0d72b48c81725161c96c42221b40051b10776bd11471a16f50f13a1b70111b30248c12287120961b907a0006ce56c5643bf2071ba0590050d112a20e0032071b700071121221020c20a2080c02c271004905e119000c1a56250c2110b704905e1197112c22100b158412357605d92804d0ae0190b10f176813e50e1146bc0771b00051b51876c326e51521976f09d41604050d0c81b70111b30245630124152575bb05ec1b00b6cf03d2be2430b502996d0757bd09f77a06141325641125540f25440d25340b250bc50571b907a2b924d2b524b10b01f0005cd5212bc2671ba10700509d09572417605e1192100b157605d92804d5841230ae0190b119b4160404152575c11240b5029c1b00297308277a06141325641125540f25440d25340b25000076f5cd5212bf26710709d0522bd0475cd02950c09177a061bc505726602726906726321e2610a825f16b25d08f2650ad78603876607d5d90d35b904198b02b58315d96b1257bd09f0005625211070b503e1412690672610a825d08f2670782650ad78603876e0507680a376607d5d90d35c11245bb05e5b904198b02b97308296d07558315d96b12510601a1050ca52e24f50f08186b0fe36600e3652c15200d13631d535f1898881d400400736125f369009007010bc503d00302e52c09d6bd1470b40b71bb03e2be2431b501b1b10166db0841b907a00902c2b924d2b524b10b01f0006cf2bc03d22757a00f7d403f9831665d10f277f1fe8d71382640a425d1c75251de1b716d6cd10151f,
0x196b1257bd09f6db0841b907a00902c2b924d2b524b10b01f0002bc10701206a2661840005cd5765201070b40ae0260688d20353be12657600a7d002097f08b5cd2410ae1842670870b507c5e01ba5da13299220898c1817e50c57df00c5871cf58b1d35851dd0580f4bc504405b1d13b91ac3b71163bb16157302600704805d0231b70115630125750a7c1b00205f0137cd1137cf1fa52103e58315d7bd09f6cf03d2be2437391d273513f7310897220c42b924d2b524b10b01f0002bc20d1070230051b51541b107f6de16700219f51d2c550d1fd50f13e7771ec7671ad7690f153023878a2ad52d0ce0b00190af0f39393be1b70111b30246cf03d2bd1a152e05c7882d45dc1b55da13293703b98e16598c1815c91465bb05e5b90414160401bb0087e10747df00c97b06e96d07596b12541525741325641125540f25440d25340b2501b907a000bc458a5865842bf2671070b40870051b52c61b10db6ea0fd00219f51d2c550d1fd50f13e53c2377771ec7671ad7690f17961b352d0ce0b001952e05c0af0f37882d494520193703b41604041325641125540f25440d25340b25041525726614c2632610b507c5e01ba5e81e15da13299220899a0cd98c1817e50c57ed0975d01667df00c58b1d35930f798203f1bb0085850d10580047d500fbc504405b0bf57b1dc3b71155d90d35c91465bb05e05d0235b90410070481b70111b302456701c563012c1b00205f01398b02b97b06e7c111196d07558315d96b1257bd09f52103e6cf03d2be2437410fb7392367310427140a01b907a2b924d2b524b10b01f0002bc20910707d08186b0fe6bd1023662d91b40051b10ba6dd19d52f11050e0781b302426614152103e6cf03d0040072690672610a825d08f2bd03400302e78603876e0507680a352c0615d90d35c11245bb05e5b904126518e1bb00800701098b02b7dd0b397308296d07558315d96b1257890b96db0841b907a00902c000bc45e15db5621b61070b507c1d536200e36717a86c17b6bf19451014b8881d435f0a91b00051b51b858400c7de18198d1325db2d676a0f93bf13a3650b03610c687d0eb50e07800400726614126906725d08f2650a200302e26110d78603876e0507680a352c06177f0c10b40275e41df9962097e93bd5d016698203f7d500f57b0a18c122858f3bc73d3bb5e01ba9922087e50c558b1d373922c7290de7120965650175cc08b97e0207d100a57702505800405b1d172503a7222c43690091bb008206003bc504405f01320f04c2130000070481b70111b30247310645730265630125750a7c1b0025d90d35c91465c11245bd05f5bb05e05d0235b904152103e2110526cf03d2be24398b02b7cf1fa97b06e9730827cd11396f06d96d0757bf0ec58315d96b1257bd09f6db0841b907a00902c2b924d2b524b10b01f0002bc20c20a20810701704041121340d21126202741521b41309c40f09b40b07c25f24e41705d26526226126025d24c92804d5d90d35c11245bd05f5bb05e0ae18498b02b97308296f06d96d07526706a2691d80005e55d15cd5765201070b40270e10b001992905d0af01e41604041525777b05b41325641125540f25440d25340b2500005cd5765202670b406a0e10b001992905d0af01e41604077b05b41325641125540f25440d25340b25041525726606425f24e5d016698203f7d500f57b0a17293ba5cc08b0b506197e02052d0367d100a8df13d5770f53be1b005800420e00305f0492130005d90d35bd05f05b08805d0235b9041563012c1b00298b02b96f06d58315d96b1257bd09f20705a0007315202bf21020c20a20810706405d4160d777a01e92804d2691d80ae184000c1a5cd57626625e20f1070b40640675830fc2680272650ad26321e25f16bc1b00bbc504400706476607d2670792610a825d08f7860380005d85b856252c0b50610c071004920d08920b04620904273001300058256221221005f0490051b51e91b11946be17b51027486d17a36600e35f1897141ed3631d53650b03610c68881d487d0eb0040073690091bb00800302ebc504405e11952c0ef0070481b70111b302456701cc1b0027c111158315d52103e6cf03d2be2436db0841b907a00902c2b924d2b524b10b01f000,
0x18d203352001705b0223b909e8de03652c0233be0d658302958400c57810057600a7de0e47d22007d00b205d00610401ac1b0021070122be2432b924d2b524b10b01f0002bc26701700e36509936123588c0988801c46df07f6d312e1b025d53023878a1335240865dc1b598e1bc0ae0190b103193406b41604041325641125540b2503670603630b535f0b687c0b4004007369009007010bc505752e0855d90d398b1f60030374152577dc02a10401a5200170b50016cf03d2be24340f25440d25310715d00902c2b924d2b524b10b01f0005832bc26702900320703a20b0597240257320300580e520905620d0e705b21d8c81725161c96c402356d02920f1a23bd03c3b906c3b725c8d203358400c57a00f57810057600a3be0d67de0e47d41127d22007d00b22110ef21300005d00600400700303710401ac1b00b1bb0080070105200171070126cf03d2be243bc505700902c2b924d2b524b10b01f00058252c2bc2670233c079723753d1d08992c836000e36509988c0986eb0db6df07f1b025d53023878a1330ae0190b11485e81e199a20a7c608d3670603630b535f0b65dc1b587c0b441604098e1bc00400700303741525710401a3690090070105200170b50011070126cf03d2be24341325641125540f25440d25340b250bc505700902c2b924d2b524b10b01f00056d2bc2670292221b40051b12161b70111b30241b907a0006ce6c41ba02300320923620d13f20b2392070fa73817573412b05a00405f0495630e39150c35b910b7670915250f88e71745353bf50d0c920f1a20590353bd0458d30688e317c8df08c3be0d62110ef58318f5311676e32c76df07f6d312e1b00051b50da6dc07352d02e00200700502352e0170b00190af01e58a0c55860745cc08b57600a4160407e42067e004a97e0767d00b221300005d0063690091bb00841525710401a1b70111b3024c1b00241325641125540f25440d25340b250bc50570b50011070126cf03d2be24377b05b0070486db0841b907a00902c2b924d2b524b10b01f0005202bc26701700320b07120704f7290bb73303205e00420905620d0e705b21d8c81725161c96c42161b02d93670692110ef88906f20f1a252d0363bd0458df0230590358d306856d08d3be0d67c714858318f0b00190af01e3b725c58400c57a00f5cc08b57600a4160407de0e47d411297e0767d00b221300005d00641525710401ac1b00b77b05b0b50011070122be24352e01741325641125540f25440d25340b250bc505700902c2b924d2b524b10b01f0005202bc26700502300320904220b07121112820f03920704f7300137290bb20d0cf73303258400c57a00f05e0047de0e47d411221300005d00610401ac1b0021070122be24305b0223bb07e2b924d2b524b10b01f0008df58256c52f2bc05802300320b07121122620f03920704f7290bb74f22573303205e00420905620d0e754a09205b0220040078de03600302e52c0e90590358d30683be0d658318f0b00190af01e3b725c58400c57a00f5cc08b57600a5a02244160407de0e47d411297e0767d00b27fa20b21300005d0068a624241525710401ac1b00b3690090b50011070122be24300704877b05b41325641125540f25440d25340b250bc50576db08400902c2b924d2b524b10b01f00052e5202bc2670171921b40051b11916f90cc00200700509254b0ae7a51b65f61e28a62423690091bb008bc50572660539a800177b02900704852115126916477f0c15da1325d016657a00f5ce1835cc08b98c0ed9821d77d411298020297e07610401a1b70111b30241070126cf03d2be2431b907a00902c2b924d2b524b10b01f0002bc0b500108186b0fe6bd1023662d91b40051b10ba6dd19d52f1107890b950e0782661410040072690672610a825d08f00302e26521f78603876e0507680a352c0617971c00b40260af2415e81e15da13299a0cd98c1817ed0977df00c5cc08b5930f758503097e0200580047d100a05b16c5770f67411f27330597180ff20a0171bb008bc504405f04956301220907d21105200704852103e20d02321300005d0061b70111b3024c1b0025d90d35c112456b01d5bb05e5b90416cf03d2be24398b02b9730827c51ef96d07558315d,
0x17ec19a10401a1b70111b302405a00f5830011070126cf03d2be2437410fb1b907a2b924d2b524b10b01f0002bc20900301722574e22654a0925a022421000320b0717290bb8a62422090563b725c7fa20b57a00f00400700302e52c03e20f03920704f73001373303205e00436900920d0e7059035bc50438d306858400c57600a3be0d67de0e47d41127d00b221300005d00600704810401ac1b0025830015210231070122be2436db08400902c2b924d2b524b10b01f0002bc05a00f08552f12821000320b07120f03920704f7290bb73303205e0040590358d30683be0835d90d398b1f67dc02a0b500120905620d0e705b0173b725c58400c57a00f57600a21300005d0067de0e47d41127d00b2c1b00210401a5210232be24310715d2b924d2b524b10b01f0005832bc00121341004040f21240d21140b20d2620e825d02125f0944151f441706b4130809350310b00190af0c72670af52c0172652625d90d35da1325cc08b57600a98b1f698c0ed97e0767d00b22691d87dc02a10401a5210230b50012be24310715d2b924d2b524b10b01f0005832bc05b0171707290d48d72232080032111a020b04e20703a7240bc8d303c3bc02d3bf08c3b909e3b50bd3bb07e8de12073103e20f0d777a05420d08e25d02141706b9350310b00190af0c72670172652623b725c5d90d357a00f5cc08b57600a98b1f63c10182130007d411297e0767d00b22691d87dc02ac1b00210401a0b50012be24310715d2b924d2b524b10b01f00058352c2bc05b0170032090d420b04e20703a7281707240bc8d72238d303c2111a03bc02d3bf08c3bb07e3b909e3b50bd8de12073103e20f0d777a05425d02120d08e41706b9350310b00190af0c72652625d90d398b1f67dc02a58202852d02305a0293b725c57a00f5cc08b57600a7d411297e0767d00b23c10182130002691d810401ac1b0022670170b50011070122be2432b924d2b524b10b01f0005212bc0230e221000320b04620904220705a20d08900073152c21220e03e00320b07121112820f03920704f7290bb73303205e0040591f820905652e08520d0e73b725c5d90d38df08c58400c57a00f57600a98b1f63be0837de0e47d41127d00b221300005d0067dc02a10401ac1b0025820280b50011070122be24352d0232b924d2b524b10b01f0005212bc05a02900320703a20b05972402573203005800405f1e33bb1568e01b420905620d0e705b02952e02820f1a23bd0453b725c8d20338df08c58400c57a00f57600a3be0d67de0e47d41127d00b22110ef21300005d00610401ac1b00252d0231070122be2432b924d2b524b10b01f0005825212bc0281758e71747391d220c00320b1f22071985351ea2090fb7401538ef15c53d1d08992c88913c136000e36503e6e32c76eb0db6df07f1b00051b50293630b535f0b658a0c536706087c0b40040073690091bb008007010bc50435920973be0d67e42067ec19a21300021111910401a0030371b70111b3024c1b00205f01320f04c1070126cf03d2be24352e0287310881b907a00902c2b924d2b524b10b01f0005825212bc05b02923620800320b2392070fa7381758e71745351ea89126720d13f73412b58a0c55860747e42067e004a2130008e317c10401ac1b0025310981070122be24388d0992b924d2b524b10b01f0006e26de3bf3652bc21020e05b00503e10e88a11f3690093610aa6dd0da000bc452f36635e1b500502909a73302f20800320d13f20b2392070fa73412b05a0e55781000590583b906c7d22008e317c53109888d09936400e3610aa6df1541b40051b10ba6dd19d8e10663670603630b535f0b687c0b420f1a20040073bd0453690091bb0080070108d20338df08cbc504358607458400c57600a3be0d67e004a7de0e47d00b22110ef21300005d00610401a1b70111b3024c1b00200303752d0231070126cf03d2be2431b907a00902c2b924d2b524b10b01f00058252e5212bc0280e520f1a205b0223bd03c3b906c0590588de0368d20338e10663be0d658302858400c57810057600a52f0ca7de0e47d22007d00b205d00610401ac1b0021070122be2432b924d2b524b10b01f00052d5212bc0230e505905820f1a28e10663bd03c52f0ca,
0x10016db0841b907a00902c10b01f00020e1b10030021515da13252001598c0ed7d00b210401a1070829721245c005076f14125d18d26707826916426110d26521f77d1637680a377f0c17971c02bc00110b01f0005e95d15cf5cd5ba57b50e0b50121412650a22690672670792610a825d08f76e0507860380b40275cc08b5d90d35c112497e02098b02b97308258315d10601a1050b25770257d101572504e2bc00110b01f0005e55d152c52020b05900f1412650a22690672670792610a825d08f76e0507860380b402757702505800405b00c72503a2060035cc08b5d90d35c112405f0132110ef97e02098b02b97308258315d10601a1050b27d101573103e21300005d006c1b00bbc500d2bc00110b01f0005e95e55d15cf52c52050e36720e20c20a2081b100c1412650a22690672670792610a825d08f76e0507860380b402757700c5cc08b5d90d352d0345c112497e02098b02b7dd0b397308258315d10601a1050b27d10152bc00110b01f0005e95e55d15cf52050e36721020e20a2071b105e05b00c3c73ba1083b73c658415e3bf06873204f3bd03c8d20bc72503ac1b00bbc500d2bc00100057752036721020e20a2071b105e05b00c05b2661da77a01e0ae01926526226126025d24c0b519c4113c540b3c40b11c891823d41605146d3c32bf01c2691865660bf05a00a5211f57de1a15cc08b5d90d35c11245bd05f5bb05e5b904197e02098b02b97308296f06d7c111196d07558315d96b12510601a1050b27140a0c1b00bbc500d2bc00110b01f0007d052f52c52450e2091b605e00a1b37972379452010b00190af01e77b05b26614d4160512691d80b50615e81e199a0cd7ed21453d0fd6eb0db1b00051b50da6dc07300219f5cc08b97e0207d10155210e62bf00c5631a85930f77410fb7111ce50d0477bd09f5d016646d1b21b70111b302498203f57b05651d0a55d90d350f0725b90416cf0705850307d50653b711573302f7cd11398b02b7bf0ec96b12552e01405800405d006c1b00b1bb008bc500d2bc0011b907a0007df52c52420910705e05a00a0358d30683be1265760270b50615631a805800405b0023bb1613b91ac3b51a77391d27240a67220c472015771122d5d016698203f7d506552514f5e41df5cc08b5d90d35110d950f0725b904199620997e02098b02b7c11117bf0ec96b12510601a1050b27e91bd7d101553923c5210371b70dd1b51026e723b6cf0166bc07752d02e3b711605d006c1b00bbc500d2bc0016db0841b907a00902c10b01f00020d1b105e00300205b2661da77a01e0ae0190b11059262ca41605126526226126025d24c2691d80b506156329f8bf1c33be02d46d3c22bf0a73bd0455741d152e1905cc08b5d90d351f0e05171315c11245cb15051323a5bb05e8df0225b904197e02098b02b7cf1fa7c70be97308297d1af7c314296d07558315d96b12510601a1050b27d101550d0475210371b70dd52d02e7bd2d56dc0ba6cf0166bc0773c1018c1b00b3690091bb008bc500d2bc0016db0841b907a10b01f0007387257237217103ba3b83b63b41b105b0030020051b51541b107f6de16753017c8e212b73513f1bb008bc504300200700704858607420c003211119213000c1b00220b04e20703a7240bc57600a8d30683be0d600502120901705f01320f04c73108805a00f5830015210237e004a7d00b210401a1070121b70111b30246cf03d2be2431b907a00902c2b924d2b524b10b01f0002bc0012c936200e88c09835f0a96df07f1b02d93650b03610c636706987d0eb88906f53017c8e212b73513f20c00320b04e20703a3690097240bc211119bc504352d0368d306858607457600a05f01320f04c3be0d67e004a7d00b22130008df02273108810401ac1b00220901705a00f5830015210231070122be24300902c2b924d2b524b10b01f0002bc00502115c8ee15353d1d05920978992b97ec19a36200e35f0a96eb0db1b02d93650b03610c636706987d0eb88906f004007003017369009bc504352d0363be0d68df02200704810401a05a00f5830015210231070122be2437410fb00902c2b924d2b524b10b01f0002bc2090172c61b40051b10db6ea0fd53c15c1bb0088ee153bc50435920973be0d6,
0x198b02b97b06e97308297d1af96d07596b12510601a1050b250d0477d101552d02e7bd2d552100c00200721300005d006c1b00b007010bc500d2bc0016db08400902c10b01f0001b50ae00401215b3bf0d58c208a3b60553b51ab5112bf76b1eb20600320d1dd05f04920b0f62110ef20f0f556b17956517857313458306b5630e358403b4160409362d441308041117d40b17e5da13278905c40d25340f2544152579350319250dc57602691d17792710591713b9150c398c1812661840b00195cc08b5d90d35c91465c11245cb1505bd05f5bb05e5b90417df0140b500a97e02098b02b97b06e97308297d1af96f06d96d07596b12552f07010601a6ce0241050b250d0471b20057d101552d02e7bd2d51b100252100c00200721300005d006c1b00b1bb008007010bc500d2bc0016db0841b907a00902c10b01f0003642081b61b40ae00400f2320ae18426705c78818e7812bb5d21b126400f9841bb25d0127d72cb5d016698203f5272317d506552514f6d52305110d950f0721b20051b501b1b72637c11117bf0ec36426452f0706ce03736706087c1180b500a10601a10500c50d04752d02e7bd2d51b10020020071bb008007010bc500d2bc0016db0841b907a00902c10b01f00052100400c0f277f1be0ae0190b112c5cb1500b500a97d1af50d04710601a7bd2d510500c77812d2bc00110b01f0005d125d0030120bf05a0d17140a020800320b23f20715b20f1b03bf1e453d0fd20d1dd05f04958403b56517857313456723d5630e341604040b17e41308041117d9271059191c891713b9150c39350319250dc0b00190af2327813c96eb22e2110ef58315d9362d478905c40d25340f25441525726600f5d21b19841bb7d72cb5da13252723198c1816d52305d90d35c91465cb1505bd05f5110d95bb05e5b90417df0141b20051b72630b500a98b02b97b06e97d1af96f06d7c111196d07596b12552f0701b501b36706050d04710601a6ce03787c11852d02e7bd2d51b100210500c21300005d006c1b00b1bb008bc500d2bc0016db0841b907a10b01f00052136526425c00300f0637890a42632612691d85c91460ae1840b500a97b06e50d04710601a7bd2d510500c2bc00110b01f0005db26626425c00300f0706ce03752e01452001552d02e7de0e47d00b22bc0016db08400010500300c1412650a22670792610a825d08f52d0347dd0b376e0502690677860385d90d35c112498b02b97308258315d2bc00100050c1070b500a1412670792610a825d08f2650a278603876e0500b400a5e41df2691a999620952e1905dc1b57e91bd51713151323a98e1652bf06420d0893bb2173b711753923c7c70be7c31427e10c253116720b05920902f73203973004c20e0026e723b6dc0ba5d016698203f7d506552514f1b51026bc0775d90d351f0e05c11245110d950f0722110ef98b02b7cf1fa9730827c11117bf0ec58315d10601a1050b27d10155210371b701152d02e6df07f6cf016c1b00b3690091bb008bc500d2bc0016db0841b907a00902c10b01f0001b10030020116cf0701b61da52e0147de18198d13226705b5db24177a01e0ae0190b10c39140e341605146d2ab58503205e00405b0880590257251a426126025d24c5620f55760272652625cc08b5d90d352d0345c11245bb05e5b904197e02098b02b7dd0b397308296d07558315d96b12510601a1050b273203973004c7d101505d006c1b00bbc500d2bc00110b01f0005e55dd5d15202be26820f0b400a05b2661da77a01e0ae0190b117791c17941605126526226126025d24c2691d80b501246d3c82bf01d57a15f56a16c05a00405900f7280717180ff20a00c5ce1839800937d329b5232995e81e187f29899a0cd20d00220900a36600e36315a3612973651687ed21405f01388a2107c51ef87b29d53d0fd6eb0db73103e5d016698203f7d506552e19052514f5e41df5cc08b5d90d351f0e05171315c112451323a5110d95bb05e50f07299620997e02098b02b7cf1fa7c70be9730827c31427c111196d0757bf0ec58315d10601a1050b27e91bd7d101553923c5210371b70dd1b510235f0a96e723b6dc0ba6cf0166cc1c16bc07752d02e21300005d006c1b00b3690091bb008bc500d2bc,
0x11517860385d90d398b1f67dc03452c0706ce0111b600c1b10075da13252e0145d01665ce1835cc08b52001598c0ed7de0e49821d798020297e0767d00b210401a107005c1b00bbc500d2bc00110b01f0000b500f00320b0592072c420f04c73203072310473113d8d010305800405b0228de0363be00f20d1dd5731345752ca58306b9250dc92710593503158403b9362d47890a425d12d77912c0b00190af0c72652622691d826326120900a5d90d35cb1505c914698b1f697d18097b1f97dc0347ce0e07cc0a552c07051e10151c1216ce0116cc16d6ca0ac1b600c1b10075da13252e0145cc08b98c0ed7de0e497e07610401a10700500400221300005d006c1b00bbc500d2bc00110b01f0004172662100b405e00319920f1b020b23e1b600c1b1007c1b00bbc500d2bc0010003be21020c05e00f09988c0983640076df07f5300c27e004a10401a1070050040022bc00110b01f0001b10071de1b50085340df5300c252e0145240657e42067e004a7de0e47d411210401a107005bc500d2bc0011b907a00902c10b01f0001b61b000c03005800458424105b0220ae0195830af0b515126918a0b124926600a8de0363be2a373302f5d90d398b1f67dc0347cc0a552c07051c1216ce0116ca0ac5da13252e0145d01665ce1835cc08b52001598c0ed7de0e49821d798020297e0767d00b210401a10700500400205d006c1b00bbc500d2bc00110b01f0004172102091b705e00a14c57b05658503005800405b1823b71150b00190af0c72652622632615c91460b515173302f97b1f926918a5da1325d01665ce1835cc08b52001598c0ed9821d798020297e0767d00b210401a10700505d006c1b00bbc500d2bc00110b01f0007cd5d84173bf26620905e00a12250f08186b0fe36600e3631593610aa35f10736509988c0986df1541b70ac6cb3ca6bd1025340df5300c252e0145240655200157e42067e004a7de0e47d41127d00b210401a107005004002369009bc500d2bc00100902c10b01f0001b51b000823536000e3670608801c487c0b43632c935f0a96d312e6cf01688c0986df07f5300c25240655200157e004a7d41127d00b210401a107005004002369009bc500d2bc00100902c10b01f0003641b100724651920e1b11c151d0a57cd1137c91b96cd10151f0e07cf1fa0040021bb008bc500d2bc0011b907a0001070051da1b70116cf07052e0147de18198d1325db1db26705b26104b25d0622652622691d80b500a77a01e50d0475d90d398b02b5c914697b06e5cc08b97e02052d02e7bd2d510601a1050b27d101552100c0ae002002007007010bc500d2bc0016db08400902c10b01f0000040020bf05a0d17140a056723d5630e320800f58403b9362d478905c9191c89150c336509988c2915da13298c1817df01452f0706ce02441604040d25340f25441525740b17e5bd05f5b90415301aa1b200541117d4130802661849271055cb15097d1af96f06d96b1251b10021b50121b70139250dc9350310b00195d90d351920e5c91460b500a98b02b7c91b997b06e10601a1050b250d0477d101552d02e7bd2d552100c00200705d006c1b00b1bb008007010bc500d2bc0016db0841b907a00902c10b01f0000ae0040020d23b708a8c30d53be19920b0f656b17956517891d17791713b5c11245bb05e20d1dd05f04920f0f52110ef57602697308296d0755111e85630e357313458306b58403b4160409362d441308041117d40b17e78905c40d25340f2544152579350319250dc9271059150c32661840b00195cc08b5d90d35c91465cb1505b90415da1320b500a97e02098b02b97b06e97d1af96b12598c18110601a7df0141050b252f07050d0477d101552d02e7bd2d552100c0020076ce0116bf0ee21300005d006c1b00b007010bc500d2bc0016db08400902c10b01f0001b70ae00401308a3b60d28c30d53be1b858403b9362d45da13298c18178905c7df01452f0736dd0da5111e86bf1e905f04920b0f62110ef56b17956517857313458306b5630e341604041308041117d40b17e40d25340f2544152579350319250dc57602691d17792710591713b9150c32661840b00195cc08b5d90d35c91465c11245cb1505bb05e5b90410b500a97e020,
0x103273212805e11921000058400252e0147de0e410401a107005c1b00bbc500d2bc00110b01f0000000a47882d425d12d93703b77912c2672494160510b001946d2cf0af2412652622691d82632610b500f5d90d35cb1505c914698b1f697d18097b1f97dc0342bf0ca7ce0e07cc0a552c07051e10151c1216ce0116cc16d6ca0ac1b600c1b10075da13252e0145cc08b52001598c0ed7de0e497e0767d00b210401a107005004002c1b00bbc500d2bc00110b01f0005840021e33bb07e3b708a8de0368d20338c30d53be00420f03973303205e00351117b86d17a36600e52c0703630ab35f0906ce0116bf0ee36125f36525e1b50081b600c1b10075340df52e0145200157e42067de0e47d00b210401a107005004002213000c1b00b369009bc500d2bc0011b907a00902c10b01f0005852100002ce3ba0cf20c19920b23e05e00336600e3630ab35f09036125f36525e1b50081b600c1b10075340df7e420610401a107005004002369009bc500d2bc0011b907a00902c10b01f0003be21020e0040a47882d425d12d93703b77912c2672494160510b001946d2cf0af2415850032652622691d82632610b500f5d90d35cb1505c914698b1f697d18097b1f97dc0342bf0ca7ce0e07cc0a552c07051e10151c1216ce0116cc16d6ca0ac1b600c1b10075da13252e0145cc08b52001598c0ed7de0e497e0767d00b210401a107005004002c1b00bbc500d2bc00110b01f00021005e0030e705b1083bd3cc3b71165760103bb2ce20c19920f1b020b23e3bf00336600e3630ab35f09036125f36525e1b50081b600c1b10075340df7e420610401a10700500400205d006c1b00b369009bc500d2bc0011b907a00902c10b01f00058521005e00302572504e05800420a00a20f1a205b02220d0123bd03c5830035760108de0368d203352c0706ce0111b600c1b100752e0145200157de0e47d00b210401a10700505d006c1b00bbc500d2bc00110b01f0005853bf21005e0030032670af41605146d0d82691d80b500f5d90d398b1f67dc0342bf0ca52c0706ce0111b600c1b100752e0145200157de0e47d00b210401a107005c1b00bbc500d2bc00110b01f00058321005e0030034160512670af46d0d858202205a0e75760102691d80b500f5d90d398b1f67dc0342bf0ca52c0706ce0111b600c1b100752e0145200157de0e47d00b210401a10700505d006c1b00bbc500d2bc00110b01f0008df58521020d05e0121dc2080555673cb5652cd57a1b23b507b05800405b0225830d846c05141700a8c12cc3b708a5760108de0368d20338c30d52691d80b500f51117b50f08198b1f686d17a86b0fe7dc0342bf0ca36600e52c0703630ab35f0906ce0116bf0ee6bd0dd36125f36525e1b50081b600c1b10075340df52e0145200157e42067de0e49821d77d00b210401a10700500400205d006c1b00b369009bc500d2bc0011b907a00902c10b01f0003bf21020e20c20a05e00a00a2080555652cd05800405b0223b507b3b708a5830af5760108de0368d20338c30d58c12cc2660030b500f5d90d351117b50f08198b1f686d17a86b0fe7dc03436600e52c0703630ab35f0906ce0116bf0ee6bd0dd36125f36525e1b50081b600c1b10075340df52e0145200157e42067de0e47d00b210401a10700500400205d006c1b00b369009bc500d2bc0011b907a00902c10b01f0004173bf21020e20c20a05e00a04d92905d0ae0190b124926600341605146d2c32691d80b500f7dc0342bf0ca52c0706ce0111b600c1b100752e0145cc08b5200157de0e497e0767d00b210401a107005c1b00bbc500d2bc00110b01f00057621005e0100675830fc268]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4294900736 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4294900736) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4294900736 12 c_Sw_m5s4_4294900736 (by decide +kernel)

theorem lb_m5s4_4294900736 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4294900736 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4294900736 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4294900736

def f_2 (x : Fin 5 → Bool) : Bool := (4278123520 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 5 ≤ t := lb_m5s4_4278123520

def f_3 (x : Fin 5 → Bool) : Bool := (4294900736 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 5 ≤ t := lb_m5s4_4294900736

def f_1 (x : Fin 6 → Bool) : Bool := (18446462585846890496 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ false x)) t' → 5 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ true x)) t' → 5 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_2 sub_3

def f_0 (x : Fin 7 → Bool) : Bool := (340282366366341325586823082071805657088 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ true x)) t' → 7 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true ⟨(fun k : Fin 6 => (49 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 7 sub_1

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [11, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98564__k8

theorem PEqualNP.Outside.V_meta_98564__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325586823082071805657088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366366341325586823082071805657088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98564__k8.upper, PEqualNP.Outside.V_meta_98564__k8.lower_0⟩
