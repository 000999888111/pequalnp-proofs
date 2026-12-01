import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101419__k9.Aux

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

def f_m5s4_3936403456 (x : Fin 5 → Bool) : Bool := (3936403456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_3936403456 : List ℕ := [0x100000000000000000000000000000000000000000000000000000fd00091400000000000000000000000020d000538000000000000034b0000009a22b51400000000000000000000004d4001f20ee001d5b54000000000000003a80028b01e000568000000000034c00000000000000000000000000000000000000000063000b240000000000000000000000000aa0001300000000000000000000000000fa000e640000000000000000000000b688c3dc2c40000000000000000000000988fe510000000000000000000000000000236000fcc00000000000000000000000006400032c0000000000000000000001b702d4de0cc00000000000000000000009805350e0000000000000000000000001b6ab06e46680000000000000000000000978af50c2280000000000000000000000970d350a6600000000000000000000000b70f23e24f0000390740ec1e038000420a08bf16c43c6c87c1201ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fd000000000000000000000000000000000000000003690d80000004a3440000000035600163a305a40000038d0000000000000000000000000000000000000000000000000000000000000001780d69ac19000062d98000000000d8e81940004680000000000000000000bd00000000000000000000fbc0022f00000000000000000002c30007f0000000000000000000000000000000000000000000000034700000000000000d10003ce0003ac1a8414d49a5340d10000000000000000000000000000000000006b00000023292c00000000000000000000005a0000a86a000000000b740000038000182000000000003a61dc0015400000000000000000b99a00000000000000000000000239000000000000000000000000000202800000bc454800000000000b72d852c8206a00065c00000000b619f80000050000000000000000000000000000073c0000000000038894000000000c00000000000015d67c000001172b81e0000000006e0b3a5f4bc9752e0e70007d80018c44662cd324f0000000000000000000000000000000000000000000000000000410492000000000010740040757e0000000000000000000000000000000000000000000035c808000000000022828a000af0000000000000000000000000000000000005fc00174000000c1c0021d220878a9306000000001b00001e40000000000000000000000000000000000023d000000678000008800000043e000002ae0000000015b00000000000000000000000000009e9e2000e680019c564000580d000000000000000000000000000000000035e3f0000000000000000034e001172150000000000047800067000000000000002360000008d000000000001f600000000000000000000000006f0000000000000000042c47000000000000000002b9e608f000000003f27e236df800000000000000000001cb2ad000001fcafa822b901a303000001fe4007feff9fe902000001fd9e42e878c799e10007dcb59381da4dc0000000000000000000000000000000000000000000000000000000000000000000000076a0013e800000000000f557c0000000000000000000000000000000000000000000000000000000904f81b611277c001cd00015d2023f0000017caf800000000000000001700000000000000000085c000000000000000000000000000000d28002660000000006000000000000000000000005b489000000000000498005e42580000072a0016f0000000014236b6ce218000004b600000000000000000000008ec00000000540bc80000104c8b05834075000000000594000000000000000000066c00000590b9c419d7000d58003a3744398003b62d44ac4d8ec4aa1702401f01805c0e0060140201f802,
0x100000000000000000000000007e14ba8f0000000000063e00000000000f400000000000000000000000000000003e000398000000000000000000000000029d3727000000000000000000000000005f94928c00000000000000c7400000000f3dba2a100000000000000000000000003d14b17c000000000000000018d8000003214aa8e0000000000000000000319000b594a28d00000000000000000000000000004280000017c398720e21c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017d800000000000000000000000000000000000000000000000000004000037800000148420000000000000000022a78400000000000000000000000000000000000000000000000000000000000000000000016000376001588000000000011e0009200000000000000000000000002f600000000000000000001b1000000003c700000000000000ea4004040007ec00000000000003e9000000003c6000000000000000008900000000000000000000002b50ac001260ff000000000000000000000000000000000000000002d700105c0000044f054000000000000000000000000000000000002dc0009340000044c00000000000e940000000000000000000000003f60000000000054e000000000006b80000000000000000000000001b500106c00000000a98000000001f400000000000000000000000022500106800000000000000000000000000000000000000000000000e000105800000000000000000000000000000000000000000000002ed000bb80033d678ced9d339000d64002734e476938b580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127000000aa800000000b1978383000001e4800000000000000000000000000000000000000001e40000000008f800402000000000002e400185000b8d7600000000000000000000000000010300038200000000000000b080020f000000003a8000000003eb0000000000000000000000000000000000000004ab810000017580000000000000000000000000008f8000006fe000000000000000000000000000000000c04000006fc00000000000928000006fa000000000000000037b710de9bc800000000000000000000000000090800000000e00000000002e000000000839750000008d5f68000005240000000000000000000001c380000091e0580000000000000001064000000000000000000100e00a794f09dd3b000000cbd9732d658cac000000000000000000000000000000000000000000000000000000000000000000001ea500000000000000000039372400000000000000000000000000000000000000000000000000000000010e000000000000290006cc0000000000000000000000002460000017080000054c00000000af400000000000000000000000000068c000002ba000001a2800000000000000000000000075c00000000000000000000000000000000000000000000d0d32800000000000000000000000000000000000000000000000009fc00000000d08003b0000990003410007480000000098c000003a20000000081c00000000000001d0000000000002604b49652c0000004c8001680507b0f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000001be000000003536a2d3c00000000000000005800020e000000d4000000000000000000007a000000000001a6800000db00037304000008800000001a7000000000000670000000000000000000000000000000000000000000000000000000000000002ff00000000000000000000000004cc00289026000070006a400000000000001310666de11800000,
0x1000000000000000017a8000000000000000069518bee00000000000000000fc97f58800000000000000002ce000000000000000000000000099c001110007ad4f000372fdc608000a2060000000000000000000000000000000000003c41ba47400000000000000000000840000000000000000000f0c000e100000000412000000002a574e0009d000000000001fa5ca00000338000000000007ea0011c0000000020300000050c6b305000000000a8000000c782b23800136a9d000000003ba5488cc0033700000000000000e7c00000000000000000005805123700049d4e157000000000620000019b000354000001ba36e0019a8840d0000000003ea2ec668000000000000000000000000000000000000000000000000000000000000c540000037e0000000033e0000000000000000000000000000000000000000000000000000000e30000000006082c800452001778002b282de5a440000000000000000000000000ba580000000f28000000000003f800000eec000000002903f0005c4000001a912261c0000000000000000000000000000000000000000000059aab0000000000000000160b9470c000000005a0000003ea2b400000000142000000000000000000000040204000000000af80014a1e8000000000000000000000000000000000003f41b881800000000000000000002ac00000000000000000000006c205000000000000000000014a30200000000000000000002acdf0000000000000000000037c000000000000000000000034983000000003cd000000c705528e00000000000001f60d22310500000000000000000000addc28000000005d00081503c22af3001024003fa0000000010383000000000110000bbc02000000001760c2001bb8002522043a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e900000000368000e9000000000e6ca88000000000000000000000000000000000000000000000000000000000000000000000000004f975000b6c00000000e70861cf368000000240b4eb400000000bdc0000000000000000000000000000006c96f800000000000003820015e2b676600000000000000000000000000000000000000000000001a4800000000e9ad3000d20000005721d80000000000000000000000000000000000000035aeb0000000000000000000013400000000000000000000010c800000000ea800000000000da76400140b320000000000075400000000000000000000008e8000000000000000000000086a7e0000013614f0000000009275e00000331000000002d9468000000000000000000000086dd8800000725aa80081a000bd00000076198357000e840013b000000000001e200095000000000923f8000a4c370002f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e90000000000000000000000000000000000000000000000000000000000000dd8458006ea00000000000c78000000002b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a60248003e6000000006400018e000000659b8b700000000000000000000000000f440000000000000000000000000000008b00000000000000000000000000000003dc0000000000000000000000000000005994ca900000000032600000000000000a68cf0005220000000000000000000000a6c278003e8000003250000000031a00000000000000000000000000000000000068c000000000000000000000000000000414000000000000000000000000000000b34003970000000000000000000000000508f69ef,
0x1000000000000000000000000000000192000000000000000000000000000000000782efc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f476c000000000000000000000000000000000000000000000000000000000000000000000000000013d9dd0000000000000000000000000000000000000000000000000000000000000000000000000027c3bc0000000000000000000000000000006c800000000000d8800000000d8c00000000000000003b8000000000000000000000000000000000d6c00000000001ad000000001ae800000d700000025ad786013f1d290c000001de00000000000000000000000010b3b7000ee5dc000000000000003ca844000004c22f89312564eb45bc0000000000000000000000000034ca994b284a694928a50000f140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ae958e29c638e584910e82a84548a113214e2d09b8a712acc003c077ae45653bc720ef9c7b8e000000000000000000010e3fa7f8ffa004ea825012073107811114428c9d10420c6c0ab1afb6100000000000000000b49cb394590e40cc17a264b11bd2462604e8972c6c8591323178c9006800000ad00a843084c38718824a802c04800000c3c2d81600e0000031008006c1f000000c4402005006e74001200020000c80000000000000000000000000000000000000000090b1662e00000000000000b900000000000170000000000000000000002300000000000000194000000000000000000000000000000f740000000000000000000040000000000000005d00000000000000f680000000000000000308000000000000003a800000c480000009c00000000000000150000000000030d02400000000618000000000000000000000028c00000000000000d5000000000000000007c8000000000000008e000000000000001780000000185bd40000000000000000028000000000000000600000000000000011000000001850f60000000000000009c00000000c241280000000184014000000003180bc000003e10000000006f1940000000000000000000000000000000000000000000000000000000c4c000002e60000000000000000000000000003e03b200000000000000b880000000141800000f7c000000001b4648000000000019030c56000000000000000000000000000000000000000000001ef00000000063000000b14000000000f44f000398000003dc41465400000000000000007b60000000000000000000000001c222d00000000000000000be96f4420000000018e000001c47b2b3c00000138000000000000000019d1e0268000007b00000000006e21c000000000000000000000000000000000003d74086900000000000000000000ed08380000000000000000f5954a1a0000000013900000151a0331a0000000018a000001c3314b2c0000000000000000000001ea80000000000000000a889f106000000001d60000016a9891a800000000188000001c214c84800000000a0800000000abd5c00000000061800000394f3999000000000c2000000722184280000000004c000002d4140f4c00000096a80000006664d99a15516a0000000000000000000000000000000000000000000000000000000c500000000000000000000000002fc000000000000000000000000000000000000000000000006840036a0001480f000212000002cc464c080000000000000000000000000000000000000000000000000000001b2a9f0002c80012c0000b80e80000000000000088250001ce,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa1f3be67ca64c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f91f1be2322000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000576000a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_3936403456 : List ℕ := PEqualNP.Library.LRAT.unpack 11 c_Kw_m5s4_3936403456

def c_Sw_m5s4_3936403456 : List ℕ := [0x100512854b0be7a51350b00070af08376712326601626925241305e41107240f07140d07040b06f25f25426125526325625d25395325026525b5d50e95d71345d81335e31325f71315c81305c012f5bc12e5ba12d8a62517d90997db09b7dc0c67e70c57fb05d7cc0c47c40c37c00c27be0c13690031bb0040070020b512c10a01946e24f26b0150b3006c710e264c01863800f62f04d62c02962a01161f02e617021613026611024a26000cc7307000bc45b93672c112325e7660830ae0070b112b79026a0b3006c710e20005e25b92650b425b25d7660830ae0070b10c07822690b3006c710e20005d45b92630b425625c7660830ae0070b10c07822680b3006c710e20005d45b92610b425525b7660830ae0070b10c07822670b3006c710e20005d45b925f0b42543437852660b00070af0837670e60b3006c710e20005d65b925d0b425325641605b41525541905ac710e200041241040e40c40a2690b42520051b71691b512a1b309a1b10eb6ba12900400100312386925f1b91680091241bb00400700250c166000bc47673672c12671230070af1cd0b10c078f1cf7820ea5351ce5281d26e21cc6d72651b80051b72601b11245e026136526487b34235f2638733411b50bd3631d18713405d50e91b31257d90997e41cb3611d010a01986f2620b50e846e24f0b3006c710e263705c62a011a26000cc73070003672c12671ba0091241cf5351ce78e1cd6e21cc5e02611b80052c000b1b72601b50bd1b31251b11242bd0bf00800100312386925f36601e36530836325436125335f25251c33f51433e50e33d2bf1670051285a00848a625141605b3690031bb00400700254b0be51012750c1664150e7bc501426601626925041333c41133b40f33a40d33940b33877633776e3367683359143347a533326525e26325d26125c25f25b25d0e676a1267660830ae0070b13322b503b2b703a2b90392bb0382b30377e41cb7fb05d7bc02510a00910506e1071c39a906d98a16546e24f41905a26b0150b3006c710e264c01863705c62f04d60f0132c300a109008a26000cc73070009535f65d95c95c15bd5bb5b90b42503316ca25a1b60051b11241b31251b50bd0080010031231bb0040070021b91ca869259000bc451d50d36536236035e0043083306c21641b40051b11241b31250080010031231bb0040070021b91c91b70bc869258000bc451550d36336035e0042540821b20056bf1c81b11240080010031231bb0040070021b70981b51221b9163869257000bc451150d36135e00425332f0081626bc0e51b00051bb0041b91c71b71611b50971b3096000bc450f50d35f00425232e36601e36532d36332c36132b35f32a0008a636825105b41725640b12140d16040f1c64111c54131c441525541905ac710e20009152690b425025446d32946b32846932746725246525146325046124f2c0326c710e2471253cc730700046e24f00b2b503b2b703a2b90392bb0382b30377bc02510a0091071c398a32510503698732446825446b32346d3222bd00cbc40812bf0bbc1a0e22c132146f32046130846330946530a46730b62f04d62a01160f0134712532c300a109008a26000cc7307000c710e200b2b503b2b703a2b90392bb0382b30377bc02510a00910503c99531f1071c297a31e2bd00cbc40812bf0bbc1a0e22c125263800f61f02e60f0132c300a109008a26000cc7307000c7146730b00b2b503b2b703a2b90392bb0382b30377bc02510a00910506c99d31d1071c197231c2bd00cbc40812bf0bbc1a0e22c125164002261702160f0132c300a109008a26000cc7307000c7146530a00b2b503b2b703a2b90392bb0382b30377bc02510a00910503c99531b1070e496e31a2bd00cbc40812bf0bbc1a0e22c125063800f61302660f0132c300a109008a26000cc7307000c7146330900b2b503b2b703a2b90392bb0382b30377bc02510a0091050369873191070e396c3182bd00cbc40812bf0bbc1a0e22c124f62a01161102460f0132c300a109008a26000cc7307000c71461308317a23316a2531559a3145f0313a27120646312a2131105c3100b230f10830e52e1c000611fbc4081c1a0e2c7030da2930ca1f30ba1d30aa1b309a19308a17307000cc7307,
0x141305e41107240f07140d07040b06f95325026525b25d25326125526325625f2540b512c5bc12e5b816d5d81335c81305c012f5ba12d5e31325f71315d71345d50e92c030805e03e05b1760591757111dc5361745111c821301a05d03d6e50886be0822bd0bf7d90997db09b7dc0c67e70c57fb05d7cc0c47c40c37c00c27be0c17bc02526b0150b3006c710e264c01863800f62f04d62c02962a01161f02e61702161302661102460f013a26000cc7307000c1abc48be5805632102061b310b0091dd01b20f1e320d17320b1e22090f20007112122102061dc0473bd2783bb2773b92763b72750008bf3c03be3b41db1dd1b40051b71dc1b31db1b91da1bb004000bc43be2102071b01da0051b11661b51dd1b71dc1b31db1b91da1bb004bc501426601626925241305e41107240f07140d07040b06f26125526325625f25425d25395325026525b5d50e95d71345d81335e31325f71315c81305c012f5bc12e5ba12d5b816d7d90997db09b7dc0c67e70c57fb05d7cc0c47c40c37c00c27be0c17bc0250b512c10a0192c03082bd2665620875810a005e36072e1e17111e020601b20b35f20935e21301a21127420f1df20d27346e24f26b015c710e264c01863800f62f04d62c02962a01161f02e61702161302661102460f013a26000cc7307000c1a3be3b526635d2be00b2b503b2b703a2b90392bb0382b30377bc02510a30860f0132c300aa26000cc73070005805632c02bc05f30800910709f1050ef7bc0f17db0762be00b2bb25f2b925e2b725d2b52592b325762c02960f0132c300a109008a26000cc73070005805632c02bc10a30800910509d10709f7e700d7bc13b10b0bf53709e50c0f000816235e01e36335c36135b36735a3653596e41de6bb0eb1b00051b51dd1b71dc1b31db1b91da3690031bb004bc500c63800f60f013109008a26000cc73070003be3b52bd2102072663583be0473b53573bd2723bb2713b91d93b72700008fc54b3c02613566bd355008168366124000bc450e1b92601d66be35400800100513a0030756d705f6bc0e500052951050e1b10061d63537da0ef1040091071727f435264712062c029109008a26000cc73070002bb10a25f3517e609d1040091071727f435064712063800f109008a26000cc73070002b910a25e34f7f21d81040091071727f434e647120644171109008a26000cc73070002b710a25d34d7ee0c81040091071707f034c64316f640022109008a26000cc73070002b510a25934b7d808610400910716e7de34a63107462a011109008a26000cc73070002b310a2570070af1260b113576b1277a40be5111d754a0730020010050838692583612576d834935f16200925c26601626925241305e41107240f07140d07040b06f25d25395325025f25426125526325626525b3671235d50e95d71345d81335e31325f71315c81305c012f5bc12e5ba12d5b816d8a62517d90997db09b7dc0c67e70c57fb05d7cc0c47c40c37c00c27be0c17bc0256f81366bf1d66bb0eb3690030070020b512c10a01946e24f26b0150b3006c710e264c01863800f62f04d62c02962a01161f02e61702161302661102460f013a26000cc7307000bc42c11b11660837671660ae0070b11357a40be50d12954a1280b3006c710e20008a78686ba5f65b92670b400508325936401e36325800086936836636035e2580010051290031d750c16651012776608376a1260ae0070b125d8692576bf1d61b00051bb0040070021b91631b70981b51221b309c0b3006c710e2000bc46d96ba5d65d45bd5b936135e2670b400825734800200100534752b3468863458843447852665290ea7830c00006d95d65d43612670b100800625d26f56c26e46c0ee2be00b97526d2c116c5c326c5cb1392b503b2b703a2b90392bb0382b30370ae0072bd0bf7ce1387c61d57bc0250b10c010a0097820ea7790ed77116b1050361070e35281d251f1d451726b98704e96c0c76d705f6cc0856c41d346e24f0b3006c710e262a01162104661902f61102460f0132c300a109008a26000cc73070005d45bb2671b10b400925c01e3611633690033651ca35f1c73631c9000bc43661b91240051b716a1b51371b30ec1b11366f90731b9168002001009124,
0x110b12301626914026303125f03026504026113f25d0772670e87a429f79029e78229d76f29c76929b0b40e95ca1ec97c1ee51f1d45741ed5361747ce1386cc2835d529a5d72995d82985e32975c82965bc2955ba2945b82935f72925c02919871f398929098a28f9951f297a28e96e17b96c28d96a28c9a917a97228b57f28a5811f158228958d2885a116757228756a2865662855642845621f046c0ee2be00b2b503b2b703a2b90392bb0382b30377d90997db09b7dc0c67e70c57fb05d7cc0c47c40c37c00c27be0c17bc0252c10836e51ef2bd0bf46e24f26b015c710e264c01863800f62f04d62c02962a01162104661f02e61702161302661102460f0132c300aa26000cc73070001b710b0090e912b0b00070af1397901777790ed26601626925241305e41107240f07140d07040b06f25d25326525b26325625f25426125595325026b0150b3006c710e20005f65e25d95d65d45cb5c95c15bd5bb5b953751e0b40e90070b112b0af1397901777790ed53617451f1d40080cb36401e35f1613630bc3610986e51ef6cc2831b60051b91241b50831b11661b31263671233690031bb004bc501426601626925241305e41107240f07140d07040b06f9532505d81335ca16c5c81305c236d5c012f5be36c5bc12e5ba12d25f25426325626125526525b25d2535b816d0b512c5eb36b5e31325f71315d71345d50e97d90997db09b7dc0c67e70c57ef2827fb05d7ce1387cc0c47c61d57c40c37c22817c00c27be0c17bc02526b0150b3006c710e264c01864002263800f62f04d62c02962a01162104661f02e61902f6170216150f561302661102460f013a26000cc73070002c110b0831ee5741ed46c0ee2be00b2c116c97d1ec5cb1390ae0070b11357790ed51f2807a40be2bd1eb54a0730020010050836cd36a2b503b2b703a2b90392bb0382b30377fb05d7ce1387bc02510a0098a625110506c1070e486925836900300700299d08a96e0f336112235f0970091276f81376bb12a46e24f0b3006c710e264c01864002262104661302660f0132c300a109008a26000cc7307000bc45f65ea5c35bd5b93662671b50b40833690b00070af26c79836877116b51726b53e3676ed0f46c40570b3006c710e20005ea5c32671b50b400912712776a1265111c80ae0070b112b7901775361740082696e50886be0820b3006c710e2000bc45f65e25d65d45bf5bd5b93662671b30b41261ee5741ed46c0ee2be00b2c116c97d1ec5cb1397790ed51f2806cd3660ae0070b11357a40be2bd1eb2b503b2b703a2b90392bb0382b303754a0737fb05d7ce1387bc02500200110a0090050838a62511050361070e486925836900300700298704e96e0f335f0966f80ec6bb09a36109c46e24f0b3006c710e264c01862a01162104661302660f0132c300a109008a26000cc7307000bc45f65d65d45bd5b93662671b30b400826900b2bd00c2bb25f2b925e2b725d2b52592b32572c1019bc40812bf0bb46e24f2c300acc7307000c1b10a26826a26401625d36526326926126825f2677913642670ea7831ea26913e26b015c710e20005e35d75d55290b505f26727e36201e36527f87527d3671e989d1e86ee27c0020010051795411e75190ca51108936900300700236109c35f0966c61786be0827f11707c913d7c11e664316f61b04f613026a26000cc7307000bc452b2bd1b310700827c01e3671e936527f36327e89d1e887527d0020010051795411e75190ca5110897f11707c913d7c11e610600936900300700236109c35f0966ee27c6c61786be0821050ef64316f62c02961b04f613026109008a26000cc7307000bc47da2bd1b310a0083090091050c910709f7fb1e57bc13b54b06050c0f06f80ec6bb09a64c01860f013109008a26000cc73070002bd1b310a0091dd0091050c910709f7fb1e57bc13b2bc3082c101910b1dd54b06050c0f000809c36001e3673633633623653615810a03b61e405e03e05b1768bf1db35f0966f80ec6bb09a1b20050591753c103f05d03d3690031bb0041b527b1b727a1b92793b526672e13c7110f246e24f64c01860f013109008a26000cc7307000c1abc45633be2102092061b01db0070af1260b112b76b127790177266016269252,
0x17e701258d0a38e92003ba03b10b02563800f61f02e109008a26000cc73070003be2bf21005e05903a3863b60473bd20e8e13858c53843b920d8c914658520c56d02c5692af7df16e7c71887c32ae1060091050867d900e57f0797322ad72d0cf71a08e7162ac20603b3b52663c103fc1b26810b02563107462a01161902f6150f5109008a26000cc73070003be3ba2bf21005e05903b01b2092ab20f18720d14520b20b3b60473bd05d3b903b3b52663c103f21301ac1b26810b0250003be3ba2bf21020605e05903b3837e00fc5862aa7340ce20801b20d14474120a8ee3828e238120b07873918659306658b0657ed1857e52091060091050867d900e57f0a48db38020f2088e618421301ac1b26810b02563f06463705c63318362a011109008a26000cc73070003bd2bf21020605e05905d37f8cb18256f0637c913d1060091050c871c08d7ef01f20801b59518120b20720f20620d1438f12a921301ac1b26810b02564002261b04f109008a26000cc73070003b92bf21020605e05903b37e8d72057280fb20a01b2090cd7252048d237d20708c7231808d037c20d0fa72137b57b0625770f957508b7d52037d12a87cf20210600910509d7e701258d0a320f2018e92003ba0473bd37a3b93793b73783b52663c103f21301ac1b26810b02563800f6270a26230f8621046109008a26000cc73070008cf5723be2bf21005903a0473b71ff3b91fe3bb1fd3bd1fc2103773b52663c103fc1b26810b025000bc446a4143be2bc26603925240b12140d1602680162632a74112a640f2a526113f2651fb4131fa25f17f25d0777792a49251f992114276f2a378917e9371f876b0a17690615cb1415c91f75c50f75c117d5db0f65bd0f35bb0c797d2a297b1c29772a19731c198d17c96f0e496d0e346e24f26b015c710e263107462104661f02e61b04f617021613026611024a26000cc73070002661070b40b10380051b91f61b716a1b51371b11366f906054a1e51b31dd1bb004bc500c10b0250007fb2bd0090370bbc1a1232be00b2b503b2b703a2b90392bb0382b303754a3767bc0252c10832bd00c00611fbc405d60f0132c300aa26000cc730700010b0251251b20051b125c1b51271b90c00b50e82661265d72995d82985eb3755c82965ba2945b82935c226d5c02915d529a98929098a28f5e329799d3745f729297a28e5be3735bc29596c28d96a28c97426f97228b9871f357f28a5811f15822899951f258d2885953729a917a5a116757228756c26e56a2869702a056837196e17b5662855642845621f046c0ee2be00b2bd0bf0080010030736f81240051287d90997db09b7dc0c67e70c57ef2827fb05d7cc0c47c61d57c40c37c22817c00c27be0c11b70e954b123c1b0812b503b2b703a2b90392bb0382b30378a62517bc0252c10833690031bb00400700246e24f64c01864002263800f62f04d62c02962a01161f02e61902f6170216150f561302661102460f0132c300aa26000cc7307000bc410b05d1cd5e037078f1cf0ae0070b10c099236f58a36e7e41cb5351ce7820ea5281d246c0ee2be00b2b503b2b703a2b90392bb0382b30372bd0bf7bc0252c108310a0091071c36e21cc6d726510503698704e98a1650b50e846e24f0b3006c710e263705c62f04d62a01160f0132c300a109008a26000cc73070005d95d42671b90090c029f7a514026801626303125f03079029e26504078229d26113f76f29c25d07776929b0b412626b015c710e20005f65e25d95d65d45c95c15bd5bb5b95a026612625325c01626525b26325625f25426125526925241305e41107240f07140d07040b06f95325026b015c710e20005f65e25d95d65d45c95c15bd5bb5b92660b412626286e1d03601253661260b50e8000bc45f65e25d65d45bf5bd5b92671b30091250051b91f61b51371b30ec1b11360006f81ba1b61240e900800100307300512854b1238a6251c1b0813690030070026f816a000bc41b710b0e91dc2111f52071e074f0cc71017505803e05f30805b1f45811f15a11675621f02be00b2bd1eb2b503b2b703a2b90392bb0382b30378fc2617db09b7fb05d7bc0252c10833c103f21301a05d03d64c01862c02960f0132c300aa26000cc7307000c1a54b,
0x1000cc73070005c426826625f20b1050b40e90070b10430af01778e1937830400b3006c710e20005e05d52650b40c62ab20801b20d14520b20b21301ac1b26810b0250003b721020e20605e0c50010030750052b55280ac0090376dc2166d705f52f14d0007fb7de7d92bd1b10060c43937322ad05a03e05f0a005907958007657e00e58520c72e1e172d0cf05d03dc1b26810b0250007de7db7d92bf2070c325240b12140d16040f1c64111c5c710e20004122690b40c239236201e36139100089b36836636435e0c10c020601b21119220919120b14c20f19020d14b25c0162652b226339026138f25f38e26710921301ac1b26810b02526b015c710e200041640b2680c000910718f10506e99a0ab9a906d5e81085f704a0b438d79738c7a407a10b02546e24fc710e264c01863f064109008a26000cc730700041640b26825d2070c001626910726107b25f08f25d07a2631032652157a504a7700a70b403b4130fe0b118e9302b491e07c4160bf5c30a69750d37c602c56c18d8c820d5f606d57e00e9a806e7d80861040091070a57c405256a0d15a01f42be00b8fc1d98c614805a05d05f0812bd00c2670142bb25f2b925e2b725d2b52592b32572c101910b02546e24f26b015c710e264c01862a01161902f6170212c300a109008a26000cc7307000bc53b90bf05b40b12140d16040f1c64111c54131c42680bf4152b341905ac710e2000bc54163b90bf01b20721420908d7270aa71d0685790a956f0637d31067c91059801049760f75ce0205c40d50b00070b504a0af01c7a408f79103077c0537720a825e0bf20b2075e20485f606d99403c9a806e1040091070a57c405256a0d105a05d2be00b20d1438c614805f08120f0832bd00c21104121301ac1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f0b3006c710e264c01863800f6250d461b04f6170212c300a109008a26000cc7307000bc54163b92680bf01626107b25d07a26514a2631037a504a7700a70b40bf5c30a65f606d9750d39a806e1040091070a57c602c7c405256c18d56a0d105a05d2be00b05f0812bd00c2670148c820d8c61482bb25f2b925e2b725d2b52592b32572c101910b02546e24f26b015c710e264c01861902f6170212c300a109008a26000cc7307000bc54163b926825e0bf0070af0170b10617830d076807725c01626309b5cb1415bb0c797d18c96d2137ce08b7be0d257414956410272208c71210120601b20910074238b8f12a95e20485d404e59401f99403c9860367ee0c81040092610991070a57c405256a0d120b20705a05d2be00b2650bb20d1438c614805f08120f0832bd00c4152b326701421104121301ac1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f26b0150b3006c710e264002263800f62a0116210466170216110242c300a109008a26000cc7307000bc54163b926825e0b40bf38a41205b40f38940d38841121240b2b241905ac710e20004164142650b40bb2a47782a70b00070af01c7910310b3006c710e20005e35ca2630b409b2a30b00070af01d5c117d5ea08a97321199c06c1040091070a579904976e13f10b02546e24f0b3006c710e2640022617021109008a26000cc73070007c52610b40992083bc04705f0813bf0423bb2013b92063b71873b51df3c103fc1b26810b025000bc520f08301b20f18b20b18a20d2b174f06772d0ff5a002757e00e7fa0c97d808610400920913c10709f72f0a07bc0f15803085620877111dc2072102be00b3b52662bd00c3bf04221104121301ac1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f64c01862a01160f0132c300a109008a26000cc7307000bc505f08100b2bf03a2bd00c3bf04221104105803e05d03dc1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f2c300acc7307000bc505e05a05d25240b12126801626104940f14740d20f26303125f0304112b026504025d0d04130fe79801d94605179001c93e02d7820179300505ea08a5e20485d404e99c06c99403c9860360ae00746e24f26b0150b3006c710e264002263800f62a011a26000cc73070004172661050b40b003b3878cf03a5730fd7cd18910600910509d,
0x173321e10717c3c103fc1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f64417164002263800f63107462c02962a0112c300a109008a26000cc730700098d52f20d13300b2bd0b02bf08b7cf18c97c1415ca3a67783a59263a451e0d957414900400105a12d00307559407f58c02b52803457e05558011194605193e02d7820179300509321105ea08a5e20485d404e5d619d99c06c99403c98603698819c6d705f6cc0852bb25f2b925e2b725d2b52592b32572c101910b02546e24f64002263800f62c02962a0116210462c300aa26000cc73070007234172672101b11050af0080061321f61b80051b716a1b51371b30ec1b11360006f81ba0ec01e3630bc3610981b60051b50f41b32bd6ec3a389b0c13651321b12166dd2b536715235f2bc88b2bb3690031bb0040040010071c0000bc453f52e50f1b80080020c13a21b40051b33a16bc3a086b39f1bb0041b70cb000bc450f3651b81b000800513203b0b106141614b76807725c01625f1312611322690c2c1b26810b02526b015c710e20005c25be5ba26626426220d1050b413103b4162ba0b102a2690c2770069c1b26810b0250005c226626120d1050b413239e76c39d0b00070af01c5e204899403c79103046e24f0b3006c710e263800fa26000cc73070005be26625f20d1050b41310070b117e0af0177881fb7830400b3006c710e20005da5d52650b41301611b60051b11621bb004000bc435f1b81b41b200812e03e05905805f07e7430d673a21d20a01b20912d20d12e20713020f12f21301a05d03dc1b26810b02500059558d58157f21005a12d1e172f0a005e03e05907972d0cf05d03dc1b26810b02500058157f20705a13003e05907905f07e73a21c72d19b05d03dc1b26810b02500058d57f20f05a12f2b172d0ff05e03e05907d73b10f05d03dc1b26810b02500058d57f20d05a12e03e05907d05f0ff73b15172c0af05d03dc1b26810b02500058d57f20905a12d0070af01c0b10a179103076a17f0b3006c710e20005e35bc25f0b412c0ea26601626910726510e2630d826107b25f08f25d07a7831ea7a504a5d404e5f606d9860369a806e46e24f26b015c710e264c01862a011a26000cc73070005a15291050b50ea0051b71611b91241bb004bc539c35e0c136521b89239b89a39a1b50f41b30883672b91b105f00909e6ec1506e410b8842b86d607500053f53752936800312b0010030750050916d705f6c41d30005295161b100800612812605a03e05f0ff72c0af05d03dc1b26810b02500057f52946d20905812639972d0ff05e10d3be0473b52743b71ff3b91fe3bb1fd3bd1fc3c103fc1b26810b02500057f52921112700100307500521a6d705f6c019a1b00051b71255213985131997c32b79702a01b51235190ca7c91059763977d121997e3965682b67163951b91241b31211bb00400700200903753e01051108953600dbc500c2bc00b2bf0ae7c11987e609d7fa0c97ee0c81040091070e496e17b56e0685760d75660447240cd71c08d7140332bb25f2b925e2b725d2b52592b32572c101910b02546e24f64c01864002263800f6230f861b04f6150f56130262c300a109008a26000cc730700052946d20905b1261ef6e410b0020010052186ce3940005375201b700800612516836601e3651ca3631c936116335f1c7369003000bc41b900812400100315000510c6ed0f46c614f00053f5181b500800612300100310b0051796e50886be0820005375101b30080061210c24131c4c710e20002690b40c227c1b200500914e1b926051703250f1971bb0041b50577c71887bf21761902f611024a26000cc7307000bc46c452b2bd1b61b01070ee03b0b102a41614c77019625c01625f0e92650c65c50f75c30a65e11959771059750d39931947c80637c602c7e406556e06856c05458a09005a03e05f0670590585d404e5a002759401f9860367fa0c97ee0c810400974e18a7430d673807871c10a71a0ad1070a505d03dc1b26810b02546e24f26b015c710e264c01864002263705c62a01161b04f61902f617021109008a26000cc73070007c52bf26826626226020b0b40e901c0ae0075e20480b10d599403c7910307720a846e24f0b3006c710e263800fa26,
0x12690c226711221301ac1b26810b02526b015c710e200041640d3bf2640b414305b4150e741315341111440f11340d11240b10941905ac710e20004162670b41391e67c00ae2be00b2bd0ee2bb25f2b925e2b725d2b52592b32572c101910b02546e24f6130262c300aa26000cc7307000bc456710712a1483b80473bb13820b0da8c70d17191173b70c53b52663c103fc1b26810b02500058d56a3be3bc21020e20605e05b12901e3650cb3630bc3610981b60051b51221b313936715235f2bc88b2bb52f14d1b10c43690031bb0040070021b9124000bc47fb7de7d950d2bd0080051221298692583611226bb12a36900336715235f097000bc488a50d1b500512225886812936900336715236109c35f0966bb09a000bc488a50d1b30080051393ba73b15120801b20d2218e920021301ac1b26810b02500058d3bb21020e20a20605e05b1383b95c117d9732117c405291c22446e24f617021a26000cc730700056b4172bf1050b113700910506e1070e39a906d96c0c75f704a5ba1567a407b76911626001625f3b825d3b72633b626521510b02546e24f26b015c710e264c018611024109008a26000cc730700041241040e40c40a2682660b51362723bc0473bb2713b91d93b72703b52663c103fc1b26810b0250008fc3be1350f06bb1691b6135000bc450c0090f03b51b80051b512a1b309a1b10eb1bb0046ba0f0000bc450c1b60091350051b71691b512a1b309a1b10eb6ba0f00080ee1b926050f19750d13b1bb0047bf2177bd09f61102460f013a26000cc7307000bc42bd1070ee1e989d1e86ee3b436601e35f12e1b30826bf2c75411e700200100504c1b50573650cb3630bc3610986d00926c51151b60ee52304b7d33b37f11703690030070021b912464316f6250d4a26000cc7307000bc42bd1070080ee26436401e3611d036715288b3b287b3b186f3b06dc2166cc0856c019a1b00051b51343633af35f2638733ae0020010050911b319f6c40ee52f14d7df16e5131997c32ae5252c851f0b05350455170323690031bb0040070021b91247d52037cf2027e52097c718863705c6310746270a262104661902f6150f5a26000cc7307000bc42bd1b61070080ee3ad36401e3670288913ac8813ab3690033611226e20566d2223000bc453452436235e1b50031343aa7da30952b0ee1b20051b11d31bb0041b91241b505710b025000bc46c42bd1b61070080ee2b80020010053a98852b96ca25a36601e35f12e1b50571b30823690030070021b91243650cb3630bc3610986c51156bf2c7000bc452951c50c1b700813317e0b00070af02d93f02b41605b4150e70b51087972c653d2c53be03a21121f5e20489942c47e70128ef20a58d07d05803e05b15505f0875930665730fd5630f12be00b5e90ab2bd14d7ed18599b18f7df16e7cd1897bd09f1060091050e87882c25db0f698d13373321e41315341111440f11340d11240b10974014473b10f7200fa71117305d03dc1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f41905a0b3006c710e263f06463800f63107461f02e60f0132c300a109008a26000cc730700052f26720d0e82c08e01345853a83bb22105a12d05f06759407f58c02b5a008458011157e05594605193e02d9372c395215493211093005041605b0ae0074150e70b117e0b50be5db0f621121f5ea08a5e20485d404e5f606d5d619d98d13374e22273321e41315341111440f11340d11240b1097882c299c06c99403c9860369a806e98819cc1b26810b02546e24f41905a0b3006c710e264c01864002263800f62c02962a011a26000cc730700052f26720d1050e800100307300508054b0be0090e88a62516f80ec3690031bb004007002bc50147a504a0005f72670b50be13241605b0070020ae0074150e741315341111440f11340d11240b109bc501441905a0b3006c710e20007232672101b11050b40b00081321433b80473bf2c13bd20e3b53a73b71453c103fc1b26810b0250008e052f3ba20d1340473bf2c13bd20e8e12c058520c3b52733bb22105f19e05a12d59401f57e00e5800765982bf58c0122be00b2bd14d7df2207e609d7f21d87da0ef7d80867ee0c821121f1040093b91433b71457462be,
0x102263800fa26000cc7307000bc53be26426225c2061050b41631a858b0658e61847e51943bc12999219556b0525e00437c509978e11926001625f16358c01205a05d2be00b2690c205f08120f0832bd00c2670142110417e609d2bb25f2b925e2b725d2b52592b32572c101910b02546e24f26b015c710e263800f63705c2c300aa26000cc7307000bc53be26426225c2061050b40b116301b20d1a620b10a2090337270aa71d0687150445790a956f0635670ae7d31067c91057c11989801049760f796e0f305a05d2be00b5ce0205c40d55bc0a105f08120f0832bd00c21104177c0537720a876a17f21301ac1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f6250d461b04f6130262c300aa26000cc7307000bc53be25f2061050b40b116310d3be15221001b20d1a620922d20b0ad7270aa71b0545790a956d02c7d31067c70d39801049740a61040095ce0205c202a1070380b00070af0177830d077c1a777019621301ac1b26810b02546e24f0b3006c710e26250d461902f109008a26000cc73070005d552f3b83b62bf26625d20e2060b405e05b16201d5ea08a0ae00799c06c0b102a79904977006946e24f0b3006c710e2640022a26000cc73070005c23be2662612071050b416101b20b10a20d1a620721471d0687270aa20903356f0635790a97150447c91057d31065670ae9760f79801047c11985c40d55ce02096e0f30b00075bc12c0af01c5e20482be00b99403c05a05d05f08120f0832bd00c21104179103077c0537720a821301ac1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f0b3006c710e263800f6250d461b04f6130262c300aa26000cc7307000bc55be25f1050b41603cd7831ea26801626510e2630d826107b25f08f25d07a7a504a2670be26b015c710e20005f75e35d75d557f0b51450070b118e0af15491e07c9530844162d02690c20b526756c3cc5c30a69750d37c60325161285e20485d404e00903746d17a5f606d2bf00e5280ac5d619d99403c9860367fa0c99a806e7d808698819c1040091070ee2bc3081b01db57f0ff71b3cb5a10675810a056208774e1a572e13c72c0af7110f220801b007002207210bc508105e03e0593ca05b3c920d14520b20b8ef3c88ea3c72111523b526620f18721301a05d03dc1b2682c101910b02546e24f0b3006c710e264c01863800f62c02962a01161902f109008a26000cc730700059358e3be3b70ff1ff3b60473b91fe3bb1fd3bd1fc3b52663c103fc1b26810b0250003be2111520dc5d11a277e1189831a32620e92610997d40627c405257a0db56a1177280fb7180da20a01b20d1447411585930667ed15799a0ab5e82cb2090ce7350b25870fc7e122c98e22b5dc1a49383c621110d05f2cf20f15a73115958322a7dd2ce98a1655d82cd9343c52070c37df22098c0f65da1f80b00070af0509442299361fa9310fe41205b40f14840d14341114d3be03946b3c440b0c05ea08a5d404e2690c299c06c7da0ef9860367d80862be00b2671392650bb21301ac1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f41905a0b3006c710e264002263f06463318363107462f04d62c02962a0116270a22c300aa26000cc7307000bc44164142bc1050b405b03901626106925d07777102a7690615c30a65bb0c79750d396d2137c602c7be0d256c05456410271a08e71210120601b20b0fb7290db57b0627d51a39821a25d03c32090cd7250d75770f97d121997e2cc5cc3c221110d05f22820f2277411585930667ed15799a0ab5e82cb9443c120d0fa7211555730fd7cd2ca97a1f726303125f0305c81f97900b10b00070af02d93f2b09242a65e20482690c299403c26711426521292c22692822521301ac1b26810b02546e24f26b0150b3006c710e263f06463800f6270a26230f861f02e61902f611024a26000cc73070004113bf2bf1050b405b14d3c020601b20b14c20d14b21119220919120f19025c0162633bf25f1a17981a00b00070af0512690c22612c926711394714721301ac1b26810b02526b0150b3006c710e20005eb41640f3bf2640b41483be20601b20b14c20d14b21119220919120f19025c01625f3bd2633bc2613bb,
0x1a26000cc730700097b10702e18961f02ea26000cc73070007cd1071702ca61f02ea26000cc730700097b7cd10516f3d461d3d3a26000cc73070009797cb10516e2a161b04fa26000cc730700097710704f13d61b04fa26000cc73070007c910713d10561b04fa26000cc73070009777c91051052d461902fa26000cc730700097510702f18861902fa26000cc73070007c710716d0d361902fa26000cc73070009757c71050d31c1617021a26000cc73070009731070210a5617021a26000cc73070007c51070a5211617021a26000cc73070009737c51050f52b76150f5a26000cc73070009717c31050e40e4613026a26000cc730700096f107026198613026a26000cc730700096f7c11050e30e3611024a26000cc730700096d107024217611024a26000cc73070007bf10716c213611024a26000cc730700096d7bf10516a2d360f013a26000cc730700096b10701309f60f013a26000cc73070007bd10709f3d260f013a26000cc730700096b7bd10516806d46e24f0009a95f606d3d146e24f0009a15ee16708a46e24f00099d5ea08a0ab46e24f00099a5e90ab04846e24f0009955e204819546e24f0009925e11663d046e24f0009905df16522b46e24f00098e5dd1630f646e24f00098c5db0f616546e24f00098a5d916219d46e24f0009895d614104e46e24f0009875d404e1a246e24f0009825d110410446e24f0009805cf0f72cc46e24f00097e5cd0f314146e24f00097c5cb0c71f746e24f00097a5c90a63cf46e24f0009785c705b0f746e24f0009765c505a0a646e24f0009745c304717d46e24f0009725c103e3ce46e24f0009705bf01b0f346e24f00096e5bd01a0c746e24f00096c5bb0192d546e24f00096a5b901605b41905ac710e200041641441241040e40c40a0150473c103fc1b26810b0250003be3bc3ba3b83b63b400b00b2bb25f2b925e2b725d2b52592b32572c101910b02546e24f2c300acc73070002be2bc00a01626b015c710e200026826626426226025e25c00901b21301ac1b26810b02500021020e20c20a20820600800910b025109008cc73070001061040070070b3006c710e20000b40b00ae00603e05d03dc1b26810b02500005e05a05803d0162691aa26514a26310326111625f15b25d0e67961087700a77681567661a95930665e90ab5c30a65bb0c75b92d57ed18599b18f9752d496d0e396b2d31060091050ea5a01f40b40bf2be00b5282d28fc13505a05d05f0812bd00c26701400611f2bb25f2b925e2b725d2b52592b32572c101910b02546e24f26b015c710e263f06461902f61102460f0132c300a109008a26000cc7307000bc53be2060bf16326516726316825d1625e20485d404e99403c98603610400910716652e1c03b90bf2be00b3b70c505a05d05f08120f0832bd00c26701421104100611f2bb25f2b925e2b725d2b52592b32572c101910b02546e24f63800f62a0112c300a109008a26000cc7307000bc53be2060b40bf01b20b0fb20922d20f2277290db7270aa74115857b0625790a959306620d11a20708c7d51a37d31067ed1577231499821a298010499a0ab57508b5d00dc5ce0205e82317cf18c0b000797c1410af01c2111525ca09b7962d179103177e11877c0b321301ac1b26810b02546e24f0b3006c710e263f0646270a26250d4621046a26000cc73070005e33be3b83b62bf2631050b405b16801b20d1442090ce20b0787411587350b27390905930665870fc58b0657ed1577e122c7e519499a0ab98e22b1040095e82315dc23010717c0b000705a05d2be00b99219598c0f60af01705f08120f0832bd00c2110415e00c65da13079622f78a22e78304021301ac1b2682bb25f2b925e2b725d2b52592b32572c101910b02546e24f0b3006c710e263f06463705c6331836310742c300a109008a26000cc7307000bc55d53be2652060b416710d3be15221001b20d0fa20908d20b0da72115571d0687191175730fd56f06356b0527cd1897c913d7c50a521301ac1b26810b02561f02e61b04f617021a26000cc73070003b83b62bf20e20610705e05b16601626104925f03079801d79001c0ae0070b11635ea08a5e204899c06c99403c2690c226701446e24f26b0150b3006c710e2640,
0x135f0966e50881b20051b72d93631d11b51646d31ac1b11288712d86c32335251ab5170b65152d777f11c77111b76f2325d11045c30475c103e9831069750d39730f50040011b91247d406292c2d67c602c91e07c91c2247c405200312b00906057a0db56c05456a11753e06b53606a52803454a0b505a03d79801d79001c78201705f0677a40b40590586f80ec5ea08a5e20485d404e5a00275f606d59401f3690031bb00400700299c06c99403c9860367fa0c99a806e7ee0c8bc501474e18a7430d67280fb71a0ad7180da0004173662bf26720b1050af18906054a0b50081326f80ec7a40b41b01da1bb0045f606d0ae006bc50149a806e72208c0003be2672102071050b40b01370479750d35c218e7c602c91e07c56c05471a08e2061293bd3ea05f2cf8df3e956b13720f15a73115958c0127e609d5831622111520004173be2bf1050b105b1291625d82cd98b1899343e87dc22a0005834172bf1050b116200820f1e320d17320b1e22090f20007112102061ca2783bc00b3bb2773b92763b72750008bf3be3b41c9266c1b26810b0250003be3b502500710709f1050ef7bc0f17db0762be00a0005805632bc1c82613c103fc1b26810b0250008fc54b03f3e7c1b26810b0250004162682652111c73e6c1b26810b0250004162682632111c63e5c1b26810b0250004162682612111c53e4c1b26810b02500041626825f2111c4192c1b26810b02500041626825d2111923e3c1b26810b02500041626826320f1c33e2c1b26810b02500041626826120f1c23e1c1b26810b02500041626825f20f1c1190c1b26810b02500041626825d20f1902bac1b26810b02500041626826120d1c014bc1b26810b02500041626825d20d14b14cc1b26810b02500041626825d20b14c191c1b26810b02500041626825d2091912d0c1b26810b02500046c4162be2680e70e7c710e20004152670b40e2153c710e2000413267153114c710e2000411267114113c710e200040f267113112c710e200040d267112109c710e200040b267109212c710e20004112651a32c9c710e200040f2610b41a210dc1b26810b0250003bf21105e10d208c1b26810b0250003bd20f05e19d201c1b26810b0250003bb20f19c206c1b26810b0250003b920f187187c1b26810b0250003b720f1721dfc1b26810b0250003b520f0183e064c018a26000cc73070009a87fa10700006e64c018a26000cc73070009a810506e0c964c018a26000cc73070007fa1050c9172647120a26000cc73070007f51071203df644171a26000cc73070009a01051711d8644171a26000cc73070007f210518f3de640022a26000cc730700099c7ee10702206c640022a26000cc730700099c10506c0c8640022a26000cc73070007ee1050c818f63f064a26000cc730700099b10706418563f064a26000cc73070007ed10718515763f064a26000cc730700099b7ed1051573dd63b3dca26000cc73070007e91071982c463800fa26000cc73070009947e610700f03c63800fa26000cc730700099410503c09d63800fa26000cc73070007e610509d3db63705ca26000cc730700099310705c20963705ca26000cc73070007e510719519463705ca26000cc73070009937e51051943da6353d9a26000cc730700099110718322c633183a26000cc730700098f7e110517c17c631074a26000cc730700098d107074220631074a26000cc730700098d7df10518c3d862f04da26000cc73070007dd10704d2ce62f04da26000cc730700098b7dd10518919c62c029a26000cc73070009881050290ef62c029a26000cc73070007da1050ef3d762a011a26000cc73070009867d810701103662a011a26000cc730700098610503608662a011a26000cc73070007d81050863d66270a2a26000cc73070009831070a22036270a2a26000cc73070007d51071881a36270a2a26000cc73070009837d51051061066250d4a26000cc73070009817d31050d43d56230f8a26000cc730700097f1070f82a86230f8a26000cc73070007d110717e2196230f8a26000cc730700097f7d110517d2a2621046a26000cc730700097d107046202621046a26000cc73070007cf10717718c621046a26000cc730700097d7cf1051741c261f02e,
0x199403c9860367fa0c99a806e7d80867ee0c89880291040073690030070023670283631b21070eebc500c0008902bd2670cb18d8c80b73be00b3bd19d05f07e3bb19c3b91873b71723b501873a21c20e0082090dd71f0de5711ad9232375c705b97916e7ca3f220b0ad20708c71b05472313205a12d21112759407f58c02b57e05558011156d07c94605193e02d93005093211091f11b0ae0060b102a20d0e85c304777423852e0c19750d351a23950e13a4161397c60327700b60040011b91240b50be5161280030755ea08a5e20485d404e0090375f606d5280ac53e0105d614199c06c99403c9860367fa0c99a806e7d80867ee0c89880291040070070021070eebc500c6d705f6c823a6bc0e50002bd2671b10cb0479750d35c211b7c60327700b65161281b00981b30963670283631b21b50568910236e30595350f593c11d91e07c58a09056c05405a12d21112758011159407f00400158c02b57e05541613994605100312b93e02d9300500b50be9321105ea08a53600d5e20485d404e0090375f606d5280ac53e0105d614136900300700299c06c7e609d99403c9860367fa0c99a806e7d80867ee0c8988029bc50142bc00a73807871a0ad0002be26720b1050af09c21b8922da36401e36109c35f0963690033670283631b26e5088000bc48905371b30080050960cb36401e36109835f12e1b60051b91243690031bb004000bc43663621b41b21b00080981669931945e00937e404578e03500093d5352bd2671050af0f50935e116678e0359931945340237e406593c11d89002858a09036618973807820a0d105a12d00400121112700312b00906053e06b53606a52803454a0b579801d79001c7820177a40b46f80ec5ea08a58c0125e20485800765d404e5f606d57e00e59401f3690031bb0040070024161390ae00699c06c7e609d99403c7da0ef9860369a806e7d80867ee0c8bc50420003bf2bf2672061050b40b00d13f120e00820d3f02093ef7180f556a0d12111275280347820175d404e57e00e4161390ae0069860367d80860003bf2bf26720a2061050b40b00d10479750d35c211b7c602c91e07c56c18d8c80b77700b65161281b00051b70cb36401e35f12e3612e01b32df88d1b16df2de5313ee78b3ed36702889102353503578f0935e11665dd16399319498f17c7e406593c11d7e00fc9381b058a0905860b27381af73423c20e1cb20d17d3631d11b51648712d86c32335152348c70d105a12d0040011b912421112700312b00906053e06b53606a52803454a0b579801d79001c7820177a40b46f80ec5ea08a58c0125e20485800765d404e5f606d57e00e59401f3690031bb0040070024161390ae00699c06c7e609d99403c7da0ef9860369a806e7d80867ee0c8bc501400056a3bf2bf26720a2061050b40b00d12dc5202186ce2dd1b20051b72d977b0e05cd0f397f17d6d31ac5251ab77f11c92c2d69282db5d11049831067d40627d00f91b11320040011b912457a0db5760d721112700312b00906053e06b05a03d53606a52803454a0b579801d05907d79001c78201705f0677a40b46f80ec5ea08a58c0125e20485d404e5a00275f606d57e00e3690031bb0040070020ae00641613999c06c7e609d99403c9860367fa0c99a806e7d8086bc501474e22273b10f7281ae72423b72211a0002bf26720d1b41050b40b017d0051b123a1b71256c92391b31215212dc51b2385110e177b0e077523776b2365cd0f35c705b5bd01a97f17d97916e96f0e31b51649282db7d00f97ca2359221ad9180df7c00ae6c32335760d75700de5660445152347240cd71e0dd7140338c70d120800805a12d0040011b912421112700312b00906053e06b53606a52803454a0b56f80ec79801d79001c7820177a40b43690031bb0040070025ea08a58c0125e20485800765d404e5f606d57e00e59401fbc501499c06c7e609d99403c7da0ef9860369a806e7d80867ee0c800056a4173bf2bf26720e20c20a2061050af1cb2d75143ec76f2325c103e9730f58c63eb91c22405a12d21112752803478201758c0125800765d404e57e00e59401f7e609d7da0ef9860367d80867ee0c87c405200071856b4173bf2bf2671050af0f521b36401e8922da36109c,
0x120708c7231326c823a20d0e81b00981b505652e0c13670286e305950e0828910230040011b31211b912400906054a0b57a40b45350c55110e176b2365bd01a96f0e37c00ae9180df56611100312b53606a52803453e06b79001c78201779801d0ae0064161396f80ec0b51453690031bb0040070025ea08a58c0125e20485d404e5f606d57e00e5d6141bc501499c06c7e609d99403c9860369a806e7d80869880290002bf26721020a1050b005b0600d10b51453be00b5e20485d404e5f606d57e00e5d61413bd19d3bb19c3b91873b71723b501899403c9860369a806e7d808698802920e0080002bf26721020c20a2082061050b005e11d00b3bd19d3bb19c3b91873b71723b502520e0083bf0d120d11a20708c7231321b00981b30963670281b50568910236e30590040011b912400906000312b53e06b54a0b552803453606a79801d7a40b478201779001c5350c50ae0064161396f80ec0b51453690031bb0040070025ea08a58c0125e20485d404e5f606d57e00e5d614105f0b9209033bc501499c06c7e609d99403c9860369a806e7d80869880297150440005662bf26721020a1050b005b1110c50b112e0b51455e20485d404e5f606d57e00e5d614158b0f599403c9860369a806e7d808698802978e03500058d5354172bf26721020a1050af05b0c504e5d50509860119310557d900e00057e4172bf1070af1101f574f06705e10d3be1520005a154b2110bd1ab5241340020010050825350355110e150f15c77f0dc78f04376b0a17690615d11045e11665bd01a5bb0199830a299305c96f02696d0241060071050bc0090bd35f097007002bc50140003622671b50b10bc00100307300508054b1f574f06705e10d3be15221012d59401f57e00e5a002758007658c0122be00a2bd1100b00060af0f405b0bc4161398a62516f80ec0b50be3690031bb0040070025ea08a5e20485d404e5f606d5d61410090bdbc501499c06c7e609d99403c7da0ef9860367fa0c99a806e7d80867ee0c89880290003622671b51050bc0479750d35c202a7c60327700b651609100400100312b53600d5280ac53e0103690030070026c40577e609d7d80867ee0c8bc500c0002bd2671b51050b100811011158112d21112793211052803457e05558c02b59407f78201793005093e02d9460510005eb5e35d75d54172670af05a0f407873909020a0c558b0f52be09c78e03553405900400121112700315058c02b57e05552803453e06b93e02d93005078201779801d0ae0060b10bc6ed0f44161390b50be0070025ea08a5e20485d404e5f606dbc50146e205699c06c99403c9860369a806e0090bd0003622671b510505b0bc11d58a0c520b09c21112758c02b57e05593e02d93005093d0930ae0064161395e11660b50be9931945e20485d404e5f606d7e40455280ac99403c9860369a806e7d808678e0352bc00a0005352be2671050b005b09c0bc2be00a2bd01053f1505241340020010070020050590090bd35f0976ed0f46e20567ee0c8bc501453512e0003622671b51050b105b0bc3f38d623d3be12957b0624161397d51060b50be9821045f606d5d00dc9a806e77e1ab0005252bf2671050b105b0bc0bc3620981b60051bb004000bc43661b81b41b21b00080980821b20983631b26bf1791b10e50091b31b50563670286bd13a6e3059891023000bc453451050e0050821a88e60b858b0653be1292be00a2bd0454161397e51940b50be9921665f606d5e00439a806e78e0350005352671050b105b12e1669931945e00937e406593c11d00078f58b4172bf1050af0f51383ba00b3b70c52071373bd1843b92e205f2e13b50253bf0b820f1af8e71a873909000058d58a53526721020a1050b40b005b0c500b3bb1383b70c53b502520708e3bf0b83bd1843b92e205f2e120f1af20b07871b0548e71a873909005a12d21112756d07c59407f58c02b57e05558011158b11d91f11b94605193e02d93005093211093d0930ae0060b102a5e11665c30479931949750d37e404578e0357c60327700b65340595160916e20566c40571b40981b10cb1b309600400141613900312b0b50be5ea08a53600d5e20485d404e0090375f606d5280ac53e0105d614199c06c7e609d,
0x100926104926303179801d79001c0ae0060b10d141114d40f14825f12c5bd01a96f0e37c00ae2be0e746d12605917540b0c025d19140d1434170c52670b55b901696b1687bc13b2651305db0f698d18c7de12200400100312b71109f5ea08a53600d5e20485d404e00903753e01021110d2690c299c06c7e609d99403c9860367fa0c97d80867ee0c805f0670b50ea1040073690030070025a00ba57e15e56604474e1a572c0af7140335280ac1070eebc500c00056353d50d3bf2bd20905b0b51fa9371f84120154152ed9151b90005da5b850d41641040e40c40a0b10d11b99142ec0b003b0005b85634172661050b40c51665e00439931940b009c78e0357e40455340238900cb2bf05b00053d2bd26710505b0050b50981b50561b30963670286e305989102300400100312b53600d53e0107e609d7ee0c81040071070ee2bc1c81b11285280945170b75350b83be0ff8e72eb8da2ea8c92e958f2e85810a05922281b91240090f050d0b53b61e473c2e772e13c36900300700274115d562087bc508100071020905f0a00981b50561b30963670286e305989102300400100312b1b11281b912453600d00903753e0107e609d7fa0c97ee0c81040071070ee2bc1c85620877110f25170b75350b85280943690030070023be0ff8e72eb8da2ea8c92e959222858f2e85810a0bc50813b61e474115d73c2e772e13c00050d20905f0b53ff20e00820d3fe20b3fd2093fc0007132102060b41e320e00820d17320b1e22071e02090f200071121009f1549530840ae0064161390b50be5f606d9a80007fb0275a10bd54a08000409a50e3fb50c3fa7123f97100875630f17bd09f0b10a176a0e15103f87140b95bd01a5650d256712a96f0267bf16c6f80ec1060071bb00410505b00924205e10dbc50413be1520002bf26721109a1691b60051b309a1b10eb1b52e66be1d76ba3f70020011b91241bb004007002000bc451150f50d00800409a00100307300508000924254b0bd05e10d3be15221005b8a62516f80ec3690031bb0040070025a0027bc50147fa0c90002bf26710505b0ac7d80861040071070ee000bc45282bd0ac0fa72115520c00820f15a20903320710173115971504471310200058257256656421020a05b0902b49313f657e00e7d801198704e0005d44172bf1070b107c04e5d51b89860119310557d900e57f0a48db0947830345290601b32bd6ec1501b51230020010050821b92600090f053e06b51d2e55110e150f15c50d1b77981a07772e476b0a17690617671b60b00060af05194707f4161390b50a75ea08a77116b99c0225192415350b85170b77ef01f8cb1828e71868c91463be03a59505805803d05b1175c90a658b06556f0635c304756d02c56b0525bd01a5bb0195b901605f0b997b02e7e51957c913d97502f7c716d7c50a596f02696d02496b01356712a007002106007bc501410505b7430d673807871c10a71a0ad7180da7152e30002bf26721020b0761331b60051b11281bb0040070020090f0000bc452951c51650c1b81b41b206011b7700b651614e6c51151b60051b92401b51b51b323f1b123e6e509e6e21b300800100502353503578f0f589002836618991e07c58a09000312b53e06b53606a52803479801d79001c7820170ae0060b11425c505a5c30479771059750d37c80639201b47c602c56e06856c05405a03d05905805f07e7430d673a21d73807871c10a71a0ad20a05b4161390b51453690031bb0040070025ea08a58c0125e20485d404e5f606d57e00e59401f5d6141bc501499c06c7e609d99403c9860369a806e7d80867ee0c89880290002bf26721010505b18e5c30479750d391e07c7c602c56c05471a08e20600820d0fa7211555730b42090dd71f0de57105b20f15a7311595831620b006005a12d5800764161390b514558c0125e20485d404e5f606d57e00e59401f5d61417e609d99403c7da0ef9860369a806e7d80867ee0c89880290002bf26721020a10505b1f95c90a697b16f9243f57cc0fd0005734172bf1050b10b405b97916e5c63f47ca2359221ad0005714172bf1050b105b2375c705b97916e7ca2359221ad5700de71e0dd20811d05f0875631768bf1c97742383b50253bf0d17111ca51a239,
0x10590c10c150e0820040010070021b9124000bc453f53452e5100080020c10b55860b256e0685700de5760d756604405a03d0590580b514559401f57e00e2be0c526705b5e20485d404e5f606d5d6141bc50427431007340ce7240cd71e0dd71c08d71403399403c9860369a806e7d80867ee0c89880290005923bf20910505e0c505325e00926106977d02026309b77102a5cf0f75cb0c75c30472651309810d497d1749750d35db0f67d204b7ce0b07c603298d18c52204c51e0d95161287de0c46d00956cc0851b00981b514f6c710c5190ca7c910597605a5c41429201b43672451b312188d1b15110895312447c10e37e117c96e01a98e1635bc15f5dc1a49180df9381b025d09c4160e70b00ae2690c246d1260b51455860b256e06857e15e56604405a03d0040011b912400312b5e20485d404e5f606d5d61410590be26705b36900300700253600d00903753e0105280ac7340ce72c0af71c08d7140337e609d99403c9860367fa0c99a806e7d80867ee0c8988029bc50422bc00a0005923bf2be20910505e0c50981b50561b30963670286e30598910231b10c45350457df18c7e519498c0f69921665da1305e00c626400926303126104925f1a17900b17981a093f02b94707f4160e746d1f225d09c0b00ae2690c20b50ea5a00cc74e1a58fc03f54a0800040011b912400312b53600d00903753e0105280ac5ea08a5e20485d404e59505858d07d6f80ec2bc00a99c06c7e609d99403c9860367fa0c97d80867ee0c874310073b15126705b3690031bb004007002000bc42be2091050590be19677102a5c30479750d37c60325160916c40571b40051b70921b32f11b10e56d104c6bd13a52304b50f1977d30d47bf16a9800f796c0190040011b912400312b5ce0205ba0613690031bb00400700253600d00903753e0105280ac7e609d7fa0c97ee0c877c1a7768077000bc42bd25d1050b109c0f405b09c0ae0060b10435e116699319478e0357e40455340238900cb4161390b50be00400100312b53600d00903753e0105280ac2bc00a2bf05b5ea08a5e20485d404e5f606d5d614199c06c7e609d99403c9860367fa0c99a806e7ee0c8988029369003007002000bc426710505b1665e00439931940b009c78e0357e404553402300400100312b53600d53e0105280ac8900cb2bc00a2bf05b2660c50090f050d40253c2ef8bf4018ee2ee7e609d7ee0c810400710712a56604405a03d05924374115d56303936900300700205f0a0714033bc50420007105933bf20903900925f05326106925d19677d02026309b77102a5cf0f75cb0c75c30472651309810d497d1749750d35db0f67d204b7ce0b07c603298d18c52204c51e0d95161287de0c46d00956cc0851b00983672451b514f88d1b16c710c1b31215312445190ca5110897e117c7c91057c10e398e16397605a96e01a5dc1a45c41425bc15f9381b09201b49180df4160e70040011b912446d12600312b36900300700253600d00903753e0105280acbc500c2bc00a0b00ae2bf0b52690c20b51455e20485d404e5f606d5d61410592437e609d99403c9860367fa0c99a806e7d80867ee0c89880295860b256e0685700de5760d757e15e56604474115d7340ce72c0af7240cd71e0dd71c08d71403300059353d26620910505b0c522d7270aa5790a97d30d49800f75ce02077c0b326200925d19126522e4171b42612f025f0a805a03d78b2309211427730d505f0670590585dd1635c505a5a002759401f98f17c9771057fa0c97ee0c874e1a57431000b00ae2690c27e00fc7c806300058757757156f5672bf2662091050b40b500926104926303125f03026504079801d79001c7820175ea08a5e20485d404e25d19199c06c99403c9860362690c20ae00641703b0002662091050b40b00ae00926104926303126504079801d79001c7820170ae0060b11b99142ed41403925d1914170c55b901696b1687bc0f125f12c5bd01a96f0e37c00ae26705b2be00a2bd0b550c4008be1762690c20b51455ea08a5e20485d404e5f606d5d614199c06c99403c9860369a806e98802910400753c2ef10712a8ee2ee57e15e56604405a03d05924305f0a074115d72c0af714033bc50420007105935633bf209039,
0x10377de0c426705b0070020030752690c299403c9860367fa0c97d80865280acbc500c6d705f6cc0856c019a0002bd20f1b11050b40670051b70921b10951b514f1b31786d104c6c710c52304b5190ca7d30d47c91059800f797605a5ce0205c40d500400177c0537720a81b912400312b25e00953600d00903753e01026106926705b3690031bb0040070025280ac7e609d7fa0c97ee0c877102a25d09c000bc45c25be2bd2682642621050b106700926106926309b77102a5cb0c75c304797d1749750d37ce0b07c603251e0d95161286cc0851b00981b501e1b32df3672453612e06df2de88d1b15310672650407821b825d09c9310550b003b4160e746d1f325f12c5bd01a96f0e357f07905803d05b40e7c00898c22460040011b912400312b53600d5e20485d404e00903753e0105280ac26705b3690030070022690c27e609d99403c9860367fa0c97ee0c82bc00a000bc473572c5665113bf2be1050b405e01e40d86c40c36401e6bf2e63690033631bc35f097000bc45113663601b500800501e1b05862aa9391a48e240b5dd16398f17c7e02440007355314173bf2bd1050b10590670df91915f0b003b4160e746d17b5bd01a96f0e37c008951040a8c24092690c20b50ea5a00ba05a03d0594085280acbc50422bc00a00074f7145673bf2be26610505e0440983670281b50568910236e30591b10c45350457df18c7e519498c0f69921661b31215da1305e00c65110892640097c10e32612fc26303125f03096e01a79c2fb7900b15bc15f25d09c94b2fa93f02b9180df0b003b4160e746d17a2690c20b514557e40759919e74640658d07e73a21c0040011b912400312b53600d00903753e0105280ac2bc00a2bf0275a10675e20485ee1675d404e5f606d5d614126705b7e609d99403c9a01719860367fa0c99a806e7d80867ee0c898802910400710712a5660b936900300700274e18b72d19b7152f9bc508100071220f05f03900925f05326106977d02026309b77102a5cf0f75cb0c75c30472651309810d497d1749750d35db0f67d204b7ce0b07c603298d18c52204c51e0d95161287de0c46d00956cc0851b00051b31215110897c10e396e01a5bc15f9180df4160e746d12600400100312b25d09c53600d00903753e0105280ac2bc00a2bf0b50b00ae56e0685700de5760d72690c20b514557e15e5660445860b205a03d05907c1b527b1b727a1b92795e20485d404e5f606d5d614126705b7e609d99403c9860367fa0c99a806e7d80867ee0c898802910400710706b3690031bb004007002bc50bf3bf03905f0a07340ce72c0af7240cd71e0dd71c08d71403371109f0002102092060330be1040072bf03a10706b05f0a03bf03971109f714033000bc421020905907c03a05803d2be00a05b0442bd0ee56712a000bc47153be21010705e06b0559301b857f0a47830348db09452912b53e06b5d407c7981a00020010050820090f053503550f15c50d1b753606a78f0437690617671b67900b10b00060af02d94707f93f02b4161390b54057734042660c15112468c32f25ea08a5e204899c02299400f5192417ef01f7e70128cb18259505858d07d56f06305803d2be00a05b0445e11665c505a5bb0195b90162bd0ee56712a99305c97704f7c913d96d02496b0131060071050c574310073b15159303936900300700271c08d71403305f0a0bc50420007103bf2090390092691aa25d0e626111625f15b26514a2631037961087661a97681567700a70b40c15930662be00a2bd0ee5e90ab5c30475bb0195b9016bc50427ed18599b06497502f96d02496b0130003bf2662091070590c10051b92401b323f1b123e1b72f81b52f76e509e6e21b36e02f60080c152f4039372c37881fb00312b5280948da0a457e00e7d801153524753e1bb5361ba5332f598704e93d09393b2f44140bb5d50c678e19378c2f326400925d19126104941702b79801d94605126309b25f12c93e02d5ea08a5e204899c02299400f7ef01f7e70125112462be00a8c32f259505858d07d5cb0c75e11665db0f65bd01a5df1652bd0ee56712a3690031bb0040ae00674310073b15171403397d04699305c98d07496f026991183bc50420b10382690c20003bf2662091070b4,
0x10128d32048d720558d07d3be03a05803d05f2ff05b1be4160155770f957b06258f2fe59b1bd4150e22be00a5e11665bd01a0b503474824873d2fd73b10f7281ae72423b2bd0ee7f51207e91987d51887d117e99305c96f02620c00810600720f00b10505b1bb0040070022090337130b440b10940d11240f113411114413153bc501400026721020a2060134117790ed51f2498d11803be03a05803d05b1be21109a57508b59b1bd2be00a5cb0c705f0b92bd0ee7f512097d0467cf17756712a10600710505bbc501426603471541074824872211a00020d0b503403d05b0ba0590cc74e2228fc03f54a0800040016f80ec00312b3690031bb00400700253e01000903753600d5280acbc500c2bc00a2bf0275a110705f13e26800926510e2630d826107b25f08f25d07a7a504a5f606d7ee0c87e609d7fa0c99a806e10400710702e00026620d0b50340eebc500c2bc00a2bf0665921aa26800925d0e626514a26310379610826111625f15b7681567661a97ed1857700a75e90ab5c30475bb0195b901699b06497502f96d02496b0130002661070b502e2c653d2c52660092691aa26514a26310326111625f15b25d0e67961087700a77681567661a90b402e8ef20a5350b88e718657f0793be03a05803d05b1be59306658b06559b1bd2be00a5e90ab5c30475bb0195b90162bd0ee7f51207ed18599b0647e519597502f96d02496b01310600710500bbc508305f03974840f7402277381af72d19b00071221020f20a00b1c125e0092611c22671392631c325d0d07820172650c65d404e9860114171107d900e0ae0062be00a5e11660b10182bd0ee99305cbc50832690c200057e53420f1070b402e00926309b25f12c5cb0c75bd01a97d04696f0262690c20005e326626426025c1070b401e0485e30b199400f93f02b7e701258d0a379106a8e911e53710b6e50881b206051d2e55280347772e47821b83be03a05803d05f0875c90a61b50185170b671109f05b0905730fd58322a9310555632ec97b02e7cd1707dd04d9151b90020010050821b92600090f05d404e5110e150f15c50d1b798601177102a76b0a17690617671b620b07621109a7d900e5650d25c30475bd01a5bb0195b90162be00a41613997502f96f02696d0247bf16c96b0132bd0ee56712a007002266038000bc457e5341070b40b10180bc3631bc000bc42671b50b100801822e78b2302640095dd16325d19025f1c12631c32611c298f17c4171627e00fc5821595860b20b00682690c205a12f0b514526705b58c0125e20485d404e5f606d57e00e5d61412be00bbc508373423c73015a7e609d99403c9860369a806e7d808698802900020f10505e00b03d0590cc05b0ba5a10ea0b400b74e18b8fc03f54a0800040016f80ec00312b3690031bb00400700253e01000903753600d5280ac7e609d7fa0c97ee0c8bc50832bc00a0002be20f10505e00b0092630b325f05326111977d02078f0435cf0f75e11669810d49931947d204b7e404552204c5340236d00928900281b60053660981b312151101e5670443be00b1b10673bd19d3bb19c3b91873b71723b50187152f91b505900400100312b1b912426505653e01000903753600d5280ac26705b3690031bb00400700225d09c2bc00abc508374e18b73423c72d19b7e609d7fa0c97ee0c80b00682690c20002be20f1050b405e00b10597605a5c40d57c80ca7720a825e00926311877f0dc5d11049831067d42c851810c6c614f26106977102a5c30479750d37c60325241ac5160912690c22650566d22236c40570002bd26625c1b51050b40b10060050590561b40981b10c46e30591b30963670288910237df18c53504598c0f60040017e51945da1301b912400312b99216653600d5d404e00903753e0103690030070025e00437e609d9860367fa0c97d80867ee0c85280acbc500c78e1930002bd2651050b40b105600926504025d19025f1c12631c32611c278201741703b5d404e26705b986036bc50832690c20ae00600020f1050b40b006800925d19025f1c12611c241703b0b106726309b5cb0c75bf01b5c304797d1749710e49750d32651307ce0b07c21997c60325db0f651e0d951221a51612898d18c0040015e20485d404e009,
0x118a8fc03f54a08000400100312b53e01053600d0090375280ac2bc00a2bf0275a110705f13e26800926510e2630d826107b25f08f25d07a7a504a0b400b6f80ec3690031bb0040070025f606dbc504420a0087ee0c87e609d7fa0c99a806e00026621020610500b0051b70921b10956d104c52304b7d30d49800f75ce02077c0b326200925f0162610322650561b50591b304625d09c0b00130040011b912400312b53e01053600d0090375280ac2bc00a2bf00b3690031bb004007002bc504420a0087ee0c87e609d7fa0c92690c20002662102061050b400b0455340238900283660981b11285170327e51947c70d39921669740470040011b912400312b5e00435c202a36900300700253e01053600d0090375280ac7ee0c87e609d7fa0c978e119770069000bc42bd2611b41b21050b10320051b70921b10956d104c52304b7d30d49800f70040011b912400312b5ce0203690031bb00400700253e01053600d0090375280ac7ee0c87e609d7fa0c977c053000bc42bd25f1b41b21050b101600926104926303125f03026504079801d79001c7820175ea08a5e20485d404e25d14c2690c299c06c99403c98603641703b0ae00600026620b1050b40b00130dc5d11049831060b00060af01c79103177e1182620e97d406226109957a0db7c405256a11705a03d05f07e73a21d7280fb05905859401f58c0125e20487430d67180da2690c27ee0c87e609d99403c0002bf26621020b1050b400b1577ec06699a0ab5e823159215879622f26400925f05325d1a726124a77d02026309b77f0dc5cf0f75cb0c75d11049810d497d1749831067d20a97ce08b7d40625780aa57414957a0db05a03d05f19e5982bf05907d2690c20b503458c0122be00a2bd0160b004d7462be74014473b10f7281ae7261a672211a20c00820f00b5e204826705b7e609d99403c7f218f1040071070132090337130b4bc504400021020a20600800926104926303125f03026504025d0d079801d79001c7820175ea08a5e20485d404e0ae0062690c299c06c99403c9860360b503400026620d1050b004d0092630b325f05326111977d02078f0435cf0f75e11669810d49931947d204b7e404552204c5340236d00928900281b60053660981b10161b30461b505900400100312b1b91242650562690c253e01053600d0090373690031bb0040070020b50347ee0c87e609d7fa0c925d09c5280ac000bc42bd26620d1050b10160968910235350457e51949921665e004378e1192600092630b325f05377d0205cf0f79810d47d204b52204c6d02f153600d0090372650562690c2bc500c7e609d7fa0c90002bd26625c1b31050b40b10060050461315bf01b9710e47c21995bb01996d16a7be19726309b5cb0c797d1747ce0b051221a50e13a51e0166c019a6bc0e55c30479750d37c60325161285e20485280ac99403cbc500c0b50340002bd26626420d1b11050080060050160bf3bf042000bc52060440051b92401b323f1b123e1b72f81b52f76e509e6e21b36e02f60080395280948da0a457e00e7d80115352475332f55361ba98704e93d09393b2f44140bb5d50c678e19378c2f32640092611c025d14b41702b93e02d26309b25f12c5e204899400f51f24952130052523d7e70128d11808d32048d720558d07d3be03a05803d05f2ff05b1be74824873d2fd73b10f7281ae72423b72211a57508b5770f957b06258f2fe59b1bd0ae0062690c220c0082be00a0b10380b502e20f00b5df1655cb0c75e11665bd01a2bd0ee1bb0042670132090337130b49911837f51207e91987d51887d117e97d0467cf17799305c96f026000bc421020a2061070131340020010051ac3631bc35f0976d22231b40051b30241b10161b71251bb0040070021b9124000bc453753452952452051e00803910b0020010052186e50886ce2dd0005375201b30080060240d96cc0850040010030756d705f00052951e1b10080060161343631bc35f0971b40051b30886e410b0020011b71250090f050d1b70050827671b61b11d65110e11b926050f15c5b901676b0a17690615bb01996d02496b01353606a5280948da0a457e01853503578f0437900b10b00060af02d5e204899400f52130052523d93f02b7e7,
0x12682660af01100f7e701258d0a39950485e302d8e911e93f1ba53701353e24d8f018151941a51541959401f92130491d2327ee0227722f076e13f99d08a5eb01d79904926001652824b4140155350244130fe93005040d14350f41851f2495170b725d0d07820172651305d404e9860114171103be03a8c14175d11045cd0f38d11805c505a8c91465c103e7d900e57f07905803d05f0b97153025db0f698d0749830a20ae0060b10380b502e97f0f857508b7cf17797704f56d02c7c716d97302156712a05b1025650d272d0cf72208c71a08e7121012be00a26700b2060082bd0ee7bf16c000bc421010700f03952541652124c92d11c9290e077e11877a1bf00902326200925f01a1b926053611e8e80a358c0127e600f9950485e301e0ae0065d11042690c20b10385cd0f32be00a1bb0049830a20b502e97f0f82bd0ee000bc453452951e51650e4153bf26626426025c10705901601541101640f01840b0c02610262690c20005d05cc5c441641441240c26626425c0b40af01522641001540f1a292d11c77e24a40b0c02690c20005d041641441240c2610b40af0260935e116693c24778e11999305c41401541122692d11c40f1a277e24a26002440b0c00ae0065d11042690c240d1430b10389830a20b502e4130fe000bc493153551650e4163bf26626425c1070590240519471bb5ea08a99c0227ef01f5951818f124d53f12b0020010050916c40571b40051b71251b30241b112852124c9290e077a1bf26200900902325f01a53611e8e80a352824b58c0124140157e600f41101640f01899504840b0c02be00a0ae0065e301e2690c25cd0f35c505a2bd0ee3690031bb0040070021b926040d1430b10380b502e97f0f897704f4130fe000bc493153551650e4163bf26626426025c1070590241b51b40051b11de1b71151b319f6e509e6c414e0005375161ba1b80090230051b51b51b71151b319f6e509e6c414e0080231b11d65114159192365bd01a96f02600312b53e24d8f018159401f7ee02299d08a5eb01d7991a152124c9290e077a30376a17f2be00a5cd0f33690031bb0040070021b92602bd0ee97f0f8000bc453752951650e4153bf25f1070af05901a0571b40056c50911b71251b30240040011bb004007002000bc45375205165101b81b00080020230a825e00926311877f11c5d11049830a210600710506c99d08a5eb05194714792c4147733049202a50005c440f26826626426025c0af0180092631bf25f30377b0e09282252690c20005cc41126626426025c0b40af01603578f0435340180b00060af1104160154150e20b50a75c304797502f40b10940d11240f11341111441315377116b5170b757f0798c91463be03a05803d05b10256d02c5650d22be00a5e116605f0b92bd0ee99305c7c716d7bf16c56712a72d0cf71a08e71530271210110600720600810505b000bc426721000b0762be00a2bd0ee10600710505b26600bbc504420a0080002102060080a48db09457e00e7d801198704e5d505093124b52901353e1bb4140154132299453017962d153611e8e80a358c0124112257e600f9290e099504877a1bf5e301e2620092650165350b851924151523425d14c8e71868cb1828c741340b0c041707f40d20f5e90ab58b06556f06356b05240f14726104925f1a194605179801d5ea08a99c0227ef01f59505899b0647e51957c913d7c50a57430d673807871c10a5170b78c91463be03a05803d05b05471a0ad7180da05f0b97152e356d02c0ae0062690c22be00a5cd0f30b10380b502e2bd0ee97f0f87c716d56712a10600710500bbc504420a00800026621020600b00f7e701299504858d0a35e302d8e911e93f1ba53701353e1bb4140154111a341322994530179622f5280948da0a457e00e7d801198704e5e90ab2be00a5d501740b0c040f14740d20f2690c299b0642bd0ee783040000bc49475345185165144163bf2651070b40af0590164121b80051b51b51b11de1b71151b319f6e509e6c414e00801300312b3690031bb004000bc453f5375345295185165140130983670281b31788910236c710c1b50576c50910040011b11280070021b9124000bc453f53452951851651400800201303d05b0ba0590cc74e,
0x105e95308441600326913e0b40025a10bd54a00105e10d3be15221000500026626400207e58c02b73a30693e0b153600d5e20487e609d99403c2bc00a2bf0270b003b7fa0c91040071070007a40d879103126200925f00426100625d0024160032690c25a10bd54a00105e10d3be1522100050002662640b400219e5982fa74641c94a2fb54241b5ee1677f218f9a01712bc00a2bf0270b003b7fa0c91040071070007a407b79d2fc5a10bd54a00105e10d3be1522100050004172662610b400630673b07e53600d58c02b2bc00a93e0b15e20482bf0270b003b7e609d99403c7fa0c91040071070007a408f7910305a10bd54a00105e10d3be15221000500041726625f0b40041545f606d0ae0069a80000b10387fb0272be00a9530842bd0ee5a10bd54a001bc50412100050007a54172661070b40001c425e0092611c52631c625d0022100050004162682662640030380b00060b51360af15441305e41107240f07140d07040b06f9530844161925f606d9a80007fb0272be00a2bd0ee1060071050022691407a407a5a10bd54a001bc504121000500026625d00209c0b003b0b513641305e41107240f07140d07040b06f9530844161922bc00a2691402bf0277a407a7fa0c95a10bd54a001bc504121000500026625d1050020010030730050808a62516f80ec0092423690031bb00400700205e10dbc50413be15221000500054a0010617680770b00060af01125c00926309b26116125f1605ea08a5d404e5cb0c75c30475bf01b5bb0192650122690c20b50ea99c06c98603697d1749750d39710e496d16a5e204899403c10400710716c7ce08b7c602c7c22af7be0d25a00ba57414956c0545682b65641025282d274e24e72208c71a08e7162ac71210105a05d05f0812be00a2bd00c2670143bf04200611f206008bc400500021000503d0590cc05b0ba5a11072680092630d826107b25f08f7a504a0b400e05f2101b01da8fc1353b50253bf00525d0105f606d9a806e26501210400710700f26700b74e24e206008000bc421000507500200100504c0090375280ac52304b2bc00a2bf00e7d30d49800f75ce02077c0b326200926101325f0156d705f6d00950b00060af0115ea08a5e20485d404e00700226501225d01099c06c99403c9860367fa0c92690c2000bc42662071b11050b400e18c7de0c398c0f62be00a2bd0560b00060af0177da0ef7d80865da1307830400b504a5d404e5f606d9860369a806e7a410e0002652071050121a777d0205cf0f79810d47d200e2be00a2bd09c0b00060af0112690c20b504a5ea08a5e20485d404e5f606d99c06c99403c9860369a806e26705b7a407a000bc425d2071050100051b70921b50591b30461b10956d104c00400100312b1b912453e01052304b53600d0090375280ac2bc00a2bf00e7d30d49800f75ce02077c0b326200926101325f0150b00060af0112690c20b50125d61419880297ee0c85ea08a5e20485d404e5f606d3690031bb00400700299c06c7e609d99403c7da0ef9860367fa0c99a806e7d8086000bc43bf26626425c2071050050321b50591b304600400100312b53e01053600d0090375280ac2bc00a2bf0137c70d39740475c202a77006925d07776911626705b3690030070027ee0c87e609d7fa0c9000bc42612071050b40b10130051b70921b10956d104c1b50591b304600400100312b1b912452304b53e01053600d0090375280ac2bc00a2bf00e7d30d49800f75ce02077c05325d07776915b26705b3690031bb0040070027ee0c87e609d7fa0c9000bc425f2071050b40b101503f54a08000400100312b53e01053600d0090375280ac2bc00a2bf0277ee0c87e609d7fa0c98fd0cc10400705803d10700f05b0ba21110d5a110705f13e6f80ec2680093690031bb0040070022630d826107b25f08fbc504274e24e7a504a0007db7d95f75e35d75d53bf26626425c2070b501207905803d05b0aa05f07e73a30572d0cf72621458c01257e00e5790a97e609d7d80860007d22bf20710500e03d05f07e05907958c01257e00e05b0547e609d7d808673a30572d0cf71a08e56d02c0007c62bf20710501304926000925d0d026303125f03079001c79801d2650407820170005eb5e35d5,
0x10ee2bc00a1060072bf09a10505b266000bc50412100050000000272be00a2bd0567fa0c90b003b1040071070000b521541305e9530844161c72691407a410e2640025a10bd54a00121000500026600013641107240f07140d07040b06f413]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_3936403456 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_3936403456) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_3936403456 12 c_Sw_m5s4_3936403456 (by decide +kernel)

theorem lb_m5s4_3936403456 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_3936403456 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_3936403456 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_3936403456

def f_m5s4_4293967872 (x : Fin 5 → Bool) : Bool := (4293967872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4293967872 : List ℕ := [0x1bc0000000000000000000000000000000000000000000003540000000000000000000000000001d200179002f200000002eb000003aca892b4c000000000000000001600024b8b800002f30000000000001220024c1080007c000000000000000000000000000000000000000000000000003c000dd00000bc6ef0000000000000000000000000000000000000000000890009a0000000000bb40000000c994dc9d7a000000000000000000004a97070cd6000000000000000000000000000000000000000000000000000003d0007900000000000000000000890a9894a6000000000000000000004a4cd92108000000000000000000008c5f0cb177000000000000000000004a1cd91c760000000000000000000049c00919cc0000000000000000000058c7f914c6000481244a11c460033e00072000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023b18de5000862c33600000000000000000000000000000000000000000000000000000000000000000e0c000000000000001c215ae61c00019dc70000000000000000000000000000000000000360000000000000000002a6000d5003400033500000003bf6a34600000000000000000000ec96c00000001230036e0015c21c252f92549024000000000000000000000000000000000e3000000d4d80000000000000000000000000000000000000192000002c4003640000000003b590400440000013a0025d00119b8c0032c00000000000000000000000000000000000000009b0000000147110000000000203884000010e000b3000009f9936a66e76492761d700000002290000000000df571000000011a86b5f00000000000000000000b8800000000000000000d06a527219861a785e160016d0026398a61981c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4000000000000114e58c85d9cf000000000000000000000000000000000000000000000000000039100000002aa0000023f9e4c8fa00000000000000000000000000000000000d68000000000000000000033300000001360000000000000000031900000c87080038a1783317c842542a0000000000000000000000000e01f2418947f5500000000000000000000000000002a74579d29c0000000003b652aafab94c00000000004cc0000000000000000000000000000000000000eacb41bf7f000000039be71ffe7d0700000dcb71000fbdb770000000000000000ac531000007d9f5d4f5228c0000000000000000000307000009b56859d664d5b90032a2852c2807c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8000000000023e3f1df00000000000000000000000000000000000dd40000000001ca4e0003f675000000000000000000000000000000000000000000178001ab00000000000000080aa2a85b30021f611453247d000000000000000003953788a003940000000000000000000045c002640000000198000027400000694000000000000000000000000000001161880000000000900016100382001a29f5e6000000000046db0000000000047c00002f400000002da000005789e2f4ed844500881303410038050200b08c02,
0x1000000000000000000000026694e4e0000000000b200000000000000000000000000000000000000000600000000000000000000000000000da88e26000000000000000000000005c955c40000000000002c600000000c5cc32e8c800000000000000000000ff7196a000000000000000b1000002e79524f000000000000000002c2001db94a4d000000000000000000000000000000000f43ccf23c4f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003135540080400001d6757920000000000000000000000000000000000000000000000000000000de400000000000000000001bc384007b0009a4000029c00000000000000000000000000000000000000000000000000000000029e00000000000000000206c70000000000000000000031d00000ea000000000000000000133867b50100000000a5000000000000000000000000000031001570000079c00000000000000000000000000000000000b2002ad00000db0000000000186003af00000dac000000000331c5fb100000000000000000000000000000000000000000006e003aa00000001487f0000010f003ac0000000000002b00016fc4bae000000000000000003b300000000000000000000000fec3f56d9787000000000000000c2c0000000000000000000000c8000000000000000000002fb002fabe6f8bdef6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8800000000000000000000000033dcf000000000000000000000000000000000000000000000000000000000000000000007f8009ac000000000000000000000000000000000000000000d6400003a9000000000000355003c000181000000000000000e68000000000000002901a83b000000002b0000000000000000000000200000001ac7500000000000000000000000000029b000007e8000000000194ee7b861fb7aa4000039800000df0000000000000000000000000000000e00000000185de8000029a00000000000027a00299000000000000000003bc0000000000eec00003a5d7800d775c50c000000000000000000000000000d0e368d6348cf42002d8b5ed6b56d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013f000000000000000000000000000000000000000000000000000000034c003480000000000000000000000000000000000348000000000000276000000000000000000000000000038000006b0df00000000000000000000a800000000000000000000000000006440000000002e46b4000021e0000000000000000000000000000000000000190000000021c0021d00000000000000000000000000000089c00000000000000000000000000000000001212e8ea4759e000ef001627462a6dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9c0000000002eebb000002380032d0c0001000000000002ea0000000000000000000000000000000000000000000000000000000000000000000000e2000ddc0000000000000012b002490b7740e800,
0x100000af8000000000000000000000000000d8800000000033f00000000cfa74000000000000002abd1fbdc79a65f25a003a6c7ee500000a8d8200000150002f3841b429000000000000000000000000000000000880fc6c000000000000000000000000000000000000018c1c4d70000000000000000010042c0090a59000000033238bb0c62e1000000000000000000000000000000001120c8960000000000000002d461dcc0088a5c500000026436defc52e00000000000000f6ed0000000000000d98cc46000c3a150000000000000000030cb7c009bc0000000a90008506474c00cac009780097c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a300000000000018bc4400ce800000000008100000000000000000000000000000000000000000000000000000000000000389002056e8009a800000007dc7400000aec000000000000000000000000357d60000000000000000009f334000000031a00000001805fc00000008c31b00000000000039900043000004ec00a4c0024c68000000000000000000000000062000000aa0b154000000000000000000000000000000aa000003ad209f900000000000000052cdc0000000316000000037b78b970000000000000000000000000000009e40000149155530000000204000009e0d4a6000003109fc00000007a297000008bc0000000ee94e000000030d43000d6d052ac0000000c280000000000000000000000200004d000000008ddbf8b4004b40012c000e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e84008f0005ec0000000e410300000000000000000000000000000000000000000000000000000000000000000dd9cb704004f80000000a593c0000000000000000000000000000000000000000000000000000000001e0d2400001aa0000000277000000000063400000000000000000000ca6bb7e9cae8dbc005f53d0000000000000000000000000e4c00000001369f00000000000000000000000000000000000000001e98f000009000000000ef87bd2800002dc00158000009c00000000000000000000000000000000000000000001158e00000880000000000098d2c00002db51000000009c400000000000000000000d18a0000021300000000007700000000b66f500000000000000000000194003b000000003a073001b15d0008ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032f174007240000000002c70000000000000000000000000000000000000000000000000000000000000000000000a0c0000000000000000000000002561a4007140000000b2400b1400000000000000000000000000000000003630000000000000000000000000000d000000000000000000000000000005395e5000000002cf00000000000025850400944000000000000000000016b0700024400002ce00000002c30000000000000000000000000000000003e0028400000000000000000000000000000000000000000000000000000ac0000000000000000000000000000ceca728,
0x1000000000000000001d4000000000000000000000033b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002acc8afe00000000000000000000000000000000000000000000000000000000000000000001e9702fd00000000000000000000000000000000000000000000000000000000000000000001696d8000000000000000000000000000c940000000003240000000323000000000000000bf0000000000000000000000000000003010000000000c080000000c0000002ff00000499653d66c231f3000004bee9000000000000000d340000000000000000000000000008f5510000086da44811eb408e000000000000000000000000005ad3b4ad183a0d8320a0024490d9865d9665400000000000000000000000000000000000000000000000000000000000000000000000056d5a6759c66d9a56639d3a7bd3f50d468d60e8ca2f6a00295a536900281da381d9c00000000000000000001047d18a625136e38ee378c7bb067adea51b057e152c1291c0f09000000000000000575a3685a067d2e2e4b82dd373a612310e74c2cab2ecc666cd050000020708556a3eb83908b8400c01c00002b913c0f02800002ba0781109c00002080100600c000011c004000bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4000000000000000074000000000000000000000000000000000000000000000000028000000000000000005400000000000000000b06bf00000000008240000000000001600000000000000640000000000001440000000002b70240000000ad8000000000000000000001a00000000000000000000000000000016400000000000016c00000000000009800002bcad4000000000000000000d00000000000001480000000000000600000000ad07e00000000000001b00000002b30d80000000ac81200000002c02340000000000000017331c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d5be000002b800000002d8f700000000000000000000000000000000000000000000000000002820000000000000c20000025c0000000398f90000000000000000000000000002bd00000003640000000000000004e4f87400000000274000004e78de1000003b8000038b00000001428b0bb000001e000000000dc28000000000000000000000000000000000412894f000000000000000000000000000000000000010a591fb000000023f00000409dea1c000000027c000020f2166500000000000000000000000000000000000000ad5f91100000001af00000435dda38000000030400000571ddce00000001bb000006ca73a28000000030000000e520d6e00000000bf0000082ca400000000000b800001da16800000005d40000000b74c3b7800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e400000ce7158e8002bc1700000000000000000000000000000000000000000000000000000000000000378e140096c005c9bd57c0042420,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000361a15f1a2338000000000000000000000038f00000000000000000000000000000000000000000000000000000000000000286d1289cdc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d14009a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4a670000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4293967872 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4293967872

def c_Sw_m5s4_4293967872 : List ℕ := [0x150c1b521800100504a0030388a620c00906436900300712c6f809f6bb0bc000bc454a50c1b321700100504a0030388a620c00906436900300712c6f807b6bb0ec000bc454a50c1b111d0041b70a01b512b1b309f1b107b6f90380020011b915c00911d00504a54b0717a50c20b000a0af0637670e726600f2691a34130f34110f240f0f140d0f040b0ef26321526121025f20f25d20d26521695320b5d51215d715f5d80ea5e112a5f70ee5c81295c01285bc1275ba1268a620c7d90ba7db0ed7dc09c7e50c17fb08c7cc09e7c40c07c00bf7be0be3690031bb0050070020b512510a01546e20926b00e0b3009c710e364c02e63601462f01862c05062a00861f02561701761301a611035a26000cc72b1000bc45b93672c10e72e578f15e0b000a0af0637672180b3009c710e30005e05b92650b42162177660630ae00a0b10bb7820bd0b3009c710e30005d45b92630b421500a0b10bb0af0637821247671a60b3009c710e30005d45b92610b42102167660630ae00a0b10bb7821230b3009c710e30005d45b925f0b420f2e40b000a0af0637672157841220b3009c710e30005d65b925d0b420d04f41715a41515941904ec710e300041241040e40c40a2690b41a30041b715d1b509d1b30bc1b10ec6ba0eb0040010030e71b915c00911d1bb00500700250c09b869120000bc47673672c12670e700a0af1a50b10bb7871a778215b52d1a95281ad6da1aa6d721e1b80041b721a1b111d1b51a33651ac35f21d87b2e35d51215d80ea1b311f7d90ba7dc09c3611ab36321c10a01588503787321b0b508b46e2090b3009c710e362f01862a008a26000cc72b10003672c12671ba00911d0041b91aa1b721a1b51a31b311f1b111d6db1a90080010030e78691203660123652b236321036120f35f20d51c2e250e2e100504a8a620c3690031bb0050070025141a854b07152c1a751021950c09bbc502026600f26920b7762e076e2df7682de7a52dd2652182632172611a625f21625d2157861a576a2147660639142130ae00a0b12dc26b00e0b3009c710e30009535f65d95c95c15bd5bb5b90b420b2db6ca1a41b60041b111d1b311f1b51a30080010030e71bb0050070021b91a28690b9000bc451d50d36536236035e0042b22da6c21a11b40041b111d1b311f0080010030e71bb0050070021b91a01b70b88690e9000bc451550d36336035e0042100041b311e1b111d6bf2120080010030e71bb0050070021b70b71b919f1b50e886911c000bc451150d36135e00420f2d96bd2d80080011b00040030e71bb0050070021b919e1b70b61b52111b30e686919d000bc450f50d35f00420d2d73660123652d63632d53612d435f2d30008a636820c04f41715a41515941319c41119b40f19a40d19940b15841904ec710e30009152690b420b21046d2d246b2d14692d046720d46520c46320b4612092c02cfc710e347120fcc72b100046e20900c2b70492b90482bb0472b50462b30457bc02d10a00710704d98a2ce1050369872cd46821046b2cc46d2cb2bd013bc408a2bf198c1a0e32c12ca46f2c94612b24632b34652b44672b562f01862a00860f01147120f2c300b109006a26000cc72b1000c710e300c2b70492b90482bb0472b50462b30457bc02d10a0071050e59932c810720e97a2c72bd013bc408ac1a0e32c120d2bf19763601461f02560f0112c300b109006a26000cc72b1000c714672b500c2b70492b90482bb0472b50462b30457bc02d10a0071050b599b2c61070569722c52bd013bc408ac1a0e32c120c2bf19663e01c61701760f0112c300b109006a26000cc72b1000c714652b400c2b70492b90482bb0472b50462b30457bc02d10a0071050e59932c41070e496e2c32bd013bc408ac1a0e32c120b2bf19563601461301a60f0112c300b109006a26000cc72b1000c714632b300c2b70492b90482bb0472b50462b30457bc02d10a0071050369872c210720a96c2c12bd013bc408ac1a0e32c12092bf19462a00861103560f0112c300b109006a26000cc72b1000c714612b22c0a242bfa232be5de2bda272086322bca212bb5882ba0b22b91082b851c15700611bbc408a05c207c1a0e3c702b7a292b6a1f2b5a1d2b4a1b2b3a192b2a172b1000cc72b1,
0x12092bd20b2be0b3009c710e30005e85e05c95c15bd41721221020e2060b405f1b93140b000a0af31394431291d31159231056b30f7410c77180fa0b3009c710e30005e85c141720b0b405f2be30e91830d56730c0ae00a0b11bc93c1bb58a1b97391317140a20b3009c710e30005e05bd4172090b405f2bd30b91730a0ae00a0b11bc93c1bb41608d2691a346d2314130f34110f240f0f140d0f040b0ef9700c495320b5d80ea5e112a5f70ee5c81295c01285be2305bc1275ba1265b81622bf1647dc09c7e50c17fb08c7cc09e7c40c07c21ba7c00bf7be0be7bc02d0b512510a0152c02bd56530958122f58a1b956922e56207f05e3082bd2bc72e3077123067390f97161307111b820600d20f30520d30420b3032093022130102111b746e2090b3009c710e364c02e63601462f01861f02561701761507d61301a61103560f011a26000cc72b1000c1a3be3b52bc00c2b70492b90482bb0472b50462b30452bf1647bc02d10a22b60f0112c300ba26000cc72b10005805632c02bc05f2bd22b1040071070597bc07e7db22d2be00c2bb2b92b92b82b72b72b52b62b32b462c05060f0112c300b109006a26000cc72b10005805632c02bc10a22b0071050c61070597fb1b67bc0c554b22c50c06410b0f400812f35e0123653013673003632ff3612fe6f807b6bb0ec1b00041b92fd1b72fc1b32fb1b51b53690031bb005bc501364c02e60f011109006a26000cc72b10003be3b52bd2102072bc2fa3be0213bd2f93bb2f83b92f73b72f63b52f50008fc54b3c02bb2f46bd2f300815c3662b2000bc450e1b92ba2f27da22b1040071070f77de2f163105762c050109006a26000cc72b10002bb10a2b92f07d50a11060071050f87e52ef636014627019109006a26000cc72b10002b910a2b82ee7d50a11060071051b47ef2ed6401b3627019109006a26000cc72b10002b710a2b72ec7d11631060071051b47ef2eb6401b3623058109006a26000cc72b10002b510a2b62ea7df0f71060071050f67ed2e963e01c631057109006a26000cc72b10002b310a2b422a46c12e5a11612be00c2bd2e82b70492b90482bb0472b50462b30457fb08c7bc02d64c02e60f0112c300ba26000cc72b10009a946a4684664644624602c010b22a00a0b10c20af0637a407176709b54a03850d0720020010052b58692b43612b335f12f00920a26600f2691a34130f34110f240f0f140d0f040b0ef95320b25d20d26321526521625f20f2612103670e75d51215d715f5d80ea5e112a5f70ee5c81295c01285bc1275ba1265b81628a620c7d90ba7db0ed7dc09c7e50c17fb08c7cc09e7c40c07c00bf7be0be7bc02d3690030070026f807b6d81b26bb0ec0b512510a01546e20926b00e0b3009c710e364c02e63601462f01862c05062a00861f02561701761301a61103560f011a26000cc72b1000bc42c11b12b300a0af0630b10c276709b7a407150d0eb54a04a0b3009c710e30008a78686ba5f65b92670b40052b50123650b93630e900086936836636035e2b40010030720050eb50c09b7660630ae00a0b12b300700286911c0b3009c710e3000bc46d96ba5d65d45bd5b936135e2670b40082b322a46c12e5a11612be00c2c10ee2bd2292b70492b90482bb0472b50462b30457fb08c7bc02d10a0071071b19700c49a81b05be0f55f60c276c2287a407151222754a0380020010052e76f807b6c01af1b00048a620c1050361b70b71b50e81b30c31b92b23690031bb00536703752915b98701bbc50208841ab86e2267830bb46e20964c02e62a00861507d60f0112c300b109006a26000cc72b10006d95d65d43612670b10080062b322546c12e56c2242be00c2c12232b70492b90482bb0472b50462b30452bd0f47c61ae7bc02d10a00710720a96c2e69752225c32210ae00a0b10bb78215b7712201050365281ad51721f98701b6d707c6c416046e2090b3009c710e362a00861905161103560f0112c300b109006a26000cc72b10005d45bb2671b10b400920a01236119f3690033631a035f19e3651a2000bc43661b92b212d3640120090643690033610b73630b835f0b66bb15d000bc450c3661b721a00100504a0030388a620c00906436900300712c6f812b6bb09d000bc454a,
0x19721c396e16996c24e97a24d96a24c9a922a57f24b58124a58224958b2485721c256a24756624656424546c12e56224446519646319546119446b2434692424671972be00c2b50462b70492b90482bb0472b30457d90ba7db0ed7dc09c7e50c17cc09e7c40c07c00bf7be0be7bc02d2c10636e31376cc0652bd0f446e20926b00ec710e363601462f01862c05062a00862105a61f02561701761301a61103560f0112c300ba26000cc72b10001b710b0090c22410ae00a0b115e77924078e1c126600f2691a34130f34110f240f0f140d0f040b0ef95320b26521626121026321525f20f25d20d26b00e0b3009c710e30005f65e05d95d65d45cb5c95c15bd5bb5b953551e0b40c200a0b115e0af24178e1c17792405341c051f23f00812d3640123610b73630b835f0b66e31376cc0651b60041b50631b92b21b12b31b32123670e73690031bb005bc502026600f2691a34130f34110f240f0f140d0f040b0ef95320b5d80ea5ca3255c81295c22235c01285be2305bc1275ba12625f20f26321526121026521625d20d5b81620b51255e92375e112a5f70ee5d715f5d51217d90ba7db0ed7dc09c7e50c17ed1bd7fb08c7ce23e7cc09e7c61ae7c40c07c21ba7c00bf7be0be7bc02d26b00e0b3009c710e364c02e63e01c63601462f01862c05062a00862105a61f02561905161701761507d61301a61103560f011a26000cc72b10002c110b0630c20b000a0af0637a407176709b54a03850d0720020010052b58690b936401235f2118a620c3690030070023631363610e80092136f812b6bb09d0b3009c710e3000bc45f65e85c35bd5b93662671b50b40632210ae00a0b123977122079623a51721f53c23b6eb23d6c408f0b3009c710e30005e85c32671b50b400921321976a2145112120ae00a0b115e78e1c15341c00082136e30fc6be11e0b3009c710e3000bc45f65e05d65d45bf5bd5b93662671b30b42120123650b93630e98682b50040010032138a620c36900300700235f0e66bb0bc3610c3000bc45f65d65d45bd5b93662671b30b400821300a0b10c20af0637a407176709b54a03850d0726f809f6bb0bc0b3009c710e30008a75f65b92671b30b400321300c2bd0132bb2b92b92b82b72b72b52b62b32b42c1015bc408a2bf19846e2092c300bcc72b1000c1b10a1bc0071050271070597d901e7bc0c55290c950c0646d60c86bb0bc62a00860f011109006a26000cc72b10002bd1b310a0091bb0071050271070597d901e7bc0c52bc22b2c101510b1b95290c950c0640080c336001236732436532336332258122f3b623c05e02205b1338bf1bb35f0e66d60c86bb0bc1b20041b932172e3200591be3c101d05d0263690031bb0051b51683b52bc1b71bf71113446e20962a00860f011109006a26000cc72b1000c1abc45633be2102092061b01b902205b1330591be7111bc05f1642be00c2c11b98a620c2b70492b90482bb0472b50462b304521301005d0263690030070022bd0f47bc02d60f0112c300ba26000cc72b1000c1abc48be5805632102061b310b0091b900d20f16720d16620b1652091340007112122102061bc00100923b00504a00303853d23a54b0717972397a50c20b000a0af21391531f5631b941604f41523826600f2691a34130f34110f240f0f140d0f040b0ef25d20d95320b26321526521625f20f2612105d51215d715f5d80ea5e112a5e92375f70ee5c81295c01285bc1275ba1265b816221301005d0266f809f6eb0fb7d90ba7db0ed7dc09c7e50c17ed1bd7fb08c7cc09e7c40c07c00bf7be0be7bc02d0b512541904e26b00e0b3009c710e364c02e63e01c63601462f01862c05062a00861f02561701761301a61103560f011a26000cc72b1000c1a8be8a72c12102061b310b0061b931e0b000a0af31d93231c93531b58031a58331972f31805e02205b13373013571116720e1b90592360b3009c710e30008be5e85e05d95d65c95c15bd5634172122102060b405c1b900d20d16620b16520913471013305a02205f1b90592360008be5e85e05c95c15bd56341721221020e2060b405c1b90213bd2353bb2343b92333b72320008bf3c03be3b41bb1bc0b000a0af31793c1bb92531658a1b957331573908e72013220c00d,
0x133d54a1b67a51745f617305f26b7fa0c69a81723c101d21301005d026c1b1bc10b02d46e20964c02ea26000cc72b10002bd2691050b508c33c3b80213b733b3bf33a3bb26a8e626958a1c48ee3393bd03a3b502a8da13a05a02205f22e56823141404f40f1d540d1d49443380590675921c857e09046c08d2bf0637411ce7390f972d02971613020600d21133720f33679733541126893c17178f1c698c0cf5da0ce7883345e00685e805c9920e599a0b510400710710141310040b0a49700c497c0cd9300535be0f55ca0ff0b000a0af02898616a20d2672091d320b26677813976c1703c101d21301005d026c1b1bc10b02d46e20941904e0b3009c710e363e01c63601462105a109006a26000cc72b10007825d541626825d0b408a33373233205a02205908005f1d25851d159202f5a01d07df1cf7ec0f67fa0c610400710713874e1c77411ce05d026c1b1bc10b02d64c02e63e01c631057109006a26000cc72b100098d2bf2070633319243305c926597b2647cc16f46e20961f025a26000cc72b10005734172bf1050b104905b9731cd5c02637c40cc91c16e46e209617017a26000cc72b100056b4172bf1050b10480fe96f16d5bc0cb7c01cc9180fd46e20961301aa26000cc72b10005674172bf1050b104700d20b0c720f03220d08e2091312070f974008072c067738073213010c1b1bc10b02d00059358b57f2100590460071050f81070a37e50397be1cb5351ca50e2ba6e21c91b80041b512b1b70a01b107b6f922c1b31bb1bb00554a1b6bc501310b02d636014611035109006a26000cc72b10007fb2bd009045198c1a0e72be00c2b30452b50462b70492b90482bb04754a12c7bc02d2c10632bd01300611bbc408a60f0112c300ba26000cc72b100010b02d20a1b00041b30ee1b52131b90bb0b508b2660ef5d72575d82565c22225be32f5ba2535c82525b82515f71b098925098a24f5e12555e932e9742255c025497032d96c24e97a24d96a24c9a922a5d516a98709057f24b58124a5822499931c458b24899b1c859332c5a11615721c256c2249721c356a24756832b5bc1c596e16956624656424546c12e56224446519646319546119446b2434692424671972be00c2bd0f40080010030386f80ea7d90ba7db0ed7dc09c7e50c17ed1bd7fb08c7cc09e7c61ae7c40c07c21ba7c00bf7be0be1b70c200504a54b0e7c1b08a2b30452b50462b70492b90482bb0478a620c7bc02d2c10633690031bb00500700246e20964c02e63e01c63601462f01862c05062a00861f02561905161701761507d61301a61103560f0112c300ba26000cc72b1000bc410b08a1a50ae00a0b10bb7871a778215b52d1a95281ad6da1aa6d721e0b508b0b3009c710e30005d95d42671b90090bb25c5721c22be00c2bd0f400800100303800504a6f80ea8a620c1b70c23690031bb005bc511b00712c54b0e7c1b20726800f26109176f25b25f06625d1c678e25a26516b7842592630ca77725805d32a0b40ef2b50462b70492b90482bb0472b30457cc09e7bc02d2c106310a00710503610704d98701b98a05246e20926b00ec710e362f01862a00861f02560f0112c300b109006a26000cc72b10005f65e05d95d65d45c95c15bd5bb5b95a02660ef04f41715a41515941319c41119b40f19a40d19940b15826800f26521626121026321525f20f25d20d41904e26b00ec710e30005f65e05d95d65d45c95c15bd5bb5b92660b40ef1ab88503736621236011f0b508b000bc45f65e05d65d45bf5bd5b92671b30090ee3291b80041b512b1b309f1b107b0006f81ba1b60ea0c200800100303800504a54b0e78a620cc1b08a3690030070026f80a0000bc41b710b0c200d21116c20f26220d26120b26020925f2071c774f25e05802205f16405b25d5a11612be00c2bd2292b50462b70492b90482bb0472b30458fc2bb7fb08c7bc02d2c10633c101d21301005d02664c02e60f0112c300ba26000cc72b1000c1a54b10b0e700f26109125f06625d1c626516b26925c2630ca26708b76f25b78e25a7842597772580b40c25ca32897c3275743265341c051f23f7ce23e5d516a5d72575d82565e12555c02545bc1c55ba2535c82525b82515f71b098709098925098a24f9931c4,
0x162f01862a00861301a2c300b109006a26000cc72b100078256741641526805b0f035d3be0213bb35c3b935b8c235a7150f22093593b73587353578e33565113553b53545873539190cb5bd0fe96f16d7c01cc8e127b20f1353bd1805851d173117e8df17f7df1cf2070635830a73c101dc1b1bc10b02d46e20963105761301aa26000cc72b100098d7e07dc5674152bf2101050b105b0f335220c00d20b351213010c1b1bc10b02d00071521020e2082060f235040a04f40d34f40f34e41334d41523841127a41904ec710e30004162670b40f107250c2186bb09d1b40041b70a01b309f1b107b6f903800200100504a8a620c1b90c03690031bb00500700200908bbc502054b07126600f25d1222651e42630bd26112425f12378517b7971e37a51747831815d61405e805c5f61735d401b98814199a0b59a81729860361040071070ef26934c10b02d46e20926b00ec710e364c02e63e01c62c05062a008109006a26000cc72b10005674160b505b0f008d46d1692bf0ee96f0e4c1b1bc10b02d61301aa26000cc72b100056741626810705b0ef1033be02121000d3b52792071063bd18020f1353b71422090a23bb06a3b907420d10520b09305f27871d0548c927771b0d38df17f73117e8c31047150aa8d70a972902b56f03c56d0a85830a75671cc57b03b7c917d7c71dc7dd1e27c10827d50a13c101d213010c1b1bc10b02d62f01862701961b03361905161301aa26000cc72b10002bf10705b0ee00c2bd01e2bf0477d80271040071070e496e0fe5bc0cb9180fd2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20962a00861301a2c300b109006a26000cc72b10005675284170b10ed00d20b0932090a620d13220f03220702972902b7250817211e172c13a05a0220590928db06921110321301005d026c1b1bc10b02d00058257f57a5765745725283bf05e0ea34b52c27600400100317c52801e7dd1e07d802710400710704d98a0520070025d80babc501388827588503710b02d46e20962f01862a008109006a26000cc72b10005d53672bd2650b40b10080e700710705610514197205b9891405c013f5d717b0b400a0af0280b10f578412278302376f1d676c17010b02d46e2090b3009c710e362c050617017109006a26000cc72b10005d55be5bc25d0c20123650d23610d136313e89013d89817a53403953c03f7e40f87ec0f61040071070f77de17852e1df0040010030c23670c16c01af35f12f369003007002bc50136eb1de6e32746dc1776d707c6cc2736c416010b02d63e01c636014631057109006a26000cc72b10002bd1b10080c122636001236321c86f22787334a5131767c32723651ac87b34951f1795170a57cf1dd7c71dc1060071050273690037d901ebc501352913c10b02d62a00862105a61905161507d109006a26000cc72b10006d66cd6c56c136635e2bd0030c234852f1787df0f71060071050277d901e52913c0020010050c188a3476dc1776d707c88503710b02d63105762a008109006a26000cc72b10003672bd1b10080060c10071050271072727d901e7c21765292715120d06d707c6c01af10b02d62a00861507d109006a26000cc72b10008842bd1b10050c115c3660123651a23631a036119f35f19e369003000bc41b90080c023d6ea1020020010052706c21a100053d5141b50080060bf00100313b0051db6e30fc6be11e0005355101b30080060be00100313b00526f6e31376ca1a400053551c1b70080060bb3467863450b000a0af0287830240b3009c710e30005d85d52650b40ba08a7830230005d541626825d0b408a00d20b0c72091752071ce20d34420f343213010c1b1bc10b02d00074141626826121009e3423be0213bd2353bb2343b92333b72323b53418be13305a0220591be56234071109c05f26b76626e5b91da50d0c596b1d97bd05910600710508c26800f26133f78833e26526d2631d825f1d725d1d63c101d05d026c1b1bc10b02d46e20926b00ec710e360f011109006a26000cc72b100076f5da2bd2660b509c00d21126c20f16720d16620b1652091342071b8213010c1b1bc10b02d00071150c09c26220e00d20d26120b26020925f2071c721116c74f25e05802205b25d8fc2bb5a1,
0x1c710e363e01c63827f63601463105762f01862701961f02561b03361905161701761507d61301a61103560f011a26000cc72b100076f5d557f56a2bd10708c0213bf0693bd03a3c101dc1b1bc10b02d0008db5283ba3b83b63b409b37121000d20f37020736f71827e05e02205906720d05e20b08320909472d08c21301005d026c1b1bc10b02d000bc458d57f56a5285141b705a08c0213bb1ea3b91e93b714520c00d2091bf20b1e83bf0693bd03a3b502a8da09205802205f04221105d20f0322070293c101d21301005d026c1b1bc10b02d000bc472d58d57f5281b705a08c1a11b40041b71a41b90c00091436c32706cb26f1bb005bc511b1b11771b311e0071576dd1df6bf1db00052e51c51451036800508b09c2671a876e13f5c105b5151075db0cf9730567c507698d13810600710508c2680712bc00c2bf08b2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e2096310576170172c300b109006a26000cc72b10000b507112657e0415d401b7d802798603610400710705697205b5c013f76f27d56b0cc7c512726807110b02d46e20962a008617017109006a26000cc72b10002bf0b508b0123671203650b93630e936111c35f19d8680eb00400100307250c09b6bb09d1b90c000908b3690031bb005007002bc502026600f2611a626526d25d1d676626e2631d825f1d776e13f5c105b5b91da97305696b1d910600710507110b02d46e20926b00ec710e361701760f011109006a26000cc72b10002680b507115d1b60041b509d1b30bc1b10ec0006bb1ba1b809d0123671203650b93630e936111c8680eb35f12f6bb0ec1b00041b71831b51441b30c86d736e3690031bb0051b90c0000bc452850d00800507b07250c2186bb09d1b40041b309f1b107b1b70a06f903800200100504a54b0717a51748a620c1b90c03690031bb00500700200908bbc502026600f25d1222651e426112425f1235f617378517b7971e32630bd7831819a81725d61405e805c5d401b98814199a0b598603646e20926b00ec710e364c02e63e01c62c05062a008a26000cc72b10002681050b507107250c2186bb09d1b40041b70a01b309f1b107b6f903800200100504a8a620c1b90c03690031bb00500700254b07100908bbc502026600f25d1222651e42630bd26112425f12326912678517b7971e37a517478318157e0415d61405e805c5f61735d401b7d802798814199a0b59a817298603610400710707610b02d46e20926b00ec710e364c02e63e01c62c05062a008617017109006a26000cc72b10007c52bf0b512736d7831810b40f30005d557f26912602205b1e705f10b7180fa7150f220a00d20912521301005d026c1b1bc10b02d00056a56621020e20c20605812536c71827e05e02205b0aa7140a205d026c1b1bc10b02d00056a56620905812500c2bf0cc2bd09c56a27d76e13f0b40f326800f26727a25f0d825d1392630342610d777b0d677910a77f06b5cd0ab5cb0cd5d103d5c105b5db0cf97f10997d1019830409730567c507698d1381060071050e59930685e110893d26892836b92636a26518292c1e62bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00ec710e363601463105762701962305862105a6170172c300b109006a26000cc72b10004110af12115826800f26536926336826136725f36626b00ec710e300040b26625c11f0041b715d1b509d6ba06450d0c57bd0591060071050c61b327c1b11e57fb0456c21430080f41b92ba1bb00551d0d551107550f1cb53403953c03f515107bc501310b02d64c02e60f011109006a26000cc72b10007ed7e57cc7c47c07be2bd0f40041b30be1b70bb1b50bf1bb005007157bc50131b10c100053d53551c5145102bd1b80080f415941404f41319c41119b40f19a40d19941715a40b15841904ec710e30002690b40f33659193645bc1c55110757c116d96e16946c08d2bc00c2bf0f37e136398e3625dc36121136078a35f76b35e7dd1e098c0cf98a0525da0ce5d80ba7880d426400f0b000a25d08a2670f10b50f00af0285d401b9860361040072630bd26112425f1231070efc1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00e0b3009c710e3633208,
0x110997d1017cd0849830409730567c50767c10827bf0a33bf0693bd03a3b502a2690f30b50713c101d213010c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00ec710e363e01c63601462f01862a00862701962305862105a61f02561701761301a6110352c300ba26000cc72b10008db57f5284171070af05b0ec00d21111220f1ed3b60213b90743bb18620714b8d70a98d114a7230db57b03057518592d06b92710a77e03477810f26200f25f0af7960165e805c99a0ad7ed0f47e40969930685e109b20d05e20b08320909426109126708625d02372d09c76f08c7820282650ba5d401b9860777d901e2bc00c5d90525cb0cd5d103d3bf0693bd03a3b502a2bf0ee98b04d97d1017cd0849830407c50767c10827bf0a32690f30b50713c101d213010c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00ec710e363e01c63601462f01862a00862701962105a61f02561701761301a6110352c300ba26000cc72b10008db57f56a5284171070af05b0ec00f26708625f04326303425d0b226109178205377303177f03e77106076f0da0b000a0af06c93104b41608d2650ba46d0905d401b5d90525c505f5d103d5c30d95c105b9860772bf0ee98b04d9770ac98304097510c9730567d90bc2690f30b5071c1b1bc10b02d46e20926b00e0b3009c710e362f01862a00862701961b033619051617017a26000cc72b100072c57e52810705b0c200c2bd01e2bf0412bb2b92b92b82b72b72b52b62b32b42c101510b02d46e2092c300bcc72b10007d957e5280bc05f5c411197711092006d7c803c56e1488ca1843b80213bb37b8cf37a5730492be00c2bd01e7d802710400710709f3b71428c31045670ed3bf0693bd03a3b502a3c101dc1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20962a00861b0332c300b109006a26000cc72b10008db5284170b105b09f0213bb06a3b90748d70a957b0303b714292d0878c31045d103d5670ed3bf0693bd03a3b502a9830403c101dc1b1bc10b02d46e209627019a26000cc72b10008db5284171070b105b09f00d20d1052090a272902b7150aa57b0305670ed4160f126600f25f04326303477303177f03e92d0870b000a0af09c25d0c220b0fa7191e75bf0c49711b12650ba5d90525c505f5d103d5bd0fe26109198b04d9770ac98304096f0e476f08c21105d20f0322070292690f30b5071213010c1b1bc10b02d46e20926b00e0b3009c710e362f01862701961b03361507d61301aa26000cc72b100072d5d557f56a5282bd10705b09c00d2090a620d1497250817230db5770b15751859290d692710a77a0b077810f41604f26200f40f1d540d1d425f0af9440ae7960165e805c99a0ad7ed0f47e40969930685e109b5cd0ab5cb0cd4151ec41310040b0a426708626502425d02321105d20f03220702997f10997d1017cd0847c50767c10827bf0a393006c7820284111212690f30b5071213010c1b1bc10b02d46e20941904e26b00ec710e363e01c63601462305862105a61f02561701761301a611035a26000cc72b100072d5d55282bd26020a1070af05b09c00f26708626306f25f06678202878e01f2690f30b507126b00ec710e30005e15d552826426025c0af09b00d21105d20f03272c13a8db09b3b52793b73798c92773bb06a20d1053b918420906e20710620b0fa8d70a972902b8cb14871d05471b0d37191e705a08c58c37893e3775e22829942817e73765373756e537452917c88503736621a1b60041b30fb6ea1021b50bf0020011b10c10090646bb09d1b92ba57b03056f06d56d10e41604f4151eb53537391f37250f1cb93c1085e006899209653c03f7e50f47ec0ad99b05c40f1475e901692d06b92109540d28079708577e0d777214677010d26000f2671a82631d825f1d741310040b0a493006c4111210ae00a2650ba0b10da25d0c200508b3690031bb0050070025d90525c505f5d103d5c30d95c105b5bf0c45bd0fe52f17851d0d551510751107550d0c5bc501398b04d7df0f77cd0849770ac98304097510c9730567c50769711b196f0e47c10827bf0a37bd0592690f30b5071213010c1b1bc10b02d46e20941904e26b00e0b3009,
0x11050272610c27d90bc2690f30b507110b02d46e20926b00ec710e362f01862a00862701961b033619051109006a26000cc72b100057e5280b107b04a2bd01e7d80271040071070597bc07e56207f71107221103810b02d62a00860f011109006a26000cc72b100072c5282bf05f04a16720e00d20d16620b1652091342071b8213010c1b1bc10b02d00071121007237e71c27856f03c7c911097605f5c403177204325e00f25d08a2670f12650d42630344170307890ce2610c277f03e92d0870b000a5d103d0af0ec98314e52928f7d403b5db0cf3be2bc8db02a57a18798d0633b415072914f20600d20f11374118a59202f5d401b7ec0f698603610400710705920d05e20b0832090947bc07e2690f30b5071213010c1b1bc10b02d46e20926b00e0b3009c710e363e01c62a00862701961b03360f011109006a26000cc72b100072c5632bf2bc21005f04a07200200100507b50c26c71007f56307e7bd0591060071050c67fb1d05a11d26bb09d1b90c00091f274e03805e1033be0213b51b71bb005007002bc528e3b91883bb1893bd1f33b71123c101dc1b1bc10b02d64c02e60f011109006a26000cc72b10005282bf2110380a01b60041b52181b32171b111d6f903850d07200200100504a8a620c54b16c6bb09d1b90c00091f205e1033be0213690031bb0053bd1f33b71123b51b7bc528e3bb1893b91883c101dc1b1bc10b02d00074e2110060380041b52181b32171b111d1b70a050d0726f90380020016bb09d00504a1b90c054b16c0091f221000d20f1f120714f74f1d272818705e02205906720d05e20b08320909472d1228a620c3690031bb005bc511b05b0c200737d56f03c56b0cc58a02c59202f5a01d057b03b2be00c2bd01e57e0bc7d514e7c91107c51cd7d80277e40f87ec0f67fa0c610400710705698203d97605f97205b5d003e5c40315c00da77e0d777214676e09121301005d026c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20964c02e63e01c63601462a00862701961b0336170172c300b109006a26000cc72b10005282610b10c202205904605f04221105d05d026c1b1bc10b02d00072d59358b57f52805a12200d20d10520b0b320906e21105d20f03220702972902b71d05472c09f213010c1b1bc10b02d00057a56e56a52805b0c20d371a10656d0a820600d7c728d20f1139740d974109e5c20602111f077010d26000f26312226512425d08a25f1232670f141709f8da13a2be00c0b000a2bd01e57e0bc5d401b0af0ec7d80279860361040071070c220d05e20b0832090942690f30b5071213010c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00e0b3009c710e362a0086190512c300b109006a26000cc72b100072c52805b09f04f4151ec40b11f93005325d08a2670f141328c41118240f28b40d28a7830242690f30b507141904ec710e30005d55284162650b112437c76d0f55bf0c49712897c21ef56814d71613020600d20f2882112872690f30b5071213010c1b1bc10b02d46e20961507da26000cc72b10004162bf25f20c20a2081050b105b12314c5740db7cf28672214b97c0cd20600d5ca0ff20f28521128477810f2690f30b5071213010c1b1bc10b02d46e20962105aa26000cc72b10004162bf26320c20a2081050b105b12209b26108526502425d0237960167820285e00685e805c5d401b9920e599a0b598603646e20963e01c63601462a008a26000cc72b10005281050af0ec0ec0ae00a0b109f4161228da13a57e0c20b50710b3009c710e300072c52810705b0c20213bb06a3b90748d70a957b2833b714246c08d8c31049830402bf0ee3bf0693bd03a3b502a5670ef2690f30b50713c101dc1b1bc10b02d627019a26000cc72b10008db52841610705b12200d21111220f1ed3b60213b907420b0932090a63bb18620d14920714b8d70a972902b7250818d114a7230db57b0305770b157518592d06b9290d692710a77e03477a0b077810f26200f25f0af7960165e805c99a0ad7ed0f47e40969930685e109b26109176f1ee91c16e56a0ec26708625d0237820282650ba5d401b9860777d901e2bc00c5d90525cd0ab5cb0cd5d103d5c105b2bf0ee98b04d97f,
0x17c50767c10827bf0a31060071050ec0ae00a0b104a2690f30b5071c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00e0b3009c710e363e01c63601462f01862a00862701962305861f02561701761301a6110352c300b109006a26000cc72b100052805b06900c2bf03b2bd01e7d514e7d802710400710704098203d5d008792c03057a02b72807b2090a27150aa5670ed41606921105d20f03220702972c09f05a04a2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20962a0086270192c300b109006a26000cc72b10005280b104a18226400f41004f25f04340f14740d1fb7730319211115c505f9771107c803c4131002be00c9300532bd01e5d401b7d80279860361040071070ef40b11f4150f02630bd78306956e0545660aa25d1d371c06e7140a22080a02610c205a04a2670f12690f30b5071c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20941904e26b00ec710e362a00861b0332c300b109006a26000cc72b10005284160b10690a05d401b98603610400710711b57a02b72807b21105d20f03220702972c09f05a04a10b02d46e20962a008109006a26000cc72b10005284162080b10a028346c08d2bf0ee9830402690f30b5071c1b1bc10b02d627019a26000cc72b100057b41610705b11b0885760817d11fa72411497e0ab20c00d5cc07020b29177a0d825e00f26512426303477f03e5d103d98314e7d403b57a02b72807b2be00c21105d20f0322070292bd01e72c09f2610c22670f105a04a7d802725d08a2690f30b5071213010c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00ec710e362a0086270196230582c300ba26000cc72b10005d55284162081050b10a000d20d10520b093213010c1b1bc10b02d00072821020e20820607b00f2630b025f04377b0707730315cd0ab5c505f97f1fa9771107d00887c803c2610c22be00c57608156e0540b000a2bd01e7240a671c06e0af0ec7d80272080f210400721105d2070291070ef72c09f5660aa20f1f426708626502425d0232690f30b50712bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00e0b3009c710e362a00862305861b0332c300b109006a26000cc72b100078371552841605b06906a3ba0218d71533b91f73b715172809320a00d20912257b0305770b156f06d4160f126600f25f04326303425d0b22650d492918b92111177303177f03e92d0877710607890ce5cd0ab5c505f5d103d5c30d95db0cf97f1099770ac98304097510c98d13810600710511b3bf06958b0a020d11d3bd03a3b502a8da09205802205f04257e07b21105d20f03220702972c04a2610c22690f30b50713c101d21301005d026c1b1bc10b02d46e20926b00ec710e363105762701962305861b033619051109006a26000cc72b10005280b105a04a0213bb1f93b91848d31f88cb1523bf0693bd03a3b502a3b72907240a671c06e3c101dc1b1bc10b02d0008db57656e52820905e0591220213bf0693bd03a3b502a3bb1ea3b91e93b71453c101dc1b1bc10b02d0008db52820d05e11d00c2bd01e2bf02c7d80277e40f82bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20963601462a0082c300ba26000cc72b100058a52810511b26a3ba0213b91f73b715120a00d20d08e2091313bf0693bd03a3b502a7380738e61f63c101d213010c1b1bc10b02d0008db58b52821020e20605e0590a000d20714f2111f520f1f472818771410b57b0305670ed4160f126600f25f04326303425d0b22650ba77303177f03e92d0877710605d401b5d90525c505f5d103d5c30d951107598607798b04d9770ac98304097510c7c10821060071050277d901e2bc00c2bf04a05e0220590672610c257e07b20d05e20b0832090942690f30b507121301005d026c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00ec710e362f01862a00862701961b03361905161301a2c300b109006a26000cc72b100072c5280b105a04a05393104b7830864160f126600f25f04326303425d0b22650ba77303177f03e7710605d401b5d90525c505f5d103d5c30d998607798b04d9770ac98304097510c106007,
0x11363620121b40043650d23610d11b30fc36703735f0de1b107c8902956e213b88417c6d613c00205d3690031bb0050070021b90c052801e000bc49188e973b5355185165142bc2661b600805d0041b30611b508f1b11606c70446c50970040010009188e973b5185165142bc2661ba1b81b600800600205d00100313b0090c900504c6e31376d61836d20dd52801e0005355245141b700604a3816c21430080c0000bc45141b90380bf0090c96d614452801e00053d5141b500603501e0ae00a0b104a0b50710b3009c710e300052801e00d20d14520b1513b60213bb06a3b90748d715372807b2091223bf0ea3bd03a3b502a20f0322070298da09272c06705802205f07f71107221103857514c5830a757708857316f56f03c57b03b56307e2be00c2bd01e57e0bc7cf1dd7dd1e205b0697d807798701b5d50357d11637cd0847c917d7d50a17bd0591060071050ec3c101d21301005d026c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20962f01862a00862701962305862105a61f02561b03360f0112c300b109006a26000cc72b10005280af01e00f26114625f04377309526329492014740e04f40d05d4151ec2670f14170355c505f9770ac41310040b0a426502425d02310600793006c7820281050ec4111210ae00a0b104a2690f30b507110b02d46e20941904e26b00e0b3009c710e361b033109006a26000cc72b10005d552803528026000f25f3802632932690f30b507126b00ec710e300040d26626425c05d01b5d506c98607793104b7d90bc57f0351060071050ec0ae00a0b104a0b507110b02d46e2090b3009c710e362a008109006a26000cc72b100052841703500d20d14520b1513b60213bb06a3b90748d715372807b2091223bd03a20f0322070293b52bc8da09272c0673bf0ea05802205f07f7110725830a757514c57708857316f56f03c57b03b56307e2110382be00c2bd0357d11637cf1dd7cd0847c917d7dd1e27d50a17bd0591060071050ec0ae00a0b104a05b0690b50713c101d21301005d026c1b1bc2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e2090b3009c710e362f01862701962305862105a61f02561b03360f0112c300b109006a26000cc72b100057f52841703516e91d1ee56a08c76e09126000f26306f25f06678e01f5e00689920967e50f42670867ec0ad99b05c5e90ae94515459305d7bf0a357b09b57e04b25d0232650ba93006c7820285d401b5d90525c105b5250dc98607798b04d7cd0849730567c50767c10827d50a11060070ae00a1050270b104a7d901e2690f30b507110b02d46e20926b00e0b3009c710e363e01c63601462f01862a00862701961f02561701761301a611035109006a26000cc72b10005284172bd0350213bf1033b91883bb1893b711221000d2091753bd03a3b502a20f0322070297400808da09272c06705802205f18720d10520b09372905d05b0693c101d21301005d026c1b1bc10b02d00059357f57a52852405d00d20d05e20b08372d04205e02205905d21137f20f1f120714f05b0692091fc21301005d026c1b1bc10b02d00072959357f57a52852405d11d20c00d21105d20b0c705f04220f1f12091fc20714f7400808da09272c067213010c1b1bc10b02d00072959357f57a52805905d0f47ec0ad7e409699b05c9930685e90165e101f7970af78f06625e00f26708625d0232650ba7820285d401b9860772630342610d77d901e77f06b2bc00c5d90525d103d2bf03b98b04d7cd0849830407c50767c10827bf0a37d50a11060071050ec0ae00a0b104a92c0302690f30b50712bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20926b00e0b3009c710e363e01c63601462f01862a00862701961f02561701761301a6110352c300b109006a26000cc72b100057b52841709b07b2090a672902b72508157b0305770b192d06b9290d677e03477a0b026200f25f0af7960165e805c99a0ad7ed0f47e40969930685e109b26109176f1ee91c16e41608d46d1c356a09c21105d57e29220f03220702972c09f26708625d0232650ba7820285d401b9860777d901e2bc00c5d90525cd0ab5d103d5c105b2bf0ee98b04d97f1097cd084983040973056,
0x102ac1b1bc10b02d0003b520f0ef1eac1b1bc10b02d0003bb20d05e0ed1e9c1b1bc10b02d0003b920d0ec145c1b1bc10b02d0003b720d0ea1f7c1b1bc10b02d0003b920b05e0e5151c1b1bc10b02d0003b720b0c6290c1b1bc10b02d0003b720905e02e0c664c02ea26000cc72b10007fa1050001b46401b3a26000cc72b10007ee1050ad0ad63e01ca26000cc72b100099a7ec10701c0b563e01ca26000cc72b100099a1050b50f663e01ca26000cc72b10007ec105096096636014a26000cc72b10009927e41070140e5636014a26000cc72b10009921050e40f8636014a26000cc72b10007e41050d9138631057a26000cc72b100098d1070570f7631057a26000cc72b10007df1070cf1cf631057a26000cc72b100098d7df10504d04d62f018a26000cc72b100098b1070181e062f018a26000cc72b100098b7dd10507738a62c050a26000cc72b10009887da10705014162c050a26000cc72b100098810504007762a008a26000cc72b10009867d810700803662a008a26000cc72b100098610503602762a008a26000cc72b10007d8105027040627019a26000cc72b10009831070190a1627019a26000cc72b10007d51070a114e627019a26000cc72b10009837d51050cd109623058a26000cc72b100097f107058163623058a26000cc72b10007d11070c91fa623058a26000cc72b100097f7d11050c410162105aa26000cc72b100097d10705a28662105aa26000cc72b100097d7cf1050c220e61f025a26000cc72b100097b10702508461f025a26000cc72b10007cd10708426461f025a26000cc72b100097b7cd1050ac0ac61b033a26000cc72b100097710703317d61b033a26000cc72b10007c91070bf11061b033a26000cc72b10009777c91050bd10c619051a26000cc72b10009751070511dc619051a26000cc72b10007c71070bc28d619051a26000cc72b10009757c7105056056617017a26000cc72b1000973107017076617017a26000cc72b10007c51070761cd617017a26000cc72b10009737c51050ab28961507da26000cc72b10009717c310507d0e461301aa26000cc72b100096f10701a08261301aa26000cc72b10007c110708216d61301aa26000cc72b100096f7c11050a31d960f011a26000cc72b100096b10701105960f011a26000cc72b10007bd1070590c952801e0006d700901e27152801e0008846d60050a017c52801e00088400309f13c52801e0006d600309c05c46e20900099b5e805c06846e2090009935e00680cf46e20900098c5db09b05246e20900098a5d905214046e2090009895d609116a46e2090009865d508c01b46e2090009875d401b03d46e2090009825d103d0ab46e20900097e5cd05f0cd46e20900097c5cb05b26546e20900097a5c904f05f46e2090009765c504e0d946e2090009745c302605b46e2090009725c10210c446e2090009705bf01d0fe46e20900096e5bd0151da46e20900096a5b901028f52801e0008da3bf00f38952801e00072c21100e04f41904ec710e300041641441241040e40c40a00d0213c101dc1b1bc10b02d0003be3bc3ba3b83b63b400c00c2bb2b92b92b82b72b72b52b62b32b42c101510b02d46e2092c300bcc72b10002be2bc00b00f2690f30b507126b00ec710e300026626426226025e25c00a00d213010c1b1bc10b02d00021020e20c20a20820600700710b02d109006cc72b100010610400600a0b50710b3009c710e30000b00ae00902205d026c1b1bc10b02d00005e05a0580220010031020090c90050446eb0fb6d60c86c606152801e00053d5185141b30060861606c509700400100313c6d707c52801e0005161b100800606927c1b20041b11e50006c31ba1b81b61b405d0041b11e51b51441b30c86c21436d70c900805d8e838858c3877e628191938699528241204f4153855e33849313831b704a7913827820bd5341fd8e61f658a02c7e40961060079930681b90381bb0050070021050365e101fbc51552670f12be00c41112198701b78f06f52801e0b50712bb2b92b92b82b72b72b52b62b32b42c101510b02d46e20941904ec710e363827f63601462a0082c300b109006a26000cc72b100073b5d452451851651441640e40c40a3bf2bc2630af05904a,
0x10ae79601693c10878e01f5e805c5e006899a01c9920147ed02f7e502c59308058b0738cb1527411757391317240a671c06e20807b72904a57708856f03c5db09b7d10c97c90bf98d05710600610503698701b2be00b4111210005d457a3bc3b42bc21020e2060af05e05902e0041b52a11b32a01b11b21b91c96d918c6e31ca0080c81bb005000bc453552e52b5205181b60020c80041b51151b30981b107c6c70446cf0796d609c0040011bb0050070021b90c0000bc453552e5205181b60080020c801236529f36703735f0de88129e88409f00200100504c3631363610e86d20891b40041b30c81b107c6d609c1b90c000901e1b70bb51d3978cf3965341eb52f29d41400d93729c4130e340f11b40d1127880d426400a25d12626109e74039557316f2670f126306f25f0664170e040b29b78e01f93c1085e00683690031bb0050070029920145251ffbc51557e502c52129a3be00c58b0738d31f83b70ea73908e72411472013220c00720b04a2091fc5770885db09b7d10c97cd08498d0571060061050363bb06a3b90742be00b41112198701b8d71530007295d457a3bc3b42bc21020e2060af05904a13b0020010050796e30fc6ce0980005355201b30080060c81df6dc17700400100309c1b00041b51441b30c80006d652e1ba1b81b600800609c3941b80041b13931b51441b30c86d701e6d23920005241ba1b600901e0bb00715700901e6d618300053551c1b70bb03736601288409f36512d00200100901e00504c3610b73630b835f0b66d61836d20dd1b605d1b30861b503553c20041400d4130e326400a26304a40f1d540d1d440b39125d12273a3901b90382670f15190df51729951529841715426108525f0af8cb1528c92978c72969440ae79601656f03c56d0a856b0cc5e805c7c90bf7c70bc7c50763690031bb00500700299a01c1060065251ffbc51557ed02f1050363be00c5930802be00b41112198701b3bb06a3b90743b70c67410c771c0b371a1fe7180fa0008d65d43bc3b42bc20b0af05904a1436c305d0080691b00040005165141ba1b81b61b41b200605d0090b10ce0af0287880d47830240005da5d52650f30041b70dd1b30611b508f6d304c6c70446c50975250dc5190785170a57d50cd7c90bd7c705698203d97604e9740265d003e5c40315c20600040010b00090031340af0161b10c11b90c03690031bb00500700253403953c03f5e805c009045bc50137e40d97ec09699a0b57fa00079708577e0d777214677010d0002bd2611050f00f02690f30b507100078256741641505b07138f89913e3620123650d23610d189029536703735f0de88409f00053d5353680031340f10b50710004162670f10e70b50710005d53672bd2650b10080e70ba0b50710005d85d52650ba08a2690f30b50710005d541625d08a09e2690f30b507100074141626121009e1b9c1b1bc10b02d000bc45633be2102092061b002d2bcc1b1bc10b02d0003be3b51332842690f30b5071c1b1bc10b02d00041626321112e1f02690f30b5071c1b1bc10b02d00041626121112c2872690f30b5071c1b1bc10b02d00041625f21112b38e2690f30b5071c1b1bc10b02d0004164153bf26520f05b12a2852690f30b5071c1b1bc10b02d00041626320f12909e7401132111f02690f30b5071c1b1bc10b02d00041626120f1282882690f30b5071c1b1bc10b02d00041625f20f1272672690f30b5071c1b1bc10b02d00041625d20d1262912690f30b5071c1b1bc10b02d00041625f20b1242662690f30b5071c1b1bc10b02d00041625d20b1221d32690f30b5071c1b1bc10b02d00041625d20911f08d2690f30b5071c1b1bc10b02d00046c4162be08d28c0b5071c710e30004132650e3182c710e300041126511d28bc710e300040f26511b28ac710e300040d265112294c710e300040f263110293c710e300040d26310c103c1b1bc10b02d0003bf21105e1031f3c1b1bc10b02d0003bd211109189c1b1bc10b02d0003bb211105188c1b1bc10b02d0003b9211101112c1b1bc10b02d0003b72110fe38dc1b1bc10b02d0003bd20f05e0f838cc1b1bc10b02d0003bb20f0f738bc1b1bc10b02d0003b920f0f61edc1b1bc10b02d0003b720f0f400f3be2bc8db,
0x15c504e5bd01597f0c49770bd96f0a37d00997c80787c00755200795180445100be6ce0986c60611b20041b508f6c50975170a57c70569740265c20b491e10e56c2031b70656cd07a51f1933be02d8d12a83b623c71b39e20802e26502425d02378205393104b00400141608d0031341b10c11b90c02bf04153403953c03f00904546d0902610f07d80277e40d97ec0967fa00056207f57f0422070293690031bb00500700210400671107272c036bc501310705098608c5d40080002bd2100b105f02d0219730ab5c00da7c410776e1925140351b40041b71166cf0795210997d10c497e05f5cc18b9280b15762a726600a26306f25f06678e17193d0e058b20473839d72539c20a00720d08250d0eb86902e1b30be5110757c10a396e0155bc0cb9180fd56610b7150f226502425d02378205393104b0040016bb09d41608d0031341b10c11b90c02bf0415340395e006853c03f0090452610f07d80277e40d99920e47ec0967fa00046d0903690031bb00500700210400657f04220f032207029bc501310705072c03698608c5d40080002bd2102080b105f02e00a25f0d82671182630ca77b0707770e15cd05f5c904f97f0c497b0ac7d00997cc0d552007951c0bb6ce1161b60041b508f6c50975170a57c70569740265c20b491e10e56c20371b39b26502425d02378205393104b00400141608d0031341b10c11b90c02bf04153403953c03f0090452610f07d80277e40d97ec0967fa00046d0903690031bb00500700210400657f042bc501310705072c05e98608c5d400800050c2bd20d1b20b105f08200f3be1338db02a3b415020600720f03621100e20d05e20b08320909400072c0b105f0360041b508f1b71166c50971b30be6cf0795170a55110755210997c70567c10a37d10c497402696e01597e05f5c20b45bc0cb5cc18b91e10e9180fd9280b141608d46d1c856c20371b39a56610b7151f40040010031341b10c11b90c05340392bf02f53c03f0090457e40d97ec09699a0b57fa0003690031bb005007002104006bc501310705059318a5762a72bc01b7401137252a600072c20f0b105f0361203660123650b93630e936111c35f19d00086936802e00f3be1338db02a3b415020600720f11374118a59202f7ec0961040061070597bc07e56207f71107221100e20d05e20b0832090942be00b00072c2bc05f01b01236519036318f87d18e87518d3610c36ce0986c60611b20041b721a36703735f0de88409f1b504a1b10690020010090646bb09d1b903800508b3690031bb00500700251909a51720251519252f2a55111195250e252119151d11850d2a4bc502026600a2650d42630ca25f04326110d25d0b277f03e77b0707770e177303177106076f0da7890ce76b1177672a30b00090af02e57e0417d80085d103d5cd05f5c904f5c504e5c30265c10215db09b5bd0152be00b5b901098301997f05897b02597703397505197301798d05796f01a2bd05096b01110600610503698701b0005d400800e21007272d04271007f05e02e56307e2be00b2bd0507bd05910600610503698701b0005d457f0af02e02e05802205b0ee2be00b2bd05010600610503698701b0005d457f0af05e02e0a17d403b57a02e2be00b2bd05010600610503620f0322070293bd03a3b502a98701b72c0678da0920005d457f0af05e05902e00c3bf1033b91013bb1053b70fe21002e0005d457a3bc3b42bc20e2060af05e05902e01236519036318f87d18e87518d3610c36ce0986c60611b20041b721a36703735f0de88409f1b504a00200100508b52f1785210997d10c97df0cf51d0d57cd0845110757c10821b10c100906450d0c56bb09d1b90385190785151075250dc3690031bb0050070027c90bf7c50767d50a17bd059bc50130002bd10705029f88129e36401236703735f0de36900388409f3631363610e86d2089000bc45241b500800304a00100918c0050796d82016ce1161b60c852a3998dc39858022d0031345341eb52f29d52129a7da05093729c53c20041400d40b29b3690030070025190dfbc51553be00c3b91843bb1f98d31f83b702e9890915d72a24130e340f11b40d1127880d478516b26400a25d11f2670f12610854170e026306f25f066944,
0x17150aa1bb00500700256707120f015bc520605a02241400d05904640b0a421102e57e0415d609158a02c59202f98c09b93005305f02d7d80279880407e40d97ec0964170115da0f34130e341111d40f11b40d1127830245d40080003bf2bf2652061050b10173a37423a220a00720d08e7382698f13a18e71fd5350be53f3a00020010051db007002bc51556ed39f6be11e00059558b5103bf21020e2082061b305b00803300100504c00700200304a6d2089000bc45245141b500801a12d3640123610b736703788409f00200100918c00504c3690030070023630b835f0b66d82016d20dd000bc452b5245101b701712a3be00c3b50ef41400d40b0a49300534130e341111d40f11b40d1127830243bd0f826400a25d08a26701005f02d26312926112825f1273bb0f73b90f63b70f45d400800041620f0b105b0152aa5d905298b0777dc0a793420558217e73013520e12520d1327211e156704720701157304956b04805a02205904621102e57e04158a02c59202f05f02d7d80277e40d97ec0960004172bf1050b101110e91f0b45c30269750567c60a810400656c0d31070ee71a1060004172bf2070b105b0110265c20b497505691e10e7c60a856c0d371a10620612520d13220f1357211e173117e05a02205904657e04158a02c59202f57304956704756b0482be00b2bd0367d80277e40d97ec09610400610701058301121102e05f02d4160f10002670b101007798a0527dc0a75d82aa2be00b1040069342052bd0361070104160f10005832670b101101236519036318f87d18e87518d3610c36ce0986c60611b20041b721a35f0de36703788409f1b504a0020011b10690090646bb09d00508b51111950d2a41b903851519252f2a576b1177672a351d11876f0da7890ce5bd0155b90107770e151720251909a7730315c504e9770337710605c30269750515c10219730175db09b98d05796f01a96b0115250e252119177f03e77b0703690031bb0050070025d103d5cd05f5c904fbc502098301997f05897b0250002671070b10100265c20609750567702027c60a55160976c408f1b40041b70bb51d0751b30be5110360040010031341b10c11b90c053403953c03f0090457e40d97ec0967fa0003690031bb005007002104006bc50131070500002bd2670b10360ac7cc0d597a04f1040065c80e110705077611800051d2bd2670b10750a37c007596e0151040065bc11710705076a1190005112bd2670b10361013b800c3bb1053bd1093b70fe3b51333bf10300021105e02e00a25f0d825d1392671182630ca77b0707790ff7770e15cd05f5cb05b5c904f97f0c497d0c297b0ac2650e77d00997ce1797cc0d536601252007951e07a51c0bb36512d3630b83610b735f0b66ce1166cc0651b60041b50355151070040011b30be0031341b10c11b90c03690031bb00500700253403953c03f0090452610f0bc50135110752bc00b2bf02e7c50ab9720215c002d7c10a37e40d97ec0967fa00010400610701a96e0155bc0825d40080000b105f02d04f5c80e197b0ac7761187cc0d551c0bb1b60041b503551519226600a26306f25f06678e17126502425d02378205393d0e093104b41608d58b20446d0907382a921002d57f04272c0361b30be1b10c11b90c05110755340395e006853c03f0090452610f07c10a37e40d99920e47ec0967fa0001bb005007002104006bc501310701a2bc00b96e0152bf02e5bc08276f0da98608c5d40080005c00b105f02d10b5670fd7151f59190cb51111926600a26306f25f06678e17193d0e058b20426502425d0237382a97820535340395e006893104b2610f07e40d99920e441608d10400646d09010705057f0422bc00b21002d72c0362bf02e76b11798608c5d40080005bc0b105f08210b7151f55670fd5111194160f126600a2630ca25f04326110d25d0b27770e17730317710602650f39190cb76b1175c904f5c504e5c30265db09b5bd01597b02597703397505198d05796f01a1060061050277d904157f04221002d72c0365d40080002bf0b105f02e0061050271070597d90417bc07e2be00b2bd02d57f04256207f72c0367110720002100b105f02d00a2630b025f04326711977b07077303176b1175cd05f,
0x10177e40d97ec0967fa0001b30152670105d40080001050b10000ea20c00720b0c63b600c3bf1ff3b90743bb06a8d715372807b00057a5253bc3b421020e20820605902100c3bd0f83b70f420e07b2071b53b51333bb06a3b90743bf0df20906e72902b8d70a98cb14871d05457b03056f06d41600d4130e326400a4151564111e626303440f14740d1fb25f04340b2af25d0b292d08777f03e92111177303191f0b47710605d103d5c504e5c30269830cd9770bd9750567d40dc7c80787c60a552404c5180445160976d20896c61156c408f0040011b40040031341b10c11b90c03690031bb0050070020090452610f0bc501353c03f5340392bc00b21102e2bf0111b70177e40d97ec0967fa0001b301526701005f02d0001050b105b01a21b87201536601235f0e63650d23610d189013d6e30fc36313e89817a004001369003007002003102009045bc501353c03f5340392bc00b2bf0117e40d97ec0967fa0006eb0fb0001b31050b10150e73660123630b835f0b63650d23610d189013d6e313726400a25f0d877b0705cd05f97f0c47d00995200796ce11625d1392630347790ff77f03e5cb05b5d103d97d0c29830cd7ce1797d40dc51e07a52404c0040010031343690030070020090452610f0bc501353c03f5340392bc00b2670102bf0117e40d97ec0967fa0006d20dd6cc0655d40080001b71050b101717076d0f525c00a2630b025f04377b0707730315cd05f5c504e5bf01d2650e797f0c49770bd97107d3660127d00997c80787c217636313e3650d23610d15200795180445120d089817a89013d00400135f0e63690030070020031020090452610f0bc501353c03f5340392bc00b2bf0117e40d97ec0967fa0002670106eb0fb6e30fc6ce0986c60616c011a5d40080008721b31050b10150f326400a26110d5db09b25f1237710605c30269750567c60a856c0d398d06371a10626310f25d1707790ff76d0f55cb05b5bf01d97d0c297107d7ce14c7c21ef5740db56814d05a02205907320d05e20b2ae2092ad7390f972d02972214b71613020601541701158a02c26701005f02d7e40d95d40080002bf1050b101118f36201236519087518d87d18e36703788409f3610c300200100504435f0e66ce0986c60611b20041b501a5153ad5212ac92918b91d2635cd05f97f0c47d00885763ac5c10211b10698d21f99730ab5173ab3ba00c3b90e57c40cc56a12591f0b45c30269750567c60a800901e56c0d31b92ab1b71e871a1fe20a00720d3aa5193a971c0499211115c504e9770bd7c803c56e0483b714252515692d0875d103d9830cd7d403b57a02b72807b2090a28c31047150aa5670713b51333bf0173690031bb005007002bc520641400d41111d40f11b40d11220f0153bd1808df17f5830a77dd07740b0a498a0529300535d80ba4130e378302426403605a02205904657e0412630332610477d802721102e58a02c59202f41701105f02d7e40d97ec0965d40080002bf2061050b10150ed3ba00c3b90ec05f04257e29272c05e20c0073b513320b0b300071c56f3be3bc3b621020e20820605b04900c3bb0ed3b90ec20c00720b0b33b513321102e71d05400056e3be3bc3b620e20820605e05b0481467730315c504e9770bd7c803c56e05471c06e20807b72902b57b03b05a0227d50cd05904698203d57e04158a02c59202f20f12821112c5d003e05f02d7d80277e40d97ec09641701177e0d70002bf2612061050b104712320d11420906e72508171d05457708856f03c7d10c47c90bd97e05f97604e5cc0705c403120b12477a0d877204325e00a25d08a05a02205904657e04158a02c59202f21102e7d80277e40d97ec09641701126701005f02d5d40080002bf2642622601050b10360a620807b72902b72508157b03b57708805a0227d50cd7d10c405904698203d97e05f57e04158a02c59202f20f12921112e5d003e5cc07005f02d7d80277e40d97ec09641701177e03477a0b00002bf2632061050b103300100504c00304a6d20891b40041b107c6d609c1b303352f3a81b90c000901e1b70178e127b52a3a75851d15943a69323a57df04d7ee0ad78516b5113a452515692d0875d103d9830cd7d403b57a02b72807b2090a28c3104,
0x106278e01f7960163690030070025e00685e805cbc50209920e499a0b52660151040061070090ae0000001b100f1c91b80041b72011b52a11b32a01b11b26e31ca6d918c52a3b15340557842a278e01f1bb0055d60915e0068bc50209880409920e42660151040061070090ae00000000900e0ee2be00b2bd05005a00800010700902c7e40102be00b2bd0501060061050152670f141704b58b07357f0670580227390f972d02921102e05f1502060093b500d93006c0ae0005d400800005a00800f3be1338db02a0003b500d00905802221102e05f00a00020605a00900a26312e26112c25f12b2670f141704b57f04272c00e21000d26502425d02378202893006c0ae0005d400800020605f00a07e7bd05956207f2be00b2bd0501060061050152670f141700d71107200021020605f00d15459318a9440ae7401135e805c99a0b51040061070502bc01b20e00720d05e20b08320909472d04257e04b93006c0ae0005d400800041721020605f00d0e058b04693c1085921549440ae5e00685e805c9920e499a0b510400610700d57e04b41600993006c0ae0005d40080002102060590090149930685e110893d0e07e502c58b04659200d2be00b57e04b2bd05093006c0ae0005d400800041721010705900d01c7ed02f99b05c2be00b5e90ae2bd0509451540ae00000059241710700d12720e00720b12425e00a26303420d08e77f06b92c00d5d103d98301926101120900973807358a02c2be00b7e40102bd0501060061050152670f126502425d0237820280ae0005d400800041621020605900906f26200a26108525f0af78e01f7960165e00685e805c9920e499a0b526502425d0237820280ae0005d400800026610501500720f12720b12425e00a26300d20d08e73807358a02c2be00b2610112090092670f17e40102bd05026502425d0237820280ae0005d400800092c41621020610705900d05d1b30861b50351b90381b70bb5152985172995341fd5190df3be01551d3b053c2009253af9440ae5e805c99a01c7ed02f5930808c92978c729651f3ae5212ac5251561bb005007002bc52065c904f56d0a856b0cc8cb1527410c771a1fe7180fa41400d8e61f69290d65cd05f97f05892710a5cb05b97d05a97b02556f03c7c90bf7c70bc7c507671c0b320a00720f12940f11040d10c77a0b077810f7760ca20d08e73807358a02c2be00b2090097e40102bd05041310040b0a493006c4111210ae0005d400800092c41626321020610705900d0fb1b20041b11de6ea1021b504a00200100901e0050131b92ab1b71e81bb005007002000bc453d52452051e3be21020b0150981b20041b12736cf0791b50896cd07a6d304c00052452051e1ba1b81b600501312820e00720b0c774008020d08e2070f959202f7380737ec01c58a02c99b05c2be00b5e90167e40102bd0502090097970850ae00000041626121010705901109e74008059202f7ec01c99b05c5e901679708526000a25f06626306f78e01f2be00b5e00682670f12bd05099201426502425d0237820280ae0005d40080007e441621010705901000a26108526306f25f06679601678e01f5e805c5e006899a01c9920147ed02f7e502c2be00b2bd05010600610500959308074117558b0737391312670f126502425d0237820280ae0005d400800041620905900900a26306f26108525f0af78e01f7960165e00685e805c2670f19920e499a0b526502425d0237820280ae0005d400800058a4161050090ba26400a25d13925f0d82610d75d905298b0187790ff77b07026303477f03e2670105d103d5cd05f5cb05b98301997f05897d05a1060061050000b00095d40080000ae0000df8cb1523be16871c06e2080213bd03a20f0323b502a8da09220702972c06757e04b93005356f06d57b03041600d4130e340b2af78302426400a25d0b291f0b47710605c30269750567c60a54111e640f14740d1fb25f04351609741515692d0879211117730316c408f26303477f03e5d103d5c504e9830cd9770bd7d40dc7c807852404c5180446d20896c61151b40041b10c12610f00040010031341b90c03690031bb005007002bc501353c03f53403900904505802221102e05f02d05b01a2bc00b2bf0111b7,
0x10cd5d006b7d40dc77e0e22bc00b2bf0122660151040061070090ae00000092d52500d1488ca0df56f06d9210955c504e9770bd7c807877209a5180446c61151b40041b311a6c10d03be00c5130103bd0f83bb0f73b90f63b70f420d1147252a61b70656cd07a51f0112bc00b2bf01205f00a2070141b100f0040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0083b500d0ae00000020f20a00c1938d114a3be00c3bd0f83bb0f73b90f63b70f420e01757501105f00a20701405a0083b500d00051f20a01100c3bd0f83bb0f73b90f63b70f420e01720b0183bf1938d114a57501151e01205f00a20701405a0083b500d0002bf01203b7d50cd98203d5d006b77e0e252404c6d20dd1b601992c03057a02b72809300400100900e00313453405553c06278e01f7960163690030070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0080ae0000002bf20b0181bf1b60041b51681b311a6c10d051301020800720d1493bb1867230db3bf1938d114a57501121102e05f00a2070141b100f0040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805cbc50209920e499a0b526601510400610700905a0080ae00000051f20e20a01700c3b90f63b70f420e0072091683bf3bf3bd1808df17f58301a7863be52c2768882753660123631363610e83651ac35f21d1b40041b311a6c10d051301020d1497230173bb1868d101887b3bd20b0191b70656cd07a21102e05f00a2070141b100f0040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805cbc50209920e499a0b526601510400610700905a0083b500d0ae00000051e2bf0120525d83bc98b0779342057dc0a74160f12660151040061070090ae0000007875832bf01a00c3bd0f83b90f620e0072092b03bf3bb3b73ba71714d8c53b956901021102e05f00a20701405a0083b500d0005133ba20c20a01003c7c90bd97604e5c409577209a5180446c60611b20041b50896d304c5250e277f06b5d103d9830cd92c0307d403b92006d57a02b56e05472809371c0b31b100f0040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0080ae0000002bf20b1b601904e5c40959770bd92006d7c803c56e05471c0b320a0072092b071714d77209a5690105180445120d06c60616c011a1b20041b50896d304c5250e277f06b5d103d9830cd92c0307d403b57a0a98d606a20f0f73ba00c3bf3b83bd3b73b93b63b72a820d1491b70657230176cd07a21102e05f00a2070141b100f0040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0083b500d0ae0000008d151e2bf0180887d10c497e05f5cc0d677a1915200135250e277f06b5d103d9830cd9280b192c0307d403b57608157a02b72411472807b20c00720f3b520b2ae2092ad1b70656cd07a21102e05f00a2070140040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0080ae00000072351e2bf01700b2bf03c2bd0787c90bd97604e5c409592006d56e1488ca0df3be1b521102e05f15077209a5180446c61151b40041b70656cd07a51f0115740db72214b1b311a6c10d051301056814d7161301b100f0040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0083b500d0ae0000002070141792bc00b2bf14c7cf0c297c05b5ca10a9261857783b44160f12660151040061070090ae00000057551f0111ef2be00b2bd1767c307d97001d5be3b391a3b276c2284160f12660151040061070090ae00000056951301013e3620123650d23610d136703789817a89013d8840a035f12f6eb1de6e32746d707c00400100900e00313453405553c,
0x104e9770bd5c40957c807877209a5180446c60611b20041b70dd1b50896d304c52500d92c03092006d57a02b56e05472809371c0b320a0072bc00b2bf0121b100f0040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0080ae00000000004e9770bd5c40957c807877209a5180446c60611b20041b70656cd07a1b500a92006d56e05471c06e51f0112080072bc00b2bf0121b100f0040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0080ae00000020a00704e9770bd5c40957c807877209a5180446c611592006d56e05471c06e2bc00b2bf01200400100900e00313453405553c06278e01f7960163690030070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0080ae0000002091b500a05f5cc0d697f0c49280b17d009977a19157608152001372411452500d92c03057a02b72807b20c00720f00c1b70656cd07a51f0112bc00b2bf01221102e05f00a2070140040011b90c000900e00313453405553c06278e01f7960163690031bb0050070025e00685e805c4160f1bc50209920e499a0b526601510400610700905a0080ae00000020a20800703d983]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4293967872 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4293967872) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4293967872 12 c_Sw_m5s4_4293967872 (by decide +kernel)

theorem lb_m5s4_4293967872 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4293967872 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4293967872 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4293967872

def f_m5s4_4003512320 (x : Fin 5 → Bool) : Bool := (4003512320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4003512320 : List ℕ := [0x1002ac00000000000000000000000000000000000000000002200084db80000000aa8000000000021000ef0000000000002a80000022c3e5780000000000000000000105001daafc00002b00000000000000c1001db0800010000000000000000000000000000000000000000000000000000d000085000000000000000000000000000000000000000000000000000007c00185000000000000000000006ec7b6f1810000000000000000000040d1976000000000000000000000000001d0002a000000000000000000000022a0000000000000000000000000b3c00b4800000000000000000000004080075c0000000000000000000000b3800b44000000000000000000000040400758000000000000000000000040249756410000000000000000000055c34584ce000270a0290942600189590431aee882c00002e700000000000000000000000000000000000000000000000000003330000000332cc73000000000000000000000000000000000000000001a8000037b0022d00000df2c800000000a64780000000002160013043c000000000000000000000000000000000000000000000000000000000000000015b35ea24680000000000000017d0019e0037f000000000000000000000000000000000000017b000e4000004c40000000000ab00137000000011000000002fe2f9678e2378d800000000000000000000000029f00188000fa1a47aa85b86dc9a000000000000000000000000000000000e80000094e4600000000000000000000000000000000000003190000034c0090c00002458e71a54400948000024400000000006c40058c00000000000000023ddc000011244623000000000000000002e5000000000000000b1c0000000000000000000000a7400001f000000000000000000000000000000000000000006c000000007c400000000024ca780000000000000000063a59225463dcf63d4bd001f30018d6318b6290c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037a000d600000000000013547664000000000081c000000000000000000000000000000000000000000000000036bd98d5218d41992d000000023e0020800000000000000000000000000000000262000005c40000000d9f6c00000000d200000001330000000000000000000000000002c000000003684bb6d29d160000000000000000000000000000004d91400000000000000000000000000000000000950005b8000000000000c3c000011300000000007ec00000000030d0000000125288a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024700313c51cd731cb729c9001f4534c9320740000000000000000000000000000000000087c000000000000000000000000000000000000000000002c40000000000dcc0000000000000000000000000000000000000003742640042f62000000025e000000000000000000000000000000dc00000000d7f5ed765d0014800000000000000000000002a5001b6000000014e00000000000000000000c7f24000000000000000000000000000000c94000000058000001b900000a58000000000000002f8bddbf00000000000000000000002c30000000000002940000000000000000000000000000006b000002b20000000292000005314b3f4fc69c3c0cc0805011060160180a27004,
0x10000000000000000000000242795de0000000000a000000000000970030200000000000027e9f0000022c000000000000000000000000000000b66d600000000000000000000000007a1e10000000000000000000000000b62d5000000000000000000000000079de0000000000000000000000014f799df0000000000000000027a000787a5e2000000000000000000000000098000e08c7318c5310c30000000000000000000000000000000000000000000000000000000000000033500000000000000000000000000000000000000009980000000000e200000000003a8000000000000000000021500267001680000000000000000000000000000000000000000000000000000000000000025f5f800664000000048c0000217003880037e00000000000000000000000000000000000000da003870037d0000000000000d9003860022600000001f90020cda6610000000000000000000000000000000000000000000004d000e0c0000000000000000000000000000000000000000b3000000000000000000000000000000000000000000000003170000000000c8400c800000180000000000000000000000000000000000000000000000000380030e000000016a5a61b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b000000000000000000000000000000000000000000000002b8e02b7adab5ad2b30000000000000000000000000000000000000000000000032b0000000000000000000000000000000000000000002f0000000000000000002ef000000000000205c9800000000000000000000000000000000000000000000000000002d4007fc005c800000000020400000000000000000000000000000000000000d1000008ec0000000001180000000000000edbfe4dbf6fcbeefa0000000000000000000000000e12df00000000000000000000000000000000000000007f800000000000000000000000000000000000007f4008a00000339000007f0000000000378002dc5cedbb68000006d00000000a12922200000000000000089c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d2338ca318c22f00290a3e8ea368c0000000000000000000000000000000030cc2f0a00000000000000000000000000000000000000000000000000001293840000000000000000000000000000000000000003645e4005e0000025a0011f00000000000000000000000c09959d20cf900071d85b5d80df000aab2c00000000000000000000000021100000a8e100000000000000000000064d9200000000000000000000000f86d0002280000000dc40000183000000000000000000000005f1185e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b26b9ad6a800000c2000ca3a55506c000000000000000000000000000000000000000000000000000000000000000000000000000000021c0021d00000000000000000000000000000000000000000000000000000004700010400002ab002a7002cd002d3148000000000000aa40000000000370019c002afab4000000000000000000000000000000000000000000000000000000000000000000000104001d9054000e400ab8000000000000000360026300000,
0x1000000000000000000000000000000000002c4de0000000000000005989f208000000063c00002f37de13000f40000000000002a0000000020a7b800000001cc003b03f0000000000000000000000000000000023c2d190000000000000000000000000000000000000000046d940000000316000008912fc600054deddd80000000e14000029a00126000004383d13400000000000000000b98000000000000000000000000000b25eb0000000000000000029b00000000000000000000001ec000000000000000001af0000000000d975aca800a7000398000000096000a6042bd00000000b43017cb8100000000000000000000000000000000000000000000000000002750032c0000000000000000000000000000000000000000bc80000000000ee66c00002f100000000002d8000000000214c76e00000000000000000000000000000000000000000000000000016800000e500000000a01f400da80000300656e100000000000000000000000000000000000000d84aae20000000257000005e8b2b900000000000000021265f7900000b08000000000000000000007f000000000000000819170000000000000000000000000000000032821ede000000000000000000000000000000cdc000018665add000000000000000c9d7f8040000000000000023a001fa00000003090000016c5428c00000000000000229000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024800000000000d4008b800000000016503800418002fc30068000000000000000000000000000000000000000000000000000000000003088780000000000000000000000000000000000000000000000000000002c60000000000000000000000000000ac00375000000000000000000000000000000000000000000000000000015a0000000000d8d775d80000000001200025c000000000000000000000000000000000000005d0036f0000000000000001b00096f5cd6d4700000000a900000b3000000000000000000000000000052400002a40000083a0f00000000000000000000000000000000191c7b2200000000000000000000000000000000000001840032300000540000000060b38dc800002950000000000000000000000000000001804c420000000000000000000000000000b1400000000000000000002930000000000000000000000000000000000000000001ab00000000000000000000a46b1000000000000000000002567252800000002e9560015412800700000000000000000000000000000000000000000000000000000000000000000000000000000000032d0000000000000000000000000000000000000000000000000000000000002040000000000000000000000002d726000b5000000000027f000000010d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea12c005880000000a04009f400002190000000000000000000000000000000000000000000000000000000000dd00000000000000000000000000009e00000000000000000000000000009d5755f00000002870000000000001e30000077000000000000000000001e4114007740000286000000027b0000000000000000000000000000000012c0000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000ae6e9bd,
0x10000000000000000000000000003480000000000000000000000347d1b45003440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba0000000000000000000000000000000000000000000000000000000000000000000000001c70000000000000000000000000000000000000000000000000000000000000000000000ae40000000000000000000000000000000000000000000000000000000000000000000718000000000000000000000000000002bc0000000000af40000000aec00002be000003fdc841d28156f50000025aa6000000000000000001328d4000000000000bac00ba400002ea000006cd452f0bba221a00000000000000000000000000be8ba2a89691a3689a1001d37513c4ed3a4e00000000000000000000000000000000000000000000000000000000000000000000000001c06f13c613c13e2e60d49f10c471239f058863dd0f428824e00251c6c009400093f36000000000000000000a8bb987bb6ec709705ad6f45559c0e03b8dc580a097100070ec10000000000000003ed443cd415005650cf24fd5c509a96f9a83c682a0e844f68503c00002f6188190026e2204e69813014000026f0ec1002400002700901726c000027100c0201ef90019f004000480000000000000000000000000000000000000682779e00000000000000000000000000000c40000000000000002e0000000000000510000000000000000000000000000000000000000000000000d00000000000007500000000000000000000000000000012000000000000011c00000000000007000000000000019000000000026d02c00000009b0000000000000000000006500000000000000000000000000000015c0000000000001100000000000000e800000009ac1f00000000000000089400000000000073c00000000000023400000009a9ce00000000000008c00000002690ac00000009a00c000009da79140000034100000000491dc0000000000000000000000000000000000000000000000000273003060030700000000000000000000000000000000000d000000000200cb748000033f000000006e5600000000001f53357c00000000000000000000000000000000000000000000000000248000023f000000002d0c800000000033e42a18000000000000000000000000000000000000033d330dc0000000000000007d90936c000000018c00000b8959750000024c000000000000000007047200000cf000000000b0580000000000000000000000000000000033b5b52b000000000000000000000000000000000000033a800af000000015200000c556c38c000000024400001a55d3290000000000000002dc67490000000000000000000022b00000001d10000000000000000000024000000000000000000001d00000000000000000000023c000000000000000000008e000004e640928000000007800000791d80000000165ef00000a5c94a659a17000000000000000000000000000000000000000000000000cd2740032fcb80000000000000000000000000000000000000c7000000002b4530000000000002ca000eb1f80000000001f833ce0000000000000000000000000000000000000000000000000000000000359000fe001221a00000000000006612100000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000358d5f56d5754000000000000000000000000000000000000000000000000000000000000000000000000000000000000000255d4f52d44000000000000000000035000000000000000000304000000000000000000000000000000000000000000000d3f4ed34000000000000000000034c00000000000000000000000000000000000000000000000000000000000000000d2f4a00000000000000000000d240000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4003512320 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4003512320

def c_Sw_m5s4_4003512320 : List ℕ := [0x10c86bb14a000bc454a50c1b52690198a61a200200300909436900200502f0071056f80c76bb0fc000bc454a50c1b32680198a61a200200300909436900200502f0071056f80736bb0fb000bc454a50c1b10ba0151b714c1b50c81b30c71b10736f90190020031b90fa0090ba0050be54b0427a50930b00090af0417670b92660102691444130c64110c540f0c440d0c340b0c225f1a52611a62631b125d1a32651b29531a15d50c05d71045d808a5e31035f70c15c81025c01015bc1005ba0ff8a61a27d90717db0927dc0627e70917fb04f7cc0907c408f7c008e7be08d3690021bb0010070060b50fe10a02e46e1a026b00f0b3008c7108764c01163800c62f01b62c06362a00a61f03961708c61308b61102aa26000cc7267000bc45b93672c10b92a17910fd0b00090af0417671450b3008c710870005e25b92650b41b22a07830720b00090af0417670f60b3008c710870005d45b92630b41b10090b10720af0417821b77670f50b3008c710870005d45b92610b41a60090b10720af0417821b67670f40b3008c710870005d45b925f0b41a529f78429e0b00090af0417670bc0b3008c710870005d65b925d0b41a303b41706f41506e41903ac7108700041241040e40c40a2690b41440151b714b1b514a1b30fc1b10fb6ba1490040030030b98691b11b90fa0090ba1bb00100700650c088000bc47673672c12670b90090af0f30b10727870bd7820f952d1465281486da1476d71b51b80151b10ba1b51441b71b25d50c05d808a1b30bb7d90717dc06235f0f83631b43651b336108910a02e88c0bf88a07087d0f70b505446e1a00b3008c7108762f01b62a00aa26000cc72670003672c12671ba0090ba0151b91471b71b21b51441b30bb1b10ba6db1460080030030b98691b13660073652683631a63611a535f1a350e29d51429c0050be8a61a23690021bb00100700651c1b054b04252c0bd5101af50c088bc50612660102691a176829b76e29a7762997a52989142972651452630f62610f525f0f425d0bc7860f376a1ae7660410ae0090b129626b00f0b3008c710870009535f65d95c95c15bd5bb5b90b41a12956cb2941b60151b30bb1b10ba1b51440080030030b91bb0010070061b91438691ad000bc451d50d36536236035e0042682936c32921b40151b10ba1b30bb0080030030b91bb0010070061b71421b90f28691ac000bc451550d36336035e0041a60151b31ab1b10ba6bf1aa0080030030b91bb0010070061b51411b70f11b91408691a9000bc451150d36135e0041a52916bd2900080f01b00151bb0011b913f1b713e1b51a81b31a7000bc450f50d35f0041a328f36600736528e36328d36128c35f28b0008a63681a203b41706f40b0b840d13d40f0ef41106041304e41506e41903ac710870009152690b41a11a646d28a46b2894692884671a34651a24631a14611a02c0287c710874711a5cc726700046e1a00132b70282b90272bb0262b30252b50247bc01d10a0051070b798a28610502b9872854681a646b28446d2832bd00ebc404d2bf13cc1a0872c128246f28146126846326946526a46726b62f01b62a00a60f00b4711a52c3012109004a26000cc7267000c710870132b70282b90272bb0262b30252b50247bc01d10a00510502c9952801071a497a27f2bd00ebc404dc1a0872c11a32bf13b63800c61f03960f00b2c3012109004a26000cc7267000c7146726b0132b70282b90272bb0262b30252b50247bc01d10a00510506d99d27e1070b697827d2bd00ebc404dc1a0872c11a22bf13a64002d61d01e60f00b2c3012109004a26000cc7267000c7146526a0132b70282b90272bb0262b30252b50247bc01d10a00510502c99527c1070b697827b2bd00ebc404dc1a0872c11a12bf13963800c61d01e60f00b2c3012109004a26000cc7267000c714632690132b70282b90272bb0262b30252b50247bc01d10a00510502b98727a10713896c2792bd00ebc404dc1a0872c11a02bf13762a00a61102a60f00b2c3012109004a26000cc7267000c71461268278a23277a25276a2127559a2745f0273a2719f64627250c27105c2700b226f10826e00619ebc404dc1a087c7026da2926ca1f26ba1d26aa1b269a19268a17267000cc7267,
0x1c710870008a75f65b92671b30b40030410132bd00e2bb2702b926f2b726e2b526d2b31bf2c102ebc404d2bf13c46e1a02c3012cc7267000c1b10a1c101720f1cc20d1cb20b1ca2091c90007112122102061c01c51b20151b71c61b52731b926b1b11a93670b91bb001bc50612660102691444130c64110c540f0c440d0c340b0c22611a62631b125f1a525d1a32651b29531a15d50c05d71045d808a5e31035f70c15c81025c01015bc1005ba0ff5b81567d90717db0927dc0627e70917fb04f7cc0907c408f0b50fe7c008e7be08d7bc01d10a02e2c01c05812c156203405e2c02bd0fb72e2bf7111c82060172111c120d1c420b1c32091c221301620f15846e1a026b00fc7108764c01163800c62f01b62c06362a00a61f03961708c61308b61102a60f00ba26000cc7267000c1a3be3b50fb0132b70282b90272bb0262b30252b50242bf1c77bc01d10a1c060f00b2c3012a26000cc72670005805632c02bc05f1c01c07db2be1040051070757bc0332be0132bb2702b926f2b726e2b526d2b31bf62c06360f00b2c3012109004a26000cc72670005805632c02bc10a1c00051050761070757fb01a7bc0cd54b00d10b10650c0940080f035e0073612bd3652bc3672bb3632ba6bb0fb6f80731b00151b92b91b71c61b52731b31c53690021bb001bc500e64c01160f00b109004a26000cc72670003be3b52bd2102070fb2b820601720d1c420b1c32091c220f1582130162111c1c1b04d000bc43be3b51b52732b73be0323bd2b63bb2b53b92b43b72b33b52b20008fc54b3c02722b16bc2b00080fa36626b000bc450e1b92712af7da1c01040051070cc7ec2ae63f05062c063109004a26000cc72670002bb10a2702ad7e60311040051070cc7ec2ac63f05063800c109004a26000cc72670002b910a26f2ab7e51091060051050ca7f12aa642030637074109004a26000cc72670002b710a26e2a97e10cb1060051051577ef2a864002d633047109004a26000cc72670002b510a26d2a77df1081060051050ca7f12a6642030631046109004a26000cc72670002b310a1bf1bf46c0955a10c92be0132bd2a52b70282b90272bb0262b30252b50247fb04f7bc01d64c01160f00b2c3012a26000cc72670009a946a4684664644624602c010b1ad0090b10930af0417a404276708854a01950d1550020030051498691ac3611a96d82a435f0f000926c2660102691444130c64110c540f0c440d0c340b0c29531a12651b225f1a52611a62631b125d1a33670b95d50c05d71045d808a5e31035f70c15c81025c01015bc1005ba0ff5b81568a61a27d90717db0927dc0627e70917fb04f7cc0907c408f7c008e7be08d7bc01d3690020070066f80736bb0fb0b50fe10a02e46e1a026b00f0b3008c7108764c01163800c62f01b62c06362a00a61f03961708c61308b61102a60f00ba26000cc7267000bc42c11b11a914950c0887660410ae0090b10937a404254a0be0b3008c710870008a78686ba5f65b92670b40051491ad3640073631ac00086936836636035e1ac00300315500514950c0887660410ae0090b126d8691a90070060b3008c71087000bc46d96ba5d65d45bd5b936135e2670b40081a91bf46c0955a10c92be0132c10c12bd1542b70282b90272bb0262b30252b50247fb04f7bc01d10a0051070b69780969a81535c603c5f60937740227a404251a10754a0190020030052a38842a26f80736c81be1b00158a61a210502b1b70f11b51411b31bd1b926b3690021bb0013670f75290f9987044bc506187c08987604578307246e1a064c01162a00a61d01e60f00b2c3012109004a26000cc72670006d95d65d43612670b100800626d1bc5741bb46c0952be0132c11ba97d1b95cb1522b70282b90272bb0262b30252b50240ae0092bd1067ce1517bc01d0b107210a0057820f977915010502b10713852814851f14f98704496c14e6d714d6cc1b846e1a00b3008c7108762a00a62104361102a60f00b2c3012109004a26000cc72670005d45bb2671b10b400926c00736900236514335f13f3630f2361140000bc43661b926b0553640070090943690023631423610f135f13e6bb14b000bc450c3661b726a0198a61a200200300909436900200502f0071056f8,
0x15721d756c2d156a1d65682d05661d55641d446c09546513a46713b4691d346b1d25621604631394611372be0132bd1060080030030196f80c00050be7d90717db0927dc0627e70917ef1d17fb04f7cc0907c61d07c408f7c21cf7c008e7be08d1b709354b0b9c1b04d2b50242b70282b90272bb0262b30258a61a27bc01d2c108a3690021bb00100700646e1a064c01164002d63800c62f01b62c06362a00a61f0396191ce61708c6151cd61308b61102a60f00b2c3012a26000cc7267000bc410b0410720b00090af0f37820f97870bd52d1465281486da1476d71b50b50540b3008c710870005d95d42671b90090721f025e0102611ef2691637a41ee26507925d0997821ed2631627771ec76b1eb76f1ea0b40bb26b00fc710870005f65e25d95d65d45c95c15bd5bb5b95a02660bb03b41706f40b0b840d13d40f0ef41106041304e41506e2680102611a62631b125f1a525d1a32651b241903a26b00fc710870005f65e25d95d65d45c95c15bd5bb5b92660b40bb0413670f787c0893600bb0b5054000bc45f65e25d65d45bf5bd5b92671b30090410151b91f31b50c81b30c71b10730006f81ba1b60c00930080030050be00301954b0b98a61a2c1b04d3690020070066f814c000bc41b710b0931c02111f220710b71016474f1f105809b05f1c705b2cf5a10c95621602be0132bd1542b50242b70282b90272bb0262b30258fc2727fb04f7bc01d2c108a3c102321301605d09a64c01160f00b2c3012a26000cc7267000c1a54b10b0b901026916326507925d09926316225f1f02611ef2670547a41ee7821ed7771ec76b1eb76f1ea0b40935ca1b997c1bc5741bb53615951f14f7ce1515e31e95b81e85d815c5c01e75bc1e65ba1e55c81e45d51e35d71e25f715399516196a1e198a15e9721e096e1df96c1de97a1dd9871dc9891db9a91ad57f1da5811d958215d58d1d85a10c95721d756a1d65661d55641d446c09546513a46713b4691d346b1d25621604631394611372be0132b50242b70282b90272bb0262b30257d90717db0927dc0627e70917fb04f7cc0907c408f7c008e7be08d7bc01d2c108a6e50986cc15f2bd10646e1a026b00fc7108764c01163800c62f01b62c06362a00a62104361f03961708c61308b61102a60f00b2c3012a26000cc72670001b710b0090931520ae0090b10fd77915079015a2660102691444130c64110c540f0c440d0c340b0c29531a12611a62631b125f1a525d1a32651b226b00f0b3008c710870005f65e25d95d65d45cb5c95c15bd5bb5b953751e0b40930090b10fd0af15279015a77915053615951f14f0080553640073631423610f135f13e6e50986cc15f1b60151b50931b926b1b11a91b30413670b93690021bb001bc50612660102691444130c64110c540f0c440d0c340b0c29531a15d808a5ca1ba5c81025c22ce5c01015be2cd5bc1005ba0ff25f1a52631b12611a625d1a32651b25b81560b50fe5eb2cc5e31035f70c15d71045d50c07d90717db0927dc0627e70917ef1d17fb04f7ce1517cc0907c61d07c408f7c21cf7c008e7be08d7bc01d26b00f0b3008c7108764c01164002d63800c62f01b62c06362a00a62104361f0396191ce61708c6151cd61308b61102a60f00ba26000cc72670002c110b08a15e58215d46c0952be0132c108a98b15c5d90f30ae0090b10937870bd52d2cb7a40422bd15454a0190020030051498892ca8691ac36400736114135f1a86bb14a2b50242b70282b90272bb0262b30257dc0627fb04f7bc01d10a0058a61a210506d10707836315b36900200700699d09796a0770090886f80c846e1a00b3008c7108764c01164002d62f01b60f00b2c3012109004a26000cc7267000bc45f65ea5c35bd5b93662671b50b40932c90b00090af2c87982c77712c653e2c55172c46ed2c36c42c20b3008c710870005ea5c32671b50b40090881af76a1ae5111aa0ae0090b10fd79015a5361590080416be1ab6e510a0b3008c71087000bc45f65e25d65d45bf5bd5b93662671b30b40410410020030051498691ac35f1a76bb0fc3611bd8a61a2369002007006000bc45f65d65d45bd5b93662671b30b400804108876604150d1550ae0090b10937a404254a0196f80c76bb0fc0b3008,
0x114d36721035f20f3651783611771b70981b310a8a61a26d620e88420d8921766e417500054153752936800308a2f71b40151b32f61b11be0006c81ba1b81b608801026507925d0992610a525f11d26311978203e79807d7900670ae00926720c0b50628a61a26f80713690021bb001007006bc52f55d40445ea0975e204a98602b99c06d99402c26906e46e1a026b00f0b3008c7108764002d63800c62a00aa26000cc72670004151050b00622f405e0a7c1b1c110b01d0003bf2110090732f374e1f205e0a7c1b1c110b01d0005a154b3bf2110721f31b80151b714c1b50c81b30c71b10730006f81ba07102505809b05d09ac1b1c110b01d0003be2bf21005e05a0252f25d909c98b17493420b7dc03d46e1a062f01ba26000cc72670005834172bf1050b106300300301900502f54b0427a50585f60490090549a804826602846e1a064c011a26000cc72670008a76f92681050b50060622f17450d520601720911c7422f020d20220b2018f32ef8f12ee59611b5940517f00ca7ee1571040051070667ca01c57005a20f16e8cc0a0213016c1b1c110b01d64203064002d61d01e109004a26000cc72670003b92bf21005e05b04f2ed3bc0323b92ec3b72eb3b50fb3c1023c1b1c110b01d0003be3ba21104d0172090a620f0d420b0d372d07e73b05957e01f58c0147d80577e60311040051070757bc0335620347111c02112ea2072e920d2e83b50fb213016c1b1c110b01d63800c62a00a60f00b109004a26000cc72670003be3ba2bf05f0412e726401025d2e62611b725f1b626320a7a50587832095f60495d40449a804898602b46e1a026b00fc7108764c01162a00aa26000cc72670002682661050b50280090af0670b111a79111977a0d20b3008c710870005e35cc2630b40272e57722e40b00090af07d7990a50b3008c710870005eb5c42610b40260255731187cd1731060051050317e701458d09f8e91fe8ce1723ba02610b01d63800c61f039109004a26000cc72670003be2bf21005e0590252e38e01173bc0323b90a03b70a38cd0a257101c5850207cb0667df1081060051050577d901f57f1167320d172d11571e0a42060263b50fb3c1023c1b1c110b01d63104662a00a61d01e109004a26000cc72670003be3ba2bf21005e0590262e220c0172090a171f0a257101c7cb0661060051050317e701458d09f20f11420b2088e91718cc0a33b60323b90263bd0273b50fb3c1023213016c1b1c110b01d63800c61d01e109004a26000cc72670003be3ba2bf21020605e0590262e173417020801720b2077392e020d2067412df58702159303658b0357e10cb7ed0cc7e51091060051050577d901f57f2058db2de20f16f8ee2048e62038e20d0213016c1b1c110b01d63f05063707463304762a00a109004a26000cc72670003bd2bf21020605e0590270051050311070667e70147ca01c58d07c5700a273b06571e0a120801720f16e20d20220b2018cc0a0213016c1b1c110b01d63800c61d01e109004a26000cc72670003b92bf21020605e0590262dd72811320a01720916d7252dc20711272320057b0cf57707b57507a7d516c7d11ff7cf16b1060051050317e701458d09f20f16a8e91fe8d61fd8d21fc8d01fb3ba0323bd2db3b92da3b72d920d1fa3b50fb7211f93c1023213016c1b1c110b01d63800c627064623056621043109004a26000cc72670008cf5723be2bf21005902503b41706f41106041506e26801040f16940d16826111125f11025d10f40b1f826310e41316726516692310d77503c78909e9371657970ce9451f77871f65c70965db09d5e910c5d909c9790b698d1f599b1f498b0b746e1a041903a26b00fc7108763f05063104662f01b61d01ea26000cc72670002661070b40b10240b9c1b13c54a1052be0132b50242b70282b90272bb0262b302500619e7bc01d2c108a2bd00ebc404160f00b2c3012a26000cc726700010b01d0881b40151b90721b30411b126c0b50542660bb5b81e85d815c5c22d85c01e75be2d75bc1e65ba1e55c81e45d51e35d71e25eb2d65f71535e31e996a1e198a15e9742d59721e09702d496e1df96c1de97a1dd9871dc9891db99d2d39a91ad57f1da5811d958215d99516158d1d85952d25a10c9,
0x10007bc56350d0bb1cc20e01720d1cb20b1ca2091c92071c8213016c1b1c110b01d0007112100b90102630f62610f525f0f425d0bc7660e55b907796b07810600510502826912705e0a73be04d3bb186c1b1c110b01d46e1a026b00fc7108760f00b109004a26000cc72670007822662642110b509520c41403b40d31140f31041130f41903ac7108700041641240a2670b409301025f11d26507925d22c79807d78203e79a0520ae0090b11655db09d98d0da7de0205840b17320d120601720906526102626302773a0e45cd0af5c522b5ec0805d40445ea0975e204a58c01497f0ae97722a0b502899e07f98602b99c06d99402c7e60311040051070667d007b7ca01c7c822957618557005a56e22820f1148e91718d22278cc0a38ca2263b60323b904f21104d26904e2671269362253c1023213016c1b1c110b01d46e1a026b00f0b3008c7108764203064002d63800c63104662a00a62305661d01e61b224109004a26000cc72670004133be3bc3ba3b42bf20c20a05e05b09221f26201026522026906026b00fc7108700041126626025e25c0b40910e326401078b0b02630275dd0dc5cd0af98f0db97f0ae7e00837d018453005c52018388c08287c08936000735f18287b18151f1807cf0e297c0ad5ca22392617f26906f41609157417e72230e41530d40f16940d16840b21a20c01720f16f3bc0323bb09021130c36730b36530a3633090b512526702226111125f11025d22292310d77503c5c70969791233bf06c7ca02951a04b6c80881b721e05f3088a13076f321d3b90a03b70a33b522120b1242090a12070a48cd05a71f05357108f54521c0040031b908c00900d6f807100308a3690021bb00100700653603854004054a01a52803fbc500e2bc0132bf21b7f53065e204a7fa0767d80577f00ca99402c7e60311040051073053c1023213016c1b1c12bb2702b926f2b726e2b526d2b31bf2c102e10b01d46e1a026b00fc7108764c01164719f64203063800c63304762a00a62305662104361d01e2c3012109004a26000cc72670009a359b0b105b08f30441203b41122026409141903ac7108700041641440e40c40a3bd26626025e25c20d0b405b09130326201026904e41203b411091c1b1c110b01d41903a26b00fc7108700041641440e40c40a3bd26626426025e25c20d0b405b09101026321f26906026b00fc7108700041126626426025e25c0b409130220c01720f16a213016c1b1c110b01d0003bb21020a20820605e09008f9791237ca02951a04b6c80881b908c00900d1b721e6f80716f321d1bb00154521c54a01abc500e2bc0132bf21b7fa0762bb2702b926f2b726e2b526d2b31bf2c102e10b01d46e1a064c01161d01e2c3012a26000cc72670007f459b5711050b100508f03b41106041304e41506e26821946d30141703740f16940d16840b21a92310d5c7096c1b1c110b01d46e1a041903ac710870009785712be0b108f03b40b0b841106041304e26821946d16140f0e19480ac41717d40d1225ec0802bf01493e12199e07f99402c7e60314150620ae009c1b1c110b01d46e1a041903a0b3008c7108764203063800ca26000cc72670005e358c1050b40b008e30005a09b0591f105d09ac1b1c110b01d0008fd74f5a005e08d0fa3660073651433630f236114035f13f369002000bc41b900808c2189932175e01207e403593c21658a2ff78e17c53411f89011e3620073650e08990ab53d2157970df5e910c99b17b7ec0369442145922138ee2048e620336108235f0de88d05c88b06b53117a52f0aa78b0dd7890815dd0dc5db09d98f0db98d0da7e00219380d97de0209360d85860d75841798e20d08e01173bc0323bf2fe3670a98890a852d2fd78721293420b3bb2fc3b92fb3b72fa3b52f900400300900d00308a54a06a5400695280685360d67a405b79a05278203e7900675d909c6f80715f60495ec0805d40445e204a98b1743690021bb0010070069a804899e07f98602b99402c7dc03dbc50615822113c1023c1b1c110b01d46e1a064c01164203063f05063800c63707463304763104662f01b62a00aa26000cc72670008df4172bf2671050af05b08b00d00815b54a0191b40156f80711b90f21bb001bc52f83620071b1,
0x1a26000cc726700087d2bd1b61b01070030c532041003b40d31f41903ac7108700092841641441240e40a0c41215e204a0ae00999423e0b102410600510503110b01d46e1a00b3008c7108763800c109004a26000cc726700093e7e62660b40c331e6d331d1b60886c904b0040031bb0010070061b908c000bc452451a0080020c220620c01720b20774131c2091702070d120f23d7351297330b1739194213016c1b1c110b01d00059258a58658458221005b0c122c79a31b25c01026131a2690ef26523c9490e126b00fc710870005ed40f26626225e0b40b10c003b40b0b841304e41706f26801041109140f0e126507925d0992610a525f11d26311940d1229480ac78203e79807d79006793e1215ec0805d40445ea0975e204a41506299e07f98602b99c06d99402c0ae00946e1a041903a26b00f0b3008c7108764203064002d63800c62a00aa26000cc72670002661050b40b00be31951e18187a18235e0073671288990ab53d21536108987d1835213187793177970df94421477b19392831636519236319188119000400300900d00308a5250e754a06a5400695280685360d677f18f7a405b79a05278203e7900670ae0090b123b92617f92c0b26f80714160935f60495ec0805d40445e204a3690021bb0010070060b50bb9a804899e07f98602b99402c40b0e6413126bc506146e1a00b3008c7108764c01164203063800c62a00aa26000cc72670005e85d05cc5ca5c859357b5775755732671050bc00300301900502f54b0428a61a26f80717a50583690021bb0010070065f6049bc50619a804800905426602846e1a064c011a26000cc72670005cc1050b50bb0323bb1723b90a03bd0d03b723a8cf2398cd05a8e30d757311857101c5870217e10cb7cd1737cb0663b50fb3c1023c1b1c110b01d63304761f03961d01ea26000cc72670003be2bf10705b09522d05a09b0591648bf09556218d05f12771108d50d0cd2bc0132bf07a57423877831526801026323726123625f2357660e55cb0ad97d31478618e5d909c5b90777cf16b98b0b796b0787bd07510600510502b9870445d520926507925d09978202805d09ac1b1c12bb2702b926f2b726e2b526d2b31bf2c102e10b01d46e1a026b00fc7108762f01b62a00a62104360f00b2c3012109004a26000cc72670002660b50282333be0323bd2323bb2313b92303b722f3b522e3c1023c1b1c110b01d0008bf50c0953132100b900071150c08d0b97100bb21109526523441304e05a08d268028c710870007822660b502814526401025d0bc26323726123625f23578618e7660e55d909c5b907798b0b796b07810600510502810b01d46e1a026b00fc7108762f01b60f00b109004a26000cc72670007822682660b502818c20e01720d18b20b18a20918920710b74f08d8fc2725a118854a01a2bc0132bf01f57f1877a50585f60497fa0769a80487d805710400510707896a0775b80e576718d5631647110b921109526523405809b41304e05f1273c102321301605d09ac1b1c12bb2702b926f2b726e2b526d2b31bf2c102e10b01d46e1a0c7108764c01162a00a60f00b2c3012109004a26000cc72670007822692660b505a08d01720f18c20d18b20b18a20918920710b74f08d8fc27254a01a2bc0135a11882bf01f7a505857f1875f60492680287fa0769a80487d805710400510707896a0775b80e57670be05f0345630bb2110953c1023213016c1b1c12bb2702b926f2b726e2b526d2b31bf2c102e10b01d46e1a064c01162a00a60f00b2c3012109004a26000cc72670007827102662640b505b0bb0f62620102610f525f0f426918d25d0bc26b00fc710870007827675622662640be01720f18c20d18b20b18a20918920710b74f08d8fc27254a01a2bc0135a11882bf01f7a505857f18705f1275f60492680287fa0769a80487d80571040051070757bc0bb21131250c2333be0323bd2323bb2313b92303b722f3b522e8be22d3c1023213016c1b1c12bb2702b926f2b726e2b526d2b31bf2c102e10b01d46e1a064c01162a00a60f00b2c3012109004a26000cc72670007827105632660b505b0bb0132bf0332bd0cd2bb2702b926f2b726e2b526d2b31bf2c102e10b01d46e1a02c3012cc7267,
0x110b01d00021020e20c20a20820600500510b01d109004cc72670001061040040090b3008c710870000b40b00ae00809b05d09ac1b1c110b01d00005e05a05806133851e3378d12006cc15f7221121b60886c904b51b06c1bb0018cd0a2bc501871e0a40005745703bf2071b805900504f0a705f2562100c17330b158702159303658b03558502058303d7e10cb7ed0cc7e51097df1087dd2551060051050413be025c1b1c110b01d63f05063707463304763104662f01b109004a26000cc72670002bf26305b04106358219641625473013220e0172110a705f33626923820711272317e20b11320d25320916d72908672519557b0cf57707b57507a7d512a7d10ae7cf0e298212b97e0af97c0ad5d00b35cc11a5ca12e0b00090b50587a420a0af0677911195f60495e204a3be02577e25277a0d27782519a804899402c213016c1b1c110b01d46e1a00b3008c7108764c01163800c627064623056621043a26000cc72670002bf26310505b04133525c01026325026124f25f24e26b00fc7108700040b2682662640b40270c00b502826324dc710870005ed40f26625e0b102602605a0250003be2bf02501026709325f13025d10f40b1f84133340b533326933226533126333026132f78b0b078909e93716594d32e79f32d5dd0dc5db09d5f132c98f0db98d0da9a308f7e00217de02041706359a32b5860d75841795822118f632a8e20d08e01178de24c1040053bc0260b002710709510b01d46e1a026b00fc71087633047631046109004a26000cc72670003be2bf05b0260be0b502826702710400510709505a02510b01d109004cc72670003be2bf0b002708b0ae0094160930b51314150628de24c1040053bc02610709505a02540b0e641312610b01d0b3008c71087109004cc72670003be2bf2670b002700736505536707036305e36104535f05d1b608888b06b87705f6c904b00400300900d00308a6f80711b92713690021bb001007006bc506150f24b76932951b02252f0aa77504c78908191624a9220379360d854a06a5360d654006952806841609340b0e67a405b79006779a05278203e2660be0ae0090b10c72610265c522b97722a2630277c82294130920b50bb5cd0af97f0ae7d007b57618556e2285db09d5cb0ad5bb14e98d0da97d0e296d2497de0207ce07a7be2485840b157417e5642477320d172211271224620601720b20820d08520906573a0e48e91715dd0dc98f0db7e00215860d78e223a8d22278ca2265c70969791237ca01c57005a20f1148cc0a33b60323b904f05f04121104d3bb0bc3b50fb5f60495ec0805d40445ea0975e204a58c0149a804899e07f98602b99c06d99402c7e603110400510709505a0253c1023213016c1b1c110b01d46e1a00b3008c7108764c01164203064002d63800c63304763104662a00a62305662104361d01e61b22461102a109004a26000cc72670003be3bc2bf02617f41609340b0e626601026924425d2439272232650e325f13077912e78b0b026b00fc710870005dc5cc5ca5754122622600b40b10c701026512f26124526924425d24325f2427970ce77f0b377912e77b11a0b00be2670bc5c924197b3285e910c99b17b7ec0365922135d112b98312a7d40cf57a3275cb0ad97d0e27ce07a5743267cc1185722398ee3258d61fd2630270b50bb5cd0af97f0ae7d007b5761858d21fc8d01fb8ce1725e204a99402c10400510709505a02510b01d46e1a026b00fc7108763f05063800c62706462305662104361f039109004a26000cc72670003be3bb2bf0bc01720d12d2090a620b0d320712c72d07e73b05957e01f58c0147d80577e60311040051070757bc03356203405e02520f16a7110b92111863ba0c7213016c1b1c110b01d63800c62a00a60f00b109004a26000cc72670003be2bf05a02502505f04121104d0003be3ba2bf05a0c723b5d112b98312a7d40cf92c0b246e1a0627064a26000cc726700057b4172bf1050b10c60bd78618e2660280005d852c0b50bd3241b20151b53236cf3226d33215211847d11ff8801923640073670f736305e36104535f05d8771076c80881b927152508451b02950f2403690021bb0017d516c7cb0667bf23fbc500e62706462305661d01e61102a,
0x120d10334bc1b1c110b01d0004164153bf26826120b0af10234ac1b1c110b01d00041626825f20b101349c1b1c110b01d00041626825d20b100348c1b1c110b01d0004164153bf26825f2090af0ff347c1b1c110b01d00041626825d2090fe346c1b1c110b01d0004164153bf26825d20705b0fd345c1b1c110b01d0004164133bf26825d2070fc344c1b1c110b01d0004164113bf26825d2070fb343c1b1c110b01d00041640d3bf26825d2070870270b50282670e62650f500041640b3bf26825d20702706fc710870004172690b406f06ec7108700041526906e04ec7108700041326904e060c710870004112690600efc7108700040f2690ef13dc7108700040d2690fa0b8c7108700040b2690b8126c710870004132670f90e6c7108700040b2670e623cc7108700040f2650f7342c7108700040d2650f6341c7108700040b2650f524dc7108700040f2630f4250c7108700040b2630f324fc7108700040b2610f224ec7108700040b25f0f10a7c1b1c110b01d0003bf21105e0a7186c1b1c110b01d0003bb2110e516fc1b1c110b01d0003bd20f05e0e216ec1b1c110b01d0003b920f0dc114c1b1c110b01d0003b720f0db158c1b1c110b01d0003b520f01134064c011a26000cc72670009a87fa10700004864c011a26000cc72670009a810504807664c011a26000cc72670007fa10507633f642030a26000cc726700099e7f010703007f642030a26000cc726700099e10507f0ca642030a26000cc72670007f01050ca33e64002da26000cc726700099c7ee10702d06d64002da26000cc726700099c10506d15764002da26000cc72670007ee1050da1f463f050a26000cc726700099b1070500cc63f050a26000cc72670007ed1070cc17b63f050a26000cc726700099b7ed1050cb23e63800ca26000cc72670009947e610700c02c63800ca26000cc726700099410502c03163800ca26000cc72670007e610503133d637074a26000cc7267000993107074109637074a26000cc72670007e51070c9217637074a26000cc72670009937e51050c833c633047a26000cc726700098f1070470cb633047a26000cc72670007e11070c70db633047a26000cc726700098f7e11050c01f5631046a26000cc726700098d107046108631046a26000cc72670007df1070bc0da631046a26000cc726700098d7df1050b70b762f01ba26000cc726700098b10701b25562f01ba26000cc72670007dd1070b617462f01ba26000cc726700098b7dd1050af33b62a00aa26000cc72670009867d810700a02b62a00aa26000cc726700098610502b05762a00aa26000cc72670007d810505733a627064a26000cc726700098310706416c627064a26000cc72670007d51070ae12a627064a26000cc72670009837d51050ad339623056a26000cc726700097f1070560ae623056a26000cc726700097f7d110509d16b621043a26000cc72670007cf1070430e2621043a26000cc726700097d7cf10509c1a461f039a26000cc726700097b10703917361f039a26000cc72670007cd10709b0b661d01ea26000cc726700097910701e06661d01ea26000cc72670007cb10706612361d01ea26000cc72670009797cb10509a13861102aa26000cc726700096d10702a23f61102aa26000cc72670007bf10709724961102aa26000cc726700096d7bf10507807860f00ba26000cc726700096b10700b07560f00ba26000cc72670007bd10707504946e1a00009a95f604908046e1a000099f5ec08009746e1a000099d5ea09610c46e1a000099a5e909504a46e1a00009955e204a21846e1a00009925e10920dc46e1a000098e5dd08f09d46e1a000098c5db07709c46e1a000098a5d904404446e1a00009875d403b12b46e1a00009825d103a0af46e1a000097e5cd0320ad46e1a000097c5cb02e24146e1a000097a5c902309646e1a00009785c701714e46e1a000096c5bb01607746e1a000096a5b901303b41903ac7108700041641441241040e40c40a0120323c1023c1b1c110b01d0003be3bc3ba3b83b63b40100132bb2702b926f2b726e2b526d2b31bf2c102e10b01d46e1a02c3012cc72670002be2bc00f01026b00fc7108700026826626426226025e25c009017213016c1b1c1,
0x10ec54a06a54006952806877504c8df08b7a405b79a05278203e2660be0ae0080b50bb5cd03297f09d7d007b57619572416d5c701797909a7ca01c92203757005371e0a120800520d02a5360b48e80e420b0d320712c05a06105907c6f80712110a75f60495ec0805d403b58c0143690021bb00100700605f0139a804899e07f98602b7e6031bc50181040043be02510700c20f0d400073a4172bf0b002a0175c604c97909a9220377ca01c57005a8cc06c77402251a0c25250e777f18f5d103a9830ad7d40cf00900d00308a54a06a5400695280687a405b79a05278203e2660be0ae0080b50bb5cd03297f09d7d007b5761957242535360b48e80e45f60495ec0805d403b58c0146f80719a804899e07f98602b7e60313690021bb00192c0b2104004bc501857a08610700c3be02573b0857281350004172bf20d0b005b02a00300301900502f54b0720090732100058a61a26f807120d12d2090a63690021bb00100700672d07ebc50185a00e857e01f20f0d420b0d320712c3be0257fa0767d805700073a2bf10505f01301353736a05b1947383692100b973b05971003405e08d05907858c00c59406457e0670ae0080b502a93536858702159303658b0355850205d904458303d5630333be0257e10c77ed0cc7e50c97df0bc98b01b7dd0b67bd0750004172bf1070b000c0c105a0612110a700059258a5865845823bf05e05808d36720e0052110a720d08520711505f19a20b13420911c73a07c72c1167420b500059558d57f3bf0590781215e204a99400c93f17d7e701400058c4172bf1070af00c03b5d50eb98600a9311337d901f00057e4172bf1070af0670965eb0ea99c02d9470e97ef0510005944172bf1070af06413141526052c0bd2660280009345d80b502a0282671310b40080af1995f60499a800095325f7fb0e85a107254a02f00400300301352e36673225641519893e25e1b908c0090732100b971003405e0616f807105909f1bb0010070065850205630338e90b4bc50187df0bc7bd0753be02500058d5364172bf1070b005a01300300301900502f54b07200907321000520d12d2090a620f0d420b0d320712c72d07e73b05905e06105b02a56501658306357b0c60b00080af0677910d60b513141519893e25e58c01457e01f5a00e88a61a26f80712be00f3690021bb0010070065e204a2bd0388e90b4bc50187fa0767d805799402c7e60310005364173bf26710505801624620600521136571324720b11320f13220d08520906572908673119673a0e40008e858d58257a56453605b02a0165ba36496d07891624a7be2480005654172bf1050b101636389336236600735f0f06e43613653603631b436135f1b00151b735e1b535d1b335c88a35b6dc35a00900d54a0198a61a26f80713690021bb001000bc453652f1b80030130151b525d1b125c6e325b6dd25a89025988a07036600736305e35f05d8771076c80881b70981b310a3651783611776e41758921760020c200909450d2581b927150f24b7672577693595b901353608d5250e777f0b35d103a9830645bb01696d02a96b00b53517c51b02252f0aa78f19777503c78909e3690021bb0015e10925c70175db077bc501899307497901e98d0460004173bf2bf2671070b100b3585e204a99400c7e701493f17d58d09f05806105b0c12110a705f03471108d50d25876725758702159303658b03558502058303d5b90135630337e10c77ed0cc7e50c97df0bc7dd0b696b00b7bd0758e90b47910d60005364173bf2bf2671070b108d14b1b60151b52691b32681b10ba6ba09454b00d6f80711bb001000bc451a50c1b8009094357c1b1c110b01d00041626826521101d356c1b1c110b01d000416268263211123355c1b1c110b01d000416268261211119354c1b1c110b01d00041626825f211114353c1b1c110b01d00041626825d211112254c1b1c110b01d00041626826320f10c352c1b1c110b01d00041626826120f10b351c1b1c110b01d00041626825f20f109350c1b1c110b01d00041626825d20f10834fc1b1c110b01d0004164153bf26826320d0af10634ec1b1c110b01d00041626826120d10534dc1b1c110b01d00041626825f20d10434cc1b1c110b01d00041626825d,
0x107c73b06571e0a120801000400300900d00308a6f807154a01a52803f5400405360383690021bb0010070067fa0767d80577f00ca7e6031bc500e00058d4172bd2672102061050af0100551b60886c904b36400736305e35f05d3690021bb0011b908c3670bf36108287705f000bc488c51a0080050110b257a08672813520c00520f26192d0167351295870d99390647e008353005c88c0bf36600736505536305e36104535f05d1b60885240c287705f6c904b51b01005a06105906a3bb09005f06920b02a0040031b908c57e1335940e900900d9300eb00308a9460ea6f807154a01a52803f5d403b5400405ea0965360383690021bb0010070067fa0767d805798602b7f00ca99c06d7e6031bc500e00058d4172bd2672102082061050af0100103bd0e23b90dc3b70db3b50113bf06c8cd05a20e00520d13572908657b0b292d01652406857103792304c5c701797909a3bb09020b02a05a0617740227ca02900051b4172bd2672102082061050af05e0580100103bd0e23b90dc3b70db3b501120e00520711520b13421104d05f05920d08520906572c1167420b53bf07873a07c00059558d57f3ba05906a0d420e00520d12d2090a673b05972d07e00058d57f21020a20605f06907798d0b75da0817de0ee7880aa52e06b88a0de35e0073670bf36108288d05c5310837e10649380d95860d79360d85841798e20d08e01173bc0103b90a03b70a33b52213651923bf06c8cd05a36319157103788119092304c0040035c701700900d00308a6f807197909a54a01a52803f5400405360383690021bb0010070067740227ca02905a0613bb09020b02a7fa0767d80577f00ca7e6031bc500e00052451b4172bd2672102082061050af05e05806817a53036d78b0dd5dd08f98f0c00009397e12bd2671050af0640175c604c97909a7740227ca02951a0c252501692c0b292203757a08657005305a06105f07e72c36c7281130590b557e1335940e900900d9300eb00308a9460ea6f807154a01a52803f5d403b5400405ea0965360383690021bb0017fa0767d805798602b7f00ca99c06d7e6031bc500e74313471e1240004172bd26720b1050af02a18f5d103a9830ad7d408477e0e700092d5252bd2671050af01600736505536305e36104535f05d1b60883670a987705f6c904b8890a80040031b908c00900d54a06a00308a54006952806851b02277504c5c701797909a7ca01c92203757005371e12420a00520f07b52d0ec8df08b5360162070642110a705a06105f05920d08520906573a02a7a405b79a05205907878203e2660be0ae0085f60495ec08057e01f5d403b59405158c0140b50679a804899e07f7d805798602b7ee0da7e603110400410700c6f80713690021bb001007006bc50183be0250004172bf0b000c01797909a5c604c7ca01c92203757005a8cc06c77402251a04b6c80881b705536400736311e89111f53517c78f12093c2165e10929930c87e403558a19473823d35f0de88b06b52f0aa7890815db07798d0b79360d87de0205840b173236b3610823670a988d05c8890a853117a0040031b908c78b0dd00900d00308a5dd08f54a06a5400695360165280686f807198f0c07a405b79a05205907878203e3690021bb0010070067e00219380d95f60495ec08057e01f5d403b59405158c014bc501852d0ec5861299a804899e07f7d805798602b7ee0da7e60313be0258df08b7342610004172bf26720f1050af05b07b0198a61a2002003369002007006bc50183be0252be00f00502f2bd01a54b0427a50585f60497fa0769a80480090542660280006f91050b506700736505536305e36104535f05d1b608887705f6c904b51b02277504c3670a95c70178890a897909a0040031b908c52d0ec7ca01c92203700900d00308a8df08b57005354a06a54006952806853601605a0617a405b79a05278203e0590ed05f0595f60495ec0805d403b59611b58c0146f80712660be9a804899e07f98602b7f00ca7e60313690021bb001007006104004bc501873a02a10700c3be0250ae0087450d571e0a40004172bf2070b40b006400736505536305e36104535f05d1b60883670a987705f6c904b8890a80040031b908c00900d00308a51b02252d,
0x15c701799b05097901e41700b0001070b100c00b0b000c3be0252be00f2bd01610600410501a00041700b00b2660240b512577503c5c701797901e0004173bf2bf1070b100b10d9220375c701797909a7ca01c57005371e02220d13572908620f1327311962110a757b0c658306305a06105907857e01f59405158c01405f0133be0252be00f2bd01a0b000c7d80577ee0da7e603100041710501a12420a0052090a12070a400071e21020e20c02201373b05958c0147e60310002bf10505f0130297cb09a9780175c603c77402251a0c200308a00900d54a01a54004052503a5360387fa0767f00ca26600926906f52803f0b50676f80717d80577e603126102c25f02e25d02b26302a2650103690021bb0011040040b000cbc500e1070160004172bd01a03a9830ad5d00b37d408477e0e71040041070160005252bd2670b103a08353005c88c01100400300900d00308a51b02954a01a52803f5400405360387e10c07cb09a6f80717fa0767d80577f00ca7e603198e08f9780173690021bb0010070061040045dc0b05c603cbc500e10701678a1307741100002bd25f0b102e24577f0b35d103a9830ad7d40845240c200900d00308a51b02954a01a52803f5400405360387cb09a6f80717fa0767d80577f00ca7e60319780173690021bb0011040045c603cbc500e1070167741110002bd2610b102c07036600736526488b06b52f0ee36104536319c35f0f887705f88c01151b0297cb09a9780175c603c77422200400300900d00308a54a01a52803f5400405360387df0b76f80717fa0767d80577f00ca7e603198c0773690021bb0010070061040045da09ebc500e10701678810f0002bd25d0b102b18287b18135e00736108951f18087d1837cf09c52118436319197c02e7d109d8811905ca12e3671283650e08990ab53d19b97e0325cc11a5250847d50ad98203a5d00b377e25277825100400300900d00308a54a01a52803f5400405360387ed0cb6f80717fa0767d80577f00ca7e603199a0953690021bb0010070061040045e80cebc500e10701679610e77a0d20002bd2630b102a26253411f89011e3620073650e036108236707035f0de8990ab88d05c88b06b00400300900d00308a53d19b53108352f0ee54a01a52803f5400405360387ed0cb7e50c87e10c07df0b76f80717fa0767d80577f00ca7e603199a09599209298e08f98c0773690021bb0010070061040045e80ce5e01975dc0b05da09ebc500e10701679612f78e19d78a0e37881360002bd2650b101019a5940e974226305e0610590ed59626505b05357103792304c9460ea7450d571e0a42060105ea09699c06d7740229480ac2660be0ae0080b50675ec0805c70176f807199e07f97909a1bb0011040047ca029bc500e1070162bc00f2bf00c51a02a0004170b000c0d85840b19370817880aa7320d15db07798d0b77de0ee52e06b88a07005a0613660070590ed05f19a3610455962655940e936526436319c35f0f887705f9480ac9460ea88c0110040032660be0ae00800900d00308a0b50677450d574226354a01a5ec08052803f5400405ea0965360386f80712060107fa07699e07f7d80577f00ca99c06d7e60313690021bb001007006104004bc500e1070162bc00f2bf00c00051a4170b002a37489812836626a0020c20090941b93736ea37250d0cd6e50981b60165250847d50ae53d19b51b029bc500e7ed0cc7cb0667bd0750002bd1070161b81b00c56cd37187c1b387a37036400736305e35f05d3610458771073670166c80880020c20090941b927150f2407bf09753108352508453526251f18051b02952f0ee50d0cd3690021bb0017e10c77d50ae7e50c97cf0437cb0667df0bc7bd075bc500e0002bd1b610701625d1b40151b336f1b125c6e325b6df36e6dd25a89025988c0bf88a07000053453052e3671ba1b81b600301604d3bb0e53bf07221001058c08e5a025f5e204a9521995f60499a804899402c2660be0ae0080b50676f80711bb00154a01abc500e2bc00f2bf00c7fa0760004172061050b00100175c604c97909a7740227ca02951a01188d05c5310837e10649380d958612992203757005305a06105f07e57e13373417072c0a69300eb5d403b98602b059,
0x103405b0c100400020f10b20d1057110b96f807158303d58502058702159303658b03557507a57101c0ae0082690030b50282110065630331bb0017dd0b67df0bc7e10c77ed0cc7e50c97cf0437cb0660b100c26701a7bd075bc501841700b0004153bf2bf26110701510820e00520d10320b1002090fe41700b00026825d21020601104536000736319c35f0f836712887705f88c0113650e08990ab53d2669450df5e909599b05010600410506251b06c0b13848cd0a271e02220f10c20d10679610e77616200900d54a02f6f80713690021bb001bc501841700b0005c85704153bf2682632100af05900500a11225c00925f11426111926312326501d26900341700b0002662110060fa40c01240f0ef41106041304e41506e40b01941700b00026926600300925d11225f11426111926312326501d21000026701a41700b0003bf2bf2681070040000151b515b1b114d36200736721035f20f1b70981b310a3651783611776d620e88420d6e417589217600200352800a0070061b908c00900d54a00053602941401e0580616f807141302405b0c105f0343690021bb0015850205e90955db0775870215930365e109258b0355dd08f0ae00858303d5630330b502840b019bc50187df0bc99b05098d0467e10c77ed0cc9930747e50c998f0470b100c7dd0b67bd07526701a7110b90003bf2bf26821010700400000a98703b7d901f57f2055d50eb8db3839313820ae0080b502826701a0b100c0005284153bf2bf10705900a09f58c0147e60c38e90b493f1980b50280005364153bf2bf2660590290be1040040b102b1070162bc00f2bf0253bf02720600520f10820d10320b1002090fe21111225c0092690b82650f52630f32610f225f0f10b502841700b00040b26601900520702720f10820d10320b1002090fe25c0092650f52630f32610f225f0f140a01e4130242691634153817a405b9521995f60499a80007fb0e85a138005806105f03405b0c17110b92110730080030030198a61a28fd37f6f80710ae0083690021bb0010070060b50285e90955db0775870215930365e109258b0355dd08f58502058303d563033bc501826701a99b05098d0467e10c77ed0cc9930747e50c998f0470b100c7df0bc7dd0b67bd07541700b00054a3bf2bf10700400037e26000925f13025d10f26310e7970df94416778f12093c37d78b0dd93837c2651367890819362250005e85e05dc5da4132682660af0240f740e01240d0f641109126400926310c26110b25f10925d10820e00520b01e20702420902920d0300b502841700b00041441240a2bf26826621010705901e0f42620092650f740e01240d12293e0c37e701458d07c73b0854110910b502826110525f10425d10341700b00041441240a2bf26826620d1070590300092650f72630f440e01241109125d0fe26937b25f11d40d12293e0c37e701458d07c73b0652610a579807d5ea09699c02d7ef0510ae0085950b50b50280b100c74311c41700b00041441240a2bf2662091070590290d226200925f24277b1939280c440f0e126137a9480ac79a0525ec08099e03026507925d0997f111b78203e5cd0325970ed5d403b98600a7d901f57f11697f0567450d572d1150ae0080b50280b100c41700b00041441240a2bf2682662071070590240092630d22650f677b19340c0129280c440f0e19480ac5ec08099e0307f111b5970ed7453794110912610a579807d5ea09699c02d7ef0515950b57431340ae0085cd0320b502897f0560b100c25f10125d10041700b00041441240a2bf26826620b10705901e05400800300301900502f54b01a8a61a26f80713690021bb0010070060b4093bc501840b0e64130f941700b0003bf2bf26710701a1fa20c02220f1327211f97313788ce37771f0a28cc06c51a37605806105f03405b0c17110b92110728de0ec51c1b05731187741255a00e87fa0009a90495f705852c0bd7763757cd09b5c701797901e7a404258702159303658b0355c902357101c5850205d904458303d5630330b40937e10c77ed0cc7e50c997b0397cb0667df0bc98b01b7dd0b67bd07540b0e64130f941700b00054b3bf2bf26710701a09340b0e62660244131679451f70b512577503c5e9095,
0x100925f02e26102c25d02b26302a2650100b00be2690032670020b50676f80711bb001104004bc500e1070162bc00f2bf0253bf00000000000925f02e26102c25d02b26302a2650100b00be2690032670020b50676f80711bb001104004bc500e1070162bc00f2bf0000003bf00009340b0e64130f941700b0002670b4002018bc40011ba0716f90671040041070000b409340b0e64130f926600241700b0003bf2bf0000fc41200220601141500840f02625c00926304126100a25f00526500705a0610590785ec08057e01f59405158c01499e07f7d80577ee0da7e603105f0132110060b00be0b50676f80711bb001104004bc501810700026900341700b0003bf2bf26600201c7cb09a57005397801771e0225c603c20f10b20d10577411141700b0002bf2682612101050b105b00a09340b0e64130f92660062100112070fd05a06105907857e01f59405158c0140b50677d80577ee0da7e603105f0136f80711040041bb001107000bc501841700b0004153bf2bf26825d0080c159303658b03558702158502058303d7ed0cb7e50c87e10c07df0b77dd0af99a09599209298e08f98c07798a0445e80ce5e01975dc0b05da09e5d81f679612f78e19d78a0e37881367861660002bf2652101050b105b00710920e02220d10471f05357101c7cb09a9780175c603c77411041700b0002bf26825f2101050b105b0050124110fb40d08740b02720601126900341700b00041441240e3bf26625d21000201e41302405806105f0340ae0087110b90b502840b01956303341500005b0c158303d7dd0b65850207df0bc5e909599b0505db07798d0465870217e10c75930367ed0cc5e109299307458b0357e50c95dd08f98f0470b100c26900321100626701a7bd0750003bf2bf1070000073650e036311e36108235f0de3670a98990ab89111f88d05c88b06b8890a853d26653538753138652f38552d2609450df93d1209390dd93708193521279612f78e19d78a0e378813678616626400925f00525d01120704f1b908c26300a00900d57507a5c902354a02f3690025d904498b01b7cf04397b03957101c7cb06600400026101505806105f03405b0c17110b96f807158303d5850205e90955db0775870215930365e109258b0355dd08f0ae0082690030b50282110065630331bb0017dd0b67df0bc99b05098d0467e10c77ed0cc9930747e50c998f0470b100c26701a7bd075bc50180004153bf2bf10700000520b1012090ff20f10920d10441700b0004153bf26825f2102060af00502d7ef0515950b599d09674311c5eb07d20800520b1027990a520704f1b908c00900d05806154a02f05f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4003512320 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4003512320) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4003512320 12 c_Sw_m5s4_4003512320 (by decide +kernel)

theorem lb_m5s4_4003512320 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4003512320 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4003512320 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4003512320

def f_2 (x : Fin 5 → Bool) : Bool := (3936403456 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 5 ≤ t := lb_m5s4_3936403456

def f_3 (x : Fin 5 → Bool) : Bool := (4293967872 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 5 ≤ t := lb_m5s4_4293967872

def f_1 (x : Fin 6 → Bool) : Bool := (18369881617884774400 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (20 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4003512320 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 5 ≤ t := lb_m5s4_4003512320

def f_6 (x : Fin 5 → Bool) : Bool := (4293967872 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 5 ≤ t := lb_m5s4_4293967872

def f_4 (x : Fin 6 → Bool) : Bool := (18374385217512144896 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨0, by omega⟩ false x)) t' → 5 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem req_6 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem sub_6 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨0, by omega⟩ true x)) t' → 5 ≤ t' := by
  rw [req_6]
  exact lower_6
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 7 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (20 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340266769509335477071657771971695869952 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ false x)) t' → 7 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem req_4 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem sub_4 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ true x)) t' → 7 ≤ t' := by
  rw [req_4]
  exact lower_4
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t :=
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (52 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (28 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (28 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 7 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [12, 14]⟩], 15⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 9 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_101419__k9.Aux

namespace PEqualNP.Outside.V_meta_101419__k9.Aux

theorem originalExact : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266769509335477071657771971695869952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266769509335477071657771971695869952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101419__k9.Aux.upper, PEqualNP.Outside.V_meta_101419__k9.Aux.lower_0⟩
end PEqualNP.Outside.V_meta_101419__k9.Aux

namespace PEqualNP.Outside.V_meta_101419__k9.Transfer

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

def dualGate (L : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      if g.inputs.all (fun i => decide (i < L)) then ⟨GateOp.or, g.inputs⟩ else ⟨GateOp.and, []⟩
  | GateOp.or =>
      ⟨GateOp.and, g.inputs.filter (fun i => decide (i < L))⟩
  | GateOp.not =>
      match g.inputs with
      | [] => ⟨GateOp.or, []⟩
      | i :: _ => if i < L then ⟨GateOp.not, [i]⟩ else ⟨GateOp.or, []⟩
  | op => ⟨op, g.inputs⟩

def dualGates (L : ℕ) : List Gate → List Gate
  | [] => []
  | g :: gs => dualGate L g :: dualGates (L + 1) gs

theorem dualGates_length (L : ℕ) (gs : List Gate) : (dualGates L gs).length = gs.length := by
  induction gs generalizing L with
  | nil => rfl
  | cons g gs ih => simp [dualGates, ih]

theorem dualGate_ok (L : ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (dualGate L g).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (dualGate L g).inputs.length ≤ 2 := by
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
  rcases hop with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    split
    · exact ⟨Or.inr (Or.inl rfl), hlen⟩
    · exact ⟨Or.inl rfl, by simp⟩
  · unfold dualGate; rw [h]; dsimp only
    exact ⟨Or.inl rfl, le_trans (List.length_filter_le _ _) hlen⟩
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => exact ⟨Or.inr (Or.inl rfl), by simp⟩
    | cons i rest =>
      dsimp only
      split
      · exact ⟨Or.inr (Or.inr rfl), by simp⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩

theorem dualGates_ok (L : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ dualGates L gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing L with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    intro g' hg'
    simp only [dualGates, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact dualGate_ok L g (hgs g (by simp))
    · exact ih (L + 1) (fun x hx => hgs x (by simp [hx])) g' hg'

theorem getD_map_not (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (w.map (!·)).getD i false = !(w.getD i false) := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ hi]
  simp

theorem dualGate_and_all (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = true) :
    (l.map fun i => (w.map (!·)).getD i false).any id = !(l.map fun i => w.getD i false).all id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.map_cons, List.any_cons, List.all_cons, id_eq]
    rw [getD_map_not w i hall.1, ih hall.2]
    cases w.getD i false <;> cases (l.map fun k => w.getD k false).all id <;> rfl

theorem dualGate_and_oob (w : List Bool) (l : List ℕ)
    (hall : l.all (fun i => decide (i < w.length)) = false) :
    (l.map fun i => w.getD i false).all id = false := by
  induction l with
  | nil => simp at hall
  | cons i l ih =>
    simp only [List.map_cons, List.all_cons, id_eq]
    by_cases hlt : i < w.length
    · simp only [List.all_cons, decide_eq_true hlt, Bool.true_and] at hall
      rw [ih hall, Bool.and_false]
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      rw [hwi, Bool.false_and]

theorem dualGate_or_aux (w : List Bool) (l : List ℕ) :
    ((l.filter fun i => decide (i < w.length)).map fun i => (w.map (!·)).getD i false).all id =
      !(l.map fun i => w.getD i false).any id := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hlt : i < w.length
    · simp only [List.filter_cons, decide_eq_true hlt, ↓reduceIte, List.map_cons, List.all_cons,
        List.any_cons, id_eq]
      rw [getD_map_not w i hlt, ih]
      cases w.getD i false <;> cases (l.map fun k => w.getD k false).any id <;> rfl
    · have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)
      simp only [List.filter_cons, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.any_cons, id_eq, hwi, Bool.false_or]
      exact ih

theorem dualGate_eval (w : List Bool) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (dualGate w.length g).op.eval ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false) =
      !(g.op.eval (g.inputs.map fun i => w.getD i false)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with h | h | h
  · unfold dualGate; rw [h]; dsimp only
    cases hall : g.inputs.all (fun i => decide (i < w.length))
    · simpa [GateOp.eval] using dualGate_and_oob w g.inputs hall
    · simpa [GateOp.eval] using dualGate_and_all w g.inputs hall
  · unfold dualGate; rw [h]; dsimp only
    simpa [GateOp.eval] using dualGate_or_aux w g.inputs
  · unfold dualGate; rw [h]; dsimp only
    cases hi : g.inputs with
    | nil => simp [GateOp.eval]
    | cons i rest =>
      dsimp only
      split
      · rename_i hlt
        simp only [GateOp.eval, List.map_cons, List.map_nil, getD_map_not w i hlt, List.headD_cons]
      · rename_i hge
        have hwi : w.getD i false = false := List.getD_eq_default _ _ (Nat.le_of_not_lt hge)
        simp only [GateOp.eval, List.map_cons, List.map_nil, hwi, List.headD_cons, List.any_nil, Bool.not_false, Bool.not_true]

theorem dualGates_wires (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    ∀ w : List Bool, wiresFrom (dualGates w.length gs) (w.map (!·)) = (wiresFrom gs w).map (!·) := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) := hgs g (by simp)
    have hrest : ∀ x ∈ gs, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun x hx => hgs x (by simp [hx])
    rw [wiresFrom_cons, dualGates, wiresFrom_cons]
    change wiresFrom (dualGates (w.length + 1) gs)
      (w.map (!·) ++ [(dualGate w.length g).op.eval
        ((dualGate w.length g).inputs.map fun i => (w.map (!·)).getD i false)]) =
      (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).map (!·)
    rw [dualGate_eval w g hg]
    have hstep : w.map (!·) ++ [!(g.op.eval (g.inputs.map fun i => w.getD i false))] =
        (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).map (!·) := by simp
    rw [hstep]
    have hlen : (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length = w.length + 1 := by simp
    rw [← hlen]
    exact ih hrest _

theorem wiresFrom_length (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    change (wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])).length = _
    rw [ih]; simp; omega

theorem dual_size {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : ∃ x, f x = true) (s : ℕ)
    (h : HasCircuitSize n f s) : HasCircuitSize n (fun x => !(f (fun i => !x i))) s := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hout : C.output < n + C.gates.length := by
    by_contra hge
    obtain ⟨x0, hx0⟩ := hf
    have he := hev x0
    have hlen : (C.wires (List.ofFn x0)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn x0)).length = _
      rw [wiresFrom_length]; simp
    have hdef : C.eval (List.ofFn x0) = false :=
      List.getD_eq_default _ _ (by rw [hlen]; omega)
    rw [hdef] at he
    exact Bool.noConfusion (he.trans hx0)
  refine ⟨⟨dualGates n C.gates, C.output⟩, dualGates_ok n C.gates hfan, ?_, ?_⟩
  · simpa [Circuit.size, dualGates_length] using hsz
  · intro x
    let y : Fin n → Bool := fun i => !x i
    have hxy : List.ofFn x = (List.ofFn y).map (!·) := by
      rw [List.map_ofFn]
      congr 1; funext i; simp [y]
    have hw : (⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x) =
        (C.wires (List.ofFn y)).map (!·) := by
      change wiresFrom (dualGates n C.gates) (List.ofFn x) = (wiresFrom C.gates (List.ofFn y)).map (!·)
      rw [hxy]
      have hdg : dualGates n C.gates = dualGates (List.ofFn y).length C.gates := by simp
      rw [hdg]
      exact dualGates_wires C.gates (fun g hg => (hfan g hg).1) (List.ofFn y)
    have hlen : (C.wires (List.ofFn y)).length = n + C.gates.length := by
      change (wiresFrom C.gates (List.ofFn y)).length = _
      rw [wiresFrom_length]; simp
    change ((⟨dualGates n C.gates, C.output⟩ : Circuit).wires (List.ofFn x)).getD C.output false = !(f y)
    rw [hw, getD_map_not _ _ (by rw [hlen]; exact hout)]
    exact congrArg (!·) (hev y)

def oldF : (Fin 7 → Bool) → Bool := fun x => Nat.testBit 340266769509335477071657771971695869952 (tableIndex x)
def newF : (Fin 7 → Bool) → Bool := fun x => Nat.testBit 340282366920938458759454799094951755776 (tableIndex x)
def donorToTarget : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def targetToDonor : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]

theorem transferExact
    (old : HasCircuitSize 7 oldF 9 ∧ ∀ t, HasCircuitSize 7 oldF t → 9 ≤ t) :
    HasCircuitSize 7 newF 9 ∧ ∀ t, HasCircuitSize 7 newF t → 9 ≤ t := by
  have forward : (fun x : Fin 7 → Bool => !(oldF (fun i => !x (donorToTarget i)))) = newF := by
    funext x
    revert x
    decide +kernel
  have backward : (fun x : Fin 7 → Bool => !(newF (fun i => !x (targetToDonor i)))) = oldF := by
    funext x
    revert x
    decide +kernel
  constructor
  · rw [← forward]
    exact relabel_size donorToTarget _ 9
      (dual_size oldF ⟨fun i : Fin 7 => Nat.testBit 56 i.val, by decide +kernel⟩ 9 old.1)
  · intro t ht
    apply old.2 t
    rw [← backward]
    exact relabel_size targetToDonor _ t
      (dual_size newF ⟨fun i : Fin 7 => Nat.testBit 14 i.val, by decide +kernel⟩ t ht)

end PEqualNP.Outside.V_meta_101419__k9.Transfer

theorem PEqualNP.Outside.V_meta_101419__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759454799094951755776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759454799094951755776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  exact PEqualNP.Outside.V_meta_101419__k9.Transfer.transferExact PEqualNP.Outside.V_meta_101419__k9.Aux.originalExact
