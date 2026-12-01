import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97469__k7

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

def f_m5s3_4278222848 (x : Fin 5 → Bool) : Bool := (4278222848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4278222848 : List ℕ := [0x1000000000c48000000000000000c300000000000000000000000000000000000061000000000000000000000000000000000000000006e8000000000000000a55269147a30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038400910000000000000000000000000000000000000000000ea003a6000000000003c8000000000000000dc000000000713ba00e180000ef8580000000000000c28600354940043c0000002e0000000000014b0000000000000000000000001b6d27176a00000020400ce000000000000000000000010300000000000000000000000000000002a0e4a7d38000000002e40000000000000000000000340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f800000bc00001287c480000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000003a000000000000000000000e7800ae00000000000bd803221c1580000000000000000000000d80000000000000238000049000000000000001b5c4006800000000000000f800002540000000000000453c2243f888022000000006a000009c0000000000000ac00000000000000000000000000000000000000000002cdc00000000000000000013c000000000000000000000000000002b0000000000013e000000000000000000000000000000015400000000000000000000002a00001761659cb4452210c84005d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c651f0f49400000000000000000000000000000000000000000000000000000000000039400df800000000000000000000000000000000000000000000003920000000000000001fc00000000000708007800321dcc600000000000000000000000000000648000000006b000743600000000000000bf003237c000031c007f00177c20000003c080ef800da000000000e90000000000000000000000000000000000008dbe8000000000000000003000000000000000000000000000000000002fe00000000000000000000000000000000000000700028b44a1d0a82000000000008c8000000000019c0000000000000000000000000000000000000000000000000000000000000000000002ae00cae5200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bb9ecaec568000000006dc000000000000093002d20044bd5e80000000010d92801110e58a2c0000b266ec7622c00000007339400000000000000000000f6002e40000b4001da00d3000000000000000000000019dd280000000000000000000000000000160ae429bcc4a5108680e10088281a08,
0x100000000000000000000000000000000000000000000000000000000000000000000011d0000000000000000000000000000000000000000000000000000000000396000000000000000000ff000000060000022600be8006849000000000d900000000000000000076994000000001ab00000bc6b4380000000000001143dc1c000000318000053971f60000003bc000030c8ee2ae800000000000018dad80000000000000000000000000000000000032f100000000000000000018300000000000000000000000000000000000000608000000000000000000000000000000000000000000000007e99801b6dc00002f40000000008d00460000000000000000000000068800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aa00000000000000016a0000000000000000000000000000000000000000000000000000000000000000000002420000000000000000000000000000000000000000000000000000000000748000000000000000003a20000000004800000000000000f0b600000000000003720000000000000703b3dc0000000ee0000166b2d0001e200000000109854540000003acfa0060b0347a9790015e0000668cf040000000aa000029a00000000000000000000000000000000000000e0c8f45b37980000000065b2fa8000000000000000000000000000000000199cc69c0000000000000000000000000000000000000000000000023000a0007a000880000002f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000000009d4e26c00000000000000000000000000000000000000000000000000000000000000000000023c00000000000000000000000000000000000000000000000000000000000000000e6000000000000000000001fa000000280000000000000007400009f800000000003620000000013b0000000004c00000000000000000000054000000000000000000001d0000000000000000000004c00000000000000000000148000000001a8000000001d400000000000000000000000000000000000000000012600000000000000000000c98000000000027200000000000000000000000000000c900000000000001379a800000000000000000000000000000000000000000000000ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3c20000039a18e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e41987600000000000da0000000000000000ed80000000000000002580000df6f00000004b0000000000000000d6b136075d797f5c0040d700185000000000ac8000000000000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bd000000000000000000000000000000000000000000000000000000000000000000037961000000000000000000000000000000000000000000000000000000000000000ddd800000000000000000000000000000000000000000000000000000000000006eabc0000000000000000000000000000000000000000000000000000000000002be0000000000000000000000000000000000000000000000000000000000002ef6e5d000000000000000000003ab06628022c0000002ac00002ac06000000000000000000007cbddf0d651a8940000000000000000278000000000000000000000000000000000000000000000e36d2a6eb74b9a9bb1d7eb2a0c2914823f198bc50030f8100000000000000e14caa5495901a9d45079fcf2134282374f5a93e16c5c012e202900c09000025a20078300000980502e1b00001a40100230000000334000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000011a0000000000000000000000000000000001c600000000019800000096010000095b5400000000000970000000000006000000000070000000000000f002620000058000000001d000004a800000000000001b80000000016c0000000009c00004a4820000000004d00002504c000024e059a002656f000000000000017c0000000000000000000067800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f2000000000000003826000000000000000000000000000000000000000000000000000000000000000000000000008f80000000000000000000000000000000000000000000000000000000001ce00000000000001b253e68000178000031c0000000321500000000000001ae0000000000000000009900000016d00001f89d170000000000000000000e40000005b000005a414640000000000000118a431000000000000032000ad0000000000000000000000000005ac0000c7a7198000000000000034d36000000000000000000510000000000000000a14d0000000000000000001400000000000000000009e0000000000b97801256ab300000bc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d20000000017e001c46000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4278222848 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4278222848

def c_Sw_m5s3_4278222848 : List ℕ := [0x100700502700302154306e0006924043f31550060da00f1b10a81ad0602fc0201ab03d1a903c1a70492fb0722f90852f70712ff03a1af03b5c602f7160707040335b404805600c0590db3010da15312f6930e32a312e4050345fd03074c0284580a905d12947601146401c41001b2ad01300701a76a00d75801860801493302c30301f1b300e05b00b98703f4ca0014b80034ad0157f00009db12600045e45a4463f33572050ab0a90202ff0a52f70a71ae00f1a70dc1b10df2fb0dd5970db1a905c2fd0742f905e1ad0731ab06b6ff05d5ab05b6fb0a65af06a30301f1b300e98703f00093245e45a4463f330015205c0590db16015a01015915f15515e15715d15d0160009323001b01a71520dc15c05600c0590da6f915b6e60dc05b00b98703f0004594464043f330105c0da15a4570e974b1596f61585fa1574020a940b04a2a312e3000206ff08640512a2fd0605ae0735a60e81ac00f1b112b1ab03d1a903c1a70491af03b2fb0722f90852f70715c602f5b404871607005600c0591282ff12705d12947601142202e46401c41001b76a00d61a01275801860801493302c30301f1b300e05b00b98703f4ca0014b80034ab0e77f00009db12600045e45a4584463f33572050ab0a90ad15801054202715b06f0040070090e42aa0192a912d2a51302a71311570e51550a915312f0030216930e32ad01315d01600701a00093242341140a4023f32a20a915615a0101591555731540004232a815c1561541520090e40a95530e400800700502700302154306e0006924023f31550060a915315a01015915215d0160009322a715615415213115115a01015915015d0160009322a515615415213014f2aa0192a90e32a714e2a514d0006932ac2a20e30e55520a90080070050270030215430840006924023f31570060e50070050270030210090aa5430610006923f32a215300612f04700806d5600ac15201015708315d01615b0ab1590821550810009324114043f32a312e0101590e61570e51550e45610471530aa5520a900800700514c15b14b6a214a00302115d01600701a6930e30009324114023f32a92a62a42a212d1492aa0192a91482a71472a51462a31450006d02ac12c0203010e22fd0a830301f98703f0002fe2fa2f82f61b105c12b0803000206f90e12fd0605a807f30301f98703f0004584052fe2fa2f82f61ad05c05712a0e01b00d35b505f59607d00046544641105d1290a71ae00f2f60201a706c1ab06b2f905e1ad07e1a905c1b10df2fd0de2fb0dd3010dc5a90465af06a6fb0a65ab05b5970db6ff05d6e70da30301f1b300e98703f00045e45a4584463f32fe05912800f1a706c1ab06b1ad07e1a905c5a90465af06a5ab05b05800c1af0a505d07d5970d30570331b10d970503a1b300e05b00b98703f00046545e45a4584462ff1271441ae00f1ad1431ab1421a91411a71401b300e98703f0005971b00d30062030592010441ff0431fd0421fb0415ea00a0b00090ad0d875a13f0ab01875913e3520a435513d35112a34f12934d12834b12735713c2070d320502c93203f4bb0324b800349b0043590a32090050af0087f00009db12600098703f0062010d71ff0241fd01e1fb0236070d661a0120aa0090b100a5eb12a20313b75613a20502c0ad04593203f2070d574c0694ca0014b70d44ad01549b0042090050af0087f00009db12600098735112a02c2040062070d393203f2010441ff0431fd0421fb0412090059db1260009875eb20212a0062030592010441ff0431fd0421fb0415ea00a0b00090ab00d76b1390ad0d274413820502c93203f2070a24ca0014a505a49b0042090050af0087f00009db12600098734f1290062030592010441ff0431fd0421fb0415ea00a0b00090ab00d76b1370ad0a074013620502c93203f2070a14ca0014a104049b0042090050af0087f00009db12600098734d1280062030592010441ff0431fd0421fb0415ea00a0b00090ab00d76b1350ad0a074013420502c93203f20709f4ca0014a104049b0042090050af0087f00009db12600098734b1271334461327ee1317ed13005a12f7f100449a12e40607c0060d193203f98612d0ae12c7f312b7eb12a7e91297e71287e51277e31260009db126,
0x12a30822a71312a51301580102ad01315d0160009322aa15a1561541520080820ee6ab19f2a80192a719e2a519d2a30832ad01355a08800093240a2aa15700800306e19c1540101570ec15b06f2aa0192a319b15919a2a90b76a51992a510269919854919754d1962a710169d1951530570090222ad01315d0165550665430790009324043fc3f83f200506b02200806d54306115201015b0ab1590821570831550812a205915d0160009324234113f20040591002a80191580102a51302a713115719415519315b0b62ab0785720b45600b56b00770020070090225430271530592ad01315d01600701a0009324234113f22a20040590aa0080070030b45730ff0004232a215300600405900c0590fe0570485b60fd5b503b1ae0441ad0594570e945119244d1914111902ff1274670fc75b0d874b18f45309274718e7450d27410a046401c75818d20400620305645f02945b0254590282010261ff0551fd0541fb05344707560b0527530fb74f0b374d0455fd0515f30505ef04f5ed04e73b0910ac0090b100a5eb0213560022070420ab01405b00b98703f4bb0324b80034b30174af01d4ad0154ab0e74a70364a505a4a304d4a104049f04c49d04b49b0042090050af0087f00009db12600060835005c04418c5a60e805800c0570337050653000202fd0602fb0902f908f2f708e30301f05b00b98703f0004654564102fe1ad05c0590de2fc0202fb18b2f918a2f71896ff0865ae06b1aa00f1a70441a905930106570403305600c0590431b104130301f1b300e05b00b98703f00046545e45a45845245044c4102fe1ae1ac05c0441886f31872fa0202f71862fd0742f905e6fb0fa5aa05c5a20f930301f98703f00045a4523002fe1a905c0570591852fa0202fd1842f91836f11826f90e16ed1812f71805a017f59c17e5a806c30301f98703f00045845044c3002fe1a705c05704400f1ab06b1a905c1a706c5af06a5ab05b5a90461b300e98703f00045e45a4581b01ae1ac0590430f83560a40b100a5eb04234b09f34d0a13530f73550f634f0a249b0043590a37f00009db12600035020704200f1af08d1ad0645c717d1ab0631a90761a70625b517c47717b46517a05800c05717961b1786091775970d31b104105d1764461750b00f83560a434b09f34d0a13530f73550f634f0a22060211b300e05b00b98703f4ca0014b80033590a37f00009db1260005eb3500420e23000202ff0d92fd0a82fb1742f91732f717230301f98703f0001b105c0410af15a0101590ad15708415506e00054315c1520270101590f515b0871570b01550f41530f354e0f25560f155a0f000200700508c43117140a1703fe16f62916e00916d60216c4060ef5fe16b5f616a0b00090ad1690ab0216d012c2ad01315d01600701a93302c2040062030592010441ff0431fd0421fb0414d808b4b30174af01d4a703649b0042090050af0087f00009db1260005eb2060210ee2a80196ab0b22ab06f0040070090ed55b1682a51302a71311570ec54d16715508a55708715a02700302140b03560302d75202945e0a915312f6930e345b02574f0315fe0894060da2a30db3f216644707573b1652ad01315d01600701a41001b93302c2040063560022030592010441ff0431fd0421fb04160801498703f4b80034b30174af01d49b0042090057f00009db1260005eb2060ab02102754306e15401015708855b0b10040070090475600df1590dd00302100069241140a3f315c15a1520060271641560101550eb00056015c15a1581520df04700806d5600ac15201015708315d01615b0ab1590821550810009324113f32a30db0070090470050275600eb54306e1540101570db15b0da15312f0030211590dd6930e30004114063f32ac2a215c0060da0ea0080070050270030215570b05430840006924063f31570060db0070090ea0050270030215570875430af0006924063f315b0060da0ae5551630080070050275430af15a0101550da1570db1590dd00302115312f6930e32a312e2ad01315d01600701a0009324114043f30ae0e65610470080070050270030215430ad0006924113f31590060dd1625540ae0080070050270030215430840006924043f31570060db1615540ae008,
0x11a70622fd0742f905e5b505f0b100a5eb02135600220704230301f1b300e98703f4d808b4ca0014b800349b0042090050af0087f00009db1260006fa4654112fe2fa2f605d02700f1af08d1b10c61ab0631a70625c70685aa0c55b505f1a91151ad0c405c0162fd0742f905e6fb0c340708247601146401c45b02576a00d75801874f0313560022070421b300e98703f4ca0014b80034af01d7f00009db1260009325ff3011520ab0161b86ae1b755e1b62a60192a50c16a911455810c2a91b52a31b41540101590f540f1b315b0b669e1b254e0f27031b115706e5600b53fe0814631b02ab0786b007700200700506f0090223f30ae7570d640b04a4090954050804100656ff05d6fd1136f90c270411205800c0570485b503b1ae0431ad0876060d754302745f02945d03945902875302d75103874d0306020676000945fc0262000062050ef15d01645b0254760111fd01e46401c2ad01300701a74f0312031111ff1101fb10f76a00d61a01275801840708235600220704205b00b98703f4ca0014b80034b70d44b30174b10374af01d4ad0152090057f00009db1260009325ff3011520ab05c01606f2aa0192a310b15a0101570882a710a15910d6a910855b0b16ab0b215508a2a90932a510e2ad01315d0165570bf6a70c000093240a40840615200800506f06f2aa01915a0102a909315910d15510c2a50c12a310b1570882a710a6a70c05570bf5591096a910855b0b16ab0b20040590090223f30ae40512a40909540b04a4221074100652ff03a6fd1066ff08671607070403305600c05904645f02945d03945902854302747601146401c75302d75103874d0302ad01315d01640708276a00d7580186020676000945fc0262fb0902f908f2f708e5ae0735ac0be5a807f35600220704205b00b98703f4ca0014b80034b30174b10374ad0157f00009db1260009323012011ad1520ab05c08700f1ab03d1a903c1a70495c602f05600c0590431b10411b300e05b00b98703f00047745e45a4581ae1ac05c0430fa5aa07e1ac00f1af03b1ab03d1a903c1a70495b40485c602f05600c1b104105d0820590a62ff1af2fb1ae2f71ad6fa1ac45b02547601146401c74f03176a00d7580180aa0090ad0835fe0840b100a5eb0213560022070421b300e05b00b98703f4ca0014b80034af01d49b0040af0087f00009db1260009324073011520820892040061ff0241fd01e1fb02320302a61a0126080140aa0090ad08320103e0b100a5eb0212070424ca0014b800349b0042090050af0087f00009db1260005fe4070840821ad0641ab0631a70625c70685b505f47601146401c76a00d7580180aa0090ad0831af1050b100a5eb02135600220704298703f4ca0014b800349b0040af0087f00009db1260009324072fe2fa2f615205d0821045fe0892040062030562010261ff0551fd0541fb05360b0525fd0515f30505ef04f5ed04e2070424bb0324af01d4ad0154a304d49f04c49d04b2090057f00009db1260004070ad0830062030562050892010261ff0551fd0541fb05360b0525ff1045fd0515f30505ef04f5ed04e0ac0090ab0bd7790bc4850bb5d40ba43008c00400700308240a1ab5ae1aa45f0297530834110e00090b96d012c1b000f2ad01300701a1a90760b100a5eb0213560022070421b300e98703f4d808b4bb0324af01d4ad0154a304d49f04c49d04b49b0042090050af0087f00009db1260009325b44071ae1ac1aa1a615205d0820821550f42ab1a915b0871570b055a0f06a61a85560f100093240b4071520080030820062010671ff0241fd01e1fb02320501b20302a60302d61a0126080140aa0090ad0fb0b100a5eb0212070424ca0014b80034b301749b0042090050af0087f00009db1260007534100830d53500429db1260002070421012a60192a510269d1a76991a654c1a55481a42a90b72ab0786a51036b00772a306d00200700902255405754306115208100506b2ad0133f30ae00707c00093241140a4064043fe3fc3f806b1a32a60192a90936a71a269f1a12a51a02a308155608a54e0b815408215706e2ab07815b0b66b00775600b50020070090225430272ad01315d01600707c00093241140a4063fe3f21520040811002a8019,
0x15eb0213560022070421b300e98703f4ca0014b80034b50964a70362090057f00009db1260009321ac1520ab0590100101550b854f1223ff0585f70cb7460924520ca5a20f900405942202e41001b3f302b20400620109460103875003905d0271ff0241fd01e1fb02320302a45c07a30101661a0126080145ac0c75eb02135600220704298703f4ca0014b80034b10374a70362090057f00009db1260009321a91520ab0590100a52fe0202fd1d72fb1d62f91d52f70a705d02730301f98703f0003001af06e00f1af08d1ad0641ab0631a90761a70625c70685b505f47601146401c76a00d7580180aa0090ad09173a07544607d5970d31b11d40b100a5eb0213560022070421b300e98703f4ca0014b800349b0040af0087f00009db12600030005d0270c61b00d35aa0c559607d05c04460901b41106b3f909e3fd09d3ff05840503440b03520400620305645b0253510692010261ff0551fd0541fb05344707560b05240708360309c74f0b374d0455fd0515f709b5f509a5f30505f10995ef04f5ed04e73b0910ac0090ab0160b100a5eb02135600220704298703f4bb0324b30174af01d4ad0154a70364a505a4a304d4a104049f04c49d04b49b0042090050af0087f00009db1260009323011520161212a60192a31d32ab1d26bb1206b51d16b31d041b11f4151cf4131ce61311e60d1cd60b1cc76211d75c1cb75a0fc46e11c4681ca4660fe5be1c95b81c85b60fd2a90932a510e05800c0570485b503b1ae00f1a90101ab06c15508a1a705c1b104105d0276a70c05570bf2ff03a7041c72fb0722f70717161c600405941001b42202e3f302b6fb0c320400640708420103e5ff0161ad06e1ff0241fd01e1fb02346401c20302a2ad01361a0127580186080145eb0213560022070421b300e05b00b98703f4ca0014c31194bd1c54bb0324b80032090057f00009db1260009323011520ab01608645f02975302d6fe04a60203540a06f40906e0090225430795ae0735ac0be00405905600c41001b42202e3f302b05d06805906a2040064760111ff0241fd01e1fb02320302a40708420103e76a00d61a0126080145ff0165c60645eb02135600220704205b00b98703f4ca0014b80034b30172090057f00009db1260009323011ad1520ab06e10645d0397510386fc09560007b35600220704298703f4b10377f00009db1260005ad4093012050ab05706e06a45f02975302d60203540a06f40907b00902260103854307975003900405945c07a42202e41001b3f302b5ae0735ac0be61a0126080145eb02135600220704298703f4ca0014b80034b30174b10377f00009db1260009324062051ad1520ab05906a1c42a40192a91c32a31c22ab1c169f1c06ad1bf2a71216bb12041b11f61311e76211d46e11c5be1be3ff05840d11b5f70cb6050987460927540974520ca4600c905800c05702f00405947601142202e41001b2ad0133f302b76a00d61a0126080145c703d5b00c85a211a5eb02135600220704205b00b98703f4ca0014c31194b80034b50964a70367f00009db1260009322051ab1541520ab05c06c02945e05d75302d6fe04a60203540a06f40907b60103875003945c07a5ac1bd4070845ff0163000dc1530575550664050345fd03074c0284580465a806c00902205800c54307905702f00405947601142202e41001b3f302b76a00d61a0126080141b10415c70495eb02135600220704205b00b98703f4ca0014b80034b30174b10374ad0157f00009db1260009322051a70ab05c05c01015d1bc15b1bb1591ba1571b930104a6ff05d45f02975302d60203540a06f4070845ff03174e02545a05b5aa05c40907b60103875003945c07a00902205800c54307905702f00405947601142202e41001b1b10413f302b76a00d61a0126080145c703c5ac0c75eb02135600220704205b00b98703f4ca0014b80034b30174b10374af01d7f00009db1260009322051a91541520ab05c01005942202e3f302b20400620103e5ff01615311858111700200700508c4310ba5d50bb4840bc1ff0241fd01e1fb02320302a7780bd61a0126080140aa0090ad09173a0754461290090b91b000f1af1056d012c2ad01300701a9331163000201ad0c41ab0631a9076,
0x10014b80034b50964b30174b10374af01d4ad01549b0040af0087f00009db12600093220105c0190062050342010265fd03074c02845812a4040660040070030b40090472ff03a1ac00f1ab03d1a903c1a70494221072fb0722f90852f70715730ff5600ac1b10411af03b5b40484100657040335c602f7160704760111ff0241fd01e1fb02346401c20302a76a00d61a0127580186080145540570aa00915201000701a0ad01b3000160b100a5eb0213560022070421b300e98703f4ca0014b80034ad01549b0042090050af0087f00009db12600093205c05701f00f1ab03d1a903c5c602f05600c05901f1a705c1ad01620402047601176a00d0aa0091b10410ad01b1af06e0b100a5eb0213560022070421b300e05b00b98703f4ca00149b0040af0087f00009db12600093230005c01604345f02945b02545902875302d74f03174d0306020675fe03e5fc0262000064760111ff0241fd01e1fb02320302a76a00d61a0126080140aa0091af06e0ad01b1ad0160b100a5eb02135600220704298703f4ca0014b80034b30174af01d4ad01549b0042090050af0087f00009db12600093230020405c0200c81aa00f1a90c75b10c95ad07a46109775509860411b45d03975103860007b40c1d84081090040070030d042e0cf0090221a705c6260ce57f0cd55c1255581245430610aa00915201000701a1af06e1b10410ad01b1ad0163f302b0b100a5eb0213560022070421b300e98703f4d60cc4b50964b103749b0040af0087f00009db12600093230020505c05901f12a2ff03a2fb0722f90852f707170403371607005600c05904645902874d0305fc0344040660040070030d000902242e0cf3f302b20400620103e5ff03174e0254760111ff0241fd01e1fb02346401c20302a45a0326260ce76a00d61a01275801860801457f0cd5540575430610aa00915201000701a0ad01b5a807f0b100a5eb02135600220704205b00b98703f4d60cc4ca0014b80034af01d4ad01549b0042090050af0087f00009db1260009323001ad05c0160202ff03a70403305600c05906a2fd0602fb0902f908f2f708e20400640708420103e5ff03174e02545a0323010161ff0241fd01e1fb02346401c20302a61a0127580186080140aa0090ad01b05d0685c60641ac01047601176a02e0b100a5eb02135600220704230301f05b00b98703f4ca0014b80034af01d49b0042090050af0087f00009db12600093215201000f1ab03d1a903c1a70495c602f05600c0590101b10411af06e05d02747601130101676a02e3560022070421b300e05b00b98703f0009321ac15201007e5ab05b05800c05703370503a2fe02046401c2fd06075801805d0272fb0902f908f2f708e35600220704230301f05b00b98703f4b80037f00009db12600045a3001ad0ab03206b3ff0583fd09d3f909e40b03541001b6080444050342040062030561ff0551fd0541fb05335106960b05260309c2010265fd0515f709b5f509a5f30505f10995ef04f5ed04e40708374d0452070424bb0324b30174ad0154a70364a505a4a304d4a104049f04c49d04b2090057f00009db1260009320ad05c01b06b3f909e3fd09d3ff05840503440b03541001b2040066080442030563510692010261ff0551fd0541fb05360b05240708360309c74d0455fd0515f709b5f509a5f30505f10995ef04f5ed04e05d0270ac0093010160ab00d0b100a5eb0212070424ca0014bb0324b30174ad0154a70364a505a4a304d4a104049f04c49d04b49b0042090050af0087f00009db12600093276a15202e06b3f909e3fd09d3ff05840503440b03541001b2040066080442030563510692010261ff0551fd0541fb05360b05240708360309c74d0455fd0515f709b5f509a5f30505f10995ef04f5ed04e0ac0090ab01005d0273010160b100a5eb0212070424bb0324b30174ad0154a70364a505a4a304d4a104049f04c49d04b49b0042090050af0087f00009db1260009321ac1520590100cb5f60583fe12274609254e0b84520ca00405915406c5a211a42202e41001b3f302b2040062011236050987540974600c95b00c81aa00f1a70dc1a90101b10411af06e05d0271ff0241fd01e1fb02320302a30101661a012608014,
0x104345f02945902875302d74d0306020675fc0261ad03220000645b0254760111fd01e74f03176a00d61a0120aa0092031111ff1101fb10f0ad0835fe0841af06e05d02740607c20502c3011160060d19320030b100a5eb02135600220704298703f4ca0014b30174af01d4ad01549b0042090050af0087f00009db12600000000f1b10c61a71e01af1df1ab1de1ad0c41a91155aa0c55a81dd2fd0742f905e45b02574f0b345902874d0456fb0c34070830ac0090ab00330002705c00b0b100a5eb0213560022070421b300e98703f4af01d4ad01549b0040af0087f00009db12600093200300700311700508c4310ba0090b91b000f1ab0631a90761a70625d50bb5b505f1af08d1ad0645801186d012c4840bc46401c5c70681520102ad01300701a7780bd75801847601105c00b76a00d3560022070421b300e98703f4d808b4ca0014b80037f00009db1260009320ab0030c26f808045902874d0305fc0344040660040070030d000902242e0cf3f302b20400620302a1ff0241fb0236260ce60801457f0cd55405754306105800c05701f2010191fd01e61a0120aa0090ad01b30001615201000701a0b100a5eb02135600220704205b00b98703f4d60cc4ca0014b80034ad01549b0042090050af0087f00009db12600093205c00b0192ab0782a71dc2a50c16b00776ad1db6a91142a90b741006540d1da4090956a51032a306d7041127011d96fd1130020070090ed5b503b46109745d03940b04a1ae0431ad07f7550987510386ff05d5a904655c12555b0f355812460412360009445b02574f0315fe03e0050664050806f90c245f02945902847601146401c75302d74d03076a00d75801855405705800c0aa0091520102ad01300701a05701f0ad01b3000166020675fc0260b100a5eb02135600220704205b00b98703f4ca]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4278222848 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4278222848) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4278222848 12 c_Sw_m5s3_4278222848 (by decide +kernel)

theorem lb_m5s3_4278222848 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4278222848 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4278222848 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4278222848

def f_m5s3_4294934528 (x : Fin 5 → Bool) : Bool := (4294934528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294934528 : List ℕ := [0x14b8000000000000000006d0000000000000000007100000000000000000037c00000000015c56c0070c000000000000000004a400000000000000000591f6001e879000000006619765995650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b6759a0000016c000000000000001097f40000000000ce7f00000000001bd6f000000000016b001fb00000001330013200000000aa00000000000019f00000000000000033dff00000000000000000000000000000000000000006700000000000000012c000000000000199001ab6a9a96a1a7000004a127499258540051c000dcf700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d01c0011f4791d470000000000023044000000000000000005b000000000000000000000002e00000000000000000000000000000000000000000000000015c0000000000000000000000588000000000000000000000000000000000000000000000001ec00001190000000000000001640000000000000000000000548000000000000000000000052c00000000000000000000002dc000000046000000000000032c00000000000000000000001f4f00000000117000000000028c00000000000045800001461f800220751d0731c800866142fdcb729c97200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e7000000000000000000000000000000000000000000000000000000000000000000000000000001eb000000000000000000000000000000000000000000000000000000000000000000000000000000000000053800000d3348c432400000000f0002e55857400000000015659e09000000000000095418005940000000001be4d000000000000000055000fc2c0000000000069809b80000000000001388040037400000000009f8000000000000000000015068250000000000000390e2000000000000000754006c0000000000000644000000000000001e100157370000000000000000fe0000000218000000000019c00001ae6418f4698e634001604a0fc490f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000685ed12cf23ac00000461143011000820005a166000005a8002ec0024000001bb4dc000000000100408ca19000001b90013b00000001b6000007e8007dd3a778003a800000002048e148000000038d2f00000000006dc0053151000002300074c0000000001b50000000000000e75352448d22485203600057c00001d0691150a815020130080503409,
0x1000000000000000000000000000000000000000000000000007a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c0ec00000004060d0020609435000000000084000334000000000000000005548500000000000000000000394000000000000001040d866000000000000000000be2b0008140000000001c20008b002040000000000705933980080c0000000000a810847000000000000000000bc4b400000000000000000759b1000000000000000701920000000000000000013c3ecde0000000000000006fcff000000000085800000001f12a000000002b5ecfd58c0000000520f800000000380003d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689fe001d800000000d5090180000000000000001700000207000000000033000000005a40000000244980000000000000006e936000000000040c00000001e9070000000000000004c5307e4000000000000000e06cdf800000000ec27400681390000050c0000000000000d09c000000000000000000ab000000000000000000003840000000001d400000678af0000000000000000012b6c80000000001d10000066d3d00000748d700000698000000000000000f3001a500000002170000000041000005b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d00000001856090d5fc0000017000004440060400000002680000000000000000000000178000000000000000000000030c0000000000000000000000088000000021d840010c5f8001b8000000000000000000000032000000000000000000000001b40000000001830000000000084000000000000000000000020800000000000000000000002e800000000000000000000001fc00000000000060000000001bc000000000000000000000025c0000000000000010b00000144006bd4400000000005f40009c0000000000000000000000000006318b629896200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000794000000000000000000000000000000000000000000000000000000000000000000000000001e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020b0000000000000003e43916800000000000026c00000000000000000210000000000000000004d400001cd000000000014c00001e200000000002b4000000000000000002a4000015e00000000002b80000000000000000019400000002f40000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bddd568e9000000000000000001cf000000000000000000000000000000000000000000000001dc564b20000000000000000000076dda7640000000000000000000000000000000000000001e02c400000000000000000000000000000000000000000000000000000000000000000003a000000000000000000000000000000000000000000000000000000000000000000003b4485b800001421300000000000000000077c0000000000000000000061369ad0000000000000000000005145715124410f42800000000010e00000000000000000000000000000000000000000000000000000000008a290a5364a629dc6505404fd3e2d8b52d0b37314a525e37d00000000000000000018cd6188a114108288d413c93280600004e1e58644d8706406001761c11401c04000005d4290480c000005e01000c0b6b0db340010001b0000000000000000000000000000000000000000000000000000000000000000000000000007bc0000000000000000000000000000000000000000000000000000000007b8000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000005d00a000005cc860000000000000400000000000000c000000000000800000000000001b00000000000c500000000000bc005e57206800000000000020000000000008d00000000000e8000017117c00000000001f000005c032000005bc0f5f0005e831000000000000000174f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000540000006b000000002e0780000000074000000010c1600000000002660f8440000000000000008353d5400000000000000030800000000000000000000338385600000000000000025800584000000000000000c7000000000000000000001dc785800000000000000002c3b8920000000000000003040054c000000000000000fa739d7000000000000000278d13d4000000000000000c68290500000000f1000001d84d7b000000000000000071225a300000000265dc000a08f7d4000006a84c00001c784800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007980000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294934528 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s3_4294934528

def c_Sw_m5s3_4294934528 : List ℕ := [0x108a2ad00f15d0026ed0dd5a80dc59c0db00093245845044c3012a21a71520570080051180121ad0541ab0531a90671a70661af03b5ad0655a50465991295b403405600c05d02a5971121b11173f31770590a76fc0526f40644080794000336e81285580635500513001161520019330da15d12315b12215912115712015511f3551ae54411546401645d02145502044702675801c75103274902b73b0274490500ac00473d1760ab0150b10256090105eb0872020073560d92010741ff0731fd0721fb0711b301105b00b98706f4b80094b101f4a901949b00e2090060af0037f00009db16e0003f52062040051151ad59602a05c08998706f0004463f23011b11170292f70a62f90a52fb0d82fd0a42ff0a31b01ac30302898706f00093235430020411600115904e15b04f15705f15504d15d0029331ab2a20142ad1aa2ab1a92a91a82a71a72a51a66941a51530d70005443f500511511e60a01d0aa0040ad0775fa1180b10255eb0744ba00d4ab02e49b00e0af0037f00009db16e00020107411d60a01d0aa0040ad0d05f21170b10255eb0734ba00d4a303949b00e0af0037f00009db16e0001ff07311c60a01d0aa0040ad04c5ee1160b10255eb0724ba00d49f01e49b00e0af0037f00009db16e0001fd07211b60a01d0aa0040ad0885ec1150b10255eb0714ba00d49d03149b00e0af0037f00009db16e0001fb0710142ab1272a91262a71252a51246921a45431a32a30781520012ad00f0090d615d12315b12215912115712015511f0009325453f53f30051771a25ec0a220400720111e1ff11d1fd11c1fb11b20301060a01d6080150aa0042070130ad0704ba00d4b800949d0312090060af0037f00009db16e00073d3f53570b01761a15621a00080622aa0142a90d52a70612a50a02a304f15a0012ad00f15d00215904515704415502f1530430009326b056041341117500115904515704415502f15306056101700800800519f0030d46a219e15d00200709c15b0d56b311a0009324134114022a92a62a42a20d400115704415502f15306056101700800800519d0030d46b319c69a19b15d00200700a15b0611590a10009324134113fa2a72a42a217400115502f15306056101700800800519a0030d46b319969619815d00200700a15b0a01590d315709f0009324134113f62a52a217301700807856004315200115d00215b04f15904e15504d15705f0009324134113f42a31721972aa0142a91962a71952a51942a31930006d02ac17119205800c05703a5b70d25a609e05b00b98706f0004674561ad05c17019159e19005800c05703a5b70d105b00b98706f00046744e1ab05c16f18f1ae0121ad18e1a918d1a718c1ab1191b301198706f0005971b011218b2fe0292fd18a2fb1892f91882f718730302898706f0007243001100072030102011181ff1171fd1161fb11560801c5fb0775f30d05ef04c5ed0880ac0040ab0427591103521143551860b10255eb17335117234f17134d17034b16f35718520711220501893206f4b80094ab02e4a303949f01e49d03149b00e3591132090060af0037f00009db16e00098706f01820400720711293206f2030872010741ff0731fd0721fb0712090069db16e0009875eb1730072010741ff0731fd0721fb07120304b5ea0250b00040ab02d75b1843530867501830ad07674a18220501893206f2071114ba00d4ab02e49b00e2090060af0037f00009db16e0009873511720072010741ff0731fd0721fb07120304b5ea0250b00040ab02d75b1813531107581800ad09d74217f20501893206f20710f4ba00d4a303949b00e2090060af0037f00009db16e00098734f1710072010741ff0731fd0721fb07120304b5ea0250b00040ab02d3530860ad07520710e20510d75b10c75010b73e10a4ba00d49f01e49b00e2090060af0037f00009db16e00098734d1700072010741ff0731fd0721fb07120304b5ea0250b00040ab02d75b17e35308675017d0ad07073c17c20501893206f2071094ba00d49d03149b00e2090060af0037f00009db16e00098734b16f17b44617a7ee1797ed17805a1777f100e49a17640209c0060cf93206f9861750ae1747f31737eb1727e91717e71707e516f7e316e0009db16e,
0x10af0037f00009db16e0005b65b55a54133f620515a1581560d01cf5420f23f307d5eb08e0ac0040ab01560902241101700800800513c0030235630f156002f15400115d00200700a0b10f09330185ef0ef15314c4b800949f01e49b00e0af0037f00009db16e0005474133f620515a1581560d000115508d15708b15314b55103354b0ae54d0e00040080090175601751591ce00305b6b105a2aa0142a90d42a71742a51733fd14a5f51cd3fb0b65f30d02a317241002260801c7590164650247050592fe0292fd0b505d02a4010583f707c3f50a244702615b0ee2ad00f15d00200700a5971125f90ed5ef04c5ed08873b0279330182fb0b42f90b32f70b235606230302898706f4b80094a90194a508c4a303949f01e49d03149b00e7f00009db16e0004134023002051b01ad0ad0570a006234b10934f10f3511113551442060d934d0a098706f9db16e0003560621cc6ff0e42fc0292fb1cb5ae1332f91492f714830302898706f00045e3002fe1ab05c0570e41ca1ac0121ab1c91a91c81a71c71b301198706f0005d41b01ae0cf0292f70a62f90a52fb0d82fd0a42ff0a31b011259614705600c0591c672411005d0ec4851464461452060072030876290305ea0252010741ff0731fd0721fb07130302805b00b98706f4d801a49b00e2090067f00009db16e0003002040b109c0374310360040086290300090d60b01763f414300314235410a5530e94020865440d71520011550e715b0e86d017173c0501570b01590b12ad00f15d00200700a44807b9330185980664d801a7f00009db16e0003573002051b01a705908600800507900302340905641201b60105560a01d0aa0040b114120411635510b0090eb5630ea5580635530e91520011550e715b0e81570b01590b115d0029330cf35308600709c0ad03273c05075002144807b45c0355ac0af5980664ba00d4b101f0af0037f00009db16e0004023573001b01a705908600115b05715904915703e15504815303d58103c0020080050374310360090476d01712040072ad00f15d00220304b6290309330cf0b017600709c2071443f41432010741ff0731fd0721fb0714d801a2090067f00009db16e00073d40235735535210b0080050790090170031424090564100225600435580635530e96010556080151520017500210aa00415d00200700a0ad07715b0e81550e71590b145c0351570b05ac0af0b11419330185fa07a4b80094b101f4ab02e0af0037f00009db16e0004033573543002051b01a705910a1c52fe0292fd1402fb13f2f913e2f713d30302898706f0003001af05c0d510e20600720510d20304b0b00040ab02d75b10c35308675010b0ad07573e10a2010741ff0731fd0721fb0714ba00d49f01e2090060af0037f00009db16e00034d0a01c43521142060d998706f3591139db16e00035635435034e34c34a0620622aa0142a90d52a70612a50a02ad00f0009322a215b0080610142ab0622a706115a0011591392a90a96a50df55313815708b54b0ae3fb1c32a512b1550e654713c3f71c24050a86f91c14030ad6f71c06ef1bf69912a6eb1be3f90de6ed13b05800c0571182ad00f15d00205b00b98706f00093246545e45a45845645245044e44c44a3012a21b015205c0080050df0142ab0622a706115a00115713655b1352a513140b1346a713015513a55712f6ff0e45ae1bd2a90a91591396a50df5531384070ac4050a84030ad6fb0ab6f908a6f70e55aa0685a81375a609e1ac0121ab11c1a911b1a71181af03b2ad00f15d0025b40341b301198706f00093246545e45a45845645245044e44c44a3012a21b01520570080051180142ab0622a50a015a00115512e2a91bc2a71bb54f0aa3ff12d1591ba6ab1b96f312c15713655b13540b1346ff0e42ad00f15d0025ae1335a20e300093245e45244e3012a21ab15205700800511c0142ab0622a706115a0011591b82a91322a51316a713055712f4070ac6fb0ab5aa1b71570e215512e54f0aa3ff12d6f312c2ad00f15d0025a20e100093245a45244a3012a21a915205700800511b0142ab0622a706115a0011571b61591b51551b454d0e03fd1b35551b25491b16f11b05a01af2a90a92a512b6a50df69912a4050a83f90de6f9,
0x145f0c245308144702675801c7530c17470c073b0270ac0040ab0156090102020072070130b109c2050d95a20e31aa0b05971121b10a33560622010741ff0731fd0721fb07105b00b98706f4b80094b30bf4a707f49b00e2090060af0037f00009db16e0003001570a40a62f60292f90a52fb0d82fd0a42ff0a330302898706f0003001b10a30040ab05c0ad02777904073a02648506944602a05c0d55d40be1ae0121ad0ef7050592fe0292fb0e62fd0e72f90e02f70e81a70b01a91df9330da15d1500b10e959711254a08b3560623030281b301198706f4d801a49b00e0af0037f00009db16e0003001b01aa1570b00a040307a41201b20400720301060801c75901646502460a06a05600c75b02c0590bd46717045b06d45706c74f09574b0765fb0770ac0040ab0ef05d1de2070130b10e95b21555aa0683560622010741ff0731fd0721fb07105b00b98706f4ba00d4b80094af06b4ab02e2090060af0037f00009db16e0007043002fc1b01ad1570ef0292f70a62f90a52fd0a42ff0a31b00121ad0941a70932fb0bc1a90e11ab16f5b11545a50416f50a75a30bb44f07e46105d4550204530817430f47551537490917471525f20b66040b75f80585f61513fa0ae40c0904000333fe0aa0040081af0d50030233010f80090f700700a05800c41201b4100224300f69330da05702420400715d15046602c46401620301020701358003e56304a55c0ba55008054e0e254a08b6280f575a02d60a01d7580426080153560622010741ff0731fd0721fb0713030281b301105b00b98706f4d801a4ba00d4b80094b503f4a90194a707f4a30392090067f00009db16e0007045b31570b00ab05c0ef00800303c0050376d01712ad00f00700a93301843103658003e00904720409c6290304d801a7f00009db16e0003001570b10e913d1ae0121ad0b21b301198706f0002f71b01aa1a81a60e800115904915703e15504815303d58103c0020080050376d017115b0ee2ad00f15d00200700a93301843103600904720409c6290300b00040ab05c0ad02777904073a02648506944602a05c0b51ac0125d40cf1af1405971123560621b301198706f4d801a49b00e0af0037f00009db16e0003002fd1b01aa1a81a60e713f1ae0121ad0b41b301198706f0002fb1b01aa1a81a60e613e1ae0121ad0b31b301198706f0002f91b01aa1a81a60e00040ab0150ad0776090225fa07a4110174020eb0080e05531dd0b114f5600441560d415b1dc1591db60a0f34120d99330184ba00d4b80094ab02e0af0037f00009db16e0003002051b01ab0d91da2fe0292fd1d92fb1d82aa0142a911a6b21d72f91492f71480040080030232ad00f00700a2a305f2a509f56304a2a709230302898706f0009324133001b01ab1570080e016f05d02a46602c44f07e44702675a06a74309d73b0270ac0040b10f05ef0ef5971193f70d90ab01d60b01b3560624ba00d4a303949f01e49b00e0af0037f00009db16e0004123002051ab0d900115b05715904915703e15504815303d58103c0020080050374310360090476290306d01710b00040ab01d2ad00f15d00200700a0ad04c60b01b9330185ee07c4d801a4ba00d49f01e0af0037f00009db16e0004123f73002051ab0d90080030230090170050335630f156002f55008d15400115314c5460d43fd14a5f51d67440b94501d55a01d44010583fb0b65f90915f30f474802074207e45404144e16f05800c05d0695d40cf1b114d05703a48404046602c41002277805c75a02d6080150aa0040ad04c5ee07c15d00200700a1af03b3f60d00b114f9330185b70d15b40b85a405360a0f335606205b00b98706f4d801a4ba00d4b80094a90194a508c4a303949f01e0af0037f00009db16e0004132051ab15a1581560d40e00040080091d354c14b54b1d20031d11520011550e615d00200700a0009325463fc3fa3f715a1581560d400c05904105d06905703a45502048404046602c74909177805c75a02d0aa0040ad14e5f80586040b740003340c0900040080091d00030235630ea55c08f5500511520011550e65470d015d00200700a5d40cf0b10f01af03b9330181b114d5ef0ef35606205b00b98706f4d801a4ba00d4b503f4a901949f01e,
0x12010741ff0731fd0721fb0713030281b301105b00b98706f4cc1ee4c41ed4b80092090060af0037f00009db16e0003000b005c02800115904515502f1530435610170080b415b0ee40905640716140307a6010555ff1605fb15f75002174e06d74a06c45c03545a0bd4561705ac0545aa0681ac0121a907c5b410070505915d00200700a93301841002241201b1a708620400705800c46602c4640162030100570a075a02d60a01d7580426080150aa0040ad0771570a41ab0a51b10a32070131af0d53560622010741ff0731fd0721fb0711b301105b00b98706f4ba00d4b80094b101f4af06b4ab02e2090060af0037f00009db16e0003002ff0b005c0590011590ff1550c91530635590790040080030235630b300041340840640215c15a1560080060b41ec1580011550f11530ea00056315c15a1560b307c3f60d05ef1eb15915815b15973e09693301841201b44a0fe20400705800c2030100570a060a01d6080150aa0040ad0771570a41b10a32070135b70c35a406759a0fd3560622010741ff0731fd0721fb07105b00b98706f4ba00d4b800949f01e2090060af0037f00009db16e0005b53001a90b005c07c1ea5c01e91a80121ad0b57111e81af0d505d02a4470fc6e71e75971121ab0a51b10a31b301198706f0004713002fd1a60590b11e65c81e51a80121ad0b47191e41af0d505d02a4470fc6e71e35971121ab0a51b10a31b301198706f0004793002fb1a60590b00b31ac0121a91e21ab0a51b10a31af0d51b301198706f0003002f91a605c0a60121ad0d21a90c31a70c81af03b5b603a5b403446602c4640161ab0a51b10a375a02d7580423560621b301198706f4ba00d4b80097f00009db16e0003000ab0570a01e12fc0292fb0bc6fd0656f50465ac0fb5a40671a80121a70a62f915b2f715a2ff05970402446401675801c6090102020072050a06ed0dd1ad1e005600c0590fa59c0771af0d505d02a59711245d0214590c74550204510b944d06e4470261ab0a51b10a375103274d0c674902b7450f97410c573b0273560622010741ff0731fd0721fb0713030281b301105b00b98706f4b80094b101f4ad0c44a90194a508c4a105e49b00e2090067f00009db16e0003002060ad07700115b05715904915504815303d58103c0020080050376d01712ad00f15d00200700a93301843103600904720409c6290300b00040ad02b7480204540466f40bc2fa0292fd15d6f908a5a80dc0ab02d75b02c46703a1570a45b70c85a409335606230302898706f4d801a4ba00d4a90190af0037f00009db16e0004584503002fe2f82f61a70570a60f200806154315e15a0d01590b12a317241002260801c75901646502441201b70505960a06a2fe02975b02c2fd15d2fb0bc46703a6f908a6f50465b70c85b415c5a80dc5a40931a60121a90a02f915b2f715a6ed0dd1af0d559c07705d02a2070135971124590c745502044d06e3f707c3f50a24470263f307d0b10251570a41ab0a51b10a374d0c674902b7410c55ef04c5ed08873b0275eb08e9330183560623030281b301198706f4ba00d4b80094ad0c44a90194a105e49f01e49d03149b00e7f00009db16e0003002051ac0ad0570a001b60a06a4130d075b02c3f707c15b15915915846703a5ef04c1570a41b10a39330185b70c35b41575a40673560624ba00d49f01e7f00009db16e0003002051a90ad0570a00a040307a5fb07741201b20400720301060801c75901646502460a06a70505905600c75b02c2fe0290590bd4671702fd0b52fb0b42f90b32f70b25aa0681ac0121af0d505d02a45b06d45706c44702659711274f09574b07673b0271ab0a51b10a31a91561a70db3560622010741ff0731fd0721fb0713030281b301105b00b98706f4ba00d4b80094af06b4ab02e49b00e2090067f00009db16e00059c3002060ad0770e42ff05970402405600c0590bb05d02a46401645f0c245308144702675801c7530c17470c073b0270ac0040ab0156090102020072070130b109c2050d95a20e35971121b10a33560622010741ff0731fd0721fb07105b00b98706f4b80094b30bf4a707f49b00e2090060af0037f00009db16e0003001ab0a50592fe0e470402405600c0590bb05d02a464016,
0x14022051560770121ad0541ab0531a90fd1a70665ad0355a504159b0fe59907b45d02145502044b09644905075103274902b73f07573d0700ac0040ab07705800c05703a5b707a05d0283560621b301105b00b98706f4b101f4a901949f01e49d0310af0037f00009db16e0004671b01ae0b003a0d21ac0121ab0d11a90c31a70c81b301198706f0005b71b01ae07a04356101715200100800800302315904e15504d0050795630b32a207c15708b3ff1515f71527460814520bb3f90ca5f110474006e44c0fa5a20e159c15640905660105575002145c0355ac0fb1a80121ad0771a70861ab07a15b0593f31636e716241002241201b44702920400705800c20301005d02859711220701305703a60a01d60801515d00200700a9330053000183560622010741ff0731fd0721fb0711b301105b00b98706f4ba00d4b80094b101f4a707f4a105e2090067f00009db16e0005b64671b01ae0b00ab0770aa54e0e200400800302300901741201b41002220400720301060a01d60801520701356304a56004400700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80092090067f00009db16e0003fe1570b00ab08b00800302300910200503356304a55910155008015607c2a31723f51763f90ca5f110474006e44c0fa59c0db40905640105841201b4100226010555f909120400775002174802073c05020301045c03545404144807b20701360a01d6080155ac0af5a409359806600700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80094b101f4a90194a105e2090067f00009db16e0004671a715a0b00ab05c05908600115904515502f5610171530600080080030230050795630b315d00200700a9330053000180004134114083f82a215a15607c0ff1580011550c915306355907915d0029330053000180004083f815a15600507902175105545c1036000566fc0524080790040080090175600455580ff1580d40030235630b315707a3fb0b65f30f474207e44e16f41201b41002220400720301020701360a01d60801515b05915d00200700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80094b101f4a30392090067f00009db16e0004673f21ab0b00ab05c05907a0ae54a08b00400800302300901741201b41002220400720301060a01d60801520701356304a56004400700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80092090067f00009db16e0003fa1570b00ab07a00800302300509000910256304a55c0ba55910115602a40716140307a40d0b76051535ff1605fb15f75405d46015474e06d45a0bd74a06c45617040905641201b41002260105520400775002120301045c03520701360a01d6080155b00945ac0545aa06800700a9330053000183560622010741ff0731fd0721fb0714ba00d4b80094b503f4b101f4af06b4ab02e2090067f00009db16e0004671ad15a0b00ab05c0590770f254315e0080612a304f9330053000180003f215b05900115904515502f1530435610170080b415d00200700a93300530001800041341140840640215a15602a1f53f307d5eb1f46e60fc73a02630001835606249b00e7f00009db16e0005964472050ab0590290cf1af0be5d506948404077805c0aa0040ad02773a02644602a0b10285971123560624d801a49b00e0af0037f00009db16e0001b005d02800115b05715904915703e15504815303d58103c0020080050370090474310362040072030872070ec6290305ea0256d01712ad00f15d00200700a9330053000182010741ff0731fd0721fb0714d801a49b00e2090067f00009db16e0001b00b105d02800115b05715904915504815303d58103c0020080050376d01712ad00f15d00200700a93301800904743103620409c1570a46290300b00284d801a7f00009db16e0003000180cf1af0be5d506948404077805c0aa0040ad02773a02644602a5971121b10a305c0283560624d801a49b00e0af0037f00009db16e0003000b00280b21ac0121a91f32f60292f90a62fb0b02fd0b11a70864781f24701f105800c0570a076c1f07641ef2040072030106080150aa0040ad0771ab0a51af0d52ff0591b10a3207013356062,
0x146309945502005d02875709874902b5b40b85a405315b0612ad00f00700a93300530001835606205b00b98706f4b70854a90197f00009db16e00060b2a22061b01ab0ad00802e2057040f841002220400720301060801c7590163000183560622010741ff0731fd0721fb0714b80092090067f00009db16e0005b54642060ad0570390df45f0c24530814510b944f07e45b20445920345720215305155103300400800302e7530c17470c07450f974309d44d06e7410c55ab2015a92005a71ff40f09a40d0834010644100387030cc7010846f504670402405600c05904146309946105d45502044b09605d02875709875508274902b73f0755b21665b01055a405300700a93300530001835606205b00b98706f4b70854b503f4b30bf4a90194a707f4a508c4a30394a105e49f01e7f00009db16e0004652a21b01ab1560ad00802e00115508d15305155109b1590a16a00ce2a60142a902e2a50352ab05a15b0616b005b2ad00f15d00293300530001800041140e40c4002a215600800302e0d315800115708015508d15305155109b6a01fe15d0029330053000180004002a515a00800303516515400115308f55d09755f0cb1591076ae1086ac0cd15d00293300530001800040e40c2a915a15600800302e02470503846401641105b75801c6b105a6090102aa0142020072a90cd20501b6ad0974130230020082a70920091020050902a509f55910140905240d0836fd06570108405600c0590352a305f56304a55c0ba15602a5b00945ac05446105d45d02105d0287550827510322ad00f00700a9330053000183560622010741ff0731fd0721fb07105b00b98706f4b80094b503f4b101f2090067f00009db16e00060b2061b01ad0ad02a01700807856004315200115904e15504d2a202a41003870402446401675801c60901020200720507715b07a4070ac4030ad6fb0ab6f70e545b06d45706c5aa0685a609e74f09574b0765ef04c4090526fd06505600c05903545d02105d0285ac0547510325eb08e15d0029330053000183560622010741ff0731fd0721fb07105b00b98706f4b80094b101f4af06b4ab02e49f01e49b00e2090067f00009db16e00060b2061b01ad1560ad02a0142a91072a70a115809c4050a82a50a06f908a2ab05a6b005b0020080050860091fd4590c741302a74d0c640f09a7030cc5b21555a81375630b315b07a4070ac4030ad41003840d0834090526fb0ab6f70e57040247010846fd06505600c05903546309946105d45d02145b06d45706c75709875508275103274f09574b07605d0285b00945ac0545aa0685a609e2ad00f15d00200700a93300530001835606205b00b98706f4b70854b503f4b101f4af06b4ad0c44ab02e7f00009db16e0004652a21b01ad1560ad02a1fc6af0cb55e16515400115308f55d0976ac1fb2a60142a909c2ad00f15d00293300530001800040e40c4064042aa2a42a215a15815600309c0011550c91530635591066a81fa1590d315709f15d0029330053000180004082a515a0080030a013a1540011531f95571f85551f76a61326a40a915d0029330053000180004064042a915a15815600309c1262a80142a71252a51242ad00f9330053000180006932aa2a208b0121a90671af03b1ad0941ab1051a71645a50465b40345b108405600c0590a77000836f406440c09040003355c08f5500511520df46105d45f0c245b06d4590c745706c4550204530814510b944f07e44d06e44b0967550827530c174f09574d0c674b07674902b7470c07450f974309d7410c573f07505d0289330053000183560621b301105b00b98706f4b503f4b30bf4af06b4ad0c44ab02e4a90194a707f4a508c4a30394a105e49f01e7f00009db16e0004654082a21b00ad0080050860eb5531f60080612a304f93300530001800040215b07a0121ad0541ab0531a90671a70661af03b5ad0355a504159907b5b410005800c05d0280570241b111746401645d02145502044905044702675801c75103274902b73d07073b0270ac0040ab01560902270503841102a15b0593f307d0b102541201b3000183560621b301105b00b98706f4b80094b101f4a901949d03149b00e0af0037f00009db16e00060b5ee5ea408406,
0x10342040074640162030107580426080150aa0040ad0125b503b2070131ae01105d02859711215d00200700a9330053000183560622010741ff0731fd0721fb07105b00b98706f4d801a4ba00d4b80092090060af0037f00009db16e00041140e4084001b00b000d0140090f741201b4300f62040072030102070136280f560a01d60801558003e3560622010741ff0731fd0721fb0714d801a4ba00d4b80092090067f00009db16e0004001570b00ab01406e44c13b7411046ec0de5f00ca3000183560624a105e7f00009db16e0003f92050ab05901703300400800302356304a55008000700a9330053000180004134001570080140430080122a304105600c05920c40d0b73f50a27040f820400720301060801c75901646501460514e5ed08805d0283000183560622010741ff0731fd0721fb07105b00b98706f4b80094b503f49d0312090067f00009db16e00041140e4084002061b00ad01220b70720a46602c4130f375a06a60b0123000183560624ba00d7f00009db16e0004082a22062050ad05700801200800302300503356304a55008015607c3f90ca5f120941002260801c7590164650345b503b1ae01115b0591b11174010584470263f307d0b10255f90ed73b0275eb08e41201b00700a9330053000183560624b80094a90194a105e49b00e7f00009db16e00060b4082a22062050ad05700801202470503841101446403940f09a7030cc4090526fd0654010646f504605600c0590fe5b41575b22085ac0fb5a406759a0fd1a801244b0961ab02e1ad02a1a705473f07546309945d02145502060a06a75709875103274902b0ac0040ab02d75b02c46703a20701305d0283000183560621b301105b00b98706f4ba00d4b70854b101f4a901949f01e0af0037f00009db16e0001b01ae0b00110d60080785440d715200115b04f15705f3f404115904e15504d2a201415d00293300530001800046541140e4084001b00ad01420715a00115904515704415502f55e20656101715306000801415d00293300530001800046541140e4084002a21b00ad0140142a916a2a70ce6a91066a109b55806355005115200115504c15905315705d2ab05a6b005b2a503500200800508615b0612ad00f15d00200700a93300530001800046541140e4084002a21b00ad0080141086af0cb2a80142a709255e1672ad00f93300530001800040e2aa2a42a215700800305d0976ac0cd55c0ba2a80142a709215605415504c2ab05a6b005b2a503500200800508615b06100904340d0832a30413f512870108446105d6e91294090524010644100386fd0656f504670402446403905600c05907b7550825b415c5b01645ac0af5a409359806645d02145502044905075103274902b73d07005d0282ad00f00700a93300530001835606205b00b98706f4b503f4b101f4a901949d0317f00009db16e0002061b01a70ad05408f55d0976ac0cd2a80142a70ce6a109b5500511520011590532a503515b0612ab05a0090436b005b2ad00f15d00293300530001800041140c4002a21561540030541072a80142a70a12ad00f9330053000180002aa2a42a21590080530c95591066a816a2a80142a70ce6a109b55008d2ad00f9330053000180004084002aa2a42a215500304c16955c16815a00115904515704415502f56101715306015d00293300530001800041140c2a200904304356101700807815200115b04f15904e15705f15504d15d0029330053000180004113f42a304102446403905600c05904170503841101700807856004315200115b04f15904e15705f15504d2a202e5b40b85a405345502005d02874902b15d00293300530001835606205b00b98706f4a90197f00009db16e00060b2061b01ab0ad02e00115904515704415502f15b16956101755c16815306000802e40d0837010845b010541003870402446403905600c05904146105d4550205b40b85a405305d02875508274902b15d00293300530001835606205b00b98706f4b503f4a90197f00009db16e00060b2a22061b01ab0ad02e0142ab05a2a91082a50356b005b6af0cb0020080050332a709255e16755008015602e40f09a7030cc5b21664100384010647040246f504646403905600c059041,
0x100115b05715904915703e15504815303d58103c0020080050374312185d506948400000916d05c0891b00096d01712ad00f15d00200700a93300530001898706f0000000072070ec20304b35316c0b000020500b77904005c0891b00093000183560622010741ff0731fd0721fb07198706f2090069db16e0004840001153f42170040080032165982153f211744905044702673d07073b0270ac0040ab05c20701320500b77904069300c00916d05c0891b000900700a93300530001835606298706f4d801a49d03149b00e0af0037f00009db16e0004840b000008b2ab1272a321400069300c07d5eb08e3f211744702673b0270ac0040b10306280364302135d42120ab05c77904005c0891b000930001835606298706f4d801a49b00e0af0037f00009db16e00048420500b00115b05715904915703e15504815303d58103c00200800904700503743103620400720714544714705600c05921120304b35316c7790404850105ea0256290300b000905d0285d400d5971126d01712ad00f15d00200700a9330053000183560622010741ff0731fd0721fb07105b00b98706f4d801a49b00e2090067f00009db16e0001b000900115b05715904915703e15504815303d58103c0020080050370090474310362040072030872071466290305ea0256d01712ad00f15d00200700a9330053000182010741ff0731fd0721fb0714d801a49b00e2090067f00009db16e0004850b10100cf1af0be0005d41b000d00720301020505860801c5f90ed0ac0040ab04275901646503405600c0590a74550206f406474901540000d40901240f0174100145b503b05d0282070131ae0113000183560622010741ff0731fd0721fb07105b00b98706f4b80094a90192090060af0037f00009db16e0001b00b00090915f80582040072030106080150aa0040ad02b2070133560622010741ff0731fd0721fb0714b80094a90192090060af0037f00009db16e0007494010b001516b6072102040072030106080150aa0040ad09875609946220f70209a05800c0570344640167580172070133000183560622010741ff0731fd0721fb07105b00b98706f4b80094b70852090060af0037f00009db16e0005b440f0b005c01720e60616b20400720301060801c0ac0042070130ab0423560622010741ff0731fd0721fb0714b80094b70852090060af0037f00009db16e00075840f0b001702220400720301060801c0ac0040ab0427590164650147050382070133000183560622010741ff0731fd0721fb0714b80092090060af0037f00009db16e0005b44100b005c01410005800c05703405b00b98706f0007045b446505c01402145c10375103205800c05703446401675801c0ac0040ab0156090102020072050566010126fc0522070133000183560622010741ff0731fd0721fb07105b00b98706f4b80094b101f2090060af0037f00009db16e0005b44090b005c01205575002145c10305800c0570344640167580420aa0040ad20d35606205b00b98706f4b80094b101f0af0037f00009db16e0006fd6015b40b005c0120f758003d15200115904e15504d0080080030230050792a207c5630b315b0593f31636e71623f901741201b4300f64470291570146280f560a01d05800c057]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294934528 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294934528) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294934528 12 c_Sw_m5s3_4294934528 (by decide +kernel)

theorem lb_m5s3_4294934528 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294934528 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294934528 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294934528

def f_2 (x : Fin 5 → Bool) : Bool := (4278222848 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4278222848

def f_3 (x : Fin 5 → Bool) : Bool := (4294934528 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294934528

def f_1 (x : Fin 6 → Bool) : Bool := (18446742976353796096 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨3, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨3, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨3, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨3, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨3, by omega⟩ ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (15 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (15 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920937254546778505576936636416 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ true x)) t' → 6 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true ⟨(fun k : Fin 6 => (23 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (23 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 12]⟩], 13⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 7 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97469__k7

theorem PEqualNP.Outside.V_meta_97469__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254546778505576936636416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254546778505576936636416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97469__k7.upper, PEqualNP.Outside.V_meta_97469__k7.lower_0⟩
