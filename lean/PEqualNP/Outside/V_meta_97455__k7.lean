import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97455__k7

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

def f_m5s3_4290833088 (x : Fin 5 → Bool) : Bool := (4290833088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4290833088 : List ℕ := [0x1000000000000000000d736800004b0000000d680372003e80000000039b7000001d8ea00006440000006480000000000000000000000000000000000000000a5d2a9348a380000000000000000000000000000000000000000000000000000000000004780000000000000000000000004530c0000000000000000000000000000000000000000000030800000000000c18000000000000000000000000700000000000000000000000000000000000000036c0000000000000000000000000017a0000000000000328000000000d500000000028ea9a89400000006c00000000021105e29f0000190c7000000000005e72600000000000768000000006a4018d000000163006300000000000000000016eb6aa54c0000000000000000000000000025e000000000000000000009800000000000000000000000000000000000000000000000000000000000000000000000014c0000000000000000000000000000000000026200000b0000000000000099000000000000000000000000000000000000000000000000000000000000000000000071800000000000000000001b20000000000000000000000000000000000000000001c200af8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf00000000000000009a80001980000000000000000006b80000000000000009a000002000002b75a000000000140000160000000000998000012000000000000000000000feb35800002ae0000000f0000000000000000000003d8000000af0000000000012600000000000ae80000002b58800000057000000000000000000000000000001261e03074391c0dc6c00a180000000000000000000000009f800000000000000000002840000000000000000000000000000000000000000000000000000000000000000000000000000000c40000329be0000000000000000000000000000000000000000000000000000000000000000000000000000002e400005c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4800000000000000000204000000000017300000000000002da64b4000000000000000000000000000000016e000000000000000000000000000000000000000009000000000000530000000000000000000020000000000000b380000000000000000000000000039d004a592c5600000000000000000000000000000000000000000000000000000000000000000000000000000001180000000000000002ad5500002ca00006cc00000000000000000000000000000000000000007200000000000000d3000000000000000000000000000c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000188d20000001b0000000000006bd7000df800000000538cc0000001e977cd80000004e0000000000034ebaa90000000b09a2ea000000000000000302671daec7caf0f83c4c08080141614,
0x100000013a000000000000000000000000000000000000000000000000000000000034c00000000000000000000b7800000000000000000000000000000000000000000000000000000001d80000000000000000000000000000000000000000000000000000000000000000000000000000000016b0000000cd0000000009f0000000000000000005c00000002440000004f678003cb24000000000e00000000000000000013b00000676c00000000000000000000000000000000e8fb000000000000014bbd7e0000000000000000004040000005a800000000000000000000000000000000000000248680000000000244000000000cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6000000196de00000000000000000000178000059800000022400000000000000000001b50000000000000000000000000000000000000000000000000001a2c38000000000000000bc62400000000000000000000000000000000060801880000000000000000000000000000000000000000000000000000000000001b700000000000000000000000000000002fa00000000000000000000000032e000000000006b000000000000000045eb0000038b14000000000dbb20000000b9000036200d40003400a6540008e000000000000000000bd801f199000000000000033cf9ca80001510000356006163c0000000000164c726000000000000000000000000000000178720c019f002129e000034400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef0000000000000000000000000000000000000000000310000000000000226000000000000000000000000000000000000000000000000000000000000000000000348000000000000000000002a000000000000000000000000000000000000000000000000000000000000000001d400000023c0000000000000000000000000000000000000000000000000000000000000000000000000000000de00000000000000000000002400000000000000000008a00000000000000000000000840000000022f1500000dc000000001190000000000009c00008ec60000000000000000000000000000000023800000000000000000000b2000000000008b000000019000000000000000089000d600000000000004500000000000000000000000000004600000000000000000000000000000000000000000000141005000000000000000000000000000000000000000000000000000000000000c00000000dd801bc000000000000000000000000000000000000000062d6800000000000000000000000000000000000000000000000000034a0000000000000000000000000000000000000000000000000000000000000000000001d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e64338003e25d6a006ea6400580000000006db94aa46318000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fefe0000000000000000000000000000000001a10000000000000000000000000f6d000000000000000000000000000000000000000000000000000000000000006580000000000000000000000000000000000000000000000000000000000009713c00000000000000000000000051a8a4e268700000000013d4d8f800000000000000000001672090ab156aa54800000000000000000000000000000000000000000000000000000000000000130ba5e2f98096004eaa148a2cea9d46a1003cd41ba79000000000000000060b017ebe5eed0f49a7ea08caf5006fb811b8d47006000042468ae128100000840780e0a0000216110684c00008600400ce0000001250000000009200000000000000000000000000000000002900000000000000000000000000b00000000000001230000000000000000000000000000000000e20000000002200000000000000000000000850000000003f0000000000000000000000000000000000000000000001a80000000000061000000000218000000000001c000000000000c8000000000240000000020e2d000020d05000a40000000003a0000410300000000001b00002060000002040287c42220000000000000001a000938000000000000000004a000000000000000000000000000000000000000000000000000000000000000000ee000000000468000000000000000000025200003a40000000d4a12a000000000000000000000000000000000000000000000000000000000000000000000185d18000000000000073c35f0000000000000000000000000000000000001100000000000000000fe00000000000000000000000000000000000000000000000000000000000000000000000000000013600bf800012d00003340000001980000000000039001b000004b000003b8000000158bc0000000015a304a800012b00000920000000b8150000000000000000001700000000015dd0f700000000000000b6877d000000000000002a435d800000000000002d102e80000000000000000000000000000685000443d0000001440000000000000000000000000009bcd800000000000000000270000000000000000000000000000000000000000000000000000000000000000f000000000000000000000001240000000013900000d200,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4290833088 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4290833088

def c_Sw_m5s3_4290833088 : List ℕ := [0x19330022040244ac00d49f01a49b0010af0037f00009db1010005ef2a215703500e2a70892a50c22ab0412a90406c20886a00190020130050c10090ae42202b4000113fe03e61a04f5f80145f602d0aa0040b10055eb00b0ad03f3f30825480b92ad01015d00c0070129330022040244ca0154a80084a602c49f01a49b0010af0037f00009db1010005ef3f82a215a1581560250252070a92030392010381ff0371fd0361fb0355ea0050b008349b0012090247f00009db10100020402415f20002520315e1ff15d1fb15c1fd15b5fb02f60d0875f30865f10855ef03f0ac0040ab0832070b23560a84bd0844ab0184a301c4a101749f01a2090240af0037f00009db1010002040b008315a1fe0251fd1592031582011571fb1565fc02e5f602d4ac00d4a602c2090247f00009db1010002062040ab08302d5f703e0aa0043ff0ae0b104e0080130050c13f90b65480b915b0bb0030831590821571026930b50ad03c2ad01015d00c0070125ea03b9330024a602c49b0010af0037f00009db1010003f32a22050820bb57215542202b61a04f0aa0040b104e0080c02aa00e0ad03c2a90bf2a70be2a50bd2a30bc2ad0105ea03b9330024ca01549b0010af0037f00009db1010006923f320515b0bb04f61b02b0aa0044230bb0b104e0080130050825721540ad03c0070125ea03b9330020030835430664ca01549b0010af0037f00009db1010006923f320515908200f1550ba15303d5420820040130091030030836930b52ad01015d00c0070121571029330020003f93f32a220515a1580b60b62aa00e2a90b52a71532a51520006932ac2a20b50b915400f15315100054815c15a1581560b91505480b915400f15306554e14f3ff0ae0003f92a215c15a1581560091030140aa0045f90110b104e4010b80081020ad03c5ea03b9330025500b74a800849b0010af0037f00009db1010003f32a220515710200e2ab0b62a90b569208200401300314e2a50642ad01000701254303a2a70810009323f32a215700810214d15400f15314c54f14b0003ff2a215c15a1581560090ae14a2aa00e2a91492a71482a51472a31460006d02ac0ad1451ae0071ad1441ab04d1a904c1a701b1b30069870330002fe2fc2fa2f82f61b005d0ab1435d414205c04b9870330004854313011b10aa1411a60071b104b30001e2fd1402f913f1ab13e1a90805ad13d2f70b46f913c1ad0635a913b2fb0626f513a2ff0b37151391af0615c71385d11377231365d313505800a0570a945d13445913345513247513147713048112f48312e05d12d60112c5fd12b5f912a61912961b1286251276271264461250b00b23560a830301d1b300605b0099870334d61244d41234ca0154c81224b00604ac00d4a80087f00009db1010005eb2070a901e30104b2f704a2f905f2fb05e2fd05d2ff05c1b00071af07f1ad0491ab0b11a90b01a70af59612130301d1b300698703300044705c0570a90ae34b0a834d0a934f0aa3510ab35312035511f20611e9870333590ad9db1010003560a80252030392010381ff0371fd0361fb0355ea0050b00040ad07e75a11d0ab05b74911c3520ae35511b35110534f10434d10334b10235711a2071192050029320334bb07d4a800849b0013590ad2090240af0037f00009db1010009870330252030392010381ff0371fd0361fb0355ea0050b00040ad0ac74a1180ab05b7491172050029320332070ab4ab0184a800849b0012090240af0037f00009db1010009873511050252030392010381ff0371fd0361fb0355ea0050b00040ab02a74d1160ad05a7421152050029320332070aa4ac00d4a301c49b0012090240af0037f00009db10100098734f1040252030392010381ff0371fd0361fb0355ea0050b00040ab02a74d1140ad05973e1132050029320332070a94ac00d49f01a49b0012090240af0037f00009db10100098734d1030252030392010381ff0371fd0361fb0355ea0050b00040ab03476b1120ad0297401112050029320332070a84ca0154a101749b0012090240af0037f00009db10100098734b1021107ed10f7ef10e3f210d44610c00610b05a10a7f100149a1099320339861080ae1077f31067eb1057e91047e71037e51027e31010009db101,
0x115b03515909915d00c0070129330022040244ac00d4a101749b0010af0037f00009db1010006a42a52a20640ba15400f15303d5420163f308215b03515909915706415d00c9330022040240002a52a20090840d32a600e2a50932a90402ab0502ad0109330022040240006a56a12a208304b05d0235970e64470223f303b30001e73b0215eb03c2ff05c2fd05d2fb05e2f905f2f704a2040243560a830301d98703349b0017f00009db1010001b10ad04b02305c04b5970e61b003f2ff0b371518a0570322fd0572f90752f70744540266f70986ed0e52fb0627480484030273f90924470226f50e45f90115fb02f5f108573b0212040243560a89870334ab0184a80084a101749b0017f00009db10100042040e4003f23011aa0ad04f0475a10731a603946d05345b04445104644d03105800a76107274f07174505674102905d0ab3560a805b0099870334c10434af0424a50284a10177f00009db1010002fe2fc2fa2f82f61b01aa0ad05603f0d215400f1531895691885651874190d81570e356b1864150e061118541b0e261318460d0870ac0040ab0145f90114010190020130050366ba1836b81826b40df0b10055eb00b3f308215b0356a104115d00c0070129330022040244c30e14c10434bd0844a800849b0010af0037f00009db1010002ab2a21580080360c355408a15600f15306554e08d69f0c740401f3fe03e5fc02e5f602d0aa0040ad08760c0e04141811550675470970b10053f70555eb00b5ef0253f308215b0356b40df6a505015d00c9330022040244bd0844ac00d4a602c49b0010af0037f00009db1010002ab2a21580050360c02aa00e2a90bf2a70be2a50bd0090165431803f30822ad0109330022040240002a215b03500e2a50932a70892ab0412a90406a40706c20886a00190020130090ae42202b61a04f40401f4000113fe03e5fc02e5f80145f602d0aa0040ad03f0050251570350b10055eb00b3f30822ad01015d00c0070129330022040244ca0154ac00d4a80084a602c49f01a49b0010af0037f00009db1010005ef2a215a1580250de1a60385c606805600a05d0ab2f70dd71a17f05906f2f90962ff0542fd0452fb0956f60dc1b10aa6f80db6f40da6f10d93000831ab03745f06e75317e60217d40a17c46d05376117b3fd17a6aa17969d1786100d841817754d17644d03174117545b04445706d74f0d774b0945fe0d65fa0274060d540206c6a60d46a206b2a800e2ab0502a70d32a50936a408a5680d25550d115400f15317444b06a73f1735f00923f80255460364840d042605247603045802040401f4000117780cf61e08c76a03474c02a5fc02e5f80140aa0040b10055eb00b3f30820ad03f1570354300ce6d00ad2ad01015d00c9330022040243560a805b0099870334d80cd4ce0514ca0154c10434b30694af0424ac00d4ab0184a80084a101749f01a49b0010af0037f00009db1010005ef2a215a15800502501e2ff05c2fd05d2fb05e2f905f2f704a1b008330301d98703300046c45a44c3001aa1550ab0830071a90801af0611ad0635ad0cc5c70915a909005c00a47603045c08f45802005703805903976a0347500cb74c02a1a70ca9330022040243560a81b300605b0099870334ca0154b00604ac00d7f00009db10100046c45a44c3001b01aa1550ab0831721ac0071af1711a91705ab16f5bd16e1b300698703300046c45a44c1b01aa1a605903916d1ac0071af16c5a416b5a80c81a90c95c606847603045802045402676a03474c02a74805b3560a81b30069870334ca0154ac00d4a80087f00009db1010001b01aa1a60ab05703816a05800a05d1695ae1680570c85a916759b16605b00998703300045e45944a1ab0371656c30c25731642a400e2a708e2ab0c72a90c66c60c569e08d42605242202b3fe03e61e08c61a04f5f602d0aa0040b100557708b54f0655eb00b15200f3f30820ad03f1570351550672ad01015d00c9330022040244ce0514ca0154a602c49f01a49b0010af0037f00009db1010005ef5462a215a1580050361636971623f61615471602a800e2ab0506a408a0040130030c440401f5fc02e0aa0042a70810b10050090165eb00b3f30820ad03f2a50645550c354303a2ad010007012,
0x10099870334d80cd4ab0184a50284a301c49b0010af0037f00009db1010002a21580020150611ab04d1a701b05c00a0591a51b105c70e1a42fe01e2f902e46f1a345b04474f0d77631a25fe0d66120e22fb03e2fd0404060d541a1a147603045c08f6a60d456a0e305702c76a0347500cb45802074c02a2f702d45706d44f05874b0947430f95fa0275f207a40206c3fa0f86a206b54a09b2040243560a830301d05b0099870334ca0154c30e14b00604af0424ac00d4ab0184a301c7f00009db1010003002a91570ab00501505d1b00611ab04d1a701b05c00a05906f2fb0622f702d6f60576f504505b00998703300047745d4594563002fd2a91570560050401a01aa0611b105e1a701b05c00a0590a42f702d6ee07c93300220402405b00998703300047745d45944e3002fb2a915705603e0130050f70030193fd0774000115f50f65f80140aa0040ad05674404645007305800a05d01b5a00471a60071a90f51b105f0b10050090165eb00b3f30826a102b2f702d2a30f454c0f354303a1af0a31ad0a21ab0f20070129330022040243560a81b300605b0099870334a80084a502849b0010af0037f00009db10100047745d45a4593002f915705602e19f1a60071b104a1af0a11ad0a01ab09f1a90f19330022040241b30069870330003002f715702d0de1a60381b104a1ab09f2f601e2f90962ff0542fd0456f403245402674805b5c60682fb07b6f807847603045802076a03474c02a3560a830301d9870334ca0154ac00d4a80087f00009db1010003000ab05702c09d15400f15303d5420160080130050252a509e15b0353f30826a102b15d00c0070129330022040240002a215815600202506515200f15506754e08d5470973fe03e3f70555f602d69f0c65ef0250aa0040ad02f5fa02740206c6a206b2a800e2ab03600901654319e0b10055eb00b2a70f02a509e15b0353f30826a102b2ad01015d00c9330022040244ab0184a602c49b0010af0037f00009db1010002a21581560050250c557708b15200f1570816c708e1550675470973f70555ef0251590792a600e2a506442605261e08c6a508300401300302b0aa0040ad02e0090632ab0412a90400b10055eb00b3f308215b0352ad01015d00c0070129330022040244ce05149b0010af0037f00009db1010006a12a202b00f15906615703a15303d15509d5420162a50643f308215b0356a508315d00c9330022040240006a12a200906300f15703a15303d15509d54201600801300519d69a0ec3fb07a5f30861590792a600e2a50643f308215b03500302b6a50832ab0412a90402ad01015d00c0070129330022040244a301c7f00009db1010006a12a20ad02e19c1ac0071af09c2fc01e2f70dd2ff19b1a90c92fb07b2f909671a0ef6f80785c606805600a05d0610590391a70ca15400f15319a47603076a0e845c08f75019954d19830108461b02b6011973fd0775f50e742308840919647a0ee76e0ed61f05242719515709b54b1941ab03745802046d05345f06e45b0443fb07a44d03144b06a74c07676107275309a74f0711b104b5f308674102973f0590ac0040ab02e6c30896a919369c1923f70555ef0251590796c708e69a0ec0b10055fd01f2a600e5eb00b4050702a50643f308215b0356a50832ab0412a90402ad01015d00c9330022040243560a830301d1b300605b0099870334ce0514ca0154c10434b30694b00604af0424ac00d4a50284a301c4a101749f01a49b0010af0037f00009db1010006a12a200302b0611ae0071a90801ad0635c70915ad0cc5a90901b300698703300047745d4591b01aa1a605d0610611ae0071ad0631a701b5c70911a904c5a909005c00a0590eb7060ea2fe03f2f91912f70b46eb1902fb0956f10d90570786f918f2fd0571ab0376f709847603045802045f06e4030274670e93fd07744b06a76a0e874c07675309a5fb02f75b07e1b104b5f50e773f0595fd01f61b02b2040243560a81b300605b0099870334ca0154bb07d4b30694ac00d4ab0184a502849f01a7f00009db1010004224043f63010ad0840923f818e5f10855480b90ac0040ab02e5fd01f40507000201300518d15706400908469818c69618b0b10053f70555eb00b5ef0253f3082,
0x11a701b1a904c1ab04d59602305c00a05906f1af09c0570326f504545706d4470226f60572fc01e74b0ac73b0212fb00d4540267480481b104b2f70132f90150ac0040ab0145f90110b10054010195eb00b0020126a102b2ff0103f30822040243560a830301d1b300605b0099870334ab0184a800849b0010af0037f00009db1010003002a20060fa4510465a004705600a0590a474505605d01b1a600d6f00956ee07c44f0582f701374305a0ac0040ab0145f90110b10054010195eb00b0020126a102b3f30822040243560a805b0099870334a80084a50284a301c49b0010af0037f00009db1010003002fb2a200d08b15200f1550d15761bb5540c442605240401f61e0ed5fc07676f0ee74d0201570f547b0ef4590781a80071ab0a559f0fb15b03515900e05600a05d0171af0a71ad0a671b1ba6f907b0590a444f0581b104b74305a0ac0040ab0145f90110b10054010195eb00b0020126a102b3f30826ee07c15d00c9330022040243560a81b300605b0099870334ce0514ac00d4a80084a301c49b0010af0037f00009db1010003002fb2a21a600d0b11aa0075960231a904c4470221b104b2f901573b0211af0a71ad0a63560a81b300698703349b0017f00009db1010002fb1a60ad05d0171b905d0235970b01a80071af0a31ad0a21ab0f21a70154470221b104b73b0213560a81b300698703349b0017f00009db1010002f90ad01510044d03105600a0590737410296ec07559c0ff05d01b4510462f70137450565a00473560a805b0099870334a50284a10177f00009db1010002f91a70ad0150af59602305c00a0590730571005a004759c0ff1a60071af0a11ad0a01ab09f1a90f16ec07445104644d0314470221b104b74505674102973b0213560a81b300605b0099870334a50284a101749b0017f00009db1010002f70ad01307f1ae0071ad0491a904c1ab04d5960231a701b05c00a0590eb4670e975b07e7060ea0570326f50542fb07c6ef1b82f90752f70746ed1b74540264470227480481b104b73b0210ac0040ab0145f90110b10054010195eb00b6a102b0020123f30822040243560a81b300605b0099870334bb07d4a800849b0010af0037f00009db1010002ff2a20100071af07f1ad04959602305c00a0570326f50542fe01e2f90152fb0252f70130590391a90fe1a70fd2fd02a30104f1ab03740f1b645802074c0765fd01f4050706af1b56a505046d05345f06e45b04444b06a2aa00e4211b476107275309a74f07173f0592a91b32a70792a50995711b200901654306645402644d0314470227480481b104b74102973b0210ac0040ab0145f90110b10054010195eb00b0020123f30826a102b2ad0109330022040243560a830301d1b300605b0099870334c10434b30694af0424ac00d4a80084a101749f01a49b0010af0037f00009db1010002a215900e00a05703205903905d02345402646d05345b04444d03144702274804876107274f07174102973b0210ac0040ab0145f90110b10054010195eb00b5970490020123f30826a102b1ac0071a90fe1a70fd2a30fc1af09c6f50459330022040243560a81b300605b0099870334c10434af0424a80084a101749b0010af0037f00009db1010003002fd2ab1b01aa15902a0071af0a71ad0a61b30069870330002fb1b01aa1a81a60250071af0a31ad0a21b30069870330002f91b01aa1a81a60150071af0a11ad0a01b30069870330002f71b01aa1a81a60131b14030275fb02f0ac0040ab0145f90114011b00040135521af5511ae0090165430661580150b10055eb00b3f30826a102b0070129330022040244ab0184a800849b0010af0037f00009db1010002a20020120381ab0a51a704759f0fb5a10fa05600a05d0ab1b10aa6f01ad6ee1ac2f90752f70746ed0e52fb07b6f80db2ff0542fd0456f40da05906f6f60dc4840d044f0587430f945706d74b0943000157780cf4510467450f64041ab0aa0040ad02f5fa02740206c3f91aa5f40775f207a6a41a96a206b6991a84001a73fc0f73fa0f84300ce2a800e2ab0365500b754c0f354a09b5491a600401300901654303a2a70f02a509e1560250b10055eb00b3f30826a102b6d00ad2ad0100070129330022040243560a805b,
0x10040ad03c0ab0145ea03b5f90110b104e3f20164010b80081bf5501be54303d15200f15b0bc1590fc1570f41551bd2a200515d00c9330022040244a800849b0010af0037f00009db1010000001bc59e0a505800a1aa03f05d0ab2fd0576f709805703240302745402644f0582fb0625fb02f7480481b104b2f70132f901574305a6f50e40ac0040b10050ab0145f90114010195eb00b0020126a102b2ff0103f30823000062040243560a805b0099870334ab0184a80084a301c49b0010af0037f00009db1010002a20050071ad049]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4290833088 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4290833088) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4290833088 12 c_Sw_m5s3_4290833088 (by decide +kernel)

theorem lb_m5s3_4290833088 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4290833088 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4290833088 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4290833088

def f_m5s3_4294961856 (x : Fin 5 → Bool) : Bool := (4294961856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294961856 : List ℕ := [0x1682ed58fe00001fa000000000000000000005e00000002e0000000000000000000019e005d00000000016c00008b800000000001f8005c802b40000000000082c12070280800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f68d7286000000000000000000000000000000000000000000000000000000000000000000000000000000000002a234a24046000010c0000000009a000000000000e6700000160000000000000000000008500000000000000000000000000041c00000000000000000000009ecf000006c801ab3f178b84e26128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c5595001f4f9000000000af00000a5000000000000000136948000000000000000000a94cfb00001f0000000000000000000000000000003b00000005200000000000000000000000000000000002b80000000028c00000000094000000000005100000d20c254000000000000000001bede6eb71b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146b1d8a8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015900000000093000a40041204000000000007d00000000092802280000000000093800c2af0000100000000000000000000000000000003f800000000000000000002b000000000000001f80000000000000000015a0000310ce682d164b0008ec72371a8c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a23249600000000000000000000000000000000000000000000000000000000000000000000000000000000000a0980cc8e4a000015d0000000000000000005a00001122fad666000000000000000000008800000000000000000000000000043800000000000001a0010f1f61a25101712048360c0500c0e04,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053d20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055c0000004880000315800000229ac0000000009e7a000000121000022a0000000000091800006a6700000a9280000000000000000000000000000008c7c0000000000000000cdab0000000000000000221ec0000000000000002a15c0000000001c7656d700000001b1400000000006b35c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001300000000012200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c800d39b80240002422c0000000021b5f0000001060000000008f0026a003680000b700228002900000000000000000000000000000002171100000000000000000000000000000000000084c3c00000000000b2000006a000000000531ed08000000000ea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aa00000000000000000000a4994012ba5001e6f10000074009880000f70000000000031c012d000000000000000049004c942f600001de00000000000000000000000007200980000000790000000660000000000000000000007000970000000003c00000208025800000000000770006e0097800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b098cf20055aa800008b000005d000000000004600000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000548000000000000000000000000000000000000000000000000000000000000002a20000000000000000000000000000000000000000000000000000000000002a0000000000000000000000000000000000000000000000000000000000000276d49200000000000000000000000000000000000000226b62f1ba50000000000000000000009c4ea729d4e269322c15884401f0f00000f50000000f40000000000000000000000000000000000bd5f2fd80c16111cd200000029c000029c000000000014c00000000000000e87143214d8c837a110600842c68eb30027d3ca004c01fee73b858320200001cc230581800007484c101d000013001000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec0000000000000000000000000000000000000000000000000000000000000000000000000000a980000000000022000000000000a800000000314000000001ca0e00001c8e300000000000000200000389940000000000f00001c20d00001c00576ba9d61a00000000000000013e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248000000000ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa00000000025c00003200000004d90c0000000005078000000000000018c0000000000000000003f00000004d19800000000000000000000000000000624ea580000000000000cb000000000000000000180fa9000000000000000b46400000000022740006c420000000000000000006d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294961856 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294961856

def c_Sw_m5s3_4294961856 : List ℕ := [0x12ff0462fd0685a90515a30602ad01215d00700701c1ae00b2fb0a22f90a19330581ab0671a70591ad0a31a90662f70a03030221b300a05b00598707600045945645545344e44a4484463542041b005c0a71120080030050b654f11100302800069e3ff2a81590060e41100040030090b554a10f0003fa2a61570060020b510e54610d00400300905d0003f62a41550060020e306d0080030050345440330003f42a215300600206d00915905f15505d15306d1570b555507100800300510c6a210b00302815d00700701c15b07069f06f0009324054023ff2a92a62a42a20e200915705e15505d15306d54f06c00800300510a69a10900304715d00700701c15b08515906e6a50500009324053ff3fa2a72a42a20e10091550b415306d54f06c00800300510815710769610600304715d00700701c15b0841590836a503f0009324053ff3f62a52a20e01050080030050345500b35440331520090030281550b215d0070070b115b06b1590821570b069f0af0009324013ff3f42a30a81042aa0112a91032a71022a51012a31000006d02ac0a400605907905704f5a607c5a30ae05b0059870760004564531ad05c0a300605706a05907b5a908159e07e05b00598707600045944e1ab05c06700605706a05907a5a908059a07d05b00598707600045944a1a905c06600605704f0590ad5a307f5980ac05b0059870760004534481a705c05900b1a707f1ab07e1a907d1ad07c5a206959f07b59b07a5a70790580060570441af0466f90786f30ab2fe0232fd0a33010ff2fb0a22f90a105d01b2f70a05970571b10fe3030221b300a05b00598707600093345945645344e44a4484460580661ae00b1ad0671ab0591a90581a70571b300a9870760005971b005700b1ad0671ab0591a90581a705759601b05c0060570a86f30fd05904e1af0686f605c1b300a05b0059870760004564534462fd2fa2f82f61b00a300b1af0661ad0671ab0591a90581a705759601b05c0060570440590456f90aa6ee05b1b300a05b00598707600045944e4462fb2f82f61b00a200b1af0661ad0671ab0591a90581a705759601b05c0060570440590436f90a96ea05a1b300a05b00598707600045944a4462f92f61b00a100b1af0661ab0591a90581a705759601b05c0060570a86f30fc0590a76e80fb1ad0a61b300a05b0059870760004534484462f71b00a00a45fb0770ac0020ab0325f70fa4ab0144a600d0af0017f00009db0df0002010b009f0f95fc0420aa0020ad04d5f20a34ac0104a300f0af0017f00009db0df0001ff0b009e0f85fc0420aa0020ad03d5ee0a24ac01049f00e0af0017f00009db0df0001fd0b009d0f75f60320aa0020ad0315ec0a14a600d49d00c0af0017f00009db0df0001fb0b009a01a2030a52010a41ff0a31fd0a21fb0a15f603e5fb0775f304d5ef03d5ed0310ac0020ab04c7470a035201635509f0b10215eb0e33510e234f09a34d0e134b0e035709e20709d2050089320764ab0144a600d4a300f49f00e49d00c49b0043590152090180af0017f00009db0df00098707601a20302e20102d1ff0261fd0251fb0246290190b00020ab04c7470a035201635509f2050083510e234f09a34d0e134b0e035709e20709d9320760ad0414d80134a600d49b0043590152090180af0017f00009db0df0009875eb0e301a20302e20102d1ff0261fd0251fb0246290190b00020ad02774a0f60ab04c7470f520709c2050204d80134ab0144a600d2090180af0017f00009db0df0009873510e201a1ff0261fd0251fb0246290190b00020ab09a2030f42010f374d0f20ad0307420f120709b20501f4d80134ac0104a300f2090180af0017f00009db0df00098734f09a01a20302e20102d1ff0261fd0251fb0246290190b00020ab09a74d0f00ad02f73e0ef20709920501e4d80134ac01049f00e2090180af0017f00009db0df00098734d0e101a20302e20102d1ff0261fd0251fb0246290190b00020ab04c7470ee0ad02c73c0ed20709820501d4d80134a600d49d00c2090180af0017f00009db0df00098734b0e00ec4460eb7ee0ea7ed0e905a0e87f100449a0e73f203c0060979320769860e60ae0e57f30e47eb0e37e90e27e70e17e50e07e30df0009db0df,
0x10281590c76b308e69f06f2a80112ad01215d00700701c9330082ab0532a70502a503f4ba03a49d00c0af0017f00009db0df0006a53ff2a220515a1561540b00080980112a706e2a50831580091530875421416930732ab07215b14015706515508d00400355408500913f43013e62813d0030474040543fe0295fc0425f60325800e50aa0022ad01215d00700701c0ad0419330082a908c2a308b5ea0174d80134ac0104a600d49b0040af0017f00009db0df0006a43f32050b007313c2a60112a513b0006932ac2aa2a82a20730e415800915307369f07215d00700701c9330080003ff2ab2a82a220515a1561540b000807213a20601a20302e20102d1ff0261fd0251fb0246290190b00584d80132090187f00009db0df00020405d08613935401635313835109c34f09b34d09934b0983571372060583590159db0df0002040b00580c31b00570005973f20740232ff0462fd0682fb0a22f90a11ae00b3010741ad0a31ab0671a90662f70a01a705945806445703944f03844b03744904044703674c06374b02774303073f02f73d02c73b0350ac0023560160ab04235502b34f01f35102035302a34d01e34b01d1b10845fd0543030221b300a9870764ac0104ab0144a300f49f00e49d00c49b0043590150af0017f00009db0df0004534042050b005c06813600400300308a0006a455440500800608500b1ad0a31a70594570394490401af0511ab0811a908074b02773d02c5a80610ac0020580060ab0423560160570445fd0541b108435502b34f01f35102035302a34d01e34b01d6f90621b300a05b0059870764ac0104ab01449d00c3590150af0017f00009db0df0004594534043012050b005c0740616f906205800630002305704f2ff0462fd0685a90515a30602fb0a22f90a11ae00b2f70a01ad0a31ab0671a90661a70591b108405d0744540c67480c55f913540113445204845806445703944f03844b03744904044703674603e74c06374b02774303073f02f73d02c73b0350ac0020ab0325fd0545f70294050473ff0280020736a113335601635502b34f01f35102035302a93300834d01e34b01d6a505369f0723030221b300a05b0059870764ac0104ab0144a80c44a600d4a300f49f00e49d00c49b0043590150af0017f00009db0df0002ab2a22051530b00080060730bc3000232f70c12f90c02fb0bf2fd0be2ff0bd3030229870760001b105c0840b654f1323fe0295f60320aa0020ad0315ec0493f40345440330040034a600d49d00c0af0017f00009db0df00069e2a22051530b00080060020730732aa0112a70852a50840090525430862ad0122a90702a306b0009323f215b06d05200807354308615a00915306d1570b51550e31590e400302869f0722aa0112a90e22a70e12a50e02a30a83fe1314031303fb12f3f312e3f712d40012c3f512b40412a3540a705d0742ad01215d00700701c93305845806474c0635fd1294540c67480c55f912845204845703944f03844b03744904044703674603e74b02774303073f02f73d02c73b0350ac0020ab0325f70a520201a20109f1ff09e1fd09d1fb09a3561279870764ac0104ab0144a80c44a600d4a300f49f00e49d00c49b0042090180af0017f00009db0df0002062040b00580112ab0732a90702a70852a50842a306b15a0091550b41590741530b31570e63ff1264051254011240091235a31225a91215a51203f20c31b00572ad01215d00700701c59601b00093245945545344605d07407400200300511f54311e55405f0004043f315900800607400300508900307454e05e5430c20003fe3f31570080060e60b454f0890040030030745430880003fe3f31550080060b411d5500b30040030030745430870004003f31530080060b311c15a00915911b15711a15511915311800058015c0e50232f70c12f90c02fb0bf2fd0be2ff0bd3010bc1b00a730302298707600045945645545344e44a44844635420405c0a705200807354308615a00915306d1550e31570b50030281590e469f0722aa0112a90e22a70e12a50e02a30a84001173f51164031156f41146e90a75a51133fb0bb3fe0ba3f70b93f30b84040626f704e6ef0456f20696eb0436e70b76f806105800630002305704f,
0x19db0df0004462040541581ac00b1a71571af0462fe0232f70ce5ab15659d1556ed0cc2f905a2fb05b2fd05c6eb0436ef0456f704e05800605706a30106245b15444d0cb1ab0671a90664580643fe0295f603e74704845306874f1537410ca74c0631b108405d01b59707445703944f03844b0374470363f301774b02774303073f02f73b0355eb0410ac0020ab0425fd05435601634f01f35102035302a34d01e34b01d35502b3030221b300a05b0059870764af1524ac0104ab0144a600d4a300f4a10c949f00e49b0043590150af0017f00009db0df0004042050b004208754205200800300309000503456304a54403315200915915115715015514f41203b60a09175b09246714e1a600b1ad14d70714c2fc0232f707c2fb0aa2f90a91af0515a806a1ab0671a90661b108405d01b59707415b06d00703c44f03844b0373f50494470363f301715d0072ff07874303073f02f5ed03173b0355eb0419330086f80443030221b300a9870764ba03a4a300f49f00e49d00c49b0047f00009db0df0004593ff3573002050ad05706a0a61ac00b1a714b1b10841b300a9870760002f71ae1aa1a805c07c0cd6f20cf0580060570446f906205b0059870760004594524043ff30105c06214a74203844e0456ee0bb0aa0020ad04d5f20753fa0793f707f0b10215eb09420407c3531493f30b874c1486e70b74040626f80614a300f49b0040af0017f00009db0df0005a85a245944635735034e34c34a30105907914773e03744a0436ea0b90aa0020ad03d5ee05649f00e0af0017f00009db0df0003f73573012050b005907f01a20302e20102d1ff0261fd0251fb0242070d16290195ea0210b00584d801349b0042090187f00009db0df00044635235034e34c34a20407c0ba6f206945204874603e0ac0020ab0325f70293ff0700b102115b06d5eb0949330084a600d49b0040af0017f00009db0df0005a24053fa3f63f23573012050590790736a503f3f20522a405d54308815400915705e15905f15309354f06c55507100807015d0070009324053ff3fa3f620515a0b00700020ab0550ad03160b03b5ec04941304b3f403456304a54403315200915906e6b30d02a60112a50e02ab07215706500400355408500703c3f307300304715506f2a908c2a308b2ad01215d0076a501c4ba03a49d00c0af0017f00009db0df0009324053ff3fa3f620515a0b00080700233010cf2fd05c2fb05b2f70ce2f905a6f30cd6f704e6ef0456ed0cc6eb04305800605706a2ff0465a90511ae00b1ad0701a706f46609275a09160b03b4130900020e32a51465630c83fe0295f603e7470484530681b10841ab0671a906605d01b45806445703944f03844d0cb44b0373f705644904044703674c06374b0277430307410ca73f02f5ef03d73d02c73b0350ac0020ab0425fd05440508535601659707400703c35502b34f01f35102035302a93300834d01e34b01d3f307355508d3030221b300a05b0059870764ba03a4ac0104ab0144a600d4a300f4a10c949f00e49d00c49b0043590150af0017f00009db0df0006a42051550b000806f07905800605708f5b71455a607c05b0059870760004674561ad05c0700ad05800605708f5b71445980ac05b0059870760004674481a705c06f0ae1ac00b1a707f1af0601b300a9870760005a31b01aa1a80280020ab0550ad03d60b03b5ee05641304b3f60e30040030030286b308e69f06f2a80112a30b200701c5630c815409815709915b06b2ad0129330082ab0532a70502a503f4ba03a49f00e0af0017f00009db0df0006a53ff2050b000801c0702a80112a306b2ab0532a70502a503f2ad0120009326a515b06b0b53fb0755f304d0ac0020ab05560b03b41304b0040030030286b308e69f06f2a80112a30b05631432ad01200701c2ab0532a70502a503f9330084ba03a4a300f0af0017f00009db0df0006a53ff2051570b00080991426b204b41203b60a0550aa0020ad0315ec0493f403400400300302869f0af56304a5440331520091590822a209815d00700701c9330084ba03a49d00c0af0017f00009db0df0006a53ff20515a1561540b00080980020ab0550ad03160b03b5ec04941304b3f403456304a544033004003152009003,
0x144605405d0866290190b00581b300a05b0059870764d80132090187f00009db0df0002040040d30b00424050010002050090020091570c215508815b06d54205215905f15309315d0079330083f30175550712040445eb01000800100040500108a0020e355508d15400915302341203b60a09175b09246708f5b70221af0605a204f1a70591ad0a30560061b108405d01b4570393f70564490403f504944703674b02705900f5ef03d73d02c5ed03173b03515901135601635502b0ac0022ab0532a70502a503f59707400703c34d01e34f01f35102035302a45203e34b01d0b10210ab00d6a402915701c15d00715b06d9330083f30172040445eb01005b0059870764ba03a4ab01449f00e49d00c49b0043590150af0017f00009db0df0004050080010893ff01c00400300308a55506554e05e00703c3f30170b10216a40292040445eb01049b0047f00009db0df00040515700801c0900020030050340070b156304a5440330009324133f41530080231621aa00b1a91611b300a9870760005b71b01ae1ac1a60220462fe0231ae00b1ab07e2fb05b1a907d2f905a30116059f07b6ef04559b07a6eb0436f915f44f03844b0372fd05c2f70a045902874303073f02f6f704e1a70591ad0a31b108405d01b45703944904044703635601659707435502b34d01e34f01f35102035302a45203e34b01d3f30170b10212040445eb01074b02773d02c73b0353030221b300a9870764ab0144a300f49f00e49d00c49b0043590157f00009db0df0004050ad05900f0795a90513000232fb05b2f905a2fd05c6ef0456eb0436f704e05800605704f5a30601ae00b1a90661ab0672ff0282f70a01a70591ad0a31b108405d01b44f03844b03745703944904044703635601659707435502b3f30170b102134d01e34f01f35102035302a45203e34b01d5eb01020404474b02774303073f02f73d02c73b0353030221b300a05b0059870764ab0144a300f49f00e49d00c49b0043590157f00009db0df0004594050ad0280112a90c72a30822ad0120009322aa2a62a415900801115e40315d55215c5fb07715800915303354503400400300304715706555408515506f3f50495ed03115b06d00703c0ac00215d0073f30170b10219330080ab00d5eb0102040444ab01449d00c49b0040af0017f00009db0df0006a440500802904b56304a1520091590836b315b2a40112ab0722a908c2a308b2a704100400315706500304755408515506f6a501c3fe02941203b60a0555f603215b06d00703c2ad01215d0073f30170b10219330085eb0102040444ba03a4a600d49b0047f00009db0df0004050ab00800d06e15800915304a56204b6b30d015b06d15d0073f30179330085eb0102040440004134052a715615400504106c54e05e15600915505d15b06b15905f15309355507100801c2a503f6a40733fe0295f60320aa0020b10965fc0950ad0413f209415d0079330082040444ac0104a600d49b0040af0017f00009db0df0005eb40501000b1af0de1ad0dd1ab0dc1a90db1a70da5d50d90580064850d80570d720601a59705720302e20102d1ff0261fd0251fb0241b108462901944605405d0860b00581b300a05b0059870764d80132090187f00009db0df0004052040440753fa0705f304d3fe0295f603e15b06d3f70563f30175ef03d5eb0410ac0020ab04c74704835601635502b0b109634f01f35102035302a9330085fc09534d01e34b01d4ac0104a600d4a300f49f00e49b0043590150af0017f00009db0df00045240520503e07015b06d3fe0293fb0753f70563f30175f603e5f304d5ef03d5eb0410ac0020ab04c7470484530695a30281ab0811a908035601635502b0b10965fc0954040625a806134f01f35102035302a93300834d01e34b01d20405444715a0580060570446f90786f30ab6e71595970571b108405b0059870764ac0104a600d4a300f49f00e49b0043590150af0017f00009db0df0004592ff05c0280030030d60050d56d00a45800e54310d42ad01215d0070090d36290199330080b00420070d24d80137f00009db0df0004594042050620d120601a20302e20102d1ff0261fd0251fb0246290195ea0210b00584d801349b0042090187f0000,
0x10030030d60050d54310d46290190b00420090022040046d00a45800e52ad01215d0079330970070d24050014d80137f00009db0df00000000b1af0de1ad0dd1ab0dc1a90db1a70da5d50d90580060570d74850d859705720601a1b108420302e20102d1ff0261fd0251fb024]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294961856 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294961856) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294961856 12 c_Sw_m5s3_4294961856 (by decide +kernel)

theorem lb_m5s3_4294961856 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294961856 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294961856 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294961856

def f_2 (x : Fin 5 → Bool) : Bool := (4290833088 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4290833088

def f_3 (x : Fin 5 → Bool) : Bool := (4294961856 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294961856

def f_1 (x : Fin 6 → Bool) : Bool := (18446738211025514496 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_0 (x : Fin 7 → Bool) : Bool := (340277154262380265471532156513874345984 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ true x)) t' → 6 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true ⟨(fun k : Fin 6 => (48 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (12 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [8, 12]⟩], 13⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 7 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97455__k7

theorem PEqualNP.Outside.V_meta_97455__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262380265471532156513874345984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262380265471532156513874345984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97455__k7.upper, PEqualNP.Outside.V_meta_97455__k7.lower_0⟩
