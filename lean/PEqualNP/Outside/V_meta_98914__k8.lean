import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98914__k8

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

def f_m5s3_4294966400 (x : Fin 5 → Bool) : Bool := (4294966400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294966400 : List ℕ := [0x1000000000a70000000000000000a98000000960000000818000000000000000000000000970000000003f80000978000000a9000000095000000000000000088c421f0e86800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4754b800000000000000000000000000000000000000000000001b372002f7140000000000000000e0008a8000000005e0000000000011700000014a219700000000000000c0800000000002f8000000000008a000000000000017b00000000000448000000000000000000602f1d93400000000000d700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc000026400000000000000000000000000000000000000000000000000000000000000000000000000000000000001a0aa7400003ec000000000000000000000000002ca000011e72007e001f40000001aa00002980000000000000000000000000000000b2000001c53bf400000000000004a000000000000000000002ee00000000000000000000c28000000528000000000019e00000000000000000000491004a23112903e00000010c000000000005180000900d1c40000000780000a40011a8c45a29120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dc000000000000000000000000000000000000000000000000000000000000000000000248000042000000000000000000000009b802476d850020e0000000000000000000000000010b0000000009c00180b8b65aed40000000000000534000000000000000002ac000000000003e0000000000000000000000000000000000002e40000000000000000016e00002160ab33c99ca4009a4ce653198000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015bad627100000000000000000000000000000000000000000000009568a449c0000000000000000011a4b00288000057c0000ba0000000000000000a5afd7c7e5e0000000af3480000000000000b980000008f80000000000000006800000000047400000000000008dd14886f2f978ba771c0302c120500c3006,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169000000000000000000000000000000000000000000000000000000000000000000000000004970e000040a12000000000000000000009a8000127bf5a000af5d000000000000000000000000000001650c00000013600000f600b380096bb000000000000029e0000000000000000015700000000000001607a000000000000000000000000000000000000562d80000000000000004a16a00aa8000029738024c00000011ed6000000000a632400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026b040000002b80000000000000000000000000000000000000000000000000000000000001b600001d00170b896cc0000000000000000000008c800014300000006a69800000000002bb7600000000000002300000000004c00002440000000334900000000000333000000000000000000017a000000000000022d20000000000000000000b7de4000000000000089c780000000000000000023800000000014730b8000000000740000320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f004f80000003b80000000000000000000000000000033004f544007a001d800000000000000000000000007a00a100000f6000000000000c8013c7cbd4000000002a000000000000000000000ac0000000000000000000007800a000000007980000000000000000000000000000062009d8000000003b400002280282000000000007580042009f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c34a40000003fc0000000000000000000000becac0000568000000000000000000000000968000104000000000001ad68b1000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000610000000000000000000000000000000000000000000000000000000000000002fe000000000000000000000000000000000000000000000000000000000000110ca4200000000000000000000000000000000000060e4283408e58e00000000000000000000b051e8c9e4ea71360000000000000001ee007880000007800000ef0000000000000000000000000c161b118ac661150a64a3319400ae80aaaa9005480150ab00000000000000d88240168aad43f9f4b06e3495cda562ca813ea102c18d0e3209d82a0200001c4370885c0000728341009240009e01001840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc000000000000000000000000000000000000000000000000000000160000000000000000000000000001000000000000188000000000580000001c20f00001c0df3900000000032c0000000004800003799a0000000000700001ba1d00001b80474ba1d400000000000000010ed800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c600000000000000013000000000000000000000000000000000000000000000000000000000000006a00000f80000003c85000000000000000000000b1000004600000004932000000000000c600000000000000005a00000000161000004e0000001f042000000000a8a4c000000000000000566ea00000000000000005678000000000000000000670000000000380000131440000000000000000d8a00000000001b72000401300000008e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294966400 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294966400

def c_Sw_m5s3_4294966400 : List ℕ := [0x10522fb0492f90652f70645a50bf2ad00c15d0070070081ae0119330661a70781ab0a41ad0a51a90a23030361b301005b01698704000045f45b45645544e44a4484463542041b005c0ab1210040050091200030185510be0006a04012a81590060dc11f54a11e0040050090820003fa2a61570060020b911d00400500908054611c0003f62a415500600208011b54411a0040050090380003f42a21530060020b81195571181580091570821530381550800080050051176a211600301815d00700700815b0816a105b0009324074024012a92a62a42a20b70091570bd15303855104b1550800080050051150030696a711469a11315d00700700815b07f15907e0009324074013fa2a72a42a20b600915507d15303855104b00800500511269611100305a15d00700700815b05915907c1570686ab0bc00093240b4013f62a52a20b504b0080585500bb15200915905715705615505515d00715b0540009324074013f42a30b41102aa00b2a910f2a710e2a510d2a310c0006d02ac0b210b5a610a0580170570ba5a50b705b0169870400004564551ad05c0a50b95ab10905601705907959e07b05b01698704000045b44e1ab05c0a41080560170590b55af10759a0b805b01698704000045f44a1a905c0a20b40580170570b95ab1065980b605b01698704000045b4481a705c0780111a90b81ad0b71ab07b1a70b659b0b55a407a59f0795990b405801705704a1af0536f50b32fe0372fd0a52fb0a42f90a32f70a230110505d0285970511b10673030361b301005b01698704000093345f45b45645544e44a4484460661041ae0111ad0b21ab0781a90661a70511b30109870400005971b00510111ad0b21ab0781a90661a705159602805c0170590b16f610305704a1af0526f50b01b301005b0169870400004564554462fd2fa2f82f61b00a50111ab0781a90661a705159602805c0170590af6ee1020570ae1af0491ad0ad6fb0ac1b301005b01698704000045b44e4462fb2f82f61b00a40111a90661a705159602805c0170571011ad1001ab0ff6ff0fe0590ab6ea0fd1af0651b301005b01698704000045f44a4462f92f61b00a302805c0aa5970511a60111af0641ad0a91ab0a81a90a71b301098704000045b4484462f71b00a20a55fd0620ac0020ab0415f90fc4ad0614a800e0af0017f00009db0db0002010b00a10fb5fe0630aa0020ad0775f20a44ae00f4a30230af0017f00009db0db0001ff0b00a00fa6020270aa0020ad0505ee0a34b200a49f0060af0017f00009db0db0001fd0b009f0f95fe0630aa0020ad04f5ec0a24ae00f49d01c0af0017f00009db0db0001fb0b009e0152030a62010a51ff0a41fd0a31fb0a25f80265fd0625f30775ef0505ed04f0ac0020ab04874f0a17490f83520763550a00b101a5eb0e03510df34f0de34d0dd34b0dc35709f20709e2050049320404ae00f4ad0614a800e4a302349f00649d01c49b0033590752090140af0017f00009db0db0009870400152030242010221ff0211fb01e5ee00d0b00020ab04874f0a13520763550a02050043510df34f0de34d0dd34b0dc35709f20709e9320400ad0121fd01d4ae00f49f00649b0033590752090140af0017f00009db0db0009875eb0e00152010221ff0211fb01e1fd01d5ee00d5ea01a0b00020ab0f72030f60ad02c74a0f57490f420500493204020709d4ab02b4a800e49f00649b0032090140af0017f00009db0db0009873510df0152030242010221ff0211fb01e1fd01d5ee00d5ea01a0b00020ab04874f0f30ad02a7420f220500493204020709c4ae00f4a302349f00649b0032090140af0017f00009db0db00098734f0de0151fb01e1fd01d5ee00d5ea01a0b00020ab0f12030f02010ef1ff0ee7530ed0ad02573e0ec20500493204020709b4b200a49f00649b0032090140af0017f00009db0db00098734d0dd0152030242010221ff0211fb01e1fd01d5ee00d5ea01a0b00020ab04874f0eb0ad03573c0ea20500493204020709a4ae00f49f00649d01c49b0032090140af0017f00009db0db00098734b0dc0e97ef0e87ed0e74460e63f20e505a0e47f100349a0e300604e9320409860e20ae0e17f30e07eb0df7e90de7e70dd7e50dc7e30db0009db0db,
0x15970510ab0861b10833560754d806049f00649b0032090140af0017f00009db0db00077805d00902e02f2aa00b2a902e2a703a2a504c69202d2a305854305c15200915509b15709c15909d00400515d00700700815b09e9330470003f32ac00800202d00b2ab02f2a902e2a703a69202d0040050030393f20662a50592a30540070089330475430430002ac15b00809e00b2a30572ab02f2a902e2a703a2a504c93304769202d54306e0003f32ac15900800509d00b2a30562ab02f2a902e2a703a2a504c93304769202d54305e0003f32ac15700800509c00b2a30552ab02f2a902e2a703a2a504c93304769202d54305d0003f32ac15500800509b00915705e15505d15305c5420393f208448508d5d40764300c86d00b215b14a1590be5800af15d0079330472ad1495501486a001840009a00005d00309a0c86d00b25800af2ad00c15d0079330671b00114310761af08c1ad08b1ab08a1a90891a70885d508d4840843f309e1b301098704000040005d00309a0841b005159602844709f3560750004843f205d0841471b00111af08c1ad08b1ab08a1a90891a70881b30109870400005d443107607635514635314535109d34f09c34d09b34b09a2060c69870403590759db0db0003560750152030242010221ff0211fb01e2050701fd01d2070875ee00d5ea01a0b00020ab0860ad01f7790c773a0204d806049f00649b0032090140af0017f00009db0db0004844473f235705d09f14415c00915b04315906e15705e15505d15305c5420390004003f300309e0511b108459602805c07a45403145e03e74802675203d5f901b60302940101840b05f0020b845a03245703c44f03b44b0304490443f50854470203f301974e04574b02c74302a73f02573d0355ed04f73b01f5eb0120ac0020ab0635ff04640706b5571436a706f6a104255b04d4b200a4ae00f4ab02b4a800e4a302349f00649d01c49b0030af0017f00009db0db0003572ab2a22051530b00080060810bf5a407a05801705704a6f506a3000372ff0532fd0522fb0492f90652f70641ae0111a70781ab0a41a90a21ad0a51b107f3030361b301005b01698704000045f45b45645544e44a44844640005c07a0c52f80372fb0c42fd0c32ff0c22f70c13010c03030369870400001b105c07f1420040050030690006a655640700800606b06b2aa00b2a90812a707f0090132ad00c2a50592a30545430430009323f215b06601300806b54304315a0091570b91530b81550800030181590dc6a10422aa00b2a90b72a70b62a50b52a30b44031413f51403fb13f3f313e40a13d40613c40013b3f713a3540ab05d04e2ad00c15d00700700893306645e03e75203d60313945a03274e0455ff13845403145703c44f03b44b03044904444702074802674b02c74302a73f02573d03573b01f0ac0020ab0415f90a62020152010a11ff0a01fd09f1fb09e3560c69870404b200a4ae00f4ab02b4a800e4a302349f00649d01c49b0032090140af0017f00009db0db0002062040b004e00b2ab06b2a90812a707f2a30542a505915a0091570dd1530b11550ba15904e4011374071365a51355ab1343f20840090831b00512ad00c15d00700700859602800093245b45544605d04e00b2a30572ad00c93304e2ab02f2a902e2a703a2a504c69202d00400500303954306e0004063f315900800604e00b2ab02f2a902e69202d0040052a30562a706d2a50682ad00c00303993304e54305e0004003f31570080060dd00b2ab02f2a902e2a703a69202d0040052a506c2a30552ad00c00303993304e54305d0004003f31550080060ba00b2ab02f2a902e2a703a2a504c69202d0040052a30582ad00c00303993304e54305c0004003f31530080060b113315a00915913215713115513015312f00058015c0af0372f90c52fb0c42fd0c32ff0c22f70c13010c01b00ab30303698704000045f45b45645544e44a44844635420405c0ab01300806b54304315a0091570b91530b81550800030181590dc6a10422aa00b2a90b72a70b62a50b52a30b43f512e3f712d40312c3fb12b40612a3f312940a1286e91276eb0ab6f70b16ef0af6fa1266e71256fe12440006a6f407a0580170570ba5af1235ab1223000372ff0532fd,
0x105b0169870404b200a4ae00f4ab02b4a800e4a302349f00649d01c49b0030af0017f00009db0db00040a3012a902117b2a600b2a517a69d1796991782a91773fd1763f90ce6a51755f51745f10cd2ab0812a305855417354c1725480cf00200500901354302e15b0664050d43f30195fd0625eb0120ac0020b100d0ab0275ef03f0050156030293f702d2ad00c15d0070070089330042040143560754b200a4ad0614a50ca4a10cc49f00649b0030af0017f00009db0db00040a15301e07a45a03245403174e0457480265ff0465f901b4070694010186a706f6a10422aa00b2a90d300200500901354302e15b06645703c45e03e44f03b44b0304490444470203f301974b02c75203d74302a73f02573d03573b01f5eb0120ac0020b100d0ab0275ef03f0050156030293f702d2a707e2a507c2a30572ad00c15d00700700893300420401405d0283560754b200a4ae00f4ab02b4a800e4a302349f00649d01c49b0030af0017f00009db0db00040a15901d03174802645507a5f901b4010186a10422aa00b2a91716ab17055a0d045a03274e0455ff0464070d22a706d00200500901354302e15b06645703c45e03e44f03b44b0304490444470203f301974b02c75203d74302a73f02573d03573b01f5eb0120ac0020b100d0ab0275ef03f6030293f702d0050152a50682a30565570952ad00c15d00700700893300420401405d0283560754b200a4ae00f4ab02b4a800e4a302349f00649d01c49b0030af0017f00009db0db00040a15701a0cb54e0d11540091590941570d055b16f1530cf54916e15b0663ff0933f90ce3f30195f70925f10cd5eb0120ac0020b100d5ef03f0ab0273f702d60302915d0079330042040144b200a4a70714a10cc49f00649b0030af0017f00009db0db00040a00501516d1ae0111ad16c1ab16b1a916a1a71695b71685ab1675a516646716545b1644551632060151fd01d05801705708e2030242010221ff0211fb01e60b1625ff1615f91605ea01a44604e5ee00d0b004c5970511b107f05d0281b301005b0169870404ba0724ae00f4a800e49f00649b0032090147f00009db0db00020401402d3f20700090c95ea01a0b00020ab0272ad00c0ad0506030299330045ee0914b200a49f00649b0030af0017f00009db0db00040a3f720502d08f2060152030242010221ff0211fb01e1fd01d5ee00d5ea01a0b004c49f00649b0032090147f00009db0db00044620404e04e20715f3560759db0db0002040b004c15e15800915715d55515c54f0cb00400500315b56304815303a15d00700700815504700093241340b4043fe3f63f415a00803a15a15800915715900056315c15a15415204808000305f0070082a506c55b09000093240b3f61550080470b800305f0070082a305855b04d00093240b3f415300803a0152030242010221ff0211fb01e20708f2050701fd01d5ee00d5ea01a0b00020ad1587441574501560ab0485a015574f03245b0784491541a60111a90391ad0ad1ab1536f01526e915144708e1af0495970511b107f05d0283560751b30109870404ae00f4a50ca49f00649b0032090140af0017f00009db0db0003f22fb0570390152030242010221ff0211fb01e20708f2050701fd01d5ee00d5ea01a0b00020ad15074614f0ab04874f03245b0ae45214e6fb0ac6f214d5a214c44708e5970511b107f05d0283560754ae00f4a707149f00649b0032090140af0017f00009db0db0003f22fb1a90570390641ae0111ad0a91ab0a81a90a71a70aa1b107f05d0281b30109870400002f702f03954302e15d00793304700202d15b09e0003f32ac00802d06e15800915705e15505d15305c00054315c15a02e14b5800af00400515d0070070089330670090834310761b00111af08c1ad08b1ab08a1a90891a70885d508d48402800309a1b301098704000005d0280872060152030242010221ff0211fb01e1fd01d5ee00d5ea01a0b00020ad01f73a0204460285970512050041b106793200c2ac02d00902e0ab0863f20847790c700309a3560754d806049f00649b0032090140af0017f00009db0db00048405d0280152030242010221ff0211fb01e1fd01d2050c92070875ee00d5ea01a0b00020ad01f73a020446028,
0x10017f00009db0db0002a42a215301000f56304815600915b09e15901000901a2ad00c15d0079330042040140002a42a215415200f0d32a800b2a707e2ab01500901a2ad00c9330042040140002a42a215901001800200500509941209840001b60a0975f80410aa0020ad00f6a105b6b30742a800b2a706d00901a2ab0150b103460203340a00d2ad00c0070089330042040144ba0724b200a4a800e0af0017f00009db0db0005622a42a215700f01705918605704a6fe1856f506a30001045f07a1ab0a41a707845a0321ad0a574e0454540315ff0467480264070d25f901b4010180020b945703c44f03b3fb18444b03044904444702055709574b02c74302a5f307773f02573d03573b01f2a706d40a00d00700893300420401405d02835607505b0169870404ae00f4ab02b4a800e4a302349f00649d01c49b0037f00009db0db0006a01570ad00800f0372ff0532fd0522fb0492f90651ae0111a91839330042040142f702f1b107f05d0283030361b30109870400003001ac1aa1a61570100941580091570bd55b0da15507d55104b40001b5f80410aa0020ad0125ea0193f201354302e15b1822ab0151530380b103460203340a00d15d0079330042040144b200a4a800e49b0030af0017f00009db0db0002a42a200901a0d70aa0020ad0125ea0193f20135430436290d615a0091570824310d515909455b0da15303800801a1550152a70966b20d96ab0d80b103460203340a00d5800af15d0079330042040144d80604b200a49b0030af0017f00009db0db0002ab2a42a201506b5570951560091590dc4060465fe06340001b5f80410aa0020ad01a4121816a706f6a104215304d55a0730040052a907400305a6b20d96ab0d815b09e0b103460203340a00d2ad00c15d0070070089330042040144b200a4ae00f4a800e0af0017f00009db0db0002ab2a215400801a03a4050d43ff0935fd0625f70923f70913f508515b09e5ef0505ed04f40a00d2ad00c9330042040144ad0614a707149f00649d01c7f00009db0db0004130ad00801a02e15b0435420133f30195eb0120ac0020ab0d76290d64310d500800500507300305a55b0900b103460203340a00d5800af15d0070070089330042040144d80604b200a49b0030af0017f00009db0db0006aa2a41550150694060465fe04574f03245b07a4540317480265f901b4010186a706f6a10422aa00b2a718069f17f54e0d145e03e0020052a506c2a305500901315400954302e15b06675203d45703c3ff09344f03b44b0304490444470203f301974b02c5f709274302a73f02573d03573b01f5eb0120ac0020b100d0ab0275ef03f15301e15901d15701a0050156030293f702d2a90212ad00c15d00700700893300420401405d0283560754b200a4ae00f4ab02b4a800e4a70714a302349f00649d01c49b0030af0017f00009db0db00040a00d0372ff0532fd0522fb0491ae0111ab07b59f0791a717e1a90a22f90a30580170570223010211ad0a54540317480265f901b40101800200500901315400954302e15b06645703c45e03e44f03b44b0304470203f301974b02c75203d74302a73f02573b01f5eb0120ac0020b100d0ab0275ef03f15901d15701a0050156030293f702d15301e6a105b15d0070070089330042040142f702f1b107f05d0283560753030361b301005b0169870404b200a4ab02b4a800e4a302349f00649b0030af0017f00009db0db00040a2a90210b32fe0372fd0b02fb0396f404a4540317480265f901b40101800200500901354302e2f90a315b06645e03e44b0304470203f301975203d73f02573b01f5eb0120ac0020b100d0ab0275ef03f0050156030293f702d3010216a105b15d0070070089330042040142f702f1b107f05d0283560753030369870404b200a4a800e49f00649b0030af0017f00009db0db00040a2a905702217d6fa17c4060465fe04505801774f03205704a45b07a4540317480266f506a5f901b40101800200500901354302e15b06645703c45e03e44f03b44b0304490444470203f301974b02c75203d74302a73f02573d03573b01f5eb0120ac0020b100d0ab0275ef03f0050156030293f702d6a105b15d00700700893300420401405d028356075,
0x10020ad0120ab0415ea0195f901b3f201340104b00806c55007d15400915300554302e15b05915907c1570682a40062a300b0b103460203340a00d15d0079330042040144b200a4a800e49b0030af0017f00009db0db00000000500507300903855b04d00305a6ab0bc2a40062a300b40a00d0070089330042040140001530050bb55104b40001b5f80410aa0020ad0125ea0193f201300800500507355b04d15200954302e15b05415905715705615505500305a6ab1890b103460203340a00d15d0070070089330042040144b200a4a800e49b0030af0017f00009db0db0002a300b00b2a90742a70966b209941209860a0970aa0020ad0505ee09100400500305f3f604756318855b09015400f2ab01515301000901a0b103460203340a00d2ad00c0070089330042040144ba0724b200a49f0060af0017f00009db0db0002a42a200600b2a90742a70966b209941209860a0970aa0020ad04f5ec0853f40b856318700400500305f2ab01500903855b04d0b103460203340a00d2ad00c0070089330042040144ba0724b200a49d01c0af]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294966400 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294966400) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294966400 12 c_Sw_m5s3_4294966400 (by decide +kernel)

theorem lb_m5s3_4294966400 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294966400 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294966400 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294966400

def f_m5s3_4294966408 (x : Fin 5 → Bool) : Bool := (4294966408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294966408 : List ℕ := [0x10000000000000000000000000000000000009280000001a000000000330010883802de00920000000000cc0000918000000000015c0094800000000000000089c4a2310878000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000157ab000000000000000000000000000000000000000000000001b400002f2aa0000000000000002d00000002280000000000000000011c0000000000000000000000000000000000000000000000000000008c800015333b0630000000000000045800000000000000000000000000000006f80000ee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000168000000000000000000000000000000000000000000000000000000000000000000000000000000001d4000007e76301740e0400000000000000000000000000000bd1be740000000000000002b400002ac000000000017c00000000000000000000002f2009c8000000000000000000000000000000000000000000000000000000000000ad80000005600000006f002e65956c160800000000000ac8000000002a8000000001b80000000000054800005b4d36c4400000b07a00a7000dc8e46a31ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b5d9c0000000000000000000000000000000000000000000000000000000000000007000002c8ca000000000000000000009b8010e00b880218000000000000000000000000000800000000009b00240000000000000000000000000000000000000000000000000000000003f80000009c001950e86801c400000000000002d40000000000000000016600001acc66226930960097cba5b2c958000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005600000b2a4922000000000000000000000000000000000000000000000000025d2c000000000000000000c3b20000000005780000000000000000000000000018000000000000000000000000000000000000000af8000152a8b218cbf5d0000000003100000000000000410011089351a4d0750a8581a07048141611,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc000000000000000000000000000000000000000000000000000000000000000000013ac400001907e00000000000000000000998000121b480000af278000000000000000000000000000004c7e000000132000024e00000000000000000000000000000000000000000000000000000000000004a7d00000013400001976e7080162b7000000000122d80000000000000001e9680000000001d7d802440000001c08f0000000000035c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250000000001c600000000000000000000000000000000000000000000000000000000000000000b6a540000002fae8000000000000000000008f0000000004c400b9b3000000000002b800000000000000023a0000000011b00000000098000000000000000000000000000000000000000000000000000000002355d0000000bb0053d8e00698006f500000000008bb1400000000000000000106000000000424f00001610000086000051000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000b845001193800001cce00000000000000000000000000003b0050400000000000000000000000000000000000074e99f0000060518000000002280140000000000000000000000000000000000000000000000000000000000008972a180000005100000002e866f0d52f9c8e29d2f000a800a10000000003f80000368027e000000000007e8003c009ed2a9348a3d1a8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1900f800001edce00000000000000000000b54a00000b80020c00000000000000000000930000035000000000004a80000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045dd66a00000a0782a1588438000000000000000000008fb090c666a324000000000000000002c14da629548a14f8000000000000000000020200000020000003fc0000000000000000000000003359ccf68345a436848000000742c000000000000000000000000000000002094ca451283650a8440d517ab80045400a7532a01f0b853d852740600c00007a8500c0a00001f0130704920002380400570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000580000000000000000000000000000000000000000000000000000000200000000000000000000000000009c0000000000076000000000118000000001b000000000000000000000000000000000b80000007a020000079bc9e21b00001e01a00001de027e3e5f4dd0000000000000296ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003900000000012600000000000000000000000000000000000000000000000000000000000003000001580000002806200000000000000000000bb800005500000009b00000000000000f00000000017b000005e0000000017600002780000001d600000000000000000000000000000000000000000000000000005a790000000980000094000000040320000000001f1dc000000000000000120c2000000000107b80072497680000d80000000004c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294966408 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294966408

def c_Sw_m5s3_4294966408 : List ℕ := [0x105b00998702800045f45b45645544e44d44a4484463542041b005c0c60c600401000911e0030365490c70006983f92a81590060c10c10080100050c60030365490c50006983f92a61570060ba0850080100050c45460c30003f62a41550060020850650080100050825440810003f42a215300600206511d5560c21580081570c115306515508500801000511c6a211b00303615d00d00701115b0526990c00009324074023f92a92a62a42a20b611a5500bf15600815306515508500801000511969a11800303669911715d00d00701115b0511590840009324013fa3f92a72a42a20b10ba5480be1540081530650080100051166961150030bd15d00d00701115b0501590831570bc6ab0bb00093240b3f93f62a52a20b00100090ba0050825480b95440811520081551140030b86a711315d00d00701115b04f1590801570b70009324073f93f42a30ab1122aa0152a91112a71102a510f2a310e0006d02ac0aa0b659d10d05600a05907d5a607f05b00998702800045644d1ad05c0a910c59c0b605600a05907c59e07e05b00998702800044e44d1ab05c0620b15ae03e05600a0590b559a0b405b00998702800045f44a1a905c06110b5aa04e05600a0590b35980b205b00998702800045b4481a705c04c0061ad07f1ab07e1a90b11a70645a707d59f07c5ae04d05800a0570631af0356ff07b2fe0142fd0ab2fb0aa2f90a930110a05d01c2f70a859704a1b11093030131b300505b00998702800093345f45b45644e44d44a44844604b0621ae0061ad0611ab04c1a904b1a704a1b30059870280005971b004a0061ad0611ab04c1a904b1a704a59601c05c00a0570b01af1086ed1070590256f60341b300505b00998702800045644d4462fd2fa2f82f61b00ab0061af0621ab04c1a904b1a704a59601c05c00a0570b06ed1060590241ad0af6ee0331b300505b00998702800044e44d4462fb2f82f61b00aa0061af0621ad0611ab04c1a904b1a704a59601c05c00a0570630590236ff07a6ea0321b300505b00998702800045f44a4462f92f61b00a90061af0621ad0611ab04c1a904b1a704a59601c05c00a0570ae6fb1050590796e80ad1b300505b00998702800045b4484462f71b00a80aa5fd0770ac0040ab0315f11044ad0754a00070af0027f00009db0ee0002010b00a70ab5f30780ac0040ab0315f11034a30164a00070af0027f00009db0ee0001ff0b00a61026020300aa0040ad0765ee0a94b200349f01a0af0027f00009db0ee0001fd0b00a51016020300aa0040ad0605ec0a84b200349d0190af0027f00009db0ee0001fb0b009f00c2030ac1ff0ab2010aa1fd0a91fb0a85f00495f30785fd0775ef0765ed0600ac0040ab01f74105e3520743550a70b100f5eb0f23510f134f0f034d09f34b0ef3570a62070a520500e9320284ad0754a30164a000749f01a49d01949b00135907320900b0af0027f00009db0ee00098702800c2010291ff02a0b00040ab01f74105e3520743550a720500e3510f134f0f034d09f34b0ef3570a62070a59320280ad0482030211fd02b1fb03c4a000749b00135907320900b0af0027f00009db0ee0009875eb0f200c20102f2030211ff02a1fb01b1fd0206030175ea00f0b000420500e0ad02e0ab01f34f0f034d09f34b0ef9320282070a474a05f7410714b20034ab0224a000749b00120900b0af0027f00009db0ee0009873510f100c1ff02d2030211fb01b1fd0206030175ea00f2010290b000420500e35105f0ad02c0ab01f34d09f34b0ef9320282070a374b0a27420a17410704b20034a30164a000749b00120900b0af0027f00009db0ee00098734f0f000c1fd02b1fb01b5ea00f0b00040ab09f2031002010ff1ff0fe0ad03d73e0fd20500e34b0ef9320282070a07530724b200349f01a49b00120900b0af0027f00009db0ee00098734d09f00c1fd02b1fb03c1ff02a20102920303b5ea00f0b00040ad04773c0fc20500e0ab09f35305e35107134f07093202820709e75306f74005d4b200349d01949b00120900b0af0027f00009db0ee00098734b0ef0fb4460fa7ee0f97ed0f805a0f77f100149a0f63f209d0060469320289860f50ae0f47f30f37eb0f27e90f17e70f07e50ef7e30ee0009db0ee,
0x10df59704a1b10854850de44d0dd05d08a44605a20600c20102f1ff02d2030211fd02b1fb03c6030175f10976290dc5ea00f0b004b2050500090415431601b300505b0099870284d80564b20034a000749b00120900b7f00009db0ee0003f200505004b20715f3560739db0ee0002040b004b15e15600815915d1550c354b15c55515b5470c41530813fb15a4051593f71585450825f30785fd0775ef0763f50db5ed0600ac0040ab0500b100f15b06515d00d5eb0da93300e4ad0754a301649f01a49d01949b0010af0027f00009db0ee0003f220500800505000815509615309555a0946ab04f6b209356305015906615704215b0652ad01215d00d41205940a01e3f805893300e60a0926020305f00314ba0574b20034a00077f00009db0ee0003f22050ab00800505009d00604693206515a00815d1571550911530900005633f21581560501562a80152a71552a50bb2a31542ab0d90006b36ab2ac04f0522a80152ab0402a50502a304f2a705193308f0002ac15b0080400666980c12aa0152a30802a50832a90d82a708400701193308f0003f92ac1590080660c02a80152ab0666980ba2a71532a50bc2a30b700701193308f0003f92ac1570080420081550681530675420423f209e4850d75d40744300d66d00aa2ad1525800ef15d15115b1501590c71570c569803654814f3f809f00005d0030360152a70512a90522ab0402a50502a304f15a0081590881570691530b91550be5420423f209e4850d75d407400908e4300d66d00aa5800ef2ad01215d00d93304600714e0003f805d00309f04a1b106a59601c44709f3560730004843f205d09e14d1b00061af06d1ad08d1ab08c1a908b1a70d51b30059870280005d443107407435514c35314b3510a434b09e34f0a334d0a02060d39870283590739db0ee00035607300c20708a2010291ff02a1fb01b20303b1fd0202050270b00040ab14a35514935314835114734f14634d14534b1447791430ad03873a01d4d805649b00120900b0af0027f00009db0ee0004844473f235705d09f0cb6ec0ca59d0c93000142fd0342fb0332f90326f70256ef0246eb02305800a05704e2ff0355ab0861ae0061ad0a91ab0622f70a81a704c1a90611b10853030131b300505b00998702800045f45b45644e44d44a4484463f805c0870d12f60142f90d02fb0cf2fd0ce2ff0cd3010cc3030139870280001b105c0850875420410080402aa0152ad0122a90522a50502a304f2a70510009323f215b06504100804054308715a0081550851530651590c11570ba0030366990662aa0152a90b62a70b12a50b03fb1423f71412a30ab40614040013f3f513e40313d3f313c40a0453f80d43540c605d0d22ad01215d00d00701193304b45408974813b45e04475205560313a45a03a74e0545ff1395f913844c01845703944f04344b05344906c44701d74004974b02e74302c73f03d73d04773b0380ac0040ab0315f10ac20200c2010a71ff0a61fd0a51fb09f3560d39870284b20034ae0264ab0224a806b4a30164a000749f01a49d01949b00120900b0af0027f00009db0ee0002062040b004b0152ab0402a90522a50502a304f2a705115a0081530b91550be3f91371590c24071361570bf40113500913459d1335ab1325a51313f206a1b004a2ad01215d00d00701159601c00093245b45544d44605d0d21305560c20040100030425430880004063f31590080060c212f5500bf0040100030425430690004003f31570080060bf0d25480be0040100030425430680003f83f31550080060be0b95490d20040100030425430670003f83f31530080060b912e15a00815912d15712c15512b15312a00058015c0ef0142f70d12f90d02fb0cf2fd0ce2ff0cd3010cc1b00c630301398702800045f45b45645544e44d44a44844635420405c0c604100804054308715a0081530651550851570ba0030361590c16990662aa0152a90b62a70b14001293f31282a50b02a30ab4061276f41264031253fb1243f71233f51226e71216fa1205a511f40a03f3f80cb6f70256ef0246eb0236e90796fe04d6ec0ca05800a05704e5af0375ab08659d0c91ae0063000c82ad01215d00d0070111a90611a704c1ad0a91ab06293304b1b3005,
0x100f0b00040ad02c74204335105f44e01374b0e835504535309b0ab01f34d09c34b05d75205b7410183560734b20034a30164a000749b00120900b0af0027f00009db0ee00045f45644c44640a05c01300c20705a1ff02a20102920502720303b1fd0201fb01b5ea00f0b00040ad03d34f0a173e05374317144a01335105f0ab01f35504535309b34d07234b06f74b0e874101875205b3560734a000749f01a49b00120900b0af0027f00009db0ee00045f45644e44c44640a05c0130e72fc0141ac0061ab1702fb16f1af0371a706430103f2ff07b2f907a2f70e65aa04e6fa0ae5ae03e6fe06345a03a74e01905600a0590231a90617410181b10853560733030131b300505b00998702800045f45644e44c44a40a05c01304d6ff03f3000142ff0355af0371ae0061a70e12f716e1ad07f2fd0342fb0331ab07e2f903259d0e06ed16d5a707d6f70256ef02459f07c6eb0231a90611b10853030131b300598702800045f45644e44c44a40a05c0590230af2fa0142fd0e71ac0061ab04c2a30ab40606e3f50db5fe0543f80585f00495ed0600ac0040b10272040c893304600716c35504530103f2ff07b2f907a2f70e61af0371a706475205b1b10856fe0635ae03e0ab09a3560733030131b30059870284ae0264a000749d0190af0027f00009db0ee00074e74045f40a1a805c05701900815706915506815306754204100804c41205960a0e375b0e44670e515916b5b716a15b0653f309915d00d1b10855eb04893300e3560734ba05749b0017f00009db0ee0003f93002fe2f82f62a22051ab0ad05c05700604c0081550911530905620e21570420020102ad01215d00d15b0650050509330460004133f93f215800800604c0061af0371a70645ae03e05600a05907440606e5fe05474f03a45b04c44906c73d0471ad0a91ab0621a906145e04445703944f04344b05344701d75205574b02e74302c73f03d73b0381b108560301e3560731b300505b0099870284b20034ae0264ab0224a301649f01a49d01949b0017f00009db0ee00044d40a2050ad05c0471693000142f70ad2ff0351ae0061a70b26fb1686e90795990b32fd0342fb0332f90321b10856f70256ef0246eb0233030131b300598702800045a45644e44a4484071ac1aa1a805c0590740142fd0342fb0336f70256ef02445703944f04374b02e74302c0ac0040ab0300b102760301e30103f2040512f90326fe04d4840986eb02305800a05703e2ff0355d406d5af0371ae0061a704c2f70a83550451b10851a906175205b3560733030131b300505b0099870284b20034ab0224a30160af0027f00009db0ee00045f45b44d44a44844640a1ac1aa05c04c0142fd0342fb03330103f2f90326f70256ef0246fe04d6eb02305800a05703e2ff0355af0371ae0061a906145e04475205560301e40b0bd1a704c2f70a845a03a74e0545ff06e4070b86ab0d96a71672aa0152a90d82a70842a50832a30801ad0a91ab06244c01845703944f04344b05344906c44701d74004974b02e74302c73f03d73d04773b0380ac0040ab0315f10583f90662ad0121b108593300e3560733030131b300505b0099870284b20034ae0264ab0224a30164a000749f01a49d01949b0010af0027f00009db0ee0002051590b005c0080030151661a80061af0865b60e55aa04e05600a05905240a01e60205575304445f0871a704c2f70a845a03a74e0545ff06e4071654660e475a0e360b0594130e25631645571631ad0a91ab06244c01845703944f04344b05344906c44701d74004974b02e74302c73f03d73d04773b0380ac0040ab0315f10583f90422ad0121b108593300e3560731b300505b0099870284ba0574b20034ae0264ab0224a30164a000749f01a49d01949b0010af0027f00009db0ee0002051570b005c0080030521623000142ff0351ae0061a90b46ff16159b0b52fd0342fb0332f90321b10856f70256ef0246eb0233030131b300598702800045e45644e44a40b2f61ac1aa1a605c0590520de6290dc20600c20102f1ff02d2030211fd02b1fb03c6030175ea00f0b004b4d80564b200349b00120900b7f00009db0ee0004852040510061af06d1ad08d1ab08c1a908b1a70e15d509859d0e005800a057,
0x104a1b106a59601c44701d05c04773b0380ac0040ab03060301e40b0103f30995eb0070b100920400674005c44c0053560734b200349b0010af0027f00009db0ee0000000480ac0040ab0070b100920400674005c44c00535607349b0010af0027f00009db0ee0005eb00704f6b20936aa09456309155b09615400800400a15906615704215b04000908e05d0d24300ed41205945a03a4540893f805815300b44701d73b0ec6280eb60a09274e09a7480ea5f003140a01e6020305800ef2ad01215d00d93300e0b100920400674005c44c0053560734d80564ba0574b20034ae0264a806b4a000749b0017f00009db0ee0005eb0ab0070905620936b304f6aa09455b09500400a15b04000908e05d0d244701d4300ed41205940a01e45a03a45408973b0ec6280eb60a09260203074e09a7480ea0aa0040ad0485800ef2ad01215d00d93300e0b100920400674005c44c0053560734d80564ba0574b20034ae0264a806b49b0010af0027f00009db0ee0005eb15300b00c2070e960301720303b2010291ff02a1fd0201fb01b45e04434d07234b06f0b004b75200635305e35107134f07074005c44c0053560734b200320900b7f00009db0ee00020400603974b00545617b05d08a45f0e920600c2030211fd02034d09c1fb01b34b05d20102f1ff02d5fa17a5ea00f7410186030170b004b2050113560734b20034ab02249b00120900b7f00009db0ee00044c0050c21580081570bf1530b91550be4071794011783f91775ff1765f917515b0400091743540270070113f20da5ea00f0b00132ad01215d00d74101893300e3560734ae0264a806b49b0017f00009db0ee00044c20501104a1b106a59601c05c01345e04475205560301e40b01044701d3f309973b0385eb0480ac0040ab01f7410183560734b20034a000749b0010af0027f00009db0ee00044c2050b001303600201005c00a00901415b06500505015d00d00701193300e00040b3f22050b001008815800815706915506815306754204100040b3f215c15a00901400815509615309555a17315901515705200201015d00d00701193300e00040b20515a0b005c00800400a1723f80d45f10973540274a00077f00009db0ee0007412050b100902b1fc00c1fb03c2070dd20102f1ff02d2030216030175f10975ea00f0b004b4b20034a000749b00120900b7f00009db0ee00075244d2040060061af06d1ad08d1ab08c1a908b1a70d55d509805800a0570df44605a48505159704a1b108520600c20102f1ff02d2030211fd02b1fb03c6030175ea00f0b004b1b300505b0099870284b200349b00120900b7f00009db0ee00074b45e44c20405c00500c20102f20705a1ff02a20502720303b1fd0201fb01b6030175ea00f0b00040ad02e34f0a235504535309b74a03945601375205b0ab01f34d09c34b05d7410183560734b20034ab0224a000749b00120900b0af0027f00009db0ee00045f44c44640a05c01300c1ff02d20705a20102920502720303b1fd0201fb01b6030175ea]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294966408 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294966408) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294966408 12 c_Sw_m5s3_4294966408 (by decide +kernel)

theorem lb_m5s3_4294966408 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294966408 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294966408 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294966408

def f_m5s3_4294966432 (x : Fin 5 → Bool) : Bool := (4294966432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294966432 : List ℕ := [0x1b780000007080000002827cae79002400000958000000848000000000000000000000000960000000004200000968000000000000000972ab1187c361708008843e1d0d860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a002e0018e0000000000000000011b00000000000000000000000000000000000069174005b0000000008c000000000000000000000000000450000000000000000000c86331184c0000000096ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000598000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f4000008a78008300208000000058000000000000000000003800000b8000000000bc800008c9d80000000000000001900000000000000000000000185cc1c01050000000003780000005b8000000000000000000000000000000000540000000002d800000000082000000000005a8000153108007439129084800a8802a14fa75369800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030600ab565c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c001a3822d0008a00000000000000010e000000000c50000000009c8024a00c0e02fe000000000000037000009d000fc59000ceb6000000000003d00000000000000000000000000000000000031000000000000000000132000036214c13c1dcac0099cca633097800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e00001c600002a400005380000000000000000000000cc000000000ba1b80000004859b696480000006780000000000000000000000000047c000000000000064000fe655091d04b414844340f0800c1404,
0x100000000000000000000000000000000016100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228017e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a0000044005f40043230000000005c94760000000000000012ec6000000135000024c00be001160000000000071556b800004dc00001fdd40000181000000000017e7b0000000000000000000000000000000000005f30c00000000000000049d30000000000127c23a50df000011aeb000000000269380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e800000000000002a72000000000000d8000000000000000238000000000cb000000000000000000000000000001b40000001f001549180000001a59c00000000234d00000000000000000000000000000000000008bc8000000000000000000194000000000134797c000000000bc0000514000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000018b00000000000000000000000000000000000000000001500504000080001fa00340000000000000000000010c00a180001010000000000019c013e00000000000000d20000000000000000000000050013d391c5feae7e0009200a200000007f0000000000000000000000000000010a00a00000000002b5f6006d00284000000000007d00108009f802914700518000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000deac55c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280b000498000000b8800015e0000000009480000c0000000000004a9cee5000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a2c8a500000000000000016b005b000000000000000000000000000000000000001635300000000000000000000000000000000000000000000000000000000000005200000000000000000000000000000000000000000000000000000000000006d9326c0000000e873001440000b68000000000000000913393a7d6cc90000000000000000001454aa5ac560af5580000000000000000000000000000000000000000000000000000000000000034da8816ab59aec24b25524bc7325122bb6e9d8eb5a5d2f4000000000000040279389b4d0023316898022b120044401025940c1a3e85bcc6eb30c8080000790a01c0900001ea0b02820016e1c0040036000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae800000000000000000000000000000000000000000000000000000000000000000000000000000000000004f000000000000000000000000000000000000000000000000000000c4800000000000000000000000000030000000000001b0000000000f00000000012000000000038000000000f10380000f0778002e00003b8000000000002700001da2300001d8067cbd9ee4a0000000000000292e900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f000000000000001a80000000000000000000000000000000000000000000000000000000000000000000000000000006280000000000000000000000bb800001f00000002d2a800000000220577300000000000000a63d00000017600000cc00000000000000000000448c6e0000000000001780000000b098000000000763c000000000000000000000000000000000000291500000000000000002b05c0000000001d7a0010620000000152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294966432 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294966432

def c_Sw_m5s3_4294966432 : List ℕ := [0x14031286e71276e91266eb0bd6ef0be6f41255a512440609f3fc09e6fa0436f70966f003e05800905703f5ab0d05a107d1ae00e1a70b63001232ad00a15d0040070071ab0c01ad0c21a90b79330761b300d05b00898703600045b45645545144e44a4484463542041b005c0b612200400300912154d12000303300069c3fd2a81590060c90cd0080030050cf54a0ce0003fa2a61570060020c711f00400300909c54611e0003f62a415500600209c0c900400300907c5440c70003f42a215300600207c11d55711c15800f15307c15509c1570cd00800300511b6a211a00303315d00400700715b09d69d05c0009324074023fd2a92a62a42a20ef00f1570cc15509c15307c54d07b00800300511915911869a11700302915d00400700715b09b6a705b0009324073fd3fa2a72a42a20ee0cb15400f5510ca15307c00800300511615911515711469611300303315d00400700715b09a69d05a0009324013fd3f62a52a20ed00300907b0050c954c0c85440c715200f15911215711115511000302915d00400700715b0996a70c60009324073fd3f42a30ec10f2aa0102a910e2a710d2a510c2a310b0006d02ac0c30090590c505703f5a60c45a105805b0089870360004564511ad05c0c200905704505907a5ab05959e07905b00898703600045b44e1ab05c0c00c259a0c305800905703f5a103205b00898703600045144a1a905c0b70090570450590975ab04459809805b00898703600045b4481a705c0b600e1ab0591a70981ad0581a90c35aa0435990975a003e59b0c205800905702f1af0c16fb0576f10562fe0282fd0ed2fb0ec2f90b72f70b605d0115970551b110a30103d3030271b300d05b00898703600093345b45645144e44a4484460761091ae00e1ad0c01a90761a70551ab0771b300d9870360005971b005500e1ad0c01ab0771a90761a705559601105c00905909605702f1af0956f60bf6f10781b300d05b0089870360004564514462fd2fa2f82f61b00ed00e1ab0771a90761a705559601105c0090590be6ee1080570421af0941ad0936fb0921b300d05b00898703600045b44e4462fb2f82f61b00ec00e1a90761a705559601105c0090590bd6ea10705702f1af0911ad0901ab0756f108f1b300d05b00898703600045144a4462f92f61b00b701105c0bc5970551a600e1af0bb1ad0ba1ab0741a90b91b300d98703600045b4484462f71b00b60b75fb03c0ac0020ab0255f51064ab01d4a40060af0017f00009db0eb0002010b00b51055fe0540aa0020ad03b5f20b64ae00b4a30160af0017f00009db0eb0001ff0b00b41045f40250aa0020ad0535ee0b54a400649f0260af0017f00009db0eb0001fd0b00b11035fe0540aa0020ad02d5ec0b44ae00b49d0220af0017f00009db0eb0001fb0b00ac0192030b82010b71ff0b61fd0b51fb0b45f402e5fb03c5f303b5ef0535ed02d0ac0020ab0157450713520b33551020b101c5eb0ef3510ee34f0ed34d0ac34b0ec3571012070b120500c9320364ab01d4a40064a301649f02649d02249b0053590b22090180af0017f00009db0eb00098703600c2040192070b19320362030392010381ff0241fd0411fb0232090189db0eb0009875eb0ef0192030392010381ff0241fb0231fd0505ea01c0b00020ad05274a10020500c0ab01534d0ac9320362070b07450704ab01d4a400649b0052090180af0017f00009db0eb0009873510ee0191ff0241fb0232030732010721fd0505ea01c0b00020ab02c74f0ff3530713510707440fe0ad03a7420fd20500c34d0ac9320362070af4ae00b4a301649b0052090180af0017f00009db0eb00098734f0ed0192030392010381ff0241fd0411fb0235ea01c0b00020ad05173e0ac20500c0ab0159320362070ae7450ad4a400649f02649b0052090180af0017f00009db0eb00098734d0ac0191ff0241fb0232030732010721fd0505ea01c0b00020ab02c74f0fc3530713510707440fb34d0ac73f0fa0ad0ab73c0f920500c9320362070aa4ae00b49d02249b0052090180af0017f00009db0eb00098734b0ec0f84460f77ee0f67ed0f505a0f47f100549a0f33f208e0060379320369860f20ae0f17f30f07eb0ef7e90ee7e70ed7e50ec7e30eb0009db0eb,
0x10581a90324510ac35609b1b300d9870364ad01a4a40060af0017f00009db0eb0005a14462f91aa0590a21585b60897071571a800e1a70445aa04346606a45a01475a06974e02c0aa0020ad0887460684520e11af0941ad0936fb0926f20e035609b1b300d9870364ba04e4ae00b4a701b0af0017f00009db0eb0002fb1b01aa0b00590ae15670608946606a75a0690aa0020ad08774c0674580a25b70df5a80861a600e1b10991a903205d0115a003e0b10975970de1af0911ad0906f108f35609b1b300d9870364ba04e4ad01a0af0017f00009db0eb0004514462f91aa0590ac0bb1ae00e1ad0ba1a90b91a70bc1b10991b300d9870360002f71aa05c0ab1555b60897070dd2fc0282ff0576fa0432fb0dc2f90752f70745ab05930302798703600046745b3001ab05c05909800300304d00504c6d00c35800bd2ad00a15d00400700743104a00904b93300c2040192030392010381ff0241fd0411fb0232070aa6290495ea01c4d803549b0052090187f00009db0eb0004460b109700300304d00504c6d00c35800bd2ad00a15d00443104a00904b93300c2040192030392010381ff0241fd0411fb0236290495ea01c0b00020ad08874606845215400708e0ab01574501345103e5a20db5a103235609b4d80354a701b4a400649b0052090180af0017f00009db0eb0006f03f22061a905908e00300304d00504c43104a00904b6290490b00020ab0255f50172040ab73c0d94480976d00c35800bd2ad00a15d0049330375980980071530ad08774c0674580a25a808635609b4d80354ad01a4a40060af0017f00009db0eb0003fc2061a70590370192030392010381ff0241fd0411fb0235ea01c0b007649b0052090187f00009db0eb00073d2062040ab1525ea01c0b00a135609b49b0057f00009db0eb0004462070aa09a48515144601135609b0005d55963f205d09a1501b000e1af14f1ad14e1ab14d1a914c1a714b1b300d9870360005d443109d0b334d0ae34f0af3510b035314a35514934b0aa2060d89870363590b29db0eb00035609b00300304d00504c00904b43104a2040191ff0241fb0231fd0502010722030732070da6290495ea01c0b00020ab14835314735114634d1457791446d00c35800bd2ad00a15d0049330370ad08200708e73a0834d803549b0052090180af0017f00009db0eb0004844473f235705d09a0d62f60282f90d52fb0d42ff0d33010d22fd0803030279870360001b105c09907f2aa0102a909d2a709b2a509a2a30990090122ad00a54307e0009323f215b07f01200807f54307e15a00f1590c969d0d115307c1570c715509c0030296a70342aa0102a90ef2a70ee3fb1434031422a50ed2a30ec3f51414061403f713f3f313e40013d3fc13c3540b605d0be2ad00a15d0040070079330764490d973d0ab45a01474e01e5ff13b4540667480655f913a45001345708544f04844b08444708374402e74b05274303a73f05173b0820ac0020ab0255f50b82020192010b51ff0b41fd0b11fb0ac3560d89870364ae00b4ab01d4a80474a40064a301649f02649d02249b0052090180af0017f00009db0eb0002062040b00760102ab07f2a909d2a709b2a509a2a309915a00f1530be1570f01550cd1590f13fd1394011384071375a11360091355a51345ab1333f20d71b00552ad00a15d00400700759601100093245b45545144605d0be0102ab0632a90622a70612a50602a305f69205e0040032ad00a00305d9330375430640004063f31590080060f10102ab0632a90622a70612a50602a305f69205e0040032ad00a00305d9330375430a00003fc3f31570080060f00102ab0632a90622a70612a50602a305f69205e0040032ad00a00305d9330375430460004003f31550080060cd0102ab0632a90622a70612a50602a305f69205e0040032ad00a00305d9330375430810003fc3f31530080060be13215a00f15913115713015512f15312e00058015c0bd0282f70d62f90d52fb0d42fd0802ff0d33010d21b00b630302798703600045b45645545144e44a44844635420405c0b612d3f201200807f54307e15a00f1570c715509c15307c0030331590c969d0d12aa0102a90ef2a70ee2a50ed2a30ec3f512c3f712b3fb12a400129,
0x10ef2a70ee2a50ed40008b5f806574906645508a3f70a76f50e41590e75ef0532fc0282ff0892a30ec40602130104f5fe01e3fc01774f01415b07f5f402e2ad00a15d00400700745b04540306f3ff0313fb06e3f50403f302074501393300c2f90752f70745ab0595fb03c5f70305f303b5ed02d5eb01f45102f35609b3030279870364ae00b4ab01d4a80474a701b4a40064a301649f02649d02249b0057f00009db0eb0006f02fa2051b01ab0ad05705300300506c00901254e06d54304615400f15716a15307c0030296a70342aa0102a90ef2a70ee2a50ed40008b5f806574906645508a6f50e61590e72a30ec30104f4060213fc0175fe01e15b07f5f402e74f01440306f3ff0313fb06e3f70a73f50403f30202ad00a15d00400700774501345b0425fb03c5f70305f303b5ef0535ed02d5eb01f93300c45102f6fb05735609b4ae00b4ab01d4a80474a701b4a40064a301649f02649d02249b0057f00009db0eb0006f02ff2051b01ab0ad05708900300506b0090125540a854306415800f1570c715509c15307c0030296a70342aa0102a90ef2a70ee2a50ed2a30ec15b07f40602140008b3fc01740306f40502b3fb06e3f70a73f50403f30205fe01e5f80655f402e5fb03c5fd02a5f303b5ef0535ed02d5eb01f0ac0020ab01574f01474906674501345b04245508a45102f0560090590871af0c16fb0576f50e66f10562ad00a15d0040070072fe02893300c2fb0902f70ab2f908f20407605d0112070aa0b10975970552fd08035609b30302705b0089870364ae00b4ad01a4ab01d4a80474a40064a301649f02649d02249b0050af0017f00009db0eb0004463001b01aa1a80870102a905c2a505a2ab0342a705b69c0336a602900207c15200f1570a51590a41550a32a30ec15b07f4060213f50403f30205fe01e5ed02d5eb01f0ac0020ab02c74f0142ad00a15d00400700730104f45b04393300c3fc0375ab0442040761a600e2070a11ad08635609b1b300d9870364ae00b49d02249b0050af0017f00009db0eb0006fa6f01b01ae1aa1a80b00590870c55a60c445708574b0520ac0020ab01574501345103e5a105835609b4ab01d4a40060af0017f00009db0eb0006f01ad0b00590860df5b60891a600e1a90325a003e46606a45001375a0697440150aa0020ad05274a0854560961ad0e505800905708605d0115970551b10801af0957070dd6f60bf0b10976f107835609b1b300d05b0089870364ba04e4ab01d4a40060af0017f00009db0eb0004463002fd1aa08016915200f15516856e16754c16641e1650020030090920050916161641591631571627671611a800e1a70864731605a915f45906774d08771315e6f815d15b07f40008b3fc01740502b3ff0313f30205f80655f402e5fd02a5f70305eb01f0ac00215d0040070071ad0e50ab01593300c05d01174906674501320407659705545508a45102f2070aa0b10971b10801af0956f50e46f107835609b1b300d9870364c615c4ad01a4a80474a701b4a400649b0050af0017f00009db0eb0004463002fd1aa0570860cb15400f1530c85510ca54d07b0004013fd15c15a15815600909200f1530a615506d55506b54f06c0004043fe15c15a1581560050910e35570e200200300506b0090125540a654308115200f1570a51590a41550a31a600e1a90db5a315b1af0941ad09315b07f40602140502b4530683f30205fe01e5fd02a7470885eb01f0ac0020ab02c74f01445b0426fb0926f20e015d00400700793300c0560092040760590ae2070aa0b10971b109935609b1b300d05b0089870364ae00b4ad01a4a701b49b0050af0017f00009db0eb0004463002fb1aa05c0900e300207c5570e215200f1570a51590a41550a330104f2a30ec15b07f3fc0174060213f50403f30205f402e5fe01e5ed02d5eb01f0ac0020ab01574f01474501345b04545102f0560090590a25a015a5ab0441a600e1af0911ad0901a91596f108f15d00400700793300c2040762070aa0b10971b109935609b1b300d05b0089870364ae00b4a400649d02249b0050af0017f00009db0eb0004462f91aa05c08f0a25a80861a600e1b109905d0115970de45906774d0870ac0020ab0157450130b10971af07d1ad,
0x14ae00b0af0017f00009db0eb0004043f230105c01d0c21ac00e1af0d01a70444570851a90b74501745aa04374b0526f004f1ab0c045a01444f04844b08474e01e74303a73f0510ac0020ab0546fb09f5ff02140702200200300901200503420407654300f3ff0293fc02f0b10972070aa15b07f15d00400700744708d5970371b109993303d6e70a935609b1b300d9870364ae00b4ab01d4a301649f0260af0017f00009db0eb0004043f230105c05901d02f6f10665d409d43004d00200300901254300f00503415b07f45001340502b3ff03144b0843f302074402e5fd02a5f703073f0515eb01f0ac0020ab0256d00c35800bd5f50172ad00a15d00400700720407693303d0b10972070aa35609b4ad01a4a701b4a400649f02649b0050af0017f00009db0eb0004463fc30105c02f00f1590641570a015504615308100054315c15a00f17315600f15506d1590a81530a654f06c55506b0004043fe15c15a00503406774d1724581710aa0020ad02a5fc02b2040760b10972070aa44708d05800905d02d6f81700570335970376e70a993303d35609b05b0089870364ad01a0af0017f00009db0eb0004053f230100202d0321a80115a003f4500133fc0177440155f40250aa0020ad02a5fc02b2040760b10972070aa44708c59703735609b4ad01a4a40060af0017f00009db0eb0009324053f205703300f1590641570a015504615308154201200800300504c43109d5800bd5d509a15d00400700715b07f5970370009326f93f205d00202d0321a80115a003f05600905902905d09a5d409d4300e94500133fc0176280e87440155f40250aa0020ad0305f60312040760b10972070aa59703793303d35609b05b0089870364d80354a701b4a40060af0017f00009db0eb0004463ff3f23010290e145306874716f6f216e0aa0020ad0305f60312040760b10972070aa35609b4a701b0af0017f00009db0eb0004463ff30105902905c2a80102a505a2ab0342a705b2a30c62ad00a93316d69c0336a60290004073fd15c15a0030220102a905c2a505a2ab0342a705b69c0336a60290020652a30ec40306f3fb06e3f50405fb03c5f303b5ed02d40602140502b3ff0315fe01e5fd02a5f70300ac0020ab02c74f01445b0455ab0441a600e1af07d1ad0581ab0531b109905d0112040762ad00a0b10972070aa5970375a003f35609b1b300d9870364ae00b4ad01a4ab01d4a701b4a301649d0220af0017f00009db0eb0009324514463fd3f21a80570110d71b00550005973f203704844e07a74303a59e0790ac0021aa00e0ab0251af07d5f50171ad0865a003e1a70372040760580091a90b72070aa0b109705702f1b10993fd04f35609b1b300d05b0089870364a40064a30160af0017f00009db0eb0006f045144a44630105c02f09846606a45a01475a06974e02c0aa0020ad03a74204844e07a59e0791aa0870580091a90b705d0115970550b10971b105935609b05b0089870364ba04e4ae00b4a30160af0017f00009db0eb0005d545245144a4463f230005607400905907a05705359e0791aa0871a90b705d0115970551b105930109e44f04874303a0ac0020ab0255f50172040762070aa0b109735609b05b0089870364a40064a30160af0017f00009db0eb0006f15d545144a4463fc3f206616c05c0990003001b10590102a905c2a505a2ab0342a705b69c0336a60290020652a30ec3fc09e3000284060212ff0562fd07840306f40502b3ff0313fb06e3f50403f30205fe01e6f00535fb03c5fd02a5f70305f303b5ed02d5eb01f0ac0022ad00a0ab02c93300c74f0142fb0dc20407645b04505d0112070aa0b10972f90752f70745ab05959707735609b3030279870364ae00b4ad01a4ab01d4a701b4a301649d02249b0050af0017f00009db0eb0004461b01ab05705300300506b0090125540a854306415806515307c1570660070072a30ec0009324074044023fe3fd3fa3f43f200206507b0080030050cf54c0cc54a0ce0070070009324073fd3fa2a215700206600300506c00901254e06d54304615400f15d00400700715b07f0009324043fe3f215815615200206500300506c00901254e06d54304615400f15716b15307c0030296a70342aa0102a9,
0x10191ff0241fb0232030732010721fd0505ea01c0b007620500135307135107034d0ad74400e20700d49b0052090187f00009db0eb00000002943104a00904b62904993300c0b00014d80357f00009db0eb0002050010e94310ea6280e80080030aa00200305d00505e0ad01f69301054300f5800bd5ea0202ad00a15d0040070073f200693300c4d803549b0050af0017f00009db0eb0002050b00010562fe0286f008e2f70ab1a80872fd0802fb0ae2f90ac1ab09805800905701146606a45e18a45a0143fc01744701a75a06975218974e02c5f402505d09a0aa0020ad0156e70161b10595d409d30101d59703743002900901254300f15d00493300c45001374400e20700d35609b30302705b0089870364ba04e4b21884ae00b4a40060af0017f00009db0eb0003f22050b000608d05800905708c05b0089870360006e659644705c01a1872fe0282fd1862fb1852f91842f71833030279870360006e73000160325a003f1a801145001374400e35609b00093245f4463fd3f20570110530560741aa0871a90b745306844b08444708374708873f05173b08205d09a1b105959703730101d45001374400e35609b4a701b49f02649b0057f00009db0eb0005d53f20ad0150426fb05705600905908e6f10562fe0282fb0902f908f2f70ab1a80872fd0801ab0c045a01474e01e5ff02140702200200300503440502b3ff03144f04815b07f5fd02a5f703074303a3fc0175f402e05d09a1b105959703730101d4470833f302073b0825eb01f0ac0020b104962804a5d409d0090ea43002d5800bd15d00400700793300c20400e0ab01520700d35609b30302705b0089870364d80354ae00b4ad01a4a701b4a40064a301649b0050af0017f00009db0eb00074400e01f0ac0025ea0200b104b3f201254300f00802915d00493300c20400e0ab0154a400649b0050af0017f00009db0eb00074443002d0392020192010381fd0411ff0241fb0235ea01c0b007620700d49b0052090187f00009db0eb00074420400e00e1af1821ad1811ab1801a917f1a717e5b717d5ab17c5a517b05800905708c59705546717a45b1794551781b109960b1775ff1765f917505d0da0b00a14460aa35609b1b300d05b0089870364ba04e4ae00b4a80477f00009db0eb00020700d00f15b07e00054315c00f0102ab0632a90622a70612a50602a305f0006932ac0100545ff0214070223fc0175f40250aa0020ad02a5fc02b2040760b10972070aa44708d05800905703300202d40401d05d09a5d409d43002900901254300f15b07f15d00493303d6e70a959703705b0089870364ae00b4ad01a4a40060af0017f00009db0eb0003f230101d04d6d00c300200300504c5800bd2ad00a15d00400700700093243000802909f6fa04245a01474e01e0ac0020ab0545ff0214070220020030050343ff0293fc02f2040760b10972070aa44708c05600905901d00901254300f15b07f15d00400700793303d59703735609b05b008987036]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294966432 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294966432) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294966432 12 c_Sw_m5s3_4294966432 (by decide +kernel)

theorem lb_m5s3_4294966432 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294966432 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294966432 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294966432

def f_m5s3_4294966440 (x : Fin 5 → Bool) : Bool := (4294966440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294966440 : List ℕ := [0x10000000000000000000030400000042c00009680000001580000000018162b0578000000958000000001e8000095000000000000f0009700000000000000008d46631178b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d66ad380000000000000000000000000000000000000000000000000000000000000000000000028e0000000000000000000000000012300000000000000000000000000000000000066b5c011c0000000008f800014c1317d0c000000000000046c000000000000000000c68c6400000006c8013cda000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa7c00000014200000000000000000000000000000a900000aa00000000000000000000000000000000000000000000000000000000000006b9e8000100000000000a980000005580000000000000339e40a02000000000006c0000000002a4000000001a000000000000540000072678d072382a14ca200a50009c4d2612c6a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162b0801b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c8017e00000015c000000001690000000000000001140000000000000000000000000000000000000000000009d0017c000044800000000000005a00000009d80084b3590000000000000000001fc000000000000000000ba000023cfa7c3d96474009a4ce653198000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000541300000000000000000000000000000000000000000000000000000000000000000000000012600001240000000000000000015600000000000000000000000000000000000000002454f000000000ab8000000a6af5771e5b0000000002e4000000000000044801168e4691488a70c0282204058181009,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000138000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b0000129ac80000003c80000000059ace00000000000000007915000000000000000000000000000000000000000000000004dc000060000000087c4c00000000058b500000013800000b60000000b42e0000000002c1f800000000000000015cb80000000001e76002500000000e69400000016c0024c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035000000056db800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928000146000000000488000000000000000000000000000024954000000000000000000000000000000000000000000000004840000a880000004280000000000241550000000b70034578009a800294b0000000008eae800000000000000000114000000000431b98800000000060006f9b000dd381bcdc6d4a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000069005140000000000000b28000000000000000000009000a200000fb0000000000000000000000000000000000000000000000000000000019c01430000000f3000006400a100000007c80000000019401417f3e9f000000006200a00000000003c8000013daa7e000000000004f8008ede480000000000000000000020f0682c120600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad4bc000000000000000000016800000000096000003b000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000574000000000000000000000000000000000000000000000000000000000000002b80000000000000000000000000000000000000000000000000000000000002bc00000000000000000000000000000000000000000000000000000000000012d6b65800009d2512454240e8000000000000000000024eb8441799800000000000000000000ac52690a451a894000000000000003fc00007b3c400007abc000f477801dc000000000000000000c26331d8ac4618b4000087428000086c24010c845815a00000000000000005e41200fc7aca43a1102c941a00c23e413f14afd0844620e70fa981e0500001cc170181c00007483418193880050010006800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c00000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000058c00000000036000000000000000000000000000000000042000000000000b00000007284800007238dc41500001c21300001c00276ba9d63600000000000001a49900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000268000000001a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000680000000002900000000059000000000000000000052760000000000000000000000000000000000000000000000000000003300000007bab0000000000467700000000000000c80000000ea2500000000011158000000000000000070aa0000000000e740008cce0000000970000000003a57c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294966440 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294966440

def c_Sw_m5s3_4294966440 : List ℕ := [0x16ef02b6f703b6eb0576e905605800705702d2ff02c5ab0be5a10bd59d0411ae0032ad00c15d00b0070182f90aa1a707a1ab07c1ad0ad1a907b9330582f70a93030161b300205b00698701e00045b45645144e44d44a4484463542041b005c0e20bb0040080091260030135490bc0006983f92a81590060bb0b70080080050bb0030135490ba0006983f92a61570060b70870080080050b95460b80003f62a415500600208705d0080080050895440880003f42a215300600205d12555712415800a15305d1570b71550870080080051236a212200301315d00b00701815b04069905e0009324074023f92a92a62a42a20e112154d12015600a15305d15508700800800511f69a11e00301315d00b00701815b03f1590866990850009323fd3fa3f92a72a42a20e011d5490b615400a15305d00800800511c00308469d11b69611a15d00b00701815b03e1590831570820009323fd3f93f62a52a20b60b60080815480b515200a15503d15d00b15b03c15908015707f0009324073f93f42a30b21192aa0092a91182a71172a51162a31150006d02ac0b11145a611305800705702d59d0b205b00698701e00045644d1ad05c0ad0b159c02d0560070590b459e0b305b00698701e00044e44d1ab05c07c1125a111105600705907d59a07e05b00698701e00045144a1a905c07b0ad5aa07805600705905b59805c05b00698701e00045b4481a705c07a0031a907e1a705c1ad0b21ab0b159b07d59905b59c05a0580070570591af02c6ed0b02fe0172fd0e12fb0e03011102f90aa05d01d2f70a95970391b110f3030161b300205b00698701e00093345b45645144e44d44a44844605807c1ae0031ad07b1ab07a1a90581a70391b300298701e0005971b00390031af07c1ad07b1ab07a1a90581a703959601d05c00705903b0570596f603a6ed0af1b300205b00698701e00045644d4462fd2fa2f82f61b00e10031af07c1ad07b1ab07a1a90581a703959601d05c00705902b0570596ee02a6ed0ae1b300205b00698701e00044e44d4462fb2f82f61b00e00031a90581a703959601d05c00705710e1af10d1ad10c1ab10b6f110a0590576ea0791b300205b00698701e00045144a4462f92f61b00aa00705707805d01d5ab0ad5970391a60031af1091ad1081ab1070590561a90ac6e80771b300205b00698701e00045b4484462f71b00a91062fe0172fd1052fb1042f91032f710230301698701e0007243000a80a95fb0750ac0050ab0245f11014ab01a4a00110af0047f00009db0df0002010b00a70aa5f30760ac0050ab0245f11004a30154a00110af0047f00009db0df0001ff0b00a40ff5f40ab0aa0050ad0555ee0a84a402049f0140af0047f00009db0df0001fd0b00a00a05fe0510aa0050ad0545ec0a74ae01f49d0120af0047f00009db0df0001fb0b00740101ff0aa2010a91fd0a81fb0a75f30765fb0755ef0555ed0540ac0050ab0742030fe7410fd3520a63550fc0b100d5eb0e43510e334f0e234d0e134b0e03570fb2070a420500f93201e4ab01a4a30154a001149f01449d01249b0013590a520900e0af0047f00009db0df00098701e00f2040102070a493201e2030382010371ff0531fd0521fb05020900e9db0df0009875eb0e40102030382010371fd0231ff0291fb01c5ea00d0b00050ad02874a0fa0ab0747410f920500f34f0e234d0e134b0e093201e2070a34ab01a4a001149b00120900e0af0047f00009db0df0009873510e30102030382010371ff0531fd0231fb01c5ea00d0b00050ad0227420f80ab0747410f720500f34d0e134b0e093201e2070a24a30154a001149b00120900e0af0047f00009db0df00098734f0e20101fd0521fb01c5ea00d0b00050ab0f62030f52010f41ff0f37450f20ad02173e0f120500f34b0e093201e2070a14a402049f01449b00120900e0af0047f00009db0df00098734d0e10050ab0510b100d5ff0a05eb0501fa0102030f02010ef1ff0ee1fd0ed20500f0ad01b93201e20709f73c09e4ae01f49d01249b00120900e0af0047f00009db0df00098734b0e00ec4460eb7ee0ea7ed0e905a0e87f100149a0e73f203600602793201e9860e60ae0e57f30e47eb0e37e90e27e70e17e50e07e30df0009db0df,
0x13f803200703693300f6280985f00244d80194ba04e4a40204a00117f00009db0df0003f22050ab00800503f14d2a40092ab0742a90d52a70d46b20d341204f2a30812ad00c60a0d293300f56309735609f4ba04e7f00009db0df0002051530b00ab00800600503e0102070712050331fd0231ff0291fb01c2030492010485ea00d49b00120900e7f00009db0df0004463f235235034e34c34a0b103c0402a80092ab02e2a503e2a303c2a703f9330700002ac15b00802e0bb6990252aa0092a90c92a70862a50832a30800070189330700003f92ac15900807f0092ab0252a905e6980b72a70c82a50822a307f0070189330700003f92ac15700802f00a15504415304354202f3f201d4850965d40a143009215b14c1590bc1570ba5800e315d00b6d00b19330702ad14b54814a6980133f802700005d0030270926d00b15800e32ad00c15d00b9330274310a15d509648401d3f30a00070d00003f805d00302708e1b003959601d4470a435609f0004843f205d01d1491b00031af04d1ad04c1ab04b1a904a1a70341b300298701e0005d44310a10a635514834b09f34d0a134f0a23510a33531472060cb98701e3590a59db0df00035609f0102050332070951fd0231ff0291fb01c2030492010485ea00d0b00050ab0d135306f35106e34f06d34d06c34b0940ad04577906b73a0464d801949b00120900e0af0047f00009db0df0004844473f235705d0a402e2aa0090090932a303c2a503e2a90402a703f4300926d00b115a00a5800e32ad00c15d00b93302715908d15708c1550441530430070d054202f0003f83f30030a00391b108e59601d05c08a45006644c0647440657400635f506a5f10323fd0843f901300200800508945a06844f03145704744b0304490263f50cf4470463f30ce74e06774302274b02873f02173d01b5ed05473b0455eb0cd0ac0050ab0515ff0694070746a714655709154408869d0cc6990254ae01f4ab01a4a40204a30154a001149f01449d01249b0010af0047f00009db0df0003572ab2a22051530b000800607401730105f2fb02a2fd03a6ec05a6ef02b6f703b05800705702d2f90aa2ff02c59d0412f70a91ae0031ad0ad1a907b1a707a1ab07c1b10873030161b300205b00698701e00045b45645144e44d44a4484463f805c08a0c62fc0172ff0c52fb0c42f90c32f70c23010c130301698701e0001b105c0871450040080030900006a655640700800607408a54204200802e2aa0092ad00c2a503e2a303c2a90402a703f0009323f215b05d04200802e54308a15a00a15305d1550871590bb1570b70030136990252aa0092a90e12a70e02a50b62a30b24061444031433fc1423fb1413f81403f713f3f513e3f308f3540e205d0b52ad00c15d00b00701893305845a06874e0675ff13d4500667440655f513c44c06444f03145704744b03044902644704674006374302274b02873f02173d01b73b0450ac0050ab0245f113b2020102010a71ff0a41fd0a01fb0743560cb98701e4ae01f4ab01a4a40204a30154a001149f01449d01249b00120900e0af0047f00009db0df0002062040b00580092ab02e2a503e2a303c2a90402a703f15a00a1550e41530b51570e51590e63f913a3fd13940713859d1375a11365ab1350090ca3f208e1b00392ad00c15d00b00701859601d00093245b45144d44605d0b50626920612aa0090040082a90c92a70862a50832a30802ad00c00302f93302754308d0004063f31590080060e60092ab0622a908b6920610040082a307f2a50822a70c82ad00c00302f93302754308c0003fc3f31570080060e50092ab0622a908b2a70c76920610040082a303d2a50602ad00c00302f9330275430440003f83f31550080060e41345480b500400800302f5430430003f83f31530080060b513315a00a15913215713115513015312f00058015c0e30172fd0c62ff0c52fb0c42f90c32f70c23010c11b00e230301698701e00045b45645144e44d44a44844635420405c0e204200802e54308a15a00a15305d1550871590bb1570b70030136990252aa0092a90e12a70e02a50b62a30b240612e3f312d3fb12c40312b3f712a3f51296fa1286e71273f805f3fc0c03000172fb02a2fd03a6ec05a6f00bf,
0x120505c00b02d2ab0622a908b2a70c769206154304415400a15303e15702f15907f15b02e0040080090934300d93f80320030386280985f00245800e30aa0050ad0cd15d00b5ea0ce2ad00c00701893300f4d80194a001149b0010af0047f00009db0df0003f32050b000a0c03000176f00bf2ff02c5a10bd1ae0031ad1682fd1672fb02a1ab0b35a91666f91656ef02b59f0b405800705703a1a907b2f90aa4500662f70a91a707a74406546609a45a0685f506a75a09974e0673fd0b660b04f5ff0692a40094130db4070902a308156309755709145916444f03144b0303f70d744704615200a15502d2ab0252a708574d1637430222a905073f0215ef05573b04569801344902673d01b0ac0050ab03800200815702f15907f00503f0090283f801a15b05d0b100d5eb0332ad00c15d00b1b108793300f00703635609f3030161b300205b00698701e4ba04e4ae01f4ad1624a40204a301549f01449d01249b0010af0047f00009db0df0003f220505c0090be1ae0031ad1611ab1605aa0785b609b1b300298701e00046745b1b01a81a605703a0602a40092a303d2ad00c0009322aa2a82a615500802d08d15800a15708c1530431550445420420003f93f215c15a00902802d44c06445704774006374b02844f03144b03044902674302273f02173d01b0ac0050b100d0ab0245eb03393300f5f103235609f4ab01a4a30154a001149f01449d01249b0010af0047f00009db0df0003f83f220505c01a05a6ed05f59d0413000172f90792ff02c1ae0031a907e2f70771a705c2fd03a6eb05759b07d6e905659905b6f703b2fb02a6ef02b05800705702d1ab07c1ad0ad1b10873030161b300205b00698701e00093245644e44d44a4483f83f205c02d15f2f80172f70ac1a80031a70512ff0b02fd0af2fb0ae30105f6ec0591af04159c02d1b10873030161b300298701e00093244d3f83f21ac1aa05c05702d0050ad0990b100d0ab03860b04f5eb03320403748415e4130db00200800503f00904256309754304315200a15515d7240a815915c15715b75b09a46709b5b70da15b05d15d00b0070361b10875d403435609f4ba04e49b0010af0047f00009db0df0009323f23002fe2fc2fa1a705c0570510031a70da1af0415b609b59c02d0560070590504060695fe06774f06845b08a46609a75a09960b04f41315a1a907b4500667440655f506a3fd0846b30d569d0d61ab07c1ad0ad44c0647400635f10323f901369905e44f03145704744b0304490264470461b108774302274b02873f02173d01b73b04535609f1b300205b00698701e4ba04e4ae01f4ab01a4a40204a30154a001149f01449d01249b0017f00009db0df0002a920515a0ad05c0080030501596fb1583000172ff02c1ae0032fb02a2fd03a2f90792f70771a705c6ef02b6f703b6eb0576e905659905b44f03145704744b03044902674302274b02873f02173d01b1b108735609f3030161b300298701e4ab01a4a301549f01449d0127f00009db0df00045a4071ac1aa1a80ad05c0590500092a50602a303d15400a1530915560904060695fe05115907f15702f15b02e0090932ab0252a905e2a70855800e36980132ad00c15d00b4300d93f803293300f6280985f00244d80194ae01f4a00117f00009db0df0002050ab0030380d82060102030382010371ff0531fd0521fb0506290355ea00d0b00404d801949b00120900e7f00009db0df0004852040370031af04d1ad04c1ab04b1a904a1a70345d50730580070570725970391b108705d0954850d84460712060102030382010371ff0531fd0521fb0506290355ea00d0b004020503f1b300205b00698701e4d801949b00120900e7f00009db0df0003f200800503f15720605835609f9db0df0002040b004015615600a15915515308854b1545531535450893fb1524031513f50cf1550b85f30765fb0755ed0545470b93f70d75ef0550ac0050ab03f0b100d15b05d15d00b5eb03393300f4ab01a4a301549f01449d01249b0010af0047f00009db0df0003f220500800503f0d42a60092ab0cc6b20d32a90d669c15056314f54d14e41204f60a0d23fc06a5f40ab2a50602a303d15400a15702f15907f15303e15b05d2ad00c15d00b0b1035,
0x103f0040080090ca0070361b00023f30005d509620403748400300302705c0010000000102070952030492010481ff0291fd0231fb01c0b004035306f35106e34f06d34d06c34b0942050003f201d77906b05c00135609f20900e9db0df00048400316b43109d6d00b100400800916a6290352ad00c0070180b000a93300f00302705c0014d80197f00009db0df0003f320500009c20401020707135508f5ea00d3f203c73b0dd2030492010481ff0291fd0231fb01c0b00054470720ad01b05600773c0260ab0d105907359703944800b35306f35106e34f06d34d06c34b09477906b4850035d40021b108735609f05b00698701e4d801949d01249b00120900e0af0047f00009db0df00005c0010dc43109d62903535409c0b000a3f20097780de20403735609f4d80197f00009db0df00048505c0030031af04d1ad04c1ab04b1a904a1a70341b300298701e0005d41b00020031af04d1ad04c1ab04b1a904a1a70345d50730580070570724460712060102030492010481ff0291fd02335306f35106e34f06d34d06c1fb01c5ea00d77906b0b004048503720500b34b09e73d1695970391b108735609f1b300205b00698701e49b00120900e7f00009db0df00044805c00b0031af04d1ad04c1ab04b1a904a1a70345d50730580070570724850de4460dd7790dc73a08f43109d35409c6290355970390b000a1b10873f200935609f1b300205b00698701e4d80197f00009db0df00073c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294966440 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294966440) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294966440 12 c_Sw_m5s3_4294966440 (by decide +kernel)

theorem lb_m5s3_4294966440 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294966440 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294966440 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294966440

def f_2 (x : Fin 5 → Bool) : Bool := (4294966400 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4294966400

def f_3 (x : Fin 5 → Bool) : Bool := (4294966408 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294966408

def f_1 (x : Fin 6 → Bool) : Bool := (18446744073708552320 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294966432 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294966432

def f_6 (x : Fin 5 → Bool) : Bool := (4294966440 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294966440

def f_4 (x : Fin 6 → Bool) : Bool := (18446744073708555392 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨0, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem req_6 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem sub_6 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨0, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_6]
  exact lower_6
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938463463374606336293650432 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ false x)) t' → 6 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem req_4 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem sub_4 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ true x)) t' → 6 ≤ t' := by
  rw [req_4]
  exact lower_4
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 8 ≤ t :=
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (7 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (7 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [6, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98914__k8

theorem PEqualNP.Outside.V_meta_98914__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374606336293650432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374606336293650432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98914__k8.upper, PEqualNP.Outside.V_meta_98914__k8.lower_0⟩
