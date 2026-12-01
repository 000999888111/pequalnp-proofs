import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98862__k8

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

def f_m5s3_4294954112 (x : Fin 5 → Bool) : Bool := (4294954112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294954112 : List ℕ := [0x1540000000a78000000000000000a70000000000000000990000000878000000005680000550000000002f6b800b8801f75e7d0017c008a5edd74ca5d2a92009f4f6793b9d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a500398000000000000000000000000000000073ba56400000000000000000000000000000000012c004c0016e00000000000000000000000000000343440000000000000684340000000000000000000000000000000a2000016b750000000004fc000000000000000003011288dfefc0000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ee00000a00000004bc000000000000000000000000000000000000000000000000000000dc0000000000000000000000000000000000000000000000000000000000002ec000016d3c00980025c00000000000000000000000000000b600000e1000000000ba802c48b284c400000000000003c800000070000000000000000000000000000000000000000000000000000000001a8000000000000000000001a55800000037c00000000078000000000006f000009f260fc8c452210c840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ed675d1e20a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e4772980126000000000000000000000000000af00000000067bc49631479e8e40000000000060b00000000000000000002a2000000000004100000000000000000043ab600000000000000ec0000000000000003fd0000002e672e3714e26e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020e00642660c00000000000000000000000000000000000000768000000000000000000000000000012e0043801440000000000000000000000000000069222d03a7280000006ab2400000000000000000000000000000000000000008500120d6b81594e00a2bbac36f330005a230f08852dd0e05034070500c1a04,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001420000000017a00000b2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004680000fe005e40063290000000000000000000000000000026cb000000005e000017000bc000925400000000085c117e000000000000000001500000000000000268830000000000000000000031000000000000004d1ad9c000000000007ebd90200000000048909d6260000001400000000004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000290000000500de00000000000000000000000000000000000000000000000003c000ec0000000000000000000000000000000000000000000000000000e80000000b625000000000000000000000000000000000000000002100001660000000d2890000000008623ad20000000000000000000000000000000000000000000000000000016db75a80000001ec0000a095c0000000016a6000000ce00003bc003200440000000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000000000498000000000000000000000000000016600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000094002480000000000000000000000001380000000012a0000000000005c000096ca4000000000ba00000000000000000000ac8000000000000000000009a00000000000938000000618000000000000000000006600000000000004940000138000000000000000918003e5f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a5f80099800000000000000000000000000000013500000000000228b8adae8000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000582035f000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000810000000000000000000000000000000000000000000000000000000000000628d6fa00003e400000000000000000000ae492b0014da1d080095a30000000000000000000011947a4369b2d86b9f0000000000000000000000000000000000000000000000000000000000000139e4f35e3d1ea7432144e671659fd989d003e2a8f7a9d4800000000000005a31d8c94421a94c554328cca8584b91632b6dcb0200f004709edc0c80800008d86c0c0c000023c0b0482000003e804003d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013000000000000000000000000000b18000000001b00000000000000000000000000000000000000012000000000000000000000008e0000002340e000023318128000000005540000000006e000045ce000000000016000022c110047e2a0591002403e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e800002ec0000000b8600000000000000000000000000000000000016500000000000000da00000000000000000000000000000000000000000000000b9800005a00000002a31000000000000000000000000000000fcab000000103000012200000003a2b0000000004d98594000000000000056000000000000000000070000000000000000000c26980000000055c00001b0e59a00000000000000805f640000000158e8004c58be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294954112 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294954112

def c_Sw_m5s3_4294954112 : List ℕ := [0x144f04c44b03244902644701e3f304b74809074303773f03573d01f73b0255eb0570ac0020ab02a5f908a6f50893560d605b00b98704e4a800d4a303649f01549d01049b0040af0017f00009db1140004003f63012050b00d80061ab0811b10f01af04a1ad0301a707f1a903a59f0825a40b759908059b06a1b300598704e0006f445544e44a44840005907c0ef00400300304900903155708654301d1560db6ac0d92a31192ad00a93307c00705f2ab0d800040c4074013f63f43f22a415405f0ed15800915b14c1530945440b40080030030db15d00893307c00705f0050ef0006ad40c4073f42aa2a21561540db0132a90692a50542ad00a93307c00705f0090313f50ee3f30235450ed5430221580092ab0952a70972a30b615b0961530ec6a60b555604955d0eb0006ad40c40715c1561540030db0e82a80132a70b10006ac2ac2aa2a42a20d900300505600903154605554302115411b15711c93307c00705f0030686a10670004074013f63f43f22ab2a40d814b2fc01b2fb14a2f91492f71482ff0ea30301a98704e0006e73000d70dc3510d935314735514634f0d834d0d734b0d620614598704e3590db9db1140003560d61445440b40080b315a00915311b2a30e96991431590e615d00800306800705f6a10670009324013f42ab15615411b1422a90e86ad0e60080030050b20030886a10675510870004012ab1590060e61410080032a70b10050e76ad0e66a70955570860004072ab15700600211c0030050660090945440650003f42a215300600211b03915400955102015309400800300514000313f69613e15905415706415d00800700715b0936b30e50009324134013f62a52a211a0200080b05500e415200915908515708415d00815b0831550e30009324074013f42a311913d2aa0132a913c2a713b2a513a2a31390006d02ac11800c0590af0570535a60ae5a503005b00b98704e0004564551ad05c11700c0570510590825ab05259e08105b00b98704e00045b44e1ab05c11600c0570510590805ab09259807f05b00b98704e00045b4481a705c0e21381ae0061ad0e21ab0e11a91371a71361b300598704e0005971b00e10061ad0e21a70ab1ab0ad5960471a909105c00c0591356f61340570481af0636f50ac1b300505b00b98704e0004564554462fd2fa2f82f61b01150061ab0e11a70ab5960471a909105c00c0591330570626fb1326ee1311af0501ad07e1b300505b00b98704e00045b44e4462fb2f82f61b00e00e05fb0aa0ac0020ab02a5f91304ab0464a800d0af0017f00009db1140002010b00df12f5fe0610aa0020ad0605f60df4ae0114a70240af0017f00009db1140001ff0b00de12e60a02f0aa0020ad0385ee0de4ba01249f0150af0017f00009db1140001fd0b00dd12d5fe0610aa0020ad02e5ec0dd4ae01149d0100af0017f00009db1140001fb0b00da01920304f2010e01ff0df1fd0de1fb0dd5f80905fb0aa5f70605ef0385ed02e0ac0020ab01c74912c3520dc35512b0b10145eb11935111834f11734d11634b11535712a2070da20500f93204e4ab0464a800d4a702449f01549d01049b0043590db2090180af0017f00009db11400098704e00f2040192070da93204e2030452010441ff0431fd0421fb0412090189db1140009875eb1190192030452010441ff0431fd0421fb0415ea0140b00020ad07d74a1290ab01c74912820500f93204e2070d94ab0464a800d49b0042090180af0017f00009db1140009873511180192030452010441ff0431fd0421fb0415ea0140b00020ab02974f1270ad03774212620500f93204e2070d84ae0114a303649b0042090180af0017f00009db11400098734f1170192030452010441ff0431fd0421fb0415ea0140b00020ab02d75b1250ad03573e12420500f93204e2070d74ba01249f01549b0042090180af0017f00009db11400098734d1160192030452010441ff0431fd0421fb0415ea0140b00020ab02974f1230ad01f73c12220500f93204e2070d64ae01149d01049b0042090180af0017f00009db11400098734b1151214461207ee11f7ed11e05a11d7f100449a11c3f405f00607c93204e98611b0ae11a7f31197eb1187e91177e71167e51157e31140009db114,
0x104573c0263560d61b300505b00b98704e4d803c4ba01249d01049b0040af0017f00009db1140004493002fe2f81ac1aa1a605c04401b2fd0632fb0502f707030301a98704e0003002fe2f81af04515d2fc01b2fb0f96e80fc5990fe2f70e81a80061b10ac30301a1b300598704e0004493002fe2f81ae1ac1aa1a605c05904400915b02c15902215701d1550211530285420230020030050406d01182ad00a15d00800700743103f3f203e00903493300f20404120709e62903d5ea0140b00020ab01c7490164550b75a50301ac0061ab0521a70921a90fe4470745aa0fd5980fc05800c1af07305d0436e90fa6e70ea0ad01f0570625970e173c0266fb0fb6f505b3560d61b300505b00b98704e4d803c4a800d49d01049b0040af0017f00009db11400046745b4492ff2f81b004300915b02c15902215701d1550211530285420230020030050406d01182ad00a15d00800700743103f3f203e00903493300f2040412070c462903d5ea0140b00020ab02974f01745b08c5aa0761ac0061ab0ad1a70ab2fb15c2f70bd1a90910ad02573a01e4460471af0755970e16f505b6e90fa5b70a03560d61b300598704e4d803c4ae01149b0040af0017f00009db1140004672ff2f81b005d04300c05709f05907444609e05d0c45ea0140b008b2060425970e11b10ac6e70d73560d605b00b98704e49b0047f00009db11400030020404206a59a03a05800c1a80060570481af0736f505b2fe01b2fd1152fb0e02f90422f70bb1ad1171ab1161a70e205d0db45a01745709b44f04c44b03244902644701e74e05974b07d74303773f03573d01f73b0250ac0020ab02a5ff09d5f904f2020194540162010df1ff0de1fd0dd1fb0da1b10ac7480900b10413560d630301a1b300505b00b98704e4ae0114ab0464a800d4a303649f01549d01049b0042090180af0017f00009db1140003002062040420f61a80061af0721b300598704e0002f91b01ac1aa1a605c0420452020192010441ff0431fd0421fb0415ea01449b0042090187f00009db1140002062040b10410905f904f2020190ac0022010df1ff0de1fd0dd1fb0da0b10dc0ab01c4a800d2090180af0017f00009db1140007482062040900192030452010441ff0431fd0421fb0415ea01449b0042090187f00009db1140007482062040b10dc0192030452010441ff0431fd0421fb0415ea0140b00020ab01c74901645505d5a40711a60061a90912f90bc6eb15b0ad02573a01e4460471ab0ad05c0e82fb0f95970e11af0701ad09c6e80bd3560d61b300598704e4a800d49b0042090180af0017f00009db1140002f72062041b00bb0f42f601b2f90f32fb0bb2fd0f22ff0f130301a98704e0003001b10ac07c3f70335ef0380ac0020ab02a0b10f85f908a4a800d49f0150af0017f00009db11400040035430020507c15a59d0c36ec1591a60061ab0f71a90f62f801b2fb0dc2fd0ac2f70e81b10f04511582ff05b1af04a6f40485a405305600c05907c7451571ad11705d0db45401645709b45305c44f04c44d0c244b03244902644701e74809074b07d74709a7430377410c173f03573d01f73b0250ac0020b11565ef1550ab02a5f908a3560d630301a1b300505b00b98704e4ab0464a800d4a70244a51544a30364a106f49f01549d01049b0040af0017f00009db1140004003f630020507c1531aa0061a91521a71511b300598704e0002f71b01ae1ac05c0e81505a114f1a60061ab0c01a90bf5a30be6f214e6f014d1b300598704e0004524502fb1b01ae1ac05c0570dc0061b10bb1af0501ad07e2fa01b2ff05b2fd0ac6f407c1ab0812f70bd2f90bc1a903a1a707f59f0826e90f56eb09959b06a59908030301a1b300598704e00045544e44a44840030005907c01b2f70f42f90f32fb0bb2fd0f22ff0f11b00e159604730301a98704e00044630005d0db00300306e00505600903156309854605554302115405f2a511a2a311941202740605a60a0ba5fe05975b02b74f01746705845b05140d06d3f503b3f304b0070075b70b95ab05260506c5ed02e5eb0573560d64ba0124b506b4ae01149d01049b0047f00009db1140009324013f62051ab0ad05c0570d90b81b00e159604705c00c05704805907c454016,
0x11140003001ac15615205c0430b73f70334120275ef0cc60a02f0aa00293300f0ad0354ba01249f0150af0017f00009db11400073f4012051550b00630732fe01b2fd0632fb0502f90722f707030301a98704e0003001af05c0500020ad02e0ab02f5ec03b60b0273f40ad4130932a308315a00915909440007c35507b0b10b473b05e15d0084470745970e193300f05800c1b10ac2040426e70d70570913560d605b00b98704e4ba01249d0100af0017f00009db1140003001ac15615415205c09401b2ff0732fd0632fb0502f90722f70701ae0ab30301a98704e0003001ac15905c0940b30091072aa0132a90c62a70c52a50935621062ad00a2a308300093241315b09311a2a405f2a311940605a5fe05974f01745b0e21a60061a90bb1530b91ab0d91590ab1af0755b70941550b741202740d06d3f70333f503b3f304b60a0ba60506c5ef0385ed02e5eb0570ac0020ab02d75b02b46709144904340007c35507b0b10b473b05e44709f0070075970e193300f1b10ac2040423560d61b300598704e4ba0124b506b4ae01149f01549d01049b0040af0017f00009db1140003001ac05c0570910020ab02f0ad03860b0275ee0330b10344131073f607a0080b32aa0132a90c62a70c52a50932a308356210654708f15a0091570ff2ad00a15d00893300f1b10ac2040424ba01249f0150af0017f00009db1140003001a91581541520bb00300306e0050660090315631055440655430280004133f43f21530060b900300306e0090200050560070075630985500395460550009324134013f61550b700915b02c15902215701d1550211530285420230020030050406d01182ad00a15d00800700743103f3f203e93300f00903462903d5ea0144d803c49b0047f00009db11400073a2050b10b401b2ff0732fd0632fb0502f90722f70701ae0061ab0b91a71041b10ac1a907730301a1b300598704e0005b73001ac05c05709401b2ff0732fd0632fb0502f90722f70701ae0061ab0b91a90771a71041b10ac5b605830301a1b300598704e0004673001ac05c0570911665b605805600c0590af5a60ae05b00b98704e0004674561ad05c0450b705800c05704805b00b98704e0006f45a445505c04400c05d05d0570cd5a407959a03a1a80061a71011ab0f70590996ea0bc44b03273f0cc5ee0333f60560040030090205500395460551540ad1590ab1af0721ad0cb2f80431570b40030944621651530917561642a31193f503b5ed16346602b41202745a01740605a45401675a02d60a02f74e0295fe06174801c0aa0020b10f815d00800700740007c93300f0ad01f1b10ac20404273c0263560d61b300505b00b98704e4ba0124b61624ae0114a800d49f01549d0100af0017f00009db1140004493543000430061ad0761ab08e1a90791a70715ab08c5a505d05c0441af0452ff0431b10ac1b300598704e00046746345b4554494013f43002f82a215615204301b2fd0ca2fb07e2f709c1ac04430301a98704e0004674494013f43002fe2f82a215615205c04400c0570510591035ab0525a20c01aa04445305c7470c95f60783fe08d00400300309441202745a01740605a60a02f74e0295fe0610aa0020b11025f81610090201a710155003954e0c815d0080070071540ad93300f1590ab0ad01f1b10ac2040421af04573c0263560d605b00b98704e4ba0124ae0114a800d4a702449d0100af0017f00009db1140004674494013f43002fe2f82a21ac15615205c0440a46b20a32a80130040032a70a20090b45451602ab11c2ad00a0070072a50645630c70009324134073f42a21570020b411b2aa0132a90c62a70c52a509315a0092ad00a15d0080009324013f42a21581561541520ad1001a80061ab15f1a715e93300f1b10ac2040421b300598704e0003001ae1ac1590ab00915509815908715b09615708656206e55008855604900041340740115c1520030940940080030030490050665570a15440650004073f42a215300609100915b02c15502115302854202300200300504043103f3f203e00903462903d5ea0140b00020ab02d75b02b46705805600c0590446d01182ad00a15d0080070071591001570ff5b707793300f1a80060ad01f1b10ac2040421af,
0x100b98704e4ba0124ae0114a800d4a70240af0017f00009db1140004013f22051570b00430672aa0132a90d02ad00a93300e30000f0006a12a62a42a20420132ab0672a90d06a00680020032a70a200508d0090312a50642a308454e0d454301d15601b15901a40316b5fb0aa4000d840d06d3ff0783f90d33f70333f503b60506c5f70605f10d25ef0385ed02e0ac0020ab01c2ad00a00700793300e30000f4b506b4ab0464a800d4a70244a106f49f01549d0100af0017f00009db1140007483f22050b005701a00915b08f1530a615503954607a55102000804200501b15d00893300e30000f00040c4013fe3f83f63f43f215815601b0b12a60132a516a6ad0eb6991692a30b055c0ec54810915200915504215b0d12ab0672a90d05500886a00680020032ad00a15d00800700793300e30000f00040c4013fe3f815815600800404216869e0cf2a60132a30e354e0c82a51082ad00a93300e30000f0003fe2aa2a81550080030420832a20ad15a00915505515306554705654506615d00893300e30000f00040c4013f63f415815600501b0692a80130090312ab0e62a70a52a50542a30855430222ad00a00700793300e30000f0004024013f215901a05f2a511a2a311940605a1550b741202760a0ba5fe05974f01745b06205600c0590af75b02b4670456fb0fb40d06d45709b3f70333f503b3f304b60506c74b07d5ef0385ed02e5eb0570ac0020ab01c7490164550446f505b40007c2fe01b35507b93300f2fd0ca2fb07e2f90cb2f709c5a60ae0b10b42040425a50301ac04305d05073b05e4470613560d630301a05b00b98704e4ba0124b506b4ae0114ab0464a800d49f01549d01049b0040af0017f00009db11400030000f00915b02c15902215701d15502115302854202300200300504043103f3f203e00903462903d5ea0140b00020ab01c7490164550446f505b6d01182fe01b2ad00a15d0080070072fd0ca2fb07e2f90cb2f709c5a503093300f0ad0251ac04305d05020404273a01e3560d630301a98704e4d803c4a800d49b0040af0017f00009db11400044730006100915b02c15902215701d15502115302854202300200300504043103f3f203e00903462903d5ea0140b00020ad02573a01e4460db0ab02974f0176d011845b08c2ad00a15d0080070075aa07693300f1ac0432040423560d64d803c4ae01149b0040af0017f00009db11400030005d05000915b02c15902215701d15502115302854202300200300504043103f3f203e00903462903d5ea0140b00436d01182ad00a15d00800700793300f2040424d803c49b0047f00009db1140003001ac0430061af0751b10ce1ab08e1a90791a70715b70a05a505d46602b45401675a02d74801c0aa0020ad02573a01e4460db05c04340007c35507b2040423560d61b300598704e4ba0124a800d49b0040af0017f00009db1140003001ac0b00430a46b20a32a80130040032a70a20090205501672ab11c0030492a50642a30845630c755708615604340605a5fe06115306341202760a02f40007c0aa00235507b0b10b473b05e4470745970e11b10ac6e70d705800c0570910ad0502ad00a00700793300f2040423560d605b00b98704e4ba0124ae0110af0017f00009db1140003001ac05c0430630090205500e40004134012051530b00630811aa0061a707f59f0825990801af0501a903a59b06a05800c44f04c44b0324490261b10ac05709174303773f03573d01f3560d61b300505b00b98704e4a303649f01549d0107f00009db1140003001ac0ad05c0500e52a40132ab0952a70976a60e740605a5fe0610aa0020ad02e2a90a45ec03b6b20a33f406600400300306e5631052ad00a0070072a30b093300f5570a15440654ae01149d0100af0017f00009db1140004132051530b00080631035a20c045305c7470c95f60783fe08d00400300306e41202760a02f0aa0020ad03774204c44e08259e0811aa0061a903a59b06a44b03273f0635630981a707f59908044904300902055003954e0c815409440007c35507b0b10b473b05e4470740070075970e193300f05800c1b10ac2040426e70d70570911af0503560d61b300505b00b98704e4ba0124a70244a30360af0017f00009db,
0x10020b10b40ad0575ea04b2040393f201a44701e1b104d05600c30000f3560d61b300505b00b98704e4ba0124ae0114a800d49b0040af0017f00009db11400073a05c05801a10e3f80393ff0a76f30be6ed0c344d0c23f70a96eb0cd5a20bf59c10d4060a86fa0627410c14000896f404859a03a1a80061ab1161a70e245a01745305c44f04c44b03244902674e05974709a74303773f03573d01f1af04a1ad0300ac0025a40530ab02a4540165ff09d5f904f74809020201920708b2010df1ff0de1fd0dd1fb0da1b104d0b104930000f3560d61b300598704e4ae0114a800d4a70244a30364a106f49f01549d0102090180af0017f00009db1140004463f320405c0570390132a91112a711069210f00400300907a2ab11c2a50642a308454716f00302354301d1560392ad00a00700793300e30000f0004074013fe3f83f63f303900915b02c15902215502115302854202300200300504200902015d00800700793300e30000f0004074013fe3f83f63f315603903915400915b08f1590d51530a655102054607a15d00893300e30000f0004013f615600902009e2060415ea01449b0047f00009db1140004462040b104904920501a44701e05600c3560d605b00b98704e00073a3f205c05801a09e2060415ea0140b004949b0047f00009db1140004463f220405c05704900915b08f1590d51530a615503954607a5510200080030030490050423f40451570313ff0a73f910e3f70a96f30be6ed0c36eb0cd5a20bf59c10d59a03a4060a81a80066fa0621ab1161a70e245a01745305c44f04c44d0c244b03244902674e05974709a7430377410c173f03573d01f4000891af04a1ad0300ac0026f40485a40530ab02a4540165ff09d5f904f7480902020191b104d20708b2010df1ff0de1fd0dd1fb0da15d00800700793300e30000f3560d61b300598704e4ae0114a800d4a70244a30364a106f49f01549d0102090180af0017f00009db1140004463f22040b005c0570490132a90692a505415800915516e15b0961530a12ab0952a70972a30b60090205500885440ee5560496a60b52ad00a15d00893300e30000f0004074013f51560030490d115a0091590875500b26a10421531092a30e91550552a70cf2a510c54916d69916c54705669f10b15d00893300e30000f0004013fe3f83f615600504208d00400300903100304955708654e0d454301d00700793300e30000f0004073fe3f215703100915b08f1590d51530a615503954607a55102000804515d00893300e30000f0004074013fe3f63f43f21560451082a40426a006815400915908715b0961530a12a70972a30b65500885560496a60b500200300504515d00800700793300e30000f0004074013fe3f63f43f215600804506515200915b0d11590875500b26a10422a31195450661550552a70cf2a510c54705669f10b15d00893300e30000f0004074013fe3f63f43f21560080050450061a90771ab0521a70925b60585aa05146602b45a01775a02d74e0290aa0020ad01f73c0264480451af04a1ad0305a405345401674801a1b104d05600c0b10b430000f3560d61b300505b00b98704e4ba0124ae01149d0100af0017f00009db11400073a3f220505c05801a0692a80130090312ab0e62a70a52a50542a308554302215801b15704340d06d3ff0783f90d33f70333f503b3f304b60506c5f70605f10d25ef0385ed02e5eb0570ac0020ab0451af04a1ad0304000895a40536f404805600c2ad00a00700793300e30000f05b00b98704e4b506b4a70244a106f49f01549d01049b0040af0017f00009db1140004554482050b005c0580450061a90771ab0525b60581a70e25aa05146602b45a0171b104d75a02d74e02930000f3560d61b300598704e4ba0124ae0117f00009db1140004482051ae1ac0ab05c0570450061af0751ad0761b10ce1ab08e1a90791a70715b70a05ab08c5a505d05c00c0570626fb0a840711c2aa0132a90a405910a45305c7470c96b20a346602b41202745a01745401675a02d60a02f74e02974801c0aa0020ad0606f20a75f60783fe08d0040030030686a10422a70a25630c70090312a50642a308454e0d454301d2ad00a00700793300e30000f3560d61b300505b,
0x10c42060410b000020500105c00b0000000132ab17f2a91112a71102a517e2a317d69210f00400300302300917c3f20b81b00e159604744701e73b0250ac01554300220500105c00b2ad00a00700793300e30000f3560d649b0047f00009db1140000b000000915b02c15902215701d15502115302815d00893300e30000f0005430020061af0751ad0761ab08e1a90791a70715b70a05ab08c5a505d46602b45a0174540161b101075a02d74e02974801c0aa0020ad0140b100c05c00b3560d61b300598704e4ba0124ae0114a800d0af0017f00009db11400020500104b5eb0573f20b81b00e159604744701e73b02505c00b3560d649b0047f00009db1140002050ad01408a4010ce5f802a5a505d45401674801c05c00b3560d64a800d7f00009db1140002051b10ab01000915b02c15902215701d15502115302854202300200300504043103f3f203e00903462903d5ea0146d01182ad00a15d00800700793300e30000f4d803c49b0047f00009db1140002050b100c00915b02c15902215701d15502115302854202300200300504043103f00903462903d0b00020ab17b5ea04b3f217a6e607405800c05709f44605e5970e11b104d2040180ad02573a0106d01182ad00a15d00800700793300e30000f3560d605b00b98704e4d803c49b0040af0017f00009db11400005c00b1795b60751ae0061ad0765ab1781ab08e1a90791a70715a517746717645b17545517460b1735ff1725f910205800c20604105709f0b00155970e144605e0ad0251b104d73a01030000f3560d61b300505b00b98704e4ba0124ae0114a800d49b0047f00009db11400020405c01801920304f20708b2010df1ff0de1fd0dd1fb0da5f802a0aa0023560d64a800d2090180af0017f00009db1140002040b00ac0150311560454060a84000896fa0fd6f40445ab1715a504a3ff0a71ae0061a903a3f70a93f51701ad1176f310a59b06a6eb0996e90f51ab1161a70e245709b45305c44f04c44b03244902645a01774e05974b07d74709a74303773f03573d01f5ff09d4540167480900ac0020ab02a5f904f20201920708b2010df1ff0de1fd0dd1fb0da0b10493f311320501b6e711205801a1b104d44701e30000f3560d61b300598704e4ae0114ab0464a800d4a70244a303649f01549d0102090180af0017f00009db11400073a05c0100e62aa0132a90692a70a52a50542a30851580091550b715b09315306341202700902060a02f3f702e15704340008a5f802a0aa0020ad01b0b10145eb03e3f31136e711244701e2ad00a15d00800700793300e30000f3560d64ba0124a800d49b0040af0017f00009db11400073a20505901b0cc5ee03373e03244a0996ea0a930000f3560d649f0157f00009db1140003f72050ab05902e0132ab0e62a90692a70a52a50542a308515801b40d06d3ff0783f90d33f503b0090201570434000d860506c5f70605f10d23f70335ef0385ed02e2ad00a00700793300e30000f4b506b4a70244a106f49f01549d0107f00009db1140003f22050b00ad01b0771a80061ab0521a70921ad0305b60585aa0511af04a5a405346602b45a01745401675a02d74e02974801c0aa]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294954112 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294954112) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294954112 12 c_Sw_m5s3_4294954112 (by decide +kernel)

theorem lb_m5s3_4294954112 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294954112 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294954112 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294954112

def f_m5s3_4294967168 (x : Fin 5 → Bool) : Bool := (4294967168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294967168 : List ℕ := [0x162001a2d0463367400618000000600000000650000000000000000610000000002fc0000638000000000000000608000000000017c008c000000000000000077bb9daec7580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c4a4000000000000093800000000002480000000000000000000000000012300000000000000000000000000000000c26e4d3dc000053800009800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0026930960000000003e1a8a0000000000010f1800000000000000000000056000000000000000000001600000001a0000000000005a00000000000000000000170000000000cc0000004385e000000000001900162a41cbf4803d1e0ec740056002170a84c220e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005bad568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124005b200f4000000090470000000000000000cf439a15e00000000000000025c00000000000000000000000000000000025a000000000000000000000000000ae000010c0000448e8ab399c954007a3cde4f1780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a800000000000000049400000000000009000000008e80000000000000008f80000000047800000000000008e000541d0e06c345d0a88c14180981c4a21,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000244000000000f600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc000000000aa0000000ac0000001144600000009333a166400888000000002f401300000000000000192000000000000000000bc004bc00000000000006300000000000000000021176000044000b36e8022e0000001504f001b400002f17c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002580000002512b000000000000024c0000000000000000012200000000000000011a0000000000000000000048400000000000000046c000000000006a000023200000000029001800000000009c008a1dc011500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000072b8dc2000007c000075398000000000cc00000000000000000000418000000000000000000019000000000000720000000410000000000000000000018a0000000000000388000032800000000000000070000ec000000000000000000008245a070280c01fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e004aa519c0000220c863000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052bd9600000000000000000000000000000000000000000000000001418000000000000000000e26f3816cb4592b8000000000000000738000000000000000000000000000000000000000000001d4a0512914ca800000000000004f277396632d1b3145a2400000000000007e3edf4f97c28d44a15027d3c9d4e26d32e835ba41e4300364625c0481400006c0502e2400001b61606908000034804004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000001ae0e00001acd51100000000009c0000000001800003504c0000000000b00001a60600371a4036f801bca600002260000000f2f5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f40000002380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0000000064940000000400000000d849004340000408e27000000000000002e86f37000000000000012e129a80000000000000b91b4d800000000000004b04668000000218000016021330000000086d000f0fe0000000b200000010556aa4c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294967168 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294967168

def c_Sw_m5s3_4294967168 : List ℕ := [0x10780ad07777907673a0753560012070b00b10075eb0399870304d804049b0020af0047f00009db0d100048444703c0d415201215509915905f15706d15b06000904e5800d215d00c9330423000142f70532f90522fb0512fd0502ff04f43003a3030139870300003f31b100503b0af00802000305e00505d6d006a5800d205c0742ad01515d00c3000149330682f70532f90522fb0512fd0502ff04f00706c3030139870300004301b103a02000305e00505d4310d76d006a5800d20090af2ad01515d00c00704105c0749330423000142f70532f90522fb0512fd0502ff04f1b00393030139870300005eb0390171af0731ab0721a90715960a71a70ae5a21101ad0ad59810f0560240590ac4850a645210e44810d6290a505d0a45f610c5ec10b4460a30b007035605c34b05634d05834f05935105a35306f35506e2060092050d520303f20103c1ff03b1fd03a1fb0395d40d91b301605b0239870304d80404a702149d00535905b2090087f00009db0d10005eb1b003910a1ae0171ad1091ab1081a91071a71061b30169870300005d41b00d90142f70532f90522fb0512fd0502ff04f1b01053030139870300009323543002040d80171b10ab1af0731ad0aa1ab0721a90711a70a95d50a85960a70560240591044850a66290a505d0a40b007035605c35105a35306f35506e34f05934d05834b0564460a32060092050d520303f20103c1ff03b1fd03a1fb0397240d61b301605b0239870304d804035905b2090087f00009db0d10005eb4310d71033000142ff1022fd1012fb1002f90ff2f70fe3030139870300007244310d602000304d00505f54301c1580121530d415509915706d15b06000904e4300d30ad0fd3f20fc5800d215d00c00704193300e49b0027f00009db0d10005eb2050d506d00402000304d00704154301b0009323f315700806d09900402000304d00704154301a0009323f31550080990d400402000304d0070415430190009323f31530080d40fb2aa0222a90fa2a70f92a50f82a30f72ad01500093215b00806006069205f2aa0222ad0152a90a22a70a12a50a02a309f54301c0009323f315900800505f06d2a80222ab06069205f2ad0152a709e2a509d2a309c54301b0009323f315700800506d0992a60222ab0602a906d69205f2ad0152a509b2a309a54301a0009323f31550080050990f62a40222ab0602a906d2a709969205f2ad0152a30985430190009323f31530080050d40f50b00060ab0f400802000305e00505d6d006a5800d22ad01515d00c93300e62909700706c4d80400af0047f00009db0d10004302050ac0d30f315a0121590f21570f11550f01530ef00058015c0d20ee2aa0222a90ed2a70ec2a50eb2a30ea0006d02ac06a00920303f20103c1ff03b1fd03a1fb0395ea0070b00d220706a20500e93203049b0022090087f00009db0d10009870300092030342010271ff0331fd0321fb0315f801f5f30115ef0105ed00f0ac0060ab06b7490e935205c3550e83510d534f0d434d0d334b0d23570e720500e20706a9320304a800d4a300b49f00a49d00535905b2090080af0047f00009db0d10009870b00d20092010271ff0331fd0321fb0315f801f5f30115ef0105ed00f0ac0060b10075eb0d52030e60ab06b7490e520500e93203020705a4a800d4a300b49f00a49d00549b0022090080af0047f00009db0d10009873510d500e20400920706a93203020103c1ff03b1fd03a1fb0392090089db0d10009875eb2020d500920303f20103c1ff03b1fd03a1fb0395ea0070b00060ab01874b0e40ad0967420e320500e9320302070594aa0034a300b49b0022090080af0047f00009db0d100098734f0d400920303f20103c1ff03b1fd03a1fb0395ea0070b00060ab01874b0e20ad09573e0e120500e9320302070584aa00349f00a49b0022090080af0047f00009db0d100098734d0d300920303f20103c1ff03b1fd03a1fb0395ea0070b00060ab01874b0e00ad05773c0df20500e9320302070564aa00349d00549b0022090080af0047f00009db0d100098734b0d20de7ee0dd4460dc7ed0db05a0da7f100249a0d93f40690060689320309860d80ae0d77f30d67eb0d57e90d47e70d37e50d27e30d10009db0d1,
0x100d4a70214a50264a300b4a102549f00a49d0057f00009db0d10001a70ad05703101215b02915901c15701b15501a15301954202800801515d00c4000873ff02f93300e3f502e3f702d3f902c3fb02b3fd02a3f30383000142040205f70375f50365f30115f10355ef0105ed00f2ff0632fd0625eb0393030139870304a70214a50264a300b4a102549f00a49d0057f00009db0d10007256f52fa2f82f60ad0220171af0471ad0465a404545401e74801f5f904d1ff0331fd0321fb0311ab0411a903f1a703c0560240590205f30115ef0105ed00f35600120704f05d03b1b103a1b301605b0239870304a800d4a300b49f00a49d0057f00009db0d10002040ad0200171af0471ad0465a40556f508740101500904e4300504470753fb0c96ef0c844f0c77430963f70c66eb0c544b0c473f09573b0775800d215d00c3ff0c33fd0c23f90c13f50c093304230005145401e1ab0861a90672fb0bf2f90be74801f2f70bd1a70855a30846f30666f10bc6ed0bb5f904d6e90835990ba4530654510821ff03344d0811fd0324490641fb0317470807450b95f30117410b85ef01073d0575ed00f35600120704f1b103a1b30169870304a800d4a70214a50264a300b4a102549f00a49d00549b0027f00009db0d10002040ad05902012b6a10b70040202aa02200312a2a90a22a70a12a50a02a309f5511292ad0150070691580520009324013fe3fc3fa3f83f63f400801509e2a60222a509d2a309c1560121530531550562a91282ab0b76a012700202000505215b0602ad01515d00c0070690009324013fe3fc3fa3f83f63f415800805212669f1252a60222a509b2a309a54e1242ad0150009323fe2aa2a81550080030561232a60222a512269d1216991202a309854c11f54811e2ad0150009323fc3f82aa2a815300800305311d15401215711c15311b54711a54b1195451180003fa3f63f415c15a1580050520142ff0632fd0626f40555a50471ae0171ad0511b103a3030131b30169870300004553002fa2f82f61aa1a81a60590510142ff0632fd0626f40555a50463030139870300004553002fa2f82f61ad05905101215b02915901c15701b15501a1530195420283f31176e711600802000305e05802405706172511500505d6d006a3000d85800d22ad01515d00c93306835511400706c77811348404035600120704f05d03b05b02398703000044643020405005c34b05634d05834f05935105a35306f35506e3570700b10075eb03949b00235905b7f00009db0d100020704f0171af0471ad0465a404545401e74801f5f904d1ab0411a703c1a903f2050976281121ff0331fd0321fb0315f30115ef0105ed00f0ac0060ab0784310d67790767250a80560240590ac35600105d03b5d40d91b103a0b10075eb0391b301605b0239870304d80404a800d4a300b49f00a49d00549b0020af0047f00009db0d10004842060400092030342010272090089db0d10005f92062041fe1fc1fa04d07e20000920307d60a07c5fa07b75b04446707a74b01d1ff0331fd0321fb0314570543560015f30115ef0105ed00f5b70b65a70b59870304ba0434aa0034a300b49f00a49d0052090087f00009db0d10002062041ab0ad05704100920107e20307d60a07c5fa07b75b04474b01d1ff0331fd0321fb03146707a4570543560015f30115ef0105ed00f5b70b45a707f9870304ba0434aa0034a300b49f00a49d0052090087f00009db0d10002062041a90ad05703f00920107e20307d60a07c5fa07b75b04474b01d1ff0331fd0321fb03146707a4570543560015f30115ef0105ed00f5b70b35a70799870304ba0434aa0034a300b49f00a49d0052090087f00009db0d10002062041a70ad05703c0060ab0780ad07777907673a0753560012070b04850b14460b259703b5d40d91b103a0b10075eb0399870304d804049b0020af0047f00009db0d100005d03b0731ae0171ad0aa1ab0721a90711a70a91b103a1b301698703000059703b01215901c15701b15501a15301954204d00202000503b3f21115960b244703c0070414850b105c0745d40ab15b06000904e5800d215d00c9330423000142f70532f90522fb0512fd0502ff04f43003a3030139870300001b103a0060ab,
0x15f602f3fe01500904e40003d4300d32040095800d21ff04c1fd04b1fb04a20303420102715d00c5fa0495f80489330423f50103f700a3fb00b3f90113fd0120aa00635600120704f0b10075eb0399870304aa0034a800d4a702149b0022090080af0047f00009db0d10003010ac0590080827451364500bc5f402a6f00c22040091ff04c1fd04b1fb04a2030342010275fa0495f804835600120704f9870304aa0034a800d4a50262090087f00009db0d10003fd3010ab05901208144c0bb7411356ec0c15f002c2040091ff04c1fd04b1fb04a2030342010275fa0495f804835600120704f9870304aa0034a800d4a10252090087f00009db0d10003f93010ab0590110c774313444e0c85f202b6ee0c92040091ff04c1fd04b1fb04a2030342010275fa0495f804835600120704f9870304aa0034a800d4a300b2090087f00009db0d10003fb3010ab05900b0c444a0c573f1336ea0c65ee02d2040091ff04c1fd04b1fb04a2030342010275fa0495f804835600120704f9870304aa0034a800d49f00a2090087f00009db0d10003f73010ab05900a08344906473d1326e80c05ec02e2040091ff04c1fd04b1fb04a2030342010275fa0495f804835600120704f9870304aa0034a800d49d0052090087f00009db0d10003f53010ab05901001215b02915901c15701b15501a1530195420283f303800801540008715d00c9330423000512f70bd3fd02a3fb02b3f902c3f702d3f502e3ff02f2040206f40555a501f1ab0861a90672fb08b2f90cc5a30846f30664530657470805f70375f50365f30115f10355ef0105ed00f6e908344906473d05745401e74800e35600120704f5eb0399870304a70214a50264a300b4a102549f00a49d0057f00009db0d10001a60ad05900f0471ae0171ad0461b103a1b30169870300005a51aa1a81a601f01215b02915901c15701b15501a15301954202800801515d00c93300e40003d5f801f3ff02f3f502e3f702d3f902c3fb02b3fd02a3f30382040205f70375f50365f30115f10355ef0105ed00f0ac0060ab06b0b10075eb0394a800d4a70214a50264a300b4a102549f00a49d00549b0020af0047f00009db0d100074800e01215b02915901c15701b15501a15301954202800801540003d5f801f74901e4550455a50471ae0171ab0221a90321a70311ad03315d00c3ff02f93300e3f502e3f702d3f902c3fb02b3fd02a3f30382040205f70375f50365f30115f10355ef0105ed00f35600120704f1b103a5eb0391b30169870304a800d4a70214a50264a300b4a102549f00a49d0057f00009db0d10000ad05702201215b02915901c15701b15501a15301954202800801540003d5f801f15d00c74901e3ff02f93300e3f502e3f702d3f902c3fb02b3fd02a3f30384550452040205f70375f50365f30115f10355ef0105ed00f5a504635600120704f5eb0399870304a800d4a70214a50264a300b4a102549f00a49d0057f00009db0d10001ad0ad05703301215b02915901c15701b15501a15301954202800801540003d5f801f74901e4550896f502272406115d00c3ff02f93300e3f502e3f702d3f902c3fb02b3fd02a3f30382040205f70375f50365f30115f10355ef0105ed00f2fb0cb2f90ca2f708c48404035600120704f05d03b5eb0399870304a800d4a70214a50264a300b4a102549f00a49d0057f00009db0d10001ab0ad05702201215b02915901c15701b15501a15301954202800801540003d5f801f74901e4550896f50222fb08b6f31312f913015d00c3ff02f93300e3f502e3f702d3f902c3fb02b3fd02a3f30384530657240612040207470805f70375f50365f30115f10355ef0105ed00f2f708a5a206748404035600120704f05d03b5eb0399870304a800d4a70214a50264a300b4a102549f00a49d0057f00009db0d10001a90ad05703201215b02915901c15701b15501a15301954202800801540003d5f801f74901e4550896f50222fb0bf2f90be6f112f6ed12e4510827450b944d0817410b85a012d59c12c15d00c3ff02f93300e3f502e3f702d3f902c3fb02b3fd02a3f30387240612040205f70375f50365f30115f10355ef0105ed00f2f708848404035600120704f05d03b5eb0399870304a8,
0x10142fb0942f90936f603e2ff0d02fd0cf45601d6f209274a0184520093010080aa0060ad05773c0644480ba05802405700c2f70885a70795a30ae5980851a600a35600120704f05d03b0b10075eb03930301305b0239870304aa00349d00549b0020af0047f00009db0d100000000a1a900b0001a600a0142fd08f2ff08e7060906f603e46604445601d75a08d74a0183010080aa0060ad00f05802405700c2fb0cb2f90ca2f708c5b70b65a70b51aa00a35600120704f05d03b0b10075eb03930301305b0239870304ba0434aa00349b0020af0047f00009db0d10001a81a600a05445601d74a0180aa0060ad02235600120704f0b10075eb0399870304aa00349b0020af0047f00009db0d10005a605700c01874b01d0aa0064570540ad02205602405900b5a707f35600120704f05d03b0b10075eb03905b0239870304aa00349b0020af0047f00009db0d10001a91a600b08a2f60142fd08f7060905b70b42ff08e2fb0942f90936f603e46604445601d75a08d74a0180aa0065a707f3010080ad00f35600120704f0b10075eb0393030139870304ba0434aa00349b0020af0047f00009db0d10001a91a605900b0142fb0942f90936f603e5a70911ae0172ff0632fd0621ad00b6f405545601d74a0183010080aa0060ad00f0580240570455a501f2f700a45401e74800e35600120704f05d03b1b103a0b10075eb0393030131b301605b0239870304aa00349b0020af0047f00009db0d10001aa1a81a600a13b2fa0142f913a2ff0d02fd0cf6f20925a30ce4520090ad00f1a70855990ad3030139870300003002f61ad05900b0cd6f603e5a70911ae0171ad0ce5a20926f313945601d74a0184520090aa0060ad00f0580240570455a501f45401e74800e35600120704f05d03b1b103a0b10075eb0391b301605b0239870304aa00349b0020af0047f00009db0d10002f71aa1a81a600a1381ac0171af0915a603e1ab08c1a908a1a70886f70cd2f600945601d74a0180aa00635600120704f05d03b1b103a0b10075eb0391b30169870304aa00349b0020af0047f00009db0d10004520ac0590090b35b609070708f2fc0142ff08e6f603e5a70791a60512fb08b2f90cc1ab0861a90676f30665a308446604445601d75a08d74a0183010080aa00645401e74800e35600120704f0b10075eb0393030139870304ba0434aa00349b0020af0047f00009db0d10004522f60ac0590090657471374520666f20c3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294967168 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294967168) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294967168 12 c_Sw_m5s3_4294967168 (by decide +kernel)

theorem lb_m5s3_4294967168 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294967168 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294967168 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294967168

def f_m5s3_4294966784 (x : Fin 5 → Bool) : Bool := (4294966784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294966784 : List ℕ := [0x10000000000000000000000000000000000000057800c55d8000000000000000000000000dc2580000001640000ac39400000000102007733ae973b95c6e00096cb2572a94800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003088f00000000000000000000000000000000000000000000000000000000328000000000000000000a4e13b0036000398036400000031c6000000000000000000000000000000000000000000000000003017f000000000000000000000031b86000000000c6614000000001d2e8d76b758009f8011b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c0119000000000000000000a38000000000000000000000000000000000d280000fa000000000000035000002452800000000000000000000000000000000034e00001749200000022c00a00027c551700231170000000003f00000b3000000000000000000000000000000000000000000000000000000000000000000000000000000141750000000590000000000000000000000000000000000320000000002c40000005310c000000000005800000c34d0804a24118884200ad002773a9cce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033e0000000000000000000000000000000000000000000000000000000000000000000002f327000000000a40000000000000000000000000000000000000000000cf0033a00000036e00bd58c00000000000000000000000000068db29b697a0044000d2004220d0e00000000037000000000000000000000000000000000000000000000000000000000000000000000000928000000000000000000000000000000000001c4000000000000000002460078d6645215e2e97000bedf2f6d7458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030400000000000000000000000000000000000000000000000000000000000000000000000000000000000a800000f84fee99200000000000a780000000000000000000000fc0000000005027114000000000000000001986ebc91200d8801425666003325b6e002cc00000000000000000000000000000000000000a700000005f002ca00000000000a680000004f0f6c89300000fa002700181af4eb599eaf1486c120c0a8100c12,
0x100000000000000000000000000000000000000000000000000000000000000000000019c00000000000000000000000000000000000000000000000000000000000000000002ee0000000000000002514900000000000000000000000000000000000000000000000003360000002f000006e4000000256c400000000000000000000bb0000079de668003b1d24800002b8026e00220f0000000000a84d2f8000000000000000000000000000000000000000000000000000000000000000000000000024126003100000000000000000000000000000000411c80000000000000002de480000000000d85189de00000008aeb0000000004634c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2000000000000023b020000000c600000000000a90000000000000000000000000000000000000000000003ef28000032c00e000001a000000000000000000000ca8000090c380376a46a65b27ab51002aa00991a001970063cc25c00001a40000000000000000000000000000000000000000000000000002a6000000000000000000bf005face00000000000aa00000000000000e30013c000068803247f710025c00000000017003b0000000000f60000570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b00000011200000000000528000000000000000000000000000000000000000000000000000000000000000003e00000000000000000000000000000000000000000002a0058400000000218000004000008a802210e0000030000000001110000000000000000000000000000000000000000000000000000000000000000000000000000066006f8000000878000000000000000000000000000003e0000000000000434000018d5aae00000000000540003d6b769e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000189000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c557ec000c58000000000000000000000000000000000000000000000000000000000000731ddce000000000000000000000000000007212932003d00236000019c80002d47400001fb340027004723400000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b55b0000000000000000000000000000000000000000000000000000000000000002d36d000000000000000000000000000000000000000000000000000000000000168b78000000000000000000000000000000000000000000000000000000000000b7000000000000000000000000000000000000000000000000000000000000028b61e00000000000000000000000260b097381bc000098cc25e859a51000000000000000000060c29aab156aa548000000000000000000000000000000000000000000000000000000000000001198d4263b20ea000047cdc6d004780000deae56cd95a800000000000000060bd76bb4d9a99eca57bb78cc657a3cf6d1356c506baad4c1482ae0400c0000820a01605000020e1c0b0740048538040050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000000000000002c0000000000000001450000000000000000000000146000000000001c0000000000000000000000000000500000000000103050000102000001e0000404000000000000000000000000000000000000220000400000000000000e00001fe1300421fc0285802127400000000000002bb91000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034800000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000001a88600000028c000000000000000000000000000000068c0000000000000003e744000017800000026e8600000000000000000000d080000320000000805a4f400001680000001b0bc000000000344c7e800000000000000000000000000000000000000000000000000000000000000000013c000004c6c0000000000000000000000000000000000000c9080000000029600000acd7330000000078300072d5ba800015b0000000009b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294966784 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294966784

def c_Sw_m5s3_4294966784 : List ℕ := [0x13002040ad14260309040b0ca6ab0c92a401a2ab0512a70756a608f40605c5fe0b32a908e6b208d41204660a0420aa0030b107362808c0ad06a43008b5ec0850040113f41032ad01b00701c00908458008a5630c855b0895570889330344d804f4ba02b4b20374ae01349d0120af0027f00009db0fd0002a22051530020ab0c72f80282fb0c62fd1412ff0c53030279870400003002f61b10aa0283010452f70742f90c72fb0c62ff0c52fd0c41b00b76ee0c35960440560050590a944e14045913f48513e05d0504460c220600820513d5fd13c5f213b2030242010231ff0221fd0211fb0206290735ea0060b010573c0303560a830302705b0049870404d804f4ac0094a301049b0012090077f00009db0fd0004494053f50a913a1ae00b1ad1391ab1381a91371b10871a70865a91365d51351b300a9870400004844584050590a90ae3531343510ab34f0aa34d0a934b0a83550c12061339870403590ad9db0fd0003560a81325ec08520400820302d5fc02e0aa00320702f2010b11ff0b01fd0af1fb0ac0ad02a4ac00949d0122090070af0027f00009db0fd00073d3f53570b01050160080c05430bf15a0141591061571051551041531030031316a50722aa01a2ad01b15d01500707e0009324054023fa3f63f43f22a82a62a42a210413000801100505b55205a0004022a815900600210612f0080110050be54a0bd0003fa2a615700600210512e00801100504e54603c0003f62a415500600210412d00401100908454404d0003f42a215300600210312c2aa01a2a912b2a712a2a51292a31280006d02ac1021275b712605600505904c5a603605b0049870400004674561ad05c10112559e12405800505703b5a908305b00498704000045944e1ab05c10000505703b0590715a908259a07005b00498704000045944a1a905c0bb1235981220580050570395ab0bc05b00498704000045b4481a705c0b91211ae00b1ad1201ab0bb1a90b91a70b71b300a9870400005971b00b70bb1aa00b59600c1a906f1a706e05c00505911f1af11e1ad11d0570436f90596ee0ba1b300a05b00498704000045944e4462fb2f82f61b00ff00b1a90b91ad05759600c1a706e05c0050570436f911c2fd0266f711b0590811af06d1ab0b86ea0581b300a05b00498704000045944a4462f92f61b00fe00b1a70b71ad05759600c05c00505703a6fb11a2fd0266f71190590b61af06c1ab0b51a90b46e80801b300a05b00498704000045b4484462f71b00b211860a0420aa0030ad04b5fa0b24ba02b4ab00e0af0027f00009db0fd0002010b00b11175fc02e0aa0030ad06b5f20b14ac0094a30100af0027f00009db0fd0001ff0b00b01165fc02e0aa0030ad0415ee0b04ac00949f00d0af0027f00009db0fd0001fd0b00af1155fe0b30aa0030ad06a5ec0af4ae01349d0120af0027f00009db0fd0001fb0b00ac00820302d2010b21ff0b11fd0b01fb0af5fc02c5fb04b5f306b5ef0415ed06a0ac0030ab03574d1143520ae3551130b10065eb10235110134f10034d0ff34b0fe3571122070ac2050349320404ac0094ab00e4a301049f00d49d01249b0013590ad2090070af0027f00009db0fd0009870400342040082070ac9320402030242010231ff0221fd0211fb0202090079db0fd0009875eb1020082030242010231ff0221fd0211fb0205ea0060b00030ab06975b1110ad01974a1102050349320402070ab4ba02b4ab00e49b0012090070af0027f00009db0fd0009873511010082030242010231ff0221fd0211fb0205ea0060b00030ab03574d10f0ad02574210e2050349320402070aa4ac0094a301049b0012090070af0027f00009db0fd00098734f1000082030242010231ff0221fd0211fb0205ea0060b00030ab03574d10d0ad01873e10c2050349320402070a94ac00949f00d49b0012090070af0027f00009db0fd00098734d0ff0082030242010231ff0221fd0211fb0205ea0060b00030ab07f74f10b2050340ad02a9320402070a873c0a74ae01349d01249b0012090070af0027f00009db0fd00098734b0fe10a4461097ee1087ed10705a1067f100149a1053f407e0060a69320409861040ae1037f31027eb1017e91007e70ff7e50fe7e30fd0009db0fd,
0x173a3002051a91520890cf40a09000201100504e00901600701c3f70633f309993303460205d5ef0415eb0d44b203749f00d49b0017f00009db0fd00075255a5475422050ad0880aa3010b61ad10105d00c46604a45a02945e03d45701744f03244b01e44903044701d75a07b74e03175205d74b01974302573f01873d02a73b0380ac0030b10060ab0425ff05c5eb01f60309060b0462040ae3fb1665970a74070d34300d24030d13f70d03f307a40b0cf4130620020845630c855b08955708855316554b1645471636d01022ad01b93304715d09258008a54404d5430ce3560a84ba02b4b20374ae0134ab00e4a301049f00d49d01249b0010af0027f00009db0fd0002a21530840c61b107400045f45b45644e44a4484463001ac05c0aa0742f60aa9870400003001b10741625ae1611a800b1af0331ab0525aa0390560050590c52ff0982fb0792f70b26fa0c21a70b91b300a05b00498704000045f45b45644e44a4484463001b01ac05c0c60282fd0262f90586f70536eb08130302798704000045644a3002fe2fa2f60590c500b1af0331ab0521a90705aa07859b07105800505703a1b300a05b0049870400006fa45b44e44a1b01ac1a605c0c200b1ad0361af0331ab0521a90705a704c5aa07859b07105800505703a1a70b945a02945701744b01e44903074e03174b01973f01873d02a5ff05c6fb0491b10453560a81b300a05b0049870404ae0134ab00e49f00d49d0127f00009db0fd0004063012050ad05c0b600b1ad0361af0335a704c5aa07805800505703a6fb0493000ad3551601ab1001a90bb1a70b945800f45a02945701744f03244b01e44903074c02c74e03174b01974302573f01873d02a0ac0030ab02e5ff0485fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b10065eb0ba4470b605d0ae1b10ab5970a73560a81b300a05b0049870404ae0134ac0094ab00e4a301049f00d49d01249b0012090070af0027f00009db0fd0009324314124064023fa3f63f22040ae0c22060082030242010231ff0221fd0211fb0202090079db0fd0005eb4462040ba0616e70cd0580053000ad0570443550775970a773a01d3560a805b0049870400009324473f220405c0b60082030242010231ff0221fd0211fb0202070505ea0060b00030ab03574d00f4590915a80861a600b1af0972ff15f1ab0962fb0ba70715e6ef15d1ad0571a906f2fd0262f90586f70cc6eb0953000ad3550770ad03873a01d44600c5970a73560a81b300a9870404ac00949b0012090070af0027f00009db0fd0009324124023fa3f63f22041b005d0ae0082030242010231ff0221fd0211fb0202070505ea0060b00030ab15c77915b48515a5d41590ad03873a01d44600c05c0453000aa2f70743560a89870404d804f49b0012090070af0027f00009db0fd0005964312041b10ab1581b00b70005973f20a70606a205f40303e2a801a6f705e2a50c92ab0512a70755a60366aa0ca6a608f1ac00b40a0764060491af0336fe0946fa03a5aa0390560051a90bb1ab1001a70b905d00c45e03d45800f45a02945701744f03244b01e44701d75205d74c02c74e03174b01974302573f01873b0380ac0030ab02e5970b70590b66030935ff0485fd02d1b10ae6e81572020083000ad20702f2010b11ff0b01fd0af1fb0ac35515634b0a70b10b373d1554490a94041543f81533fc1524101514141500040113f41032ad01b00701c93304715d0920090842050ab56414f56014e55b0895570885540cb54c14d54814c54404d3560a81b300a05b0049870404b20374ae0134ac0094ab00e4a301049f00d49b0012090070af0027f00009db0fd0002a215300208414b5ec14a2060082030242010231ff0221fd0211fb0205ea00649d01249b0012090077f00009db0fd0004482040b10b30082030242010231ff0221fd0211fb0202070505ea0060b00ae7591494651485b41470ab03574d00f45909105c0455a80873560a89870404ac00949b0012090077f00009db0fd0004154114053fd3f934a3012041b10ae1466081452020080ac00320702f2010b11ff0b01fd0af1fb0ac3560a84b81442090070af0027f00009db0fd0007582040b00aa0ae0aa2f70741b0143987040000932354,
0x12a801a2ab0726a40a141204640405460a0425fc02e0aa0030ad06b0b10065f20e95eb01f20405756309e2ad01b2a50652a30645550a04ba02b4ac0094a301049b0010af0027f00009db0fd0009324313fb3f22a615700505701a2ab0e82a90e70006932ac2a62a42a205804c5a60360580051ac0700570436fb0496f90663000ad3550de1a70b945a02945800f45701744b01e44903074e03174c02c74b01974302573f01873d02a0ac0030ab02e5ff0485fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b100605d00c5eb0ba44705740318e3f70e23f50e140708f6a318d69718c69518b4050a16a70516a50722aa01a2a908e6b208d41207940a0df5570dc5530db54709d1b10ab2ad01b5970a72a50652a306456309e55a09f5550a054507c3560a805b0049870404ae0134ac0094ab00e4a301049f00d49d01249b0012090070af0027f00009db0fd0009324313fb3f22a62041570050570961aa00b1af0971a706e1a906f2fb18a2ff0e62f70802f90581ad0577061896fe0e56e90e46eb0952fd0266f70cc3000ad35507705c0050590610570446e70785970a773a01d3560a81b300a05b00498704000093244741340b4023f63f43f22041b00571882fc0571ac00b1ab0962fb0797141871af0971a706e1a906f2ff0e62f70802f90586fe0e56e90e46eb0956fa0e33000ad05c00535507705906105704473a01d4460894061863f70e26971853f50e16951844020606a60e06a205f2a801a2ab1834201825701816b31802ad01b6e707840a0df2a50652a306455a09f54709d54507c5970b73560a81b300a05b0049870400009324123fb3f22a62041b015700507900b1ad0361af0335a705e5aa0390560050590536f603e1ab1003000ad1a90bb1a70b945a02945800f4570173550de44f03244b01e44903074e03174c02c74b01974302573f01873d02a0ac0030ab02e5ff0485fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b100605d00c5eb0ba3560a81b300a05b0049870404ae0134ac0094ab00e4a301049f00d49d01249b0012090070af0027f00009db0fd0009325964464033fb2041b008917f2aa01a2a917e69a17d3fa0ae2050734300d26d01024070d34030d13f70d02a70dd0090165970a72a50652a30642ad01b4130623f307a58008793304756309e5570dc5530db54709d54309c00015c1571520030730523010b61ad10105d00c45a02946604a45701744b01e44903044701d74e03175a07b74b01973f01873d02a73b0380ac0030b107362808c0ab04260b0465ff05c3560a84d804f4ba02b4ae0134ab00e49f00d49d01249b0010af0027f00009db0fd00059643141240620515715207317c15a01415917b15717a1550d615308a00058015c0871791aa00b1af1781b10871a70865af1775b71761ad0da1a90d95ab1755a909105c0050570440590615970a76e70783f30995eb17445e03d75209a46604a45a02945800f40405473a01d75a06974e07f74c0355fc02e3560a81b300a05b0049870404ba02b4b20374ae0134ac00949b0017f00009db0fd0004472050ab0860cd3000282ff1732fd1722fb1712f91702f716f3030279870400006e73f207816e15601415516d15916c15b16b15d0151b10740009323001a71520710c42fc0282f90d81a800b1ab0526ee0c31af0335aa0390560050590c52ff09844e0892fb0796fa0701a70b905d00c2f70b25970b71b10743030271b300a05b00498704000045b45644a4484463001ac1520520701a800b1af0331ab0525aa07859b07105800505703a1b300a05b0049870400006fa45b44a1b01ac1a605c07002d5fc02c2020080ac00320702f2010b11ff0b01fd0af1fb0ac0b10b320508974d00f4590bb1a800b1af0331ab0525aa0390560050590c52ff0982fb0796fa0c273b16a0ab09a75303d45f0aa2f70b21b10741a70b93560a81b300a05b0049870404b20374ac0092090070af0027f00009db0fd00045b45644e44a4484463001ac15205c08901100508b00307a43108c3f201f0090d76290735ea0060b00030ad0885800d655b09b54603c5430d515401415b16915916815716715d01500701c1b10740ab09a9330344d804f4b203749b0010af0027f00009db0fd000752,
0x10b11ff0b01fd0af1fb0ac5970a73f30473560a84b20374ae0134ac0094ab00e4a301049f00d49d01249b0012090077f00009db0fd0002040b002d0453000749870400001b105c03601415b05815503c15905a2a905f54704e55305b6a306000401100304f40a0766fe1b84060493f71b75af1b66fa07040406640303e3000282ff03f6f80565a90681ae00b1ad0365a704c6eb08105800505703a2fb0ff2fd0266f70332f90fe1a70b92f70b21ab1001a90bb05d00c1530655970a70090163f304754304d15705715d01500701c9330343030271b300a05b00498704000045f45b45945644e44a4484461b003301415505215b05815905a2a905f55305b6a306000401100304f4060496fa03a40a0766fe09440303e4040663000282ff03f2fd0266f80431530650090163f304754304d15705715d01500701c9330343030279870400006f645f45b4592fa2f82f605703a0331ae00b1ad0365a705e5aa0390560050590531b300a05b0049870400006f745b4561b01aa1a81a605c0330842a31b50090163f304754304d9330340001530650c02aa01a2a71b42a51b32a31b20090163f304754304d2ad01b9330340002a815b0580722aa01a2a71b16a40a12a50f32a30f25550550090163f304754304d2ad01b9330340004052a815500505201a2a90a52a50a415801415b1b01530842a31af1550552ab0512a70755540676a60a30090163f304754304d1570572ad01b15d01593303400040b40740500304f07a0020110050eb00904f54304d69304700701c9330340003f30470bf15a0141591ae1550d51530ce15705715d01593303400054304d0e82aa01a2a90e72a71ad2a51ac2a31ab2ad01b9330340006930470282fd0262ff03f6f705e6f804305600505904c5a60361ac0522fb0ff2f90fe2f70b245a02945800f05d00c74e03174c02c45701744f03244b01e44701d5ff0485fd02d74b01974302573f01873b0382020080ac06420702f2010b11ff0b01fd0af1fb0ac0b10b315304d4490a95970b75450924041aa3f407e2050343011a91b11a815c0470060a63560a830302705b0049870404ae0134ac0094ab00e4a301049f00d49b0012090077f00009db0fd0009330340655970b71b10453000ad45f1a745b1a646f1a54611a43550c16131a36051a26031a15ff1a005d0502060084460ba2030242010231ff0221fd0211fb0205ea0060b00640ad05820504f4310ea58008715d0159870404c219f4b40a24b20374ae01349b0012090077f00009db0fd0009323f300904f19e1ae00b1ab19d1a719c1ad0da1a90d95bf19b1b10f05b119a5ab1990580050570441b300a05b00498704000059646e46045e45a4473f305c06502d5fc02e2020080aa00320702f2010b11ff0b01fd0af1fb0ac3560a84ac0092090070af0027f00009db0fd0002040b00ac06419815a0141530cb1591975521965551951550f155719440303e6f705e5a60361ac00b4040664060491af0336f80436fa03a5aa0390560050590ee1a70b91a90bb1ab10005d00c1b10f05970586e60ed3000ad3550ec45a02945800f74e03174c02c5ff0485fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b10b345701744f03244b01e44903044701d15705793304774b01974302573f01873d02a73b0383560a81b300a05b0049870404ae0134ac0094ab00e4a301049f00d49d01249b0012090077f00009db0fd0003f320415c0ad0090580ef05c0453000741b00b79870400006e75974460090580b71b10ef59600c05c0050570946ff07640b1930590ee6e60ed3000ad45e03d3550ec44701d75205d73b0380ac0030ab02e6030935fd02d20200820702f2010b11ff0b01fd0af1fb0ac0b10b34490a94041923f419120504f3f201600801100508b43105700307355a09f5550a015304d54507c54309c00701c5800879330473560a805b0049870404b20374ac00949b0012090070af0027f00009db0fd00015c1570571900aa0030ad0d40b10d762918f5ea0994d804f49b0010af0027f00009db0fd0004303f320500904f0573f30eb6930583fa0be2a70dd2a50652a306454a0bd0040110030730090ea2ad01b00701c15304d58008793304754507c54309c00043115c15705708e6b208d,
0x11b103605d00c4470080b10065eb01f2040075970a73f30473560a81b300a05b0049870404ba02b4ae0134ab00e49b0010af0027f00009db0fd0006f700d03345a1bb05800505704345e03d44f03244b01e4490306fa0e36f906675208845701774b01974302573f01873d02a30001a0ac0030ab0f860b0466050f94061ba40506741306240d0fa5631b955d0fb55b09b5560f155505554603c00201115401400506015b0f41590a56a60e06a205f2a800945800f74c01d1b103605d00c4470080b10065eb01f2040071530655970a70090163f304754304d15705715d01500701c9330343560a805b0049870404b40a24ab00e4a301049f00d49d01249b0010af0027f00009db0fd0004020090282ff03f2fb0592fd0266f80566f705305800505703b2f906d2f706c5a90681ae00b1ab1001a90bb1ad10146604a75a07b45701744f03244b01e74b01974302573f0180ac0030ab0421a707145800f74c01d1b103605d00c4470080b10065eb01f2040071530655970a73f30479330343560a83030271b300a05b0049870404ba02b4ab00e4a301049f00d49b0010af0027f00009db0fd00060a30001a01a0020110050090090163f304754304d00701c9330340004022a80090f715801415b0581550fb56206255c0fa41204640c0f960a0426040f80aa0030ad01a0b10065eb01f2040071530653f304715705715d0159330344ba02b4b40a249b0010af0027f00009db0fd0002a800301a0282ff03f2fb0592fd0266f80566f705305800505703b2f906d2f706c5a90681ae00b1a70713010b64070a36a70512aa01a2a70f52a50a42a30f61ad10146604a75a07b60b0464130625630f71580141550201ab1001a90bb45701744f03244b01e15b05874b01974302573f01845800f74c01d1b103605d00c4470082040071530655970a73f30471570572ad01b15d0159330343560a83030271b300a05b0049870404ba02b4ab00e4a301049f00d7f00009db0fd0002a80ad00301a0752a601a2ab0516a60a340605c5fe0312a50f32a30f274f02945b03345e03d45701744f03244b01e44903075208874b01974302573f01873d02a55b09b54603c45800f74c01d1b103605d00c4470082040075970a70090163f304754304d2ad01b9330343560a84ae0134ab00e4a301049f00d49d0127f00009db0fd0002a81550ad0030200410ac0030ab02e5ee0635fd0543f604e40505254603c15401415905a55305b15b0580b10065eb01f2040071530653f304715705715d0159330344ac00949f00d49b0010af0027f00009db0fd0004022a800500901415503c15905a54704e55305b00401100302015b0582a901d40307d3f70635fb04b5ef0410ac0030ab0350b10065eb01f2040071530650090163f304754304d15705715d01500701c9330344ac0094ab00e49f00d49b0010af0027f00009db0fd00074c01d1043fb0e93f50852a50a42a30f61580141550555540674040545fc02c5f306b5ed06a2a702040307d3f70635fb04b5ef04115b0580ac0032a901d0ab0350b10065eb01f2040071530653f304715705715d0159330344ac0094ab00e4a301049f00d49d01249b0010af0027f00009db0fd00074c0030200110030670050525550554040541540145fc02c15b0580ac0032a901d0ab0351590f50b10065eb01f2040071530650090163f304754304d15705715d01500701c9330344ac00949b0010af0027f00009db0fd00074c2a702001100306700504e4040543f70635fc02c5ef04155505554603c0ac0031540140ab03515b0f41590a50b10065eb01f2040071530650090163f304754304d15705715d01500701c9330344ac00949f00d49b0010af0027f00009db0fd00074c2a901d0380ac0030ab08673a01d0b10065eb01f2040073f30473560a849b0010af0027f00009db0fd00044700805005c0050590610570442060084460ba2030242010231ff0221fd0211fb0205ea0060b002d6e70785970a73f304705b00498704049b0012090077f00009db0fd00020400705d60309375303d45f03345a02974e0315ff04845800f74c02c5fd02d1b103605d00c45701744f03244b01e44903044701d74b01974302573f01873d02a73b0380ac06420200820702f201,
0x10566f903f0580052fe02805703b2fb1bc2f90b82f70b55a90831aa00b1a90111af0101a707130103e2fd0266f700d1ad10145701746604a74b0fc75a0690aa0030ad04b5fa07d40200945800f74c01d1b103605d00c4470080b10065eb01f2040071530655970a73f30479330343560a83030271b300a05b0049870404ba02b4ab00e49b0010af0027f00009db0fd0000000592fa0282f90d82f70b42ff03f6f805605800505703b5a908230103e2fd0266f700d40200945800f74c01d05d00c4470085970a73f30473560a830302705b0049870400001a901106d2f80282f706c2ff03f2fb0596f805605800505703b5a906830103e2fd0266f700d40200945800f74c01d05d00c4470085970a73f30473560a830302705b0049870400001af0100bc5aa0391a600b1af0681ab0831a90825a803b0560050590531ad10145701746604a45a02974b0fc75a06974e07f0aa0030ad04b5fa07d40200945800f74c01d]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294966784 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294966784) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294966784 12 c_Sw_m5s3_4294966784 (by decide +kernel)

theorem lb_m5s3_4294966784 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294966784 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294966784 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294966784

def f_m5s3_4294967024 (x : Fin 5 → Bool) : Bool := (4294967024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294967024 : List ℕ := [0x100000000000000000000000000000000000052bb160810036c000048000000000574000047000000000570000098d2800000000280003e3b6ca00afd6800008dc6a33188b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013a000000000000000000000000000000000000000000000000000000000000000000000000000019000000000000968017f200000000880000000009f000000000000000000000000000000000000001d377925d800000000000000000000000047c0000000000000000029f4ea6d32960000001a60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002aa000029000003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a800000bae8002f0000000000000034558006400000000000450000020000000000000000080000000000000000000000000000000000000a980000ce000000000000000000000a83a5700435880000000a2000000000000000000003a00000000024c00000000058000000000004900000c21fa7c863821104980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001051572d84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001186c2a949740000000f20026c48000000000009500000000000000000000000000000000000000000000067800000036801060000001667589a189200000000000000019800000000000001980000000028d45a250cc800bcb06231087c38c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c00000000000000000000000000000000000000000000000000000000000000000000000000000003ec8cec000000000e78e800009d000000000004f40000000000000000000000000000000000018aa23d285400000000013b000000000004a00000000000000930008c69341f8d6b937884140d0780c0e17,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016400002aad158003a22c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038800004a0055c005c4a00000002f800000039958000000000c09600000000000000000000001c400000000000000000000000f4000000002b2000000000000029ee7140014c560000000008da3d6c00000000000003919c0000000000000a14c8ca006480000277d1c0f60000002ac000000000d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009100000c7000000000284780000bc00000004d5900000000010e9e000000000000027e00000000000000000000000000000000000000000000000000026e00003aa4b2b00000b0000000000009e000000000000000090ca40000000000000000024e000000000157ddc80000000014c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000820000000000d800008600206000000096000000001080000000000038c0000000000000000000000000000000000000000000f000000000000000000000130000217070040a0000350000000000000000000007c0000000000000404000027d2400009b4d669337f800380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc8bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ba9891200428000000a098562007000000004780000eb00000000000002c76f000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169002b80000000000000000000000000000000000000000000000000000000000005aac4af0000000000000000000000000000000000000000000000000000000000000e15600000000000000000000000000000000000000000000000000000000000005680000000000000000000000000000000000000000000000000000000000006ab4ae200000000000000000000000000000001680000964a9809b97000000000000000000000312f982dd6cb55a0000000000000000004180000004140000000000000000000000000000000000bdacd76c365b567002a5bd6db82a1bb6c6fb71cd5eb5db80000000000000271208a995e96538985e3197cbb004712f0948c283423003d880b80480800007a9b8180600001f01e0702000007c80400d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000000000000a00000007a000240000000007f0000000000000000000000000001a800000000001e60500001e4f1000005a0000000001900001e01100001de047e3f5fcd100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a400001dc00000016d9600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a880000250000000395180000001480000000011c000000000741b00000000000001c8000000000ca0000000000000000000054000000000000001db3400000007c00000005866000000000842ed200000000000000189100000000000000000dc50c30000000267b8004854770000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294967024 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294967024

def c_Sw_m5s3_4294967024 : List ℕ := [0x102c7f00009db0ee0006e84494463f23012a22051520ab0bf13e6a113d55113c2aa0202a90580040160090142ad01d0070072a709b2a50975430680009324013f22a21590020bd13b54813a00401600901454307d0003f83f21550060020b81396b21382a80202a50bd5631372ab0c76a60c62a70c500401600913655707c15600e15b0c40030b62ad01d15d00d0070071590a11550a000093254b4134073fb2a21520b700e15707c15b0c41590a11550a055604f54a0570004073fb15c1520030b605700209a54b09f0003fb3f42a21530060b50020ab0320b10250ad0365f30565eb0374a200449d01049b0030af0017f00009db0ee00073d2010910c35f20320aa0020ad0275ec0910b10255eb04b4a200449d01049b0030af0017f00009db0ee0001fb04b00920502b1ff03120301c2010561fb0c35ed0c25fc0465f20320aa0022070171fd0900b10b435313535113434f13334d1320ad03673c04e4481316e81303f307b6e707a3560b34ac0134a200449d0102090080af0017f00009db0ee0004463f53010590b400920509e2070c12030422010371ff0411fd0401fb04b5ea02549b0032090087f00009db0ee0004463f235235034e34c0b10b40b834f0b53510b635312f35512e34d0b434b0b320612d98703f3590b79db0ee0003560b30921b10c05960260006f94463f22fc2f605d0bf01400804d54304515a00e1570f71590f81550bf15309a0030996a512c2aa0202a70f62ad01d15d00d0070070009324054023fa3f63f43f22a82a42a209912b00801600509d55209c0004022a81590060020f812a00401600912954a0790003fa2a61570060020f71280040160090bf5461270003f62a41550060020bf12600401600909a5441250003f42a215300600209a00e15706715309a1550bf54201400801600512469a12300309915d00d00700715b04415909b6a50be0009324053fa3f22a72a42a20f612255712115400e15309a0080160051200030996a511f69611e15d00d00700715b0981590971570bd0009324074053f62a52a20f511d55411c00809615200e15511b15d00d15b0bc1590bb1570ba0009324074053f42a30f411a2aa0202a91192a71182a51172a31160006d02ac0f31155b71140560060590955a609405b00598703f0004674561ad05c0f211359e1120580060570555a904c05b00598703f00045944e1ab05c0f11115a805505600605906659a06505b00598703f00045944a1a905c0f00060570930590645ab0b959806305b00598703f00045b4481a705c0ef1101ae00c1ad10f1ab10e1a910d1a70621b300b98703f0005971b009210c5f20320aa0020ad0435ee0924a200449f0180af0017f00009db0ee0001fd0b009010b74c0285fd0311fe00920301c20101f1fd0921fb0915f201e5fb01a5ef0435ed0270ac0020ab01574310a3520b83551090b10255eb0f33510f234f0f134d0f034b0ef35710820709020501993203f4ac0134ab0114a200449f01849d01049b0033590b72090080af0017f00009db0ee00098703f01920400920709093203f2030422010371ff0411fd0401fb04b2090089db0ee0009875eb0f30092030422010371ff0411fd0401fb04b5ea0250b00020ad03974a1070ab01574310620501993203f2070b64ab0114a200449b0032090080af0017f00009db0ee0009873510f20091ff0311fd0921fb0915fc0285ef0435ed0270ac0020b10255eb0f12031052011040ab03874f10374d10220501993203f2070b54ae00a4ac01349f01849d01049b0032090080af0017f00009db0ee00098734f0f101920400920709093203f2030422010371ff0411fd0401fb04b2090089db0ee0009875eb34f0f10092030422010371ff0411fd0401fb04b5ea0250b00020ab0157431010ad03073e10020501993203f2070b44a200449f01849b0032090080af0017f00009db0ee00098734d0f00092030422010371ff0411fd0401fb04b5ea0250b00020ab0157430ff0ad03673c0fe20501993203f2070b34a200449d01049b0032090080af0017f00009db0ee00098734b0ef0fd7ed0fc7ef0fb3f20fa4460f90060f805a0f77f100349a0f693203f9860f50ae0f47e70f37f30f27eb0f17e90f07e50ef7e30ee0009db0ee,
0x174d03574301245b05b45907244f02a05600605d05959f0481a609e0590426fb0846f90df2f90401b10372070171fd0900b10251fb04b3560b305b00598703f4ae00a4ac0134ab0114a200449d0102090080af0017f00009db0ee0003002fb2f604204d2aa0200090142a90472a704454304515a00e1591611550b80030b61530b53fa0295f201e74301244f02a1570e059f0851a800c1ab0de1af0a81ad0a72a50f52a30f42ad01d15d00d0070073f502b3f303e40602d4040333f70733f90509330192040092030aa1ff0315fe0245fc02874f00f74d03545b05b45907205600605d02620101f44701b5fb01a5f105c5ef0435ed02773b0235eb0530ac0020ab09e5970920590426fb0846f90df1b10372070171fd0900b10251fb04b3560b31b300b05b00598703f4ae00a4ac0134ab0114a20044a102c49f01849d01049b0032090080af0017f00009db0ee0003002fb2f81a609e00c1a90511ab06c5ab0705a103c05c00605705b45a00f45003b1af0a81ad0a70590426fb08474e03874403a3560b31b300b05b00598703f4ae00a4a40347f00009db0ee0002fb2f81b01a60ab09e1605b60a970715f46602f75a05a0aa0020ad03073e03d44a06659a0651a800c1ab0de05d02644706f6e715e1a70415970921af0a81ad0a76fb0840b10253560b31b300b98703f4ba02149f0180af0017f00009db0ee0002fb1b00590420b95aa04945a00f74e0380aa0020ad03673c04e4480645980630b10253560b34ae00a49d0100af0017f00009db0ee0006fa1a70590410020ab0150ad03074301273e03d44f0a644a07105800605704159c0cb59f0481a600c1a915d1af0dd1ad0dc1ab0db05d0264470406ef0da6ec15c6ea15b5970920b10253560b31b300b05b00598703f4a200449f0180af0017f00009db0ee0002f92f61b004015a44d0697410830ac0020ab01574301244f02a0b10253560b34a20044a102c0af0017f00009db0ee0006ed59e59d0570410511a800c5ab0701a705905c00605906f6e715905705245a00f44e01274e0387420150aa0020ad0235970921af0dd1ad0dc1ab0db6ef0da73a01b0b10253560b31b300b05b00598703f4ae00a4a200449b0030af0017f00009db0ee0004472f92f61b00400d92f606e2f90d82fb0d72fd0d62ff0d530306d98703f0003001b10370422020092010371ff0411fd0402070d420509e05c02e30006e2f70d92f90d82fb0d72fd0d62ff0d51b00c15ea0251fb04b30306d98703f49b0032090087f00009db0ee0000b102500c1ab06c1a70825a11581af0815b71571ad06b1a90515ab15605800605715546715445b1534511524460c160b1515ff1505f514f05d0d42060092030422010371ff0411fd04020509e5ea0255970921fb04b1b300b05b00598703f4ba0214ae00a4a403449b0032090087f00009db0ee0001b00b10c114e2aa0202a914d2a714c2a514b2a314a0006932ac0c200e15b04515906815706715507d15306a5420a50020160050d34310d26d00f33f209e0090d16290d02ad01d15d00d0070075ea0259330194d80cf49b0037f00009db0ee0002050b109e0c15ea0250b00173560b349b0037f00009db0ee0004462070c100e15b04515906815706715507d15306a5420a50020160050d34310d23f209e0090d16290d05ea0250b00020ab0bf6d00f32ad01d15d00d0070070ad0369330224d80cf49d01049b0030af0017f00009db0ee00073d4463012050bf0ce1b00925a103c59602605c0060570c805907a6e607b3f20bf6e91494481481530b52a30f43f502b5ed0c200700740602d40403345003b3fc0cd3fa0299330195fe0a25fc04674403a5f40cc5f20323560b305b00598703f4ae00a4ac0134a40344a200449d0107f00009db0ee00073d4463012050ab0bf04d2aa0200090142a90472a70442a509854304515a00e1550b83f90505f114774006944c14659c0cb1a600c1af1451ad1441ab1431a91425981410580061b102e05d0bf6f81402f713f1570792fd08054b0b71590bd0030b66ee0a44120a340602d40403340007f3fa0292ad01d15d00d00700760a0ca5fe0a25fc0465f80c95f20329330220570c83560b31b300b05b00598703f4ba0214ae00a4ac0134a807e4a20044a1,
0x10a33fa0292040091ff07720301c20101f60a0765f201e5fb01a5ed0270ac0020ab01575b02f7430124670e744f05270708a6ef0802fc0402f70411b10371a706d54a0792070171fd0900b10251fb04b3560b31b300b98703f4ba0214ae00a4ab0114a200449d0102090080af0017f00009db0ee0009323f23001ac1570570880b800305754b0a00003fb3f83f21550060840962a209a00305754b09f00901400700754306a0009323fb3f43f215306e09a2a309600305700901454b09f54306a15200e1590ae1550ac1570ab15b0ad15d00d0070073f502b3fa0293f303e9330192040091ff05d5fe02474f00f45b0ef20301c20101f44904e5f201e5fb01a73d0365ed0275eb0530ac0020ab01574301244f0426ef08005d0592fc0402f70411b103759f0482070171fd0900b10251fb04b3560b34ae00a4ab0114a200449d01049b0032090080af0017f00009db0ee0003001a706d0a605800605705205b00598703f0006ee59e44f05c0420020ab03a0ad02374503b73a01b45103c44602605c16d5a00821a600c1af16c1ad16b1ab0e51a916a5970920b10253560b31b300b98703f4a403449b0030af0017f00009db0ee0002f71b004104f00209a55707515200e15916915b16815707c2a50f51550a82a30f415d00d00700740602d3f70733f502b4040333f303e3f90504030899330192040092030aa1ff0315fe0245fc02874f00f74d03545b04945905e5ab0545a904c1aa00c1a90651ad0f259b06645704a20101f44b03d74b0395fb01a5f105c73f0305ef0435ed0275eb0530ac0020ab0a74661671a70411af1667061656fb0886f90b06ef0af05d02644706f6e71642fe06e2f90402fb0420580845970921b10372070171fd0900b10251fb04b3560b330306d1b300b98703f4ae00a4ac0134ab0114a102c49f01849d01049b0032090080af0017f00009db0ee0003002fc2f604009e00304f55707c0009324074054023f22a42a215707c1630020b85550e60004053f83f21550060a806e2fd08a2ff0882f90402fb0427060a96fa0492f70e55b70e45ab0543010a41aa00c3fa0291ad0741a908520400959e0a646602f45a00f1ff03144e01220301c20105675a05a74e0385fc0467420155f20322070171fd0900b10251fb04b3560b330306d1b300b98703f4ba0214ae00a4ac0134a20042090087f00009db0ee0006f86ee1b01ae1a60ab0590a700c1ad06b1a90511af0811ab06c5ab0705b70b15a103c05c00605705246602f45a00f45003b44e01275a05a74e03874403a7420150aa0020ad0a71a70846fb0886f90b06ef0af2fe06e2f90401b10372fb0420b10253560b330306d1b300b05b00598703f4ba0214ae00a4a40344a20040af0017f00009db0ee0003002fc2f605808404d2aa0200090142a90472a704454304515a00e1590bd1550b815709e0030b61530b540007f5f80e37490e24550e16f51622a50f52a30f42ad01d15d00d0070073f502b3f303e3fa02940602d4040333f70733f90504030899330192040091ff05d20301c5fc0285fe0245f201e74d03574f00f74301245907245b05b44f05205600605d02659709220101f44701b1b10376fb0886f90b06ef0af5fb01a5f105c5ef0435ed02773b0235eb0532070171fd0900b10251fb04b3560b305b00598703f4ae00a4ac0134ab0114a807e4a20044a102c49f01849d01049b0032090087f00009db0ee0003002ff1a60ad0580a70c76a60c62aa0202a70c52a90876a30860040160090142ad01d00700755707c5430670009324074023f22a42a215700209e00e1530b52a30f41590ae15b0ad1550ac1570ab15d00d0070073f502b3fa02940602d4040339330192040091ff03120301c20101f5fe0245fc0285f201e5fb01a5ed0270ac0020ab01574f00f74d03574301245b05b45907244f02a0560061b103705d05959f0482070171fd0900b10251fb04b3560b305b00598703f4ae00a4ac0134ab0114a200449d0102090080af0017f00009db0ee0006fa6f86ee3002f61a705808400e1530b52a30f41590ae15b0ad1550ac1570ab15d00d0070073f502b3fa02940602d4040339330192040091ff03120301c20101f5fe0245fc0285f201e5fb01a5ed0270ac0020ab01574f00f,
0x10545a904c1aa00c1ad0f246602f75a0761af04244e05a60b07745a00f0090141a90f01b102e45704a44d06944b03d44701b74e0243f304005d03774b03974108373f03073b0235ff05d54304515d00d0070079330223000193560b31b300b05b00598703f4ba0214ae00a4ab0114a102c49f01849b0037f00009db0ee0004591ff1a60ad02f04d2aa0202a704415a00e15909c2a908755309d6a308615309a0040162ad01d15d00d0070079330223000190004023f42a42a215615400800204d0202ab04d2a704415a00e15909c2a908755309d6a30860040160030b615306e3fa0eb6ee04215707c2a50f52a30f41550a84060614040603f908f40308e3f708d6fa0496f805e6ed08c3f50b46f705f6eb07105800605702a0090145ab08b5a907859f0b25430452ad01d15d00d00700793302230001905b00598703f00045b45945644f44c44a4463f21af05c04204f55707500201615200e00508615b0471590586a20872a80993fb0a46ef17215707c2a50f52a30f41550a84060614040603f908f40308e3f708d6fa0496f805e6ed08c3f50b46f705f6eb0710580060570555ab08b5a90781ae00c1ab0f11ad0f246602f45a00f75a07674e0240090141a90f01b102e45704a44d06944b03d44701b60b0775ff05d3f304005d03774b03974108373f03073b02354304515d00d0070079330223000193560b31b300b05b00598703f4ba0214ae00a4ab0114a102c49f01849b0037f00009db0ee00045944e1ff1a60ad05a00920301c1ff0775f201e60a07674301275b02f44f02a4670f259f0741ac00c1af0781ab04c1a90f05a805545803505600674c02805907a5fd03145704a20101f44b03d44701b20503e1b102e74b0395fb01a73f03073b0235eb05305d0376e607b3000192070171fd0900b10251fb04b3560b31b300b05b00598703f4ba0214ac0134ab0114a200449f01849b0032090087f00009db0ee0003f31a60ad0400aa2020091ff0312070171fd0900b10251fb04b3560b32090089db0ee0005fd2042000310371b10400001a605d0370160051710030a53f20c059602644701b73b0230ac0020091700ab0405430456930c22ad01d0070079330223000190b10253560b349b0030af0017f00009db0ee0001b105d04004515a00e15906815706715507d15306a15d00d9330223000190005430450cd3fd0ce5f40cc2040095a103c1ff03145003b20301c2010565fc04674403a5f20322070171fd0900b10251fb04b3560b34ac0134a40344a20042090087f00009db0ee0001b10ab05d0400815b70b11ae00c1ab06c1ad06b1a90515ab07046602f75a05a5a103c45a00f45003b74e03874403a0aa0020ad02373a01b4460265970920b10253560b31b300b98703f4ba0214ae00a4a403449b0030af0017f00009db0ee0001b01a605d03700c1af0811ad06b1a90511ab06c5b70b15ab0705a103c46602f45a00f45003b75a05a74e03874403a0aa0020ad02373a01b1a70594460262f70415970921b103705c0190b10253560b31b300b98703f4ba0214ae00a4a403449b0030af0017f00009db0ee0003000190a95b70e470708a46602f75a05a0aa0020ad03974a04a45605f6f60ea1aa00c0580061af0b21ad0741a908505705259e0426ef0802fc0401a706d44e0127420192f70411b10370b10253560b31b300b05b00598703f4ba0214ab0110af0017f00009db0ee00030005c0190982a40202a30bc2ab04d0090142a90472a704454304515a00e15905740007f5f80e315708815508415306e2ad01d15d00d0070079330197490e23f303e3f502b3fa0293f90502040091ff07760a07675b02f4670e74550e11ad16f6f516e05600605905f70708a6f60ea20301c45704a20101f2fc0405f201e74b0395fb01a5f105c5ed0275eb0532f70410ac0021b10370ab0152070171fd0900b10251fb04b3560b305b00598703f4ba0214ab0114a807e4a20044a102c49d01049b0032090080af0017f00009db0ee00074230005c0190570020160050e969b0e82aa0202a709b2a50972a30bb54b0a12a90580090142ad01d0070075430680009324013fb3f21590570e01a800c1af08b1ab0545aa09345a00f74e0245ff02d4070b72a30ba15306e3f502b412,
0x10621a60072070171fd0900b10251fb04b3560b305b00598703f4ae00a4ab0114a200449d01049b0032090087f00009db0ee0002040ad0080535ea03e2040091ff05d5fe02474f00f45b0ef20301c20101f44904e5f201e5fb01a73d0360ac0020ab01574301244f02a05600605d0592f70411b117859f0485970621a60072070171fd0900b10251fb04b3560b305b00598703f4ae00a4ab0114a200449d01049b0032090080af0017f00009db0ee0003f305800b0541aa00c5aa0931af0b21ad0741a90851b102e45a00f74e03859e02a05600605d03744e0127420150aa0020ad0180590073000190b10253560b31b300b05b00598703f4ae00a4a20040af0017f00009db0ee0001a600707a44701b73b0ed5ea03e2040312010566e607b5f20323f20075fc0460aa0020ad0183000190b10253560b34ac0134a200449b0030af0017f00009db0ee0001a60590070e615400e55417715b0446a50be2a60202ab0e82a91762a517569a0e90040161570790030b654b0b715306e1590572a30f44120a340602d3f50b43fa02940007f40403360a0ca5fe0a25f80c944706f5970920090142040312010565fc0465f20320aa0021b102e0ad01805d0376e70ec5430452ad01d15d00d0070079330223000190b102598703f4ba0214ae00a4ac0134a807e4a20040af0017f00009db0ee0003f21a60590070781ae00c1ab04c5a802840502b4060616fa0391ad06b1a90513f90503f70734030893f50b405800605702720402f3f30405ab0305f105c5ef0431b102e44701b05d0375fb01a73b0233000193560b31b300b05b00598703f4ab0114a102c49f01849b0037f00009db0ee0001a60ad01802b1550a80070079330223000190004074054023f83f63f43f202b03545905e74c0286f90605fd0333000193560b34ac0137f00009db0ee0005a84042050ad05902804945a00f74e0245ff02d4071743000193560b34ae00a7f00009db0ee0006fa5aa2050ad0590390941ac00c1a90655a709559b06645704a44b03d74b03973f0301af08b0580060570271b102e3f304020402f05d0371ab0543000193560b31b300b05b00598703f4ab01149f0187f00009db0ee0005ab1a60ad03007555604f15200e15b04715905800204d2a809915707c3fb0422a50f50090142a30f454304515d00d9330223000190004074054023f63f43f215402b02b3f40423fa0525ed0274060551550a840405a4030893f90503f70735fb01a5f105c5ef0430070079330223000194ab0114a102c49f01849d0107f00009db0ee0003f22050ad05702707245803574c0285fd0336f90603000193560b34ac0137f00009db0ee0004042050ad05705a0526ef0eb44e01274201e5f30293000193560b34a20047f00009db0ee0003fa2050ad05705205b45a00f74e0245ff02d6fb0613000193560b34ae00a7f00009db0ee0004062050ad05705504d15707c0030b62a50f500901415306e2a30f454304515d00d9330223000190004074054023fb3f63f43f215404202f1fe00920301c5f201e74301244f02a59f0741ac00c1af0781ab04c5a80551a90f005600605904245803574c0285fd03120101f44b03d1b102e5fb01a73f03005d0373000192070171fd0900b10251fb04b3560b31b300b05b00598703f4ac0134ab0114a200449f0182090087f00009db0ee0002041a60ad02f00e15b0471590582a80993fb0b615307555604f00204d1550a83f908f15707c2a50f52a30f44060614040606fa0496f805e5ab0545a904c1aa00c1af0426ed08c44d06940308e3f708d45a00f74e0245ff1737410836f705f6eb07144e01274201e5f301c2020091ff02f4580351ad09474c0281a90655a70955fd03159b0663f50b40090141b102e45704a20101f44b03d44701b3f304005d03774b0395fb01a73f03073b02354304515d00d0070079330223000192070171fd0900b10251fb04b3560b31b300b98703f4ae00a4ac0134ab0114a20044a102c49f01849b0032090087f00009db0ee0002041a60ad05904200e15b0471590582a80993fb0b615307555604f00204d15707c2a50f52a30f41550a84060614040603f908f40308e3f708d6fa0496f805e6ed08c3f50b46f705f6eb0710580060570555ab,
0x103e3f20ec5eb0ed0aa0026e606f73a01b0ad0364460bf73c04e4480640580042040085980635970621a60073000190b10253560b349d01049b0030af0017f00009db0ee00000000605d02605702744701b73b0233f300b0ac0020ab0042040085970621a60070b10253560b305b00598703f49b0030af0017f00009db0ee00005800403c05c00605702a45003b44e01274403a7420155a008259f0481a60073560b305b00598703f4a40344a20047f00009db0ee0000ab0580040312010915fc04673c04e44806405800605d03c05702a45003b44e01274403a7420150aa0020ad0085a008259f0485980631a60070b10253560b305b00598703f4ac0134a40344a20040af0017f00009db0ee00020400805d1fe0095fe02420301c74f00f20101f5f201e45b0ef5fb01a74301244f02a05600605906405d02644904e44701b73d03673b02359f048598063597]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294967024 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294967024) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294967024 12 c_Sw_m5s3_4294967024 (by decide +kernel)

theorem lb_m5s3_4294967024 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294967024 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294967024 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294967024

def f_2 (x : Fin 5 → Bool) : Bool := (4294954112 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4294954112

def f_3 (x : Fin 5 → Bool) : Bool := (4294967168 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294967168

def f_1 (x : Fin 6 → Bool) : Bool := (18446744073625321472 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294966784 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294966784

def f_6 (x : Fin 5 → Bool) : Bool := (4294967024 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294967024

def f_4 (x : Fin 6 → Bool) : Bool := (18446744073709210624 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨1, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨1, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem req_6 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨1, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem sub_6 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨1, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_6]
  exact lower_6
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨1, by omega⟩ ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938463463369822137862848512 : ℕ).testBit (tableIndex x)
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
    ⟨(fun k : Fin 6 => (14 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [10, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98862__k8

theorem PEqualNP.Outside.V_meta_98862__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463369822137862848512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463369822137862848512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98862__k8.upper, PEqualNP.Outside.V_meta_98862__k8.lower_0⟩
