import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_98828__k8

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

def f_m5s3_4293980160 (x : Fin 5 → Bool) : Bool := (4293980160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4293980160 : List ℕ := [0x10000000006f374000000000000000001b800a70000000000000000000000000000000000000000000000000000000000000000000000005c2df6eb6db2d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004780000000000000000000000000000000000000000000000000cd00000000099800013200000000000000000000000000000001a80000000000000000000000000000000000000000000000000000b600004c000000000000000000000c8000000000004e0000000000002900000000000000000000000000063cc400000000188006000000004480000000000000000000000000000000000000000000000235198c4ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a28540000910000000000000000000000000000000000000000000000000000000000000000000000000022200000b00121000000000000017600938000000000000000000000000000000000000000000000000000000000000690000000000000000000000000000000000000022000004b800000000000008780000b5000000000000021c000007e40000047e3c000000000000000000000000000006300000000000000000000186000000000000000000000f00001260000000000000000000000000000000000001e00000000000000000000062000000000000000000001080000009280000000000114000000001249180000000000000000000000000000000000000000000000001082902474391c0dc6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce0042ac5540000000000000000000000000000000000000000000000000000000000001493e002c15200000000000000000000000000000000000000000000000000000000000019c00000000000000000000000000000000000000001b40000000000000000015000ba00120a7532be28000000000000000000000000000000057c000000000000000002ae0000000013d00000000000000000000000000000000000073578000000000000072801be0000000000042000000000000000000576ac00000000000000000000000000000000000000005cd3c9d1da713600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a435dac000000000000000000000000000000000000000000238590000000000000001345f8000000000000000000000000000000000000000000000000000000000000004b400000046c000094800b480388bc5c00000000000000000000004e400000057000009a800003e0000000000000000000000000006c91c0000000011a002b0000000a380000000000000c946000000000000000000000000000000ee763a9cce4990c048481d03814220b,
0x1000000000000000000000000000000000000000000000000000000000000000002b146a2003289e0000000000000000000000000000000000000000000000000000000000000000000002a4cf000000000000000000000000000718000000002840000005a4000000002260000000bc00002b8011200360860000000000000000000000000000000580000000000000000002b00000000000000000b93f0054400000000000000000000000000000006da4c000000000000000368c60000000000000002a086000000000000000000700000000000000000000000000000000000000000000000000020795c40154000020e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003540000005369400000000000000000000000000000000000000000000000000000000000023a0000000000000330b000000000000002f8000000000000000000000000000000000000000000000000000001a600000000000000000000000000000978000000000000000002d80000000000000000022e00001fc0000001fa9600000000000000000000000000000b1802760000000000000002b73700000000000000503d0000000000000000000000000000000000005e1817a000000000000020894c100000000000001114900000000000000000045800000000000000000000000000000000000000000000000000d79910014c001d166000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190000000007e00000000000000000000000000000000000000000000000000000000000000000000000000000400000000fe00000000000000000000000000000000000000000000000000000000000000000000000000001a000000020600000000000000000000000000000000000165000000000000000000005a80000000000000000000022000020400003e9f00000000000000000000000002c200000000000000000000ac80000000000000000000068000000000fd000000000000000000000000000000009600000000000003e400001f80000000000000007b800ae000000000007d8000000708000000000000000000000000000000000000000000000000000000000000000006600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005180000281bcdc00000000000000000000000000000000000000000000000000000000aab2d4aad00000000000000000000000000000000000000000000000000000000000000000002a60000000000000000000000000000000000000000000000000000000000000000000000a2000000000000000000000000000000000000000000000000000000000000000002ed3c0000000000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001720000000000000000000000000000000000000000000000000000000000000000039000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008491400000000000000000000000000000000000000000000164708200000000000000000000141058325d2c954a0000000000000000000000000000000000000000000000000000000000000001ad3e67341a4d544a1d0a83402f80000000000001168a8000000000000000184f1067d5c800007c94244f646002e255007fc040400003b86a981181000007685c381000001e00f0402800007880400000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000b000000000000f20000000000000000000000000000000000cc00000000000000000000360000000000009c000000000ec0600000eb000000000000000000628000000003080000000002800003a80000000000000128000000000680000000002600003a4a80000000000000001d00000001ce037a3d5ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000000985a00000000000000000000000000000000000000000000000000000000000021a0000130000000108f0000000000003d00000000000000000000000000000000000000000000000000000000134006880000000000000000000000008600000000000001649642c0000000000000b42d214000023800000006c5600000000000000000000000000000004eac400000000000000026d5a000000000000008255150000000000000000000000000000000000322e8c40000000000000135026100000000000000ca274900000000000000005bb88000000000000000000000000000000000000000000000000677800645300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc00002ac00000021c9200,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4293980160 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4293980160

def c_Sw_m5s3_4293980160 : List ℕ := [0x102a60301e40b0366b813169e1300b10055eb0083f303515d0070070099330012040224c10784b200b4a702449b0020af0037f00009db0e60002a503600615502e15302d55a07e00400a00307d6ab12f00900c5430aa15b07c15907b15707a3f303515d00700700993300120402200040b2a503612e40e12d55e12c60612b15400615306f0aa0040b104400800a0050430030b269312a5430aa15b07c15907b15707a2a40732a30230ad0525ea05115d0070070099330012040224b606b49b0020af0037f00009db0e60003f30350b46040b340d0b50aa0040b104400812955c12815200615912715b0b81570451550b715d0079330012040224b404d0af0037f00009db0e60002a30ac0230232070942030392010381ff0371fd0361fb0355ea0050b009749b0022090227f00009db0e60002040221262020232011251ff1241fd1231fb1226110795fb0545f30265f10b60ac0040ab09720709f3560934c10784ab0134a30124a10532090220af0037f00009db0e60002040b00971211fe02320112020311f1fd11e1fb11d61a02c61207760202a4ca00d4c20154b200b2090227f00009db0e60002062040ab09711c56a11b41a02b6120770aa0040b104400800a00504354307615a0971590ab0030736930980ad0522ad00e0070095ea0519330014c201549b0020af0037f00009db0e60003f32a42a220507311a55d0b540c0b46040b30aa0040b104400800a0ad0520070090050430030735ea0519330015430754b404d49b0020af0037f00009db0e60006923f32051590ab09740a01e60202a0aa0040b104400800a0050435430741560ab0030736930980ad0522ad00e15d0070070095ea0519330014b200b49b0020af0037f00009db0e60003f32a42a220515a1580970b115400615306f00800a0050430030b26930985430aa2ad00e15d0070070090009323f32a42a215a1581560ab00615507215307100054315c15a1581560aa1192aa0112a91182a71170006932ac2a42a209811655a07015600615306f1550b100040b2a42a215c15a1580090970ac2fc0172fb04f7160aa70e0ab2ff0506fe0ad2f91152f71140580100570425c70b05bf0af5af0ae30301605b00f98703400047746f45f3001a905c0961135ae0ad6ff0502fe0172fd0ac2fb04f2f906e2f706d70e0ab7160aa05801005704e5c70a95bf0a830301605b00f98703400047746f45f3001a705c09501730106a2f70692f90682fb0672fd0661b001c1a70a75b11121ad0a61ab0a55af1112ff0a41af0a370f0a25bf0a146f1101a906c5b30a046310f46110e45f10d05801005709461310c60710b60510a60310905d1084461070b009f3560933030161b301b05b00f9870344c20154b606b4b404d4b200b7f00009db0e60005eb20709401730106a2f70692f90682fb0672fd0662ff09e1b001c1af09d1ad09c1ab03a1a909b1a709a5961063030161b301b98703400044705c05709409834f09535109635310535510434d09434b0932061039870343590979db0e60003560930232030392010381ff0371fd0361fb0355ea0050b00040ad09975a1020ab01a7531013520983551003510ea34f0e934d0e834b0e73570ff2070fe2050019320344bb0654b200b49b0023590972090220af0037f00009db0e60009870340232030392010381ff0371fd0361fb0355ea0050b00040ab0417630fd0ad04074a0fc2050019320342070964c20154ab01349b0022090220af0037f00009db0e60009873510ea0232030392010381ff0371fd0361fb0355ea0050b00040ab02576b0fb0ad0647420fa2050019320342070954ca00d4a301249b0022090220af0037f00009db0e600098734f0e90232030392010381ff0371fd0361fb0355ea0050b00040ab01a7530f90ad0637460f82050019320342070944b200b4a702449b0022090220af0037f00009db0e600098734d0e80232030392010381ff0371fd0361fb0355ea0050b00040ab01a7530f70ad04c7440f62050019320342070934b200b4a501949b0022090220af0037f00009db0e600098734b0e70f57ed0f47ef0f33f20f24460f10060f005a0ef7f100249a0ee9320349860ed0ae0ec7f30eb7eb0ea7e90e97e70e87e50e77e30e60009db0e6,
0x10d854c08c00900c5430712a50360b10055eb0083f30352ad00e0070099330012040223560933030161b301b05b00f9870344ca00d4bb0654b200b4ab0134a70244a501949b0020af0037f00009db0e600046f1b01aa1a81a615705c03900615502e15302d55a07e15b02f6ab05a2aa0112a708815705169b0873fb0393000172a902815903d2fb04f2f906e2f706d6a302755303c71608640301d00400a47601842201440a01e5fb02900307276a02561a02c60202a2a30230aa0040ad04074a0332fd05e4560381ac01c2ff05005d05d1af08f6fe0d75ae04200900c5430712a50360b10055eb0083f30352ad00e15d0070070099330012040223560933030161b301b9870344ca00d4b200b4ab01349b0020af0037f00009db0e600046f45f1b01aa1a81a605707015005601005914f6f714e6ee14d44f05640301d7430915fb0290aa0040ad02674a0335f20200b10055eb0083f303520402235609305b00f9870344ab0134a301249b0020af0037f00009db0e60004573fb30105c0390061550d61530d55720d415b0821570906c308e2a60112ab0d32a902815903d6b30d26a302755303c4130d100400a42201460b0d000307261a02c2a30230aa0040ad09940305c75a0cf6f705b4660ce0580100570703000395b60cd5af08f1ae01c1ad03800900c5430712a50360b10055eb0083f30352ad00e15d0070070099330012040223560931b301b05b00f9870344ca00d4bb06549b0020af0037f00009db0e600046f4561b01aa1a81a605c0380112a90cc2a30456ba0cb15605241a02b6120772a708e6c214c2ab05a6aa07d42201440a01e61a02c60202a2a50362ad00e9330012040224ca00d4c20154b200b7f00009db0e60000ab00307207615a00615907515707415507215307115d00793300120402200054307100615b07615907515507215307154200c00800a00305215705142201440a01e3fb02061a04460208d00506f5f30260ac0040ab01a75302141a0ca45f04270e0c90b10055eb0083f303515d0070070099330012040223560934b200b4a301249b0020af0037f00009db0e60005ae46f3010570700bf2a20112ab02f15a00615708c69d08154d0493fd0305f50801550c815308b54908a3f90895f10b600900c54314b2a902815903d2a70886a302755303c69b08740301d3fb0205fb0545f30262a50363f30352ad00e15d0079330012040224ab0134a50194a30124a10537f00009db0e60000ad00506f00615b05915502e15302d55a14a15905856a05715d00793300120402200041b40b15600305214900200a00514857314754a14600900c5430743f30350070099330012040220004233fa15705114542314471608647601876a0472040223560934ca00d7f00009db0e600061a3010ad05704401005704805908505d01f47601844f05644703276a04774306473b0310ac0040ab02c5c708459e08359703a0b10055eb0083f303520402235609305b00f9870344ca00d4a301249b0020af0037f00009db0e600061a1ab0431432fe0172fd1422fb1412f91402f713f1ae01c1ad0383030161b301b98703400046f4563001b01aa1a81a605c03913e05801005704e5bf13d5a613c05b00f98703400046f4561ad05c03813b2a80112a708215a0061530391550432ab0372a303815907f1570702a50362ad00e15d00793300120402200055a0ad00800303713a6a60c72a80112a70c669f0bc4070c55ff1393ff03b5f70b955613854e0462a50362ad00e9330012040224af0c44a70247f00009db0e60002aa2a21550ad0030431376a51362a80112a70c369d0c04050c25fd1355541343fd0305f508054c0552a50362ad00e9330012040224ad0c14a50197f00009db0e60002aa2a21530ad0030390b815a0061550b715305554d0c000200a0050813fd0305f508015907f0ac02315704569c0bf15d0070070099330012040224a50197f00009db0e600055a2a30080381331540061530be5690bd4190ba6110796b813215907f15707015b02f15d0079330012040224c10787f00009db0e600055a2ab0ad0080030370061530be1550465690bd54f0bc00200a00900c5430aa15b07c15907b15707a0050bb4190ba3ff03b6110795f70b90ac0040ab,
0x103244601f59709b0b10055eb0083f30352040223560934b606b49b0020af0037f00009db0e60001a905d03802c1a70380001b01aa05c02c05215705142201440a01e41a02b00200a3fb02061a04760208d61204b00506f5f30260ac0040ab02576303f75302176b01846f04e45f0424770480560100590395c70b05bf0af5af0ae1a802c00900c5430710b10055eb0083f303500700993300120402235609305b00f9870344ca00d4c20154b200b4a301249b0020af0037f00009db0e60001b01aa1a605c02c03374b02945605b5fa01d6f605c40203c55203d15800615b02f2aa0112a90c715308b6a716254908a4070c53f90895ff1612a70c63000965f10e174e1601570d869f0bb46e03f7620417400e045a15f15504654f05f3ff03b00400a47601845e0215f706100307276a02575201a2a30230aa0040ad06344c0df5aa15e74604a4520925a215d59c15c05d0e24620a05b206c00900c5430712a50360b10055eb0083f30352ad00e15d0070070099330012040223560934ca00d4c20154b200b4af0c44ab0134a70244a105349b0020af0037f00009db0e60001a905903903374b02945605b5fa01d6f605c4020276a20282a80112ab02f15a00615915b55515a4050c22a70c35fd15915708c1550c869d08130009574c15815308b54d04954908a3fd0303f908900400a47601845e0215f50605f10e100307276a02575201a2a30230aa0040ad04c4581577400e074403e44c0df45006205801005704e46e03f7620385bf0a85a81565a00de59c15500900c5430712a50360b10055eb0083f30352ad00e15d00700700993300120402235609305b00f9870344ca00d4b200b4ad0c14ab0134a50194a105349b0020af0037f00009db0e60001a705c0380a95c604847601876a04761b01442305115600615905815b05915502e15302d05601056a05755a03705906241a02b00200a45103e3fb02061204b00506f74504c5f30260ac0045a00de0ab04100900c5430710b10055eb0083f303515d00700700993300120402235609305b00f9870344ca00d4c20154a50194a301249b0020af0037f00009db0e60007621a705c03805e2fc0172ff0501ac01c1af08f6fe0d75ae04245e02175208d60301e40b07d6ab05a2fb04f2f906e2f706d2aa0112a90cc7160863010442a70902a30456ba0cb05601005903847601876a04761b01442305115600615905815b05915502e15302d56a05755a03741a02b00200a3fb02061204b00506f5f30260ac0040ab04176303f46f02c00900c5430712a50360b10055eb0083f30352ad00e15d0070070099330012040223560933030161b301b05b00f9870344ca00d4c20154b200b4a301249b0020af0037f00009db0e60001b01aa1a81a605c02c0a31ae01c1ad05e2fc0173011542ff0a42f70db2fb0dd2f90dc5bf0a170f0a26f10d96f30da05d01f59715341a02b45304a45103e44703261204b74706374504c73b0310ac0040ab04176303f0b10055eb0083f30352040223560933030161b301b9870344c20154a70244a501949b0020af0037f00009db0e600046e1b01aa1a81a605903800615502e15302d55a07e6ab05a2aa0112a708e6c20d457307042201461a02c15903d2a902855303c6a302740301d00400a40a01e5fb02900307260202a2a30230aa0040ad04015b06574a03345603815703900900c5430712a50360b10055eb0083f30352ad00e15d0070070099330012040223560934ca00d4b200b4ab01349b0020af0037f00009db0e600046f1b01aa1a81a605c02c0d61540061530d515d00793300120402200057315a1581560700822a60112a90286a302740301d00400a5fb0290030722a30230aa0040ad0402ab02f00900c5430712a50360b10055eb0083f30352ad00e0070099330012040224ab01349b0020af0037f00009db0e600074b15b0651522fe0172fd05e1ac01c1af0cd7071515b70ce4670cf75b0d060a0d14120d26b20d33010392fb0dd2f90dc2f70db6f30da6f10d905801005707045304a45103e7470617450602aa0115f603b5f40302a90283fe05f3fc0496a30273fa05140301d00400a42201445e0215fb02900307261a02c75201a0aa0040ad04074a0334560382a70902a304554e,
0x105d5ae17345e02140a01e75201a60202a0aa0040ad03173a03244601f05c06a3000172f70692f90682fb0672fd0662ff09e5971721b00010b10055eb0083f30352040223560933030169870344b200b49b0020af0037f00009db0e600000000615504615305554f05f54d0491570513ff03b3fd0303fb0205f70615f50605f309174604a74403e74205600400a45209245006244e0850030724220140580100aa0040ad05461a04315b1711590e305d01f44701c5a20e55a00e459e08359703a5fa01d30101505700d1aa01b40200e00900c5430710b10055eb0083f303515d00700700993300120402235609305b00f9870344ab0134a70244a50194a301249b0020af0037f00009db0e60001b00010112ab02f2a70882a902815a00615903d69b0876a302755303c2a302315504615305554f05f54d0491570513ff03b3fd0303fb02000400a5f70615f50605f30910030720aa0040ad06474604a74403e74205645209245006244e08505801042201405d01f61a04344701c5a20e55a00e459e08359703a1aa01b05700d00900c5430712a50360b10055eb0083f30352ad00e15d00700700993300120402235609305b00f9870344a70244a50194a301249b0020af0037f00009db0e60004021b000e03345605b74b0296f605c05801005d01f0aa00444701c59703a0ad0541aa01b05700d5fa01d0b10055eb0083f303520402235609305b00f9870344ab01349b0020af0037f00009db0e60004033011b001503f46f0c976204b70f0ca61302b41b05756b0583000e315800615b05915502e15302d55a03700200a00506f1570513fb0205f30260ac0040ab02576b0184770485c708442201461a0431aa01b00900c5430710b10055eb0083f303515d0070070099330012040223560934ca00d4c20154a301249b0020af0037f00009db0e60001b005700d1706e701c05801005d05d5ae0a505704847601845e02176a02575201a0aa0040ad0315c708459703a73a0320b10055eb0083f303520402235609305b00f9870344ca00d4b200b49b0020af0037f00009db0e60004471ab01c16f3000172ff16e2fd16d2fb16c2f916b2f716a3f30353030169870340006e71ab01c1694611687541675b00a70aa0040ad03173a03244601f59709a1a601b05c02c0b10055eb0083f30352040223560934b404d49b0020af0037f00009db0e60001b01aa01b01c1af1661ad0a65c71651a90385af05d47601845e02176a02575201a0aa0040ad03173a03244601f59703905c02c0b10055eb0083f30352040223560931b301b9870344ca00d4b200b49b0020af0037f00009db0e60001b01aa1a601b09d1ae01c1ad09c1a903805c02c1b301b9870340005971b01aa1a60391644630e27561635b206c0aa0040ad03173a]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4293980160 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4293980160) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4293980160 12 c_Sw_m5s3_4293980160 (by decide +kernel)

theorem lb_m5s3_4293980160 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4293980160 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4293980160 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4293980160

def f_m5s3_4294769664 (x : Fin 5 → Bool) : Bool := (4294769664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294769664 : List ℕ := [0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c000000000002380096cb2572a9480000000000000000000000000000000000000000000000000000000000000000000000000000000000000002600000000000000000000000000000000000000000000000000ad00000000000000000000000006e0000000003d8000000af8000000000000000000000000000000000000000000000000000000007400002a40000b18000000000000000000000000000000000000000136000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135994c0000000000d6730000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009800000000000000000000000000000000000000000000000000000000000000000000000000000000000000013800000000000000000000000000000000000218000009400c600000000000000f400668000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021600000780000003140000850000076000000000000021200001d588006180184000000288000000000000000000005b80000cc0000000000000000000000000000000000000000000000000000000000000000000000000000000006e80000006580000000000000000000000000000000006e000000000328000000001c0000000000006480001033f838281309044200088800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000044118000000000000000000000000000000000000000000000000000000000000000016b00184000000000000000000000000000bc38310023c0000001a800000029e000000000000000000000000000000000000000000000000000000000000000000000000000000080002ea78c00000002d40000000b80000000005b4e9688a0000000013a000000000000000074000000000000000000000000000000000000000000000000000000000000000000000000ac800000000000000000000000000000000000560000000000000000002ae000053132984ba592a00000026600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b31c0d20000000000000000000000000000000000000000000015a001bc00000000000000000000d171000d00000000000053000000000000000000000000000000000000000000000000000000000000000134ce0000001c20097802bb38ae4c6b60000000000000000014e0000000000000000000000000000000000000000000000000000006c00000000000000000000000000033c00000000000006f001085641a00b2930e85c120c0c0102c0d,
0x1000000000000000000000000000000000000000000000000000000000000000004880000000008e000000000000000000005e00000a2004400000160000000002e1a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000017a0000280010f000006ebe0000000008700001695f800009f00434000022000000000002800000000000000000007700000000000000000000000000000000000000000000000000000000000000000000000000000015600000000000000000000000000000000000000554000000000000000002a8000000000ce770023a0000002053400000006a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c0000000010a00000000000000000000000000000000000000000000000000000000000000000002b0000000001aa0000000000000000000000000006d0000000002b8000000001f14e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001280000002e9032e00002c400000000167540000000000000000b08000000000000000000000000580026f4d0000000000000000000000000000000000000000000000000000000000000000000000000000000d700000000000000000000000000000001120000340000000000000000001be0000000002000000000000126da00002d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000420000000000000000000000000000000000000000000270000000f90000000003c80000007f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000003d40000001f8000000000000000000002e00001fa007b801e600a1000000000000000000000f0000000000f800000000000000000000000000000000000000000000000000000000000000000000000000002a6000000000007b000000000000000000000000000002a400000000000003d00000a8800000000000000079000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009280000000000000000000000000000000000000000000000000000000000000000001240000000000000000000000000008c800005f000000000a800282000000000000000000000000000000000000000000000000000000000000000000000000000000000008d00136000026800000000000000000000008d80142004e0000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000822bc00000052c00000000000000045e291689c540000a2ac554667f800000000000000000000870080a411c8c455b00000000000000000000000000000000000000000000000000000000000000d47c3d1f8f0774aa4d228f469f4f6793b9449e4d219047c0000000000000b2b6db4d9b2348e248322b8caa35298d48fb7d3f00a00003a860920400c000074870161500001d81b11064015e7680400390000000000000000000000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000016800000000000000000000000000028000000000002b000000000000000000000000000000000000000000000000000000000000e00000000000000d8000000001d00f00001ce00004e40000000006800003980000000000000000000000000000000000006600003940000000000032003bdc83100001c60278001e26c000000000000016672000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002180000001444800000000000000000000000000000000000000000000000000000000000000000003580000001f5560000000000000000000084000008200000002a11800000000250aab9000000000000000000000000000000000000000000000000000000000000000000000000000000000000020e00001600000000a4510600002d0000000176b28280001600000000212780000000000001430000000000000122c85b0000000000000000000000000000000000000000000000000000000000000000000000000011e540000000000000000000000000000000000004694c00000000000000022ca400000000006758018e415a00001120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182000048c0000000010e00,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294769664 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294769664

def c_Sw_m5s3_4294769664 : List ℕ := [0x10132010121ff0111fd0101fb00f2a709d2090079db0e20005eb4074022a92a42a215a0481335801324300726280710aa0030b10ae0080ad15601715509c15309b69313115907015d02193300420400820708b0ad0402030132010121ff0111fd0101fb00f4d803849b0012090070af0027f00009db0e20005eb4022a72a42a215a09d0162a704b2a90ac2ab0396c204a6ba0ab6aa04942202541a04d40a01d61a0236120aa6020270aa0030b106b62806a4300696d009200400c0030482a30622ad01a0070183f200d93300420400820708b0ad0402030132010121ff0111fd0101fb00f0090a957306f56b06e55b04c4d80384ca0194c202c4b200649b0012090070af0027f00009db0e20006925eb2a415509c0162a704b2a906d2ab0392a50a86c204a6b606c6aa04942202541602440a01d61a02360e0226020270aa0030b106b62806a4300696d009200400c0030482ad01a0070183f200d93300420400820708b0ad0402030132010121ff0111fd0101fb00f00906557306856706755b0664d80384ca0194be0094b200649b0012090070af0027f00009db0e20006925eb2a215309b1301540171530655570a700809a00304869312f15d0211590471570640009324144073f32a52a215a09a0a65640a500400c15201715d0210070181590471570641550a40009324142a515a00800209a12e55912d0080a315201715d0211590631570a21550620009324094043f32a315a09912c2aa0162a912b2a712a2a51292a31280006d02ac0920a02fe01c2fd05e6fa09e70a0a12fb1272f91262f71255ab09c05801505702b5bb06130301b05b01498702f00046b45b3001ab05c05e09a2fe01c2fb1242fd1236fe09f71612270e1212f91202f711f5af09d0580150570465c70455bf06030301b05b01498702f00047746f45f3001a905c0910992f801c2fb09b2f711e2fd05e70a0a15bb11d2ff0a06fe09f6fa09e0580150570435af05f5ab04430301b05b01498702f00046b45f45b3001a705c08f00b1ad0371af03f1a909d1ab09c1a70445ba02b5ae0365aa04305601505d08f05911c2f711b1b108d2fb09b6fa11a2ff09a2f90996fe1192fd05e70a1186e61171b300a05b01498702f00048546b45f45b44643141740b4073f330108d1161ae00b1ab1151a71141ad1131a91121b300a98702f0002fe2fc2fa2f82f61b005d08f1115d411005c03498702f0004854313011b108d01c2fb03e2ff03d2fd03c3010342f903b2f703a1b000b1af05d5bb10f1ab05c5af10e1a705b5ad10d1ad05a1a90595ab10c46b10b45f10a45d10945b10805801505708b60f1076031066011055ff10405d1034461020b004235608930301b1b300a05b01498702f4be0094b20064b00354ae00e7f00009db0e20005eb20708b01c2fb03e2ff03d2fd03c3010342f903b2f703a1b000b1af0981ad0971ab0961a90951a709459610130301b1b300a98702f00044705c05708b09234b08934d08b34f08d35108f3531003550ff2060fe98702f3590919db0e20003560890082030132010121ff0111fd0101fb00f5ea0050b00030ad09375c0fd0ab02074f0fc3520923550fb3510e634f0e534d0e434b0e33570fa2070f920500493202f4bd02a4ae00e49b0013590912090070af0027f00009db0e200098702f0082030132010121ff0111fd0101fb00f5ea0050b00030ab02975f0f80ad09074a0f720500493202f20708f4be0094ab03349b0012090070af0027f00009db0e20009873510e60082030132010121ff0111fd0101fb00f5ea0050b00030ab02074f0f60ad08e7420f520500493202f20708d4ae00e4a303249b0012090070af0027f00009db0e200098734f0e50082030132010121ff0111fd0101fb00f5ea0050b00030ab0287530f40ad08c73e0f320500493202f20708b4b200649f03149b0012090070af0027f00009db0e200098734d0e40082030132010121ff0111fd0101fb00f5ea0050b00030ab02074f0f20ad08a73c0f120500493202f2070894ae00e49d03049b0012090070af0027f00009db0e200098734b0e30f07ef0ef7ed0ee4460ed3f60880060ec05a0eb7f100149a0ea93202f9860e90ae0e87f30e77eb0e67e90e57e70e47e50e37e30e20009db0e2,
0x102f4c202c4be0094b200649b0010af0027f00009db0e20003f22051590200d31ae00b1ad0731ab1581a91571a71565b90d25a707659f15559b15459915346907845707744f15244b15144915075d09374b09074308e73f08c73d08a3560891b300a98702f4bd02a4ab0334a303249f03149d0307f00009db0e20001b00ad0590280911a800b1ab05e1ad0735a707645707774b0b530114f5fa0b61a714e7090b740203a1af0d35b90d205801505703b47602e76a05046e04176207c46a02675e02945e01e75202845a02d74e02046907875d0b841602460e0220aa0030ad05460c07941407b6b407a2aa0162a90d105d01c1b101b0b10052a70702a50472a30632ad01a00901f5eb00d9330045430553560891b300a05b01498702f4ca0194c202c4be0094bd02a4b20064ae00e4ab03349b0010af0027f00009db0e20003f220515900502000b1a90601ad0371ab0611af03f1a70445be0465ba02b5ae0365aa04346e04146a02645e01e45a02d76207c75e02975202874e0203560891b300a98702f4c202c4be0094b20064ae00e7f00009db0e20001b00ab05703b14d55314c00400c0070af00305600901f5670d05430550004174023f215903a08800600c0030800050cf00901f55b04c5460ce54307f00040b3f63f215503405b1a600b1af05d1ab05c1ad05a1a90595ad0bd5bb0bb5af0bc5ab0be45c07d7500ba46a02645e01e45a02d75e02975202874e0200aa0030ad0c673a04f4460cd59701c1b101b0b10053560891b300a98702f4be0094b20064b00354ae00e49b0010af0027f00009db0e20005ea05d01c0981ae00b1ad0971ab0961a90951a70941b300a98702f0005971b001c03430001c05d0cd59714b2f703a2f903b2fb03e2fd03c2ff03d3f307e2040082030cc2010cb1ff0ca1fd0c91fb0c844704f60d0545fb0c75f30535ef0525ed05173b0c60ac0030ab0652070420b100535608930301b98702f4bd02a4ab0334a303249f03149d03049b0012090070af0027f00009db0e20005ea1b101b0bf5c70c042202505c03420400830001c47602e2010c51fd0c42030c31ff0c21fb0c12f703a2f903b2fb03e2fd03c2ff03d76a05061a02360e0226020275fe04e35608930301b98702f4ca0194be0094b20064ae00e2090077f00009db0e20002061b10ab06503405d0c030001c5c60bf2fd03c2ff03d2fb03e2f903b2f703a1b004847602e42202576a05061a0230aa0030b114a2040080ad04020708b2030132010121ff0111fd0101fb00f35608930301b98702f4ca01949b0012090070af0027f00009db0e20005eb35404800b1ad05a1a90591a705b1ab05c1af05d5ab0be5ad0bd5af0bc5bb0bb05c04846a02645e01e45c07d45a02d75e0297520287500ba74e0203560891b300a98702f4be0094b20064b00354ae00e7f00009db0e20005eb1b00ab0481492fe01c2fd1482fb1472f91462f71451ae00b1a708f1a90911ab05e30108d4840b443007244704f73b0b37780b26280711ad04841602440a01d4060743f200d47602e46e04146a02645e01e45a02d20400876a05076207c75e02960e02275202860202774e0205fe04e20708b2030132010121ff0111fd0101fb00f35608930301b1b300a98702f4d80384ca0194c202c4be0094b20064ae00e49b0012090077f00009db0e20005eb1b00ab05c0481441580171570b01550a915306500800c00507b0030b96b407a6ab0392aa0162a90482a709d2a509a2a30994051435fd14274c14141507960d0b875c0784680b770814045813f15b13e2fe01c2fd13d2fb13c2f913b2f713a5a81394030b65fb0b574a0774560760580152ad01a15d02100701830108d05702b41602440a01d4080754060743f200d93300444704f4840b443007246a02645e01e45a02d20400873b0b37780b262807175e02960e0227520286020276000b174e0205fe04e20708b2030132010121ff0111fd0101fb00f5bb0375a607335608930301b05b01498702f4d80384be0094bd02a4b20064b00354ae00e4ad1384ab03349b0012090077f00009db0e20005eb1b01ad0ab05c0481375570a71580171570b000800c00513615509c15309b0030486a213569313415d0213f200d9330042040080070af20708b203,
0x10082030cc2010cb1ff0ca1fd0c91fb0c860d0545fb0c75f30535ef0525ed0510ac0030ab0062070420b10055eb00a2050043560894bd02a4ab0334a303249f03149d03049b0012090070af0027f00009db0e20000000c52000081fd0c42030c31ff0c21fb0c160e0226020275fe04e2070420b10055eb00a2050043560894be0094b20064ae00e49b0012090077f00009db0e20000ab00608b2060082030132010121ff0111fd0101fb00f2050042090079db0e20005eb00a01715b08315905515708215507f15305854216c00200c00506943106a62906b0090ae0b016b6d00923540482ad01a15d0210070185ea07e9330043f200a4d80387f00009db0e20002050040162a704b2a90ac2ab0396c204a6ba0ab6aa04942202541a04d40a01d61a0236120aa6020270aa0030ad0525ee0db3f60cf2a50a400400c00901f2a306257306f56b06e55b04c5460ce54307f15402000300a0b10055eb00d2ad01a0070189330044ca0194c202c4b200649f03149b0010af0027f00009db0e20003f220500a00b1af03f1ad16a1ab0871a90455ae0365be0465c608645e01e46e04147602e0560157520577620d576a0851a702d05902805d01c1b101b60301d40b08061304d41b0d40ac0030ab02361b0254230840b100557306f56b06e55b04c5eb00d1540203560891b300a05b01498702f4ca0194c202c4b200649b0010af0027f00009db0e20003f220500300a0371ac00b1af1695ba02b5ac16846a02645c07d75e08175016760f0246010754170564091661ab0871a90455c608647602e05601576a0851a702d0590280ac0030ab02361b02542308400203a5731655670e15590e015601715303455702915b03b15902005d01c1b101b0b100515d0215eb00d9330043560891b300a05b01498702f4ca0194be0094b003549b0010af0027f00009db0e20003f220515402000b1ad0371af03f1ab0871a90455ba02b5ae0365c608646a02645e01e47602e05601575e08175205776a0851a702d0590280ac0030ab02360f02460301d61b02541705640b08042308400203457306856706755b06605d01c1b101b0b10055eb00d3560891b300a05b01498702f4ca0194be0094b200649b0010af0027f00009db0e20005563f22051530340de3f50df5440dd5ed0510ac0030ab02760301d40b03400400c0b100500901f0070185eb00d5430589330044b200649d03049b0010af0027f00009db0e20005563f22051530020341642aa0162a90da2a70d92a50d82a316300901f2ad01a5430830009323f215b03b1622aa0162a906d6a81616b606c4080756000b141602460e0220aa0030ad0535f20dc3fa0d62a70ad2a50642a30a254a0d700400c0b10052ad01a00701800901f5eb00d9330045670e15590e05430824be0094b00354a303249b0010af0027f00009db0e20005563f220515700203a0a82a40162a30a32a704b2a906d6c204a6b606c42202541602461a02360e0220aa0030ad0515ec0df2ab0393f40de6aa04900400c0b10052ad01a00701800901f5eb00d93300457306856706755b0665440dd5430584ca0194be00949d03049b0010af0027f00009db0e200055640b3f220515300203401715b08315708215305854201f00800c0031604060745fe15f74f02d00503a45b04355702915503441507940a01d60205775301e45f0360560151590200590283f307e05d01c1b101b5eb0405af05f5ab04415d0210070183fb0dc3f70db93300460d0545f30535ef05235608905b01498702f4bd02a4b20064ae00e4a303249f03149b0017f00009db0e20002051a70ad02d0162a90da2a70d92a50d815a0171530a52ab07a2a315e2ad01a93315d5650a66b507b1570d754b0d60004143fa15c15815400503a15c15a01715715b15315a00055715c1581540290601a800b1ab0611af03f1a705f5ae03645e01e75205760301d40b0b91ad0375be0465ba02b46e04146a0260560157620d575e0810590280ac0030ab02261304d60f02441b0d441705600200c0050206ab0392aa0162a90d12a70702a50472a306356b1595670d02ad01a00701805d01c1b101b0b10059330045eb00d00901f5430553560891b300a05b014987]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294769664 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294769664) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294769664 12 c_Sw_m5s3_4294769664 (by decide +kernel)

theorem lb_m5s3_4294769664 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294769664 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294769664 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294769664

def f_m5s3_4294506496 (x : Fin 5 → Bool) : Bool := (4294506496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294506496 : List ℕ := [0x1000000000000000000000000000000000000000000000000000000000000000005840000a500000000000000000000000000000000008c800000000001260096cb2572a948000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b40000000000000000000000000000000b5000000000000000000000000000000000000000000000000000000002ea00005d2e60053000ea0000000013b004d40000000000000978000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d25c0000000c87d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b8000000000000087000003d0032000000000000005c8006800000000000000017000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021800680f000000031d8c0086800003b628018800000000000a280000000000000000000288000000000000000000002800000330000000000000000000000000000000000000000000000000000000000000000000000000000000006e8000000190000000000000000000000000000000000440000000000c4000000002de00000000000180000108289dc30170b0542800890000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc4863e00000000000000000000000000000000000000000000000000000000000000000004823c0061800e25a91000000000000000000000000000002a40000002a20000002b80000000000000000000000000000000000000000000000000000000000000000000002ee0036964b00000000ae70231bcdc0000000013e0058c000000000013d00002bc0000000007a000000000000000000000000000000000000000000000000000000000000000000000000ad800000000000000000002ba0000000000000564000000000000000002b4000051d30974b255280072b91c6e2708000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fafa00000000000000000000000000000000000000000000000000000000002ead6000000000000029400006780000003b00000000000000000000000000000000000000000000000000000000000009bb319600291745438148000000000000000000000000000000082000000000000000000000000000000000000000000000000000000a48000000000000000000000000003380000000000000b8801b96e6daa14e920497006100581c360d,
0x1000000000000000000000000000000000000000000000000000000000000000002700000000000061000024e00888000056000000000598000000000000000002caa0000000000000000001580000000000000000000000000000000000000000000000000000000000000000000182000026c010f0037c8ac2000024c0088001164400000000000506c800000000000000028160000000000000029c7e0000000000000000000000000000000000000000000000000000000000000000000000000000001570000000000000000000057c0000000000000a6554000000000000000002ac000000000ca790023a000041a0f6800000016773194000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d8000000000bb000000000002900000000000000005a48e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000027000000000000005c90e3700000e800000014648000000000510000000000000000004cc000000000000000000008300000000000000000000000000000000000000000000000000000000000000000000000000000014800000000000000000000000000000000000000334000000000000000002e0000000000da330000000002827800002bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086000000000000000000000880000003f40000000016a000000000000000000005a000000000000000000001b000000020400000000000000000000000000000000000000000000000000000000000000000000000000000000026000000000003e5ee0000084000080801f600000010200000000000000000000400000000000000000000009e000000000fc00000000000000000000000000000000000000000000000000000000000000000000000000001ae000000000007d00000006b0000000000000000000011200000000000003e000006a80000000000000007b000be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e00000003980000000000000000000000000000000000000000000000000000000000008d0000072000000000000000128000000000000016200000000000aa001600000002a6000000000000000000000000000000000000000000000000000000000000000000000000008db80aa0000264000000230b6006c8000000000000165000000000000000162000000000a68000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027e00000000000000000000000000000000000000000000000000000000000000000005e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008598800000051800000000000000046229178b4540000004e8000081800000000000000000000390482a411e8e468fc0000000000000000000000000000000000000000000000000000000000000d8864220900a8c05faf97abc2612c724a92c92469f4f2680000000000000000000000005da7336990014331004c000ff7f4000800003b86a91010180000768201e1a00001e02c0504c000078804002b0000000000000000000000000000000000000000000000000000000000000000000000000000000002480000000000000000000000000000000000000000000000000002f0000000000000012000000000128000000002a4000000000d60000000000000000000000000000000000000000000000006000000000001d80e00001d6003c8000000001e00000000002200003a80000000000000000000000000000000000003e00003a5a20000000001900001d01d00001ce057a3cdea6300000000000001587b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ec000000215560000000000000000000000000000000000000000000000000000000000000000000000000000211550a00002cc0000000404e000000000000bd6e00000000000000029eb600000000000000d80000000000000000000000000000000000000000000000000000000000000000000000a6000037800000008c750900001140000000484d0000000006a00286000000000000034c014200000000000000d4283f800000000000000000000000000000000000000000000000000000000000000000000000000d22e0000000000000000d20000000000000000003409e96000000000000019c5a0000000001e77801923e56800011300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000274000000002f400,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294506496 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294506496

def c_Sw_m5s3_4294506496 : List ℕ := [0x130108e0570553f207643007c41803c40a03b40803a93300344705e4840ae42207b41a0ad46c02145e02545c02020400273b0ac7780ab62807a61a0aa6120a976001f61004d75202260203975002360004c20708d2030172010161ff0151fd0141fb0132fd04b2fb04a2f90382f70495bd0595a607935608c30300705b0199870344d802a4ca0484c205d4c00114bf0244bd0a84b200b4b000d4af0784ad0774ab01049b0042090017f00009db0e60005eb1b01ad0ab05c09100a1550a71530a654213b00200c00509c15d0090070123f207693300320400220708d2030172010161ff0151fd0141fb0132090019db0e60005eb41641415a15815600809f0a45670a315400a15307556504600041641415c15a15815600509c13a6a70a12a805b2ab0a56a807300400c00909a00304700055840b4094062ac2a62a42a215c15a00609b13915600a15905c1550371530285590360004092a62a42a215c15a00909a00a1530751550a45650465670a300400c0090361570295580981591380030a215d0090070126a907400093241641440b4093f32a715a09813755a13600800c15600a0050731550371530280006a855840b40915c15a15800600209800a15503715302855903600800c00309f1591350050a16a61346931331570a015d0090070120009324094063f32a52a215a09213200400c00903655802815200a15913115713015512f6a412e00309f69312d15d0090070120009324094043f32a315a09112c2aa05b2a912b2a712a2a51292a31280006d02ac09012770c1262fc0082ff05a6fc1252fb1242f91232f71225bd12105801a0570435ad04530300705b01998703400046d45d3001ab05c0720712fc0082fb07270e09b2ff0546fe09a71609c5c71205bf11f05801a0570442f909e2f709d5af05830300705b01998703400047746f45f3001a905c0710982f80082fb07271609c5c711e2fd07170e09b5bf11d2ff0546fe09a05801a0570442f70995af05730300705b01998703400047746f45f3001a705c08f00f1ad0591a90581a70571af0561ab0455bc0555ae0445ac04305601a05d08f05911c2f70921b108e2fb07271611b2ff0542f90986fe11a2fd07170e1196e61181b300e05b01998703400048546d45f45d44643142341b40b3f330108e1171ae00f1ab1161a91151a71141ad1131b300e9870340002fe2fc2fa2f82f61b005d08f1125d411105c0359870340004854313011b108e0082ff0422fd0412fb0402f903f2f70533010351b000f1af0705bd1101ad06f1a906e1a706d5ad10f1ab06c5af10e46d10d45d10c05801a05708d45f10b05d10a6111096011084461076030520b001b35608c3030071b300e05b0199870344c00114b200b4b000d7f00009db0e60005eb20708d0082ff0422fd0412fb0402f903f3010351b000f1af0971ad0961ab0951a90941a70935961062f70926e61053030071b300e98703400044705c05708d09134b08c34d08d34f08e35108f3531043551032061029870343590909db0e600035608c0022030172010161ff0151fd0141fb0135ea01d0b00060ad06b75a1010ab0237511003520913550ff3510ea34f0e934d0e834b0e73570fe2070fd2050039320344bb06a4b000d49b0043590902090010af0057f00009db0e60009870340022030172010161ff0151fd0141fb0135ea01d0b00060ab01f7610fc0ad06974a0fb20500393203420708f4c00114ab01049b0042090010af0057f00009db0e60009873510ea0022030172010161ff0151fd0141fb0135ea01d0b00060ab0237510fa0ad0687420f920500393203420708e4b000d4a301e49b0042090010af0057f00009db0e600098734f0e90022030172010161ff0151fd0141fb0135ea01d0b00060ab0227530f80ad06773e0f720500393203420708d4b200b49f01849b0042090010af0057f00009db0e600098734d0e80022030172010161ff0151fd0141fb0135ea01d0b00060ab0227530f60ad06673c0f520500393203420708c4b200b49d01c49b0042090010af0057f00009db0e600098734b0e70f47ef0f37ed0f24460f13f20650060f005a0ef7f100449a0ee9320349860ed0ae0ec7f30eb7eb0ea7e90e97e70e87e50e77e30e60009db0e6,
0x146c02176001f45e02575202245c02075002375d0b505801a0570600aa0060ad14e60c0b705d03f1b10355eb07635503e35608c3030071b300e05b0199870344ca0484c205d4c00114bd0a84b200b4b000d0af0057f00009db0e60004152050b001f04240304f3f70875fb0275ef0260ac0060ab03615d0090070120b10529330036020cf4b200b4ab01049f0180af0057f00009db0e600055941941440b4092050360b841609c60f0b600400c00308655b04175e0b415904046a0b240304f5fb07e70a0b074a04e2fe00845607d2fd04b2fb04a2f90382f70495a60791ac00f1a708f1af06c1a90711ab07230105e00903605801a05d03f0570605eb0761b108e35503e20701b15d00900701247605f46e08546c02145e0250b105245c02015b05115702993300376a08476208376001f75202260203975002335608c3030071b300e05b0199870344ca0484c205d4c00114bf0244b200b4b000d4ab0107f00009db0e600055941941440b4092050ab0360bf2fe0082fd0be2fb0bd2f90bc2f70bb3030079870340003001af05c06c00f1ad0591a90581a70571af0561ab0455bc0555ae0445ac04346c02145e02545c02076001f75202275002335608c1b300e9870344c00114b200b4b000d7f00009db0e60001b00ab0570600604020423f705e15d00900701293300300055941941440b4093012050ab05905e14d6f614c45704e74b07e5fa04f35608c4ab0107f00009db0e60004033012050ab05906014b44b08873f14a6ea1495ee08735608c49f0187f00009db0e60003f73012050ab05905e14854b14715600a15b0ce15905c1550371530285650460005584143fa15c00505307515200a1550cd5470cc56504600400c00308655b04115904000903615b05115702900055941941440b4094023f615c00604200a1550cb1530ca00055b15c15a1581560410ba5690b900200c0050825520810004194021590080060400701ae00f1ab06c1ad06f1a906e1a706d5bd0605af0c05ad0c146c02145e02545c02076001f7520227500230aa0060ad0c873a05e4460c959703f1b10350b101d35608c1b300e9870344c00114b200b4b000d49b0040af0057f00009db0e60005ea05d03f0971ae00f1ad0961ab0951a90941a70931b300e9870340005971b003f0532f60082f903f2fb0402fd0412ff04230103505d0c95971463f30502040022030332010321ff0311fd0301fb02f44705e60f02e5fb0275f302d5ef0265ed02c73b0c80ac0060ab08e20701b0b101d35608c3030079870344bf0244ab0104a301e49f01849d01c49b0042090010af0057f00009db0e60005ea1b10350c25bd06041803c05c03520400230000846c0212010c71fd0c61fb0c52030c41ff0c32f70532f903f2fb0402fd0412ff04276001f61004d60203960004c35608c3030079870344c00114b200b4b000d2090017f00009db0e60002061b10ab08e03530000805d0602f70532f903f2fb0402fd0412ff0425bc0c21b007646c02141803c76001f61004d0aa0060b11452040020ad03d20708d2030172010161ff0151fd0141fb01335608c3030079870344c001149b0042090010af0057f00009db0e60005eb35407600f1ad06f1a906e1a706d1ab06c1af0705ad0c15af0c05bd06005c07646c02145e02545c02076001f75202275002335608c1b300e9870344c00114b200b4b000d7f00009db0e60005eb1b00ab0760082ff0bf2fd0be2fb0bd2f90bc2f70bb1ae00f1a708f1a90711ab07230108e4840ae41a0ad44705e73b0ac7780ab42207b61a0aa6120a91ad0913f207643007c40a03b47605f46e08546c02145e02545c02020400262807a76a08476208376001f75202260203975002320708d2030172010161ff0151fd0141fb01335608c3030071b300e9870344d802a4ca0484c205d4c00114b200b4b000d49b0042090017f00009db0e60005eb1b00ab05c07600c0030ba0050825690b955208115809f15702955809b00909a2a50922a30914071444051435ff1425fd1412a709874e08045a14074c07f45813f15b13e5aa13d5a813c4170b84150b760f0b660d0b540304f75e0b475c0b35fb07e46a0b24680b174a04e70a0b07080af45607d2fe00805801a2ad02b15d009007012,
0x11ff0311fd0301fb02f60f02e5fb0275f302d5ef0265ed02c0ac0060ab01220701b0b100835608c4bf0244ab0104a301e49f01849d01c2090010af0057f00009db0e60000050140db15a00a15916d1570da1550a71530a65420d915d0099330033f30502040022030332010321ff0311fd0301fb02f60f02e5fb0275f302d5ef0265ed02c5eb03d0ac0060ab01220701b0b100835608c4bf0244ab0104a301e49f01849d01c49b0042090010af0057f00009db0e600000901308e1b006020701b0b100805601135608c9db0e60000ab01206400200c0050e56d00905800080070120090614310632ad02b15d00993300320400220708d2030172010161ff0151fd0141fb0136290625ea01d4d802a49b0042090017f00009db0e60000b100800c0030640050e56d00905800082ad02b15d00900701243106300906193300320400220708d2030172010161ff0151fd0141fb0136290625ea01d0b00114d802a49b0042090017f00009db0e60000560110110aa0060ad0190af0059db0e60000b005601101a05902105d03f1b10355eb03d05b01998703449b0047f00009db0e60000ad05601916c6b816b2a805b2a50a056916a2a316915600a15b0ce2ab0a56b51685650462a70746a807315905c15503715302800400c00916755903600302243007c41803c5800082ad02b15d00900701240a03b40803a41501f9330032040022010c71fd0c61fb0c52030c41ff0c362807a61004d60203960004c20701b35608c4d802a4c00114b200b4b000d2090017f00009db0e60000b00ab05601103655804741803c40a03b40803a61004d60203960004c0aa0060ad02105801a05d03f1b10355eb07635503e0b10626280634300646d00905800082ad02b15d00993300305b0199870344d802a4c00114b200b4b000d0af0057f00009db0e60002050560030220224670d745704e44f0d644b0884490d475b06b74b06974306873f06773d06635608c4bb06a4ab0104a301e49f01849d01c7f00009db0e60001b00ad0590210e415a00a1590e31570e21550e11530e000058015c00800a15b0e41590e31570e21550e11530e058106400200c0051664310636d00900090616290622ad02b15d0090070120b003e93300320400220708d3540762030172010161ff0151fd0141fb0135ea0074d802a2090017f00009db0e60001b01ad0580070082ff0543010df6fe0de45e0257520dd60303b40b04241803c61016576102140804146d0552fd04b2fb04a2f90382f70495bd0593fb0dc41501f2040022030332010321ff0311fd0301fb02f60f02e5fb0275f302d5ef0265ed02c0ac0060ab06005601a20701b05d03f0b101d35608c30300705b0199870344c00114bf0244b200b4ab0104a301e49f01849d01c49b0042090010af0057f00009db0e60005ea1b01ad05800700a15b0db1570da5420d93f30505eb07635503e0b106100800c00505315d00900701200304715905c1550371530289330035590369db0e600041941440b4093fa20504200830108b2ff05a6fc08a45c0207500892fb04a2f90382f704960103a35608c3030079870344b000d7f00009db0e60004082fc2051ad0ad0570410082fd04b2f90382f70491ac00f1a90401a70231af0561ab04530108b2ff05a2fb0d85ac0436fc08a05601a05902245c0204670d745b08045907f45704e44f0d644d0d544b0884490d475008975b06b74f0d374d0d274b0697430687410d173f06773d0660ac0060ab04c60103a40903605d03f1b10355eb07641501f35503e0b10526020cf35608c3030071b300e05b0199870344bb06a4b200b4b000d4af0784ad0774ab0104a301e4a10d049f01849d01c0af0057f00009db0e600055941940b2050361646fb1632fc0082f909e2f709d5aa16230300798703400045a3002fe2fa1a905c0570401612fc0082f91606f915f6ed15e2f70995a815d59c15c30300798703400045844c3002fe2fa1a705c05702315b1ae00f1ad0791ab15a1a71591a91585b71575a707d59f15659915559b1541b300e98703400046645644e44a4481b00590220082fd04b2fb04a2f90381ac00f1a90711ab0723011532ff0af2f71521af1511a71507090b15b914f46e0854690b347605f76a084762083,
0x100f1a70231a904030108b2ff05a2fb0d81af0561ab0456fc08a5ac04345c02075008960103a4090031ad00720400205902120303345b08045907f2010321ff03144d0d51fd0301fb02f05d03f1b103560f02e74f0d374d0d25fb0275f302d7410d15ef0265ed02c5eb03d0ac0060ab01220701b0b100805601135608c1b300e9870344bf0244b000d4af0784ad0774ab0104a301e4a10d049f01849d01c49b0042090010af0057f00009db0e600000000a15517d15317c57217b42207b61a17a76b05f4771791591785c71773010df1aa00f1af1761a90581a70576fe0de5ae04445e0257520dd15b05115702960303b55804740b01500200c00501400901315d0090070659330033f30501ad0072040020590212030332010321ff0311fd0301fb02f1b103560f02e5fb0275f302d5ef0265ed02c5eb03d0ac0060ab01220701b0b100805601135608c1b300e9870344ca0484bf0244b200b4ab0104a301e49f01849d01c49b0042090010af0057f00009db0e600040900305b2a91752a70742ab1742a51732a317215800a1550cb1530ca6a80a26aa17155a08615b05115702955804700200c0050140090132ad02b15d0090070659330033f30502040022030332010321ff0311fd0301fb02f60f02e5fb0275f302d5ef0265ed02c5eb03d0ac0060ab01220701b0b100835608c4bf0244ab0104a301e49f01849d01c49b0042090010af0057f00009db0e600040b40901508115800a1550cd15317015b0511570295580535530825470cc54516f15d00993300341501f40304f3fb0dc3f70873f516e204002203033201032]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294506496 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294506496) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294506496 12 c_Sw_m5s3_4294506496 (by decide +kernel)

theorem lb_m5s3_4294506496 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294506496 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294506496 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294506496

def f_m5s3_4294965248 (x : Fin 5 → Bool) : Bool := (4294965248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294965248 : List ℕ := [0x100000000000000000000000000000000000088f2000005e8000000000000000006b800005a71c0000002f0000048719bcddad370c800b9c4ef177bb5d6e800a55269147a300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac55f30000000000000000000000000000000000000000000000da00001b0000030001380000000000000328000000000000000000007b000000000000000000000000000000000000000000000000000000d08000000000000000000037c000067c0000e0f038400d0002e16fb75b6d800ae8000000000000000000017200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0140000000000000000195b08000000000000000000000000000000000000000000000000000000020e000015cbc00004fa7a00540014c610b0027e000000000000000000000000000000000000000000000000000000003f6cc00da0000000000000000000000000000000000000000000000000000000000000000000000000000000004d6c400006c80000000000000000000000000000000003eed400000036000000040cabb40000000006b800003d5788c2813090442000b38000000ac8000000000021200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022ea38e1c98e00b2000e8000000000000000000000000000000000000000000000008c0013c004ab928a00aa728c66a431a4ac0000000005f006940000000000121000034800e1800005300000000000000000000000000000000000000000000000000000000000000000000000050800000000000000000003600000000000000214000000000000000000cc000022e8943a1505c40000000000000000000000003300000000000000000000000000000000000000000000000000000000000000000000002fa0000000000000000000000000000000000000000000000000002f80000000000000000000000002f60000000000000000000000001ff0e6326d5200c9bedf4f97c0000000000000000000000000000023e00001387c00240006a00738000000006f00000007380000e7802f4ef000000000000000000000000000000000000000000000000000000a6800000000000000000002f200debac00007f2d9267544801fa8e389c0ded6160700c0c050101c17,
0x1000000000000000000000000000000000000000000000000000000000000000000000000006240000000000000000000000000000000000000188000000000000000000000022a000046800000016ca966000032e00000032291000000000000000000000000000000000000000022c000020400ba00195c68da9801915152000ec6700000000000480f2000000000000000000c400000000000000f0875a8000000000000000000000000000000000000000000000000000000000000000000000000012ea2000000000000000000006bc00000000000004b282e400000000000000f1097e87800003398c500000000008c00000000165000000000006640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030800000000000000000000000000000000000000000000000000000000000000000000000000000030600000000000000000000000000000000000000c10000000000000000000000000000000000000020000002a800000072d8a94c90000000b10000000000000000000000000000000000000000000000000194003dc0000001fcc54b47c297e00af001004d00000000064eec000000000000000002480000000018100000f4f1000000000000000000000000000000000000000000000000000000000000000000000000000033d4c0000000000000000000000000000060001bfce3b4000000410828365e75d40000000005c002c80000002c4ba00005ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d00000019000000000000000000000000000000000000000000000000000000000000000000000000000000018c000000000c7800000000000000000000000000000018b00000000000638000000000000000000000000000002800002ff390000000000011ed305000000000000000000000000000000000000000000000000000000000039a1f006980000004d666000005401a89e0026e00000009800000000000000000000618000000000000000000006800d38000138000000000000000000000000000000000000000000000000000000000000000000000000000004a00d500000009b0000000d68000000000000000000005e00d48000000004d000001892524bb000000000678004e00004640000000000000000000000000000000cd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061c0000000000000000000000000000000000000000000000000000000000000000000006180000000000000000000000000000000006140000000000000000000000000000000002cf8a7cdc00000000040400000000000000000000000000000000000000000000000000027e360000000a400ac1de195785d5aaa009180001a30043400009100001a200000000039f240098000000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000539b9f8000058c0000000000000dbb7dc171708000000783b9d8e9a7d7c000000000000000000522aa834da4d1680000000000000000000000000000000000000000000000000000000000000000b5e4f37a3d5ec6b60a963c005f0000000dd6e5b71000000000000000000020168b2583413d98ce442763ae666b95d13a6a4ec6e8c584b084d50280c0000958ac160d000025c1804878000041004015b0000000b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b0000000000000000ad000000000000000000000000000000000000078000000000025408000025200250000000003000000000004000004a000000000000000000000000000000000000034000049f5600000000019000024c21004be4a0299002615c0000000000000000005c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002640000000c0760000002c00000002d196000000000000000000000000000000000000000020c00000e00000000e4a28a000003a00000007424000000000258000000000000000003080000000000000000006445890000000000000000000000000000000000000000000000000000000000000000000000000004450d900000000000001ac000000000000000000131136c00000020400000d8874e000000007968005cae00000016a000000000a90000000000000000cdc200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006280000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294965248 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294965248

def c_Sw_m5s3_4294965248 : List ℕ := [0x13540b105d0dd01b2ab03f2a90592a70582a50572a306715a0091590fa1570f91550f81530f75611612ad01715d0080009324100080050dc16060815f2020050ac0032070282010d81ff0d71fd0d61fb0d33560cf4b80ac2090040af0027f00009db1240007582040b00aa0db0f52f60d21b015e9870410009323543002040d501b2a90ab2a70aa2ab06c2a506b6b20a96aa0f641203e40a05660a03a6020500aa0030b10896000a540815d5580e60ad0422ad0175ec0549330365630a855b03d4ba01a4b200e4b000749d0200af0027f00009db1240003f52a22051530050d40f42f802b2fb0f32fd0f22ff0f130302a9870410003002f61b10d202b30102c2f70f52f90f42fb0f32fd0f22ff0f11b00e159604505600d0590d048515c62915b45d0a705d0a644603c2060052050a52030132010121ff0111fd0101fb00f6010895ea0060b012e73c0303560cf30302a05b00c9870414d815a4b000749b0012090047f00009db1240004494093f50d00dd2fe02b2fd0dc2fb1592f90db30302a9870410006e93002f60d102b2ff06a2fb0a41ae00b1ab1583011572fd1562f91552f71541b115305d1525d51516fd1501ad0691a90681a70555ad0a330302a1b300a98704100048445c4090590d00d535314f3510d234f0d134d0d034b0cf35502920614e9870413590d49db1240003560cf14d5ec0542040052030156000230aa0032070282010d81ff0d71fd0d61fb0d30ad0354b000749d0202090040af0027f00009db12400073d3f53570b012e0f00040160090ef5520ee0004022a815900600212d14c54b14b0040160090ed0003fa2a615700600212c0ec0040160090eb5460ea0003f62a415500600212b0e90040160090e85440880003f42a215300600212a14a0080e75580e61520091570e51550e415d00815908715b06700093240b4093f42a31291492aa01b2a91482a71472a51462a31450006d02ac12800d0570530590865b70a25a605205b00c9870410004674561ad05c12700d0570660590a15ad08559e0a005b00c98704100045d44e1ab05c1260e205600d05909f5af0e359a08405b00c98704100045f44a1a905c0e21445ae0e205600d05908359806505b00c98704100045f4481a705c1251431ae00b1ad1421ab1411a91401a70e11b300a9870410005971b00e100b1a70e11a90e01ad0df1af0de59603205c00d05706405903b2ff0dd2fd0dc2f90db1ab0da6ff0516e80631b300a05b00c98704100045f4484462f71b00d913f60a03a0aa0030ad0445fa0d94ba01a4ab01f0af0027f00009db1240002010b00d813e6000230aa0030ad04f5f20d84b00074a30190af0027f00009db1240001ff0b00d713d6020500aa0030ad0435ee0d74b200e49f0180af0027f00009db1240001fd0b00d613c6020500aa0030ad0425ec0d64b200e49d0200af0027f00009db1240001fb0b00d30052030152010d91ff0d81fd0d71fb0d660001c5fb0445f304f5ef0435ed0420ac0030ab03975113b3520d535513a0b10065eb12935112834f12734d12634b1253571392070d32050369320414b00074ab01f4a301949f01849d02049b0013590d42090040af0027f00009db1240009870410362040052070d39320412030132010121ff0111fd0101fb00f2090049db1240009875eb1290052030132010121ff0111fd0101fb00f5ea0060b00030ab02f75b1380ad03174a1372050369320412070d24ba01a4ab01f49b0012090040af0027f00009db1240009873511280052030132010121ff0111fd0101fb00f5ea0060b00030ab0397511360ad0217421352050369320412070d14b00074a301949b0012090040af0027f00009db12400098734f1270052030132010121ff0111fd0101fb00f5ea0060b00030ab0387531340ad02573e1332050369320412070d04b200e49f01849b0012090040af0027f00009db12400098734d1260052030132010121ff0111fd0101fb00f5ea0060b00030ab0387531322050360ad0359320412070cf73c0ce4b200e49d02049b0012090040af0027f00009db12400098734b1251314461307ee12f7ed12e05a12d7f100149a12c3f408200608193204198612b0ae12a7f31297eb1287e91277e71267e51257e31240009db124,
0x10262070282010d81ff0d71fd0d61fb0d34460320b10a605c00d05903b5970e16e808f1b10dc3000d53550914490303560cf05b00c9870414b000749b0012090040af0027f00009db12400093273c3f53f32040560020ad0ad0ac0030ab1955ea0ae6091940b106d4b80ac49b0010af0027f00009db1240004103f32050090ac00915908d15707015506f15306e00054315c15a0df1294080766fc0753000d545c01435510475001c7580db0ac0030ab0236010152020052070282010d81ff0d71fd0d61fb0d30b10e640a1932a212a3f510300305c3f205b55b03d54408854306e15200915b1925601911590de1550df1570e015d00800701d3560cf4b00072090040af0027f00009db1240009324102040570090de02c1b00e13000d559604535502944603c2060059330812030132010121ff0111fd0101fb00f00708205d0a65ea00698704149b0012090047f00009db1240003f42040b10570e602c1b00e13000d559604535502944603c2060052030132010121ff0111fd0101fb00f05d0a65ea0060b00de3f40405450b598704149b0012090047f00009db1240009324102041590570090de0052030132010121ff0111fd0101fb00f2071025ec1015ea0064490d00b00de40808e3f404055903454509249d02049b0012090047f00009db1240009324102041570570090e002c1b00e13000d559604535502944603c2060052030132010121ff0111fd0101fb00f05d0a65ea0060b00de3f404054507498704149b0012090047f00009db1240009324102041550570090df1904640467580db7051000ab0233000d560101535509120200573d12e2070282010d81ff0d71fd0d61fb0d33560cf4b00072090047f00009db1240009324103f52040b00570de0fa1580091570f91550f81530f700056015c15a0ce1261aa00b45c0141af07375001c5b40901ad0526010154640465a70b42020057580db45703344f0242050ae74b0317430215eb0ad0ac0032070282010d81ff0d71fd0d61fb0d30b10e61a90e035118f34f18e34d18d76b18c76318b75f18a47718946f18846b18771718670f18570b18442318341b1824171816f60724021806ea0b33f617f35317e34b0ce1a706559917d57217c56a17b56617a5531795471780ab02f75b02746705a44704505600d05d0de73d04805903b7070b24490d06e808f4130ff40808e3f40405620fe5590475450fd15a0091590ef1570ed1530e81550eb2ff1772fd1762fb1752f91742f71730080df6e61725970e11b10dc0030b02aa01b6930dd2ad01715d00893308b3560cf1b300a05b00c9870414ba01a4b00074ab01f4a301949b0012090040af0027f00009db1240003f33012a82a62a42a20b000520703c2030132010121ff0111fd0101fb00f20506d5ea00649b0012090047f00009db12400044635235034e34c34a0b10090e600520703c2030132010121ff0111fd0101fb00f20506d5ea0060b00030ad02573e02e44a1710ab02f75b0274670535b707159a0843560cf4ba01a49f01849b0012090040af0027f00009db1240006eb44634c34a1a90570090e000915908d15707015506f15306e5420b10040160030b06930dd2ad01715d00800701d15b03f0009323f32ab0080df00915b0fc15908d15707015506f15306e5420b10040160030b03f202200906d2040a65ea0060b00030ab03975101445d08c5ac0551a600b1af0de1a90e01ad0df1ab1706930dd0ad02d2ad01715d00800701d73a02693308b44603230002b5970e13560cf30302a1b300a9870414b000749b0010af0027f00009db1240002fe2fc2fa2f82f61b005d0de0dc0040160090fb00701d05c02c9330af9870410003011b10020dc16f2aa01b2a916e2a716d2a516c2a316b0006932ac0dd0a62060052030132010121ff0111fd0101fb00f5ea00649b0012090047f00009db1240002040b105d0a603259708a4470263f30ae73b02d5eb0ad0ac0032040db0b10dd77916a4851693551680ab1675d41667590464651654301645b41636d01284100dc2ad0170090fb3560cf4b80ac49b0010af0027f00009db1240009321b105d0050dc1622040052030132010121ff0111fd0101fb00f2070a65ea00649b0012090047f00009db124000778,
0x144f0243fb0993f707c3f505460a09874f04a74d0c15fb0447430215f304f5ef0435ed0420ac0030ab02f75b02746705a0b10061af0c01ad0bd70707b5eb0223f305b00904015d00800701d9330363560cf1b300a9870414ba01a4b00074af0494ad0bf4ab01f4a301949f01849d02049b0010af0027f00009db1240003002fd2051b005c05706d0341560095580be15b03f6a905f2aa01b2a71a01590ee1530882a319f1550ea2a519e69b19d5530f05450e969519c5470ec69719b2a907a6a30790090402ad01715d0089330360004094023fa3f63f400505c05c0020160050b154305b6930dd0090402ad01700701d9330360003f305b01b2ab03f2a90592a70582a50572a306715a00915908d15707015506f15306e0090402ad01715d00893303600054305b10c2f802b6fb0782fd0bd5aa05e1ac00b2ff10b2fb10a1af0736fc0755b409005600d1ab1262f70d91a71251a90e205d03245c01445e01e45b04b44f02444b02e44702646404675001c75203774f04a74302173f02573b02d7580db0ac0030ab02360305d6010152020052070282010d81ff0d71fd0d61fb0d30b108e73d0484490d04081093f408205905b20503630108b5970e11b10af0060813560cf30302a1b300a05b00c9870414b200e4b00074af0494a301949f01849b0012090040af0027f00009db12400093303606a1ae00b2fe02b1ad0522fd0972fb0bc2f90bb1ab1261a90e25a70866f70776ef0966eb09505d03245c01445e01e45703344f02444b02e44702675001c75203774b03174302173f02573b02d0ac0030ab02360305d6010152020052070282010d81ff0d71fd0d61fb0d32f70631a70650b108e6e903b59908373d0484490d05970e14081093f408220503630108b1b10af0060813560cf30302a1b300a9870414b200e4b00074ab01f4a301949f01849b0012090040af0027f00009db12400093305905b19a7221994830b86270b73000d52060053550ba05800d2030132010121ff0111fd0101fb00f73c08e05d0a65ea0060b006d0570de42e1982050ac3f510357f19700305c3f205b4110935440881520895430df5600ce15b04015d00805b00c9870414d60b649b0012090047f00009db1240009320090401025ec1012060052030132010121ff0111fd0101fb00f5ea0064490303560cf49d02049b0012090047f00009db12400073c2040b108e1965b50731ae00b1ad0525a70861ab1261a71251a90e205800d05d0325970e11b10dc7051003000d535510445c01445e01e45703344f02444b02e44903044702646404675001c75203774b03174302173f02573d03573b02d7580db0ac0030ab02360305d6010152020052070282010d81ff0d71fd0d61fb0d33560cf1b300a05b00c9870414b200e4b00074ab01f4a301949f01849d02049b0012090040af0027f00009db1240009324103f32040b005600206d06d0b00030ab03a60b03e4130ff0ad0425ec0542040d535509173d0484490d03f40403010b040808e5620fe5450fd3f205b5430fc2a90592a70582a50572a30675590473560cf4ba01a49d0200af0027f00009db12400093215b0090401081ae00b1ad0691a90681a70555ad0a35d31071ab0945af0b945f10645d0a76031056010891b10dc3000d54830b835502920600505800d2030132010121ff0111fd0101fb00f05d0a66270b75ea0060b012e73c0ad3f40405450b51580091550ae1570e00570de00305c2050ac3f205b4110935430df5600ce15d0083560cf1b300a05b00c9870414d60b64b200e4b000749b0012090047f00009db12400093215a1520090890de0560ad2050ac73d0484110934490d000305c5600ce40808e3f40403f205b15d0085590345450925430703560cf00093215a1570090e000b1ab0941ad0691a90681a70551af1081b10dc5af0b95ad0a35d31073000d545f10645d0a74830b835502920600505800d2030132010121ff0111fd0101fb00f05d0a66270b76031056010895ea0060b012e73c0ad0570de2050ac41109300305c5600ce3f40403f205b15d00854507454306f3560cf1b300a05b00c9870414d60b64b200e4b000749b0012090047f00009db12400093215a1550090ae0230aa0036010150ad02d20200573a,
0x11be6971bd5471bc2aa01b2a709c1560091551bb5571ba15912d2a907a2a50c96a30796a70c815312a0040160090402ad01715d00800701d9330360004064023f73f42a215a00206907b2fc02b2ff10b7061196fc0c745c0147500392fb1b92f91b82f70da5ad08546602775a02f05d0555b711b3560cf30302a9870414ba01a4b00077f00009db1240003001ab0ab0590391b72fa02b2f910f2ff11a2f70516fe0805af0e32fd07b70611946602745e01e05d05575a02f7520385b70713560cf30302a9870414ba01a4b200e7f00009db1240003001a90ab0590681161ae00b1ab0941ad0691a90681a70555b71145af1155ad08c46602745e01e45c01475a02f7520387500390aa0030b10065eb0222040d50ad02d35511873a0264460325970e11b11b63f305b9330363560cf1b300a9870414ba01a4b200e4b000749b0010af0027f00009db12400030005d05500b1b11171ab0941ad0691a90681a70551af1165af1155ad08c5b711405c00d05908140a05620400546602745e01e45c0142030152070282010d81ff0d71fd0d61fb0d305707075a02f7520386020507500396000233560cf1b300a05b00c9870414ba01a4b200e4b00072090047f00009db1240003010b00ab0811b573e02e44a0956ea0b33f61b45ee06f5ed1b33f50885fb0825f30814080602040052030152070282010d81ff0d71fd0d61fb0d36020506000233560cf4b200e4b000749f0182090047f00009db1240003010b00ab0590810e15961131b102c44603c05d0a62060052050222030132010121ff0111fd0101fb00f5ea0060b012e73c03044803b6e71126e808f3f305b3560cf98704149b0012090047f00009db1240004093f53010590881b24030726f707745703374b1113560cf4ab01f7f00009db1240005fb3012050ab0590821b174202444e0966ee1103fa1b03560cf4a30197f00009db1240005f33012050ab0590810a21ac00b1b102c3000701a90711a70c62fd07b2f705105d08c1af0621ab0855b605370605a6fe0645ac06646602745e01e45c01475a02f7520387500393560cf1b300a9870414ba01a4b200e4b00077f00009db1240000ab05707000b1ad0a21a90711a70c61af0621ab0855b60535ac06646602745c01475a02f7500391b10d23560cf1b300a9870414ba01a4b00077f00009db1240003002fc2f60ab05707001b2a904e2a308715800915504d15303d2a709b15b0471570342ab06c2a506b55a0616a807f55804c6aa07e00201600505c3f50543f707c40307d3fb09940a0564080602040052030152070282010d81ff0d71fd0d61fb0d30090402ad01715d00800701d9330363560cf2090049db1240006036015fa5f25ee5ec0b006f1af59d1ae1a600b1ad05e5ab0786fa10c6ec1ad44d1ac1a910f2f802b2fb10a7411ab1af0625ac0666fc0751ab12645c01445b04b44f02475001c74f04a7430210ac0030b10065eb02220406e73d04844910e6e90d14470455970e11b10d22fd06d0ab0233f305b3560cf30302a1b300a9870414b00074af0494a30194a11aa49b0010af0027f00009db1240006003002fe2f605c05704801b2a904e2a308715800915504d15303d2a709b15b0471570342ab06c2a506b55a0616a807f55804c6aa07e00201600505c3fb1a93f71a84081a74031a640a1a53f509175203775001c74b03174302173f0250ac0030ab02360305d6010152020052010d81ff0d71fd0d61fb0d32070290b108e3540d50090402ad01715d00800701d9330364b200e4b00074ab01f4a301949f0182090040af0027f00009db12400073c4463002fe2fc2f620406e00b1a71251a90e21ab12645e01e45c01475203775001c44f02444b02e60305d60101574302173f0252020050ac0032010d81ff0d71fd0d61fb0d32070290b108e3540d520506d1ad0bd0ab02f73d04875b02744910e46705a1b10d26e90d11af0c070707b9330363560cf1b300a9870414ba01a4b200e4b00074a301949f0182090040af0027f00009db1240003002fd2f605c05706d00915b04715910d1570c515509a1530a855804c5620c400201600505c40806060001c75101445d1261aa00b1a91a41a71a35ab0786fa1a25a90c36f81a141203e45b04b4590c240307d,
0x140b3001ac1aa05902a0a105800d0570535b711b59e0a005b00c98704100046744e1ab05c05a06040904c55903415600915b11e15504d15303d55a06140a09e6fe08045e01e75203760306f60006c5af09d5ad0621ae00b1a70651a90841ab0a059908359b09f59f0a105800d1ad1271b102c05d0682fd0976f71c82fb0bc6ef1c72f90bb6eb1c62f70636e91c505705a2ff1c440307d3fb0993f707c3f50547070b246602745703344f02444b02e44903075a09874b0315fb0447430215f304f73f0255ef04373d0355ed0420ac0030ab03a0b100660b03e00202f1590505eb0223f305b15d0089330363560cf1b300a05b00c9870414ba01a4b200e4ab01f4a301949f01849d02049b0010af0027f00009db1240004123012050540a54080766fc0c745c01475001c0ac0030b10065eb0220ab0233f305b3560cf4b000749b0010af0027f00009db1240006005ac30120505906c0e11b108a59603244702673b02d0ac0030ab0810b10065eb0223000553f305b3560cf49b0010af0027f00009db1240002fe2fc2fa2f82f620505d0680805af09d05800d1ae00b05705a6ff09e1b102c7070b23000391a71251a90e245e01e75203760305640b07e6ab06c1ad1271ab12605d05045c01475001c60106040907f6a905f2aa01b2a70cb2a50cd46602745703344f02444b02e44903044702675a09874b03174302173f02573d03573b02d0ac0030ab03a60b03e4130c456310d0b100600202f5eb0222a904e2a30673f305b0090402ad0179330363560cf1b300a05b00c9870414ba01a4b200e4b00074ab01f4a301949f01849d02049b0010af0027f00009db1240002051590500e11b108a59603244702673b02d0ac0030ab0810b10065eb0223000553f305b3560cf49b0010af0027f00009db12400020515905d05000d05706405903b6ff0516e80632f60d21b003905d05505b00c98704100045f44a4484463001ac1aa0390c02fc02b2fb0a42f911d2f70d92ff06a1ae00b1a90e21a712505d05530302a1b300a98704100045f44a4484463001b01ac1aa03911c1560091550cc15312a3f507b15b0571590cd2a402f2a90392a70500040162a306700904015d00800701d93303600020500202f0a941203e60a03a0aa0030ad0435ee07c3f612b2a50cc56309a15400915312a3f507b0b10060040165eb02215b0581590cb15709c6b30aa2a30673f305b00904015d00800701d9330364ba01a49f01849b0010af0027f00009db1240002a72050020500091570c515509a5620a941203e60a03a0aa0030ad04415312a5fa07d3f507b0b10064020790040165eb02215b05915904e6b30ab6a207a2a30673f305b00904015d00800701d9330364ba01a4ab01f49b0010af0027f00009db1240002a92050020390512f602b6fe0802ff06a2fb0a42f911d5af09d1ae00b1a71c31b11c21ab0395a70861a90681ad12746602775a02f2fd0976f707745703374b11105800d05d05545e01e3010810570707520380aa0030ad0445fa07d40212d15800915505015708515312a0b10063f507b15b03f6ab06c6a905f5eb0220040162aa01b2a30673f305b0090402ad01715d00800701d9330363560cf30302a1b300a05b00c9870414ba01a4b200e4ab01f49b0010af0027f00009db1240002a82a62a420500202f12c3fb0995f304f0ac0030ab0236010600b10064090be5eb0220040165590343f305b00904000701d9330364b00074a301949b0010af0027f00009db1240006a82a620515700208505060305640b0f60aa0030ad0430b10065ee07c5eb0220040163f612b55b04d3f305b00904000701d9330364b200e49f01849b0010af0027f00009db1240006aa2a420515500205006715a0091590871570e51550e41530e700904015d0089330360002a306700915b0571590cd15711c1550cc2a401b2a907b2a70742ab0821530d40090402ad01715d0089330360003f52a220500507b0ca5450746951c115400915b0581590cb15709c00904015d0089330360003f52a71520050740b51580091570921550745440ca6951c015b03f00904015d0089330360003f52ab1520050820091570921550745440ca6951bf15b05915904e00904015d0089330360003f52a915200507b,
0x11a712544903073d03515312a1ab12645c0141af0731a90e245b04b4590c245703344f02444b02e75001c5b409045e01e46404674f04a74d0c174b03174302173f02560101505600d7520227580db0ac0032020050590280ab0812010d81ff0d71fd0d61fb0d30b10065eb00f2070271b102c00401644702330000e00301020501a2a30670090402ad01715d00800701d9330363560cf1b300a05b00c9870414b00074af0494ad0bf4ab01f4a301949f01849d02049b0012090040af0027f00009db1240003f415a05c00804e2a801b2a506b15800915504d15303d6aa07e55a0612a709b15b04740a09e2ab05f6a807f15703455804c6fe0644080766fc07545c01475001c45e01e60101505600d7520220ac0032020050590280ab0812010d81ff0d71fd0d61fb0d30b10065eb00f20702730000e44702320501a2a30670090402ad01715d0089330363560cf05b00c9870414b000749b0012090040af0027f00009db12400005c0030100132020052010121ff0111fd0101fb00f20501a2090049db1240005eb20600f04e2a801b1580092a506b15504d15303d2ab05f2a709b15b0471570346aa07e55a0616a807f55804c00201600505c40a09e6fe0804080766fc0c73f508f5af09d5ad0623fb1103f70b36e903b4030726f70771ae00b1ad05e5ab11f6ef0966eb0951ab1261a71251a90e245c01445b04b45703344f02444b02e44903045e01e75001c74f04a74b03174302173f02573d0356010157520220ac0032020050ab0811b102c20702730000e4470232010d81ff0d71fd0d61fb0d320501a2a30670090402ad01715d00800701d9330363560cf1b300a9870414b00074af0494ab01f4a301949f01849d0202090040af0027f00009db1240000b005c0590280280b10065eb03c3560cf49b0017f00009db1240004462070271136e711205800d0570455970e11b102c30000e3f305b05b00c98704100044705c0230380aa02275301e45f02320702905800d0570273540d520501a9330363560cf05b00c9870414b200e7f00009db12400030005c00e0236010152020050aa0032010d81ff0d71fd0d61fb0d30b108e73d02a0ad02b7521cc2070293540d520501a9330363560cf4b00072090040af0027f00009db12400045f3000590230391ab12645c01475001c6010151ad05e2020055ab11f2010d81ff0d71fd0d61fb0d320702945b04b44f02444b02e0b108e44903044702605d0553540d574f04a74302173f02573d03573b02d20501a9330363560cf4b00074af0494a301949f01849d02049b0012090047f00009db12400045f3000ad05902b0052030132010121ff0111fd0101fb00f5ea0060b012e3f40ba20702920501a3560cf49b0012090047f00009db12400075373d35502a0052010121ff0111fd0101fb00f5ea0060b012e3f40ba73c06e2030156000482fd06d2ff11a2f705144702673b1186fe06445e01e7520220ab0702070293540d520501a3f305b9330363560cf49b0012090047f00009db12400030005c0570270052030132010121ff0111fd0101fb00f5ea0060b002220501a49b0012090047f00009db1240007522060aa02205d6020372020050ac0032010d81ff0d71fd0d61fb0d320501a4b200e2090040af0027f00009db1240007522060b00aa0220c515600915509a1530a815b03f2aa01b2a90ab2a70aa2a51cb5620c46b21ca00202f15905041201a2a30670090402ad01715d00893303600020501a0711a800b1a70c61b11c95b60531af0625ac06640904c55903415600915b11e05600d05902a45c01475001c60106f15504d15303d55a06140a05660203775301e45f0391ad1271ab05a4660275fb0445f304f5ef0435ed04275a09845703344f02444b02e44903044702674b03174302173f02573d03573b02d0ac0030ab03a05d0553010540b10065eb02260b03e00202f1590503f305b15d0089330363560cf1b300a05b00c9870414ba01a4b200e4b00074ab01f4a301949f01849d02049b0010af0027f00009db12400041220501a06a2fe02b1ae00b1b11171a70651a90842fd0972fb0bc2f90bb2f70635af0b959908359b09f05d0556f70776ef0966eb0956e903b30302a1b300a98704100045e45644e44a448,
0x10e11b108a59603244702673b02d0ac0030ab0813000550b10a605c00420501a3f305b3560cf49b0010af0027f00009db12400000000e30100400005c00401b2ab0822a70742a50c91531ce2a907a6a70c85551236a30794071224051214030726fb0786f90c36f70b45aa05e5a81205a60521ac00b1ab12645c0141af0731a90e21a712545b04b4590c245703344f02444b02e75001c5b409045e01e46404674f04a74d0c174b03174302173f02560101544903005600d7520227580db0ac00320200573d12e0590280ab0812010d81ff0d71fd0d61fb0d30b10065eb00f0040162070273f400800301044702315b0091b102c20501a2a30670090402ad01700701d9330363560cf1b300a05b00c9870414b00074af0494ad0bf4ab01f4a301949f01849b0012090040af0027f00009db12400030105c00403f2aa01b2a90592a70582a50572a30670090402ad01793303600015b05c00905f6a80be2aa01b2a709c55903415600940807615512b1591cd3f70696fc0752a50c92a907a6a70c85551236a30794071224051214030726fb0786f90c36f70b45aa05e5a81205a60521ac00b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294965248 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294965248) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294965248 12 c_Sw_m5s3_4294965248 (by decide +kernel)

theorem lb_m5s3_4294965248 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294965248 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294965248 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294965248

def f_2 (x : Fin 5 → Bool) : Bool := (4293980160 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4293980160

def f_3 (x : Fin 5 → Bool) : Bool := (4294769664 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294769664

def f_1 (x : Fin 6 → Bool) : Bool := (18446743803122417664 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨1, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨1, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨1, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨1, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨1, by omega⟩ ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294506496 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294506496

def f_6 (x : Fin 5 → Bool) : Bool := (4294965248 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294965248

def f_4 (x : Fin 6 → Bool) : Bool := (18446743983511044096 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_4 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938428211646664980629028864 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (33 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (22 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (22 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [10, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_98828__k8

theorem PEqualNP.Outside.V_meta_98828__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938428211646664980629028864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938428211646664980629028864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_98828__k8.upper, PEqualNP.Outside.V_meta_98828__k8.lower_0⟩
