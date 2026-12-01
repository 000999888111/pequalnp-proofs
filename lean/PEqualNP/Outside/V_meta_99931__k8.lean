import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_99931__k8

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

def f_m5s3_4294962880 (x : Fin 5 → Bool) : Bool := (4294962880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294962880 : List ℕ := [0x169a24ac660000000000000000000000000005e80000007d00000000000000000059c00005f0000000003e000008d00000000000000008c80000000000000008140600ff7f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cd000000000000000000000000000000000000000000000000000000000000000000000000000000000a380000002f248b65a48800010a0000000009b000000000000e26d000000000000000000000000000838000000000000000000026a00002d800000000000000000000009f4f4000000002ae941f8f87a3c1d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6000025800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9000000000000000000000000000000000000001d80000000000000a9000002895001ecf500000000000000000000000000000000013894800000000002a2000006d54f700001e8000000000000000000000000000002400000005400000000000000000000000000000000001880000000029c000000000e800000000000530000150483500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013545b85bc000000000000000000000000000000000000000000000000000000000000000015fb8800000000000000000000000000000000000002860093000de99421a4a2000000000b1000000000938022a00000000000638006c422a9506a0000000000000000000000000000034000000000000000000000000000000000000160000000000000000000fa000032106b057204f80090c823f1e8e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a134000000000000000000000000000000000000000000000000000000000000000000000000000000000136009faed988f0000000000000000000000000005a80001135cae266000000000000000000008880000000000000000000000000043c000000000000086801148c6322c9a090e87854130c80c0c15,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ae00003680155000028c0000000000000000000000000000000000000000000000000000000000000000000000bb61b9000000000000000000000000000000000000000016ba212c000021801ac00320dc0000000015eb200000012400002300000000000029800004c6935400522080000000000000000000000000000104670000000000000001660000000000000000004015c00000000000000045cfc00000000020738022c0000002a895000000000ac56400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033800000000292000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001484e43000009a0024600358000000000021600000000103000000000910026e005b80000bc00314002e000000000000000000000000000000021312000000000000000000000000000000000000834400000000000000000021c0000000003874500000000000e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e0000000000000000000000000000000000000000000009800000000000000000000084013100001e2ef000011a009900000f30000000000032c012c00000000000000001a004b548f200001da00000000000000000000000007200978000000780000000b28000000000000000000008a00980000000003b800002e00256000000000007600060009700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d900000000000000000000000000000000000000000000000000000000000000000000004e470000000000000000000000000000000000b50000000001c0880032be400008d80000fb000000000004700000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d35e000000000000000000000000000000000000000000000000000000000000168ae800000000000000000000016c000000000b6800016e000000000000000000ae00000000000000000000000000000000000000000000000000000000000009e55a4a00000000000000000000b100000000000000008a2e9106c94000000000000000000002733a9da813e9e4e83c1c0d0602c1400000000000000000000000000000000000000000000000003117ec060b09860000000a07bb02b558ab6d9fcf4d83c8000000000000000391b90e863550611045a0020ab368a14b2a250a8c10fd7e38cf00714808000071070240500001ca1f0b050000073004002300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a00000000000000000000000000000000000000000000000000002b00000000000000000000000007500000000000000220000000000030000000000324000000001c20400001c0df0000000000000030000037ac60000000001700001ba2200001b81074ba9d632000000000000000093000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029e00005280000001dd9e00000000000000000000000000000000000000000000000000000000000000000000008ca5000000000000000000000000000000000097000000000add38000013800000019928000000000c200000000000000019400000000000a6800002600000002416800000000000000000000000000000682ca60000000000000164000000000000000000200969600000000000001249f5a000000063720005e62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294962880 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294962880

def c_Sw_m5s3_4294962880 : List ℕ := [0x12fb0646f204b6f80426ef0816eb07f0580050570402f904f5a906e5a30351ae0122ad01e15d0150070131a70821ab0a61a90a51ad0a79330802f70a430301b1b301105b00498707700045945645545344e44a4484463542041b005c0ae1130080140050bb54f11200302d00069e3ff2a81590060dd1110040140090b954a1100003fa2a61570060020b910f00401400908754610e0003f62a415500600208710d00401400906b54410c0003f42a215300600206b10b5540ba1580181570b915306b15508700801400510a6a210900302d15d01500701315b06d69f06c0009324054023ff2a92a62a42a20dc0b654e0b815601815306b15508700801400510815910769a10600306a15d01500701315b0866a505a0009324053ff3fa2a72a42a20b60181550b715306b54f0b600801400510515710415910300306a15d01500701315b0856a50596960b50009324053ff3f62a52a20af1020080585500b415201815508415d01515b0691590b31570b20009324013ff3f42a30ad1012aa01d2a91002a70ff2a50fe2a30fd0006d02ac0a80050590b10570405a60b05a304105b0049870770004564531ad05c0a70050570360590665a908359e06705b00498707700045944e1ab05c0a60050570360590565a906859a05705b00498707700045944a1a905c0a500505704005907d5a303459807c05b0049870770004534481a705c0820121af0351ad0411a70341ab0671a90575a204b59f06659b0560580050570516f30552fe01c2fd0a72fb0a62f90a53010fc05d01f2f70a459707b1b10fb30301b1b301105b00498707700093345945645344e44a4484460800821ae0121ad0af1ab0ad1a90801a707b1b30119870770005971b007b0121af0821ad0af1a707b1ab0541a905359601f5a305205c0050590ae6f60fa0570516f30651b301105b0049870770004564534462fd2fa2f82f61b00a70121af0821ab0ad1a90801a705059601f5a904a05c0050590816ee0f90570631ad0ac6f90641b301105b00498707700045944e4462fb2f82f61b00a60121a90801a705059601f5a904a05c0050570636f90f805907f6ea0f71af04f1ad0ab1ab07e1b301105b00498707700045944a4462f92f61b00a500505704005907d05d01f5a303459807c59707b1a60121af07a1ad0aa1ab0791a90781b301105b0049870770004534484462f71b00a40a46020a80ac0020ab02c5f70f64b302a4a60030af0017f00009db0db0002010b00a30f55fc0490aa0020ad02b5f20a74ac0104a30170af0017f00009db0db0001ff0b00a20f45fc0490aa0020ad0245ee0a64ac01049f0160af0017f00009db0db0001fd0b00a10f35f602c0aa0020ad04e5ec0a54a600349d0210af0017f00009db0db0001fb0b00a00292030a92010a81ff0a71fd0a61fb0a55f60256030a45f302b5ef0245ed04e0ac0020ab0237470a33520083550a20b10625eb0e03510df34f0de34d0dd34b0dc3570a12070a02050079320774b302a4a60034a301749f01649d02149b00f3590062090280af0017f00009db0db00098707702920303e20103d1ff03c1fd03b1fb03a6290310b00020ab0237470a33520083550a22050073510df34f0de34d0dd34b0dc3570a12070a09320770ad0614d80224a600349b00f3590062090280af0017f00009db0db0009875eb0e002920303e20103d1ff03c1fd03b1fb03a6290310b00020ad06074a0f20ab0237470f120709f20500c4d80224ab05f4a60032090280af0017f00009db0db0009873510df02920303e20103d1ff03c1fd03b1fb03a6290310b00020ab03274d0f00ad0337420ef20709e20500b4d80224ac0104a30172090280af0017f00009db0db00098734f0de02920303e20103d1ff03c1fd03b1fb03a6290310b00020ab03274d0ee0ad03f73e0ed20709d20500a4d80224ac01049f0162090280af0017f00009db0db00098734d0dd02920303e20103d1ff03c1fd03b1fb03a6290310b00020ab0237470ec0ad04873c0eb20709c2050094d80224a600349d0212090280af0017f00009db0db00098734b0dc0ea7ed0e97ef0e83f20e74460e60060e505a0e47f100f49a0e39320779860e20ae0e17f30e07eb0df7e90de7e70dd7e50dc7e30db0009db0db,
0x15630cf15408515709d15b0692ab05d2a705a2a50592ad01e0070139330074ba03949f0160af0017f00009db0db0006a53ff2050b000802d06d2a801d2a30692ad01e2ab05d2a705a2a50590009326a515b0690b93fb0475f302b0ac0020ab0ce60b0954130cd00401400302d6b30cc69f06c2a801d2a30b25631412ad01e0070132ab05d2a705a2a50599330074ba0394a30170af0017f00009db0db0006a53ff2051570b000809d0b31580181530582a208515d0159330070006a53ff20515a1561540b000808508515201815914000302d69f06c2a801d2ad01e15d0150070139330072ab05d2a705a2a50590006a53ff2a220515a1561540b000808501815908b15304c54213f69309d2ab07015b13e00401400306a1570cb15508e5540890090944300934040273fe01a6280925fc0495f602c5800de0aa0022ad01e15d0150070130ad0619330072a90912a30905ea08f4d80224ac0104a600349b00f0af0017f00009db0db0006a43f32050b006a13d2a601d2a513c0006932ac2aa2a82a209d0dd15801815308500302d69f07015d0150070139330070003ff2ab2a82a220515a1561540b000807013b20602920303e20103d1ff03c1fd03b1fb03a6290310b00804d80222090287f00009db0db00020405d09c13a35200835109f35513934f09e34d09d34b09c3571382060803590069db0db0002040b00800c71b007b0005973f20a107205c0a04540ca4520197480c97460255f91375f701a4011363ff02d0020874580203f703044702f74c0265ef02473b02e0ac0020ab0495fd0273560084050892a50b535500e93300734b00934d00a34f00b35100c35300d55508e6a505d6a113569f0706971344ac0104a80c84a600349f01649b00f3590060af0017f00009db0db0002ab2051550b000800607201c30106f2ff0432fd04d2fb08d6f80426ff05c0580050570402f904f5a906e5a30351ae0121ad0a71a90a51ab0a62f70a41a708245802045708c45f04644f03844b04444905b44702f74c02674b06075304574303373f03f73d04873b02e0ac0020ab0493560085fd02735500e34b00934d00a34f00b35100c35300d1b108630301b1b301105b0049870774b302a4ac0104ab05f4a301749f01649d02149b00f3590060af0017f00009db0db0004534042050b005c0a013300401400306a0006a45544050080060890c330001c2f70c22f90c12fb0c02fd0bf2ff0be30301b9870770001b105c0860bb54f1323fe01a5f602c0aa0020ad04e5ec0730040143f406b4a600349d0210af0017f00009db0db00069e2a22051530b00080060020850712aa01d2a70862a50850090375430892ad01e2a906d2a30690009323f215b07103700807154308915a01815306b1550871570b91590dd00302d69f0702aa01d2a90dc2a70b62a50af2a30ad4031314041303f712f3fb12e3f312d3fe12c40012b3f512a3540ae05d0722ad01e15d01500701393308045802074c0265fd1294540ca7480c95f912845201945708c44f03844b04444905b44702f74602574b06074303373f03f73d04873b02e0ac0020ab02c5f70a92020292010a31ff0a21fd0a11fb0a03561279870774ac0104ab05f4a80c84a60034a301749f01649d02149b00f2090280af0017f00009db0db0002062040b008001d2ab0712a906d2a70862a50852a306915a0181530b41590724011261550b71570b84051250091245a51233f20c73ff0c61b007b2ad01e15d0150070135a30525a904a59601f00093245945545344605d0721220040140030725540ba54308b0004043f31590080060720c454e0b80040140030725430c50003fe3f31570080060b80b754f0c400401400307254308a0003fe3f31550080060b71215500b400401400307254304c0004003f31530080060b412015a01815911f15711e15511d15311c00058015c0de01c3010c32f70c22f90c12fb0c02fd0bf2ff0be1b00ae30301b98707700045945645545344e44a44844635420405c0ae03700807154308915a01815508715306b1570b91590dd00302d69f0702aa01d2a90dc2a70b62a50af2a30ad40011b40311a3f51193f31186f41176f70ae6e91166e71155a51143f70bd3fb0bc3fe08840406f30001c2fd0652ff043,
0x101749f0163590060af0017f00009db0db0005a330102c0886f20514520197460255f701a3ff0494040275fc02674d02045903105600505d01f44f0383fb04744b0443f703044702f7430335f302b73f03f5ef02473b02e0ac0020ab02d1af0351ad0411a70345a20295970a115b0713f302235600835500e0b101493300734b00934d00a34f00b35100c35300d20402805b0049870774ac0104a60034a301749f01649b00f3590060af0017f00009db0db0003010580290050570360590565a906859a0571a80121b10861ab0a61b301105b00498707700045944e44a1ae1ac1a605c0310121ab0831a90685a80360560051b108605d0524580204520191af0351ad0411a703474c03274602335600835500e0b101434b00934d00a34f00b35100c35300d2040281b301105b0049870774ac0104a60033590067f00009db0db0005a30ab05802d0c61b00121af0991ad0981a70505b70d65a904a46605e4580203fe01a75a07674c0325f602c0aa0020ad02e73a02f44601f05c0050570291ab0541a90535970a13f302235600835500e0b101434b00934d00a34f00b35100c35300d2040281b301105b0049870774ba0394ac0104a600349b00f3590060af0017f00009db0db0005a230105802906f6f806345802074c0265fd0274050493fe01a3fb0473f70305f60255f302b5ef0240ac0020ab02374701945304015b0713f302235600835500e0b101493300734b00934d00a34f00b35100c35300d2040284ac0104a60034a301749f0163590060af0017f00009db0db0005a230105702909443009300802d6280923fe01a5f602c0aa0020ad0615ea08f6a406a0b10145800de15d0159330072040284d80224a600349b00f0af0017f00009db0db0003f30220140031580051574311560091556290316d00a85800de2ad01e15d0150070139330072040284d80227f00009db0db0000b10141545b60991ae0121ad0981a70501ab0541a90535a90d55a30d405800505715346715245915145315044614f20602920303e20103d1ff03c1fd03b1fb03a60b14e5fd14d5f714c5ea06259707b6290310b00801b108605d09c1b301105b0049870774d80224ba0394ac0104a600349b00f2090287f00009db0db0002040280020ad0260ab03274d0204590426f906f5fd02740505a3f705d3fb05f0b10625eb0d34ac01049b00f0af0017f00009db0db0005a85a23f235730120505906008144f03874314b6ee0bc0aa0020ad02b5f20474a30170af0017f00009db0db0003fb3573012050b005905f07f44b04473f14a6ea0bd0aa0020ad0245ee03049f0160af0017f00009db0db0003f73573012050b005905d0257470190ac00245304b0ab02c6f30885f701a3ff0490b106215b0715eb0d39330074a600349b00f0af0017f00009db0db0005a24053fa3f63f235730120505905a08b1580181570c515508a15304c5420373f308f5eb0610ac0020ab0926290934310940080495800de15d0154d802249b00f0af0017f00009db0db0009324053ff3fa3f620515a0b00490702aa01d2a70b62a50af1570cb1550492a90912a30905540892ad01e0070136a502d0009324053ff3fa3f620515a0b000804901c2ff0433010d22fd04d2fb08d6f80426f30d16ff05c0580050570362f904f2f707a5a906e1ae0121ad05a46605e75a14960b0954131481a705945a09774e0965ff07540714745708c1a90a500208774b0606a71463fe01a5f60257470194530a01b10861ab0a605d01f45802045f04644f03844b0443f703044905b44702f74c02675304574303373f03f5ef02473d04873b02e0ac0020ab0492a601d2ab0725630cf5fd02740508955508e3560082a50d02ad01e0070135970a135500e93300734b00934d00a34f00b35100c35300d3f306a2a90912a309030301b1b301105b0049870774ba0394b302a4ae0744ac0104ab05f4a60034a301749f01649d02149b00f3590060af0017f00009db0db0006a42051550b00080491450560050590b15b71445a60b005b0049870770004674561ad05c05a14305600505907d5ab14259807c05b00498707700045b4481a705c0590ce60b0954130cd0aa0020ad0245ee0303f608700401400302d6b30cc69f06c2a801d2a3084,
0x10049870774b302a4ac0104a60034a301749f0163590060af0017f00009db0db00005c0040d87060d92fc01c2ff04346605e6f804275a0760580050570360aa0020ad03374203844e0a65b716f5a90832fb0da2f907e2f70791aa0121a90131b10861af0351ad0411a70345a202c30102935600835500e0b101434b00934d00a34f00b35100c35300d20402830301b1b301105b0049870774ba0394a30173590060af0017f00009db0db00045905c01505c45f0467530450ac0020ab07675b05e4670d97070d86fe04d2fc01c2fb0642ff0436f804205800505703645802074c0132f90d72f70785b716e5a906830102935600835500e0b101434b00934d00a34f00b35100c35300d20402830301b05b0049870774ba0394b302a3590060af0017f00009db0db0001a905c0130d02a401d0090372a716d2a916c2ab16b2a308454308a1540181530134060755fe09674f09745b16a6fb1692fa01c2fd0652ff0556f205105600505905644b0443f507373f03f5ed04e15916815716759a0574520197460255f701a3ff0494040273fb0473f70305fc0265f302b5ef0240ac0022f90d72f70781b10860ab03230102915b0713f302235600835500e0b10142ad01e15d01593300734b00934d00a34f00b35100c35300d20402830301b05b0049870774ae0744ac0104a60034a301749f01649d0213590060af0017f00009db0db00074c1a905c01309b00206b2a305855709a00903754304c3f30220070139330072040280004073f41530131662f801c2f70a42fb08d2ff0556f204b6ed16544d16444905b2fd04d6ff05c05800505704074116373d0484520197460255f701a1b10863ff04905d01f40402745f0463fb0473f703044702f5fc0267530455f302b5ef02473b02e0ac0020ab03274d02045902c3010295970a115b0713f302235600835500e0b101493300734b00934d00a34f00b35100c35300d20402830301b05b0049870774b302a4ac0104a60034a30174a116249f01649d02149b00f3590060af0017f00009db0db0005a202c0991ae0121ad0981a70505b70d61b11615a904a1ab0541a905346605e75a0760aa0020ad02e73a02f44601f05c02c3010295970a13f302235600835500e0b101434b00934d00a34f00b35100c35300d2040281b30119870774ba03949b00f3590060af0017f00009db0db0005a245902c0020ad0450ab02375204674701945e05c45304b6fe04d6f30652fc01c2f904f2f707a2ff0432fb0646f80420580050570365a906e1ae0121ad02d1a702c1ab0541a90531b108630102935600835500e0b101434b00934d00a34f00b35100c35300d20402830301b1b301105b0049870774b302a4a60033590060af0017f00009db0db0005a245905c02c16045f0467530450ac0020ab02374701945304b0580050570636f90436f30552fe01c2fd15f2fb0ac2f90ab2f70aa5ae15e30102935600835500e0b101434b00934d00a34f00b35100c35300d20402830301b05b0049870774b302a4a60033590060af0017f00009db0db0005a24591ad05c02d09b00206b4060753f50735fe0965ed04e0ac0020ab02374701945308274f09745b05944905b73d02c2a305800903755709a54304c15201815915d15715c15515b1b108630102915b0713f302235600835500e0b101415d01500701393300734b00934d00a34f00b35100c35300d2040284ae0744a600349d0213590060af0017f00009db0db0001a705c02c15a5ff07540709b00206b3f50735ed1592a30580090370aa00255709a54304c0ad0483f30220b10140070139330072040284ae07449d0210af0017f00009db0db00073d15302c0d26f30d13fe01a5f60250ac0020ab0237470194530a040505a05d04a4580d55a80603fb05f3f705d0580295a302c3f302235600835500e0b101434b00934d00a34f00b35100c35300d2040284a60033590060af0017f00009db0db0003010290121ab0671a905759f06659b05644f03844b04474303373f03f0ac0020ab02c5f701a3ff0494040a01b108605d0524520d43fb05f3f705d0580291af0351ad0411a703415b0713f302235600835500e0b101493300734b00934d00a34f00b35100c35300d2040281b30119870774a60034a3,
0x10020ab0230ad02e74701973a02f45305244601f05c0045a202c5970a13f302235600835500e0b101434b00934d00a34f00b35100c35300d2040284a600349b00f3590060af0017f00009db0db0000000552fe01c6f20512fd04d4520197460256ff1715f701a0560053ff04905906640402745f04644f0383fb0473f70305fc0267530457430335f302b5ef0240ac0020ab0322fb0da2f907e2f70795ae17059e06774d0201aa0124590151a90131b10861af0351ad0411a70345a202c30102915b0713f302235600835500e0b101493300734b00934d00a34f00b35100c35300d20402830301b1b301105b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294962880 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294962880) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294962880 12 c_Sw_m5s3_4294962880 (by decide +kernel)

theorem lb_m5s3_4294962880 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294962880 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294962880 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294962880

def f_m5s3_4294962912 (x : Fin 5 → Bool) : Bool := (4294962912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294962912 : List ℕ := [0x1bd2b99a000000000007f2bd46a20048800009e00000009180000000000000000000000009e80000000048400009f00000000000000002a800000000000000096cb2572a948000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172b6db000000000000000000000000000000000000000000000000bb00000000000000000000000000000000000021ae0d0917e000012f000000000000000000000016b710000000002b37c012e0000000006d80000000000000000000000000035400000000000000000000000000000002d8011a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000458000000000000000000000000000000000000000000005bc0000000000000ac802ba37a60023e000000000007800000c20000000000000000000000000000000000000010a9600000023a0000000003861c80011e0000000007e80000006080000000000000000000000000000000004400000000030000000000166000000000005f800006f12da03a1c17184360000000e2602f978ba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bc005ce06ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000760015b5a339e9960000000007e000000000000000000000000000a4800a6a4ae56cf600a5000d2cf003380000000000000528000000000000000000000000000000000001f00000005900000000024e000052248cc509d8ea00a1d0a83409f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001794900168000000000000000000000000000000000000000000000005b8000000000000000000000000000000000bc385de6c00000015700000000000000000000000006d00368d600004e1bd746900000009b0000000000000000000000000004d0000000000000099001605958960ae200885828080600c0c0b,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000003d4000000601740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000032df400003ba9c000000000c87f000000000000000000000000000758000066bd800000026d180000353fc00002894800000000194a6000000000000000000000000000000000000641f4000000002c600004ea500000000004988000a80000000e0000000000004723c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ec0000000010c0000000000000000000000000000000000000000000000000000000000000000000002e756810000000000000000000000000000000000000000000004c400f1770028a0055a1c00000000261580000000000000000000000000006c80001540051000b637350000071001d4001e000000000001bb370000000000000000000000000000000000006c4d400000000000000000266000000000314a8000000000010a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016b0000000000000000008008800ed000022e00000006800a78000119000000000000000000000000000000020621005380000c1e0a2c00390a801538e4600047000007e00a800000005e8022a00000000000000000000000006600a88000000002f228001f002a400000000000898006400a68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fc00f6b3d980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be20cf2004fbdc00009d8000078000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ec0000000000000000000000000000000000000000000000000000000000002ea0000000000000000000000000000000000000000000000000000000000002c48ca38000000000012e460000000000000000000000272e05620564e3000000000000000000b0bcde89b4ca612c361a8a04e2d1300000000000000000000000000000000000000000000000000e472b99cee874930c64b25121f2c963a75f09e4e0018ac6000000000000010882552a501706e35da1016b2a2aad169c697d1b04c9a4b0c4987c2402000021610038140000870381418bb80128010008c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac0000000000000000000000000000000000000000000000000002240000000000000000000000003e80000000000000078000000000002e000000000000000000000004c000000000010a068000109840003c000041c0000000000015000020c19000020a048943e222400000000000000017e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000003c8b40000000000000000000000000000000000000000000000000000000000000000000000008a00000000000000000000000000000000000000000016ab757c00002080000004d14000000000052740000000000000000000000000000000000400000000456200000001800000001d13c0000000005e730000000000000000000000000000000000001d9380000000000000000b0c40000000001a868007a39b480000000000000002e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294962912 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294962912

def c_Sw_m5s3_4294962912 : List ℕ := [0x110869d0552aa0152a91072a70d32a51062a31053f513d3f713c3fb13b40313a6e91396eb0c76ef0c94040823fc0ae3f30543fe0ad6f80646f00696f70636e70536f20650580050570515a90ac5a30525a10681ae0073000e22ad00d15d0090070171ad0c11ab0c01a90bf1a70a09330751b300605b00498709200045945645345144e44a4484463542041b005c0c713800800a0050e154d13700303b00069c3fd2a815900610813600400a0090df54a1350003fa2a61570060020df13400400a0090ab5461330003f62a41550060020ab13200400a0090805441310003f42a21530060020801305540e015800b1570df1550ab15308000800a00512f6a212e00303b15d00900701715b08169d0de0009324054023fd2a92a62a42a21070d354c0dd15600b1550ab15308000800a0030aa0050dc15d00900701715b0a91590db6a506769a0da0009324053fd3fa2a72a42a20d300b1550d915308054f0d800800a00303b69d12d0050d715d00900701715b0a81590d61570d56960d40009323ff3fd3f62a52a21060d30080d254c0d115200b1570a71550d015d00915b07f1590cf0009323ff3fd3f42a310512c2aa0152a912b2a712a2a51292a31280006d02ac0cb00505907e0570515a607d5a10ce05b0049870920004564511ad05c0c10050570a60590a55a906659e0a405b00498709200045944e1ab05c0c000505705105907c5a10cd59a07b05b00498709200045144a1a905c0bf12759812605800505704c5a307a05b0049870920004534481a705c0a00071ad0a31a707a1ab0661a90795a20655a80640580050570501af04b6f90786f30cc6f10a22fe0102fd1052fb0c12f90c02f70bf30112505d0485970741b112430300f1b300605b00498709200093345945645345144e44a4484460751231ae0071ad0cb1ab0a01a90751a70741b30069870920005971b00740071ad0cb1ab0a01a90751a707459604805c0050590630570501af0626f60776f10a11b300605b0049870920004564514462fd2fa2f82f61b01050071ab0a01a90751a70ca5960485a909f05c0050590c96ee1220570761af04a1ad0c86f909e1b300605b00498709200045944e4462fb2f82f61b00c10071a90751a707459604805c0050570506f11210590c76ea1201af0491ad0c61ab09d1b300605b00498709200045144a4462f92f61b00c004805c0c55970741a60071af0471ad09c1ab09b1a90c41b30069870920004534484462f71b00bf0c15fb0730ac0020ab04e5f511f4ab0164a400c0af0017f00009db1040002010b00be11e5fc04f0aa0020ad0725f20c04ac00e4a301d0af0017f00009db1040001ff0b00bd11d5f404e0aa0020ad04d5ee0bf4a400c49f0140af0017f00009db1040001fd0b00bc11c5f60c30aa0020ad0615ec0be4a601249d0180af0017f00009db1040001fb0b00bb0132030c22010c11ff0c01fd0bf1fb0be5f402f5fb0735f30725ef04d5ed0610ac0020ab03974511b35201f35511a0b10195eb10735110634f0bc34d0bb34b1053571192070bd2050089320924ab0164a400c4a301d49f01449d01849b00335901e2090110af0017f00009db1040009870920082040132070bd93209220301c20101b1ff02d1fd0601fb01a2090119db1040009875eb10701320301c20101b1fb01a1fd0451ff0965ea0190b00020ad02874a1180ab03974511734f0bc34d0bb20709a2050274ab0164a400c49b0032090110af0017f00009db10400098735110601320301c20101b1ff02d1fb01a1fd0455ea0190b00020ab09974d1160ad02e7420bc34d0bb2070982050264ac00e4a301d49b0032090110af0017f00009db10400098734f0bc01320301c20101b1ff02d1fd0601fb01a5ea0190b00020ad03a73e0bb0ab03920709720502c7450464a400c49f01449b0032090110af0017f00009db10400098734d0bb01320301c20101b1fb01a1ff0961fd0455ea0190b00020ab04474711534f0bc74311434d0bb73f1130ad02b73c1122070952050254a601249d01849b0032090110af0017f00009db10400098734b1051117ee11044610f7ed10e05a10d7f100349a10c3f209400609393209298610b0ae10a7f31097eb1087e91077e71067e51057e31040009db104,
0x10230b00020ad03c73a0313560b12071586d00cb5800c92ad00d15d0090ab04f9330085fd0360070f09870924d80224ac00e49b0030af0017f00009db1040004594474042050a902145908474c04005c0bb5fd0364050aa45202074603f5f70413ff06d00200a0051574500294030ef44703174402f5fb07373b03c0ac0020ab04e5f50373fd10855215654f06c15800b1530a91550bc69d05535601f15d0092a90b735503534d02c34f02635102735303434b02593300815703b6a50424ac00e4ab0164a60124a400c49b00335901e0af0017f00009db1040002ab2a220515a0b000800605508405c0bb45202074603f5f70413ff0b545002974402f5f50373fd03b00200a00515545802140b08a44703174c04060308973b03c0ac0020ab04f5fd0364050af69f0b435601f35503534d02c34f02635102735303434b0259330936a504269d05555a0b65550ee4b30884ac00e4a60124a400c49b00335901e0af0017f00009db1040002ab2051570b000800603b08405c0bb45202045002974603f74402f5f70415f50373ff0b53fd03b0020ab2a51544580213f708744703174c0405ef04d73b03c0ac0020ab04f5fd03635601f4050af35503534d02c34f02635102735303434b0259330086a504269f0b469d05555506b4ac00e4a60124a400c49f01449b00335901e0af0017f00009db1040002ab2051550b00080060bc0646f90820580053000100570512ff04b2fd0622fb04a2f90492f70475a90ac5a10681ae0071ad0c11ab0c01a90bf1a70a045802145703344f03e44b03244903d74c04074b02874302e73f03a73d02b0ac0020ab04f35601f34d02c34f02635102735303434b0255fd0363550351b10a830300f1b300605b0049870924ac00e4ab0164a301d49f01449d01835901e0af0017f00009db1040004534514042050b005c0bb00a0030860050ed0006a45544050080060af0656f30ad0580053000100570512ff04b2fd0622fb04a2f90492f70475a30525a10681ae0071ad0c11ab0c01a90bf1a70a01b10a805d08445202045002945802145703344f03e44b03244903d44703174603f74402f74c04074b02874302e73f03a73d02b73b03c0ac0020ab0595f70415f50375fd03660b0433ff0b53fd03b4050aa41308500208035601f6a504269f0b469d05535503534d02c34f02635102735303434b0259330085630b330300f1b300605b0049870924ba02a4ac00e4ab0164a60124a400c4a301d49f01449d01849b00335901e0af0017f00009db1040002ab2a22051530b00080060a90e82f60102f90e72fb0e62fd0e52ff0e43010e330300f9870920001b105c0a80c35f70413ff1530aa0020ad0615ec0b23f408054f06a00400a4a601249d0180af0017f00009db10400069e2a22051530b00080060020800832aa0152a70a92a50a80090305430af2ad00d2a90812a307f0009323f215b0830300080835430af15a00b1570df1530801550ab15910800303b69d0552aa0152a91072a70d32a51062a31053fc1523f51513f71503fb14f40314e3fe14d3f314c4040ec3540c705d0842ad00d15d00900701793307545802174c0405fd14b45202074603f5f714a45002945703344f03e44b03244903d44703174402f74b02874302e73f03a73d02b73b03c0ac0020ab04e5f50c22020132010be1ff0bd1fd0bc1fb0bb3560b19870924ac00e4ab0164a60124a400c4a301d49f01449d01849b0032090110af0017f00009db1040002062040b00750152ab0832a90812a70a92a50a82a307f15a00b1530d11570dd1550d91590843fd1493ff1483f21470091465a11454050eb1b00742ad00d15d0090070175a909f5a30ea59604800093245945345144605d08414400400a0030845540e05430580004043f31590080060840e954c0dd00400a0030845430b00003fc3f31570080060dd14354e0d900400a0030845430570003fe3f31550080060d90d154d0e900400a0030845430560003fc3f31530080060d114215a00b15914115714015513f15313e00058015c0c90102f70e82f90e72fb0e62fd0e52ff0e43010e31b00c730300f98709200045945645345144e44a44844635420405c0c70300080835430af15a00b1570df1550ab15308000303b159,
0x11b10a805d02c0009323001a715a15815202707a1a60071ab0661a90791af0521ad0a31b10a805d02c1b30069870920005a95a30260050590fe0570766f00fd6f908205d02c05b0049870920004594504043fd3010170da2a60152a50d42ab05569b0dc6970d715b0833fb0fc3f70873f30245f30725ef04d5eb0380ac0020ab02600400a2a90b72a30fb0070176a50272ad00d0b103c9330084a301d49f01449b0030af0017f00009db10400020500800200a0e169d0de3fc0375f404e0aa0020ad04d5ee0873f60ab2a80152a30d054d17315402715b0312ab0422a70672a509000400a2ad00d0070170b103c9330084a400c49f0140af0017f00009db1040006a52050080020270812a80152a307f2ad00d2ab0422a70672a50900009326a515b0310d215200b1570a72a203115902715d0099330080006a520515a1540080020270fa56309115600b15308041204360a0590aa0020ad08960208a40a1726b317169f1706aa0ba2a801500400a1590272ad00d15d0090070170b103c9330082ab0422a70672a50904ba02a4b30880af0017f00009db1040006a52a220515a15400800203116f2a80152a30cf2ab0422a70672a50902ad00d0009326a51590080270db2a60152a50d615800b1530261570ee40616e15506b5540ed5fe16d4040365fc04f2ab05515b0832ad00d15d0090070173f30244120430b103c9330082a90b72a30fb5eb02560a0594ba02a4ae0f94ac00e7f00009db1040006a42050ab00800502616c2a60152a516b6b20fa5630b30004134072ac2aa2a82a21530050260536e605405800530001005704c2ff04b2fd0622fb04a2f90492f70475a30521ae0071a70481ad0511ab0641a908445a16a44703146608f45802145202045002935601f34f02635102735303435503534b02575a0f174e16974c09973b1683f216734d0460b103c7460447440391b10a805d02c30300f1b300605b0049870924ba02a4ae0f94ac00e4a60124a400c49b00335901e7f00009db1040005eb2050ab0250102ff0a23010546f00696e70530580050570512fb0c82f90c65a10ce2fd0f82f709c05d02c30300f05b0049870920004514463f31ad0510f57060f42fc0102ff0786f80643010546e70530580050570b92fb0f72f909d2f709b5b70b85a906605d02c30300f05b0049870920004674594463f31ab0640c42f60102fd0a16f00695a10cd3010542ff0782fb09e2f90f66e70536f80640580050570a65a907905d02c30300f05b0049870920004594514463f31a90841662fa0102f91652ff0cc2f70c52fd0f57060f45b71643010546e70536f206505800505704c5a307a05d02c30300f05b00498709200046745b4534463f31a704808d00400a00308e6d00cb5800c943108c00908b2ad00d15d0090070179330086290234d80227f00009db1040002050b103c00a00308e00508d6d00cb5800c92ad00d15d00900701743108c00908b93300820409f6290230b002c4d80227f00009db10400005d02c03c0ac0020ab03974502935601f34d02c45104834f02635102735303434b0253550352040754a400c35901e0af0017f00009db1040000b005d02c08445802145202074c0997460440aa0020ad03c35601f3550350b10a934d02c34f02635102735303434b02520409f4ac00e4a601235901e0af0017f00009db10400045105d0481631b007459604859816244703173b03c44903d3f50b220409f73d02b5ed06149d01849b0037f00009db1040003570ad05d03c00a00308e00508d6d00cb5800c92ad00d15d00900701700908b93300843108c20409f6290234d80227f00009db1040004510b105d0a916120601320301c20101b1ff02d1fd0601fb01a5ea0190b007549b0032090117f00009db10400020405d09f16035601f3530f33550f235109a34f09834b09534d09720607535901e9db1040002040b007515f46608f75a0f10aa0020ad03c73a03135601f3550350b115e5b615d5fc15c1ae0071b10eb1ab15b1a915a4040a91ad1591a70ca5a30ea4460845a909f34d02c34f02635102735303434b0259330081b30069870924ba02a4ac00e49b00335901e0af0017f00009db10400045945345120505d08400a00308e00508d43108c00908b629,
0x10a805d02c1b300605b0049870924ba02a4ab01649d01849b0030af0017f00009db10400074c4534510aa00f00f2fd0171aa0071ad0c145703374b0280ac0020b103c2040261a90bf44b03234d04673f0107440711af01535601e1b10a805d02c1b30069870924ab0160af0017f00009db1040007474513001a60aa00f0071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e20601320301c20101b1ff02d1fb01a1fd0456290235ea0190b00755970741b10a805d02c1b300605b0049870924d802249b0032090117f00009db10400074744a34c2040260071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e20601320301c20101b1ff02d1fb01a1fd04562902320503c5ea01934d0460b00027440710ad03a35601e5970741b10a805d02c1b300605b0049870924d802249f01449b0032090110af0017f00009db10400074773f4510aa0100102ff0262fb0f72f909d2f709b59e0a405d02c30300f9870920007474513002fc1ab0aa00f0071ad05f1ab05e1a905d1a705c5d505b48505a20601320301c20101b1ff02d1fb01a1fd04562902320503c5ea0190b00020ad02e74203e1af06844e0a55a00690580050570506f10a234d04674407135601e1b10a805d02c1b300605b0049870924d80224a301d49b0032090110af0017f00009db10400074759f4512ff0aa0260636f60770580050570506f10a105d02c05b0049870920004564512fd01704b2fe0102fd0622fb04a2f90492f704705d02c30300f9870920003001af0150102ff04b2fb04a2f90492f70471ae0071a70271a907b1ad07d2fd07759b07c5a707e6f706305800505702630101515906c15306a1ab0c045802174c04054e06d15b0833fe04145703344f03e44b0323f30245f603f74b02874302e73f03a5eb0380ac0020ab0447470204530175fd0360b103c93300835601e1b10a805d02c30300f1b300605b0049870924ac00e4ab0164a60124a301d49f01449b0030af0017f00009db10400040420500300e0102ff04b2fb04a2f90492f70471ae0071a907b1ad07d2fd07759b07c5a707e6f70630580050570263010171ab0c01a70a04580213fc03745703344f03e44b03244903d74c0405f402f74b02874302e73f03a73d02b0ac0020ab0397450294510bb5fd0360b103c35601e1b10a805d02c30300f1b300605b0049870924ac00e4ab0164a400c4a301d49f01449d0180af0017f00009db10400045340420500301717a0580050570766f21796f908205d02c05b0049870920004594524043ff3010151016aa0ba40b08a2a80156030892a71002a50d52a30a72ad00d2ab03b0ac0020ab05960b04341308500200a0b103c93300820403500709456309155a0b60090305430b04ba02a4b30880af0017f00009db1040003f215a15700d0071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e20601320301c20101b1ff02d1fd0601fb01a6290235ea0190b00755970741b10a805d02c1b300605b0049870924d802249b0032090117f00009db1040003f220403500b1590581570b015505715305654203000800a00303115b0832ad00d15d0099330080004134053fd3f220503100b15906c15306a00054f15c15a15615403417815800b1530b315b17715d00993317615709115506b5620855540860004134053fd2ac0030310152a90ba2ab03b6ab10100709440b08a3f30246030895eb0380ac0020ab05960b0434130852a710056309155a0b615600b15506b55408600200a0090d82a51062a31052ad00d15d0090b103c93300815906c15306a4ba02a4b308849b0030af0017f00009db10400054f4054023ff3fd3fa3f63f420515a01f01f3530f33550f235109a34f09834b09534d0972060b198709235901e9db10400035601e0f82fc0102f709c1ac0071a702715906c15306a54e06d15b0833fe0413f30245f603f5eb0380ac0020b103c2040e29330930ab04474702045304c5a30261af0ac1ab0661a90793550ec2ff0782fb09e2f90f60070f05a80a674c0ff6f80761b10a805d02c30300f1b30069870924a601249b0030af0017f00009db10400045940435730005700302617515600b15517415d009,
0x106b15403455408654e06d40400e00200a00903054300515700d15b0833fe0413f30245f603f5eb03815d0090ac0029330080b103c2040040ab04474702045300c35601e4a601249b0030af0017f00009db10400000000b15905815505715305615700d15b0833f30245eb03815d0090ac0029330080b103c2040040ab04474702045300c35601e4a601249b0030af0017f00009db1040005430050071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e20601320301c20101b1fb01a6290231ff0961fd0455ea0190b007534f18234d18174702045300c35601e5970741b10a805d02c1b300605b0049870924d802249b0032090117f00009db1040002040040071af0701ad05f1ab05e1a905d1a705c5d505b05800505706f48505a44606e2060131ff02d1fd06020301c20101b1fb01a6290235ea0190b007520500c5970741b10a805d02c1b300605b0049870924d802249b0032090117f00009db10400045300c00b15905815505715305654203000800a00300e4050313fc0375f402f15700d15b0833f30245eb0380ac0020ab03974502945100f41201015d0099330080b103c35601e4a400c49b0030af0017f00009db10400045320500c0b81aa0071a91801ad0a35b60b95a204c0560050590171af0153010101a70a046608f45703344f03e44b03244903d75a10374b02874302e73f03a73d02b60b0433fc0375f402f0ac0020ab0397450290b103c45100f35601e1b10a805d02c1b300605b0049870924ba02a4ab0164a400c4a301d49f01449d0180af0017f00009db10400045341220501007b1a80071ab0a41ad07d59b07c59f0a55a707e1b10a805d02c1b300698709200045644e44a1ae1a60590170fe05800505717f6f00fd70717e05d02c05b0049870920004674504123fd30101000b15905815505715305654203000800a00300e15700d40503115b0833f30245eb02515d0093fc0374120439330082040750b102362817d60a0595f404e0aa00f4d80224ba02a4a400c7f00009db10400045345100f00b15905815505715305654203000800a00306d54f01f3fe0ad3fc0ae6f20656f006905800505704c5a30525a10684030ef3fb0fc3f70873f50b23000151ae0071ad0c15fb0735f30725ef04d5ed0614040bb1ab0c015700d1a70a015b08345703344f03e44903d3f302474b02874302e73d02b5eb0380ac00215d0090b103c9330082040261a90bf45802134d04644b03273f01074c00f74407174610235601e1b10a805d02c1b300605b0049870924ab0164a301d49f01449d01849b0030af0017f00009db1040004534510aa00f0506f10ae3fd03141204360a10375b08f4670b95b70b81aa0071af0525a204c05600505917c6f817b30000f4590ff1ad0c11a70a045703344903d3f302474b02873d02b5eb0380ac0024040bb0b103c2040261a90bf44b03273f01034d04674610274407135601e1b1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294962912 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294962912) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294962912 12 c_Sw_m5s3_4294962912 (by decide +kernel)

theorem lb_m5s3_4294962912 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294962912 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294962912 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294962912

def f_m5s3_4294967264 (x : Fin 5 → Bool) : Bool := (4294967264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294967264 : List ℕ := [0x1001a55e8a000019200002d18cad978025c005480000008f00000000000000000000000002600000000031c0000310000000000023e0000000000000000000075ba9d2e873800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001660000000de00369c8007100000000000000000000000000000000000000000000000000000000000f8965c3bc00005e000007a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002309a005600000000000000000000000000000000000015e2310000015600000000073491680089000000000228000000140000000000000000000000000000000000220000000000a800000000086000000000001380206b9623e48c3c1d8e872005f0020501803fdfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252001c234b00000000000000000000000000c863000006e0000000662f000d000000000000001f8000000000000000000000000000000000000c40000000000000000007c000041948a35128540005ba516cb54980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001099449e64000000000000000000b28a44caa00001b00056000000108928000000000000000000022b070049986008d30a3318920023a7d4c25d2a790e088280b0d0101a0f,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d8000000000ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023800000043c560000000000000000000000000008b0000000681b000000028cb40000000c80000000015c53868000000000000000000000000000000000359495000000000000001a8a90a0000000c16c0000000000017a4b0016c00002412400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218000000000000000196000000000000000000008900000ca00000006e21000000090000000038104010b0000001220000000000000000000000000000021c00000048c0000000014e000000242000000000c56b9ec000000000b8008da14011c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000070800000000000000000000000000000001f00000000000001ba000007800007338800df000005a000000000007000000000000000000000000000000046000000000000037800001480000000000000006e00208000000000000000000007dc590481401fcfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043998009f4ec0000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000262000000000000000000000000000000000000000000000000000000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d3b57e00000000000000000000000000000000000000000000000033f40000000000000000013e9d4f1dcec753a000000000000000071800000000000000000000000000000000000000000000294ba5e2f980c2c8005027b3a004fe793958ac266009c4dc00000000000007c3ddecf57a271329b4d129e6f278bc1dce448b943030003506a780980c00006986c140c00001ac170b074000047804003d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190000000000000000000000000000004000000000000d20700000d16800012000033c0000000000008000019c07000019a026d365b6bb000014c00000010cec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001980000004d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8000000165540000000000000000000000000002500000009020000000010800000023a20000000000581296000000000000000000000000000000000010056560000000000000098232a0000000056a8020afa0000000c00000000fc4220e2e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294967264 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294967264

def c_Sw_m5s3_4294967264 : List ℕ := [0x105e2fd05d2ff05c43003930301a9870340001b103910473a1030ac0030ab0857790843560052071020b10045eb0389870344d803c49b0010af0027f00009db0cc00048444703b07a1580191550b71570951530cf15b07b00904a5800cd15d01593302f30001b2f70602f905f2fb05e2fd05d2ff05c43003930301a9870340003f31b100503a0be00800e0050470030486d00905800cd05c0a42ad01615d01530001b93308e2f70602f905f2fb05e2fd05d2ff05c00705a30301a9870340004301b103900e0050470030484310d26d00905800cd2ad01615d01500701c0090be93302f05c0a430001b2f70602f905f2fb05e2fd05d2ff05c1b003830301a9870340005eb03800a1af0a31ad0a21ab0a11a90a01a709f5960bc05600c0590834850bb6290ba05d0b94460b80b009e35607834b07334d07434f07535107635309d35509c2060132050d020304520103b1ff03a1fd0391fb0385d40d41b300905b00b9870344d803c3590772090127f00009db0cc0005eb1b00381011ae00a1ad1001ab0ff1a90fe1a70fd1b30099870340005d41b00d401b2f70602f905f2fb05e2fd05d2ff05c1b00fc30301a9870340009323543002040d300a1b10bd1af0a31ad0a21ab0a11a90a01a709f5d50825960bc05600c0590fb4850bb6290ba05d0b90b009e35607835107635309d35509c34f07534d07434b0734460b82060132050d020304520103b1ff03a1fd0391fb0387240d11b300905b00b9870344d803c3590772090127f00009db0cc0005eb4310d20fa30001b2ff0812fd0802fb07f2f907e2f707d30301a9870340007244310d100e00305b00507a54307c1580191550b71570951530cf15b07b00904a4300ce0ad0f93f20f85800cd15d01500701c93301749b0017f00009db0cc0005eb2050d009500400e00305b00701c5430970009323f31570080950b700400e00305b00701c5430960009323f31550080b70cf00400e00305b00701c5430940009323f31530080cf0f72aa0212a90f62a70f52a50f42a30f32ad01600093215b00807b07b69207a2aa0212ad0162a909b2a509a2a30992a709854307c0009323f315900800507a0952a80212a50f22a30f12ab07b2ad01669207a2a70495430970009323f31570080050950b72a60212a50f02a30ef2ab07b2a90952ad01669207a5430960009323f31550080050b70ee2a40212a30ed2ab07b2a90952a70b72ad01669207a5430940009323f31530080050cf0ec0b00030ab0eb00800e0030480050476d00905800cd2ad01615d01593301762907900705a4d803c0af0027f00009db0cc0004302050ac0ce01915b0b61590931570b51550b415309200058015c0cd0ea2aa0212a90e92a70e82a50e72a30e60006d02ac09001320304520103b1ff03a1fd0391fb0385ea0040b00cd20709020501793203449b0012090127f00009db0cc0009870340132030912010591ff0271fd0291fb0265f40205f30115ef0145ed0100ac0030ab0467450e53520783550e43510d034f0cf34d0ce34b0cd3570e32050172070909320344a400d4a300849f00749d0063590772090120af0027f00009db0cc0009870b00cd0132010591ff0271fd0291fb0265f40205f30115ef0145ed0100ac0030b10045eb0d02030e20ab0467450e12050179320342070764a400d4a300849f00749d00649b0012090120af0027f00009db0cc0009873510d001720401320709093203420103b1ff03a1fd0391fb0382090129db0cc0009875eb2020d001320304520103b1ff03a1fd0391fb0385ea0040b00030ab05874b0e00ad02b7420df2050179320342070754aa0184a300849b0012090120af0027f00009db0cc00098734f0cf01320304520103b1ff03a1fd0391fb0385ea0040b00030ab0467450de0ad01f73e0dd2050179320342070744a400d49f00749b0012090120af0027f00009db0cc00098734d0ce01320304520103b1ff03a1fd0391fb0385ea0040b00030ab08f7470dc0ad02573c0db2050179320342070734a600f49d00649b0012090120af0027f00009db0cc00098734b0cd0da7ef0d97ed0d84460d73f20d605a0d57f100149a0d400608e9320349860d30ae0d27f30d17eb0d07e90cf7e70ce7e50cd7e30cc0009db0cc,
0x14aa0184a600f4a400d49b0010af0027f00009db0cc00030020405c01b2fb0b02f90af1aa00a1a90332ff0ae2fd0892f70c81af0631ad0621a70365a00316f20675a203505600c45201e05905b74602445001d5f704574402044f02c1ff02744b0221fd0294490281fb0265f505974302b5f301173f01f5ef01473d0255ed01035600520703c05d03a1b103930301a1b300905b00b9870344a600f4a400d4a300849f00749d0067f00009db0cc0003002040ad05c0ac2fc01b6f00502ff0c75a10321ae00a1ad05a2f711e2fb11d1a703d2f90c61ab03e1a90305990536eb06a6e906959f0526ef0ad59b05105d03a1b103930301a1b300998703400045144e44a44830005905b01b2ff0c52fd0ac6f00505a102e30301a9870340004513002fa2f82f61ad05905a0912020132010591ff0271fb0265f30115ed0101fd08820703c4a300849d0062090127f00009db0cc0005f52040ad05911c15a0191570971550961530945420c43f30c32040d315d01593308e35511b00705a30104877811a48403b35600520703c5eb03898703400043015800903b0c215201915b1191571181551175460865440a63f704b3f50616eb06a6e906905800c05711672511544b02244902873f01f73d0250ac04743104a5800cd15d01593302f48403b35600520703c05d03a05b00b98703449f00749d0067f00009db0cc0003011580090480ce2040131ff0ab1fb0aa2030912010591fd0885fa0a95f603f5f40870aa00320703c0b10045eb0384aa0184a600f4a400d49b0012090120af0027f00009db0cc0004300ac04707834b07334d07434f07535107635309d35509c35709e0b10045eb03849b0013590777f00009db0cc00020703c01320106620304c60a0655fa02d75b04f74b02346706445702a5b704e5a70371aa00a1a903059b0a76ea04b3f608654711415a01915711315511254f11100800e0030480050476d00901af0631ad0621a70363fe0685a20356f206745201e7460245f70452050794310d15800cd2ad01615d01500701c93302f30001b2ff0812fd0802fb07f2f907e2f707d6280a51ff02744b0221fd0291fb0265f301173f01f5ef0145ed0100ac0030ab08572508215903b15305b77908405600c05908335600505d03a5d40d41b10390b10045eb03830301a1b300905b00b9870344d803c4ba04d4aa0184a600f4a300849f00749d00649b0012090120af0027f00009db0cc00048420603b01320106620304c60a0655fa02d75b04f74b02346706445702a5b704e5a70371aa00a1a903059b0a76ea04b3f60861af0631ad0621a703600800e5a203500304845201e6d00907460242ad0165f704593302f2050791ff02744b0221fd0291fb02600504700705a30001b6280a55f301173f01f5ef0145ed0104310d12ff0812fd0802fb07f2f907e2f707d0ac0037250820ab08505600c7790840590833560055800925470c205d03a5d40d41b10390b10045eb03830301a1b300905b00b9870344d803c4ba04d4aa0184a600f4a300849f00749d00649b0012090120af0027f00009db0cc00048420615305b11020201320110f2090129db0cc0005f72062041fe1fc1fa04500a1af0321ad02e5a003145001d7440205f505920001320304c5fa02d74b02345710e6f710d1ab03e59f10c40310b6ee0a83fa10a1a703d59910955210854b1071a903059b0a76ea04b3f60865471066e80613f40a600800e0030486d00902ad01620507944f02c1ff02744b0221fd0294490281fb02693302f6280a574302b5f301173f01f5ef01473d0255ed01000504700705a30001b0ac0034310d12ff0812fd0802fb07f2f907e2f707d0ab08572508277908405600c3560050590835800935450c105d03a5d40d41b10390b10045eb03830301a1b300905b00b9870344d803c4aa0184a400d4a300849f00749d00649b0012090120af0027f00009db0cc00048420615903b03b4850bf4460c059703a5d40d41b103900005d03a0a31ae00a1ad0a21ab0a11a90a01a709f1b10391b300998703400059703a05b54307c1580191530cf1550b715709500200e00503a3f21055960c044703b4850bf05c0a45d40bd15b07b00904a5800cd15d01500701c93302f30001b2f70602f905f2fb,
0x169e06d54e04100200e0050133fe0563fb0443f70433f50425f60245f30115ef0145ed0100ac0030ab08f74701e4530355a305e1ab0371a908c1a70575a602a45602374a02715b07b2ad01615d01500701c93301720401200903b35600520703c1b10390b10045eb0381b30099870344a600f4a400d4a300849f00749d00649b0010af0027f00009db0cc00030105702701e4530677460246f30685f70563ff02640208b3fb0443f70433f50425fa02d5f30115ef0145ed0109330170ac0032040120ab05835600520703c0b10045eb0389870344aa0184a600f4a300849f00749d00649b0010af0027f00009db0cc00074a3010570271271560191551261590b11530545520ca54e04100200e15b07b15d01500701c00501300903b0009324033ff3fa3f63f40260b269e0c92aa0212a909b2a70982a509a2a309954f0b12ad01615805d00903b0009323ff3fa3f63f400501306620001360a06520304c75b04f4670645fa02d74b02345702a5b704e5a70371aa05e1a70365a203545201e7460245f70451ff0271fd0291fb0261a90335a003145001d7440205f505905600c05902f5f30115ef0145ed0100ac0030ab04735600520703c05d03a0b10045eb03805b00b9870344ba04d4aa0184a600f4a400d4a300849f00749d00649b0012090120af0027f00009db0cc0003012040120492a60211560192a90712a507015505569c06f54c0403fc0b36f004a1530542ab0b22a306e54e04169e06d00200e00505d15b07b2ad01615d01500701c93302f1590483fe0686f208a5a305e45201e3fb0a81ab03e3f704b1a90307460243f50611a703d6ef0ad59f0526eb06a59b0515f70456e906959905344f02c1ff02744b0221fd0294490281fb02674302b5f301173f01f5ef01473d0255ed0100ac0030ab04700903b35600520703c0b10045eb0389870344a600f4a300849f00749d00649b0010af0027f00009db0cc00030120405902f00a1af0631ad0621b10391b30099870340005a31aa1a81a605e12515401915712415312354712254b12154512015b07b15d01500903b0009323fa3f63f415800505d01320106620304c60a0655fa02d75b04f74b02346706445702a5b704e5a70371aa00a1a70361af0321ad02e1a90335a20355a003105600c05904a45201e74602445001d5f70457440201ff0271fd0291fb0265f50595f30115ef0145ed0100ac0030ab04735600520703c05d03a1b10390b10045eb0381b300905b00b9870344ba04d4aa0184a600f4a400d4a300849f00749d00649b0012090120af0027f00009db0cc0006f020404a00e0050c90030413fe0686f206705600c05904a6f10b33fd04845201e7460245f70451ff0271fd0291fb02669f0b269d06c5f30115ef0145ed0102aa0210ac0032a909b2a70982a509a2a30992ad01600701c0ab04793302f54f0b154d06b00903b35600520703c05d03a0b10045eb03805b00b9870344a600f4a300849f00749d00649b0010af0027f00009db0cc00030120415904800a1af0321ad02e5a00501ab03e1a90301a703d45001d59f05259b05159905374402044f02c44b0224490285f505974302b73f01f73d0250ac0030ab04735600520703c1b10390b10045eb0381b30099870344a400d4a300849f00749d00649b0010af0027f00009db0cc0006f020405904a11f00400e00304000903b00069c54c3fd0060480ab1fe0451fb0aa1fd0885fa0a95f603f5f408720703c4aa0184a600f4a400d7f00009db0cc0002040ab04701320106620304c60a0655fa02d75b04f74b02346706445702a5b704e5a70371aa00a1a70365a20351af0321ad02e1a903345201e5a003174602405600c45001d5f70450590697440201ff0271fd0294490281fb0265f50595f30115ef01473d0255ed0100ac0476e806130005c2050c343104a3f40a63f20c45800935450c154307c15803b35600520703c05d03a1b10395eb0381b300905b00b9870344ba04d4aa0184a600f4a400d4a300849f00749d0062090127f00009db0cc00000903b0b615a0191570b51550b415309215d01593301720405c30104858104a43003b00015800903b0ab1fe0451fb0aa1fd0885fa0a95f603f5f40870aa0030ad05c20703c0b10045eb038,
0x102f45602345001d74a0587440463010271ab02935600520703c05d03a1b103930301a1b30099870344aa0184a400d7f00009db0cc0002050ab05900f08c1a800a1af13f1ad13e1a70575a608d6f713d1b10391b30099870340004572fb1aa05903013c1ae00a1ad13b1a908c1a70575a608d6f713a1b10391b30099870340004572f91aa05902f1391ae00a1ad1381a91371a713605d03a1b10391b30099870340002f71aa01e08a45201e5a303674608f6f30891a600a1af0321ad02e1a90335a00506f10ac45001d74404635600520703c1b10391b30099870344a600f4a400d7f00009db0cc0002fd1aa0ab05900f13546604f70713475a1332fc01b2ff0cb6f608d05800c05702a45602374a0580aa0030ad0292fb0b02f90af2f71325b704e5a703730102735600520703c05d03a0b10045eb03830301a05b00b9870344ba04d4aa01849b0010af0027f00009db0cc0002051ab0290492a60211560192ab06c2a90712a507015906b15505569c06f54c0403fc0725f402074501d45105b05800c05702a2a306e15305445602369e06d54e04174a02d00200e5fb08b00501340302615b07b2ad01615d01500701c44f02c3fb04444b0223f70434490283f50425a70373fe0563010275f602493301774302b5f301173f01f5ef01473d0255ed01000903b35600520703c05d03a05b00b9870344aa0184a400d4a300849f00749d0067f00009db0cc0002051ab0ad02901b2fb0b02f90af1aa00a1af0631ad0622ff0ae2f70c81a70365a20352fd0896f206745201e74602405600c0590291a902f0ac0030ab03f30102735600520703c05d03a1b10390b10045eb03830301a1b300905b00b9870344a600f49b0010af0027f00009db0cc0005f62050241315520ca15201915505554c04000200e00505d15913015712f3fc07240208b5f40205fa02d74501d74b0233fb0443f70433f504245103145702a5f30115ef0145ed01005600c0ac00305902915b07b15d01500701c0ab03f3010279330175a708c5a103300903b35600520703c05d03a1b10390b10045eb03805b00b9870344aa0184a600f4a400d4a300849f00749d00649b0010af0027f00009db0cc0005f62051a902f01b2ff0ae2fd0896f208a5a305e2f90c61a703d1a90301ab03e2fb12e2f712d6eb06a59905359b05159f0526f112c45105b45201e44f02c44b02244902874602474302b73f01f73d0250ac0030ab03f35600520703c0b10045eb03830301a9870344a600f4a300849f00749d00649b0010af0027f00009db0cc0005f63000590290686f208a5a305e1ab03e1a90301a703d59f05259b05159905345201e44f02c44b02244902874602474302b73f01f73d0250ac0030ab03f5f70563ff02905800c0570273fb0473f502f3f704535600520703c05d03a0b10045eb03805b00b9870344a600f4a300849f00749d00649b0010af0027f00009db0cc0003012050270ad44f02c74312b6ee0a80aa00305800c0ad0110570275f204435600520703c05d03a0b10045eb03805b00b9870344a300849b0010af0027f00009db0cc0003fb30120504712a73e02244a06a6ea04b0aa00305800c0ad0140570275ee04335600520703c05d03a0b10045eb03805b00b98703449f00749b0010af0027f00009db0cc0003f730120504506944902873d1296e80610aa00305800c0ad0100570275ec04235600520703c05d03a0b10045eb03805b00b98703449d00649b0010af0027f00009db0cc0003f530120502f0491560192a602115906b1550552ab06c2a90712a507054c04069c06f3fc0292a306e15305469e06d54e04100200e40302600501315b07b2ad01615d01500701c93301700903b0003ff3fa3f63f430120502900a1af0321ad02e1ab03e1a90301a703d5a005059f05259b05159905345001d44f02c44b02244902874402074302b73f01f73d0250ac0030ab0876f10b305800c0570275f507235600520703c05d03a1b10390b10045eb0381b300905b00b9870344a400d4a300849f00749d00649b0010af0027f00009db0cc0004023fc3012050290491560192a602115906b1550552ab06c2a90712a507054c04069c06f3fc0725f402074501d4510315a102e1ac00a1af1282a306e153054,
0x105c3010122050000000000571a600a5a602a1af0321ad02e1a90334560235a003174a02d05600c5fb08b05905b40302645001d44f02c3fb04444b0223f70434490283f504274402074302b5f301173f01f5ef01473d0255ed0103fe0560ac0039330175f50723010275f60241ab0290ab00f3fd00e35600520703c05d03a1b10390b10045eb0381b300905b00b9870344aa0184a400d4a300849f00749d00649b0010af0027f00009db0cc0002050000492a60211560192a306e1530542ab06c2a90712a507015906b15505569e06d54e04169c06f54c04000200e00501315b07b2ad01615d01500701c3fb0443f70433f50425f30115ef0145ed0103fe0560ac0035f60240ab00f93301700903b0b10045eb0384a300849f00749d00649b0010af0027f00009db0cc0003fd20500e00a1a70571af0321ad02e1a90335a602a5a003105600c05900f45602374a05845001d7440461ab02935600520703c05d03a1b10391b300905b00b9870344aa0184a400d7f00009db0cc0002050ab00f08d5a70571a600a1a90335a00501af0c76f70cb6f10c51ad05a2fe01b2f701e2fd00f2fb0302f9]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294967264 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294967264) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294967264 12 c_Sw_m5s3_4294967264 (by decide +kernel)

theorem lb_m5s3_4294967264 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294967264 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294967264 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294967264

def f_2 (x : Fin 5 → Bool) : Bool := (4294962880 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4294962880

def f_3 (x : Fin 5 → Bool) : Bool := (4294962912 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294962912

def f_1 (x : Fin 6 → Bool) : Bool := (18446744073659021312 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294962912 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294962912

def f_6 (x : Fin 5 → Bool) : Bool := (4294967264 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294967264

def f_4 (x : Fin 6 → Bool) : Bool := (18446744073692707328 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_4 ⟨1, by omega⟩ ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938463463372637076862795776 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (11 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (9 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [6, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_99931__k8

theorem PEqualNP.Outside.V_meta_99931__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463372637076862795776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463372637076862795776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_99931__k8.upper, PEqualNP.Outside.V_meta_99931__k8.lower_0⟩
