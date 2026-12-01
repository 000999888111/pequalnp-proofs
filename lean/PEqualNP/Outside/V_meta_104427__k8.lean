import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104427__k8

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

def f_m5s3_4277071872 (x : Fin 5 → Bool) : Bool := (4277071872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4277071872 : List ℕ := [0x1000000000000000000000000000000000000601b000003680000000055800000056ab200000000000005780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017f9500000000000000000000000000000000000000000000000001ec00b700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053800000000000000000001910000000000017800000000000000000000000000000000000000000000000000000000000000000001a800000000000014f0000000000000000000000000000000273389bd280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086000000000000000000000000000000000000000000000000000000000000000370028a000000000000000000000000000000000000000000000000000000000000000000000000000000000007c8000000000000000000000000000000000000000000000680000000000000978000014005027e00000000000000000000000000000000000000000000000000025c00000000000000000000000000000000000000000025a00ab84e7c00004f6780000002ec00000000000000000000c70000000000000000000006c000000000000000000004c80001440000000000000000000000000000000000003f8000000000000000000016e00000000000000000000128000000a18000000000005400000000142000000000000000000000000000000014600000000000a080001283301c783b1d0e470000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136b3000000000000000000000000000000000000000000000000000000000000000000000000c20000000000000199c18000000000000000a980000007d00085946080082000000000000000000000000000000000000000000000000032dd000000033000003b400007800000ca4535000000000001710000000000000000000062800000000000580000154000000000f7000000000000000000c000000000000000005e5ac0000005fc00005d80000000000000ad18a840000000000000001edae00000000000002580000000000000000013c000055513271f499100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f600005e4000000000000000000016db1531c2009d8000163a4000000000000000000000000000000000000000000000000000000000013a9aac8a800000000000000000192000000000002a001787480000000000000000000000000000000000020400000000000005a80000002e000000000000007535000000000000000000000000052801a08f67cd99ac7148704e0a078101811,
0x100000000000000000000000000000000000000000000000000000000000000000001cd850000000000000000000000001040000000000000000a4aa39c000000002640072a0c0000000000000000000000000000000000000000bb8000000004c40000750000000000000000003bd04000000001300011ea400000000000b980000000000000000062c000000000000000000676700000000000002ccf4000000000000000000000000000000000000001f0000000000000000001740000000007100620e632000000000000000000240000000000000000afa5c0000000000000000013e00000000023880000000000024a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c0000000000000000000000000000000000000000000000000000000000000000000000000000001eb86000000000000000000000000000a5800000000000000053b440000000000000005840000000000000000000000000000000000000000000000000000000000000000000000000000000019800005340000000008800000000000000000000000000000c7e40000000000000000174ec00000000000000000000000000000000000000000000000000000000002000000000000000000016c0000000007400000685b00000000000000015024d440000000000000000000000000000000000014c00000000020889440000002399c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fc0000000000000000000000000000000000000000000000000000000000000008a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000015e000000242000000000000040c0000000000000000000059000000000000000000000b000000047234000000000000000000000000000000000000000000000000000000b1000000000000000000003b8000000000000000000001d000024000004622c00ba000000000000000000003180000000000000000000015800000000000000000001520000000011b00000000000000000000000000000000fa000000000000000000005c8000000000000000000002a000000000008c800000023000000000000000000000d6000000000000045c00004e80000000000000008a8003e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0000000000000000000000000000000000000000000000000000571ac00000000000000000000000000000000000000000000000000000000000000000000015c00005aad200000000000000000000006680165b00000000cb66c00e4cb80000000000000000000000000000000000000000000000000000000000000000000000000000004256c9400001c0de0000000017a0000000000000000000000000000000000e30000000000026ad056000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e4ab78b740000000000000000000000000000000000000000000000000000000000002b1e6e0000000000000000000005f00000005fafa000000000000000000000000000f26f80000000000000000000000000000000000000000000000000000000000006f0000000000000000000000000000000000000000000000000000000000000949480000000000000000000000004d117332810c0000000011a8c9100000000000000000000193239231588c36100000000000000000000000000000000000000000000000000000000000000018cc83f201389f703c1c9409c71289b6d96e369b000ae80000000000000003be0b02954961c0094a3ded269169d1a931e8ec7c0c00004306ec61300c0000858a0120b000021c1607040000087804000000000000000000000000000000000000000000000008500000000000000000000000000000000002f00000000000000000000000000000000000000000000000188000000000010000000000000064000000000000006800000000000000000000000000000000032800000000001d60000000010a04000010900002de00000000000c48000000000900000000005c000042000000000000003d0000000002d000000000024000041c440000000004c000020c2d000020a028944e280000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fa000000001020000000000000000000000000000000000000000000000000130d25e80000000000000000000000000000000000000000000000000000000000000000000000000190007c000000000000000000002020000000005a000000000184b000003c80000001e86000000000000000000000000000000000000000009580000000000000b0000000000000000000760025400001540000000842e00000000000005d40000000000000000031a0000000000000356c84b00000000000000c26900000000000000000000000000000000000000000fc000000000000000000b80000000000000036533000000000000001583417c00000000000002680000000000000000021d2193000000005868003c6700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fc00000000000000000000000000000000000000000000000000000057b60000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4277071872 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4277071872

def c_Sw_m5s3_4277071872 : List ℕ := [0x106a75205473f04c0ac0030ab0165af0d359a0950b10045eb0063f30372040253560c105b00a9870364b200749f04b49b0010af0027f00009db1040006021a905c03915054806915200e1550d200201000514f00901f5430c515b0941590931570923f90295f10670ac0030ab01660301240b03869814e0b10045eb0063f303715d00d00700f9330052040254b20074a102149b0010af0027f00009db1040002a503814d6aa14c00401000304355b05315200e1550d200901f5430c515b0941590931570923f303715d00d00700f93300520402500040b2a503814b56714a41601960e02f0aa0030b105115400e15308b0080100050500030cd6931495430c515b0941590931570922a408d2a30260ad0665ea06515d00d00700f9330052040254be01849b0010af0027f00009db1040003f30370d041401360c0170aa0030b105100814856414715200e15914615514515b09115709015d00d9330052040254bc00c0af0027f00009db1040002a30ac0260262070c220303b20103a1ff0391fd0381fb0375ea0040b00c649b0012090257f00009db1040002040251442020262011431ff1421fd1411fb14061b0d15fb0685f30525f10675ed08f0ac0030ab0c62070c83560c14cb02e4ab02d4a30114a102149d02c2090250af0027f00009db1040002040b00c613f2000261ff13e20313d1fd13c1fb13b60c0176020164bc00c4b20072090257f00009db1040002062040ab0c613a5650d041401360c0170aa0030b10510080100050505430cf15a1051590cb00308d6930c60ad0662ad01500700f5ea0659330054bc00c49b0010af0027f00009db1040003f32a42a220508d0cb55a13940a0126020160aa0030b10510080100ad06600700f00505000308d5ea06593300554308e4b200749b0010af0027f00009db1040006923f32051590cb0166030120aa00340b0c40b10510080100050505430ce15610500308d6930c60ad0662ad01515d00d00700f5ea0659330054b200749b0010af0027f00009db1040003f32a42a220515a15810500e15508c15308b0080100050500030cd6930c65430c52ad01515d00d00700f0009323f32a42a215a1581561051382aa01b2a91372a71360006932ac2a42a20c613515400e1530cc00054315c15a1581560c513415600e15508c15308b55b0cb00040b2a42a215c15a1580090c41331ae0091ab1321a904f1ad08a1a70421b30089870360002fe2fc2fa2f82f61b005d0c30282f704e2f904d2fb03f2fd03e2ff0633010621b00091af0411a70405b91311a90ca5b31301ad0c91ab0895af12f46912e46312d45f12c05800b0570c260d12b60712a60312905d1284461270b00c83560c13030271b300805b00a9870364bc00c4b60644b20077f00009db1040005eb2070c20282f704e2f904d2fb03f2fd03e2ff0633010621b00091ad1261a91251af0881ab03d1a70875961243030271b300898703600044705c0570c20c634f0c33510c435312335512234b0c134d0c22061219870363590c59db1040003560c102620303b20103a1ff0391fd0381fb0375ea0040b00030ad0c77621200ab02075311f3520c635511e35110834f10734d10634b10535711d20711c2050059320364c30614b200749b0013590c52090250af0027f00009db10400098703602620303b20103a1ff0391fd0381fb0375ea0040b00030ab03c75d11b0ad06074a11a2050059320362070c44bc00c4ab02d49b0012090250af0027f00009db10400098735110802620303b20103a1ff0391fd0381fb0375ea0040b00030ab03c75d1190ad01a7421182050059320362070c34bc00c4a301149b0012090250af0027f00009db10400098734f10702620303b20103a1ff0391fd0381fb0375ea0040b00030ab0207531170ad04c73e1162050059320362070c24b200749f04b49b0012090250af0027f00009db10400098734d10602620303b20103a1ff0391fd0381fb0375ea0040b00030ab0207531150ad08673c1142050059320362070c14b200749d02c49b0012090250af0027f00009db10400098734b1051137ed1127ef1113f211044610f00610e05a10d7f100149a10c93203698610b0ae10a7f31097eb1087e91077e71067e51057e31040009db104,
0x10ad06700401000304300901f55b0535540e85430c515200e1590df1570de1550dd15b0dc5b30e75a80a940a0126020160b10045eb0063f303715d00d00700f9330052040253560c105b00a9870364b60644ad02349b0010af0027f00009db1040003001b01a705c04208859602244701e73b01d0ac0030ab03c75d02b4690e65b80411ae0091a904f1a70421ad08a2f91692f71682fd0556f716770e0ad0b10045eb0063f30372040253560c11b30089870364bc00c49b0010af0027f00009db1040002ff1b01aa05d0390091af0881ab03d1a904f1a70421ad08a59602205c00b0590e546f0ae7630c705704645e01c75205470e0ad6ff0492fe0282fb0662f90652f70513010502fd0391b103b44701e73b01d0ac0030ab0160b10045eb0063f30372040253560c13030271b300805b00a9870364c30614b200749b0010af0027f00009db1040006020160091ad0ac1ab03d1a904f1a704259e07059602205c03944f01444701e74301a73b01d0ac0032f90652f70510ab0161b103e1af0770b10045eb0063f30372040253560c11b30089870364b20074a301149b0010af0027f00009db1040006022fd0390ce1560c554201f00801000308b1590ab15b0aa1aa0091a70a95a916641601941401360e05960c07875f05875d02b46b0a34690e405600b05916545902a74d0d470b1641a90394570a800506774b0600ac0033010500ab0161b103e1af0777090e36f80e26f60551ad0e10b10045eb0063f303715d00d00700f9330052040253560c11b300805b00a9870364be0184bc00c4b20074ad0234ab02d49b0010af0027f00009db1040006022fd05c03901b2ab0762a309115a00e2a905d1590a76a505c5550754050355fd1631550745490483f90295f10671530a45450a53f50a25ed08f2a703400907315705b69b03354b05a3fb0245f30522a50382ad01515d00d9330052040254ad0234a30114a102149d02c7f00009db1040000ad00506716215400e1571611530e05641605660a615d00d93300520402500041741515a15800308b0100030a60050a541601900901f5670e05440a460e0595430c515200e75f0581590df1570de1550dd15b0dc46b0a31a600905600b1ab0db1a903905d06670b15f05907244f0143f50a274301a5ed08f0ac0033010500ab0161b103f1af0711ad0a16ee06c0b10045eb0063f303715d00d00700f9330052040253560c11b300805b00a9870364be0184b20074a301149d02c49b0010af0027f00009db1040006022fb06602259703d44701e1aa00973b01d1a70421a904f0ac0032f70512f90650ab0161b103f1af0711ad0a10b10045eb0063f30372040253560c11b30089870364b200749b0010af0027f00009db1040006022fb05d0660a01a800959e0701a704205c00b05915e6ea15d05704645e01c44f01444b06a75205474301a73f04c0ac0032f70510ab0161b104d1af09f1ad0da1ab0d96ff06f0b10045eb0063f30372040253560c11b300805b00a9870364b20074a301149f04b49b0010af0027f00009db1040006022f906500b05909e05d02259809d5970871a60091a915c05704645e01c44909c44701e75205473d08673b01d0ac0030ab0161b104e1af09b1ad0d81ab0d76ff06e0b10045eb0063f30372040253560c11b300805b00a9870364b200749d02c49b0010af0027f00009db1040006022f70510091af09a1ad0571a70d61ab0305c70565a903259d04759f03105800b1a903905d0c32ff0d571715b0570466ff15a2f91592f715842306d61b0d144d04574115740b1566ed1552fd0552fb06c6f70996ef06b1b103b45e01c47704445902a40309844f0143fb0243f902944701e75205476b09774d0d45fb06874301a5f30525f106773b01d0ac0030ab0160b10045eb0063f30372040253560c11b300805b00a9870364cb02e4b20074ad0234ab02d4a30114a102149b0010af0027f00009db10400060230105015459602205c0623000282f704e2f904d2fb03f2fd03e2ff0633f30373030279870360004461b103b1535bb15205600b05903105d02244f01444701e74301a73b01d59e03059703d3560c105b00a9870364a301149b0017f00009db10400046b1ab0ad03a15105600b05909645e01c44b,
0x16f80e22a304f2fc0282f90d92f70d72fb0db0090425b90c059e03015b0aa1590ab1aa0392a50380b10045eb0063f30372ad01515d00d00700f9330052040253560c130302705b00a9870364be0184bc00c4a301149b0010af0027f00009db1040003002fe1b005c03c01444e07274305f6ee0bf5f20243fa03369a0342a601b2ab0be2a905d6c30bd6a505c42306d40503561b0bc5fd04a76a04474c02a4760564580325c60b25a80571ac0093000391b10f91ab0bb1a907a5a307b59d04705800b05708246802b75c03c44d04545307c41401374105e74707d60c0175f00295f607e0aa0033f80483fe07f0ad0670040100030432a304f15b0fa56b17855b0b11590a75551771af0411a704054e08054807440a0126020162a50380b10045eb0063f30372ad01500700f9330052040253560c11b300805b00a9870364cb02e4bc00c4ad0234a70794a30114a102149b0010af0027f00009db1040006fd5b815505c00803c0091ad0571ab0ba1a907a5a90325a10b959d04705800b0570821b10f944d0454510b845902a46802b41401374105e7450b774d04a75c03c60c0175f00295f40b65fc0350aa0033f80483fc0b54040750ad06700401000304355b0535540e81af0411a704054c0b454806940a0126020160b10045eb0063f303700700f9330052040253560c11b300805b00a9870364bc00c4ad0234a50b34a102149b0010af0027f00009db1040006f95b815305c00805009015600e1550b115305355a0430020100050670090420ac02640a01260201615d00d00700f9330052040250002a315a15804f0cc15200e1570902a20c415508c54201f40a0126020162a50383f303715d00d93300520402500015a1580090420772fc0282fb0712f909f2f709b1ae0091a70421a904f05d0541ad0502ff0393030271b30089870360003001b01aa0390c32fd0772fb0712f909f2f709b1ae0549870360002fe1b01ac1aa05d0540871a60091a90a059e07059602244f01444701e74301a73b01d0ac0030ab0540b10045eb0063f30372040253560c11b30089870364a301149b0010af0027f00009db1040001b01ae1ac1aa05d0540ca1a80091a70405b90e65b317646802b4620b075c03c7560af3560c11b30089870364bc00c4b60647f00009db1040001b01ae1ac1aa0ab05d0540030ab0200ad01a75301c74201445f08144e07005c0e12fc0282fb0a12f90da2f70d85ae0c959f0ac0b10045eb0063f30372040253560c13030279870364b20074a301149b0010af0027f00009db1040003002fe1ad05008e1580c454201f00801000505440917560117475017345c17241b0f86130f77620ae46e0e54050355fd04a74c02a45803205800b00305105704641601941401345e01c60e02f60c0177520202a30260aa0030ad05015b1715ac1705c60b25a80575a60f61ac0091af16f1a70421a904f05d0397160d570e0ad6ff04940a0126020162a50380b10045eb0063f303715d00d00700f9330052040253560c11b300805b00a9870364c30614be0184bc00c4b20074b116e4ad02349b0010af0027f00009db1040003002ff1b01aa03916d2a601b2ab0f52a905d2a30266bb0f46a505c0ad0672a50382ad01593300520402500041a40840415a00505416c15808b5660a600041741515a00305116b05600b0590f34770444570a876b09774b0603560c105b00a9870364cb02e4ab02d7f00009db1040007175c75a70ad05c05000e1550b115305355a04300201000901f5430c50050670ac0030ab04f1590f21570f115b0f040a0126020160b10045eb0063f303715d00d00700f93300520402549b0010af0027f00009db1040003001b01a905c04f00e15306915508054904854f07f00401000308b0090c41590f21570f115b0f01b10ef5af0d33ff07e5f707d74607c45207b5a216a3f90292a30265f105e0ad04c74004573e06a44c04744a09605800b0570ee4160194140134600ed5b10ec59c07a59a09560e02f60c0177540eb40a0126020162a503815d00d00700f9330052040253560c105b00a9870364be0184bc00c4b40ea4a70794a102149f04b7f00009db1040003001a90ab05c04f00b0590320570e945902a4620b074d04a7560af5fc0350aa003404075,
0x10001b005900500501b2ab0be2a91946c30bd42306d61b0bc76a0444760565c609a1ae0091ad1932a70342a30265b801a1a700d69b0331a90300aa0030ad0671ab0102a50380b10045eb0063f30372ad0159330052040253560c11b30089870364cb02e49b0010af0027f00009db1040003fa1b005900500507615a00e2aa01b2a905d1590a71550746a505c5550755490484050353f90291530a45fd04a5f105e5450a574c02a7400453f50a200907315705b45803244c0475ed19254b05a5a80a959c0d673c09c2a30260aa0032a703444809e0ad06769b03359809d2a50380b10045eb0063f30372ad01515d00d9330052040253560c14ad0234a102149d02c49b0010af0027f00009db1040003fa1a705900500d0b25c705647704476b0bc61a06d4220bd6c20be2aa01b2a905d6a505c4050355fd04a74c02a4580325a80572a70341ac00969b0331a90303fb0bf6ef07244f01f59f01a1af0411a70402a30260aa0030ad0673000221ab0102a50380b10045eb0063f30372ad0159330052040253560c11b30089870364cb02e4ad02349b0010af0027f00009db1040005b81b005900501a19115800e15b0762aa01b2a919055718f6a718e40718d5ff18c74e18b45a18a1530695aa1891550745490483f90295f105e74004544c04759c07a2a30260aa0032a703400907315705b0ad06769b03354b05a2a50380b10045eb0063f30372ad01515d00d9330052040253560c14af1884a102149b0010af0027f00009db1040003fa1a90590050301876ef06b3fb0245f305f7420142040253560c14a30117f00009db10400059e44f3010ab05901f0ac1ac0091a90a01af0411a70401ab0101b30089870360005b859f1b001a18615800e15b0fa2a801b2ab0f51550801530b456b1856bb0f454f07f54d0b541b0f83ff07e3fd0b66130f75f707d5f50b77620ae74607c7440b846e18445207b4500b92a703400907315705b69b03354b05a3fb0245f305f74201444e03105800b00400f05710305d08142808546c10241601941401345e01c62010176010060e02f60c0177520202a30260aa0030ad0105be1835bd1825ae0895a20bb5a00ba59e0302a50380b10045eb0063f30372ad01515d00d9330052040253560c105b00a9870364d00844c30614c00ff4be0184bc00c4b20074a70794a50b34a301149b0010af0027f00009db1040001ab0100fe47d0fd7700fc71d0fb62108542900f41401360c07875d02b4690825b90c041601960e05975f05846b03a05600b05903144f01474301a05d0c32fb06c2fd0552ff0492f906f2f706e6ef06b6f70996fe0833000221b103b4030983fb02444701e59e0300050675fb0685f305273b01d40a0126020162040253560c105b00a9870364d00844be0184bc00c4ab02d4a301149b0017f00009db1040001ab0ad01001f0080762aa01b2a91812a71802a30915430cf15a00f2a50383f30372ad01593300520402500042941741500400f08e15804254201f0080100030513f303700700f93300520402500042941741515a00400f07860d01375d02b41505146908241601905600b60e05905903100201075f05844f01400506746b03a74301a0ac0030ab03d6ff0492fe03c00904215b0aa05d0221590ab5a417f5b90c05a00ba59e0301aa0390b10045eb0063f303700700f9330052040253560c105b00a9870364be0184bc00c4a301149b0010af0027f00009db1040003001b002200e15508015705b54f07f54b05a3ff07e3fb0245f707d5f305f74607c74201445207b44e0315a20bb59e0301aa0391b117e1530b454d0b53fd0b65f50b77440b84500b905800b05704600401000305141601941401345e01c00904230108360e02f60c01775202040a01260201615d00d00700f9330052040253560c105b00a9870364be0184bc00c4b20074a70794a50b34a30117f00009db1040006fe5a55a115a1580ab05c03d03d59602244701e73b01d0ac0030ab02075301c45f0815ae0890b10045eb0063f30372040253560c14b200749b0010af0027f00009db1040001ab05d02205141601941401360e02f60c0170aa0030ad01a74201444e03105800b05717d00201000517c2a801b2ab17b2a717a15600e15503c1530506fc179,
0x101c75202045f0810aa00305c0620ad01d30002873a01e5ae0ef2f704e2f904d2fb03f2fd03e2ff06344603b1b000540a0126020160b10045eb0063f30372040253560c13030279870364b200749b0010af0027f00009db1040000000091af09a1ad0f61a90951a709d5c70565a70f359b09659909e05800b05d0c32fd0552fb06c6f70996ef06b4770444570a84030983fb02444b06a44909c76b09774b0605fb0685f305273f04c73d0862ff0492f906f2f706e0ac0030ab00d6fe08300500530002205700c1ab01040a0126020160b10045eb0063f30372040253560c11b300805b00a9870364cb02e4ab02d4a301149f04b49d02c49b0010af0027f00009db1040001b000502b75c0784690e460d01370919a41500f42800e4160140ac0030ab00d0050053000220b10045eb0063f30372040253560c14bc00c49b0010af0027f00009db1040001b005700c05875e05946b0a360f01970b1990ac0030ab00d0050053000220b10045eb0063f30372040253560c14be01849b0010af0027f00009db1040004161b00570140fe7700fc47d0fd62108571d0fb0ac0030ab00d3000220050050b10045eb0063f30372040253560c14d008449b0010af0027f00009db1040004281b005700e10162108542900f41601960e02f41401360c0172040254d00844be0184bc00c7f00009db1040000ab00400d1981ac0091a70e71af1971a90ec5bc1035b20e95b00ee05600b05d0c32fd0e32fb19646c1024620b04600ed7081957601007560af7540eb41401360c0170aa0030ad0670590052ff0492f906f2f706e6fe0833000221ab01040a0126020160b10045eb0063f30372040253560c11b300805b00a9870364c00ff4bc00c4b60644b40ea49b0010af0027f00009db1040001b000500501444e07274305f6ee0bf5f20243fa0050aa0033000220ad0670b10045eb0063f30372040253560c14a301149b0010af0027f00009db104]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4277071872 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4277071872) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4277071872 12 c_Sw_m5s3_4277071872 (by decide +kernel)

theorem lb_m5s3_4277071872 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4277071872 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4277071872 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4277071872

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

def f_m5s3_4278120448 (x : Fin 5 → Bool) : Bool := (4278120448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4278120448 : List ℕ := [0x1000000000000000000004a40000000025800002080000420000000000000000000000000004b80000002d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011200000000000000000000000000000000000000000000000000000000000000000000000000000000040178029e0000108820000002ba00000000000000000000000000000000000000000000000000003559ac478600000000012000000000000000000000000000000000008f000000000000000000000000000000000000000017c000000000000000000000000000000000000000047c0000000000000000020f0682c6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f0022a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f6000007400000000000007d0000019004421e00000000000af800000000000000000000000000000000000000000000000000000000000000000000000000000000001f2009504e1c00004361800000015c0000000000000000000000000000000000000000002940000000000000000000046000011400000000000000000000000000000000000000000000000000000000000c4000000000008980000004080000008900000000000000000000000000000000005680000000044400000000000000000000000000000f42c01c6c351a0cc640000000000000000000000000000000002ce00000000000005a00000000000000000000000000000000000000000000000000000000000000000000000000000000010ac900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012593a80000000000a69268288a400000000000000000000000000000000000000000000000000000000000000000000000000b4800009e1da8578000000001446780000000000000000000000000000000b76700000000000000af0000000000000000006680000000000000000000000000000000002f0000000000000000000000000000000000000000000000000000002c4000000000000000000d000004a0ea744e1cce400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026c000000000000000000000000000000000000000000000000000000000000000000000000000000000d235c747e0085800004e8c800000000000000000000000000000000000000000000000000000000010a84b18b8000000000009200000000000000000000000000000000900000000000000000000000000000000000000000116009b80000000000000000000000000000000000000000000000000000000150792515cac9b140504a0e088142009,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a58000000003fc00c158314000081bf5fc009c9bc000000002c800000000000000000000000000000000000000000000000000000000000000000000005a000041000fc00194a800000000000a30000000000000000000000000000000000000016c00000000000000029b2600000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000098ac8000000000000000000cc000000000206f000000000001e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e000006c00000007099aa4000037000000036cd0000000002bc00000000000000000000000000000000000000000000000000000000000000000000014e00001740000000889a000000000000048c0000000000000000000000000000000000000000000000000000011a8e000000000000000000000000000000000000000000000000000000002f514000000000000000000000000000000000000000000000000000000009080000000000000000000000000000000156f9240000001e14a0000000000000000000000000015b00000000000000000000568000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000580000001de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000a40000003a9d00000002c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001600001dc0000399c800a380000000000000000000000000000000000000000005a00000000000000000000126000000000e90000000000000000000000000000000000000000000000000000002f800000000001ce00000000000000000000000000000000000000000000000000010000000000000003940000308000000000000000718003e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0a0cc863004ee7400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005400138000000000ae0013e55520000000b000000000000000000000000000000000000000000000000000000000000000000000004a4b49000001a8d200000000000000000000000000000000000000000000000000000000a60000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2b12853f0000000000000000000000000000000000000000000000000000000000000c3a0cf80000000000000000000000000000000000000000000000000000000000005027a0000000000000000000000000000000000000000000000000000000000002780000000000000000000000000000000000000000000000000000000000001f04b0000000000000000000000001003bc048e3c00000000084299e0000000000000000000004ebc5e4984ba592a000000000000000000000000000000000000000000000000000000000000000513b0e474452350d22875dae57e865d2e2653097c094600000000000000029d52a89fe3000001fa2ec83ec59567c8d3b1d6ed0100000da18a68460400001b2270683c00006e030240800001ba0100000000000554000000002a8000000000000000000000000000000000000000000000000000000000006c00000000000000000000000000000000000000000000000000000000000000000000000000000005c000000000000005800000000002a6000000000000000000000000000000000000000000000d80500000d7000015800000000000000000000002cc0000000006e00003580000000000000000000000000ac000000000b40000354000000000002a00001a84300001a60370385c400000000000000000000000000000000000157000000000000000000ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000704c6600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b800004f0000000ca1ebd80000610000000130700000000000000b1000000000000000000000000000000000000000000000000000000000000000001ea00000840000000903000000000000915200000000000000000000000000000000004ac01490000000000000132aa658000000000000000000000000000000000000000000000000000001c4f6d100000000000000005b000000000000000000000000000000000000281e800000000000000011000000000000066d8003c59000000000000000000000000000000000000000000000b28000000000000000005980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018067638000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4278120448 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4278120448

def c_Sw_m5s3_4278120448 : List ℕ := [0x10570af5bb1245a60ae05b00e98703000046b4561ad05c0331235591221520101550aa4090ad60112100200800512000901454309a15b07e15907d15707c3f70ac5ef0790ac0040ab01760301240b0326a811f69611e0b10055eb0063f303115d0110070079330012040224b20094b10ab49f02949b0020af0037f00009db0d20002a503211d6aa05c00400800304c55b05b1520101550aa00901454309a15b07e15907d15707c3f303115d01100700793300120402200040b2a503211c56711b1540101530a541601c60e03c0aa0040b104a0080080050480030a469311a54309a15b07e15907d15707c2a40772a30240ad0585ea05715d0110070079330012040224be01649b0020af0037f00009db0d20003f30310a841401860c01b0aa0040b104a00811956411815201015b11715911615711515507b15d0119330012040224bc00a0af0037f00009db0d20002a30ac0240242070952030352010341ff0331fd0321fb0315ea0050b009949b0022090227f00009db0d20002040221142020242011131fb1121ff1111fd11061b04b5fb0a95f507a5f305a5ef0790ac0040ab09920709c3560944cb01a4ab0364a502a4a305949f0292090220af0037f00009db0d20002040b009910f2000241ff10e20310d1fd10c1fb10b60c01b6020174bc00a4b20092090227f00009db0d20002062040ab09910a5650a841401860c01b0aa0040b104a0080080050485430a715a0d31590a60030776930990ad0582ad00b0070075ea0579330014bc00a49b0020af0037f00009db0d20003f32a42a22050770a655a10940a0126020170aa0040b104a0080080ad0580070070050480030775ea0579330015430784b200949b0020af0037f00009db0d20006923f32051590a610855b0a640a0126020170aa0040b104a0080080050485430491560d30030776930990ad0582ad00b0070075ea0579330014b200949b0020af0037f00009db0d20003f32a42a220515a1580d31071540101530a50080080050480030a469309954309a2ad00b15d0110070070009323f32a42a215a1581560d301015505615305500054315c15a15815609a1062aa0132a91052a71040006932ac2a42a20991036ff0472fe0272fd0542fb0a37081022f910105800f0570532f70a25b90a15af0a030302605b00e98703000046945f3001a905c0971001aa00d1af0ff1ad0761a90461a703b1b300c9870300002fe2fc2fa2f82f61b005d0960272f70452f90442fb0392fd0383010501b000d1a909f5bb0fe1af0521a70515b90fd2ff09e7090fc1ad09d1ab03a5af0fb46b0fa4690f945f0f805800f05709505d0f760f0f660d0f56030f44460f30b009c3560943030261b300c05b00e9870304be0164bc00a4b20097f00009db0d20005eb2070950272f70452f90442fb0392fd0382ff0753010501b000d1af0741ad0731ab09b1a90721a70715960f23030261b300c98703000044705c05709509a34d09534f0963510973530f13550f034b0942060ef9870303590999db0d20003560940242030352010341ff0331fd0321fb0315ea0050b00040ad03776a0ee0ab0237530ed35209a3550ec3510d634f0d534d0d434b0d33570eb2070ea2050019320304cb01a4b200949b0023590992090220af0037f00009db0d20009870300242030352010341ff0331fd0321fb0315ea0050b00040ab02575d0e90ad09874a0e82050019320302070974bc00a4ab03649b0022090220af0037f00009db0d20009873510d60242030352010341ff0331fd0321fb0315ea0050b00040ab02575d0e70ad0707440e62050019320302070964bc00a4a502a49b0022090220af0037f00009db0d200098734f0d50242030352010341ff0331fd0321fb0315ea0050b00040ab0237530e50ad04f73e0e42050019320302070954b200949f02949b0022090220af0037f00009db0d200098734d0d40242030352010341ff0331fd0321fb0315ea0050b00040ab0237530e30ad04373c0e22050019320302070944b200949d04249b0022090220af0037f00009db0d200098734b0d30e17ed0e07ef0df3f20de4460dd0060dc05a0db7f100249a0da9320309860d90ae0d87f30d77eb0d67e90d57e70d47e50d37e30d20009db0d2,
0x102e6b606b41601c60e03c2ab0192a30240aa0046aa05c0ad07900400800304c56703e55b05b00901415201054309a15b13e15913d15713c15513b40a0126020172a50320b10055eb0063f30312ad00b15d0110070079330012040224be01649b0020af0037f00009db0d20003001b01a705c03407459601f44701e73b01d0ac0040ab02575d0284690c45b80521ae00d1a90461a703b1ad0762f913a2f71392fd05470809e7160630b10055eb0063f30312040223560941b300c9870304bc00a49b0020af0037f00009db0d20002ff1b01aa05d02000d1ab03a1af0745af02c1a90461a703b1ad07659601f05c00f0570640590bf45e0157520207160636ff0472fe0272fb0702f90582f705730104a2fd0341b104847702b44701e76b03773b01d0ac0040ab0170b10055eb0063f30312040223560943030261b300c05b00e9870304cb01a4b200949b0020af0037f00009db0d200060201703a1aa00d1ad0735af02c1a90461a703b59601f05c03445e01544701e75202073b01d0ac0042f90582f70570ab0171b10381af0900b10055eb0063f30312040223560941b300c9870304b200949b0020af0037f00009db0d20006022fd03409a15704954201400800800307715b0c31590c21aa00d1a70bb5ae05341401860c0c175d02846913841601c60e04e75f02d46b0c070b1371a903405600f0590bf47702b45e01576b0370050797520200ac00430104a0ab0171b10381af0907160627090541ad0be0b10055eb0063f303115d0110070079330012040223560941b300c05b00e9870304cb01a4be0164bc00a4b200949b0020af0037f00009db0d20006022fd05c03413615201015b13515507b2a201315908f2a908e55308d6a308c40308b5fb0a92a70bd15708a69d0bc54d0893fd0615f507a5731342ab0886c308742303d61b04b2a50322ad00b15d0119330012040224cb01a4ab0364a502a7f00009db0d20000ad00507913356504d15401015706a15303e56613215d01193300120402200041741515a15800307700f0570530590655af0bb5980671a600d1ab1311a903405d07045e01544906075202073d0430ac0040ab0171b10391af0861ad0850b10055eb0063f30312040223560941b300c05b00e9870304b200949d04249b0020af0037f00009db0d20006022fb07002c5ae03a45e0151aa00d7520201a703b1a90460ac0042f70572f90580ab0171b10391af0861ad0850b10055eb0063f30312040223560941b300c9870304b200949b0020af0037f00009db0d20006022fb05d0700721a800d59601f1a703b05c00f0591301ab12f6ea0b405706445e01544b07f44701e75202073f04f73b01d0ac0042f70570ab0171b10441af0ba1ad0b96ff0690b10055eb0063f30312040223560941b300c05b00e9870304b200949f02949b0020af0037f00009db0d20006022f905800f05906505d01f5980675970711a600d1ab12e1a90a205706445e01544906044701e75202073d04373b01d0ac0040ab0171b10451af0b81ad0b76ff0680b10055eb0063f30312040223560941b300c05b00e9870304b200949d04249b0020af0037f00009db0d20006022f705700d1af0841ad0b61ab05d1a70675c70665a90b55a105f59906505800f1a903405d0962f90b46eb12d3f70ac0570646ff12c2f712b4590b374d12a45105e7450705ef07940b1296f11282ff0632fd0622fb0837170826ef0811b104845e01547702b42303d3fd0613fb08044906044701e75202076b03761b04b5f507a5f305a73d04373b01d0ac0040ab0170b10055eb0063f30312040223560941b300c05b00e9870304cb01a4b20094ad0b24a502a4a305949f02949d04249b0020af0037f00009db0d200060230104a12759601f05c0503000272f70452f90442fb0392fd0382ff0753f30313030269870300004461b10480af5bb12605600f05d01f59709b05905f45105e44701e74507073b01d5a005d35609405b00e9870304a502a49b0027f00009db0d200046b1ab0ad0350a05ae05305600f0590b145e01544b07f75202073f04f0ac0040ab01759a0b00b10055eb0063f303120402235609405b00e9870304b200949f02949b0020af0037f00009db0d20006021a905c03412505800f,
0x16aa02140a0126020172a50322ad00b9330012040224bc00a7f00009db0d20000ab00304a14d15a01015908f2aa0132a908e2a70bd15708a55308d6a308c69d0bc54d0892a50322ad00b15d0119330012040220004023fc2a215415200800503414c45709274b0ca6f614b5fa08b2040223560944ab0367f00009db0d20004033010ab0590200132a90412ab0196b406c6aa0210020080050893fd0615f50d074405e45005f05800f05706e05d02c46802841401845e01575c02560c01b7520230aa0040ad04a2a70c72a303456706a54c08a15601015504615303b00902015b0c31590c25b90cf5ae03a5ad0ce5a90cd5a40cc5a005d1aa01f40a0126020172a50320b10055eb0063f30312ad00b15d01100700793300120402235609405b00e9870304bc00a4b20094a502a49b0020af0037f00009db0d20003001b001f0132a903f2a702e6b606f2ab0192a302f41601c6aa02160e04e00200875f02d00507946b03540a0126020172a50322ad00b0070079330012040223560944be0167f00009db0d20005661ab0ad00804a05c6ab0192aa0132a90412a70406b406d41401860c01b0aa0040ad07900400800304c2a307b55b0c556504d40a0126020172a50320b10055eb0063f30312ad00b0070079330012040224bc00a49b0020af0037f00009db0d20005b85ac5a51550080460132a903f2a702e6b606b41601c60e03c2ab0192a30240aa0046aa05c0ad07900400800304c55b05b56703e40a0126020172a50320b10055eb0063f30312ad00b0070079330012040224be01649b0020af0037f00009db0d20005b85a85a115300803b0080050790030210090200ac0246ab02f40a0126020170070079330012040220002a315a1580340101570491550561530555420143f303115d01193300120402200015a15800902004a0aa0040ad01d73a01e44601f05c03b5970721a800d1af0531ad0461a70342ff0200b10055eb0063f30312040223560941b300c98703049b0020af0037f00009db0d20003001b01aa01f01d0ac00473a01e0ab04a44601f05c0345970711ad0912ff0205b80510b10055eb0063f303120402235609449b0020af0037f00009db0d20003001b01aa1a70340902fc0272fb0862f90ba2f70b83030269870300003002fe1af05309f5bb14a1a800d1af0521a70515b90c446a02d75e0c946802875c0253560941b300c9870304be0164bc00a7f00009db0d20002fe1b01ac1aa0ab05d04a0040ab0230ad01d75301573a01e45f02c44601f05c0be2fc0272fb0852f90b92f70b75ae09d5970730b10055eb0063f30312040223560943030269870304b200949b0020af0037f00009db0d20003002fe1ad0460101590781570491550561530555420140080534051494090ad5fd14860114774c0b37501464580b545c14500304a42303d61b0cb40308b76a02b5fb0ca47606674a09205800f45603305706e46a02d41601c46802841401875e0c960e03c75c02560c01b2a30240aa0040ad04615b1445ac1435a80b65a60ae5c60c85b90911ac00d1af1421a70341a903b05d0207160630b10055eb0063f303115d0119330012040223560941b300c05b00e9870304cb01a4be0164bc00a4b10ab4ad0b24ab03649b0020af0037f00009db0d20003002ff1b01aa02001015303e15504d56606b56406d1570c76b702e6b504041601c4140182a601360e03c60c01b2ab08815908f2a908e0aa0046c308755308d6a308c0ad0790040082a50320b10055eb0063f30312ad00b15d0110070079330012040224be0164bc00a49b0020af0037f00009db0d20004224084044022a215a0080020530132a90412a70402ab0192a302f6b406c6aa02140a0126020172a50322ad00b93300120402200041741515a00304a00f0570c605906647702b76b03735609405b00e9870304cb01a7f00009db0d20007175c75a70ad05c0460101550c515305b55a04c00200800901454309a0050790ac0040ab03b15b14115914015713f40a0126020170b10055eb0063f303115d01100700793300120402249b0020af0037f00009db0d20003001b01a905c03b09746802845e01575c0257520233560944bc00a4b20097f00009db0d20003001a90ab05c03b0132a903f2a7,
0x101575202345f02c0aa00405c0500ad01d30002773a01e5ae1682f70452f90442fb0392fd0382ff0754460481b000140a0126020170b10055eb0063f30312040223560943030269870304b200949b0020af0037f00009db0d200000000d1a91671a71661af0841ad0c85d01655d21645c70c605600f05916347702b46716276b0cb75b16171616061a03d70615f60a15e05d09642208741215d2fd0542fb0a36c20886b215c70815b2aa0132ff0472f90692f706800400848215a4801594140182a91582a71576fe0931ab02000304a77615677415560c01b6ab0102a302430001f0aa0040ad02100901454304940a0126020172a50320b10055eb0063f30312ad00b0070079330012040223560941b300c05b00e9870304d61544d41534cb01a4bc00a4bb15249b0020af0037f00009db0d20001b000104d15401056406d15b1516b50412a80132a70251590d115706a15303e56606b41601c60e03c6b70282ab01900400841401800304a60c01b2a30240aa0040090145430492a50320b10055eb0063f30312ad00b15d0110070079330012040224be0164bc00a49b0020af0037f00009db0d20006ab0ac01015015a01015504d56406d6b504000400841401800304a60c01b1590d115706a15303e0090145430493f303115d0110070079330012040224bc00a7f00009db0d20005672a70ab0250671a600d1af0845c706659906505800f0570c046a02d05d0962fb0832fd06275e04e70b14f6ef0811ad0911a90a171708260f01c41706f6b70286aa0213fb0804490605b802542303d61b04b47702b76b0370020080050795f305a73d0432ff0472f90692f70686fe0931ab02030001f00901454304940a0126020173f30310070079330012040223560941b300c05b00e9870304cb01a4be0164a305949d0427f00009db0d20001b00ad02103f2a80132a702e2a314e2ab0192a50322ad00b9330012040220006b76ab0280132a903f2a702e6b606f41601c60e04e75f02d46b0334570921ac00d1a90252a302f74b0981af0521a705105d0962fd0622ab0192fb0837170826aa0216ef0812ff0472f90692f706842303d0020083fb0806fe0931ab02061b04b0050795f305a30001f00901454304940a0126020172a50323f30312ad00b0070079330012040223560941b300c9870304cb01a4be0164ab0364a30597f00009db0d20005b81b00ad0250132a90412a70406b406c41401860c0c175d02846906e05600f0590b144b07f73f04f59a0b02ab0192a302f6aa02100200800507900901454304940a0126020172a50323f30312ad00b00700793300120402235609405b00e9870304bc00a49f0297f00009db0d20005b81a90ad05c0250132a903f2a702e6b606f41601c60e04e75f02d46b0352ab0192a302f6aa0210020080050790ac02000901454304940a0126020172a50323f30312ad00b0070079330012040223560944be0167f00009db0d20003011ab0200d05f406174405e3fc03445005f40302015504615303b05800f05706e46802875c0255b90cf05d02c5ae03a5ad0ce5a90cd5a40cc5a005d00400845e01500304a7520232a30240aa0040090145430490b10055eb0063f303100700793300120402235609405b00e9870304bc00a4b20094a502a49b0020af0037f00009db0d20003011ab0ac0200a715a01015907815704915505615305515d0119330012040220005430490132a90412a70406b406c4140182ab0192a302f60c01b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4278120448 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4278120448) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4278120448 12 c_Sw_m5s3_4278120448 (by decide +kernel)

theorem lb_m5s3_4278120448 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4278120448 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4278120448 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4278120448

def f_m5s3_4294901504 (x : Fin 5 → Bool) : Bool := (4294901504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294901504 : List ℕ := [0x10000000000000000000000000000000000009800000000000000000000000000000000006100000000000000009780000000000000005fc9e4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031800000000000000000000371b000d2000023d1c6a00000840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001480000000000000002a4c5a88000000000000000000000000000000000000000000000000000000000000004e8000084c220e0000000783b1d154a8008c80000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d800000000000000000000000000000000000000000000000000000000000000000000000240014e00000000000000000000000000000000000000128009f0000000008d0000052000fc000000000000017000ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242009116cc33f42a1106000000194000000000000000000000000000000000000000000000000000000000000000003600000002d0000000000000000000000000000000000280000000001640000000008aa50000000002c00000b32012c4a1e0e87036000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009047e3c0000000000000000000000000000000000000000000013b00000000000000000000000000000000009300001a8000000168926bb580000ac800b964b1d8ac200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b28021eb588c4156000000000006eb71b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037cf62357ab95a00aec3a1a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019600000000000000000142618007000a6ca8dc44a18010e9735a592a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026600624c94c00000000000000000000000000000000000000000000000948000000000000000000000000002ec00000041a0b04248017c885eaf0f2750a01c16220480c3211,
0x10000000008e000000000000000000000000000000000000000000000000000000000000000510000000000000000000000000000008a00000014568d800000320023a00a3348015e00000547ca5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002be000055000b70000154000000000006d0000000000000000000000000000000000000000000000000000000025c00000000000000000000000000000000000000608000000000000000004b4000000000003d764927a0000000bea90044c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033400000000000000000000000000000000000000a300000006633d3000004680000003413800940000086b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c0000004c544000000000c90000000000000000000000000000000000000000000000000000000000001280000000000000000000000000000000000009cae80000002840000858010c00004280028758e40000000005a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f0000000000000000000000000000000000000000000300000000f7000000000000a40000003d8000000000340000001f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000278980048df6007abcde2006c80000000000000000000000000000000000000000000000000000000000000000258000000000007a0000000000000000000000000000018000000000000003c80000958000000000000000780005f410000001250000000008100203007fbf9fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052c0000005228e000000000000000000000022c00d30000000000023000de6a8000000190006200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab5540000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059131c000001f4000000000000000000000000000000000002180004448000000000000000000fcb0589cce4713814400000000000007c000000000000000000000000000000000000000000000180bc7f402050549000000000a03419eceae56eb558abd4c000000000000027ce26e009b104c489244d59077639d940f94f3e81a65563a056740500800007384c421800001d4060284000004d004007a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001150000000000000000000000000000000000001980000000000000000000000000005400000000000000780000e600000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ca0c00001c80000000da00000000000000000000000000000000003e000038c000000000001700001c41600001c204773b5df160000000000000000a70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001180000000000000000000000000000000000000000000000000000000000000000053c00000026522000000000000000000000000000570000000563c45c0000318000000238900000000006a4d230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016c00005400000000d040000000000d8660000000000000000000000000000000000000000000000000000000013a2c0000000000000000000000000000000000004e09e68000000000000026c4c0000000000e748007c535c0000000000000114000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294901504 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294901504

def c_Sw_m5s3_4294901504 : List ℕ := [0x154b1271560081530481550ba15b0865450855470b95630b80004123fa3f63f415c15800507100a20503f20103e2030601ff0841fd0831fb0825eb0b760c0235fa01f0aa0020b10703f21263000132ff1253511246e61230ad03d73a02e35600720706f30301298702a4bc00e4aa00b49b0032090090af0017f00009db0e000074b5964472fc2fa2f82f605907012240312135407c5fb0b520400a20302420101d1ff01c1fd01b1fb01a5ea00d20706f4aa00b49b0032090097f00009db0e000074b3500b107007434b06f34d07034f0713510723530b03550af35707d3590739db0e000020706f1204560b605801805705e4460b205d0b15fb0b55ea00d0b007d5a60b45970221ac09905b01798702a4aa00b49b0037f00009db0e000035720707d11f1aa0211a911e1a711d1af0b35b911c5c511b05801805705e59707a1b105f3000e393309947511a46911948511861911760d1166291154460b220507c05d0b15ea00d0b007d35607434d07034f0713510723530b03550af34b06f1b302005b01798702a4d80794c81144bc00e49b0033590737f00009db0e00002071ac09907a1ae0211ab0ae1a90ad1a70ac1b302098702a0005971b01ac07a0211af07a1ad0221ab0ae1a90ad1a70ac59605e05601805911372409d4301120060991b10ab1b302005b01798702a00093348444705c0990132f70812f90802fb07f2fd07e2ff05d1b011130301298702a0009323543002040e309e20000a20305c1ff0591fd0581fb05760e05660b04c5f302b5ef0265ed0250ac00220707d4be0144bb0114a301e49f01649d0152090090af0017f00009db0e000075e3572040b00aa09e04c0ac00260a02d0b107c4bb0110af0017f00009db0e00004133542050aa0e11101aa0211a910f1a70aa5a60a91af0a41b302098702a0004664574461b01ac0570a910e5a60a905601805907b05d03c5b605b59707a05b01798702a0004664574461af0a410d15800815710c15510b5810a84300a76280a60aa0020b104b00801000510a6950e30031092a30e11530485450a03f40a42ad00515d00400700f0ad0254d807949d0150af0017f00009db0e00009325ed2a420515a0a01082aa0062a91072a71060006952ac2a42a20e30062ab03b2a903a2a703969203800401000302c3f204a5ea00d0b00020ab0e20090a05670375530a55430781520081591051571041551032a30e12ad00515d00400700f3f40a40ad02549d01549b0030af0017f00009db0e00009325ed5452a420515a0a01026a30a32aa0062a90362a70356b60a20040100030a141604940205a2ad00500700f60e0775fa01f4be0144aa00b7f00009db0e00009325665522a42a22050ab0080e20a000809f54404815200815d0041590471570761550750009323f52a315a0e11013000132ff1002fd0ff2fb0fe2f90fd2f70fc30301298702a00072443109d00a20302420101d1ff01c1fd01b1fb01a5ea00d0b00020ad03475a0fb0ab03374b0fa3520743550f93510e434f0e334d0e234b0e13570f820709d20500c93202a4bb0114aa00b49b0033590732090090af0017f00009db0e000098702a00a20109e1ff0591fd0581fb05760e0565f302b5ef0265ed0250ac0020b100d5eb0e42030f775f0f60ab04675d0f520500c93202a2070724be0144bc00e4a301e49f01649d01549b0032090090af0017f00009db0e00009873510e400c20400a20709d93202a20101d1ff01c1fd01b1fb01a2090099db0e00009875eb2020e400a20302420101d1ff01c1fd01b1fb01a5ea00d0b00020ab03374b0f40ad09c7420f320500c93202a2070714aa00b4a301e49b0032090090af0017f00009db0e000098734f0e300a20302420101d1ff01c1fd01b1fb01a5ea00d0b00020ab03374b0f20ad09b73e0f120500c93202a2070704aa00b49f01649b0032090090af0017f00009db0e000098734d0e200a20302420101d1ff01c1fd01b1fb01a5ea00d0b00020ab03374b0f00ad09a73c0ef20500c93202a20706f4aa00b49d01549b0032090090af0017f00009db0e000098734b0e10ee7ef0ed7ed0ec4460eb3f20ea05a0e97f100349a0e800609993202a9860e70ae0e67e90e57f30e47eb0e37e70e27e50e17e30e00009db0e0,
0x115d00400700f0ab05593300c4be0144bc00e4a301e49f01649d01549b0030af0017f00009db0e000075e75c73a2050560062ab03b2a903a2a70392a50542a305369203800401000302c5430782ad00515d00400700f3f204a93300c00904b5ea00d49b0037f00009db0e000073a2050b10610062ab03b2a903a2a70392a50542a305369203800401000302c5430782ad00515d00400700f3f204a00904b93300c20400a20302420101d1ff01c1fd01b1fb01a5ea00d0b004820706f49b0032090097f00009db0e00002fc1ad05904804e15a0082aa00615706d1550432a50691530372a90362a70352a306856404d6b40675660666b60650020100050711590724140614160700090273fb06b3f704f3f50443f303f20400a20113e5430782ad00515d00400700f9330644130313000132ff03070702920305c4670191ff0591fd0581fb05760b04c75b0345f302b5ef0265ed0255eb0520ac0020ab01f5fb0482fb0cf2f90ce2f70cd5bb0925b909135600720706f30301298702a4bb0114aa00b4a301e49f01649d01549b0032090090af0017f00009db0e00002fc1ad0b005904802f75e05646b08960f04970b08a35600720706f98702a4be0147f00009db0e00005ba4163012050ad05907002846906375c06270908b60d05135600720706f98702a4bc00e7f00009db0e00005b84143012050ad05906100815909615706a15509515309456209300804815b13d41302d41405160b04560c0230aa0020ad03475a0194660291b105d7060302fe01330107c00307415d00440205a93300c2040736e713c44707074a13b4560b65bf13a5a60b42fb0cf2f90ce2f70cd5bb0925b909159702235600720706f30301298702a4bc00e4bb0110af0017f00009db0e00005fb2fc1ad0b005904809061308f0aa00241b0cc0ad0cb56b0ca5f80c91520084000c81570c71550c66bb0c56a00c42a40481590472ab0416b304200401015d00400700f00307493300c4c20324a906c0af0017f00009db0e000041541240320515a0b00080480062a908e2a708d6b408c2a30755650431540081530485450853f50445ed0a015707d0040100030742ad00515d00400700f15904793300c0004154032aa2a420515a0b00080480612a60062a50882a30472ad0052a90400009322aa15900804701946602975b04570603160a02d0aa0e14120426b20412aa0062a90402a70612a30471580081530485450853f50445ed0a015b0871550ba15707d2a51395470b96971383f707c0040100090273f30be5430782ad00515d00400700f35505093306435600720706f98702a4bb0117f00009db0e00006e63012050b005900207c1372a80062a71362a31352ad0052ab04e0009322a415b0080870402a80061580712ab0413fb06b3f704f6b30425f302b5ef0264130e10ac0020ab0e22a71345670c25530c33f50445ed0a02a30762ad00515d00415b08635505093300c56306a4a301e49f0160af0017f00009db0e00002a42051570b000800507d0bf44a0c073f1336ea0c10aa0020ad0265ee04f35600720706f98702a49f0160af0017f00009db0e00003f73012050b005907c0bd15a0081590871570bc1550bb15307800054315c0780a32aa0062a90400090273f302c2a70612a50882a304754308715800815b1321551311530a56a21301570c35520a12ad00515d00400093240300307404e15a0082aa0062a50691550431570c21530372a90362a70352a30686b406756404d5660666b60650020100090730050711590723fb12f3f512e6ef12d6e912c44f12b44912a74309c3f70c16eb0c044b0bf73f09b73d09a2ad00515d00400700f41408b4130313f30be41608a9330643000132ff03070806370702970a08946802846701946a02f75c06275b03475e09e0ac0020ab02360d03e20000a2030601ff0841fd0831fb08235600720706f30301298702a4bc00e4bb0114a301e49f01649d0152090090af0017f00009db0e00006e65fb5be5ba5b82fc2fa2f82f62040b005907300815b0bd1570bc1550bb1530785420270003f43f215c15800907312956404d0020100050426b20412aa0062a90400090272ad00500700f2a70612a50882a30475430870009324154123fa3f2159072128,
0x102905801805702446e06e46a02f1ad04876209875e0551a901e1a701646701975b04560a02d46802820403675c04635600720706f3030121b302005b01798702a4c20324be0144bc00e4bb0117f00009db0e00004130ab05c0120d42fa0132f91572f71562fd0dd7080635b90d53010312ff03070702905801805702446701975b04560a02d46e06e46a02f46802820403676209875e05575c04635600720706f30301205b01798702a4c20324be0144bc00e4bb0117f00009db0e00004131a90ab05c01e0d22fc0132fb1552f915470a0896f61532f71525bb0d35a70aa3010312ff03070702905801805702446701975b04560a02d46e06e46a02f46802845609720403676209875e05575c04674a03335600720706f30301205b01798702a4c20324be0144bc00e4bb0114aa00b7f00009db0e00004131a70ab05c0160402a80062ab0412a71512a50c42a31501580716b30426a10c800401000307440205a5fa14f4010c93fb06b3f704f3f504474b0974570345f90cb5f302b5ef0265ed0250090275430784130e12ad00515d00400700f3f303f35505093300c5eb0522040360ac00235600720706f98702a4aa00b4a906c4a301e49f01649d01549b0030af0017f00009db0e00000b00aa05c01505f3000132f70812f90802fb07f2fd07e2ff05d1b003430301298702a0004570ad05c0340dc1aa0211a90db1a70da5a50d90580180570a91af0a44550d846701975b0347490d744702e1ad04873b03d35600720706f1b302005b01798702a4bb0114a906c49b0037f00009db0e00004571b00ad05c03404c60a05c0ac0020ab01f5fb0604bb0114aa00b0af0017f00009db0e00002030b00370020ad04c0ab01f60a05c5fb06020200a2010361fd01c1fb01b1ff01d0b100d5eb01a20706f4bb0114aa00b49b0032090090af0017f00009db0e000020405c03601330105f2f70812f90802fb07f2fd07e1b00211af05b2ff0301ab0dc1a90db1a70da5b707b7070295a50d905801805702446e06e76214e46a02f75e09e46802875c06261314d4670194550d875b0347490d70ac0020b100d0ab0235eb01a1ad04860d03e35600720706f3030121b302005b01798702a4c20324bc00e4bb0114a906c49b0030af0017f00009db0e000020420105c03614c56514b15a00815909615706a15509515309456209300803515d00493306441408b41a14a41608a4130317071493000132ff1485b605b1ae0211b10242f91472f71461ab0d61a90d55b80d12fb0d47081451a70d35ba0d02fd0d270a14470e1431ad0483030121b302098702a00046f46b46946605c0570240c52a40062a90362a70356ba0cc6b60a22a309f56b0ca56703715200815706d56404e15b0861590475630b81550432ab0416b304200401000304d2ad00515d00400700f00093241b41741541200803508e2a80062a708d2a50c72a30766b408c1560081531422ad00515d0040009325644152aa15a15815400504e0c62a40062a30752a908e2a708d6b408c5650432ad0050009324152aa15500800504304e2aa0062a506915a0081591412a306815706d15504356404d6b40671530375660662a90362a70356b60652ad00515d00400093241741500800304d01330105f2ff05d30301298702a0002fc2fa2f82f61b105c0240845fa01f0aa0020ad02b5f20594aa00b4a301e0af0017f00009db0e00001ff0b001d0835fa01f0aa0020ad0265ee0584aa00b49f0160af0017f00009db0e00001fd0b001c0825fa01f0aa0020ad0255ec0574aa00b49d0150af0017f00009db0e00001fb0b001b02420200a20101d1ff01c1fd01b1fb01a20706f2090099db0e00005eb20401a00a20302420101d1ff01c1fd01b1fb01a5ea00d0b009e20505673b14044705e0ab05575d02875f02f4690d146b0d00560180590482fd13f5bb0925b909159702235600720706f05b01798702a4be01449b0032090097f00009db0e00001ad05c04804e15a0082aa00615706d1550432a50691530372a90362a70352a306856404d6b40675660666b606500201000507115907241604960e0560090274140513fb06b3f704f3f50443f303f4130e160c0625f302b5ef0265ed0255eb0523550500ac0020b10615430782ad005,
0x107a1ad02259603c44702e73b03d0ac0020ab02360d03e20000a1ff01d1fd01c1fb01b2030370b100d5eb01a20500c1b10ab93200405c00835600720706f98702a4bc00e49b0032090090af0017f00009db0e000000003f3f20de5eb0521b007a1ad02259603c44702e73b03d0ac0020ab0042040050b101205c00835600720706f98702a49b0030af0017f00009db0e000093200403541a08f41604941300b41405100900461209060e0772040050b101260c0234c20324be0144bc00e7f00009db0e00009320ab00407a1ad02259603c44702e73b0b70aa0020ad0525ea03f3f202754307815d0041b10df2040050b101205c00835600720706f98702a49b0030af0017f00009db0e00009320090040050090df1b007a1ad02259603c44702e73b03d0ac0020ab02360d03e20000a1ff01d1fd01c1fb01b2030370b101205c00835600720706f98702a4bc00e49b0032090090af0017f00009db0e00009322040050062ab03b2a903a2a70392a50542a305369203800401000302c2ad00500700f3f20de1b007a1ad02259603c44702e73b03d0ac0020ab02360d03e20000a1ff01d1fd01c1fb01b2030375430780b101215d00405c00835600720706f98702a4bc00e49b0032090090af0017f00009db0e000093220400800505035400b9db0e00004132050b000b0211af0b31b11641ad1631ab1621a91611a71605b915f5a715e5b615d46802845609740205a46701975c04674a0335fa01f75b0450aa0e160a02d05c00835600720706f1b302098702a4bc00e4bb0114aa00b7f00009db0e000041335420500b0062ab03b2a903a2a70392a50542a305369203800401000904b00302c3f204a54307820401a2ad00515d00400700f5ea00d49b0037f00009db0e00009320b10120062ab03b2a903a2a70392a50542a305369203800401000302c3f204a00904b5ea00d0b00155430782ad00515d00400700f93300c2040360ab00849b0037f00009db0e000005c00800815b15c15909615706a1550951530945810a85620934300a70080354130126280a615d00493300c41a08f41604941405120403661209060e07760c0234d80794c20324be0144bc00e7f00009db0e00000ab05c0080dd2fc0137080632fb15b2f915a2f71595b90d61aa0211b11581af05b3010312ff0305b707b707]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294901504 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294901504) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294901504 12 c_Sw_m5s3_4294901504 (by decide +kernel)

theorem lb_m5s3_4294901504 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294901504 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294901504 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294901504

def f_2 (x : Fin 5 → Bool) : Bool := (4277071872 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4277071872

def f_3 (x : Fin 5 → Bool) : Bool := (4294966784 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294966784

def f_1 (x : Fin 6 → Bool) : Bool := (18446462525700571136 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨3, by omega⟩ ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4278120448 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4278120448

def f_6 (x : Fin 5 → Bool) : Bool := (4294901504 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294901504

def f_4 (x : Fin 6 → Bool) : Bool := (18446462525717348352 : ℕ).testBit (tableIndex x)
theorem req_5 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨2, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨2, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem req_6 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨2, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem sub_6 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_4 (insertBit ⟨2, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_6]
  exact lower_6
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_4 ⟨2, by omega⟩ ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366683253961698141631246583726080 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104427__k8

theorem PEqualNP.Outside.V_meta_104427__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253961698141631246583726080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253961698141631246583726080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104427__k8.upper, PEqualNP.Outside.V_meta_104427__k8.lower_0⟩
