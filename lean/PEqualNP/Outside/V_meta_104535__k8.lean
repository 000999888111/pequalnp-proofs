import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104535__k8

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

def f_m5s3_4278124032 (x : Fin 5 → Bool) : Bool := (4278124032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4278124032 : List ℕ := [0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008280000000000212008dc6a33188b800000000000000000000000000000000000000000000000000000000000000000000000000000000002880000000000000000000000000000000000000000000000000000015b000000000000000000000000058510000000000d40000000016000000000000000000000000000000000000000000000000000028600001a4000000000000000000dc000000000002100146000000198720032d940000002e76c000000000000000000000000000000000000b90000000000000000000000000005ac00000000000000000000009100000007b000aaad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005880000000000000000000000000000000000000000000880000000000000000000024002f000000000000003c0018200000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000cc00000000176007b80000415d00172b8000000000220a000c00000000000000106000000000005f8000000000000000000000000000000000000000000000000000b880000005f0000000000000000000000000000000000b80000000002f400000000000000000000000000000f3300bc28130904420007f001fa007e3edf40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ce0000000000000000000000000000000000000000000000000000000000000000000000000000002b20000000000000000000000000000000002180000000004f271340000000028200000000000000000000000000000000000000000000000000000000000000000000000000004de160000000000000000000095800000000000a000000012e674ec44000000001a47468b419e00000000000b55a6d0000000000000000000000000000000000000000000000009f8000000000000000000000000000000000004d80000000000000000026800004b4cc9332990c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f000000000000000000000000000000000000000000000000000000000000000000000000000000000bb800ac00004bd085900000000000000000000000000000000000000000000000000000000000000000000d80000000000000000000000481400000492ec7000002752e2e1747c0000000017541000000000000000000000000000000000000000000000000000000000000000000000000000000000002dc80641bca4910c86c0e17060101e08,
0x10000000000000000000000000000000000000000000000000000000000000000000000000054eaa0000000000000000000000000010f0000000c50000000004c0000000aa09c0000000024f42005e8000000000000000000000000000000000000000000000000000000000000000000000440000000546720000000000000000000096000010e000000000262dc00004d801f2000012c0086000019c76000000000000000000b30000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000004e00000000000000000026a0000000005e6f002140000001e400000000054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a68000000000000000000000000000000000000000000000000000000000000000000000000000000005800000000000000000000000000000057000000161a900000002d8000000531840000000016200000000000000000000000000000000000000000000000000000000000000000000000000001b400000052c00000000000000000000008f80000a100000014a9948c00002d00000003c800003f00214e73000001920000000000099b1c000000000000000000000000000000000000000000000000000002e800000000000000000000000000000000000000b6800000000000000000000000000000008143800000000000a600002b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016400000000000000000000000000000000000000000007a000000000000000000000a80000003a4000000000ee0000001dc000000000000000000000000000000000000000000000000000000000000000000000000000000000b200000000000000000000000000000000000000000004300000000000001c600000a4000076801cee5000004a000000000e8000000000af0000000000000000000000000000000000000000000000000000000000000000029000000000000730000000000000000000000000000028e00000000000003900000a30000000000000000710006c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001580055eac0000000000000000000084318009600000000000000009a4c8000000005ee4c0000000000000000000000000000000000000000000000000000000000000000083000d0000025000000000000000000000008380000004a8000000000013800000000000668000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928000179000000000000000000000000000000000000000000000000000000000000000005e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e96f00000000000000000000000010181402070400002500090a7dde000000000000000000000e3c1e28f46a2d120000000000000000000000000000000000000000000000000000000000000003c239189049251ed6cb55a2cd54a95429e2d158a44e250d000000000000027d3d9e4ee6200521aa3a7128c70d69e8f3add4ec0100000da15a400c0300001b2180b03800006e068160d00001ba01000980000000000000000000000000000000000000000000000000000000000000000000000000000003080000000000000000000000000000000000000000000000000ad0000000000000000000000000000840000000000000050000000000005a000000000000000000000000000000000000000000000001700000000000000000000000000007400000000000d80480000d7000002a0000358700000000000000000000000000000000000760000354000000000003a00001a88800001a6057037dc23d0000000000000158ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bb450000000000000000000000000000000000000000000000000000000000000000000000000058c00000000000000000000000000000000000000c400000012a1900000006180000001608c000000001247f578000000000000000000000000000000000000000000000000000000000000000000000005400000004a4800000000000000000000000000014e00000003918bd40000a600000000f8d000a500000c45f1b800000000000015c228000000000000000000000000000000000000000000000000000000011c7e000000000000000000000000000000000000461f4000000000000000228000000000001e6d800f8203a80000ff0000000007c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000165000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4278124032 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4278124032

def c_Sw_m5s3_4278124032 : List ℕ := [0x115a09903e00807055305b15600b1530971550996931211590a32a309415d00a93300120400620708a2030132010121ff0111fd0101fb00f2090059db0d20005eb4022a72a415a09701a2a90342ab0412a70a26b405a6a405941402340404060c0225fc0330aa0030b103c6280544300530040070091202a309d6d00930030522ad01900700c3f202e9330012040060ad01f20708a2030132010121ff0111fd0101fb00f56505855506f54306e4d80254bc0094ac00849b0042090050af0027f00009db0d20006925eb2a415509901a2a90572a70a12a50682ab06d6b60566aa06c6a60a041602140a02f40603260e03160203f5fe0300aa0030b103c62805443005300400700909e6d00930030522ad01900700c3f202e9330012040060ad01f20708a2030132010121ff0111fd0101fb00f56705555b06b55709f5430514d80254be0204b202d4ae01c49b0042090050af0027f00009db0d20006925eb2a215309711f55711e15400b15309e00809515705015906915d00a93300120400620708a2030132010121ff0111fd0101fb00f2090059db0d20005eb4072a52a215a0950030ab03f0b103c60302f62805440b06c43005300400700305255b06b54305115200b6d009315506a1570501590692ad01915d00a00700c3f202e9330012040060ad01f20708a2030132010121ff0111fd0101fb00f6ab0684d80254b202d49b0042090050af0027f00009db0d20005eb2a515a00809511d00903e55303d15200b15911c15711b15d00a15509d0009324022a315a09411a2aa01a2a91192a71182a51172a31160006d02ac0930992fc0182ff09b7080976f809a2fb1152f91142f711305800e05704a5b904d5a909c30301705b00d98702a0004694593001ab05c0901122f80182f71112ff09b6f809a5a91102fd0992fb09870809705800e0570265b904c30301705b00d98702a0004694593001a905c08f0932f80182fd0952fb0942ff0676fe10f70a10e6fa10d2f710c5bb10b5af10a05800e05704b5ab04f30301705b00d98702a00046b45f45b3001a705c08e0161a704f1af0961ad04e1ab04d1a904c5aa04b5a804a5b802605600e05d08e0591092f71082fd09570a1072fb0946fa1062ff0672f90936fe1056e61041b108c1b301505b00d98702a00048546945b45944643141740b4073f330108c1031a60161a91021ad1011af1001ab0ff1b301598702a0002fe2fc2fa2f82f61b005d08e0fe5d40fd05c03b98702a0004854313011b108c0182f70492f90482fb0472ff0462fd04530103b1b00161af0fc1ab0fb1a90fa1a70f91ad0665a90f85d50f74590f605800e05708a4850f55fd0f405d0f34460f262903c0b001b3560883030171b301505b00d98702a4d80254ac0087f00009db0d20005eb20708a0182f70492f90482fb0472ff0462fd04530103b1b00161af0651ad0921ab0641a90631a70625960f13030171b301598702a00044705c05708a09034b08834d08a34f08c35108e3530f03550ef2060ee98702a35908f9db0d20003560880062030132010121ff0111fd0101fb00f5ea01d0b00030ad09175a0ed0ab01e74d0ec3520903550eb3510d634f0d534d0d434b0d33570ea2070e920500193202a4bb02c4ac00849b00435908f2090050af0027f00009db0d200098702a0062030132010121ff0111fd0101fb00f5ea01d0b00030ab02b75d0e80ad06174a0e720500193202a20708e4bc0094ab01449b0042090050af0027f00009db0d20009873510d60062030132010121ff0111fd0101fb00f5ea01d0b00030ab01e74d0e60ad08d7420e520500193202a20708c4ac0084a303a49b0042090050af0027f00009db0d200098734f0d50062030132010121ff0111fd0101fb00f5ea01d0b00030ab01e74d0e40ad08b73e0e320500193202a20708a4ac00849f03949b0042090050af0027f00009db0d200098734d0d40062030132010121ff0111fd0101fb00f5ea01d0b00030ab03874f0e20ad08973c0e120500193202a2070884ae01c49d08749b0042090050af0027f00009db0d200098734b0d30e07ef0df7ed0de4460dd3f20860060dc05a0db7f100449a0da93202a9860d90ae0d87f30d77eb0d67e90d57e70d47e50d37e30d20009db0d2,
0x115914e1ab00f60302f45a04274e14d57314c1af01045802874c14b40b14a5ff03240714942314844f14744b1464491455fd0404050780020070050b046707675b09161b14441307760b07e74308d73f08b73d0896c21436b20af6ab1426a706d05d05d45702415b00644703574b0615fb05e73b07b5970456a504115d00a00700c9330012040053560883030171b301505b00d98702a4cb0c14be0204bc0094bb02c4b202d4ae01c4ac0084ab0144a303a49f03949d08749b0047f00009db0d20002ab1b00ad00800f14105800e05704a5b61405a909605b00d98702a0004664591af05c01013f05800e05704a5a909c59e13e05b00d98702a00045944e1ab05c00f13d00903e2aa01a2a913c2a713b2a513a5531392a30474030432ad0199330012040050005fa15b0060062010bb1fb0ba2030b91ff0b81fd0b760c0225fe0305fc0330aa00320701b0b101d5eb00f0ad0103560884bc0094ae01c4ac00849b0042090050af0027f00009db0d20002040050c02020062010bf1fb0be1ff0bd1fd0bc20701b0b101d60b07e5fb05e5f90445f307d5ef07c5eb01f3560884bb02c4ab0144a90374a303a49f03949b0042090057f00009db0d20002040ad01008a2060062030132010121ff0111fd0101fb00f2090059db0d20005eb20400f13805600e0591375af13659a13505b00d98702a00045f44a1a905c04913459813305800e05704b5ab04f05b00d98702a00045b4481a705c04806c6ab06840a02f60203f2a401a2ab06d6a60a00aa0030ad0445f80824001322a90716a307200400700313155b06b55709f2ad01900700c2a30479330015500814b202d4a90370af0027f00009db0d20004074022a62051530b000803f13015a0940009324022a304700700306000512f00908000708656512e55212d54307f0004154023f21590460651ae0161ad0921ab0641a90631a70621b301598702a0005971b00450492f60182f90482fb0472fd0452ff04630103b05d05d59712c3f305f2040062030c02010bf1fb0be1ff0bd1fd0bc44703560b07e5fb05e5f90445f307d5ef07c73b07b0ac0030ab08c20701b0b101d35608830301798702a4bb02c4ab0144a90374a303a49f03949b0042090050af0027f00009db0d20005ea1b103b12b5aa12a40603205c03b2040063000182010bb45a0421fb0ba2030b91ff0b81fd0b72f70492f90482fb0472fd0452ff04660c02274e0385fe0305fc03335608830301798702a4bc0094ae01c4ac0082090057f00009db0d20002061b10ab08c0161af0651ab0641a90631a70621ad06659605d5a90b605c08c44703573b07445802874c01e3560881b301598702a4ac00849b0047f00009db0d20005eb1b00ab0740182ff07a2fd0b52fb0b42f90b32f70b21ae0161a708e1ab0901a908f30108c4840ad4300ac1ad0957780ab6280aa46a07975e12945e0b17521283f202e40603240a02f41602144703520400646802945a04245802873b07420708a2030132010121ff0111fd0101fb00f60e03175c02b60203f74e0385fe03074c01e3560883030171b301598702a4d80254be0204bc0094b202d4ae01c4ac00849b0042090057f00009db0d20005eb1b00ab05c08c12715800b15705b15505c15303d55203e0080070050b00030786b20af6a50412aa01a2a90992a709741307760b0ae75a0764661262a50957061252a309415b1244030435fb03674a0244560752fe01805800e2ad01915d00a00700c30108c0570263f202e40404040603240a02f4160219330014840ad4300ac46802945a0424580284470352040067780ab6280aa60e03175c02b60203f74e0385fe03074c01e5fc03373b07420708a2030132010121ff0111fd0101fb00f2fd0a92fb0a82f90a72f70a65b904e5a607335608830301705b00d98702a4d80254be0204bc0094bb02c4b202d4ae01c4ac0084ab01449b0042090057f00009db0d20005eb1b01ad0ab05c09512355512215800b15705b15505c15303d55203e0080070030a541402360c0220aa0030b10a415d00a00700c5fb0279330012040060050720ad01f20708a2030132010121ff0111fd0101fb00f6b50346a20714bc0094ab01449b0042090050af0027f00009db0d20005eb4054022a92a4,
0x198702a4ab0140af0027f00009db0d20004661ac0b000b04f5aa04b1a60161ab04d1a904c45a0425b802674e03805600e0590cd6f60cc30000a1af0104570244680294580284020271b108c74b03675c02b74c01e5fa0060aa00320701b0ad00f2040053560881b301505b00d98702a4bc0094ae01c4ac0084ab0140af0027f00009db0d20004661ac0b005c00b00a2a701f15b1781591771a60161ab0901a908f4680294580281b108c75c02b74c01e0aa00320701b0ad00f9330012040053560881b301598702a4bc0094ac0080af0027f00009db0d20003001ae1ac0b005c00a0c855300a00200700500b15702d4020275fa00600901300700c9330012040050002a615a1580b000a01a2ab0cb2a30c96a20842a50212a902055300a40202715702d5fa0060aa0030ad00f2ad0199330012040050af0029db0d20002a615a1580b000500b00b15505c15303d15d00a93300120400500055315a15815600a00b15505c15303d5520846a30ca15d00a9330012040050004032a515a15815600502105515200b15505856605656405a41602141402360e03160c0226b70576b503415d00a9330012040054be0204bc0097f00009db0d20002a915a1581560ab00502008356405a6b50342a801a2ab0cb2a50ca2a30c96a20840040070030c855305b41402340202760c0225fa0060aa0030ad00f0090132ad01900700c9330012040054bc0090af0027f00009db0d20002a61570b002d0416a40592aa01a2a90576b60560040070030602a505056717655517556508315600b15303f15502d2a701f1590463f305f4060324040402a30475eb0745fe0305fc03315b00640304341602141402360e03160c0221b108c0aa00320701b0ad00f0090132ad01915d00a00700c9330012040053560884be0204bc0094ae01c4ac0080af0027f00009db0d20005fa0b000601a2a90342ab0416b405a6a405900400700306041402360c0220aa0030b10a42a506a55506f5fb0272a30475650580ad00f0090132ad01900700c9330012040054bc0094ab0140af0027f00009db0d20004054022a615502d00b15305515506f5660565540590040070030781570706b70a16a50a241602140404060e0315fc03300901315d00a00700c9330012040054be0204ac0087f00009db0d20002a715a1580ab01f17415400b1530815510c60020070051731590a36a017269a1711570702a600f4010823fb1703f716f15b0065fb05e5f90445f307d5ef07c00901315d00a00700c9330012040054ab0144a90374a303a49f0397f00009db0d20000ad00f0741b108c0aa0030ad01f20701b0b116e5ea05f3f208054301220400535608849b0040af0027f00009db0d200000901316d15a00b15907f1570c715506e15305115d00a93300120400500054301200b15907f1570c715506e15305154208000800f3f305f15b0065eb01f15d00a93300120400549b0047f00009db0d20005fa3f62a60ad00f16c0040070030c655008115200b1590696a016b69616a15705015506a2a401a2ab00f1b103b2a90122a304740108215b0064030435f90445eb01f2ad01915d00a00700c9330012040054a903749b0047f00009db0d20005fa3f62a60ad00800f1691aa0161a91681a71671af1665a51655c716405800e05701246e16346a0797621621ad01146802975c0c275e0c361316105d05d60d0234150a560f02141716041b15f47715e45515d44703500200700507259704576b15c45702474b06174915b73b07b6bb15a6a20711b103b4030435eb01f6b70576b503400700c9330012040053560881b301505b00d98702a4cb0c14c21594be0204bc0094ab0144a903749b0047f00009db0d20005fa2a90ad0080121581a60161af07a2fe0183010c52fb0982fd1572f91562f71555be15470a0c470815370e1521ab04d1a904c5b80263030171b301598702a00046f46b4694161b01ac05c05701207505800e0570265b904e5a607305b00d98702a0004694561ad05c0110672fe0183010c570a0c446a07975e0c360f0214171512fd0a92fb0a82f90a72f70a66fe15056705515200b15708315505856406041402360c0c275d02946902605600e0590755b904e5a60731ac0161a904945e0b175214f1a7048,
0x10070050530030524310543f202e62903c5ea01d0b00020090135430126d00932ad01900700c9330012040054d802549b0047f00009db0d200000008545702405c00a74b0361ad0085a700930100b5fa0060aa0030ad00f3560884ab0140af0027f00009db0d20000b00020182ff07a2fd0b52fb0b42f90b32f70b21ae00a30301798702a0003001ac0b005c00a17a70617941307705600e60b0ae0590cd75a0766f60cc46600b40202705d08545702474b0365a70091ad0085fa0060aa0030ad00f20400535608805b00d98702a4bb02c4ab0140af0027f00009db0d20003010b000b0161b108c20701b1af0d11ab0d01a90cf1a70ce1ad0080aa0030ad00f3560881b301598702a0af0029db0d20005a70b000901105d0b646802945802875c02b74c01e5a806645702474b0365fa0060aa0030ad00f3560884bc0094ac0084ab0140af0027f00009db0d20001ad0b00080161af0d11ab0d01a90cf1a70ce5a608505c00b4570241b108c74b0365fa0060aa00320701b0ad00f3560881b3015]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4278124032 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4278124032) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4278124032 12 c_Sw_m5s3_4278124032 (by decide +kernel)

theorem lb_m5s3_4278124032 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4278124032 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4278124032 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4278124032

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

def f_m5s3_4294901248 (x : Fin 5 → Bool) : Bool := (4294901248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294901248 : List ℕ := [0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008380000000000216008e46e35198c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155000000000000000000000000057518000000000d40000000016200000000000000000000000000000000000000000000000000028400001b0000000000000000000e200000000000218014800000019c7500335980000002d362000000000000000000000000000000000000b400000000000000000000000000058400000000000000000000009180000007c000a8ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005680000000000000000000000000000000000000000000880000000000000000000024002f400000000000003d0018400000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000cc00000000178007c80000425d80174b90000000001c0a400c1000000000000010a00000000000600000000000000000000000000000000000000000000000000000b380000005f8000000000000000000000000000000000b30000000002f800000000000000000000000000000f5230bc281309044200080001fe007f3f5f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a600000000000000000000000000000000021c0000000004e359a80000000018600000000000000000000000000000000000000000000000000000000000000000000000000004e21a00000000000000000000960000000000009e0000001326734a60000000001a87769b49a200000000000b057ebc00000000000000000000000000000000000000000000000a00000000000000000000000000000000000004dc0000000000000000026a00004b8cc9432990c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b6800aa00004c10c5800000000000000000000000000000000000000000000000000000000000000000000de0000000000000000000000485420000496d87300002772f2d9707e0000000016b42000000000000000000000000000000000000000000000000000000000000000000000000000000000002c882651c8a2930c86c0e17060101e08,
0x1000000000000000000000000000000000000000000000000000000000000000000000000005369e000000000000000000000000001110000000c70000000004d0000000a70a000000000250c4005c000000000000000000000000000000000000000000000000000000000000000000000044800000052e740000000000000000000096800011000000000026ae000004e801f60000130008800001a079000000000000000000ae8000000000000000000000000000000000000000000000000000000000141000000000000000000000000000000000000004e40000000000000000026c0000000005e70002180000001e800000000053000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005600000000000000000000000000000056000000159a600000002d0000000539800000000016400000000000000000000000000000000000000000000000000000000000000000000000000001c000000051c00000000000000000000009000000a200000014699c9000002c80000003d80000400021ced310000196000000000009a324000000000000000000000000000000000000000000000000000002d400000000000000000000000000000000000000b1800000000000000000000000000000008344800000000000a400002bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c00000000000000000000000000000000000000000007c000000000000000000000ac0000003ac000000000ba0000001e0000000000000000000000000000000000000000000000000000000000000000000000000000000000b300000000000000000000000000000000000000000004400000000000001ca00000a8000077801d2e7000004a000000000ea000000000ab8000000000000000000000000000000000000000000000000000000000000000028a00000000000740000000000000000000000000000028800000000000003980000a18000000000000000720006c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015200546a00000000000000000000085320009700000000000000009c4d8000000005c64e0000000000000000000000000000000000000000000000000000000000000000084000d0000025400000000000000000000008480000004b0000000000013c00000000000678000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024c00005bc000000000000000000000000000000000000000000000000000000000000000016e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b59400000000000000000000000040e090282c1800009480244a07880000000000000000000038f279a451e8d458000000000000000000000000000000000000000000000000000000000000000f4904724928967d5bad96ab455aa952a88bc5a2b1489c3c00000000000009fcfa7b3c990014a6d8f1d0a11d3727e3eed763b804000037058920300c00006d8602c0e00001bc1a0583400006f8040027000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa0000000000000000000000000000840000000000000050000000000004c000000000000000000000000000000000000000000000001700000000000000000000000000007800000000000da0480000d9000002a000036072000000000000000000000000000000000078000035c000000000003b00001ac8a00001aa0571385c63e000000000000015aac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056c00000000000000000000000000000000000000c600000012b1900000006280000001688c000000000c481580000000000000000000000000000000000000000000000000000000000000000000000005280000004a8820000000000000000000000000014900000003a18bdc0000a40000000100d000a600000c25f1b8000000000000156228000000000000000000000000000000000000000000000000000000012080000000000000000000000000000000000000471fc000000000000000230000000000001f6e800fc1d3c00001010000000007d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294901248 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294901248

def c_Sw_m5s3_4294901248 : List ℕ := [0x115a09903f00807355305a15600b1530971550996931221590a42a309515d00a93300120400620708c2030132010121ff0111fd0101fb00f2090059db0d40005eb4022a72a415a09701a2a90342ab0422a70a36b40596a405841402340404160c0225fc0330aa0030b103d6280534300520040070091212a309e6d00940030512ad01900700c3f202e9330012040060ad01c20708c2030132010121ff0111fd0101fb00f5650575550725430714d80264bc0094ac00849b0042090050af0027f00009db0d40006925eb2a415509901a2a90562a70a22a506b2ab0706b60556aa06f6a60a141602140a02f40603260e0316020405fe0300aa0030b103d62805343005200400700909f6d00940030512ad01900700c3f202e9330012040060ad01c20708c2030132010121ff0111fd0101fb00f56705455b06e5570a05430504d80264be0204b202d4ae01d49b0042090050af0027f00009db0d40006925eb2a215309712055711f15400b15309f00809615704f15906c15d00a93300120400620708c2030132010121ff0111fd0101fb00f2090059db0d40005eb4072a52a215a0960030ab0400b103d60302f62805340b06f43005200400700305155b06e54305015200b6d009415506d15704f15906c2ad01915d00a00700c3f202e9330012040060ad01c20708c2030132010121ff0111fd0101fb00f6ab06b4d80264b202d49b0042090050af0027f00009db0d40005eb2a515a00809611e00903f55303e15200b15911d15711c15d00a15509e0009324022a315a09511b2aa01a2a911a2a71192a51182a31170006d02ac09409d2fe0182fd09b6f809c7080992fb1162f91152f711405800e05704b5b906a5a906830301705b00d98702b0004694593001ab05c0921132f80182f71122ff09d6f809c5a90972fd09b2fb09a70809905800e0570275b906930301705b00d98702b0004694593001a905c0910942f80182fd0962fb0952ff0676fe11170a1106fa10f2f710e5bb10d5af10c05800e05704c5ab04e30301705b00d98702b00046b45f45b3001a705c0900161a704e1ad04d1af0981ab0681a90975aa04c5b80275a804b05600e05d09005910b2f710a2fd09670a1092fb0956fa1082ff0672f90946fe1076e61061b108e1b301505b00d98702b00048546945b45944643141740b4073f330108e1051a60161a91041ad1031af1021ab1011b301598702b0002fe2fc2fa2f82f61b005d0901005d40ff05c03c98702b0004854313011b108e0182f704a2f90492fb0482ff0472fd04630103c1b00161af0fe1ab0fd1a90fc1a70fb1ad0665a90fa5d50f94590f805800e05708c4850f75fd0f605d0f54460f462903d0b001b35608a3030171b301505b00d98702b4d80264ac0087f00009db0d40005eb20708c0182f704a2f90492fb0482ff0472fd04630103c1b00161af0651ad0931ab0641a90631a70625960f33030171b301598702b00044705c05708c09234b08a34d08c34f08e3510903530f23550f12060f098702b3590919db0d400035608a0062030132010121ff0111fd0101fb00f5ea01e0b00030ad06175a0ef0ab01f74d0ee3520923550ed3510d834f0d734d0d634b0d53570ec2070eb20500193202b4bb0254ac00849b0043590912090050af0027f00009db0d400098702b0062030132010121ff0111fd0101fb00f5ea01e0b00030ab02c75d0ea0ad06074a0e920500193202b2070904bc0094ab01449b0042090050af0027f00009db0d40009873510d80062030132010121ff0111fd0101fb00f5ea01e0b00030ab01f74d0e80ad08f7420e720500193202b20708e4ac0084a303b49b0042090050af0027f00009db0d400098734f0d70062030132010121ff0111fd0101fb00f5ea01e0b00030ab01f74d0e60ad08d73e0e520500193202b20708c4ac00849f03a49b0042090050af0027f00009db0d400098734d0d60062030132010121ff0111fd0101fb00f5ea01e0b00030ab03974f0e40ad08b73c0e320500193202b20708a4ae01d49d08949b0042090050af0027f00009db0d400098734b0d50e27ef0e17ed0e04460df3f20880060de05a0dd7f100449a0dc93202b9860db0ae0da7f30d97eb0d87e90d77e70d67e50d57e30d40009db0d4,
0x145e0b27521491a70491ab00f60302f45a04374e1481af01045802974c14740b1465ff03240714544f14444b1434491425fd04140507a0020070050b141307960b08074308f73f08d73d08b6b20b06ab1416a707005d05d46705c45702415b0064030374470353f304575b06174b0605fb05e73b07d5eb01c5970466a504215d00a00700c93300120400535608a3030171b301505b00d98702b4be0204bc0094bb0254b202d4ae01d4ac0084ab0144a303b49f03a49d08949b0047f00009db0d40002ab1b00ad00800f04b5a909805600e0590c35b60c205b00d98702b0004664591af05c01014005800e05704b5a906859e13f05b00d98702b00045944e1ab05c00f13e00903f2aa01a2a913d2a713c2a513b55313a2a30484030372ad0199330012040050005fa15b0060062010bc1fb0bb2030ba1ff0b91fd0b860c0225fe0305fc0330aa00320701b0b101e5eb00f0ad01035608a4bc0094ae01d4ac00849b0042090050af0027f00009db0d40002040050c12020062010c01fb0bf1ff0be1fd0bd20701b0b101e60b0805fb05e5f90445f307f5ef07e5eb01c35608a4bb0254ab0144a90384a303b49f03a49b0042090057f00009db0d40002040ad01008c2060062030132010121ff0111fd0101fb00f2090059db0d40005eb20400f13905600e0591385af13759a13605b00d98702b00045f44a1a905c04a13559813405800e05704c5ab04e05b00d98702b00045b4481a705c04906f6ab06b40a02f6020402a401a2ab0706a60a10aa0030ad0445f80844001332a90746a307500400700313255b06e5570a02ad01900700c2a30489330015500834b202d4a90380af0027f00009db0d40004074022a62051530b000804013115a0950009324022a304800700305f00513000908200708856512f55212e5430810004154023f21590470651ae0161ad0931ab0641a90631a70621b301598702b0005971b004604a2f60182f90492fb0482fd0462ff04730103c05d05d59712d3f30452040062030c12010c01fb0bf1ff0be1fd0bd44703560b0805fb05e5f90445f307f5ef07e73b07d0ac0030ab08e20701b0b101e35608a30301798702b4bb0254ab0144a90384a303b49f03a49b0042090050af0027f00009db0d40005ea1b103c12c5aa12b40603205c03c2040063000182010bc45a0431fb0bb2030ba1ff0b91fd0b82f704a2f90492fb0482fd0462ff04760c02274e0395fe0305fc03335608a30301798702b4bc0094ae01d4ac0082090057f00009db0d40002061b10ab08e0161af0651ab0641a90631a70621ad06659605d5a90b705c08e44703573b07745802974c01f35608a1b301598702b4ac00849b0047f00009db0d40005eb1b00ab0770182ff07c2fd0b62fb0b52f90b42f70b31ae0161a70901ab0921a909130108e4840ae4300ad1ad0967780ac6280ab46a07b75e12a45e0b27521293f202e40603240a02f41602144703520400646802a45a04345802973b07720708c2030132010121ff0111fd0101fb00f60e03175c02c60204074e0395fe03074c01f35608a3030171b301598702b4d80264be0204bc0094b202d4ae01d4ac00849b0042090057f00009db0d40005eb1b00ab05c08e12815800b15705a15505b15303e55203f0080070050b100307a6b20b06a50422aa01a2a90992a709741307960b0af75a05c4661272a50967061262a309515b1254030375fb03674a0244560782fe01805800e2ad01915d00a00700c30108e0570273f202e40404140603240a02f4160219330014840ae4300ad46802a45a0434580294470352040067780ac6280ab60e03175c02c60204074e0395fe03074c01f5fc03373b07720708c2030132010121ff0111fd0101fb00f2fd0aa2fb0a92f90a82f70a75b904d5a607635608a30301705b00d98702b4d80264be0204bc0094bb0254b202d4ae01d4ac0084ab01449b0042090057f00009db0d40005eb1b01ad0ab05c09612455512315800b15705a15505b15303e55203f0080070030a641402360c0220aa0030b10a515d00a00700c5fb0289330012040060050750ad01c20708c2030132010121ff0111fd0101fb00f6b50346a20744bc0094ab01449b0042090050af0027f00009db0d40005eb4054022a92a4,
0x135608a1b301598702b4ab0140af0027f00009db0d40004661ac0b000b04e5aa04c1a60161ab06a1a906945a0435b802774e03905600e0590cf6f60ce30000a1af01045702446802a4580294020281b108e74b03675c02c74c01f5fa0060aa00320701b0ad00f20400535608a1b301505b00d98702b4bc0094ae01d4ac0084ab0140af0027f00009db0d40004661ac0b005c00b00a2a701c15b16e15916d1a60161ab0921a909146802a4580291b108e75c02c74c01f0aa00320701b0ad00f93300120400535608a1b301598702b4bc0094ac0080af0027f00009db0d40003001ae1ac0b005c00a0ca55300a00200700500b15702d4020285fa00600901300700c9330012040050002a615a1580b000a01a2ab0cd2a30cb6a20862a50212a902055300a40202815702d5fa0060aa0030ad00f2ad0199330012040050af0029db0d40002a615a1580b000500b00b15505b15303e15d00a93300120400500055315a15815600a00b15505b15303e5520866a30cc15d00a9330012040050004032a515a15815600502105415200b15505756605556405941602141402360e03160c0226b70566b503415d00a9330012040054be0204bc0097f00009db0d40002a915a1581560ab0050200855640596b50342a801a2ab0cd2a50cc2a30cb6a20860040070030ca55305a41402340202860c0225fa0060aa0030ad00f0090132ad01900700c9330012040054bc0090af0027f00009db0d40002a61570b002d0426a40582aa01a2a90566b605500400700305f2a504f56716c55516b56508515600b15304015502d2a701c1590473f30454060324040412a30485eb0775fe0305fc03315b00640303741602141402360e03160c0221b108e0aa00320701b0ad00f0090132ad01915d00a00700c93300120400535608a4be0204bc0094ae01d4ac0080af0027f00009db0d40005fa0b000601a2a90342ab0426b40596a405800400700305f41402360c0220aa0030b10a52a506d5550725fb0282a30485650570ad00f0090132ad01900700c9330012040054bc0094ab0140af0027f00009db0d40004054022a615502d00b15305415507256605555405800400700307a1570736b70a26a50a341602140404160e0315fc03300901315d00a00700c9330012040054be0204ac0087f00009db0d40002a715a1580ab01c16a15400b1530835510c80020070051691590a46a016869a1671570732a600f4010843fb1663f716515b0065fb05e5f90445f307f5ef07e00901315d00a00700c9330012040054ab0144a90384a303b49f03a7f00009db0d40000ad00f0771b108e0aa0030ad01c20701b0b11645ea0453f208254301220400535608a49b0040af0027f00009db0d400000901316315a00b1590811570c915507115305015d00a93300120400500054301200b1590811570c915507115305054208200800f3f304515b0065eb01c15d00a93300120400549b0047f00009db0d40005fa3f62a60ad00f1620040070030c855008315200b15906c6a016169616015704f15506d2a401a2ab00f1b103c2a90122a304840108415b0064030375f90445eb01c2ad01915d00a00700c9330012040054a903849b0047f00009db0d40005fa3f62a60ad00800f0c21ae0161ab15f1a915e1a715d5b70c35a515c05800e05701246e15b46a07b76215a1ad01146802a75c0c475e0c561315905d05d60d0234150a660f02141715841b15745515644703500200700507559704646705c75b06145702474b06074915573b07d6bb1546a20741b103c4030375eb01c6b70566b503400700c93300120400535608a1b301505b00d98702b4c21534be0204bc0094bb0254ab0144a903849b0047f00009db0d40005fa2a90ad0080121521a60161af07c2fe0183010c72fb09a2fd1512f91502f714f5be14e70a0c670814d70e14c1ab06a1a90695b80273030171b301598702b00046f46b4694161b01ac05c05701207805800e0570275b904d5a607605b00d98702b0004694561ad05c0110672fe0183010c770a0c646a07b75e0c560f02141714b2fd0aa2fb0a92f90a82f70a76fe14a56705415200b15708515505756405f15904741402360c0c475d02a46902705600e0590785b904d5a60761ac0161a904a,
0x10070050520030514310533f202e62903d5ea01e0b00020090135430126d00942ad01900700c9330012040054d802649b0047f00009db0d400000008745702405c00a74b0361ad0085a700930100b5fa0060aa0030ad00f35608a4ab0140af0027f00009db0d40000b00020182ff07c2fd0b62fb0b52f90b42f70b31ae00a30301798702b0003001ac0b005c00a17070616f41307905600e60b0af0590cf75a05c6f60ce46600b40202805d08745702474b0365a70091ad0085fa0060aa0030ad00f20400535608a05b00d98702b4bb0254ab0140af0027f00009db0d40003010b000b0161b108e20701b1af0d31ab0d21a90d11a70d01ad0080aa0030ad00f35608a1b301598702b0af0029db0d40005a70b000901105d0b746802a45802975c02c74c01f5a806645702474b0365fa0060aa0030ad00f35608a4bc0094ac0084ab0140af0027f00009db0d40001ad0b00080161af0d31ab0d21a90d11a70d05a608705c00b4570241b108e74b0365fa0060aa00320701b0ad00f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294901248 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294901248) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294901248 12 c_Sw_m5s3_4294901248 (by decide +kernel)

theorem lb_m5s3_4294901248 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294901248 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294901248 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294901248

def f_2 (x : Fin 5 → Bool) : Bool := (4278124032 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4278124032

def f_3 (x : Fin 5 → Bool) : Bool := (4294966784 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294966784

def f_1 (x : Fin 6 → Bool) : Bool := (18446462594437611520 : ℕ).testBit (tableIndex x)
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
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294901248 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294901248

def f_6 (x : Fin 5 → Bool) : Bool := (4294966784 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294966784

def f_4 (x : Fin 6 → Bool) : Bool := (18446744069414322176 : ℕ).testBit (tableIndex x)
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
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366841710300893770037548376129536 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (48 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [10, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104535__k8

theorem PEqualNP.Outside.V_meta_104535__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710300893770037548376129536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710300893770037548376129536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104535__k8.upper, PEqualNP.Outside.V_meta_104535__k8.lower_0⟩
