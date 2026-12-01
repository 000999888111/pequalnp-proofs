import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_99926__k8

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

def f_m5s3_4294962176 (x : Fin 5 → Bool) : Bool := (4294962176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294962176 : List ℕ := [0x1000000000000000000000000000cf00000007c80000006800000000000000000000000007c0000000c62ff38005cdc40000d00000000000000000000000000974b6592b95000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016eb6800000000000000000000000000000000035000006200000000036000000000000000000000ea0032000c200005e400004e00000490000260000000000000000000000000000000000306000000000006c0025e00000000185000000000004d00000000000000468034da5d268f4400b5801529100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002be00000e80122000000000000000000000000000000000000000000000000000000af00000341b80001200000000003f0000000000000000ae8000000d58000000000029800518b42800908023e000000128000000000000000000001f00000cf00000000000000000000000000000000000000000000000000000000002fa00000000000000000000770000000670000000000030200000000000000000000768000000003340000000014e000000000006600001552caac8a4421908820000002a752a8d429e0000000000000003300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c2a4408fd3000000000000000000000000000000000000000000017a003c34d5c000000000ffca8000000000035400000000000d3800b8af46388e2000000000fe00001600000000004600000000000000000000000000000000000000000000000000000000001ce000000000006a800000000000000000002ec0000000000000348000000002eb74b9b9a4e00002a24d2568c924600b4da2cf66b280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec0024b220000000000000000000000000000000589bc39b080000004d00000000000000009980098001b4e07800005e000004d802c8520058c00000000000000000000000000000000000304000000000009f0000000000000000000000000004f0000000000000039800a8693419ccccb2b0800c0a068101011,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032000001f40157003dc70000000000000000000000000000000000000000021400004f002ac002eca4000000001718f818000000000035c0000000000050000009f7ad60002b1600000000000163040000000000000100477d800000000000000000000000000000000000000000000000000000002ef9f0000000000000116d6000000000000000000bd00000000000000005e350000000000000072aea5000b9000001b880000000000015a350000000ac3c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b00000000016a0000000000000000000000000000000000000000370000049800000031a08000000000d6990000001320000000000000000009b8031d890000000481d8000000001f0f60000000016000000b65300000000000000000000000000000000000000000000000000000000602fe0000000000000002773f0000000000000001840000000000000000009b4f4000000000000000238e8000000000a687da8000000000ee0000380000000000000000000019a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000011b0000000000000000000000000000000000000000000000000000000005c000000000011700000de00000000000000000000006b4000000000000000000000c000023c008c8022a003d000000000000000000000500000000011a0000000000000000000000000000000000000000000000000000007480000000000000000000080000000000008c0000000be0000000000000000000005e000000000000045800000cdc000000000000008a0004e00c68000000000000000a4bc29147a35168800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d80102c5e200000000000000000000000000000000000000000002118400003d000007900000c3000000000006bc00000000000005da889a00456280000d48000197000000000370000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fa00c98000000000000000000000000000000000000000000000000000000000000000032501000000000000000000000000000000000000000000000000000000000000194000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000ae2aa9400000000000000000000006840000301c000006d365baa5a0be80000000000000000001f43a13218ec6628000000000000000000000000000000000000000000000000000000000000000b866652515cecc17e17d2eeb601452cb25f255d4b3c361c000000000000047ea2747298a0e733500001b60036b5c011c64c7426226fc309cca0280c0000859541207000021c1c05854000062004004b00000019600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001600000000000000000000000000000000000000000200000000003d0000000000038c0000000021402000021200001680000000003000004200000000000000000000000003900000000004a000041ede0000000001d000020c1a000020a0e89446269000002a8000000000b400000000000000019b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b600001fc0000000a8bc0000000000000000000000000000000000000000568000011800000027a2400000000142b7798000159000035800000000000a5800001e0000000120f8000000002d9e2e80000000000000064504e800000000000000000000000000000000000000000000000000000674017b000000000000006288000000000000000000005f8000000000000014a1c0000000000000000910d40000000030868004c5800000000000000014d00539de00000000000000000000cc8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294962176 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294962176

def c_Sw_m5s3_4294962176 : List ℕ := [0x17f00009db10400074e4840b00c51521ae0091ad1511ab1501a914f1a714e5d514d05600705914c05d01a5970d01b300805b00698704d0007254844461b00c900c15b0531590681570671550661530655420760020100050ab6d01092ad01b15d00a0070143f20aa0090a94310a893301220400520714b5ff14a2030442010431ff0421fd0411fb04062908f5ea02f4d804a4ae00149b00d2090047f00009db10400077845b0b10c700c15b0531590681570671550661530655420760020100091493f20a759601a05c02d15d00a0070143000559330de2f70752f90562fb0492fd0642ff03230305498704d0004461b10040c61483000552ff1472fd1462fb1452f91442f714330305498704d0007244310c50ca3551423531413510c734f0c634d0c534b0c420614098704d3590c99db1040003560c413f5ec0a62040052030135fe01e0aa00320700e2010cd1ff0cc1fd0cb1fb0c80ad0234ae00149d0192090040af0027f00009db10400073d3f53570b00d80a500808e54305315a00c1550dc1570d81530a41590d90030476a70742aa01f2ad01b15d00a0070140009324074023fa3f63f43f22a82a62a42a20a40d90080100050525520510004022a81590060020d913e0040100090d854a13d0003fa2a61570060020d813c0040100090dc54613b0003f62a41550060020dc0a40080100050735440720003f42a21530060020a400c1570dd1550dc1530a455d0db00801000513a15b13915913869a0d700304715d00a0070146a706300093240d4073fa2a72a42a20d713755713615400c1530a400801000513515913469613300306215d00a00701415b0711570da6ad06100093240d4073f62a52a210b13255913115200c15b1301590d92a90486a312f1570d82a70d769b12e00801000304700508d1550d615d00a0070146a706069408c0009324094073f42a310a12d2aa01f2a912c2a712b2a512a2a31290006d02ac1090070570370590465b70a35a604505b00698704d0004674561ad05c10800705702b0590d55ab08b59e0d405b00698704d00045b44e1ab05c1071280560070590d35b10d259a0d105b00698704d00046144a1a905c10612759812605800705702b5ab07005b00698704d00045b4481a705c1051251ae0091ad1241ab0d01a91231a71221b300898704d0005971b00d00d01aa00959601a1a706f1a905f05c00705702a05908a1af05e1ad0506fb0896ee0cf1b300805b00698704d00045b44e4462fb2f82f61b00ce12160a05d0aa0030ad04f5fa0ce4ba0154ab0170af0027f00009db1040002010b00cd1205fe01e0aa0030ad0875f20cd4ae0014a30240af0027f00009db1040001ff0b00cc11f6040880aa0030ad0865ee0cc4b400f49f01c0af0027f00009db1040001fd0b00cb11e5fe01e0aa0030ad0855ec0cb4ae00149d0190af0027f00009db1040001fb0b00c80052030132010ce1ff0cd1fd0cc1fb0cb5fe01d5fb04f5f30875ef0865ed0850ac0030ab01174f11d3520ca35511c0b102f5eb10935110834f10734d10634b10535711b2070c820501293204d4ae0014ab0174a302449f01c49d01949b00d3590c92090040af0027f00009db10400098704d0122040052070c893204d2030442010431ff0421fd0411fb0402090049db1040009875eb1090052030442010431ff0421fd0411fb0405ea02f0b00030ab02975b11a0ad03174a11920501293204d2070c74ba0154ab01749b00d2090040af0027f00009db1040009873511080052030442010431ff0421fd0411fb0405ea02f0b00030ab01174f1180ad03074211720501293204d2070c64ae0014a302449b00d2090040af0027f00009db10400098734f1070052030442010431ff0421fd0411fb0405ea02f0b00030ab04e7551160ad02873e11520501293204d2070c54b400f49f01c49b00d2090040af0027f00009db10400098734d1060052030442010431ff0421fd0411fb0405ea02f0b00030ab01174f1140ad02373c11320501293204d2070c44ae00149d01949b00d2090040af0027f00009db10400098734b1051127ef1117ed11044610f3f210e05a10d7f100d49a10c0060c393204d98610b0ae10a7f31097eb1087e91077e71067e51057e31040009db104,
0x103455b0986ab06a6a507b55507a6a305a55305243007840b07d40509340303d3f30585800ab6030b65fd0f05fb04f5eb05715d00a0ac0030b102f4b303c4ad0594ab0174a302449f01c49d01949b00d0af0027f00009db1040009324484072050aa00508500c15b07115506c2a40a42a706b1570992a90481590511530722a308c6ab06a55b0986a305a55305254507369508d00401000304441203960a07e00903475b0204300ef4670377240ee40b07d40303d3fb0ed3f70ec3f50a63f305840602c0560072040050590b02030134590795fe01d6030b674d0b55fb04f5f30875ef0865ed0855eb0570ac0034840c50ab01174f00b45b1055800ab44901815d00a00701473d0419330215b70975a80af20700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c405b00698704d4ba0154b303c4ae0014ad0594ab0174a302449f01c49d01949b00d2090040af0027f00009db1040003011a705c08f0eb15800c15509115b04b15703515303b5620b455603a00041340715c00304400c1590eb15509115b04b15703515303b5620b455603a00201000504100903441203943009040602c2040052030135800ab6280b360a05d5fe01e15d00a0070140aa0039330210ad02320700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c44d804a4ba0154ae00149d0192090040af0027f00009db10400073d30105c04118770607c05800705702b46602045a00b75a02974e0115b70975ab0700aa0031a60090ad0231a90b21b10561af0961ad0951ab0940b102f3560c41b300805b00698704d4ba0154ae00149d0190af0027f00009db10400073d2f905c0431861a60091a91851b10751af0ea1ad0b11ab0e91b300898704d0002f705c04208e15a00c2aa01f1550402a51846991832a71821571813f918069d17f54d17e5f117d3fd17c74017b5f517a44c1792a91781591777440e845017659c1756a507b55507a4050935fd0e774c0794580b05a80af5a00e61a60091af1741ad1731ab1721a90e55980e40580070571716e917044816f1530722a308c54507369508d3f50d82040050090342030134300785fe01e5800ab0aa0032ad01b15d00a1b102d0ad02320700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c41b300805b00698704d4ae0014ad0594a50e34a116e49d0192090040af0027f00009db10400093273d30105c00504116d2a801f2a716c6b216b2a30d62ab0696ac0922ad01b40c03341203993301220400520301360a05d6040885fe01e56309155d03820700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c44ba0154b400f4ae0012090047f00009db1040002a41550ab00504016a4840df2060052030442010431ff0421fd0411fb04062908f7780a92050a85ea02f3560c44d804a49b00d2090047f00009db1040000b102f1690040100030760006925423f300800607616815a00c15916715716615516515316400058015c0ab16315a00c1551621591611570dd15316055215f55d0db00040d40215c0090aa0a946715e46115d45d15c05d15b4460c960b15a60515960115845b0c72060052030442010431ff0421fd0411fb0402050a85ea02f4ba0154b400f4b00e249b00d2090047f00009db1040007780b10a90552f70752f90562fb0492fd0642ff03230102d1b00a930305498704d00046646045c45a44705c0a90091ad0ae1a90e15ab1571af0e05b71561ab0771a70ad5b11550580070570ac5970d01b300805b00698704d00046646045c45a4471b005c0a900c15b0531590681570671550661530655420760020100050ab6d01090090a93f20aa4310a82ad01b15d00a00701462908f5ea02f9330124d804a49b00d7f00009db1040002050b10a800c15b0531590681570671550661530655420760020100050ab6d01092ad01b15d00a0070140090a93f20aa4310a893301220400520715462908f5ea02f4d804a49b00d2090047f00009db1040004462022001fe1fc1fa0b10c902d05d01a3000555970a72f70752f90562fb0492fd0642ff0321b00c97240c54300906281533f30582040052030134470265fe01d73b0255eb0570ac0030ab0117790df20700e2010cd1ff0cc1fd0cb1fb0c83560c430305498704d4d804a4ae00149b00d2090040af002,
0x106505315a00c15906815706715506615306500054315c0530091ab0771a70ad5b10841a905f05c0722f90be6eb18b46001675404e1b10491af05e1ad0503560c41b300898704d4b400f7f00009db1040004482fb0ab07218a70607c5b703e1a80090580071a710505702a46602045a00b1b10491af05e1ad0506fb08975a02974e0111ab0bd3560c41b300805b00698704d4ba0154ae0017f00009db1040004482fb0ab05c07204041203960a05d0aa08500401000307200908644901800701473d0419330213560c44ba0157f00009db10400040730120505c04000c15b0531590681570671550661530655420a53f30585eb0570ac0030ab0b36290904310345800ab15d00a9330210b102f4d804a49b00d0af0027f00009db10400044840730120500908601646109d7540227010836050335b10bc40d0731ae0093fb0f83f70f73f50b81a903e6ef08a6eb0bb6e90b95b607c0580070570f61ad1087070f51ab10745a07246602045702740303d44f03f44b02e3f305875a07e74b0315fb04f74303073f0285eb0570ac0030ab05d60b03941304415d00a4490189330121b102d1a708f73d0410b102f3560c41b300805b00698704d4ba0154b400f4ab0174a302449f01c49b00d0af0027f00009db10400040730120505c0030720822a801f15800c0090aa2a70632a306015b04b15703515303b2ab0692a50611550382ad01b15d00a6a604755603a6ac06255c08100093240d4074023fa3f63f43f20030730204670f675a07e7070f560b0394130440020100090344300ef7240ee0560070590f44840c55800ab0050850ac00344901815d00a0070140ab0116fa0ba73d04193301274f00b0b102f3560c405b00698704d4ba0154ae0010af0027f00009db10400045a40730120505c0720100030440090aa15d00a00701440303d00508593301241203940c03320400560a07e60402220301375b0207550165fe01d5fb04f46703746105c0ac0030560070ab0110590f474f00b45b10544901873d0436fa1895b70971a60091a90b21b10561af0961ad0951ab0947010f320700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c41b300805b00698704d4ba0154b400f4ae0014ab0172090040af0027f00009db1040004072f905c0430a31ac0091a903e1af05b1ab08b5b60375aa02b0560070590b96e80b83f404046602045a00b75a02974e0110aa0854490181b102d1a708f73d0419330213560c41b300805b00698704d4ba0154ae0017f00009db10400041340730120505c0060050020400091af05b1ab0801a903e5aa02b5b603705600705907f1ad10845702774b09c6f606d5fa03d40205255205115800c1570da15307215b07115506c2a404054507346602045a00b00903475a02974e0114300780aa0855800ab44901815d00a1b102d1a708f73d0419330213560c41b300805b00698704d4ba0154ae0014ab0177f00009db1040004134073f430120505c0060050020400091af05b1ad0a31ab0801a903e5aa02b5b60370560070590b745f06e7530f26fe0f160207d40a06a6aa06b2a604046602045a00b75a02974e0110aa0854490181b102d1a708f73d0419330213560c41b300805b00698704d4ba0154b303c4ae0017f00009db1040004134073f43012a420505c0060050020400091af05b1ab0801a903e5aa02b5b603705600705907f1ad10845702774b09c6f606d5fa03d40205a6a20482a804046602045a00b75a02974e0110aa0854490181b102d1a708f73d0419330213560c41b300805b00698704d4ba0154ae0014ab0177f00009db1040004134073f43012a62a420505c0060050020400091af05b1ab0801a903e5aa02b5b603705600705907f1ad10845702774b09c6f606d5fa03d40205255205115800c15703555618815b08e6a70742aa01f2a308c69508d15504046602045a00b00903475a02974e0114300780aa0855800ab1530724490182ad01b15d00a5450731b102d1a708f73d0419330123560c41b300805b00698704d4ba0154ae0014ab0177f00009db1040004073f43012a82a62a420505c00600500204000c15b07115506c2a40a43fb0ed3f70ec3f50a65f30875ef0865ed0851570992a706b2a309b15309a2a9048159051009,
0x102a0560070590581af0c044f03f44b02e44901874303073f02873d0230ac0030ab0577010c11b10326fb04c00903420700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c405b00698704d4b400f4ae0014a302449f01c49d0192090040af0027f00009db1040002ff1ac1a605c0570d11a80091ab0d459b0d359f0d51b300898704d00044e44a1b01ae1ac1a60590580d21a80091ab08b5aa09e5b009d05800705702a46001645a00b1af0c01b10327010c16fb04c75404e74e0113560c41b300805b00698704d4b400f4ae0017f00009db1040002ff1ac1a60ab05c0570692aa01f6ac0922a506c55d03815400c1570992a706b55b0986ab06a40b07d6030f22a309b15309a6a507b55507a4050935fd0e72a90481590516a305a55305200401000304440303d5fb09c75206e45e18e74c0794580b041203960a05d40c03360408874a02745604605800705702a45a00b74e0110aa0030ad05715b0fc2ad01b15d00a00701493301240602c2040052030135fe04a1b10326fb04c5ae0fe5a80fd5a604500903420700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c405b00698704d4ba0154b400f4b303c4ae0014ad0594ab0172090040af0027f00009db1040003002ff1ad05c0440822a801f15800c2a506115503815703515303b2ab0742a70632a30606ac06255c08155603a6a604700201040c0330050856040220ab01175501674f00b46105c45b02a15b0fc0560071b10327010c16fb04c0590462ad01b15d00a0070142fe0554570274490182fd0bf2fb0502f70b15a60459330122f904330104074b03173d0230090343560c430305405b00698704d4b400f4ae0014ab01749d0197f00009db1040004072051ad0ad05c05700705702a05904645a00b45702774e01d74b0310ac0030ab01e0b102f3560c405b00698704d4ae0014ab0170af0027f00009db1040006fa5fe5a705c04a0465a60450580071ac00905702a1af0c06fb04c2fe0552fb0ce1a71052f904340618d1a91061ab1072f704205d01a5970d01b10de0060c346001645a00b75402274e01d6050365ff01320200520501230102193203445702744f03f44b02e44901844702674b03174303073f02873d02373b0250ac0030ab04a2fd05720700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c43030541b300805b00698704d4b400f4ae0014ab0174a302449f01c49d01949b00d2090040af0027f00009db1040000090340091ad0bf1a71051a91061ab10746001645a00b05d01a75402274e01d44f03f44b02e4490184470266050365ff01374303073f02873d02373b0252020050ac0032050125970d00ab04a9320341b10641af0fb20700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c41b300898704d4b400f4ae0014a302449f01c49d01949b00d2090040af0027f00009db1040002fd0090570091ad0451af05b5a70fa5aa02b05600705907f6f606d4020aa3000f940c0651a71051a91061ab10705d01a5970d01b10c600507835518c46001645a00b75402274e01d6050365ff0132020052050584310345eb0573f20a55800ab45702744f03f44b02e44901844702674b03174303073f02873d02373b0250ac0035430530ab04a15d00a20700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c41b300805b00698704d4b400f4ae0014ab0174a302449f01c49d01949b00d2090040af0027f00009db1040009320090340906280b34310345800ab15d00a9330122040052030135fe01e20700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c44d804a4ae0012090047f00009db1040000ab00904a0052050332030136040885fe01e0aa06520700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c44b400f4ae0012090047f00009db10400093244840c3f33540040650091ad0451af0bc5a70465b009d05800705705c1a91061ab10746001645a00b1a708f70108305d01a75402274e01d3000f95970d06050365ff0131b10c620200545702744f03f44b02e44702620505874b03174303073f02873b0255eb0570ac00320700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c41b300805b00698704d4b400f4ae0014ab0174a302449f01c49b00d2090040af0027f00009db10400093244840c3f33540aa004,
0x149b00d2090047f00009db1040002fb0ad0190b21a80091a70705aa02b45a00b74e01d5ff02c40705740c03320400520303660402275501646105c05600705d01a5970d01b10561af0961ad0951ab0940590bb44b02e44901844702673f02873d02373b0250ac0030ab0207010f36ea0be20700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c41b300805b00698704d4b400f4ae00149f01c49d01949b00d2090040af0027f00009db1040002f90200e11a80095ab09f1a706f05c04340602c20400545a00b2030131b10561af0961ad0951ab09474e0115fe01e2f701520700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c41b300898704d4ae0012090047f00009db1040002f90ab0200ad5b108446001675404e0aa0030ad02573a02644601a1a60095970d01b10751af0ea1ad0b11ab0e91a905f05c0422f90be6eb19b0b102f3560c41b300898704d4b400f49b00d0af0027f00009db1040002f70150122ff0320003002fa2f82f60120030ad0b50ab19a74c0797771994581034831980560070590155d31975b70975a80af1a60091a90121ad0bf1ab02005d0441b10641af0fb6f81962fc0550b102f3560c43030541b300805b00698704d4d61954ad0590af0027f00009db1040003002fe2fa2f82f60120c26ff10245f06e7530a00ac0030ab01174f00b45b02b0560070590155b70805ae1945ab08b0b102f3560c405b00698704d4b303c4ae0010af0027f00009db1040002fd1ab05c02002046707c75a0297071010aa0030ad0a075206e45e0b76fe0c20b102f3560c44ba0154b303c0af0027f00009db1040005b62fd0590150030ab0290ad0a075b02075206e46707c45e0b70580070570125b703e7071016fe0c20b102f3560c405b00698704d4ba0154b303c0af0027f00009db1040003002fd1a905c0120692aa01f6ac0922a506c55d03815400c15309a2a309b2a90482a706b55507a6a507b6a305a6ab06a0040100030b456305d15719315b19215919141203940b07d40509340303d2ad01b15d00a00701493301260a07e6030b65fd0f05fb04f40c03320400520303660402275501646110644b02e73f0280ac0030ab02975b02046703705d01a4470ac5970d01b10645b703e00903420700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c498704d4ba0154b400f4b303c4ad0594ab01749f01c2090040af0027f00009db1040003002fd1a905701209115400c15319000056315c15a15815605d0822a801f15800c2a506115503815b04b15703515303b2ab0742a70632a30606ac06255c08155603a6a60470020100050852ad01b15d00a00701493301200903400044840d4072050aa0570ae1ac0091ab0775b10845ab09f46001645a00b75404e74e0110aa0030ad02573a02644601a1a905f5970d01a706f0b102f3560c41b300898704d4b400f4ae00149b00d0af0027f00009db1040002fa2f82f61b01ae05d0440e05b718f1ae0091ab0771ad0ae5b10845ab09f46602046001645a00b75a02975404e74e0110aa0030ad02573a0261a905f44601a1a706f05c0445970d01b10320b102f3560c41b300898704d4ba0154b400f4ae00149b00d0af0027f00009db1040003002ff2fa2f82f603210015800c1550ff15b04b15703515303b55603a00201015d00a00701400508593301240602c2040052030134490185fe01d73d0230ac0030ab01174f00b45b09e5ab0701a60571ad04405800705705d1b10326fb04c00903420700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c405b00698704d4ae00149d0192090040af0027f00009db1040003002ff05c04400c1591001550ff15b04b15703515303b1a605755603a1ad04400201015d00a0070143010ba00508593301240602c2040052030134490185fe01d73d0230ac00305d01a0ab0114470ac74f00b5970d045b02a1b10326fb04c00903420700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c498704d4ae00149d0192090040af0027f00009db1040002ff05705d0822a801f15800c15b04b15703515303b2a70632a30602ab0692a506115503855603a6a60476ac06255c0810020102ad01b15d00a00701440c03300508593301240602c2040052030136040225fe01d75501674f00b46105c45b,
0x10482a80a46a305a2a70d70040102a510b0030732a310a40c0834081ae70009d6fc1ad46001645c1ac7540227501ab6050366011aa2020052050a24060a140306d3fb0f83f70f73f50b86fa09e6f707f6ef08a6eb0bb6e90b905800705702b5b10bc5ad1a95ab05b1ae00845a00b45702744f03f44b02e74e01d74b03174303073f0280ac0030ab01e5ff01144901873d04105d00d3f307669302954305315d00a0070149330213000122fb0192f90202f701500903420700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c405b00698704d4b400f4b00e24ae0014ab0174a302449f01c2090040af0027f00009db1040000001064600167540226050362020052050a24060a16fa02a1a80090560070590581ad00c1ab10745a00b44f03f44b02e74e01d74303073f0280ac0030ab01e5ff0111a708f1b102d05d00d3000122fb0192f90202f701520700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c41b300805b00698704d4b400f4ae0014a302449f01c2090040af0027f00009db1040001ae0080822a801f15800c2a50611550386ac06255c08115b04b15703515303b2ab0742a70632a306040c08370005c55603a6a60470560070590464600167540226050362020052050a24060a16fa04a0020100050135a604545702774b0310ac0030ab01e5ff01105d00d2ad01b15d00a0070149330213000122fb0192f90202f701500903420700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c405b00698704d4b400f4ae0014ab0172090040af0027f00009db1040001ad00c0696ac0922aa01f2a506c55d03815400c15b0131570992a706b15309a2a309b55b0986ab06a55507a6a507b15905140b0f14051a85530526ff1026f91032a90486a305a40306d6f70fa5ae0fe5a80fd40c08370005c4600167540226050362020052050a20560074060a10590466fa04a5a604545f06e4590794570277530a074d0b574b0310ac0030ab01e5ff01105d00d2ad01b15d00a9330213000122fb0192f90202f701500903420700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c405b00698704d4b400f4b303c4ae0014ad0594ab0172090040af0027f00009db1040001ad00501308e2aa01f2a91a72a50712ad01b9330213000122fb0192f90202f70150090340002a62a215b01301120400520301320700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c42090049db1040005ff01102c40704005d00d3000122fb0192f90202f70150005ff20501109f5aa1a645a00b74e01140602c2040052030135fe01e0aa0030ad02573a02644601a5970a71b00233f307669302954305315d00a0070149330213000122fb0192f90202f701500903420700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c44ae00149b00d2090040af0027f00009db10400005d00d1a52aa01f2a91a42a71a32a51a22a31a12ad01b9330213000122fb0192f90202f701500069302904c2fe1a06fa0ba1ae04440602c2040052030135fe01e0aa0030ad02573a02644601a5970d03000122fb0192f90202f701520700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c44ae00149b00d2090040af0027f00009db1040001b005d0230845b007746001675404e1aa0091a905f1a706f0aa0030ad02573a02644601a5970d01b10491af05e1ad05005c0192f90202f70150b102f3560c41b300898704d4b400f49b00d0af0027f00009db1040002fb0190e55980e41a80091a70704480725aa09e05800705702a45a00b74e0110aa0030ad0196fb0896e919f1ab0bd1b10491af05e1ad0500b102f3560c41b300805b00698704d4ae0010af0027f00009db1040002fb05c0190e61a60091a91064600167540226050335a119e4510e840d0576f019d40602c2040052030135fe01d74f00b45b02a05600705908a6ee0cf74519c0ab07244901873d0231ab0bd05d01a5970d044f03f44b02e4470261b10491af05e1ad0506fb08974303073f02873b02520700e2010cd1ff0cc1fd0cb1fb0c80b102f3560c41b300805b00698704d4b400f4ae0014a50e34a302449f01c49d019]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294962176 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294962176) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294962176 12 c_Sw_m5s3_4294962176 (by decide +kernel)

theorem lb_m5s3_4294962176 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294962176 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294962176 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294962176

def f_m5s3_4294962400 (x : Fin 5 → Bool) : Bool := (4294962400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294962400 : List ℕ := [0x100460015a00001ea00411ece0f80026400008d80000007b00000000000000000000000008b80000000026000008d000000000001e80058599a365b258ec40083416090381000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014765d30000000000000000000000000000000000000000000000014f00000000000000000000000fc0054002ae0000000000000000010d00000000000000000000002a0cc0000000001e2b001080000000008580000000000000000000000000041c0000000000000000000000000000000a8800c6d50e870361a0c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001440000000000000000000000000000000000000000000000000000000000000000000000000000000000000418000091480000000000000000000000000000000000001425600790000000000000000000000000000000000000000000000000000000000000000000000000000000000ae540000001e000000000028493cc00f1000000000000000000000000000000000000000000000000000000a680000000023c0000000006e0000000000047000013a139fc00000000000009c00184c1602fd7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa0027e000000000000000000000000000000000000000000000000000000000000001610000000000000000000000000009380098007f8010200000000000000000000000000100000000000000000000000000000940022a0000001fa0094800f49e0015e86000000000003a00000000000000000000000000000000000027c000000000000000000e60000185f46e241548e009047e3d1d8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001566433694000000000000000000000000000000000000000000001486380000000000000000000000ae6300178000000000000000000000000000000000000000000001590029c8400000ed565251800000089000000000000000000000000000440000000000000025000beb95c2dcc0680b06028090680c1005,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000002aa0000000000000000000000000000000000000000000000000000000000000000000002bd5f00000000000000000000000000091800005da9000009c3a8000000000000000000000000000013b010000000000000000000000000009200001160000000977f49800002b5768400248e8000000001367200000000000000000000000000000000000036a80000000000000000258e2000000000267234d5f3d00001aed6000000000401900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000019e000000000000000000000000000000000000000000000000000000000000000000000000caa700000000000000000000000008780000bb0048800aa3e8000000000000000000000000000021c0000000000000000000000000000085000014b0048400d021a94013b3c8016c0019998000000002191300000000000000000000000000000000000084c44000000000000000000960000000001e718000000000007a00004d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c500000000000000000000000000000000000000000000000000000000000000000000000000000000000002b800000000000000000000000000000000000000000000041004c0000076801d2000000000000000000000000080009880000ef000000000000000000000000000000000036004bc0000000000000000d0013246bb800eb000007e00970000000760000000000000000000000000000005400968000000003a80000148025800000000000740007c00998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f80000000000000000000000000000000000000000000000000000000000000000160000000000000000000000000000a9979a4007b80000000000000000000000008c80000f9000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146000000000000000000000000000000000000000000000000000000000000000a28000000000000000000000000000000000000000000000000000000000000a200000000000000000000000000000000000000000000000000000000000005e98a4a000000000000000000000000000000000000008a2b4f05a5d00000000000000000000187369ba251087430000000000000000000000000000000000000000000000000000000000000002c564b35a1f16a3937a68d89500000d6940000000c449cf0000000000000026970b6592c52552a650b24ee7667289488b4523016fc7db8058670900800006f8540e0600001c4110203c000042804000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000000000000000000000000000000000000000000000000003100000000000000000000000001f000000000000000000000005e000000000000000000000008000000000000de0600000dd6e0005a000036c000000000001700001b41300001b20a73395ce10000000000000026ad400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000560000000504ca0000000000000000000000000000000000000000000000000000000000000000000002b63800000000000000000000000000000000004f0000000533500000000000000000000000000000060000000000000000000000000000000000000350000000002a0000000190000000228940000000005c00000000000000000000000000000000000000111a40000000000000000844800000000046708009c236c0000139000000000b38000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294962400 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294962400

def c_Sw_m5s3_4294962400 : List ℕ := [0x10556e70ae0580073000150570392ff0385ab04b5a10792fd0902ad01015d00300700e1ae0082fb08f2f908e9330471ad09d1a906d1a70541ab0d92f708d3030141b300605b00598702b00045b45645345144e44a4484463542041b005c09511300800400507800303254d03a00069c3fd2a81590060de1120040040090ac54a1110003fa2a61570060020ac11000400400907754610f0003f62a415500600207705900800400504a5440490003f42a215300600205910e5560ad15800c1550771530591570ac00800400510d6a210c00303215d00300700e15b05b69d0ab0009324074023fd2a92a62a42a20dd0a454c0aa15600c15305915507700800400510b69a10a0030a915d00300700e15b05a1590a86a70a70009324073fd3fa2a72a42a20a410954e0a615400c15305900800400510800303269d10769610615d00300700e15b0581590a51570760009323ff3fd3f62a52a20dc0a40080a354c0a215200c1550a115707515d00315b0571590a00009323ff3fd3f42a30db1052aa0172a91042a71032a51022a31010006d02ac0da1005a60ff0580070570395a109d05b00598702b0004564511ad05c09d0fe5aa07405600705907159e07305b00598702b00045b44e1ab05c0d900705703905909f5a105659a09e05b00598702b00045144a1a905c06d0fd5a30fc05600705907059807205b00598702b0004534481a705c0540081ab0731a70721ad09d1a905659f0715990705a00550580070570481af0386f106f2fe0153010fb2fd0902fb08f2f908e05d0252f708d5970461b10fa3030141b300605b00598702b00093345b45645345144e44a4484460470f91ae0081ad06d1ab0471a90541a70461b300698702b0005971b00460081ad06d1ab0471a90541a704659602505c00705909c6f60f80570486f10f71af06e1b300605b00598702b0004564514462fd2fa2f82f61b00900081ad06d1ab0471a90541a704659602505c00705709b6fb0f605909a6ee0f51af0991b300605b00598702b00045b44e4462fb2f82f61b008f0081ab0471a90541a704659602505c00705704805906c1af06b1ad06a6f10986ea0971b300605b00598702b00045144a4462f92f61b008e0081ab0471a704659602505c0070570966f30f40590956e80f31af0941ad0931a90921b300605b00598702b0004534484462f71b008d0906030370ac0020ab0245f50f24b30304a400b0af0017f00009db0d80002010b008c08f6030370ac0020ab0695ff0f14b30304ae01e0af0017f00009db0d80001ff0b008b0f05f40240aa0020ad0685ee08e4a400b49f0160af0017f00009db0d80001fd0b008a0ef5f60530aa0020ad0235ec08d4a601f49d0120af0017f00009db0d80001fb0b00890132030912010901ff08f1fd08e1fb08d5f40316030375ef0685ed0230ac0020ab04474508c35206735508b0b10455eb0dd3510dc34f0db34d0da34b0d935708a20708920500a93202b4b30304a400b49f01649d01249b0093590662090110af0017f00009db0d800098702b01320301c20101b1ff01a1fd0191fb01862900f0b00020ab04474508c35206735508b20500a3510dc34f0db34d0da34b0d935708a20708993202b0ad0224d800d4a400b49b0093590662090110af0017f00009db0d80009875eb0dd01320301c20101b1ff01a1fd0191fb01862900f0b00020ad02f74a0ee0ab0447450ed20500a93202b2070884d800d4ab02e4a400b2090110af0017f00009db0d80009873510dc01320301c20101b1ff01a1fd0191fb01862900f0b00020ab05274f0ec0ad02d7420eb20500a93202b2070874d800d4ae01e4a302c2090110af0017f00009db0d800098734f0db01320301c20101b1ff01a1fd0191fb01862900f0b00020ab0447450ea0ad02173e0e920500a93202b2070864d800d4a400b49f0162090110af0017f00009db0d800098734d0da01320301c20101b1ff01a1fd0191fb01862900f0b00020ab05274f0e80ad02073c0e720500a93202b2070854d800d4ae01e49d0122090110af0017f00009db0d800098734b0d90e67ef0e57ed0e44460e33f20e205a0e17f100949a0e000608493202b9860df0ae0de7f30dd7eb0dc7e90db7e70da7e50d97e30d80009db0d8,
0x11b108a3560661b300605b00598702b4ae01e4a601f4a400b49d01249b0090af0017f00009db0d80004462f91aa05c0251414510250005a14462f91aa0590250c475a14046713f0aa0025b713e0ad0211a600873e0291a90c344a06c05d0250b10551b107b1af06b1ad06a70713d6ea09759713c3560661b300698702b4ba04349f0160af0017f00009db0d80004514462f91aa0590250941ae0081ad0931a90921a713b1b108a1b300698702b0002f71aa05c07200400306300507f6d00da58009a2ad01015d00300700e43106200906193300a20401320301c20101b1ff01a1fd0191fb01820708662900f4d800d2090117f00009db0d80004460b105501320301c20101b1ff01a1fd0191fb01820507e62900f5ea0450b00020ab0440ad02173e02944a09f74503345105559a09e5a10563560664d800d4a400b49f01649b0092090110af0017f00009db0d80006f03f22061a905904400400306300507f43106200906162900f0b00020ab0245f50272040870ad02073c0284480706d00da58009a2ad01015d00393308459807200713a3560664d800d4a400b49d0120af0017f00009db0d80003fc2061a705907001320301c20101b1ff01a1fd0191fb01862900f0b00474d800d2090117f00009db0d800073d2062040871395ea0450b00c235606649b0097f00009db0d800044620708608c4851384460253560660005d55963f205d0851371b00081af0c11ad0c01ab0bf1a90be1a70bd1b300698702b0005d443106706734f08735108835313635513534d08634b0852060b998702b3590669db0d800035606601320301c20101b1ff01a1fd0191fb01820507e2070bc62900f5ea0450b00020ab1347791330ad04d73a03d4d800d49b0092090110af0017f00009db0d80004844473f235705d08c0461b106059602505c08b4500334520357440317460345f50275f702a3fd0323ff04200200400504a45a04045703f44f03e44b0294490283f503644703d3f302674e04e74b02f74302d73f02173d0205ed02373b04d5eb0220ac0020ab0695ff04f4070895570bb54f0415440496a707d69d03b4ae01e4ab02e4a601f4a400b4a302c49f01649d01249b0090af0017f00009db0d80003572ab2a22051530b00080060890556f107a0580073000150570392ff0382fd06e5a10792fb08f2f908e1ae0082f708d1a70541ab0d91ad09d1a906d1b108a3030141b300605b00598702b00045b45645345144e44a4484463fc05c08b0b42f60152fb0b32fd0b22ff0b13010b02f907b30301498702b0001b105c08a0040050ba00307c0006a655640700800608904c2aa01700901d2ad0102a905b2a705a2a50582a305754305e0009323f215b05901d00804c54305e15a00c1530591570ac1590de15507700303269d03b2aa0172a90dd2a70a42a50dc2a30db3f31323fc13140313040612f3fe12e3fb12d3f712c3f512b35409505d09c2ad01015d00300700e93304745a04074e04e5ff12a4520357460345f712945003345703f44f03e44b02944902844703d74403174b02f74302d73f02173d02073b04d0ac0020ab0245f509120201320108c1ff08b1fd08a1fb0893560b998702b4ae01e4ab02e4a601f4a400b4a302c49f01649d01249b0092090110af0017f00009db0d80002062040b00470172ab04c2a905b2a705a2a50582a305715a00c1570a615309c1550a21590aa3fd1283ff1274071265a11250091245a31235ab1223f20601b00462ad01015d00300700e59602500093245b45345144605d09c1215560ad00400400303c5430b80004063f31590080060aa0b554c0aa00400400303c5430b70003fc3f31570080060a612054e0a600400400303c5430b60003fe3f31550080060a20a254d0b500400400303c54305f0003fc3f315300800609c11f15a00c15911e15711d15511c15311b00058015c09a0152f70b42f907b2fb0b32fd0b22ff0b13010b01b009530301498702b00045b45645345144e44a44844635420405c09501d00804c54305e15a00c1550771530591570ac1590de00303269d03b2aa0172a90dd2a70a43fb11a2a50dc2a30db3f51194031183fe1173f71166ef09a6e90956f709c6f21155a311440605d3fc07a3f30af6fa05c6eb06c6f0,
0x13fd2fc2fa1ac1aa05c05901603c54304a00204915b0450090d54300d46280d30aa0020ad02258009a5ea02615d0033f204493300a1a80082040471af04b1a70802070860b10555aa05c4470d26fb0d16e70d02fe0155970463010813030141b300698702b4d800d49b0090af0017f00009db0d80006f045b4513fd2fc2fa2f82f61b01ac1aa05901705d3000156fa05c2ff0385ab04b1ae0081a70700580070570486f10172fd0901a906d1ad09d4500337440312fb08f2f90252f70721ab0d945a04074e04e5ff04f40701045703f44f03e44b02974b02f74302d73f0210ac0020ab0245f50272040472070860b10551b108a3560663030141b300605b00598702b4ae01e4ab02e4a400b4a302c49f0160af0017f00009db0d80004463fc05c00301007a3000152ff06f30301498702b0006f13fc2fc2fa2f82f60170172a50cd2a90cb15400c15915869e0cf54e0423fe02a5f603474703545304c4660c475a15760b0504130ce2ab07d2a70a72a31565630582ad0106a60a915703200901d54304a15306a15b05945003345703f44f03e44b0294490283f50363f302674403174b02f74302d73f02173d0205ed0235eb0220ac0020ab02415d00300700e5f502793300a2040472070860b10553560664ba0434ab02e4a601f4a400b4a302c49f01649d01249b0090af0017f00009db0d80004464073fc05c00301015515800c1550cc00056315c15a1561520580601b00460005973f20570070571540590715b715359e0731aa0081af04c2f908e2f708d1ad09d1a906d1b108a45b08b1a70541b300605b00598702b00046745645345144e44a4484464073fc05c04c1526fb1513000152fd06e2fb0990580070570395a10792ff03830301405b00598702b00045a4514072f82f61af05c04c04c2aa0172a905b2a705a2a50582a30572ad01000093215b00804515020601320301c20101b1ff01a1fd0191fb01862900f0b00374d800d2090117f00009db0d800048520403b0630020046d00da00507f58009a2ad01015d00300700e0009324300080040c22060473560669db0d80002040b00370461b106059608505c08b4500337440315f50273fd0324520357460345f702a3ff0cf69f14f69d03b2aa0172a914e6ab14d40b08260303745a04045703f44f03e44b02944902844703d74e04e74b02f74302d73f02173d02073b04d0ac0020ab0645ff04f40707c60b0505d40674130ce4300630020490b10455eb07e2a70c82a50762a30755630c755a0c65570c56d00da58009a2ad01015d0033560664ba0434b30304ae01e4ab02e4a601f4a400b4a302c49f01649d01249b0090af0017f00009db0d80009323f220515a1570080320b815800c1570b71550b615305f00054315c15a04a0ca2a60172a90ab6b20832ab03b69c0784120503fc02760a0645f40240aa0020ad0685ee14c3f60772a30a12a50cd5630cc54d05115400c15304915906b1570690040042ad01015d00300700e4ba0434a400b49f0160af0017f00009db0d800093220515a0b000800204914b2a40172a90cb69e14a2a70ca6b20834120503fe02a60a0645f60530aa0020ad0235ec0363f404a2ab0892a30a35631495440492ad01000700e54f0413560664ba0434a601f49d0120af0017f00009db0d80009322051530b00080050490c940b0826030370ac0020ab0245f50273fd07869d03b2aa0172a91482a70a82a50a52a30a055a1472ad01054d03a4b30304a400b0af0017f00009db0d80009322051590b000800506b0ba6a707d2aa0172a914640604f5fe0696b208341205060a0640aa0020ad03760208240a0c90040042ad01000700e2a70c82a50762a30755630c755a0c65570c54ba0434b30304ae01e0af0017f00009db0d80009322051570b00080020690bb55607c00200400504a00901d54404954305f0004073f43f215300606a00400304200504a00901d54f04154404954305f15200c1591451571441551433fe02a5f603474703530108145305415b0593fc0274490283f50363f30265f403173d0205ed0235eb0220ac0020ab05274503374f04045104845b0740560070590255a01425ab0801a60081af06b1ad06a1a90c36f109815d00300700e93300a2040472070860b1055,
0x10674300045d508559705700901d3f30265eb00054300e15d00393300a20400605c0050000000020ad0220ab0080b100749b0090af0017f00009db0d80005eb00003d73b0d744600b35606649b0097f00009db0d80005eb0ab00806262900f43000400906193300a2040064d800d7f00009db0d80000b100701320301c20101b1ff01a1fd0191fb0182070bc62900f0b003705c0054d800d2090117f00009db0d80002040060081af0c11ad0c01ab0bf1a90be1a70bd5d51660580070570d648503b59704644600c2050101b108a1b300605b00598702b00005c00500443106200906162900f0b00020ab0d75ea0263f21653000152ff0d02fd1642fb1632f91622f71616e60d20ad04d0580070570d673a03d59704644600c1b108a93300a35606630301405b00598702b4d800d49b0090af0017f00009db0d800020505c01004a15b05e00054315c00e01d00804954304a15b0593f302615d0035eb02293300a0ac0022040470030103fd00c0b10552070860ab00b49b0090af0017f00009db0d800044605c00c0381ae0081ad1602fe0152fd15f1a90443010815af15e6ff15d6f115c1a705405800705701e4520357460345f702a3ff0422fb08f40706a54f0412f90252f707215200c1ab0d945101615903a15505145703f45f15b44f03e4490283f503645a04054c06515703200700e74b02f75315a74302d73d0205ed02374e01700204900901d54304a15b0593f302615d0035eb02293300a0ac0022040470b10552070860ab00b1b108a3560663030141b300605b00598702b4b30304ab02e4a601f4a302c49d01249b0090af0017f00009db0d80004463fd05c00c1592fc01530105d2ff0d16f20966fa09b30301498702b00045b4534062fa2f82f605701e03c3f203215600c15903a15505115304154c06554e04200204954304a15b0450090d54300d43fc02758009a6280d33fe02a5f60535f402415d00393300a2040472070860b10554d800d4a601f4a400b7f00009db0d80004460ab00b04f5fe04e40706a15200c15903a15505154c06500204915703200901d54304a15b0593f50363f30265ed0235eb0220ac0020ab05215d00300700e93300a2040472070860b10554ae01e49d01249b0090af0017f00009db0d800074e4463fd0170561a80081af04b1a70805a00395aa0740560070590162fd0901ad09d2fb08f2f90252f70721b108a1ab0d91b300605b00598702b00045b45645144e4463fd05c01606d44b0291a80081af04b5aa05c73f0216fb05d1a705440706a4520354490283f503674603473d0205ed0230ac0020ab0535f702a3ff04254f04115200c15903a15505154c06500204915703200901d54304a15b0593f30af3000152ff06f6f00176e70ae15d00300700e93300a2040472070860b10552f90252f70721b108a3560663030141b300698702b4a601f49f01649d0120af0017f00009db0d800045b451446]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294962400 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294962400) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294962400 12 c_Sw_m5s3_4294962400 (by decide +kernel)

theorem lb_m5s3_4294962400 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294962400 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294962400 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294962400

def f_m5s3_4294962336 (x : Fin 5 → Bool) : Bool := (4294962336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4294962336 : List ℕ := [0x100000000070000000040265166b001980000970000000858000000000000000000000000968000000004280000960000000000000000958000000000000000634522712888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044bd188000000000000000000000000000000000000000000000017e00000000000000000000001b2001e000000000000000000000011d00000000000000000000000000000000000016c7001170000000008c8000000000000000000000000004580000000000000000008e5e3bb56f200c080144a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000820000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000005680000000000000000000000000000000000000000000005a7800840020c0000002cc00000000000000000000b700000b90000000000000000e79d8000000000000000b200000000000000000000000195d4240107000000000b680000005c0000000000000000000000000000000000748000000002dc000000000c0000000000005b000014b1787c54291409c4c00a4801bcdd6e36d4200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003900000000000000000000000000000000000000000000000000000000000000000000b900000000000000000000000009d0019c00880021e0000000000000002d00000000006e0000000009c0024a000000000000000000000055c00009c800e457001b6aa0000000000046800000000000000000000000000000000000310000000000000000000b0000027218c2349a0a60099cca6330978000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc0000000530000000be3a8840000000000000000000000000000000000000000000017b76000000000000000000002ef2055000460000000017f7280000000000000000000000caad80000000056800000048e36848a80000009080000000000000000000000000025c00000000000004a800e65f3c0f4bab51d028360e0380c2006,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054400000029eea000000000000000000000000000000000000000000000000000000000000000000000001710000000000000000000000000009b80000cf00000006a61800000000000016700000000000001148fae8000134000024c0000001cc00000000000a7802ac00004d800002280000000ea38000000001828c000000000000000000000000000000000000603140000000000000004a0ac000000000187c0024f5200003047d0000000000013c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c00000000000000000000000010c00000000152000000000000000000000000000000000000000000000000000000000000000000000000ebbe80000000000000000000000008f80000410000000cb0f002e80000002b000006000000000023c000000000c90000000000000000000000000000056400000031c000066800000010aa000000000235220000000000000000000000000000000000008c2600000000000000000012c0000000001412918000000000ec00a6510014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006100000000080001f80000000000000000000000000000000000000000000000000000000000000000000001580000000000000000000000000000000000000000000004b0050c0000000000000b28000000000000000000009200a100001020000000000027c014100000000000001c40000000000000000000000088014082c0400fe00000f4009f80000007f80000000000000000000000000000090009f0000000003f40000200027a000000000007d8007f4e6c514000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016070d4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8342d80043800000000000015f000000000948000089000000000004aad75e000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000000000000000000000b49340000000000000000000000000000000000000000000000000000000000005a89c0000000000000000000000000000000000000000000000000000000000000980000000000000000000000000000000000000000000000000000000000001b5769a80000a000000000000002e0000000000000000248cc499c1ae000000000000000000003dd228eb258ac15e0000000000000000000000000000000000000000000000000000000000000009a689d5a4d36a1b0aa543399400885faf6de005e55176be00000000064000e894491bd207938970b49b2d965ac911dc0d670402c3a1af41a2d0340200001e6390683c00007b0241011005cca001000c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe000000000000004c00000000000000000000000000000000000000000000000000018c000000000000000000000000048000000000015c0000000001000000000027400000000146000000000f20600000f1780006200003bc000000000001c00001dc1500001da047d3ddf27c000000000000028ca4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040000003a000000014466000000000000000000000000000000000000000000000000000000000000000000000156ae00000000000000000000000000000000004a0000000000b80000000058ac600000000000000006e86000000000000013c0000000000000000000071d8400000000000001580000001b0b0000000000a4850000000000000000000000000000000000001a9900000000000000000c0700000000000b7a8007c2e00000014a0000000006f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4294962336 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4294962336

def c_Sw_m5s3_4294962336 : List ℕ := [0x169d02c2aa0092a90f02a70c63fb12d2a50ef3f712c2a30ee3f512b3f312a4001294031286ef0c06eb0bf6e91276e71266f41253fc0984060cf6f00446fa0ce6f708905800f05708d5a51243000392ff06b2fd0542fb0532f90662f70645ab0cd5a10712ad00815d0070070101ae00d9330671ab0c11ad0c21a90b81a70683030381b300c05b00e98703300045b45645545144e44a4484463542041b005c08d1230080050050cc54d12200302000069c3fd2a81590060f11210040050090cb54a1200003fa2a61570060020cb0920080050050975460960003f62a415500600209206f0080050050955440940003f42a215300600206f11f55711e15800615306f1570cb15509200800500511d6a211c00302069d11b15d00700701015b0930009324074023fd2a92a62a42a20f011a54d0c615600615306f15509200800500511969a1180030ca15d00700701015b0911590706a703b0009324073fd3fa2a72a42a20c60c91540065510c815306f00800500511700302069d11669611500701015b06e15905b15705a15d0c70009324013fd3f62a52a20ef11454d0c600803a15200615509015d00715b08f1590591570580009324073fd3f42a30ee1132a80092a71122a51112a31102ab0c50006d02ac0ed00f05908e05708d5a606d5a105605b00e9870330004564511ad05c0c20c25ab10f05600f05908b59e08c05b00e98703300045b44e1ab05c0c100f05708d0590c45a106c59a0c305b00e98703300045144a1a905c0b810e5aa0c205600f05905559805705b00e98703300045b4481a705c06800d1ab08c1a70571ad0561a906c59f08b5990555a004405800f05701c1af06b6f108a2fe0392fd0ef2fb0ee2f90ed2f70b830110d05d0175970521b110c3030381b300c05b00e98703300093345b45645144e44a44844606710b1ae00d1ad0c11ab0681a90671a70521b300c9870330005971b005200d1ad0c11ab0681a90671a705259601705c00f05908905701c1af0546f60886f106a1b300c05b00e9870330004564514462fd2fa2f82f61b00ef00d1ab0681a90671a705259601705c00f0590c06ee10a0570691af0531ad0876fb0861b300c05b00e98703300045b44e4462fb2f82f61b00ee00d1ab0681a90671a705259601705c00f0590bf6ea10905701c1af0661ad0be6f10651b300c05b00e98703300045144a4462f92f61b00ed01705c0bd5970521a600d1af0641ad0bc1ab0bb1a90ba1b300c98703300045b4484462f71b00b80b85fb0850ac0020ab02b5f51084ab01f4a400b0af0017f00009db0ec0002010b00b71075fe0160aa0020ad0845f20b74ae0114a30300af0017f00009db0ec0001ff0b00b61065f402b0aa0020ad0635ee0b64a400b49f01b0af0017f00009db0ec0001fd0b00b51055fe0160aa0020ad0375ec0b54ae01149d0140af0017f00009db0ec0001fb0b00b201a2030b92010b81ff0b71fd0b61fb0b55f402a5fb0855f30845ef0635ed0370ac0020ab0357451043520b43551030b100a5eb0f13510f034f0ef34d0ee34b0ed3571022070b22050049320334ab01f4a400b4a303049f01b49d01449b0033590b32090190af0017f00009db0ec00098703300420401a2070b29320332030292010281ff0271fd0261fb0252090199db0ec0009875eb0f101a2030292010281ff0271fd0261fb0255ea00a0b00020ad03674a1010ab0357451002050049320332070b14ab01f4a400b49b0032090190af0017f00009db0ec0009873510f001a2030292010281ff0271fd0261fb0255ea00a0b00020ab05075b0ff0ad0517420fe2050049320332070b04ba0124a303049b0032090190af0017f00009db0ec00098734f0ef01a2030292010281ff0271fd0261fb0255ea00a0b00020ab0357450fd0ad03473e0fc2050049320332070af4a400b49f01b49b0032090190af0017f00009db0ec00098734d0ee01a2030292010281ff0271fd0261fb0255ea00a0b00020ab05075b0fb0ad02f73c0fa2050049320332070ae4ba01249d01449b0032090190af0017f00009db0ec00098734b0ed0f97ee0f84460f77ed0f605a0f57f100349a0f43f202400604f9320339860f30ae0f27f30f17eb0f07e90ef7e70ee7e50ed7e30ec0009db0ec,
0x104b73c03f30107f4480553fc0935980571a600d1b107505d0175971512ad00815d00700701093300420404f2070920b109f6f10651af0711ad0561a906c35608f1b300c9870334bc07e4ba0124ae01149d0140af0017f00009db0ec0005a14462f91aa0590af0092a90432a50612a703b6b20426a60400040052ab07300301d2a303a56304155702215200615704d15904c15b07d15504b1a600d1a90e35b615030114f00907c4300a44660604120234060156280a375a05060a0325fe0160aa0020ad0e27460e145214e5800bf2ad00815d00700701093300420404f20707a1af0531ad0877070e06fb0866f20df35608f1b300c9870334d80314ba0124ae0114a70a20af0017f00009db0ec0002fb1b01aa0b00590ae0641ae00d1ad0bc1a90ba1a70bd1b10751b300c9870330002f71aa05c0640d773b14d35409f3f201e20401a2030292010281ff0271fd0261fb0252070925ea00a35608f49b0032090197f00009db0ec0004460b109f14c4310a135409f62907b0b00020ab02b5f501820409377814b0ad02f73c03f4480554840de5d40a059805735608f4d80314a400b49d0140af0017f00009db0ec0003fc2061a705909301a2030292010281ff0271fd0261fb0255ea00a0b004f49b0032090197f00009db0ec00073d20620409314a5ea00a0b007a35608f49b0037f00009db0ec00044620709208d48514944601735608f0005d55963f205d08d1481b000d1af0dd1ad0dc1ab0db1a90da1a70a01b300c9870330005d44310910b43551473531463510b134b0ae34f0b034d0af2060d69870333590b39db0ec00035608f01a2030292010281ff0271fd0261fb02520509f2070d95ea00a0b00020ab1453551447791430ad03d73a03e4d803149b0032090190af0017f00009db0ec0004844473f235705d08d0521b109b59601705c08d45002174402a5f50183fd02000206f45a04a45704844f07944b04744903f3f505f44703e3f302e74e04974b03674305173f03473d02f5ed03773b03d5eb02d0ac0020ab0165ff0154070735570226a70d869d02c4ae0114ab01f4a400b4a303049f01b49d01449b0030af0017f00009db0ec0003572ab2a22051530b000800607300f05904405701c6f10983000392ff06b2fd0542fb0532f90662f70645a10711ae00d1ad0c21a70681ab0c11a90b81b10753030381b300c05b00e98703300045b45645144e44a4484463fc05c08d0d32f60392f90d22fb0d12ff0d02fd0743010993030389870330001b105c07500500504000301d0006a65564070080060730732aa0092a90932a70912a308f0090132ad0082a506e5430720009323f215b06701300807354307215a00615509215306f1570cb0030201590f169d02c2aa0092a90f02a70c62a50ef2a30ee4061424031414001403fc13f3fb13e3f713d3f513c3f30d735408d05d04f2ad00815d00700701093306745a04a74e0495ff13b45409e74809d5f913a45002145704844f07944b04744903f44703e74402a74b03674305173f03473d02f73b03d0ac0020ab02b5f50b920201a2010b71ff0b61fd0b51fb0b23560d69870334ae0114ab01f4a809c4a400b4a303049f01b49d01449b0032090190af0017f00009db0ec0002062040b004f0092ab0732a90932a70912a308f2a506e15a00615904f1570f31530c01550f24071393fd1384011375ab1365a11350091345a51333f209b1b00522ad00815d00700701059601700093245b45545144605d04f0750020050050456930462aa0092a505b2a70702a30592a90782ad00893304f54305e0004063f315900800604f0092ab0462a905d6920450040052a30582a709a2a505a2ad00800307593304f5430770003fc3f31570080060f30092ab0462a905d2a70766920450040052a30902a50d52ad00800307593304f54303c0004003f31550080060f20092ab0462a905d2a70762a50d46920450040052a303a2ad00800307593304f54305c0003fc3f31530080060c013215a00615913115713015512f15312e00058015c0bf0392f70d32f90d22fb0d12fd0742ff0d03010991b008d30303898703300045b45645545144e44a44844635420405c08d01300807354307215a0061570cb15509215306f0030201590f1,
0x100f1a90b82070920b109f3fd07f05701c1b109935608f1b300c05b00e9870334a400b4a30300af0017f00009db0ec0006f045144a44630105c0391715af1701aa0351a90b805800f05d08d5970521b103805b00e9870330005d545e45144a4463f23000560380173010982ff08a2fd06a2f90650006f15d545144a4463fc3f20170171b10380005d545144a4463f23002fe2fc2f801716f05c0750003001b10380392fb16e2f70bb1aa0351a90b805d0175970523030389870330005d545144a4463f23002fe2fc2f81b001700500509700901354609654303c15400615306f1570cb1590f100302069d02c2aa0092a90f02a70c62a50ef4000e640316d3fb16c5f809d2a30ee5fb0855f308474909e15b0674060153fc0183f70e83f505f3f302e5fe0495f402a5ef0635ed0375eb02d0ac0020ab0354550e574f04a74502145b06945101c05600f05904b1af06b6fb16b6f516a6f108a2fe0392fb0502fd0532f70642f90662ad00815d00700701093300420404f05d0172070920b109f59705235608f30303805b00e9870334ae0114ab01f4a809c4a400b4a303049f01b49d01449b0030af0017f00009db0ec0004463001b01aa1a80350092a90432a50612a703b6b20426a60402ab0730040052a303a00908200301d41408141202340601560c08060a0325fe0160aa0020ad02f73c03f4480555640a556304155702215200615b07d15904c15704d15504b5980572ad00815d00700701030107f9330043fc09320404f1a600d20707a1ad05435608f1b300c9870334bc07e4ba0124ae01149d0140af0017f00009db0ec0006fa6f01b01ae1aa1a80b005904b0565a00444500217440350aa0020ad03674a04845608e5a606d35608f4ab01f4a400b0af0017f00009db0ec0006f01ad0b00590540092a90432a50612a703b6b20426a60400040052ab07300301d2a303a56304155702215200615b07d15904c15704d15504b1a600d1a906c1ad05600907c5a00444300a44120234060154500216280a360a0325fe0167440350aa0020ad03674a04845608905800f05d0175970521b10741af0540570536f60885800bf2ad00815d00700701093300420404f2070920b109f6f106a35608f1b300c05b00e9870334d80314ba0124ae0114ab01f4a400b0af0017f00009db0ec0004463002fd1aa0530061530411550835620a854c0a70020050090860050531571691591681a800d1a71675a91664051654591643ff16341202360a0e775b0604670a65fd16274d1615f716070715f6f815e4000e65f809d74909e4550e56f515d1ad06d5a715c15b0673fc0184570483f302e5f402a74b0365eb02d0ac00215d0070070100ab03593300474502120404f45101c2070920b109f1b10741af0546f60886f106a35608f1b300c9870334ba0124ad15b4ab01f4a809c4a70a24a400b49b0030af0017f00009db0ec0004463002fd1aa0570530c915400615315a5510c80004013fd15c15a15815600908615954f1581540061530e45551570004043fe15c15a15815600505300500301d00509500901355702254409454305c15200615904c15704d15504b1a600d1a91565a31554530e17470e215b0674060153f505f3f302e5fe0495ed0375eb02d0ac0020ab05074f04a75b06045b0694670a605600f0590ae1af0531ad0877070e06fb0866f20df15d00700701093300420404f2070920b109f1b107535608f1b300c05b00e9870334ba0124ae0114a70a249d01449b0030af0017f00009db0ec0004463002fb1aa05c05006f00301d2a30ee5570224060151520065fe04915904c15704d15504b74f04a30107f45b06815b0673fc01844903f3f505f3f302e5f402a73d02f5ed0375eb02d0ac0020ab05074502175b06045101c4670a605600f0590af5a01541a600d1af0661ad0be1a915370715215d00700701093300420404f2070920b109f1b10756f106535608f1b300c05b00e9870334ba0124ae0114a400b49d01449b0030af0017f00009db0ec0004462f91aa05c0660092a90432a50612a703b2ab0736b20426a60402a303a00400500908200301d41408141202340601560c08060a0325fe0165640a55630415570220aa0021520060ad02f15b07d15904c15704d155,
0x149b0037f00009db0ec0002ab2a420500103830103905701c6f101745002145f0ab44b04744703e74402a7530aa73f03473b03d0ac00205d08d0ab02b5d40915f501843004e3fd0205800bf5970446d00c569d02c0b100a5eb01e15d0073f301000501293300435608f4b30624a400b49f01b49b0030af0017f00009db0ec0002ab20500300103830103905701c6f101745002174402a5f50183fd02069d02c2aa0092a917d6ab17c40b0ac6030ad45f0ab44b04744703e7530aa73f03473b03d0ac0020ab0165ff01540701d05d08d5d409143004e6d00ed2a709a2a505a2a305855a0eb5570a90020050090135430770b100a5800bf5970445eb01e0070242ad00815d0073f301000501293300435608f4b30624ae0114a400b49f01b49b0030af0017f00009db0ec0002051570110436b20422a80092ab0d84120236a604060a0324060155fe0160aa0020ad0ad6020ac40a0ea56317b2a709a0090132a505a2a305855a0eb5570a954307715600615502e1530141590220b100a15b0675eb01e3f302d2ad00815d0079330044ba0124b30624ae01149b0030af0017f00009db0ec0002050050120f13fc0185f402b0aa0020ad0ad6020ac40a0ea55a17a69d02c2aa0090b100a2a90785eb01e0070242a70702a505b2a30592ad0080090133f302d93300454305e4b30624a400b49b0030af0017f00009db0ec0002051590050220612a40092a703b2a90436b20426a604041202340601560a0325fe0160aa0020ad0375ec05f3f40952ab0732a303a56304155702254409400901354305c0b100a5eb01e0070242ad0083f302d93300435608f4ba0124ae01149d01449b0030af0017f00009db0ec0002051530050141792a60092ab02c69c0cc2a90436b20424120233fc01860a0325f402b0aa0020ad0635ee0e83f60972a50d52a30905630e954d0835460960b100a5eb01e2ad0080090133f302d93300454303c4ba0124a400b49f01b49b0030af0017f00009db0ec00020515500502e07215a00615905e15503c15305c54204569302e15702d2ad00815d0070009323f300502d0462aa0092a905d2a70762a50d42a31780006932ac02e0092ab0462a905d2a70766920452ad0082a505a2a30585430770009323f315700502d04b00200500907c15b0304300a44140816280a360c0804060153fc0185fe0165f402b0aa0020ad02d0070100b102f5ea02e5800bf15d0079330044d80314bc07e4ae0114a400b49b0030af0017f00009db0ec0003f320500401008256417700800500301d55717600041540715b0060040300a143004e0020050091756d00ed5800bf2ad00815d00700701093300462907b4d80317f00009db0ec0003f32050b100402f0020ab0800ad02d60d0815ea02e4150823f201300800500301f5640a593300454305c4bc07e49b0030af0017f00009db0ec0002051530b000600401f0cd1ae00d1ad06d5aa0ce5a708e05800f0570696fb0cf3000351a904d1ab0c11a706846606045a04a45704844f07944903f75a0e774e04974b03674305173d02f60b0234130a81b107505d08d59704444b04744703e3f302e73f03473b03d5eb02d0ac0025d40910ab01643004e5ff0156d00ed5800bf40701d2ad00815d00756304155702235608f1b300c05b00e9870334ba0124ae0114ab01f4a303049f01b49d01449b0030af0017f00009db0ec0009322051530b000301f17405600f0590c45b70e359a0c305b00e98703300046744a1a905c04d03830103905701c6f101745002174402a5f50183fd0a705d08d59704445f0ab44b04744703e3f302e7530aa73f03473b03d5eb02d0ac0020ab0320b107b60b0236280a15d40914130a843004e0020050091735630e954d0831540061530e46d00ed5800bf2ad00815d00700701093300435608f4d80314ba0124b30624a400b49f01b49b0030af0017f00009db0ec00055440420515a15815600404c07c00807843004e2a80096d00ed2a505b2a30592ad0089331722a703b6a60ca1580061550832ab02c1570a91530225800bf54c0a769c02055601d0004073fd15c15a00304b09b1b00520005973f204407944e08b74305159e08c0ac0021aa00d0ab02b1af0715f50181a70935a004420404f1ad054058,
0x100d1af0dd1ad0dc1ab0db1a90da1a70a05d50de05800f0571815970521b107548518005d0d920601a2030292010281ff0271fd0261fb02562907b44609f5ea00a0b00022050011b300c05b00e9870334d803149b0032090197f00009db0ec00000007a20604f20500135608f9db0ec0000b000203c54201315400600800515301f0030070b100a5eb01e00702415b06e15905b15d0c79330043f30100050121570112a400149b0037f00009db0ec0002050010092a90782a70702a30592ad0082ab0011580070020050090020070249330043f30100050120002a420500117f40404c55517e15400615b06715d00715301f0b100a5eb01e0070243f301000501215701193300449b0037f00009db0ec00020515800300705e15800615301f15503c0b100a54201315b0675eb01e00702415d0073f301000501215701193300449b0037f00009db0ec0002a420500900200615905e15503c54201300800500300115301f0b100a15b0675eb01e00702415d0073f3010005012157011933004]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4294962336 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4294962336) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4294962336 12 c_Sw_m5s3_4294962336 (by decide +kernel)

theorem lb_m5s3_4294962336 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4294962336 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4294962336 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4294962336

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

def f_2 (x : Fin 5 → Bool) : Bool := (4294962176 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4294962176

def f_3 (x : Fin 5 → Bool) : Bool := (4294962400 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294962400

def f_1 (x : Fin 6 → Bool) : Bool := (18446744073624668160 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨1, by omega⟩ ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294962336 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294962336

def f_6 (x : Fin 5 → Bool) : Bool := (4294966432 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294966432

def f_4 (x : Fin 6 → Bool) : Bool := (18446744073691778048 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_4 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938463463369258311740293120 : ℕ).testBit (tableIndex x)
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
    ⟨(fun k : Fin 6 => (11 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [6, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_99926__k8

theorem PEqualNP.Outside.V_meta_99926__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463369258311740293120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463369258311740293120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_99926__k8.upper, PEqualNP.Outside.V_meta_99926__k8.lower_0⟩
