import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104509__k8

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

def f_2 (x : Fin 5 → Bool) : Bool := (4293980160 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 4 ≤ t := lb_m5s3_4293980160

def f_3 (x : Fin 5 → Bool) : Bool := (4294769664 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 4 ≤ t := lb_m5s3_4294769664

def f_1 (x : Fin 6 → Bool) : Bool := (18446743665681367040 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_2 sub_3

def f_5 (x : Fin 5 → Bool) : Bool := (4294769664 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4294769664

def f_6 (x : Fin 5 → Bool) : Bool := (4294901248 : ℕ).testBit (tableIndex x)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 4 ≤ t := lb_m5s3_4294901248

def f_4 (x : Fin 6 → Bool) : Bool := (18446743992103862272 : ℕ).testBit (tableIndex x)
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
  size_ge_add_two_of_restrict f_4 ⟨2, by omega⟩ ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_5 sub_6

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938363131533567160894881792 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨1, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨1, by omega⟩ false x)) t' → 6 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem req_4 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨1, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem sub_4 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨1, by omega⟩ true x)) t' → 6 ≤ t' := by
  rw [req_4]
  exact lower_4
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 8 ≤ t :=
  size_ge_add_two_of_restrict f_0 ⟨1, by omega⟩ ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (21 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_4

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [12, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104509__k8

theorem PEqualNP.Outside.V_meta_104509__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938363131533567160894881792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938363131533567160894881792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104509__k8.upper, PEqualNP.Outside.V_meta_104509__k8.lower_0⟩
