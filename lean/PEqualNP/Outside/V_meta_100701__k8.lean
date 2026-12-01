import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100701__k8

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

def f_m5s4_4227907584 (x : Fin 5 → Bool) : Bool := (4227907584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4227907584 : List ℕ := [0x100000000000000000000000000000000000000000000000000004190000000000000000000000000000004180000000000000000000000000001caaae4200000000000000000000000000000005c40000000000000000000000a0c0011404afd83b8ae0000000000b000000001c90000000000033c00000000000001c382e0001b9e600006e0000000000000000247000b6400000000000000000000014a8290002fc00000066000000000000014a02f36c5c80000009200000000000001498005380000000002c000000000000000000000000000000000000000000000000007b000d580000000000000000000001c987c0000000000000000000000000001c92b80000000000000009000000000001c898f000b400000000000000000000000003bd0000000000000000011800000001ca25d0000000000000000000026000000b104c23042d3205409c13423846000750000b6294310000000000000000000000000000000000000000000000000000000000000000000000006caa14431fc17c6001403a0000000028468a000000b300084c000000000002e8000007ec003340000000023e000000eb80000000000000000298000eb0bc000000000000000019f70a371518aa13e308000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006883900000000034c002c1000a18450881b030c5a8fd0000000017a000001e521e000000003f258a425c58001a030400000000000000000000016f000000000002ac5862254c3b1108aa458bb0000001fa0bc52e0003c8000002c800000000001bd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebc00000000000002cf0000000000073e0000000000000000000000000000000000000000000000000000000000000002c28d0b00fc27a4f08b8f700076c0016828059cb316500000000000000000000000000000000000000065800000000004145af05c510e800000000000000cf400000000000004135ac0d0001420000000000048600000000000eae069211bd058000000000000011d5c636c8f122000000000000000000000000000000000000000000000000000000025e648000000000000000000000000000000000000000000020e800000000000000000000041c0000000029d6d4000000000000000000000000000000000000000513bb054000ad000000000000008740021c0000011b14b28a1991da3a00000000000000002112dc00089a0641217078427800000001e3c111ba470000800000000036c51adc5b4b6800000000000000000000000000000000000072d8a0000000000000000074000315000000000000008600000000000000000000001bfb0d000000000000000000000000000000000000000001a6000855932542b0c4187a4f0009a133a664ca80c000000000000000000000000000000000003b400107c9c0f3000000001fe0000000022b78accde23a90000020f000000d4c002b456a000003c0000a88004054dc9a4000000000000000000000000000000000000000007880000000000000000000000000000000000000000000000000000000000006cc0000000000000000000000ce80016a000ce59c09e000000000000008900023016e1900040b000000000005ba9240022e2367583b3c60007607fc0a812404000006ee000000000000000000000000000000000001aa80000000000000000000003b30000000000000000000000678cec003b2000000000000000000000000000000324646c8990b203e41c80501b0240500200e03416804805,
0x1000000000000000000000000071800000000000000005fc0000000000000000000000000000000000000000000073400000000000000000000000000000074c0000000000000000000000000000008bc0000000000000000000bf000000000869af80000000000000000001252f9000efc000000000000000000000000000000f39af00000000000000000000003600003e0c28fe0000000000000000000000000a585d2d53325d8f01df3107780000000000000000000000000000000000000000000000000000000003720c6b6c94a794e69e0d71ad000dd5a0800000000001b0000000000000ac0007100000000000000000b48004010000000000000000000030750530001863980000000000047d72931000820002776c20000000000000000000000000000000000000000000000000000000000003f0000000002b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039e53e0000016c550a9d532a5000001a000000000000000000000003760d20009513e00000000000000000003cd000000000000000000002a0005d1e48003068e400000000000002e1000000000000000000003853452000000416000b18000000e5bd175000001ae8000005b800000536000000000000000000000000000000000000000000000000024100000000000000e85d00000005bc00000000f2000000000ab400000708000000006c8a04000000007a1c1800000001ae000000000000000000000000000000000000000ffdc1000000001ad800000000001e74328c80000040c00000000000c188d1533465f4be17b000000000000000000000000000000000000000000000000005380000000073903000000000000000000000000000085000000214000000007a8000000000000000000065dfd87e1d800000000000b50001e50000000000000000000000000000000000000000000000000000000000ff1641e9000fdc000000000000000000000000000000000002cb00000000000000000002ca00000000000000000001ba6e0851b7b6e000000003f900000000000000b106603e000b26040ca00000000000000000000000005250b8001ca40000000000002070000000016d40f00041cdf8004a200082800000ed5638002aa000001cf00000000000000000000000000000000000000000000000000000000009400000000000000000000c4400000000ee800000000000000000000000000000000186000000ee400000000000000000000000000000000000000000aed2db2f65cb9d96a5c000c6d8d319630c5c0000000000000000000000000000000000000059aff89280000000000000000000000000007f40000000055d928000000000006c3aa000000000006b0003543560000000000000000000000000000000000000014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a900000000000000000000000000000000018e384000000000000000000000000227272eb0a30000000011500000000000000000000000000000000000000000000000000d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f83ee7d8fa8000006e0001b91188082280000000000000000000000000000000000000000000000000000000001900000000000000006800000710002820aa0002100000000000000000a48001b700000000000000000000000000000000004e0003680000003000000000000002cc00035601800000000000000000000007d00049c000000fe00000000000001508da0003ee0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000001910004ac0001f,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000003a4000001ce3971a800000342000000000001c60f1b1800658dd1480000ae0c80000000000000102796000000002580000005b12a2400038900000000000000001700000000011680053228434043000e213f3f3000de0358620f0001cd800000001be000000001cd00000000000000000000000000000000000000050c0000000000000000000000a2000000001cc800000000003ad75c001cb00000000000000480aa94f275730000000000000000000000000000000000002000000009d0000001220000019a46a000d89b203c000000000001a855978000000000000000000000000000000000000000000000000006499d000001988000000002208d000000000000000000000067e918000000000000000007a0d4000000000020380048800000000246000000a31484b800000000000000005a625d1e8005c8000000000000000000000000000000000000000000000000000000000000000566908001300000000000000000000000000000000000000000041b000000000000000000000083400000380000000002af73a00107b6b000000000000000000033e000915b6800746000002c2056140000000000000018e00000000000326000000df10443e032c000000000000000b7e10800000000b88000003182925337c8f0000f00000009008e62cb18e1a8e00000000000000000001bd000000000000000000000000000000000000e88e531200000000000000000001d162600000381000000003bc57a000000006fc000000000000018700000000000000000eec00000000001be800000000001fa00000000000150bd5982ba00000000113040000000000002488c80000000000000000000000000000000000000000000000000000003b850e000cb3fd00108112937000a20000000000000000068c8b000000754000000004c0cc800000000000968004da000000000000000005f446000003c3718000000003b90113600000000000000000000000000000000000000000000000000000000000000000023800079000000000000000000000000000000000000000000000000000000000000000000000000000000000006ce000000000000000000066e0000000000000000000000cd8de00024c000000002ba5700000000000000222000000001c1462b98000e014a78c000000000000000000092000000000630ec94f4504904ca610000010b194000001148ed0000000037900000000000000000000000000000000000000000000000000000000000000035700000000000000000000000000000000076e000000000000000000000000000000000fe800000000001db00000000000000000000000000000000000000000000000140000fa00000000000110000a006c80027e0015b80000000000000000000000000000000000000000000000000000000000000000000000000000000000d68ad800000000000000000017d8000009f0580004f60000000000000000000000000690007f000000000000bf400000000f4800000000000000000000000000000024c00000000000000005fe0000000000035de8a370000000030500000000000000000000000000000000000000000000000000000000000000000000000000000000ac4003ef0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e940000000000000000000000000000000007a80000000000000000000000000008252b80041400000304000000002fa00071c000000000000000000000000000000185e819b0000000000000000000000000f3c00000000000000000000000000000019c0000000000000000000000000000002753ea0e,
0x10000000000000000000000000d2c0000000000000000000000000000000000000069e00000000000001a9000000000003510000000034e000001a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000af16c1aa000000000000000000000000000000000000000000000000000000000000000000000000001c23164580000000000000000000000000000000000000000000000000000000000000000000000000051c750000000000000000000000000000000000000000000000000000000000000000000000000007d0000000000000000000000000000001e1000000000003c100000000000000000000000000009d1a94c6448779f30000006b000000000000000000013d255656ca12b32965400167410516a3145289000000000000000012c3272e60000000000000000000000000251f94b2968f81ef3dc7b0003ee00000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000004d8f226a444ac95a26c634ed189440800af1b33089c4d4181408d65a534840ad25a38003fe98800000000000000000002b07313421c4cd2721f4a45fcaa30a10e5f886b0919e339841a460ec2c00000000000000002104a0770bb2ac654a71e663e418cc31e1ecc758e301498c0878b03032345520940381944d2ee264040f881102e000002ef0e204c2c800000bc00300200e001f8af101e00c040000006800080003a00000000000000000000000000003f000000000000000b000000000000000000ea000000000000001100000000000000342bd8000000000000006f000000000000001c00000000000000000000000000000000000000000000000000000000001a70000000000000000000000000000000007ce00000000000001f2800000000000002d20000000000000074800000000002ed030000000005d8000b68000000000000000010400000000000002bf0000000000000000024000000bc8000000b8000000000000006680000000175800000000000000000009d8000000000000028200000000000000a88000000017510c00000000000000ad800000000ba4d280000000174021000bdc002f81f2000003ed000000000c50f4000000000000000000000000000000000000000000000002018a000001f6000000000a80742c800000000000000000af000000000007d60000000017a0d8000005e60000026a7d400000000000000002727d223c00000000a80000002a49ac820000000000000000000000000000000000000000000000000000000000000000000004beac800000000000000000000000000000000000000000001f400000000000000000000003e600000000000376000000007c8e980000000000000000000000000f47c61cc000007c4000000003da0b400000000001f0be03900000000070c000002077be1800000000000000000000f79ee8000000014780000083138081000000001b40000013b3dc138000000003800000024d7b671400000000000000000000000000000000000000000f69379ce00000000390000001ecbd83a40000000071e0000024b7aeae400000000e3800000344f595580000000000000000001eabbe0000000038d0000000025e7a8000000000620000015f7a68cc00000106000003f54fe845c50982ee000000000000000000000000000000000000000000000000016b36a000bca0d52261c2c015000d88003436e6848001af180cd40000022a0000000009614c000005e80000023f5a2000000000000000008b12c0edd3800000000000003202e45a00043600000000000000000000000000000000000000000000000000000000000022100000000000,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eb000001a68000000000000000000000423000000000000000000000000000000000000000000000000000000000000000000000000b819c30400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057c80400000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4227907584 : List ℕ := PEqualNP.Library.LRAT.unpack 11 c_Kw_m5s4_4227907584

def c_Sw_m5s4_4227907584 : List ℕ := [0x162304762105ba26000cc72e7000bc48dc8da79e4172b920b1b81b61050b405e00425933b1b200d1b133a0006c01ba1b81b61b425b3391b000d1b53381b33376d93366d733500052b5291ba1b81b600925901910725e10502c7e401e7d90ad6371a662a017109016a26000cc72e70002bb10a25801326508725f0272630cf78203179e01477f08f0ae05926909a0b533425d3332611fa0b105a26b0120b3058c7113100092d79b5f15ed5d55d04172662573326ee3311b400d1b31371b10f26f21360005455415291ba1b81b60031f133059a0547f407310401910725d7be25c5641f905a00805904f7490e772d0ac7121a510b07220600321300105d0067d811320f15320d10c20b0cd2091a38f70e664602b62a0176111a4109016a26000cc72e7000c1a57f3b72bf21005e1f025b8be1ee05d0065622e8000c1a7103b505e1ef32f05a0080591120008be71056305e05c1ee32e3bc0093bb32d3b732c3b525b3bf25a0008bf50c3c03b81ed1f14631ed4651ee4611eb4671ef46925946b25846d1f82c0257c711314711f0cc72e700046e1eb1f14631ed4651ee4611eb4671ef46925946b25846d1f82c025746f2569861ecc7113162a0174711f0a26000cc72e70005d41051ec32b0b00590af0310b3058c711310009307825d50b42f332a26401325d32925f32826332726125526725426b012c7113100041441241040e40c40a2680b52f209a0b5111c7113100041726905f2f107140d15940b13540f1584111104150f1413134268326419070c71131000c1a46c4162be2f001a3671f73651f63631f53611f48681f300400435f2ed0091f205e0ab3be0093b524d00310f50c3256bb2ee36900e1bb0020070073b71323bb133bc50993bd0e521024e3c100521300120f25320d157000c1a7113b824d32436401a36715600089a36836236035e2ef3231b800d1b73221b53211b33201b131f0006bb1ba2ee31e1b600d1b531d1b331c1b131b1b91551bb002000bc435f0082ed31a36601a36531936331836131735f3160008a63682ec31572207f20600320b06520904e72910e72525205800821300105d00621113320f25120d0868d60e48d22508d0154000c1a57a5765743bb05e05a2eb31420600320931371b31271d3118c831005800820b0ce05f0a771124e21300105d00621110d20f17e20d17d8ca24f000c1a56e56c5623b905a2ea30f20a00320930e20724e00071121221020e20c24e30d71630c8c430b05800820600321300105d00621113220f15320d10c20b0cd2091a3000c1a5683b705e05a2e930a05f0a771124e20600320f30920d30820b30720930621300121124d000c1a5623b52e83053be0093bd1523bb1a23b917c3b717b3b517a0008fc54b3c024b0112bb0532b904d2b704c2b50462b30457bc03010a0191071519983041051ec9873034681f146b30246d3012bd0182bf0f0bc400fc1a1312c124b46f3004612e84632e94652ea4672eb63d06f62a01760f0204711f02c3010109016a26000cc72e7000c711310112b907e2b500c2b700b2b300a7ed08e7f603f7f00357d802c10401910b0307bd2eb2bb2ff99a2fe10724c97a2fd2bd0182bf0f0bc400fc1a1312c11ef64803e64202163f06e62a01761f0cc60f0202c3010109016a26000cc72e7000c714672eb0112bd0182bf0f0bc400fc1a1312c124b2b904d2b704c2b50462b30452c3010cc72e7000c717bd2ba2eb0112bb0532b904d2b704c2b50462b30457bc03010a0191050bc99f2fc10724a9722fb2bd0182bf0f0bc400fc1a1312c11ee64202161715060f0202c3010109016a26000cc72e7000c714652ea0112bb0532b904d2b704c2b50462b30457bc03010a01910514f9a32fa2bd0182bf0f0bc400f1071a1c1a1312c11ed97024964602b61510b60f0202c3010109016a26000cc72e7000c714632e90112bb0532b904d2b704c2b50462b30457bc03010a0191051ec9872f91071a19702f82bd0182bf0f0bc400fc1a1312c11eb62a01761510b60f0202c3010109016a26000cc72e7000c714612e82f7a232f6a252f55622f45ea2f3a271a06402f2a212f105c2f00b22ef1082ee52014e00619fbc400fc1a131c702eda292eca1f2eba1d2eaa1b2e9a192e8a172e7000cc72e7,
0x104c2b50462b30452bd2617bc03010a01910727199a09296b1845e803a5b91b179605d76713c26201326913494418541207140f26526126726526a9a235910526440d2f540b2f425f02725d03994c05779e01446e1eb41907026b012c7113163f06e60f0202c3010109016a26000cc72e70005f14164144102660b40af2650714131b240f27040d1a740b180419070c7113100094d4164144102650b426a0fd56211746c0d52be0112c11612bb0532b904d2b704c2b50462b30452bd2617bc03010a0191071519980d65e60b394220796b1844120715b91b140f2047940a976713b46e1eb419070c7113163d06f60f0202c3010109016a26000cc72e70009a341641441040c40a2611040b40af2670fd56211746c0d52be0112c11612bb0532b904d2b704c2b50462b30452bd2617bc03010a0191072069820605d008f77e0c096b1842600135b91b026320326911026518392c1829152051051ec46e1eb26b012c7113162704060f0202c3010109016a26000cc72e70005d441126625e25c0b40af26635826201325f02725d03926120426915826b012c7113100079f40f2662640b42650132632032691104100712610b240f1af25f02779c0bf94a1ae79e01426508725d0fc41313d5ee0af5f015a78203193005640d1ad40b1ac9a00ae9a214f5d41ec46e1eb41907026b012c7113164602b644074a26000cc72e700094d4164142661050b40af2640132691602650fb26313c26113b25f11625d0f626715f26b012c7113100076756250c26335736201a3671ab89726b87535653b0fa7eb26a36513887d2605193556c63545210be7d126f7c926e1060191050737f50413610f536900e54513635f2ed10b261bc50186f31376e826d6ce07564602b63d06f62304761b13a109016a26000cc72e70002bd1b30080032603533622ef89b26c6ec3523611aa89726b53b0fa53f0d47eb26a7ef26910601910502c7d907636900e52915b10b261bc50186e82686d709d6411a063d06f62a017109016a26000cc72e70006c135e2bd1b10032622671b800d1b72661b52651b32641b12020006f81ba20200d1b92671b72661b52651b32641b12026f909100400400310f50c2630092626bb2ee1bb00200700754b201bc50187fb0f87bc03064c01c60f020a26000cc72e70002bd10b2610910040046f820200310f1b000d6bb2ee1b30f91b71151b91a91b50e91bb00200700754b20150c263009262bc50182bc0112bf1a805e1ef3b40093bd3513bb3503b734f3bf34e3b934d71124e20600320f34c21134b20934a20d1813c1005213001c1b2f72bb0532b904d2b704c2b50462b30452c11397fb0f87bc03010a0191050f310715e9890f496a0f75d70d35b80900b426120b2f67840d27670f625c01325f1fe2630bd26117f79f2f426913526715d26518046e1eb26b012c7113164c01c62c0e860f0202c3010109016a26000cc72e700041641040e40c40b1fe0112bd0182bf0f0bc400f2c3010cc72e7000c1b2c02ba2b82b62b42b22f70112bb0532b904d2b704c2b50462b30452c11397bc03010a0191050f310715e2bd0189890f496a0f72bf0f0bc400f5d70d35b8090c1a2000b42617840d27670f625c0132630bd26117f79f2f426913526715d26518025f1fe46e1eb26b012c7113162c0e860f0202c3010109016a26000cc72e700041640b20b2f634926201326134825f02725d0392691592671ff2651a726b012c7113100079f40d2f534726201326134625d03926913526715d26518025f1fe26b012c7113100079f40b2f413836401a87d2603610f56ce0751b200d1b51fd6f03453631fc3670a81b109d89c25f88415c6d615b00200435f2ed00925954234452a34379c34278434194b34093333f59933e58133d74733c52808954005c7822f379a11493106894905557f02a59703405800852108805b08126601357b02925d0b125f0b092d05a77906177b0670b00590af0145cd0665cb09c5d10605ec0d15ee0af5f015a5d60f405d00697f08036900e1bb0020070072651fb2630bd26117f74503372806597d09b98305f99e0bc9a00ae9a214f5d41ec9880f326909ac1b0d07d40367d00327ce04846e1eb26b0120b3058c7113164602b64407464202162c0e8627040,
0x10b5bc501b26601325d21279d2115ef27b7a52105f727f9a127a2651fb9a913e46c0d55a11b85991b658220f56211721300105d0062630d72610c225f0b405f1a87fb0f87f31637dc1ba7bc03046e1eb26b012c7113164c01c64407462f16860f020a26000cc72e7000c1a79e7822bf26810b0b10d51ef3b400971124d3bf0ab3b71323bb1333b910d21000320f16720d13f20b16620916520716474f06905a0083c100521300105d00605920e3bd1b9000c1a8de5a058352d05e20320998620857f11346c0d52be0112c12822b50462b30452bd2617d90727bc03046e1eb62a01760f0202c3010a26000cc72e70005d52ba2b82b610b1fe3642682f240d2f540b2f479e1b40005f059a41441241040e0b51b420c0b00590b51392c00112bf2812bb0532b904d2b704c2b50462b304559a0622bd2617f51897bc0300b3058c7113164602b60f0202c3010a26000cc72e700094d5f041710b0ae1ad27d5ca27c77807826201326125597c20d5741b546c0d52be01125f02725d0392c113979e1b40b40590b120c94c27240f28091d3632bb0532b904d2b704c2b50462b30452bd2617ce1b37bc03026911026718826518346e1eb26b0120b3058c7113162105b60f0202c3010a26000cc72e70005f041110b0ae1ac13e5a11b846c0d52be0112c11b79a827f5f627e0b00590b51b479f2f595218740c1ad94d1842bb0532b904d2b704c2b50462b30452bd2617fb0f87bc03046e1eb0b3058c7113164c01c60f0202c3010a26000cc72e70005f041641441010b0ae1843627830872640132610b279c36126725426307877927d5d52085ca27c5ef27b98720997c20d9a127a5991b65741b546c0d557f1132be01125f02725d0392692792c113979e1b42bb0532b904d2b704c2b50462b30450b40592bd2617d90727f31637ce1b37bc0300b120c46e1eb26b0120b3058c7113164407462a01762105b60f0202c3010a26000cc72e700094d5f041641441010b0ae18407140d15940b13540f1584131342680132650fb26313c25f11625d0f67661b15b816110a0191071ac26117f41120510514f9a315a5f120346e1eb41907026b012c7113164602b109016a26000cc72e70004164142660b40af17f0fd56211746c0d52be0112c116196b1842bb0532b904d2b704c2b50462b30452bd2617bc03046e1eb60f0202c3010a26000cc72e70009a25b810b1611ad94d18640d2f579e17f0005f04164144102610af17f3609430b37940c125c01325f0b02630bd77b04279f2f52691592651a792816240c1ad94d1ac4112055e70d65cd0665f120399915197f20b46e1eb26b012c7113163d06f623047a26000cc72e70004164142662601070b40af1ac1fe40a07141327840f277419070c7113100094c41641441040c1ad07140f15841313426801325f24925d20740d1ad40b1ac2651fb2630bd79f1864112055f120341907026b012c7113100094d4164142662601070b40af1ac20741207140f2769430b35e70d699915140d1ad40b1ac7940c146e1eb419070c7113163d06fa26000cc72e700094d41641441025d1070af20707141320740f2769430b35e70d640d1ad40b1ac99915179409e46e1eb419070c7113163d06fa26000cc72e700094d41641441025f1070af24901325f0b025d0b177b0427790775cd0665cb09c97f20b97d27510601910b26446324946135f97135e96d35d92635c5bf27491b35b5bb27391735a5b91b09152052630bd26117f10514f79f1869a315a26911026518394c27292820a46e1eb26b012c7113164602b62304762105b109016a26000cc72e70005f04112660b40af2050fd56211746c0d52be0112c11612bb0532b904d2b704c2b50462b304596b1842bd2617bc03046e1eb60f0202c3010a26000cc72e70009a25b846246010b26420946c0d557f1132be0112c11612bb0532b904d2b704c2b50462b30452bd2617d90727bc03010a0191072069820605d008f77e0c02600132632039862085d42661052645b91b026911026518392c18291520541026525f02725d03994c05779e01446e1eb26b012c7113162a01762704060f0202c3010109016a26000cc72e70005f14164142660b40af2030fd56211746c0d52be0112c11612bb0532b904d2b7,
0x103050c15fbc501b10a0191071a12660131050c497021956221858229e26909a9a90d82650fb26313c26113b25f11625d0f65be29d4162f021300146e1eb26b012c7113164c01c63d06f62704062304761510b60f0202c3010109016a26000cc72e7000c1a93592591d91b91791578777977176d7675f646c2be0b40af13f38071821720a13f05e00805911271124e20f16420d16321300105d006000c1a58357356b56956556321005a13f37f05e00805911271125373029c00058356320f05c05a16428d05e0863ba20772028c05d006000c1a58357320d05a16337e71737d2080032071a571337c05e00805911271124e00056956556321221020e20c20a05c05a13f16720e00320d13f20b16620916520716400074e2122101171b65981ac5a11b858220f05f1a87f316356211757229bc1b0f057f1137d90727fb0f87dc1ba7cc1bf7bc03064c01c64407462f16862a01761f0cc60f020a26000cc72e70002bf10b0f01ac57f1135a11b85991b658220f05f1a856211757229b2be0112c1184c1b00fbc50934140d52bb0532b904d2b704c2b50462b30457d90722bd2617fb0f87f31637dc1ba7cc1bf7bc03064c01c64407462f16862a01761f0cc60f0202c3010a26000cc72e70005f010b0ae0d51ee8bf1ed71124d3b92138de1ad50d1ac3c100505d006000c1a5a059858357e57356305e1ac1ef3b400971124d3bf0ab3b71323bb1333b910d21000320f16720d13f20b16620916520716474f06905a00805920e3c100521300105d0063bd1b9000c1a8de5a059858305e1ad00320f16720d13f20b16620916520716474f06905a00805920e8df1bc21300105d006211205000c1a5a059858357e57350d05e1ac21225c0132650c37a52102610c225f0b478328f79d2112630bd79f2905d52825ef2915f71b75f11c326718c0b00597d90727fb0f87f51897f31632690f10b513926b0120b3058c7113164c01c64602b64407462a017a26000cc72e70004152c110b0ae18428b3b90ff05e0088d72160591c23be1c172311b20a20357229a92437b77737a57437951d3789263776ca37657629992829877b2977792965251c052118b51f2156d20b66ce11a6cc0fe1b600d1b51fd05b1fb6f02871b31376f228657f3755993745432835452841b91691b109d6d61bb52928593137394b3725a129595327e21120550c09f0080040031180050918a62ec6bb2ee6f820236900e1bb00200700754b0b5bc501b2660132650c325d2127a521079d2115f71b75cc2945ca2935c82925ef2912c00112bf0d52630d72610c225f0b479f29078328f0b005926909a0b51b459b37141327840f27794d1ad21300105d006c1b0d04161845d51fe4111ac2bb0532b904d2b704c2b50462b30452bd2617fb0f87f31637d028e7ce1b37cc1bf7bc03026b0120b3058c7113164c01c64407462304762105b61f0cc60f0202c3010a26000cc72e70005f041410b0ae0d521471124d3b910d000c1a50d2112050093bf1be3bd1528d21bd8fd0aa3b51ef3bb08605800805f28d3b917d3b710c74e13f72028c71115720c00320920520f20820720352118b00800400311800509105b1fb8a62ec6f82023c100521300105d00636900e1bb0020070076ce11a000c1abc45a059857e57757354a21020a1b72032053b717b8fd1193be18a000bc457354a2102091b705c05a2052033b517a8fd1193be115000bc457354a2102071b705c05a2031bc72137005800805f28b20a00320d2073bb36f2092053b736e2072033b536d20f20805b1fb21121471124d21300105d0063b9213000c1a8df5a059858357e57350d1bc36c05e0080591bc72136b72d05000057e57320f05c05a20836a73136905800805f28a0005833ba20d05c05a2073687201bc05800805f2890005733b620905c05a2053677201bc05800805f2880005733b420705c05a20300320f16720d13f20b16620916520716474f0690005a059821221005b1fb00320f16720d13f20b16620916520716474f06905a00821121405911271124d3b92138de20352c3666db3651b600d1b51fd1b31371b91691b109d6f02876f228650c09f6d61bb0080040031180050918a62ec6bb2ee6f820236900e1bb00200700752928554528454328354b,
0x10052130013bf0642110997250518d30c571d1c9000c1abc557f57656e3b605e05b1643a040e07140d39f419070c7113100092041641441241040a16300320f11c20b0da20707f20d0b720904e73f09672308d72505105a16156918e7c32aa9702195be2a976c39e5910d97eb1039980d65e60b879409e25e0132612a877a29892929905f01d59a0545a008b5960265770282be0112c10492b903274e1172b500c2b700b10b0722bb0ad2b300a7d10802130015750382650ea26305d2bd01826701b2110997f40737f603f7fa0797f00357d802c97e06646e1eb26b012c7113164c01c64803e64602b64202163d06f62a01762304761510b2c3010a26000cc72e7000c1abc59349267965cd57f41726825c1050b11610863ba00920c0033b90843bd03d20f0503b51022090a120b0332071418f203c8da02a72c04f8f604374808c7440340580083c100521300105d0063bf0642110993b72e9000c1abc559b59757f56805e05a1610093b90843bd03d3b51028f203c8da02a8f60433bb2eb05800805b13958339d57503857703741607140f2043b71f005f01d57d1c859a0545a008b59602657e02457b02d7d71c72be0119841c62b90365d21017d505f78021d9820602c10492600132650ea5d013f74e11740b16d25d0b13c100521300105d0062b500c2b700b10b0722bb0ad2b300a26308325f0b041120a40d16241316b7970952bd01841509326701b3bf06421109992706a779061c1b0f87f40737f603f7fa0797f00357d802c77b0679290a046e1eb41907026b012c7113164c01c64803e64602b64202162a01762916c6270402c3010a26000cc72e7000bc59345e85cc5ca5c82681061050b40b113929c73139c20e00320b21c20721b20d0b720904e72b18d72505100058257c57a57621221005b13917f0ae0590b514f41316b9351390b113f5e90925d10605cd0665cb09c5c91c599b08e98305f97f08097d09b97b1c47ec07e7d40367d00327ce0487cc0152b82f72b500c2b700b5d60f42b300a7f603f5d41ec7f00359880f37d802c1040192c10492bb25810b0f82692a341509326701b5f00d54170d0bc400f46e1eb0b3058c7113164803e64202163f06e62c0e862a01762704062304762105b61f0cc109016a26000cc72e7000c1b1060f80112c11c32bb0532b904d2b704c2b50462b30457f51892bd2612bf0f07bc03010a0191050c410715e9a90d896a0f75f70825b80907a40c37670fb26401325d0d22610c225f0b42630bd7850d378303b79f16a46e1eb26b012c7113164c01c64602b60f0202c3010109016a26000cc72e70005f15d75d54122682660b514f0132650ea2610c025f0b026307825d0b179709577f09477b06777906126b012c711310005e85d05cc5ca5c82682660b113f01325d0d22630d72610c225f0b42650c37850d378303b7a50820b40590b108a0af05626913494418593113d5f60d85d60f44120719a80c45d41ec9880f34112a740f2a640d2a540b2a446e1eb41907026b0120b3058c7113164c01c62c0e8a26000cc72e70009355e84164142661051392f72c11c32bb0532b904d2b704c2b50462b30457f51897bc03064602b60f020a26000cc72e7000c1b5f110b0f801326701b2692a3bc400fc1a13f93439b91627377839a92439977039876c39778639691c3952650fb26113b25f11625d0f67661b191a2749141b05f71b70b51392632a279421a5e62a05d839446d1f85ba3935ca2935c82925c23925c03915be3907fb0f80ae0d57ea29f7dc1ba7ce1b37cc1bf7c638f7c438e7c238d7be38c5b81612c00112bb0532b904d2b704c2b50462b30452bd2612bf0f07bc03010a01910514f9a315a46e1eb26b012c7113164c01c64602b63d06f62f16862105b61f0cc61914061715061510b6111a460f0202c3010109016a26000cc72e70005f01060d538b6e82a11b800d1b50636d31c052438a1b30756cf18b5202971b70fe1b11006cd21500800400509154b0b57a538977e38877a3879522955d03865cc2947d43857d028e51e29653a3845a006905a13f57229a56a38356838256438179421a5e62a000310f2c001174e1176bb2ee6f82022bb0532b904d2b704c2b50462b30452112051bb0020070072bd2617ea29f7bc,
0x12b90467f40737f603f7fa0795d41ec7f00357d802c1040192c10492bb25874e11710b0453c10052130012bd01841509326701b3bf064211099c1b0f85f00d546e1eb41907026b012c7113164c01c64803e64602b64202163f06e63d06f6371a662f16862a0176270406230472c3010109016a26000cc72e7000bc52681060b40b104c13f5e90925d10605cd0665cb09c5c91c599b08e98305f97f08097d09b97b1c47ec07e7d40367d00327ce0487cc01546e1eb63f06e62704062304762105b61f0cca26000cc72e70002b92682661050b10461c32c00112bb0532b904d2b704c2b50462b30457f51892bf0f07bc03064602b60f0202c3010a26000cc72e70005f12bc10b0450132650db25f09e25d0b17950b87790615e70d65cb09c99910397d09b7ea0d97ce02e59009657408d73e12172207f2060032091654111822630cf2610c092d05a77f0945d106098305f7d402d57a0de20b0ce8d60ff3b80093b51ef71124e20f12020d0dd3bd07d3bb0eb7410a38ef0a23b71f005a16105f01d59307c5a008b59602657e02459a0542be0112b907e7ed08e99a0925e813941316b2c104974e1173c10052130012b500c2b700b10b0722bb0ad2b300a2bd01841509326701b3bf064211099c1b0f87f40737f603f7fa0797f00357d802c46e1eb26b012c7113164c01c64803e64602b64202163f06e63d06f62a01762704062105b2c3010a26000cc72e7000bc59342681061050b40b113900320f11c20721b73f09672b18d5910d957d1c87eb1037d71c79980d69841c65e60b85d210120d16f7940a978021d26001325f0b077b0675cd06697f0807d002857616420b1ca71d1c956f07a7c91cd9761cc5c41422091659201633b71f005a16141703805f01d5741b55a008b59602657e02459a0542be0112b90157cd1c497a1c55c813940b16d25d0b192706a7790615cb09c97d09b7ce1672c104974e1172b500c2b700b10b0722bb0ad2b300a2130014111cb2650ea26305d41316b7f40737f603f7fa0797f00357d802cc1b0f82bd01841509326701b21109994508a79709546e1eb26b012c7113164c01c64803e64602b64202163d06f62a01762916c62304762105b61f0cc61b13a2c3010a26000cc72e7000bc59345e82681061050b40b113916341716e40b2ac92114291f1435c51cc5c31d29771cd9751d17c807a7c607b56e1c956c1d071c1ca71a1cf20a00320f1663bb1543b51ce20d0dc20707f8d111f72308d2091653b71f005a16105f01d57502e5a008b59602657e02459a0542be0112c104974e1172b500c2b700b10b0722bb0ad2b300a21300141316b7f40737f603f7fa0797f00357d802cc1b0f82bd0184150933bf0642110992b904846e1eb64c01c64803e64602b64202162a01761b13a6191402c3010a26000cc72e7000bc59347ce4101061050b11670093c10053b917e3bd21e000c1a3be3ba3b63b420f05e16607140b15d40f21f2660132692ab26308340d16241711e2650db2610a925f09e25d0c177b0679290a094318f7950b85cd0665e70d697f0809991037d00287ea0d957605159009673e11d72404e46e1eb41907026b012c7113163d06f623047a26000cc72e70004144124102bf2091050b105b1650863ba00920c0033b90843bd03d20f0503b70e63b51022090a120b0332071418f203c8da02a72c04f8f604374808c7440340580083c100521300105d0063bf064211099000c1abc559b59757f05e05a1610863ba00920c0033b90843bd03d20f0503b51022090a120b0332071418f203c8da02a72c04f8f604374808c74403405800805b16456f07a7c91cd9761cc5c41429201634171613b71f005f01d59a0545a008b59602657e0245770282be0112b90327d108097e0665cc1392c10494111cb2b500c2b700b10b0722bb0ad2b300a74e1173c100521300105d00640b16d25d0b141316b94508a7970957f40737f603f7fa0797f00357d802c2bd0184150933bf064211099c1b0f892706a77906146e1eb64c01c64803e64602b64202162a01762304761b13a2c3010a26000cc72e7000bc59345e85ca5c82681061050b40b11393a272d0ac20600320f21e8db03d3bc0093b51ef71124d3b924f3bb2508cb3a120d0b720904e20b1ca3c1,
0x103e64602b64202162a0176270402c3010a26000cc72e700079b5d55925765744172be26610610505b1640ce20a0033b80093c100521300120904e3b71042112253bf106000c1a8d27245213bc3ba3b420e20c20605e1641f11b719436401a3631fc89c25f3611243670a81b916936900e1bb00235f2ed8a022488415c6d615b000bc454554152900800316110536201a36900e35f2ed1b400d1b92b336706b3651383611451b3075bc519f0091931b70fe1b12236eb22289905e87d1236cf09800714e6cd0ec6d522100053c52652051e1ba0051390ab3be0092100033b710420904e20f1203bd07d3b51ce20707f3bb0e43b90ff05f19220d14420b0658d30c57250517410a38ef0a28d111f72308d3c10052130018d70de729081000c1a59257a57657405b0f00ab3be0092100033b710420904e8d30c572505157705320707f72308d5751613b51ef71124d3b90ff20b0658d70de72908157b13905f12220f12020d0dd3bd07d3bb0eb7410a38ef0a259302f94503a79605d77a0837780782620132610b279a05279c0bf5ec0d15ee0af5e904d99e0bc9a00ae10401910b0f026909a0b516a25f02725d0393c100521300179e0145f00d5c1b0f846e1eb26b012c71131644074642021109016a26000cc72e70004172bf2662641060af05b05309c97d09b5ca0777ce02e92603846e1eb62105ba26000cc72e70007795754172bf1050af16106697f0805cc0427d002892803746e1eb623047a26000cc72e700077b5774172bf1050af0533a79443a659307c7ed08e99a09246e1eb63f06ea26000cc72e70005e94172bf1050af04d09299b08e5e803a7ec07c94402f5920a28ee07d3bc0093b51ef71124d3bb0e43b90ff8d70de05a16179605d2620132610b226508725f02725d03926909a57b13979a05279c0bf78203179e01441617f0ae04c0b504d3b71f005f01d5a008b59602657e02459a0542be0112b90535ec0d15ee0af2b500c2b700b2b300a99e0bc9a00ae7f40737f603f7fa0795d41ec7f00357d802c74e1171040192c10492bb2583c100521300110b045c1b0f85f00d52bd01841509326701b3bf06421109946e1eb26b012c7113164c01c64803e64602b64407464202163f06e62a0172c3010109016a26000cc72e7000bc510604c2575d10605ec0d198305f99e0bc5d41ec7d402d92c02946e1eb642021627040a26000cc72e700079b5f157b4172bf2661051390093bd07d3b71043b51ef8ef0a28d30c571124d59302f5770373bb0e43b90ff94503a9290428d70de79605d77a08305a16157b02926201305f01d59605592d2572610b25a00b994804a79a05279c0bf95209726508757e0685e90925d10605cd0665ec0d15ee0af5f60d878203193005699b08e98305f97f08099e0bc9a00ae9a80c45d41ec74e11725f02725d03959a06226909a1040193c100521300179e01494c05741617f10b045c1b0f85f00d50ae04c0b504d2bd01841509326701b3bf0642110997ec07e7d40367d003246e1eb26b012c7113164c01c64407464202163f06e627040623047109016a26000cc72e7000bc52b91060530093bd1523bb1a23b917c3b717b3b517a8fd0aa05800805b06905f1115a11d32680132650c325d0d27a50822610c225f0b47850d35f60d878303b5d60f49a80c45d41ec9880f374e1172630bd1040193c100521300105d00679f16a10b045c1b0f85f00d52bd01826701b3bf06421109946e1eb26b012c7113164c01c62c0e8109016a26000cc72e7000bc51060b504d07141709a40d15940b13540f15841111041313426804c4150930b00594190700b3058c71131000bc51060b40ae04c00320712120904e73f0967250515910d95770287eb1037d10809980d697e0665e60b85cc06779409e77a0b025e0132630cf2610c077f0945d106098305f7d402d57a0de8d60ff3b80093b51ef71124e20f12020d0dd3bb0eb20b1917410a38ef0a27392b259307c58b1907ed08e7e52b199a0929922b025d0fc5e808a5e02207822f32651b294418593c2af93113d41207141729e3bd1b98df2ae5832ad7dd3a598a3a45d83a34112a740f2a640d2a540b2a493413905a1613b71f005f01d5a008b59602657e02459a0542be0112b500c2b700b2b300a,
0x109a2bf05325f0276f820279a05279c0bf2c10499260380b503b26508725d0fc79e01436900e1bb0020070075ec0d15ee0af2b500c2b700b10b0722bb0ad2b300a3c10052130015741647820315f00d5bc504c99e0bc9a00ae7f40737f603f7fa0797f00357d802cc1b0d036513836114546e1eb26b012c7113164c01c64803e64602b64407464202162a01762704062304762105b2c3010a26000cc72e700087c5d54172661b81061050af05b1890093b90ce3b51ef20a00371124e2070f92112253bd07d3bb0eb20f1208ef0a27410a359302f94503a5e909299b08e1b200d7ec1261b51d553c05e6ce22700400400901f00315c6f820254a0445280763c10052130011bb0020070073bf1063b710420d0b720904e7fa0797d802cc1b0d0bc501889806b8850a887d22646e1eb64c01c63f06e62a017a26000cc72e70008d27997977245214173672bd1b81b61b01061050af05e05b1891ef3b400971124d3b71323b910d2100e920616b3bf1963bd07d3bb0eb05f12220d0dd8ef0a27410a359302f94503a5e909299b08e1b400d7ec1261b109d53c05e6d612589806b8850a83661671b91841b30753611456cf09887d12300400400316100901f6f820254404154a04454006c5280761bb0023c10057f40737fa0797f00357d802cbc5018c1b0d000714e46e1eb64c01c64602b64202163f06e62a017a26000cc72e70007997975204173642bd1b61061050af05b16b01a36900e36710735f1553630ed000bc43643601b900818401a3671073651273610ba3630ed35f2ed1b816b00901f5210be54a0442bc0112b90327d108097e0665cc04292803757616479605d77a0832620132610b226909a2bf05325f0276f820279c0bf2c10490b503b26508725d0fc79e01436900e1bb0025ee0af2b500c2b700b10b0722bb0ad2b300a20d0dc20707f7820315f00d5bc504c9a00ae7f603f7fa0797f00357d802c72308d46e1eb26b012c7113164c01c64803e64407464202162a0176230472c3010a26000cc72e70005d55744172661061050af05b1640093b90ce3b70cd3b51ef20a00320914671124e2113aa3bf1963bd07d3bb0eb05f12220f1208ef0a27410a359302f94503a5e909299b08e1b400d7ec1261b109d53c05e6d612589806b8850a83661671b711a1b30753651386cf09887d12300400400316100901f6f82023c10052130011bb00254404154a04454006c5280767f40737fa0797f00357d802cc1b0f8bc504c00714e46e1eb64c01c64602b64202163f06e62a017a26000cc72e70007975204172bd20c2061b81061050af05b16b0f21b000d6f21951b30f58a112436001a1b50633630e06d30a48810df52506d7d505f9820605d008f92c02957a08172806520a00320f1663bf1062112255201671b92b33b51ce1b72b436706b3651d46eb22289905e00400400316135f2ed00901f53d12654404154a04454006c5280762bc0112b907e7ed08e99a0925e803a94402f59216479605d77e0cf2620132610b226909a2bf05325f0276f820279a05279c0bf2c10490b503b26508725d0fc3bb15420707f79e01421300136900e1bb0020070075ec0d15ee0af2b500c2b700b10b0722bb0ad2b300a3b710405f17020d0b720904e7820318d111f72308d5f00d5c1b0f8bc504c99e0bc9a00ae7f40737f603f7fa0797f00357d802c8d30c572505146e1eb26b012c7113164c01c64803e64602b64407464202163f06e62a0176270402c3010a26000cc72e70005d55765744172661061050af05b1643a96ef3a889d1fc1b000d1b510536201a1b307536114536900e1bb00235f2ed6cf09887d123000bc45415203663641b81b600800516709d1b000d6d61251b91078850a836601a3611451b307587d1236cf0985211643650c63630e01b70b61b50638810df6d30a400400400316135f2ed00901f52506d54404154a04454006c5280762bc0112b90367d505f9820605d025792c0296f82022c10493b51ce20707f57a0f036900e1bb0020070075ec0d12b500c2b700b10b0722bb0ad2b300a3bd07d3bb0eb05f12220f12020d0dd8d30c57250518d111f72308d5f00d5c1b0f8bc504c99e0bc7f40737f603f7fa0797f00357d802c8ef0a27410a346e1eb64c01c648,
0x12130014131d94111885f00d5bc504c6ee22a6d322f6cd1d746e1eb0b3058c7113164803e64202162a01762704062304762105b60f0202c3010109016a26000cc72e7000c1a4142bc2671b910605b15518c4140710b50ee4131d941118840b15d40f21f40d1ff26616400810736601a35f1553651273630ed3610ba36900ebc504c419070c711310004162bc1b910605b16400320f1663b52e820904e20b0653bf1483bb15420d0dc20707f56304b7250517290818d70de8d111f72308d3b71f07bd23257702857b02d57502e57e0247d505f7cf09b7d108096a0f72be01198206097c09c97e0665b81992b90465d005a5ca06a5cc0a00b00590b514f0af09741317592814792617492c1739142319531982690f141416405f01d5a006974e1172112052b500c5f60d82b700b5d60f42b300a50c09f54b01f52423051e1935201d87f603f9a80c45d41ec7f00359880f37d802c0081071040192c10492bb25836601a6bb2ee6f820210b04521300135f1553651273630ed3610ba36900e1bb0026d322f6cf22d6cd1d75f00d5c1b0f8bc504c46e1eb0b3058c7113164c01c64803e64202162c0e862a01762704062304762105b60f0202c3010109016a26000cc72e70004162bc2661b910605b1643be96f3bd5bc16a7c03bc5c122e9732b87c42b756a3bb5663ba8c63b98c23b85cd0665cb09c97f08097d09b7d00287ce02e2be1640af0ad5453b75143b65103b557411f8d03b46f23b36c33b26bf3b15760c58d21063be17221120546b2b650c09f54b01f51e1935201d89a80c400810710401936601a6bb2ee6f820210b04535f1553651273630ed3610ba36900e1bb0025f00d5c1b0f8bc504c6cf22d6cd1d746e1eb64c01c62304762105b6171506132b5109016a26000cc72e70004164142bc2661b910605b16401910715e1051ec96a0f75d503b5b80907820b476711625e0132653b02612a825d3af2692792630bd79f16a77a22c0b418410b04546e1eb26b012c7113160f020109016a26000cc72e70005f15cc5ca5c05bc5774164142660ae16a3ae2600132651b241207140f2802692ab41120a76f3ad91d3ac25d0b140b16d26308325f0b040d16277906192706a77b0679290a00b005941907026b0120b3058c711310005f15cc5ca5c05bc5774164142660b40ae18420d97d09b7ce0482b80112b500c2b700b2b300a7f603f7f00357d802c1040192c10492bb25810b04546c2f05f00d5c1b0f846e1eb64803e64202162a01762105b2c3010109016a26000cc72e70005754162be2bc10616417f0b516a26708541512879e01494c0570005f15444160af0ad0452bd2610005f110b04509c97d09b5ca0777ce0487780782b80112620132bd06c2610b254122b79c0bf2c10490081842bf05326909a5ee0af2b500c2b700b10b0722bb0ad2b300a3651273610ba6ee22a9260382650870b516a25f02725d0399a00ae7f603f7f00357d802c1b818957416478203179e0145f00d5bc504c46e1eb26b012c7113164803e64407464202162a01762105b2c3010a26000cc72e70005d54172661061050af05b07200d1b51971b30f536001a3633ab36722687c1893652291b70fe1b110087b2286cd0ec00400435f2ed00316100901f51f17154006c52807654404154a0442bc0112b90487cf09b97c09c5ca0777780782620132610b225f0276f820279c0bf2c104926909a2bf05379e01436900e1bb0020070075ee0af2b500c2b700b10b0722bb0ad2b300a9260380b503b26508725d0fc5f00d5bc504c9a00ae7f40737f603f7fa0797f00357d802c57416478203146e1eb26b012c7113164c01c64803e64602b64407464202162a01762105b2c3010a26000cc72e70005d54172661b81061050af05b1890032070f92110e53bc00920f1663b51ef71124d3bb0e43b90ff20b0658d70de72908157b02992d2575d106098305f7d406d5240df8800e036201a3671893bf1063b710405f17020d0b720904e8d30c57250515770379290421b200d5cd0661b51d597f0806ce2277d00be52016b1b70fe1b11006cd0ec00400400316135f2ed00901f54a04454404152807654006c51f1712bc0112b90487cf09b97c09c5ca0777981d679605d77a0837780782620132610b2269,
0x100157a08120f14a20d0dc1b71c11b92bb36900e1bb0021b122379e0145f00d5c1b0f872806572311b2690f1bc50936d522146e1eb26b012c7113164407463f06e627040109016a26000cc72e700079977b5264153be2bf21020b1060af05b0051ad0455f00d510a01910715e1050c496a0f79a90d85b80905f70820b40590af0317a40c37830877670fb46e1eb0b3058c7113164c01c60f020109016a26000cc72e70005d55c02650b01ac0bf0ae0595ee0af0b503b9a00ae5d41ec79d0b27820c246e1eb0b3058c71131644074a26000cc72e70002611050b01a80112bd06d2bf07b7d505f7c71d19820609741d25d005a5c21432b90460b00590b514f5243c84133c72b500c0af0722b700b5d60f42b300a7f603f5d41ec7f00359880f37d802c92c02991e16e1040192c10492bb25857a08156c1d010b04572806571a1cf5f00d52690f146e1eb0b3058c7113164803e64202162c0e862a0176270406191402c3010109016a26000cc72e700041741526620b10605b14f3c67220ef05e0ab000c1a57451e3bf21119f00d1b90ed1b510536201a36706b35f2ed1b307536114589905e3652291b70fe1b110000901f6cf09887d12336900e53d12687b2286cd0ec54a0915210bebc50186f820251f1710007ec7d67d07ce2bd1ba0051893c51b000d1bb002bc519f1b922a1b73c41b33c31b51d56ce1d800714e6ef22b00054152000914e3c20020040051673673c13653c06eb3bf1b000d1b91a91b71151b50e91b30f920600320f15320d10c20b0cd2091a31bb0023b60093b51efbc519f3c10052130013bd07d3bb0eb71124d00714e000c1a8ee54153d5203be3b821005e0081841da21011774f01d05e00805b0a20591bd21300105d0068ee1968d31be000c1a5a159759258157f57754b54153d5203bf16a04d2be0112b907e2b500c2b700b2b300a7ed08e7f603f7f00357d802c1040192c10492bb25810b0455f00d599a09246e1eb64803e64202163f06e62a0172c3010109016a26000cc72e70005e94172bc1060af04d0032110e520f1663bc0093bf1065201671b72b46eb2223b51ef71124d3b90ff36706b3651d489905e53d0a579703a94402f20904e3b71045920f03c10052130013bb0e420b06505f0ef20d0dc20707f7250518d30c5c1b0d08d70de72908172308dbc501b0005e857a5765745414172671b80af05b0080050ff0f057b02957503859302f57703792d05ac1b0d092706a94508a9290a00005e85d05cc5ca4170b105b1540f059302f57b02957703794508a92d05a9290a05e90925d10605cd06699b08e98305f97f0807ec07e7d40367d00322b80112bf1b557503892706a5cb09c97d09b7ce11f0b00590af1762b500c5f60d82b700b2b300a7a51497f603f9a80c47f00357d802c54b01f1040192c10492bb2586f820210b0451bb0025f00d5c1b0f8bc504c0b50ee46e1eb0b3058c7113164c01c64803e64202163f06e62a01762704062304762105b2c3010109016a26000cc72e70004174142bc26710605b00911f1d29751d15c21437c607b91e16e56c1d071a1cf20a00320f1663bf2ba8bf2b93bb1543b52e856304b7bd2328d111f3b71f021120596a0f705f0ef20d0dc20707f2091655b823472308d0b005957502e57e0240af1762be0112b500c5f60d82b700b2b300a7662337a51497f603f9a80c47f00357d802c50c09f54b01f1040192c10492bb2586bb2ee6f820210b0452130011bb0025f00d5c1b0f80b50ee4131d9411188bc501b2b904846e1eb0b3058c7113164c01c64803e64202162a01761914060f0202c3010109016a26000cc72e70007ce4174142bc26710605b00911f00320f16620b0653bf2ba3bb15420d0dc20707f7290813b52e88bf2b98d111f72308d3b71f057b02d56304b20916557502e57e0242be0112b90327d505f7cf09b7d10807bd23298206097c09c97e06696a0f705f01d5d00945ca0615cc0675b82345a00690b005974e1170af05277a08821120576623379b05c77e1087780bb5201d850c09f54122b52423051e1930b50ee00810736601a35f1556cf22d5ec0d12b500c2b700b2b300a99e0bc7f603f7f00357d802c1040192c10492bb2586bb2ee10b0453651273630ed3610ba36900e1bb002,
0x11cd61b13aa26000cc72e70009777c91051c63d8619140a26000cc72e70009751071403d7619140a26000cc72e70007c71071c51d1619140a26000cc72e70009757c71051c324a617150a26000cc72e70009731071503d6617150a26000cc72e70007c51071a11a161510ba26000cc72e700097110710b3d561510ba26000cc72e70007c31071bf2aa61510ba26000cc72e70009717c31051bc3d46132b5a26000cc72e70007c11071ba25d6111a4a26000cc72e70007bf1071a43d36111a4a26000cc72e700096d7bf10503003060f020a26000cc72e70007bc10b02015e60f020a26000cc72e700096b10715e3d260f020a26000cc72e70007bd1071b80d846e1eb0009a95f60d815a46e1eb0009a35f015a0af46e1eb0009a15ee0af0d146e1eb00099f5ec0d13d146e1eb00099c5eb1b709246e1eb00099a5e90920d646e1eb0009985e70d63d046e1eb0009995e61b62b046e1eb0009925e11b50f446e1eb0009895d60f425646e1eb0009875d41b41c646e1eb0009845d31b306046e1eb0009825d10603cf46e1eb0009835d01b13ce46e1eb0009805cf1b006646e1eb00097e5cd06609c46e1eb00097c5cb09c1c546e1eb00097a5c91ad1cc46e1eb0009765c50f71d246e1eb0009745c307122e46e1eb0009725c107021946e1eb0009705bf0593cd46e1eb00096c5bb0190f746e1eb00096a5b9013071419070c7113100041641441241040e40c40a0110112c3010cc72e70002c02be2bc2ba2b82b62b42b201001326b012c7113100026826626426226025e25c012019109016cc72e700010a1061040160590b3058c711310000b40b00ae0580132630cf2650db2610a977f0947950b85d10605e70d698305f9991037d402d7ea0d92be1ad25f2bd25d20041714f10401910b04559009657a0815f00d5c1b0f826718c2690f173e0da72806546e1eb26b012c7113163d06f627040109016a26000cc72e700041520b1060b40b105b14f01a3671ab3611aa3650c63630e08971db8810df00400400316135f2ed00901f54404154a04454006c52807652506d53b0fa2bc0112b500c2b700b2b300a7eb1037d505f2b90467f40737f603f7fa0797f00357d802c99823698219a1040192c10492bb2586f820246c2f059009657a08110b04536900e1bb00200700741714f73e0da7280655f00d5c1b0f82690f1bc509346e1ebc7113164c01c64803e64602b64202163d06f62a0176270402c3010109016a26000cc72e70004152be26620b1060b105b1ad01a3671ab3611aa3650c63630e08971db8810df00400400316135f2ed00901f54404154a04454006c52807652506d53b0fa2bc0112b90367eb1037d505f99823698219a46c2f02bf1642b500c2b700b2b300a7f40737f603f7fa0797f00357d802c1040192c10492bb2586f820210b04559009657a08136900e1bb0020070075f00d5c1b0f841714f73e0da728065bc509346e1eb64c01c64803e64602b64202163d06f62a0176270402c3010109016a26000cc72e700041526620b1060b005b16408097e0667d00285cc0425760c59281478d21065200986ce0751b200d1b12236d52213be1ad1b91645273cc2bd3cb92f3ca7803c91b70b61b50636d30a400400400316121123500901f52517354a1985281295400e192d08f5440ad95209793005694804a0ae0590b503b7981d67820d777e0cf77a0832620132651ac5c122e9732b87c42b75ec0d15f60d85d31c65d10602611a899e0bc9a80c45d41ec9851c798305f1040197d61c87d402d6f820210b04525f2bd25d20057c18d57a08156a2bc1bb0020070075f00d5c1b0f841714f72a21c7280657182172690f1bc509346e1eb26b0120b3058c7113164c01c64202162916c627040623047617150109016a26000cc72e70004152bf26620b1060b005b1640093bd07d3bb0eb8ef0a259307c7ed08e99a0925e803a94414b53c05e89806b36601a3610f51b200d1b50633650c63630e06d30a48810df52517392d08f79605d77e0cf2620132610b226718c79c0bf0b503b26508735f2ed5ee0af7820313b51ef3b90ce5d106000901f9a00ae5d41ec05f01d5a006998305f54a09110401974e1177d402d71124e6f820225f02725d03910b0453b70cd3c1005213,
0x15d55d05254172100af05e0591b50040031180050918a62ec6f820236900e1bb0020070070090ee54b0b5bc501b26601225d0d22691d32650c32630d725f0b47850d37a508278303b0005f75f15d75d55a15452600b51aa1da21011700074e54b21216301a3611aa36714c3650c63630e08971db8912378810df00400400316135f2ed00901f52506d54404154a04454006c52807653512a53b0fa2bc0102b90367d505f7e51fd7eb1039820609921b59980d65d005a5e02205e618f92c02993c3ef94211e4162f046d1c32b500c2b700b2b300a2bf1637f40737f603e7fa03f7f00357d802c1040162c10492bb2586f820210b04536900e1bb00200700759009658a2b257c18d57a08156e1c956c1d056a2bc5f00d5c1b0f8bc504c41514f73e0da73819172a21c72806571c1ca71a1cf71821700020b1060b40b105b14f0f21b000d6f21951b90ba1b30f58a112436001a36714c89123753512a7e51fd9923ee1b70b61b50633650c63630e06d30a48810df00400400316135f2ed00901f54404154a04454006c52807652506d2bc0102b90362b500c2b700b2b300a7d505f7f40737f603e7fa03f7f00357d802c1040162c10492bb2586f820210b04536900e1bb0020070075f00d5bc504c98219a00058b57d57b56f46d2be1061c32ac40a1634132af91f1435c30719751c39211425c50f79771c641702941118293d22092d05a5e11b55d10609931fd98305f7c607b7c807a7e41907d402d00058b57b56f56d56b4142bf1050b116304946e1ebcc72e70002c110a0493edcc72e700046b2bf13109ac711310004172690b409a0f1c711310004152690f1134c71131000413269134110c71131000411269110158c7113100040f269158159c7113100040d269159135c7113100040b26913518cc711310004152670b418c1d9c711310004132671d9188c7113100041126718821fc7113100040f2671b21ffc7113100040d2671a715dc7113100040b26715d1b2c711310004132650b4183183c71131000411265180270c7113100040f2650c41a7c7113100040d2650ae180c7113100040b26501c3ec64c01ca26000cc72e70009a87fa1070000c464c01ca26000cc72e70009a810507907964c01ca26000cc72e70007fa10503f03f64803ea26000cc72e70007f610503e3eb64602ba26000cc72e70009a27f410702b07364602ba26000cc72e70007f41050730ae644074a26000cc72e70009a01050743ea642021a26000cc72e700099e7f01070210bc642021a26000cc72e700099e1050bc035642021a26000cc72e70007f01050352696411a0a26000cc72e70007ef1071a03e96411a0a26000cc72e700099d7ef1051fe27163f06ea26000cc72e700099b10706e3e863f06ea26000cc72e70007ed10715108e63f06ea26000cc72e700099b7ed10508e15163d06fa26000cc72e700099910706f10363d06fa26000cc72e70009997eb10510325e6371a6a26000cc72e70007e51071a62b16371a6a26000cc72e70009937e51051fd3e76333e6a26000cc72e70007e11071fc3e56313e4a26000cc72e70007df1071683e362f168a26000cc72e70007dd1070f30f362c0e8a26000cc72e70009881050e83e262c0e8a26000cc72e70007da1051fb3e162a017a26000cc72e70009867d810701702c62a017a26000cc72e70007d810502c3e062916ca26000cc72e700098510716c3df62916ca26000cc72e70007d71071f81c762916ca26000cc72e70009857d71051c7206627040a26000cc72e70009831070403de627040a26000cc72e70007d51071f105f627040a26000cc72e70009837d510505f3dd6252bea26000cc72e70007d31071d83dc6252bea26000cc72e70009817d31051d220b623047a26000cc72e700097f10704726f623047a26000cc72e70007d11071d1080623047a26000cc72e700097f7d110508027562105ba26000cc72e700097d10705b3db62105ba26000cc72e70007cf1071ce09b62105ba26000cc72e700097d7cf10509b24c61f0cca26000cc72e700097b1070cc3da61f0cca26000cc72e70007cd1071cd1c461f0cca26000cc72e700097b7cd1051c43d961b13aa26000cc72e700097710713a26e61b13aa26000cc72e70007c91071cc,
0x106a94508a5d10605cd0665cb09c5c91ad5e909298304097f04797d05b97b0cc99b06e0007fb7d95453bf2bd1070b10590080031bb0559481144161c35ec0d10b509059703c99e02176715f79b05c8f31097f106c5b901350d10a54116196b15e7bd1b852807640d1a740f1b24131d940b15dbc501b0007fb7d95453bf2bd2671070b10590080031bb06259b04394c1788f70a679f0850005f15444173bf2670b10591b10689302f357f02a7830898db0cb5293f55d41b44161c340d1a740f1b24131d940b15d9860170007d83bf2bd2671070b405919a1615401095440a65280cb8f203c8f60438da02a59602659a05457e0247f40737f00357d802c000bc43bf2bf10505900800318b04510a0165f00d510715e96a0135b82341050799a90d85f73f47662337a514900095254a50d2670b118210877f09426604626909a0b00580b51824152319152185631121b70b61b50636d31c050c09f0080040031180050915e90925cd0665cb09c8a62ec6bb2ee6f82020af0974131754111df40f1de40d18740b1dd99b08e97f08097d09b36900e1bb0020070079530b97ec07e7d00327ce048bc50644162f02b80103be00971124d2b500c2bf08b2bd04446d13e5f60d82b700b2b300a54b24b3bd1523bb1a23b917c3b717b3b517a3c10052c10492bb2587f603e7fa03f9a80797f00357d802c8fd0aa000c1a74f5d05a052510a10505911218b6ce0751b200d1b91696d61bb5201be5292c31b11006cd2158d21bd8db2c151e2c68d02c55743f372c1dc20c00320b1e072423b5762c220f14a20923a2072397282bf57f2c07783f277a22c57a2c477e12b5d106098305f7d40362b80102b500c2bf08b2bd04478303b2b700b2b300a7f603e7fa03f5d41ec7f00357d802c1040162c10492bb25810b0455f00d510715e96a0135b809076716056311271124d5a11773b917c8fd11954b01f6f82022110ab2130011bb002c1b0d0bc506441601105f1112682f20005e85cc5ca41441241040e40c40a3bf1b61b40b50590091820751b200d6cf18b1b91691b109d5201be6d61bb8d21bd5292c35762c28db2c177a22c57f2c05cd0662682f297f0804152311b70b61b506378303b7d003250c09f6d31c04131754111df40f1de40d18740b1dd0b40582b80100080049530b90af1b59152182bd0440031180050914162f054b24b2bf08b8fd0aa5a11c60b117346d19a9831b15ec0d12b500c2b700b2b300a99e0bc7f603e7fa03f5d41ec7f00357d802c8a62ec6bb2ee6f82023c10051040162c10492bb25836900e1bb00200700757a10e5631125440a674e117c1b0f810b045bc50648d614872c1dc72814471115705f19c74808c8f60430005f15d059b5253bf21221020d10605917301141318340d0ae40b01c26401225d18125f19b2693f141517341118220c00320b0337440345960267f00351040161071f17d402d2be2f0c1b3f046d19a20f14a20923a2072390b512b2671082630cf2610c041702940f2389831b110b0457282bf77f09492d05a0005f15d55d057b5252122100b10591731483be0098d710e3bb08672814420c0032090ca20b0333b908420f0502070ac3bd03d3b50c974a0c87440348f203c3b71f072c04f8da02a59c0c759602657e02457b02d2be01005f01d2bd06d2b90362b500c2b700b2b300a74e1177d505f7f603e7f00357d802c3c1005213001104016c1b0f82c10492bb2581070400009835a152521010a0591ca0122630cf2610c077f08f26508725f02725d03992c1732690f178203179e01441417f0005f15d55d05254162660b40af1c90cf77f08f26201292c1732690f141417f2671c340f1af26508741313d40d2f540b2f425f02725d03994a1ae78203193005679e0144171b50ae0580b51aa5ec0d15ee0af5f60d85d60f499e0bc9a00749a80795d41ec9880e82611a8000c1a5f15d05a15455252101050b005e0591c601141518c41118800041641240e40c40a2670b41c310826625777f08f92c02957a10e8d61483be0093bb08672814420c00320f0503bd03d2090a13b70e63b510220b0332071413b908472c04f8da02a74808c8f60437440348f203c57e06859a0625960553c100521300193005694c05779a05294804a000c1a5f15ed,
0x11b71c11b91698db03d3bc0093bf1b179f0856d615b5451615280cf5631ee8bf1ed50d10f0020043b51ef3b90ce3bb0e400513900914e05f0ef8d710e53d0a552717952108857503851f0bb57b02954005c79709578110177b06792706a77906192d05a79a1145e90925d31b35cd0665cb09c5d10605ec0d126604699b08e9851c797f08097d09b98305f99e0bc10401671124e6bb2ee10b0453b70cd3c100521300105d0061bb0020070079490555f00d5c1b0f8bc504c59703420f14a20d0dc1071cd26909a74503372806572311b7ec07e7d619d7d40367d00327ce0487cc0150004172b921020b0b40b10590cf0102bf0242bd0767d80179871b45d52f393106857f02a8db0cb3be0093bd1e48ed23c3bb2eb59111e57b02978308994318f92d05a05b15426613f2c10495e70d65d10605cd0665cb09c5c91ad2b90152bb01e2b70232b50225e90922b302510b02099906f98304097f04797d05b97b0cc7cd1cd7e51a67c51a17c11ba99b06e7bf1a47bd1b81061bb57723b5751c23b52e83b90ce3b70cd3c1005c1b0d00b00580af0cf26909a73e0da7251e072311b00056252841721020b0b405e0590cf0093bf0cb3bd03d3bb2eb8da02a57b02957e06892d05a9302f35d106078308998305f2660467d40362b80102b500c2bf0262b700b2bd0762b300a7f603e5d41ec7f00357d802c1040162c10492bb25859703457723b5751c205b14f10b0453b90ce3b70cd3c10057450337251e072311b0b005826909a5f00d5c1b0f80005284173b420b1060b40ae05e0591bb04510a0165f00d51070cf1050bc99f0d15ed04a94905559703474503300052841721020b0af0590cf01a36714c3650c68911e38811e23631056e21e16d20631b400d1b10f23611246f21368a02245440417f402b9a315a5f101479f02725e0122630cf1b92bb2610c077f08f92c02957a10e8d60e41b71c13ba0093bf0cb3bd03d8da02a26909a57e0682670890b503b26508725d0fc1b326093005678203100200435f2ed5d41b400518900914e98601736900e1bb00200700753512a5210be54006c7d907652506dbc50182bc0102bf0267f002199f0d15ed04a3b90ce3b51ef94905505f0ef71124e2c104959703420f14a5751c220d0dc3b70cd3c10052130015d10602b90152bb01e2b70232b50222b302510b02074503372806572311bc1b0d07ed1517d71f89830407d51f17d11d17cf1ce7cd1cd7e51a67c51a17c11ba7bf1a47bd1b800052841721020b1070af0590cf1aa2611a80b40580b11850af04a9490554162f046d3f7c1b00f5ec0d15f60d85d60f459703cbc506499e0bc9a80795d41ec9880e88f31090005f15e85d05cc5ca5c85a15455403bf2be10505918501140d15940b13541709a40f1584111104150f141313426813f0b512b26705c77f09479a1140009485ed5e85d05cc5ca5c85965400b118516154006c528076000bc47f17d95452bd00800316d1bb7fa2012bc0102bf16254a1188a62ec6f82022c104936900e1bb0022b90152bb01e2b70232b502210b020bc50642b300a7cd1cd7e51a67c51a17c11ba7bd1b80007d95453bf1070590080031620559481144161c379b05c2660122691be40f23840d16240b16d4131854111cb2610c025f0b025d0b12650ea26305d92d05a77f0949290a077b06792706a77906194508a7970950b00580af1bd0b50907672635ec0d199e0217f102659703c8f310950d10f5411616bb2ee5280cb5d10605cd0665cb09c5e90925b901356304b1bb0028da02a98304097f04797d05b99b06e96b15e7bd1b8bc506457e0240007d95453bf2bf10705900800316201141709a4150f100041241040e40c40a2690b41be17f4150e141705526705c94804a79a0520005ed5965401070b40af1bd17f4150e141705526705c94804a79a0520ae0580b50907672635631ee71124d3b93f68bf25a0b11bb05f01d5ec0d15a00aa59703c99e0218fc24b74e1638e72c78f31097f106c3c100521300105d00653512a5b901350d10a541161c1b00f7e51a696b15e7bd1b854a044528076bc50180007fb7d95453bf2bd1070590080031bb01141709a4150f126813f2671bb40f2380b512b40d16240b16d4131854111cb92d05a77f0949290a0927,
0x115e7bd1b8bc501b0004173bd2671070b40580f307654416b2bc0102bf2ad7dd0f35822ae0ae0580b11542c10495d10605cd0665cb09c2b90152bb01e2b70232b50225e90922b302510b02098304097f04797d05b7cd1cd7e51a67c51a17c11ba99b06e7bf1a47bd1b80008df4172671070b405b0f30d199e0215ed0527f106c79b05c5411615280897820315d41b49860177d907600200400909f6bb2ee00518950d10a1bb0020070077ed1517d71f87d11d17cf1ce7bd1b8bc50180005452bd2671070af07607652916154005c79a0525ec0d199e0217f116d00200400909f6bb2ee00518950d10a1bb0020070077ed1517d71f87d11d17cf1ce7bd1b8bc50180007d95452bd2671070af07600320b0da20911d20712173f23c8ec1e43bc0093bf3fa59111e94318f53d0a53bb2eb3b72e926613f05f12220d0dd26909a74112d3b52e80b512b57b0295770373b92ea5750383c100556f24056d16e5691e759302f5631e677f09492d05a9290a005b15492706ac1b2f792114291f14391b23f79709594508a9151992c10495e70d65d10605cd0665cb09c5c91ad2b90152bb01e5c50f75c30712b70235bf0592b50225e90922b30255b901310b02099906f98304097f04797d05b97b0cc7cd1cd7e51a697713a9751407c51a197110b7c11ba99b06e7bf1a496b15e7bd1b80008ef8e78e38e141721221020e1070b105918f00320d0dd20b0da74112d73f23c2110e58ee07d8ec1e42090a12070e720f1663bc00974808c3bf1b13bb2eb0580083b72e905f0a771124d3b52e857b0295770373b92ea57503856f24056d16e5691e759302f5631e659a06259111e92d05a9290a005b15492706a92114291f14391b23f94508a91519994c17894318f0b00580af0143c100521300105d0065f015a5e70d65d10605cd0665cb09c5c50f75c30715bf0595e90925b9013c1b00f9a202b4161c340d1a740f1b24131d940b15d99906f98304097f04797d05b97713a97514097110b99b06e96b15ebc50187f504179f0850005442bd2671070b416b0093bf0ab3bd0e53b70e63b51023b90842101b58f60438f203c0580083bb2eb05f01d05b0f05960555a00b959302f57b02957703759a06257503894804a95209794503a92d08f92904294c0579270774161c30ae0580b50825e90920b123e5cb09c5cd0665d10605ec0d15f60d899b08e5eb1b797d09b97f08098305f99e0bc9a80795d41ec7960a57ec12699d1fe1040165f00d553c05e79823d7ee0d41071ce89806b53e12c77e1087d406d7d00be77a0887780bb7ce17136601a89a2ef5240a452009851e0ec3651943611e536314d6d20b66ce11a6cc0fe1b616910b26135f2ed7a40b574e16300901f54a0913c100521300105d0066f8202c1b00f36900e1bb00240d1a740f1b24131d940b15dbc50180005122bd2670051690093bb1333bf0ab3bd0e53b70e63b51023b90842101b58f60438f203c05800805b16b52122787d2267960a553c05e89806b36601a3651bb1b922f6cf1d505f01d5a00b959605559a06295209794804a94c0574161c30ae0580b50820b123e5d10605ec0d15f60d85eb1b798305f99e0bc9a80795d41ec99d1fe1040165f00d579823d7ee0d41071f153e12c7d406d89a2ef5240a43611973631056d20631b416935f2ed7a40b574e16300901f54a0913c100521300105d0066f8202c1b00f36900e1bb00210b26140d1a740f1b24131d940b15dbc501b0005122bd2671b60051690093bf0ab3bd0e53b70e63b51023b90842101b58f60438f203c3bb2eb05800805b0f05750389270775cb09c97d09b7780bb7ce17151e22887a22959302f57703794503a92904205f01d5e90925cd06657b0295960555a00b999b08e97f08092d08f94804a74e1639520973c100521300105d0067960a57ec1267d00be77a08859a0625d10605ec0d154a0445f60d8c1b00f53c05e52012394c05798305f99e0bc7fa03f9a80795d41ecbc50187d406d77e1088981d487c1380005f15254173652bd2671b81050af0051bb01a3671073651273630ed3610ba1b825b6c13f935f2ed00901f54a0916f820236900e1bb002000bc45121b61b40051690605d00949831ca77e1080005a152526721010a0b10590d02598dd3f8,
0x17e51a67c91cc7c71c57c51a17c31bf7c11ba7bf1a47bd1b840b15d40d1a740f1b24111884131d9bc501b41518c0002671070b40710f21b000d6f21951b90ba8a11243602ef3630e01b50638810df6d30a45251488d710e1b711a1b30756cf0985211068d325289b12c53f1e98f12437422427281447240b720c12336710b00400400316220f0502090a12070e772c04f74808c2110ab05800805f0a771124d21300105d0063b92ea05b0f010b020c1b00f36900e1bb00200700757e02458b19056f07a56d07b57502e56304b5952cb57702857b02d59307c7ed1517d51f17d11d17ef1a07cf1ce7e51a67c91cc7c71c57bd1b835f2ed000bc47d959b5453bf2bf10700810e0f21b000d6f21951b90ba1b30f58a112436001a3650c63630e01b70b61b50638810df6d30a45251488d710e57b02d7d51f11060161050357f102659703400901f74503372806554a09120a0032130016f82022090a12070e7c1b00f36900e1bb0025440a68f604374808c000bc459b56e3bf36635e2bf21020e20c10a0590051231671b90ed36201a36513836114587d1231b711a36900e35f2ed6cf098000bc45415203660080051133fb5342378e724173819120a00320d0dd74112d8ee19653c05e89806b89014c00059258a3bf36721221020e20820605900510b11357e0689300565d41b49860170007d84172bf1070af0f728159a06294c0575f015a9a202b0007f44172bf1070af0f302b7f50549a315a59b0435f11b18f70a63be0093bd0f35450763bb2eb0580083b72e905f0a771124d3b92ea05b0f03b52e857b02d57702857502e56d07b56918e56304b56f07a59302f2be01094508a2c10493c100505d0062b90152bb01e2b70232b50225e90922b302510b0204161c3c1b00f7d51f17d11d17cf1ce7cd1cd7e51a67c91cc7c71c57c51a17c31bf7c11ba99b06e7bf1a47bd1b840b15d40d1a740f1b24131d92bd071bc501b0b00580002671070b40ae0762f39310685d41b478308957f1139860175291617d916200200400914e5400760051395271797811015d31b398516c3be0093bb2eb0580083b72e905f0a771124d3b92ea05b0f03b52e852108851f0bb57b02d57702857502e56d07b56918e56304b56f07a53d0a559302f77b0677790612be01079709594508a2c10493bd0f33c100505d0065cd0665cb09c2b90152bb01e2b70232b50225e90922b302510b0204161c3c1b00f1bb0020070070b00587d51f197f0477d11d197d05b7cf1ce7cd1cd7e51a67c91cc7c71c57c51a17c31bf7c11ba99b06e7bf1a47bd1b840b15d40d1a740f1b24131d92bd071bc501b0005452671070b40ae07605c26613f79a11426909a5ec0d10b512b99e02177f0949490557f10265d10605cd0665cb09c5c91ad5e909259703c98304097f04797d05b97b0cc99b06e8f31090005404173bf2bf1070b105907619a7d91623be0093bb2eb0580083b72e905f0a771124d3b92ea56f24056d16e3b52e85631e692114291f1439151995691e791b23f5c50f75c307105b0f057b02957703757503859302f92d05a9290a092706a94508a0b00580af07697713a9751405bf05997110b54416b3bd0f34161c30b509000200476715f00909f3c100505d0066bb2ee5d10605cd0660051895cb09c5e90925b901350d10ac1b00f1bb0020070077ed1517d71f898304097f0477d11d197d05b7cf1ce99b06e96b15e7bd1b840b15d40d1a740f1b24131d9bc50180002bd26710707107654416b2bc0102bf0247d80179871b45d50560ae0580b118f20f21e93106805f01d57f02a5a00aa0580f30b515474e1172c10492110e52130012b90152bb01e2b70232b50222b302510b020c1b00f7cd1cd7e51a67c51a17c11ba7bf1a47bd1b8bc501b8fc1528ee07d8e61e88e22ca8e02c98db03d0004173bd2671070f301a3671f73651f63631f53611f48681f300400400310f50c15f6bb2ee76609036900e1bb0020070075b901335f2edbc501b96b15e0090ee0004172671070b515407654416b0ae0582bc0100b11992bf04b9141e65620a705e00805b0f38de1b971124d2c104905d0063b92c82b90152bb01e2b70232b50222b30255b901310b020c1b00f8db03d7cd1cd7e51a67c51a17c11ba7bf1a496b,
0x105b07259a0625a00b957e06859605541617f4154009472d07981d626201226909a94804a95209726508741313d5ec0d15f60d878203193005699e0bc9a80795d41ec10401625f02725d03910b0453c100521300105d00679e01494c0575f00d5c1b0f800074f5ea53f2662601060b40af0f10080590aa05b06905f1115a11aa0b409a4131342680122631d679923e2670e58fc24b74e16354404154a0445f60d85d60f47f40737fa03f9a80795d41ec9880e810401610b0453c100521300105d0062650db2610a925f09e25d0c15f00d5c1b0f87950b80005ea5e62bd1060b10e500400316d00518900914e1bb00200700754006c5210be544041bc50182bc0102c10492b90152bb01e2b70232b50222b302510b0207f40737f00357d802c7ed1517d71f87d11d17cf1ce7cd1cd7e51a67c51a17c11ba7bf1a47bd1b80002be1071050e015940c01140b13541709a40f1584111104150f10004122690b409a0e03bf0ab000c1a21105e0ab09299b08e5e808a7ec07c94402f0005934172bf1050b10f512020e00320d0dd00074021221020a20820603001996d0305ba3ff7be25c9163fe0005654172bf1050b10192a95bf0599711bc7c22cf76c2ce51216900400400316d00901f54404154a0447f40737fa03f7f00357d802c10401610b0456f82025f00d51bb002007007107071bc501b0002bd2670b10e50102bf02d2b90367d505f9820605d008f92c02957a08172806520a00320d0b720904e7250515770e52b500c2b700b2b300a7f603e7f00357d802c1040162c10492bb25810b0452130015f00d5c1b00f107071bc501b00077f77b4172bc26721020e2060af05b0650102b500c2b700b2b300a2bf0282b90327f603e7f00357d802c7d10801040162c10492bb25897e06610b0455cc0425f00d592803700077b5774172bc1060af0e51323b60093bb1333bd0e53b51ef71124d3c10053b910d05f2cd000c1a3be2110e01ef3b400971124d3b71323bb1333b910d3bd0e52100df3bf0e005f01d5a00aa8fc24b74e1633c1005213001c1b00f54a076bc501b0003662670590080050df08620c0033ba00920b0333b90843bd03d20f0507440348f203c8da02a72c04f59602657e0242be0102b90487cf09b97c09c5ca0617780bb51e0ec6cc1001b000d1b30f51b90ba36001a3633fd3b51023652cc8a13fc2090a12070e73b70e61b70b61b506374808c8f60436d30a459a0625250d094c1780b00580af0142bd04179f0855450df4161c30b50822b500c5f60d82b700b2b300a05f01d7f40737f603e9a80797f00357d802c5a00aa1040162c10492bb2588fc24b74e16310b0453c10052130017a40b55f00d5c1b00f36900e1bb00235f2ed54a0763bf0e040b15d40d1a740f1b24131d9107071bc501b0003662672100590080050df0580af0140b11b179f0854161c35450df0b50822110ab5f60d805f01d9a80795a00aa1040168fc24b74e16310b0453c10052130017a40b55f00d5c1b00f54a07640b15d40d1a740f1b24131d9107071bc50640003bf3662670590080050e01b50ae0584161c30b50825d10605ec0d15f60d89831ca0b10d005f01d99e0bc9a80795d41ec5a00aa1040168fc24b74e16310b0457a40b53c10052130015f00d554a076524091c1b00f40b15d40d1a740f1b24131d9107071bc501b0005453662672100590080050df1956f30f21b000d1b90ba1b30f58a112436001a3630e03650c68810df1b70b61b506335f2ed36900e1bb0026d30a4000bc45455243660080050911188a62ec0020040050916f820236900e1bb002007007000bc454a0080761f736601a3651f63631f53611f48681f300400400310f50c15f35f2ed0090ee7660900b40716bb2ee36900e1bb0020070075b9013bc501b96b15e0002671070710007fb08b9a90d85a11775f71768fd1197a514954b01f00810e5440a63be0093bd03d8da02a8f604357e02459a0547d80f77f40f30ae0760580083bb2eb3b72e905f0a771124d3b92ea3b52e805b0f056f07a56d07b56918e57502e56304b57702857b02d59307c2be0102bd0712c10493c100505d0066f82022b90152bb01e2b70232b50222b302510b020c1b00f1bb0024160117ed1517d51f17d11d17cf1ce7cd1cd,
0x10c225f0b42670ee7a50827850d378303b0b405950c09f00807654b24b8d72163be0093bd1523bb1a23b917c3b717b3b517a8fd0aa5251125e90925d10605cd0665cb09c5c91ad0af09799b08e98305f97f08097d09b97b1c49530b97ec07e7d40367d00327ce0487cc0154162f02b80102b500c2bf08b46d13e5f60d82b700b5d60f42b300a7f603e7fa03f9a80795d41ec7f00359880e87d802c74e1170580081040162c10492bb2586bb2ee2110ab3c100521300105d00610b0451bb002c1b0f85f00d52bd044bc504c0005a010605e05a06c18226613f26909a4131750b00580009525e85d05cc5ca5c854a50d4170b40ae05904454b24b8fd0aa05800805b06974e1172110ab05f1025a10597fa03f10401610b0453c100521300105d0065f00d5c1b0f80002bd1060440515770377240b792904220c0035cd06620f11c20b0da20911d20712197f08073f09677a0887d00be05a0085201130590df36715689b12c53f0d47ef05959111e9430b35e70d69991037ea0fa0ae0580b110f4161c30b50827a40b579419e40b15d40d1a740f1b24131d926611054006c53a0e500400400316d00901f54404154a0445f60d87f40737fa03f9a80797f00357d802c1040166f820210b04521300105d0062110ab1bb0020070075f00d5c1b0f805f102bc50180005a12bd10605900805b0720591b54161c90ae0580b51aa5d106098305f7d406d52409136715689b12c53f0d47ef0597ea0fa53a0e500400400316d00901f5ec0d154404154a0445f60d85d60f42611a899e0bc7f40737fa03f9a80795d41ec7f00359880e87d802c1040166f820210b04505d0061bb0020070072110ab5f00d5c1b0f8bc50180b110f05f1020005a12bd26610611009a4131342680122630830b512b77b06777f0945cd0665d106097f08098305f7d00be7d406d52011352409126719e2650db2610a925f09e25d0c13671567950b889b12c5e70d653f0d49991037ef0597ea0fa53a0e500400400316d00901f54404154a04454006c7f40737fa03f7f00357d802c1040166f820210b0451bb0020070075f00d5bc50180002bd1060b110f0665cc06797f08077a0837d00be26201252011326719e2650db2610a925f09e25d0c13671567950b889b12c0b00585e70d653f0d40b52f24152d40af0974131754111df40f1de40d18740b1dd9991037ef0592692f19530b97ea0fa4162f053a0e52bf08b46d13e0040045a101d00316d74e16300901f54404154a0445f60d854006c7f40737fa03f9a80797f00357d802c1040166f820210b0452130011bb0020070075f00d5c1b0f8bc50180002bd10605f1021ab36601a3651943611e536314d1b600d1b92a11b54041b326d1b12688971db6e940336900e1bb00235f2ed000bc453a0080050e500805f1110590aa05b0692680125a11aa2670b52650c325d0d22630d72610c225f0b47a50827850d378303b0b40598fc24b74e16354404154a0445f60d85d60f47f40737fa03f9a80795d41ec9880e810401610b0453c100521300105d0065f00d5c1b0f80007ef7eb2bd1060591e43bc0093b51ef3b710c3bb0863b917d71115720c00320f11c20b0da20911d2071213bf2d373f0968ed2d205a1025691e791b29d5bf0595952d19711bc9472d07c22cf76c2ce79823d5121692110ab05f01d59111e59a0625a00b957e0685960559430b34161c379419e2660f153e40253a40140f1af41313d40d2f540b2f494804a94a1ae95209793005679e01494c0570ae0582611a80b10e500400400316d74e16300901f5e70d65eb1b75ec0d15ee0af54404154a0445f60d899910399d1fe99e0bc9a00747f40737fa03f9a80795d41ec7f00357d802c1040166f820210b0453c10052130011bb0020070075f00d5c1b0f8bc50180007ef7eb2bd1060b40592437422428f01e93be0093bb08620c0033b908420b03320f0503bd03d3b50c92090a12070e78f203c74403472c04f8da02a74808c0580083c100521300105d0062110ab3b72e9000c1a59b59759457f56853f05e05a1021e93be0098f12433bb08674224220c0033b70e62090a13bd03d3b50c920f05020b0332071413b90848f604374808c8da02a72c04f7440348f203c0580082110ab05f01d5952d1,
0x1051bc504cc1b0f85f00d52bd0445a003f72404e0004173be2102091b81060af05b06c00d1b71151b50e91b30f920603020b0cd3b606c20904e72505157703792904277a0885201847410a38ef0a259302f94503a7960a51b109d53c05e6d612589806b8850a83660655cd06697f0807d00322b80102bf05953a0e50040040031611b915554005c41518c79a0520b503b5440855280895ec0d12b500c7820312660722b700b2b300a99e0bc7f603e5d41ec7f00357d802c1040162c10492bb2581bb0020070072110ab21300179e01410b0455e904dbc504cc1b0f85f00d52bd0440004173be3b820e1060af05e05b00806500d1b50e91b30f920606520f1663b71041b70fe1b11006cd0ec51f0bb7790779260385740ff3bb0e48d70de57b02992d08f77e1088d30c55770379290425d10605cd0665cb09c98305f97f08097d09b7d40367d00327ce04877a0882b80105201135e904d2bf0591b915554005c4161c341518c79a0520b503b5ec0d12b500c7820312b700b2b300a52409199e0bc7f603e5d41ec7f00357d802c3b51ef2110ab05a0085440851040162c10492bb25805f01d79e01410b04574e16371124d21300105d0065f00d52bd0445a003f54a076c1b00f1bb00253a0e540b15d40d1a740f1b24131d91070710590df000bc43be3b83662670af00800506508852011377b04236706b5cd06689905e97f08053d0a57d002892803779703a57605194402f7240b75920a320c00374003020b0da20f11c20911d20712173f09659105979419e00400400316100911f54005c41518c79a0525280890b503b5440855ec0d178203126607299e0bc5d41ec1040160070072110ab21300179e01410b0455e904dbc504cc1b0f85f00d52bd04400053b4172bf1060af05e05b0590eb3ba0093b51ef3bd07d3c100571124d8ef0a2000c1a5923be3b83b605e05b06c11e9430b35e70d69991037ea0d90007955914172bf1050af05906697f0805cc0a07d002892803757605172404e2080302071a57131f95650197410a359307c2be0102b907e7ed08e99a0925e80592b500c2b700b2b300a7f603e7f00357d802c1040162c10492bb2582110ab21300110b045c1b0f85f00d52bd04420b14f0005d04171060b40b105e05b01903020904e2071a57250517131f95770285650192be0102b90327d108097e0665cc0592b500c2b700b2b300a7f603e7f00357d802c1040162c10492bb2587410a321300110b04559302fc1b0f85f00d52bd04494508a0005e85d041721020a1060b105b0590102bf02e2b90487cf09b97c09c2b500c2b700b2b300a5ca06a7f603e7f00357d802c9260381040162c10492bb2585740f057b02910b04559302f57703792d05ac1b0f85f00d52bd04494508a9290a00005e85d05cc4171060b105b05906c05b06974e1172110ab05f03f213001c1b0f80005a010603f16154408554005c52808979e17879a1147822f394d06294905593106859b19c59724557f2447482d67442d572c1dc20c00320923a20723900200420b11b21123520f14a0051397220ef72819252717957503851f0bb53d0a552510852108857b02979709578110177b06792706a77906126604692d05a77f0940b00580b52f24152d400901f54a0594131754111df40f1de40d18740b1dd2692f15e90925d31b35d10605cd0665cb09c0af09799b08e9851c798305f97f08097d09b9530b97ec07e7d619d7d40367d00327ce0484162f02b80102bf08b7fa03f46d13e5ec0d12b500c5f60d82b700b2b300a99e0bc7f603e9a80795d41ec7f00357d802c1040162c10492bb2586f820221300110b0451bb002007007c1b0f85f00d52bd044bc504c0005a010605f03f0122650c325d0d22630d72610c225f0b42670ee7a50827850d378303b0b40595e90925d10605cd0665cb09c5c91ad0af09799b08e98305f97f08097d09b97b1c49530b97ec07e7d40367d00327ce0487cc0154162f02b80102b500c2bf08b46d13e5f60d82b700b5d60f42b300a7f603e7fa03f9a80795d41ec7f00359880e87d802c1040162c10492bb25850c09f6bb2ee10b0450080761bb002c1b0f85f00d52bd044bc504c0005a054a2681060592c477e12b57b4052680122650c325d0d22630d7261,
0x10115f00d52bd0445a003fc1b00f1bb00200700741518c40b15d40d1a740f1b24111884131d9107071bc501b0002670b40af05b01909c5ca06a97d09b9260387ce02e57408d72207f2060307410a32091655930f52be0102b90367d505f9820605d00192110ab05f01d74e16354a07600911f41601141518c40b15d40d1a740f1b24111884131d926607220b14f2b500c2b700b2b300a7f603e7f00357d802c2130011040162c10492bb258c1b00f10b045bc504c5f00d52bd0445a003f0001060b40b105b07211c20e00320911d73f09620721b5910d972b18d7eb10357d1c89980d65e60b82110ab05f19220d14472908157b02d7d505f9820605d00947d71c79841b35d210178021d7940a977e0c026001225d07426307226508725f09a2be0102b500c2b700b2b300a2b90467f603e7f00357d802c2130011040162c10492bb258c1b00f10b04520b14fbc504c5f00d52bd04426906c0002661060b40b105b0721212060032110ab20f11c05f17020d0b720904e73f0967250515910d95770287eb1037d10802130011040169980d697e066c1b00f10b0455e60b85cc067bc504c5f00d520b14f79409e77a0b00002bf25f1060b40b105b09a0ab21003005f12220911d2071217410a373f09659307c5910d97ed08e7eb10321300110401699a0929980d6c1b00f10b0455e80955e60b8bc504c5f00d520b14f7960ea7940db0002bf2651060b40b105b0870032110ab20f11c20911d05f0ef20d0dc20707f73f09672308d5910d957502e7eb1037cf09b2130011040169980d697c09cc1b00f10b0455e60b85ca061bc504c5f00d57940c17780b10002bf25d20a1060b105b0740ab21003020904e05f0ef20707f20b14f7410a372505172308d0b503b59307c57702857502e5d41ec7ed08e7d10807cf09b21300110401699a09297e06697c09cc1b00f10b0455e80955cc0675ca061bc504c5f00d579605d7820d777a0837780780002bf2631060b105b07209a4131340002690b406c2cb7ef1fe2be2f059440699c1b746d2368f01e95ea0f15902d253e12c8ec2d389a15653a0e53660910040049991b60031615e721a5400e15281297952a241417f5251c92620122671c32610b240f1af26909a94804a79c0bf94a1ae26508741313d5ec0d15ee0af78203193005699e0bc9a00745d41ec10401640d2f540b2f425f02725d03900700710b04579e0145440adbc504cc1b0f85f00d500074f5d04163bf1060b40af05b0080650a28ee19659302f94503a7960a553c05e89806b36611352106c3be0651b915500400400316154005c54408552808941518c26607278203179e01479a0525e904d0ae0580b10195ec0d199e0bc5d41ec10401600700710b045bc504cc1b0f85f00d52bd0440005d04171060b405e05b0080190c58d21065770379290425cd06697f0807d00322b80102bf05953a0e500400405f01d00316174e16300911f54005c54a14941518c79a0527a41760b503b54408552808977a0885ec0d12b500c5f60d87820312660722b700b2b300a99e0bc7f603e9a80795d41ec7f00357d802c1040162c10492bb25821300179e01410b045007007c1b0f85f00d52bd0445a003fbc50640005214173bf1060af05b06c2513ba1663b51ef71124d3b917e3b715320e06520906c2110abc1b0f80004173be1b81060af05e05b0080650bb51e0ec7790776cc1009260381b000d57408d1b71151b50e91b30f972207f20600320b0ce20d17d3b80655cb09c97d09b7ce0482b80102bf05953a0e50040040031611b915554005c41518c79a0520b503b5440855280895ec0d12b500c7820312660722b700b2b300a99e0bc7f603e5d41ec7f00357d802c1040162c10492bb2581bb0020070072110ab21300179e01410b045bc504cc1b0f85f00d52bd0440004173be20e2081060af05e05b00806509d6d61251b000d8850a81b30753661136cf09852108877b0425cd06697f0807d00322b80102bf05953a0e500400400316100911f54005c41518c79a0520b503b5440855280895ec0d12b500c7820312660722b700b2b300a05f01d99e0bc7f603e5d41ec7f00357d802c74e1171040162c10492bb2589280371b51461b718a1bb00200700721300179e01410b045576,
0x10870cf2b80102b500c2bf0262b700b2b300a7f603e7f00357d802c5970341040162c10492bb2580580082110ab05d00610b04505b072416011c1b00f5f00d52bd0440b005841518cbc501b40b15d40d1a740f1b24111884131d91070710af01974503300026720b0b405e0850f21b000d1b31376f21360020040051395271797811015d31b353d0a51b718a1b51461b92d73bf0879851c75440857970955e909299b08e7ec07e7d619d79e17852108851f0bb77b0677790615cd0665cb09c97f08097d09b7d00327ce0482b80102b500c2b700b2b300a94d0622bf0c77f603e7f00357d802c59b08c59d0c81040162c10492bb2580580082110ab05d00610b04505b072416011c1b00f1bb0020070075f00d52bd0440b005841518cbc501b40b15d40d1a740f1b24111884131d91070710af01974b0ca7490a10002672090b405e00807e1366f30f20020041b000d0051391b50e91b71151b91a91b30f953d0a552717952108851f0bb3bf08779709578110177b0677790615e90925d31b35cd0665cb09c99b08e9851c797f08097d09b7ec07e7d619d7d00327ce0485440852b801079e1782b500c2b700b2b300a2bf05494d0627f40737f603e7f00357d802c59b08c1040162c10492bb2580580082110ab05d00610b04505b072c1b00f1bb0020070074160115f00d52bd0440b0058bc501b40b15d40d1a740f1b24111884131d941518c1070710af0197490e70002672070b405e00809417d3b80093b710c20c00320f08a3b50c98da0893bb2eb57b0295770375750383bf08792d05a9290a092706a5e90925d10605cd0665cb09c99b08e98305f97f08097d09b7ec07e7d40367d00327ce0482b80102bf0743bd07d2b500c2b700b2b300a8ef12d5930597f603e7f00357d802c7400301040162c10492bb2580580082110ab3c100521300105d00610b04505b072c1b00f4160115f00d52bd0440b0058bc501b40b15d40d1a740f1b24111884131d941518c1070710af01900026720a2082060b405e0080741663b7153000c1a3be3ba3b420f05e08a1ef3b400971124d3c10053b92c83b7407000c1a8da3be3bc3ba05e0892f378308993106857f02a8db0cb5291615401855c91ad97b1c45441b100200400513952717952108851f0bb78110177b0677790615d31b35d10605cd0665cb09c9851c798305f97f08097d09b7d619d7d40367d00327ce0487cc0152b80102b500c2b700b2b300a7f603e5d41ec7f00357d802c1040162c10492bb25853d0a510b0457970954160115f00d52bd0445a003f0b00581bb00200700740b15d40d1a740f1b24111884131d941518c1070710af019bc50640005e83bf2be2670b405900808709136710b00400400318b5441b13be00958b12f5250d03bb08673912e4160110b005820c00341518c0af0193b908420f0503b50c90b50828f203c72c04f8da02a3b71f03bd07d5f60d859602657e0248ef12d9a80797f00357d802c7400301040167a40b52110ab3c100521300110b04554a076c1b00f0070075f00d55a003fbc501b40b15d40d1a740f1b24111884131d91070710005922bf26720a20820605e05900807408a5e909299b08e7ec07e2b80102bf0f52b500c2b700b2b300a7f603e7f00357d802c94402f0005934172c02bc2ba1050b105903a7960a594402f53c05e59210b89806b3660df3be00958b12f3bb08673912e20c00320b0333b908420f0503bd03d3b50c92090a12070e73b70e67440348f203c72c04f8da02a74808c8f60430580082110ab05f01d74e16300400400316100901f54a14905b0197a417654005c59605579a05294804a57e0685280895ec0d15f60d893005678203199e0bc9a80795d41ec54408559a0621040163c100521300105d0066f820279e01494c05710b045c1b00f1bb0020070075e904d5f00d52bd0445a003f416011bc501b40b15d40d1a740f1b24111884131d910707141518c0002670b40af0190195d106098305f7d40362b80102bf05953a0e500400405f01d00316174e16300901f54005c54a14979a0527a41765280895ec0d12b500c5f60d87820312b700b2b300a99e0bc7f603e9a80795d41ec7f00357d802c5440851040162c10492bb25879e01410b0452130016f8202416,
0x10922b302510b0202bf05c7ed1517d71f898304097f0477d11d197d05b7cf1ce97b0cc7cd1cd7e51a67c91cc7c71c57c51a17c11ba99b06e7bf1a496b15e7bd1b805b06910603f5a101d74e11721300121103026701926906c35f2ed1bb002007007000c1abc40b405f0080410672080032070853bf05a2bc0102c10492b90152bb01e2b70232b50222b302510b0202bf05c7cd1cd7e51a67c91cc7c71c57c51a17c11ba7bf1a47bd1b805b06910603f5a101d74e117213001000c1abc435e21020e20c20a1b205f00305a07e4162f046d0fd2bf05c7c91cc7c71c596b15e7bd1b805b06910603f5a101d5620a774e11771124d2130012110303b917e000c1abc420f0b405f00807e0742bc0104162f02c10492b90152bb01e2b70232b50222b302546d0fd10b0205620a77cd1cd7e51a67c51a17c11ba7bf1a496b15e7bd1b8711157000c1abc42be20d1070af05f0080742621b000d6c025b1b91a91b71151bb0021b50e9000bc43be35e2bd2102071b20030850c077f08f2600122651ac5d41b49860177d916d7f002199f0d15ed04a94905559724592c02957a1925440417f402b9a315a5f105794d06259b19c74841374441272914a25f0b077b04292803757617072541126307825d0b17790779260385740ef7234100020040ae0580051890b113f2bc0102c10495d10605cd0665cb09c5c91ad2b90152bb01e5c10702b70232b50225e90922b302510b0202bf05c7ed1517d71f898304097f0477d11d197d05b7cf1ce97b0cc7cd1cd7e51a67c91cc7c71c59731507c51a17c11ba99b06e7bf1a47bd1b805b06910603f5a101d74e1172130011bb00200700721103026701926906c000c1abc441720f0b405f00807e2d674919c59a06294c0575f015a9a202b7f504154516d7f002199f0d15ed04a9490555972457442d57d80179871b45d505693106857f24472c1dc0020040051891bb0020070077ed1517d71f87d11d17cf1ce000bc44172bd20d1070af05f0080742621b000d6c025b1b92d71b718a1bb0021b5146000bc43be35e2bd2102091b200306724d3b92ea7100a756f07a56d07b56304b000c1a7c87c67bc2bf05f05a05c28820600320d28a20f40f2092893b540e3bb0e43bd1e88e72c73b72d98d540d8d721652506d5232d853512a7d51f17d31d87e51a61060440003bf2bd21221020a05f05a40c74012259302f94503a7960ea26401225f0b077b04292803757617072540b26307825d0b177907792603857419f2610c077f08f92c02957a19272923553d1265210be51f1710ae05852506d0b113f2bc0104162f02c10495d10605cd0665cb09c5c91ad2b90152bb01e2b70232b50225e90922b302546d0fd2bf04b10b0207ed1519830407d51f197f0477d11d197d05b7cf1ce97b0cc7cd1cd7e51a67c51a17c11ba99b06e7bf1a496b15e7bd1b810603f5a101d74e1da5620a771124d3b910d3be2cd54a076c1b00fbc509926701926906c0002110b405f0080300760091f254b1da21011774f01d05e019213001c1b00f5a003fbc501b1070710002670b401907420709420907e20b0850090190002670b405e01911494905559703c8f30843b80093b710c20c00320f08a3b50c98da08979b05c3bd07d8ef12d74003054114e20711520918a1b600d1b140a1b91d71b54091b34085210886d22306cc1933bb2eb57b02992d05a5770379290a077b0675250d059305957503841601141518c51f0bb92706a7790615d10605cd0665cb09c98305f97f08097d09b7d40367d00327ce0482b80102bf08740b15d40d1a740f1b24111884131d93bf1198fc17705800805b0720b00580af0195ec0d12b500c2b700b2b300a99e0bc7f603e7f00357d802c54b01f1040162c10492bb2582110ab3c100521300105d0066f820210b045c1b00f1bb0025f00d52bd0445a003fbc501b10707120b0850002670b405e0090190093bf1193bb08654b01f20c0030080742090ca3b908420f0502070ac3bd03d3b50c974a0c88f203c72c04f8da02a3b71f059c0c759602657e0247f603e7f00357d802c8fc1771040160580082110ab3c100521300105d0066f820210b04505b072c1b00f1bb0025f00d55a003f0b0058bc501b1070710af01920b0850002bf2670b405e,
0x17d71f87d11d17cf1ce7e51a60008916e32bd1070b405a10736601a3651273630ed3610ba35f2ed00900036900ebc50180001b90b404c26c89a2ef6ec41d35f2ed3611e500900036900ebc501800053e3621b70b40030410863ba0093b908420c0033bd03d3b50c920f0503c10052130012110ab20b0332071418da02a72c04fc1b00f05f01d8f203c74403400059757f3be3b62080b405903010e5440a68f604359a0547f40f37d80f73be0093bd03d8da02a0ae0580580083bb2eb0b113f3b92ea3b52e83c100505d0060090005d106057b02d5cd0665770285cb09c57502e5c91ad56f07a56d07b5e909256304bc1b00f05f01dbc501826906c9830407d51f197f0477d11d197d05b7cf1ce26707197b0cc7c91cc7c71c599b06e7bd1b800057f4173b62bf1070b405a01f03d3bc0098da02a3b71f057e0247d80f73b92ea05800841617f3bb2eb05b0f03b52e80ae05857b02d57702857502e56f07a56d07b56304b59307c0b113f2be0102c10495d10605cd0665cb09c5c91ad2b90152bb01e2b70232b50225e90922b302510b0207ed1519830407d51f197f0477d11d197d05b7cf1ce97b0cc7cd1cd7e51a67c91cc7c71c57c51a17c11ba99b06e7bf1a47bd1b810604c2bd0184150933bf0642110ab3c100505d00605f01dc1b00f26906c26701b000bc50b40180863ba00920c0033bd03d3b50c920f0503b908420b0332090a12070e78da02a72c04f3b71f08f203c74403474808c57e02459602659a0542be0102b90460b00580af0979531984141723bf11946b2b68fc17705800805b0302b500c5f60d82b700b2b300a7f40737f603e9a80797f00357d802c1040162c10492bb25810b0455f00d52bd0445a003f10700050c09f54b01f6bb2ee6f82022110ab3c100521300105d00605f01d267019c1b00f26906c1bb002000bc40b40090000f057b02957703757503892d2579290429270775d10605cd0665cb09c98305f97f08097d09b7d40367d00327ce04859302f2b801094503a5e904d2bf05379605d77a08377807841617f2620124151982650e379a0529520977840e25ec0d12b500c5f60d82b700b5d60f42b300a2611a899e0bc7f603e9a80795d41ec7f00359880e87d802c25f02725d0391040162c10492bb25879e01410b0450ae058267019c1b00f26906c5f00d52bd0440b107200054a1060b405b03041c20800320741b73541a7334198e22ca8e02c920d0dd20b19174112d7392418ee07d8e61e83bc0093b72e958741856918e58541720f08a3bf1198fc1775a00007e11fc7c31bf7df1683bb2eb0580083b92ea3b52e805b0f056d07b56304b56f07a58b19057502e57702857b02d59307c2be0102c10492110ab3c100521300105d0062b90152bb01e2b70232b50222b30252bd10a10b02005f01dc1b00f7ed1517d51f17d11d17cf1ce7cd1cd7e51a67c91cc7c71c57c51a17c11ba7bf1a47bd1b800054a50d1070b40000b941617f4151989520975f60d89a80007fb08b0ae0580b113f5d10605cd0665cb09c5c91ad5e909298304097f04797d05b97b0cc99b06e26701926906c0005a054a2bf1070b40002ee6ba09f1bb00250d10abc50182bc0102bf05c05b0692c10492b90152bb01e2b70232b50222b302510b0207cd1cd7e51a67c91cc7c71c57c51a17c11ba7bf1a47bd1b810603f5a101d74e1172111f2008030213001c1b00f0000b405f01d2f72c10492b90152bb01e2b70232b50222b302510b0207cd1cd7e51a67c51a17c11ba7bf1a47bd1b810604cbc400f000c1b0b400f041bc50182bc0102c10492b90152bb01e2b70232b50222b302510b0202bf05c7cd1cd7e51a67c91cc7c71c57c51a17c11ba7bf1a47bd1b805b06910603f5a101d74e117211030213001000c1a0b405f00803016d5440417f002199f0d15ed05279b1fa26001225f0b025d0b17d80177f402b2650ea9871b42630789a315a79703a5d505677b0427790775f105794402f93106892803792603894d0624162f059b19c59212257f2445761705740ef46d0fd74841674141572c4147251e072311b5620a720a05a71124e20d07420f07e1b32600020040ae0580051890b113f2bc0102c10495d10605cd0665cb09c5c91ad2b90152bb01e2b70232b50225e9,
0x17950b392814794213041417f41701f5200986ce0752be0100ae05853a0e51b200d2bd1890b113f2c10490090001bb0025e70d65d10605cd0665cb09c5c91ad2b90152bb01e2b70232b50225e90922b302510b02026906cbc50181b904c1b705c1b10641b505a99906f7ed1517d71f898304097f0477d11d197d05b7cf1ce26707197b0cc7cd1cd7e51a67c51a17c11ba99b06e7bf1a47bd1b800057f3b61070b405a00501f0122630782650db2610a925f09e25d0c17790777950b392617494213041417f41701f2be01053a0e52bd18951e0ec0040040030646cc1000ae0580b113f2c10490090001bb0020070075e70d65d10605cd0665cb09c5c91ad2b90152bb01e2b70232b50225e90922b302510b02026906cbc501899906f7ed1517d71f898304097f0477d11d197d05b7cf1ce26707197b0cc7cd1cd7e51a67c51a17c11ba99b06e7bf1a47bd1b800057f3b61b11070b405a0640093bb2eb3b92ea3b52e857b02d57702857502e56f07a56d07b56304b3bf0cb3bd03d2be0108da02a2bd26205800835f2ed6c025b2c10493c100505d0060090001bb00252915b2b90152bb01e2b70232b50222b302510b020c1b00f05f01dbc50181b904c6d709d7d51f17d11d17cf1ce7cd1cd7e51a67c91cc7c71c57c51a17c11ba7bf1a47bd1b81b705c1b505a00057f3b61b11070b405a0030640093bb2eb3b92ea57b02d57702857502e56f07a56d07b56304b2be0103bf0cb2bd0d452915c53e04100200400505c3b50c98850a836601a3611e53bd03d8da02a05800836519435f2ed2c10493c100505d00636314d00900036900e0070072b90152bb01e2b70232b50222b302510b020c1b00f05f01dbc50187d51f17d11d17ef1a07cf1ce7cd1cd7e51a67c91cc7c71c57c51a17c11ba7bf1a47bd1b800057f3b61b71070b405a05c01226305d2650db2610a925f09e25d0c179703a7950b394414b94213041417f41701f2be0100ae05853a0e52bd1890b113f2c10490090001bb0025e70d65d10605cd0665cb09c5c91ad2b90152bb01e2b70232b50225e90922b302510b02053c05e26906cbc501899906f7ed1517d71f898304097f0477d11d197d05b7cf1ce26707197b0cc7cd1cd7e51a67c51a17c11ba99b06e7bf1a47bd1b889806b00057f3b63671070b405a00505c01a36714c3650c68911e38811e200200400518952506d53512a2bc0102bf05a36310535f2ed2c104936119700900036900e1bb0020070072b90152bb01e2b70232b50222b302510b020bc50187ed1517d71f87d51f17d11d17cf1ce7cd1cd7e51a67c51a17c11ba7bf1a47bd1b86e21e16d206300057f3b61b51070b405a05a0217f102699f0d159703c5ed04a8f31099490e154116154441f00200400505c8a02cc36401a36705a6f241e5280cb3be0093bd03d41417f8da02a0ae05805800836310535f2ed3bb2eb0b113f3b92ea3b52e83c100505d00636119700900036900e0070075d106057b02d5cd0665770285cb09c57502e5c91ad56f07a56d07b5e909256304b26906cc1b00f05f01dbc50189830407d51f197f0477d11d197d05b7cf1ce26707197b0cc7c91cc7c71c599b06e7bd1b86e21e141701f00057f3b62bf1b51070b405a05a1d489905e53d14b94503a79605d2620122650db2610a925f09e25d0c17950b39421300ae05853a0e50b113f0090005e70d65d10605cd0665cb09c5c91ad5e909226906cbc501899906f98304097f04797d05b26707197b0cc99b06e0004153651070b400505c0122610a925f09e25d0c12650ea26305d7950b379703a94213094414b53a0e553c05e00400400315c5280cb3be00941417f3bb2eb3b92ea41701f57b02d57702857502e56f07a56d07b56304b2be0102bd05a3bd03d3b50c98da02a0ae0580580080b113f2c10493c100505d0060090000070075e70d65d10605cd0665cb09c5c91ad2b90152bb01e2b70232b50225e90922b302510b02026906cc1b00f05f01dbc501899906f9830407d51f197f0477d11d197d05b7cf1ce26707197b0cc7cd1cd7e51a67c91cc7c71c57c51a17c11ba99b06e7bf1a47bd1b889806b89014c8850a80006e357f3b63671070b405a05a0040051890031e30090001bb00200700753512abc50187ed151,
0x10d15d60f498305f97f0800b104699e0bc5d41ec9880e810401610b0455f00d50090001bb00200700726701926906c107009bc50181b904c7d40367d00320004162b90b400e00d1b32dc1b12481b70b61b50636d12476d30a400400400300e52506d5232d82bc0102bf0177ed1517d51f17d31d87d11d17cf1ce05a0092c10490090001bb0020070072b90152bb01e2b70232b50222b302510b020c1b00fbc50181b904c7cd1cd7e51a67c51a17c11ba7bf1a47bd1b80001070b40090f057702857b02d59307c57502e000c1a7ec7d47d07ce2bf05b01704136314d53f0d41b601a7ef1a01b500ebc50180002bd1070b400300e04136314d1b601a1b500e00200400518953f0d42bc0102bf2465784207262db20600320f15320d10c20b0cd2091a38d42d97d71f83b60090580082c104921300105d0062110ab0090001bb0020070072b90152bb01e2b70232b50222b302510b020c1b00f05f01dbc50187ed1517d31d87d11d17ef1a07cf1ce7cd1cd7e51a67c51a17c11ba7bf1a47bd1b80001070b405a00918679e0bd5f11c952409136706b89905e53d14b94503a79605d2620122610a925f09e94c2da25d0fc7950b35440092651ac78203194213041417f4170689300565d41b40ae0580b113f9860175e70d65c91ad5c10703b92ea3bb2eb56f07a56d07b7d902457f01f99906f5d10609830405cd06697f0475cb09c97d05b97b0cc7c91cc7c71c59731505e909299b06e56304b57702857b02d57502e2be01053a0e52bd1890040040030210580082c104905d0060090001bb0020070072b90152bb01e2b70232b50222b302510b02026906cc1b00f05f01dbc50187ed1517d71f87d51f17d11d17cf1ce2670717cd1cd7e51a67c51a17c11ba7bf1a47bd1b80003b61070b405a00904136314d1b601a1b500e53f0d42bc0102bf0212c10492b90152bb01e2b70232b50222b302510b020bc50187ef1a07cd1cd7e51a67c51a17c11ba7bf1a47bd1b80003b61070b405a00302126235f2ed1b000d1b32606c025b0090001bb002bc50181b904c0002bd1b61b40b400301a01a36714c3650c68911e336900e8811e253512a3631053611976e21e135f2ed00900052506dbc50187d51f17e51a66d20630002bd1b51070b400300e18679e0bd5f11c92620125241e226116f25f19b8800c620c00336401a2091463631056d20631b400d1b702b20f1662071413611241b31373bf10920b0338f203c7440345960267f00213670a888415c1b109d6d615b8a02246f21363b52e899f0d15ed04a9490e154116194c2da52812954400941417f25d0fc4170687820319300562651ac0ae0585d41b405800835f2ed3bb2eb0b113f3b92ea98601721300105d0062110ab00900036900e1bb0025d106057b02d5cd0665770285cb09c57502e5c91ad56f07a56d07b5c10705e909256304b7d902426906cc1b00f05f01dbc50181b904c9830407d51f197f0477d11d197d05b7cf1ce26707197b0cc7c91cc7c71c597315099b06e7bd1b857f01f0003b62bf1070b405a00302119436401a35f2ed36314d00900036900ebc50180003663601b70b402b0dd20c00320b19174112d7392418ee07d8e61e83bc0092070e720f1663bf0a62090a18f604374808c59a0547f402b9a315a58b1905f105794d12841417f0ae0580b113f3b52e83c10052130012110ab59307c5d10605cd0665cb09c5c91ad5e909256304b26906cc1b00f05f01d7ed15198304097f04797d05b26707197b0cc7e51a699b06e7bd1b80005444163ba3b83b62bf1070b405900917f41706241512894c0575f015a9a202b7f505459b0438f70a63be0093bd03d3bb2eb3b92ea3b52e857b02d57702857502e56f07a56d07b56304b2be0102bd26054513600200400501f6f31371b200d1b705c1b10641b505a8da02a0ae0580580080b113f2c10493c100505d0060090001bb0020070075d10605cd0665cb09c5c91ad2b90152bb01e2b70232b50225e90922b302510b02026906cc1b00f05f01dbc50181b904c9830407d51f197f0477d11d197d05b7cf1ce26707197b0cc7cd1cd7e51a67c91cc7c71c57c51a17c11ba99b06e7bf1a47bd1b800057f3b61070b405a01f0db26401225d0c12630832610a925f09e77b042,
0x101926906c2be00a107009bc50180000b405b0020b720c0032070f93bf06520904e7250515770287d108097e0665cc0429281475200986ce0751b200d1b109d20b16405a00c6d61251b70b61b506351f1748850a86d30a49270773660915251c95cb09c5d106098305f97d09b7d402d77807874e1177ce02e57a00e0040040031615441285281295400e120f1ea41417f41700b77a0832620122650e325f02725d03994804a7840e279e01494c0579300562611a80ae0580b10175ec0d15d60f499e0bc5d41ec9880e810401610b0452110ab2130015f00d50090001bb00200700705f01dc1b00f26701926906c2be00a107009bc50181b904c0005750b400b0e920600320d1442091463bf16a59307c7ed08e99a0925e803a1b400d94414b1b109d53c05e6d61251b711a1b307589806b8850a86cf0983661135211479290425cd06697f0807d002857600e72908120b16405a00c51f17492707700400420f1ea79605d77a0837780780031612620125400e12650e394804a5281297840e25cb09c5ec0d19300565960265802e15d60f457e02497d09b2611a899e0bc5d41ec7f00357da1fb9880e87d802c25f02725d03910401654412879e01494c05710b04554a07641417f0ae0582130017ce02e2110ab5f00d55a003f0090001bb00200700741700b0b1017c1b00f26701926906c2be00a05f01d107009bc50181b904c00057a5750b400e01141318341118040f0c440d0ae40b01c26401226307877906141517492706a25f19b26116f25d18120c0032090ca20b03320f0502070ac74a0c874403472c04f5cb09c59c0c759602657e02497d09b7f603e7f00357d802c10401651e00c05800810b04521300105d0067ce02e2110ab05b0725f00d5c1b00f26701926906c2be00a05f01d10700941700b0005750b40b10171485240a43be0e96d20631b400d1b32dc1b70fe1b12486d12475232e092b2df5cf1b09811d27d22465782de7262db8d70de6cd0ec20600320d0b720904e72505120b16405a00c51f1740b106192707720f1ea77c2dd7780782620122611fa79a0520040040031615400e12650e394804a5281297840e25cb09c5ec0d19300565d60f497d09b99e0bc5d41ec9880e825f02725d03910401654412879e01494c05710b04541417f2130017ce02e2110ab5f00d50090001bb00200700741700bc1b00f26701926906c2be00a05f01d107009bc50181b904c00057a5765750b40af00e2c68d02c53be0302090ca74a0c83b71f059c0c759602657e0247f603e7f00357d802c10401605800810b04505d0062110ab5f00d5c1b00f2be00a05f01d10700900057551e0b405a00c0122650e325f02725d0392630787840e279e0147790772611a80ae0580b106a9260385cb09c5d60f497d09b9880e810401610b0457ce02e5f00d526701926906c2be00a1070090005754170b400b02957a01792d25757703757503841600e92904292707777a0837780782620122650e325f02725d0397840e279e01479a0522611a80ae0580b10465d106098305f7d40365cd06697f0807d00325cb09c97d09b7ce0482b80102b500c2b700b2b300a5ec0d15d60f499e0bc7f603e5d41ec7f00359880e87d802c1040162c10492bb25810b0455f00d52bd04426701926906c1070090002be0b400a09136710b0040040031615401095280cb58b12f5440a673912e3be03020c0032090a13b70e674808c8da02a8f203c8f604359a06220f0502070ac72c04f57e06820b0337440345960555251b505800805b0f059302f94503a79605d26201225f02725d0392650e379e01494c0579300567840e294804a5e904d5d10602611a80ae05898305f41600e0b10467d40362b80105ec0d12b500c2b700b5d60f42b300a99e0bc7f603e5d41ec7f00359880e87d802c1040162c10492bb25810b04521300105d0062110ab5f00d52bd044009000007007c1b00f26701926906c05f01d107009bc501800057a5765742be0b401700d1b30751b109d6cf0986d61255211478850a81b70b61b50639290423660916d30a477a08300400426201200316125f02725d0392650e35400e15281295441285251c979e01494c0579300567840e294804a41417f5d10605cd0662611a80ae0585ec,
0x11ed3b92e68be1ee71115750d10a2bc0102bf04b56216005f1112680123c100505d0062650fb26313c26113b25f11625d0f6c1b2f77660902c10492b90152bb01e2b70232b50222b30255b901310b0207cd1cd7e51a67c51a17c11ba7bf1a496b15e7bd1b80b400000026620d1070030455f00d510a01600010610400212f58a10b73912e59302f36609120c00394503a5440a62090ca20b03320f0502070ac00400479605d8f604374a0c874403472c04f00318b2620122650e325f02725d0395e904d59a05459c0c759602657e0243be1727840e279e01441617f0090007f40737f603e7f00357d802c2bd04446b1310580080072e52611a80ae058bc50185d60f49880e810401610b0455f00d51070092110ab05f01d21300105d006c1b00f26701926906c2be00a05b00241500b52500d0b10070000b400018125c01225f19b26116f4170592bb25826500726300c59210b58b12f73912e36609120c0035440a62090ca20b03320f0502070ac8f604374a0c874403472c04f00400459a05459c0c759602657e02400318b7f40737f603e7f00357d802c1040162c104910b0453be1720580080090005f00d52bd0442110ab21300105d00646b1310072e5bc501810700905f01dc1b00f26701926906c2be00a05b00241500b52500d0000b40b10070605d01739831ca20c0032090ca20b03320f0502070ac74a0c874403472c04f59a05459c0c759602657e0247f40737f603e7f00357d802c10401610b0453be1720580085f00d52bd0445a003f2110ab21300105d00646b13110700905f01dc1b00f2670192be00a05b00241500bbc50180005250b400d0605d01739831ca52409136710b59305941601100400400700741318341118040f0c440d0ae40b01c58b12f73912e20c0035440a62090ca20b03320f0502070ac8f604374a0c874403472c04f59a05459c0c759602657e02400318b7f40737f603e7f00357d802c1040162c10492bb25810b0453be1720580085f00d52bd0445a003f2110ab21300105d00646b13100900010700905f01dc1b00f2670192be00a05b00241500bbc50180002650b40b10070605d01739831ca52409136710b59307c7ed08e99a0925e80957960ea26401225d18125f19b26116f4172e49421305912e353a0e573f2e20040045440a600318b3be0303b71f026300c0b00580af00b58b12f73912e20c0032090ca20b03320f0502070ac8f604374a0c874403472c04f59a05459c0c759602657e0247f40737f603e7f00357d802c10401605800810b0452110ab21300105d0065f00d55a003f00900000700705f01dc1b00f26701926906c2be00a05b002107009bc50180004150b400b0605d01739831ca52409136710b00400458b12f00318b5440a673912e3be03020c0032090ca20b03320f0502070ac8f604374a0c874403472c04f3b71f059307c59a05459c0c759602657e0247ed08e7f40737f603e7f00357d802c10401605800810b04599a0922110ab21300105d0065f00d55a003f0090000070075e809505f01dc1b00f2be00a05b002107009bc501879605d0002630b40b100c42226201226116f4172e494213053a0e50040045912e300318b73f2e23be03020c0032090ca20b0332650e320f0502070ac74a0c87440347840e272c04f3b71f059c0c75960265d60f457e0247f603e7f00359880e87d802c25f02725d03910401605800879e01410b0452110ab21300105d0065f00d500900000700705f01dc1b00f26701926906c2be00a05b002107009bc50180004150b40af00b16a3be14659307c7ed08e99a0925e803a94414b1b400d53c05e1b12481b711a1b307589806b6d12476cf0983661135232e052114792b2df9290425cf1b05cd0669811d297f0807d22467d00280040040031615782de5760515400e172642172404e94804a20800320d0dc20707f20b16420f1ea5441285281295ec0d15802e172308d77c2dd77a08341417f41705394c05793005699e0bc7da1fb1bb00257500b1b904c79605d2620122650e325f02725d0397840e279e0142611a80ae0580b10725960265d60f457e0245d41ec7f00359880e87d802c10401610b04554a0762110ab2130015f00d55a003f00900000700705f01dc1b00f267,
0x124e7101ee20f17e8bf2e63b80052110ab05f11156216026801221300105d0062650fb26313c26113b25f11625d0f6c1b2f77660902c10492b90152bb01e2b70232b50222b30255b901310b0207cd1cd7e51a67c51a17c11ba7bf1a496b15e7bd1b810600210500720d0032670040b40000000001ed8be1ee71124d50d10a2bc0102bf04b05f1115621602680123c100505d0062650fb26313c26113b25f11625d0f6c1b2f77660902c10492b90152bb01e2b70232b50222b30255b901310b0207cd1cd7e51a67c51a17c11ba7bf1a496b15e7bd1b81060021050072670040b40000003b80050e02bf04b5621607660905b901396b15e7bd1b810603f5a11d32680122650c325d0d27a50822630d72610c225f0b47850d35f60d878303b5d60f49a80795d41ec9880e82670040b400000010500707654b0b5bc501b0090ee7a50825f60d89a80791040021070710b40000002670040122691d32650c325d0d27a50822630d72610c225f0b47850d35f60d878303b5d60f49a80795d41ec9880e85a003f1040021070030b400000026620d003]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4227907584 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4227907584) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4227907584 12 c_Sw_m5s4_4227907584 (by decide +kernel)

theorem lb_m5s4_4227907584 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4227907584 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4227907584 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4227907584

def f_m5s3_4292905088 (x : Fin 5 → Bool) : Bool := (4292905088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4292905088 : List ℕ := [0x162370000044b258a000000000007080000000000000000000000000000000000059c0000000000000000000000000000000000000000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000938000000000000000000000000000000000004a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009480000000000000000000000000000000000000000000000000000000000000000000000000000008ac500000000000000898000000000000000000000000000000000000000000000000000000000000000000000000000000000000000850011c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e80000000000000000000000000000000000000000548f80000000025e00000017f2000000013100000000000000000000000000000001b6009b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000097000000000000000000000000000002da5e00002660000000000090800000000000000000000000000000000000000000045800013500000000000000ae239b4d00000000000000080000000994c0000000000000000000000000000000000000000000000000000000aa00000000000000000000000000000000000000000000000000000000000000108191d034190c05c2c008580146a2509b8da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017800300c072000000000000000000000000000a500002ee00000029b4f005da980000000000000000000000000000000000000000000000000000000000000000000000000000002b600000000000000000000000000000000000000000000000000000000a80000000000000000000000000a980000715c8000000000000078000000000000000000000000000000000000000000000005d4be5a5db0672000000000005c0bc0000000000000330009600000000000000000000000000000002c8e4000000000000000000000000000000000000000055098424f275380000000011a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab2deaa0000000000000000014ba0800ca000000001190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052801189f000000000000000000001a0000000000000045c00000000000000000001440000000000050c00b1578028ed19eada7e0000000000000000000000000000000000000028800000000000000000000000000002ae00a0000a09a0716426070e828081e,
0x1000000000000000000002980000000000000af002e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015d00000000000000000000000000000000000000000000000000000000526a20000000000000000000000000004fb98000000000010116000000000001e40000000000000000000000000000000000000000000000046b90029c0000000b85b000000000630aed0000000000000000080e0000000000000000000000000000000000000295980000000000000000000000000000000000000000000000029768021e00000020e000000000008e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048c000000000ee00000000000000000000a10000000000000000248000000928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000950019c000000000000000000000000000000000000000000000cf0000000000047800000000000000000000000000000000000001460000000730000000000000225450018c0000001da22000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000000000006477000000000001600046490008d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000001e600000000000000000000000014f60002a800000000000005d48800c00000000f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b80000001fc000000000000000000000000000000000000000000000000000000006c0000000000000000000000000000000000000000000b88e0016f00001ee000000076000000000f9000000000000000000000000000000000000000000000000000000b8054016e7ebe00000000004c0000000000000000000019800000000001ec0000000000000000000000000000022800000000000000000002c800000000000003d00000b1800000000000000079000456bb50000000000000000000020d058240e040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096b7c00009e31c000000000000000000000000000000000000000000000000000000000000000000000000000000375bc0000002b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4210008500000000000000000000000000096002be0041000000000000000000000000000000000000000000000000000000000000095d648e81005680000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001525aab800000000000000000000000000000000000000000000000000000000000036968ac0000000000000000000000000000000000000000000000000000000000000b3568000000000000000000000000000000000000000000000000000000000000558000000000000000000000000000000000000000000000000000000000000848000000000b400000000000000043400a4381bc00000000000007f8000000000000000000013f0080a5d2c93480000000000000000000000000000000000000000000000000000000000000000dcd86b351a4d07e3e9f0f67a6cb3596cc9db2a707f614e800000000000006b355a8d36900000000000000008e46c00fb7d3f00a00003a46898088240000740340c0300001d6831207000007600400430000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000001080000000000082000000000000000000004300000000000000000000000000000000004c800000000000000000000000000000003100000000000000000000000001b00000000016000000000000000000000c20000001ce0200001cce50580000000009c000000000000000390880000000009200001c68f00001c40877bc1e24d000000000000023e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228000000048ea000000000000000000005400001610000000001e2f800000000000004ab0c00000000000000000000000000000004380000000000000000000000000000000000000000000000000000000136000000000000000000000000000000000000000000000000000000000000090d700000000000000000000000016c00002c400000006a5d0000000001b0024c0000000000000000000000000000000000006200000005800000ce0000000402e00000000025050ac00000000000000a000000000000000000000000000000000000001650014c00000000000004a000000000000000000244000000000001f75000543d87000010c0000000a0270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017b69003200000002204a00,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4292905088 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4292905088

def c_Sw_m5s3_4292905088 : List ℕ := [0x10aa00d2fb0812ff0462fd0806fc07f6f405b2f907e05600305d04505902a2f70c15a40c05a202e1a80e31a70aa30300c05b00298703300093247145d45a4554523002ab1b01550050aa0bf35402c41d0be2040122070962030192010181ff0171fd0161fb0156150bd5ea01e0b00090ab0110ad02976b00e73a0214770bc4460285c60bb59704b1ae0061ad0701ab0ba5ad04e5a504505c0e37640b935608f1b30059870334ca00b4c404049b0072090100af0087f00009db0e100047145d45a4554523001b01a81a60e300d2ff07d2fd07c2fb07b2f907a2f70791ae0061ab0e31ad0e430300c1b300598703300045d45a4554523001b01a81a605c0e300305907805705a5aa0775a505905b00298703300045a4551ad05c0e411505600305902a5ad0b85a20b705b00298703300045d4521ab05c0e31142aa0582a91132a71126a011169f1103ff00f5f70130ac0090ab0740b105761b0395f80564230764ca00b4a80014a700a0af0087f00009db0e100057254f4012ac2a42a22050030af01d0030760050755730b654e0b515401c1530af0090725500ae15b0b41590b31570b230110f6e710e44702173b10d3ff00f3f90545f70555f105274602574004445202a44c05115d02300701b0580033f207393300405702447600e4220394000222040125c702f5a202e59c0b176a01161a0745f802d2070962030192010181ff0171fd0161fb01535608f05b0029870334ca00b4a80014a700a4a104349b0072090107f00009db0e10005eb1b01a90ab05c0ae0af00201d00701b3f20739330042040120050532070962030192010181ff0171fd0161fb01554805054304f2090109db0e10005eb3f81530080af0ae15201c1550b000055015c15a1581560ae0543f80535f105200401d7400440090720030af44c0515500ae54805054304f05800315201c05702415b0ad1570ac1590ab1550aa15d02300701b47600e40002293300476a0115f802d5c703859c07135608f05b0029870334ca00b4a80014a10437f00009db0e10003f33002051b01a70ab05c0e20a941f0a835402c2040122070962030192010181ff0171fd0161fb0156170a75ea01e0b00090ab0340ad0297660a675103773a0214720a545d04e4460285c30a45ac0705970411ac0061af10c1ab0a31a906f1a706e35608f1b30059870334c60204b001a49b0072090100af0087f00009db0e10002fe2fc2fa2f82f61b005d09910b5d410a05c0369870330004854313011b10970361b00063000921af0a21ad0a11ab0a01a906d1a706c72509f5d504d48510905800305709505d10844610762904c0b009e35608f1b300505b0029870334d80427f00009db0e10005eb20709600d3010362ff06b2fd06a2fb0692f90682f70671b00061af04b1ad0411ab09d1a909c1a709b59610630300c1b300598703300044705c0570951052fe00d2fd1042fb1032f91022f710130300c98703300072430009209934d09234f0953510963531003550ff34b08f2060fe9870333590979db0e100035608f0122030192010181ff0171fd0161fb0155ea01e0b00090ad09a75a0fd0ab01f7490fc3520993550fb3510e534f0e434d0e334b0e23570fa2070f92050049320334bb0984a800149b0073590972090100af0087f00009db0e10009870330122030192010181ff0171fd0161fb0155ea01e0b00090ad03574e0f80ab01f7490f72050049320332070964af02b4a800149b0072090100af0087f00009db0e10009873510e50122030192010181ff0171fd0161fb0155ea01e0b00090ab0347510f60ad0277440f52050049320332070954b001a4a502649b0072090100af0087f00009db0e100098734f0e40122030192010181ff0171fd0161fb0155ea01e0b00090ab0947650f40ad09373e0f32050049320332070924c404049f09149b0072090100af0087f00009db0e100098734d0e30122030192010181ff0171fd0161fb0155ea01e0b00090ab01176b0f20ad09073c0f120500493203320708f4ca00b49d08e49b0072090100af0087f00009db0e100098734b0e20f07ed0ef7ef0ee3f20ed4460ec0060eb05a0ea7f100749a0e99320339860e80ae0e77f30e67eb0e57e90e47e70e37e50e27e30e10009db0e1,
0x105d06961603b5f802d30101959c07115d02300701b93300420401035608f4c60204a80014a10437f00009db0e10001b01a70ab05906b14d6f50462fe00d2fd0d85a50591ac0061af14c1a714b2f70163010194540140580032f90152fb01205d06974801f05706235608f30300c1b300505b0029870334a80017f00009db0e10005c01b01aa1a80ab06a0bb1ae0061ad0701ab0a31a706e1a906f5c70bc5ad04e2f701647600e45c0374540142f90152fb01276a01175003474801f35608f1b30059870334ca00b4b001a4a80017f00009db0e10001b00ab05d0690061a902f1a70381af05e1ad0595c60245a405a47600e45401476a01174801f35608f1b30059870334ca00b4a80017f00009db0e10001b01aa0ab0570620cd00401d00906200304856f14a55c14954f0d015804515b0693ff01940d06a41e03d61603b00701b9330042040104c60207f00009db0e10003010ab0590191487001474610d77550d660403e20401035608f4b50307f00009db0e100040d3010ab05906a14654e0620080d52aa0582a90d42a70d32a50d22a30d12ad0829330042040100003fe15b0ab06914500401d00314455214355114200906254f0d000701b9330042040100004024013fe15906801c1530641570cf56e0485580ce00201715501841e03d40805d40002261603b60005c5f802d15d0239330042040104c60204b001a4a80017f00009db0e100040c3fe15a1580ab0450c56f20c34530257470555f600f20401035608f4a700a7f00009db0e10003ff3010ab0590190725500b020401000040115501814156e14041e03d61603b0aa0090ad03c5ea0313f206354313f00801d00507515601c15313e54e0170b10575f805615d02300701b9330042040104c60204a800149b0070af0087f00009db0e100040c4013fe15a15815400201713d15201c15713c55d0cd00401d00906215d02300701b93300420401000054e40c3fe15a1581540020170c705800305d06f5c702f1a80061a70121ab01771713b05707f6fd0812f701647600e45c03745401476a01175003474801f2f90151af07b1ad0cc35608f1b300505b0029870334ca00b4b001a4a80017f00009db0e10002fb1b00ab01204505c13a5a40ba9870330004552fb1ab01713905d0455a41381a60061ab1371a90c11af0791ad0cb1b30059870330004552f71b00160c05a504505c07e1a80061a70122f70c40570877170c647600e45401476a01174801f1af07a1ad0ca1ab0c96f20c835608f1b30059870334ca00b4a80017f00009db0e10002f91b00ab0150030590c705d06e5c703805b0029870330007164772f61a70560121366110860ac0090ab02d5f91352020122010191ff0181fd0171fb01620709e0b101e5eb01535608f4c10854a800149b0072090100af0087f00009db0e10002040101345fb0610ac0090ab02d5f91334ab0604a80010af0087f00009db0e10002010b001913260005c0aa0090ad0135f61314b001a4a700a0af0087f00009db0e10001ff0b00180c26151300aa0090ad0135f612f4c40404a700a0af0087f00009db0e10001fd0b001712e61603b0aa0090ad04760412d4c60204b50300af0087f00009db0e10001fb0b00160962060122030192010181ff0171fd0161fb0152090109db0e10005eb20401506b2fe00d2fd06a2fb0692f90682f706730300c9870330003001b10670061ab05f1a902f1a70381af05e5c60245a405a1ad0e405600305d0992f90c671612c1b10972fb0816fc12b2ff0466f412a2fd08470108340d1290590c52f70c46f20c33000aa6ad1282aa0582a91272a712645b03a74f1256bc1244841236c21224701215fe12041c11f77811e42203961a07476409440611d43011c45302547600e45c03740805d45401474705576a0116140c275003460005c74801f0aa0090ad0135f600f3fe07500401d0030af2a511b2a311a5801195730b656d11855d11755611654e0b50090720b10572ad08200701b5f805693300435608f1b300505b0029870334d80424ca00b4c40404b001a4af02b4a80014a700a0af0087f00009db0e100055140120515507200d2ff06b2fd06a2fb0692f90682f70671b00aa30300c98703300093247145d45a4554523002ab155005,
0x11b300505b0029870334ca00b4a502649f09149d08e49b0077f00009db0e10004011580ad00b08d43008c62904c35402c0b00090ad04977808b74602548404d45202a0580030570245d406d5c702f5a202e0ab01120401035608f05b0029870334d80424a700a0af0087f00009db0e100047744a1a905c01c08d43008c62904c35402c0b00090ad02777808b74403248404d45003f0580030570245d406c5c70385a004a0ab01120401035608f05b0029870334d80424a50260af0087f00009db0e10004774481a705c0180cf15601c5580ce15306440805d56e04860016141e03d75103761616000201745d07f76715f40d03e6fd15e47315d0560030590786050471550182fe00d2fd0d82fb0cc2f90ca2f70cb5c30a45aa07705d02815b01945b03a3ff00f4470213f303174f03530101b5f701373b0295eb03c59704115d02393300420401035608f30300c05b0029870334c60204b50304b001a4af02b4a700a49b0077f00009db0e10004011ad1580ad01709d1aa0061a909c1a709b1ad0415960284470211b10121af01d73b02935608f1b300598703349b0077f00009db0e10004770ad05d01f07d2fe00d2fd07c2fb07b2f907a2f707905d02859704b44702130101b73b02935608f30300c98703349b0077f00009db0e10001af0ad01d0de71608747600e76a08961b0394230151590684000225f806674901445505a05600305915c46715b5b615a75b09a05d0285a505e59704b1ae01b15b01940308a3ff00f4470213f30315fb0615f701373b0295eb03c20401035608f05b0029870334ca00b4bb0984ab0604a80014a700a49b0077f00009db0e10003010ad01b01b15906840001d40308a3ff00f5fb0615f70132040104ab0604a700a7f00009db0e10003011ae0ad01b0061a902e1ab0651a704a5a302a5a103f1ad0e405800305d0992ff0dd70d0dc4190da2fd0842f91596110862fb0886f30db70108305705b6f51582f701645401440d03e45b03a4530253ff00f4510327480666050471b101274f0357470495f70137450275f902220401035608f1b300505b0029870334c10854b50304af02b4a80014a700a4a50267f00009db0e10004003011ae0ad01d0061a902e1ad0771ab0651a704a5a302a5ab0785a103f05800305d0992f71572f90c805708747600e76a0897170de61b0392fd0842ff0dd2fb08842301570108370d0dc6f30db15b01940d03e45b03a4190da4530253ff00f4510323f30316050471b101274f0356110867470495f70137450275eb03c20401035608f1b300505b0029870334ca00b4c10854b50304af02b4a700a4a502649b0077f00009db0e10004013011ae1580ad01b0d52aa0580090632a90d42a70d32a50d22a30d15431562ad0829330042040100003f215b01915515601c15315457207600201740d03e3ff00f1550186050475f701315d0239330042040104b50304a700a7f00009db0e100042340115a1580ad01506730103605d0285971534470213f303173b0295eb03c20401035608f98703349b0077f00009db0e10001b10ad0121525ad04e05c0363000671b001145c03775003440805d60005c20401035608f9870334b001a7f00009db0e10000ab0110d660403e40c0457540d715b1514601503ff00f5f70551590d93010195b014f74602545202a5a20b705800305d0690570245c705f1aa01247600e76a01193300420401035608f05b0029870334ca00b4b50304a700a7f00009db0e10001b00ab0110543f80535f105200401d54805000906354304f74004444c05100304856f06415201c15b0b41590b31570b23f30315eb0ae59c0b13010190580030570245c702f1a801241e03d61603b1550184000225f802d47600e05d06976a01115d02300701b93300420401035608f05b0029870334ca00b4c60204a80014a10437f00009db0e10001b01aa0ab01200d2ff07d2fd07c1ae0061a706b1ad14e2f90152fb0123010190580030570625c006a2f701645401474801f05d06935608f30300c1b300505b0029870334a80017f00009db0e10001b01aa1a80ab01201d00304800505300906356f06454805054304f15201c15b0ad3f30e21590ab1570ac3f90545f105215501874004441e03d40002244c051,
0x10061a71761a91751ab0b81b11741af05e1ad0595c20a55c01735ac1725a417105c0024730a64710b945d17045516f7670a97650bf75116e74916d41f0a841d0be40916c4010566170a76150bd60116b5f905735402c0b00090ad0040ab01120401035608f1b30059870334c60204c40404b001a4a80010af0087f00009db0e100000009505600244616a73a1693f207335402c5ea01e0b00090ad0040ab01120401035608f49b0070af0087f00009db0e100005c0020361b00061af0a21ad0a11ab0a01a906d1a706c3000925d504d72509f05800348508b77908c43108d62904c35402c0b00090ad0040ab01120401035608f1b300505b0029870334d80420af0087f00009db0e100005c05600206815800b4000225f806674901440308a4550043ff00f5fb06105d00c5f701320401035608f4ab0604a80014a700a7f00009db0e10000ad0040411ac0061ab05f1a902f1a70385960285c61684470211b10121af01d47701f73b02935608f1b300598703349b0077f00009db0e10000ad05d00c0e41ac0061a704a1a902e45b03a5a103f5a302a4530254510321ab00474f03505800305700c7470497450272f70161b10121af01d35608f1b300505b0029870334af02b4a700a4a50267f00009db0e10004550ad05c0040882fa00d6f31672f907e5a202e1a80061a700e2ff0462fd08030101b6f405b1ad0e41ab00445b03a4530252f70161b101274f0351af01d74704935608f30300c1b30059870334af02b4a700a7f00009db0e10004550ad05c05700c1666ed1652f800d2fb0e044d0446f10df74116459c07145103230101b7450275a004a35608f30300c9870334a50264a10437f00009db0e10002fe2fc2f61a70ad05700e00d2ff0462fd0806f405b4540147480665f902240100b1590d92f90c92fb0e06f10df05600305903f5a00654510321b101230101b74502793300420401035608f30300c05b0029870334a80014a50267f00009db0e10002f61ab0ad05c00402405600305903f5c705f5a00651aa0061a70181a901c05d01f47600e76a08961b03942301515b01944b1634491623f303173f09373d0905eb03c1ad0174510321b10121af01d74502720401035608f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4292905088 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4292905088) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4292905088 12 c_Sw_m5s3_4292905088 (by decide +kernel)

theorem lb_m5s3_4292905088 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4292905088 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4292905088 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4292905088

def f_m5s3_4293953664 (x : Fin 5 → Bool) : Bool := (4293953664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s3_4293953664 : List ℕ := [0x1000000000000000000bfbac0000530000000ce0033f9e000000000000000000000000000001fc0000002040000002940000000014e0000002411f8f4763800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000238000000000000000000000000000000000000000000000000046001880000b9800000000000000000000000064800000000000000000000000000000000000000000000000000000000000000000000000000000055000000000000007e000000000005ac00000000001990000000002914470371b00000009a800000000002b8000000000000000000000000001580000305980000000006f2880000000017abc5d80000009480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c00000000000000000000000000000000000000000000000000000000000000000000000000000000254000006c000000395c80000002e800b48000000000000000000000000000000000000012c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004900001c6000000000002b000000000364000000000c000005a00000000000000000000000000000000598002a2c4f274e27037800000036800000000000000000000ba000000000000000000003d80000006c000000000002be000000000000000000000059800000000000000000045650000000006b80001252c9a07c4f180bc5c00990031084c8a0c0000000000000000000000000000000000000000000000000000000000000000000c28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016a0000225a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c800000000000013c0031c000000000000000002c20000000000000000000000000a686410026200000018ac49c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ba4923912ca4200000032b44c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050cc20000000000000000000000000000000000000000002a6d6005086a0000000017200000016fb75dada0000000000071000000000000000000000000000000000000000000000000000000000000000000000000559314100002e000003200000005f000007300000000000000000f170ee733b00000007ab1800000000000004d00000003a0000000000000000ac80000df51800f80000003280013802a4d5be9a96eb112818201207010280d,
0x10000000000000000000000000000000000000000000000000000000000000000000000b4000011400000000000000000000000000000000000000000000000003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031f3b0000000000021c00000000000000064ec0000000000000000000000000000c300001112b960010032003080000004e80000000000000003cc000000000000000003400000000000000000000000000000000000000000000000000000000000000000000000008b8100000000046a360000000000049000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114000000000000000000000000000000000000000000000000000000000000000000000002a80000110000000000d800000000000005d400000000000000000000000000000000051f0f6a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015700001ec00a2802f54b00000000055d1ae20000000000000001df6c00000000000003360000000001c4f802aada6db9cd600000000000001ba6e0000000000000001e15b0000000000000000750000000000000000000056800000000000f40000000002f0000000cd0004c0050800009981ae8000000000d200000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033000000000a54321200000000000000000000000000000000000000000000000678000000000000000000000000000022a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001080000000021e000000054000000000000000000005200000000044000008400000000000000000000000009f074007d1d8ea1d0b83800693fa0000000086c280000790000000000000000000032e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000011800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000660000000005219a00000000000000000000000000000000000000a4bb552000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006580000004a8000000000000000000000000003b000a8000000000ce8000000d080000006525ca872984be5c00,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbde00000000000000000000000000000000000000000000000000000000000003a1d200000000000000000000000000000000000000000000000000000000000027a00000000000000000186006431b8b0000000000000000000000000000000250dd000000055268f0000000000013499a14ceb6000000000000022e000000000000000000003246232af572b5580000000000000000000000000000000000000000000000000000000000000005033195208f4700182c05faf800d469b48018cc563b12000000000000000140dca8d429f79a7536987a3c9e172b82544e25140100000fe1cac01e0300001fa240884c00008001c180b000020201000840000000000000000000000000000000000000000005f8000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000100000000000070000000000000000000000009100000000088800000000000000000000000000000000000000000000000000000000001a0000000000c00000000008c000000000000000001f80500001f6fa1000000000016c0000000009600003e6ba0000000016200001f01900001ee09824160d26000000000000005200000000000000000000000000000000000000000000000000000000000000000000000000000030200000000000000000000000000000000000000000000000000000000000008200000000000000000000000000000000000000000000000000000000000024e00005ec0000000b42e0000000000070800000000000000000000000000000000000002cece000000000000022c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d400000009c480000000002c15d26000000000000018cbf9200000000000000000000000000a00001380000000622b0000000001ecd928000000000000000136f100000000000000004ccb0000000000000000af000000000590000000000000000002c600000003e000000000167f8011a5a00000003f000000000968000000000000000000000000000000000000000000000000000000000000000000000000000000000000184000000000000000000000000000000000000000000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s3_4293953664 : List ℕ := PEqualNP.Library.LRAT.unpack 9 c_Kw_m5s3_4293953664

def c_Sw_m5s3_4293953664 : List ℕ := [0x10446ba04345303345b02948402742204246e03241a01a45c04145401c74709374f09277802861a04076202c61201675004d7480300aa0030ad0565fe0554061454081445f606c3fe06d43009100400c0030af2a50b82a30b758014357314256b14155814054e0c50b10092ad00600700a5f80149330015560c700901b3560ab1b301005b0129870384d80204ca03f4c20074bd0904b00194af0174a80044a701f0af0027f00009db0f60005514012051550af0242ff0652fd0642fb08f2f908e2f708d1b00b130302398703800093246f45d45a4554523002ab1550050b100f1ff0701fd06f1fb06e2070ac20505420304c20103b5f90095ea0150b00030ad08c73a08b44608a5970b135513f74713e35303a35103974813d0ab02877902748503e05c0130570890590865d40825bf0885aa0c61a80ba1a713c3fe06d54e0c53560ab05b0129870384d80204a800449b00820900e0af0027f00009db0f600093246f45d45a4554523002ab1b01550050b10111ab0811af0c41ad0c35a50c25a20c105c0ba1b301098703800046f45d45a4554523001b01a81a60ba0876f50530580132fe0240570312fd0c02fb0bf2f90be2f70bd5a50521ae0111ad0b91ab0b03030231b301005b01298703800045d45a4554523001b01a81a605c0ba13b5ab0860580130570315a508505b01298703800045a4551ad05c0b913a0560130591395ad1385a213705b01298703800045d4521ab05c0b01363ff06c5f713569e1340ac0030ab0162a60050b100961301a2ab0512a90505f801441b06b6a006a4c20074a80044a701f0af0027f00009db0f600056a54f4012ac2a42a22050030af0b900400c0030680006925423f300800602f0bc2aa0052a90bb2a70ba0006932ac2a42a202e0052ab0bc2a90bb2a70ba6920b900400c0030682a50b82a30b754306915400d1530265450af2ad00615d00b00700a3f206793300120400f1ff02f1fd02e1fb02d2070ac20303d20104e20900e9db0f60005eb3f63f415a15815600802d00d1550691530b654206800200c15d00b00700a3f206793300120400f2070ac20303d20104e1ff02f1fd02e1fb02d00502520900e9db0f60005eb5453f415a1581560080af1331ae0111ad1321ab0841a90661a70b51b30109870380002fe2fc2fa2f82f61b005d0ae1315d503e05c04f9870380004854313011b10ad02430104f2ff0652fd0641b00111a71302fb12f2f912e2f712d1ad0831a90825d512c1ab0815a512b6f512a1af0b45bf0b346f1294851280580130570ac05d1276131266291254461244550b25f90090b00633560ab3030231b301005b0129870384d80204c20074a80047f00009db0f60005eb2070ac1231ae0111ad1221ab1211a71201b104f3000242ff11f2fd11e2fb11d2f911c2f711b1a90b159611a6e61193030231b301098703800044705c0570ac0b034b0ab34d0ac34f0ad3510ae3531183551172061169870383590af9db0f60003560ab00f20303d1ff02f1fd02e1fb02d20103b5ea0150b00030ad11575a1140ab03074903a3520b03551133510fa34f0f934d0f834b0f73571122071112050019320384bb1104a800449b0083590af20900e0af0027f00009db0f600098703800f20303d20104e1ff02f1fd02e1fb02d5ea0150b00030ad06274c10f2050010ab0309320382070ae7490394ad0224a800449b00820900e0af0027f00009db0f60009873510fa00f1ff02f1fd02e1fb02d20304c20103b5ea0150b00030ab04d75110e35303a35103974810d0ad03c74610c2050019320382070ad4b00194a701f49b00820900e0af0027f00009db0f600098734f0f900f1ff02f1fd02e1fb02d20304c20103b5ea0150b00030ab02c76310b35303a35103974810a0ad03c7461092050019320382070ac4c20074a701f49b00820900e0af0027f00009db0f600098734d0f800f1ff02f1fd02e1fb02d20304c20103b5ea0150b00030ab02c7631080ad06274c10735303a3510397481062050019320382070ab4c20074ad02249b00820900e0af0027f00009db0f600098734b0f71057ed1047ef1033f210244610100610005a0ff7f100849a0fe9320389860fd0ae0fc7f30fb7eb0fa7e90f97e70f87e50f77e30f60009db0f6,
0x11ff0e220309d20109c6120166000475f802a0aa0030ad03020502f4141696b40c82070630b10155eb02d3f50a06950dd3f705d5640e154707b3560ab4c20074b00194a800449b00820900e0af0027f00009db0f60002ab15a15815615300800303d16820200f1fd0d82011671ff0d71fb0d66110e05ff0565fd05e5f304b5ed01e4c10df4af0174ad0224a304a49d01820900e7f00009db0f60002062040ad0301660ac0030ab0b760c0954bd0900af0027f00009db0f60004152050b000302f0052a70372a50362a30356a10b155101d15a00d1550695420681590de1570a215307b54605d3f61652ab0dd2a90a16940a03f41643f20675ee1635ec16200200c0090dc5ea0150b00030ad09b00502e5f902b40104e2ad00615d00b00700a93300120403d0ab0304a800449f16149d01849b0080af0027f00009db0f600074802e0052ab09f2a90db15a00d1590d454202f69302e3f20675ea0150b000300909e1570761550721530752a70372a50362a30350ad09b2ad00615d00b00700a5510da6a10d95f902b93300140104e20403d0ab0304a800449b0080af0027f00009db0f600074800502e00d15707315302654b0745450253fb07a3f502100400c5f304b5ed01e0030500ac00300901b15b01d15905b0b100915d00b00700a5500b41550895f801493300120403d0ab0304a80044a304a49d0180af0027f00009db0f600074840104e00f1fd0d820309d20109c1ff0d71fb0d65ff0565f809b5f304b5ed01e0ac0032070630b103d0ab0303560ab4af0174a80044a304a49d01820900e0af0027f00009db0f600074820403d0ac20600f20303d20104e1ff0701fd06f1fb06e5f90095ea0154a800449b00820900e7f00009db0f60007482040b103d0521ae0111a71601a90c65a40875a915f5ab0861ab0b01ad0b905801305d0ae1b301005b0129870380006f445d45a4584554522fe2fc2fa2f82f61b00560510052a70792a307715600d1530bb2a50b83f915e2ab0512a90505f115d6a006a3fd05c5f509a0ac00315905b0b10092ad00615d00b5500b41550895f80140ab0b79330014a80044a505a4a115c0af0027f00009db0f600040120515a00800305015b69d15a2a60052ad0062a304954c0990009323fc2aa2a82a41530080030bb15954815869815715200d15d00b1570780009323f82a515a1581540030b80052a70792a50782a307715600d00901b15b01d1590d51530345500b12ab0512a905056a06b1550896a006a2ad00615d00b41a01a40002b9330016120165f802a4c20074a80047f00009db0f60002050ab0030b71565581554080486000470aa0030ad0595ea0583f20985430d415800d15b0b300800c0051540b100900306a15d00b00700a5f80146a10b11570761530754b00194a800449b0080af0027f00009db0f60009325504012051540b415356a15241a01a6120160aa0030ad0595ea0583f20985431514c200749b0080af0027f00009db0f600020515b0b00090b31502a60052a514f2a314e15a00d1590b12ad00615d00b1570761530752ab0512a90500009326a15501540b114d2a60052a514c2a314b2ad0062ab0512a90500009326a11590b114a00200c00507455909754a0730004093fa1570080060af0af5500720004012051550890130590b30570315be0b45a50521ae0111ad0891ab0b034f14905d0817630323560ab1b301005b01298703800046e45d4554521b01a81a608101420400f4000961ff0701fd06f1fb06e2070ac20303d20104e3000245f90095ea0152ff0532fd0710b00036f40870ad0570580130ab02c74e02905703176303245a0b92fb0d32f90d22f70d15a50853560ab30302305b0129870384c20074af0174a800449b00820900e0af0027f00009db0f600046e45545234e1ad05c0890811aa0111af0c41ad0c35a50c25a20c11b301098703800045d4554521b01a81a605d0810881a80111a70d05be0891af0525a40311b301098703800046f4551b01ac1aa0570880111af0521a90881a70d05a40315be0890560130590cf7081481ad0b91ab0b005d0ae2f91474690ce75d0cd60c0954141462f70cc2fb0942ff0532fd0711b10ad70e0cb6fc0ca6f40c93000b16b40c82aa0052a70462a90456c2,
0x10f26f017e2aa0052a70462a90452a50616c20446ba0434510f148402742204246e03241a01a4080487450f077802861a04076202c6120166000470aa0030ad01e5f405c5ec0213fc0ef3f40252a304957306056b03454c09954402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e45401c74802e3560ab05b0129870384d80204d017d4ca03f4c20074b00194a80044a505a49d0180af0027f00009db0f600030115300f0583f20985eb05954302d0ac0030ab02a15905b55009e15b0b30b10dc5f902b00800f15d00b93300120400e4a800449b0080af0027f00009db0f600040000801500400c00300f00700a93300120400e00040000800f17c15600d1550691530b615d00b93300120400e00054315a15802d09f15a00d15917b2aa0052a907d6a70aa4070555ff0565550ee40505f5fd05e0ac0030b10541570761550721530752a70372a50362a303535507c00909e5510da6a10d90ab02a5f902b2ad00615d00b93300120400e74802e4af0174ad0224a80040af0027f00009db0f60004000050150db2a80052ab09f15a0152a70372a50362a30356a102d15902f15500f2ad00693300120400e00040000800300f08a05c04f5970ed1b00512ff0a87090ec2fd0a76f90eb05707f6f50962fb0a56f10ea2f90802f70a66eb07e6e90a430003945c0417500e946e03276217a44708b60104840917961301a41b06b3f705d45b02974f0574590a374d06245303374703c3fd05c5f509a73b08c41502f6a90a92aa0052a917856b0d55470de40505f3f50213f30585fd05e5ed01e5eb0590ac0030b10540ab02a2a70372a50362a303535507c5f902b6a102d15500f2ad00693300120400e45401c74802e3560ab9870384c20074b00194af0174ad0224a80044a701f4a505a49d01849b0080af0027f00009db0f600040015900800302f1771a60ba1a917645b02945303374f05774703c1b103093300120400e45401c74802e3560ab4af0174a701f7f00009db0f600046f45d3001590ad0390652fe0242fd0642fb08f2f908e2f708d3030239870380003001b103008a05c04f5970ed1b00512ff0a82fd0a72f90802f70a605707f2fb0a57090ec6f90eb6eb07e6e90a46f50966f10ea30003045c0417500e96010484090af3f705d5470a215601545b0294590a340505f4530333fd05c3fb07a3f502144708b3f305874f05774d0625fd05e74703c5f509a5f304b5ed01e73b08c5eb05941502f0ac0030b10540ab02a2a70372a50362a303535507c5f902b6a102d15500f00700a93300120400e45401c74802e3560ab9870384b00194af0174ad0224a80044a701f4a505a4a304a49d01849b0080af0027f00009db0f600040015a1580080030150242ff0652fd0642fb08f2f908e2f708d1b003093300120400e30302398703800045d3001570ad03003045b02945303374f05774703c1a70e81a90e793300120400e3560ab4af0174a701f7f00009db0f600045d3001b01570ad03008146f0ba45401c74802e3560ab00045d45a4523001b01a81a603001515200d2ad00615d00b93300120400e0002a62a42a215a1581561540080030150b15510e693300120400e0006a140015400302d02d5661755560c72a70372a50362a30356a10e655007220400e00040015500800300f00f2070b21ff0701fd06f1fb06e20304c20103b5f90090b003045401c35303a35103974802e3560ab4a800420900e7f00009db0f600020400e1744191736b81725681716110e02aa0052a907d6a717015400d15b16f15916e15716d15316c4070555ff0560ac0030b10540ab02a2ad00615d00b35507c5f902b93300174802e4c10df4af0174a80040af0027f00009db0f60005675574002a62a42a220500302d0030ad05e0ab0165fc05f61301a2040300b101540416b5eb02d6a416a3f50a06950a12a80052ab03d41b06b3f705d56b0345540e554707b4c20074ad02249b0080af0027f00009db0f60002ac2a62a42a215a1581561530080030150e41fc00f1fb0e31ff0e220309d20109c6120166000475f802a0aa0030ad0302070633560ab4c20074b00194a800420900e0af0027f00009db0f60002040b003000f1fd0e41fb0e3,
0x10881ad0b91ab0b005601305d0ae2fb1a005919f2ff19e2fd19d2f90802f70a66f619c1b10ad6ee19b6eb07e6e90a430001045b02974f0925fe0554060aa40219a3f70f33f51996a607d6a21986971976950a12a80052ab0a96a80f545303344f19648402746e03245c04140804874709374319577802876202c75004d6000470aa0030ad04b5f606c5f207a4300913fe06d3fa0742a70792a50782a307758019455909754e0f454a0735470a254519315600d15300f00400c00305000901b15b01d15905b5500b40b10091550895f80144000082ad00615d00b00700a93300120400e45401c74802e3560ab05b0129870384d80204c20074b00194af0174a80044a701f4a304a0af0027f00009db0f60000000101b10300003000100ba1a70e81a90e745b02974f0925fe0554060aa6a607d2a80052ab0a96a80f545303346e03245c04140804874709376202c75004d6000470aa0030ad04b5f606c5f207a3fe06d3fa0742a70792a50782a307755909754e0f454a07315600d15300f00400c00305000901b15b01d15905b5500b40b10091550895f80144000082ad00615d00b00700a93300120400e45401c74802e3560ab4c20074b00194af0174a80044a701f4a304a0af0027f00009db0f60003001b00100111ad0831ab0841a90661a70b55d503e05c0130591924590a305707f74d1914840277780280aa0030ad01e1af0c06f80a76f50715fc05f5ec0212fc0154040ee3f40252f702a1b103030100f2f90232fb0165540e554402600400c00305000901b15b01d5500b40b10091550895f801440000800700a93300120400e45401c74802e3560ab1b301005b0129870384d80204ad0224a800449d0180af0027f00009db0f600015300f1901aa0111a90665d503e05c0130590f21a718f4510f12aa0052a70462a90452a50617450f06c20446ba0435f405c42204241a01a3fc0ef05718e61a0406120162a304957306056b03454c0991af0bf1ad0d36fd0946f00a548402745c04177802875004d0aa0030ad01e5ec0211b10303f402530100f2f902354402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e3560ab1b301005b0129870384d80204ca03f4c20074b00194a80044a505a49d0180af0027f00009db0f60002fb15301618d05d03e5d40821a80111a718c1af0be1ad0d21ab18b2aa0052a70462a90452a50616c20446ba04348402742204241a01a77802861a0406120160aa0030ad01e5ec0211b10303f402530100f2a304957306056b03454402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e3560ab1b30109870384d80204ca03f4c20074a800449d0180af0027f00009db0f60002f91530230152fe02430100f2f702a3030239870380002fc2fa2f815301518a1a60111af0bd1ad0d11ab1891a91882aa0052a70462a90452a50616c20446ba04342204241a01a61a0406120160aa0030ad01e5ec0211b10303f402530100f2a304957306056b03454402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e1b30109870384ca03f4c20074a800449d0180af0027f00009db0f60002f715302a1871ae0111ad0831ab0841a90665d503e05c0130590cf4690ce75d0cd60c0954141861a71855640e17080a805707f6f50532aa0052a70462a90452a50616c20446ba04348402742204241a01a77802861a0406120160aa0030ad01e5ec0211b10303f402530100f2a304957306056b03454402600400c00305000901b15b01d5500b40b10091550895f80144000082ad00600700a93300120400e45401c74802e3560ab1b301005b0129870384d80204ca03f4c20074bd0904a800449d0180af0027f00009db0f60002ff2fc2fa2f81530151841aa0881ad0855cc1835a403147c18205601305d0ae2f70cc2f90806eb07e3f70f36971817701801b10ad43009158017f54707b70e0cb2fb0946fc0ca2ff0532fd0716f40c9059]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s3_4293953664 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 3 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s3_4293953664) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s3_4293953664 12 c_Sw_m5s3_4293953664 (by decide +kernel)

theorem lb_m5s3_4293953664 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s3_4293953664 t → 3 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 3 f_m5s3_4293953664 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s3_4293953664

def f_2 (x : Fin 5 → Bool) : Bool := (4227907584 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 5 ≤ t := lb_m5s4_4227907584

def f_1 (x : Fin 6 → Bool) : Bool := (18446739678896898048 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨4, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨4, by omega⟩ false x)) t' → 5 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨4, by omega⟩ false ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_2

def f_4 (x : Fin 5 → Bool) : Bool := (4292905088 : ℕ).testBit (tableIndex x)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 4 ≤ t := lb_m5s3_4292905088

def f_5 (x : Fin 5 → Bool) : Bool := (4293953664 : ℕ).testBit (tableIndex x)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 4 ≤ t := lb_m5s3_4293953664

def f_3 (x : Fin 6 → Bool) : Bool := (18446741877920153600 : ℕ).testBit (tableIndex x)
theorem req_4 : (fun x : Fin 5 → Bool => f_3 (insertBit ⟨0, by omega⟩ false x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem sub_4 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_3 (insertBit ⟨0, by omega⟩ false x)) t' → 4 ≤ t' := by
  rw [req_4]
  exact lower_4
theorem req_5 : (fun x : Fin 5 → Bool => f_3 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem sub_5 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_3 (insertBit ⟨0, by omega⟩ true x)) t' → 4 ≤ t' := by
  rw [req_5]
  exact lower_5
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 6 f_3 t → 6 ≤ t :=
  size_ge_add_two_of_restrict f_3 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (20 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 4 sub_4 sub_5

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920928792074111776854290464768 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ false x)) t' → 6 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem req_3 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ true x)) t' → 6 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 8 ≤ t :=
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩ ⟨(fun k : Fin 6 => (41 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (14 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (14 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 6 sub_1 sub_3

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [12, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100701__k8

theorem PEqualNP.Outside.V_meta_100701__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920928792074111776854290464768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920928792074111776854290464768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100701__k8.upper, PEqualNP.Outside.V_meta_100701__k8.lower_0⟩
