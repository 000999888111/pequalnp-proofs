import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104521__k8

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

def f_m5s4_4277992448 (x : Fin 5 → Bool) : Bool := (4277992448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4277992448 : List ℕ := [0x10000000000000000000000000000000000000000000e40000017c000d000c480000000000000017a0021c000000000000000000007b441001c90031400000000000000000000000000000000000000000000000000000000000000000000000000000000ed400000000000000000000e60002b108000940000000c3800000e500000aec00000000000000000000c50009b0527008f13c8710c830c0000000044a914b000000000000000000007c43b6c11100000c440000000000000000000000000000000000000000000015e00000000000000000000000000006700000000000000000000000007c05263a09d7c000030f00000000007ec98c1938d8000000000000000000948b4003470000000000c3400000009453d002b0a3800000000030b000004146bd2d80cb4de3fcdd3f8dc001ad001034866e9b66c9ae6a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000e700000000000000000000000000000000000000000000000032400001bda4800000000022200049000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f430c001b8006378c000000000000000000000000000000000003e7024c91e000000000000226001a90000000000000000000091091000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e847e96ff1445000000003090038e00000002fd000000016c238efc0483bf9470000000000000000700000082000000010b918009ec000000000000000000000000000000000000000000000000022c434000000000389000000002900048000000013091400000000000000000001d27e000000001980000000001d1bec0000000000000000000193be800000000000000345a0d92409e97a1e7799e50028200281a027f9fa0600000000000000000000000000000000000000000000000000000000000000000000000022a00000000000000000000000000000000363d70d45540000000002106dc00000000000000000000000000000000000000000036c0000000000fd00000000fc00000000002e8002fd2e0000000000e58000000000000eb800d6cd00018800000000000000000324000000020f00000000000000000000000000000000000000000000000000000000000000000ed000002990034c158700994f0000000000003a80000000205e80754d0404b09600000000005f666000c700000af9cb17989ab723000000000000000000000000000000001d4ecc00000000026700185001390000000362a7877000000000000000000004fb220000000000000002f79d00000000000000000141e8c004521ea328ba2a8900340965f64a5f5000000000000000000000000000000000000000000000000000000000000000000000000000002c50018b82ac4000000000000000000000000000000000000000000000000000000000000003b02be9b201c6000000000000000002ba000e8760ea0000000000000000024900000883c30000000000000000000000000000000000000000003b10000076d1f3387b00000000000025d0010439c3f41cad003c23cc008914c0000013aaf70ac100000000000000000000003ba00000000000022f0019500000cb0aaaf5b100000aa80083a5aa5400d660c4065f00000aa400d3a3e002755bd275b9a38ec4d07c152a01a024080301303404,
0x100000000000000000000000d1cfd100000000000b8c000000000000000000000000000000000000000369000000000000000000000000000179000000000000000000000000000177000000000000000002e10000000178c1707000000000000000000000018600000000000000000000b7c00001f700000000000000000000002dd000b7d114ad180000000000000000000000000000025795a559525300000000000000000000000000000000000000000000000000000000000000000000000000000000e680000000000000000000000000000000000000000000000054c00e500000386000000000000000000c02f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000061000e4000adc00ae6b800000000000000000000000000000089c00e3c000038d0000000000002b6002030000000000000b9000000019a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b7a7003870000000000000000000000000000000000000000470000026500264002630020400000000006a800000cf000870017e00000518000000000000000000000000000000000000000000000000000086000001b90022d00000000ca001a8000ed00000000000009e0000000000000000000000000988fa000bb000000000000000308000039f0000000000000000000000198000000000000000000000031ab1f19c61fdc5f1600000000000000000000000000000000000000000000000000000000000000000b0c00000000000000000000000000000000000002f000002900000000230001bfd4800000000000000000000000000000000000000000000000000000000000000000000029d45c0029400c73c5000000000000000000000000046f67cd000d6000003a9e15427318a001b3000f70015700000002ae000000000000000000000000000000000000000000000edc000000000000000f43c855000005711d00000af0000000000000001af1bc9c739b2a5c00000d8000009e0000000000037cdc00d44000000000000000000000000000003bc000000000000000001610000000000000000013a003640027a003250026fb200000000ceb39001d50000000000da000000008a00000000c6dff00000a221da1e86d2748002f2bc6f0bbeee000000000000000000000000000000000000000000000000000000000000000000000000000000000032a00000001816d000000000000000000000000000000000000000000000000000000024e423bfd6800000000000000000003b92b982000000022500000001b5000f5000000000000000000000000000000000000000000000000000000000053003ad3c4d70000000000c2000cc4729312f6898300000f0000000000000076800000000000000000000000000000000000000000000000000000024b001ebca40000208ca32700000000000000000000001ea00000002fc001a1789df67e3c00172000000b72e34800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ac00e9000000000000000000000000000000000000000000000000000000c4001a000000000000000000000690021b000000000000000000000000000000000000000000000000000023257c00000000000000000000000023365800000000000000000001f20000009c000a800,
0x1000000000000000000000000000000aa000c0c00e2c46000000000080975e480000000000000005d24000002410000000000000000000000000000000000000000000000000000000000000000000000cf00056c00c03a62285b00000000000024d00000e471e8640056800498006ac4500000000002041b000000033e000000006a3b33500243000000000000000000000000000000002174300000000000000000019428e880000000000000005c4c4000024200000000002c44f000007e800000000005474000002f80000000000e799100000bdf433b8000019964000be4920d40000000d09769f400000000000000000000000000000000000000000000000000000000000000000000000000000002c20000000000e640000000000000000000000a8400000a300000003957140000000001195036600000000000000000000000000016000000000008d4000000065c0000000002340000000000000001900000000b00da00000000000000000000e5c000000050c0000000001c700000000005f31f000000000000000000a49db5e0000000000000000000000000000000000000000000000000000000003b6000000000000060a600022e9a73ea33048f00000003aa000000039300095000001e326003983646300000000002d47fd74000000072800cd83c232a700271000000000000000000000000000000003bd6500000000003a100000588970000000000a8000d94e91d800000000000000000001359c800000009e400001d32db880000000000000000013f00000000000fad75380000000d298f0c00000000088001f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b8000032b00000000004600000000001120000000000000000000000000000000000000000000000000000000000000000000000000000029c82c0080658ef8006307900000000000000000000001d70000069fb8ebc0044cd500000000005340000000002488c400000f6000000034d000000000000000000000000000000000000000000000ec800000000000000000000a600156427aceac002249fe28000000000000c2800000cd5ac008025c770002e059002c600000f0488000000024057400001d91b0000034f00000000000000000000000000000000000eec00000000000000000000fb000000023fb24009ce844ec000000069000002ac003380032f002f47f000000006d80000330bcc00002ab0031500000d4000076d85b7c4000004947e0000026b410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dac00000000000000000000000000000000000000000000000000000000033000a3c000000000000000000011a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054400afc0000000000000000000000000000000000000000000000000000214000000000000b900000000001370000000000000000000000000000d30028d00000002ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033d0bc005fc000000000000b800000000da800000000000000000000000021a1600052000002e9002e2002de0003a00000,
0x1000000037d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7c000000000000000000000000000000000000000000002a2711c800000000000000000000000000000000000000000000000000000000000000000001cdd8400000000000000000000000000000000000000000000000000000000000000000006e800000000000000000000000000000000000000000000000000000000000000000003894996e859290f0000025000000000000000000000000000000000000008a53c4397bcecc80000091de45a969bae7400000000000000000000000002ad9dbb2ed8e6388de3600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059cdf59965591246790a85616515448527c0000000000df000dec00000000037a00000000000000000000000eb84733cc92dd5a1284dbc7fb55359bb69696a4661d5260d4f570000000000000007b9e37856877b04781a0774f8380c4c763d97ae5b9ae701ee803c00000000e016002d0488118e8a702c00002d11301904800002d20780302800002d3018020160d886d400400084000000000000000000000000000000000000000000000000000000000ad400000000000000000000000000000039000000000000043b64000000000000000000000000000ad00000000000000021f000000000000000090000000000000000000000000000000000001800000000000000032c00000000000012c00000000000000000000000000000000000000000000372000000000000000040000000000000000002b0000000000000b3c0e00000002ce000000b00000000000000800000000b3400000000000000000db80000000000004cc0000000000000c80000000b307300000000000006100000002cb1c40000000b2817002dab6edc4a000000000000000099284000000000000000000000000000000000000000000000000000000000000000000000000003790000000000de00000000000000000000000000000015200000001ac21800002d5002b12cd5900000000000000000000000000037700000000000000000376a5000000000000000000a4def000005400000000dd45a00000000000000000000000e1000006f800000002a4740000000000dd2774d800000007b000001635d1580000000000000000000000000000000000000000000000000000000000000000000000dcc930000028800000001f03338c00003710000000000dc0620000061c000000015c2e0000000000455a621000000005c400001004189d00000000000000000000000000000000000000000036f0000000000000006e0009a400000005c0000019c31a0700000001f90000070dae9a0000000094000001234af6d000000024f0000066d2adb0000000012800000a03c000000002c80000000bd573bd8004800000000000000000000000000000000000000000000000000000000000000000000000000039b00000000000000000000000000000000000000000022300000001542c000002d60008d0f40000000000000000000000000000000000000000000000000000000000000000000000000000000000758007cc0045836,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000384acf83e0b810000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b2a9aa5e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000705c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dff7e00000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4277992448 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4277992448

def c_Sw_m5s4_4277992448 : List ℕ := [0x11e23631e035f1dd000bc43661b924630336401400901c3690053631df36119f35f1dc6bb16e000bc450c3661b71680071b72581b51f51b31281b11f46f907c00200300525754b1025351f37a517278f1f20b00120af0917671241b91ed0091682660192691e341325641125540f25440d25340b25226123a25d23825f2392632402652439532365d10e55cf0e45cd0c45e11f15f71715dd0e35d81ec5c81f05c01ef5bc2515ba2508a62377d50927d30e27d10617e51ee0b50e17fb1277e10e07dc1eb7cc1707c416f7c024f7be24e3690051bb00100700410a0aa89024d46e23526b0180b3011c7112164c02063602363201762f04a62600f6240ab62200d61f01f617031613060611070a26000cc72c9000bc45b93672c112430278a3010b00120af0917671e80b3011c711210005dc5b92650b424330077b1250b00120af0917671e70b3011c711210005cc5b92630b42402ff77e2fe0b00120af0917671e60b3011c711210005d05b92610b423a2fd77b1250b00120af0917671e50b3011c711210005cc5b925f0b42392fc77d24c0b00120af0917671e40b3011c711210005ce5b925d0b423804c4171664150de41904bc7112100041241040e40c40a2690b41e30071b716e1b51261b316d1b11a26ba16c0040030031241b91ed0091681bb0010070048691a050c101000bc47673672c126712424352d2477862406da2480ae0120b112577a16b52016a6cf1031b80071b11681b51e335f2fb1b72465cd0c45d81ec1b31697d10617dc1eb36524b3611a13631ea10a0aa87d07187124a86b1e90b524946e2350b3011c7112162f04a62200da26000cc72c90003672c12671ba0091680071b92481b51e31b31691b11686db2471b72460080030031248691a03660143652ca36323a36123935f2385102fa50e2f90050218a62373690051bb00100700454b10251c24551424450c10152c243bc50372660192692369142f876a2f77682f67a52f52651e82631e72611e625f1e525d1e477624276e2417660917862400ae0120b12f426b0180b3011c711210009535f65d95c95c15bd5bb5b90b423604d1b60076cb23f1b11681b31691b51e30080030031241bb0010070041b91e28691e1000bc451d50d36536236035e0042ca0071b50a91b11681b31696c323e0080030031241bb0010070041b91e01b71df8691de000bc451550d36336035e00423a2f36be1001b20071b11680080030031241bb0010070041b719f1b91671b50df86919e000bc451150d36135e0042392f26bc23d0080031b00070031241bb0010070041b91dd1b71dc1b50c31b323c86923b000bc450f50d35f0042382f13660143652f03632ef3612ee35f2ed0008a636823704c4171664150de41316541116440f16340d12340b19d41904bc711210009152690b423623a4692ec46723846523746323646123546b2eb46d19c2c02eac71121471239cc72c900046e2350a72bb0dd2b90fe2b70dc2b50fd2b30db7bc04910a00b10716298a2e910505697f2e846823a46b2e746d2e62bd00e2bf006bc4010c1a1212c12e546f2e44612ca4632cb4652cc4672cd62f04a62200d60f0164712392c30a610900aa26000cc72c9000c711210a72bb0dd2b90fe2b70dc2b50fd2b30db7bc04910a00b1050a898f2e31070ff97a2e22bd00e2bf006bc4010c1a1212c123863201761f01f60f0162c30a610900aa26000cc72c9000c714672cd0a72bb0dd2b90fe2b70dc2b50fd2b30db7bc04910a00b10505697f2e110719b9722e02bd00e2bf006bc4010c1a1212c123762200d61703160f0162c30a610900aa26000cc72c9000c714652cc0a72bb0dd2b90fe2b70dc2b50fd2b30db7bc04910a00b10507b9832df10712296e2de2bd00e2bf006bc4010c1a1212c123662600f61306060f0162c30a610900aa26000cc72c9000c714632cb0a72bb0dd2b90fe2b70dc2b50fd2b30db7bc04910a00b10505697f2dd10719a96c2dc2bd00e2bf006bc4010c1a1212c123562200d61107060f0162c30a610900aa26000cc72c9000c714612ca2dba212daa232d9a252d850c2d75622d65e82d5a2704263e2d40062d305c2d20b22d11082d0bc4010c1a121c702cfa292cea1f2cda1d2cca1b2cba192caa172c9000cc72c9,
0x10052550a72c10aa2b72362b31eb2bb24846e2352c30a6cc72c90002be2bc2b82b410a25300b1050851071ad7ef0677c21372bc0a72bf2522c10aa2b92472b72362b51ec2b31eb2bb24810b06146e23564003862200d6150722c30a610900aa26000cc72c90008c77d173372472371b71753e52151551305e05c2520192691ac26526d26326c26126b25f26a25d2697a50b10b42540b12532672525db13698d1357de17958431e5c31785cb0395bf1775c11765dc0845d002e5cc0575ea0cb5f609997526897d08397126797320698e0a898207b97e05699c1ab9a809810400b1071a57c20977c40517c60667ce04356813456a0e856c09657407e5a017574e20505a00c20600805906221300221120420d13320912b20f26620b26510b061576013c1b00646e23526b018c7112164c0206400386320176310ca62600f62200d62102b61913261703161507210900aa26000cc72c90008c77d173372472371b71753e5215152bf05e05c25204c4171664150de41116440d12326801941326440f26340b26226313126108226504625f05025d04f9281aa78a04577a04477e05a0ae01241904b26b0180b3011c711210005dd5d15cd2660b40b02540de26801941404c26102826301b25d0814172034111a94132022651a840d26125f06540f0c940b1a777102777901a92708093720178917491b0b076d04e91f06441904b26b018c711210005da5ca5c25be5752660b125331d0b40120b11300af0af77a16b76e12f7990c80b3011c711210005eb5cd5c053e52151526725231c1b20071bb0011b719f000bc43611b81b41b00082510071b70ae1b307f1bb0016e2200891107000bc45353651b81b41b00080052500ad36401488c1a63610df6df0e71b40071b924636707136312e3690051bb00187c1ff1b70e61b3106000bc46ce53152135e1b000524f00b1050591071a57e50267ce04358b06357407e05a00c05906205f0c773912d7250957220c620600820924e8e731b3b51fe8c131a21112c20f1fd20d1a420b26021300205d009c1b00663602362102b10900aa26000cc72c90005773b72bf10a24e09405e25f72412b000c1a5773b720924e3193be01e3bd3183bb3173b73163b53153b91fc0008fc54b3c024c23d6bd3140040030030580091fb6cf0ac6bf25e00052151050e1b100623d3137dd17310600b10502d7d131262f04a62200d10900aa26000cc72c90002bb10a2483117e007310400b1071057cc31063201761f01f10900aa26000cc72c90002b910a24730f7d002d10400b1070c57c430e62200d61703110900aa26000cc72c90002b710a23630d7d403210400b10712a7c030c62600f61306010900aa26000cc72c90002b510a1ec30b7d002d10400b1071297be30a62200d61107010900aa26000cc72c90002b310a1eb0120b11720af0917a410276710154a07c50d07d0020030052ca86924c36124835f25d0092472660192691e341325641125540f25440d25340b2529532365d81ec5bc2515ba2507dc1eb7c024f7be24e26123a25d23825f2392632402652433671245d10e55cf0e45cd0c45f71715dd0e35c81f05c01ef5b81048a62377d50927d30e27d10610b50e17fb1277e10e07cc1707c416f7bc0496f81f46d025c6bb1a236900500700410a0aa46e23526b0180b3011c7112164c02063201762f04a62600f6240ab62200d61f01f61703161306061107060f016a26000cc72c9000bc42c11b11e30120b11720af0917a410276710154a02150d16c0b3011c711210008a78686ba5f65b92670b40052ca0143651e13631de00086936836636035e24c00300516c00307d50c1017660910ae0120b124800700486919e0b3011c71121000bc46d16ba5ce5cc5bd5b936135e2670b400824830952330887e30777d24c00200300525b52116b87c1a177b1250006d15ce5cc3612670b100800624830656830597130446c0932be0a72c11fa5bf1f92bb0dd2b90fe2b70dc2b50fd2b30db0ae0122bd25a7c21f87bc0490b112510a00b77a16b76d1f710505610719a52016a5131a397f05796c1f66cf0ac6c025946e2350b3011c7112162200d61507261107060f0162c30a610900aa26000cc72c90005cc5bb2671b10b4009247014361167369005365,
0x1016a26000cc72c90002c10912410ae0120b112576f24477a16b51523e52016a00800300525500332f8691643671245c01ef2bf09346d19c5101278a62373610df369005007004bc503726601926123a25d23825f2392632402652432691665d10e55cf0e45cd0c45dd0e35b81040b50e17d50927d30e27d10617e10e02bd1237c416f7bc04910a0aa6cf03e6c20a96bf20b6bb12646e23526b0180b3011c7112163201762600f6240ab62200d61703160f016a26000cc72c90002c11b51241725f71710b00120af1f976d1f751332e7fb12786f2567a410254a07c0020030052558691648a62373671243610df369005007004bc503726601926123a25d23825f2392632402652432691665d10e55cf0e45cd0c45dd0e35be1fa5b81040091fb2bf0930b50e17d50927d30e27d10617e10e02bd1237c21f87bc0496f81f56bf20b6bb12646d19c10a0aa46e23526b0180b3011c7112164c02063201762600f6240ab62200d61507260f016a26000cc72c90005102c11b51270910ae0120b11727a410254a07c6f81281b20071b716876710150d07d0020030052556bb1631b92460091658691648a62373671241b11e33690051bb001007004bc503726601926123a25d23825f2392632402652432691665d10e55cf0e45cd0c45f71715dd0e35b81042bf0930b50e17d50927d30e27d10617fb1277e10e02bd1237bc04946d19c10a0aa46e23526b0180b3011c7112164c02063201762600f6240ab62200d60f016a26000cc72c90003602c11b409124577624251d23f5c81f00ae0120b11f278e1f353420a6e30ae6ca04d1b60071b31691b92463671241b11e31bb001bc503726601926123a25d23825f2392632402652432691665d10e55cf0e45cd0c45e11f15dd0e35b81040b50e17d50927d30e27d10617e51ee7e10e07cc1707bc04910a0aa46e23526b0180b3011c7112163602363201762600f6240ab62200d61f01f60f016a26000cc72c90003602c11b40091651e13640143631de35f23b0008693683663601640071b716e1b51261b316d0006bb1ba1b81b01630071b92741b716e1b51261b316d1b11a26ba07d00200300502154b32d50c32c00925a8a62373690051bb0010070047fb1277bc049bc500e64c02060f016a26000cc72c90002bd10b1230de41404c41316541116440f16340d12340b19d26827341904bc71121000c1a46c4162be0de16641604c4150de41316541116440f16340d12340b19d41904bc711210002690b416604c4150de41316540f16340d1232682734172034111a940b0ce92708041904bc71121000c1a5ca57546c2be0b12cb00820f13b20b17a3bd09b3b91b10008d321221020c20820605f2722726c332b87124a1b60071b30cd6d21088810523660143612513652503631df0090cc1b91031b10ac6ce2cb53003353e0675240245340297e00737ee0857d40327e405910400b3690051bb0011070c51b52cabc500e7c420864003863602363201762600f61703110900aa26000cc72c900052151535e2bd10a00524a32a6ed2091b20071b71df89b3291bb001000bc453f3631b81b41b00051df3283600143650ad88c1a687027236707136312e6df0e96c31b036900587c1ff1b024f000bc46ce53152151535e0052cb00b1050731070c57e10337c420853124f35f0c351413a1b11b0bc500e6cf03e6c20a963201761703110900aa26000cc72c90005212bd1b510a0052ca32736401436332635f0c33610df369005367207000bc486f1b525600b1071ad10b1707c20977cd1af56827157327005800c05b32557709a2be2552bd26f10502d7d125205f0c73b532473232372132271632105d0098a6237c1b0103690058d21ae8c61398c426ebc501572509571a13862200d61f01f61507210900aa26000cc72c90008687236ba53e5215155133bf20700525204c4171664150de41316541116440f16340d12340b19d2680192672ca26123a25d23825f2392632402652435d10e55cf0e45cd0c45f71715dd0e35b81040b50e12c00a72bb0dd2b70dc2b30db7d50927d30e27fb1277e10e07bc04910a2532b93202b531f41904b26b018c7112164c02063201762600f6240ab60f0162c30a6a26000cc72c90008a78687d06ba2be2bc,
0x10ef7bc06a2be2532b92472b51ec10b09346d14996b3435b934256228226801925d0a625f0a72610db2630dc2650dd2670fe46e23526b018c7112164c02060f01610900aa26000cc72c90007672bc0b51250932be09100046c10b0931643671a036119e86816c00400300902f6f80fd1bb001007004bc520c0006ba54b50d3680021021643671a036119e86816c50c0fe54a0210040030031020092498a62376bb1013690051bb001007004bc50370002670b50fe0fe54a07c50d07d8a62376bb1016f80fd3690051bb001bc50370002670b50031022741b80071b716e1b51261b316d1b11a20006bb1ba10100821128120f28020d27f20b27e20927d20720574f27c05800c05b3415a134005f14846c0932be09110a00b10709f96a0b65b80ed7671011050989a90995f70b17a41028fc24c3c101d21300205d009c1b010bc503746e23564c02060f01610900aa26000cc72c900054b50c2670b50fe33f1b80071b72581b51f51b11f41b31280006f81ba0fd2195cc21897f14757709a7d106146c0932be09110a00b1050989a90995f70b17a426d10709f96a0b65b80ed7671e877b0ee46e23564c02062200d60f01610900aa26000cc72c90002650b50dd33e97a10f5721af7cc1705c933d46c0932be09110a00b1050989a90995f70b17a426c77627a10709f96a0b65b80ed7671e746e23564c02061f01f60f01610900aa26000cc72c90002630b50dc09a5761477d106146c0932be09110a00b1050989a90995f70b17a426b10709f96a0b65b80ed7671e697e2195cc21877b08246e23564c02062200d60f01610900aa26000cc72c90002610b50db33c5d033b98317e57b02a7d509246c0932be09110a00b1050989a90995f70b17a426a10709f96a0b65b80ed7671e577f05046e23564c02062600f60f01610900aa26000cc72c900025f0b50a709a5761477d106146c0932be09110a00b1050989a90995f70b17a426910709f96a0b65b80ed7671e497e2195cc21877b14646e23564c02062200d60f01610900aa26000cc72c900025d0b50a60a72bb0dd2b90fe2b70dc2b50fd2b30db2bd1237bc0492c109160f0162c30a6a26000cc72c90002be10b09133a3b73392080082070c73b533821110e20b17a20d10d20f13b0008c43bc3ba3b821205f00912433700400300309e00901c6d30cd6c020d6bb16d00052551250c1b300610427b41204c26401940d21725f10c41517d41114526327a26102825d04740b1a74170ec40f09d92121677310b9250697770eb77102791f06491d05b0b02542670e451c3368ce3355c90d05c117697b09c9732065dc0845d002e5cc0572691667cc03a7c405198e0a898207b97e05646e23541904b26b018c7112163201762600f62200d61f01f617031a26000cc72c90007205c45c257356b3bf2bf1050b405b0e53340ae0129240860b10eb41604c77610a41510940f14441121541321440d14340b21341904b0b3011c711210005c857351d2670b40e43338e21427350cf20a00821300220f212000c1a5873bb21020c20820605b0e303f20a00872407721300220f2118d309b000c1a5773bd21020c20820605e05b0e23323ba01e3b93313c101d3bf0ea3bd210000c1a3b63b421105e0e10ea2100083be01e20b0763b927920f20f3bd1413b51b205f2783bb27720d17c2071407190758c70e874113f8e117b7150b58d10b472307e71313e20913d3c101d21300256b0515930685851795670b357504356513c717134c1b0067c50c57ed0b27df2767c112a7cf1a57bf12963f0426310ca62102b617031613060611070a26000cc72c90005775683b62bf10705b0e02039270805cb03997d0837ce04346e23562102ba26000cc72c90005754172bf1050b10c400c05b27505906273020e72507400058257720f05e05c0aa1f20b00120af1f978e1f376d1f726601925d23826524353420a5131a36e307f6c020d1b20071b719f0082511b11e326123a25f2392632405cf0e45e11f15dd0e35be1fa1b91671bb001bc520c3693305d10e55cd0c45b81042691660b50e17d30e27e51ee7e10e07c21f887c1a13600917d50927d10617bc04910a0aa1b512446e23526b0180b3011c7112163602363201762600f6240ab62200d61507260f,
0x162600f61306010900aa26000cc72c9000c1a7d457a56956710a0fe0120b10640af15391e1b89471524160de46d28e5ea0cb5c317899c1519751b710600b1050857ef0672bc2532bf0dd5950a256c09656a0752b92472b51ec7430d371a1847180760b509346e2350b3011c7112164003861913210900aa26000cc72c9000c1a8f053e52420b10a05b0ed00b1050851070c57ef0307c405164003861703110900aa26000cc72c900059456b2bf10a0dd00b1050591070b27e50267ec0682be2532bd0dc59213f58b06357407e57208b2b92472b51ec7401b67390b972217c72005d63f04263602310900aa26000cc72c9000c1a8e653452451c20d10a05b0dc11593d1830ae0124160de0b12cb5e015046d10f2bf03a5cb03999214f97b0ff7cd10597d11410600b1050597e50290b509346e2350b3011c7112163602362102b61f01f10900aa26000cc72c9000c1a58a57557353452451c2bd10a0dc08992d06c0ae0124160de0b12cb2bf13c57407e56413e7220c671214020600820f20e7312755830a746d17e5d002e5cb0399820a197d11410600b1050327d50247bf28d2bc0dc57b08a7290db2130020b509346e2350b3011c7112162600f62102b10900aa26000cc72c9000c1a8d652c52450e21020c20a20810a05b0a700820714020f20f71313e74113f56513c5930682be2537ed0b27bf1292b92472b51ec1060b163f042611070a26000cc72c900057a2bc21221020c20a20810a05b0dc34b20e00820714e00072921221020c20a2080db34a7bc0492be09160f016a26000cc72c900056210b0490417d40322be25310400b2b92472b51ec62600f10900aa26000cc72c900057a2bc10a1060b10120af0890b105c92d06c9340b84160de5d002e46d28c5d90d22bf0409820a198b1627dd17310600b1050327d502410b1230b509346e2350b3011c7112162f04a62600f10900aa26000cc72c9000c1a58357a52c5242bd0a728b20c00820b28a20928920728820f21d0007112122100a617f50c01c7bd0ef6bb10110600b1bb00110b123bc500e2bc0931050b10080a660f01610900aa26000cc72c90000b509300821111320f21d20d28b20b28a20928920728871014d05a00c05934956228205f2847660ed26801925d0a625f0a72610db2630dc2650dd2670fe8bf1645b90b650d17f96b09f7bd0ef21300205d00910600bc1b01010b123bc500e2bc0931050b146e23526b018c7112160f01610900aa26000cc72c90000b50080a63483b601e3b53473bf28750d17f7bd0ef3c101d10600bc1b01010b123bc500e2bc0931050b13bd21c3bb2863b928560f01610900aa26000cc72c90008bf0b51641ed3660143651e23631e036116735f1dd369005000bc41b90081630143610f036707135f1823650ad36318188008887c0b788c1120020030050b100902f6f80fd3690051bb001007004bc500e53003352402452002254a0d12bc0937e00737d40327d002d7fa0a064c02063201762600f62200da26000cc72c90001050b50b127c05800c05b1755a11ac7a50b18fc24c5f609974e12654a0219a80983c101d21300205d0098a623705f28410400bc1b01036900526801910712710b123bc500e25d0a625f0a72610db2630dc2650dd2670fe2bc09346e23526b018c7112164c02010900aa26000cc72c90000b50050b11671b80073600141b50a93631ea6c313a8712835152081b31006bf1b551134635f1b488b14c52f21b7df2761b114b6cd08751f14a7cf1a51b704d3671803651b36cb06b8991113690051bb00151d11053d21abc500e7cd1057c50c57ed0b27c112a63f0426310ca62102b61f01f617031613060a26000cc72c90002bd10700512728121000820f28020d27f20b27e20927d20720500074e54b2121260d17fa0a054b10210400b3690051070ef10b123bc500e7bc17f64c02060f01610900aa26000cc72c90006ba50d2bd0021250b17a41ac5f60995a002c7fa0a09a80982be25310400b2b92472b51ec10b09346d34556334410709f96a0b65b80ed76712526801925d0a625f0a72610db2630dc2650dd2670fe46e23526b018c7112164c02060f01610900aa26000cc72c90002bc0b50931ac7a50b15a002c5f60997fa0a09a809810400b107,
0x11ec10b0912691660b509346e23526b0180b3011c7112162600f62102b61913210900aa26000cc72c9000c1a57a5242be16726f52008d26601926301b25f0652650ee26108225d14677901a76d04e77a1590b00120af1aa92911b4160de46d1475cc0575cb0395bf1772bc25397e18697d1149711c22b92472b51ec10600b10b09110502d2691660b509346e23526b0180b3011c7112162200d62102b61507210900aa26000cc72c9000c1a7d05762be1651482be09100010b05f1640071b73581b520b1b125e0006bf1ba1b81b21280143670713650ad36318187c0b788c11252006e53011a3be1b920600820b26020925f8e235721112c20f1fd20d1a48d22963b60a73b50dc05f0345a017535f23c74e12654a07c2130028a6237c1b010369005bc52201bb2946f81286be10000050c3601b305b0030a735620600821135520f35420b35320935221300220d295000c1a3b505e0dc0192611bc26306d26707926504625f05025d04f7980af78e03577e05a5ea0cb5e01505d002e99c15199214f9820a10ae0127ef0677e50297d50240b12cb2bc25346d10f5cb0392bf06897b0ff97d1147ed0b210600b1051655921188ee3515740b48d027757203b8ce3502b92472b51ec10b04956314d8bf28620d0d53ba01e3bd1643b90dc2071b93bf0a750f34f51d34e53f1176ed2096bd34d52d34c7110a62110e105f0345a017574e12654a07c3c101d2130028a6237c1b010369005bc522053507852509e1bb2946f81286e307f6db21f6d30cd6cb1c16be1002691660b509346e23526b0180b3011c7112164003863f04263602362600f62102b61f01f10900aa26000cc72c900050c3b63b43601b305b0030a70be7380632080e358a02658605e2be2532b92472b51ec2bd02410b2938e70a47e00737d40327e40597e629263821e63602363201762600fa26000cc72c9000c1a5243bb21020c20610505b16504c40f14441510940d14326601926301b25d08140b0ce77901a9270805cb03997d0837ce0432611c025f1bf57407e4110bd4170b84132022651a872217c94508c93505c93720178917420c0e22090255e91195d90d25db13657601372808a99b15898b15798d1350b00fe7d002d57a0b110400b1071737ec0687dc0407de1792be2532bd0ed2b92472b51ec10b04956314d7110a659211858417b5820a32130028ee1be8e01418de1568d70548bf21c2691660b509346e23541904b26b018c7112163f0426310ca62f04a62200d62102b10900aa26000cc72c9000c1a53e52c5243bd21020605e05b16407926625477e05a5dc0845d002e5cc05798e0a898207b97e0560ae0120b509346e2350b3011c7112163201762600f62200da26000cc72c90005241050b00fe0071b70ae1b307f1b50e71b10e96e20786de0d45340295300337e414f7e01bd99315098f0845e10355dd04578f06d78b13126201926504625d04f2670c82611bc25f29177e05a7980af0ae0120b105c9340b84160de46d28c0020031b916300901c50d17f5d002e5ea0cb5d90d22bf0689820a100512799c15198b1627ed0b27bd0ef10600b6bb1011050321bb0010071557ef0677d5024bc500e2691660b509346e23526b0180b3011c7112164003863f04263602363201762f04a62600f60f01610900aa26000cc72c9000c1a59358558353e52c5242bd10a0ed0120af1530b10539471529180ba4160de46d28e5ea0cb5bd18599c15196f12210600b1050857ef0672bc2532bf0dd56a0e88c62792b92472b51ec10b04956314d8bf2855950a25660b57431547140bc20800820b29005f0345a017574e1267110a654a07c20f1bb20d1ba2130028a623753f117c1b0103690056f81286ed2092071b98f128f0b509346e2350b3011c7112164003861306010900aa26000cc72c9000bc43be3b93602101b305b0030dc2532bf0412bd0247d40fe57b08a5681345660b572902571613d7140bc2080a720b0ed20d0dc2b92472b51ec10b04956314d8bf2877110a6213002c1b0108e71168f10bb8d70f1bc501500053e53452c52451c50e50c3bf21005b0a70120af0890b105392d06c9180ba4160de46d17e5d002e5bd1852bf0b39820a196f1227c112a10600b1050320b509346e2350b3011c71121,
0x157203b8ce0363be01e3bb21297b09c10400b1071057cc1103b91bb2bc25320e0082b92472b51ec3c101d21300210b0910b509361f01f10900aa26000cc72c9000c1a98a5dd5d15cd5ca5c851f51d3bc3b63b42be21020c20a20820605e05b1710dc3b40e105f05f7282983b712c000c1a57b5252111700dc3b40e105f0947242043b712c2101705752cb20916957611b92815977b08226001926301b2672255830b877901a78917493505c5cb0395db1365d90d297d08398d13598b1577ce14a7de21b7dc1c851e08752e14c52c0f500400388a2248880f40030783661686e30ae6cc0f21b60071b317226504625f05025d04f77e15a0b00120af08992d06c4160de46d17e1b116c1b916300902f05d0096f80fdc1b0101bb0010070045300335d002e5240242bf0415cc05752002254a0d153402950d125bc500e7e007398207b7d403297e0567d002d7fa0a07e40592691660b509346e23526b0180b3011c7112164c0206360236320176310ca62f04a62600f62200d62102ba26000cc72c900057a2bd1b410516920e73135d20e0082070c672335c20d05520b06f7292a20581708d00d78de0f68d60f33be17121300252c0f5c1b0108880f451e0876cc0f2000bc458257a5745355255213672102081b700517017120d175c1b01020b2a12071c7000bc457a3be3672102081b700517101926108226710a26301b26504625f05025d04f77a1597770eb77901a77e15a0b00120af08992911b92d06c4160de5d002e46d1475cc0575c90d05cb03998207b97e05697b09c97d08310400b7cc1107ce14a1071272bc2532bf0dd2b92472b51ec5952a056a29f57709457b05f10b16405e0d53ba01e3b529574235b3b91ba3b71a43c101d51e08751c06bc1b0106cc0f26ca04d3bd29e72805572413371929d2691660b509346e23526b0180b3011c7112162600f62200d62102b61f01f10900aa26000cc72c9000bc43be36721020d1b700517516d3631df3652503612510040030090cc00307853e0675240245200225340290070041b91031b114b7ee0857d40327d002d7e4059bc500e6e307f6ce1066cd22364003863602362600f62200da26000cc72c90002bd1b41b31051721fd3b601e3bd2113b50dc05f2973bb2123b91bb20e0087290db3c101d213002000c1a57a3be21020c20a20820617127220d10d2070c705e00c05b2993bb0a43b511c21300205d0098d21ae8e629c8d60f3000c1a57a5355255213bf21020805817035a20c00820f0742071877240627341c600058757721221020a20805916e01436705235f0d68801083690056d30cd000bc45253643623601b300516d12500307d6bb1011bb001bc500e00050d2bd12501436705235f0d68801083631df36525000400300309e6d30cd1b20071b71693612511b116c1b916300902f6f80fd53003353e06752402452002254a0d15340293690051bb0010070047e00737ee0857d40327d002d7fa0a07e4059bc500e64c02064003863602363201762600f62200da26000cc72c900057a50c4172bd2091b410505c16935936001436707187c1ff35f25d3650ad36318189020088c1a60040030030583690050070046e31c56df0e96cf0ac000bc45355315211b100816c00300929b0052ca0030d4007004534029520022530033bc500e2bc2532b92472b51ec10b0917e00737d002d7e40596e229a6df0e763602363201762200da26000cc72c90002be1b510516b1bc26001979822226722126301b94715279703c77901a5951c45e91195cb03905800c99b15897d08326504625f05025d04f05b2997ec21a7ce14a77e15a8d60f353c11151e0870b00123be1c30040030af0892112980090cc0030788981805d002e5240245200225ea0cb53402936616800700405f29798207b7d40327d002d99c1ab7e405992d06cbc500e7431547290256e30ae6ce0e66cc0f22691660b509346e23526b0180b3011c7112164003863f04263602362600f62200d62102ba26000cc72c900057a50c4172bd2091b710505c16901926301b26102826707926504625f05025d04f77901a77102777e15a0b00120af08992d06c4160de46d17e5d002e5cb0395c31789820a197d1149751b710600b1050327d50242bc2532b92472b5,
0x116d3631df3612513652501b516b2bf02c20f13b5a103420b17a20d10d3bb1cb3b91893bd1563bf0f305e0dc8e01b28df2ad8d711c3b41100040031b116c1b916374e12600902f2111702130026f80fd00317ec1b0103690051bb00100700453003353e06752002254a0d1534029bc500e7e00737ee0857d002d7fa0a07e405964c02064003863602363201762200da26000cc72c900057b5252bd10514700820f1ca2092ac7201c957317597b09c7cc11051c06b6ca04d1b60071b316d3631df3612513652501b516b2bf02c20d05520b06f2070c75a103472905f05e1471b116c1b916374e12600902f2130026f80fdc1b0101bb00153003353e06752402452002254a0d1534029bc500e7e00737ee0857d40327d002d7fa0a07e405964c02064003863602363201762600f62200d61f01fa26000cc72c900057b3b42bd21010500511017557203b2bf0978ce0365681343be1c371613d2081717c335f7bf28d7ce14a98b1577dc1c897b09c52c0f55132ab50f2aa7cc1108880f486f20786b1e951e08751c06b3661686cc0f26ca04d6c12a96bd2a81b60071b316d3631df3612513652501b52ca3b715b8d608a05a00c05908e7291471b116c1b916300902f05d0096f80fdc1b0101bb00153003353e06752402452002254a0d153402910b12350d125bc500e7e00737ee0857d40327d002d7fa0a07e405964c02064003863602363201762f04a62600f62200d61f01fa26000cc72c900057b3b42bd21010505e0051470143650ad36312e3670523610f035f0d688c11287c0b788008800053152552136800317e29125e01926111d26301b25d08126722126504879822278a2a777901a79703c0b00120af1539392269471524160de46d1475951c45871c657706205800c05b03b8ce0363be2a17430d37350cf72503f20a0db20d17e5731752bf1727c535e51524a5e911999b1587ec21a5db13698d1357de21b35f1dc5d90d298b1575cb0397dc1c897d08397b09c53c11152e14c52c0f57ce14a7cc11089818088a2248880f451e08751c06b3661686cc0f26ca04d1b60071b316d3631df3612513652501b116c1b916300902f21300205d0096f80fd1b52cac1b0101bb0015dc08453003353e0675240245200225ea0cb54a0d153402910b12350d125bc500e98e0a87e00737ee0857d403297e0567d002d99c1ab7fa0a07e40592090252691660b509346e23526b0180b3011c7112164c02064003863f0426360236320176310ca62f04a62600f62200d62102b61f01fa26000cc72c90007292bd21010505e00514729e3bc01e3b71a43bf0368cf2a605800c3b91ba3bb0d53b50dc3c101d05d00951c06b05b08bc1b0106ca04d72005d000bc457236721020d1b705e00517e0690b02549240862670e45dc0845d002e5cc0574160de5c90d098e0a898207b97e05646d10f0b509346e23563201762600f62200da26000cc72c9000c1a97a57351d2be10517501925f1bf2611c020c0db20b17226301b25d08126504877901a79703c4170c40b02542670e45721af5742a35cb0395c90d05dc0845d002e5cc05721300205d00997d08397b09c98e0a898207b97e05620902556b0512691660b509346e23526b018c7112163201762600f62200d62102b61f01fa26000cc72c9000c1a7cf7cd7c47295e85da5d851d2bf21010505e17227005800c05b07572118871807600057356a20b05e05c1720192612a525f2a426301b25d08126509020e00877901a78708f4170c42071400b025471313e2670e456513c5721af5742a32be1713bd0548d608a05a00c21300205d0095cb0395c90d05dc0845d002e5cc057c1b0105d90d297d08397b09c98e0a898207b97e05605908e20d05520b06f2691660b509346e23526b018c7112163201762600f62200d62102b61f01fa26000cc72c9000bc498a7cf7cd7be72857b51f51d3b63b42102081b710505e1710869250694160de0b025446d10f2670e457203b8ce0363be1c720617197b09c10400b1071057cc1102bc2532b92472b51ecc1b0105cb03910b0910b509346e23561f01f10900aa26000cc72c9000bc498a97c5dd5d15cd5c851f51d3bc3b63b42be21020c20a2081b705e05b1710869250694160de0b025446d10f2670e4,
0x105a0ae0125dd2542691660b509346e23526b0180b3011c71121636023632017a26000cc72c9000c1a5d15cd4162bf2661070b00590ed11b92815941604c77b08d41510926601926301b26102825d04740f09d40b0f925f06540d0c14130bf4110bd26504877901a77102791d05b91b0b076d04e91905394508c79703c0b010f5d002e9820a17d504157b0c005800c05b11805f03d57709a59306856306a2be0dd7110a62112108ee1be5cc0575dc08497e18698e1bd7d10227e10335210585310d421300205d0095cb0395c31785c11765bf1775bd1855e9119002003c1b01000700497d1149751b797319b7ed0b29711c296f12299b2b07bd0ef0051276df0e76cf03e8d70542691660b509346e23541904b26b018c7112163f04263201762600f62200d62102b61913261703161507261306060f016a26000cc72c9000bc43bd2bd1b51070080dd00c05b07705f0c77250952060dd2091cc3bf11a8e236620d0ed0590d85761657d10225210585310d43b514a00200300901c50f2af00512750d1257bf1292bc25321121005d0096bb10110600b2b92472b51ecc1b0101bb0010070048d309b6df0e76cf03e10516b10b09161107010900aa26000cc72c9000bc43bd2be1b50dd0ed10600b10516b10b0912bf10d10900acc72c9000bc43bd21020d1b50ed3655930687ed0b210600b10502d10b0497d101356318e5770d805800c05f10d05b14d7110a63bb1cd21300205d0097401b68ee1be8d309bc1b00663f04262200d10900aa26000cc72c9000bc43bd2bf21020d1b510d04c40f14441510940d14326601926301b25d08140b0ce4130bf4110bd2650482611c025f1bf77901a92708094508c79703c4170c40b010f00915c51d1727c518d56b36471929d5d90d298b1577dc0405820a38de1568c73635db1365e91195cb0395dc0845d002e5cc05798d13599b15897d08398e0a898207b97e05610400b10b0921070b27d402a7ce0437cc03a7ec0687de17905f10d57a1ce57407e57208b59211858417b3bb1cdc1b0066cb2ae72805572217c72005d8ee1be8e01418d309b2691660b509346e23541904b26b018c7112163f0426320176310ca62f04a62600f62200d62102b10900aa26000cc72c9000bc43bd2bf21020d1b505b14d00300524f0030585300f852008d1b11b078a04577a04400700435f0c36cf03e6c20a92662540ae0120b50930b3011c71121000bc45dd5d15cd1b50b000810f01926306d25f18c26708d2650ee26108225d14678e03577a0440ae0120b105c9340b84160de46d10f5e015099214f7e502953518b8911073640143670528800885240ed52d1c858417b5820a359213f57208b05a00c0590d85cc05757616597e1867d102252105853f1173630f700200300901c00512750d12505f10d2bc25305d0096bb1013bb1cd2b92472b51ec5d90d2c1b0103690051bb0010070048e01418de1568d309b7401b672005d3610df35f0c36ed18a6cf03e10b09197b0ff98b1627dd1732691660b509346e23526b0180b3011c7112163602362f04a62200d61f01fa26000cc72c9000bc43bd2be20d1b51070ed1530ae0125ea0cb0b106999c1519471529240867ef0674160de53f1175c90d046d14900200300901c97b0ff96b09f00512750d12510600b2bc25310516b2bf0dd5952a056a29f7423627193615721c97211ca20e00820b17a2b92472b51ec10b16456203d05e14d7110a62130026bb1013b9189c1b0101bb0010070046ed18a8e01410b509346e2350b3011c7112164003861f01f60f01610900aa26000cc72c9000bc43bd21020c2082061b50580dd0132be16b7d002d10400b10b04956314d1071718bf21c56a07571807620a00820f2115820a35770e27110a605a00c21300205d0096cf03e8de15662200d10900aa26000cc72c9000c1a3bd21020c2082061b505e05814d01c6bb1010080031bb00100700400305800512750d125bc500e5200222bc2537d01652b92472b51ec2bf05110b16f7c50c5617031a26000cc72c9000c1a6ce58357656b10717136020600820f13b3bd1568df2ad20b17a20d10d2091cc05e0dc2130023bb1cb3b91893bf227c1b0108e01b28c01fe000bc450e3b52101b514a0082071c72091c31b60071b3,
0x1000cc72c90009717c3105122122613060a26000cc72c900096f10706012a613060a26000cc72c90007c110712a36c613060a26000cc72c900096f7c110517f19a611070a26000cc72c900096d107070129611070a26000cc72c90007bf10712936b611070a26000cc72c900096d7bf10509f09f60f016a26000cc72c900096b1070160ef60f016a26000cc72c90007bd1070ef09946e2350009a95f609936a46e2350009a15ee17c0cb46e23500099d5ea0cb11946e23500099a5e911915046e2350009935e015008446e23500098f5dc08413646e23500098c5db1360d246e23500098a5d90d202e46e2350009835d002e36946e2350009815ce17a05746e23500097f5cc05703946e23500097c5cb0390d046e23500097a5c90d036846e2350009765c517817846e2350009745c317717646e2350009725c117617746e2350009705bf0b618546e23500096e5bd04c1f646e23500096c5bb04b0b646e23500096a5b901904c41904bc7112100041641441241040e40c40a01825310b0910002be2bc2ba2b82b62b42b20120192691660b509326b018c7112100026626426226025e25c00b00b10900acc72c900010a10610400a0120b50930b3011c711210000b00ae01100b1050321071277d50242bc2532b92472b51ec10b09162600f10900aa26000cc72c90005242be00517504c40f14441510940d1432660192650484130bf79703c94508c5e911999b1587ec06859213f2611c025f1bf7401b626301b25d08140b0ce77901a9270805cb03997d0837ce04357407e72217c4170864111459250695c90d097b09c7cc03a57208bc1b00672005d2691660b509346e23541904b26b018c7112163f04262102b61f01fa26000cc72c90002bf20d1050b105b13f20cbc42513600143650ad0090cc1b91031b503e1b10ac36707136312e35f18288c1126ce05887c0b700054353f53152136800317120f20e0082110e13b736774113f5930687ed0b220d05d20b0762090bc20714072108b7190757150b58c31d271313e57303a56b0515670b356513c2130023b50dc7cd1057c50c57c112a7bf12963f04261f01f617031613060611070a26000cc72c9000c1a2bf2bc10705e05b0b215a0b00120af05a5d002e9820a110600b1050327d504192d06c0b509346e2350b3011c7112162600f10900aa26000cc72c900077e57a4172bf10a15a0b700200387d07100506b3661686ca04d1b60071b91631b31041b51721b123d00901c52407951d10a51512f5131d15111d050f19250d19177e15a7770eb76f13076d04e76b1cf76919076718f5d002e5c90d05c11765bf1775bd1855bb1f65b90b69820a197b0ff97319b9711c296f12296d19a96b09f10600b10502d7d50417d10132be17192d06c57b14d3bb1cd3b729605f03d10b04956318e7110a62130026bb10141604cc1b0101bb00100700440f14441121541321441510940d14340b213bc50373bf1ae0b509346e23541904bc7112162600f62200d61f01f61703161507261306061107060f01610900aa26000cc72c90008d25765212672100b105914d00300305800513a6cf03e6c20a90005215141b500800617212700400310600b00305810516b6cf03e00901c1b416450d1256bb1012bc2531bb0010070042b92472b51ec52416710900acc72c9000c1abc457a5213be3ba3b62be21010a05e1710dc3b40e105f228000c1a3be3b62111690071b71681b10ac3670526ce0588800881b31040020035131370051277c31ad10600b1051691b916300901c6bb1011bb00100700450d125bc500e61507210900aa26000cc72c900057a5255212bd1b410a16406c4160ed92c0895cc0575d002e97e1869820a110600b10502d7d50417d1013c1b0060ae0120b509346e2350b3011c7112162600f62200d10900aa26000cc72c900057a5762bf26610a0b005915610d3b801e2110e105f05f20902520714e3bd0543b511c3c101d72808e8d60c0000c1a57b3be3ba3b605914d1bb20e00820d1ba20b290213002000c1a3b921020820605e10d00820d0b92090be7380d958a0267e414f99315020b0cf2071875e10357341c62112b220f2b178f06d58605e2620192610827e01bd26504625f05025d04f77a04498f08421300277e,
0x115420810d20709572407705a00c05d0098d31b1000c1a5955773b921005e05813538452f0e53be01e3bd0e220902520714e72808a20d13f05a00c0590c08d71353bb1cb3b91893c101d05d00957a0415760132110e13b50dcc1b0060b00fe7d40327d002d0008e15243b62bf10505e0e50122b92472b72362b51ec2b31eb2bb24810b0912bd00e2bf006bc4010c1a01d3c001e3bb1cb3b91893bf0f13bd0540008e18d75243b63b41352024120184152b59372014111a026200b2672252651a87891745db13698d1357de17958417b25f10c40d21740b1a726102825d0474170ec40f09d77310b92121691f06477102791d05b5c51785c31775c117697719c97516f97319a7c815d7c60667c405156e19356c09656a07571c1d371a18471807620a0db20902520d13f72808a05a00c0590c057a04121300205d0097d4032000c1a8e18d652f2bf2101050b105e0e50e50b50930007205c45c257356b3bf2bf10505b0930e40b50930005c857351d2670e42540b50930005dd5d15cd2660b01c03832691660b5093000c1a4162652111662b22691660b5093000c1a4162632111bf3822691660b5093000c1a4162612111be3812691660b5093000c1a41625f2111bd3802691660b5093000c1a41625d2111bb2b12691660b5093000c1a41626320f1ba2a52691660b5093000c1a41626120f1b72a42691660b5093000c1a41625f20f1b637f2691660b5093000c1a41625d20f1af37e2691660b5093000c1a41625f20b1ad37d2691660b5093000c1a41625d20b1ac37c2691660b5093000c1a41625d2091211090b5093c71121000415267109214c711210004132671ab215c711210004112671a5144c7112100040f267144143c7112100040d267143213c7112100040b2671a427b0b5093c711210004132651a237b0b5093c711210004112631a037ac7112100040d2630983790b5093c7112100040d25f02009864c020a26000cc72c90009a81050000a064c020a26000cc72c90007fa1050a03786442b4a26000cc72c90009a07f210719f3776442b4a26000cc72c90007f2105151151640038a26000cc72c900099c7ee1070381ab640038a26000cc72c900099c10519e085640038a26000cc72c90007ee1050852b063f042a26000cc72c900099b10704215863f042a26000cc72c900099b7ed10515837663a2b3a26000cc72c90007e910b19d37563a2b3a26000cc72c90007e810518629363821ea26000cc72c90007e710b17329263821ea26000cc72c90007e610514f14f636023a26000cc72c90009927e4107023374636023a26000cc72c9000992105162059636023a26000cc72c90007e41050591bd632017a26000cc72c900098e7e01070170a8632017a26000cc72c900098e1050a8073632017a26000cc72c90007e01050733736310caa26000cc72c900098d1070ca1356310caa26000cc72c900098d7df10513516262f04aa26000cc72c900098b10704a17362f04aa26000cc72c90007dd10715715762f04aa26000cc72c900098b7dd105114372628371a26000cc72c90007d610509209262600fa26000cc72c90007d510b00f0a162600fa26000cc72c90009827d41070a107b62600fa26000cc72c900098210507b03262600fa26000cc72c90007d41050323706240aba26000cc72c90009807d21070ab36f6240aba26000cc72c90007d210506106162200da26000cc72c90007d110b00d18662200da26000cc72c900097e7d01070ff05662200da26000cc72c900097e10505602d62200da26000cc72c90007d010502d11462102ba26000cc72c900097d10702b08362102ba26000cc72c900097d7cf1050830ff61f01fa26000cc72c900097b10701f10561f01fa26000cc72c90007cd10710509c61f01fa26000cc72c900097b7cd10509c36e61b36da26000cc72c90009777c910519c1b7619132a26000cc72c9000975107132268619132a26000cc72c90009757c710516f16f617031a26000cc72c90007c410b03119b617031a26000cc72c900097310719b0c5617031a26000cc72c90007c51070c5206617031a26000cc72c90009737c510519a1c2615072a26000cc72c90009711070721ad615072a26000cc72c90007c3107185267615072a26,
0x110600a5cd1aa10502d92911b7d10130005764172bf10a0af15316457b1471b516b10400a1071052bc0122b92472b72362b51ec2b31eb2bb24810b091000bc45255212be1470071b71681b503e3670521b107a6ce0588800886d209e0020031b916300901c1b31046bb1015131371bb00100700450d1250051277c3185000bc45255212bd10710500b26301b26102825d04725f06526504877901a77102776d04e79703c0b00110af0ab51d0368cf2a658939657303a7cd1057373955dc08498e0177e105e58716e5e01505cb0395c31775bf0b65e911999202397d02b97513297107299b04210600a10505952006e7e50263be01e58b0d93bb0d57390b972005d3b910d20c0db20902572808e2111703b50dc57a12a05f09420b03f2070953bd09b10b00d3c101d2130027240628d20d87d009ac1b0060005775253b62bf2660590ab1535ea0cb99c0387ef0305953949473938f10bb53f1df36216d3652500040033612511b91031b114b00915c1b50a96ce1066cd2236cb1c16c32bc1b217b5222bb8d43925782ba7d20ab52f2b598117a9373915cf39053438f00317e53038e7881a877d38d41401840f38c41722658716e20902520b03f21117072808e72406257a0415760137d40a17d00ff98302e97f0575d105a5cd0444131a277f04677b0ee26400b25d38b4112b640d2b840b2b793838a3690050070042130025db13626111d26306d25f18cbc5015c1b00698d0ca78a04578e03593c1150005e15dd58852552151c3bf2bf2661070af0590ab03e1b40076ce24f1b704d35f1b46cb06b88b14c1b116c0040031b916300917b00317e3690051bb001007004000bc453553152e52552352151c1b217b25c6d13891b00071b511e1b70e61b92b96d30a56cf0cc6df1d60005315255235211ba1b200917b00b26313126111d78a0455dc08498e0177e105e58716e20918926707926504625f05025d04f77e05a0ae0110b117b52512a5d002e9820a12110e13b50dc10600a21300205f09420f07420b03f207095105032c1b0068d20d87240623b724e7d504100057a5772bf10a05912a00300309e0050fa6d307a6c41941b00071b71c31b51cc3bf1bc5173888c52718c33875340c21b916378e1d500901c93d1836bb1011b31044160181bb00100700451512f5131d150f19250d19151d10a415109bc503726600b5e015026301b26102825d04740f09d40b0f925f06540d0c12650484130bf4110bd9920237770eb77901a77102776f13091d05b91b0b076d04e91905376919079703c94508c76718f7e50260b001158b0d90af1897390be71613d7140bc20800820d1b23b91b15670b37c112a2110e13b50dc2130025c90d05cb0395c31775c11765bf0b65690975bd04c5bb04b5e91195b9019c1b0063bd09b97b01f97d02b97513297319b9710727c318596f06096d07099b04296b0160008d357a5253b62bf20e20a20610705e05912a00300307800506b6e30ae6ca04d1b60071b310451326e1b51721b916300901c6bb1011b123d1bb0010070045111d452006ebc50150008d38c48c253552551c51450e50c3bf1bc18941338640d2b840b2b793c11541706c26504625f05025d04f5e015092c08977e05a9920235d002e7e50269820a158b0d97d50417390be00057a2bf2091070af0591892a28d60f33be01e3c101d3bb0d5728055000c1a57a5253bc3b83b63b420d05e0591b21bc26000b26710941401840f38526306d4112b67980af94615378e03593c1155ea0cb5e015099c0389920237ef0307e50265951c458b0d97431547390be00041641240c40a2bf26425e25c2091070af05918915a41601877f07941510926600b26301b26102825d04740f09d25f06540b0f940d0c12650484130bf4110bd77901a77102791d05b76d04e91b0b091905379703c94508c5cb0395c31775c11765bf0b65bd04c5e911997d02b97513297319b97107296f06099b04210600a1050327d504100057a5242bf10a0b117b27220d13320912b7250942070c70008d35773b63b421221005f17900820b06f20d13320912b72905f72509420f13b2070c705e1350590d88d31b13b801e3bd1413b51b23c101d213002211169000c1a8e05a159557b5773be3ba3b614128f8f00a2743,
0x11040020035cb0395c31775bf0b65131375e911900512797d02b9751329710727c318599b04210600a10502d3bf06e7d10221b916352114700901c5241672130026bb101c1b0103690051bb00100700450d125bc500e2bc01220f07420b03f2070952b92472b72362b51ec2b31eb2bb2487240628d20d810b09100057a5772be05904b11b57712a57b03810b03105804b7c518d0005bc58256a2bf2670b103110e00800321000800502100307c2090da20f0fc2070fb20d05520b06f54b12673d15f73b19672905f74f03405e12f57303a7cd09c97a0d05c80eb56513c7bf09f57a0415a002c58e15e58c1957d40327fa0a07e81867e614f10400a10707096c04b5ba10a3b724e57611b8a62376f80fd10b0312130025670ba4160183690051bb0010070047c518dc1b00691905340f1444111a54131ab41510940d14340b1a4bc50370005bc58256a2bf2670b105804b10e00800321000800502100307c2090da20f0fc2070fb20d05520b06f54b12673d15f73b19672905f74f03405e12f57303a57a0415a002c58e15e58c1957cd09c7d40327fa0a07e81867e614f10400a10701f97a0d05c80eb56539e91739d3b724e8a62376f80fd57611b4160183690051bb00100700410b03121300240f1444111a54131ab41510940d14340b1a4bc50377c518dc1b0060005ba58256a5662bf2670b105810a2bd21000820739c51d10a20d13320f1ca20b1887201c97142787770eb20912b72509405e12f3b724e57308657611b41601810b03121300240f1444111a54131ab41510940d14340b1a47c518dc1b0069250690005c858256a5665642bf2670b10580eb14071313e20600820b07620d05d2090bc71907572108b7150b520f0aa05a00c2110e121300205d0093b50dc000c1a58257757256a5665643b605e05812f0a62112bd71003d7201c905e00c05903805b0a757a15a00200377f0790051b55251046be1003612511b20071b51721b123d51512f5111d050f1921b91631b70ca00901c50d19152008d77a1595131d176f13076b1cf76919076718f92911b5730866bb1014160181bb00100700451d10a415109bc503726600b26301b26102825d04740f09d40b0f925f06540d0c12650484130bf4110bd7770eb92506977901a77102791d05b91b0b076d04e91905379703c94508c5cc0575c90d05cb0395c31775c11765bf0b65bd04c5bb04b5e91195b901956306a97e0ff97b01f97d02b97513297319b97107296f06096d07099b04296b0167bd0ef10600a21300205d00910502dc1b0067d10130005762bf10a0b111b03805f05f72808e8d60c000057b2bf26710a0590380b700200387d07100506b0070043661686ca04d000bc452151c50c1b70080ca01435f1b43671803651b388b14c8991113631df00400300317154239b79c39a5ee17c53e0c87982225300f878a2a79a019f94b3995ea0cb99c03894715293922652f2257f322a5993987ef0305951c45dc08498e0177e105e5871c67891747472297430d37350cf20a0db20d1337253975db1368d214d53d22198d0ca3612511b91631b51721b123d00901c52008d51512f5111d050f19250d19177a15976f13076b1cf76919079703c76718f5cc0575c11765bd04c5bb04b5e91195b901997e0ff97319b96f06096d07099b04296b01610600a0b001110502d0af15392911b7d10135771646bb1012130024160183690051bb0010070042110e1c1b00640f1444111a54131ab41510940d14340b1a4bc50373b715b3b511c2090250008d77292bf26710a05e05903800300307800506b6e30ae6ca04d1b60071b91631b51721b31041b123d00901c51d10a51512f5131d15111d050f19250d1915340c27770eb76f13076d04e76b1cf76919076718f78e1d50b00110af1155e01505c90d05c11765bf0b65bd04c5bb04b5b901999202397b01f97319b97107296f06096d07096b01610600a10505952006e5240f193d1837e50263be01e58b0d93bb0d57390b96bb1013b910d20c0084160181bb0010070043c101d2130022110e120f07420b03f40f1444111a54131ab41510940d14340b1a4bc5037c1b00620902520714e3bd0543b511c7240628d20d83b724e0008d77295772bf26710a05e0591640ff97f057,
0x136401436707135f18236318188c11287c0b73612511b50e71b10e96de0d45300337e001798f0845dd04578b11d1b916352002200901c7d00ff6bb10197f0573690051bb0015cd04450d125bc500e77b0820002bd2611070af0030711693b712c3bf0ea000c1a21105e0940071b70ae1b307f6e20785340291b50e71b10e97e40236de0d49931505300335e10357e001778f06d98f08426200b5dd1c026108226707926504625f05025d04f77a04477e05a0ae0110b11989141974160de46d1495cc05797e0ff7d102252120456203d7111132100707250945d002e5b90190020031b91639820a196b01600901c10600a6bb101105032c1b0101bb0017d502450d125bc500e2bc0122b92472b72362b51ec2b31eb2bb24800517500715557605810b0910005242be05f07000b26313126111d78a0455dc08498e0177e10335310d46df0e91b00071b31b91b71c71b514a3bf2278c01fe3b40c750f2af20600820f0707bf12920912b20d05520b06f72905f26707926504625f05025d04f57a06c77e05a92c0890ae0110b11989141974160de46d1495d002e5b901956203d0020031b91639820a196b0167110a600901c10600a2130026bb101105032c1b0101bb0017d502450d125bc500e2bc0127250942b92472b72362b51ec2b31eb2bb24800517500715557605810b0910005242be21005f0700071b70ae1b307f1b10e96e20786de0d45340295300337e40237e001799315098f0845e10355dd04578f06d78b13126200b2610287713a11b50dd91e1b856c3a03bc13b71b2660020031b916300901c6bb1011bb00100700400512750d125bc500e2bc0122b92472b72362b51ec2b31eb2bb24810b0912bf06a56203d71121d5c31779751327bd0ef00041726626425e25c20f1070af05f07000b26111d26306d26707926504625f05025d04f78a04578e03577e05a0ae0110b11989141974160de46d14956203d05e00c05b0a75dc08498e0177e103353111288d0ad36401436312e5e01509920237e50295350786e307f1b20073612511b503e1b10ac6ce0587110a62110705d002e5b90191b71689820a196b01636707135f18210600a87c0b71050320020037d50240051755251475200227d01651b916300901c21300205d0096bb101c1b0103690051bb00100700450d125bc500e2bc0122b92472b72362b51ec2b31eb2bb24810b09105904b0005762be05811d26000b78a04526306d26707926504625f05025d04f5dc08478e03577e05a5e015098e0170ae0119920237e10330b11987e502953111291419753507888d0ad4160de6e307f3640145d002e46d1495b90191b20073612511b71689820a196b0161b503e1b10ac36707136312e35f18210600a6ce05887c0b71050320020037d502400517556203d52514705e0ea1b91635200223be16900901c7d01653b712c6bb101711113c1b0103690051bb00100700450d125bc500e2bc0122b92472b72362b51ec2b31eb2bb24810b0910005762be2110701d578f0c226600b26301b26102825d04725f06526504877901a77102776d04e79703c0b00110af11593d1834160de46d2be58b2bf8e70a43ba01e3b910d21116905f05f20902520714e3bf0f13bd0543b715b3b511c72808e8d60c057a1675e01509920237e50295350786e307f5cb0395c31775bf0b65e91191b20071b716897d02b97513297107299b0421b503e1b10ac36707110600a6ce05887c0b71050320020037d50240051755251475200227d016557704b1b916300901c3c101d6bb101c1b0101bb00100700450d125bc500e2bc0122b92472b72362b51ec2b31eb2bb24810b0910002be05904b14752006e5240f13be01e3bb0d53b910d20c0082110e12090253b715b72808e8d60c057a04b3bd09b8d20d83b50dc3c101d213002c1b010bc500e2bc0122b92472b72362b51ec2b31eb2bb24805f09420f07420b03f20709510b0917240620005772be05904b00b2670c226301b26102825d04725f06526504878e1d577901a77102776d04e79703c0b00110af11593d1834160de46d2be58b0d97390b920c0082091cc21139f5e01509920237e502953518b8911073640143630f71b40071b71683670523610f035f0d61b107a8800886d209e1b3,
0x1009c1b0062be01000052526610701703d05e00c05b0e07110a605912a3b724e2111be57601341706c7d00ff92c08997f0575d002e5cd04410b0499820a10ae01156909756306a7d50410b10127c31857bd0ef57b01677b08221300205d009c1b0062be01000052526626110701718c78e0355e01509920237e502658b0d97390b920c0db20b1ad25e00b26301641326440f26340b26225d1465d10ed9281aa2650ee26108277a0445cc05797e0ff4171537d10135770ab2090253b715b72808e8d60c026703805800c05b0b205f03d0ae01156306a7110a610b00f0b10127bd0ef2111707d402a2bd00e21300205d009c1b0062be01000057b5251070163a692d3a54140184111a040d09877e3a40005d052541641240e40a2630af01600b2650ee25d14677a0445cc05797e0ff7d10222670c226306d25f18c78e0355e01509920237e502952110526107153518b8911073640143630f71b40071b71681b107a3670523610f035f0d66d209e8800881b31045240170020030051271b916300901c6bb1013690051bb001007004bc500e5131370ae0110b10127c318510600a10b12350d1251050160002bd00e11000400300317153003353e0675423a33b50dc21109405f03474e12654a0d157a0417d403200901c6bb1013690051bb0010070045200225a002c50d125bc500e7e00737ee0857d002d7f21517fa0a0213002c1b0062be0100002bd10501603126600b26301b77901a5cb03997d02b26102825d0477710275c31779751325830407dd15756b0517c50c525f06576d04e5bf0b69710725bd04c96f06026504879703c5e911999b0422be0100001070b10120195b819896b01691419741601841510926600b26301b40f0c926102825d04725f06540b0f940d0c14130bf4110bd26504877901a91f06477102776d04e91b0b091905394508c79703c5cb0395c31775bf0b65bd04c5e911997d02b97513297107296f06099b04210600a10502d7d102252114756203d71101fbc500e2bc0122b92472b72362b51ec2b31eb2bb24805e01010b0915240240b00110af04a0002be01000b26306d25f18c78e0355e01509920237e502953518b8911073640143630f71b40071b71681b107a3670523610f035f0d626708d2650ee25d1462610716d209e88008877a0441b31040020035cc05751313700512797e0ff7c318510600a1b916310502d00901c7d10226bb1015211473690051bb00100700450d125bc500e2bc0122b92472b72362b51ec2b31eb2bb24810b0915240240002be0af04a3a22120a621111350d1250007112bd01f1b856c09671a13820600820d05d72108b5730869250695c90d097b01f20f0aa5830b893505c5d90d298b04a20b07671907556b0ec91d05b5c117697319b2090bc7150b505a00c21109421300205d009c1b01057605805904b5670ba41601841510926600b26301b26102825d04740f0c940b0f925f06540d0c12650484130bf4110bd77901a77102791f06491b0b076d04e91905379703c94508c5cb0395c31775bf0b65bd04c5e911997d02b97513297107296f06099b04210600a10502d7d1022521147bc500e2bc0122b92472b72362b51ec2b31eb2bb24810b0915240240002be0b105e01000820d05d20713820b0762090bc72108b71b0967190757150b520f0aa05a00c21109405f0705730865830b856d1b856b0ec5670ba41601841510926600b26301b26102825d04740f09d40b0f925f06540d0c12650484130bf4110bd92506977901a93505c77102791f06491d05b91b0b076d04e91905379703c94508c0b00115c90d05cb0395d90d25c31775c11765bf0b65bd04c5e91190af01797b01f97d02b98b04a97513297319b97107296f06099b04210600a1050327d502400200300517500901c21300205d0096bb101c1b0101bb00150d125bc500e2bc0122b92472b72362b51ec2b31eb2bb24857605810b09105904b0071550005242be0240d46df0e75300337e00171b40071b70ae98f0845dd04578b1311b307f1b11c56e20785340297e40239931505e103578f06d26200b1b916326707926504625f05025d04f00901c77e05a6bb1015d002e1bb0019820a150d125bc500e7d50242610710005242bd1070af0030170ad,
0x105751e087bc501598e0a898207b97e0566cc0f22be01000052150c3bf26626025e25c1b710505b00800501c15f05e01973c0da72902520801758e15e7e818610400a10b00f7d402a1070122be01000057b5242100b101700b2671ab2651a24120184111a926301b92708077901a5cb03997d0837ce0435740b48d00d741522c51e0875160fa6cc14b6c41941b02513600143633ac36722435f1b48813ab1b511e6d33aa88b14c3651d98791d80040031b916300901c5222bb40d2178d43a95782ba40b1a792121652f3a87273a751d0368cf03b0031713690051bb00157309352006e53011a53e0bb5422c2bc50153be1413bb0e32070c67232657d20610071554170ec40f0c925d04726122b25f10c91d05b91f06477102777310b5c11765c31775c517897319a97516f97719c7c40517c60667c815d56a07556c0968d20778e214256e1938f00a28f42c18e10e505a00c05f05f20d05d7472297430d37350cf72806f72503f72118871c1d371a18471807620a0173b724e58605e59403057601359822a5a002c7e00737ee0857d002d7f21517fa0a010400a10b00f0590167d402a10701205d009c1b0062be01000057b5242102080b10172ae1b40071b92b91b12c01b70e61b31d76ca15c6cf0cc6df1d600053152352151c1ba00901c00820f0fc2070fb73b19605e01920d05572901758c1957e614f10400a10b00f7d402a107012213002c1b0062be01000057b52421020a2080b10170e32090be20712d7380638e70a43ba01e3bf0f13b91353b724e58605e59403057601358a0263bd0547e00737ee0857d002d7e40598d608a10400a05a00c10b00f0590167d402a20d0553b50dc1070123c101d05d009c1b0062be01000072857b52421005e01913f10400a05a00c10b00f0590167d402a05f05f20c0db10701221300205d009c1b0062be01000072957b21020a2080b10170d97390b920c00821109405f05f20902572808e20f07420b03f20709572406257601358a0267d002d7e405910400a10b00f7d402a107012213002c1b0062be01000057b0590161bd25e00b25d1bb2631bf2651662611be267017417019210012c1b0062be01000010701206d26200b2650ee26108278e0355e015099202377a0445cc05797e0ff25d1ac25f1ad7e502658b2bf7d101357706272503f20a0db20d0d58e70a43ba01e3b910d3b715b20714e3bf0f13bd0548d60c020902572808e57a01c05800c05b0b23b50dc05f03d56306a0ae0110b10125250167bd0ef2670174170197110a62bd00e3c101d21300205d009c1b0062be01000021010701212a57615610b04956306a0b10122670177bd0ef2be01000057a10705901c0192100a671003d05e00c05b0e05690977c318505912a3b724e57615357b01c10b0490ae01156306a0b10127bd0ef21300205d009c1b0062be0100004171070190d53ba01e20c0db3b910d2090253bf0f13bd05420b03f20709572808e8d60c072406205800c3b50dc05f03d7110a605b0e02110193b724e5761530ae01156909756306a10b00f0b10125250167c31857bd0ef7d402a3c101d21300205d009c1b0062be01000057b41710701c02100400354b10200307d50c1138a62376bb10171003d3690051bb00100715556306abc501500910e5250167bd0ef3be22805e094c1b0062be01000057721110701902100400354b10200307d50c11300910e2100a671003d05e00c05903857a15a77f07905b0e03b724e57615310b0498a62376bb1010ae01156909756306a4160183690051bb0010070040b10125250167c31857bd0ef40f1444111a54131ab41510940d14340b1a4bc503721300205d009c1b0062be01000026710701702100400354b10200307d50c11300910e2100a671003d05e00c05b0e005912a3b724e5761538a62376bb1014160183690051bb00100700440f1444111a54131ab41510940d14340b1a4bc503726601757b01610b0490ae01156909756306a0b10127c31857bd0ef21300205d009c1b0062be01000052510701615657712a05800c05b0b205f03d7110a62111bf26200b26504625f05025d04f41706c77e05a92c0895d002e9820a17d504126101710b0490ae01156306a57b0160b10127bd0ef2bd00e21300205d,
0x10567d002d7fa0a07e614fbc50158e311a1070122bd00e21300205d009c1b0062be0100005c45c256b5303bf36236035e21020c20810505b0050293b888d3b73660143651d98791d851d0368cf03b5730935c317797516f7c606656c16156a0e88c81608c61395160fa51413a0040033630f70090a53610df35f0c36d211e6c422e6c20a91b40071b10325bf0b65263b69711228d83b51b30297c209757c3b45310221b703126122b5681347d609225d12172b3b37212ac25f10c77310b5c517897719c7c815d56e19371c3b271613d4170ba0030231b902b3690051bb00100700491905353e0bb534116bc50155bd04c3be01e96f17f3bb0a43bd0547c00b38f00a28e60638d608a5660b55240193b913505a00c3b50dc0b01c03b724e05f15f5dc0845940305d002e5cc05757601358a02658e15e98e0a87ee08598207b97e0567d002d7e40597e818610400a10b00f0590167d402a74315473c0da7390be7290257140bc1070123c101d05d009c1b0062be01000057b2662102090221a24120184111a941522c26400b25f06540d26126301b40b0ce40f0c926102825d04777901a92708091f0647710275cb0395c317797d08397516f4170c47ce0437c60665740b456c1618d00d78c816051e0875160fa0040030093b176d04e91b0b06d43b00b01c00070045dc0845d002e5cc057bc501598e0a898207b97e0566cc14b6c41942be0100005be5273bf2661b110505b00203201c50d1025201db54a0218a62376bb1010040033690051bb0010070040090a5bc50156d21da6ce0e60005253bf26626025e25c1b710505b00203129b6e23af008163000bc45351b902b00b26509026301b25d12126122b25f10c78708f77901a4170c477310b0b01c02670e45d90d25c90d05cb03998b11420800897b09c97d0837dc04020f0747cc03a7ce0435820a372407757203b5740b48de0f68d306e8ce0368d00d752c2305210cc51c15c51e2c50080030053ae2113ad6de1d76cd22320b0cf2071877341425dc08458605e5d002e5cc05757601300700420d05d98e0a87e007398207b97e0567d002dbc50158e311a6db21f6ce1066cb1c1213002c1b0062be0100007205c45303bf1b310505b0020290071b71681b9163bc522050d07d1b518a0090a51b30cd1b107a3670526bb1016ec1176d209e88008800053f5355251ba0030230071b91631b71681b518a0090a51b30cd1b107a36705250d07d6ec1176d209e8800880020226bb1011bb001bc501500053f5355315253bf26626025e25c10505b0220bd94508c5e911999b1587ec0685921188ee22f53c11189818041001841319993505c5d90d241522c40f09d98b11491f06491d05b7dc0405c31775c11765820a397516f97319a8de0f67c60667c405152c0f556c16156a0e88880f48c81608c61393660145160fa51413a3630f735f0c36c422e6c20a91b40071b102436524b3611a140b0f987d25b4170ba40d0c191b0b09190535bf0b65bd04c97112296f17f7c20977c00b35681345660b571613d7140bc2080082070951b70e61b31066cf1db1b916300400300902320f07420b03f7240778d306e52102221117020d13f0b01c057a0b15dc0845d002e5cc05757601310b1733690051bb00100700498e0a898207b97e0567d002d7e614fbc50151070122bd00e213002c1b0062be01000053f5355315253bf26626025e25c10505b0020221a688d1816df0e936201436705235f0d68801083690056d307a000bc45315253643601b10080050240ac1b00071b31d76df1d61b71da1b91031b503e6d30a56ce16a0005315255201ba0090230071b92c41b12c31b511e1b70e61b31d76ed22d6d30a56cf0cc6df1d60080221bb001bc501500053f5355315255213bf26626025e25c10505b00202224f35f0c36cf03e1b401f1b701c50d10254a0218a62376bb1010040031b116c3690051bb001007004bc501500053f5355315255213bf26626025e25c10505b0080020221df36216d3612513652501b20071b91631bb001000bc453f5355251b61b41b000800501f09078708f26400b5d90d226301b98b11477901a7dc0405cb0395820a397d0838de0f67ce04352c0f55740b48880f40b01c08d00d73661685dc0845d002e5cc,
0x12631ba25d1af25f1b62611b75820aa20e0084170c420b0d320712d5740b47420a273806320d13f05a00c05f1798d21ae52016a8d00d751e2c58f10bb53f22d6ec2c46cf1036cd3c11b80071b307f1b11c56e220a3b511c1b71da6d30a50080148d60f35240170b01c03b724e5dc0845940305d002e5cc05757601358a02698e0a87ee08598207b97e0567d002d7e405910400a1bb00110b00fbc50150590167d402a2090221b50298e711610701221300205d009c1b0062be01000057b5343bf26621001402040c01825e00b40f0c926102891f0647710275c317797516f7c606656c1618c81605160fa6c41941b00071b30334130bf26504894508c79703c5e911999b1587ec0685921188ee22f53c11126301b25d08140b0ce77901a9270805cb03997d0837ce0435740b48d00d751e3c041517d4170864111459250695c90d097b09c7cc03a57203b8ce03651c1d88981b387a3bf8781d936401435f0d63610f08801086d30321b716836724d3633be89125705a00c05f03450d10274e12654a0210040030030311b91630b01c05dc0845d002e5cc0575a002c98e0a898207b97e0567fa0a08a62376bb10110400a3690051bb00100700410b00fbc50150590167d402a10701221300205d009c1b0062be01000057b5345253bf2661b400801408f5d90d278609098b11426400b7dc0402631ba25d1af25f1b62611b75820aa20e00820713820b07671b09671907556d06656b0517c716f7c519a9741779721762090225c20645c005b26714491e0c991c09d40e01840d0c19190532110945bd04c05f03496f17f74e1267c00b354a0215661d257a0b18a62378c21d45760135a002c10b1733690055101b520d13f7d002d7fa0a07e614fbc50156be1001070122bd00e21300205d009c1b0062be01000052550c41641441241040a3bf1b31050b105b0050330cd1b20071b107a0006d31ba1b81b61b40320523661681b60071b30cd1b107a6d209e88008850d07d6bb1011bb001000bc45251b81b400303100b25f1b625d1af2631ba2611b72650904170b878708f93505c5d90d298b1147dc0405820aa20e00820b0d37420a28f10bb53f11720712d73806320d13f05a00c05f03474e12654a07c0020030053bd8e71165350296ed18a6e229a0090a56d211e5240170b01c05dc0845940305d002e5cc0575760135a002c58a02698e0a87ee08598207b97e0567d002d7fa0a07e40598a62376f80fd10400a3690051bb00100700410b00fbc50150590167d402a20902210701221300205d009c1b0062be01000057b3bf2662101b502918b8911073640143630f73670523610f035f0d68800880020030050290090a55240170b01c05dc0845d002e5cc05798e0a898207b97e05610400a36900500700410b00f6d211ebc50157d402a1070122be01000057b5353bf2662101b50290143651b33670f48991118890f553d22f52d0f68ef1188df0a35930685830407ed1587dd11499a11998a0d25e803c5d808f79604878609026400b26301b77901a5cb03997d0837ce04357407e7220c620600820f07420b03f7240778d306e52124f25f10c53002977310b5c517897719c7c815d56e3bc8ca3bb5183ba25d04756a0e88c613951413a3610df35f0c36cf03e6c63b92610287710275c317797516f7c606656c1618c81605160fa6c422e6c20a920d13f05a00c3630f705f0340b01c000902f74e1265dc0845d002e5cc0575760135a002c54a02198e0a898207b97e0567d002d7fa0a08a62376f80fd10400a1b107a3690051bb00110b00f2090226d211ebc50150590167d402a10701221300205d009c1b0062be01000057b5353bf2662101b50050290184111a541510940d14340b1a426600b2631ba2650904131994170ec40f0c926102825d04725f10c78708f93505c91d05b91f06477102777310b0b010f1b40071b107a6d21088810523660141b316d1b704d3651d96cb06b8791d851d0368cf03b5730937211ca5d90d298b1147dc0405240195820aa1b916305f0347290db20e00800902f74e12620b0cf20718754a0215c117673414257a0b18a62376f80fd97319a5dc08458605e5d002e5cc0575760135a002c10b1733690051bb0017c405198e0a87e007398207b97e,
0x11b60071b31041b101b51300b05a00c05f03450d10274e12654a0210040030090320030313b53c41b902b3bb0a48e629c5240175340141b50290b01c05dc0845d002e5cc0575a002c98e0a898207b97e0567fa0a010400a8a62376bb10110b00f3690051bb0010070040590167d402abc501520902210701221300205d009c1b0062be01000057b3bf2662100070935c51785c317757203b97719c97516f8ce0367c815d7c606651c06b56e19356c09656a0756ca04d72118871c1d371a1847180762be01000050c3bf26621020b1b710505b0080050331b625e01c2611b750d10254a0210040030090320030311b902b1b50295340142670e457203b52006e8ce0364170b88d207725d0813be01e5820aa72507477901a3bb0e33bd0e23b91353b724e5c90d020e0085cb03958605e59403057601397b09c20d13f97d0837e00737ee0857d002d10400a8a62376bb10193505c10b00f3690051bb0010070045d90d205a00c5240170590167d402a1070123c101d21300205d009c1b0062be010000bc498a8c07cf7cd57b51f51d3b421020a2082061b70b105e0242ab86f2076c12a93661681b600b50d10254a0218a62376bb1010040030030313690051bb0010070041b902bbc50150005355255133bf2662102081b410505b00800b09078708f26400b2631ba25d1af5d90d298b1147dc04025f1b62611b75820aa20e0082070244170ba9190535bd04c96f17f7c00b35661d25142838c21d48701ea5101b58693c336216d5201db6ce1066be10036525036125120b0d37420a205f0348f10bb74e12650d1021b200753f01f54a0211b101b20d13f0040030b01c00030318a62376bb1015dc0845940305d002e5cc0575760135a002c1b902b3690051bb00100700498e0a87ee08598207b97e0567d002d7fa0a0bc501521300205d009c1b0062be0100005355255133bf2662102081b61b410505b00800b2526bb1011bb001bc50157220c600086853e5215155133bf20700502408f5d90d278609098b11426400b7dc04025f1b65820aa20e00820718720b0cf7341428e311a5310242610287710275c317797516f7c606656c1613651073610f08c816089020088010826301b5160fa6e31c56d307a25d08177901a5cb03997d0834170c47ce0435740b48d00d751e0876cc14b6c419420902253401452401721109405f03474e12600902f54a02120d13f8a62376f80fd0b01c057a0b13690051bb0015dc08458605e5d002e5cc0575760135a002c10b173bc501598e0a87e007398207b97e0567d002d7fa0a07e614f1070122bd00e21300205d009c1b0062be0100003bf2661b110505b00500201b00b2631ba25d1af25f1b62611b720e0082070c672307e5750437cf08397c0395ca0809260ce40a01840f09d40d0c191d05b5c117697319a7c405156a0e826509041319941517d4111454170ba78708f93505c2670e49250699190535d90d25c90d05bd04c98b11497b09c96f17f20b0d37dc0407cc03a7c00b37420a25820a357203b5661d220d13f05a00c05f1248c61398c52c78f10bb53f22d8de0f652c2308ce03651c15c5142c85131a36ec2c36db3c26cb2c06c31b06c02598c21d45101fb3b91fc1b00071b71da6bf1288fd2c63bd0548d60f36d30a51b303259403054b02f7ee0856f80fd10400a1bb00110b00f524017bc50150590167d402a10701221300205d009c1b0062be01000057b3bf3ba2102081b81b40b100903202025e00b40c01826301b25d08140b0ce26102877901a9270807710275cb0395c317797d08397516f7ce0437c606657407e56c0967220c671a13820600820f07420b03f7240778d306e5210cc26509041319978708f93505c5d90d298b1147dc0405820a38de0f652c2306db21f41517d4111452670e49250695c90d097b09c7cc03a57203b8ce03651c15c6cb1c14170ec40f09d91d05b5c117697319a7c405156a0e88c61395142c86c32bc20d13f05a00c05f1248c52c75131a36c020d3b91fc5760138fd2c67d002d54b02f3bd05410400a6f80fd8d60f310b00f1bb0015240170590167d402abc50156ce10610701221300205d009c1b0062be01000057b3bf3ba2102081b30b100903208f5d90d278609098b11426400b7dc040,
0x109a20b06f6bb1016f80fd3690051bb001007004bc50153be00b1070122bd00e21300205d009c1b0062be01000072857720c20820605e01401e3bd0e23bb0e320d13f0b01c020902226703720700b3b91353b724e3b50dcbc401421109405a00c5dc08458605e5940305d002e5cc05757601305901698e0a87e00737ee08598207b97e0567d002d57a0b110400a10b01705f01a1070122bd00e3c101d05d009c1b0062be0100003be00b2282100082090da20f0fc2070fb73d15f73b19620d05520b06f58e15e58c19572905f7e81867e614f57a0b110400a10b1481070122bd00e213002c1b0062be0100003be05f01a0e320d0b92090be7380638e70a43ba01420700b3b724e05a00c3b913558605e59403057601358a0260590167e00737ee0857d002d7e405957a0b110400a10b0173b50dc2110941070122bd00e05d009c1b0062be010000bc43be05e01400300302300902f53e0c85340c254a1207980af78e0357a411f2661c00ae0110b113f20c0db20902572808a5240e58d705420b03f7240778d309b0050148e01413bc01e3b724e05a00c3b91355dc0845940305d002e5cc0575760135ea0cb5a002c5f60995e015005901698e0a87ee08598207b97e0567d002d99c19e7fa0a09a80009921626f80fd57a0b110400a1bb00100700410b0173b50dc2110941070122bd00e3c101d21300205d009c1b0062be010000bc43be3ba05e01400820d05520b06f2090da20f0fc2070fb7291ce73d23473b23305a00c05918e7110a657b02a21109458d23258f2317d500f05f1487e71737e919d56204921300205d009c1b0062be0100003be10b01700820d05520b06f2090da20f0fc2070fb7291ce73d23473b23305a00c05918e7110a657b02a21109458d23258f2317d500f05f1487e71737e919d56204910a00a10501410701221300205d009c1b0062be010000bc43be00501401e3bb0a43bd0548e60638d608a7390be7290252080143b913505a00c3b50dc21109405f03474e12605901654a0213b724e57a0b18a62375940305760135a002c58a02610b1733690057ee0857d002d7fa0a07e40597e614f1070122bd00e3c101d21300205d009c1b0062be010000bc43be1050050140b973806320c0e38e70a43ba01420700b3b913505a00c3b50dc21109405f03474e12605901654a0213b724e57a0b18a623758605e5940305760135a002c58a02610b1733690057e00737ee0857d002d7fa0a07e40597e614f1070122bd00e21300205d009c1b0062be010000bc43be2081050050140ca50d10251d0e41b601f0030231b116c5c90d053e0c852008d5300f85340c297b09c7980af77a04478a04578e0357cc03a1b510f2661c00ae01157208b0b113f72005d20c0e23bc01e20700b5240e53b913505a00c3b50dc21109405f03400902f74e12605901654a0218e01413b724e57a0b18a62376bb1016f80fd5dc0845940305d002e5cc0575760135ea0cb5a002c5e015010b1733690051bb00198e0a87ee08598207b97e0567d002d99c19e7fa0a09921627e614f1070122bd00e3c101d21300205d009c1b0062be010000bc43be3ba20810500501401f0040031b116c1b510f1b70ca00902f50d10251d0e46bb1016f80fd0030235c90d03690051bb00100700453e0c852008d5300f85340c254a12097b09cbc50377980af77a04478a04578e0357a411f7cc03a2661c00ae01157208b0b113f72005d20c0db20902520b03f72808a7240775240e58d70548d309b8e01413bc01e3bb0a48e60635dc0845940305d002e5cc0575ea0cb5a002c5f609958a0265e015098e0a87ee08598207b97e05699c19e7fa0a09a80007e405999216257a0b110400a10b00d2110947d009a73912d1070122bd00e3c101d213002c1b0062be0100005773be3b83b63b420705e05b00b02025e01c40c01840f0c926102825d08140b0ce91f06477102777901a9270805c317797516f7c606656c09671a1385cb03941319920602497d08393505c5d90d298b1147dc0405820a37ce0438de0f68c12275740b441517d41708641114552c0f550f2aa8d00d79250698880f486b1e95201db51e0875c90d097b09c7cc03a57203b8ce03651c06b36616820b0336ce0e66cc0f26ca04d6bd2a8,
0x100300910e00307c00502121000854b1262090da20f0fc2070fb74f03473d15f73b19620d05520b06f5a002c58e15e58c19572905f7fa0a07e81867e614f57a0b110400a10b14805e0008a62376f80fd3690051bb001007004bc50153be00b1070122bd00e213002c1b0062be01000000000820d05520b06f7291ce20f0fc2070fb73b2332090da73d23405a00c57b02a58d23258f23105918e7d500f7e71737e919d56204910a00a10502d7110a67d10132110ea5770003be00b10701221300205d009c1b0062be01000005e0000d097b09c5c80e47cc03a57203b8ce03651c0ca1b601f1b510f1b116c50d10200400300902f54a1205300f852008d7a411f78a04577a0440ae0110b10535bd04c00302396f17f53e0bb5341169180ba7c00b38f00a28e60635240195660b57431547390be7290257140bc41601820801440b1a440d14340f1444111a54131ab41510920d0175dc0845940305d002e5cc0575f609958a02605a00c05901626600798e0a87ee08598207b97e0569a80007e405957a0b110400a10b00d7d009a2110ea6bb1016f80fd3690051bb001007004bc50153be00b1070122bd00e05d009c1b0062be01000057705e0000af7990c85ea0cb53f01f1b70ca00400350d10200317e5240fe51d0e45c90d097b09c7cc03a57208b99c19e1b510f1b116c00902f54a1205300f852008d7a411f78a04577a0440ae0110b113f5341168e60637390b972005d5dc0845d002e5cc0575f609958a02698e0a898207b97e0569a80007e40596bb1016f80fd3690051bb001007004bc50153be00b2be01000026720d10505b0170d097b09c5c80e47cc03a57203b8ce03651c0ca1b601f00400350d1021b510f1b116c00317e00902f53e0c852008d5300f854a1207980af77a04478a0457a411f0ae0110b10c457407e5341168e606373912d7220c62060145240197290db20b01741601805a00c40b1a440d14340f1444111a54131ab4151095dc0845d002e5cc0575ea0cb5f609958a02605901626600798e0a898207b97e05699c19e9a80007e405957a0b110400a10b00d2110ea7d009a6bb1016f80fd3690051bb001007004bc50153be00b1070122bd00e21300205d009c1b0062be01000057720c20805e01401f1b116c5340c278e0351b70ca51d0368cf03b5730931b510f00400350d10200902f54a1207a411f5240fe0ae0110b105b0031715c51785c31775c117653011a5422c297719c97516f97319a8e21428f42c152006e7c815d7c606691c0ec7c405158605e59822a5e01508d207756e19356c09656a0757e00737f215199216274722953e0bb8f00a27430d37350cf72503f72118871c1d371a1847180765dc0845940305d002e5cc0575f609998e0a87ee08598207b97e0569a800010400a10b00d4160187d009a40d14340f1444111a54131ab41510940b1a46bb1016f80fd3690051bb001007004bc50153be00b1070122be01000057726720b05b0170d097b09c5c80e47cc03a57203b8ce03651c0ca1b601f50d1021b510f00400300317e1b116c00902f53e0c85300f85340c254a1207980af78a04578e0357a411f0ae0110b105c5d90d298b1149340b87dc0405820aa52006e8d207772507441601805a00c40f1444111a54131ab41510940d14340b1a45dc0845d002e5cc0575ea0cb5f60995e015052401905901626600798e0a898207b97e05699c19e9a800099216257a0b110400a10b00d20e0082110ea7d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4277992448 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4277992448) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4277992448 12 c_Sw_m5s4_4277992448 (by decide +kernel)

theorem lb_m5s4_4277992448 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4277992448 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4277992448 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4277992448

def f_m5s4_4294769664 (x : Fin 5 → Bool) : Bool := (4294769664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def c_Kw_m5s4_4294769664 : List ℕ := [0x1000000000000341000003bc002400000000000000009e000004e80044000ae40000000000000018e98b1700000000000000000000360b000239002bb0000000000000000000000000000000000000000000000000000000000000000000000003400000000000000000000000000000b4002f2110001600000000ad400000b500000000000000000000000000007b002608d40013eba31eb731ab300000003300031b0000000000000000000042433b984700000ae00000000000000000000000000000000000000000000000000082000000000000000000000033100000000000000000000000004212a0030400000002b600000000000032f000810000000000000000000041d0ebf86c002fdbf2fbad2fa000004180000000002c2002c1002b2000001f195450290003914c3812c34002d70007000223b5a22b5621000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d10015739400000e73ddca0000000000000000000000000000000000000000000000000000000000000000000000000000024d00000b4c004f4006ec0000248000004700096e2a0000000000000ddbe2abb1f11000000000000000ce000000000031c00000731c7689b73009c3ec87000000000000000000000000000000000000000000000000000000000000000000000000000002ed000002e5bd002a96ce2400000002b00000000000002a800249000b229db6411b482db100000000000000000000000000000048c84a88862840000000000000000000000000000000000000000ae00000000000000000000000000000000000000000000000303a8c000021e0000000000000ad00000000000000000000000aca9000000006c800000000000081400000000021c00000000f110e0480da168202002d4000ce44d124453b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032952d794775b000000000000000000000000000000000000000000000000000000000000003140000072e4f56800000000032256e320024c00000000002bd780026400000001d50017773cee000000007d0035e9bdd4000000000000000000000000000000000000000000000000000000000000000004fcbc8d8001b4df000000000000000000000030e0009bc8c835a0b700000000000000000241520000006b0ec761fc510000000000000000000000000000000000000000000000000000000003370000000000000cc000000000000000000000022900000bc000bbc002e000758000000000000d953900000541b949a5895d8c002126a5a869d3500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000364d8cc1131510000000000000000000000000000000000000000000000000086c0086800000005c97f0000000000295aed617300000000000000000208645de775dc00000000000000000000000000000000000000000000000000000000f85a0000000000002b1002a7864503805500000c58000000000192199e5791e300000000000000000000002e20000000000000000000000000c2089881c90000000000002e100000000004b400000000036600299002dd4c5a6695307d42f0902606c1201403024070500b,
0x10000000000000000000000018000000000000000a2c0000000002f50000000000000000000000000000a90000000000000000000000000000000000000000000000000000000000310000000000000000028a000000009300000000000000000000000000003d00000000000000000000a2400000410000000000000000000000288000200000000000000000000000000001c28ef840021083e0e8360c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ac00d2c000013c000000000000000000000000000000000000000000000000000000000000000000000000000000000000070400d400000302000000000051800d380000000000000038151c00d34000000000000000f90000000000000000031a000d2ded2200121000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145344007013e0000089a2500000000000000000000000000026c25751dc76d00000000000032100000000000000000000000639cd8a000003d40000000002f9000000000000000000000000000000000000000000000000000000000000000000000000174deb72000000036a00000002f60000000000000000000000144de40000000000000000000251de000000000000000000001cd55400000000000000000002c0002bf856beaf6bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034c4a4000017600000000000000000000000000000000000000000000000000000000000000000000009b8005ec000000000000000000000000000000009c000dac000000000265001d700000000008f899650f8624f447cf30000000000000000000000000000000000000000000000000000000000000030989d6ec9f264e00000000000000000000000000003552000000000000000000000cd400000000009d4914f2ee5500254000000000000000000000000000000000000000000000000000033600000001e700000002e4000000000000000000008b6e50035d0000000000b100000000da00000000b0ec50000000000000000000000297a5a95a529300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000272001b8d6800000000000000000000000000000000000000000000000000006c0000000000000c180000000002ac5aa30d64000024300000000000018400361d80000000000000000000000000000000000000000000000000004600000604000000000000ab8000007a68d0f59800000000000000000000007840000000000000000000000000000000000000000000000000000001658f52f8f0000000000000000000000000000000000020900000002a60012e6799d58c000008c0004a2391760c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001530034925c0029000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f00046400,
0x191c00001c4000000019023c00000008bb80310005fac80033aa100034f1900000000001b800000bf87d86dde0100000000000000000000000000000000000000000000000000000000000000000002e900000351daaa80033cc900000000000020a000000014d000002526b22c008e8c80000000000c80000000000000214000004e115879d29e0000000000bdc00000000000000000000002ac00000000000000000000000000000000000000011a6d400dda9f0000000000bd0aa000000000000000001431c400dd6a100000000009421d003748000018800002563c0004008a2600000000000308d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c00000578007434a8c4d000000000000000000000000000000000000000000000000000000000000000000003150000078800938008cd4c00000000000024a000003b400e0c00798000000000096001ce000007a4facec00d0b7f000009849a32f4494c000000000000000000000000000000000000000000000000000000000000000000000312e080028324c94005d46500000000000000000000001ac99c0057c0092f4347861000000000000313ccc00003732986f308a31ca6a94b3c000000000000000000000000000000000000000000000000000000000000cd0000037e000000016f38c000000000000000008a2e3cc8000037dbb800002183280000000df00000369002c90000000000494000000000000000e64d80000000a950b4280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000362560005b2710000000064000000000000000000000000000000000000000000000000000000000000000000000000000b18000000096a2b000000000000000003053a000564006be11d5c008bd18000000000091000000000020676c00d7d8500000001e80000000000000000000000000000000000000000000000000000000000000000000000001be2e800000001e057000000000000000abc000025936400385679b40046c91000000000000318000000029c57400001e01cc000000000000000000000000000000000000000000b800000000000000000000000000000029b000006218052400000000000000000002df000000029a00000000005b40000000a6000003670000000000000004328236800000002c40000000508000000000356d5754d4f52000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002340000000000000000000000000001a800000000000000000000000022c1d40000000000007c9f0001ec000f600000000000000000000000000002100000000000028f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003390ac0000000001f6000007b800000000000000000000000000000000000000f000000000000000000000000031e00000,
0x1001ea0000000000000000000000000db800dbe7700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ff0000000000000000000000000c430f0000000000000000000000000000000000000000001c371638000000000000000000000000000000000000000000000000000000000000000000032acac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000151376fd8b406de00000b2800000000000000000ca171baaecb9ee8bac000030b0030ac36170000081d9f590ffa4154c0400000000000000000000001212ba46927cdf17bded5f30000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dd996612c589615806016c5c1745e17edcb6edab66d897e5e9765c9023fd2246d1f46000000000000000000a2b36ccb2e16b398d63dd96b6d23b0f237ad15e969b41abb3dd30000000000001f8691ff7f9fb66ead7f5fc669273f9fa389f96728ca368e14997064ea9d6760588864e7e3f40f7d01a020000027f0b811018000028009c04078002f8d6074020340000196004000e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000001a4000000000000000000fc0000000000000002c0000000000000001e686000000000004c0000000000000000000000000000000000000000000033d0000000000000000400000000000000000036c0000000000009f415000000027c0000090800000000000003000a04009eef10000000000000000d8000000000000cb000000000000005c00000009e83200000000000000e000000027908800000009e00a00000a168719c0000000000000014145400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152000001f800000004597d0000000000000000000000000000000000000000000000000000000000000000000000000003a40000000501c6cf8000007400000001d8608b3000005ac000000030d0d00263a0c0053a66914000000040800000236a9c800000000000000000000000000000000000000000000000000cfc00000000000000000000c500000100000000035c9f37000000000000000000001030000016400000005285600000000000032dc7400000004d0000001c0a970000000000000000bcc00000000000000000000a8200000000000000000000032e00000000004cc000002d852370000000000000002487700000000004140000035127450000000132000000de130000000000108000001f09400000003340000000a74b6a8307000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d2000002f400558006e86800000000000000000000000000000000000000000000000000000000000000000001bc00000c7c0000000d3ce4,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000370000000000000000000000000000000000000000000000000000000000000002680036cd7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077d285700000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a5eb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_m5s4_4294769664 : List ℕ := PEqualNP.Library.LRAT.unpack 10 c_Kw_m5s4_4294769664

def c_Sw_m5s4_4294769664 : List ℕ := [0x100200a36901c00700c00910b00510a6f81a66bb1a4000bc454a50c1b32031098a61f000200a36901c00700c00910b00510a6f81346bb12f000bc454a50c1b119e0021b71a81b51a71b31a61b11346f91091b91a300200a00916300521054b06f5310dc7a50b578b0c30b00060af08976719e88c2ab2660112691f341320f41120e40f20d40d20c40b20b26320125f1f69531ee25d1f42612002652025f708b5cd07a5d80d75cf0b45d10b35dd09d5c81085c01075bc1065ba1058a61f07fb0667d11027dc1017d30db7d50c47e10b27cc1337c41327c01047be13136901c1bb00100700c0b505310a04746e1ec26b0100b3005c710fc64c03963202b62f01262600f6240da62201461f00b61701661300d611021a26000cc7277000bc45b93672c11632aa78b0c30b00060af0897672030b3005c710fc0005dc5b92650b42022027660890ae0060b108a77a1030b3005c710fc0005cc5b92630b42012a977e2a80b00060af0897671a00b3005c710fc0005d05b92610b42000060b108a0af08977a20a76719f0b3005c710fc0005cc5b925f0b41f62a777d2090b00060af0897672010b3005c710fc0005ce5b925d0b41f41f641602e41519841902dc710fc00041241040e40c40a2690b41f30021b71301b51a51b31a41b112f6ba0d91b91a300400a0091630030b01bb00100700c50c04286912d000bc47673672c126719e20552c1a17862006da2070ae0060b108a77a0b15200d86cf2a61b80021b72061b31631b519e1b10fe35f2a55cd07a5d80d77d11027dc1013651a236116536312e10a04787d07987116486b2080b510046e1ec0b3005c710fc62f012622014a26000cc72770003672c12671ba0091630021b92071b72061b519e1b31631b10fe6db20500800a0030b086912d3660253652783631f43611f335f1f20052a45102a35142a251c2a18a61f036901c1bb00100700c54b06f52c1a150e20450c042bc50152660112691ee76a2a07a529f76e29e77629d2652032632022611a025f19f25d2017862007681ff7660899140ff0ae0060b129c26b0100b3005c710fc0009535f65d95c95c15bd5bb5b90b41ee29b6ca0651b60021b10fe1b31631b519e00800a0030b01bb00100700c1b91fe86919d000bc451d50d36536236035e00427829a6c20881b40021b10fe1b316300800a0030b01bb00100700c1b91fd1b71fc86919c000bc451550d36336035e0041f42996be12c1b20021b10fe00800a0030b01bb00100700c1b50fd1b71fb1b91fa869162000bc451150d36135e0041f32986bd29700819b1b00021b919a1b71991b51f91b31f81bb1f7000bc450f50d35f0041f229636602536529536329436129335f2920008a63681f002e4171f641519841319741112b40f16140d16040b15f41902dc710fc0009152690b41ee1f446929146b2904671f24651f04631ee4611ec46d12a2c028fc710fc4711f3cc727700046e1ec01a2bb0382b90522b70372b504a2b30337bc04110a00810702298a28e1050d69831f54681f446d28d2bd01846b1962bf051bc400ec1a0fc2c128c46f28b46127846327946527a46727b62f01262600f60f0094711f32c3019109007a26000cc7277000c710fc01a2bb0382b90522b70372b504a2b30337bc04110a00810701b97a28a2bd0182bf051bc400e1050c2c1a0fc2c11f298f1f163202b61f00b60f0092c3019109007a26000cc7277000c7146727b01a2bb0382b90522b70372b504a2b30337bc04110a00810702c9722892bd0182bf051bc400e1050c2c1a0fc2c11f098f1ef63202b61701660f0092c3019109007a26000cc7277000c7146527a01a2bb0382b90522b70372b504a2b30337bc04110a00810703496e2882bd0182bf051bc400e1050d6c1a0fc2c11ee9831ed62600f61300d60f0092c3019109007a26000cc7277000c7146327901a2bb0382b90522b70372b504a2b30337bc04110a00810703696c2872bd0182bf051bc400e1050c2c1a0fc2c11ec98f1eb63202b61102160f0092c3019109007a26000cc7277000c71461278286a25285a212845da283a2707863028250c281a232800b227f10827e00619557206ebc400e05c0d5c1a0fcc7027da2927ca1f27ba1d27aa1b279a19278a17277000cc7277,
0x10021b71306ba0d986919a36120d36901c1bb00135f199000bc450d1b81b41b000800519a1fc36712d00086936836035e19a0021bb1f71b919a1b71991b51f91b31f81b119b000bc435f0081992153b52cd000c1a3be2112150233c10263bd2cc3bb2cb3b92ca3b7215000c1a3be3b421121510f7e016a2bc01a1060082bb2042b91ff2b71fe2b51fd2b31f22c10471050c246e1ec63202b2c3019109007a26000cc727700098e5302be10a27d2c910a00810716a1050c27e113963202b109007a26000cc727700098e58646c2bf27c2c871213820600420f07c20d03a20b0cb2090b77310ca7210717190e27150c905a01321300305d06e2110a1000c1a58257256a5665643bf05e05827b1f341319741112b40f16140d16040b15f26801126527925d20e26327826121225f20f26b010c710fc0005dd5d85d15cd5c85c05bc5ba2660b427a0060b121e0af0c77861b677b1b50b3005c710fc0005d85cd2650b42792c778b2c60ae0060b10447760a00b3005c710fc0005dd5c82630b42780060af0c70b11b477b1b376e21d0b3005c710fc0005cd5c02610b42120060af0c80b107077f1b276a1b10b3005c710fc0005d15bc25f0b420f0060af0c70b121c77b1b076821b0b3005c710fc0005cd5ba25d0b420e00a0030b00050d950c1fb6bb1301b60023670791bb00100700c1b30e187c165869162000bc43611b81b41b000820d0021b721a1b32196e22c51bb0018911af000bc45353651b81b41b000800520c16936402588c1ae3610fd6df1ad1b40021b91fa36707936310e36901c1bb00187c0e01b72181b30df000bc46ce53152135e1b000520b00810509e1070487d50437c010d57b09f56621705a01305f2163b52c40590607290de7250b62060042092098c22c38c12c221121520f1ac20d0dd20b16821300305d01dc1b0518d713762600f61300d109007a26000cc72770005773b72bf10a2091ab05e1aa724167000c1a5773b720920901a2b30332bf1367bc04110a0081072122bb2c12b72c01050552b90c62b50c562201461102160f0092c3019109007a26000cc72770007d07bf2c02bc05f2072bf3be0233bd2be3b92bd3b72bc3b52bb3bb2140008fc54b3c02062ba7dd1a91060081050557d12b962f012622014109007a26000cc72770002bb10a2042b87e010c1040081070297cc2b763202b61f00b109007a26000cc72770002b910a1ff2b67d00551040081072137c42b5622014617016109007a26000cc72770002b710a1fe2b47d409e1040081070487c02b362600f61300d109007a26000cc72770002b510a1fd2b27d00551040081072127be2b1622014611021109007a26000cc72770002b310a1f20060b10b50af0897a406f76704254a10950d0b000200a0051fd8691fc3611f235f19b0090fe2660112691f341320f41120e40f20d40d20c40b20b6d02b026320125f1f69531ee25d1f42612002652023671635f708b5cd07a5d80d75cf0b45d10b35dd09d5c81085c01075bc1065ba1055b807b8a61f07fb0667d11027dc1017d30db7d50c47e10b27cc1337c41327c01047be1317bc04136901c00700c6f81346bb12f0b505310a04746e1ec26b0100b3005c710fc64c03963202b62f01262600f6240da62201461f00b61701661300d61102160f009a26000cc7277000bc42c11b10fe0021b92111b71a81b119e6f910a1b32031b520554b06f7a50b50b00060af0891bb001767042bc501550d0d90b3005c710fc0008a78686ba5f65b92670b40051fd02536519d36319c00086936836636035e1fc00a0030b00050d950c0427660890ae0060b11f200700c8691620b3005c710fc000bc46d16ba5ce5cc5bd5b936135e2670b40081f22af5222ae87e2ad77d20900200a0051665210b187c16577b08a0006d15ce5cc3612670b10080061f22047681ff50f1f235e0fe0ae0060b108a00510a77a0b154b1355200d850c10bbc50156f81346cf0546bb12f0b3005c710fc0005cc5bb2671b10b40090fe1fe3640253631fd3611fa36901c35f19a000bc43661b91fa2ac3640253631fc3611fb36901c00910b35f1996bb130000bc450c3661b71fb1098a61f000200a36901c00700c00910b00510a6f81a76bb1a5000bc454a50c1b52051098a61f0,
0x120b07520907e2070507200a500057256651021205f1fc0dc78b0c353027d5dd22b46e1ec00098e2be26710a0b11f31f341319740b15f40d16040f16141112bc710fc0002690b419721c0b00060af0c877f22376821b0b3005c710fc0005d15ba25d0b41f921e0b00060af0c87861b677f1bc0b3005c710fc0005d85d12650b41f82196e222a5341181b20027e40e81b70a41b51ad1b117299308c6de1175e10e353027d0ae00698f0740b10445dd2782bc01a5c90172bb2042b91ff2b71fe2b51fd2b31f22c104797b01b78f13c7760a046e1ec0b3005c710fc63606861f00b2c3019a26000cc72770002be2631ba1b810a1070b40031f70021b71711b304b1b504f1b10546e00e76ea0636ce09053208f53c0a352004e7e20737ec07d7d005899106999b04c1b91a397f03b5df08e5e906700910b1bb0015cd2120ae19f50d028bc50185c10305b901f2bc01a97302c96b01e7bd0242bb2042b91ff2b71fe2b51fd2b31f22c10477970e678d22946e1ec63e02763403e62201461701660f0092c3019a26000cc727700036835e2be26110a1070b40031f01090091bebc501854b1162bc01a2c10b32bb0382b90522b70372b504a2b30337fb0667d50c47bc04164c03962600f60f0092c3019a26000cc72770005d146a2be10b1a80577d409e2bc01a1040082bb2042b91ff2b71fe2b51fd2b31f22c104746e1ec62600f2c3019109007a26000cc72770005242be10a1061a72ec2680112632eb25d2ea2652e977f2e825f2e72612e626717026b010c710fc0005d157b41441241040e40c40a0b51a61627a50cc2671700b40060b104d9240625722e50af19d5c90175d002a5e804c5a008d5f61415e008c97b16f9820d699a1157fa1149a814099213f10400810702946e1ec0b3005c710fc64c03963e02763606862600f61f00b109007a26000cc72770007cd5244174142bf10a1a500421113e20f0bb72809f8d71a03b52e43b92e32072287172e2213003c1b0d520d03a3bb0ba20b0cb2090b705d06e7210718cf0a28c52278c716e7190e27150c900057b57257056a5685665243b605b1a400ec1a026bc51953c00230071bd3bf2263bd16d0008d75243ba3b83b63b41a021d76f1b40b00060b50617671a00b3005c710fc0005c05b82610ae19f19f7660610b420f0005d15bc5b825f19e1f341112b2680112610e641313d40d22540b2242670b82651bc25d2230b51bb26313c25f1ba40f13b79606792c0ce77e0c878e0e39441b926b010c710fc0005e95e15d15240af19d2e11b40021b12e06c72df6c12de1b70651b312c6cb0726bf16c00051c5185125101ba1b800510a1098a61f000200a00510a6f813436901c1bb00100700c000bc454a00810901305b02f0590e55a10495621137fb0667bc04174e0cd7111b864c03960f009a26000cc72770002bf20f10b05e05c19c2dd05e0a13be215000c1a2110091302dc1b80021b71301b32031b52051b119e6ba10b54b1356f81341bb001000bc450c00910b2111b80021b71a81b51a71b31a61b11340006f81ba1342db41202e4112da40f2d940d2d840b2d741902dc710fc0004164142650b419b01a2bb2042b91ff2b71fe2b51fd2b31f22c104710b19a46e1ec2c3019cc72770005b84684664644624602be2bc19a01a2c107b2bb0382b90522b70372b504a2b30337bc04160f0092c3019a26000cc72770005b84684664644624602be2bc10b19a2d62680112632d525f2d426522226122125d22026b010c710fc0007a45a12661622d321000420f0cd20d11220b11120911020713a00074e54b21212f2d253520c3640253670453631b78800b989816b00400a00305653c0e45240b879606777e0c878e0e30ae0060b50cc7a406f54a2031b10541b508836901c00700c35f19950d0b01b91a33610e16eb04b6d303d6ce0df6c321f0b3005c710fc000bc45f75e95e15d12671b30b000812d2d120e00420d2d020b2cf2092ce213003000c1a3b52102060d912f1b019a1b519b6ba0d900400a0030b086912d36901c00700c35f1991b91a3000bc450d0080b012d36602536519d36319c36116200086936835e12d1a33661fa000bc41b90081a31fc36712d36901c8680d93610fd6bb1a5000bc450d35e1b500519b1a41b2,
0x198e0c27e010c9820d67d409e97e1497d005599a1157fa1149a8140bc501846e1ec41902d0b3005c710fc64c03963e02763606863403e63202b62f01262600f62201461f00ba26000cc72770005142bd2671050b41ad00420d03a20f07c7210717310ca05a0130591ad20b1c22091c4207237211215213003c1b00e05d06e000bc458758257b5723be1b705e1ad00420d0ae20f0bb73409572806400058757b21221020a2082060591ad20c3640251b10543610e16ce0df1b21a71b71fb36312e1b508836901c50d0b035f19987117f6c31481b91fa000bc45355315255143660080051a702536516936118088c1ae8800b96df1726d30591b000236312e1b508836901c1bb00187117f6c3148000bc453152551436635e1b81b61b20051a730588e3043640253610e11b20021b105436707936310e1b71711b517e6ce09087c11a6e00e700200a1b91a335f19936901c1bb00100700c000bc45335210080041a41b45c10309732367c430376e30246e1ec617016a26000cc72770005152bd2671050b11951be00810954b116bc50187fb06664c039a26000cc72770002bd10b13e30193d1c058b23240e1958e717a3ba1a03b917920a00420d1a43b71373b50d921113e21300320f0bb20906c2070dec1b0e98d617472806400057b56652441741005e0591371a03bb0eb3b90f13b50d9c1b0bd21113e2131472070503b713772823572003a0008d752420d05e1a40021b304b1b10541b517e6ea0636ce0906e00e700200a00510a00910b53211b5200a651d0835190ad5130ac5110ab50d0f053c0e478c1c377a0937770447730aa76d0a976b0707670ef7960bc0b00060b517026630046b2ff5de0695e804c5cc03b5c90175c50a85bf0925bd03c5b901f99007399a07d97e05897b01b9770a797109196f03496b01e0af17d1060085dc07410517c98e27c7e30ee7d12347ed09646d17b2be01a2bb2042b91ff2b71fe2b51fd2b31f22c104710b1047c11a72bd1a41b92fe1b71c21bb001bc51959521c15a02338fc2143bf22640d22540b2240071bd93d1c058b2328e717a3ba1a03b50d99450ea9290943b917993914693b14521113e3b71374151bf41313d5930cf2070ed577060c1b0e95870955890ec7280648d617492c14474e11174117873723173517773317672508246e1ec0b3005c710fc63e02763403e62201461f00b61b03561503161300d60f0092c3019109007a26000cc727700057b56652441741040e20b05e0591951ee5d80d75c81085c01075bc1065b807b0b50535ba1055f708b2c001a2b504a7fb0667dc1017cc1337c41327be1317bc04110a1a72bf2fd2bb2fc2b92fb2b72fa2b32f910704864c03962f01261f00b61701661300d61102160f0092c3019a26000cc72770009537c15665242bc1a710954b1160091be7fb06610a0081070487c01a410509e7d5057bc501864c03962600f61300d109007a26000cc727700093c93857b52441441241040e40c40a2bd1b81b61a40eb3ba1a020c0043b50d93b917520b08221113e20f0bb20906c2070de3b71378ee2307240607280648d617405801305b1a45760949280935cc03b5920ea97e0589440bc77b0a67d104e5e804c52111a99a07d87d0797ed0a37970e436602553d0633610e16eb04b1b20021b51ad5712f836516936322f1b117288c22e6de1175302f79232f65692f505f1fc78a22d5dc07498e1f35c72f491b2f356714357306256b17391914292504d91d1190b00060af0c877f0b82660112611f09792f22631f72bf2f12651f825d1f926919700200a35f19925f19e0b51a600510a00910b5d002a5d90205c90175190815c103051d0465bf0925130805bd03c5bb0405b901f50d02898203f98b02297b01b7c907f97302c7cd0299710917c307696f03496d03696b01e7bd02410600821300305d01d36901c1bb00110509ec1b0e9bc50187d50570071bd41602e51106b10b10446e1ec41902d26b0100b3005c710fc63e02762f01262600f62201461f00b61d2f061b03561701661503161300d61102160f009109007a26000cc727700093c9387c057b52441441241040e40c40a2bd1b81b61a41a43b722c8c522700057b57257056a56856652405b1a42ef21000420d2ee7142ed20f06a,
0x10d92071c42111c820d1be57532058a1c092731f93c31e5cb31d78f1ba97d31c57a0d05730625830d15920ea41602e40f13b9440bc92c0d340d2457970f677f1b225e0112611ab25d31b7ce31a40b31978931851e3179370d25db0f598d2447de3164110f441512141312092504d9350be0b00060af1ad2652795d902098b1c77dc2385151b46cc3152632785c901797b16f52e24352c1847cc04688a24288818351c0723661fb6ca0651b61950041a450d0b00091356f813426712d3c102605d01d53411853208f5dc07453010f5d002a5240575cc03b52004e53c0a35e804c54a1825e008cc1b00e1bb0017e41c57e218198e0c27e010c9820d67d409e97e1497d00557ec17c99a1157fa11499213fbc501826919746e1ec41902d26b0100b3005c710fc64c03963e02763606863403e63202b63107862f01262600f62201462124161f00ba26000cc72770002bd1050b412d31473831305e0a13be215000c1a58b5352111c801305b0ca05906405f0a573007c7290bb72106a20e0042091c2213003c1b00e05d06e000bc458257b57252d21020c20a2061b71c231205a01305906405f0a57290de72224072105000057b57457220705c1c41c43bf0988df09905a01305906405f0a505d06e72906c72107e000bc458257b57252d2102091b71c231172823505e01305914b05b0717391ca72003a00058b57b57220d05c1be01305b0ca05906005f0a573007c72509a72106a20e00420b1c220723720d1be2091c42112153bf1ab58614693822d78b3105730625830d15920ea57609421300305d01d52c18441602e9440bc928093c1b00e4131204151894110f451c0728881836ca06540f23f40d23e7970e677b1b341902dc710fc000bc49349245e95dd5cd53152552151440a3672611b70b40b10051ab30f3bc0233bb30e3b50d92112153b70dd3b90f13c1026207050c1b00e72003a000bc43be36720d1b70051be30d7251ab21000420930c20d14a74130b20f30a20b30920721605e0130591be3bd16d8d63083b90f33b711e3b50f221300305d01d05b0998de098000c1a59358758257753152d5255215143bf1ab0a12100043be02320d0ae20911c3bd11f05f1ab20f09a20b0822070b6c1b0bd3c123d3bb1883b90f33b711e3b50f27340957400cf8d211d7240600008df59358758257752d2120591be0112610e625d1c925f1ba79606778e0e35e804c5e008c99a11599213f46e1ec26b010c710fc63e027636068a26000cc72770002682662642621050af1ad0021b303d1b10546d20b96ce0e088104587d0793661a71b50885151646c31871bb0011b91a335f199000bc453d5355315255211b60080051951be1b321f1b11c8000bc46c353152135e1b81b60051870021b304b1b10546ea16b6ce0e08991b787d10e36202536716436523c36123b87018736901c1bb0011b5088000bc46c253d52151535e1b81b600516402536310e36523c36123b87c0e08701876cf0546c31c83671bd1b01be1b312d0b11951b71b45141ad1b91a350d0b035f1990041a40091356f813453208f53010f5d002a52004e5e804c54a1825f61415e008c36901c1bb0017e21817e010c9820d67d005599a1157fa1149a814099213fbc501546e1ec64c03963e02763606863403e63202b62600f622014a26000cc72770002bd2671050b412d20b6cf04f1b40021bb001000bc453152135e1b81b61b21b00051be0021b504f1b11c86ce0e06c218787d0798711640005215153671ba1b81b61b20051bd3076c21878711643661fb000bc451550c1b70051b400420d0ae20911c20f09a20b0822070b67340957400cf72406005801305b0998de0982110a13be1ad05f0975a023a9523065730625830d158614657a0d05760945920ea92518693518593817d92c0ce9282399441b90ae0060b10445c901797b16f7760837cc04651c0725d90206ca06598b1c71b60027861c67dc2381b303d1b105452c1846d20b96ce0e01b508888818388104587d0796c31481b91a33661a70041a474e12f00913521300305d01d6f813441602e53411853208f5dc07453010f5d002a5240575cc03b52004e5e804c54a1825f6141c1b00e1bb00141505f40b05e40d05d40f05c41105b41305a7e41c57e2181,
0x15850f892504d9370d25c90175db0f55b901f50d02897b01b98d14d96b01e7bd02410600821300310b13e10512dc1b0e946e1ec63107861f00b60f009109007a26000cc72770004172bd0b105f13400421114f20f1b820d12520b25720925620718b7101245631cc91525541602e0b000641505f0af08e0b506178d11b76704240b05e40d05d40f05c41105b41305a2661345dc07498e27d2bf08d5a109705e10f5de0699900737e308f5330e76e11715d002a5cc03b98203f97e0587d50577d104e53111774e12f7fa11652507752111a00200a54a10988104587d07900507200910b3661fb51d0465b901f50d0282130037cd02996b01e7bd024c1b00e00700c106008bc501810b13e10512d6df0a46ca06546e1ec41902d0b3005c710fc63403e62600f62201461f00b60f009109007a26000cc72770002bd1b710f01126109b25d08626508526310378606d77608426918a77b14c0b427a25f19e5d90205c90175c10305bd03c5bb0405b901f98b02297b01b97302c96f03496d03696b01e46e1ec26b010c710fc62f01261f00b61701661300d61102160f009a26000cc72770005dd5d15cd26610705f1340233bb1883b711e3bf1233bd14e3b92543b52538de2528ce2515821cb57212226801126109b25d08626508526310378606d77608477b14c0b427a5dc07498e16a7e110f2670c805813425f19e5d002a5cc03b98203f97e0587d50577d104e53111752507752111a00200a88104587d07900507200910b3661fb5d90205c90175c103051d0465bd03c5bb0405b901f50d0283c102698b02297b01b97302c7cd02996f03496d03696b01e7bd024c1b00e00700c1060086df0a46ca065bc501810b13e10512d46e1ec26b010c710fc63202b62f01262600f62201461f00b61701661300d61102160f009109007a26000cc72770002bd1b705e10f13757a0d056714392c0d39191420b00060af0c841602e41505f0b50617670425d002a5bd03c5b901f50d02898203f96f03496b01e7bd02410600810b13e10512d7d505777f0b840b05e40d05d40f05c41105b41305a46e1ec41902d0b3005c710fc62600f61300d60f009109007a26000cc72770005242bd26705e0590c80042070ed2090b721121520b0cb20d03a20f07c7330f97150c93bf27b7190e27210717310ca5652505850f856714356b1735730625830d141602e91724f9370d291914291d11992504d9350be41505f0b00060b50610af0c876704277f0b840b05e40d05d40f05c41105b41305a2661345d002a98203f7d505752507700200a88104500507200910b3661fb05a0135d90205c90175c103051d0465bd03c5bb0405db0f55b901f50d02821300305d01d98b02297b01b97302c7cd02996f03496d03698d14d96b01e7bd024c1b00e00700c106008bc501810b13e10512d6ca06546e1ec41902d0b3005c710fc63107862f01262600f61f00b61701661300d61102160f009109007a26000cc72770002bd1b705e0581340a13be21521000420b24e73924d58b24c78f1bb5e008c9920e87e511853522a20d32220f3216e321a20916720724b72524a73724957724858924726801126109b25d08626508526310378d24678606d77608477b14c0b427a25f19e5de0695dc0745d002a5cc03b99007398e16a98203f97e0587e308f7e110f7d50577d104e5330e753111752507752111a00200a88104587d07900507200910b3661fb5d90205c90175c103051d0465bd03c5bb0405b901f50d02821300398b02297b01b97302c7cd02996f03496d03696b01e7bd024c1b00e00700c1060086e11716df0a46ca065bc501810b13e10512d46e1ec26b010c710fc63606863403e63202b62f01262600f62201461f00b61701661300d61102160f009109007a26000cc72770002bd2661b705e05b1342068fd23305801305f18a26801126522226122125d22025f20a05b02f74e12f54a1825a11622670b12631037a50cc77b14c0b412d3c102621300305d01dc1b00e5cc03b52004e5f6141bc501897e1497d00557fa1149a814046e1ec26b010c710fc64c039622014a26000cc72770002bd10512d0233bb0ba3bf0983bd0f78cf0a28df09905a0133b91790590cf05f0a53b716874117872107520a1c23b5,
0x104050d02897e05898203f98b0227c907f97302c7cd0297c30767c104896d0367bd0241bb00100700c1060087d5057bc501810b13e52511a25f11626919710505546e1ec41902d26b010c710fc62f01262600f62201461f00b61b03561701661503161300d61102160f009109007a26000cc72770007d02bd2660b40af1340060af08e0b104478d25a7760a05de06926201199007326121226527925d20e7e308f5cc03b5330e797e0586e117e7d104e1b40025211351b303d1b10596d205600200a00510a1b91a300910b5d90205c90175190815c103051d04651308051106b5bb04050d02898b02297b01b7c907f97302c7cd0297c30767c104896d0367bd0241bb00100700c106008bc501810b13e10512d1b710f25f11626919746e1ec26b0100b3005c710fc63403e62f01262201461f00b61b03561701661503161300d61102160f009109007a26000cc72770005252bd2660b411a1b176b0700b00060af0675e804c99a07d7ed0a353d0636eb0c01b40021b303d1b10596d205652405700200a7d403f00510a98302a1b91a35d119e00910b51908151d0465130805bd03c51106b5b901f50d0287c907f7cd0297c307696f0347c104896b01e7bd0241bb00100700c106008bc501810b13e10512d1b710f7970f646e1ec0b3005c710fc63e02762600f61f00b61b03561503161300d60f009109007a26000cc72770002bd25f0b41160c06ea0631b400253c0a31b303d1b10597ec07d6d205699b04c5240575e90677d403f0ae00698302a0b10705d119e7970f676a1b125e0112631f72bf08d7fa11626527925d20e2612122691970b511a2671345cc03b97e0587d104e52107900200a5a109700510a74e12f1b91a354a10900910b5d90205190815c103051d0465130805bd03c51106b5bb0405b901f50d02821300398b0227c907f97302c7cd0297c307696f0347c104896d03696b01e7bd024c1b00e1bb00100700c106008bc501810b13e10512d1b710f46e1ec26b0100b3005c710fc63e02762f01262600f62201461f00b61b03561701661503161300d61102160f009109007a26000cc72770002bd05f07918a2680112630bf26109b25f0fa25d08626508578606d7760845d90205c901798b02297b01b46e1ec26b010c710fc62f01261f00ba26000cc72770002661070b505f11a0112630bf25d08626508578606d77608426918a0b416a5dc07498e27d53122e88d16926119f0af19d5e008c9920e87e51185352598911af36402536707936310e87c11a25f19e5e804c5d002a99a07d98203f7ed0a37d505753d0635250562bf08d00200a5a109700516c74e12f7fa1165d90205c90175c10305bd03c51106b5b901f3610e135f19954a10921300398b02297b01b97302c96f0347c104896b01e009258c1b00e36901c00700c1060086eb04b6d303d6ce0df6be12cbc501810b13e10512d2671341b213546e1ec26b010c710fc63e02763606862f01262600f61f00b61701661300d60f009109007a26000cc72770005212bd05f0790112651f826327825d1f925f19e5d90205c90175bd03c5bb0405b901f98b02297b01b96f03496d03696b01e26919746e1ec26b010c710fc62f01261f00b61300d61102160f009a26000cc72770005dd5d12662601070b416a0695df08e99007378d11b7e308f5331a45201370ae0060b113441602e41505f00510a0b50611b91a376704200910b51908151d04651308051106b5b901f50d0287c907f7cd0297c30767c104896b01e7bd0241060081bb00110b13e10512dbc501540b05e40d05d40f05c41105b41305a46e1ec41902d0b3005c710fc63403e61f00b61b03561503161300d60f009109007a26000cc72770002bd26705f13405897f03b1060085cd0c710b13e10512d77b0a67d104e46e1ec622014109007a26000cc72770005202bd2670af1370021b504f1b10546ce09000200a00510a1b91a300910b51908151d04651308051106b50d0287c907f7cd0297c30767c10487bd0241bb00100700c106008bc501810b13e10512d1b710f61f00b61b03561503161300d60f009109007a26000cc72770005212bd1b213500421114f20d1257101245631cc91525520f06a20705020b1762091ce7200a57321cd573062,
0x108c9920e87e51185931d078d2465772485352597971d15de0699900737e308f5330e777b14c8911af5e804c99a07d7ed0a36e117e5cc03b36402553d06397e0583631266eb0c07d104e1b40025211353670453611801b303d1b10598800776d20565240577d403f98302a5d11a600200a00510a51908140b15f40d16040f16141112b41519841313d92c1444163277c907f2680112630bf26109b25f0fa25d08626508578606d7760840b411651d04651308005a01305911a1b91a335f19921300305d01d00910bc1b00e36901c1bb00100700cbc501857a1345d90205c901751106b50d02898b02297b01b7cd0297c30767c10487bd02410600810b13e10512d1b710f05f07946e1ec26b010c710fc63e02763606863403e62f01262600f62201461f00b61b03561503161300d60f009109007a26000cc72770002bd2660180021b50c01b304b1b11506ea06353c0a37ec07d99b04c5e91d17961d05921cf74014a20c00420f06a20b07520907e2070507200c12110a18cf1233be13457212200200a26801100510a2630bf26109b25f0fa25d0862650851b91a378606d77608400910b05a0135d90205c901751908151d04651308051106b50d02821300305d01d98b02297b01b7c907f7cd0297c30767c10487bd024c1b00e1bb00100700c1060080b411605911abc501810b13e10512d1b710f05f07946e1ec26b010c710fc63e02762f01261f00b61b03561503161300d60f009109007a26000cc727700057a2bd2661341d320600473026020f1ac20d0dd20b1682091aa8df11e3b60233bb3263b93255821cb3bd1347293248d73232680112630bf26109b25f0fa25d08626508578606d7760843b516a05a0135d90205c90172112153c102621300305d01d98b02297b01bc1b00e1060080b411605911abc501810b13e10512d05f07946e1ec26b010c710fc62f01261f00b109007a26000cc727700057a3be2bd2661340d92071d2c1b00ebc501805f0790003b52bd21016a0021b50c01b304b1b11506ea06353c0a37ec07d99b04c5e91d17961d05921cf74014a20c00420b07520907e2070507200c157212200200a26801100510a2630bf26109b25f0fa25d0862650851b91a378606d77608400910b05a0135d90205c901751908151d04651308051106b50d02820f18c21300305d01d98b02297b01b7c907f7cd0297c30767c10487bd024c1b00e1bb00100700c106008bc501810b13e10512d1b710f05f07905911a0b41168cf14e46e1ec26b010c710fc63e02762f01261f00b61b03561503161300d60f009109007a26000cc72770007283bd2bd2662101340233bf1233bd14e8ce2513bb1883b90f33b711e3b50f28de2525821cb5721222680112630bf26109b25f0fa25d08626508578606d7760845d90205c901751d0463c102698b02297b01b7cd029c1b00e106008bc501810b13e10512d0b411646e1ec26b010c710fc62f01261f00b109007a26000cc72770002bd26605911a1347d104e5211a453208f7e20739910695df08e0ae0060b10447760a026201126116a78d1692651f825d1f95d002a98203f7d505752511a25f11600510a1b91a300910b5d90205c901751908151d04651308051106b5bb04050d02898b02297b01b7c907f7cd0297c30767c104896d0367bd0241bb001106008bc501810b13e10512d26919746e1ec26b0100b3005c710fc63403e62f01262600f61f00b61b03561503161300d61102160f009109007a26000cc72770002bd2660b411604b6ea0631b213553c0a352004e7ec07d00200a7d005899b04c00510a97f03b5e90671b91a35cd2120ae19f00910b5190815c103051d04651308051106b5b901f50d0287c907f97302c7cd0297c30767c104896b01e7bd0241bb00100700c106008bc501810b13e10509e7970e646e1ec63e02762600f62201461f00b61b03561701661503161300d60f009109007a26000cc72770007d42bd2610b416a25a26201126122926b010c710fc00078d26826626425e25c1691f72bf25f57609492823941602e00200a41125e40f25d40d25c40b25b00510a2620114151bf41313d1b91a326121292c0ce2651f825d1f900910b5cc03b5d002a5d90205190815c103051d04651308051106b5bb,
0x11b91fa0af0ff3671631b10fe1bb001915154bc501541615326601126520226320125f1f626120025d1f42691975e91525dd09d5cd07a5cf0b45d10b35b807b0b50535f708b46d12a2c001a2bf1132bb0382b70372b30337ed1517fb0667d30db7d50c47e10b27bc04110a04672224071a3367162281050552b90c62b50c53c10267d1028c1b0bd5770602131d55630e57250b671213871118b2bd01826b0100b3005c710fc64c03963e02763202b62600f6240da62201460f0092c3019a26000cc72770003be3bc3b42102070590463353b80233bb3343b722c8c93338d13328c533156d33057532f56932e7c732d7cf32c7c30762be01a1060082bb2042b71fe2b31f22c10472bd01846e1ec62124161932b6150312c3019109007a26000cc727700072371b7173c03be3bc3b42b82b410a1040590462342be01a2bb2042b91ff2b71fe2b51fd2b31f22c104710b1022bd01846e1ec6220142c3019a26000cc72770007d157602804e5210906cf04f1b40021b303d1b10596d20565240c800200a00510a51d0835190ad5130ac5110ab7770447730aa76d0a976b0700b00060b50611b91a376704200910b50d0285c90175c50a85bf0925bd03c5b901f97b01b9770a797109196f03496b01e7bd02410600810b13e10512d1b710f05801305f07905d01dc1b00e1bb00100700cbc50152660180af04605b05746e1ec0b3005c710fc61f00b61b03561503161300d60f009109007a26000cc72770002bd0180a13be2152100572070ed7330f95850f841602e9370d241505f0b00060b50617670425db0f55b901f50d02898d14d96b01e7bd024c1b00e106008bc501540b05e40d05d40f05c41105b41305a10b13e10512d05f0792660180af04646e1ec41902d0b3005c710fc63107860f009109007a26000cc72770002bd05b0570233bb0eb3b70dd3b90f120c0043bd11f20f09a20b0828d211d72406005801305b05720732a2093293b516a2112153bf06b5760949280935cc03b97e0587d104e1b40021b303d1b10596d205600200a00510a5110ab5130ac5190ad51d08341602e76b07076d0a97730aa77704441505f0b00060b50611b91a376704200910b5c90175c50a85bf0925bd03c5b901f50d0283c102621300305d01d97b01b9770a797109196f03496b01e7bd024c1b00e1bb00100700c10600877b0a6bc501540b05e40d05d40f05c41105b41305a10b13e10512d1b710f05f0792660180af04646e1ec41902d0b3005c710fc62201461f00b61b03561503161300d60f009109007a26000cc72770005255202bd04e0939290945cc03b57711d97e05877b0a68d30d47d104e5210906cf04f1b40021b303d1b10596d20565240c805827b56714356525056b17391914291724f00200a00510a5830d15110ab5130ac5190ad57306251d08341602e9350be76b07076d0a991d1197730aa92504d77704441505f0b00060b50611b91a376704200910b5d90205c90175c50a85c10305bf0925bd03c5bb0405b901f50d02898b02297b01b9770a797302c97109196f03496d03696b01e7bd02410600840b05e40d05d40f05c41105b41305ac1b00e1bb00100700c10b13e10512d1b710f05f0792660180af046bc508746e1ec41902d0b3005c710fc62f01262201461f00b61b03561701661503161300d61102160f009109007a26000cc72770003bf2bd06b0042090b720f1d420b0cb20d03a7150c97330f97190e27210715671435850f856b17357306241602e9191429370d291d11992504d41505f0b00060b50617670425c90175c10305bd03c5db0f55b901f50d02821300397b01b97302c96f03498d14d96b01e7bd024c1b00e106008bc501540b05e40d05d40f05c41105b41305a10b13e10512d2660180af04646e1ec41902d0b3005c710fc63107861f00b61701661300d60f009109007a26000cc72770002bd21020605b05708f7e20739910695df08e78d11b5331a400516c6be12c1b213552013751106b00910b50d0287c10487bd024106008bc501510b13e10512d26601846e1ec63403e61300d60f009109007a26000cc72770002bd0af0460a13be21521000420b24e73924d20724b58b24c20f32873724978f1bb20d14a7411cf58924720916772524a5e0,
0x126b010c710fc64c03963403e63202b62f01262833c62600f6240da61f00b61701661300d61102160f0092c3019a26000cc72770007d02be21020610b0590571586df0a41b60021b304b6ea1575310dc53d1561b504f6ce0d85210b178b0c37971555e91527ed15100810954b06f77b08a7a50b50b00060af0ff5dd09d5cd07a5f708b2c001a2bf1135631cc2bb0382b90522b70372b504a2b30337fb0667d11027e10b27bc04110a0081051d741602e1bb00110701e99106941505fbc501540b05e40d05d40f05c41105b41305a96a01f2bd01846e1ec41902d0b3005c710fc64c03963e02763403e63202b62201460f0092c3019109007a26000cc72770009145de5d25ce5b92671b81b00b406b0021b304b1b504f1b70a46ea1576ce0d86de1580081095310dc5210b154b06f53d15678b0c377b08a7a50b57971550b00060af0ff9151545630e57111b85e91525dd09d5f708b2c001a2bb0382b70372b30332bf19c7ed1517fb0667e10b27bc0412b90c62b50c510a0087d102810514905d01d1bb00110701e05f26657706097f03bc1b0e9bc501596a01f72509a2bd01846e1ec0b3005c710fc64c03963e02763202b62201460f0092c3019109007a26000cc72770005d05cc5c95b95a04173c026720f1b81b00b40590570021b304b1b504f1b70a46ea1576ce0d86de1580081095310dc5210b154b06f53d15678b0c377b08a7a50b57971551b91fa0b00063671631b10fe1bb0010af0ffbc501591515426601141615326520226320125f1f625d1f42612002691975e91525dd09d5cd07a5cf0b45d10b35b807b0b50535f708b46d12a2c001a2bf1132bb0382b70372b30337ed1517fb0667d30db7d50c47e10b27bc04110a04e5840463b51d2c1b0bd2131d55630e571118b1050552b90c62b50c57d10285770607250b67121382bd01826b0100b3005c710fc64c03963e02763202b62600f6240da62201460f0092c3019a26000cc727700021020705e05904618d7df2652be01a1060082bb2042b71fe2b31f22c10472bd01846e1ec6310782c3019109007a26000cc72770005852b82b410a10404e0112630bf26109b25d08626912226508578606d7760840b427a2670575db0f598d14d25f19e5d002a5dc07498203f5cc03b5d90205c90175c10305bd03c5bb0405b901f98e27c7d504346d17b97e05898b02297b01b97302c96f03496d03696b01e2be01a1060082bb2042b71fe2b31f22c104710b04e52f264bc50873be04657333b3bd1d68e133a1050552b90c62b50c57d1028c1b0bd58709557b0645770602131d55630e57352637320ed7290de7250b672105071213871118b2bd01846e1ec26b010c710fc63107862f01262600f62201461f00b61701661300d61102160f0092c3019109007a26000cc72770005843b42102070590460021b71fb1b303d3670451b504f1b10546d20568800776ce09000200a00510a51d0835190ad5130ac7770447730aa76d0a95c90175c50a85bf09297b01b9770a797109110600810b2627df2612be19a4691f54631ed4671f14651ef4611eb1b91a300910b5240b85200a65110ab50d0f05850f877e0d377a09376b0707670ef9370d20b00060af0ce92d0d092909441602e41505f0b533998233898e22b7893371050551bb00100700c7d102840b05e40d05d40f05c41105b41305a2bd01846e1ec41902d0b3005c710fc63107862201461f00b61b035615031109007a26000cc7277000bc45dd5da5d85d15cd5c05bc5b858657a57652e2670570021b70a41b304b1b504f6de1586ea1576ce0d800810954b06f5210b15310dc53d1567a50b577b08a78b0c37971550b00061b91fa0af0ff3671631b10fe1bb001915154bc501541615326601126520226320125f1f626120025d1f42691975e91525dd09d5cd07a5cf0b45d10b35b807b0b50535f708b46d12a2c001a2bf1132bb0382b70372b30332b90c62b50c57ed1517fb0667d30db7d50c47e10b27bc0412bd01826b0100b3005c710fc64c03963e02763202b62600f6240da60f0092c3019a26000cc7277000c1a7d058456252e10b04e0021b70a41b304b1b504f6de1586ea1576ce0d800810954b06f5210b15310dc53d1567a50b577b08a78b0c37971550b0006,
0x102997109196f03496d03696b01e2be01a1060082bb2042b71fe2b31f22c104710b0572b90c62b50c52070461050552bd01846e1ec26b0100b3005c710fc63e02763403e62f01262201461f00b61b03561701661503161300d61102160f0092c3019109007a26000cc72770007d021005e05905714492d1d957a0430b00067d403f0af18f98302a93b1455d120f41612725e01126327826527926121225d20e2691970b506d26707f5de0699900735dc0747e30ee98e27c5d90205c90175c50a85c10305730325bf0925bd03c5bb0405b901f5890ec58709598b02297b01b9770a797302c7cd02997109196f03496d03696b01ec1b05173715a7350ae46e1ec26b0100b3005c710fc63403e62f01262600f61f00b61b03561701661503161300d61102160f009a26000cc72770005cd57646c2bf20d1070590760fa25e07678606d0005d85c85722660b506d04250d0b07660610091000b407fbc50150005df5cd5c85c45be5bc5b858857626707f09492809377b0a65211a400510a1b91a300910b53211b51d0835190ad5130ac5110ab50d0f078c1c37770447730aa76d0a976b0707670ef0b00060af18f93b1451bb00141602ebc501540b05e40d05d40f05c41105b41305a41505f41902d0b3005c710fc0005df5cd5c85c45be5bc5b85885762670b407f0021b71fb1b303d3670451b504f1b10546d20568800776ce09000200a00510a1b91a300910b5240b85200a651d0835190ad5130ac5110ab50d0f077e0d377a0937770447730aa76d0a976b0707670ef0b00060af0ce92d0d092909441602e41505f0b506d7871a140b05e40d05d40f05c41105b41305a26607925f19e52d0988df3431bb00100700cbc50873be0233b71ac5d002a98203f7d50435d90205c90175c50a85830af5c10305730325bf0925bd03c5bb0405b901f3bd18c3bb18e3b91d83c102657b06498b02297b01b9770a77dd1a997302c7cd02997109196f03496d03696b01ec1b05173007c7290bb46e1ec41902d0b3005c710fc62f01262600f61f00b61b03561701661503161300d61102160f009a26000cc72770005cd5763b42bf20f10705e05c0590790ce0ae00692d0d00b10444162677760a026201126121225d20e2651f82691970b507626b0100b3005c710fc000c1a5d85d15cd5c85c05ba57a57226625e20f0790060af0e30b104478f13c7760a026201126121225d20e2651f82691970b507626706b8d334272416725f19e5e008c5d002a9920e898203f7e50fb7d50435d90205c90175c50a85c10305730325bf0925bd03c5bb0405b901f58b14b57b06498b02297b01b9770a797302c7cd02997109196f03496d03696b01e73915972906c46e1ec26b0100b3005c710fc63606862f01262600f61f00b61b03561701661503161300d61102160f009a26000cc72770005cd5762bf21020910705906b1222680112650852630bf26109b25d08677608478606d26b010c710fc0005d85c857226625e0b507604250d0b07660610091000b406bbc50150008d25d15cd5c85c45be5bc5b857a57626721020906b0021b71fb1b303d3670451b504f1b10546d20568800776ce09000200a00510a1b91a300910b5240b85200a651d0835190ad5130ac5110ab50d0f077e0d377a0937770447730aa76d0a976b0707670ef0b00060af0ce92909492d0d01bb00100700c41602ebc501540b05e40d05d40f05c41105b41305a41505f41902d0b3005c710fc0008d25d15cd5c85c45be5bc5b857a5762672102090b406b0e571112520c00420b1762091ce73234156211320f19c58426121300305d01dc1b0512be0577de2622070467bc04163107860f009a26000cc72770007d021010b05e05905725720a00420925620d1257100e556215491406b20f0571b91fa3671631b10fe5df3405d333f7d733e7e333d5a11c13c102621300341602ec1b00e41505fbc501540b05e40d05d40f05c41105b41305a26601126520226320125f1f69531ee25d1f42612002691975dd09d5cd07a5d80d75cf0b45d10b35c81085c01075bc1065b807b0b50535ba1055f708b2c001a2bb0382b70372b30332b90c62b50c57fb0667dc1017d30db7d50c47e10b27cc1337c41327c01047be1317bc0412bd01841902d,
0x100098b7dd1050860c462600fa26000cc72770007d510b00f03f62600fa26000cc72770009827d410703f0d662600fa26000cc727700098210508509e62600fa26000cc72770007d41050840db6240daa26000cc72770007d310b081102622014a26000cc72770007d110b014149622014a26000cc727700097e105080055622014a26000cc72770007d010505513361f00ba26000cc72770007cc10b00b01b61f00ba26000cc727700097b10701b02961f00ba26000cc72770007cd10702916f61f00ba26000cc727700097b7cd10507f0a761b035a26000cc7277000977107035132617016a26000cc72770007c410b01602c617016a26000cc727700097310702c213617016a26000cc72770007c5107079236617016a26000cc72770009737c5105076091615031a26000cc727700097110703110461300da26000cc72770007c010b00d03461300da26000cc727700096f10703404861300da26000cc72770007c110704834461300da26000cc727700096f7c1105041131611021a26000cc72770007be10b021036611021a26000cc727700096d10703604160f009a26000cc72770007bc10b00901e60f009a26000cc727700096b10701e02460f009a26000cc72770007bd10702414146e1ec0009a95f607404c46e1ec00099b5e804c08c46e1ec0009935e006906946e1ec0009915de04007446e1ec00098f5dc03c0f546e1ec00098c5db03b02046e1ec00098a5d902002a46e1ec0009835d002a03b46e1ec00097f5cc03001746e1ec00097a5c90170a846e1ec0009765c502e03046e1ec0009725c102d09246e1ec0009705bf01f03c46e1ec00096e5bd01a04046e1ec00096c5bb01901f46e1ec00096a5b901102e41902dc710fc00041641441241040e40c40a01001a2bd0182c3019cc72770002c02be2ba2b82b62b42b200801126b010c710fc00026826626426226025e25c007008109007cc727700010a1061040060060b3005c710fc0000b40b00ae00500420d0ae20f09a20911c7340957240607400cf5861395760285920967e010c7d00557ec17c63e02763202b622014a26000cc72770002bf21221020a20610505906b0060af0e30b104478f13c7760a02620112651f825d1f925f20f5e008c5d002a9920e898203f7e50fb7d504358b14b57b06473915972906c20800420d15a7360ec2612125880ee5d90205c10305bb0407e207398b02297302c96d0361060081051d79910695df0582be01a2bb2042b91ff2b71fe2b51fd2b31f22c10472691972bd01846e1ec26b0100b3005c710fc63606863403e62f01262600f6170166110212c3019109007a26000cc72770005cd5c85bc5b826621221020e20a20610a0b40590580440b00067760a00af08e26201178d1692651f825d1f925f20f2612125d002a5d90205c10305bb04098203f98b02297302c96d03610600810509e7d504357b06472906c20800420d15a7360ec5880582be01a2bb2042b91ff2b71fe2b51fd2b31f22c10472691972bd01846e1ec26b0100b3005c710fc62f01262600f6170166110212c3019109007a26000cc72770005df5cd5c85bc5b826621221020e20a20610a0b40590580440b00067760a00af08e26201178d16926527925d20e25f0582612125d90205c10305bb04098b02297302c96d0361060081051817e30ee2be01a2691972bb2042b91ff2b71fe2b51fd2b31f22c10472bd01846e1ec26b0100b3005c710fc63403e62f0126170166110212c3019109007a26000cc72770005df5cd5c85bc58826621221020e20a20610a0b40590580060b11d90af18f92c14493b14541612720c00420906c72806457a0437d403f98302a269197c1b0515d120f46e1ec0b3005c710fc62600fa26000cc72770005df5bc5882bf25f21221020e20a2061070b40590580bc0b00069450ea0af0674162687970f625e01126327826527926121225d20e2691970b506d26707f5de0699900737e30ee5890ec7372315e804c99a07d5dc0747ed09698e27c5930cf58709574117873517720a00420906b20d07620f07957725f5cc03b97e0583b50d921300305d01d5d90205c90175c50a85c10305730325bf0925bd03c5bb0405b901f46d17bc1b05198b02297b01b9770a797302c7cd,
0x10f07730aa76d0a976b0707670ef0b00050af17d93b1457e30ee9391465dc03c98e27c5890ec46d0c651d09c5200d43be0233bd11f8d211d5870958cf26973715a5c502e5730325bf01f5bd01a5b90119770357cd02997103196f03496b01e10600610506b2be0083b50d93b90f13bb0eb3b70dd3c10262bb2042b91ff2b71fe2b51fd2b31f22c10474160101bb001c1b0bd10b01457602841505fbc501540b05e40d05d40f05c41105b41305a21314720b0757d00572660192070467350ae72003a00021020d0b405e05902206d5d902098b0220b40195c90175730325b901197b01b7cd02996b01e10600610506b213003c1b0512be00820b0822bb2042b91ff2b71fe2b51fd2b31f22c104772406010b0145760287d005720704600026621005e05901935041419b2640072611de25d15b25f12741726b92926a0b00050af02c2632785dc03c5200d498e27c3be0235870953b90f13bb0eb7350ae20c0042090195cd0585c90175bd01a97b01b96f03410600610506b3b50d93c102621300346d0c63b7209c1b0512be00820f09a20b0823bd11f2bb2042b91ff2b71fe2b51fd2b31f22c10477240608d211d10b0145760287d00572070462691970005b82662100b405e0590190021b91911b71901b51dd1b31dc1b11db6ca15c6da1da00803653434f93c34e53c1288ee2305e00699920685920967ec02c53234d5241a08d617452d1219351857861b653034c7e50fb58b14b74014a93a18f57a0437d403f98302a5d11f841419b51d09c26416925d15b25f1278cf26978c08e4171465d90205730325de04093817d98b0227cd0291bb00199003e5dc03c1060065200d4bc50877e30ee98e27c10506b46d0c63be0232be0083bd11f3bb0eb3b90f13b50d93b70dd3c10262bb2042b91ff2b71fe2b51fd2b31f22c10478d211dc1b0bd10b0145760285890ec58709521314720b0752691977d00572070467391ca73715a7350ae72003a00026621020d0b40af05e05902c0021b303d1b10596d20b98810453661a75151641b50886c31871b70656cb0721bb0010041a41b91a335f199000bc453d53553353152552151c00803634b53c34a8ef3499441b95933485e804c99a0270007ec7414153bf2bf1070af05902c13c78e0e32620072610e67960670ae08a25d1f95bb0195c102d97302c96d03625f20f2651f85e804c5e00695d002a99a02799206898203f7ed0967e50fb7d50435d90205bd01a5930cf58b14b57b06426919798b02296f03474111c73915972906c0005cc5b82bf2662091070b405901910377b08a26200726119f2691970b00050005cc5c05b826626425e25c0b40ae08a19a2bd0180005b84684664644624602be0182072bd0180007d07bf2c005f0d604746e1eccc72770002c110a04712acc727700046d2c10c817bcc727700046d2bf10a0c605fc710fc0004152670b405f05ac710fc00041326705a05bc710fc00041126705b05cc710fc00040f26705c05dc710fc00040d26705d05ec710fc00040b26705e25ec710fc0004112630b40c525dc710fc00040f2630c425cc710fc00040d2630c325bc710fc00040b2630c223fc710fc00040f2610b40bf23ec710fc00040d2610b2347c710fc00040b2610b1245c710fc00040d25f0b40a8346c710fc00040b25f066345c710fc00040b25d0b403906664c039a26000cc72770007fb10b00014064c039a26000cc72770009a81050a711464c039a26000cc72770007fa10507d07d63e027a26000cc727700099a7ec10702711563e027a26000cc727700099a1050a317c63e027a26000cc72770007ec10509e0e8636068a26000cc72770009927e410706813f636068a26000cc727700099210509b1c5636068a26000cc72770007e410507307363403ea26000cc72770009907e210703e1d763403ea26000cc72770009901050940b263202ba26000cc72770007e110b02b0c263202ba26000cc727700098e10509210c63202ba26000cc72770007e0105091265631078a26000cc72770007df107078244631078a26000cc727700098d7df10508f10162f012a26000cc72770007dc10b01202262f012a26000cc727700098b1070221a962f012a26000cc72770007dd10708c1c762f012a26000cc7277,
0x102220f07c20d03a3bb0ba3bd0f73b50d93c10262130037310ca7210718cf0a28df099c1b0d505a01305d06e05901921101b00058257220605e02e1da6db1901b60021b91911b51e41b31e31b11e26ca15c00052c51c1ba00903402e8e61e18d609f58a0fb57a0437e40737d40841040061070183be0233b91758ee15d5920343b71aa2be0082bb2042b91ff2b71fe2b51fd2b31f22c104774102710b0363bb0ba3bd0f73c10262130035a002f5660c98cf0a28df099c1b0d505a01320f07c20d03a05d06e05901921101b74e11073915973126e72906c72107e7140b70005825723b420905e02e0530b40352c0008c1b0d52bf0492bb0382b90522b70372b504a2b303305d06e7fb0007bc0090005a157210b0361c19531ee4161535f708b5d80d75c81085c010746d0c85bc1065ba1055b807b2c00082bb0382b90522b70372b504a2b30337fb0007dc0127cc00b7c40167c000d7be0217bc009269197000c1a5a12be10b0b403504810600610509e7c010d7ed0962be0082bb2042b91ff2b71fe2b51fd2b31f22c104700059256710a0341dc1b20021b11db0006db1ba1b81b61b40310021b91911b71901b51dd1b31dc1b11db6ca15c6da1da00802e1bb00151d09c52d09853426dbc508753c1285241a03be0233b91753bd16d3bb17a0008ef8e78de8d78ce3c03b63b402e0021b71fb1b10593670451b50c01b304b6d20568800776ea06300200a1bb00100700c00502c1b91a350d0b0000bc453d53552c52551c00802e18388918436601e3651e01b70658791df6cb072000bc453d52c51c00800502c17820a00420911c20735a00074121221020e20c0271506ea16b1b00021b30e189935936002536312e87117f5151641b50886c318752002753001e1b91a335f19936901c1bb001000bc453d3663641b600800501e1ae6df17288d22f1b00021b51263620253611651b30df36901c1bb0011b91a335f1996cf26c87d166000bc45315203663641b60080050271b789816b6eb1501b00021b51263620253613581b335788d2106df35636901c1bb0011b91a335f199000bc453d5303663641b600800501e0797c412956a0e27180cb20a0042070ed7330f958518d7df07820f07c20d03a2090b77310ca7210717150c95830af57303256710d2be0082bb2042b91ff2b71fe2b51fd2b31f22c104710b00905a01321300305d01d7dd08c7cd0297c10487bd02405901921101b000c1a3bf10705e01800420b0cb20d03a2090b721101b7190e27210717150c905f1cd20f1d42070ed56b12957303256710d7330f97c50797cd0297c104858504e1060062b91ff2b51fd10b0007fa0492be0185b901146935546735446535346335246135196b01e1050a79a90745f70cc2130037a4162c1b00e26701f000bc45a10b505b01100420f0cd20d11220b11120911020713a00074e2122100220082bf0492bb0382b90522b70372b504a2b30332c10537fb0007bc00910a00610701e1050a79a90745f70cc7a416200096b5a12660b501e0082bf0492bb0382b90522b70372b504a2b30332c10537fb0007bc00910a00610701e96a0115b80611050a79a90745f70cc5a002f7670427a406f74e12f21300350d0b054a109c1b00e009100000bc42670b505b01f0a13be215c1b00ebc519200021105e01b00610701e1050a796a0119a90745b80615f70cc7670427a406f50d0b054a1090091000b401b10b0147d0057bc501526601900021005e0590191fb1b60023670451b50c01b304b1b11508800776ea06300200a00510a1b91a300910b5190ad5130ac5110ab50d0f05240b87730aa76d0a976b07051d0837770447670ef53c0e477e0d37960bc0b00050af0ce5c502e5bf01f9450ea92d0d05d002a98203f5e804c99a0275c901797b01b9770359710315bd01a96f0347ed0965930cf7d504357b0645b901196b01e10600610506b74111c72906c20800420f09a20b08272406020d0222070462be0082130032bb2042b91ff2b71fe2b51fd2b31f22c1047416010c1b00e1bb00100700c10b01457602841505fbc501540b05e40d05d40f05c41105b41305a7d00572660190002100b405e05901b11b78c1c35331a45de04099003e00510a1b91a300910b5190ad5130ac5110ab50d,
0x13655660c935f19936901c9900947133641b40022651f851d09c5dc03c5d002a5cc03000700c2691978cf0a298e09298208597e080c1b0517140b7000bc45d857253d52d5255203bf2bf2091b61050b405b00800205e40a01040d05d40f05c41105b41305a41505f0004162670b40310a626600725d1b02632785c927377a0c70ae0050b10d29360f826121225f20f2691972651f89252720005dd5da5d85d15cd5c05bc5855725645204170b401e0596d20b91b00028810451b30df36601e6cf26c3651a287d16600400a0031e76db0311bb00100700c1b91a3000bc453d52d52552051c1b61b400800216d8d609f72906c20800420b0822070b672415e8d311f00057b5773bd21221020e20c05b04b1e41b40021b31e31b11e21b93631b73626ca15c6eb36151d09c53c1280008ef8ce3bf1ba0090482181b60021b91916cf2581b51e41b31e31b11e26ca15c00803d5241a08d609f7290bb5200d451d09c52c1933be0233b90f33b50f28de0443b72098d215e57a0435760287d40847d005510400610708c7dc0af2be0082bb2042b91ff2b71fe2b51fd2b31f22c104710b0365a002f8cf0a23bd18c3bb18e3c102605a01320d03ac1b00e1bb00105d06e58202e05901921101b74e0cd72509a72106a000bc457220f05e04603d1b20021b10596d20b988104536602536336036135f88835e6db0311b50463651e08791df1b70656cb07200400a00303e36901c1bb00100700c50d0b035f1991b91a3000bc452d52552151c00803d1bd1b30df6cf04f36602551414836901c1bb00135f1991b91a33631263610fd6c2088000bc45213641b61b50080050460253631263610fd1b40441b10463672713651e01b70658992708791df6cb07200400a00303e50d0b035f1991b91a32651f853d02c0090340b501136901c1bb00100700c52d09851d09cbc50875200d45241a03be0233b91d88d609f8d215e7290bb72509a20e00420b35d20926e3b50d92071d37302605d90205d002a57a0435760285a008d3c102621300398b0869820857d40847d00557fa07d7dc0af3bb0ba3bd0f7000c1a8de8ce5833b62bf21020c10505b04410e87c0e03620253611806cf0548800b96d305900052552136836636435e1b10050461692670e425d1b078c08e79606777a0c70ae0050b10d29360f841603f25f20f5bd01a96f0417c010d5662178c235c2612125c102d9730767c412956a16e8c61e651417f51016c5db03b98d08f7de18d5840f987012e6be12c7321d43620253611808800b95241a03b50d96d303d21101b1b20023b720905f09735f1991b91a353d01e36901c1bb0012071d38d609f5de0405d002a57a0435cc0305760285e804c5a008d10b000bc50873bb18e3b91d874e0cd73007c7290bb2691979900949820857d408497e0807d005599a0a37fa07d000c1a3bf3663642bf26420f1b61b41b01050b405b00800504401041505f40b05e40d05d40f05c41105b41305a26600725d35b263267269197000c1a41626426025e20f0b403f1fb1b60021b504f6ce0901b303d1b10596d20563670458800771bb001000bc452552150c1b800303e0c06ea0631b40021b71fb1b303d1b10593670456d205688007700200a00502c1b91a350d0b00090341bb00100700c000bc453d52c52551c02c0021b71fb1b50c01b303d1b10593670456ea0636d205688007700200a00502c1b91a350d0b00090341bb00100700c53c12852d09851d09cbc50875241a03be0233b91753b51d28d609f3b72098ee15d57a0435760285920967d40847d00557ec09e10404e5840f97320ed7290de20602e74102720f07c7310ca2be0082bb2042b91ff2b71fe2b51fd2b31f22c104710b0365a002f3bd0f720d03a3bb0ba74e0228df0997210718cf0a23c102621300305a013c1b0d505901921101b05d06e00058257205e02e0a41b60021b304b6de1171b504f1b10546ea0636ce09000200a00502c53026f5200d453c1288e21e58d215e8ee15d5861395760285920961b91a37e00917d00557ec09e0090341040061bb00100700c52d09851d09c107018bc50873be0233b91793b716873517772508220a00420902e2be0082bb2042b91ff2b71fe2b51fd2b31f22c104710b0365a002f74102774e,
0x141603141505f26601a5841e88e01d65d902098b0867dc0af5820998de0f720c02e20f06a7200c18cf14e5e804c5c901799a0a397b07f10400610702910b0007cc0327fa0492be0350b5011bc501e5a002f05a01305901974e02257200221101b21300305d01dc1b0080003bd05e00e00725d1f425f1f626519b2612002632015cf0b45cd07a0b50535b807b2c00082bb0382b90522b70372b504a2b30335d11a846b1964152757d10147d30817bc00910a01c2bf0514170e9269274267015bc400e000c1b00801e8de0f73bc0233bf087000bc505e05b01e00725d1f425f1f626519b2612002632015cf0b45cd07a0b50535b807b2c00082bb0382b90522b70372b504a2b30335d11a87d10147d30817bc00910a01c46b1964152752670152bf0514170e9269274bc400ec1a0230003be3bc05e05b02302e20f06a7200c18cf2533b40233b72095760283b90273bb0367d005520d0253c102658a0fb5861397e40737e009110400610702910b0007cc0327fa0492be0355a002f74e02257200221101b213003000c1a3be3bc05e05b02315920800420b17720726320f18e7381e18e717a7341e58e336a213003000c1a58b5873bb21020c05b0360350b50532c00082bb0382b90522b70372b504a2b30337bc00910a01c000c1a5a12be03500420b07520907e20705000072121221020e20c02e00420f06a20b07520907e2070507200c18cf25421300357200221101b000c1a3b920c05e05b0270eb3ba0233b90f13b70dd3b50d93c1026c1b0bd21314720705021101b72003a0003be3bc20d05e02502f5a101a74e02220c004c1b0bd21314720f06a20b07520907e2070505841e87200c18e01d68cf14e3bc0233c123d3bb1883b90f33b711e3b50f25720022670153bf087211192582099000bc58df05e05b01e0082bb0382b90522b70372b504a2b30332c10537bc0090b403510a01c2bf01a000c1a5a158558357326620d01a2042ba0082b71fe2b31f22c10472b91ff2b51fd0002be10a01c00725f12725d15b2611de41706292504d0b00050af1ad2651f82632782691970b50cc5f60749a80a77a41625d90205dc03c5d002a5c901798b08698e09298208597b07f10404e2b91ff2b51fd10b0007cc0327dc0af7fa049000c1a5a15855835732bf26620d01a04357b04b20f18c7d40843bc0233b90f33b50f28de0443b72095760287d005510400610708c7dc0af2be0082bb2042b91ff2b71fe2b51fd2b31f22c104710b0363bb0ba5a002f74e0223c1026213003c1b0d558202e3bf087bc40028cf0a220d03a72107105a01305d06e05901921101b00057205e0020c541001040d0c340b0c240f36926200726121291d1195c102d9730767c412956a0e225f26825d1ea7180cb20a0042070de20906c72809f2670314151214170d14131209350be0b00050af19d8d71a052503d0090488ee15d5e006959209652000251d09c74102799209b7ec09e52c1933be0233bd04b20f0463b90f33b50f28de0443b72092651f85d002a57a0435cc0305760285e804c5d90209820857d408497e0807d005599a0a398b08610400610708c7dc0af2be0082691972bb2042b91ff2b71fe2b51fd2b31f22c10470b501110b03620d03a3bb0ba5a002f7210718cf0a274e02205a0133c102621300305d06e58202e05901921101bc1b00e1bb001000bc457205e0020025241a08d609f72906c20800420b0822070b672415e1b701a53c1288d30d400904851d09c3be0233bd04b8ee15d0b50113b720957a0435920965a002f2be00874e0222bb2042b91ff2b71fe2b51fd2b31f22c10477410273c102621300357602810b00020d03a3bb0bac1b00e1bb00100700c7d40847d00557ec09e7fa07d7210718cf0a2000bc45d857252d5203b83b421020e10505b0021e700200a0050726db1906ca06500052d51c1b700800601a0104151214131209350be0b00050af08e40f0c478d1694110c540d0c340b0c226200725d1e926703141701e5db03b98d08f7de18d5653685841e88e02648c136752e24350f36688a24286b20825f20f3660255bd01a3651a296f04187d1662612125c102d9730767c412956a16e8c61e65141487c010d5de0403631263610fd00400a0031e76db1dd6c20886bd,
0x154b12f20f0cd20d11220b11120911020713a74f0975a008d2be01c10b000bc50157fa07d05e001213003c1b0080002671050af00201b21000100005e00102c53c0e451d0837960677771860ae0050b104d5e804c5c901799a0a397b07f1040065241a510b0007cc0327fa0499240622be03552d09810701841505f4160315a002f3be0230b501f05a013bc50150590195720023bd00e8df01a26600174e02221300305d01dc1b00800021005e0010c777b1b55cc0302640072610e625f0f625d1c92630a097e0807960677771860ae0052691970b5011bc501e0b104d9240624160015e804c5c901799a0a397b07f10400610b0007cc0327fa0492be0351070185a002f3be02305a01305901974e02221101b5720023bd00e21300305d01dc1b00800026605e0010767c412997202d56a16e5c01198c61e691c3715141a736727153426d89927053026f8e61e100400a8e21e57391ca00303e7350ae20c00420b07520907e2070507200c11b91a353d02c5241bf8cf12350d0b000903492c0d352037020f36f51d18958a0fb5861395d002a92809341419b77f1bc7e40737e00919820851bb00100700c92504d0b00050af0c777b1b52640105cc0305c901797e08097b07f10400610b0007cc0327fa0492691972be0350b501152d0981070185a002f3be023bc501e05a01305901974e02221101b5720023bd00e8df01a21300305d01dc1b00800041626605e00100420f06a20b07520907e2070507200c18cf12351d18992504d0b00050af1ad2632785dc03c98e09220d0254140105c901797b07f10400610b0007cc0327fa0492691972be0350b50111070185a002f3be023bc501e05a01305901974e02221101b5720023bd00e21300305d01dc1b00800041626626405e01001040d27640f36e41336d20600420b1ea2091e940b03920f03f4110f425c00725f02026102692504d0b00050af1ad2632785dc03c5c901798e09297b07f10400610b0007cc0327fa0492691972be0350b50111070185a002f3be023bc501e05a01305901974e02221101b5720023bd00e20d02521300305d01dc1b00800041641426626405e01036c41201040f0bf40d0b240b0b192809377b1b34110f492504d5cc0305c901797e08097b07f10400610b0007cc0327fa0492be0350b50111070185a002f3be023bc501e05a01305901974e0225720023bd00e21101b21300305d01dc1b0080004164142610b105e0261de26000725d15b25f0200b00050af1ad2632785dc03c5c901798e09297b07f10400610b0007cc0327fa0492691972be0350b50111070185a002f3be023bc501e05a0130590195720023bd00e21101b74e11205d01dc1b00800041626626420d05e02513b40e01041518951c1238ce0c172102e41313d9440bc20f36b20d12740d0a840b06692c0d377f1b24110f492504d5d002a5e804c5c901798208599a0a397b07f10400610b0007cc0327fa0492691972be0350b50111070185a002f3be023bc501e05a01305901974e0225720023bd00e21101b7970f621300305d01dc1b00800041625f0b105e02013b40e0109440bc40d0a840b0667970f625e0072610254151214131209350be4170624110f492504d0b00050af1ad2651f826701a5d902098b0867dc0af52c19358209925d0262632785dc03c5d002a5e804c5c901798e09298208599a0a397b07f10400610b0007cc0327fa0492691972be0350b50111070185a002f3be023bc501e05a01305901974e0223bd00e57200221101b21300305d01dc1b0080008df05e01a00420f03f20727625f0a826102540c01020b1ea20d15b2091e941512141312040f13b4170624110f49350be9440bc92504d0b00052651f80af0675d90205d002a5e804c5c901798b08698208599a0a397b07f10400610b0007dc0af7cc0327fa04940b0392691972be0350b501152c1931070185a002f3be023bc501e58209905a01305901974e0223bd00e57200221101b7971c921300305d01dc1b0080008df25d05e02601040f0bf40d0b240b0b10004164144124102610b40251850ae0050b10be9340d17861c64160310005d858352d2670b401a02c53c0e451d08352d1c67960677771867871850ae0050b10be9240629340d15241a5,
0x115326919746d0c80b50532c00d62bf1367d10144170007be02110a00205e001c1b0080000000b0bc519200913050c14f21000471012420f06a20705020b1762091ce5631947200a57321cd7bd02457300a58504e10600610507d7fb08d2be01c20d00b2b91ff2b51fd5a109774e00205e001213003c1b00800010a00200725f1f625d1f42612002632012652025dd09d5d10b35cf0b45cd07a5b807b7d30817d500f7e102b7bc0092670002691970b50532c00d67d10147be02105e00100041710b00010954b12fbc519200913021000420f0cd20d11220b11120911020713a213003c1b00800074e00238395323a4141705a109774e12f54a1090091000b40050b10000af002bc501505e001213003c1b0080004172670000ae20c00420906c20f09a20b0822070b673438272838172426621113000810954b06f58738057b14457726b7a50b593937f92d1d992926a5f708b7fb0005dd09d5d10b35cd07a2c00d67d10147d500f7e102b7be02110a01c2bf00cbc501505e001213003c1b0080004172670b100013000810921000454b12f20f0cd20b11120911020713a74f0975a008d7fa07d10400a5720a572100c20d00bbc501510b13605e001213003c1b0080004172bf2670b100c00610702410507d7bc1947fb08d5621245a109771114f74e12f50d0b054a10900913021000420b07520907e20d00bbc501510b13620f06a20705005e001213003c1b0080007212bf2670b100c1257101245631947bd02410600610507d7fb08d5a10972be01c74e11205e00100020d10a00b0b050c14f00913021000420d1257101245631947bd0241060062be01c10b00b5c927392527220f06a20b07520907e2070507200a557300c105002bc501505e001213003c1b0080004172670af0021087cc00b2c00d67d10147be02105e0010005c810b00b07c20e00420b0cb2090b720713873137e71937d71537c71337b58237a56a3795663785643772111300080b050c04293437691c37591837491637320d03a7660895d80d75c01075bc1065ba1057dc0127c40167c000d7213725b807b2c00d67d10147be0217bc00910a01c2bf00abc501510500205e001213003c1b0080005734172670af00c0297cc03210600610b13605e0010005732bf10400a130008109210004]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_m5s4_4294769664 : ¬ PEqualNP.Library.LRAT.FormulaSat (PEqualNP.Library.LRAT.LinkN.enc2 5 4 (PEqualNP.Library.LRAT.LinkN.rowFun 5 f_m5s4_4294769664) (List.range (2 ^ 5))) :=
  PEqualNP.Library.LRAT.checkW_sound _ c_K_m5s4_4294769664 12 c_Sw_m5s4_4294769664 (by decide +kernel)

theorem lb_m5s4_4294769664 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 f_m5s4_4294769664 t → 4 + 1 ≤ t :=
  PEqualNP.Library.LRAT.LinkN.size_of_unsat2 5 4 f_m5s4_4294769664 (List.range (2 ^ 5)) (fun _ h => List.mem_range.mp h) unsat_m5s4_4294769664

def f_2 (x : Fin 5 → Bool) : Bool := (4277992448 : ℕ).testBit (tableIndex x)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 5 ≤ t := lb_m5s4_4277992448

def f_3 (x : Fin 5 → Bool) : Bool := (4294769664 : ℕ).testBit (tableIndex x)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 5 ≤ t := lb_m5s4_4294769664

def f_1 (x : Fin 6 → Bool) : Bool := (18446462534307282944 : ℕ).testBit (tableIndex x)
theorem req_2 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem sub_2 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ false x)) t' → 5 ≤ t' := by
  rw [req_2]
  exact lower_2
theorem req_3 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem sub_3 : ∀ t' : ℕ, HasCircuitSize 5 (fun x => f_1 (insertBit ⟨0, by omega⟩ true x)) t' → 5 ≤ t' := by
  rw [req_3]
  exact lower_3
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩ ⟨(fun k : Fin 5 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩ 5 sub_2 sub_3

def f_0 (x : Fin 7 → Bool) : Bool := (340282366841710296245190529942776971264 : ℕ).testBit (tableIndex x)
theorem req_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem sub_1 : ∀ t' : ℕ, HasCircuitSize 6 (fun x => f_0 (insertBit ⟨0, by omega⟩ false x)) t' → 7 ≤ t' := by
  rw [req_1]
  exact lower_1
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false ⟨(fun k : Fin 6 => (48 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (20 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩ 7 sub_1

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [11, 13]⟩], 14⟩
theorem witness_fan : FanInTwo witness := by
  simp [witness, FanInTwo]
theorem upper : HasCircuitSize 7 f_0 8 :=
  ⟨witness, witness_fan, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104521__k8

theorem PEqualNP.Outside.V_meta_104521__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710296245190529942776971264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366841710296245190529942776971264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104521__k8.upper, PEqualNP.Outside.V_meta_104521__k8.lower_0⟩
