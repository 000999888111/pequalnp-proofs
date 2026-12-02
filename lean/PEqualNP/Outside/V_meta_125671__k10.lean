import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125671__k10
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (6944656180525858816 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0x66607700 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0x6070 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0x67 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (0x6670 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩
def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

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
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upper : HasCircuitSize 6 f_0 10 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

theorem eq_0_2_1 : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_2_0 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_2_1 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_2_1 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨2, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem eq_4_2_1 : (fun x : Fin 3 → Bool => f_4 (insertBit ⟨2, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 5 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x11b61e02d63b925a1df1231de1dd00000054b12222016d00000000045b2d554a54932d00032c45a12100025932b13a2932580005485475460004592d41dc00016c21f2570001200e510b0000e41db21e54554425654300032a2d318a0004584574563b829202b0260cf05c0e301101c01b082061002010071,
0x118c4625530000d125d3344613bf0005525510f815510c1b81e44602950000d025c1251b729406c1e317103d0540960950945503331e20f72231702221e145f00054f54e3be00018b0003bd0000002d83bc45e3320f645d33133016f0833bb32f16e00045c54d3ba32e2d70000e70000e622112400025b54c,
0x108400046433c29833b1912dd33a25f2970001760000d219009822546355c1e800015855b1ba18f18e3391292dc3c23c13381e70c009706608a07713e10e0002db25e13d13c1751e615710d12855a3370002245590005585571565565551e500018d3362da3c03352d91745541272961260bf1b913b173172,
0x15630313c90991ea3c80000003c75620d400056103246d0ba5602e00000000003c600006202017803508e22819412b33e2df33d00007e04646c0ea22722629b02819319246b17700055f29a46a2de00046955e0300004680d300046712a3c50e955d3c43c346602f2990850001bb01e1e90344650e808b07d,
0x13d13d00005711ed1ec22a1952295701bd34156f3cf0000004773ce47600047500034047447356e0000002611bc26013f3cd00056d56c56b0003cc47200000047100056a0005693cb3ca00000000000000056847000000046f56733f0005662e256546e0000f90422e10ab0001eb0000000000005640aa000,
0x12a40002a322e3d60002a22642630001790ac2e53491f31f200000022d15b3d547f34847e47d0000d50a112c2623471421f100014122c47c2a12e434647b5752e33450000000003440005741f02a047a4790005733435720a00fa3421ef14015a1590001ee0001be29f47800029e29d22b3d43d30003d229c,
0x13de00015f15e3dd0004875813502a74860000ad1454851bf00058057f57e00000010f0eb4842e857d4834824810002e70520671f519622f0001443dc3db0000fb0a23da57c2a63d957b3d800034f26548000000000057a57934e0002a514334d00034c00057857757634b3d70780bb34a1f40002e615d15c,
0x10003560000000000005965950000005942ee0000000005930000005920000005911c04922aa49149000059000058f2a92ed58e2ec2a835500048f00058d58c58b48e3e03df58a35448d58900058800000000035300048c48b26658758600058500000058458348a4893522eb0002ea0004880005823512e9,
0x10000002ab1f93590003e70000000000000fc2304970004965a50000000001610ec0555a45a34950003e63e52690d612d0000003580000005a22684945a10005a00000000000001f81f73570003e44930003e300059f0791601f60000000003e226759e59d59c59b59a0000000000005995985970000003e1,
0x103e26d5ad35f00049b0d81100000000b049a2344991461fc2f22b223312f5ac5ab4983f12b13f02b02af2ae09a0391621c22323ef1fb0c53ee19812e5aa35e1fa23135d2f135c0005a90000005a85a73ed3ec1c10002ad0003eb2f05a62ef35b26c1970af0d726b0000003ea0ae26a00035a0003e92ac3e8,
0x10b22700001021011c73f713007214800049e2f92f81002013f63641133f517d20019b0b117c11217b11100023726f1c60ff2361c51ff0db06e04317a0a40da1c40fe0bc19a1991fe3631fd0c62f72f61c33625b05af3f42b52b449d5ae0002f53f326e2f423516349c3613f22f306d0d90a30fd2b3360147,
0x100036a2b700000000036917f11600036830000000000036719f4a419e00000019d0b43662042ff0630005b527417e1ca1641321150565b45b319c1c92732fe1492034a304a3fb1c806802e2b60b30dc2fd09b3653fa1310732720c71140ed0000005b22fc2fb4a23f94a10a55b14a049f2022712fa3f8238,
0x13050000000000000000000003040000000000000000000003030000000000000000000005b70003fe0000004a92755b600000018000036f4a80000000004a71cb23a00036e36d00000000036c1a20000dd0000002051a130200000000009c3fd0003011a04a60000000bd00036b4a50000000003fc2390b5,
0x130a5c50333705c420601d0f00ef09008f00801a5c32761a31cc0c20c140123d14a0ee2b823c02100600b40004b01901700505e5c23ff01505d00400f5c15c00290443090000000000005bf5be5bd5bc3080000000000000000003070000000000000003060000005bb00000023b5ba5b90005b8000000000,
0x100000018218130e1a71a637a5d05cf5ce5cd4b44b35cc5cb4b20000005ca0005c95c80000000000000000004b130d4b037937806f23f1a51cd40537737623e2b94af0000000000000004ae5c73754ad14c14b1662073741a400000000000040430c40337340230b4ac3724ab0a64aa1033711170001655c6,
0x11180b64080860df0000002082ba3802411831a900040737f1a827731037e0005e01cf37d0f11ce0000000000005df0000004062405de37c0de37b00000000000000000000000010413330f4b75dd5dc5db5da5d95d80005d70000000005d64b64b50000005d55d40005d35d20005d1000000000000000000,
0x14ba40b40a4b90000005ea5e95e80005e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e64090000000000000000005e50000005e40000000000002bb0000000000000000005e34b80005e25e100000000006927810514d0b7,
0x10000000004bf0000004be0000000000000000000000000000000000000000000000000000000000004bd3112bc00000000000000000000000000000000000000000000000000000000000040c2790000000000000000000000004bc4bb0000000000000000000000000000001d0000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000020941040f40e0000000000000000000000000003820005eb0000000000000000000000000000000000000000000001aa40d381000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x104352130209736700031a0860bd67a5c20002514100bd67a2750001790900bd67a04352123a3203fc0000971185b75185b629012c51b5ba0060282b603851d5b85ea01902a0142d81fd51f5b960e00704e0182fc36452123a63208e07223b3203fc65608f0960c05175be5155bd5135bc5235bb00067b0bd,
0x124d4aa63208e2475982455972435960006574d85eb0bd67a0435213080003292090c067a04352130709736e0003260c20c067a04352130609736d0003240c70bd67a0435213050003230560bd67a04352123a00032104f0c067a04352130409736a00031e0790c067a04352130309736900031c04b0c067a,
0x11792750971a267b1cb4d048d2513de4ce3524cb2e80006572455ec2de3fa0dc16a05b09808109530009336632305632104f31a0861734b41715d316f5d116d5d01773711750a563208e1792750971a267b1cb4d03df25148b4cc4894cb3dd0006572434bf3702483b75ea01924b4a960e00725141024f4ab,
0x12463b72493701711165ea01924b4a91731020954a860e0072455ec2434bf4d85eb32920932104f31a08625141017909009711824f4ab17737124d4aa1750a563208e00065710505b16d02f16b1a83f70bc0980810953000933662434bf32104f31e07931a0861734b51715d416f5d21773711750a563208e,
0x110324e03932305631e07967b08f0731496570ed4af3db22b34e4aa34d0001772213833b724d13224b30e2494b62475dc2455db2435da1765dd65710525141067b0bd00024e03910565640000022b38210565623c0001531aa10565614900007313305b16f02716d18216b1a83f809b0980810933664cb350,
0x137914f4b314d4b114b5c91495c81475c715323c6570ed22b2a44a834a00007421f0870600711c806f0c63010d32fc07d0750683fd2393f809b09810324e0393240c732104f67b08f0731496570ed4b048122b2e64ae1434ad57a00017722341106006f0b20712fb2fe0612fb1760750683fa0dc3f70bc098,
0x10b409810324e03932305631c04b67b08f0731496572b73d710d1535543d01730001771470a637b63300715118060f5c52262912255ed21f08717520707506809810322341122138324e03922b38267b0bd65737100024c17722805200763237b15130d60f0196571055eb5c400024c1742282255ed0e2151,
0x141124e0393240c732104f67b08f0731496572b73d81281533c03d60763d515600017714b0b706006f0db0712fa2fe0612fb17607530f3fa0dc3f70bc09810322138324e03932305631e07967b08f0731496572b73d713d1535593d215500017714909c0db06e0600712702fe0610750682f90d23fa0dc3f5,
0x16572b71535530004a93d10743cf1775ee16d3aa06c12201005000112b3771291cc1273751252b812d00504d1c504b0fd04f0d848c47c48b1f00006322db2dc2d21fb18302a2032a22013d51ff2a11fd2631fb2620002042992bd4901ab06007127206f1133010d32fc07d0752763fd2393f809b098103223,
0x158531c04b24c2070004cd0991754122e92d31ba24c2073f311517405b1732bc31a08616b1a817927567b1cb2514882433dd00017609916c16e1704cb5ef1e83f31152ae48731a08624a2b90000994cb1732bc2f906e0600711c62f70842f90d23f50b43f311509810324e03931c04b31a08667b08f073149,
0x12b60fe2b438e4c10251dd4ad1db5c61d93741d74ac1df01600060e02c10500c0101273ba12532e12316d12b5df3aa06c00012c2d22021280514c058424a2b92b13c417205b16b02e17155c3f50b417541231c04b16f24016d18217927567b1cb25148b24758324558200028d1764cd0995f04663f50b42d4,
0x12d52d82034841280505f10010511ce04d0d93b203c00004e2932da04a20012910602a20130c1ff4af1fd3781fb37720502000063220212b09101012d0051274bc1253101232bb63300700060e10520212812a1d000f0291f90270ad38c21f38729210001b10500c10700460f01402d09910312200002a2af,
0x14cc1762912d43f85f229122918122530d21f08722b38265710500007422022222615114d37b24d3542290fa1750450006321503f84d04ac2d94c201012b40712737c1250f01231cd00012c02d1fa1fc1fe1280514130101231e012745d1253313b10c53ac2f304c00112b4b012d00504f1fd04b360000632,
0x11270951252213b30d93b10c500012c2d82da12212a12804d41400104d0c504b03d3b01e03ab16d00004e0502d82d31234c40600751a707349f0712703d02d900028d2f822406e14d4c305b16f3c21751291730e83f42b609408109909b09336832104f31c04b17909009711817122516d19216b1910002b0,
0x121f37920002a20502022b3826571051ff23e1fd1a41fb1cc63316400015120212916658124837f28b4643f311509808109330132305631a0860971a267b0c11793c53fa2270000944cb4d32931714150101273ba12532e3aa03d04a00104d4141234c412d00504f1fd0006320502d82da2d312a12820a010,
0x131c04b1790900971182271802231a62211a565708e6330182d416204f0d82d30a20001514823aa3ad24224409424c17004d4c50010510b604f00a07414d2271802231a62211a56331646572b704d17904b0bb1533c03d633700015148a3b22db2bd0b607418105006e22829122718022530d2231a62211a5,
0x10971182271802231a62211a512b3781291a412737665708e12d0056330181df0161070042dd1c42db0fd04f0d82d314648d47d48b14148315900015120260e1fd04b5f305b17520716f24016d18216b1a81732bc1770680980810933682473504cd2654ca3512f90a42f626f3d01e43cf29507414d24e039,
0x134520557448634348315900015120260e1fd20b08109317e0991043f50e81720dd24b5922b11c02b912e02c1a30952041d60254d45934d21bf3902d53881201dd4091db5e91d95e73005b32fe0490fe01b14f37e1032781011cf12201012523d3d955a3d71e607414d1051d00514c024e03932305631c04b,
0x13df24d48c2453520933fb3cf2953d71e64d12a74cf3532d30a22db2bd2fd2fc2fb0ec3ac0f53ab16d3b30933d42da3d23361220102d81fc2d62b412523d04c0010510b604b5f307414d24e03932305631e0790971182271802231a62211a512b3781291a412737665708e12d00504f00a6333ff48b141488,
0x124016d18216b1a824548d0000754d024224c2460994c600f0270c40292ef38f1dc3881200fe01b1052bb1032781011cf10700402b2ac0001232b02b702c20212a12860e41629a3f809b29158c32104f24837f0004d00991713840dc3fb1932934150980811704c50952044ca3514d21bf2f626f2fe049243,
0x10780db23f0080700df30b0e10030033e200715f43d5660005ea28d28a0041b21b54c725636d0fb0da01a0080700df4020dd4010e100300700e0033e54433c90005ea2952930041b35f40ce1b756c1b556b1b356a0001b84483112262b548e24a2b93f809b17205b17138432104f17909017706817520716f,
0x101610700402b05d3d81573d42da3d01e407414d24e0393292093240c732305632104f31c04b31a0860971182475d52434b42271802231a62211a51fb4ae60f10267b08f65708e20502063304a2dc0fe2d80c50512f42d41623b42933b30933b01e012d3bc3ac0f50001511fc04d1231735f54560dc01a362,
0x12af1d71a302600f0291f902d1c03942d638c16c3881203872570fe01b1052bb1032781011cf2030a048a2bd2da1e63d604912b1e12bd0aa2b80b92ff1bf2b70342b50e92b00e84012743fc36c4d32043fb1a03f919f3f42b60940810994c609336b24d3544cd2654d52ed4d12a72f90a43010552fd2fc1df,
0x10e00041b741701a0df4570dd4050db23f3620780080700033e243d46e1b60ce1b54c728b3411b35f44830fc0053e82d31264483112922613cf0b11b905c0e100320002a00712c2f62ea28c4735eb0ef1ff40a2991ed29429b2911bc4ca2ff1dc0253f30331db1bd1d93cf4652304602ee2af0ad46d10f468,
0x104b1790900971182271802231a62211a567b08f65708e63304a2dc0fe2d80c52d41623b42933b01e012d3bc3ac0f50001511fc04d12327a1893651f700830a0da01a0df4020dd4010e10030005ea28d1b327901a0df16b0dd4050db23f36d0fb0080701b546f1b333e0033e243f56743d46e00028d295006,
0x112c28c3c35eb1162991ea2942df29322729122517005b17504516b19116f3c216d4654012743fc36c3fb1a03f919f3f42b61771030940810994c609336b24759124d3542433df4cd2654d52ed4d12a72f90a43010552fd2fc3d81573d42da3d01e41735f507414d24e0393292093240c732305632104f31c,
0x131c04b31a08663316467b0c117946716f3c216d46500015104d12228d3f51700934c808109519f09319e32104f31a0860971a267b0c117933c3f82253f30e700029128a0981715f601a0dd0e40db23f36a0eb0080700033e10df30b43b2e128a4c71b40ce1b74170053e84483111b32791b905c0e1003007,
0x16321fc04d2922db2b61fe1254181ef20202a2b00e82014791fb3421ff1f21fd1f117205b48523448f19a1750302d51e42df1753d10a43db06216b0830741811771032f82653023e022829122718022530d2231a62211a521f3794d64a63fe1ca4cc3680991153f219e20502024e03922b3826571053260c2,
0x12b14682af3902ae00060e1042bc2b92bb29902c0fe0274c900f0272320291f939312338c16c00002a2b42bb02c0ff20c0912034b000063205012b02b1393860ad02600f10201b0292311011dd38e4c110700402b12d00060e2b42b62af10402c0fe31202a2030a02012611fb2b820502048a1793b3094000,
0x12013d41ff3470002042022951fc1fa48c31301b1031b51011dd0ff1dc39112e38e0990001061042b62b902d13401b1033b910132d3950d702800f0274c90ff20c10700402b12d00060e1042b62b42bc2b92bb29902c4ca10f46c1ed3943b91dc0251db14b10201b1d73d21d93cf1011df1df01610700446a,
0x130129515021e2202260704b05f801012509412716f3b20bb3b01c204a00104d1c548c3131fb1832dd1572da1e62d825d2d31263cf0b13d90553d60493d409a0510b620502012d00504f00a1fd20b07414d2271802231a62211a563300765723b07336400060e12a2021281222fc2fe3012f72951515f702a,
0x14121732bc0980810952040933fb4d21bf4cf3534cc48a17738324e03932305631e07922030f1792750971a267b1cb2fe0492fb0ec2f85b02514882473502433dd3d713d3d21553d12d80000752444cb4d01492be0e214d1a714b27614737d14930f14f37e0740601531aa07313306f14822557c223481000,
0x11b40ce1b75680df11f1b905c0e10030090eb4435a236b4940005ea28b2921b20054cb01a0dd1da0db23f3692680080700033e143b2e10df30b1b40ce1b32791b74171b905c0e100300700e0005ea28b28d2952910045f90101273ba12532e00012c12a1281223ab20d05b16f24016d18216b1a8171384175,
0x105c0e10030070540054cb1b32795eb20529447e29312b28c47828a1ee20002a1ff13f48c26e48b0a34842f34820a204c0011fd23d1fb2b820502004f04205136104b03d2dc0312db01f2d62992d41293b51b63ae18a3ad3310002026323aa2d31253f53f73fd3fa1753851f536345543b2e10da01a0dd372,
0x13d74af2fe1350e21531aa14f37e14d1a714b27614930f14737d00015021e22022222422607520e02a1ff13f2011ee4820a204c0011fd23d1fb2b820502004f00a63304a04b03d12d45e3ae18a3ab32e00028a2021252d305041901a0dd0e40db23f36a0eb0080700033e10df30b43b2e11b40ce1b74171b9,
0x15a10001b82932910032410101250941231cd3b206d0500011fb3421291a412737612d00504d2f704f04204b1464902634855724831590006322d32da2e012a1fd38655e3f70bc2d658831e07924c2070004cf0991755fb0600731330715b106f4a00000743d22fb4aa5fa0600733fa07102d06f2b5000074,
0x100207000518400908528d2d72970f72920531280101271241230f51b905c0e10035eb0283b71123b51103b206d3ad2f400012c2d52dd2df2da00612a1240513140ce1b73cb1b54711b333e1b905c5eb0284473e600735643d3e30000e028c29600518401a0dd0e40db10a0df0e30e10035eb5c036a3e4368,
0x105106d12709500012c2d32da20212a28a1281223b25fd20d12908212316d00012c12a28a3ab16706e20002a1280101fb2621233be1ff34612709512b09120502012d0054912f73b90ff48b0a33b30d90006322da2e02021fc12405004d5fc4031b60ce0de01a1b53ca1b33c90dd0e40db10a4423e536a3e4,
0x10df11f1b24cb0e10030090eb36b49400028b5ea29200541a01a0df4570dd4560db4550000e036304601a0df4580dd0e40db10a36f2aa36a0eb0002920e02970090c801a0df5470dd5460db5450000e037014e00105131404f04204d0d912d06b1250940006322d52dd2df2da00612a04a3b327b010125419,
0x10e93fb1a03f919f09408117710324e03932305632104f17909009711867b0bd0002912b509217409838705b16f08a16d07c16b0831750301712df1730331771033fe1ca3fc1a10991153f219e24e0393260c23240c731a08617909067b08f65708e63301804f17c0002de2942ae0933154010dc01a0db30a,
0x16322022d328b1262294ae05012404d3aa5ff06006f0b20712012fe0612f90d217605b16f02716d02f16b02e1733c417114c3fa0dc3f809b3f70bc3f50b409838732305632104f31e07931c04b1790900731496570ed22b2a40004ae4a90092912b52b10740921745fe05b16f12a16d19216b191171225173,
0x100402b05d37014e3630464a81424b010e60f0190e100300705400541a2d41622dc0fe5eb20529312b3ac0f53b71e33b42934b415e2e05fc15127a20002a1ff13f1fd1591fb15822115b21f2a31220102d820a12b09132104f31c04b09711820502012d00548b0a34820a22db0512231434a607712916e000,
0x12e72b42302b05a52af0ad2b92af02600f02d5de46929b1d74742950fb46033f0294b94641bc4624762900d528e49328c1f636c16b1dc4083690e33675433653290de01a2df1ff2255800dd0e40db10a48f34829926936a0eb2970c838c16c3881203872570080700fe01b0032661052bb1032781011cf107,
0x11ff13f1fd1591fb15812820d12316d12b09120502012d0054821463aa03d0006322022d305004b38802a1fd1a41fb1cc20106e12820d12316d1ff3463aa5ff12b09120502012d00548b0a32db0510006322022d328b1262294ae05012404d60008109519f0990b43f80453f44661745fe07520e093315227,
0x12b42b62bc0263891dd10001b38e4c10ff41b0270ad38708800002a1061041022b42b62af2bf00f02d0990291f938f1dc38c16c00002a2b42b60260ff41b01b1012920ff25700010610410238708808109519f09911532104f31a0860971a267b0c13f80451792983f21ba0002d32d909217520f06e20002a,
0x13fb1a03f919f09408117710310700402b05d2b538724e03932920932305632104f17909009711867b08f65708e63300760f0190005ea1041020df2910921740984cc1bc1dc5e546523038c21f0005ea1040df2912b402710160121f38d1f902800f10001b02d1962af2bf0ff41b38708800002a106104102,
0x121f2a33690e33653290002d34a74ae2d95ea1041020092240df4a909260306006f0b20712012fe0612f90d23fa0dc3f50b432305631c04b0750680731496570ed22b2a40004ae4a90991776022304641bc38c16c1dc4080fe01b1016010263892bd0aa2b703417205b16f12a16d19216b191171225401274,
0x13d52fc07406006f0b22fe4912fc2a74d248f4d048e22734b24a2b92b608d2b42262b13c417205b16f02716d02f16b02e07120117114c2f948a3fa0dc3f809b3f70bc3f50b44cd5f01776020984cc17520f24e03932305632104f31e07931c04b1790900731496570ed2900d528c1f622b3d622315c22115b,
0x11fb2b812460004c00122115b21f2a304b38812b09124e0393260c23240c732104f31e07931c04b31a08617909067b08f0731496570ed20502005106d04f0422db05122314322b3d64a60771270950006322022d328b3b22294ae31600f0291f902d35b38c21f38a2d400002a2b30262b41014cd2da15020e,
0x12dd26e2d423448d47e4844792950fb28c1f636c16b3653290de01a0dd0e40db10a22557f36a0eb2970c800807038708800326610531010340b10700402b05d36304660f0190e100300705400541a5eb20529312b4ac0fa4b20ac20002a2d80c52de0b01232931ff3463b02213b61b73b51b648b0a31fd23d,
0x12b410002d2af4ce1c002c20c3881200fe01b1014cd2b50e93f94a54d02eb2fc13007006007520e0270ad2274832ae0332ba0982b80b92b22dd2b00e806f1481514c817205b1771033002ed1750311712df09911516f08a16d07c16b0833fe1ca4d436b3fc1a13f62383f417e3f219e0926034b10ea4a8142,
0x160420d12316d00012c12a1283ab05702a20106e1ff23e1fd1a41fb1cc2050200512f23aa16e0006322022d328b1292c017e3f50e80920812b11c00951a03881203fa0342b62bf0fe01b10312110525832305631c04b0991040971a267b0c110700460f01438c19702b12d38726b1792983f21e800028b173,
0x12213db21f3da22b3d64a607717946a3f64690006322022d328b1262294af04a1732b42b36056041014cd02b12d00028b1731041022b42b30264cf01012540b12327800012c20212a12812660e1032101962af4ce02c00f0291f938c16c0fe01b38708810700460f01402b12d00028b1731042b4026100102,
0x139432d1231cf38c21f38945909319e10001b3f30332271f31db4751d74740ff5492af0ad02d35b4623ec38a3eb0264cf3870881051d022315c0990bc1032101292c012b09124e03932920932305631e07931c04b31a0860971a267b0c10731496570ed20502012d00504f00a1df01610700460f01402b12d,
0x13672670080700052ab0032662253d82991ed37014e3630464ac0fa2f826546d10f0710670e10032d80c504c00120002a00712c4cc2b62bd0aa2ff1bf2f62ea5eb0ef28e3cd3b02213ad3310510f01ff4bb1fd4ba1fb2b82911bc3f50e84012744d32044ca2ff1dc0251240104652302b135a0940811d9206,
0x10ed12d00504f00a1df01660f0142b92ae2b70c44635a602d19602b0ae22b2e62da0663f303339432d3911df38f1dd38a2d438729200063220212812622921e2202224af04a1732b20952ae02710160612615020e3cf0b107406006f3f74a934c2d52f348547828d1f73641890da01a0df0e30dd2553680d5,
0x10f01b905c0e10030075a01ff4bb1fd4ba5eb0ef2991ed28f4761dc0251db1bd46d10f3b02213ae18a0710672bd0aa3002ed2ff1bf2fd2eb2f62ea4012744d436c4d32044d13001240101231cf3fd0b92271954ca2ff12b09124e0393292093240c732305632104f31a0861d92061d737315323c073149657,
0x123c65723b0733640711300002294af2fc2fe2ae2f74ad2930744d00e214f18e14910c14712714d06514b0763d82023d52713d713506e06007520e1515f729422f36d21e0dc01a0db5420df11f22557936649336b1604ac0fa4aa2640080702924182d80c52d62b30052ab0033e704c00144831137014e051,
0x10091256081263cf0b115020e0744d02253d82924184ac0fa1ff13f2d80c54820a204c00122315c1fd23d04f00a2da0662271952213db21f3da4a60773b02210006322d33aa2294af04a2fc2b62fe2ae2f72901250506070e214910c14712714f0be3ce0713d527114d06514b07606e0603d7135151181153,
0x12261270950006322022d328b3b22291732b46090e214d0b514f37e14b27614737d1492be07406006f3f82452e84ab47f15120b1fc0f04d12a74ca35122315c2d736105060724e03915323c65723b07106707336422719521f3da4a60773ae18a0006322022d33aa2294af04a60e2fc2b62fe2fb2ae2f7290,
0x10342fd2eb2fa3534012744d32043fb1a04d13004ce4a40940810932383f72dd2b360504b03d2da0663870881051d022315c22115b21f2a309909b1032103ab0571292c04ae31612b09124e03932920932305632104f31e07931a08609711820502012d00504f00a1df01610700460f01402b12d4a60773f9,
0x127a48a1792d84c404c00120002a0511cd1ff40a1fd4091fb4b81220101256080080700052ab00326637014e3630460e100300712c5eb0ef2991ed2911bc1dc0251db1bd1d93ce46d10f4652302f62ea3942d638c16c1d71a34ca2ff0fe01b02d1963f30331016060263892af2bf2271952bd0aa2ff1bf2b7,
0x11913fb1a03f919f09408117710324e03932305632104f17909009711867b0bd0000091720921740981d10810990dc09519f09319e32305632104f31a0860971a267b0c13fb08d17933c3f80e93f30330002ae2b52b617338a0ce1b75651b52e11b35640001b843b24220e0744d02253d82922614ac0fa151,
0x10050e10035eb02804f0422db01f00063212a0931752023fa00600960b5f90051f543b24228c3c32942df36359e3fc1a13f417e1b905c28a5f63240c731c04b09914c5eb11629029a0000090933f917160a01a0dd0e40db10a0df0e30e100336a0eb3680d55eb11629322729122517005b16f12a16d19216b,
0x11752023fa00612860c0c829634829312b48e1ff20002a1ff13f1fd1593b71e31fb4ae48b0a34820a212201004c0011270950513143b327b12538504b03d3ab0571292c02d201d2de0302dc0312d412928a0783fe1ca3fc1a13f62383f417e3f219e3630463260c23240c731e07931c04b31a08620502012d,
0x160d07000326600541a29312b28a1ee20002a1ff13f1fd1591fb15848b0a34820a204c00104b3880513141253852d201d2de0302dc0312d41293fe1ca3fc1a13f62383f417e3f219e00960b3ab0573630463260c23240c731e07931c04b31a08620502012d0050e10035eb02804f0422db01f00063212a093,
0x11241230933b51103b206d0002dd12c12a2da1281240512112f23aa3851243142d201d2de0302dc0312d412905006e3fe1ca3fc1a13f62383f417e3f219e00700e20002a3260c23240c731e07931c04b31a0861ff23e1fd1a41fb1cc5eb01c20502012d00563301804f0422db01f00009317512a2023fa129,
0x10490733fa2452e80004cb2fe0091504d02b60754d102a1ff13f1fd1591fb1584820a204c00120120505121112538504b03d5ea00e2d201d2dc0313fc1a13f62383f417e3f219e3ab05700660c12960d3240c731e07931c04b31a08620502012d00563301804f0422db01f00009317512a2023fa243010127,
0x10090b51b905c0e10035eb0280073562970972920892901e528d2d90000753d03da3d73d514d60f0dd22734960f0194a72e55eb0322241a728b1b814c0e21531aa14f1250000753ce14614814a24a15012a2021722af60e1563d409a2fd2eb14a0e214f09614710d1492be24e03914d0b515323c65723b3d6,
0x100f0294d210500c10700402b2ac00060e02c2b02b72b210221201b1012d40ff12038b5a73892ef0001061042b02b21020294d20ce1b74031b530b1b34021b905c0005ea0080df27c4031b60ce0de01a1b53ca1b33c90dd0e40db10a1b905c0e10034423e536a3e40005ea0080032932c1070005184003241,
0x112309300012c29712a3b33b61d202b0511123b65510006322bb2df12b13601012309312710b1250f01290f73b206d3b711205000104b03d3ab1671fd38612d00504f04200063228a2972da2df2e02d304c12a21300f0291fb0272f03920e538d12100002a02c2b52ba1032c201b1011dd0ff1dc38e0c4026,
0x165708e00017463224c2281190251dd1bb1db25f45e0d62ae03317205b17710309911524e03931a08667b0c11792981710e716f08a16d07c16b0830001de0293861d61d81743f328a38b01b1033b910132d0001060fe10439427d1ca09220f3260c23ff0300002d32de2d91753170101290f712710b125094,
0x116b0830001742932b74cb3f34d331802a1ff40a1fd4090fe01b1074bd1011cf60f0195eb0ef0002041dd10410212a1231fa2002026100e214917114718b3ce07114f0bf14d06514b07606e0603d713515323c65723b0733fa0002932b72f70702fe1504af07441c14d2271802231a62211a507540615037b,
0x11fa20241d6102014b91dc0251db25f1d913e1d73cc45e0d60fe01b3870881032781011cf20502063304a1df01610700412d3bc3ac0f512b3303ab16d0001232af60e1fa2021040296113013fa03409208117205b17141517710309520409911524e03932305631a0860971a267b0c117929816f08a16d07c,
0x105631c04b0971182b60992b11c038f1dc38812000009817302d0ff2440810931a10951a03fd0b93fa0342b912e2b60993902d538f1dc02c00f0270ad0fe01b02b05d0296113870883240c73230561074bd1052bb1032781011cf60f1020971a267b0c11792983f21e812b3303ab16d0001231282af098173,
0x13d60490002fe2da22622222422021e0752150810931a109519f3fd0b93f80e93240c732104f0971182b912e2b41973901b538d12100009817302d1032450810951a00932383fa0343f72dd32305631e0790971182b60992b335b38f1dd38a2d400009817302d1012140810951a009317e3fa0343f50e8323,
0x16123260c231c04b0971180991045eb0ee00006f02d14f1050051734d33e04d64a73031143ff0983db18f2bb0af3920e629618428d32c3891c00e10032b041e24e0393260c25eb0ee00006f02d14f1050051730956122654cc2b624e03931c04b2f92373f50e83d133500006f14f1730952b041e1e615020e,
0x10564ae0513fa01f0000931750743d72292db38c59a24c2072e02e017405b16f02716d02f16b02e1770f84d959b4003fd3f809b3f70bc3f50b424e03932920932104f31e07931c04b17909017137f00017230424809941f18428d32c2970e63891c03930af2ba0982b00e83fe1ca3f417e0920810e1003095,
0x132305622b4006572b73fa01f1533c00002b709317507421e2202222242db3d74d43141250f01fd1412de0302dc0312d412905000104d0a348a0d43fe1ca3fc1a13f417e2022433260c23240c731c04b12d00563301800700e04f0423fb1770005ea2b709317512a04a2da3191bf4d33012fe13524e039323,
0x100504f0d815133714f0bf14b0760006322de2d20502d42d62dc2d92db3d63ce1481462b74d51391024203861960002b728a1062ae02d38d01012905312509412309312716f3b20bb3b01c20002d92db12c12a29204b31a08810532a00028a1061023874201f44af1352ff1bf2262914d330122938c24e039,
0x10251d914a1d71653901b51db14b10221202d38d2b922c2b32e22b11ef2af09f20202a20106e1df01610700402b05d1280101230f560f0191ff1f21fd1f112710b1251b748d1c54872b44852343ad1625eb03248f19a3b70b04830fc04c00104b31a29306528b1b814c0e212b02b1fb1831531aa20502012d,
0x13ab2b23ad1623b217904c00104b0fd0002de2d20502d42db04e12c12a29348a4210a020202a48a17920106e3b30531280101ff1f21fd1f112710b1251b71230f548f19a3b70b03ad16204c00104b31a12b02b20502012d00504f26d0006322de0502d42d92db1fa2b62924d61fa02600f4671eb0292b01dc,
0x100504f0d80006322de2d20502d42d92db1fa2b638e06e20002a1280101ff1f212710b1251b71230f512b09120502012d00548f19a3b70b03ad1620006322de0502d41fa1fc20204d27e2c10020700090783630460051840e100328d2d728b16e5eb01c00735812801012710b2971d21250941230933b70b0,
0x12d42d92db1fa2024d706e20002a1280101fd1411250941230931ff2e312716f12b09120502012d00548a0fd3b20bb4882f53b01c20006320502d92db1fa20204b42206e20002a1280101250941230931ff2e312716f3b20bb4882f53b01c204a00104d27e2030a01fd14148a4212924d612b02b20502012d,
0x100300700e2970f728d2d728b16e5eb01c1280101df01610700402b05d2b922c1271242b32e212518a2b11ef1230f52af09f60f36f3b70b048d1c53b50fe4872b43af2b34852343ad1624830fc3ab2b20002de2d22d42d62dc12c12a2b720304d6131f148f19a1fc27e04c00104b42204f26d0006322de050,
0x12bd12900800528c61401b1012200ff2d53931fb3912b002800f0270c438f0731032c210500c10700402b5aa0002b760e2b52ba2b802c1ac01b1011dd0ff1dc00010610410238f0731fa02600f4671eb0292b02932c10020701dc0251d914a1d71653901b50090781db14b10221236304600518402d38d0e1,
0x110525939526c39249938f2ad02c1ac2b922c48d2353b40cf2944954444701b60ce2bb1781b537248f17b1070040dc01a1b333e0db1893b61d20df27c29618412b02b60f0196330181b905c0e10035eb0280513f204f26d2d53f100735643d3e336549212d06b3b203c3ad3bb0002de2dc2b720304b2932b5,
0x11b60ce2ba1fb1b546f39222043f59f10001b28f54d0ff1203af49c3892ef4862e21b905c02800f2b221210500c5eb01c10700460f0140270c402b2ac1031220002de2d612c12a2b720304b3b31290051b22b002c38e61527d1052590ff16c39526c38f2ad38d3ed0002b71062932b52bd02d4d827d0ff123,
0x100402b05d04a00160f36f04d6132024d72b638e1fb1832d33172e02e02df5622dd5602da1772d846b4003fd3ff17f3fd2393fa0dc3f809b2d748c2d558612d00504f00a4cf5fb12b02b4cd4123292093260c23240c732305632104f05127724c2076330a50000991750081d22963e63b717b4463cb48e178,
0x133f02800f1dc0250272f01db14b1d914a1d716538d12110207338e6152b11ef48549b3ac2d71b327928c61400407000926937014e0032411b905c0e100300700e29825c2902225eb01c10500c12801002d4d82bc22d1250941230932b422b12716f29231a4903f53b83633b20bb4882f53b01c21df016107,
0x10001720992bb2df29231b01a0df11f0dd1da0db21d36b1603692680080700050292971d20032413b20bb3b717b29231a04a00112b02b12d0051b905c0e100300700e04f17c04d19a0006325ea29148f2db0502d92de38f2791b20ce1b73cb1b547128c1841b905c0e10034473e60005ea2960050293ea460,
0x114d0893db1633d60db06e06007117d1511814b20ac22805224d1323030a92fe06114b0b714909c1470a607506817605b16f02716d02f16b02e1711933ff17f3fa0dc3f809b3f70bc3f50b41750081531aa0731333260c232305632104f31e07931c04b17909067b08f65708e63300760f0195eb028007054,
0x116d02f16b02e2960290040703ff17f3f809b3f70bc3f50b40032410090c929231b1750081531aa0731333260c232104f31e07931c04b17909067b08f65708e63300760f0191b905c0e100300700e0001720995ea2bb2912df39001a0df11f0dd1da0db21d36b1603692680000e02912930090c90e214f0d1,
0x12b76325ea2912de48b48948f2db61701012710b1252211231e01290f63b717b3b12f604a0012d938f12b02b12d00504f17c04d19a0006325ea2912de48948f2db0506160e214f0d114d0973db16306e06007117d1511814b20ac22805224d1323030a914b0b714909c1470a607506817605b1711e916f027,
0x13260c232104f31e07931c04b31a08617909017527700908567b08f65708e63304a1b905c0e100300700e2d91992961542920533b00f612801000017209912c5ea2910511223b33b712412612a6182612001ce29303c12801012b1e23b30da1250f01231cd12737c05061612d0051fd1411fb1f01ff2e3000,
0x11790901752775eb0ef67b08f65708e63301804f1fd0001720993861dd02905112b2d800561906007110006f0c64a60774ad0a12280522f708424d1322fc07d07506817605b1711e916f02716d02f16b02e2d206c3ab16728b1f53ff17f3f809b3f70bc3f50b43f311500407043b242363046003241073133,
0x10991dd02929105112b2d800961a1004a60770700602d206c06f0c63ab32f4ad0a12af0d622805245f1bb2f708424d1322fc07d07506828b1f517605b16f02716d02f16b02e43b2423630461711e93ff17f3f809b3f70bc3f50b43f31151b905c0e10032960290731333260c232104f31e07931c04b31a086,
0x124d1322fc07d14b0b714909c1470a60750682f90d245e26028c1f617605b28a07836532916f02716d02f16b02e3630460de01a3f809b3f70bc3f50b43f31150e10030dd1da0db21d1531aa07313332104f31e07931c04b31a08617909017527717114c5eb0ef67b08f65708e63301804f1fd369268000172,
0x100300700e12a61807313332305632104f31e07931c04b31a08617909017527712737c1250f01231cd5eb0ef67b08f65708e6330183b63f43b206d04f04200017209912c3861dd2b50292912de1fa1fc1fe2da05161b1253cf1c614e0e207006014d4c306f0c62252a51511814ad0a12280522ae26a2f7084,
0x108f65708e63301804f0420001720992bb2da2923911000700604a607706f0c62d206c4ad0a13ab32f2280522af0d62f708424d1322fc07d07506845f1bb17605b28b26617119316f02716d02f16b02e29324136304600207000561900961a2d91993b03323fa0dc3f809b3f70bc3f50b43f31151b905c0e1,
0x11dd2b52bb0292b929120361c0e214f0d114d0893db1c93d61c707006006f0b21511814af06622805224d1323030a92fe06114b0b714909c1470a607506817605b16f02716d02f16b02e1711933ff17f3fa0dc3f809b3f70bc3f50b41750081531aa0731333260c232305632104f31e07931c04b17909067b,
0x112b02b0032c10090c93ff17f3fd2393fa0dc3f809b3f70bc3f50b40e100300700e05161b04d0a31fd1411fb1f01ff2e32923912db6172df3901750080731333260c23240c732305632104f31e07931c04b1790905eb0ef67b08f65708e12d00504f00a48e17848c22c48a0d44881400001720992b7632386,
0x131c04b17909067b08f65708e20502012d00563301804f17c12709500017209960e1032bb2912de2023b261d06006f0b20711c84af0664b010e2280522dc23524d1323010d32fe0610750683b429317605b1220101711e91251b712903c1270952960293b717b3b31c316f02716d02f16b02e00407004a001,
0x161e0d13db1c914e0dd07006022748406f0c64b31444ad0a122805224d13224b30e3030a92fc07d07506817605b2d919917119316f02716d02f16b02e05006e29303c3b00f63ff17f3fa0dc3f809b3f70bc3f50b420002a1ff23e1fd1a41fb1cc17500812821012b0910731333260c232305632104f31e079,
0x10510da2012e41ff1f21fd1f112d06b0006322de2023b32db48e2dc29761f0700050290032412971e92921933ff17f3fa0dc3260c232305600914c1b905c00700e0000995ea2911713920dd22748314f1b912b09124b30e67b08f63300765723b0735b24b11c83d92723010d30001723fc60e2b9202071177,
0x105632104f31e07931c04b1790901db14b1d914a1d716567b08f65708e6330071df01602b05d0272f03901b538d1213871390001720992b702c60e1032b542321012b3771291cc12737512d0056333ff20557348434200060e1032021fb62000104b3882d218304d0b01fa02a3b61d212b09120502004f236,
0x10a12280524ae0b24ac0c606e06024d1322fe0612fc07d07161e07506812509412309317605b12b0911fb6201713923b261d2df39016f02716d02f16b02e5eb0ef20361c2903402b82b04645a93fd2393fa0dc3f809b3f70bc3f50b420502012d00504f00a1dc02502800f1750082ba2c20731333240c7323,
0x147a1290f63b11993b30da05038f48e17848922b2020dd12d00563301804f17c0001722b760e5ea2b429124a2bb2de22614e2d92db12a6210600735b40711c906f1133da0d13d513b0002b40742fd3022bb14f4d906e12801020002a12710b1ff1f21fd1f13b70b048f38f04c00104b4220510da2da0662d8,
0x135d16f02716d02f16b02e5eb0ef4641bc3ff17f3fa0dc3f809b3f70bc3f50b41dc0252b54231750081531aa0731333260c232305632104f31e07931c04b1790901db14b1d914a1d716567b08f65708e6330071df01602b05d3920e50001720992b702c60e1032914da0101270951250f01231cd1fd3451fb,
0x10da05002b3b21e212a6212da0662d80a14ae0b24ac0c606e0600711c93da09722748414c0e24b314414f4d92df3902ba2f146a29d2960290040700032c10090c91511812921eb2280524661fa24d13224b30e3030a92fe0612fc07d14b0b714909c1470a607506802600f17605b1713920e100300700e029,
0x105b16f02716d02f16b02e5eb0ef17129a00712c3ff17f3fd2393f809b3f70bc3f50b43f311512d0051dc0252914da2b54231750081531aa0731333260c23240c732104f31e07931c04b31a0861790901db14b1d914a1d716567b08f65708e6330071df01602b05d3871390001720992b702c60e1032bb622,
0x11bb00907846b29c0050292d72642d51422d307728b1b82df0ac2970972dd10e2d80a14ab2fb4a92014a71003cf1c64b317d3db1c94b11c84ac3f907006006f1133d51e514c0e215118122805214f4d93630462f708424d1323030a93010d32fc07d2fb17614b0b714909c1470a60750682f90d20e1003176,
0x167b08f65708e6330071df01602b05d3920e53901b50001720992b702c60e10327f4c32254b265723b06f11307349f3d51e50002902f80742fd28d14d4240700032c100700e0005ea29300400801720d12b32f1290823aa06c1231cd0504d51fb1832af0d63d70892da39102800f2932c10272b100207045f,
0x12fc07d14b0b714909c1470a60750682f90d20080170e100300502917605b16f02716d02f16b02e5eb0ef29729d2921eb4661fa46b2f117129a3fd2393f809b3f70bc3f50b41dc02502600f0291fb2bb6222914da2b54231750081531aa0731333240c732104f31e07931c04b1790901db14b1d914a1d7165,
0x13fc09608100009409809200010565614907206000007407006e0022122b32232b118c3d32fa3d12700002b702c60e1022f82fa14f07139306007127206f1133d81b93d513b2b83ef14e0e24683d114d42429422f28c1f636d21e3652d20dc01a1511810db1db0df0e322805236e1f83680d524d1323010d3,
0x124f5890004ce2fb62303924f3530002fa4cf0f103924f2650002f84cd05803924f3510002f74ca2c303924f2ea0002f64cb00d10565640022a29100022222621e2202242280260bd67a27517805b00016a17417216e16c17017601110565623c1520e200014615014a14814c14e00b0bd67a04352123a320,
0x14ca3f20950590c067a04352130209736731b3660004ca09302c0c067a04352130209736731b19e0003f209300903924f59c0004d830502203924f3e00003024d701303924f2ed0003004d501e03924f1bf0004d22ff00603924f4910002fe4d339403924f2eb0004d02fd01203924f2a70002fc4d1624039,
0x10003f60932160c167a04352130331d0b41794670003f50990500c067a04352130309736931d2b60000953f44cc2460c067a04352130309736931d3680004cc0930920c067a04352130309736931d17e0003f40931ad0c167a04352130231b1151792980003f30990440c067a04352130209736731b2ff000,
0x10000954d10230c167a04352123a32019f17933c0000953f903a0c167a04352123a3204a517933c0000933f94d11080c167a04352130431f0bc17946a0003f709905a0c067a04352130409736a31f4a40000953f64ce6250c067a04352130409736a31f3fb0004ce0931070c067a04352130409736a31f238,
0x130609736d3251a10003fc0930690bd67a0435213053220dc0003fa09903b1cb67a0435213053222042515900000954d30150c167a0435213053221a01793c50000953fb0240c167a0435213053223011793c50000934d33fb0470bd67a04352123a32009b0003f80990361cb67a04352123a32030025158d,
0x130709736e3274a70000953fe4d607f0c067a04352130709736e3274a60004d609304c0c067a04352130709736e3271ca0003fe0930630c167a0435213063252391795610003fd09911a0c067a04352130609736d32536c0000953fc4d407e0c067a04352130609736d32536b0004d409306a0c067a043521,
0x11374b16570ed22b2a44a834a00021f14d2800bd67a0435213083283fd00040009911b1cb67a0435213083284a825159d0000954d904d0c167a04352130832827417946d0000954010370c167a0435213083285b517946d0000934014d90df0c167a04352130732717f1795630003ff0990ca0c067a043521,
0x121f1512471056565cf00007414f22707b1056565ce00022514f0645cd6570ed22b2e64ae14300022314f0745cc6570ed22b34e4aa34d00022114f07a4b36570ed22b2a44a834a00021f14f0e01056564b200007422514d0cb5cb6570ed22b2e64ae14300022314d1385ca6570ed22b34e4aa34d00022114d,
0x167a5d70002491756275d667b1cb2513de4ce3520002451754db4b567b1cb2513de4ce3520002451736261056561810000742291511ae10565618000022715118610565630d0002251511851a66570ed22b2e64ae1430002231511d41a56570ed22b34e4aa34d0002211511d33796570ed22b2a44a834a000,
0x10056330185eb02804f23604b0bb00712c12903c1270950002b702c60e1702482242b52db29014c2b01dc2932952dc12a3b262910324e03967b0bd0000981770350bd67a13200024d17709d0bd67a30e00024b1772810bd67a4b60002491774dc0bd67a5d900009817524d6280bd67a5d800024b1752480bd,
0x106f2d92b52db29014c2b028d62c0fe04c00104b1c23b12223b40cf12837a20162a5eb02800712c00010404e1702482242d929014c1dc2952dc05062b00104d1c504b2f548c3d44892a000004e2d92902952dc05020162a0010510f012401004d1c51fd47d1234162031404892a048c3d420037a10500c12d,
0x114c2b02de2932971dc3b262d62912b3323b30da3b119905062b2dd10e4b12fd3d81b92b83f029422f2920eb4683d036d21e36b0e404f00a1da0250dc01a1dd33f0df0e30db18922506410500c6330071df0160e10035eb0284613ea3680d500712c3651f70002b702c60e0291d61d800917024830022914f,
0x10181df01604f17c0002b702c60e0291d61d817024830022914f06f2b52db29014c2b02bb2de2932971dc62e0f01240100500011fd1411234162031404892a004d19a48a12b48e2e420037a10500c12d0056330185eb02804f17c04b0bb00712c12b1e212903c1270950002b702c60e1702482242b52db290,
0x129014c2b04dd02a2031782012e41fd1411fb1f01ff2e348f17b48a0fd4882f504a00104d0b03b61d212b02b20502004f17c0510da12d06b0006322d92db2bb2de2973b342517820261f48f17b2dd10e04a0014b12fd04d0b03d81b93b61d22b83f012b02b4683d00510da1da0253b262d22506412d005633,
0x10c43d222328a07820502012d00504f00a0df0e309502309302c4d20064d00124cd0584cb00d38f0732b221236304610500c63300760f0140e10035eb0282fe2b52fc2712f923702b2ac3680d500712c4ae0514ac0fa3d60bf3d413c3d13350002b702c1061020091702482f630030222914f06f2d92b52db,
0x11e204b0bb12903c45e2603b34251dc62e2df0ac2961f82920eb4b316336f1db36b10a3da0d12d72640da01a2ba1fb4ab4a10dd2d23922202fb1763641f610001b17601128d62c0ff1201734691d91941d72283892ef3f705a17500816d18216f24016b1a846616102800f0980002452a824758a243489027,
0x127e1fd1411fb1f02031ef48523448a17904c0012050206330181df01604b0bb04f26d0002b702c60e0291d61d800930030222914f06f2d92b52db0de0e02b12d43b205062f02a1ff1f21fb1f01fd34320309f20134148f19a48a1794872b44830fc04c00105106c2d30774a73f63ce1253ab0572ae26a12b,
0x11231e01253311290853b11993ac3f205062f12d00563301804f26d12b1e21270950002b702c60e0291d61d800930030222914f06f2d92b52db0de0e02b12d43b24de21e0dc01a36c22f0db1db29531336e1f848d1c529729d2dd10e1dc0254b12fd1db22a3d81b946b1452b81ac2bb0d13db1634b20ac2de,
0x10681732b909803524b28112b02b14b0b714909c1470a620502004f00a63304a10700412d06b1250941230930000092293b30502db60e2d929014c17024817702c2b76312a020002a4883622031ef48523404c0011ff4041fd3761fb37520502004b1c204f26d3b116f0006320502d92902b12d4127630010,
0x10962b413b00002d3dd3d53d714f3952344841ef04c00120202a04b1c220106e1ff23e1fd1a41fb1cc3b12221280101276302d51424a92f93d018c2b04dd2b413b3d411306e00207139314e00b1511ae2f70843030a93010d32fc07d2fb1762f90d23ff0ca3fd11a3f80363f705a3f50503f304410327f075,
0x12d92930514e01d23b70b03b217904c00104b0fd48b0a02020dd12b02b12d00504f17c0006322db17224a14e60e2972de2262b60504df0700052ab0033e744831137014e1b905c0e100329945b5eb0ee0090de00705410401b2934d810700410312210121f0ff16c60f30939526c38f2ad38d3ed2bc33a2b6,
0x13fd11a3fa03b3f80363f705a3f50501731040002291740994b14b329702d42624509910400010302d17324921010201b12d0051051d063300700060e0fe10010612a12620212863202a2012e41ff1f20002041fa1fc20229748e4e101012903c1270951252211231e012b4073b30da3b119900012c2db02d,
0x107d1511ae3ff0ca3fd11a3fa03b3f803614b0b714909c1470a607506800022909960e4b14b329702c1774e200b14d09714f3953dc2fe3db1633d60db3d411306e0020711c81511ae14b0b714909c1470a63040f83030a93010d32fe0612fc07d0750681760111711e916f02716d02f16b02e40011b3ff0ca,
0x160e02c1730f21ac2bb3c82b946c2b608d2b42261720111711e916f02716d02f16b02e1774e202d4263ff0ca3fd11a3fa03b3f80363f705a3f505000022917409960e4b14b32976331ac2bb0d12b91b92b60962b413b14e00b14d0973db1633d92fd3d60db3d411306e00207117d3030a93010d32fe0612fc,
0x13030a92fc07d2f90d20db1db0df11f1511ae07506817601116f02716d02f16b02e36e1f817129a36b1603ff0ca3f80363f705a3f505000801729139029231b0050290e10035eb0280073584b20ac0002291740992962df1722bb6341ac2bb3c82b946c2b608d2b42263ff0ca3fd11a3fa03b3f8036000099,
0x103b3f80363f705a3f505000502936304610500c1df01610700460f0140e10035eb02802b2330073582271be0002291740992964b302c2ba2b74e46310510da0002292d914c2db60e2902b717717024802c0093b34e300b14f0d114d4243db16328c1f606e0023652d207117d0dc01a14b0b714909c1470a6,
0x10612fc07d0750682f90d22494dc0dc01a0db1db45e2601760110df11f36e1f828a0782910c917114c2b41f92b02ef36b16000801738c16c3881202921eb0fe01b1dc0251db22a1012201d91941d722846b1453931fb46616102800f0270c416f02716d02f16b02e38f07310327f1730f23ff0ca3fd11a3fa,
0x16322932b62d22b22de2d62d42db1fa3b263554e12a20d1231cd3ae5af3aa06c00012c2d22b22d61fa1280514e51424a95ee2d44de3b34e33d018c3ce1252da0662d80a114e00b4ae0b24ac0c614d42406e00228c1f607117d15114d3652d22ae26a14b0b714909c1470a62234112213833030a93010d32fe,
0x12f82f62fa2ff2fd30030222914c14f2b663701a0db1db0dd21e36e1f836c22f2974e12953130e100348f17b48d2353b610b3b412412601000010412c2045ea0091700de24814c2242dc2de1fa12212412a1fc20204b1dc1286361411fc27e2030a048a17904c0010514e512d00504b0bb04f0d812903c000,
0x10da3b26351fb1832d72642d51422d30772df0ac2dd10e2da0662bb0d12b32232b118c4ab2fb3d32fa4a92013d12704a71004b317d3db1c94b11c820502012d00504f00a0df11f4ae1c72250640700022910c910500c6330071070040e100306f0db02b03836b1603d709600002c60e5ea293009170248074,
0x13fd11a3fa03b3f80363f705a3f50503f30442910c917500810500c17114c10700402b05d0e100336b16000009902c17260e5ea29300914c63802a20106e1ff23e1286361dd34046435c02600f0294d21032c204a0012b413b04d27e3d43f92030a01fd1414ad0a148a42112b1701250941230932d938e051,
0x11d91941d72283b34e32b04dd4661612da0662d80a12b413b02800f4ae0b24ac0c63d41130270c406e00238f07307139310327f2b663714e00b1511ae2f708414b0b714909c1470a62280523030a93010d32fe0612fc07d2fb17624d09d2f90d22494dc07506817601116f02716d02f16b02e0df11f3ff0ca,
0x12280001de29746746a2820101252211231e000012c12612a1283b03960020711c606f1132f70842fc07d1760110750b53ce1b816f02716d02f16b02e3d51e528a07814c6383f80363f705a3f50503f30442910c917500836304617114c0e100300009902c17260e5ea2930092c41424a92f92d44de3d018c,
0x10612fc07d24d09d07506802800f1760110270c43da0971711e938f07329602900401710327f16f02716d02f16b02e20502012d00504f00a0092c41730f23ff0ca3fa03b3f80363f705a3f505017500810500c6330071df01610700402b05d00009902c29360e5ea14d2b76390251dd29d1db22a1d91941d7,
0x11df01610700402b05d0e10033d606500009902c29360e5ea14d21702a1fb1f02031782012e41ff1f21fd1f148a17948f38f04c0010511993b039612b1e212903c12709504b0bb3b34252df0ac2da0662d80a12901e54b31634ae0b24ac0c63d41132ba14506e00246a2820711c94661612280523030a92fe,
0x12271952d80a14b42034b31634ae0b24ac0c606e0020711c92280523040f83030a92fe0612fc07d24d09d07506824b2811760113da0971711e92982ab29602900401716f02716d02f16b02e12d00514f0962b76390092c41730f240011b3ff0ca3fa03b3f80363f705a3f505017500837014e10500c633007,
0x11b905c0e10035eb02800000600829803e01117122716f12a16d19216b1913fb0243f903a00029317417617209524a0251dd1ed1db1bd1d929e1d73d246d10f46a2b102600f0290d739427d0ff20c2bd5522ba5502b533212a39612903c1270953b11993b91473b63f43b30da0504df2e015d2df0ac2da066,
0x14c910500c10700402b35e00060e2b92bb2992bc02c0fe4280700051f500326643b2423630461b905c0e10035eb02800000600828b02100206f0db0712012fe0612f90d20004a93f43fb0743d617742700105114704d0b03b80d03b60f700004e2de2e129704a2991293970700053e80033e737014e448311,
0x14d604c3fe0634d406a3fc0694ca02c3f20094d30473cf13a3dc19009200012d00504f00a10700428b02129803e09502463300760f0195eb0282b608d00000609814d1730742293fb2d51280084e600f0272320290d73942d63931230fe42802b35e00060e2af2b92bb2992bc02c3980d702800f39427d027,
0x105106d04d0a33b327b48a0d404b03d2021d03ab05712b1362de1442dc0ea4b22734b019b3db2243d93382970e629525a10401b1012140ff2441032493930af39112e02c3982bd0aa4010df2d20ba4d80222db0514a61013040b34af06707000206f0713020132ba09830001e2b80b92f600d2ae0332ff006,
0x100063228b1732bc2b62b02b42bb2292da2d82d52d32dd12863b0941242113b231605020a12b09112d0054af06600063228b1732b42292da2d82d32dd12820263a0020750b507102d06f2373d60653d13bf0000092fe2f929328c14d28301b1032451012140ff2440991041050de00000910617302d1af001,
0x10002d434c28a07804f00a09903b0930092280262b538a36304615114d21f08763300760f0140e10032f820102b0ae22734b2255772235762215753fd0b93fb08d3f30330000095ea1732bc2b62ae2b02b82bb29328c0740714a963c0f01242111fd34512b1e13b01980505f148922b48529f20263a12d005,
0x10095ea1732bc2b62ae2b02b82bb29328c07407163d00104d2f304b3f148529f0510853ad3bb2022c012863b2dc0ea2d20ba4b019b4a61013d918e3cf0be14e00b2db05114b0762d90fa14910c14712714d2834af0673d702d4ad1303d507230001e2ff0062fd0122f600d4d407e4d30154d10234ca059094,
0x107163d09903b0930093fb08d3f50e83f30330000095ea1732bc2b62ae2b02b82bb29328c07463e18622614d15000b2231432213d714712714f33514b3341492d84af0674ad1303d50723d049e14d2832ff0062fd0122f80584d30154d10234cc2460940004a963c09903b0930093fb08d3f50e83f3033000,
0x10000095ea1732ae2bb31c0a020242248a0fd0006322b60502db2d91fa04b4e72f849122d04c00120216604b3633b925c00029804e2bc1510502e112963f14d15000b2271f322315c22115b14b17214917114718b14d2834a612f3ce0712ff0062f80582f600d4d30154cc2464ca05914f41e06e002094000,
0x146d10f46a2b102600f0290d739427d0ff20c3050222bd0aa2ff0062b70342fd0122b50e92f600d4d904d4010374d30153fb0244d10233f903a4ca05909400028a07829926920502012d00504f00a10500c02d1af0990ca09300936304637014e6330071df01610700460f0140e100302b0ae3fe3c83f3033,
0x112b02b3d10a430001e12963f0510b62d31262e033b2da1e62d825d2f80584d407e3cf0b11504d13dc19d3d60493d409a4cc2463fd0b907463e3f50e82b92ae2b135a3911df38945928d1f710001b3641891031220da01a38f3ee0df4580dd2d34661ec36f2aa2920c829629c1dc0251db1bd1d929e1d73d2,
0x164042802d0af0ff12300060e2bc2992bb2b93933993721b40ce0dc01a1b74701b35690db2560df27c1b905c0e100344549536d5a40005ea00800529408b0a020202a48a2bd1fd23d3b30941240101ff3471271241230f520134148d1c53b50fe3ad1624830fc04c00104b4e71fb1832dd1572d51e43d9055,
0x129825c2920532902225eb01c12801012716f3b82f83b03622e033b2d825d3dc19d49122d3d409a3050222bd0aa2fd0124d904d4010374d102309400048922b09903b0930092b538a04f00a63304a10700460f01402b0ae3fb08d3f303312d06b12b1701250941230930001732b607515104d04a2033b32ae,
0x109f2ae64009903b04f00a63304a10700460f01402b0383fb08d12d06b12b1701250941230930001732b607515104d04a2033b36413891050e61030e50272323933992b80b92ba0983fc07e3fe07f4d501e4d70133010553030623d81573da1752dc0fe2de3973b40cf29602929408b0040170090c90e1003,
0x10553030623d81573da1752dc0fe2de3973b40cf29602929408b0040170090c90e100329825c2920532902225eb01c12801012716f3b82f83b03622e033b2d825d3dc19d49122d3d409a48922b3050222bd0aa2fd0122b50e94d904d4010374d10233f903a09400009302c4cb00d2f70b13ce1262d20fc482,
0x107515112a04d1281222da2c51262d20fc3cf0b148209f2f600d2ae0334ca02c3f20090920000950154d20062fe2152db2bd3b36412271862251852231d42211d321f24709903b48b0a03fb08d0001732b607515104d04a2036420e610413439339902c3982b80b92ba0983fc07e3fe07f4d501e4d7013301,
0x12d22dc64327e1fb1832d51e42d31262df1752dd1573d10a43cf0b13db0623d905530201330001e2f80582f600d4d604c4d406a4cc0924ca02c0510b600063207515104d2021fc2db09331d1753db0622de0b03020133b61b74d604c1240100920001270950950154d20062fe0493b30d93d71e600012c098,
0x100460f0142de0b00513612d62b302b0383fb08d3b61b712b2943b51b612d45e3ae18a0001732b607515104d2022b912564401700508b0090783630460e10035eb20528b34129241820002a1240101ff3471271242953131fb18320502012d00548d1c53b50fe4830fc0006322b612a04d2021281fc1222db,
0x103b12327a1fd20b12916612b0910510b663300710700460f01402b0383fb08d0001732b607515104d2022b964501b1011df0ff20c3902ae2ba0980263893fe07f2bd0aa2b50e94d70134010373f903a3030620940003da17509331d2da2c509903b02d13412327a12916610531010340b1fd23d63304a107,
0x112b09122840663300760f01402b0383fb08d0001732b607515104d20264631c00803e2af3122994ca0ff20c2ba0983fe07f4d701330306200700e3da1755eb2052bd0aa2b50e92de0b020002a4010373f903a3b610b1ff4041fb37509400009331d2da2c512601020502012d00502d1341051d0125644099,
0x12271862251852231d42211d321f24709903b3fb08d0001732b607515104d6476093b309428a1ee20002a1240104820a21ff3471fb47c1271242d264348d1c53b50fe2dd1573d905530001e2b50e94d407e3f903a3fd0b909400009331d2da2c53ab05720502012d0052b964509903b12327a1fd20b129166,
0x138b02800f1d71a31df01602b05d0270ad38725700060e3f32af17428a02c0ff64820c0fe31210500c02b12d00060e2b62af2bb02c2b44e81de10413438e0990001062b62b929202d24b1262d20fc3cf0b148209f2f600d2ae0334ca02c3f20090920000950154d20062fe2152db0fd48b0a004a642202646,
0x10154d20062fe2152271862251852231d42211d321f24709903b12b02b0510b612d00563301810700460f01404f0422db0fd02b03848b0a03fb08d00007515104b2031732b64e93731d638b1d920638708810001b10312210500c1df01610700438f23100060e2b63f317428a02c0fe02964913e45e0d61d8,
0x149c3ad49b17501d3ab35f2df1752dd1572d73362d51e42d31263db06248e1783d905548c22c3d30ec4862e23d10a44841ef3cf0b148209f3020132ba09830001e2b80b92fa0f12b22dd2f80582b00e82f600d2ae0334d604c3fe0634d406a3fc0694ce1073f62164cc0923f41ad4ca02c3f2009092000095,
0x12b64e92271862251852231d42211d321f24709904412b02b0510b612d0056333ff20557148209f3f21e800007515104b2031732af64a1391020883860ad02600f0296490ff64810500c02d24b2930170090783630460050290e10032970f728b16e5eb01c12801012712412518a1230f53b717b3b52353af,
0x13620780080170050290e100329205328b16e5eb01c1280102971d21271243b717b3b52351250941230933ab35f2df1752dd1573b20bb2d31263db06248e1783d905548c22c2da2153cf0b13020132ba09830001e2b80b92ff0062f600d4d604c3fe0634d406a3fc0694d30474ca02c0920000950243fa034,
0x11d42211d321f2470930094ca2c312b02b0510b663316417708400007515104b1722f73f264c3925eb11629029a3f80361705ef16f24016d1822473502452e80004cb1760994292bc0980004ca2c30930090950242f626f3cf2952d31463f30334830f93fa0342af64a2b64e900007515104b20317364b046,
0x13c32912253f62163f41ad3f960a0921d10080210e100300700e28a0e75eb11617001117703517501d16f08a16d07c16b0830990443f264c2f626f3cf29500007515104b1722d264d24a29231a17501f2d825d2da2153d409a2ff0062fd0124d30153fb0244d102309400012d005099429227186225185223,
0x13f505017500817706817114c09800009504d4d802230419d3dd33b2e13633b925c29926937014e0080210e100300700e09302c5eb01c4cb00d28a1671280572f70b13ce1263aa03d12d0052d264d12b02b0510b663316400007515104b1724ea01a0dd2550db1890df0e33672673651f73680d528e46828c,
0x109412309312b09120502012d00548a0fd3b20bb00063205004b2021281fc2dc2de2db4eb4e72d825d1fb1f03d409a48a0fd2da2152ff0062b70342fd0121724ea2271862251852231d42211d321f2474d30153fb0244d10230510b663316400007515104b09564e01116f02716d02f16b02e3f80363f705a,
0x12952d338820364b60f10212d00509564e1724ea2271862251852231d42211d321f24712b02b0510b663316400007515104b1b001a0db1db0dd21e0df0e336e1f836c22f3680d52910c90080170050292974e12953130e100348f17b48d2355eb2052922613b610b3b412420002a1ff4041260101fb1f0125,
0x121012716f3b01c22d825d3d409a2fd0124d11083f80e92b44e802d1342b70343fb0474d20062fe2152db4eb2df1752dd1573db0623d90553020132ba09830001e2b80b917501d2ae0334d604c3fe0634d406a3fc0693f20090920000992bc4ca2c31051d01df01610700402b05d2f626f1fd20b1291663cf,
0x120b12916612b0910510b660f10212d00563301804f0420000751512022da1734ec49746929b3911df2950fb10001b36c16b0ff1230de01a3924980dd0e40db10a46b29c36a0eb2970c80080210e10030070545eb0ef2931ec28a38b1dc0251d913e1d73cc1db22945e0d64671c102800f0270ad387088103,
0x12da4ed01117138416f0274d16243f803617520716d18216b1a82fd2fc1770683d42da0982c52d841424d4902452a82432ec12327a04c0011734ec04b1b04d20061fd20b12916612b0910510b612d0056330182fe04904f0423d71e60000751512022da60e64f0f202d1040982c512327a04c00104b1b01fd,
0x11230f53054a33ad4c53dc4634830fc2e02f72d33164901ab28a15f2983590060282493701711162bc35e3b30d95ea01902a01424d4902452a82432ec4af06604c00160e64f1734ec04b1b00950154d20063ab05712916612b0910510b622840620502012d0056330182fe04904f0423d71e6000075151202,
0x141f3054a33dc4632e02f74901ab29835929012c04c00120502004f00a0060282bc35e2b412d2da4ed04b1b00510b61731022493706331645ea01902a01400007515120260f4ee01f3fb0240940001743870002db2b52910980926514c828c3563f41ad17111600602800015104d5eb1220936502c509941f,
0x10111734ef17501f16f12a16d19216b1914010373fb0243f903a09400009331d1fd20b04c00104f00a60f4ee2da4ed04b1b01770350510b663316400007515120209865200104f00a04b1b004d6470510b663300760f01402b0382b70340000751513fa1734ef2bd3b309348b1411226501fc31d092651099,
0x101117146428a1ee20002a1ff13f1fb1584820a22d22953ce26f16f02716d02f16b02e2f72c33f80363f705a3f50503f30441750084cb4291770681fd20b3ab05704c00120502012d00504f00a09865260f4ee04b1b012916612b0910510b663316400007515120242a05400603e2991ea29324a0091d1170,
0x116f12a16d19216b1911770354010373fb0243f903a0940000001720982db09205e1262d20fc3cf0b148209f2f600d2ae0334ca02c3f20090920000992b924b48f4d33942ff4a23d63372da0a348a0d40950242b608d04c00104f00a20242a3fa4ef04b1b00510b66331640000751511734f00f202d104172,
0x10fc2df1752dd1572d73362d51e42d31263db0623d90553d30ec3d10a43cf0b130201330001e2fa0f12f80582f600d4d604c4d406a4ce1074cc0924ca02c04c00112d00504f00a09205e1734f020242a04b1b012b02b0510b66331640000751510982db65303e2991ea0070540091d117001129324a17501f,
0x10f12f80582f600d4d604c4d406a4ce1074cc0924ca02c0920000950151270954d20063b30d92fe21504c00112d00504f00a2db65320242a04b1b02271862251852231d42211d321f24712b02b0510b663316400007515109814f0cf12801029431512712412518a1230f52af09f3b50fe3af2b33ad162483,
0x129555f29219300914c17001116f02716d02f16b02e3fd11a3fa03b3f80363f705a3f505017500817706809814f1734f00000751511680cf12801029431512518a1230f52af09f3b50fe3af2b33ad1624830fc2df1752dd1572d73362d51e42d31263db0623d90553d30ec3d10a43cf0b130201330001e2fa,
0x109830001e2fa0f12ae03315114f4d604c3fe0634d406a4ce1070990443f200960f01402b12d0000751732b402c3ce09365410260e0f202d10417201116f02716d02f16b02e17108c3f80363f705a3f505017500817706800007509905f58b2913924d038424837f5eb11600009917108c01700508b5eb116,
0x12be2fd0124d904d4010374d30153fb0244d10230940000936543cf0b115114f2f600d10500c0992bc60f01402b12d2452e80000751732b402c4cb6550170050290090b52970972920895eb0323d604914c00b2ff00614b1281473c11491554d30473db0623d90553d30ec3fa0342b64e814f1253020132ba,
0x109302c4cb65509903610500c10700460f01402b12d3f92260000751732b402c6564ca2ba0982b80b93fe07f3fc07e4d70134d501e3030623010553da0973d818d29602929408b0040172982dc2920895eb03214c00b14710d14f13b14b1563dc19d3d60490094d13d409a3050222bd0aa2ff0062b7034149,
0x10973920e614c00b29602914913d14710d14b1560040175eb0ee2921de3d60493d409a0091af38e0992ff0062b70342fd01210401b10700415114f4d30153fb0244d10231032451012140ff24409910414f11760f10200007517302d09565712038932b0fe3121022bf2b70342ae0333fb0243f2059094000,
0x117328d32c3930af3d90553d30ec3d10a43891c00e10032ba09830001e2b80b92fa0f12f80582b00e85eb0ee3fe0634d406a3fc0694ce1074cc0923f41ad0091af10401b09200010700409565715114f1032451012140ff24409910414f11760f10200007517302d65807f4d70133ff0983030622bb0af3da,
0x100c1df01610700402b03800060e02c2af28a2b60fe1022180251db25f1d913e1d71a31dd1bb45e0d602800f0fe01b38708810500c1df01610700402723202b0381030e510122000060e02c2af2bb28a2b639231e0474d20063fa0342fe0492b624b3d708929301714c00b0051842970e614b128149155147,
0x13db0623d409a3d10a43cf0b13020132ba0982fd0122f80581492be2f600d2ae0334d604c3fe0634d11084cc0924ca02c3f200909200009503a3f80e92b465602b05d02d65809905f15116824562660f1020000751730a70251dd1bb1db22945e0d64671c11d73731d920602800f0270ad10001b387088105,
0x100f1730a717703515118509903b0090b52241a71db14b1d914a1d71655eb0326330071df01660f01402b03802923116f12a38e12238713900007502c2b63fa14d10342b00f0292310270ad38e1223871391022180ff12339231e2b70343fb0474d20062fe04928b1b83d760f14c00b14b15614717314f125,
0x10011fd1f104d0a204b03d4830f912938148f0ab3ab1672022432bb2b112b20846b29c2290772970972dc0312db01f2d201d3db0621740113020131710e716d07c16b0834d604c3fc0693f20090920000950154d20062fe0493d70894a72e52931ec2af0ad4673ee28b02100700e12d00504f00a1dc025026,
0x112d00517703515118514f0640990440090b52241a75eb03263300760f01402b0ae17303316f08a16d07c16b0830000752b63fa14d2ae3f32df39a00105106d04d0a23b327b2dc0312d41294830f93fc0693f41ad20224304f04204b03d2db01f0006323fa0062ae1752d312a3aa2df09331f2111250f0050,
0x13d60493db0622ff0063020134d30154d607f09400009905f0930630090b55eb03200007514d3fe1d50a24830f904c2132020dd2960292271950040174ae22e2920893d60492e10412ff0064010374d301509400009331f3ab16712b2082290772db01f24b2482d201d1740114a72e51710e728b02100700e,
0x126f3cf13a16b3c62af2182db05e09400029803e28b02100700e20502012d00504f00a3fe1d510342b1730a717703515118514f06409903b0090b52241a75eb03263300760f01402b03816f12a00007502c2b63fa0fe14d0926591e01224143b10c500012c2da2d812a12804d1d6017005029292089297097,
0x11c43b41fe2dc0312ba0ab1231e33fc07e48e1113b617a4d501e04a00104d1d630105505106c1293813d818d3ab1672020dd29408b22719512b2082d31ba0040174ae22e22915d3f339a2920892e10412de0302d90453d604917401124b4871711ea2ff00616d1924ca2c34010374d30153f903a4b44862f6,
0x127b63301804f04212b1700002b62da2df2d52dd00604a3b365a01117503016d07c1710e72df39a3f200916b3c62af21828b02100700e0926593fe1d510342b1730a717703509903b0090b55eb03260f01402b03816f12a00007502c2b63fa0fe14d42c2004901ab3b83332bc4281260102b815a1251b648c,
0x131f04b1112de0302dc0312d41292d201d00802128a2843fe0633fc0693f41ad3f200912d0050e100300700e04f0422db01f0006323fa0932ae17512a48e5ea39b02b63301805106d04f0423b31700002b62da12b0e131f2de0302d201d3fe0633f20093ab16712d0050006323fa0932ae17500628a12a284,
0x107c16b0831d74f114d42c1730a715114f1770354d604c3fe0634d406a4ce1070990444ca02c3f200910500c6330071df01660f01402b03816f12a0ff12300007502c2b63fa39309365b01b10316510137310700400060e1040fe1d74f10c82961543b61ff29303c12820d12316d04c0010512f23b327b3aa,
0x10154d102309400009365b14d42c15114f09903b0ff12300007502c2b63fa3934f20ab48e39b20224312b0e12db01f1740111713c75eb0ef29729d1dc0251db22a1d93d346b2f102600f0291fb2bb0d12af12514e00b14b1281473c11491553cf0b13db0623d90553d30ec30201330001e2fa0f12f600d16d,
0x109a3050222ff0062fd0124d904d4010374d30154d10233f903a3942d612b0e12db05e09400017703520502012d00504f00a0fe01b1730a709905f15116810500c63300710700460f01402b0381030e510122000007502c2b63920924f300b14f09614913d14710d14b1563d60493d409a2ff0062fd0124d3,
0x103148e1113b617a3fc07e04a0014d501e05106c2d321304d1d61293812020dd3010553ab1672e10412d904524b2482290662271953d818d2960292de03028b02117424a4ae22e29408b00401700700e3fe1d50090b52241a72982dc2920895eb03214c00b14f09614913d14710d14b1563dc19d3d60493d4,
0x103017401116d07c1710e73f200916b3c628b02100700e3870881d71a30924f33934f20fe42c3fe1d510342b1730a717703509903b10500c0090b55eb0321df01610700460f01402b03816f12a00007502c2b63fa14d65c2004901ab3b83332bc0d712601002800f1251b60272323b41fe2ba0ab1231e32dc,
0x103b16f12a00007502c2b63fa65d0f012421105000104d0a23ab05712901c1fd1f104b1465ea39b48f0ab4830f92022432dc0312d201d12b0e13fc0693f200912d00563301804f0422db01f0002b63fa0932ba2ae1753200251dd1bb1d93d31db22945e0d646b1454671c102800f0270ad2bb31e2ae39a2de,
0x10210e100300705428a0e75eb1162963c72932271700111753202bb0d12af12514e00b14b1281491551471733db0623d90553d30ec3d10a43cf0b130201330001e2fa0f12f80582f600d16d07c16b0834d604c3fe0634d406a4ce1074cc0924ca02c3f200914d65c0924f33934f21730a715114f177035099,
0x105f0950240090b55eb0320000753fb14d2c60170050290090b52970972920895eb03214c00b14b12814f0961491551471733db0623d90553d60493d30ec3d10a430201330001e2ff0062fa0f12f80584d604c4d406a4d30474ce1074cc0920920000950243fa65d09905f15116800007502c2b60750c8008,
0x110d3db0623d90553d30ec3d10a43d604930201330001e2fa0f12f80582ff0064d604c4d406a4ce1074cc0924d304709200014d2c62b607509905f15116809502400007502c3fb32118400401729709728d2d92920893db0623d10a43d60493020132f80582ff0064d604c4cc0924d30470920000e1003099,
0x100007502c14f2952b00934f401a0db1db0dd21e0df11f36e1f836c22f36b1600080170050292921eb2972822953d14661fa46b2f14693ef02600f0e10030292b05eb0ef3920e53901b51dc0251db14b1d914a1d71651022121df01602b05d2bb0d12b91b92b32232b118c60f30914e00b14b12814913d147,
0x11032c22b413b3d409a2fd0124d10230940000934f42b607509905f10500c1df01610700460f01402b2ac00007502c14f2ba28d2952b065e3ef4683d102600f1dc0250292b01db14b1d914a1d71653901b51022122b91b92b32233d90553d30ec30001e2fa0f12b60754d406a4ce1071df01660f01402b2ac,
0x10df11f2b60751730a709905f36304610500c6330071df01610700460f01402b23336b16000007502c14f0e02ba0090da2936602111290851250f000012c0092da2dd12a1fc05165f02b0512f23aa3300006322af2d312b1500251dd33f1db22a1d91941d72284613ea46b14546616102800f0270c438f073,
0x11dc0251db22a1d91941d72282dc03146b1454661613fc07e02800f4d501e0270c430105538f0733d81b91032c22b81ac2b413b3d409a2fd0122e10412d90454010374d10233f903a2db05e1741d10940000930924cd0582f90a43d018c2b065e29422f28c1f636d21e3652d20dc01a28a07812d00504f00a,
0x122846b1451dd1eb46616102800f1df01602b2330270c400002c2b760e2ba29238e66100104b1fe04d0c53b525b3b00f612820a04f1fd0006322912942da12a0502dd2d32d84f51c348a0d404a1063b203c2022c020106e12820a05165f1fd38612b1502d201d3f20594cb00d2f70b13ce1252ae26a45e260,
0x138e0c40002b71061de1042ba29702742d1db36e1f80da66000801729224c2b607500502960f0140e100302b23300007502c14f5ea2ba2966621fa02600f4671eb0291fb1dc0253920e51db14b1d914a1d716510207338e66110500c1df01610700402b23300002c2b760e2ba29224c22a1da0251d91941d7,
0x16330183b206d04f0423ad2f400012c0062da2df2d52dd12a05166302a20106e1ff23e1fd1a41fb1cc20502000063205020212903f16138f0734672821030e546b1453931fb02800f02742d2966622b607510500c1df01610700460f01402b23300007502c14f5ea2ba39c2f13920e546a2821020734661fa,
0x109306909900812b02b60f01920502012d00563301804f2363fd0310000501752dc5ea14f00829928a1284f600f02949a0273e945f1bb46c1ed02d1341dc37a10700460f01402b0380002485ea22429928a1701282bc20014c2b62af2b91046640101273331254601233be00012c12a1283b80f33f104a27b,
0x13d702d07000206f1484a70ba4b10ea22802622707b07519d14d1903dd33a2f600d2013d52bd1ab4ca0594912003f301d04a0012d320a04d1d63050222e10411711ea30001e2ff0062db01f2d90454d904d4010374d407e4d30153fb0243f903a0940001070043b80f324962722506422307422107a21f0e0,
0x10154d10233b80d009400010700402b05d3ab16720203f1284f628b02129803e22506422307422107a21f0e009306909900812b02b60f01920502012d0056330185eb02804f2363fd0310000501752dc00614f0084f708b00401729525a29224b39112e02c00c1046642ae0be2b818e2b70bf3ce1013d819b,
0x131210500c02d24b29301700508b2950cf3b523548c22c2ae0be2b818e2b70bf2b513c3ce1013d819b3d702d3d507207000206f1484a70ba4b10ea22802622707b07519d2f600d3dd33a4ca0592bd1ab3f301d4912002d303d04a00104d0ff3050222e104130001e2ff0062fd0124d904d4010374d407e4d3,
0x10080933152df17a2d82f60001752ae4893b13b629404b6651d810208810700402b0383860ad00060e10402c0272b62af11c27d0ff2d60001061043940cc00f0292310270ad38e12238713900002a02c2b62af1031d80ad38725702641b0fe31202b12d00060e10402c2b62af2b41d732b3881201022bf0fe,
0x13172df1ff2d80c52d22b204c00104b6652950fb48f0ab36c16b3aa16e2bb2b10de01a28a07846b29c3b71540dd1da0db21d3630462970c83b00f63692682930c94881400e100304f00a29034020203f0510855eb0ef63300760f01446435c02b0ae0001291750090271dd2ae2b56660453f903a094000099,
0x100a20203f0990080510855eb0ef63300760f01402b0ae00012917514f0090271dd0742ae04a66800207119b06f20230001e4d407e0940000930694b10ea3fd0312dd26e2280263d918e48d15a22707b22506422307422107a09900821f0872b92af46929b3b525b00012917514f2030271dd07404d294667,
0x107422107a21f0e009900805108563300760f01402b03800012917514f00910402c0271dd2b642e2992d73f33f621648734409205e2b33ec1730332da1064633cd3af3bd3f21ba2920eb28f2672d22b236b0e43662553aa16e0dc01a28a0780df16b0db25636304636d0fb29466704c0010e100320106e04f,
0x102063304a12d06b3b203c0001292b72ae29317504b6690000950240930093fa01f3f301d0990082da1c32d314648a0d44830f90002b72ae3b317504b2034f800207110106f0712f600d4ca0590940000930094a70ba2280263f301d2d31463cf0be4830f922707b04a6682af11c20203f075075225064223,
0x124809900815116612b0915eb01c63304a60f01402b12d12d06b3b203c0001292b72b429317504a20266a0ea4b014822802622707b22506422307422107a06e00221f08707102d07509a3d60bf3d513b0002b72b42fc2fe2dc30114f4f91c32db0da48a12b20002a05003f2034f81ff23e1fd1a41fb1cc205,
0x12920530001292ae3b317548805142f1350751a73d606514c00b14b1a914940c1473802290662252a54ae1f44ad57b2260dd14f4f930001e4d407e3fd0312902222dd1103b01983b40cf2ff0062fd0122d904529408b4d30154d10233f903a1730340040173fb1770090850940000933192db0da05003f24b,
0x101d3f62163f41ad3f20090920000950243fa01f04c0012da10620106e05142f48922b48734448529f4830f90e100300700e20266a04b6690990085eb01c04f00a63304a12d06b3b203c0001292b72ae2b02b22b429317566b01a0dd1da0db21d36935729147b0e10030040170df27c0090852001ce5eb01c,
0x11511ae4ae0512ff0060753213fa22722811924d2a91700112f600d4d331817303316f08a16d07c16b0831770350990444ca02c3f200900063202c2b72ae2931742db09366c01a0df0e30dd2550db23f3680d52910c93672671b327900802128e3bd28c3bb28a0823ae3f33ac2f33aa0a22d62992d41292d2,
0x10ff1dc5eb01c4661fa38e0c400012902c2b702715103417224a3fb0240002b729317417609539d0d448b1c320203f04a10620106e63301804f0423b203c0001292b72932da0501b10243fa03417205e09400009366c00063202c2b72ae2931740982db66d0f217227f00060e02c2b710309943006707041c,
0x100060e02c1d81dc1033220111730331710e716f08a16d07c16b08328b0213f20090090850920000501b109539d2db66d17566b2921eb2b52f02b33eb2b135a2af0ad1770351dc02538d12138b45a38932b3871390994301db14b63300710201b10500c60f01900700e1df5701d91941d72281073b81011dd,
0x11f44b515d4b10ea4af0662281870001292b72da2e03042952dc30121e14a14c15014e66e00b14940c14738063300760f0195eb01c00012914a14c15014e2281874802200262290ea4b01482271f422522e22314306e0024af13521f08707102d0002b72932fe2dc3010743d74fa0251db14b1d71651df016,
0x10062f600d4d30474ca02c22938c21f0873fa01f0002b72931750932db0743d766f14d2271862231d42211d315066e14f0bf14d06514b0763d74fa2dd1103b40cf29408b0040170090850501b121f0875eb01c0001292b72932da2fe2e03043010744fb00b1472961492db3dd0b33d819b0705f82212a6227,
0x146a28229602946616100401717601116f02716d02f16b02e38f0731df01610700410343007505f17108c14d2170092c41730f23ff0ca3fa03b3f80363f705a3f505010500c60f01963304a12d06b0005ea02c2b70292933b317409967015b2200262231434a612f2271f422522e06e0024af13507102d2ff,
0x13b203c0001292b72bd29317417609300567141c0710674ae0511511ae2ff00622811924d2a90006322b72931744d22f70742db4fc4252df0ac2da0662d80a14b31634ae0b24ac0c606e0020713933da0d114e00b1511ae2ba14514b0b714909c1470a62280523030a92fe0612fc07d2fb17624d09d2f90d2,
0x160f0190271515eb01c63304a12d06b3b203c00012902c2b72931744fd1472e04fb0501b13050222db4fc4d90df0750a74000aa1720113b80d01710e72982ab28b1f52ff00643b24237014e36304630001e2f600d4d331816f08a16d07c16b0831b905c0e10034d406a4ca02c3f20095eb01c63304a12d06b,
0x10501b12db01f00700e1744fd3fb32109905f1511685eb01c63304a12d06b3b203c00012902c2b72930756722271700113fb3211730a70744fc2da1b10510850080172f600d4d331816f08a16d07c16b0830056714ca02c3f200909200009539d1770350996702bc0d702800f3940cc10700402b05d10500c,
0x101804f0423b203c0001292b72931750742da43139c2bb0d114e00b14913d14710d14b1563db0623d60493d409a3020132ff0062fd01214d1d54d607f4d30154d10233ff0300940002df2130933192d206c2e114729602904b1c33ab0823b80d000401748a12b12b30c04d0d928b02129803e0090852001ce,
0x115133714b07614f0bf14d0654d30473d766f3fa01f2f600d2da4314ca02c0001292b729317507409343201e3014fb4d407e3050222ff0063fd0314d904d4d30152dd1100940002e11473b40cf0933193b80d004b1c329408b12b30c29803e48a12b0040170090852001ce00700e0501b10990085eb01c633,
0x100009900809338c2281a96330a53fa01f3d60760001291750742db15014b39f00b1471e71492d83da1143d023706e0020710674ae0512281870001290742db2f93032fe15014e14c14a39e0240940003fa01f0990080934322da4310756721744fd00002c1292b729328541c0710674ae0512281872ff006,
0x122107a09502409900821f0873fa01f3d60bf0002b71750742db14f6730262271f42290514af06707000206f4fe2250cb22313822113721f0870005ea2b72920742db0932fe14d4ff0210090c829622428a13a3da1143ce0713020132f600d4d604c4ca02c0e10030070540005ea29209314d06f4fe024094,
0x109200015104014f6730950240990085eb0280070543fa01f0001292b72921750742db4330262291ae2271862251852231d42211d321f08700007415104039e3020132ff0062f80584d604c4d30474cc09209200014b39f0950240990083fa01f0001291750742db14c14e15024d0000934d4225064223074,
0x15eb01c63301804f04200012902c2b71752da67400206f1140710723db2243d41740000742fc29629130314d5000c800802129615428a1673b617a3aa03d2de0302d201d3fe0633f200912d0056330180e10035eb02804f0422db0bb0070543b305300012929212a17504b09324e0064d30472fe4ff14c24d,
0x10ff20c2b51404892f63b00f62900d53690e30de01a0dd0e40db10a36a0eb00803e2990d03b92002e10412d90454010373f903a09400009324e04a0014902a204d0a32bc0d702800f48a0d43940cc10700402b05d20203f10500c12b1e205106d2ba24c3b305360f0190e100300700e293285027151099008,
0x10000933a016f12a1770353fb3211730a709905f0070540005ea02c2921740754340210090c828a0e72963c717001116d07c16b0833fe0633f20090e10030070540005ea29217417217616e0933a03213fa01f0744332da67429328500012902c2b717550132210201b1dd1bc1d93ce10121f46535d38d1f9,
0x108229803e28b02100700e0500015eb01c04f17c04d0b03b60f70001290740082de04a2f63052292974350111711ea16d19216b1914010373f903a09400029803e0091d10933a017703509903b00705417303416f12a0005ea2b72921743fa24f0111711ea16d19216b19129803e4010373f903a0091d1094,
0x13f43b71542974352f70842280523040f824d09d04f17c04b0bb1760116330072da3912df31b1730f22ba24c3b305316f02716d02f16b02e60f01929328507505f17108c40011b3f80363f705a3f50503f30441750085eb01c00012902c2b700809967500207110006f2034a60774b515d2d206c2e13973ab,
0x160f01900700e0996753fa24f0754341755012932850271515eb01c00012902c2b700867639e14f0bf14b0763d713514d4ff4ae0512ff00622811924d2a94d30473020132f80583fa24f1510404d604c4cc09263300760f0195eb0280070540001292b72921740740932db43617848f19a20203f04c001051,
0x14b415e22811924d2e92e02002d303d30502204a0014d90df04d0a34000aa17201148a0d44901ab2bc0d72f600d16f08a20203f20502002800f3940cc04f0424ca02c3f200905106d63300710700402b05d3b80d03ab08210500c2db43629803e28b02109200017703509502416d33d16b2de1711933b3053,
0x14d90df2281194000aa24d3551720112df17a3020132ff00616f08a04a0014d604c4d30473f200904d0a32db43609200009502417119316d33d16b2de48a0d404f00a3fa24f15104020203f17703563300760f0195eb0280070543b71540001292b72bd29217407405029609867700206f12f07119c4a70ba,
0x12df31b1730f20986772bc0d748e17804f00a02800f3940cc20203f63300710700402b05d10500c0510852ba24c3b30532970c860f0190e10030086760754341755012932850271515eb01c00012902c2b708000b14925e14d2241471e714f0bf14b0763dd0b33da2733d702d07000206f1313050224b3144,
0x10195eb0280070543b305300012902c29217409967800206f2030711004b515d4a60772e11472d206c3b80d03ab08228b02129803e00700e0090855eb01c0001290742f63052290512c717904c00148b0a004f00a20203f63300760f01404b0bb02b0380001292b63b22db05025000104b0bb04d19a2da391,
0x10140e100302b0380070540005ea02c2b62921741760933a100b14f09614d0893d61c707000206f0b24af0662db2500512c72f708414b0b714909c1470a62280523040f82fe06124d09d17601116f02716d02f16b02e2b708015104007505f17108c1730f240011b3fa03b3f80363f705a3f50503f304460f,
0x100060e02c2b63f83f317328649746929b3911df2950fb10001b36c16b0ff1230de01a3924980dd0e40db10a46b29c36a0eb2970c80080211dc02528a38b1db25f1d913e1d73cc45e0d602800f38708802711c1031d82ba0982b80b92ae0331723a016f08a3fe0633fc0693f200910500c1df01610700460f,
0x10504822290716790111711ea16f12a16d19216b19129803e1770354010373fb0243f903a0940000091d100000617409809217218803e0091d12991ea1700111732861770354010373f903a09400060f01400700e02b03816f08a16d07c16b0830005ea02c2b61740980923f35021d710500c2b50e92ae033,
0x100012907414c22214a2202242282c800b14b3341492d83d02372f80581471e74cc24614f41e3da1143f50e800015009517330314c2b006f67a1462d20ba04a0014a61013cf0be04d0c514e00b2d90fa4ad13014925e14729614b0762fd01204f00a3dd0b33d702d0006321503f84d02fe3042f72ae3b114c,
0x10d73050222bd0aa2ff0062fd0122f600d4d904d4010374d30154d10233f92262b538a2af1e84ca0590940001721883f35020933a11770351510403940cc1df01610700402b05d0996782b708007543410500c63300760f0190e10035eb02800705400012902c2921741b218715118614f07b22602621f087,
0x12ae12a3ce04c0505031432222c814b1a92213d72252a54af0672296794ad13007000206f67a2b135a38932b3b00f61024cc14d5002900d53020133690e34830f94d607f0de01a20203f3ff0980dd0e40db10a0510852bb31c36a0eb2970c800803e2991ed1dc0251db1bd1d929e1d747746d10f02600f029,
0x13d72252a514910c1471271741b22b708015104010500c21f08760f0195eb02807509a4ad1303d50720070543b30533b00f600012902c29207114c14a2912fc67b00d2f71014ca0593f301d4a70ba0940002d314609324e04a0014830f904f00a20203f09900863300760f01402b0ae000129292175071229,
0x109200009502315104021f0874d00120990080750752fc67b1741b22b708004f00a63304a3b305312d54f3b00f600012902c2923b607114c14a29167c04709205e4d200617308d2fe0673fa01f4ae0512da06d05050304d0c52d90fa3cf0be22802612b1e12af1d722707b2230742b513c09900814e00b221,
0x122107a4d110822707b09220f2d206c3ab08214e24d3f804515104028b02121f0870090852da06d2d819800712c2910f60001290743b217507114c14a3b005167d0514af0672280262ff00622707b22506422307422107a4d304714e24d3fa01f2da06d05000104b17a04d0c52de0302d90453fe0633f9108,
0x120203f1770353fe0630990443f200912b02b10500c63300760f0195eb02800715f3b30533ab08200012902c29207105028a22909350401a0dd0e40db10a0df0e336a0eb3680d50000e02922900090f41084d00122fc1304ac0fa3f80450001750712290932d92871304ac0fa2fd012228026225064223074,
0x112704d0ff3d50722e10412fd0124010374d10231511ae0940000990080750750935041741b22b708012b02b10500c60f01963304a5eb02800715f12d46100012902c29207114c14a05028a3b922967e1404891fc2b41d704c0012ae31f3fb1772de0302d201d04b24e04f00a2d92871743a12db2502b7080,
0x105414d0893d60763b305300012902c29207114b68002622707b22506422307422107a14e18715104021f08722967e3b80d005167d3b122207507528b02129803e0090f429167c1741b22b70800e10035eb0280070543b305300012902c2923b607114c14a67f0be3ce5032af1d72b513c14e00b14910c147,
0x108563300760f0140e10035eb02802b03836a0eb0070543b30530001292b629217507114d0096810f63b10c52900f404c00100802104b24e2d928728a50409200005106d09900812b0e104f00a2281a92db24d14f0961741b22b70801510400950154d200663300760f0190e10035eb0280754a22fe02d007,
0x122409900807507500968104f00a02b05d14c67f14b6801741b22b708063300760f0195eb0280070543b71543b305300012902c2922960714374f52dc0312d90452d201d3fc0693f91083f20090920000950232950fb4d001236c16b2fc0723d41740de01a0dd0e40db10a2900f42db25009900812b02b051,
0x12180ff1231031d839231e2ae1f32ba1be2260262290514af0672ff0064d30473fa01f2da06d05000104d0ff4b22734a610104b03d2e10413020132f600d2d201d4010df4d604c4ca02c3f200909200009504d4d80223040b33ab0823cf13a3dc1903b80d028b02129803e2250cb22313822113721f2803db,
0x12b61753b606f14c3b93aa05020309568203e0090f42990d02910f63b90ff3b10c504c00105106d2e10412db01f2d904504b17a4010373fb0243f903a2de0303fe07f09400004f00a09304c4d701309900863300760f0190e10035eb0283031140070543db2243b71543b305300012929217529606f14d438,
0x112b02b63300760f0195eb0280070543b71543b305300012902c29229600805068300b14f0be14b17214917114718b2af11c3ce07102600f2f600d0290d74ca0592bd2a23f301d4912002d303d04a00104d0ff2e10411510403940cc07507540103710500c04f00a63304a10700402b03812d46100060e02c,
0x11741b22b708028b02160f0195eb0280070543b305300012902c29229600868431e3931232ba0ab0fe21848e1ff04c0011031d82de03004b24e2ae2843fe06309200009568214d43806e0020990083fb1770750753b80d03ab16712d00504f00a02b05d0714371741b22db2502b708020203f28b02129803e,
0x100912b02b10500c60f0196330185eb02804f04200749600012902c17506f14c0502912da2940936852180ff1231031d839231e2ba18f2ae0be3da1143ce0713020132f600d4d604c4ca02c09205e17308d14e24d1512bd48b26114d4382001ce06e0023fa01f09900807507502b05d2da06d050683071437,
0x12b708063300760f0190e10035eb0280070543b305300012902c29229650513c2b41d73d52714ac0fa2ae0be2fd0122282c814e00b4d110822548222315c22115b14b17214917114718b1510403f80454b01484a612f3ce0712d84f507507530001e2dc0312f600d2d201d2b70804d406a3fc0694ca02c3f2,
0x10001de29946c2c907414e1872222c814b1a92290ea2254822214804b014830001e4d407e3fd0312dd1fe04a00104d0c52d90453f903a0940000936853b525b2950fb36c16b0de01a0dd1da0db21d1510402db2503b00f614d43805108536926806e00209900807507504f00a2900f40086840714371741b2,
0x112902c29205068600104d0ff04b20000004e3b90504912e028800104d0ff04b2002e10414010374902a22bc10f0940000932842af11c3940cc09900812b02b10500c63301810700460f01404f04202b03800715f2db01f0005ea02c2b617528a3b946d0502033fa0275060251dd1ed1db1bd1d929e1d7477,
0x12840920000950374000413870882e02881031224901ab1db22938f2312bc0d74671c102800f0275063b80d046c2c928b02129803e0990083fb1773940cc20502004f00a1df01610700402b05d0090c82965051741b22db2502b708020203f12b02b10500c63300760f0190e10035eb0280070543b3053000,
0x11d715213e1d80251d71a345e0d60fe2183870881db2291031d810500c1df01610700402b0384671c100060e02c2b628a0291dc2af68706309205e3ff03017308d2df1123b60f73fa01f0990082da06d0506862965051741b22b70803b305300012902c2921090251dd1bb1d913e1d71a345e0d60fe2182ae,
0x105c0e100302b0ae2af3e945f13e0005ea02c0080271dc1d96880ce1b330a1b74b71b55e00da01a0dd2ba0fe01b1012061d80251dd1ec1db2291031221d71520040170df27c10500c1df01610700460f0141b905c0e100302b0384671c138f2310005ea02c2b62930080293a24f11054ac0ff1a300060e02c,
0x13032b02f914c06f68a3ca4425a31b40ce36b10a1b330a1b75e21da0250da01a0040170df4080dd2ba1d71a31df01660f3fe1b905c0e100310525938f1dc1075483881200005ea02c2930081dc1d80ff6890ce1b330a1b74b71b55e10da01a0dd2ba0fe01b0df27c10537410314a10120610700460f0141b9,
0x11750512bd1dc68c34b4a83f72260dd14f09606e00207102d3d606514c43900060e2b607429312a24a2021722fc2fe3043032bd2b02f968b00b14f29714b33914925e1472963dd0b307000206f68a1510400000742fc2fe3043032bd2b02f914c43900b1471e714f33514b3341492d83da1143d0237000150,
0x101609328448842f1074be3b80d03ab08210500c2af2180ff6891d71523fb1772db0da1033221d968802600f3b203c2030a007507502b03828b02129803e48a12b12b30c00401760f0191b905c0e100300700e0293a22921092b708017703524b2480df27c0992770090852001ce6330a55eb01c00012902c,
0x124a2021722fe3012b83d75070ce1b53721b75e40dc01a1b333e0db18943d3e336549228d2d73ad2f42d45f24cd0582f968b3020134d607f3050222ff0062fd0121732862b12ee3ff0304d904d4d30154d10233f903a3f21ba4614722df2130940002902a02e11472d206c10001b1da02504d0a32960291df,
0x101860f01404f2362b92ae2b70c42b423002b0ae2af0ad3911df38f1dd38c21f38729200012902c24a2022dc1722fc2fe30102746510168d00b1473802290ea14f18e1492db6330184b01483d820204f2360001291502dc3012b814a14c06f3231484b12e706e0022260dd07102d14f09600060e2b607412a,
0x11314b31be06e0022260dd07102d14f09600060e2b607412a24a2021722fe3032ba3d768e00b14b07614910c14712714f13c3d702d3d50722ff0062fd0124d30154d10230001500952b514c07150800b14910c14712714f13c3d507207000206f32314b07614d0653d750729210907507515116612b091633,
0x11492db3da1143d820206e00207150814d06514b0763d768e2bb2322b423039312338c16c0fe01b10312238f3ee10168d4661ec0750752ff0062fd0122921092b71514d30154d102315116612b0911054ad63301810700460f5c104f2361df56f4641bc00012902c24a2022dc0951722913033010271dd68f,
0x12c904d0a32960291df01609328448842f1074be3b80d03b40cf3ab0822af11c10500c3fb1772db0da02600f3b203c2030a002b03828b02129803e48a12b12b30c29408b00401760f01900700e0293a22921092b708024b2480992770090852001ce6330a55eb01c00012902c17505125100b1471e714f18f,
0x148e1ff3b71543af3bd1d715210500c1b44051df01610700460f0145eb5bf02b12d2972aa28f26736e2d30e154436625500012902c20302704d2b42d72df0090dd69001330368f4d607f30001e1730aa1dc68c3ff0304d407e4012e03fd0312bc10f2df2130940002902a02e11472dd1102d206c3940cc46c,
0x114b39f09205e3fa01f04c0012da10604b14615104021f0874830f92af11c10500c07507560f0190e100300700e20203f20106e0512512921092b71510990085eb01c63301804f1fd00012902c1750272d81722d35095e31d802510001b1dd3cd1db47510345a4623ec38a3eb0ff20c2ba0ab2b23444863f3,
0x130309504b1dc0091d96910674ae05107000222802606f07122707b22506422307422107a3cf0be14e39e14d28328d1f73641890da01a0df0e30dd6903680d50080213020132de0302d62992f80582f600d2ff0062b51402910f628a0824d604c3fe0633f62164cc0924ca02c4d30474891fc3b10c53aa0a2,
0x109504b1dc00950a43914d28328d1f72f80583641894cc2460da01a3f51292d53603050222ff0062fd0120dd2ba0fe01b48529f0df11f2bc10f3940cc4d904d4d30154d102310537410314a10120610700460f0140e10032b12ee02b0ae2af3e936b16046c29e46156d45f13e0005ea02c074293175203027,
0x10cb22313822113714c4392f80584cc2463f51292f600d2d53604ca05948529f3f301d2b12ee2bc10f2d314646147246c1bd4830f92af0ad1da0253050222ff0062fd0123940cc3870881033221df0161070041d96911d71524d904d4d30154d102310500c21f08760f0190005ea02c074293175203027303,
0x12271f32290ba4a612f2250cb22313822113706e00221f08707102d3d60650000742932ae2d22fe2f714d2ca2c91df01646d5063b80d028b02129803e60f01900700e20203f0512512b71515eb01c63301804f0422db01f00012902c1750273fa0083a30262290ba2271f34a612f06e00207102d3d6065225,
0x13a32fd0122f600d04a1064d30153fb0244d10234ca0592db05e0940000930091510402af11c10500c3f301d07507560f01920203f20106e2d35090512512921092b71510990085eb01c63301804f1fd00012902c1750273032d817269200b14b17214917114718b3ce0710001503032f714e14c06f2cb026,
0x109339b48f0ab2bb31c04a1062db01f2d31ba0083a33f30333fb08d20203f12b02b20106e04f00a2af11c0512512921091510402b71510750a709900810500c6330a560f1025eb01c00012902c17502730317369300b14b07614910c1471273d702d3d507207000206f2cb14f42e14d2ca1dc50a2ff006008,
0x11df0161070042af11c10500c1d715209200020203f04f00a60f0190e100300700e0512512921092b715109503a0990086330a55eb01c3f804500012902c1750272d950b00b14b07614910c1471273d702d3d507207000206f2cb14d2ca2ff0062fd0122f600d14f42e4d30154d10234ca0591dc50a094000,
0x12d950b2b71515eb01c3f21ba00012902c1750272d36940fb36c25629425b0da01a3b426e0dd2ba48d15a0fe01b2b92af1012064693cf1d80251db56e10312146435c38c2f01dd6662b422b4883620df0e33b12223680d52910c900802128a0823aa0a204c00104b1462dc0312d201d3fc0693f20094830f9,
0x102d3d50720001502fc2fe30414c2bd07143a01b10537410314a10120610700400060e02c0fe1d950c07f0940003ff09809339b48f0ab2bb31c0083a34d70133fb08d20203f12b02b2af11c3036930512512b715109900810500c6330a560f1025eb01c00012902c1750271736952861725093f946b60f019,
0x11291502f714c2dc3012b806f6971723ce07114a32306e00207143a2b92ae2bc10f3911df46c1bd39427d10001b1da0251510401df01610700410332210500c1d71521d950c07507560f0192b71515eb01c00012902c0272fc2fe3042f714c0fe2dc3011dc69600b14f29714b07614910c1471273dd0b33d7,
0x10083a32fd0122f600d04a1064d904d3fe07f4d30153fb0244d10234ca0592db05e0940000930094d70131510402af11c10500c3f301d30369207507520203f20106e04f00a60f0190e10031736952d36942d950b0512512921092b71510990086330a55eb01c00012902c17502769817214a3233ce071000,
0x10083f301d0000742931752bd2ae2d269900b14b07614910c1471273d702d3d507207000206f6972b92af14f42e46929b1dc69630001e4d407e3fd0312dd1fe3b525b2950fb36c2560da01a0ff1230dd2d339223236f2aa0df0e32ba0ab2961543680d52910c914d2ca48e1113b617a3050222de0302ff006,
0x100c0083a21d715202800f07507502b03820203f20106e04f00a60f0190e10030276980512512921092b70800990086330a55eb01c00012902c1752cc00b14f0be14b17214917114718b3ce07106e00207143a14d2ca3050222ff0062fd0122f600d4d904d4d30154d10234ca059094000151040093009099,
0x10924ca02c4d30472e02f72d81fc14b39f09205e3fa01f28d1f704c0012da10636418904b1460da01a4881402d269917338a4830f90dd2ba2b435d2af0d645f13e0fe50c4643ce4902a23870881d80252bc0d70df0e31031221dd1ec1db2293940cc3680d538f2314671c11510401df0161070042910c9105,
0x10f23fa03b3f80363f705a3f505000060e02c1742fe0993240590940003f350209302c0005ea02c2b61744ca0983a400b14f0be14b17214917114718b0001502ae14c3cf50d07106e0023cf0be07143a3050222fd01214e39e14d2834d90df4d11083020132f80582f600d2ff0064000413f80454d604c4cc,
0x101610700460f01402b0ae00012902c2ae2d314c2fe69a0aa1721884010370940000000061740982bd0923a50000950240930093fa2273f30e700029309828a17150f1464830f904a0012022c004f00a63304a0512f212d45c3aa16e0001292ae2d304c28b50e01117706116f02716d02f16b02e17108c173,
0x10833f20090923a52bc10f46c2c902600f29803e0293a217150f00907828b50e04d0d92db0512282c822115b22522e22314314b0764a61014af0673d702d07000206f0713cf50d1510402f600d3630461770353b203c0750754ca3a40e100300700e0993241752cc2921092b70803940cc10500c5eb01c1df,
0x10980000930090950152452a82432ec3f343b4d200607507500700e04f00a2fe69a1752cc2921092b70805eb01c63300760f01402b0ae00012902c2ae2d314c5104151700114ca3a417703509501509904417303316f08a16d07c16b0830005ea02c2b62931742ae4d33f343b01117303316f08a16d07c16b,
0x10750754ca3a414c5100993241752cc2921092b70805eb01c60f01402b0ae00012902c2ae2d32fe69b0fe2dd10e04c0014b14e24b20ac2de4350512c704b03d2f70842280523040f824d09d3b40cf3ab08229602917601116f02729408b28b02100401716d18216b1a840011b3f803617108c0092c41730f2,
0x163300760f01402b0ae00012902c2ae2ff69c0000930090950153f343b4d20060992172fe69b14c5101752cc2921092b70805eb01c60f01402b0ae00012902c2ae2d35110512da0d922802604c50e2271f328a13a4a612f3ce07106e0022f600d4af13507102d2250cb22313822113721f2803d60653b203c,
0x105106c14b0b714909c1470a62280523030a924d09d3ab08217601116f02728b02116d18216b1a83ff0ca3fa03b3f80363f505017108c14d2170092c41730f209800012b1701510400930093b203c0750752452a82432ec00700e12d00504f00a2d35113f343b1752cc2921092b70800950154d20065eb01c,
0x10805eb01c00012902c0a800207110106f0714a70ba3cf50d22811915104014d2ca2f600d24d2e90750754ca3a40993242ff69c2d35111752cc2921092b70805eb01c63300760f01402b0ae00012902c2ae69d4212df0ac2da0664b317d4ae1c70700022d514206f0db4a942748b0a03d709620203f14e00b,
0x122811924d3553020134d632563301800700e04f0d80005ea2af2932ba2fe2d22da2e02de14c17409851207f3ff09809400017218809304c0000062ba1740984d63250251d913e1dd1ec1db22945e0d64671c138708802800f1df01610700402711c10500c1d71521031d802b03860f0192ae69d2921092b7,
0x117310424758e09851202c0a84d33945eb01c0001292af2932ba2fe2d22da2e02de14c17469e00009502309302c4d00124cb00d2fc0722f71013d410c3cf17114800b1471e714f18f14b0763da2733d702d07000215114d07521521f48522357e22157d06f13122734922522e4a70ba4af0664b515d4b3144,
0x101728b2580090de38726b00700e02c00c5eb0ee63301860f3fe04d0d904f0d83b203c1073b838e2590001292af2931052fe2d22da14c69f00b14b07614910c1471273d702d3d507207000206f2cb1510400002fe14c14e2fc2f73030743a601116d02f16b02e17706116f2403fa03b3f705a3f505017108c,
0x11b03d90553d409a0743a630201330001e2fd0122f600d4d607f4d407e4d10234ca05909400009300914f4f73ff0303fd0312454db3f301d09900817469e2e13f52df1112dd1c449122d48f0ab48d15a2bb0af2b912e2bd26c20203f04a0013920e639025a39445b05106c29602929408b29803e3ab082004,
0x116d1823fa03b3f505017108c17310409832500700e02c0a85eb01c2475952455940001292ba2fe1744d63a71314b314430201322811924d3550006322de17406f4d725200d4ca0592f707106e0020940000751d50930090990083ff0303f301d0002d22de14d3ce0701756a000b1473c114b1561492be151,
0x106f2523020134d63a71756a007102d3da0973d60653cf13a14c69f2df1112db0fd04a00104d0fc48f0ab48b0a048209f2bb0af20203f3920e605106c2960293ab08200401728b2580090de38726b02c00c5eb0ee63301860f01404f0d802b0380001292af2932b61052fe2d26a101117706116b02e16f240,
0x12da0d922802604c0012271be0511124b21312de2524af1352250cb06e0020750623020134d63a72bb0af3da0973920e63b60f72960290040170090de22313822113721f28002c00c5eb0ee04f00a63304a60f3fe07102d3d606512d06b3b203c1073b838e2590001292931052fe04a17414d6a2002075062,
0x14d33942da10620106e04f00a63304a05111204b03d3b60f712d06b3b203c3ab0820001292932b628a3b92973b52ba2fe2d317414c2df6a404d0940004d802209302c3043654cb00d3dc25e2f72cb14800b1471e714f18f14b0761510403da1140750493d72b50002ba2fe30314c2db4af4b509806f6a3051,
0x103c3ab08238732a0001292932b610528a2fe2d31746a500b14f11714b27614930f14737d00002d14c21e22022215007551320e15114f07400206f6a307106722719522315c22115b21f2a30994264b415e4b20ac4b010e4ae0512252e52e00ff2dc0fe4a607722811930201324d2a904c0014d63a702c0a8,
0x11ee4b10ea2001ce2dd11022334f2212a621f4854a60774b31440500014b515d22811904d0b02e139724d35506f2523020132df6a44d63a72bb0af3920e63b60f73b40cf3b80d029602929408b29803e0040170090de2ae19614d6a202c00c04f00a63304a60f0145eb02804b03d02b03800715f12d06b3b2,
0x100a63304a60f0140750494af0673d702d2f610002b0384a607712d06b12b1703b203c0001292932b61052fe2d304a17514c0712296a606a4d501e09200009942930119b09502317709c3d92db4d001214800b2fc3a64ca2c31471e714f18f14b0762f61003da2733d702d07000207551315116620309f483,
0x102d0001292932b61052fe2d304a17514c1500716a718e3d819b14e3a630201330001e2fd0124d607f4d407e4d10233ff0303fd0314b10ea0940002df1122b912e2dd1100932433b60f739025a3b40cf2030a029602929408b05006e48a12b0040173fb1770090de2001062db05109900802c00c5eb0ee04f,
0x110d4af2b515116814f1173d604900002d2fe14c06f0756a904007516800015109e15c4a60772222762281a914a00b14913d14710d14f0963d60490740020716a763304a12d06b3b203c0001292932b61052fe2d304a17514c06e1506a807a14e1872202c822522e22314314b0762296a60750494af0673d7,
0x104c0990083b61d23ab16704f00a12d06b0006323b312a28a2972d31754d643c0134d607f3031313ff0304b31442df11205006e2001062db39f0940002281a915104009302c4cb00d09900804f00a63304a2f70713cf17212d06b2920530001293b33b704a17506f07414b6aa14322227614a00b14913d147,
0x12001062de1442db24d22818714f18f2bb0af14b6aa3920e63b60f72960290040174b21313da1140756a906e6a80090de15109e02c00c5eb0ee04f00a63304a60f01402b03812d06b3b203c0001292932b61052fe2d304a17530314c6ab0d904c0012db01f0511123fb0242de0303fe07f09400004b03d093,
0x10714af1352250cb06e00207506207102d3da0973d60653cf13a22313822113721f28014c6ab3020132bb0af4d643c3920e604b03d2960290990083ab0820040171746a528b2580090de38726b2d26a102c00c5eb0ee63304a60f01402b03812d06b12b1703b203c0001292af2932b61052fe6ac06e051112,
0x10693f200909200000029328a2b809417409851403d04a27b2de0302dc0312d41292d201d2db01f3fe0633fc0693f41ad3f20093fb04709200009501509900863304a00700e12d06b0005ea3b312a3aa4d31753a80412e021304d0d94010372de1442db05109400022802609302c2271be4cb00d4b21312f7,
0x104a60f01402b03812d06b12b1703b203c0001292af2932b610543d5152de43507505f0001290082973b51740992f630522904a5160fe2dd10e04c0014b142602c0a804f00a63304a0511124b20ac3b60f712d45f0001292973b517409922904a2df5150111730b916f08a16d07c16b08317150f1770353fc,
0x12c72f708414b0b714909c1470a62280523040f83010d324d09d17601116f02716d18216b1a840011b3fd11a3f80363f304407505f17108c1731040985142b912e39025a3b40cf2960291753a80950152452a82432ec29408b3ab08200401728b2584d20060090de38726b2fe6ac15109e02c00c5eb0ee633,
0x11470a62280523040f83010d32fe06124d09d17601116f02716d02f16b02e15104007505f17108c40011b3fd11a3fa03b3f80363f705a3f50503f304463304a12d45f3b40cf0001292b61721740082972950996ad00b14d18d14f0963d92723d61c707000206f0b24af0662db0fd48b0a020203f04a516051,
0x13f20090921d10e100336b1600005ea2931721740090040983a924a0945141770350996ad29602929408b0040170090783630460e10035eb02800715f0001292932b62b817217428a6ae00b14d18d14f0963d92723d61c707000206f0b24af0662db0fd48b0a020203f04a5160512c72f708414b0b714909c,
0x10cc10543d02c0a85eb01c04f00a63304a10700460f01402b03812d06b3b203c0001292af2932b617451800207110006f2034b515d4a60772e13632d235f0003ab3b84830742f630522904b51701a0db2560dd25536d0fb3672672942df28e46817001116f08a16d07c16b0830df11f1770353fc0693f6216,
0x12b204c00104b5172f70842280523040f824d09d17601149122d48209f16f02716d02f16b02e20203f3b925c40011b3f80363f705a3f50503f304407505f05108529926917114c0983a93aa16e0080210051f528a6ae17324943b24237014e3630461020732bd26c38e0991b905c0e100300700e2b9134394,
0x12de3172d81fc09205e0e100304c0012da10620106e0df11f0990080510855eb01c04f00a63304a36b16012d06b3b203c00012929317217500900448e48c4892d304a6b005e0930090990082da10604f0d804b35f2d31ba0001292931721753ab2004833f26af00206f2030711004b515d4a60772e12f82d2,
0x111707400214e18706f32314b1a922951907150815109e02c0a863301804f2360001292b82b52d32de2dc09530330114c51a51322315c22115b21f2a315116807400206f1314b31444a607700002d2d32de30314c07022951925636d0fb0da01a29425b0dd2d33b426e36f2aa2dc0312961543fc0693b61ff,
0x11c42df11104a6b048f0ab4881402d201d2bb0af2b41973f26af48209f20106e0053573680d53920e538d12117324948d15a20203f0510852910c900802109900810207338e0990e100300700e2b913417451810543d02c0a85eb01c63304a10700460f01402b03812d45c3aa16e0001292af2932b628b6b1,
0x109306309900860f01404f17c04d0b002b0383ff03012b1703b203c0001292932b62b81722b51752fe3b73b52d304a3032de6b20262290ea2272e74b01482250cb06e00207102d0750b53d606522313822113721f28014c51a30201330001e2ff0064d607f4d407e4d30150940000930633fd0313ff0302dd,
0x12ba17528a2d36b500207107206f1143d413c3db18f14e24d14d6b31510400001292932b52ba17528a2fe3032db2f72fc0746b400207102d06f0713d60653cf13a00029328a2fe2f707414d6b35070751d53d606514c51a30001e2030a04d407e48a12b3fd0312dd1100940002001060500012db05e24b248,
0x10454cc0924ca02c2d81fc09205e3fa01f4881402da0d920203f04c0010511122de6b23020134d643c3b60f73b40cf29602929408b0040172ff0060090784d33a815109e02c0a82454db09900836304604f00a63304a0e10035eb02804b03d00715f12d06b12b1703b203c3ab0820001292932b62b81722b5,
0x10090783920e538d12117324936304609900810207338e0990e10032b91343ab16728b6b117451810543d02c0a85eb01c04f00a63304a10700460f01402b03812d06b12b1703b203c0001292af2932b63aa00b14b1561471731492be14d2c63d409a3d10a414f1170746b42fd0124d11082f80582f600d3f8,
0x105007505f17108c15109e0981880930091731e80000062af2952e01743f251b0000950240930090990083fa01f3f301d0002d22db17543e01a0dd1da0db21d3693572910f63b12f62d904504a1063f903a2db05e09400048814009300920203f20106e3f301d05106c2d36b50df27c0040172bb0af2b4197,
0x13aa02c0a820203f36304660f0196330180e10035eb02805106c04f0d82d303d00715f3ab0820001292af29328a04b6b600b14f12514d18d3cf1c63d927207000206f2034b515d2f708414b0b714909c1470a62280523040f83010d324d09d17601116f02716d02f16b02e40011b3fd11a3f80363f705a3f5,
0x110700417201102c0a817703509904460f0195eb02800715f1710e716f08a16d07c16b08300012910210428a1743f36b701b1012140ff2441720111770350990441710e716f08a16d07c16b0833f251b2e13f549122d2bd26c10312229408b3940cc17543e00401710525938f2ad0090781070042da1b12b6,
0x138f2ad00907804b6b62b63aa02c0a83630460e10035eb02800715f3b203c0001292af29328a1746b909d24c11917601122951516f02716d02f16b02e2de0b03f80363f705a3f505004c00117108c09805e04f00a63304a0510da3b60f712d06b0001293b32973b504a1740921722db6b801b1012140ff244,
0x146214a18722951914d09707102d3db0623d604914f1172df11215109e02c2850744310501b13b60f70001292932b72971752fe2d33032da6bb43e2da1b105106c0001292932b73aa1752d26ba1b10511472db6b80930091731e83b40cf2e051b3b80d02960293f36b710312229408b29803e004017105259,
0x114d2c63d30ec3d10a414f11730001e2fa0f12f80580744324d406a4ce1074cc0920920000950243fa01f2da6bb3020134d643c2960292ff0060040170990080090784d33a82d26ba1746b92b63aa15109e02c0a836304663304a0e10035eb02800715f12d06b3b203c12b3303ab0820001292af29328a6bc,
0x126b60f0190e100300700e28a6bc2b63aa02c0a85eb01c04f00a63304a12d06b3b203c0001292af29315300b14b12814913d14710d3d90553d604930001e2ff00614f1174d406a14d2c64d304715109e02c28507443209205e0990083fa01f0001292932b71722db1756bd12814a00b1491551471733d9055,
0x10772e12f82d22b204c00104b5172f70842280523040f824d09d17601116f02716d02f16b02e40011b3f80363f705a3f50503f304407505f17114c49122d3b925c0983a92bd26c1756bd48209f0053572992691731af3680d53940cc10700437014e2da1b120203f0510852910c93aa16e008021105258387,
0x104c0010512c72f708414b0b714909c1470a62280523040f82fe06124d09d17601116f02740011b3f80363f304417310404f00a09800009502416d33d16b2de63300704b0bb0934361711933b30533fa24f60f01929315302c0801510405eb01c0001292af1742db2b70746be00206f2030711004b515d4a6,
0x109205e1770350005ea2921742db1720986c008a16e3a03f20090002921745ea17209317643f55d3f621616e01117703516d33d16b2de09205e1730a709905f1711933fa24f0746be2931535eb01c0001292af1742db2b76bf00b14d08914f1253d60db3cf3f606e0020711004a60772d20fc48209f20203f,
0x124d09d14b0b714909c1470a60006322af2921742da17751c2c72f70842280523040f824d09d17601116f02716d02f16b02e40011b3f80363f705a3f50503f304407505f17108c0986c01732491020731070040502501051de3b305338e09960f0192b76bf29315302c0a85eb01c0001292af1742db6c143f,
0x13b305360f01900700e2db6c129315315109e02c0a85eb01c0001292af17421901116f02716d02f16b02e3f80363f705a3f505017108c09818809343f0070540005ea2921741761726c200b14f12514d0893cf1c63d61c707000206f0b24af0662f70842fe0613fa03b3f304422805215104007505f098035,
0x114917114718b14f0bf14b0763ce1013d702d07000206f12f4a70ba2281192ff00624d2e92f600d2d303d4d30474ca02c04a00109200004d0a309502448a0d43fa0342b60993ab08238f1de28b02110401b1012140ff2440750a70091af1032490991041726c217751c20203f63300710700405106d04f042,
0x13d702d0002b72fe30407422814614814a07151d03e0090f429919029117414c00b14910c3dd0b33d50723050222fd01214f55814b5561475551511ae4d904d4d10230700023d25fa0e100306f3f80070544ab47f0005ea2920952b22d62de2fb3030742296c30731051de00010629210238f32600b14d13a,
0x107151d3050222ff00617303424b58714b1a914940c1473802296c31510404d904d4d30153fb0244ce62321f08763301860f0145eb02804f5ae02b5a800705412b1e23b30530001292922b70952b22ba2d62de2fb3030746c40cb14c00b2240262212a62271f422314314f0bf15104021f0874b519c4af067,
0x114d1d514f1173db0620746c43020132fa0f14d607f4ce6253ff0303f72992df1112d75ad48f0ab4873442ff0062bb0af2b335b17421929315315109e02c0804d301539222038a2d40001292af2032b704b0951016c50262253812215ea2235782020dd14c18714f18f2271be4aa3f84b21313da11406e002,
0x107102d06f2373d60763d13340002fe2f907414b51e00b14910c1471273d507207000206f3231510400001292fc2b82dc30114e07414c14a6c600b14913d14710d14b15614d0893d60493d409a2ff0062fd01215114f4d30150990364d10233f903a00029209514e0752cd10d14600b14b46214955b3d6049,
0x130001e2f80584d407e4cc2463fd0313f51292dd1c42d536048d15a48529f3050222ff0062fd0120e100300700e2b912e2b53ed2b11c017421929315302c0804d904d4d30154d10235eb01c3902d538c16c3881200001292af2032b704b0950ff6c802622934c22734b0002b02d421e2202222244a96c7002,
0x128a2992d22f70746c900b14f0bf14b07614910c1471271510403d702d07509a3d50720002b72fc2fe14c0714400020710b306f0713dc1903cf13a00030428a2992f707414d2ce03e0090f42991902911743dd0b33d507207000206f3f74a96c72250cb22313822113714c6c621f08714b51e0752cd14f4f9,
0x100009324e04a00104d0a348a0d42b609938f32612b02b10700420203f05106d0990083b305338726b60f01900700e17421929315302c0a85eb01c63301804f0420001292af2da1024412c822315c22115b14b1a92252e52290ba4a612f06e00207144014d2ce15104063301804f0d80001292b72fc2fe304,
0x112b02b2b912e09200020203f05106d3901b50952cd3b305314f11710244117421929315302c0a809905f15116863301804f0420001292af2da07551f2cd14f1170746c92f600d4ca0593f301d2d303d29803e3ab0820090de28b2583050222ff0062fd01210401b4d904d4d30154d10230ff6c81016c5094,
0x10a33b30d90001292af2da04d6cb18714b1a922928707000206f2cb3020132f600d1510404d604c4ca02c6330a50001291750742d909314c14e6ca00b14d18d14b12829425b1491551471733d90553b426e3d30ec3d10a404c00130001e2dc0312fa0f12f805804b24e4d406a3fc0694ce1074cc09248d15a,
0x103e0090c829615430001e2fd0122f600d3b61ff4d406a4d11084ca02c2de3173f804509220f2d81fc48f0ab4881402bb0af2b41972b91341070042d20fc3920e538d1211051de38e09948209f60f0190e100300700e2b70d407551f10244117421929315302c0a820203f5eb01c63301805106d04f04248b,
0x115a48814012b02b04a0012bb0af2b912e2b419720203f05106d3920e53901b538d1210990083b30530e100300700e04d6cb07551f10244117421929315302c0a85eb01c63301804f0420001292af2da44200206f2020710723d918e3d413c14e6ca14d2ce3050224d90df4000412e00ff3b80d028b021298,
0x160f01900700e2da44217421929315302c0a81510405eb01c0001292af07414e6cc3a614d2ce2f600d4ca0593f301d2d303d3ab08228b02129803e14f4f70090f42910f63b12f63050222ff0062fd0122d90453020134d904d4d30154d10233f903a4d607f0940003ff03009324e2df1112dd1c448f0ab48d,
0x114e6cc2da44217421929315302c0a821f0875eb01c0001292af0746cd3383d819b2950cf4b12e73b51102260dd07000230001e2dc03120309f06f4fe4d406a3fc0694831ee09205e2b924b17308d10700428b0210090852001ce12b1500502503fa01f24b2480990082d243e6330a52b74333b305314c24d,
0x104930001e2ff0064d406a4d304709200014d2c63fa01f0990080952cd14f1170746cd2da44217421929315315109e02c0a80001292af28900206f20207106730001e4ae0512ff0064d406a3d918e2280264d304709205e2b924b17308d10700422707b22506422307422107a3fa01f0990082b743360f019,
0x11491551471733d90553d30ec3d10a430001e2fa0f12f80584d406a4ce1074cc09209200014d2c615114f0950240990083fa01f00007514e1752db4430de00802110401b28a4201031391012920ff25710700438619660f01900700e2af28902c0a85eb01c00012904e00b14b12814913d14710d3d90553d6,
0x12b639a0090b529709728b1b85eb03214c00b14b1281491551471733db0623d90553d30ec3d10a43cf0b13fb1773020132de03030001e2fa0f12f80582f600d2db44315114f4d604c3fe0634d406a4ce1074cc0924ca02c3f200909900863300710700460f01402b0ae00007514e2ae1750936ce00b14b128,
0x113d14710d14b1563dc19d3d60493d409a3050222e10412ff0062fd0122d90454d904d4010374d30154d10233f903a2922cd09400020502012d00504f00a0936ce2db44312904e15114f0990086330071df01610700460f01402b0ae00007514e2ae1755201362ba24c02d38d12a28429301700502900700e,
0x11e31251b62013d51ff2a11fd2631fb2622bd1ab48e1113b617a48c1c43b41fe49128804a00105106c2dc0312d32133fc07e04d1d63b80f33ab0574d501e12b2083010552290a13d818d2960292de03028b02146c2c94ac2a529408b00401700700e3fe1d50090b52241a72982dc2901e55eb03214c00b149,
0x101e2fa0f12f80582f600d16f08a16d07c16b0834d406a4ce1074cc0924ca02c3f20091770350925211730a709905f15116800007514e17452205429324a0940001770350061881730a709905f00007517409252113402c00f1050e62b74f80272323933993b20952ba0ab2b815a12601020202a02949a123,
0x10553d30ec3d10a43fb1772ae5202db4436330a53020132de03030001e2dc0312fa0f12f80582d41292d201d17452212904e15114f4d604c3fe0634d406a3fc0694ce1074cc0923f41ad0990443f200900007514e0936cf00b14b12814915514717314d1b828a0e73d90553d30ec3d10a43cf0b1170011300,
0x115116800007514e21a1ff3b71e348f0ab1220102bb0af1251b63920e53b426e10232648d15a04c00138e0991270952b924b05166302c0753b365a29301700502900700e2b73190090b52970975eb03210700404b03d14c00b60f36f3ab05714b12814915514717320224312d00504f00a12b1503db0623d9,
0x100401760f01900700e3fe1d50090b52241a72982dc2901e55eb03214c00b14913d14710d14b1563dc19d3d60493d409a3050222e10412ff0062fd0122d904520502012d00504f0424d904d4010374d30154d10233f903a2922cd24b2482ae5206330a52db05e0940000936cf17452212904e1730a709905f,
0x10243f903a6330a50000751750952af52301b0ff2d51050e61030e510122039112e39339902c3982ba0ab2b815a2bd1ab48e11148c1c449128804a00105106c2dc0312d32133fc07e04d1d63b80f33ab0574d501e20260e12b2083010553cf13a2290a13d818d2960291070042de03028b0214ac2a529408b,
0x10243f903a6330a500007517509512a52401012309312716f1250f03b206d3b019805020a12904e1fd38612d0050006322da2d82e012a2d30c301012309312716f1250f03b206d3b01981fd38605020a12b1502d201d3f20594cb00d2f70b13ce1252e10412db01f2d904512d00514e21a1292894010373fb,
0x139c0e100300803e5eb02820002a0073592032a21ff2a11fd2631fb2622991ab04a0012bc33a10500c1df0161070041d715249128805106c3dc19d2b60752d30c302b0ae02d11760f3093b80f33ab05704d1d63050222e10412db01f2d904520502012d00504f00a2af52314e21a12904e4d904d4010373fb,
0x112a52414e21a6330a50000751750952bb6d03f04683d02b91b91da0253d90551dd2601d919430001e45f26a4661614d407e02800f3fd0310270c42dd1fe38f0733b51b61032101240101270953b31c348a12b2920c82963481231e348e1113b617a2de0303fe07f4d701330306228a0783da0d13630462ba,
0x146616102800f38f07302742d1032c22963582b413b0060281df01610700410500c3d409a2b60e102b0ae5ea39c60f30902d4132db01f2fd01205002b1ff4af1fd3781fb37712d0052bb6d012a5242af52314e21a12904e3fb0244d10236330a50000751750954440134d607f3030623ff0303da0d12df136,
0x10270c41da02538f0731d715210332210500c1df01610700402b23300060e02c2ba2b71dc1d844521a14f0e007408700021f25344417452109400009316909905f00007506f0280074965ea39c2954f42bb0d12b118c3db0623d10a402d1173020132f805814e21a4d604c4cc09200007509316928246b145,
0x12db01f2d904507544417439d29224c17703522506422307422107a21f0e04010374d30153fb0243f903a0940006330073d60bf00060e14f09209802c2ba2b75260594cb00d2f712f4a70ba3f301d00022909517506f2d21b300f0291450271fa46a3d346719400002a02c2ba2b71d952514546a22a02800f,
0x103a63301804f04200060e14f09502c2b62da1733ab11430201306e0024d607f0710673ff0982ff0060750a717205e4d30150940004ae0510002290920982ba3da2db6d101e4d407e3014fa3fd0312dd1103b42942b81ac2b41e13b019805002b12a0c32d21b306e00222802607102d22707b2e10412ff006,
0x10e04d904d4d30154d102309400010500c6330071df01610700402b23300060e14f09209802c2ba0716d20c32d20ba2e115e2d90fa4a61014b519c4ad13007000206f0712f600d2280263cf0be2af1e84ca05922707b3050222fd0123f328612b0e10750a722506422307422107a21f0e04d904d4d10233f9,
0x10000920981721741b401d1741883f20590073594cb00d2992c92f710146d10f4a70ba02600f1733ab2d30c312b0e13cf0be0290d72e115e2db0512d90fa2280262af1d72bd2972b513c4b519c3dd0b34af0674ad1303d507222707b3050222ff0062fd0122b752607506f3940cc22506422307422107a21f,
0x10750492ff0db04f0423d709600060e14f09209802c2da06f2b66d40c32e10412d90452d21b31741b41733ab12b0e12db6d122802622707b06e0020716d22b752607506f22506422307422107a21f0e04010373f903a0940006330073db18f00060e14f09209802c2ba6d305400618829324a177035094000,
0x12d90452d21b32280261741b422707b1730342b66d42ba6d307506f22506422307422107a21f0e04010373fb0243f903a09400063301804f04200060e14f09209802c2da06f6d50c32e10412d90452d21b32280261741b41733ab12b0e122707b22506422307422107a4010373f903a09400021f087633018,
0x10e12af1d72e115e2b70bf2d90fa2b513c2280264b519c3d702d4ad1303d507222707b0700023050222ff0062fd01206f6d507506f22506422307422107a21f0e04d904d4d30154d102309400010500c63301804f04200060e14f09209802c2da6d60134d607f3031313ff0304b31442df13612a0c32e1041,
0x100010614f09209802d2db44700d2f707106e0024ca0593cf0be0710673f32862af1d74ae0512b70342b50e922811917205e2ff00624d2a917501f2da6d607506f4d30153fb0243f903a09400010500c63300700060e14f09209802c44600d4ca0592f71013f301d4a70ba1741b43cf0be2d30c31733ab12b,
0x10db3d709600060e14f09209806f2b65270170054d35eb0ee2923260091af10407310324500010614f09802d06f38f1736d74d306e0020040175eb0ee07106729232610407338e0994ae0510091af1032452ff0062b703422802617205e22707b22506422307422107a4d30153fb02409400021f087075117,
0x103a09400063300700060e14f0920982d952814705020a3b80f32e00c312904e12d0050006322da12a2d32d83ac02b05140700063202d12b11d0c32e10412d920f2d21b31741b412b0e11736d738e0992280262db44702c44622707b22506422307422107a40103709400021f0876330071070040750492ff,
0x163300710700400060e14f09209828a0262291b31741b422707b1730342d33ac2d952812b11d2b65272db44702c44607506f22506422307422107a21f0e03fb02409400063300710700400060e14f09209806f6d852706e0022b70340711301721b42fd0121750454ac4c207506f15109e3fb0244d10233f9,
0x11031213945ac38e09938c1972e115e2bd2972b70bf2b513c22802604a0014b519c3dd0b33d702d3d507205106c22707b0700023ab05704d1d63050222ff0062fd0122d33ac12d00504f00a06f6d82d952812b11d2db44702c44607506f12904e22506422307422107a21f0e04d904d4d30154d1023094000,
0x104e2b62db0502d82b520352902100700e0090de5eb0ee10401b28a4201031391012920ff2573861960001062b22ae02d6d94f61745122dd1c42df11148d15a48f0ab2ae1962b912e2bb0af38732a39025a3920e628b02129408b29602900700e14d0650040172021d00090de5eb0ee29854c2921de104073,
0x12fe0612fc07d2fb17624d09d4a942717601117308d16f02716d02f16b02e12904e07505f17108c3ff0ca3fd11a3fa03b3f80363f705a3f505017500812d00504f0d83d709600063214f0992d20712b66da4eb1fd14112903f48a0fd0006322db2dc2de05020204b52a00104b0fd04d1fc48b0a0488140000,
0x12b72ae2b02b26db0f202d10400060e09917311e10b12639612904e3b70b03b10c500012c2d812a2de04d52b3434872b41fc27e04c00104b52a2035292b413b3d43f94ad0a12d938e0514e51fb1832b32232d72642df0ac2dd10e2da0664b317d4b11c84ae1c74ab2fb3d32fa2d51422280523030a93010d3,
0x116f12904e3b20bb3b01c200012c2db2d912a04b4486db2af1252b32232b118c3cf1c63d32fa3d12702f70842fb1762f90d217601116f02716d02f16b02e17311e2b66da17108c3f80363f705a3f50503f304417500863301804f0d800060e14f0992d207152c27f10221217311e02d6d910700400060e099,
0x10363f705a3f505017500812d00563301804f0d83d222300060e14f0992d22b36dc4e42bb6342976334b20ac4b010e1730f21750082de0b02dc0fe3b610b3b412400060e2290992b702c2d905004d1fc20212752d1e212a20d12316d12904e3b30da3aa06c00012c2d22db2b70513ad010125094123093127,
0x152d2032e21fd34312518a4872b43af2b304c00104b44812b02b0513ad2b609602d3952d72642da0662d80a13dc2fe4ae0b23d60db4ac0c63d41134ab4a12280523040f82fe0612fc07d2fb17624d09d2f90d206e00217601116f02716d02f16b02e07152c17311e12904e07505f17108c40011b3fa03b3f8,
0x12280523040f83030a92fe0612fc07d24d09d2f90d206e00217601116f02716d02f16b02e2b36dc07152c17311e07505f17108c40011b3ff0ca3fa03b3f80363f705a3f505017500812d0056330181df01610700402b05d04f0d800060e14f0992d26dd2f94a81423d018c2d41622b04163ac0f5122010127,
0x100402b0ae4a607700060e2290992d32b702c2ae0506de2822964e446b1452bb0d13db1634b20ac2de4d72031ef1fb3424661614852342d514202800f04c0014a92f90270c404b4483d018c38f07312b02b2b021210327f10500c0513ad2b609602d3952da0662d80a13dc2fe4ae0b23d60db4ac0c63d4113,
0x126a46616107139314e0dd2030f91ff13f1fd1591fb15802800f2fc07d2fb1762f90d224b2814820a204c00104b03d0270c417601116f02716d02f16b02e3ab05720502012d00504f00a38f0732271f32fe32412908010343007505f17108c1730f23f80363f705a3f505017500812b02b10500c633007107,
0x102f16b02e12d0052d26dd17311e12904e07505f17108c40011b3fa03b3f80363f705a3f50503f304417500863300700060e14f0993ae0101230931251b73b21793b70b048b2612df31b2932c412752d0080212ba4452da0662d80a100700e1dd2604ae0b24ac0c65eb20528a1ee1d919406e00220002a45f,
0x14d407516922506422307422107a21f0e04ca02c3f20093d60bf00014f1760932b72db3af0f312b3323b91473b11990506de2e015d2b60962d80a102d3952b413b2af1254b42033dc2fe3d60db4ac0c63d41133cf3f606e0020711004a60772f70842280523040f82fe0612fc07d24d09d17601116f02716d,
0x10ea2dd2111250942280263b206d22707b30001e16f08a16d07c16b0832db3af07516912904e22506422307422107a21f0e04d406a3fc0694ca02c3f20093d60bf00012c14f17609305112a2b76df1161700115ea24f1730342933183fb0474d20062fe1354ae05122802622707b16f08a16d07c16b083175,
0x110b1fe37c2e11472d206c2b76df09228a17703522707b2dd2113b80f33ab0571260101250941230930993ae07506f12904e22506422307422107a21f0e012d0056330181070043b206d04f04200060e14f05112a2da6e01161700115ea24f1730342933183fb0474d20062fe02d07000206f1481750314b1,
0x117416a1f543b2423630460043a90080211b905c0e10032923a100712c28a0e75eb11629122517001117328602d1343f91082b818e4d00123d819b2fc1301054bc0700022030a006f25230001e17503116f08a16d07c16b0834b10ea4ac0fa2df11248a3462d80c34d604c4d406a3fc0693f20092280263b6,
0x11fa1cd1df01610700400060e05112a2b61262b92af1236e101012518a1230f53af3613ad2f42d62992d412912904e3f62163f41ad00012c09305112a12617552e1f50043a943b24236304600802129243f1b905c0e100300700e5eb11628a0e71700110921b417703516f08a16d07c16b0830000983f3172,
0x11592df1121fc0f03b61b71240101236e12b80b92ae03317216a17552e1270954d604c3fc0693f20093b30da2b73af09228a17703512d0052da6e00993ae07506f12904e63300710700402b05d00060e14f05112a52f0251d71a302d1341dd4b81db5e81d95e60fe6321052bb1011cf20309f483158129289,
0x11362d31502ba0982ae0334d604c3fe0633f200909228a02d11d12a52f09911e0750a763300700060e14f0511736e30122fc0724d11083d413c2b42263f82863f200909228a09903b3fb08d00060e14f02c1730712b66e20122fc0724d11083d413c3f80e92b42bf10531010321007000220309f06f252483,
0x100206f0712b92943cf0be2bb1363b51102af1502de0302dc0312f600d2d201d17416a3fe0633fc0694ca02c3f200922802609228a22707b02d11d1736e312a52f0993ae07506f22506422307422107a21f0e063300700060e14f0515300064d30472fe02d3fa0343d60bf2b66e207000206f25217501d2df,
0x122107a21f0e009900863300700060e14f1756e408b0040175eb0ee29525a0090de39112e10413429224b02c2cf10700400060e2af2b92bb2bc2b64490d702800f02711c3940cc10500c10700402b03800060e2af2bc2b602c2cf0062fe0674d30474ae0513fa3202da0e12b71ac2b41e13b01982d9287070,
0x12b64492bd2972ba18f2b818e2ae0be3dd3653da1143d82023ce07106e00207119c3050224d90df4b415e4000412e00ff04c00130201330001e2f600d22802604b03d2d201d4d604c4d406a4ca02c3f200922707b3b80f33ab05712b02b12d00504f00a05153009228a07506f12904e177035225064223074,
0x13b30d94820a204c00104b03d2d20ba4a612f06e00222802607102d4af13522707b2ff0062f600d2ae0333ab0572db3af12904e0750a717703522506422307422107a21f0e04d30474ca02c3f200912b02b12d00504f00a3fa0343d60bf00063214f0980930501732b76e50d420224348b0a33fb1772db3af,
0x12974000aa2bc4492b76e52ba0982b80b92f600d2ae03317216a3fe0633fc0694ca02c3f200922802609228a22707b3b80f33ab05712b02b12d00504f00a1756e40515300993ae07506f12904e22506422307422107a21f0e063300700060e14f04841928b31612401012341d2030d41270951fb15848b0a3,
0x10fb3672670080211b32790e100300700e29433828e55728c3bf28a13a5eb0323d82023d24a03d02373ce07114c2cb30201330001e2fa0f12f80582f600d15109e4d604c4d406a4ce1074cc0924ca02c00014e09306f0b800104d0ff04b03d2e115e2d20ba4b53654a612f06e0020710b33050224d90df3dc,
0x100e2991902250cb5eb03214c00b2273dc22334f2212a614b33914925e1472964b519c3dd0b33050224d90df4000aa2bc4490700022ba0982b80b906f0b814f04821f2531510400750a71770353fe0633fc0690990441df01610700402b0383f21e800060e2b62af09317344a01a0df16b0dd2550db23f36d,
0x107000212d00504f00a17344a06f0b81291532250cb2231382211370990443f200921f0870750b563300710700414f0963d606500060e2b62af0935ea29300914d6e60251dd1ec1db25f1d913e4671c145e0d602800f38708802711c1031d810500c1d71522923a11752e002d1af2e115e00803e228026007,
0x107516815000b14b33914925e14729600014e14c3dc2d01211020731050de38c19738e09902c2cf2bd3dc4b519c2b53d93050224ad1304d90df2fd0124000414d11082260262e00ff3f804522928704c0012d820a05106d2db01f3b33a83fb0474d200604b03d2fe02d3b80f33ab05712b1502d201d17416a,
0x14d90df4000412e00ff04c00104b03d0513b03b80f33ab05712b1500700023020132d201d17416a12d00504f00a17344a06f0b814f04821f2530751691292894d604c0990443f20096330071070040e100300700e00060e2b62af0935ea6e71103b41242dc03112652e3fc06900012c09317512a0513b0040,
0x10320700022d201d17416a12d00504f00a5ea6e717344a06f0b814f0480751691292890990443f200963300700060e2b62af09321b0af2ba1be3920e54b22731020733db2241050de38e0992970c802c2cf2936e62bd3dc00803e2260262991902250cb22915e22334f2212a614c2d04b519c3dd0b3305022,
0x121b14f04817111614d0321050ee00602800060e2b62af5eb1746e801116f02716d02f16b02e3f80363f705a3f50500981b400009217017617417228b04007516815000b14b0b714909c1470a600014e14c1772d10df4000414d80222e00ff3040b304c0013dc2d004b03d0513b03b80f33ab05712b15014d,
0x114917114718b3ce0712f600d4ca05906e0023f301d0710b32d30c312b0e13050222e10412db01f2d90454d904d4010373fb0243f903a0940000990081746e809321b3dc2d014f04807506f15109e14d03263300700060e2b62af5eb3b12141004ce02c1d72b538709911e28a15f29012c17228b1772d1093,
0x120502012d00504f00a0930b814f04812b11d21f25307544412904e1732494d904d4010374d10233f903a0990081020732b91341050de63300710700438e09900060e2b60e017509506f00902d6e900b14b17214917114718b3ce07106e0020710b33dc2d007521a15109e00014e3042f714c1d900b14b172,
0x13fc07e2920f44d70134d501e2911743031313011483d52714b31be4b12e74ac3d92260262250cb22315c22115b14c1d94a612f2f600d1ff2a11fd2631fb26204a0014ca05949128805106c3f301d2291b32b41972bb0af2d30c33b80f33ab05704d1d63050222e10412fd0122d90452db05e3920e538d121,
0x13050222e10412db01f2fd0122d90454d904d4010373fb0244d10233f903a0e100300700e0940005eb3b10930b814f04821f25307506f0990086330071df01610700402b03800060e2b62af17506f6ea1c348a12b3b209520002a1260101231e320315a1251b63b617a48c1c43b41fe2de0302dc0313fe07f,
0x13b109321b14f04807506f09900800060e2b62af1753271ec2920f41dc0252911741db25f1d913e4671c13d527145e0d602800f4ac3d938708802711c1031d82b41d710500c1d715202d6e92260260080212250cb22315c22115b28a13a14c1d94a612f3ce0712f600d4ca0593f301d2291b32d30c312b0e1,
0x100803e2991902930652911743dd0b33d702d3d50723050222ff0062fd0120e100300700e4d904d4d30154d10235eb03200060e2b62af14d0710956eb03e0090f429919029306529117414c2d03dd0b33d702d3d50723050222ff0062fd0124d904d4d30154d10230e100300700e07000209400006f6ea5eb,
0x10503f304417108c36304617311e0980000e10030956eb17532709321b5eb03263300710700402b03800060e2b62af14d07144b5292d938e05106c2b41972020dd38d1213ab05714f04812b11d12904e10232612d00563301810700404f0d838e09900060e2b617224a2d22262d42de2922db1fa02d6ec0f4,
0x10996ed1bb1dc68745e0d602800f38708802711c1031d810500c02d6ec1fb1832da51c29301700518400907829709728d2d922734928b1b82d51422d30772df0ac2dd10e4b317d3db1c94b11c84a92013d12704a71003cf1c622805224d09d24b2813030a93010d32f90d22f708417628b3ff0ca3fd11a3f5,
0x114d0086ee1634b20ac3da0972de4df0514e029602902c2170040172271952920892da0662d80a14ae0b23d60db4ac0c622805224d09d24b28106e0023030a92fe0612fc07d12d00507144b17628b09321b14f04817311e07505f17108c3ff0ca3fa03b3f80361750085eb03263300700060e2b62af14d008,
0x138c19748922b3d60650040172021d02ff0062fd0122b50e92921de10407312b11d4d30154d10233f903a10324538e09902c2cf2bd3a50940001721882250cb06e00200700e12d00504f00a0996ed07144b17532709321b07506f12928915109e22313822113721f2805eb03263300710700400060e2b62af,
0x106f5eb03200060e2b62af14d6ef2cf02d1af2bd3a500700e1721d11753275eb3b109321b10700400060e2b62af0090985310512da1d622802604c0012271be04b1114b21312de2523020132d94c24d632548f0ab4ad2712bb0af3d41740514133920e61ff13f29054a1fd3451fb47a29602948209f4af2b5,
0x10000996f01772d13dc2d012d00504f00a14d6ef1753275eb3b109321b14f04821f25307506f12928963300710700400060e2b62af28c28b17311e17108c00060e0921741760996f02dc3dc2fe2992693040f817628b37014e17311e40011b17114c06e0020e10030985310086ee07144b17532709321b075,
0x10ff22802604c0012271be04b1114b21312de2523020134d632548f0ab22548622334f2212a62bb0af0514134b53653920e61ff13f1fd1591fb15806e00229602948209f0710b30040173b80f32021d03050222921de10407312b11d29803e4d904d10324538e09902c2cf0095312bd3a500700e1721b4094,
0x100060e2b617224a2922d42de2db2261fa0506f300f0290d702710f00002a46d02c3952bc6f208810532a10313900010628a3876f103317216a3f23b200014e2ae17400809844c2ce28b02129803e00700e5eb03214c1d93050222f600d4d904d4ca05909400007521a09300900014e0080983f23b215e2e0,
0x10523030a93010d32fe06124d09d24b28117601116f02716d02f16b02e17311e3ff0ca3fd11a3fa03b3f80363f705a3f50503f304417108c12d00509844c2af28c14f04807506f12904e63300710700400060e2b61740086f40a048a0fd2020dd04a00114f04804d52b2d94d612b02b12d00563301804f26d,
0x10482fe32407505f1730f23f80363f705a3f50503f304417114c00060e17400902c0996f520d12b32f1231cd3aa06c0506f31fb1832d30772df0ac2dd10e2da0662271954a71004b317d4b11c84ae1c70700022d514206f0db4a94273d708929321702d1963876f128b02100700e5eb0322f708414c2d1228,
0x11523940cc10500c1df01610700402b0ae00060e2ae17400902c6f60f42915002970c80750b50e10035eb0280070540000092fc14d3032923b30093f316a0921b400017409817221c1c63ce1b807000228a07806f0db3630463d70890e10032932175eb0322f708414c2d117601116f02716d02f16b02e14f,
0x12d336f2aa2962243da11406e00207102d0df11f3d606536b1602923b33020134d63251dc0252bb31c0e100300700e02600f1db1bd1d929e5eb0320290d746d6f214c1d93050222bd0aa2ff0062fd0122f600d4d904d4010374d30154d10234ca0590940000930093f303317221c0996f514f04807506f1d7,
0x10082d920f0006322b61752d31720923b40154d20060940002fe2ca07506f0930090990082d31ba0002ae17514d2932f73f26f70881031390001061043875321391020881050de38619602c6f60086f42af28c10700400060e2b617428d0e83f42462b12ee4cd0584614732f928328d1f73641890da01a0dd,
0x14cb00d0930092f76f73f36f809900800700e17428d2af28c5eb0323d606500060e2b614d2936f931f3ab05712b1362ba3203fb0474d20062fe02d0700022de03006f0b83fe0630923b42d201d17303312d00517428d2af28c07521a12904e63300714f09600060e2b60063d73f36f83ac12b0e12db05e099,
0x10f91ff13f1fd1591fb1584891fc4820a204c00104b03d3ab0570513b012904e20502012d00504f1fd0006322ae1752912d30932d812a6fb1f32260264a612f2291b306e0020710722fd0122f600d4d10234ca05909400021f25307506f0930090990082d31ba0002ae1752202222243d53f26fa059094000,
0x122820812a6fb2d90453f91084d00122fc3b307000230201306f0b84d604c2de3152950fb0923b436c16b2d201d1730330de01a3f26fa0dd0e40db10a3d417436a0eb2900f40e10032936f917428d2af28c14f0481510402250cb2231382211370750b55eb03263300700060e2b600914d6fc02a20147b203,
0x114c3f36fe00104b03d04d0ff3b80f33ab0570513b012904e12d00504f49d0006321752d30932e012a32800b14940e14740d2290514af0672ff0064d30470700023fa01f17428d06f0b814f04807516915109e2da0e163300700060e2b614c09314a12b6fd0064d30472fe0673fa3204ae0512da0e12bb136,
0x121f25307506f63300700060e2b60cd1d93050222f600d4d904d4ca0590940000930090990083f36fe17428d14f04800060e2b614c6ff38c3d60762da0e122840f14a6fd12a3282e10414010df4d80223041d92f600d4ca02c0923b42d201d17303317428d2af28c14f04807506f15109e63300700060e2b6,
0x14001755330062fe0674d30474ae0513fa3202da0e12bb13612a3282e10412280264010df2271f34d80224a61013042ce0700022de0302f600d06f0b83fe0634ca02c0923b43cf13a2d201d17303328b02129803e00700e3f23b20096fc2231382211375eb0320990082250cb14c6ff17428d2af28c14f048,
0x12803fe0633fc0694cc0923f41ad0990444ca02c3f20095eb03210700400060e09314d0085341ac2b92942b41e13b51103b019805002b02d11d2bb1362d928722820812a3280700022de0302dc0312d201d2b60cd06f0b814f04807516915109e3fe0633fc0693f200963301804f49d2e104100060e09314d,
0x132c4af06710401b2ff0061012140ff2441032494d30473891c002c3982bd0aa2ba0982b80b93fa0342b00e82ae44c1720111755334010df4d80221710e73042ce28b02129803e2250cb0700022f80582f600d16f08a16d07c16b08300700e2b60cd06f0b814f04807516912904e17703522313822113721f,
0x100302d1af0085342b60cd06f0b814f0480750a74d604c3f20095eb0321df01610700402b05d00060e09314d17370100f0270ad0290d73875323940cc10500c2bd0aa02d1af2ae03317216a0085341755330990443f200910700402b05d00060e09314d40070034c2d54e64a849e2280263d13bf2271f428d,
0x116a12d0051737014007002b60cd06f0b814f04807516912904e15109e0990443f20095eb03263300700060e09314d3b535d4641bc2b50e91dc0253f91081db25f1d913e4d001245e0d62fc3b32900f402800f2930650270ad3d702d3875322ff00610500c1d71524d30473fa0340700023020132ae0330e1,
0x10df4d80223041d90700022de0302dc0312f600d2d201d14d3b52b60cd06f0b814f04807516915109e3fe0633fc0694ca02c3f200963300700060e09317544d3192db01f04b03d3fb0473ab0574d200612b2082fe51d22915e14b33914925e1472964b519c3dd0b33050224d90df2e02e00700022d201d174,
0x102212b1504d30473041d93fa0342b22dd2d22e92f600d2ae03312d00504f00a14d3b52b60cd14f04817216a12904e1756283f62160990444ca02c3f200963300710700400060e09324d44e00b14b40f14940e14740d2292872d81983b11e12b51ac2b92943b511005002b02d11d2bb13612a3282e1041401,
0x122811912d00524d44e17544d2b60cd06f0b814f04807516912904e0990443f200963300700060e0932d304d7020c40264cf38f07328a41910531010321012401012341d2030d41270951fb1582b50e948b0a33b30d94820a23f910804c0010511474d035404b03d2e05993b80f32d83ac3ab0572db2a94d8,
0x117216a22811912d00504f00a04d70224d44e17544d14d3b52b60cd06f0b814f04807516912904e15109e4d604c4d406a4cc0920990443f200963300700060e0932d37035fd12341d28b3162030d448b0a33b30d92db0511fb1584af0674820a22ff0063ab0574d304712b1503fa0340700022ae03317216a,
0x170324d44e17544d14d3b506f0b814f04807516915109e4ca02c63300700060e09328e1e714600b3da2731492db4b31443d819b2df1124b10ea3b610b2dd2111260101250941230933b206d2db05105000114b51e4af06704b03d2ff0063ab0574d304712b1503fa03407000230201330001e2f80582ae033,
0x104807506f00060e2292d20985351b306e00217421c0714402ff0061730342fd0124d30153fb0244d102309400009925409328e2b60cd1772d114f04807506f00060e2292d214c44f28e09228b17311e17108c17500800060e17609925400b14b17214917114718b3ce1014a70ba0700022f600d2281192d3,
0x13fa03b3f705a3f50503f30441762545eb03209853514c44f2b60cd12904e12d00563301810700404f0d800060e2292d20717040f42930652911743d702d3d50720083b20700023f301d06f1b31741882ff0061730342fd0120e100300700e4d30153fb0244d10235eb03209400014c44f09328e2b60cd14f,
0x13b20bb04a00104d52b2d94d512b02b0513ad2da0664ae1c73d708929301700907800518428b1b82df0ac2970972dd10e29518d2d72642d514228d2d93cf1c64b317d3db1c94b11c83d92724ab2fb4a92013d12703630462f708414909c1470a63030a93010d32fe0612fb1762f90d20e10033ff0ca3fd11a,
0x10e100300700e17311e3fa03b3f80361762545eb03206e00207170409853514c44f2b60cd14f04807506f12d00563301810700404f0d84a70ba00060e2292d228f01b0ff12310554b1011df1031223924993905ab38f2ad02c24c2bb1782b922c48f17b48d2353b610b3b412412601012509412309320252a,
0x112d00504f00a2da0662920892d228f0930b814f04812904e0950154d20065eb0326330074ae0b23d60db00060e22914d06f2ff53609f4830fc2020dd04c00122734904b4482ae38d12b11d28b0210513ad02c2170090c92da0662920892d80a12901e54ae0b23d60db4ac0c63d41132fe0612fc07d24b281,
0x128a2da3aa04d7050101251b71271241232933b70b03b50fe2df0ac2dd10e4b31634b12fd3da0973d818d29602904c00129408b0040700514e00032410090c92d80a12901e504b03d4ac0c63d41133ab0573030a93010d32fc07d12b11d3ff0ca3fd11a3f803617625402c2170980001b905c0e100300700e,
0x104f00a2ff5362d228f0930b814f04807506f12904e0040175eb03263300729208900060e22914d06f0083d712a7070343fb4e600700e2b60cd09911e12904e0750a75eb03200060e22914d0082d517370602a2030d42011ee1ff13f1fd1591fb1582b60cd20502063301804f04248b0a34820a200060e2d3,
0x100402b05d29208900060e22914d06f0083d770807f4d70133031314b31443ff03000022906f0951752de3b641f0981881737062d43f23ad45d3052031263961753174b515d3b11992d80c32df21324958f2e114705000104d7052db05128b0214d339404b03d4af1353b80f33ab05729602900700e12d005,
0x12db05e2e104117424f1730344010373fb0240940002d228f2b60cd0930b814f04863300700060e2295ea06f29209870929d46b1451dc44502800f1d952502742d2bb13610500c2de3b609400017444c0992172960292af15002d11d12a7072d228f2b60cd0930b814f0480040175eb0326330071df016107,
0x113612a0c32e10412db01f2d920f28a0784010373fb0242de3b617439d2910c93630460087083d60651770350940002927090e100309970a2ff5362d228f2b60cd0930b814f0485eb03263300702b05d00060e22914d06f70b0611762543fa03b00060e2fe09970a24c02d11d2bb13612a0c32de3b62d920f,
0x15374a607707000206f70b2d228f09328e07506f00060e22914d70c0f400803e2991902930652911743dd0b33d702d3d50723050222ff0062fd0120e100300700e4d904d4d30154d10235eb03200014d07109553700f02926a02735c2b41e145e2604653403b01981dc4451d952505002b02d11d2af1502bb,
0x12dd1103b42942b81ac2b41e13b019805002b02d11d2bb13612a0c32e10412de3b62d920f06e0022db05e17421c0714402ff0061730342fd0124010374d30153fb0244d10230940000992541772d114d70c2d228f09328e2b60cd14f04807506f63300700060e2294500843f30441762540980002f6100095,
0x104821f25307506f12904e15109e63300700060e09853800b14b40f14940e14740d12a0c32d201d3f20594cb00d2e10412d90452f71d92db05e17421c3050221730344d904d4010373fb0243f903a09400022945009328e2b60cd14f04815109e63300700060e09814c70d01e4d407e3011483fd0314b10ea,
0x10013f301d05106c2d30c304d1d62930652e10412d90452db05e3d72b51741882ff0061730342fd0124ae1f406e0020e100300700e4010374d30153fb0244d10233f903a2260260715372231382211375eb0320940002250cb3b80f33ab05720502012d00504f00a12b20814c70d22945009328e2b60cd14f,
0x15ea53905224d09d17625409853822945000060e4511b61240103b41fe1270952dc0313b31c33fc07e48a0d44d501e20202a3012022013481231e33d933848e1113b617a2950fb2de03036c16b3fe07f0de01a4d70130dd1da0db21d3033b33692682900f42970c81ff2a11fd2631fb2620083b249128804a,
0x117445400909228b17770f17345317108c3f304417500800009929000b14d53c14f53b15104007505f09803514b0b714909c1470a600017770f5395eb03200014d53c5395eb20500020170e53809911e60f10200017345304860f30900014f53b45160f36f00020353a45160f5c300012b45245160f019000,
0x126200049071301012d53e12b45212904e1273331254601233be0003b871229009821c1750a517310260e00763202000020571129009821c1750a517310260e00763200500012d53e29009821c1750a517310260e00763200a00004f71029009821c1750a517310260e00700063353d21c099290173453000,
0x10453f97151744540002d971754009503700040171654009503a0003f971505e09353f0992901734530002db71400009353f0992900000945400224d90df4000413041d92e03282f600d2d201d63353d17445414d53c14f53b12b4524ca02c3f200900009353f02a20571120170e20353a1ff2a11fd2631fb,
0x14c00507192d371812d53e20353a12904e00071a2882e15414907133b871204f7100000507190c32e15412d97172db71463353d12b4520002d37180414017161744540002e1541
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  size_of_unsat2 3 5 f_3 rows_3 (by decide) unsat_3

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_4 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_4_2_1]; exact lower_3)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_2_2_1]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 9 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨2, by omega⟩
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_1_2_0]; exact lower_2) (by rw [eq_1_2_1]; exact lower_4)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 5 => (21 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    9 (by rw [eq_0_2_1]; exact lower_1)

end PEqualNP.Outside.V_meta_125671__k10

theorem PEqualNP.Outside.V_meta_125671__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6944656180525858816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6944656180525858816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125671__k10.upper, PEqualNP.Outside.V_meta_125671__k10.lower_0⟩
