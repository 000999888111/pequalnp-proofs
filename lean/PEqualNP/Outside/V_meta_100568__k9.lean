import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100568__k9
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282061496063241557926268473335349248 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (0xffccf000aa000000 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (0xfac0f000 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (0xf8c0 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (0xe8 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 6 → Bool) : Bool := (0xffccf0c0aa000000 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 5 → Bool) : Bool := (0xf0c0a000 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 4 → Bool) : Bool := (0xfca0 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 3 → Bool) : Bool := (0xe0 : ℕ).testBit (tableIndex x)
def f_9 (x : Fin 3 → Bool) : Bool := (0xec : ℕ).testBit (tableIndex x)
def f_10 (x : Fin 5 → Bool) : Bool := (0xffcca000 : ℕ).testBit (tableIndex x)
def f_11 (x : Fin 4 → Bool) : Bool := (0xfac0 : ℕ).testBit (tableIndex x)
def f_12 (x : Fin 3 → Bool) : Bool := (0xc8 : ℕ).testBit (tableIndex x)
def f_13 (x : Fin 3 → Bool) : Bool := (0xf8 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [13, 14]⟩], 15⟩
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

theorem upper : HasCircuitSize 7 f_0 9 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem eq_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_0_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_0_1 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem eq_3_0_1 : (fun x : Fin 3 → Bool => f_3 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem eq_5_1_0 : (fun x : Fin 5 → Bool => f_5 (insertBit ⟨1, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem eq_5_1_1 : (fun x : Fin 5 → Bool => f_5 (insertBit ⟨1, by omega⟩ true x)) = f_10 := by
  funext x
  revert x
  decide +kernel
theorem eq_6_2_1 : (fun x : Fin 4 → Bool => f_6 (insertBit ⟨2, by omega⟩ true x)) = f_7 := by
  funext x
  revert x
  decide +kernel
theorem eq_7_0_0 : (fun x : Fin 3 → Bool => f_7 (insertBit ⟨0, by omega⟩ false x)) = f_8 := by
  funext x
  revert x
  decide +kernel
theorem eq_7_0_1 : (fun x : Fin 3 → Bool => f_7 (insertBit ⟨0, by omega⟩ true x)) = f_9 := by
  funext x
  revert x
  decide +kernel
theorem eq_10_0_1 : (fun x : Fin 4 → Bool => f_10 (insertBit ⟨0, by omega⟩ true x)) = f_11 := by
  funext x
  revert x
  decide +kernel
theorem eq_11_0_0 : (fun x : Fin 3 → Bool => f_11 (insertBit ⟨0, by omega⟩ false x)) = f_12 := by
  funext x
  revert x
  decide +kernel
theorem eq_11_0_1 : (fun x : Fin 3 → Bool => f_11 (insertBit ⟨0, by omega⟩ true x)) = f_13 := by
  funext x
  revert x
  decide +kernel

def rows_13 : List ℕ := [0,1,2,3,4,5,6,7]
def F_13 : List (List ℕ) := enc2 3 1 (rowFun 3 f_13) rows_13
def c_Kw_13 : List Nat := [
0x101b00000000000000901a00000000000000000000000000000000000000000000000000000000000001901800001700000000000001600000000000001500000000000000000000000000000000000000000000000000000000000000000000000000000001400000000000001300001201101000f003008,
0x100000000000000000000000000002900000002802702602502402302202102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000001f00000000000000001e01d00000000000000000000001c,
0x100000003100b00000000000003002f02e00002d00002c02b00000000002a000
]
noncomputable def c_K_13 : List Nat := unpack 12 c_Kw_13
def c_P_13 : List Nat := [
0x102d18b00000007303f03402c18b00000007303d03302b18b00000007903202a18b00000004100502900700400018b0000281580010000b200d0190ab0030000070040261580010000b00310241580010000af00c0221580010000ad00b0201580010000ab00301f15702515502315302115b027000158001,
0x10ab0030070040b200d0af00c00007200600203f01103d03003b00a0e200800803707600e0790320ab00304100500007207403800203d01303b0120e701c0e501a03f03600400700301e1210160410050af00c0ad00b0070040b003100007700803702f18b00000000807703f03602e18b00000007503f035,
0x100700400503d00000804000204100503f03c03d03b00003a03f0090b200d12303a00000303e01b0ad00b11c03900000503d03407200600003f03c03307200600003d03b01707200600012303a01407200600011c03900203d01003b00a0e200800800700300900501d03f03512301811e015074038041005,
0x10080ab0030e304100804000004200f03a03f0000e304100700303e
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_13 : ¬ FormulaSat F_13 :=
  checkW_sound F_13 c_K_13 12 c_P_13 (by decide +kernel)
theorem lower_13 : ∀ t : ℕ, HasCircuitSize 3 f_13 t → 2 ≤ t :=
  size_of_unsat2 3 1 f_13 rows_13 (by decide) unsat_13

def rows_12 : List ℕ := [0,1,2,3,4,5,6,7]
def F_12 : List (List ℕ) := enc2 3 1 (rowFun 3 f_12) rows_12
def c_Kw_12 : List Nat := [
0x100000000000000000701800000000000000000000000000000000000000001700001601500000000000000000001400000000000001300000000000001200000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000001000f00e00a006005,
0x102a00000000000002900002800000000000002702602502402302202102001f00000000000000000000000000000000000000000000000001e01d00000000000001c00000000000000000000000000000000000000000000000000000000000001b00000000000000001a000000000000000000000000019,
0x100000003103000000000000000002f02e02d00000002c02b000000000
]
noncomputable def c_K_12 : List Nat := unpack 12 c_Kw_12
def c_P_12 : List Nat := [
0x102c18b00100000807503d03502b18b00100007900b02a18b00100004100702900700300018b0010281580000000b600a0271580000000b50340170ab0020000070030251580000000b00330231580000000af0320211580000000ad03101f1580000000ab00201e15702415502215302015b026000158000,
0x101903f03711e0120410070b600a0070030ab0020af03200007503900503d00e03b00d04100700003e0e300c00503f00f03d03003b02f0e200600800400301a12101307600900501b0750140410070ab0020070030b003307900b0b503400007212503802e18b00100007503f03702d18b00100007303f036,
0x100804000004100400503d00700300303e00000804000c03f03c0000e303f01d0b600a12703b00000303e0180ad03111c03a00000503d03607200800003f03c01607200800012703b01107200800011c03a01507600912503807503907900b00007200801003a0050ee01c03d0350020040090060e300c005,
0x10060ab0020e303f
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_12 : ¬ FormulaSat F_12 :=
  checkW_sound F_12 c_K_12 12 c_P_12 (by decide +kernel)
theorem lower_12 : ∀ t : ℕ, HasCircuitSize 3 f_12 t → 2 ≤ t :=
  size_of_unsat2 3 1 f_12 rows_12 (by decide) unsat_12

theorem lower_11 : ∀ t : ℕ, HasCircuitSize 4 f_11 t → 4 ≤ t :=
  size_ge_add_two_of_restrict f_11 ⟨0, by omega⟩
    ⟨(fun k : Fin 3 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    2 (by rw [eq_11_0_0]; exact lower_12) (by rw [eq_11_0_1]; exact lower_13)
theorem lower_10 : ∀ t : ℕ, HasCircuitSize 5 f_10 t → 5 ≤ t :=
  size_ge_add_one_of_restrict f_10 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq_10_0_1]; exact lower_11)
def rows_9 : List ℕ := [0,1,2,3,4,5,6,7]
def F_9 : List (List ℕ) := enc2 3 1 (rowFun 3 f_9) rows_9
def c_Kw_9 : List Nat := [
0x101900000000000000701800000000000000000000000000000000000000000000000001700000001600000000000000000000001500001400000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200001101000f00e006005,
0x100000000000000000002602502400000000000002302202100002001f01e01d00000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000000001b00000000000000000000000000000000000000000000000000000000000000a00000000000000001a,
0x100000002e02d00000000000000002c02b02a000000029028000000000027000
]
noncomputable def c_K_9 : List Nat := unpack 12 c_Kw_9
def c_P_9 : List Nat := [
0x118b00100007303f03202918b00100000807503d03102818b00100007903002718b00100004100702600700300018b0010251580000000b402f0170ab0020000070030231580000000b302e0211580000000ae00b01f1580000000ad00a01d1580000000ab00201c15b02215702015301e155024000158000,
0x10040090060e300c00301b03f0331250160410070ad00a0070030ab0020b402f00007503500503d00f03b00e04100700003e0e300c00503f01003d02d03b02c0e200600800400501a00300912201511f01407600d0790300ae00b0b302e0070030ab00204100700007207403402b18b00100007503f03302a,
0x10060ab0020e303b00803c00003d00400303a00700300503900000803c00c03f0380000e303b0090ae00b11f03700000303a0190ad00a11c03600000503903207200800003f03801307200800011f03701207200800011c03603407503500007200801103a0050e501803d031004
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_9 : ¬ FormulaSat F_9 :=
  checkW_sound F_9 c_K_9 12 c_P_9 (by decide +kernel)
theorem lower_9 : ∀ t : ℕ, HasCircuitSize 3 f_9 t → 2 ≤ t :=
  size_of_unsat2 3 1 f_9 rows_9 (by decide) unsat_9

def rows_8 : List ℕ := [0,1,2,3,4,5,6,7]
def F_8 : List (List ℕ) := enc2 3 1 (rowFun 3 f_8) rows_8
def c_Kw_8 : List Nat := [
0x100000000000000000901800000000000000000000000000000000000000001700000001600000001500000000000000000000000001400000000000001300000000000000000000000000000000001200000001100000000000000000000000000000000000000000000000000000001000f00e00d003008,
0x102b00000000000002a00002902800002702600000000002502402302202102000000000000000000000000000000000000000000000000001f01e00000000000000000000001d01c00000000000001b00000000000000000000000000000000000000000000000000001a000000000000000000000000019,
0x100000003200a00000000000003103002f00002e00002d02c000000000
]
noncomputable def c_K_8 : List Nat := unpack 12 c_Kw_8
def c_P_8 : List Nat := [
0x103702d18b00100007303d03602c18b00100007903502b18b00100004100502a00700400018b0010291580000000b600b0170ab0030000070040271580000000b400a0261580000000b30340241580000000af0330221580000000ad0320201580000000ab00301f15702515502315302115b028000158000,
0x10af03300007200600203f00f03d03103b0090e200800803a07600c0790350ab00304100500007207403b00203b01103d0100ee01d0ec01b03f03900200700501a1220140410050b600b0b400a0070040b303400007700803a03018b00100000807703f03902f18b00100007503f03802e18b00100007303f,
0x104300204100503f03f03d03e00003a04201e0b600b12703d0000030410180ad03211c03c00000504003707200600003f03f03607200600003d03e01607200600012703d01207200600011c03c00203d00e03b0090e200800800700301c00501903f03812501511e01307403b0410050ab0030070040b400a,
0x10080ab0030e304400804300004500d03a0420000e3044007005040007004003041000008
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_8 : ¬ FormulaSat F_8 :=
  checkW_sound F_8 c_K_8 12 c_P_8 (by decide +kernel)
theorem lower_8 : ∀ t : ℕ, HasCircuitSize 3 f_8 t → 2 ≤ t :=
  size_of_unsat2 3 1 f_8 rows_8 (by decide) unsat_8

theorem lower_7 : ∀ t : ℕ, HasCircuitSize 4 f_7 t → 4 ≤ t :=
  size_ge_add_two_of_restrict f_7 ⟨0, by omega⟩
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    2 (by rw [eq_7_0_0]; exact lower_8) (by rw [eq_7_0_1]; exact lower_9)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 5 ≤ t :=
  size_ge_add_one_of_restrict f_6 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq_6_2_1]; exact lower_7)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 6 f_5 t → 7 ≤ t :=
  size_ge_add_two_of_restrict f_5 ⟨1, by omega⟩
    ⟨(fun k : Fin 5 => (18 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (13 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (13 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_5_1_0]; exact lower_6) (by rw [eq_5_1_1]; exact lower_10)
def rows_4 : List ℕ := [0,1,2,3,4,5,6,7]
def F_4 : List (List ℕ) := enc2 3 3 (rowFun 3 f_4) rows_4
def c_Kw_4 : List Nat := [
0x10000000430000000000750420000000000000a60000000000a500007407307200000000000005a0000000000000000000590000000a40580570560000000000000000000000410000000a30a20000000a10000000a009f07100000007000000000000003700009e05505406f01403600200801300a019012,
0x10000000000000ae0ad0000000ac00000005b00000000000000000000001a0000000790000ab00000001f00007800000000000007700002c0000000000aa0000a901507600000000000000003a00000002b00000000000003900000000002a0000000a80290380280270260000a7000000000000000000000,
0x102d0000000000000000000000000000c10c00bf0000be0bd00000007c0000bc07b0000bb0000000000000ba0000000000b900007a0000000000b80000000000000000b70000000000000000b60000b50b40b30000000000000000000000000000000b20000000b10000000000b00000000000000af000000,
0x10c907e00000000000000000000000003c00000000000005d03b0c800000000000004600000005c0000000000000000000000220000000000000c70000000210000000000c600000007d0000000000c50000000000000200000000c40000000000450000000000000c30000000440000000000000000c2000,
0x10d80000d707f0000000000000d60600000000000000000000000d505f00000000000005e0d40000d30000000d20d10000000000000000000000000000000000000000000000000000470d00000000000000000000cf0ce0000cd0000000cc00000000000003d0000000000000cb0000ca000000000000000,
0x10e30000000850000000e200000000002301b00000000000008402f06200000000000000000008302e06100000000000b0e10000820e004a0000000df0000000000de0000000000000000000000000000000000dd0490dc0000000000000db0000810480000000000000da0d9000000000080000000000000,
0x10f80f70000000f603e01604b0000000f50f40000f30000000000f20000000000000f10000000000f00000000000ef0ee0000000ed0ec0000000eb0ea0000000e90890e80e70e60e50000000000000000000640630000000000880000000000330240e4000000087000000000032031000000000000086030,
0x110f00000000010e00010d09200000010c10b10a00000000000010900000000000000000000001c10810710610510400000000000010310200010100000000000000000003f06906806709109008f08e10000000000000000008d08c08b0000000660ff06508a00c0000000fe04c0fd0fc0fb0000000fa0f9,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011211100000000000000000000000000000000000000000006a000000000000000000000000000000000000000000110,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000
]
noncomputable def c_K_4 : List Nat := unpack 12 c_Kw_4
def c_P_4 : List Nat := [
0x101c0001c80050eb30c01c0001c70100e930c01c0001c500f08830c01c0001c30040fc3c300200014d0920fb3c30020000cd0030fa3c300200004700c0f33c300200030c01c0e63080e518203a30b0e70060f41a20d330d08838204b0260f51c20e03a20fd0460f93030e83050ea3070ec30f0ee0003c3002,
0x100404700c1cc00d1c70103c30020003a314511200a2430250480090c20010430320450820c71010c51002cf0c62c40c10cb0640c900b38204b1c300404700c0cd0031ce00e1c500f3c30020003a31430930f230c01c0001d004c0f130c01c0001ce00e0f030c01c0001cc00d0ef30c01c0001cb0160ed30c,
0x10010c70270c510c0c309124200a0480090450850430222ca0c42c90c314606e1451121430931490890c900b14b0fe0cb06438204b0cd0031c300404700c1cb0161c800514d0920003a30060010c50260c309124200a0480090430310450830c71022cd0c52c60c20cb0640c900b38204b1430930cd0031c3,
0x10a80071270b41250b31230b20a70570a50560a30552a20d12220d03a300612b0170ab0080001a30280231140131270c01250bf1230be12b0170001282b011306e1491071471061451051431040ca10814d0923c30023a300600014a0000f83a300600012b0170f73a30060000ab0080f63a300600002701d,
0x11261240a80291160de02803e2300a63a30060001911b11290a911503e0a80071281130a70740a50720a30712b10dd22d0da2290d70240180231141b10ab1ad0aa1a90a902910f2510e424d0e32490841a20a704801b3a30060ab00802701d1d004c1cc00d1c80053c300214a0000002430cb03f03e128013,
0x114a00002701d1ce00e1c80050000c91830431280a80280a31170070a30420a50410a707322e04822c04722807e0220180291160a91150250d21250ba12707912307b2a20b52ac0bb2a80b82ae0bd0ab00802701d0001831a21891a918d1ad18f1af1911b112906a0070a710b0a510a0a31090ab008000122,
0x138300b0c80010cb03f0c30250c50260c70270cd00300024300808309401208509e08307000008808620804d03818403b2450600040112c404300903c0030451a405e20807020403620305302401808201202304808711008506922f04222405800704a08901538300b18801424801a1ae0212ce0321c500f,
0x124e0231ac0202cc03118c01e24c0301a801f2c802218801424801a1a302c2c30491820370c80010cb03f0c30250c50260c70271c701014a00002701d0cd0031c30041c80051cc00d1ce00e1d004c0002430430a80280a51180351070ad1050ac2820c700401100304510306520305318203700704a10903d,
0x10060ab0080cd00314a0001c30041c80051cc00d1ce00e1d004c0002430430a802811901100507d00304520606f20305408401208309400903c20804d1870392470612c60441a605f02401802304708711122d04122605900704a08901538300b12906a1b005b2d006319005a2500621ae0212ce03218e019,
0x102c2c30490ab00814a0001c30040002430430a811a01312709012508f12308e0a60070a51180a311712906a1b005b2d006319005a2500621ae0212ce03218e01924e0231ac0202cc03118c01e24c0301a801f2c802218801424801a1a302c2c30491820370c80010cb03f0c30250c50260c702712b0173a3,
0x118c01e1a801f1880141a302c2d00632500622ce03224e0232cc03124c0302c802224801a2c304904200904910d1820370c80010cb03f0450df0c70270c50260c302512b0173a300614a0001d004c1ce00e1cc00d1c80051c300404700c0cd00300014824311b0070a70570a50560a305522205d0281191a3,
0x10173c30020002420a90330141890a40c800122907f0c30780c50771a801f0c707524e02324c0302c802224801a02803e1280131270681250671230660cd00314a0001ce00e1cc00d1c80053a300612b0170000ca0a904311c0131270681250671230660a811a12906a1b005b19005a1ae02118e0191ac020,
0x100504700c1c300400024202904e0070a70570a50560a30550ab0080000a822311d0281820a30c800122205d0c702b0c502a0c30291a302c24b02f24702e24502d2c308104400904311c02803e1280131270681250671230660cb01b04900a0cd00314a0001cb0161c70101c500f1c300404700c3a300612b,
0x100503b20f04020403608201208504f00903c08709f00018918d18f00608818418620911e0110030cd00507d20d0a220606f00018d00618600808504f0070a70740a50720a307122d0db22907f1ac0201a801f2cc0312c80220420090450812c202c1a205d04900a22311d0a90330ab00814a0001cc00d1c8,
0x10b618411e18711f18801424801a18c01e24c03018e01924e02308901538300b14a0001c500f1ce00e1cc00d1c80050000430c90062091290250950441a60d52c70612a60b724603914a0001c70100000430c912902518711f08c10603500905c10508b10308a20309d10903d000182382087050011003046,
0x102300903c18801424801a12909520804d08901538300b1c500f14a0001c80051ce00e0000a80430c90060860250a31210070a30420a50410a707322e04822c04722807e1a801f2c80221ac0202cc0311ae0212ce0320ab00814a0001ce00e1cc00d1c80050000a80430231200432c50601a40d42440382a4,
0x10cb01b04900a0a903302904e1cb01614a0001c701012b0173a30060ab00802701d0cd0031ce00e1cc00d1c80053c30021c300400024204303401312709012508f12308e12b0173a30060000281280a706b03b00401118503800304624506020f0402040362c40430820121a405e08506922405818e01924e,
0x120f04018b07608201224b0e208504f2ca07c1870391aa0d92470612aa0b92c60441260131a605f12508d1230ff2260590a40070a706b0a312112909502401802312000903c20804d08705010903d08901500703a18e01918c01e18801438300b1830280c80010c30780c50770c707524e02324c03024801a,
0x100c14a0003c30021c500f1c701000024218f0830960070a70a50a50590a305822b0d822705f22505e0a90331a50432c50821a70442c70831ab07c2cb08504400904303404900a0ab00814a0001cb0161c300404700c1c70101c500f00024202506c0351070b01050ae28b0cb2870c8004011003046103065,
0x102201802506c02904e14a0001cc00d1ce00e02701d0cd0031cb0161c300404700c3c30021c500f1c70100002420a309701100304600503b00905c20f04020403620305318503800703a1830280c80010c502a24702e0c302924502d0cb01b0c702b24b02f04400904303404900a0cd0031cb0161c3004047,
0x100404700c3c30021c500f1c701000024218c0980201ad0802cc0862ad07a24d01e18d04f00905c12806920305408401208309618e01924e0872cf0211af04822f0420a903318703900703a08901508705038300b1830280c80010c502a24702e0c302924502d0cb01b0c702b24b02f04400904303404900a,
0x10cd0031cb0161c300404700c3c30021c500f1c701000024200812206b0a600712907a0a50412ac08022c0471ac0202cc08624d01e0a90330c80010c502a24702e0c302924502d0cb01b0c702b24b02f04400904303404900a02201802506c02904e0a30970ab00814a0001cc00d02701d0cd0031cb0161c3,
0x100201124f01900503b10306518f09620403608201208504f0a903318503818703900703a08901510903d08705038300b1830280c80010c502a24702e0c302924502d0cb01b0c702b24b02f04400904303404900a02201802506c02904e0a309718c09814a00012b0171c80053a30060ab0081ce00e02701d,
0x11830280c80010c702b0c502a0c302924b02f24702e24502d0440090430340cb01b04900a0cd0031cb0161c70101c500f04700c3c300214a0001c30040002420240d62a90791a801f1260132c80e112508d2490140a40071890c90a706b2890af1290bc12307b1060352ae0dc1050b11ae02128c0ce2ce087,
0x109a0372420240c80510001821270891480990003830520010cd0030c71250cb1260c31230c51240000c805111b24202400014809903f2420240000cb1260272420240000c71250262420240000c51240252420240000c31230120850a00830a120a0cc20d0cf00812218c09808705008901518b07638300b,
0x108709c00020812d03510708c10508b10308a10912938305200906d00008709c0a80c805124912a00018912c09424202400906d00008312b0841c800504809a00024912a03d38305200010912901538305200008909b04a38305200000712810e04809a0c805100000906d1031480993c30020c8051000048,
0x104518212720313000213100013201100712800906d00512f00000213105408412e0002031300ca18912c20812d00000512f01208909b08312b08709c00008412e04d08909b
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW_sound F_4 c_K_4 12 c_P_4 (by decide +kernel)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 4 ≤ t :=
  size_of_unsat2 3 3 f_4 rows_4 (by decide) unsat_4

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_ge_add_one_of_restrict f_3 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 3 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq_3_0_1]; exact lower_4)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_1]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_1_0_1]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t :=
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (38 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (25 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (25 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_0_0_0]; exact lower_1) (by rw [eq_0_0_1]; exact lower_5)

end PEqualNP.Outside.V_meta_100568__k9

theorem PEqualNP.Outside.V_meta_100568__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063241557926268473335349248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061496063241557926268473335349248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100568__k9.upper, PEqualNP.Outside.V_meta_100568__k9.lower_0⟩
