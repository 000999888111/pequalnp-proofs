import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100953__k9
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282362880302170531607435652838195200 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (0xfffafff0c8c80000 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (0xfcfc8800 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (0xeea0 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (0xa8 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 3 → Bool) : Bool := (0xf8 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 5 → Bool) : Bool := (0xfffcaa00 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 4 → Bool) : Bool := (0xfca0 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 3 → Bool) : Bool := (0xe0 : ℕ).testBit (tableIndex x)
def f_9 (x : Fin 3 → Bool) : Bool := (0xec : ℕ).testBit (tableIndex x)
def f_10 (x : Fin 6 → Bool) : Bool := (0xfffafff0ffc80000 : ℕ).testBit (tableIndex x)
def f_11 (x : Fin 5 → Bool) : Bool := (0xfffcfa00 : ℕ).testBit (tableIndex x)
def f_12 (x : Fin 4 → Bool) : Bool := (0xfec0 : ℕ).testBit (tableIndex x)
def f_13 (x : Fin 3 → Bool) : Bool := (0xe8 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩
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
theorem eq_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_10 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_0_0 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_0_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_0_1 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem eq_3_1_0 : (fun x : Fin 3 → Bool => f_3 (insertBit ⟨1, by omega⟩ false x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem eq_3_1_1 : (fun x : Fin 3 → Bool => f_3 (insertBit ⟨1, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem eq_6_1_0 : (fun x : Fin 4 → Bool => f_6 (insertBit ⟨1, by omega⟩ false x)) = f_7 := by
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
theorem eq_10_0_1 : (fun x : Fin 5 → Bool => f_10 (insertBit ⟨0, by omega⟩ true x)) = f_11 := by
  funext x
  revert x
  decide +kernel
theorem eq_11_0_0 : (fun x : Fin 4 → Bool => f_11 (insertBit ⟨0, by omega⟩ false x)) = f_12 := by
  funext x
  revert x
  decide +kernel
theorem eq_12_0_0 : (fun x : Fin 3 → Bool => f_12 (insertBit ⟨0, by omega⟩ false x)) = f_13 := by
  funext x
  revert x
  decide +kernel

def rows_13 : List ℕ := [0,1,2,3,4,5,6,7]
def F_13 : List (List ℕ) := enc2 3 3 (rowFun 3 f_13) rows_13
def c_Kw_13 : List Nat := [
0x10000000480000000000610470000bc00000008900000000000000008806005f0bb00000000005e0000870000000000000460ba0000b90860850840000000000000000000000370000830b805d0b70b60000000b50b408208100000008000007f00000002600007e04507d07c01104400300400b00601b00a,
0x10000000000000c90c80000000c70000000490c600000000000000000001300000008c0000c50000c401200008b0c30000000000c200002c0000000000c10000c002b08a00000000000000003d00000002a00000000000003c00000000002903b0000bf02803a0390270380be0bd000000000000000000000,
0x103e0000000000000000000000000000d70d60d50000000d40000000d30000000900000000000000000000d20000000000000000d10000000000d00000000000000000cf0000000000000000ce00008f08e08d0000000000000000000000000000000cd0000000cc0000000000cb0000000000000ca000000,
0x10e109200000000000000000000000003f00000000000004e0000e000000000000004d00000004c0000000000000000000000220000000000000df00000001c0000000000de0000000910000000000dd0000000000000210000000dc0000000db04b0000000000000da0000d904a0000000000000000d8000,
0x10f20000f10940000000000000f00650000000000000000ef0000ee0640000000000000930ed0000ec0000000eb0ea0000000000000000000000000000000000000000000000000000400630000e90000000e80000e70e60000000000000e50000000000000620000000000000e40000e30000000000e2000,
0x10fd00000009b0000fc0fb00000000002302f00000000000009a02e06900000000000000000009902d0680000000000100670000980fa0660000f90f80000000000f70000000000000000000000000000000000f60500970000000000000f500009604f0000000000000f40f3000000000095000000000000,
0x10a10540000410a005302501500006d06c01410e10d00000000010c00000010b00010a00000010910800000010700010600000000010500010400010310200000006b00000010109f0001000000000000000520510000000ff09e00000000003101e06a0000fe09d00000000002401d00000000000009c030,
0x11230000000001220001210a900000012011f11e00000000000011d00000000000000000000001f11c11b11a1191180000000000001171160001150000000000000000000580730720710a80a70a60a511400000000000000011311211100000007011005706f01600000005603310f05506e0a40a30320a2,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000127000000000000000000000000000000000000000000126125000000000000000000000000000000000000000000074000000000000000000000000000000000000000000124,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000
]
noncomputable def c_K_13 : List Nat := unpack 12 c_Kw_13
def c_P_13 : List Nat := [
0x10063c201330d1040001c700c0063c201330d1020001c500b0063c201330d06a0001c30070063c210e00014d0a90063c20540000cd0170063c201330d06a1c20660000470161033081001860e130b10100606b1a40ee30d06a38203202609f1c20663a205504603130f10d30310a3051083071060003c3006,
0x11ce0081cc0011c500b0c71150c51140cb0560c90153820320cd05404706d3c30a32cf0de14d0d82c40d70003a31430aa0313c201330d10c0470ff0001d00330313c201330d10b0470fe0001ce0080313c201330d1090470fd0001cc0010063c201330d1070001cb0180313c201330d1050470fb0001c8004,
0x10331cb0181c800414d0a90cd01704701614b10f0cb05614906e0c90153820320003a300d0020c50260c30a824200f0480050430230450991430aa1cc0011c700c1c30070c71160cb0560c90153820320cd05404706d3c30a32cd0dd14d0da2c60d90003a31451270c224d0690c2002048005043030045098,
0x102802312901012b01f1270d61250d51230d40001282b012807b14911b14711a1451191431180ca11c3a300d14d0a93c300600014a00000d3a20a100012b01f00d3a20a00000ab00e00d3a20530000270580020c70c50c51200c30a825109e04800504509b0430222ca0dc2c90db14607b1451271430aa1d0,
0x105e2b10f622d0f42290f102401a0231291a90c01b10c61ad0c402912325109e24d06924909a04801e14a0000ab00e0270581d00331cc0011c80043a30563c30a20cd03a1a20be0002430cb0410571280100a800312708e12508d12308c0a70850a50840a308312b01f0ab00e3a300d2a20ea2220e90001a3,
0x122c04e22809302201a02912a12708e12508d12308c0a90ab0ab0a03a309f0270ec0250eb2a20cd0001831a21891a918d1ad18f1af1911b11290740030ab00e0a711f0a511e0a311d0001221261240a802912a0573a30400290f70ab0bd2300bc0001911b11290a90ab0570a80031281280a70600a505f0a3,
0x118403e1a406300400902401a00303f00906202304f20f03620c05c20402518e01218c0111ae0212ce03024e01d24c01c08200a00701414a0001ce0081cc0011c500b0891260871240850733830150270533a304022f0470ab0862240450000c91830431280a80280a312b0030a30470a50460a708722e04f,
0x10cd03a0c70380c50260c303722d0460ab0ba22605d0002430430a80280a512c0431070c81050c72820df00400900304c1820390c80020cb04110306f10905200701438306c0cd03a0c70380c50260c303708907e20402520307c0002430080830ac00a08508108308000008808620807506724403b2c4049,
0x10090611a606420807502401a08712508902400701402304e12907418802a38301519004818e01218c0111820391a303d1b004b1ae0211ac01b1a80202d00512500502ce03024e01d24c01c2cc0232c802224802e2c30650c80020cb04114a0001d00331ce0081cc0011c80041c700c1c30070270533a3040,
0x10211ac01b1a80202d00512500502ce03024e01d24c01c2cc0232c802224802e2c30650c80020a512c0cb04114a00012b01f0ab00e3a300d1d00331ce0081cc0011c80041c30070cd03a0c70380c50260c30370002430430a802812d00900304c00509120607f20304418703c08400a2470680830ac2c604a,
0x11c300704706d3c30a20cd03a0c70380c50260c30370001482430760030a70600a505f0a305e22d0962290941ac01b1a80202cc0232c802202812d14a0000ab00e1cc0011c80040002430430a812e0101270a71250a61230a50a60030a312b12907418802a19004818e01218c0111820391a303d1b004b1ae,
0x10cd0170000ca0a904312f0101290741b004b1900481ae02118e0121ac01b18c0111a802018802a1270721250711230701a303d2d00512500502ce03024e01d2cc02324c01c2c802224802e0a812e2c30650420050491211820390450f90c80020cb04114a00012b01f3a300d1d00331ce0081cc0011c8004,
0x101e12801012707212507112307004900f14a00012b01f3a300d1cb0181c700c1c500b1c30070cd0170470163c30060002420a90340020c90480c308b0c508a0c70891910ab1b004b1280101270721250711230702d005125005024e01d24c01c24802e14a00012b01f3a300d1d00331ce0081cc0011c8004,
0x101b1a80202cc0232c80220420050450972c203d1a209204900f2231300a903414a0000ab00e1cc0011c80041c30070470160002420290590030ab0b90a70850a50840a30830000a82231300271820b80c80022220920c702b0c50290c30281a303d24b02f24702d24502c2c309704400504312f0280570cb,
0x10000430c912902518713204310711210511110311010905200904d20307d00018238208705b00900303f00503e20f03620402508200a08505a0090610870b300018918d18f0060881841862091310090030e500509120d0b720607f00018d00618600808505a0030a70600a505f0a305e22d0962290941ac,
0x10202ce0302cc0232c802214a0000ab00e1ce0081cc0011c80040000a80430231330492c50671a40ed24403b2a40ce18413118802a18e01218c01124e01d24c01c24802e18713214a0001ce0081cc0011c80041c500b0890b40000430c90062091290250ad04a2c706814a0001c700c1a60ef2a60cf24603c,
0x10a707700900503e00303f00906220f03620c05c20402518503b18e01218c01124e01d24c01c24506708200a0850732c40491290ad20807514a0001ce0081cc0011c500b08902438306b1a40632240450000a80430c90060860250a31340030a30470a50460a708722e04f22c04e2280931ae0211ac01b1a8,
0x118e01218c0110c80020c308b0c508a0c708902401a24e01d24c01c24802e0cb01e0231330290590a903414a00012b01f0ab00e0270583a300d1ce0081cc0011cb0181c80041c700c0cd0543c303104900f0470661c30f80002420430350101270a71250a61230a512b0a13a30400ab0bb22a088000028128,
0x10070470160002420250780431070cb1050c928b0e42870e000400900303f10306f20f03618b0c108200a24b0fc08505a2ca09018703c1aa0f32470682aa0d12c604a1260101a60641250a412311322605d0a40030a70771290ad0090612080750a313408705b10905208902400701418802a183027383015,
0x10001cb0181c700c1c500b1c30070cd0170470163c30553a303200701438306c00303f20f03608907e20402520307c00024218f0830ae0030a70880a505d0a304522b0f22270642250631ab0901a704a1a50492cb09b2c70992c509804400504900f0430350a903414a0000ab00e1cb0181c700c1c500b1c3,
0x10cb01e04900f02201a0250780430350290590a903414a0001ce0081cc0011cb0181c700c1c500b1c30070cd0170470163c30550270533a304022f0470ab0862240450002420a30af00900503e00904d18503b1830270c80020c702b0c50290c302824b02f24702d24502c0440050cb01e04900f04303514a,
0x10181c700c1c500b1c30070cd0170470163c30553a303238306b0070e800024218c0b001b1ad0952cc09c2ad08f24d01118d05a00904d12807320304408400a08705b0890240070140830ae18703c18302738301518e0120c800224e09d0c702b0c50290c30282cf02124b02f24702d24502c1af04f044005,
0x11ce0081cb0181c80041c700c1c500b1c30070cd0170470163c30060002420081350030a70770a504612908f22c04e2ac0951ac01b2cc09c24d0110c80020c702b0c50290c302824b02f24702d24502c0440050cb01e02201a04900f0a30af0250780430350290590a903414a0000ab00e0270581cc0011cb,
0x128c0e62ce09d00200924f01200503e18f0ae10306f20402508200a08505a08705b10905208902400701418703c18503b1830273830150c80020c702b0c50290c302824b02f24702d24502c0440050cb01e02201a04900f18c0b00a30af0250780430350290590a903414a00012b01f0ab00e0270583a300d,
0x10c50290c302808305c08708224b02f24702d24502c20d0620440050cb01e04900f00813518c0b004303514a0001cb0181c700c1c500b1c30070cd0170470163c30060002420190f02a90d01a80201260102c80fa1250a424902a0a40031890e20a70772890ca1230d21290d31060432ae0f51050cc1ae021,
0x100000907a1170c804214813a3c30060000480790390c804224201900018213b0020cb1390c71380c51370c31360cd0170000c804201924307600014813a0192430410000cb1390192430380000c71380192430260000c51370192430370000c313604408400a20204d0890241830273830150c80020c702b,
0x100701438306c20c0820890b620a0b520307d0000870b20c324d13e0c804200018d1410bf24913d0c80420001891400ac00907a24201900008313f0690480791cc00100024d13e09a0480791c800400024913d01924307614906e3820240000890b101924307614906e38201400000713c1220480790c8042,
0x104c00214620314518213b00014700900514400713c00907a0000021461430850440002031450e320814218914000000514400a0870b208313f0890b100008414300a0870b20890b10850810830800002081420090050e700304c18d14100907a18205b
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_13 : ¬ FormulaSat F_13 :=
  checkW_sound F_13 c_K_13 12 c_P_13 (by decide +kernel)
theorem lower_13 : ∀ t : ℕ, HasCircuitSize 3 f_13 t → 4 ≤ t :=
  size_of_unsat2 3 3 f_13 rows_13 (by decide) unsat_13

theorem lower_12 : ∀ t : ℕ, HasCircuitSize 4 f_12 t → 5 ≤ t :=
  size_ge_add_one_of_restrict f_12 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 3 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq_12_0_0]; exact lower_13)
theorem lower_11 : ∀ t : ℕ, HasCircuitSize 5 f_11 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_11 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_11_0_0]; exact lower_12)
theorem lower_10 : ∀ t : ℕ, HasCircuitSize 6 f_10 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_10 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_10_0_1]; exact lower_11)
def rows_9 : List ℕ := [0,1,2,3,4,5,6,7]
def F_9 : List (List ℕ) := enc2 3 1 (rowFun 3 f_9) rows_9
def c_Kw_9 : List Nat := [
0x101f00000000000000801e00000000000000000000000000000000000000000000000001d00000001c00000000000000000000001b00001a000000000019000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000017016015014013012006005,
0x100000000003000000002f02e02d02c02b00000000002a00002902800000a027000000000000000000000000000026000025000000000000000000000000024000000000000023000000000000000022000000000000000000000000000000000000000000000021000000000000009000000000000000020,
0x1000000036035000000000000000034000033000000032031000000000001007
]
noncomputable def c_K_9 : List Nat := unpack 12 c_Kw_9
def c_P_9 : List Nat := [
0x100318a03000004100d00200600000018b00300018a00615902f0070240000b603800018a00615902e0070230000b40370011590090aa01d00000700200115902c0000b303600018a0061590290070200000ae00c0011590270000ad00b0011590090000ab00a02615502d15702b15b02a153028000158001,
0x10070020ad00b0ab00a12501c00007501000504101503d01303b01200003e0e300f00503f01703d03503b0340ef02500800400502100300812201b11f01a07601107903904100d0b60380070020b30360ae00c00007207400e00318a03300007503f03b00318a03200000807503d03a00318a031000079039,
0x10070080410e30400ab00a00004200400303f00503e00700200000804100f03f0140000e304000811f03d0ae00c00000303f01f11c03c0ad00b00000503e01007400e07301900011f03d01007400e07301800011c03c01603a0050e501e03d03a0040040090070030220e300f03f03b04100d0b4037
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
0x100000000000000001d01c00000000000000000000000000000000000000001b00000001a000000019000000000000000000000000018000000000000017000000000000000000000000000016015014000000013000000000000000000000000000000000000000000000000000000000000012011003007,
0x100800c00000000003000002f02e02d02c02b00000002a02900002800000b02700000000000000000000000000000a00002600000000000002502400000002300000000000002202100000000000002000000000000000000000000000000000000000000000000000001f00000000000000000000000001e,
0x100000003700d000000000000036035034000033000032031000000000
]
noncomputable def c_K_8 : List Nat := unpack 12 c_Kw_8
def c_P_8 : List Nat := [
0x103100007903b00018a03000004100500300600700018b00000718a00b15902f0070250000b600400115900a0aa01b00000700300718a00b15902d0070220000b400d00115902b0000b303a0011590280000af0390011590270000ad03800115900a0000ab03702615b02e15502c15702a153029000158001,
0x103b00c0ef00900803f07601007903b0410050b600400007207400f00203d01203b0130ec0200ee02300200600501f03f03e0410050b60040070030b400d0b303a12201800007700803f00018a03500000807703f03e00018a03400007503f00e00018a03300007303f03d00018a03200007303d03c00018a,
0x11270410b600400000304501d11c0400ad03800000504400f07500e07303d00003f04300807303c00003d04200807301a00012704100807301600011c04000203d01403b00c0ef00900800600302100501e12501911e01703f00e07400f0410050b60040070030b400d0af03900007200800203f01503d036,
0x101c0e30480080470ab03700004904603b0110000e304800600304500504400700300000804700203f04303d04204100500003a046024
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
  size_ge_add_one_of_restrict f_6 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq_6_1_0]; exact lower_7)
def rows_5 : List ℕ := [0,1,2,3,4,5,6,7]
def F_5 : List (List ℕ) := enc2 3 1 (rowFun 3 f_5) rows_5
def c_Kw_5 : List Nat := [
0x102100000000000002001f00000000000000000000000000000000000000000000000000000000000000a01e00001d00000000000001c00000000000001b00000000000000000000000000001a019000000000000000000000000000000000000000000000018000000000000017000000000016015002007,
0x100000000003200000000000000003100000003002f02e02d02c02b02a00d02900000000000000000000000000000c00002800000000000000000000000000000000000000000000000000002700000000000000b000000000026000000000000025000000000000000024023000000000000000000000022,
0x100000003900e000000000000038037036000035000034033000000000003008
]
noncomputable def c_K_5 : List Nat := unpack 12 c_Kw_5
def c_P_5 : List Nat := [
0x100018a03200004100500400600200018b00000218a0071590310070270000b601100218a0071590300070260000b201000315900c0aa01e00000700400218a00715902e0070250000b003a00315902c0000af00f00315902a0000ad00e00315900c0000ab03902815b02f15702d15502b153029000158003,
0x100803f07601407903b0410050b601100007207400800103d01703b0160e70220e502000400600302403f03e0410050070040b003a0af00f0ad00e12101c00007700803f00018a03700000807703f03e00018a03600007503f01200018a03500007303f03d00018a03400007303d03c00018a03300007903b,
0x104502111c0400ad00e00000504400807501207303d00003f04301307303c00003d04200807500907301d00012304101307301a00011c04000103d01803b00d0ef00b00800600300a00502312300911e01b03f0120740080410050b60110b20100070040af00f00007201300103f01903d03803b00d0ef00b,
0x101f0e30480080470ab03900004904603b0150000e304800600304500504400700400000804700103f04303d04204100500003a04600a1230410b2010000003
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW_sound F_5 c_K_5 12 c_P_5 (by decide +kernel)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 3 f_5 t → 2 ≤ t :=
  size_of_unsat2 3 1 f_5 rows_5 (by decide) unsat_5

def rows_4 : List ℕ := [0,1,2,3,4,5,6,7]
def F_4 : List (List ℕ) := enc2 3 1 (rowFun 3 f_4) rows_4
def c_Kw_4 : List Nat := [
0x100002200000000002102000000000000000000000000000000001f01e01d00b00000001c00000000000000000001b00000000000000000000000000001a00000000000000001901800000000000000000000000000000000000000000000000000000000000000000000000001700000000001600a006005,
0x100200700003203100000000003000000000002f02e02d00002c02b02a00e02900d00002800000000000000000000000000000000c000000000000000000027000000000000026000000000000000000000000000000000000025000000000000024000000000000000000000000000000000000000000023,
0x100000003800f000000000000000037036000035000034033000000000
]
noncomputable def c_K_4 : List Nat := unpack 12 c_Kw_4
def c_P_4 : List Nat := [
0x100018a03200004100700300600100018b00000118a0061590310070270000b80110021590300000b701000118a00615902f0070260000b403a00215900d0aa01f00000700300118a00615902d0070240000b003900215902a0000ad00f00215900d0000ab03802815b02e15702c15502b153029000158002,
0x103f0410070b80110b70100b403a00700307300a00012701200503f01803d03703b00e0f100c00800400302312101a00500b0760090410070b80110b70100070030b003907901e07300a00012707403f00018a03600007503f03e00018a03500007303f03d00018a03400007303d03c00018a03300007903b,
0x10150000e304500503f04303d04204100700003a01402211c0130ad00f00000504400807303d00003f04300807303c00003d04200807301900011c01300907704107504007903b00007200801212601d00007704101212601c00007504000503d01703b00e0f100c00800400302512501b03f03e00500b074,
0x10200080470e30450ab0380000480040030210e404600504411c0130070030ad00f00000804701403b0160000e404601403b
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW_sound F_4 c_K_4 12 c_P_4 (by decide +kernel)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 2 ≤ t :=
  size_of_unsat2 3 1 f_4 rows_4 (by decide) unsat_4

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 4 ≤ t :=
  size_ge_add_two_of_restrict f_3 ⟨1, by omega⟩
    ⟨(fun k : Fin 3 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    2 (by rw [eq_3_1_0]; exact lower_4) (by rw [eq_3_1_1]; exact lower_5)
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 5 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq_2_0_1]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t :=
  size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (11 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_1_0_0]; exact lower_2) (by rw [eq_1_0_1]; exact lower_6)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t :=
  size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (19 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_0_0_0]; exact lower_1) (by rw [eq_0_0_1]; exact lower_10)

end PEqualNP.Outside.V_meta_100953__k9

theorem PEqualNP.Outside.V_meta_100953__k9 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302170531607435652838195200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362880302170531607435652838195200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100953__k9.upper, PEqualNP.Outside.V_meta_100953__k9.lower_0⟩
