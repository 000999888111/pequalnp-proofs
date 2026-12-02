import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125828__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (17361641480076177698 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (4114 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (70 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (6 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4294949554 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (65458 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 3 → Bool) : Bool := (178 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [10, 13]⟩], 14⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 6 f_0 9 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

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
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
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


noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop2 W words (loadF F fk .nil) 0 false 0 0

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop2_good a False) W words _ _ false 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

def F_3 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x100000001cb00000001ca4c400000000000000000724887200071dc600000000bd15000715c400000001c32f0bb00000709c1001c039c0008d304bc00000002e800000530000000000001bf6f9bd000520000000000000000000000087000000000000000000000006700000000000000000000000120000000000000006f1bb0000001c006e80000000001b900000014006e000001b76d8000001a398006d52e6d0b92e0b70012d6cdb2000000000000000001b1000004b000000006c00000000000e5000004ad2a000b600000000e42d529000004a1af000422180049cb46b8e300034214006b484199ac00083194826ad26389aa001a9001256a1a7001a6001a5490000000069123000000000068da2001a10012200000144e10006448481680b367d2047cb2380df00033478801fcde0019e6759c0011d66d1c0011b46800000000000000000669990019865c00001960019500119461940000064c7e000dd000000000000000648b100191000000000000000640dc0018f0000000000000002c0af000000018e000000000036c206346345cda4598c000620018b0518a10400000270007d0018904d880981f078000011518425140403644f0c84e00000000ae001876180000000614004518444c000000060c00609810018000000000000011244510000005fcad5f87c2b0ab0010f5f4aa360a91803f0005f35c4d2a03e0f47b000003587a354310f0300017c0010e29d0d000000017b5e97900000001785dd0c000005d8d45d57400173000a61302f5c90b4284b1781d424d34203b0b84a5c45d5c0a51e43a000005bd6e000005b4d20016c001070016b5a969000a441968000d128c490010517078000d016c7733c1102024008040040d0180302422,
0x1000000000000000000000021d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001041d800000000000087000000000000000000000ce000000000000000000000000000000000001d4cd58d62289610000040e1b284a01d0000010227d014000086a195815f00000578ff8615d85c000000000000000000385a8595c856140015b569595600084e12844008420f0020e000000000000000000393309e2749c0b557165563f8fd3f20d5555400000000000002126c9a264cb3295354a0c82c00000000007326072544fb5414f3e94e1614d25d4c52cc9258572560a3e4178260881c00002068160480c00002020580c0a400000940b0151c4000014a806007fc0000000000005240000000000007f8007f400000007f00000000001fb000007e800000007e40000000001f87ddf600000001f57d1f300000001f2001f1000003e0f724c00000007c1ef000f67b8c800000001ed00000521ec3d4000000031c00000702480000000000f4000001202b06400000470000011800000000400f070000006f000000000b0280006000000453183800000000007ac00000c53cdea0000051c00000f251800001e9001e800000515440000079c0000000000f150c007994200091001e531037504f07904400000500564fde310c280a800000ef240ee0003606de223c0030c8e3b5e13086e780000000077cc14f8000000000000000ec779dd001dc0000076c007693d765d875dd600000001d54f000751d3300eb000001b48d3a8007488c22c004ec8a3a53a2fc6c1ac6a744e84e538740be1a4000d4682245573c004dd3600000000004d4004d000001ce4cc00001cd00000001cc4c800,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059d66594000000000000000000021f0000000000000000000000000000008780000000000000000000000000000000000000000000000000164]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x13e400037117374014ed02a22a7d00481d3e400037115316014ed02a3167d0070263e60003711333a13c0b9f10027a90d0a013e1cc00222238708de1be3801bcaf8000f00e44400833802c4d19600e054e813600132911a246ec5f8bc17a2bc000af95e000358bc17a1a83481599c0d20e865000994890be8d332c01c8e87f0fc37400180400ddc8c00c0286588c91a3281c08d91c2300025415b160804970ba2081c80601432c650381180460acc999b1a8130768a927c254018f90600ec178c20043e06080048a131232481f0e605c8212ba4b82d0b9000804031586a82bccb0211fc4b83b0b9000804031566a82b4ca05b1740300a0971fc66c108703866585c91700080501204950564c98530900300a0711f4084381c13282e4c9800402809024a82ae66c1199d33866c0015c6c46e00415e1d20b8000284505e01337d19e6d80415f1d212c000284505e81337d1a25280814c1962744d9b52b8000e211a339328d10ce0063e4a50951fa6d41d82f1840087c0c124a040a614b1900586700048a130ce4cb35a0087c05535a3047080048a1312419d29c00c7c94a2aa3ecaa15336a000264cb336338671ee0b2854ada1442687d0b9b5000718a6a0436a000d294c4066d4000fb1f2808da8000963e0270173e2004f50f90ae2584f87300a7687b9c7290028db0ce3dc538a694c02c3e0dc1bc3e4002769b506205cf88013d43e4ac21141e87c399bc00a768239bb3e8028da9f20013b4df9b802e134009ea1f255d0820e41a87cf88053b411cdd1f401e6e0f98009da6f4de14c19c7b8a714d37c6f4de0161f000276bc838e7fce38004ea520a41c70009ccfb9fd38e001389f63f671c0026f3ea7e8e38004da7d0fc1c70009a8f99f538e001341f23e471c002673e28210f8003927b903a1f00047cf520643e000369da40087c0040a38e7e4e394902c7c4fb1483dc814ff1ea4027f0ed0931f0824fa1f33ee00287a1f,
0x10e45789702305664ccd9870367c8c48463e6014ed0c507e7c44b0004021a08c98d048314f88053b4004f500d43e534dd18b33a001118682301b8b80c507e7c4029623b400100868012464af0001481e01c8001ac3516693600e0544d0991304d8004ca4460a8bf1520722203f000016324a89520100a0b516b0013291182a2fc3509b1362bc1fc5880702a0026522304e5f86a1782f45480000b2a482d050009940a86a1792d601c0a87f0fc2201c8000160e8168e71bc0026522304e5f86a2256f04d81000702a1fc3f0dd26c000058a40f00e49a80099488c150252d46580381523e67c448de270000058d20ba3a02493700132901a234488981395c0063e43c9e007a0f00d03e04e008748f811a00004a0148e925223991f0494018f9142278929001c23fcd4800012e647c04d1d201c0a8ca1925480000b2061d4190540100d03385c2103a40215c02c088678720460ac4b87100c534004a8162ef5dfa44494469111672c0000b80a40f00e40406739c002650094440916690800e6781006a16237c5e89802c0008403a05a1a01c9670012a058bbf48e9288d22244a0947485e05200c7c9011021904f083200194198ff1c86bceb9a32625ac010f818638c7492110e28c3a82e084214ae8163721ac0e000210170110cf0e408c158970e20e81686800c534004a8162efd23a4a2348891282559859c018f91aa2841803b05e2388e00429a574db80099402500bbd4929112511a444890ae09c36a338ae000235328e21a22ba00c7c83836a1e47603d0783b8550360043e01a88400080523a44494890261a32381c843823056664cc1c60180508296738a0025420600a46c1182b12e1c4060142326347f12f0012a101a054128000211a2a00882d0230563e8004a8400568579190420883b1c209000003205400010568fe2d4724060142ba4648d0fe2364701087037e654004a84068240215b31a014ed09131a7d40481e,
0x10cc1bcfa8ab1540d8088473e8534002010d63e02487f1721803e01b3e4184231f30701d0da8642ba0587d05943e004f504f0fe1381884d02e7c4002012301bc3f0021f01542088a0383bc5a0bf05c0001d06912e864578c63ea02c391520fc180308463e61d03e01b3e45740b05943e368799f40027a88b8fa09c0c4268173e2001009180de88c3f96a0101c0058320504140a14b0e200100ca84469152404c48c92cd197f0fc6706e87e2c08603f800012359bb82b0e000c7c91339a5b0f41913de7dc1806d22043ca08af18c7d4009ea22e47444136016080450e80ac588500b813e2dc398b600a768220193e20280214d3e40087c08f0665705d05b018340298631121048203836a1c0000b299402511a454901312324b3465fc13905018340298a93c4414e417d3c600c7c8300760bc368021f0154000b20129152404c4963e05639d20800c7c83836a604989063cc63cf61f60601b48810f2822bc631f50027a88b8560a80c8c68220ec2805c09f16e1cc5b0053b41100c9f101e018a69f30043e02a84111218c2984800002522a4809892cd197f04e2b43800c0284102d8ba2b86200d9f209014c31889314118f98080505a82b8cc0e01c4002010df2a11191b22e1c02b04f0027a83e1170367c82703109a05cf88002301be548fa172180308463e60e03a1b50c8574498670b287c009ea09e3e82703109a05cf88002301be54a4622e0087c0550822280e0ef1682fc170000741a44b89415e318fa80b0e45486705943e6b4a70600e8184231f31b43ccfa0013d41c02b04e0621340b9f100046037ca948c88c7d12a3aa34c000490d4794010f811e0cc000d448c131269a31ac0ac6822512e0087c08f0661a4168ef1682fc2580048c131259a3056344391520ae3300006f2fc88c8d8703281c08b80c0285401182b25c5783900040202254071018050388fa29e000044a82ae1c81182b0e425c388000112a05895e,
0x133a7cca68021f014c0287e31a768002010d12a0260ba0063e42c20c36a000260f01e83e0ce87f0205301c0cb13a2704d9b50fe0010086b09812429810298204468b51e0198379f52563c4288f53ee390a208628e7d8010f80a6064221f10e20182281320a7cc5d0040dc048009ea01a87cdd18b33a7c80287e31a768a68004021a25404c4482bc409251ac0680814c1061941a8e208400100a44012925121a248e11c298031f2358538af21414c241100780680206e0247c81f02700c114099050027a806a1f37462cce9f329a0087c0d000a1f8c69da2605a05d0bd23c2ec3b8ef0e200100868950130bf8ad21e040a612916a3c03306f3ea49cd70c302211cfa14d0001ad049a20923400814c1744a498169018050680480a62d4780660de7d4958f10a23d4fb8e4288218a39f60043e08780608a04c009ea01a87cdd18b33a7cc0287e31a768a68632724143402d000080381710640582501c1de1c4002010d12a02617f5a2440018f91ac35c5783c034010370123e45341f0270001ac8d8254923510222408e43c6893234a770bc8b03da7dc0601414621c9094a05007c151f400a768009ea01a87ca69ba3166742a0322e01f8c6800016080510bc24001c0a8802080580e04a1161ac590be1de1c4002010d12a11390500002c4c951001328670d20545ec820000161706993b15c244fa84b05c2300f82a3e8014ed0013d40350f94d37462cce808068420498672e01f8c68004021a0048241de0804580702a2006f8bd1642f80000b0940b43401c0d60026522544e0946e806084214228133e65340006b23668c23a2618c0108e0190887c4088473e81b8090013d40350f9ba316674f90050fc634ed14d0008043404c3468905d00001615c1d02d0d0048370040340f4f901c0d604c2280604e2a0a69f30001ac8d8471a80947a8af00e0544d0991308580011899470a541a01ec5f84b8031f21e4760190887c488942,
0x1098688d00950063e42b9551f6550a99b5000130cd8940063e42b9561fa6d41e0ee07c4fc5980601e7cc010f806a20c0200a3e45340006909867c1c0102980e06589d13826cda8000983e42b8102980e04e89c1366d4018f91943205e8040142c40300f0220600f8ea14a0002e88b026124350123e81584a81906e0901a13601615c4a0c90027a8068fa43e2580f01d0127c81300e3e67c4a68000d32a46988d104040a60fd1f83ecda8021f00681e80048e68111a440983d4650031f25841803b05e238000f60569102685603e1b02800702a2e8058530ac5ac4a0080503742b8130300444807b0063e42f01212a17c2180601e1e814804014328fa0013d40347d21f29a2580f01d0127c81300e3e600034ca90543240814c0703204e89c1366d4018f912a324430f41b64f0859043ec2f40200a1620180781103007c3605000e0545d00b0a6158b58940100a06e85702404c009ea01a3e90f89603c074049f204c038f99f429a00034ca9054130650021f050cc001a07a00123a4e0983d4648021f00d85581a07800123a4a0983cc5e8021f00d85502707c00124a4a0983c45880005a39c5881c274200000d444a89c6b0271a45f45d00702a328648002fd328151781a614c038ca1922f43e8f62902e86d9eb3ec0542b00815e07c151f415c244fa8053b4004f500d43e534dd18b33a5ac1a13601624c339701f46344a053000804340d027a490038152085ac53000016002652301a85f81502519c3485e8072447608585036c00014228458600bf17804c094678ba00034c9d84b05c230002284543586a02715e00c7c8d50600ec178004443d9778680063e46a9701421c41803b05e2380c8443e20143f18d3b45345d0004021a25405314621c94140156044239f4018050510bc24c43c0381516237c5e96b0d41a07787115e5940b0031f20b0da8102983185987f2f8388210a807c09c03045026414009ea01a87cdd18b,
0x13b43387e1b50560cc4189e000134351c4054894138f81ea1508c00b05e001bb81502a0ac0018101602c158001ae0a01402b0000a41f9b8028001b101602c0c8004cb0560ac190002ba0500a0320002cc1d9490600025483225e0bc000070603a4388d31022703c9e12b40902f0120027a80681b43e0fc1b8190647c40f01d012098071f3052010051f21a05343f0004020bc1295c21c10c0300f0100a0b50160d0158009ea01a06d0f8120bc0a40200a29a00c7c8a10e234c1803b05e2383f01e03a024f902601c7cc680004029101900001614cb59030ea0c82a0080680a02e1081044942b8dd02c2101a8850842544b00c0282885e0d704e018079f30ee2ec5381a008028f90021f03b03c8190ce534380711a6340002010981f8088c31c60087c0c10c82544b01803e1b02800702a2e805853064150b585c0100d0840710480a06e8161a6048098013d44507283f06e7c40f01d0127c81300e3e67d06814d000804263bb0ce0903406d0043e04d89512c004f500d03687c1f83703219ca69f103c074049f204c038f98d0000804260f60e00600896709e0fc310871460300a0a2178100070771760940489c25a394411250e234c0200a3e4018079f329a15c4a8963e8340002010983d9220670101c03880b0a80c84b8d31ba24c338120127c80980e3e6340009ea01a87ca69ba3166743f0004026807b1c24444604e0c20c81a0120013d44501f837032534f881e03a024f902601c7cc6800040268c7b04948a26cd81321a20300a07519a4107885118e2c07592300e0545d00b0a60c82a16b0b80201a1080503740b0120267dc010f80da1a0120013d40340da1f07e0dc0c9f103c0740482601c0b0da9250e23200200a3e4018079f31a053440857000804261a112c2ec3b80c0281d46682501225c968e5184384178021f00d4328040147c8a68584380000596443a58c0b07f1f86d42b8102980e04a0711a634000201,
0x10000a0b782f1481e01c80059a050108220b43982d80c07608c7f03005e46c190620300444817e3a2294000280401749c86309273c8f8140100fc2e0400bc00c7c84c0ce5741585f0860180787a0520100514d3e8094049f20027a80982d01c7cc0004d0d47108e1122284583482a0900886782f2bc0c8000b104601c0589a132260158530001a4151191f21341297e028730cd02302865ce204829e0883b19018e144a31843b65e0a69f71fc0c02000e3e60bc0603b0ea334190710001343482a2323e41297e1a814cc71ca20c3f81804001c7cc1780c07640c1907000e02c820f410c79cc11d62ec000140532d60aca69f60001343482a2323e41297e1a833838a1b2320c8178001a8094be97e1a22bc380533440acd01d30000a0ba91a04a024f902f2360c8310180222403d94d3e85d0b99d22542d40403f0b8100071f306620c4f00009a1a41522623268c7a8670a618c4482b1bc4e0000282141747404926e0001522640a8901385c0063e48704c04a004f50290080284f0b3082574090710127c81585f086018079f329a19c0004d0d47108e1122284583482a44e0b40380b0b84045484300c03cf989a132260168013d4094260700ce0201f8dd05617814804014534049f2000134351c42384488a1160d20a913a250e272c6891328c144638b01d648cfb8210607003b80c076578508cd0644100380b1740a02985c0100fc6e8cb36a4045484300c03cf996b056130148040147c8a680009a1a41522744a3dc8d8d405a000141090940b47391e0384e89000044e894138f81ee685012042fe170af8743660bc5b0b717000026bbb4441bc2a0031f21502e00009a1a8e202a1e0894138f61f01c0810ce0ca6ac158411c43fc029da0140101487a29a7c80004d0d4711138f10ce408ae82b066194800053b403c030430be534f980009a1a8e22251e61710f0532d6000141660960b84601f0300444807b29a7d002902,
0x13743ccfa1150960008d3160180841107605e0c0998162da0301d8230800000220e0a60841105a05e0c0998162dc0000220e15e100218250127c82000e3e60008c8040d2140320b90c00e43e01b3e4184231f302a5741585943e004f50d805e0c40b9f10960011111a22c1bc2681709a7c4ce80022612cb188406a010370121ba7c8010f806c2a80a8000500800380b100410158b217c1280e06b026114030b102211c1c94d3e60201f82603e0a8fa0ae1227d40295f052568ab9582b287ced0000541a07891c2360b80380b0400ac57828342750280e00d80001522845409c1302000e02c911d90a0380360000505dc9e0db1e8218a197f0043e01383e3ec12c1708c03e060088b100c03c1c8031f20542a0533e80201f8dd056048098013d40340da1f29a1200f01d0127c81300e3e6000150f60d211010007016490d39a63bc0001410d14c4306007d12414822004014534a400807e374158120127c80980e3e6000150692363d42a02000e02cd20eb0a0380360000505e8ee8b018e144a29120043e00d03c3ee12c1708c03e060088bd0080281c94d3e80201f8dd056048049f2026038f98000541a48d8f30a600c7c815088148490dc268058a40bd0080285880601e0440c0622360c8218250127c82000e3e67d0a68390003d8349190900081c8f81886180d03d00091d290f50880841105a1cc16c0603b0463f81802f00080d028040862501c8003360b42b8390003e40a81905a054a680009a0e4148560d03501788e0001352202d0906d006a1f29a674c59ba00a150149da0887c41c80009aeec0a80807e2200a935028000152230520841105a1cc16c0603b0463f81804001c0bc8d8320c4060088900f600c7c96109817c2180601e7cc3d029008028fa0250127c8009ea01a87ca68240680501b8053b4110f89ba3166741680009aeec158390027a83a0cc1b00bc0b9f11402e04f8b70e62d80004d7760ac3782d,
0x1008028f90b100c03cf991b0644a00814c1042340c837048020f883824e30c010391f002cc60110307d0a682d0001a48db17028500718102980b0da8380ca0d4168ac2360c80b0031f20541e81a17a010051f2162018079f329a0e4000694529282380b06805010800444020ef820042001188070043e0620f2258040a602c0700e42c1b505a2b4220521241f4600200100fc1180704c5200280b0527681714d0000a8108f22583001000807e0840814c0580e02c1b505a2b4290921b801c009ea01a87c6c98b096520010391f00d85611b06408822011030030fa0050160a4ed02e29a0001511a04c004f515b2b28490f82609c0c40b9f10960011106f0160300582a3e80001506b05c13c0b9f109a280002223801bc130521882b4010391f005822004014018079f31241f4600200100fc118070027a80681b43e1400f01d0127c82594829a000150040d2088000282f601c868a62180016d02008629c0d0d704e0007ba474920102381604c07c151f415c244fa80807e08c0380005446c3580b2680582980041c01c5313d3501f47b1480000a0100070162008202b1642f82501c0d60ec029da05c0880681709e0a4f8a1f29a0840002a04a83c118300cc1bcfa8511ea7dc290f7290018228133e6534118002361ac7820f44c0ec0814c0580e4ab05836a0ec168004989412920f1e0924d10301e46c40814c1661083f82d30a00c7c81515009c010391f00c0000f04989412920f4926887b03b0063e40a983224514000f04989407b04906000c7c81515a310290f7290444a10660de7d45583602211cfa14d0040e47c0c600046c358f041e898d18231ba0ac090093e404c071f30000948d8690443741588406a010051f210a1080300f3e60087c036158458009ea01a87cc584b022060a68102980b01c0390b06d42200509a0a46c9da054030fa02d0000a81291a0423d86e053290014ed0502360c8310013d40350f94d,
0x4b9002002028000002360c80000040c0085f8020420016980108600c008000080005a0000100011400220e0080500040400c84807014001020013c801804804000e7800000050014008030003500507b0140017a80609401c000d300a0700380019e00c34806042001670020063e40a80b004014000f401422805021000b400387a00e000788050660140400044a0182f8060003cc01041004020002270143b405004000bc40388f0140100039b00a4f802804000bcc0305500a0100039d0040081c8f800e000240043d20100300008e01cd9007010001d38040e40281c809010084000d10025740202b002000d10080000a08384c1da0e83483311e1c8050090382282085500a0081c8f80da350178082ba010158010420007b80b324030070004a40186d00601c001250090f80240700048e0283080b01c001248050c0014070004880202ca1f01c000e28010027a80200d010028258002380386c02f00a0008c80d062014001150147c0a400a000c78060463e60280031501606cf900a000c4c048173e20280031000a014ed00901c0003700a054018fa0000d60246c80600045c0400c0080018b00618a090041f100a330109da01c0008d8040000a06902514a3a80585d1162142100601e7cc2486a1080d40200a0043e01b0ac22c0440c00c3e8040a602c0700e42c1b5090004f500d03687ca682003c074049f20960b4108000d2038018f902a29c690ca3540bc1e01a0080281f02700c03c010f811a2080b038072000140a51d407c0a05d11604c071f30921a8090093e40840c837048020f894d0001a48d8200586d40814c0fe0e4168031f2598b296402a0ac0019e1aa6880b0433583b81e92627e2a0018f902a0b0da8bd]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_6 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_6) (List.range (2 ^ 3))

def c_Kw_6 : List Nat := [
0x100000000000000018bc5001278900000006d8700310000032c00000061c0000000030c00000030a926561000000060f040029e04d800000012252000004e0000000000000000000fc02421a0000432fe0000002160000000000000000017e05800000000000017d000480000000000000005f0008f00000000000002f600000001b7a000000179bc000001564a3aee00bb42a130800002ea00ba3218ec6001440107005cc017200000000000000000000000d771b85bedd6d001a80000000000000005b00000000000000000020c0062dac00000014000c40023518c3005aad200b400000c200416ce0000000000000000016660c12ca0000002c963000000000000000000000000162b0d82bf5eaed72b75a0040eb3580022e05570055aaa0000552028a00000000000000000000402a600003017eff002f8015234d46a000000000000448d17a33a7af29c000053400000000000000000000bb002204c0017000014c0000174255cbf80000003f400005c2dc014b00001f8000021c0086088016cfb7d5280000a49006eb55a13c9c4d0052000327cd1d660000001643f429a162b0000000146a280001440050c00f82619ccc3e0000284f77b0028284000000000a00015e00002b800f57a0c506f3003ca7ead121949664002b0013e4100000000020556800000000000000000000018d544a0000000a9789fc0000000027a00004f00062781840000541f8c05f003bcfa7c003ba76ed000027539004e26eec000026c5e00001d6009aa9cf6ea004d1d27a740b420230400c0c14008080a0a,
0x1004c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000731e5cb311eb90000010f91c6a5520000000984be5c00000000000000025ae2f197658000000000000000037e2f0f83bfde1b4ac01ddee00001dbed003b3d80075c00000000000000038547d6eaf53a7d2e8f41c0df6f4aa52000000000000017144a16e92490dc9436f9e000000000da93c9b9d2592735b3cc0672c59ca002803e473c726460ee471f8c000071789c3e100001c1048102600007002e070d0000077df8037c00000024400000000000006f400000000001bc000000000006ec0000dd00373b8006dc0000db6d40000006d367b2d880001b03b00001af0000000303a8008dae000783a45000035a0000000000000484009f000005600000005429001d00000110f0760000001b000001ccb600000005e00000e800000007030000b00000192227800002d0000000d627757208f800e400001648671d535f52000000001a8000034e70d30023c004e69536350069000004d1be3a008e00000000068dac0000688b1a10046c011a0026451a01067c00396a8033c422b8033a00ce467379a0000332d40034cad18003480000000000000000000117000022d1568801a06e006622997001540196ca8000098000032800000019f130064f24ce001512e001c44b2390000031e414b00222004ac412800003361f8e003300000000031b8c,
0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003cc00000000000000000000000000000000000000000000000004cfca000000000000000000000000000000000000000000000e7530000000000000000000000000000000000000000000]

noncomputable def c_K_6 : List Nat := unpack 9 c_Kw_6

def c_Sw_6 : List Nat := [
0x11b026c7b9891d646c7a90d0ba0002624b4983dc5680924a0880b12624a0025415a1624084997c02c0242907922043c3d800950801070ad1c204c6c87c0f624c810311380249f806032620a98f71360046c0411c20089109018a3186398616e35cd90b90e66cc4404536c4645d09e3683b45e8752423807288605c6c40d1e62f40008ea4595056c960011b026c330410c80012284c4983d48c8011b0270590410940012284c4a43cc768011b0464790410c60012284c48c3c47002c2f038051177000130cd19c33c3e4480131b23a03c86b0124fc030191202fc1180023b2a0adaef1ee3840083c1b04647a09114c218171b11ac210660ed0264b0aa1551c25584508808a6d80d1e62f40008e8b22b63dc0493f026018768cc1084b0708090322405f8222b04fcd09571ea46c4a17c02c39cb89a9116230188230820089117b33a518591aa15e358008d83560012284c49292d28a5274e61875186026018930e1012064480be0012a100a05008558ac95821a1740980624a490048191203f8004a840281c021572ae088811582ae000ae3622f80b0bc0e01445dc4608b184000263991f25ec701770585e04f8022440780004c1e03c87a19a33867a548e71ce6bcf09e03be778ee9e63c45dc001c62f470cbb80034a5e0e11770003ec911c12ee000258d809c054d800735a3600582b14828c0019e03a42cdb01b2f039cd79cc396728069222f661cd88009da5dc2681536001cd68d83b8768ec1e614661c0019e0e45e8d901b2ee6c4004ed37e5ec0a84c00e6b46c1db3b275ceb1e6360000cf0212f66cc1497c368002769bd30e6f4c38004e8484909870009ccdb1bc30e001381b537661c0026e3686e8c38004da6ccdb9870009acd91b430e001341b136261c0026736071cf30003926bce31e600047cd69c53cc0003699e37c7980040a30e6e4c387601a6bcda92135a710d819e3806d84b9bf244720d99b2370002879e6,
0x100035c0f19e0306c0bd0007763dc2611a1b204c9b0eb0002c8582b3146024720191285f00b1500ea484288c500c2cc039ad198054d80e2212290840a320e001ddca82341bc6b80735a3d43c1e32ea388848a421028c8380033c060d802f04c1641888803c0f05619f1905e890800056eec7b84d1ac08c0f87918c0026520005688d1811a38894d220c70023601c04f23e5d02e08600132911a3023471129a44098318011222601902506303e00015a441ec1343c8132663a03c800164aac628d9204002540081622f4049851d46043d00000c80d0200815e2e80019e0382ecdb0171f46c40006e22e2e40019e0b43ecd90171f26c40006e22a2dc0019e0763f0d98282966d00006e22624c098061dc1f049809220250be0161c2002540084008384408808c0784f8360160504e81002e0300d9b10ee028149b4000080039ad1980ac2704d098678219b02f4000e23119522400112215a15c3306f09418c0f8b70005f87b1a04473292222548e351268880a81f81203a000080cf0210221b8419b30b82346417a008338300120801780280314a4c4278380023601a03d004488430901100006a17e1ec68111cca48889523a4d0982dc1c04f0585e06f8de1ba5dc008d804e0c0001a04469112384c1ea2401617809e0e0b511a002360138822524a0bb80034088d222470983cc440903a6750ea9770001307c8861ce3804302e3623b48c8ba13c6d0628c618e618728b71ae6c85c873366220229b617a1d49081a3cc5e87a948000c448e8cc002360d39453164e4a61ac36a358420cc2747341101624804c031021ee4b001122120314630c730c2dc6b9b21721ccd9919174278da0ed17a1d4908e01ca218171b1110114db01a3cc5e80011d48b2a07a8090321ac5f02202c48c28879046104008d81ea3a43d9250009142624649292d262521ef2a0ad0ad1ee0240c90f1265f00b031138001232521ef2a156ab90101247a801,
0x109a244460e31440000482b0f804c7707c0002c8562b80ec05c5a9841d2244d88001c801cd68cc09c1342619e0861d8d80000124685101300c0ac9b98a05a0a0da07c12a53c3a121000390cf04336001cd68cc09c134260760000245611a1223140302b0a42d0039ad034798bd0b916e24c0a9b00000248d3100ec0140180b0fa17c2f03707e10cd80760000ac6a11b1180140180b0c44586b0353cc2042b0680e8484300ce02005cd88000f06780002b1a846c3507600a00c308ef3241f82a0240766cc021110a6384040bf0160401c80033c06c060e02547980486b128058288c500c1d8648141ce054d80b406e0fcbd1b100046d0097e1a8b3101310116008910a22ee4bc4612e1164b4610c30023602c10621c3b0098a60f42444c0c42564a8f30e50121ac4a0160a231403076192038220331b2358bb00422214c7080817e02c0801736c0300d9b10006780c1b02f40008da012fc3510106e444460153bb1ce4387601300c0785307a1220f821001078360138f300080804a474a03dc7280f2c2580001802fc5e1bc8e101e020821661a40026517e1a85e115a2e04e3640083c1b0350560271e6364290c5268244001c24040248c2471a85f9220e00044885117725e2309708b25a308008d807030c4c0c42561d8648003848090091848e350bf2441ec3642380f01040c028031521248a8009948ac138d42fc5e1bf0d7050094da0000406780022a0d47108d8d600a00c6e0db1b4738004ca0545e45f99017c00c0201201a1d8c018e17e0010002a4463200795e2b856cad159000801bb8bf00a29c3e85f0bc0006b20059a2f8110bf17c3f80015c6aa250048e3032250be016156158340742421446280614e0140180d03c1f42f85e06e0fc4e8000f06780c1b01b23580002b7763dc2080e0840f8008d808208c2203219622811016200224490090321b0518bd0a4314030b413a0b4141b400e6b47a8c81722dc499b6,
0x114228002803192308898bf0008966522b450348150e800a00c730c9184230990860243581a9e60480e8088b401806cbd1b30000b8429b133c000262253453288d86a1e639c029e51cc3246108c2640481282a0140d0329b40480ec2e00d13e0b0bc1720e02c00701d36c0046c0d515c238391b22524a0bb9790182d0088213665e843000098894799a20d63946108c0240941205c00a00cf20a52620007c1c43443c58b319994244161783a4744e8177000130cd1a21ee18c7183c03c08c01122060208d006303e0500c1b00006780d80c1226c4bd00044a3e03704d164000cf0180282c8bd1b015a3c82b8001f08943704d48e2447183c03c08c0f89100089426a474882c83a81e0620f0011220cc1bc050293682c82c82605e484bd0001f01347806915a15c56886000895238f91100100900d08c258308880005fc1522b44a0984f06112c010698881a43584f01002e6c4000202186780e9b61c8000bfa03706f1d170ce2763384600040646d1282b13c0140185b15212436804024034230002fe099158d2054220718880012a1070080ea16c8900f01040c8a16733657cc880500602c310d010e278da0812305443a9210006780e8440666d8300cd0d63900002778e8bc4a0e31440ac5980735a3302704d02a6c00019e03a6d80b9b1292250003c72343901101611440465832088224490090321b05180617a0ac5102d0506d00019e03a6d8039ad034798bd0fa1f224c171b1000f1c8d313128000170853626780e8440666d80022545ef1c8d86b14a1402c00224419c5804200132869a2f1ec3e024a500a20240c86b128058288c500c000044a840238c078080b638c508a01b80343b800012354700040a83c04b0ef00089415028450344648040a81f8368490000a81422b45033c610011b01b8a002710400123a4a0983cc5a0011b01b84183407a00126a4a0983c4530022442b42b86409418c0f80044a91d220f6,
0x10009407b046494934260630440587f9523040246505d1fa0ecd99230260185e8ba0322d41c80c04e0c00112210c1bc3283d0680281502d14a0c80e1b63686c4a505a364000cf04d00e6b40d1e62f42e45b89307838c000089504687b0470b8008910860ae0c04102701806cd883d068028149b42f40007b0470d21342b08100a00c2687f3301403803e01c3906302605e4840019e0380c85284e0023601c04f0b8034468f100e6b40d1e61722dc4983c1186d80f823028104bd0c81c6000044a81a888c7b8610540281a04b2f4000cf02805a6d00006e2323dc23a0809c0b4528320386d81500a1341a88b0620b8004591120c23c4118d81380c43a9b40006781782618e0342b13d11a050208c824201cd681a3cc5e85c8b71260f0718000112a11191a1ee34c2680735a3305984e09a1300a9b00008008d06f0782500207c0241004b0030163801b01536023c100bc08a6d8318f812a178398ac0a43140301e1d20f0510001ee0243b0760f6000592b80bc0143e85f0bc0006b0d459a2586a0140306c0bd0011b032c5107c12c00254009098bbcd1a280e62287401002e6c40019e01a3581a8731706ccf30a20f8002540094501a84b00a1341a8150251d07244501012c6d0bd00095046c151a345011c358cb1304144280c0726c4bd00023668c2386b624258008d81321a40883a23c098179210006781d8243665e80011b09868d7e06e45218c3b006270630a21a6214480da8951f04781302f2422942583e004488338700ca0f41a00a0526d0008d80b01403180b06a798438d00c42c84400c0366c40019e0380ccdb0731706cc0706b0aa2000219715044c4b0612f400112ca823634d1408a044058451011962244900931a1b05180617a0025420941802052827060008910e614a0046c0511d2002651c41a6c5917b194a091c7c04c34418ce79770c6000261a21ee3a4558750f81584600095046d1882b19203c0405b,
0x11ec9111725009a088011221621c40701d0c807c0a0180ca0f4d28222fa5e84385b0ec300678040aa2000780809011c028031c01f4090bf0f82040583f0866c01981c36c2085b05a3640001019e0526d03780019c8ace23c205a008910860cc0b43c87a0007112611b6328a035ca80543d90484c044120078082c8088230bf00a00c0587d12e2303b80019c8ac8da26952208528c019e3048b8040aa2000780809011c028160fa34c5f83717c00c7180019c8ae6522244c8b8044a8102010c993c0da2a40022b050898150d10fa3a00688a0008ac8da289500a91287b00236037083022084d997a196244430b801a000e211b6328a035ca80541307887a020394658011b03545708e0e46c81c80c168044109b32f46c40011b4501ae5402a0983cc3c82c2f05c0b71a41bc374bb802244218748cb0023604d86507a0012611b4501ae5402a0988257b82d14a0b419000632c70044a82321cc4801536038c5103c0b8000e23c22341bc5282b05a0a81901c36c000cf02936801cd681a3cc5e85c8b7126288003c22341b82e03b0486cc0002033c0011486838846c2d8d70080486781617e0026502a2fcdf91582201e0202d8a1140370004ca0543540b00f01016c508a000a00c3e9420de1e43a9470b20981792128268c3d8121100300d8b10e22fc0693015a50cd410a2406d43180e1c81700883a1fa3282e8130f460c7f82202c4004489216a05cd88090321b05180617a0b41400735a068f30b916e24cd980a0526d00003c1c66783997a0000225411a1ec188020d00c4650540000500a9152291a61f4020cd0c03443f8000500a91222f19e1ec078082d2668b11950086708c08124e368004ca41e0a9182291a21e40112227c3203c8660de1280f8140306c0578710c60387205c0220840502a05a2941900735a0681e0e33cc2ec0e1b61f6168d90fc0766ccda17a0000225411a1ec1ac39802244218338b00840046c0a6,
0x10b61507800402e0480580f0260008d97e1a20640001506c1002f9b033c0701981936c04c0011b2fc3441280f01e0202401708e36c058002365f86982401e0208211715449c0b8da0160008da2e2fc0946881906e29c7187c0ee2301f8433600003c19e0260008d82b02e3243b88c0d01d09083d00046c3481313a0501c0c307e63cae85218a018528c022a1240280302c1281a9e613e2a82a8c119c3108d030002360161781be3786e9770044887383b14c2781a00b0d60383184d1d204c0883a048064d980a0522c84400c0360b8bd0250506d0080173626c00011b0d20a81e8041a63640b0531c20205f8009948951582a45c5f81a00f0101183d84808e3a008017362094141b417e02c0011b0d20a91401909a024008b21100400601b05c05cd88d81321a40883a0486ccbd0002361a4d1a290261103b0002361307b8090264d42e8ca1ec470048190d828c030bd0960d0050290023604c8691d20441d0240f6094141b4192078340742420400b9b13660f4bd000236020260f708812c5283e0840380e9b623a1a80502a04a1445b05a3646d0bd0011b032c1b8be00602c1f8433603a42d8353cc000220e303c6780011b0101307b86807a3084b83d00046ce222844c0a91585106c3203c0153600008da000de1105281e0960d0050293680f8380011b01600704436c5e8000080983dd8eba50d20b4008d80b0140070442381a4748590621d41302f2423d8b19961502780780809011c5f8110740904501002e6c4d98000406780e0331021843b04a0140b40280302c02c3e8971046d8bd00019c8ace211b0548981e8510022c84400c0360806c04d01c1ac2a88013c03c0404808e36c0681002e6c41e97a0008ace224d2360aa540d31ec128180270180e40807b36218c08821366008910860f21e84385b0440500c1b00660700701d36c0001019e2f4001159c449a46c154a81ec1a01e8022442c43204a03e2bc38800,
0x10281042c8310ea1880102b00e6b40d1e61722dc4980604c0bc9080033c070021b62f402c0006e0023486089e0680342802d0d42680505c20a2600601b3620046c04207c538048e90b20c43a82605e4840019e038010db0620040ac039ad034798bd0b916e24c030000dc0a8058c206e2f8018e30241a44c8110426cc4086a23a12c0505c01a13c1c0140306c0b59a211c1c8d900033c0a0399b40a0160008d809c294748711080c8048620040ac039ad034798bd006176534498000dcc700200e0085e80025101242c02000382020bf0040006fc028e400c001e38041440180000900438c3b04605c08c0f822028060d80330386d80000433c04c0100e00a5e80011b00c2f047805040114db0002361bc02004024250860200802580181601605c1b015360000cf01d36c04c0011b78e0145e08f2fe5e81004536c0140011b098940011ae04c47cb98683325a04a85e00c294830700ce0100900b228594b782c2f032c6f977004488430090f2118530110426ccb696c134028150253685e8008d80520b82885b06a7985b05a36405c9080033c04c0011b0989403700506009c008d8052008910861680301c8100a6384040bf3622980502a04a1b4249b4022084d982203c0e80a0181a21fc0701d36c0000a8360802580201201e0140181601605c120193606780997a00046cbf02e11608c0f8f40ae0301c8100a6384040bf3620880a0181a21fc0701d36c0000a9b033c04cbd02e06c1004b00402403c0280302c0340b8240320008d97e9500e8180270180e4080531c20205f9b100236014802244218048790b60d4f30a60140a81286d0926d0088213660000a8360802580201201e0140181601a05c120193606780997a00046cbf4a80980b80112210c0240f8d4028060d80670840380e9b615c3544707236420c370110426ccbd0002361ac2482906a0b8428cd0c06c4f305b0a81f80980023633c1380f11e2502a8aa,
0x82b000004000001c600802800950004039ad010018020030020008c0001980000011d010130000002260041e006002001000051c40200080022e010520050020008a80302a6c0008006200002b0ab0c23184683717c00c068e3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW2_sound F_6 c_K_6 11 c_Sw_6 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨2, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨1, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 3 → Bool => f_5 (insertBit ⟨3, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨3, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 3 f_6 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_6 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_6
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_6_eq]; exact lower_6)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨2, by omega⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_125828__k9.Helpers

theorem PEqualNP.Outside.V_meta_125828__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480076177698 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480076177698 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125828__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_125828__k9.Helpers.lower_0⟩
