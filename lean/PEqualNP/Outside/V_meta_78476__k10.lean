import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78476__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (18374403806380883688 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (4276813544 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (65256 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 5 → Bool) : Bool := (4278124264 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (65256 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [10, 14]⟩], 15⟩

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

theorem upperHalf : HasCircuitSize 6 f_0 10 :=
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


/-!
  Symmetry + Dep-After-Kill + 3-Gate Elimination Addon for `LinkN.enc2` (`n = 4, s = 6`).
  Reuses `LinkN.exists_nf2`, `LinkN.meas2`, `LinkN.NF`, `LinkN.LexNF`, and `stepGate` from `gate_elim_raw.lean`.
  ZERO custom `inductive` types (100% auto-merge compliant).
-/

section LinkNSym4

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

theorem exists_min2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} (h : ∃ M, LinkN.Valid n s g R M) :
    ∃ M, LinkN.Valid n s g R M ∧ LinkN.NF n s M ∧ LinkN.LexNF n s M ∧
      (∀ M', LinkN.Valid n s g R M' → LinkN.meas2 n s M' < LinkN.meas2 n s M → False) := by
  classical
  have hex : ∃ m, ∃ M, LinkN.Valid n s g R M ∧ LinkN.meas2 n s M = m := by
    obtain ⟨M, h1⟩ := h
    exact ⟨_, M, h1, rfl⟩
  obtain ⟨M, hv, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', LinkN.Valid n s g R M' → LinkN.meas2 n s M' < LinkN.meas2 n s M → False := by
    intro M' h1 h3
    exact Nat.find_min hex (hm ▸ h3) ⟨M', h1, rfl⟩
  exact ⟨M, hv, LinkN.nf_of_min2 hv hmin, LinkN.lex_of_min2 hv hmin, hmin⟩

def swapWire (a b k : ℕ) : ℕ :=
  if k = a then b else if k = b then a else k

def swapRow (a b r : ℕ) : ℕ :=
  if r.testBit a == r.testBit b then r else (r ^^^ (1 <<< a)) ^^^ (1 <<< b)

def swapModel (a b : ℕ) (M : LinkN.Model) : LinkN.Model where
  op i := M.op i
  s1 i := swapWire a b (M.s1 i)
  s2 i := swapWire a b (M.s2 i)
  so := swapWire a b M.so
  w i r := M.w i (swapRow a b r)

theorem swapRow4_lt : ∀ a < 4, ∀ b < 4, ∀ r < 16, swapRow a b r < 16 := by decide
theorem swapRow4_testBit : ∀ a < 4, ∀ b < 4, ∀ k < 4, ∀ r < 16,
    (swapRow a b r).testBit k = r.testBit (swapWire a b k) := by decide
theorem swapRow4_invol : ∀ a < 4, ∀ b < 4, ∀ r < 16, swapRow a b (swapRow a b r) = r := by decide

theorem swapWire_le {a b k m : ℕ} (ha : a < 4) (hb : b < 4) (hm : 4 ≤ m) (hk : k ≤ m) :
    swapWire a b k ≤ m := by
  unfold swapWire; split_ifs <;> omega

theorem swapWire_eq_ge {a b k m : ℕ} (ha : a < 4) (hb : b < 4) (hm : 4 ≤ m) :
    swapWire a b k = m ↔ k = m := by
  unfold swapWire; split_ifs <;> omega

theorem sv_swapModel4 {a b j k r : ℕ} (M : LinkN.Model) (ha : a < 4) (hb : b < 4) (hr : r < 16) :
    (swapModel a b M).sv 4 j (swapWire a b k) r = M.sv 4 j k (swapRow a b r) := by
  unfold LinkN.Model.sv
  by_cases hk : k < 4
  · have hsw : swapWire a b k < 4 := by unfold swapWire; split_ifs <;> omega
    simp only [if_pos hsw, if_pos hk]
    have h1 := swapRow4_testBit a ha b hb k hk r hr
    exact h1.symm
  · have hsw : swapWire a b k = k := by unfold swapWire; split_ifs <;> omega
    rw [hsw]
    simp only [if_neg hk]
    by_cases hkj : k < 4 + j
    · simp only [if_pos hkj, swapModel]
    · simp only [if_neg hkj]

theorem valid_swapModel4 {s a b : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (ha : a < 4) (hb : b < 4)
    (hsym : ∀ r < 16, g (swapRow a b r) = g r)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M) :
    LinkN.Valid 4 s g (· ∈ List.range 16) (swapModel a b M) where
  op_lt j hj := hv.op_lt j hj
  not_eq j hj h := by simp only [swapModel] at h ⊢; rw [hv.not_eq j hj h]
  s1_le j hj := swapWire_le ha hb (by omega) (hv.s1_le j hj)
  s2_le j hj := swapWire_le ha hb (by omega) (hv.s2_le j hj)
  so_le := swapWire_le ha hb (by omega) hv.so_le
  w_eq j hj r hr := by
    have hr16 : r < 16 := List.mem_range.1 hr
    have hr' : swapRow a b r ∈ List.range 16 := List.mem_range.2 (swapRow4_lt a ha b hb r hr16)
    have e1 : (swapModel a b M).sv 4 j ((swapModel a b M).s1 j) r = M.sv 4 j (M.s1 j) (swapRow a b r) :=
      sv_swapModel4 M ha hb hr16
    have e2 : (swapModel a b M).sv 4 j ((swapModel a b M).s2 j) r = M.sv 4 j (M.s2 j) (swapRow a b r) :=
      sv_swapModel4 M ha hb hr16
    rw [e1, e2]
    exact hv.w_eq j hj (swapRow a b r) hr'
  out_eq r hr := by
    have hr16 : r < 16 := List.mem_range.1 hr
    have hr' : swapRow a b r ∈ List.range 16 := List.mem_range.2 (swapRow4_lt a ha b hb r hr16)
    have e1 : (swapModel a b M).sv 4 s (swapModel a b M).so r = M.sv 4 s M.so (swapRow a b r) :=
      sv_swapModel4 M ha hb hr16
    rw [e1, hv.out_eq (swapRow a b r) hr', hsym r hr16]

theorem pad_swapModel4 {a b j : ℕ} (M : LinkN.Model) (ha : a < 4) (hb : b < 4) :
    (swapModel a b M).pad 4 j ↔ M.pad 4 j := by
  have h1 := swapWire_eq_ge (k := M.s1 j) (m := 4 + j) ha hb (by omega)
  have h2 := swapWire_eq_ge (k := M.s2 j) (m := 4 + j) ha hb (by omega)
  simp only [LinkN.Model.pad, swapModel, h1, h2]

theorem ind_swapModel4 {a b : ℕ} (M : LinkN.Model) (ha : a < 4) (hb : b < 4) :
    LinkN.ind 4 (swapModel a b M) = LinkN.ind 4 M := by
  funext j
  unfold LinkN.ind
  by_cases h : M.pad 4 j
  · have h' : (swapModel a b M).pad 4 j := (pad_swapModel4 M ha hb).2 h
    simp [h, h']
  · have h' : ¬ (swapModel a b M).pad 4 j := fun x => h ((pad_swapModel4 M ha hb).1 x)
    simp [h, h']

theorem meas2_swap4_lt {s a b j0 : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (ha : a < 4) (hb : b < 4) (hj0 : j0 < s)
    (hsym : ∀ r < 16, g (swapRow a b r) = g r)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M)
    (heq_pre : ∀ i < j0, LinkN.lexKey 4 s (swapModel a b M) i = LinkN.lexKey 4 s M i)
    (hlt : LinkN.lexKey 4 s (swapModel a b M) j0 < LinkN.lexKey 4 s M j0) :
    LinkN.meas2 4 s (swapModel a b M) < LinkN.meas2 4 s M := by
  unfold LinkN.meas2
  rw [ind_swapModel4 M ha hb]
  have hv' := valid_swapModel4 ha hb hsym hv
  have hw := LinkN.lexWord_lt_of (B := LinkN.lexB 4 s)
    (a := LinkN.lexKey 4 s M) (b := LinkN.lexKey 4 s (swapModel a b M))
    (fun i hi => (heq_pre i hi).symm) hlt s hj0 (fun i hi => LinkN.lexKey_lt hv' hi)
  omega

theorem swap_s1_ne_of_min {s a b j0 : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (hab : a < b) (hb : b < 4) (hj0 : j0 < s)
    (hsym : ∀ r < 16, g (swapRow a b r) = g r)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M)
    (hmin : ∀ M', LinkN.Valid 4 s g (· ∈ List.range 16) M' → LinkN.meas2 4 s M' < LinkN.meas2 4 s M → False)
    (hpre : ∀ i < j0, M.s1 i ≠ a ∧ M.s1 i ≠ b ∧ M.s2 i ≠ a ∧ M.s2 i ≠ b) :
    M.s1 j0 ≠ b := by
  intro heq
  have ha : a < 4 := by omega
  have hlt : LinkN.lexKey 4 s (swapModel a b M) j0 < LinkN.lexKey 4 s M j0 := by
    have hsb : swapWire a b b = a := by unfold swapWire; simp [show b ≠ a by omega]
    unfold LinkN.lexKey
    simp only [swapModel, heq, hsb]
    have h2 : swapWire a b (M.s2 j0) ≤ 4 + j0 := swapWire_le ha hb (by omega) (hv.s2_le j0 hj0)
    have ho : M.op j0 < 4 := hv.op_lt j0 hj0
    exact LinkN.lex3 _ _ _ _ _ _ _ (by omega) ho (Or.inl hab)
  have heq_pre : ∀ i < j0, LinkN.lexKey 4 s (swapModel a b M) i = LinkN.lexKey 4 s M i := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hpre i hi
    simp only [LinkN.lexKey, swapModel, swapWire, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  exact hmin _ (valid_swapModel4 ha hb hsym hv) (meas2_swap4_lt ha hb hj0 hsym hv heq_pre hlt)

theorem swap_s2_ne_of_min {s a b j0 : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (hab : a < b) (hb : b < 4) (hj0 : j0 < s)
    (hsym : ∀ r < 16, g (swapRow a b r) = g r)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M)
    (hmin : ∀ M', LinkN.Valid 4 s g (· ∈ List.range 16) M' → LinkN.meas2 4 s M' < LinkN.meas2 4 s M → False)
    (hpre : ∀ i < j0, M.s1 i ≠ a ∧ M.s1 i ≠ b ∧ M.s2 i ≠ a ∧ M.s2 i ≠ b)
    (hne1a : M.s1 j0 ≠ a) :
    M.s2 j0 ≠ b := by
  intro heq2
  have ha : a < 4 := by omega
  have hne1b : M.s1 j0 ≠ b := swap_s1_ne_of_min hab hb hj0 hsym hv hmin hpre
  have hlt : LinkN.lexKey 4 s (swapModel a b M) j0 < LinkN.lexKey 4 s M j0 := by
    unfold LinkN.lexKey
    simp only [swapModel, heq2, swapWire, if_neg hne1a, if_neg hne1b, if_neg (show b ≠ a by omega), if_pos rfl, ↓reduceIte]
    have ho : M.op j0 < 4 := hv.op_lt j0 hj0
    exact LinkN.lex3 _ _ _ _ _ _ _ (by omega) ho (Or.inr ⟨rfl, Or.inl hab⟩)
  have heq_pre : ∀ i < j0, LinkN.lexKey 4 s (swapModel a b M) i = LinkN.lexKey 4 s M i := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hpre i hi
    simp only [LinkN.lexKey, swapModel, swapWire, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  exact hmin _ (valid_swapModel4 ha hb hsym hv) (meas2_swap4_lt ha hb hj0 hsym hv heq_pre hlt)

theorem dep_after_kill4 {s a b opv j : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (ha : a < 4) (hb : b < 4) (hab : a ≠ b) (hj : j < s)
    (hopv : opv = 0 ∨ opv = 1)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M)
    (r1 r2 r3 : ℕ) (hr1 : r1 < 16) (hr2 : r2 < 16) (hr3 : r3 < 16)
    (hreq : ∀ k < 4, k ≠ a → r1.testBit k = r2.testBit k)
    (hrkill : r1.testBit b = decide (opv = 1))
    (hrdiff : g r1 ≠ g r2)
    (hrnp : r3.testBit a ≠ g r3)
    (hop : M.op j = opv) (hs1 : M.s1 j = a ∨ M.s2 j = a) (hs2 : M.s1 j = b ∨ M.s2 j = b) :
    ∃ j2 < s, j2 ≠ j ∧ (M.s1 j2 = a ∨ M.s2 j2 = a) := by
  by_contra hno
  push Not at hno
  have hso_ne : M.so ≠ a := by
    intro hso
    have h3 := hv.out_eq r3 (List.mem_range.2 hr3)
    rw [hso] at h3
    simp only [LinkN.Model.sv, if_pos ha] at h3
    exact hrnp h3
  have hw_eq : ∀ i < s, M.w i r1 = M.w i r2 := by
    intro i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hsv : ∀ k, k < 4 + i → k ≠ a → M.sv 4 i k r1 = M.sv 4 i k r2 := by
        intro k hki hka
        unfold LinkN.Model.sv
        by_cases hk4 : k < 4
        · simp only [if_pos hk4]; exact hreq k hk4 hka
        · simp only [if_neg hk4, if_pos hki]
          exact ih (k - 4) (by omega) (by omega)
      have hsv_any : ∀ k, k ≤ 4 + i → k ≠ a → M.sv 4 i k r1 = M.sv 4 i k r2 := by
        intro k hki hka
        by_cases hlt : k < 4 + i
        · exact hsv k hlt hka
        · unfold LinkN.Model.sv
          simp only [if_neg (show ¬ k < 4 by omega), if_neg hlt]
      rw [hv.w_eq i hi r1 (List.mem_range.2 hr1), hv.w_eq i hi r2 (List.mem_range.2 hr2)]
      by_cases hij : i = j
      · subst hij
        rw [hop]
        have hb1 : M.sv 4 i b r1 = decide (opv = 1) := by
          simp only [LinkN.Model.sv, if_pos hb, hrkill]
        have hb2 : M.sv 4 i b r2 = decide (opv = 1) := by
          simp only [LinkN.Model.sv, if_pos hb, ← hreq b hb hab.symm, hrkill]
        rcases hs2 with h2 | h2 <;> rw [h2, hb1, hb2] <;> rcases hopv with rfl | rfl <;> simp [LinkN.gfun]
      · have hne := hno i hi hij
        rw [hsv_any _ (hv.s1_le i hi) hne.1, hsv_any _ (hv.s2_le i hi) hne.2]
  have hout : M.sv 4 s M.so r1 = M.sv 4 s M.so r2 := by
    unfold LinkN.Model.sv
    by_cases h4 : M.so < 4
    · simp only [if_pos h4]; exact hreq M.so h4 hso_ne
    · by_cases hs : M.so < 4 + s
      · simp only [if_neg h4, if_pos hs]; exact hw_eq (M.so - 4) (by omega)
      · simp only [if_neg h4, if_neg hs]
  rw [hv.out_eq r1 (List.mem_range.2 hr1), hv.out_eq r2 (List.mem_range.2 hr2)] at hout
  exact hrdiff hout

-- 3-Gate Elimination directly on `LinkN.Model` (`n = 4, s = 6`) reusing `stepGate`!
def modelGate (M : LinkN.Model) (j : ℕ) : Gate :=
  if M.op j = 0 then ⟨.and, [M.s1 j, M.s2 j]⟩
  else if M.op j = 1 then ⟨.or, [M.s1 j, M.s2 j]⟩
  else ⟨.not, [M.s1 j]⟩

theorem validGateOp_modelGate (M : LinkN.Model) (j : ℕ) : ValidGateOp (modelGate M j) := by
  unfold modelGate ValidGateOp
  split_ifs <;> simp

def stepModel (M : LinkN.Model) (acc : List Gate × List WVal) (j : ℕ) : List Gate × List WVal :=
  if M.op j = 2 then (acc.1, acc.2 ++ [.inl true])
  else stepGate 3 acc (modelGate M j)

theorem stepModel_map_append (M : LinkN.Model) (acc : List Gate × List WVal) (j : ℕ) :
    ∃ v : WVal, (stepModel M acc j).2 = acc.2 ++ [v] := by
  unfold stepModel
  split_ifs
  · exact ⟨.inl true, rfl⟩
  · exact stepGate_map_append 3 acc (modelGate M j)

theorem stepModel_len_le (M : LinkN.Model) (acc : List Gate × List WVal) (j : ℕ) :
    (stepModel M acc j).1.length ≤ acc.1.length + 1 := by
  unfold stepModel
  split_ifs
  · dsimp; omega
  · exact stepGate_len_le 3 acc (modelGate M j)

theorem foldl_stepModel_len_le (M : LinkN.Model) (js : List ℕ) (acc : List Gate × List WVal) :
    (js.foldl (stepModel M) acc).1.length ≤ acc.1.length + js.length := by
  induction js generalizing acc with
  | nil => simp
  | cons j r ih =>
    rw [List.foldl_cons, List.length_cons]
    have h1 := ih (stepModel M acc j)
    have h2 := stepModel_len_le M acc j
    omega

theorem foldl_stepModel_map_len (M : LinkN.Model) (js : List ℕ) (acc : List Gate × List WVal) :
    (js.foldl (stepModel M) acc).2.length = acc.2.length + js.length := by
  induction js generalizing acc with
  | nil => simp
  | cons j r ih =>
    obtain ⟨v, hv⟩ := stepModel_map_append M acc j
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepModel_preserves_const (M : LinkN.Model) (js : List ℕ) (acc : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < acc.2.length) (hm : acc.2.getD u (.inl false) = .inl b) :
    (js.foldl (stepModel M) acc).2.getD u (.inl false) = .inl b := by
  induction js generalizing acc with
  | nil => exact hm
  | cons j r ih =>
    obtain ⟨v, hv⟩ := stepModel_map_append M acc j
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_all_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g)
    (hall : ∀ u ∈ g.inputs, ∃ c : Bool, m.getD u (.inl false) = .inl c) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  have hex_aux : ∀ ins : List ℕ, (∀ u ∈ ins, ∃ c : Bool, m.getD u (.inl false) = .inl c) →
      extractWires (ins.map fun u => m.getD u (.inl false)) = [] := by
    intro ins hins
    induction ins with
    | nil => rfl
    | cons u rest ih =>
      obtain ⟨c, hc⟩ := hins u List.mem_cons_self
      simp only [List.map_cons, hc, extractWires]
      exact ih (fun v hv => hins v (List.mem_cons_of_mem _ hv))
  have hex : extractWires (g.inputs.map fun u => m.getD u (.inl false)) = [] := hex_aux g.inputs hall
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs
    · exact ⟨false, rfl, rfl⟩
    · rw [hex]; exact ⟨true, rfl, rfl⟩
  · simp only [stepGate, hop]
    split_ifs
    · exact ⟨true, rfl, rfl⟩
    · rw [hex]; exact ⟨false, rfl, rfl⟩
  · cases hgi : g.inputs with
    | nil => exact ⟨!false, by simp only [stepGate, hop, hgi, List.map_nil, List.headD_nil], by simp only [stepGate, hop, hgi, List.map_nil, List.headD_nil]⟩
    | cons u rest =>
      rw [hgi] at hall
      obtain ⟨c, hc⟩ := hall u List.mem_cons_self
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hc], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hc]⟩

theorem tableIndex4_lt (x : Fin 4 → Bool) : tableIndex x < 16 := by revert x; decide
theorem testBit_tableIndex4 (x : Fin 4 → Bool) (u : Fin 4) : (tableIndex x).testBit u.val = x u := by revert x u; decide

theorem stepModel_inv (M : LinkN.Model) {g : ℕ → Bool}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (i : Fin 4) (b : Bool) (x : Fin 3 → Bool) :
    ∀ k ≤ 6,
      let acc := (List.range k).foldl (stepModel M) ([], initMap 3 i.val b)
      let r := tableIndex (insertBit i b x)
      SimInv 3 (List.ofFn x) ((List.range (4 + k)).map fun u => M.sv 4 k u r) acc.1 acc.2 := by
  set r := tableIndex (insertBit i b x)
  have hr : r < 16 := tableIndex4_lt (insertBit i b x)
  intro k hk
  induction k with
  | zero =>
    have h0 := initMap_simInv 3 i b x
    have hw_eq : ((List.range 4).map fun u => M.sv 4 0 u r) = List.ofFn (insertBit i b x) := by
      apply List.ext_getElem (by simp)
      intro u hu1 hu2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hu4 : u < 4 := by simp at hu1; exact hu1
      simp only [LinkN.Model.sv, if_pos hu4]
      exact testBit_tableIndex4 (insertBit i b x) ⟨u, hu4⟩
    simpa only [List.range_zero, List.foldl_nil, Nat.add_zero, hw_eq] using h0
  | succ k ih =>
    have hsim := ih (by omega)
    set acc := (List.range k).foldl (stepModel M) ([], initMap 3 i.val b)
    set worig : List Bool := (List.range (4 + k)).map fun u => M.sv 4 k u r
    have hworig_len : worig.length = 4 + k := by simp [worig]
    have hworig_get : ∀ u < 4 + k, worig.getD u false = M.sv 4 k u r := by
      intro u hu
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [worig]
    have hnext_w : ((List.range (4 + (k + 1))).map fun u => M.sv 4 (k + 1) u r) = worig ++ [M.w k r] := by
      apply List.ext_getElem (by simp [worig]; omega)
      intro u hu1 hu2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : u < 4 + k
      · rw [List.getElem_append_left (by omega)]
        simp only [worig, List.getElem_map, List.getElem_range]
        unfold LinkN.Model.sv
        by_cases hu4 : u < 4
        · simp [hu4]
        · simp only [if_neg hu4, if_pos hlt, if_pos (show u < 4 + (k + 1) by omega)]
      · have hueq : u = 4 + k := by simp at hu1; omega
        subst hueq
        rw [List.getElem_append_right (by omega)]
        simp only [hworig_len, Nat.sub_self, List.getElem_cons_zero]
        simp only [LinkN.Model.sv, show ¬ (4 + k < 4) by omega, show 4 + k < 4 + (k + 1) by omega,
          show 4 + k - 4 = k by omega, ↓reduceIte]
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change SimInv 3 (List.ofFn x) ((List.range (4 + (k + 1))).map fun u => M.sv 4 (k + 1) u r) _ _
    rw [hnext_w]
    by_cases hop2 : M.op k = 2
    · simp only [stepModel, if_pos hop2]
      rcases hsim with ⟨hfan, hwlen, hvm, heq⟩
      refine ⟨hfan, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        exact congrArg (· + 1) hwlen
      · intro v hv_mem
        rcases List.mem_append.1 hv_mem with hm | hs
        · exact hvm v hm
        · rw [List.mem_singleton.1 hs]; trivial
      · intro u
        rw [list_getD_append_right, list_getD_append_right, hwlen]
        split_ifs with h1 h2
        · exact heq u
        · rw [hv.w_eq k (by omega) r (List.mem_range.2 hr), hop2]; rfl
        · rfl
    · have hnp : ¬ M.pad 4 k := fun hp => hop2 hp.1
      have hnoF := hnf.noF k (by omega) hnp
      have hs1_lt : M.s1 k < 4 + k := by have := hv.s1_le k (by omega); omega
      have hs2_lt : M.s2 k < 4 + k := by have := hv.s2_le k (by omega); omega
      have hgt_eval : (modelGate M k).op.eval ((modelGate M k).inputs.map fun u => worig.getD u false) = M.w k r := by
        rw [hv.w_eq k (by omega) r (List.mem_range.2 hr)]
        have ho := hv.op_lt k (by omega)
        unfold modelGate LinkN.gfun
        by_cases h0 : M.op k = 0
        · simp only [if_pos h0, GateOp.eval, List.map_cons, List.map_nil, hworig_get _ hs1_lt, hworig_get _ hs2_lt, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        · by_cases h1 : M.op k = 1
          · simp only [if_neg h0, if_pos h1, GateOp.eval, List.map_cons, List.map_nil, hworig_get _ hs1_lt, hworig_get _ hs2_lt, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          · have h3 : M.op k = 3 := by omega
            simp only [if_neg h0, if_neg h1, if_pos h3, GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, hworig_get _ hs1_lt]
      simp only [stepModel, if_neg hop2, ← hgt_eval]
      exact stepGate_simInv 3 (List.ofFn x) List.length_ofFn worig acc.1 acc.2 (modelGate M k) (validGateOp_modelGate M k) hsim

theorem model_restrict_hasCircuitSize (M : LinkN.Model) {g : ℕ → Bool}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (i : Fin 4) (b : Bool)
    (hnc : ∃ x1 x2 : Fin 3 → Bool, g (tableIndex (insertBit i b x1)) ≠ g (tableIndex (insertBit i b x2))) :
    HasCircuitSize 3 (fun x => g (tableIndex (insertBit i b x)))
      ((List.range 6).foldl (stepModel M) ([], initMap 3 i.val b)).1.length := by
  set acc := (List.range 6).foldl (stepModel M) ([], initMap 3 i.val b)
  have hinv := fun x => stepModel_inv M hv hnf i b x 6 (le_refl 6)
  have hso_lt : M.so < 4 + 6 := by
    by_contra hge
    have hso_eq : M.so = 4 + 6 := by have := hv.so_le; omega
    rcases hnc with ⟨x1, x2, hne⟩
    have e1 := hv.out_eq (tableIndex (insertBit i b x1)) (List.mem_range.2 (tableIndex4_lt _))
    have e2 := hv.out_eq (tableIndex (insertBit i b x2)) (List.mem_range.2 (tableIndex4_lt _))
    rw [hso_eq] at e1 e2
    simp only [LinkN.Model.sv, show ¬ (4 + 6 < 4) by omega, show ¬ (4 + 6 < 4 + 6) by omega, ↓reduceIte] at e1 e2
    exact hne (e1.symm.trans e2)
  have hev_so : ∀ x : Fin 3 → Bool,
      evalWVal (Circuit.wires ⟨acc.1, 0⟩ (List.ofFn x)) (acc.2.getD M.so (.inl false)) = g (tableIndex (insertBit i b x)) := by
    intro x
    have h4 := (hinv x).2.2.2 M.so
    rw [List.getD_eq_getElem _ _ (by simp; omega)] at h4
    simp only [List.getElem_map, List.getElem_range] at h4
    rw [hv.out_eq _ (List.mem_range.2 (tableIndex4_lt _))] at h4
    exact h4.symm
  cases hmout : acc.2.getD M.so (.inl false) with
  | inl c =>
    exfalso
    rcases hnc with ⟨x1, x2, hne⟩
    have e1 := hev_so x1; have e2 := hev_so x2
    rw [hmout] at e1 e2
    exact hne (e1.symm.trans e2)
  | inr outIdx =>
    refine ⟨⟨acc.1, outIdx⟩, (hinv (fun _ => false)).1, le_refl _, ?_⟩
    intro x
    unfold Circuit.eval
    have e := hev_so x
    rw [hmout] at e
    simpa [evalWVal, Circuit.wires] using e

theorem stepModel_no_emit_of_read_const (M : LinkN.Model) (acc : List Gate × List WVal) (j u : ℕ) (c : Bool)
    (hread : M.s1 j = u ∨ M.s2 j = u)
    (hnot : M.op j = 3 → M.s1 j = M.s2 j)
    (hop_lt : M.op j < 4)
    (hm : acc.2.getD u (.inl false) = .inl c) :
    (stepModel M acc j).1.length = acc.1.length := by
  unfold stepModel
  split_ifs with h2
  · rfl
  · have hu : u ∈ usedInputs (modelGate M j) := by
      unfold modelGate usedInputs
      split_ifs with h0 h1
      · rcases hread with rfl | rfl <;> simp
      · rcases hread with rfl | rfl <;> simp
      · have h3 : M.op j = 3 := by omega
        have h1u : M.s1 j = u := by rcases hread with h | h; exact h; rw [hnot h3, h]
        simp [h1u]
    exact stepGate_drops_of_const_in 3 acc.1 acc.2 (modelGate M j) (validGateOp_modelGate M j) u hu c hm

theorem stepModel_const_out_of_kill (M : LinkN.Model) (acc : List Gate × List WVal) (j u : ℕ) (c : Bool)
    (hread : M.s1 j = u ∨ M.s2 j = u)
    (hnot : M.op j = 3 → M.s1 j = M.s2 j)
    (hop_lt : M.op j < 4)
    (hkill : (c = true ∧ (M.op j = 1 ∨ M.op j = 3)) ∨ (c = false ∧ (M.op j = 0 ∨ M.op j = 3)) ∨ M.op j = 2)
    (hm : acc.2.getD u (.inl false) = .inl c) :
    ∃ b1 : Bool, (stepModel M acc j).1 = acc.1 ∧ (stepModel M acc j).2 = acc.2 ++ [.inl b1] := by
  unfold stepModel
  split_ifs with h2
  · exact ⟨true, rfl, rfl⟩
  · have hu : u ∈ usedInputs (modelGate M j) := by
      unfold modelGate usedInputs
      split_ifs with h0 h1
      · rcases hread with rfl | rfl <;> simp
      · rcases hread with rfl | rfl <;> simp
      · have h3 : M.op j = 3 := by omega
        have h1u : M.s1 j = u := by rcases hread with h | h; exact h; rw [hnot h3, h]
        simp [h1u]
    have hc : ((modelGate M j).op = .and → c = false) ∧ ((modelGate M j).op = .or → c = true) := by
      unfold modelGate
      split_ifs with h0 h1
      · constructor
        · intro _
          rcases hkill with ⟨rfl, h | h⟩ | ⟨rfl, _⟩ | h <;> first | rfl | omega
        · intro h; cases h
      · constructor
        · intro h; cases h
        · intro _
          rcases hkill with ⟨rfl, _⟩ | ⟨rfl, h | h⟩ | h <;> first | rfl | omega
      · constructor <;> (intro h; cases h)
    exact stepGate_const_out 3 acc.1 acc.2 (modelGate M j) (validGateOp_modelGate M j) u hu c hm hc

theorem stepModel_all_const_out (M : LinkN.Model) (acc : List Gate × List WVal) (j : ℕ)
    (h1 : ∃ c1 : Bool, acc.2.getD (M.s1 j) (.inl false) = .inl c1)
    (h2 : ∃ c2 : Bool, acc.2.getD (M.s2 j) (.inl false) = .inl c2) :
    ∃ b1 : Bool, (stepModel M acc j).1 = acc.1 ∧ (stepModel M acc j).2 = acc.2 ++ [.inl b1] := by
  unfold stepModel
  split_ifs with hop2
  · exact ⟨true, rfl, rfl⟩
  · apply stepGate_all_const_out 3 acc.1 acc.2 (modelGate M j) (validGateOp_modelGate M j)
    intro u hu
    unfold modelGate at hu
    split_ifs at hu <;> simp at hu <;> rcases hu with rfl | rfl
    · exact h1
    · exact h2
    · exact h1
    · exact h2
    · exact h1

theorem foldl_stepModel_len_le_sub (M : LinkN.Model) (a0 : List Gate × List WVal) (k : ℕ)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j < k)
    (hskip : ∀ j ∈ S, (stepModel M ((List.range j).foldl (stepModel M) a0) j).1.length =
      ((List.range j).foldl (stepModel M) a0).1.length) :
    ((List.range k).foldl (stepModel M) a0).1.length + S.card ≤ a0.1.length + k := by
  induction k generalizing S with
  | zero =>
    have hSe : S = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]
      intro hj; have := hS j hj; omega
    subst hSe; simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hk : k ∈ S
    · have ih' := ih (S.erase k)
        (fun j hj => by
          have h1 := hS j (Finset.mem_of_mem_erase hj)
          have h2 := Finset.ne_of_mem_erase hj
          omega)
        (fun j hj => hskip j (Finset.mem_of_mem_erase hj))
      have hcard : (S.erase k).card + 1 = S.card := Finset.card_erase_add_one hk
      have hsk := hskip k hk
      omega
    · have ih' := ih S
        (fun j hj => by
          have h1 := hS j hj
          have h2 : j ≠ k := fun h => hk (h ▸ hj)
          omega)
        hskip
      have hle := stepModel_len_le M ((List.range k).foldl (stepModel M) a0) k
      omega

theorem no_three_readers4 {g : ℕ → Bool} {M : LinkN.Model}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (i : Fin 4) (b : Bool)
    (hnc : ∃ x1 x2 : Fin 3 → Bool, g (tableIndex (insertBit i b x1)) ≠ g (tableIndex (insertBit i b x2)))
    (hlb : ∀ t : ℕ, HasCircuitSize 3 (fun x => g (tableIndex (insertBit i b x))) t → 4 ≤ t)
    {j1 j2 j3 : ℕ} (h12 : j1 < j2) (h23 : j2 < j3) (h3 : j3 < 6)
    (r1 : M.s1 j1 = i.val ∨ M.s2 j1 = i.val)
    (r2 : M.s1 j2 = i.val ∨ M.s2 j2 = i.val)
    (r3 : M.s1 j3 = i.val ∨ M.s2 j3 = i.val) : False := by
  let a0 : List Gate × List WVal := ([], initMap 3 i.val b)
  have hi0 : a0.2.getD i.val (.inl false) = .inl b := by
    rw [List.getD_eq_getElem _ _ (by simp [a0, initMap])]
    simp [a0, initMap]
  have hmi : ∀ j : ℕ, ((List.range j).foldl (stepModel M) a0).2.getD i.val (.inl false) = .inl b := fun j =>
    foldl_stepModel_preserves_const M (List.range j) a0 i.val b (by simp [a0, initMap]) hi0
  have hsk : ∀ j, j < 6 → (M.s1 j = i.val ∨ M.s2 j = i.val) →
      (stepModel M ((List.range j).foldl (stepModel M) a0) j).1.length =
      ((List.range j).foldl (stepModel M) a0).1.length := fun j hj hr =>
    stepModel_no_emit_of_read_const M ((List.range j).foldl (stepModel M) a0) j i.val b hr
      (hv.not_eq j hj) (hv.op_lt j hj) (hmi j)
  have hbound := foldl_stepModel_len_le_sub M a0 6 ({j1, j2, j3} : Finset ℕ)
    (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega)
      (by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h
        · rw [h]; exact hsk j1 (by omega) r1
        · rw [h]; exact hsk j2 (by omega) r2
        · rw [h]; exact hsk j3 h3 r3)
  have hcard : ({j1, j2, j3} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton]
  have hcs := model_restrict_hasCircuitSize M hv hnf i b hnc
  have hge4 := hlb _ hcs
  simp only [a0, List.length_nil] at hbound
  omega

theorem no_two_readers_kill4 {g : ℕ → Bool} {M : LinkN.Model}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (i : Fin 4) (b : Bool)
    (hnc : ∃ x1 x2 : Fin 3 → Bool, g (tableIndex (insertBit i b x1)) ≠ g (tableIndex (insertBit i b x2)))
    (hlb : ∀ t : ℕ, HasCircuitSize 3 (fun x => g (tableIndex (insertBit i b x))) t → 4 ≤ t)
    {j1 j2 : ℕ} (hj1 : j1 < 6) (hj2 : j2 < 6) (hne : j1 ≠ j2)
    (r1 : M.s1 j1 = i.val ∨ M.s2 j1 = i.val)
    (r2 : M.s1 j2 = i.val ∨ M.s2 j2 = i.val)
    (hkill : (b = true ∧ (M.op j1 = 1 ∨ M.op j1 = 3)) ∨ (b = false ∧ (M.op j1 = 0 ∨ M.op j1 = 3))) : False := by
  let a0 : List Gate × List WVal := ([], initMap 3 i.val b)
  have hi0 : a0.2.getD i.val (.inl false) = .inl b := by
    rw [List.getD_eq_getElem _ _ (by simp [a0, initMap])]
    simp [a0, initMap]
  have hmi : ∀ j : ℕ, ((List.range j).foldl (stepModel M) a0).2.getD i.val (.inl false) = .inl b := fun j =>
    foldl_stepModel_preserves_const M (List.range j) a0 i.val b (by simp [a0, initMap]) hi0
  have hmlen : ∀ j : ℕ, ((List.range j).foldl (stepModel M) a0).2.length = 4 + j := fun j => by
    rw [foldl_stepModel_map_len]; simp [a0, initMap]
  have hconst_prop : ∀ (k : ℕ) (c : Bool), k < 6 →
      (∃ b1 : Bool, (stepModel M ((List.range k).foldl (stepModel M) a0) k).2 =
        ((List.range k).foldl (stepModel M) a0).2 ++ [.inl b1]) →
      ∃ b1 : Bool, ∀ j, k < j → ((List.range j).foldl (stepModel M) a0).2.getD (4 + k) (.inl false) = .inl b1 := by
    intro k _ hk ⟨b1, hb1⟩
    refine ⟨b1, fun j hkj => ?_⟩
    have hsplit : List.range j = List.range (k + 1) ++ (List.range (j - (k + 1))).map ((k + 1) + ·) := by
      conv_lhs => rw [show j = (k + 1) + (j - (k + 1)) by omega, List.range_add]
    rw [hsplit, List.foldl_append]
    apply foldl_stepModel_preserves_const
    · rw [hmlen]; omega
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hb1]
      rw [list_getD_append_right, hmlen]
      simp
  -- Step j1 outputs a constant b1!
  have hout1 := stepModel_const_out_of_kill M ((List.range j1).foldl (stepModel M) a0) j1 i.val b r1
    (hv.not_eq j1 hj1) (hv.op_lt j1 hj1) (by rcases hkill with h | h; exact Or.inl h; exact Or.inr (Or.inl h)) (hmi j1)
  obtain ⟨c1, hc1⟩ := hconst_prop j1 b hj1 ⟨hout1.choose, hout1.choose_spec.2⟩
  -- Helper: if wire (4 + k) is constant at step 6, k cannot be 5!
  have hne5_of_const : ∀ k < 6, (∃ c : Bool, ((List.range 6).foldl (stepModel M) a0).2.getD (4 + k) (.inl false) = .inl c) →
      ¬ M.pad 4 k → k < 5 := by
    intro k hk ⟨c, hc⟩ hnp
    by_contra hge5
    have hk5 : k = 5 := by omega
    subst hk5
    have hout := hnf.out (by omega)
    have hso : M.so = 4 + 5 := by rcases hout with h | h; omega; exact absurd h hnp
    rcases hnc with ⟨x1, x2, hne_f⟩
    have e1 := (stepModel_inv M hv hnf i b x1 6 (le_refl 6)).2.2.2 M.so
    have e2 := (stepModel_inv M hv hnf i b x2 6 (le_refl 6)).2.2.2 M.so
    rw [List.getD_eq_getElem _ _ (by simp; omega)] at e1 e2
    simp only [List.getElem_map, List.getElem_range] at e1 e2
    rw [hv.out_eq _ (List.mem_range.2 (tableIndex4_lt _)), hso, hc] at e1 e2
    simp only [evalWVal] at e1 e2
    exact hne_f (e1.trans e2.symm)
  have hnp1 : ¬ M.pad 4 j1 := by
    intro hp; have := hp.1
    rcases hkill with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  have hj1_lt5 : j1 < 5 := hne5_of_const j1 hj1 ⟨c1, hc1 6 hj1⟩ hnp1
  obtain ⟨j3, h13, hj3, hr3⟩ := hnf.used j1 (by omega) hnp1
  have hsk_i : ∀ j < 6, (M.s1 j = i.val ∨ M.s2 j = i.val) →
      (stepModel M ((List.range j).foldl (stepModel M) a0) j).1.length =
      ((List.range j).foldl (stepModel M) a0).1.length := fun j hj hr =>
    stepModel_no_emit_of_read_const M _ j i.val b hr (hv.not_eq j hj) (hv.op_lt j hj) (hmi j)
  by_cases h32 : j3 = j2
  · -- j3 = j2: gate j2 reads BOTH i and (4 + j1), both constant -> gate j2 outputs a constant c2!
    subst h32
    have hboth1 : ∃ c : Bool, ((List.range j3).foldl (stepModel M) a0).2.getD (M.s1 j3) (.inl false) = .inl c := by
      rcases r2 with h | h
      · exact ⟨b, by rw [h]; exact hmi j3⟩
      · rcases hr3 with h' | h'
        · exact ⟨c1, by rw [h']; exact hc1 j3 h13⟩
        · omega
    have hboth2 : ∃ c : Bool, ((List.range j3).foldl (stepModel M) a0).2.getD (M.s2 j3) (.inl false) = .inl c := by
      rcases r2 with h | h
      · rcases hr3 with h' | h'
        · omega
        · exact ⟨c1, by rw [h']; exact hc1 j3 h13⟩
      · exact ⟨b, by rw [h]; exact hmi j3⟩
    have hout2 := stepModel_all_const_out M ((List.range j3).foldl (stepModel M) a0) j3 hboth1 hboth2
    obtain ⟨c2, hc2⟩ := hconst_prop j3 b hj3 ⟨hout2.choose, hout2.choose_spec.2⟩
    have hnp2 : ¬ M.pad 4 j3 := by
      intro hp; have := hp.2.1; have := hp.2.2; rcases r2 with h | h <;> omega
    have hj3_lt5 : j3 < 5 := hne5_of_const j3 hj3 ⟨c2, hc2 6 hj3⟩ hnp2
    obtain ⟨j4, h34, hj4, hr4⟩ := hnf.used j3 (by omega) hnp2
    have hsk4 : (stepModel M ((List.range j4).foldl (stepModel M) a0) j4).1.length =
        ((List.range j4).foldl (stepModel M) a0).1.length :=
      stepModel_no_emit_of_read_const M _ j4 (4 + j3) c2 hr4 (hv.not_eq j4 hj4) (hv.op_lt j4 hj4) (hc2 j4 h34)
    have hbound := foldl_stepModel_len_le_sub M a0 6 ({j1, j3, j4} : Finset ℕ)
      (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega)
      (by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h
        · rw [h]; exact hsk_i j1 hj1 r1
        · rw [h]; exact hsk_i j3 hj3 r2
        · rw [h]; exact hsk4)
    have hcard : ({j1, j3, j4} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hge4 := hlb _ (model_restrict_hasCircuitSize M hv hnf i b hnc)
    simp only [a0, List.length_nil] at hbound
    omega
  · -- j3 ≠ j2: j1, j2, j3 are 3 distinct gates emitting 0!
    have hsk3 : (stepModel M ((List.range j3).foldl (stepModel M) a0) j3).1.length =
        ((List.range j3).foldl (stepModel M) a0).1.length :=
      stepModel_no_emit_of_read_const M _ j3 (4 + j1) c1 hr3 (hv.not_eq j3 hj3) (hv.op_lt j3 hj3) (hc1 j3 h13)
    have hbound := foldl_stepModel_len_le_sub M a0 6 ({j1, j2, j3} : Finset ℕ)
      (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega)
      (by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h
        · rw [h]; exact hsk_i j1 hj1 r1
        · rw [h]; exact hsk_i j2 hj2 r2
        · rw [h]; exact hsk3)
    have hcard : ({j1, j2, j3} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hge4 := hlb _ (model_restrict_hasCircuitSize M hv hnf i b hnc)
    simp only [a0, List.length_nil] at hbound
    omega

-- Clause builders matching `test_clean_n4.py` EXACTLY!
def fSym4 (pairs : List (ℕ × ℕ)) : List (List ℕ) :=
  pairs.flatMap fun p =>
    let a := p.1; let b := p.2
    let esc0 := [P (ix 4 6 1 0 a), P (ix 4 6 1 0 b), P (ix 4 6 2 0 a), P (ix 4 6 2 0 b)]
    let esc01 := esc0 ++ [P (ix 4 6 1 1 a), P (ix 4 6 1 1 b), P (ix 4 6 2 1 a), P (ix 4 6 2 1 b)]
    [[Q (ix 4 6 1 0 b)],
     [P (ix 4 6 1 0 a), Q (ix 4 6 2 0 b)],
     [Q (ix 4 6 1 1 b)] ++ esc0,
     [P (ix 4 6 1 1 a), Q (ix 4 6 2 1 b)] ++ esc0,
     [Q (ix 4 6 1 2 b)] ++ esc01]

def otherReaders4 (j a : ℕ) : List ℕ :=
  ((List.range 6).filter (· ≠ j)).flatMap fun j2 => [P (ix 4 6 1 j2 a), P (ix 4 6 2 j2 a)]

def fDep4 : List (List ℕ) :=
  (List.range 6).flatMap fun j =>
    (List.range 4).flatMap fun a =>
      ((List.range 4).filter (a < ·)).flatMap fun b =>
        [0, 1].flatMap fun opv =>
          [[Q (ix 4 6 0 j opv), Q (ix 4 6 1 j a), Q (ix 4 6 2 j b)] ++ otherReaders4 j a,
           [Q (ix 4 6 0 j opv), Q (ix 4 6 1 j a), Q (ix 4 6 2 j b)] ++ otherReaders4 j b]

def f3GE4 (killOp : ℕ) : List (List ℕ) :=
  (List.range 4).flatMap fun i =>
    ((List.range 6).flatMap fun j1 =>
      ((List.range 6).filter (j1 < ·)).flatMap fun j2 =>
        ((List.range 6).filter (j2 < ·)).flatMap fun j3 =>
          [1, 2].flatMap fun e1 => [1, 2].flatMap fun e2 => [1, 2].map fun e3 =>
            [Q (ix 4 6 e1 j1 i), Q (ix 4 6 e2 j2 i), Q (ix 4 6 e3 j3 i)]) ++
    ((List.range 6).flatMap fun j1 =>
      ((List.range 6).filter (· ≠ j1)).flatMap fun j2 =>
        [1, 2].flatMap fun e1 => [1, 2].flatMap fun e2 =>
          [[Q (ix 4 6 e1 j1 i), Q (ix 4 6 e2 j2 i), Q (ix 4 6 0 j1 killOp)],
           [Q (ix 4 6 e1 j1 i), Q (ix 4 6 e2 j2 i), Q (ix 4 6 0 j1 3)]])

def allSymPairs4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def enc2Th4 (g : ℕ → Bool) (killOp : ℕ) : List (List ℕ) :=
  LinkN.enc2 4 6 g (List.range 16) ++ fSym4 allSymPairs4 ++ fDep4 ++ f3GE4 killOp

theorem s_fSym4 {g : ℕ → Bool} {M : LinkN.Model}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M)
    (hmin : ∀ M', LinkN.Valid 4 6 g (· ∈ List.range 16) M' → LinkN.meas2 4 6 M' < LinkN.meas2 4 6 M → False)
    (hsym : ∀ p ∈ allSymPairs4, p.1 < p.2 ∧ p.2 < 4 ∧ ∀ r < 16, g (swapRow p.1 p.2 r) = g r) :
    ∀ c ∈ fSym4 allSymPairs4, ClauseSat (val 4 6 M) c := by
  intro c hc
  simp only [fSym4, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨⟨a, b⟩, hp, hc⟩ := hc
  obtain ⟨hab, hb, hgsym⟩ := hsym (a, b) hp
  have ha : a < 4 := by omega
  have hne01 : M.s1 0 ≠ b := swap_s1_ne_of_min (j0 := 0) hab hb (by omega) hgsym hv hmin (fun i hi => by omega)
  have hne02 : M.s1 0 = a ∨ M.s2 0 ≠ b := by
    by_cases h : M.s1 0 = a
    · exact Or.inl h
    · exact Or.inr (swap_s2_ne_of_min (j0 := 0) hab hb (by omega) hgsym hv hmin (fun i hi => by omega) h)
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Q (ix 4 6 1 0 b), List.mem_cons_self, ?_⟩
    rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [hne01]
  · rcases hne02 with h1 | h2
    · refine ⟨P (ix 4 6 1 0 a), List.mem_cons_self, ?_⟩
      rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h1]
    · refine ⟨Q (ix 4 6 2 0 b), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [litVal_Q, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h2]
  · by_cases h0 : M.s1 0 = a ∨ M.s1 0 = b ∨ M.s2 0 = a ∨ M.s2 0 = b
    · rcases h0 with h | h | h | h
      · exact ⟨P (ix 4 6 1 0 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 1 0 b), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 a), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 b), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
    · push Not at h0
      have h1 := swap_s1_ne_of_min (j0 := 1) hab hb (by omega) hgsym hv hmin (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; exact h0)
      exact ⟨Q (ix 4 6 1 1 b), by simp, by rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h1]⟩
  · by_cases h0 : M.s1 0 = a ∨ M.s1 0 = b ∨ M.s2 0 = a ∨ M.s2 0 = b
    · rcases h0 with h | h | h | h
      · exact ⟨P (ix 4 6 1 0 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 1 0 b), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 a), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 b), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
    · push Not at h0
      by_cases h1a : M.s1 1 = a
      · exact ⟨P (ix 4 6 1 1 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h1a]⟩
      · have h12 := swap_s2_ne_of_min (j0 := 1) hab hb (by omega) hgsym hv hmin (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; exact h0) h1a
        exact ⟨Q (ix 4 6 2 1 b), by simp, by rw [litVal_Q, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h12]⟩
  · by_cases h0 : M.s1 0 = a ∨ M.s1 0 = b ∨ M.s2 0 = a ∨ M.s2 0 = b
    · rcases h0 with h | h | h | h
      · exact ⟨P (ix 4 6 1 0 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 1 0 b), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 a), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 b), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
    · by_cases h1 : M.s1 1 = a ∨ M.s1 1 = b ∨ M.s2 1 = a ∨ M.s2 1 = b
      · rcases h1 with h | h | h | h
        · exact ⟨P (ix 4 6 1 1 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
        · exact ⟨P (ix 4 6 1 1 b), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
        · exact ⟨P (ix 4 6 2 1 a), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
        · exact ⟨P (ix 4 6 2 1 b), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · push Not at h0 h1
        have h2 := swap_s1_ne_of_min (j0 := 2) hab hb (by omega) hgsym hv hmin (fun i hi => by
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl; exact h0; exact h1)
        exact ⟨Q (ix 4 6 1 2 b), by simp, by rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h2]⟩

theorem s_fDep4 {g : ℕ → Bool} {M : LinkN.Model}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M)
    (hnp : ∀ a : Fin 4, ∃ r3 : Fin 16, r3.val.testBit a.val ≠ g r3.val)
    (hdep : ∀ a b : Fin 4, a ≠ b → ∀ opv : Bool,
      ∃ r1 : Fin 16, r1.val.testBit b.val = opv ∧ g r1.val ≠ g (r1.val ^^^ (1 <<< a.val))) :
    ∀ c ∈ fDep4, ClauseSat (val 4 6 M) c := by
  have hxor_lt : ∀ a < 4, ∀ r < 16, r ^^^ (1 <<< a) < 16 := by decide
  have hxor_tb : ∀ a < 4, ∀ r < 16, ∀ k < 4, k ≠ a → r.testBit k = (r ^^^ (1 <<< a)).testBit k := by decide
  intro c hc
  simp only [fDep4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hc
  obtain ⟨j, hj, a, ha, b, ⟨hb, hab⟩, opv, hopv, hc⟩ := hc
  rcases hc with rfl | rfl
  · by_cases htrig : M.op j = opv ∧ M.s1 j = a ∧ M.s2 j = b
    · obtain ⟨r3, hrnp⟩ := hnp ⟨a, ha⟩
      obtain ⟨r1, hrk, hrd⟩ := hdep ⟨a, ha⟩ ⟨b, hb⟩ (by intro h; cases h; omega) (decide (opv = 1))
      obtain ⟨j2, hj2, hne, hr⟩ := dep_after_kill4 ha hb (by omega) hj hopv hv r1.val (r1.val ^^^ (1 <<< a)) r3.val r1.isLt (hxor_lt a ha r1.val r1.isLt) r3.isLt (hxor_tb a ha r1.val r1.isLt) hrk hrd hrnp htrig.1 (Or.inl htrig.2.1) (Or.inr htrig.2.2)
      rcases hr with hr | hr
      · refine ⟨P (ix 4 6 1 j2 a), List.mem_append_right _ ?_, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [hr]⟩
        simp only [otherReaders4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
        exact ⟨j2, ⟨hj2, hne⟩, Or.inl rfl⟩
      · refine ⟨P (ix 4 6 2 j2 a), List.mem_append_right _ ?_, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [hr]⟩
        simp only [otherReaders4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
        exact ⟨j2, ⟨hj2, hne⟩, Or.inr rfl⟩
    · by_cases h1 : M.op j ≠ opv
      · exact ⟨Q (ix 4 6 0 j opv), by simp, by rw [litVal_Q, v_op M (by omega) (wd_lt1 (by omega))]; simp [h1]⟩
      · by_cases h2 : M.s1 j ≠ a
        · exact ⟨Q (ix 4 6 1 j a), by simp, by rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h2]⟩
        · have h3 : M.s2 j ≠ b := fun h => htrig ⟨by omega, by omega, h⟩
          exact ⟨Q (ix 4 6 2 j b), by simp, by rw [litVal_Q, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h3]⟩
  · by_cases htrig : M.op j = opv ∧ M.s1 j = a ∧ M.s2 j = b
    · obtain ⟨r3, hrnp⟩ := hnp ⟨b, hb⟩
      obtain ⟨r1, hrk, hrd⟩ := hdep ⟨b, hb⟩ ⟨a, ha⟩ (by intro h; cases h; omega) (decide (opv = 1))
      obtain ⟨j2, hj2, hne, hr⟩ := dep_after_kill4 hb ha (by omega) hj hopv hv r1.val (r1.val ^^^ (1 <<< b)) r3.val r1.isLt (hxor_lt b hb r1.val r1.isLt) r3.isLt (hxor_tb b hb r1.val r1.isLt) hrk hrd hrnp htrig.1 (Or.inr htrig.2.2) (Or.inl htrig.2.1)
      rcases hr with hr | hr
      · refine ⟨P (ix 4 6 1 j2 b), List.mem_append_right _ ?_, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [hr]⟩
        simp only [otherReaders4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
        exact ⟨j2, ⟨hj2, hne⟩, Or.inl rfl⟩
      · refine ⟨P (ix 4 6 2 j2 b), List.mem_append_right _ ?_, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [hr]⟩
        simp only [otherReaders4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
        exact ⟨j2, ⟨hj2, hne⟩, Or.inr rfl⟩
    · by_cases h1 : M.op j ≠ opv
      · exact ⟨Q (ix 4 6 0 j opv), by simp, by rw [litVal_Q, v_op M (by omega) (wd_lt1 (by omega))]; simp [h1]⟩
      · by_cases h2 : M.s1 j ≠ a
        · exact ⟨Q (ix 4 6 1 j a), by simp, by rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h2]⟩
        · have h3 : M.s2 j ≠ b := fun h => htrig ⟨by omega, by omega, h⟩
          exact ⟨Q (ix 4 6 2 j b), by simp, by rw [litVal_Q, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h3]⟩

theorem s_f3GE4 {g : ℕ → Bool} {M : LinkN.Model} (b : Bool)
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (hnc : ∀ i : Fin 4, ∃ x1 x2 : Fin 3 → Bool, g (tableIndex (insertBit i b x1)) ≠ g (tableIndex (insertBit i b x2)))
    (hlb : ∀ i : Fin 4, ∀ t : ℕ, HasCircuitSize 3 (fun x => g (tableIndex (insertBit i b x))) t → 4 ≤ t) :
    ∀ c ∈ f3GE4 (if b then 1 else 0), ClauseSat (val 4 6 M) c := by
  intro c hc
  simp only [f3GE4, List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨i, hi, hc⟩ := hc
  rcases hc with ⟨j1, hj1, j2, ⟨hj2, h12⟩, j3, ⟨hj3, h23⟩, e1, he1, e2, he2, e3, he3, rfl⟩ |
                 ⟨j1, hj1, j2, ⟨hj2, hne⟩, e1, he1, e2, he2, hc⟩
  · by_cases r1 : M.src e1 j1 = i
    · by_cases r2 : M.src e2 j2 = i
      · by_cases r3 : M.src e3 j3 = i
        · exfalso
          have hr1 : M.s1 j1 = i ∨ M.s2 j1 = i := by rcases he1 with rfl | rfl <;> simp [LinkN.Model.src] at r1 <;> [exact Or.inl r1; exact Or.inr r1]
          have hr2 : M.s1 j2 = i ∨ M.s2 j2 = i := by rcases he2 with rfl | rfl <;> simp [LinkN.Model.src] at r2 <;> [exact Or.inl r2; exact Or.inr r2]
          have hr3 : M.s1 j3 = i ∨ M.s2 j3 = i := by rcases he3 with rfl | rfl <;> simp [LinkN.Model.src] at r3 <;> [exact Or.inl r3; exact Or.inr r3]
          exact no_three_readers4 hv hnf ⟨i, hi⟩ b (hnc ⟨i, hi⟩) (hlb ⟨i, hi⟩) h12 h23 hj3 hr1 hr2 hr3
        · exact ⟨Q (ix 4 6 e3 j3 i), by simp, by rw [litVal_Q, v_src M he3 (by omega) (wd_lt1 (by omega))]; simp [r3]⟩
      · exact ⟨Q (ix 4 6 e2 j2 i), by simp, by rw [litVal_Q, v_src M he2 (by omega) (wd_lt1 (by omega))]; simp [r2]⟩
    · exact ⟨Q (ix 4 6 e1 j1 i), by simp, by rw [litVal_Q, v_src M he1 (by omega) (wd_lt1 (by omega))]; simp [r1]⟩
  · rcases hc with rfl | rfl
    · by_cases r1 : M.src e1 j1 = i
      · by_cases r2 : M.src e2 j2 = i
        · by_cases hop : M.op j1 = (if b then 1 else 0)
          · exfalso
            have hr1 : M.s1 j1 = i ∨ M.s2 j1 = i := by rcases he1 with rfl | rfl <;> simp [LinkN.Model.src] at r1 <;> [exact Or.inl r1; exact Or.inr r1]
            have hr2 : M.s1 j2 = i ∨ M.s2 j2 = i := by rcases he2 with rfl | rfl <;> simp [LinkN.Model.src] at r2 <;> [exact Or.inl r2; exact Or.inr r2]
            have hk : (b = true ∧ (M.op j1 = 1 ∨ M.op j1 = 3)) ∨ (b = false ∧ (M.op j1 = 0 ∨ M.op j1 = 3)) := by
              cases b <;> simp at hop <;> [exact Or.inr ⟨rfl, Or.inl hop⟩; exact Or.inl ⟨rfl, Or.inl hop⟩]
            exact no_two_readers_kill4 hv hnf ⟨i, hi⟩ b (hnc ⟨i, hi⟩) (hlb ⟨i, hi⟩) hj1 hj2 (Ne.symm hne) hr1 hr2 hk
          · exact ⟨Q (ix 4 6 0 j1 (if b then 1 else 0)), by simp, by rw [litVal_Q, v_op M (by omega) (wd_lt1 (by cases b <;> simp))]; simp [hop]⟩
        · exact ⟨Q (ix 4 6 e2 j2 i), by simp, by rw [litVal_Q, v_src M he2 (by omega) (wd_lt1 (by omega))]; simp [r2]⟩
      · exact ⟨Q (ix 4 6 e1 j1 i), by simp, by rw [litVal_Q, v_src M he1 (by omega) (wd_lt1 (by omega))]; simp [r1]⟩
    · by_cases r1 : M.src e1 j1 = i
      · by_cases r2 : M.src e2 j2 = i
        · by_cases hop : M.op j1 = 3
          · exfalso
            have hr1 : M.s1 j1 = i ∨ M.s2 j1 = i := by rcases he1 with rfl | rfl <;> simp [LinkN.Model.src] at r1 <;> [exact Or.inl r1; exact Or.inr r1]
            have hr2 : M.s1 j2 = i ∨ M.s2 j2 = i := by rcases he2 with rfl | rfl <;> simp [LinkN.Model.src] at r2 <;> [exact Or.inl r2; exact Or.inr r2]
            have hk : (b = true ∧ (M.op j1 = 1 ∨ M.op j1 = 3)) ∨ (b = false ∧ (M.op j1 = 0 ∨ M.op j1 = 3)) := by
              cases b <;> [exact Or.inr ⟨rfl, Or.inr hop⟩; exact Or.inl ⟨rfl, Or.inr hop⟩]
            exact no_two_readers_kill4 hv hnf ⟨i, hi⟩ b (hnc ⟨i, hi⟩) (hlb ⟨i, hi⟩) hj1 hj2 (Ne.symm hne) hr1 hr2 hk
          · exact ⟨Q (ix 4 6 0 j1 3), by simp, by rw [litVal_Q, v_op M (by omega) (wd_lt1 (by omega))]; simp [hop]⟩
        · exact ⟨Q (ix 4 6 e2 j2 i), by simp, by rw [litVal_Q, v_src M he2 (by omega) (wd_lt1 (by omega))]; simp [r2]⟩
      · exact ⟨Q (ix 4 6 e1 j1 i), by simp, by rw [litVal_Q, v_src M he1 (by omega) (wd_lt1 (by omega))]; simp [r1]⟩

theorem size_of_unsat_th4 (f : (Fin 4 → Bool) → Bool) (b : Bool)
    (hsym : ∀ p ∈ allSymPairs4, p.1 < p.2 ∧ p.2 < 4 ∧ ∀ r < 16, LinkN.rowFun 4 f (swapRow p.1 p.2 r) = LinkN.rowFun 4 f r)
    (hnp : ∀ a : Fin 4, ∃ r3 : Fin 16, r3.val.testBit a.val ≠ LinkN.rowFun 4 f r3.val)
    (hdep : ∀ a b' : Fin 4, a ≠ b' → ∀ opv : Bool,
      ∃ r1 : Fin 16, r1.val.testBit b'.val = opv ∧ LinkN.rowFun 4 f r1.val ≠ LinkN.rowFun 4 f (r1.val ^^^ (1 <<< a.val)))
    (hnc : ∀ i : Fin 4, ∃ x1 x2 : Fin 3 → Bool, LinkN.rowFun 4 f (tableIndex (insertBit i b x1)) ≠ LinkN.rowFun 4 f (tableIndex (insertBit i b x2)))
    (hlb : ∀ i : Fin 4, ∀ t : ℕ, HasCircuitSize 3 (fun x => LinkN.rowFun 4 f (tableIndex (insertBit i b x))) t → 4 ≤ t)
    (hU : ¬ FormulaSat (enc2Th4 (LinkN.rowFun 4 f) (if b then 1 else 0))) :
    ∀ t : ℕ, HasCircuitSize 4 f t → 7 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  by_contra hlt
  have hle6 : C.size ≤ 6 := Nat.le_trans hsz (by omega)
  have hv0 := LinkN.valid_ofCirc 4 6 (LinkN.rowFun 4 f) (· ∈ List.range 16) C hC hle6 (fun r _ => hev _)
  obtain ⟨M, hv, hnf, hlx, hmin⟩ := exists_min2 ⟨_, hv0⟩
  apply hU
  refine ⟨val 4 6 M, ?_⟩
  intro c hc
  simp only [enc2Th4, List.mem_append] at hc
  rcases hc with ((h1 | h2) | h3) | h4
  · exact LinkN.enc2_sat (fun _ h => List.mem_range.1 h) hv hnf hlx c h1
  · exact s_fSym4 hv hmin hsym c h2
  · exact s_fDep4 hv hnp hdep c h3
  · exact s_f3GE4 b hv hnf hnc hlb c h4

end LinkNSym4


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

def f_maj3 (x : Fin 3 → Bool) : Bool := (232 : ℕ).testBit (tableIndex x)
def F_maj3 : List (List Nat) := LinkN.enc2 3 3 (LinkN.rowFun 3 f_maj3) (List.range (2 ^ 3))
def c_Kw_maj3 : List Nat := [0x1000000000000383700000068000000291c67000066000000281b00000000651ac20000640000c1000000270f0000000063194700000000000062184600000007c00061bf450000be000000bd0000000000000000000000bc36bb00000000ba00603500000000b9b8000000b700000000b600b55f00000000b4440000000000b300b24300000000420000b10000b0af000000000000000000000000000000000041ae000000000000adac00000000ab000000002600000000aa00a90000000000a85e0000a70000000000250000000034a6a50000000033000032000000000000001700000000a4000016000000a300005d000000a200000000240000a10000003100000000a000003000000000009f00230000000000000000009e9d9c009b9a00005c00995b0098000000009700000096005a0000009500000000009400000000009300929190000000000000000000008f00008e0000008d000000008c0000000000008b8a00008900002f888700000000000e000059008600000d0058850000008400150000008300820c57000000000022000014000000002100000013000081122e201f1e00800000000000000000002d000000562c000000007f000000000055545300000000400000000000003f00007e3e3d3c000000000000003b007d7c7b000000007a797852000051775000001100762b3a4f061d010205030804,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0ef00000000000000000000000000004e0000000000000000000000000000eeed000000ec00eb750000eae9e800000000e7000000000000000be6e5e4e3e200e1e000dfde00dd000000000000394d4c4b74737271dc0000000000706f6e00004adb496d100000da6cd9d8d70000d6d5d4d30000d22a0a09006b6ad100d0000000cf00000000ce000000cd000000cccb0000cac90000c8c7c600c56900c4c348]
noncomputable def c_K_maj3 : List Nat := unpack 8 c_Kw_maj3
def c_Sw_maj3 : List Nat := [0x11d04c12c4a2184e008eb000bf23c1f0781d2c8be30c0052243110011ac3d0f03b10422110c3210800024310ca8138051d0731c871218011ac77138660b422110c302c0e08c263140c0681509cc70341b058283202e0d8002fc8f07c1e074310dcc92100090c432a028200030205d140211183010c3f01c480d02b310320a804144251fc093bc660884430c230980c0681509cc70341b058283202e0d8310dcc92100f02c0e3142d000bf23c1f0781d0024310ca80a0a51dc1c0a48a224a400c080c8390b4002fc8f07c1e074491a84f0400090c0820c510107714400220868207f08024040030945102c0e314080c839010093b84d03c450bc420f807120350b0160a0c821068000c960c434a0a80a0a3138011ac541782b0d02c0d4071385b268592549726047120b02480060da2625a9635ad63daf645b14a4660046b3a4e839c0048926490a80a44e2f47f0e086001916c5292a4470e086138bc22047324011ac552e485198c714c522d48218cc501c4821c803b40a3c0840024332c8f0e086014742449023caf0046b0f43c0ecae001a30a02321c051d09d2709b00128ac04e138c2394e438ce23c0e62180052884350860012b1d0d3218002ac6b3488600027120002fc4803c8711cc93a874008b2190a1318262804e308da1b06b210a531400e8c86000bf120e0378f02184732474294022c86227cc409ca231c00e8d4521066210002fc4837cdd370f031c022c861278680a0a332000e8d43294cf29400740c9338a5001ce320cd29400730c7330a5001cb318ca29400720c5320a5001c7310c629400714681a0a5001c330cd83c000534c235cf0000cd2fcd63c00011cb2340f00030c294c3294691acc232c682fcd5314b2344d9324c731000f0cf0,0x1064c604c183101205c6831402018c32c828210070d8480380090808030011ac2e09c5a17c2b0d0151940c000bf028f00501931813060c4048171a0c70080630cb20a08401c361200e06c009098c0941517c5a1342e1940c08808084330a804024370440f0680d19c160d42c01c361200e320002fc0a3c014064c604c183101205c6831c02018c32c82821000908a306c030cc39044081a84f09010080002fc0a3c0840501931813060c4048171a002018c32c8281003a0024263c83068011ac2e1f8b7170643183f10c30188c40f8420bc611a002018c32c82821000908250381c0a48d2a8833045c2e096014741c0db218c622ca700c400e80d124040880c084460c0430fc011ac270ec26020070d8480e02e310251fc090dc1103c0b000bf0280630cf021056038c515c1a31c5806cc80024210c28014741cc721c486000284a0a709c0309424040a61d8041343b0c40b038c50301a31c0d06cc8080450bc420f8841a07f02469000a810cc901886094a3098011ac5417823098c50ac340542731c2c0d4160a0c8210002a04308c380bcb124c450803102c0e3140c068c70341b320790e0682100010cc901a094a4250ec302cc9411821310840004332529095870e06f0cc75070291b86d00182e08870dc03090101003a0107808825001896358f01888611868243100c5d140ab1ec006340661808214220046b154ba0542731c53148b608c2631402018b218022104310b8c321000908290d8011ac3d0f03b000a888c310447d1042218038014741304b12886000bf0501931813060c4048171a0022c84e0280630cf021000908a90b82e11c310dc84014741304b128860d8c9000bf1580e31457068c71601b32000328a910c4e11c2e0d8310dcc921005,0x10c800008010000000c0601c04000020042a0240080c002a40000400014040100802805000840247f0200a002080001c0246f0186e1b40000087028810280b001890045100406000830146331405002490282900000424090240000089020080000001c073b00b0140002406384f00280b000480142d0040b001820086c02800e0c00000bf01c0601402000c802c44004005200a23c01000cb01c1f0040031c0607801000c50141d0040030c020a833044040240f000bf028f021014064c604c183101205c680080630cb20a07c1e8ad0940c00242004b4164051d070218011ac2e09c9906c5b2ec1619c0d068c808cc002ca82301c0a48e2b04900c240400402437044220940803c21080002fc0a3c014]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_maj3 : ¬ FormulaSat F_maj3 :=
  checkW2_sound F_maj3 c_K_maj3 10 c_Sw_maj3 (by decide +kernel)

theorem lower_maj3 : ∀ t : ℕ, HasCircuitSize 3 f_maj3 t → 4 ≤ t :=
  LinkN.size_of_unsat2 3 3 f_maj3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_maj3

def F_2 : List (List Nat) := enc2Th4 (LinkN.rowFun 4 f_2) 0

def c_Kw_2 : List Nat := [
0x12dd2a949e1090006e70000005d00000000000006e60000005cf0005ce49d6e53cc0000001bf1490000000000000000000000000000000000006e40006e353153000042052f5cd20c0003cb6e26e149c0006e032732620b3726df6de00049b0006dd0002566dc5cc6db0000000000006da0000000000005cb6d90002dc00032552e00000041f5ca3710e25c93706d849a2db6d752d2a820a0d61a200000000022d6d66d50003ca1084995c86d427f6d32a72555c73c914813c0ef0b26d252c2541003c81be00022c12803513b52b6d11a13c718822b6d03c627e08803e00049841e36f25300036e41d1e541c41b6cf0006ce00000052a6cd4975c60000000000000005c56cc4960000000000006cb0000006ca6c90005c40000004952da6c85292a615f0000000000000000000000006c70006c60006c50006c436d3c51e40006c36c241a5c33243c40ff4196c10006c052800027d5c26bf6be0000000000000000006bd0005c15c05274184946bc41722a0fe1bd0006bb6ba6b95266b825212736c3236b70004936b64160b14155bf5be3c36b54924912510c509e0b907736b0000c40000a405a0311470d55255bd1a036a20910702b0260004905bc41448f4132080761bc0006b40000000003692d90000000000000006b36b26b15bb0000006b05240000006af6ae00048e2070cb0000000000000000000000005ba00000027c48d15e0000000000001e308f1175b900052300052232241200000000000000000000005748c6ad00025004004b0ee48b0000002a50d40652a400048a0000e12a31e26ac48900000015d04e04d1e119f00000007102c0870271e06ab00003d0180140004883210003c213a1390000000000004110000000000005b800000000000011600000000000001d0000000000000000000000000001380000000000000515b70000000000960000000000006aa0000000000000ca00000000000004800000000000007a27b00000000002d1df00000000013701600000000000600000000000003c5b627a02402a01c1260aa22901e0100860fd070106007002064025,
0x102f00000000037f0000000000000000000000000000d70000000000000000000000000001770000000000005f400000900000054400b70a00000070970800000000005200000037e0004a925a4a81c60000000000000000000007070007060005f33d800000000000000000000000000000000000000000042d0000000000000001a800000000000000033300000005d0000b300014100011a0000000000000000000000000000007050000000000000000000000000005f20004a707e00018c00042c0000000000000000000001a75432b407854209f70418b5f10007035f04a67020000003d70900001ee0005ef0005ee00037d5ed0000000005ec0000007010000000000000000000000000000000001620002b305542b06a0004a57000000000006ff2830001400002590216fe0724a42e60000000005eb2b20000000002e50393d60ab5414a300000000000037c0000000001a60000f30202e40414a20893d53d42b11766fd0000005ea1ed0321ec04c33214e42a1a50006fc42914d6fb0006fa14c03b18a05c3312b054053f0000000005e937b0000000f204310d0bb2af2e32e25e85e737a3d30f13d20004280005e65e55e40000005e36f96f86f75e20000000000006f60000000000006f500000000000000000000000000000000053e0000000000000000000003d13306f432f0001c50006f332e2820000000000006f20000000000000000000000000004270005e153d5e06f15df0005de53c6f042600053b0002ae32d4a11c45dd53a10c1a41eb4250000005dc5395384245375db5361196ef0000000000000005da0000000000000000000000000000005d90003d02811c34a032c0003795350001a30002ad6ee1755342e132b32a2ac16117412b5d80000000003783771c26ed5336ec4230f05d76eb0003295d620e1ea1c125832837607d14b22f10b00042249f13f25710a3750ba00016012a07b20d0006ea3cf22e11814a18913e3ce2ab1e913d05b0000005d52801c02aa2e02df5d43742de1e81e71295d34215320006e90005d23cd0601e60003730005d10006e8000,
0x12bb7532f412d1f955575200007f2360c84bd17943b1ca00043a4392147510000e32f32137501f861618f74f74e5540002f200033b4bc43874d74c00074b00074a7494bb00000061574874700074600061474574400000000074300000000000000000000000000000000000074200000000000000000000038e1f70002f10000f40000004ba0000000000000000000000000000000000006134b92f061238d00000074128661174000055321200043700000000026200073f73e1c973d38c00038b00038a00061000000000073c00000000000000000000000000073b18e60f43673a00026173900000000033a1c860e3e20005521ab7383890007370ce5512ba0007360000004357357345502ef2ee7332b90003881f62ed60d60c3390be1631f543418d0003872601f44337322114b82b860b25f0004b74b654f7317302353e172f60a72e6096084b54b472d00000043200072c0000000000000000000006070000000000000004b372b0000000000000000004b254e3e011c72a25e6067292ec6050000000000000000000000000000007282b70000007273860000000003852eb00060472625d72500000033800054d00054c7240000000000000000000000000000000007232341f36036022ea3df3de4b10002e938400054b25c7226010007210d972054a60071f4b05ff00071e0001aa5fe3dd2b671d43171c71b1012332320003374303830005fd12c3dc2313db2e838233642f00038125b5495fc3803354af00000000000000071a0000001f27190000000001f10000a60005fb42e1f00000c70005480d85fa4ae1a90000000000000000000000000007180000002300000000000007170003da7160007152100007140007130000000007120000000000000004ad0000005f93d90000004ac20f0005470000001c77110005460cd71070f0005455f870e4ab0000002850cc0002b510e0bd70d4aa1783345f70a511b0ac0001ef70c70b2842e70000000000005f60000000000005f50000000000000000000000000000220000000000000000000bc0000000610000420000000c6,
0x10000000000000000000000000000000000001426240001cd0000000000000910007920000002170000000000000b51ad3930000000000000007910000000000000000000000000000e43920000dc0000000006230b40000000000000db00000000000012e00017b00000000000000003628d2670006222fa79000000000008019100a56278f00000023b07300078e00000002800078d00000015000005300000000000000000000044800000000000000000000000000000000000000000078c00000000000000000000000000000000000000000078b00000000000000000000000000000000000000078a2660006210000000005610003e80000000007890000007880000000000000000000000000000000000000007875600007860000000000000000000000000006200003912f900028c55f78500044700078478328b55e19000034000078200000000000000000000078155d4464c500000000000078000000000000000000000000000000000077f4c400023a00055c77e00000000000000077d0ad00077c2160002650000000000000000000000004450000004c377b23977a00000000077900000000033f00000000055b2380003e700077800077777600039021500077500011e55a10f4440000007747734c20000000002f87720002be7711ac00000000000000077000000000076f1cc00061f76e26455976d00076c00000000000000000076b00044376a0000000000000000000000000000000007690000000000000000000000000000000000007680000000000007670000000000000000000002bd28a76655876561e00014f7647633e661d0000000000000000000000000000000000000000003e54420004c100061c00000000044100000000038f2f70002bc76226300076176033e75f0000004c04bf61b00075e00075d75c44000000000000061a0000000000000000000000000000000000002f63e475b55700000075a00043f00075933d0002371cb00043e75843d00075728961928800000011d43c3e300033c7565564be0002877556180000da17a6172f5754,
0x10a264b4dd0000001310b63537ce2c706324400010430614445a16a0693052920005790620681695781b364a1560007cd08b0674596491030000ae00064839b1687cc5771d33f14dc6470004db09b4da7cb0004580000007ca0005760000000007c90000007c80000000000006466450007c70a14570000006443520000000000000000000000000004d90006431b20003f06426414d830464000019663f26e7c64d739a7c57c435163e2911954567c37c27c10000007c000063d0000000003030007bf13000030257557417f1fe5734550f77be1674d63501d27bd0003990001551d12900007bc09a4d54d415463c0a800034f0c97bb2c61d02c506603034e63b34d7ba15334c4d31cf07c4d27b926d0000d23987b845445357200030163a6397b70000004520003ef0007b60000000000004d16380000000000000000000000007b50000000007b46371027b37b23974d034b7b10000000000000000000000004510007b01ce0006366357af4cf3004ce6341fd34a3490004503487ae4cd44f00028f2c45710007ad7ac00000000000063300000000012200044e26c57012126b4cc24328e3ee7ab1fc3962ff7aa63224256f4cb2fe7a911019444d7a87a714334721f19363105e0003ed0f624124015223f06c0e82c356e34644c3453ec23e16617e56d7a621e7a50d13440d03eb6307a42fd1653950000000007a32c20000000000007a20000000000007a100000056c7a079f56b00000000000000056a4ca5690a044b79e0002fc79d00000000000000000000000000062f4c979c23d00062e79b0002c126a44a62d0cf0002690004c817d0001b134379a1fb0000000005680000000000000000000007990001201b07980002680a721d0000001922c062c21c56712f4c700039479711f7967950f516400000062b04f7944497935660490001af1ae0e717c21b3ea0e606b62a34208a21a3414c60e521909900000023c0000922181fa2fb0000000005655640006290006286270000000000006260000006250000000000001510000000000005630000000000002bf3e9023000000000,
0x111311230e2460f80eb00000081600000065b8152ce3a235c3a130d30c2cd16d1341b830b46629729646512424546408c30a11100000000000081400065a8132722cc4eb0000000000003fa30946327135b1ff0000000000000000000000000000000000000000000588124ea4e900e81103481007480f0470373f935a0ea1d60bf19a04416c2701b70940540380560af05002e06e1d580e65901b00500d80d80c80b00000080a80980880700000080601f01a00329513329401900c00435903a09301301100804601509703f01202900f01706d8050008040000000000000000008030000000000000000000008020000000000000000000008010000000000000000000000008000000000000000000000007ff0000000000000000000000007fe0000000000000000000007fd7fc0007fb0007fa0000007f90000000000000000000007f80000000000000000000000007f70000000000000000000007f60000000000000000007f57f40000000000000007f37f27f10000000000000007f07ef0000000000000007ee6580007ed0007ec0007eb6570000007ea0000000004624616560000000000000000007e97e80000000007e70000000007e64e87e500000057e0000000002cb1830000000000000000000007e47e36550000007e200000000057d4603080000007e10000000003073a00007e000000026f4e73580000006540000000000000000007df7de4e60000007dd00000000039f1996530000007dc0000000001981580006520000006513f84e50000001970000007db00000000018207900045f00000039e2ca1b600000000045e0000004e42c92c80000000002937da0007d935765000000039d00000000064f00057c7d84e30000000000000000007d70007d600000000000000000000000057b7d50000001810003f70003560dd0000000000000000000000007d43550000003f60000004e245d3f515745c0001327d31b564e3f40d30003f37d200045b0e94e17d14e000000000000000000064d0000001b457a0003547d01804df3f212308164c00016b7cf39c4de1d4,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084058c4f483f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022458b00000000000000000000000000000000000000000000000000000000000000000000000000000000067400000000000000000000000000000000000000000000000000000000000000000000067300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083e0000000002471462991703a83a71851840f915a1ba1451d72042230000000b731246f46e0004f346d46c0004f24002983112033101153a600067258a46b58946a20283d00000083c4f16712015884f083b00046920013519d00000000003383a04a2d008d09800000000000000000000000000000019c35d83983883767066f66e66d58758683683583466c3ff66b0008334ef8325853a52cf0000000008318304ee00000082f82e66a00082d82c82b00082a8298286690000000000000000000000000000005846686676666655833fe3a482758282666466358182582482382282166282081f81e81d66181c4ed3fd6603fc81b65f81a65e81981800000000000000000000000065d3fb4ec8175801b927422216f16e11415930f65c4683a346757f27319b221220,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004fa3ab4034024f900000000000000000000000000000000084b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa4f867867700000000000000000000000000000067684a8490000000000000006758488478460008450008440000000000000000000000000000000000000000000000000000003a94f735f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004014f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008430008424f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059058f4712d100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047029a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058e58d00000000000000000000000000000000000000000000000000000000000000000084100000000000000000000000000000000000035e000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000067d84f67c84e67b84d00000000000000000000000000000000084c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059267a404313591679000000000,
0x10000008985040c200006f3ad0000006875980c10000b027700000019e1860000000a309d89700059700000089668689531900031800024b6851725962d30003170000ec68447368329c0003160002d289436127600000022600005f89304529b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089289100000000000000000000000000000000000000000000000000000000000000089088f68200000000000000000088e00000000000000000000050350200000000088d00000088c31500000000000000000047200000000000000000000088b00000000000088a00050124a1bb0000000000000000003ac6810000000000000004062751250000000008890002052250fa00000000000000000059500000000000000000050024917100000000000000040513608e0000000000000004ff0c009c00000000000000000000000000000000000000000000000000000000000000000000000000000000088800000000088700000000088600000000068000000000067f00000000067e88500000088400000000088300000000088200088100088000087f00087e00087d0004fe87c00087b87a8798780008778768750008748738720004fd87187000086f86e86d86c4fc86b86a00086900000000000086886700086600000000000086500000000086459486300000000000000000000000000000000000000000000000000000000000000036031400086286186085f00000085e85d00085c4fb85b85a8598585938578560000000a9855854853000082852851850001059000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x18c18c00008bf8be5aa8bd5a94823bc0000008bc1870000000000000000000000000000000000000000000000008bb8ba0000008b90000008b85a848100000000000048040d3bb3ba31f40c0000001dd1730000000000000000000000000008b70000000000008b651347f3b900069c8b500051247e36731e00000047d5a747c47b2a120647a5110000000e00750000000005a60005a50000004790000005a40005a340b51040a8b40003b88b33b73b63b52d731d00069b3665a22a03b410524f24e1dc0000000c30fc0000000000000000000000000000008b20005a169a00000000000047800029f8b10000000000000000000b88b00000000000000000003b38af0000000000000000000000000000000000000000000000000000000008ae00000000000000000000000000000000000000000000069900000000000000000000000000000000000000000000000000000000000000000050f5a00000000000000000000008ad0000000000000008ac0006980000000008ab00069769650e0000000000000000000000000000000006950000000000008aa59f3b215c00000000000000000000000000000000000000059e8a92780000000000008a83654771db0000000000000000000000000000000000000006948a731c0000000000008a624d69329e00000000000000047650d2d600000000000000000000050c0000000000000000000002d500000000000000000000031b00000000069200000050b15b0000008a547500000036400000000000031a00000000000000000000000000000000069100069050a3b100000000000000068f50950800000000059d00000040929d0000008a459c68e0000fb0ed00000000000000000000000000000000000000000068d59b0000000000000008a34743b00000000000000000003af40868c00000059a68b0000df0de0000000000000008a28a18a000000089f89e00000040759900000068a0000005073ae3630000005066890000001da36200089d5052d489c0000850840000000000001d989b24c0000000001d889a095899083688,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008dc8db0000000000000008da0005b40006a70000000000000000000000000000000000000000000000000000000000000000000000000000000008d90003bf0000000006a60008d80005b38d76a50000006a45b28d66a30000000000000000000000000000000000000000000000000000000008d500051f8d43be0000000000000004868d351e0008d20000006a251d0008d10000000000000000000000000000000000000000005b10000000000000000005b05af5ae0000000008d06a15ad4856a08cf8ce0008cd51c5ac8cc4840000000000000000000000000000000000000000008cb0000000000008ca0002288c91de00000040f00069f36840e51b00000069e0008c822751a2790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c60000005198c50000005185ab0000005170008c40000000003bd4830000005163200000000000000000000000000000000000000000000008c300069d0000005155140008c22d82a2,
0x10000000000000000000000000000000000000000000008e40008e30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c14870000000000008e28e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e00000004103c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005218df0008de0008dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005200000000000000000000000000000000000000000000000000000000006a90000000006a80000000000000000000000000000000000000000000000000000000005b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_2 : List Nat := unpack 12 c_Kw_2

def c_Sw_2 : List Nat := [
0x12703c02383503891ff07587887a4fa8590a80004302a83f82703c02383503891ff07387787985508100042e2a63f626e3be23634e1c63891ff0738768784fa8590a80004302a83f82703c02383503891fd07587587705800042c2a43f426c3bc23434c1c43143891fd07587487605800042c2a43f426c3bc23434c1c43143891fd07387387585508100042e2a63f626e3be23634e1c63871fd07587287405800042c2a43f426c3bc23434c1c43143871fd07587087305800042c2a43f426c3bc23434c1c43143871fd07386d8724fa8590a80004302a83f82703c02383503891fb07586b87085508100042e2a63f626e3be23634e1c63871fb07586a86d05800042c2a43f426c3bc23434c1c43143851fb07586986b05800042c2a43f426c3bc23434c1c43143851fb07386886a8590a80004302a83f82703c02383882003511c703d86786985508100042e2a63f626e3be2363861fe3511c703d86686885508100042e2a63f626e3be2363861fe3511c703b86586785508100042e2a63f626e3be2363861fe34f1c503d86486605800042c2a43f426c3bc2343841fc31434f1c503d86386505800042c2a43f426c3bc2343841fc31434f1c503b86286485508100042e2a63f626e3be2363861fe34f1c303d86086305800042c2a43f426c3bc2343841fc31434d1c303d85f86205800042c2a43f426c3bc2343841fc31434d1c303b85e8604fa8598550a808100035034e1c620185d85f8598550a80810003511c685c85e8598550a80810001c94fa85d8594fa05800035034c1c81c431420185b85c8594fa0580003143511c485a85b05800031985985a85508105800034e34c1c61c43141ff85885985508105800031434f1c48578588550810580003141c78568570580003178558564fa00035034a1c81c231831218a2018548554fa00031831218a3511c259285459200034e34a1c61c231631218a1ff85385359200031631218a34f1c285285259200031631218a1c785185105800034c34a1c41c231431218a1fd85085005800031431218a34d1c284f84f05800031431218a1c58e4,
0x10182cd63804f35b3a030c00f00b02d85b4967eb8583942d80af0c01fe01b01206d85c8570850101d44fa8518558e40600bb02e04100e005015016000b2aaf2abb50b50f52834c6cd0012400307b645116407500f6ce6cd02d85d85c8578e40600bb85185502e04100e005015016000b2aabb50b50f5281fe1fa4f06b17eb5837fd2797803591d51992286580e90be04300c0040000e826a26c26e2703f23f43f63f8b2b5b55b57eb35c83883783666f66e66d66c8858397fd00043a7d18087fd0004037808077fd00027b6588067fd0000e74e90a97ea4e900d0330730463792927ec4f246c46b06f7d926e7807f318138f5b57eb8114e881080f80e00c00401a6587fc7fb7d17ee000b9b7fd0a97ea4e966b58483082e82c8853d22927ec46c7fb46b7d106f7d965033e7ef1812147ee000b9b42f7fc0a97ea4e93fe3a482f82d82b8298850f02927ec46b7d106f7d939d2f77ed1974447f0000b9b42d7fb2923d10a97ea4e966a2ce4ed66982a8286688857ec06f7d94e31cb65739e0ac7f1000b9b42b7d18037d10005d07fa8027d10005ce7f98017d10005cc7f88007d10005ca7f77ff7d10005c87f67fe7d10005c67f57fd7d10005c47f47fc7d10005c37f37f87d10005c07f27f77d10005be7f17f67d10005bc7f07f57d10005bb7ef7f37d10005b87ee7f07d10005b77ed7ee7d10005b56576577d10005b37ec80c88500043d7eb80b8850002b57ea80a88500011f7d98048850009447d17ea7f46577d98097fb7d18057ec3972937fa44e0927eb2170967f91ac06c00c00401a65880d7f27f17ef7ed000bd388588785508100042e2a63be2363861fe34e1c63f926f0e388488605800042c2a43bc2343841fc34c1c43143f926d0e388388505800042c2a43bc2343841fc34c1c43143f726d0e38828844fa8590a80004302a83f82703882003503c12370ad88188385508100042e2a63f626e3861fe34e1c63c12370ab87b88205800042c2a43f426c3841fc34c1c43143c12350ab87a88105800042c2a43f426c3841fc34c1c43143bf2350ab87987b4fa8590a80004302a83f8,
0x135f48231f2440393220b003005901700065d00518b34c3151ff11b26c3f45463bc74601b01200c06c3e80cb0e514d22f23c42b45f7f50a97ea19b19688504b2562286586f64395776a56f815d0ca85c03c0131c40dc2652ca15f1291861053044e91b511d7d17ed1191827f72b00787ee5b331f0001c326a3f22a234c03d34a31549f4b21ff11b3f42b00e470757f74504910e07e06142102f03400620100201a17235f2f731f07a2440393220b003005901706711d7d100065d00518b34c3153bc1ff11b3f42b08c60e574402910023100038e38249f4d738438638881e74312503e85985583d17702711a2cb0452840bc0570440160150050001c300518b34d70b0236147467456137447430003c83ba4b94f15298706b500f6b57a610621d0740002063151fa4a220051320450d0736f001b0120be0d722f23c6f03f455f57c7f51a809f32e0dc2652ca7f77d100011b27566e67203d34a3504b20e36f87772e33110a97ea1a51967ee5e155a1431054e91d23793d20f006f7d935664f61e7d17ec0000e82a270970273b2aa2ac57b6f70f23e60b61967ee0001218c92b15e16657fd5e10003f20e83f83f63f42796f601b70b2832e600035434a35049a7e36cc2797805836676667fd0003f20e83f83f63f43fa2795e10632190131880072c12d85e35641380850101d44fa8518558e40600bb02e04100e0050150162df2286586cc0436f86f76f65e100042a2a270370570770b7203f2b2aaf2278abb6380011d90033617b63764516ce6385e100704f84f0600bb02e04100e0050150161176cd1bf2565e500042a2a270370570770b7203f2b2aaf2abb2776cc00f02d85d2b410d3080452840bc20716447a0016cc00b003000b2aabb50b51334d0742041fa7b685d2b410d3080452840bc00f02d0b056e47b000206abb51334d2041fa0796cc85e5a55a45a35a23b73b62000000631340ab11a09801352444b2cd02901835b3a030c30b00042a2a226a3f2b2a03e38a18a3121c350d34d2056380290182cd63804f35b3a030c30b00f00b02d5296cc4965c5000b2aabb5286b06ce029,
0x100034f2343bc3f426c42c2a41fc3140403847fb8570df2a00010030390760307fb00034f0741fd80085707420500034f1fd0737fb0066a11d010751c0000ae34f54a2377772797808265816636627fd0003f20e83f43fa4002777451c40dc2652ca7f77d17fb77708d7460677ff20c24831970b06300709c1fe0a201402601356154302202112503e85985505704401601500501c0001c300518b1ff11b26c3f42355470ad2787076a511c1304c274504913212805f2381540cd58d2530344e40aa19300123f05904b0030393220b06a50a97ea19b1968857fe1191827f72b00787ee5b38c57ef0311b511d7d17ed0001c326a3f22a234c03d34a31549f4b21ff11b3f42355470ad27870757f7ff01b0120730d709f0ca1401827f785c03c01322f23c15d42b45f7f50001c334c03d34a4b211b2ad7fe6f66645827fd0003f20e83f42797fc35f4441972b11577f060c63b0ee0a73280063a677708d20c2481c004804c0630a200701402609c3272f902c0622371817ee7d100201a7a64811054e90672440393220b003005970b01701312503e8598550570440160150050001c300518b1ff11b26c0e270757e7fb35f48231f40b1720001c400518b34c3153841fc11b26c3f40ab7a60d709f0ca1400a97ea19b1967ee8857d10400f50c41192b001b01200c06c3e885c4835ab0001c32a234c03d34a4b21ff7417532a42a62b00736a52566a506722865815f12900065d00518b23226a3f234c3151ff11b26c70757e2742722787771050621c004804c2371817ee7d14e96f815d0ca85c03c0130001c303d34a4b211b0e42757460011840030393220b02fe2511740802151977f02286583276215f30622371817ee7d11054e977715f12934505900065d00518b23226a3f234c3151ff11b0e470757e26c27850f2746a524531e01d0191b815846622011101a0393220b074607e2797800c75817fd2286581c402202101c0dc2652ca7f715f1291c956154316812c1692371817ee7d16a53bb00065d00518b23226a3f234c3151ff11b70757e26c27850f2740e37770062011cf02f034172,
0x13fa8c63c22024d6af22b018b00511b4d94df1c48063812300970160154c11770270050a411902202101c1827f78601750787ee7440138060850102714fa3f90630071ae4aa65980a0003bc3be2363f43f635026e0e542e49f27223a3fa8c63c22024d6af22b018b00511b4d91c404080d0e50cb01b0121fe06300709c08501080c4fa80400035049f4d6af218b4d91c434c04034e65901b0126594ea000350af234c04034e1cb80c0e50cb01b0124620630071ad15c00035049f4d6af24d934c04034e1c780480446b0002a842c42e42a2b243250e4d62b012180b0850102cb4fa30870b000af218b0051c434d80a85e5a55a45a35a23b73b669a5a10630070e50bc01b01206d8571fe17b0860850101d44fa8568e400002e04100e0110fc0a80810580003ba2323f235026a42a4d6af218a80901b0126592228062cb0850101b64fa8560c502e0328072b81531473e61817ee3e10f62a72641977f006f80435c8856857d904405e02402801601500523a1360002392a83500ad42c42e11c49f43943250e3c54d62b000418b80806304e04d21a06a02b3930d30004d64d94dd1c58070631ff0bc10d21a06a02b8571ae4aa0004d63144d934f8060a97ea3314290002a82b250e4d62b02a22a62aa2a473f8050a97ea33142945e7ed46d4f246c0002a842c42e2b243250e4d62b02a212180445e1eb7ed5868850004395462b178e13607f02480378e0fc01106c1900a80810580003ba2323f226a42a49e5435438928940fc01106c1900a80810580003ba2323f226a42a49e00378e35708f06f0b60497d926e7f3000b622785538d340043856186189327529a12503e85985505702407f1360fc01106c0a808105819080300023234a3ba3f226a42a2a249e54305707f78e12503e8598555435610fc01106c1900a808105800049e00580302301e8496740060023bf2797801c94ec3c03fc3fb7fd18c27240f19a1f321f000b622393f427827140088e8563fe49f80200147c0030040451c60cc5a67fb8001ff85700034c34f2343bc3f426c42c2a40743148010070638638628570451c60cc,
0x135c88580826d32656119425500640f0023bf7d926e33f0e81181053c04e94867d17f3000b622393f42782714008280010df0e703007400050e0763151fd82600108417d02508300007618b50c1fb8113134630251060003ba2323f226a42a2a2b2a18b0053151c234a1ff81080c80a2710850104fa000350af218b0051c20401c61c480e0631630e023b03c00003e4d54da0401c767527978067543a84802301e46b80e5431531473e61817ee5611942550060023bf8091082dc5b435e4ed88514d1b511d06180d7ed06f7843901b410b7d926e33f0e81181054e94867d17f307327240f19a22021f4ec3c03fc3fb7fd000b622393f42782714002ad80f08501048804e4fa03c34078380a0738070880787ee2e51577f067421a2af2c71ab1ce25e02700502403502c38702805323a1366570003500ad49f43911b8592ad4d618b3c380e0850102714fa3f965900035049f4d9af24d61c418b34c1c20407830630a209801309c00003e18b4d41c36740a97ea04b4bc27978067484784684514d4332c422b4431a454321f1082dc84435e1750787ee14c1b511d06180d7ed2821987f106f70351f3901b410b4c435c88580826d32656119425500640f0023bf7d926e33f0e81181053c04e94867d17f3000b622393f42782714003c546b7835f03077f446d0a97ea80b7844f228a46c55d46b0002a88d542a2b22b012170370344646e3077f40008d51212ad7845417843113077f40008d51212af80b3072b37f45868850005554392b18080a97ea04b14d1b57ed1191827f71750787ee3190002a82b28c74d750f18b2a44b22b011b8028061073c93fc3a80b93a91c958f4033598088095b41b643512f41e23939e7f18072b81531473e61817ee3e10f62a72641977f006f80b51f44555c35c8854c10c71f478e7d926e7f302301e67580218c5431082dc3fb7fd35e4c406510e55957815f56119425533f0e81181053c04e94867d10060023bf27240f19a22021f000b622393f427827140088e80d0850104882f902c04e4fa07017b0a280d0003bc3be2363f43f635026e0e542e49f27223a,
0x130982a8568578e402e04100e8290330400787ee02d0110fc0a80810580003c83ba3bc3be2322363f23f620038835026a26e0ad3c00e542e42a4012af11b1fe1fa31418a82b14209d08b00f65a30c000200b2a5111fe1fa2023858290230bd1f480905502901804f87217506507e06111d1b504b0e703000120000324112600f00b8290330400787ee02d0711577f07ed7d10530110fc0a80810580003c83ba3bc3be2322363f23f620038835026a26e0ad3c00e542e42a4012af11b1fe1fa1c618a1c434e38238482a0631d600704804c3c21422cd0290183a13a00890860850101d40110fc0a80810584fa8090ae0003ba2323f238835026a42ab2a5111c618a1c438238420582906304e04c1a90075932821987f18588570890860850101d44fa8568e402e04100e80905502901804f0110fc0a80810581238294ee8850c35431920cd15411c1304c24e40aa1930b000128d2510711577f00030f50c40400787ee7ef7d180d4632440330251060300590003c83ba3bc3be2322343f43f238835026a26c0ad3c00e542c42a27240123a2af11b89185985d1ff6ae06304e04d2b800700c21b20e0b30470972f33dc3d36ae2be01c2063930d380f3e102338703502c05712503e0160150058598550003c83ba3bc3be3c027223a43274189185985d1ff2028213c631418b82904405712503e8598550850102cb00c0160150058588574fa8560001ff31418b1c480f0850104ea4fa46235a00c31331946b31f02403202e0c502800e0bb06023a1360005430003ba3bc2322343f43f235026a26c42c42a11b3823841fa1fc31580d35f70b0170130000003bc2343f426c42c2a43841fc3150051c346b06b74301846343a2797804bc8434ec3fc2441236a80013441060f50c400f00b84258f4030336a782612503e85985505781115105b2c71ab1ce25e02700502403502c3871531473e618102823a1360fc0110530a808105802301e16204b2c422b44346b27219a2206570400a97ea80f1a454321f1082dc3fb7fd35e1750787ee14c1b511d06180d7ed2821987f106f70351f3901b410b4c4,
0x18598550573600160150050001fb31418b82b21817709718e25d11902202101c1df0172b702325e0270050630c200700c0fb75b02a0252eb02436002800e0bb0602750000003c83ba3bc3be2343f426c3c042c27223a4327532a41fb20283388c8543c631580d00c00e0bb06080a35f0000003bc2343f426c42c2a41fc3843150051c475b80d30a1b703302a19f02700582c75b39237e09502403202e0c502800e0bb06023a1360005438300003c83ba3bc3be2322342363f43f23f620038835026a26c26e0ad3c00e542c42e42a27240123a89b2af11b2b051a89185985f1fe1fa8068061f400c02403202e0c502800e0bb06023a1360002b84350230bd18c54306507e06111d1b504b8260037ed7d12d582b8290330400787ee0003c83ba3bc3be2322342363f43f23f620035026a26c26e0ad3c00e542c42e42a27240123a2af11b2b085985f1fe1fa3153fa20282c30b80d00f00b0003ba3bc2322343f43f220035026a26c42c42ab2a11b1fe1fa3152023841fc82b82f2b148713927082e1750711577f00691987f185605e2d10b30470e30c982982c0334ee88514f03b2f31a71501154e77f838782a00c04482d44e0400787ee03502c0b409505712503e01601500585985582b0003c83ba3bc3be2322342363f43f23f620038835026a26c26e0ad3c00e542c42e42a27240123a2af11b51a8918591fe1fa31483054c28e8010971ee2830003bc2343f426c42c27223a4322a451a314aba49b4ab3fa2aa3c21ca20234c34f82f0973a100f00b1041ee2e61ff48713900020027223ab2a4321fe1faaba49b3fa2aa3c21c520204182c02901838321b20e0d306324e54a1fb12687200120044e20500f00b82c00704d03f4ac01b0122700003be2363f620038835026e42eb2a2a651151551751a1fe1fa1c6af234a3824a44a74ab1c520238434e04082e0012032c35270f549000007651151a0094a04ab20382d0630483c214221c5261212cd0290183a13a0000388b2a51151703e3826616673840407ef20582c80c2cb2228570850104fa856000350314af20091c21c482a00f00b30b,
0x16040015878698688e402e04100e02904f0110fc0a80810580003bc2343f438826c42c31418a2a438634c38c07638e1fb38255c85884f8566ae00b35854d8368578e402e04100e0110fc0a808105860480d44555c0003ba3bc3be2322342363f43f23f62003882a835026a26c26e55555358d8d342a2ae31418a2a483383708804e04c1fe01b01206d82f0890868090140260130a97ea19b8857d108f3571750787ee06f8300460110fc0a80810587d980626e7f30003ba2323f22a835026a55555358d8d342a2ae18a34e2a43821fa1c38360a97ea1a62b33077f47843907d13d22927ec0002a855558d2ae2aa2a42a212183059302e04100e0110fc0a80810580631340ab11a0070452840bc0003ba2323f226a42a18a3821fa1c303a2a234d82f06f8a47d947400042a11c1c32a38060ab4a904585084f00f0ae0100851d44fa8568e402e04100e02d0110fc0a808105800020031418a2061fa1fe1c26ae0015870033588068561ef4f202954d05504f6040c60a50450640ed0146ae2eb02e04100e0110fc0a80810580003ba3bc3be2322342363f43f23f638835026a26c26e42c42e42a31418a2a48331fb80d86e89f0003873f226a3ba23234a1c231218a42a1fb0734f206f4f27d93f737b7ef8d986a0003ba3be2322363f23f626a26e42e42a1c618a34e1fb3871c234a07580601b01206d85785f02a0250630072761fe0af0850101d44fa8568e402e04100e0110fc0a80810580003bc2343f435026c42c31418a2a43841fbaf26ae0630af34233728e0980132b702305327608501005502901804f3851cd1e318b45f7f52eb1101d44fa8568e402e04100e0110fc0a808105882b80d4ee8852b11570c354314610115e0b21827f72101ce0e208a2bd2c705b17d0250011420b80400780030332421bc80655c4bf08f1ed35712f3e33534c339e6ae4451531791032371817ee0f61ca16a2151977f00691987f165706f80b7d926e7f37d10003c86d06d46d63ba3bc3be2322342363f470870c70e3f23f620038835026a26c26e0ad3c00e55538d58d342a27240123a2af82c12503e,
0x126a26c0ad3c00e542c42a4012a431511b2ad8591c234c34e68502202101c0000d709f2061401827f701b01235a0730243b202800e0bb0608ae6850003c83ba3bc3be2322343f43f220035026a26c0ad3c00e542c42a4012a431511b2ad8591c234c34e03d46c46c8103190043e90707831770270050d702202101c01b01246280e07355c2f902c02403202e0c502800e0bb06023a1360005430880787ee0003c83ba3bc3be2322343f43f220035026a26c0ad3c00e542c42a4012a431511b2ad8591c234c34e03d1c468500c00e0bb06001008548804e4fa4680c20003154a14d91c234e04155c33542e3134ed8853192f105a06603d07b8112107fe54735f8260bd06507e06111d1b514d0e57ed0232b725e3331ce0e208a2bd2c72af2186577d100300407320609f1401827f702403202e0c502806d01b4a95f94ad70c23a1360000003c83ba3bc3be2343f420026c0ad3c00e542c49f4012a431511b2ad85934c1fe7e77e57fa03d46c01b01220e0b304721b3d90ce08e18a39f7f40630073930d32e51577f027004e04d0880a97ea19b8857d108f3573d303502c1750787ee06f46c7d968582a00c04405e05712503e01601500585985555c60444526e7f30003c86d03ba3bc3be2322342363f47083f23f62003882a835026a26c26e0ad3c00e555555358d8d342a4012ae3147288303a70002a855558d2ae2a40092a212146c06f46c7d91572b17f000042c11c2a56041a809f0ca1401827f706300708908680901b01206d8570171fe04e04c0880a97ea19b8857d108f3571750787ee06f8300460110fc0a80810587d980601402601360426e7f37288370003c86d03ba3bc3be2322342363f47083f23f62003882a835026a26c26e0ad3c00e555555358d8d342a4012ae31418a2a455c0a97ea19b88501f1532ed1420b80731750787ee06f8300467d98a011055c55d3907d10550030186ae00b16b0231b60100851d44fa05385885285584f8568e402e04100e0110fc0a80810580003c86d03ba3bc3be2343f47082003882a826c0ad3c00e555558d11c4012ae31418a2a43861c2,
0x12b01750787ee2b11577f047442739c4474617fa7d17fc3a33fd7fd01b01206d0110fc0a80810585b485a8573c00171fe01402601300011b26a1c32792380403ba23268512503e8598550570440160150050001c331418b5b401d0195d25316e85d13cc4d91720063a60024da6b501e3f81356264102c12d81c54600a97ea19b1968850202ac0802151971577f07fe70b06300709c1fe0a201402601311902202101c02404402800e0bb06029a1827f72b01750787ee31f47442739c4474617fa7d17fc3a33fd7fd08d00000011b1c32793153c07fc3c0806000b622393f43f227151f22865820d32700026c26a4a151127026e2782747084c40a97ea5e95597d103104b14d1191827f71750787ee14c1b57ed31900011b2a818b4b250f4d75478c74860230bd1f418c0003c83ba3bc3be49f50f4d73c08564457fe06300709c1fe0a200011b18baf24b234c2ad1c340f7031a62b33077f406f7d926e7f368544572851f26d32682c01e1472a741e22019a0341073c907c1603783fc6a76a85b407a0ef42227219425500640f0023bf3901b410b0b915f8281bd54321f1082dc3fb7fd05a2aa4c433f0e81181053c04e94867d122b000b622393f42782718067fe70b06300709c1fe0a200c8061531791032371810a97ea19b19688508f35733f7d17f311902202101c02403202e0c502800e0bb06023a1365431827f71750787ee31f3190000003c86d03ba3bc3be2322343f47083f22002a835026a26c0ad3c00e555358b42c42a4012ae31511b68527055c2f902c80a07368570c02403202e0c502800e0bb06023a1360005430880787ee4a41987f118a39f7f40003c83ba3bc3be2322343f43f220035026a26c0ad3c00e542c42a4012a431511b2ad8591c28060850102714fa24f11f1ff0bc10d46c0000451c60cc1ae4aa0003503150054d94df4e51c234f70c08e0ce3d906300780e3f900035018baf20054e51c234f03a04046c08501080c4fa15c1ad0fb06355c2f902c02403202e0c502800e0bb06023a1360005430880787ee00707346c0003c83ba3bc3be2322343f43f2200350,
0x12a41fb12680022300f00b00469d55c08501048804e4fa0c20000411c2af23154a12002022045151fa4d95f302403202e0c526662178f5f302c00018b3154a05d10290181a904e04d3dc03502c1920010030f50c412328d25100f00b00410482b29f82a2d105712503e016015005859855474010000af22022040413503882005115151c23144d902e04100e8e40851d40110fc0a80810584fa8560000001cc1c218a4740290183831910641fb04f0110fc0a808105825c1fc0fe00120000324112600f00b8298580a411a0ab13403c0170130000a20af0c0000b2a20220404138820051151551d1c33c04c815d61164141f42635455f57c7f502355209e39f7c505327219a2200630072c12d86b501e62806c1c54600a97ea19b1968850202ac08021519714d1b511d29149e34c22b7ed0460110fc0a80810588e31750787ee2b11577f04744d95d142739c4474617fa0063a600226d32653a1562f83067f47d108908680921f3f81082dc61385a0174087fc3a33fd7fd15a0140260135b43c000011b1c327957402301e3390714d520960e5745c987b21430f58248500600209a3cc11211101d0196e86a80691987281145d81b34c339e7f142739c4474610531af04a1c54607fa82985d0040400a97ea19b1968850202ac08021519708804e04c0462b01750782b11577f085885782f0c008908680985a15a01402647403c0170130af68540802d6a73f85d23a63280622371817ee7d17fc3a33fd7fd0370110fc0a80810585b43c000011b1c327923861302301e61460e6134d973857437000609a05f24529364600011b65d3f431426c0b054854e5603c23ba4df34c52938423572802301e65c3fa81657f1b8000b620b03c23ba23f6e857473a02301e22116d1131580067be301324000b620b054e3c23ba4df51723d6a801d01927330e30d0f7000b6223223a2383bb6a70064d30a70b14070001c30b05482335d201d0195d25310373cc4d940c0063a60024da6b501e3f862806c2c12d81c54600a97ea19b1968850202ac08021519714009f1a80ca06300708908680915a1827f7046,
0x149d55b5440b023b7931b12ef02301e22116e16d1130060024d7530000b623ba3bc4d84e651e5495570b023d75801d0191b815846622011124531e000b622323153bd62124531e01d0191b815846662118911100d7387584c339e7f12bd2c76577d10006672323ba26a3f231550d1fc49f1c434c0053845162ae4d84dc4ec4db50b51351b2a411b2b15550e873d78f1054e906622d12228000050d5165870e857c2777584c411410b15617308032818306200004126a4a15113f458158558d5490e973a22865832a1c40dc2652ca1600a12151971a30d22f83067f41054e97287fc11d1b503102f0347ed4c24e40381540cd7ef33f35708f2901c802301e3e10f60d50201577f00f30a01be05c1827f74b64b54d208700620175b48200200d7a67f368502202101c0006281892bd2c76577d10006673ba26a3f231550d1fc49f1c434c0053844d84dc4ec4db51351b2a411b2b155573d3bc2760e87382286581c10b90671180e80ef0b500026a49f4db27627826c57e58258a0e57282797800e221243c18e0270050000245a03e869908a28816a12a2151977f033d1311ea2f83067f47d11054e91860003f231550d4b23f44dc11b54557c0e826d6852286583fd58066166065f65e65d4817fd00026a3153f56282cf09244d5858855567585807fd61300048203422b11d1b503106518c02301e18d12f41e0541987f12b815314701f0787ee27219a22000630332600200d26c3c57ed7d149741c0006673ba3151fc49f1c434c0053845162ae4d850b2a411b2b15555452396211051144e906707a18675b00018b3151fc1c434c0053842a442c3bc23457e3f46130290183a135b3a030c30b004613000af21c21cc1c41fb38c61408583e4fa58a000af21c21cc1c41fb38c20461308548b4fa24f0001c21cc1c44a76665f31921a958b00128d2510030f50c400f00b0044880850104fa15c7935f300c00e0bb0605d10c20000411c218b3155112002022045151fa60e38319148a0da0470240b70288af1fb1260010df0030390760300744f300c1d400004118b3152045151cb1fd488383191,
0x17f11054e93050d904935c8857fc2461a51967ee06f7d92c97ed805428000b6226a3f22a24a75193f44d650e2a811a2aa26c2a454954f55155f2b073f6e506f6564a87fa7d92c90317ed00011a5615472b15ef02f0340310a97ea19b8852e209132005205103b3567ec1a45432242743ab2c937c4e67f35ef68000620100217261302a0250242220282753dd1f211f6141ff2cb4a52f762101a00400c1d40f911d39d7ed06f3077f47d96e57d162812482b47405604a0000416671fb2ae1cb74d5ba27f1e775b4447be35f62101a02015705c42c4e77f803a78f81102a0255432240f927431a3dd26b1f21bc55c27119148a0da04756b5ba5621153ea38009132005205103b10f0d811e48917a17607928e3371b052239237e0956141ff2cb07773a5d105d0b800108400300400c0836281242371812151977f02f830601f0a97ea19b3077f48857d14a411f1987f111902202182b01c0242220281d427547405604a1827f72b00787ee5ef4a56910000416671fb2ae1cb74d11b6e502301e2107417c76e525e02700500002429e3e88b01ce1aa0f60d526119520a00620134b172000b623ba31550d4b23bc4ec54d55555b55d54423535f01d01925323e2320e619e1462c50311b511d6137ed1b95c60993c527d15280d02202101c0270051cd2b662e5b91cc0601e358507d45f7f505c1827f77fc03a73881154322427431a55c27119148a0da04756b5ba56211510f0d811e48917a17607928e3371b052239237e09573a5d105d0b80010840030040832371812151977f02f83067f47d101f0787ee35f3fe88562812462100d3dd1f211f61402a0251ff2cb00c82b0242220281d42750f947405604a0000416671fb2ae1cb2a411b2b15552762347be2101ce0060c81472cf4c03e44f67be75879334b7c501a000b2a2323ba50d4b249d3bc2ae4d84e651e43654955755b27854427623426d0b080d4eb6e8000b623ba0b023f7c52101ce00634b0c813b2cf4c03e440001d01901a000b2a23250d2ae51e43654955727854427623426d0b023c23a23823e7be00607b22a3513cb0000ae4b2,
0x15ca5c005205182b03b02700502436002804627547405604a5ca0000416671fb2ae11a5d906f2923797ec7d94e637c6f47f30006671fb2ae04111a2aa5ca06f2925e67ec7d92c853e65700049a49d11a2ab5c02286585d96325c000108400308364c61963c5ca5eb6537f25df4c827b32b0db0d64de2f53013701614e57f15dd4e13e43ef5cc5f16547f51054e93050d90a70ee04935c8857fc2742461a51967ee0a97ea16f06f7d92c96e55ef09a05f02f0340062010021727ed6948c815b6ac68002a0243600280160150052753dd1f211f61401462862101a0390d40250f98ca0913c10857054fa0c282b12447405604a0000416671fb2ae11a2a82aa6f45f01e722e75b3bc51516f06f7d92c96e55ba0c224d7ed00004118b2a23151fc0053843f43bc2ae2a64d311a2a82aa2346ac6f72460f12927ec0a97ea0002a22ae2a62a82aa2b01212a47027092ac5f061314c2c93fe88511d39d7ed7387d100018b3151fc1c434c0053843f43bc11a2342b15ba74102a0253dd1f211f6286216f401a7016ac6325c009132005205182b03b23e2320e619e5432240f92741243ab6141ff2cb14600108400300400c08370239f7f45f02160500242220281d427547405604a5ba0000416671fb2ae1cb70561314c2c93fe88511d39d7ed7387057d10002a23151fc1c434c0053843f43bc2ae4d64d350e2a811a18b2aa2347411051144e914322e55a5e106f7d97d118675b6043fe88500018b3151fc1c434c0053843f43bc11a2342b111c7386f724622e1e775b3bc0f12927ec0a97ea42942851506f7d92c96e57ed00018b2a23151fc1c434c0053843f43bc2ae4d64d350e2a811a2aa2342b07050a97ea19b8857d12e23567ec37b3f77ef06f45e7ed7d914c0002a22ae4d32a811a2aa2b073e6e50a97ea19b8857d12e23567ec37b3f77ef06f45e6e53b115b0a70ee30137063c5ca57549d5ef09a05f02f0340061dc0021727ed7d9694000b6226a3f22a23154a75192ae4d64d350e2a811a2aa2356f42286585d964c6195eb6537f23741b21ec32b6f47d67687056557f95344de2f51614e5,
0x14e906121364c0006672af50d1fc5115815855172ac58d38c3843154d34d720420100504157e0e26533132ce2f108a28118063228242a2bd2c72652ca7f706f1962e37ee7d92c86577d110563c5d10a70ee5ca0024e90f701a03d0876130c224d5e805b3a48855d94640333dd19d04a0000000416672af50d1fc5115815855172ac58d38c3843154d34d720420100557e0e23f464c73a0fa00004118b51158158558d4a13f45490e963c1050fa4e906605a0ec3132ce61c0f703d0876133a48853e50001c218b34ab621fa2af2a41fc2a257c3823843151c434c00557e3bc8a363229921054e1b862101a000b2a50d3152013bd5d90061dc1720000ae3150ac2355ca8292951b7000b2a1fa1fe51138556b19806926b1f211f6140140c282b1bc7f106f1962e305d0b80010840837ee7d92c805b81100303347405604a63c6570000416671fb3dd06561948611d61344415b44501e06b10017b0704820c31466020cb54327431a10d4683e713d02713c14e6320db0d655b26b1bc39e27f3ea3800913c11e755718032d2652ca10573a5d105d0b82371812151972f830601f4e91865ca22481102a24d3dd1f262812462101a0f969e1912a456b6af10111b56948d0857054fa6140140c215e0010840030390d402508307739f7f402042c4e77f805c0a97ea19b1968857d14a411f1987f111902202182b01c02436002801601500527547405604a1827f72b01750787ee2b11577f06915d90000416671fb2ae63c2cf18d7394eb01a000b2a4a75162ae4362763fe3c363234d1bd00646a09701601500547405604a1cf00066749f20238a1ca3522aa4322723fa5468570ac3c26190232102b725e0003c83ba50d49d3bc3be4d53c08545eb01601500547405604a09725e4b646729473d38900066720249d38a1ca3522aa4322723fa3c14824453892900650003c83ba49f3bc3be4d750f5465520ad35f02301e1f63e10f60d50f30a01be4b64d208735f02202101c00620175b48231f00201a0926367a60000006673ba31550d1fc1c434c0053843f43bc3be4dc4ec52211b55554d55d55b26c,
0x14d820331935563219d01a6c86ca56211524d2652ca6013192371812151972f83067f411d1b504b0e70c38037ed7d14b03ea38009132005205103b0850564fa48d56911b1012d902202101c02403202e0c502800e0bb0606220c96bb0b21827f70c20290182cc12112016c1331b730a03360e04a0000400787ee41641711f0711577f01bc0000416672af2a407569f11b57c31563c2d02344b31b862101a000b2a31520350b3bd4b07644b03a488563204a19d01a3dd02a19f02700500030a1b70330c224d5d90000416672af2a42a251158158558d52357c3152030054eb57e50b0e23bc6011054814e906121300031557e0e23f55d92797802bc45638d47049741b76518e7637622f108a10563c5d10a70ee5ca00201a61302a19f0270050000c224d56b00400c02d3dd0590c38034e900004166742c2a451158158558d52357c31520300557e50b0e23bc8a23fc3f44b02cd2980290185fd7253497213956fd6527f043071b63000f00b0334915d147405604a3a005d2e31967ee32334855e80b31106f7d92c805b6575d92290fd3dd0000416672af50d07569e4a46c244908e82a85c85600f00b0040144930e30c905712503e01601500585985547405604a3232290fd41800004166769e6a43143a03da07205712503e0160150058598554a447405604a23d20802901829600f00b31f2e93a01f211f0fd56b0333dd2290400787ee4b026b0691987f10000416672af50d07569e11b5d908583f0140564fa64c4f000f00b31f4b02e93a01f211f26b0691987f156b0330400787ee2290fd3dd0c204a0000416672af50d07569e11b3154a40297226014932e91334b0000b2a69e82738c3842033a00290183a13a0000b2a38238838c38420531f35563204a19d01a31f3192bd2c705b6570c224d5d92652ca7f76532371812151977f04a42f83067f40913c100f00b3a12cc0fd11d1b504b06b74380302403202e0c502800e0bb0606220c90006010290181f211f4b017b07056b0333dd2290400787ee8c72e926b0691987f17ed7d10000416672af50d07569e11b3150781c764c105481,
0x112503e8598550574a40ba3567ec06f45d3306016577d91980694cb1f211f7f102d47405604a0000416672af20338d07362204910e02f0342f530137033c4a809a05f5ca0023a37fd4b02ce8850f76132f75d935563270630a1b711d7d162101a0001c218bb2a34a1fa2af50c2032a48c657c50e0053151c434c1fc5937582325621050fa4e906605a3130001c218b34a1fa42a2a238257c0053152320e23ba3f24b01390913807a341314f03b0852224fa8565d103502c47405604a00004166720338d07350a0094a454368368268459523a1360240280160150050001c218b34a1fa42a2a23820040083a020821d00100356211f3dd4b04a40335e847405604a2c805b6573a00000416672af50d6011424915d112503e85985505720302d0400787ee06f2987d900018b2af11c2030795e817a1760796f000b5406517ef06f7d92c805b6571980694cb1f20290182cc16c1331b730a7f102402878c70812503e85985505707200502d36921d0010030004de18bb2a1fa2af50d0742032042000785622cd1d631f30b35b30c000041b2a2032054a42cd31f2d347405604a37f4ae2fc00f00b4122070751642ae2927ec00129806f7d92c805b6570780404a47ee0030334b03dd0000416672af50d2023a060e12503e85985505756201601500547405604a41641711f3a04b00691987f109e39f7f40711577f006f1962e37ee7d92c805b6573dd0000416672af50d2025114a43232ff00f00b1d60010030040140562422290fd3dd00004166707420251751d69e3a02ff3a00012424a411f00300b0040143dd10485d85c10d0bc1ff0852224fa8565d103502c47405604a00004166750d07420251751d00956210621d00112100f4170004de0762061fa50d0742025171fc20069f4a423d2e74d90711577f010600f00b41711f3190331210400787ee2d103502c29f04e04d41610482a85c85601405712503e01601500585985563c5e82bd2c706f4e542a1204a47f17d92c805b6577d147405604a3dd0000416672af50d0754b01a91924900290182cc16c133000b2a0750785113824a0384,
0x130801402b07014c3313450a339d7ed2bd4e326557d0b24cf25d02202101c0293371b052157027c1ed4e67f37f706f45d6577d90780400f525000100316551901829529646556203334003c0270053a019d3dd2ce88537a33003502c5d16017ee7d147405604a85631f4170000416672af3821fc4b004910e2f530137033c5ef0787ee09a05f02f0345ca0023a37fd4b00f76132f75d93556323a02ce88503502c5d111d7d16210001c218b34ab621fa2af2a23821fc38434c3151c47402a48c657c59323263c02912b23000038e3823843863884d549d81c5191ff0bc10d08527101405685d85c4fa04a0000416672011c631f0010031922b531f85c5190f50c40400787ee06f45d3306016577d93f764c00f00b6260335626223dd7ef0000416672af3821fc20041763c87658488537b5af5ad5ac69f69d5190d811e41744c0015622fd1930b00aa0000416672af3822001ff74264c17a17680f0794893a019d4743dd2ce88537a3306012220852a34fa5192a21e10000416672af3821ff66341760e4744d901405604a0400787ee6220711577f03dd0000416672af20420035038811b31f4d962285c0400787ee0711577f006f45d3306016577d931f0030b054814f03b54912d07905712503e04f8598554740290181235622440330c208558b41711f2290140564fa51904a0000416672af3822001ff38838c63c0013ea0ba3567ec44c0aa3f77ef0000762af07869b81b82311d31f31f35b2cd30c000b2a07838220562600f00b0331d662220810602a3446013dd0000416672af07956248e05205112503e85985505702d03b3a019d3dd2ce88537a33060130a0332030d00ba3567ec5e847405604a5620000416672af2036220850566aa19f17d4fa03c01734012b1656010010036220290182cc16c1331b730a03304a0000416672af2030785621f31622d04201e56133a449d10811d6281ba5626fe39d2bd4e324d82600326557d0b234a2d902202101c7f77d11c53ee4313946b36264100854fa07017b7430181b713316c2c20c38033a019d3dd2ce88537a30a03304b2c97ed0c2,
0x17e27f600075011b6546547f500074f1216c27e17f500011d8d674e57c57c7f50008d611b45f45f7f500074e11b3073077f400074d1216bb7e07f400011d74c8d43063067f40008d411b39f39f7f400074c11b6b37df7f300074a12126e26e7f300011d8d34e64e67f300011d74b3573577f300011b8d374b6af7de7f20008d011b6ac7dd7f200074811b4e54e57f10007471216aa7dc7f100074611d8ce39e39e7f10008ce11b1981987f100074611b6526527f000074512169d7db7f000074411d8cc1971977f00008cc11b1571577f000074411b6516517ef0007421216506507ef00011d8cb3f73f77ef00011d7434e44e47ef00011b7438cb1961967ee0007411216577da7ee00074011d8c81811817ee0008c811b0780787ee00074011b45e45e7ed00073e12139d39d7ed00011d8c72c92c97ed00011d73f1b51b57ed00011b73f8c745d45d65700073c1214e34e365700011d8c52c82c865700011d73d2c72c765700073d11b8c52922927ec00073a1216947d87ec00011d8c33563567ec00011d73b64f64f7ec00011b73b8c34474477d10005988e169178b7d10005968df68078a7d10005948dd6587897d10008da5932652657d10005928db6537877d10005908d964c7867d10008d658f55f55f7d100058e8d73903907d10008d458d2f82f87d100058c8d533f33f7d10008d258b63277e7d10008ce5874c34c37d10005868cf61e77b7d10008cc5852152157d10005848cd4c24c27d10008ca58355a77a7d10005828cb55955a7d10008c85812372377d10005808c911d11d7d10008c657f4e95597d100057e8c72bd2bd7d10008c457d2797707d100057c8c522861e7d10008c257b12576d7d100057a8c30fc2797800003f23f43fc3f63f83fa3fe4000a912585985500031a3143120a80a97ea0002ae2a62b22a82a42aa2a22ac2b008522865800026e26a27026c2742722762780810854fa0001c41c21cc1c61ca0580fc0a808105800019218a06f06f7d900012011c11a1051054e90000e20e80e44171f31622993726376066245f45c46133a449d10811d6281ba63c01a,
0x14fa85b4fa00034c1c420135031478a8544fa85900035034a1c231218a2015925928590003121c218a3517898538550001c634a1c231218a34e1ff78785285500018a1c231234f78685185500018a3121c719b19b8857d10001202b335c35c8850004392b366f66f8850004312b366e66e88500042f2b366d66d88500042d2b366c66c88500042b2b35865868850001202b14395855858850004372b17808358850004352b177e8348850004332b177b8338850004312b166b66b88500042f2b13fe3fe88500042d2b166a66a88500042b2b177a8328850004352af4ee4ee8850004332af7708318850004312af58458488500042f2af3a43a488500042d2af2ce2ce88500042b2af4ed4ed88500042b2ad66966988500042b2ab76d82788500012042d2a566866888500042b2a55835837fd0000e82794016676677fd0003ff2796666667fd0003fd2796656657fd0003fb2796646647fd0003f92795825827fd0003f72793fd3fd7fd0003f52793a33a37fd0003f32795815817fd0003fd2777688257fd0003fb2776636637fd0003f92776626627fd0003f72775805807fd0003f52777658247fd0003f32777648237fd0000e82753fd7638227fd0003fb2757628217fd0003f92757418207fd0003f72756616617fd0003f527573d81f7fd0003f327573981e7fd0000e83fb27373881d7fd0003f927372581c7fd0003f72736606607fd0003f527372281b7fd0003f32734ec4ec7fd0000e82713f93fc3fc7fd0003f727165f65f7fd0003f52713fb3fb7fd0003f327172181a7fd0000e826f3f765e65e7fd0003f526f71b8197fd0003f326f65d65d7fd0003f50e826d7088187fd0003f326d7068177fd0003f30e826b6566567fa0007591217057e97fa00011d8e07584614617fa0008e011b4604607fa00075811b6556557f90007571217027e87f90008de11b7017e77f900075611b6fe7e67f800011d8dc7546fd7e57f80008dc11b4e74e77f800075411b6f47e47f700075312157d57d7f700011d8da7522ca2ca7f70008da11b1821827f700075211b6ca7e37f60008d811b6c8,
0x18560f50c40000416672002022041ff31411c5114d965c2f828b2b36bb4c32392b26aa4d92bd10e1eb2281ab1894e35592383d56500b678b0f26572375e10851d46010720050e30c947405604a3a710560e4286fb6fa4290000416670092323ba26a3f226c3f42a42343bc4d64d84dd4e511c51107926e2363be51251451651d73f78c2435d57fc0003f23f454858027978b0813785791830f818441762200004100926a26c4a74e507926e51d58058c5860e227865c08110b4a032b17f2ad1b400026a26c4a74e526e51d58c5862780e562208110b4a032b17f1616aa2ad1b41a66bb4174d91ec14b4e32e46507fc24600026a3f226c3f449c4a74d64e526e51251d73f1212b36010814223741b23cd1023762c600026a26c49c4d626e51257f57d5832780e34d92dc4573d76fe01d0191b946a60101f56207f1364634d911f01a09244d0b30470206510540851d435c6573d303502c47405604a45e2826520000416670092323ba2a42343bc4d84dd5110792363be5145162a62a82ac11b60e4fa55138618c16e000b6200923223449f4a423654d23e3c356202301e4352605620004deb622323ba2343bc4a04d82363be54954f3c60b03c26012b81533c802301e46701d0196e852d41e12f0060025730004deb622323ba2343bc4a04d82363be54954f3c60b03c285e5627c5671000b623ba3c623f46315965c4fa1f52ee46300260d1c757318d0004deb620092322344a44dd51107923651451654d54f3c74d901d52c2a70f60064d901900234f000b620092322344a423654d85c3c023c23e4fa01d1445880002400092322342363c023c23e0b14d912f52d0065890004de0ae54f85e3c40aa23d4634d90140562b51922fe04a00004166720020220469869d35031451107530a00f81430b30a464463309000b2a1fa3834b000f00b30b6224644633090335623dd0000416672af1d40a803e05782a85a0141d40581044b08564fa47405604a0000416672af38256265107160e04a00005d09d0010740a30306226265623dd1054e33306011b504b8260030334b00000416672af382315,
0x123200115963334938408c00c77e7683fa00d4a032c0001ca49faba4a74b34d64de4e54eb4f03522b12ac2aa0b123a23c23f20451c2776e11ca1d341716727f1253567450801746636ed00d4e92c955a3f76324e633f3064c21970201fd36f3952e80290182cc16c13300100321d36900f00b6267d61596e163f41d0d104264f2532c50311b51a015203a2c71051456b307700000926a3f21fa38249fb2a38426c3f41fc49c4a04ac4d64d84db4dd2002b15490b123f5547d97d92f427e0990d93a67d800000926a3f249f26c3f4b624a04d84db4dd5490b123f55457e58258a58d54c5852766ed6ed31259100026a26cb6227823f2764003a67fc3a60003f23f40b12797d808140367900026a26cb6223f27640026e2742786ed7286ed4170807d81d31ca0a92ba1f812c2f300000926a3f249f26c3f44a04d84db4dd0b155457e58258a58d54c5852763fe8917d90811732022e00f83a641716a00000926a26c4dd0b15852763f88940e270c7d802901823223e0596031fc3c337f0cf001003164207123000382b2a3844ac4d607851d50b50f1ff7d610564f0420d141c6fe3d74572dc0002b11200b12397d17a30197c513b15300600234e0002323ba234b624a04d88585490b07c778f2ed0003ba3bc4a04d83c85108597be01d2543c81470002322344a04d824023e2366d17a30232b83871f52ec0003ba3bc4a04d83c83c685978f01d0192541bd02f1471530061cf34e000b6223223449f4d85495462360b023e85878c01d3ca1b914432630300004124000923223451d5552360b16fb0063981540cd34e2ed2cf7c501a000b2a2ae3ba51051343654954a2763fe0b06fa3fc0811c15323770b50a933b2865553e211c3d513055a19600026a3f226c3f44a34db26e51311b2b12780e80e574365c08110b15633f39f1830f81740804c215700004100926a26c26e51511b2780e960160e5b02b008845e10539d78c4720eb17124a0570a803e01601500540940a4782d63b50e602b04e04d2bf0d344908e80f47405604a5ae4846a056e28d1212294cd3c30010030393220b030a25185c,
0x160623457136e09113904264f0cd28f22c11e2a20384e410539d1eb34c3c70e602b65102002360d2bf0d316e16d01d7c552c0b30472a77374d50064d44203160d55c84db7be03502c06f19c04e04d01e00d4541663b52d210431529f82a85c8560c500c00e04102e22529b0000410093132b151023654c6d56370290180d854944c0b08765af5ad1230d02070003821c6b2a3844a34db34e42e2362a63be50a5120731ff6330010d02072fd1930b056d00004100931350a51207260600f00b62609229b41314f03b06f19c62f0013a134331f03f10482a85c8560c500c00e04102e22531500004100931350a0721fe56d00f00b0041d620331f03f10482a85c8560c500c00e04102e22589b0000410093131fe0793a12cc20300f8153a10000091fab2a1fc2001fe38b4eb7a36d213b0002322344a04d82405106d14201056570f264f0420d11e46552593f03cc4207c731660b2d600d03502c06f19c04e04d82a85c8560c500c00e04102e2250000410093132b18585494db1052c703a1521a023d3da1066510201fd36f2fe25100156d0596cb6066255b772b56341009777b2f34eb3cd14934001708c77e2ba0d93a67d86e10e30c911f1ee14f03b2e61ff3d33fa63321e27e79f5236c900f00b0880f26261596ed2be01c44908e4c92063943686fb7d931529b54368b31831777a26f29f40940a10407200503502c09005006f19c0e602b04e04d11e2a22bf0d331f03f82a85c00c00e0412258560c502e22201d01900d1b91447d11450ee09968a0000410093132b15490b12364206fe3d74573726375ef4db4203ee2c52533450002b10b123f6966af83783807356d6f442c7c86e67b472a5ef4db4203ee4312c525356d2320011593493840000764d64e54ed4f02b10b123f51c6ad38d6330293df72960500038238438e4b34eb3868325ce6ca05c6445ce3963df4945ef4db4203ee4312c525356d2320016333493840290182cc15916c133000382b2a3844b34d64e54eb4f02b10b123f51c2036ed6445ce3963df49409777b6634eb2310b925605c6ca5ef4db4203ee4312c525356d,
0x173361003502c04e04d80f58f1073c90c506f19c04102e7360000410093132b15102ac23c2043c426e85b86685238c2396e108118331074e0720054741f73400174171692ba04e04d7285432d231631831789611e2a24090582250101d58560c502e22276866500004100931326e27057e58258a5813fd6de0067b73000000ae0b08526ca5436dc4177cb16700088b7030e857a6d46de4cb1f27a92e80297207a70000091ca2323ba26a3f2382aba38426c3f42343bc49b49c4a04a34a74ab4d54dd4de4e33522b17400b023654c23c69d2023868620733be51326e38838a6d201d52f41f0002322344af24023e23623c6de5730f808151f01d6d26636644171d37560b304706f0114c21970201305556dc77b6ff05457318d12535611d1816d428f0cd0384e455a3f71054e318926c6440197c50064547bd33902301e00d38b38a38945e0000091ca2323ba26a3f2aba26c3f42343bc49b49c4a04a34a74ab4d54e33522b17400b023654c23c2023be51326e38a5165158626de4170683753101672de0970001caaba49b4a035243220238a3c22aa57a58123a3fa6dc3cd1490977620001caaba49c4d535243220238a3c22aa23a2756d202933754c54b00038238438e4ab4e338682a6cf0012c35703370290184eb16c13329f5276cf1411371b032145e01f4a40b40956440720057c54d44203162d60194db7be2d23b503502c06f19c04e04d01e00d00f00b62609221e3a129b31f03f10482a85c8560c500c00e04102e2253150000410093132b151023623c1fe58f6c900241f1c858f01d6de7c56cb00d0002323bab2a2343bc4af4e32b111a0b023623c6db6cc20351b6cf02301e1c838b6c900252f65b4673a20003ba3bcb624af4e32b111a0b06db6cc51b23b6cb1056c24a63ef35708f19400660d0000ae2b111a0b06db6cc6df8636c901d6cf3c500023223449c24023e23623c6cd6441054e318926c35708f4550002b111a6db8636cc0ab60d01d6dc2550002322344ab24023e23623c6da4a40290184a44eb16c13300f00b6263a131f03f63309221e12d07910d0bc1ff3fe5ea,
0x14db7be2d211103502c06f19c04e04d01e00200d16620956210482a85c40d52c0c500c00e04102e2253150000410093132b15105ad0011934920cd2415250b304700f00b62609221e3a129b85d40e51d1043151c70232b911e2a273512d07928f1aa34f0060021d01070384e410569d25845e01f4db7be03502c06f19c04e04d82a85c40d0c500c00e04102e22501e1121fd20911100d52c2d20000410093132b151054d56200f00b6263a15252411c734f31f03f63329b09221e29f12d07910d0bc1ff3fe37b6062345710cd28f22c11e2a20384e400645236e09113904264f02322156254331831777a16d11358f0b30470b40950027c54d44203162d601908f35710569d2585ad45e01f4db7be03502c06f19c04e04d01e00d3b52d210482a85c8560c500c00e04102e2253150000410093132b151023652c01d52c2a71d10061944a40002322344a44ab0ae2400b023e23654d55223c58f19a02301e1c838b38a3896c945457301d6cb3b51411376510204a46440720050197c500d2d257228e6cf29b29f0180b409506f19c1b03211230920013460c458f4992bf0d363721e6ed2d682a85c8560c500c00e04102e2253160000410093132b151023654c5ad0813a984a1ca75701d6e10cd2ef4ce36c3e002338a38976866508c77e38b12b3da6d222231731840940a0e30c934001711f03f1b03211ee2e625141314f03b1233460c46c94546514a40b40956440720055733162d61411370197c557263389c09221e29f12d07911e2a21648763fe5ea5af5ad5ac10d0bc1ff4a30206e601f4db7be2d23b503502c06f19c04e04d01e00d48f09113920758f4992bf0d382a85c8560c500c00e04102e2256370000410093132b151023654c0736ed1050b626421539b2e02bf0d34e66320e84231b03214176de3740e602b25704e04d18345e0000411c52b174054c2756e610e78e2bd1b20b610518111d06845e0002b17407067080e36de4170682572971672a909113908c00c00e77e6de51f40a3184e92c955a3f76324e611d18112535610569410c6dc00200d58874041c45e01f4db7be,
0x10815af5ad1a66bb0f16945b01ec39d13f69d4db14b4e31616aa7fc24633257d0855ec3a73b500000926a3f23822a238426c3f42a407638e49c4a04a74d64dd2ae2b00781ff38683374b2ac2a84d94d97b100038238438e49c4d66946966ab38657f0e857d5922770755b34171b237439b2e00004d64dd57f0e85842755b04175b239b1730001ff0e858426f5af4171d23731b410b00058c0e857b2715ad4171023cd17f32b00049c4a70e857d5862734db02923223e2561b23da2e723d1171024173f63d000038238438e49c4d669469638657f0e857d5920755232774d93d345e1053570855ec35c0002a22a44a02ae2b074b2ac2a81203b56e55b342808535c26e37c5ed5ee0002a22a44ab4d32ae4e32b01ff74a3a10851d45b035c69437c3574785e714f03b5962e209113964f4d903f80f06f19c0414150b02031d60c502e3460c43a15ea00004100931307930a60e47804e04d2bf0d328d1212295b037c2e264f5af2d63b500d0b40953400171b03213441064846a04cc5c100100300400c00e30a25185c8560f50c403a2c708f3574d903f4150b00c35432d231631831777a05948f09113980f06f19c0412074d40c502e5ad4db0000410093132b15ea00115901d01900d1b91447d11458d22d600300400c00e30a03f4150b00c354368b68a31831777a05948f09113980f06f19c04120725185c8560c502e0f50c44d45ad0000410093132b10b14db52c01e4db4550063501945620197c50002323ba2343bcb624ab4d54e32b150d2363be51b54455211a0b05af4a449a0002322344ab4e324023623e6da56202338b38a3890003ba3bc4ab4e33c83be3c686252c4a43c660d1c84d12100002322344ab4d52402b150d23651b54411a23e0ab3c74db00100331929f04e04d0f549003502c06f19c00f00b6260043a129b31f03f10482a85c8560c500c00e04102e2253150000410093135111fe4d40013952e82bf0d33394d544c0d811e2a20290184eb16c48529f49212d0790cd28f1070384e410569410c3001e465102058e7c500f00b62609221e3a129b85d40e51d0064d413b,
0x1000abb4a1af226a3f22a242a4df6946996a44012371212b329f29f13c00027207626a6946996a427827026e7147084a12747052b00014cd2ad05d4c421d1170810004a127207626a6946996a427827026e71470827470526c29f09a3cc44257b6381d21021b22c60040067bc10743b7cd00203626c27d2f2648000abbaf23f22a242a40123757f57b57d5835982780e329b1d6626000041b2a3822052254741e008617b0324d90000410094d60c50064694b42340021664d533958e49756d1e42093b53162d22d65276c41411373d626e5f16c22364dd1743952e841762234938444908e0294eb16c0013223694945ce29f0182be01c4c920613300f00b62630a29b31f10431533257d0814283175ad0f14095b00e602b2bf0d31ec39d13f69d4db0720050e30c914b4e31a66bb1616aa04901a09221e4d42b066f7fc3182460853d23796943a716f3a159647803502c0b409506f19c09113904e04d1d403f1b03215ea40a82a85c8560c500c00e04102e2250000410093134d94171d22dd39b1730000e857b58426f4284a40196d01171027b91b97c44be7d04282355772f26482364dd1743953e44e15e06354176223490013220815b04db0000412323ba26a26c234076b6249c4a74ab4af4d64dd4e50786946a36a76ab83382582d58c57f0e857d58458658b58e59227827040123626e3b55734991663ef0066423b50197c50002323ba234b6249c4af4d64dd23654754554c5560b04283c734c64426c00023223449c4d624023654754523e0ab3b541710211721d3f63d03960006946ab8330e857d59227707332245e1756e542808535c37c5ed5ee3220002a22a44a04ab4d34d82ae4e32b01203a108845e1053b55af3570002a22a44a04d82ae2b012074b32245e08804e04d10516f4d931731840940a00307200503502c0e30c90e602b2bf0d35ce29b2440182be01c4c920612330a0393220b05af3573a15964780b40950911391d403f1b032180f0c506f19c04102e5ea0000410093131ff2b010569437945e2b000011c2a95af4171d21bf1642073f63d03960015b3106059528,
0x13bd2792c833f30607739932531617943f4be7c16db11d1811052bf45e01f0c813b000041009af24012372a42b12a82a60ab31f2b00f800302a09d0fe00f00b22500402d01185d85c85885782f0c106e75110a1cb2280c008924b19b02b0e60c50000af4740103ce15628c27a06f0324d9183155417068103000041009af254426e89057c58158d27070831841716920210307c0008903f85812713164221c108c8750290180040d810f00035038aaf23824db4f02041fd23c2382ac4304343fc2a83843863c03f83c45120752d20290180d810f37f0cf00100316407508b4ca4140cd0232b928f87b3fe28643b3bd4850061d01070384e41052d239701e13b3251120d11e411100d0001c638a3c234eb2a3823ba4db4e41fe1fd4012371202b15422a650b3150232344534361950776b31f51530060c801f45e0003c23ba0ae3c84e46d06dc3bc2b15420b03be50b11b2d20813be1600a12a141739a00f00b22500402d85d85c85840e82f03d27d0941d80c008940d02b0e60c50000af2a909113804327f3e06d473a08228c27a2ed02301e2b815313b0063000536076dc0021e41121fd20902011130d0364ba33a10c11d0784c215733f39f01f0852d26516b33d235c37904601106f3d108804e04c45e1254475741052bf64f4740100324d9000041009af24012372a473b30a0012008290030cf07500f00b85882f0c106e0940824ed0890e60c53d10af2fc37f3c002d01106f2250330c085d85c85700003f24f1d404007109e4740100324d92ae000041009af273b74174574d2af2d27eb2ae33139d4a77050858db29f28c27a1af04a02a09d0fe3790f03a716f29b0023942d849600f00b22500402d01106f85d85c85840e82f30d03603d27d0940821d80c00893d169440d02b0e60c50000af4740100324d9000041009af24012371212bf00614516620925869d34c12778e0b60000ae2371212b129b26c27d2f27cc2b00430030045ad4281b41431a56571c217f1616aa00663f32538e7d21a66bb0020361662092367ce13f69d41729b1ec39d0f169414b4e32e465037d705667246,
0x18b800023ab622321fd2363bd30a01d0191b815822003687430a0003143501c423ab2a23234c1fd4012362a442c07543027026c3f43893a108173d76500027226a27827026e26c3f53795f031f1e722e0002aa2a22b02a62a41212ac2ae26d3180bd0e70303868406dd28e54b5cb87531f43907e02f0065a700203648022b034000350b2a1fd40107543027038923530a1fb25b3c009e6b300114209d04000324112600f00b22500402d85d85c85885782f0c106e0940820ac1980c008919b02b0e60c50000af07165108535c31f04601106f28265208804e04c4740100324d945e105000041009af22b02a611c2a41202bf1fb25b3c004009e6b30010d00750ba30a00324112607165108531f5aa08804e04c45e1052d207f1de04609113800f00b22500402d01106f85d85c85840e82f30d03603d27d0940821d80c008924b40d02b0e60c50000af4740100324d935c3182bf379000041009af240123737c8732f72c95123b811101a03412774301808b8cf2c20010d00750ba0030e703004b08531f14c1b52e264f0003141c449f2aa4d7b2a3822a24d334c1fd2372b22a62b011d2d21b560466a14c2d231f3182bf000041009af24012372b13793575af37c0002a931f1054e437b8da0002371202a73180290183803ea87487066a2a141773a28c27a2ed75411d0784c215733f39f13011c55a1960341270010033470fe2111953250776b302301e72e0911384531f515313b01f45e1054e40381d010700600231f1120d11e411108b0d007531504f05311e1e12691162bf04230a00f00b22500402d01106f85d85c85840e82f30d00d03d27d09408277a08924b40d02b0e60c50000af0c04740100325ea000041009af24012372a42b12a82a62d213e2c210008c0300010032d23942d80ff3c914d1eb66b77e1780c523534c12708b0d007531504f26911600f00b2250040c002d85d85c0af0cd02301e2b911e1e128f1070384e405387b3fe51e48551d51c8d01120d13001e411130d00d0674e92c90810821ea1312f641716906225704e04c47401004301106f0325ea5d531826c27d,
0x112011b50f23451785854656d78c7c500049fb622323ba4d82365492348585460b05270232ed2b81f52ec0003c23ba3c84d83bc5108594eb0061b939745236e0c825401d019478053037000041abbb622323ba4d34d823654923450a2385424d506544501e19a2720067d11cf0c814700049f4d7b623ba3bc2b112054950f5462394d40d141d7c50003c2b623ba50a54223f4784170681e906713e00058150f51057e0e82773d24170d21c30671090004d74e458d57e0e827537b74386d87331d2c20010e70300003141c449f4d707638e38234c1fd3bc42c2a43f426c07838450e1751056943d24e437b45e1750002a740e74301807f1de08b86d8732f72c95123b830a03703637c31d2c20010d00750ba0030e703000f00b22500402d85d85c85885782f0c106e0940821cb2c80c008919b02b0e60000af47401004b08535c69464f31f14c04601106f0324d937a2c714d0c51b540e000041009af24012b02a640d6940f066860440d000041009af24012b02a611c40e41710218814b4e317f1c20814285ad1a66bb0f147e4092400303ed1261ec39d13f69d7fc2468b51616aa08529840a04f0370432190131af04a00f00b22500402d01106f85d85c85885782f0c106e0940821d80c008919b02b0e60c50000af4740100324d937c31f3a73d169416f2bf000041009af24012b02a611c2a440d4171b225639b17400050e51557f0e858427740908118810214b4e35377ac6be4df3d626e41717f3b526a23302901887386d51851230a03631d0fd5ad1a66bb4280f113f69d3b81616aa6672460852ae16407500100340908b69431f0003143501c438a23a2722aab2a38226a2a22324d44df34c1fd4012362b02a62a41212ac07840a0290183db23d02a1173a151866e3793340cf0751bf1d208118810214b4e341717f3b51200fd5ad1a66bb4280f169413f69d3181616aa6672460852e305d09d65731f0003143501c438a23a2722aab2a38226a2a22324d44df34c1fd4012362b02a62a41212ac3840754090811c23cf00027226a4df51727827026e26c70e3b501d0191b8158220245,
0x10c50000af4740100324d937c04264f40d40e000041009af240112011d54956d05d27e09900115901d0191b90371644d52017d1000041abb076b622323ba4d34d86926992363bc2b11205425490b14573724d04954573d76fe01d0191b959604e04c4d407f1de30a0370360e70300010033b803145d4e906707a4170a112a4c215711428723602065169856d5af37c01f45e0776b340d40e00f00b22500402d01106f85d85c85885782f0c10940820ac1980c008928265219b02b0e60c50000af06e4740100324d9000041009af24011202a411b5b001d6e82541471530066fb0194cd0fe00234e4eb05301e04e04c30a03701106f01a82920036600f00b0041d620385d85c85885782f0c10940821d850508924b19b02b0e60c50001d906e4740100324d9000041009af22365495550795af3724d04954573d76fe01d0191b920159604e04c4d407f1de30a03703637c4440432691165740e703073a28c27a05d09d00f00b22502d01106f85d85c85885782f0c10940820ac1980c008928265219b02b0e60c50000af0010030045af28723602065111d0784c215733f39f01f45e40d40e06e4740100324d9000041009af24011202a411b26c07856d01d0ff03402f0061cf56d0197c500023a4d7b622323ba4d81fd2365495462380b059601d2540c848000023a2322404d81fd23654923823e0ab56d0811a30d21600a14c215737b33f39f13e16841706107e4e945d0310002724d726a4e44012b111b27826c50f0e854744401d6e825414715300659601956d17507f1de00326a2331af04a0fd00234e4eb05301e3ec1a904e04c02901804f87386d44415728723602065130a03703608b01f45e40d40e37c31d00f00b22500402d01106f85d85c85885782f0c10940820ac19868808928265219b02b0e60c500036106e4740100324d9000041009af24011202a411b26c0780735af01d52b7ba1b97d100004123a2322402362b112050f2345470b15962db30205465201d0191b952704e04c0370114d407f1de06f0c503660b60c01f45e40d40e37c06e4740100324d9000041009af2401,
0x10136ae0a30b70324d907602502a05903040e5ed0000410091fd40137c0290183db23d11704f3a185a10403706e36537c51766a66b3340cf0010031640751bf1d20fc26310c69408b24025608112908215f1b22bd10e78e5b31882191022281ab1894e30b604303e0a878b0945135ee0f26572375e15d540d0140260136ae0a30b70324d905940e4b003907603002502a0000410091fd40111c5ed6161e92431793ff08130f43820243907e78e2976152190e21894e378b0944ba33a0f26575ec10404f0433654b00390821af04a5b330a03703e0a803606e37c66a5172375e10fc26310c69421526425869d4c32392b26aa2f828b8080b640d40e5d50140260136ae0a30b70324d907602502a0590305ed0000410091fd4010e25ee0814285ad1c25b014339b17f4176670003141c438a2721fd34c38226a4df40126c3bc42c0e22a458057b58458658c0e85ec02901823387376531d3de26a0fd3cf00100305d09d20d08b3ed1261740e90003141c438a1fd34c3824df26c3bc42c2a470870c70e2775b02b16515b0105000041009af240111c1205d51751040c50030184b036530a03703606e37c2f714c1b50d007527f1671253568290391e91037287fc0945544e92c955a3f76324e641702d5d507f1de06f11e1e15ec04303e0a80825b32792c82f203a2c728643b0384e431617943f4be08f35711d18101f56d69464f40d0140260136ae0a30b70324d907602502a05903040e0000410091fd4010e211d5ed2121173ff08130f1833ce15500004127226a26c54457c88c3f62700e95ec13e0677286674e92c955a3f76324e641700049f26a4db40126c50f0e211d0e85d51052c94e906707a5b05e123714322e4172a12d740d0140260136ae0a32770324d907602502a05903040e8ad0000410091fd40126d5b30291a971c3ec0003141c438a38e3824d834c1fd3bc42c2a43f42343883845110735af00600219425508f3570c81475960311b545700309113804e04c07509d30a03703600f00b22500402d01106f85d85c85885782f0c106e0940821cb2c80c008937a2c719b02b0e6,
0x10f84f137c0000410091fd2b13f411b0e95bd47d0013ed60100305d73a28c27a06f01f45e5b010404f3654b00391af04a60466a06211d0781b361e1980811730804c215710b15633f39f2d718360e09d1260fe04e04c60b1990c508209426911637c04303e0a85741055f12bd6066ae0a30b70325ea07602502a0590300000410091fd2b13f457e59600114259610307c11d0780030395bd0e70c724143d16a1604c21570a965f3fc08160c17806107a1090674177450002723fa4d769769969c6a426a3f24d84e44003f457e11b2780e20e860e0011425960030395bd0e70c73472bb1311a333f39f0a965e12c10314a11d0780003fa6976996a43f24d84003f411b0e80e588e3fc26f60c08114a07c2a11c30d233f39f74506206811d0780002723fa4d71fd26a3f24e44003f457e11b2780e360b10e1eb39d0b60002b18c61215f108114a06811d07837b33f39f0002724d726a4e457e0e326c0e827827627011b5b308114a07c2a125704e04c0685ee07f1de06f08211e1e155a3f704374519903e0a837c7fc0946ae0a30b70325ea07602502a0590305f103a2c72792c86324e611d18101f5b35ed4e92c90000410091fd2b111d60600118400303907603005d09d20d21d02a1170816ee3f210a0622aa1141830f83ce1550000410091fd54457c58a5813f40e95f107a0677287457fc41700049f3fa26a3f24db40057e58258a3f40e20e85ee4175135140612130001fd57e3f55ed49e07a4f6000b6240054623926d5d50a92ba1f82f40003fa3f24d84003f83f451089159600619425508f3570c81475960c50311b54570030390c109113804e04c07509d30a03703e0a806e6ae0a30b70325ea07602502a0590305af00200d0384e469404264f0000410091fd2b111d5495b30060d11e41d01070c813b0000ae54254a5492375af0065a71cf02f03448000023a4d71fd2323ba4d854654923823556d5af71d3ec31d0003141c438a1fd34c3824d842c2a43f43883845113bc07340d0811e81883ce00027226a4d454426c2762707053a111d1691795ee18101f56d69464f40d014026,
0x15131200fd75a4de41717f3093590000410091fd2780e870f7033ff11a42c58660629808540e31f60416f00116474c5761053561250000412aa6922a20762b02b23ff11a42c0e307457b5963cc03708171b3fb73d7227653a3000abb1fd26a2324003f522217510407f1de06f0c50030184b036530a29b00200d60466a6061848290391e924302d13e3045960811a345b16064b1835b00822190131af04a0fc26310c6942281ab1894e321526425869d4c32392b26aa2f828b8080b63cc03706e37c04303e0a878b0946ae0a30b70325ea07602502a0590300f26572375e12220000410091fd2b13f45bd41710218817f1c20814285ad043745199000abb26a3f24d44df4003f427857b57d58458658c26c0e85b041706825711d0786375b007f1de06f03704319903e0a80c508209406e0c104e04c37c5965855746ae0a30b70325ea07602502a0590305bd1056060000410091fd2b13f41202220811a30d233f39f1600a14c21574172223cc74500049f23a2723fa4d71fd26a3f22323ba4d84002b13f457f43811b2780e82745b001d67a5904014f640001a03907603069800023a1fd23240027826d3cc35f01e1111124bc57815f0a92ba10307c11d07865f3fc5616320e81180063f03cc2596550020c813b01d0193aa56d82808160c03145d4e93a600d74501f45e00049f23a2723fa4d71fd26a3f22323ba4d84002b13f457f43811b2780e80e527426c22225704e04c0581040100be8560b72221032f45b00a973976366174176237c11d0780000410091fd3f411b0e80e52756371d010703819655a0b50ef0068d31cf3bd01d84d40256d01f45e3a800d00023a4d71fd2323ba4d84002b111b2785460e523e26f60c1fb25b3c002d03e0a84d92253090a30302bb1311c326911633f39f00114209d00335924112643d16a32a1910640581040100be8560b72224c21570000410091fd11b0e53ff5112755b030a03706e11100d5b010404f03e0a83654b00391af04a6ae0a30b70325ea07602502a05903066a5aa1b361e1980811730804c215710a06211d07810b15633f39f114183,
0x10a30b70324d902502a05966f04901a03907603037c5bd3fb3cc55b4c30000410091fd2785872222bf01402601340e3f755a0b50ef5aa36560604624b66f4c317f5344172f722203703e0a806e6ae0a30b70324d902502a0590495bd71b4023123a837c01a0390760300000410091fd27826f55b55b42a6aa31108540e31f16f0000412aa2a22b02b22a48cf1215aa00620130a00202f03410e2bd1b212948001d0194e83be00023a1fd23243926f23c23e2380e32f770331f76a66f80828b2f845b1a31053561250ad2dd1574c208017300023a1fd23243926f23c23e2380e922210570331f2f845b32c1fc2ea2691160fe1d82c827915511723d3db21901302901804f37f3340cf08b4b000118400316407560c36560604603e0a824b66f04901a03937c5bd5140810826ae0a30b70324d907602502a0590302d71830f82222f70000410091fd27827026e3cc08507160110a06211d0782d765140e35c65731f5aa04603e0a828265208804e04c6ae0a30b70324d907602502a05903045e5bd5140000410091fd27826e0e911b22206825704e04c11d0784176376041c21af04a2a90911380a976366174160604624b66f04901a0395bd0813cc03704374509422208206e6ae0a303207602502a05903019903e0a80b74d937c0000410091fd27827026e0e82f71055182c92f78c40002aa1fd2a22b02b242d60655b42a6aa4c360631108540e66f04901a37c31f04603e0a824b6ae0a30b70324d900b35902502a05903016f5bd4ba1053561256d443760c3650000410091fd2780e870f7033ff11a42c6041b560414c00042c2a536517501830a2d210407f1de06f0c530936540e3cc03708b0d007504b6e509113831f1b510559604624b66f04901a0923435bd22203e0a808206e6ae0a30b70324d907602502a05903037c0000410091fd27811a42c50a2a460c0852ae69440e31f16f0000412aa2a22b02b250a2a41215960290182331af04a04f8738b61e747d31d3651043de26a00108b0d04376d459604603e0a807524b6ae0a30b70324d900b02502a05903000366f04901a37c5bd,
0x11ef0a50452221bf0812dd3a53730ad1253561052bf1140be0f855b00004100942a1200e93f25493f4581af35bd02901805504f4fc4f24fb37c50636200121e73a26606c4516ce5e539c69146011018400f00b0e90811730804c21573a510b15633f39f1140be0f855b0ae02d00c85d42d7870e02a30c60640ed0140324d91ef0a504522200004100942a0e93f25493f4581af311b2bf06232801f45e11d0781053d124b49607337a2223a50ae0550100c60a54ef4742bf04601106f0324d937c7fc5813a300004100927955b78b5813a30f26572375e10002792b11213d100129800334841855e80b3111641bb2ae6943d16ae85d78900000b03378719b78600031218a1fc3f226a1c220438c34a2af37a10564f0ba0d01bb45e0401420b837a00031218a3f226a1c238c34a2af1fb1203d10290184fc4f24fb4ed37c50636200100317d02505b2c710528204f01106f1bc1e315e11003300031218a3f226a1c238c34a2af1fb12007837a0290182e926b3851cd18b3072eb1010b26ca00100303324206965200038a38c2af69e6a66aa07838211b2821056943d12c737a6522820002a337c66836508540e35c37c31f0000e92ac2ae2aa2b02a249608540e24631f0f06940002aa0e92ac2ae2b02a212137c78b5813a30f26572375e110524b37c0000414a12795112b13cc06232801f45e11d0787fc5813a30000414a12795112b111b37c0ad5d404264f1253567fc5813a30002792b111d24b00f00b22500401402602d01106f85d85c85885782f0c106e5810821d80c00890860c524b03c0170130000442220af0000410092791c32bf7fc5814f137c3a35ee0000410091fd2227eb33139d4a770508566f04901a03937c31f46e77d1af04a2bf01402601340e2f704603e0a824b09113860c19836577c61e2225bd3fb3cc55b3942d86ae0a30b70324d907602502a0590304960000410091fd2785ee6e50ba64f31f1b50002aa2a24d32b011a50b11d2f75ee07f1de06f19908272111e1e14e92c955a3f76324e61223780ad3731253562bf01402601340e5aa36560604603e0a824b6ae,
0x100000b26f00018a200b6226b1c21fe54d23f67e7c56a77c301d01949a2550004ab23ab624e35522322362346da67d6e80d145238a2907301ce5620191940004abb624e35445522325422362340ad66e4e945d03106107e0002b111b0e540154764855a19603813011c0002b111b0e540154b63f6326af08f45a4bf0002b111b0e54015533794d422015109201d01926f0375af0384e417916937960c00200d04264f0311b51ca1d36045d70a965667d67e67f77a37c68f68e19935900b00f0ae01047402d01106f85d78978719b78685084f8e40005073b041706605a2792c800031218a49f4d72b11200e826b1c234a23c3fc11d6370060d141b02f0341d10d50000ae54254654d23560c25944257b4616910002b172111d0e34015986060202364dd1974c20002b170d11d0e340158460438e07730664d2f80002b171511d0e34018d46013590a965667d67e67f77a37c68f3b068e1990d901f18110507811d45900b00f0ae01047402d01106f85d78978719b78685084f8e400050741714310a00031218a2b11200e826b1c234a3fc5803791053561250ad1e607811d06210a08165d7215bd1830f876437955b0000410092b11200e95e500118421e05d0b84c426606c06211d1811641bb00f00b0e90ae02d00c85d85c78719b0c60a50450640ed0142bf8570000325ea02b0e60c52221bf0812dd3730ad12535610545e01f5e577a5ee3a55bd1830f855b0000410092b11200e93f23793793fb71b00027227826c26a3f55ee1053561250ad1e707811d06222e0001200e926d5bd02901805504f37f3344ae0cf0010031641bb1bf0ad12535610507811d11018400f00b0e908114a07c2435bd1141830f855b0ae02d00c85d85c78719b0c60a50450640ed0142bf3a58570000324d902b0e60c522200004100942a1200e93f25493f45e500f00b22500402d01106f85d85c85885782f0c106e0c008937c19b02b0e60c50002220af4740100324d900004100942a3f226aaf22bf00118421e05d0b84c426606c0621641bb00f00b0e90ae02d00c85d42d7870e02a30c60640ed0140324d9,
0x11fb5476dd41745822d17d0250013ad0030e936208a0e22792921052c703a07b03d0064730020363af0002b11200e82774011fb2336db02901805504f2e926b3851cd1e353c3f439045f2eb10115e32f0dc6531820010032421bc28012261e1981101420b81e906811d0781056d003700c3420964176be0936ae85d85c00000b0e978719b0c61ef0a50450640ed01400031218a49f4ab2782b11200e826aaf354d27740123e5462326d211d16917918101f67f03a2c708f3570384e404264f0004ab23a2b112023c4e354d40123e5462320e311d6d008165d72170676400027227826a2743f36c44740100942bf0324d900004100942a26aaf26a002901805504f4fc4f24fb77a37c50600100317d02522d0662792c81100d01bb27f16712535672879500f00b5b507a0674e92c90ef0b555a3f71180e86324e62f12f203a2c721323528643b0384e41056a00373420962882360ae02d00c85d85c78719b1ef8501f01f10c60a50458e40640ed01400000031218a49f4ab2782b11200e826a54d23e54623223c4010e5af36be27929203a08a0e267f01f45e37963f3170004ab23a2b112054d23e54623223c4010e54e311b6a012544704239a33a0002b14010e511b54331767f0b45b61b05b801f45e37963f64868a0461e610a07368e03701155b67e85d78978719b78602065168b00200d03a29227906605a4171221a261e19810563731707f1de06f0c51d70931d50104740821715e50000410092b112026b69801d01935e4f524700023a278b6226b23c23e23240068e68b03a29227906605a01d01935e4f563f68e00d60c1cf0206510004ab23a2782b112026b23c4e311b0e523e54254668f37935e01d01900d5af60c67f01f45e02065168b39803a29227906605a0004ab23a2782b112026b23c4e311b0e523e54254654a68e00668c07b03d59a0000ae26b54423368b6f737c04239a33a0002aa2b10e87027092ac0e540154368a0067d166e0c814701d01900d5af60c3970004ab23a2b112023c4e354954d54423e55254a54623254267f2fe36b36f1fd0011597c52730035986ae,
0x11fa0b02333bf6dd00600200d88087f77a37c4b14b235800b6ae85d78900078719b78600031218a2b126a1c234a3f21fa0b02333c16d002301e27219a22021f0003c2b623c43c60b02396be00600288166b31f28823640034f1aa02301e1b611211101d0190936a700d00035023a3c22002782b1af354d27026d23423e3c63880b02322385d501d01900d7d12091a11fd00023a2b112023c54d23423e0b14fc1594fc0551d50640ed0140c60a50457066e805300c27300d5d500031218a49f4ab1fc2782b11200e826aaf354d26d1fb2b10c723f14616807a4e92c90a970888288366a2b12588c25068c11f01f18e40001996d003700c0933420960311b53ad4fc0551d50640ed0140c60a50457061051574c20a112a4176dd00031218a49f4ab1fc2782b11200e826aaf354d26d1fb23e5d501d01903700c5d54006be03145d1052c94e906707a09300d5063ad4fc0551d50640ed0140c60a504570600031218a49f4ab2782b11200e826aaf354d26d1fb23e0e56dd45d5ef09a05f03102f0340068ba00200d8b94e906707a41769c0002b10e826d2355060a970833d1311ea33f39f28816a19901106f21217d0010030390d40253620e208a2792924170a112a4c21571052c703a07b03d00647300200d3af4fb00031218a2b11200e826a38c3fc1c234a3f226d1fb0784fc6a757e21f00d4f277a00031218a2b126a38c1c234a3f21fb0782324fb02901804f01106f87186f86c37c0010036d21100390d402500031218a42a26a38c1c234a3f21fb0782323ba4f20290180390d402504f01106f4fc4f24fb37c50636200031218a42a26a38c1c234a3f21fb3820736d20011590032fe36b36f1fd3451462532c56e805327300d6d26dd04f0556db7456c45ee19900f00b0e90810be0430ae02d00c85d85c78719b1ef8501f01f10c60a50458e40640ed01400000031218a49f4ab2782b11200e826aaf354d27026e26c6e10290182e926b3851cd1e353c3f439045f38206b0010032421bc28012261e19811023f14613e16807e4e945d4176481051b50310e900038a2b11200e838c277401,
0x13c43fc1c234a3f254d26f72972003701106f71c1a11fd00031218a2b112026a38c23c1c234a3f254d0b14fc10564f0420d141b6552593f005f4fc0002b112023c54d23a0b123e7206ae85d78900000b26f4fb15978719b78600031218a2b126a38c1c234a3f20b123223f71c7c527300d71c00031218a2b11200e826a38c23c3c43fc1c234a3f254d3f426f0b071d6ff77a0c70614e945d0310a965e12c10319964841706814a11d07800f00b16b02301e0531aa0f60d526119520a0776b35ef09a05f02f03424501d6ee6a76fb0060026ed03701900d6050ae01047402d01106f85d78978719b78685084f8e400000031218a2b11200e826a38c23c3c43fc1c234a3f254d3f426f0b023e71c23f1464f200031218a42a26a38c1c234a3f22323ba50e1fb6ff28d36b1c70f62a74f277a00f00b16b6be0530ae01047402d01106f85d78978719b78685084f8e400021f00d00031218a2b126a38c3c41c234a3f254d0b02320ad2396fb1961054e40381d010755a0b50ef4173be0002b11200e826f0ad2376ee01d2a73bd0d51d100023a24023c54d26f23223e0ab6ed16b02301e0536d08d400b00f0ae01047402d01106f85084f8e40003af0060025d585d78978719b78614a65e0ea00d54d00031218a2b11200e826a3c43fc1c234a3f254d3f426f0b023360517d0252120a912c1031990e208a27929241706811d0780013ad00336200f00b16b02301e00d05326012f0e10546522851b120b07d3071052c703a07b03d0ae02d8501f01f10c60a504501003f05647400002e04100e01106f00018a2002b11200e83c43fc1c21fe3f23f47083f62333ba3bc0ad5d56ca05c0a04b91485ef09a1e50651f300600200d34f3880002b154d0b02333bd54d00600287c4fd77a37c4b14b202301e6d06dd7060ea5d560554d3586be05300d1b616b4fc03709350626f00b00f0ae02d00c85d85c78719b0c60640ed0141ef0a50452b100031218a49f4ab1fc2782b11200e826aaf354d27026d6e600600200d87e87d77a37c4b14b235800b6ae85d78900078719b78600031218a2b126a1c234a3f2,
0x18b78e400034d0061cf02f03401d01900d2b103701106f00031218a49f4d71fc2782b10e826a38c23c3c41c234a34c3f25460b023223623857201d5c87d11e40d557241a0d104264f10565102000023a2b112023c54c23e0b14fc71c83c7c527300d00031218a2b126a38c1c234a3f223f2b16e84fc05327300d2b15d57290550931b61d50640ed0140c60a50456c404300c0be00031218a49f4ab1fc2782b11200e826aaf354d6050813fb70873d7650002722780e826a26e3f55d56fb1b654d6dd0640ed0140c60a50456c40430be72009303700c6d072e00031218a49f4ab1fc2782b11200e826aaf354d23e3f42b15d520810602507c65f6e16051b61d531488c8912b10ea54d00647300200d3af00031218a49f4ab1fc2782b11200e826aaf354d3f42331fb6d016b02301e05301106f6d00ea00d00b6ae85d78900078719b78600031218a2b126a3c41c234a3f20b02333bc3be1fa6fb1aa34f00600272a13b1076fb0556c40430be02301e16b00b00f0ae02d85d85c78719b0c60640ed0141ef0a504572b1b60531121fd11101d0190930d56a700d03700c2a771d00031218a49f4ab1fc2782b11200e826aaf354d23e3f423272e1c728d36b4f277a34f02301e0538df00600272a13b1076fb6e17290550931b61d50640ed0140c60a50456c404300c0be2b11121fd20911100d00031218a49f4ab1fc2782b11200e826aaf354d2322373ba1fb72b1054e40381d045e01f1530002b11206d06d38580ad72a1420b82ed4f277a00f00b16b02354f0531f50ae01047402d01106f85d78978719b78685084f8e400000031218a2b126a38c3c41c234a3f22323ba3bc3be8596fb00f00b16b02301e0531aa26119520a0776b33880f60ae02d85d85c78719b1ef8501f01f18e40006ff77a6a70c70614e945d0310a965f3fc19964841706807c6e17291d550611d0785ef09a05f02f03401d0196fb0551b60640ed0140c60a50456c40430be20900672009303700c00200d1d100031218a49f4ab2782b11200e826aaf354d23e3f42326d471d71d71b4fc00031218a2b11200e826a38c23c,
0x126606c05d0b802901804f33642f23e1464092fe36b1ec39d0010036d25861105e514b4e333257d02515e00f00b0e908142813f69d5ad1a66bb4960f108531f31837c40e0f06942bf04637a6c46686980730550be04355b0ae02d00c85d85c78719b0c60a50450640ed0144858570000324d902b0e60c52220000410096b16a721f00023a2323bbb626a01056572e305d0b82c705b17d02500100359828204f1bc1e315e1104066ae00000b0335f004601106f00018a2002b038c2ac1c21fe26b6685ea1e610a2bf0002aa2b02ac26b2ae5f00f06945f037c40e31f0002aa2b07027092ac1212ae5ea41710211744b3f63d07b30000e857d5922776956aa0795e566836508540e35c31f37c0002aa2b02ac2ae1202bf2bf1d80940824740100324d9000041009af248501321918726c1894e382a85c19b00009301d0196e805343263a03701106f0325ea22b34c78e0b60065e529b5b657200200d14510c6940f265748502b0e60c50000410092b16986b17a15d05755f270282a85c19b00009301d0196e805373e63e03701106f0325ea32626d8080b629b5b657200200d14510c6940f265748502b0e60c50000410092b10ad5e50060a70ee30041b0000ae0b05435482355b60060a70b130041a0000ae0b05435482335726fb4fd37c8a26dd3af00600200d07b03d03a2c75c80c51b61f01f10311b50384e41056510204fc03709360507f1de0b45b606f2225e52b10325ea0550640ed0140c60a50456c404300c55b0be6a077a6980000410092b11204854ca5be0cd28f4f277a00f00b16b02301e05387b3fe40e51e3bd4850063981d01071121110ae01047402d01106f85d78978719b78630d00d57250600031218a49f4d71fc2782b10e826a38c23c3c41c234a34c3f211a54654a0b02325c84cc6bd1c86c90022553c541f4f277a00f00b16b6be0530ae01047402d01106f85d78978719b78685084f8e400021f00d00031218a2b126a38c3c41c234a3f211a0b023223950600f00b16b0230530ae01047402d85d78978719b7866ff77a44501e6a724587987a66a14c1eb5ee043506,
0x134a34c1fa1202b14fd77a37c6896fb1b66dd3ad0064fc0370932b14541661a14d96051901ac06c5c82bf04607355b50637a85003f05600002e04100e4ae04301106f0be0ae05501047400026a1c218a4d734a34c0795e55e514b4e333257d02515e00f00b0e908142813f69d5ad1a66bb5060f108531f31837c6bd40e0f06945c80460734ae0430be0ae02d85d85c7878568578501f01f104501003f05647400002e04100e01106f00026a1c218a34a2ae07912155b57214510c6940f265755b00201900d00026a1c218a34a1212b16bd57214510c6940f265755b00201900d49637c6865c80460734ae04301106f0be01047418400026a1c218a34a2ae0790e95060811730804c215710b15633f39f1053561250ad5065bd00026a2722742780e927612068606232801f45e11d0781053d124b49637c7fc3a30002aa2ac3f22ae2795c80812dd37300026a27227427826c27670350650602e04100e0551b64ae0430be45e01d6e80536a000d09301047403701106f29b5b614510c6940f265700026a1c218a34a0ae2402322b112155b5c81b60311b50384e41056510204fc0370936051901ac06c85003f0560002b102e04100e0554ae04301106f0be01047400026a1c218a4d734a34c2322782b10e81204d908165d72170676458100026a2722743f34ae0e602e04100e01106f0550104746861100010030390d40254ae00004126a1c218a1fb0783f23cc6d28a100018a31226a38c1c234a3821fb3f20730e673a5ee5bd11d0784c215733f39f1052c703a07b03d6051901ac3cc05d0b86570f20a70b11661a100647300201a3af4fb0e604f0430460be07326606c1100390d437a02e04100e01106f02a0250ae05501047468600004126a1c218a1fb0783f20754ae7fc49637c3a30c500026a38a2722aa38c2742ac4a11fb3823f22ae0752b00e64ae0cf1bb1bf6f74c405d0b80290180390d402533642f23e1464092fe36b1ec39d08142813f69d5ad1a66bb4960f108531f31837c40e0f06942bf00026a38a2722aa38c2742ac4a11fb3822ae0752b02780c54ae0cf1bb1bf6f74c4,
0x14c40f108540e31f0f037c3dd5e669400026a4a11212ac49a2ae2b026c57d58027026e51150c27465a00f65a1b724435871a38275b00018b3151c434c3f41fa2042a442c00523426c3bc2001fc50675b0df47900018b3151c434c3f42a442c00523426c3bc0794d94d94493184b24960f137d70504901a66f08540e31f0f06940df5063dd16f3d45d16571d45f30100c20db0d63a00ab36337c4b000400c0a803e0576b10160150054fd45400004126a1c21212b07e45c85c85810002ac2aa2ae2793dd3dd49616f3d45d16574491d45f30100c20db0d60a803e0573a00ab36337c4b000400c0160150054fd4546b100004126a1c21212b07e40782785064ae4ec73900026a2783f34490815ad6ec53539237e0954df3d626e3767a871f7960e04142c62e46504176220db0d642813f69d3493844491e22232258004680580c201083a1770273a00ab3634b04d93184b20f137d70504901a00400c66f4fd1a66bb1616aa08540e31f0f06943d45d10a803e0576b101601500545465737c16f00004126a1c21212b07e40782780e83f22ae3dd5f301000c0c20db0d682b0243600280160150052753dd0000411c218b1fb4fd00f00b2251b729524475b4b16283bc0f06943a00ab36337c4b000400c0c20a803e0576b101601500545400004126a1c21217e43f226c3bc1fc1fa4d94175764bb6dc4b341a64e44209a1e562100631e00240b000315b620e857b5984013bd4b24b000400c00e0bb06031337c0f713212805f03d08700026a1c218b34a31542a3f21fa0052354b10290182cc16c1b7000b2a07838238638c2033cc08142813f69d5ad1a66bb4960f108531f31837c6bd40e0f06942b10e900b00f02d85d85c8581ef8563cc5e517b1e05c804607337a8501f01f103f05600002e04100e4ae04301106f0be0ae0550100c60a54ef47400004126a1c218a4544fd77a37c4b14b23586fb1b66dd0064fc03709326f00200d1661a14d96051901ac06c2bf6865c804607337a85002e04100e4ae04301106f0be0ae0550e900b6ae78a85c85885785603f05600001047400026a1c218a4d7,
0x12851b120b07d3071051ff2c703a07b03d54d1661a10060020dd0ea0de00d4c93a019d77a37c4b000444985d85c2710580c20a803e05769801000c01601500565a4fd45400004126a1c22b12781c61045380e87288034e945d0310650bd82655a1960381540cd10f0d811e48917a1760796326af08f2901c828e3371b052239237e0954f341758b02202101c39045f65318248822521f05205103b11f48b0db0d605810401000c61e19827929212544704245323435d4973131da47627741a73a2f902c05d09d0010df00307462811d0784c215733f39f1051ff2c703a07b03d0a70b10060de00200d0dd4c90a803e0570160150053a019d45477a37c4b003907603002502a22244900004126a1c22b12781c61fd65a08153b3f43781221c40dc5330a100026a4b227858558758f59326c5142740e358b1cd2b658b0010030044ce36c000af220451f1cb4e60781ff5e600f2290fd0002061fa20420020269e5c800f4932291210df0003152061fa2044a751720007957e0583c13200001c21cc1c449a65b48a0582a448a0001c21cc1c44a56643ea3ea38009132005205103b4f30014d907450624d22536566a3a019d77a37c4b00923434fd85d85c2710580c20a803e05769801000c0160150050000411c218b3f42b12343bc50a26c1c63130583c13200912a916741712249f0000411c21cc1c449a4de58757c0e857a27521f6a757e21f01a31337c4b000400c00e0bb06000026a1c218b34a3151fa42a0053f22324c96a757e21f00d3134493d15724d314510c6940f26575e60a803e0573a019d36337c4b000400c0160150054fd4546b100004126a1c21211ff4171021883f66f34c96ad02202101c65a05205103b14b4e31a55ad1a66bb42813f69d05d09d23d3db2191df33301b4f302a0014d90030745066282253bc4b14493184b24960f137d70504901a66f3dd85d5f633257d0851d448b0db0d63a019d3634b00040454fd0581ff11a4ef4a94680a45c840e31f0f06943d45d10a803e0576b101601500545465737c16f00004126a1c21212b05e61171024171430815d36f7496,
0x10140260c002d01106f78a85c8580a411a0ab13403c0170130000a20af32000004126a1202b01ff00120056b0031fb25b3c004045e09e6b324112600f00b2250330c002d01106f78a85c8580a411a0ab13424f03f1d40000a20af32007165100004126a2af11b10410416f1910640911380000411c32ad11f1041913ea0da04709148a0100c20520510a803e05703b3a066937c4b000400c0160150052bf21f6b119d4fd11f3134541ff00004126a1c23200db0d60a803e0575f301000c01601500503f1d43a019d4ed37c4b00334fd6b10000411c218b2af3136ca11902202101c5c00520510a803e05703b0270053a076d37c4b000400c0460000081c218b34a1fa2ab21f6ca11902202101c5c00273131041ff1913ea0da04709148a0100c20520510a803e05703b3a019d77a37c4b000400c0160150054fd45469800004126a1c22b111f10564f2e26512e50001204dc4d32ad10411b56948d1012a51f680022322224d66a4b121f62822577b77e1913ea0da0476e76245f410827929218d02301e43511f0f302202101c0a014805c6ca26012f0e10546521051ff2c703a07b03d69e54d1661a10060020dd0ea0de00d36e09148a05205103b41a4c94493401df03c1770270a44681043dd1d45f30100c20db0d60a803e0573a019d77a37c4b000400c0160150054fd45469800004126a1c22b12aa2ac3130396c027c29575b50636500018b3151c434c3f41fa20442c0052343bc26c1fc22283b09714e18032d6531825fb05205103b0000245a03e869938013d13c0013eb16512b6854cb1f208c00c43c16a12a4c21574171861142a91e7000aba3153f420443243449d4b24a74de4dc4d32aa2ac3f223a54511b57c3c43c251723c4d51ca35226d21f19f17d68500100363138308c77e53f2191df2a909132005205103b1e725455c5d10b143d0a943c1913ea0da04733d1311ea33f39f28816a12a4c215718e0270e208a27929241718611450624d62836566a4b100f5e62ef62e5b91cc06057e00b22518d02301e43511f48b0db0d60f302202101c0a014805c6ca26012f0e1054652,
0x134f1c724112602301e2b928f05387b3fe40e51e3bd11241772811e1e13d211d18101f5af1046347274c815d3c439057c07d4d752e0060d11e404264f00200d1d010741a1640753470fe1755430c106e0941d817b08640d04e04c26a2331af04a02901804f87386d66a14c1b55ed47d31d08b5c80384e424b1ff3b800100300f00b6260040140260c002d01106f78a85c8580a411a0ab13403c0170130000a20af3204e92c955a3f76324e610500004126a12011a0740782a73dd11f0462d268604301106f0a23201835e035400004126a12051f58f0e910463837c0ad1253561552792c82914e92c94dc55a3f739c6914612597ca7473ee4313942d802901804f87386d66a14c08b0011215c805d09d00f00b2250c002d78a85c8580a411a0ab13403c0170000af38017b08611e1e12691165431d811d18101f8065ee04333f3060774d621152c01e19a6c95623c501d5736230190064fc0373400311b52a74780530c14d310466e1ac06c00d1b041103a2c708f35706e04264f09409221e01402601324b1ff10501106f0a232000004126a12011a2343bc26c50a51c50f51051723641a0d21a308137b4177283d24e92c955a3f76324e600026a4d74db4e449f27227811d26c50f51058127058d0e838034d44501e1135430c106e0941d816d2930ff17b0863200061b91cf00004126a5463bc50f0ac23d3401d12da1910640061b901d01903701106f0a21d406e00200d0000411c31202b123423e2360ac54d2a70067d11d12a70000ae1202b10ac54d2391d44d501106f0a209113804e04c4d454306e0941cb2c817b08600d0c13200311b504264f1ff00004126a12011d2343bc50a50f2365491041755430c106e0944ed17b08601847d3652ce5ed4e92c93b80010030e703008b0d00750ba64f00f00b2250330c002d01106f78a85c8580a411a0ab13424f03f1d40000a20af32004b1b510510400004126a1202af2d23b80010e703017500301830a03701a2d25430c106e0941d817b08635c40e3652ce5ed4e92c908b0d00752f737c09113804b1b51051042bf04611f00f00b225004,
0x10e82d801d0194033aa3e407d57c3904e15dd3805af39704264f0384e456d03717b08600f00b0040140261d602d01106f5208580a411a0ab13403c0170130000a21d90c104e04c0311b501f6de15f07c4170e81186324e680600d3fb24b1ff39406e32000004126a12011d0790e82762d20810ef1c13523e24ca4142cf78034f03a2c73661215c84503c434402a07d57c3902d23a600d2d83804177285430c106e0941cb2c811e1e147e00f00b0040140261d602d78a85c8580a411a0ab13403c0170130001d94e92c955a3f76324e604301106f0a232024b1ff00004126a12011d0790e827627039401d01901a16b1b903701106f0a25884b64694b500634b1ce2106402ef06e0000411c354423451651e50d55723e3c734f5275430941cb2c83664eb05301e8292000311b545700303606e0c109113804e04c07509d3be51100f00b0040140261d602d78a85c8580a411a0ab13403c0170130001d904264f01f6de12914a0816ef5df4c815d4e13e407d57c39004301106f0a232024b1ff00004126a12011d0792760e358e2704012d85273664eb01e8292000311b545700300d09113809d31504f0535052691160a976374140e0d007551104264f01f18111d06825704e04c08153b3f434f1b04111995ed4404c04503c445c33f2d80434177285430c106e09461f55f11e1e124b47e00f00b0040140261d602d01106f78a85c8580a411a0ab13403c0170130000a21d93204e92c955a3f76324e61ff00004126a12011d0790e827658f38075d4e01186324e60a93fc60110b0003f24e33fa2b111d3f40e80e33f63fe8d427134f45700300d09113804e04c09d31504f0535050a95ed26233d3f33fc19940e0d007551104264f6fa2d28292004ca41478001f6de15f07c0811a30d237b17b0862691160430384e44c04503c445c4177285430c106e09461f55f11e1e124b1ff47e00f00b0040140261d602d01106f78a85c8580a411a0ab13403c0170130000a21d93204e92c955a3f76324e600004126a12011d0790e827658f58d2d80a116038026911604333f3060773993254c2197020,
0x10530c101e04e04c3150b103700f00b2250040140260c078a85c15300611e00200d0c801f45e1ff8580a411a0ab13403c0170130000af02d01106f0a232039045f3e400004126a1202346d02d22d25120001c44d831434c38a1fd3bc42c23451138238407334040d3652b53ec0003821c44d831434c38a1fd3bc42c2345113840733f42d201d14713b00023223a24023423e23c6d12a70290182331af04a04f7266343c46e34d807d3073de26a0010031205c82db30205465208b1597201b90206513e41ff03700f00b22500401402602d01106f78a85c8580a411a0ab13403c0170130000a20af0c032000004126a1202340b111e01d0191a023d2d821902a1523407d11e40d13d23fe0e703028e6cf10f0d811e1e102901804f87487066a14c5ed34f4e92c931503708b2a73bd1b04111ac06c04264f03a2c70384e408f35738000f00b6260040140262d20c002d01106f78a85c8580a411a0ab13403c0170130000a20af00200d0311b51051ff06e32000004126a12011a3e41071d066e0002324e3b624ab54254454a5522340ad3bd02301e0cd2b911e1e128f10787b40e51e3bd1123b81b04110531ac06c38034000631506e03729335000f00b2250040140260c002d01106f78a85c8580a411a0ab13403c0170130000a20af0c132000004126a42e54654a55250f38651b5130b00ac3d202301e1c838b45567d27219a01d0196e80002323ba4e323a3c2b624ab3bc55223451b0b023c0ab2363b801d22b12700023223a24023423e23c6cf3940065a702f0344800001fd0ae5462353804172a12d706707a0001fd57e26d34f30a11100023223ab621fd3bd3150293db2e73810003824d438a38e38481d2d804368618324b1ff1842d801106f0a232000004126a12011d0792d25275431cb2c83664eb01e0311b545700300d06e09113804e04c09d31504f0535050c111e1e126911674509476566340e51104264f01f6de2562400301e982920041716727f0d007500f00b0e91d602d01106f78a85c8580a411a0ab13403c0170130000a21d93202d21253561ff00004126a12011d079,
0x166a0f008b3042bd5f15b00942191af04a11e5ee0432281ab1894e321526425869d4c32392b26aa2f828b2b36bb10446d77b00f00b6260040140260c002d01106f78a85c8580a411a0ab13403c0170130000a20af11f3200fc26310c6940b63d119904e00004126a0781ff6f72d737c22e1e70002aa1fd2ac73b57b26d10413e1755430c10941d817b0864ba3042bd5f108130f74820274933a2976150e25ec1af04a30a03706e29b00203666a10400302a4142281ab1894e35592383d56502d821904f01808b00f00b6260040140260c002d78a85c8580a411a0ab13403c0170130000af0f02375e10fc26310c69421526425869d4c32392b26aa2f828b2b36bb0b604301106f0a23203d119904e00004126a07840126c11e00123d7a51170811e84222c618810200026a4d427207669469a27857b57d58307881c26c0e310440a29f26606c02a0fe04966f3dd2ae59637c16407500100305d09d1040941d840e0f069411e2191af04a04f04304611f31506e03701a00f00b2250040140260c002d01106f78a85c8580a411a0ab13403c0170130000a20af3201ff00004126a2b019918810214b4e35ec04966f5181a56571616aa0814285ad1a66bb0f169447e4092400303ed1261ec39d49613f69d08540e31f51737c3dd29800026a3821c44d44df31434c38a2722aab621fd2ac3bc1212b007911e40a85a04f03704329f26606c02a0fe04901a00466f3dd0852e365731f04637c40e51714209d00026a3823f242a2321c44d44df31434caf2abb1fd2ac1212b051110425b1fb1263c005d09d00136600331d00f00b2250040140260c002d78a85c8580a40ab1348b203c0132d60000af1c721102301e3e119106405301106f0a21aa0f626119520a0776b30060021d10d50206512450990ee01f45e3e400d1ff1040c132000004126a12004e03701d6d37c500d1ff0c111e25404e04c14713b2d206e01106f0a232000004126a12023410460e1260fe60b19944404326911634f5ed4e945d0310654452ec5430941d80e703017b0861f55741046353c400114209d00334004f66a8294eb,
0x117b68e67800027840026b23223c23ab6217529210583031f26d37100668c59a1b442436566a37c2c703a68b00227906605a4173b068e0373dd04603300d6680550c009301026f00b00f1d602d59285c78785678685084f1d703f05647408200002e04100e01106f40610411e11a00004107918a13468e03701106f4f100d66805507309301047426f00b6ae85d78900040678719b1d77860fa68d0825090c11040000410790e911a0b677911c6173a555a4dc6ea66885d78905507301047478719b1d77860fa08268d1053561250ad1e607811d06210a11e11a00004107940110410563702e04100e19017b1e05f12bd1b220c1d71d519861e1221a24170a20370461b05b80931ac06c01106f6680550100c026f00b6ae85d85c4068581ef0a51f01f14ef85603f05647400010408211e0000410794010e811a68f66768a1e66481055e123714310a2c827906605a00026b4010e82ac23a2aa4e323c4ab2b123e0e50a24d90c224d21323536566a3a047137c50460c00264802065110569410c0af2c82790664170ec5f021f19d0840c03130a213c05a6210361ba11e0a803e0576b10160150050000410794010e818b1042e51913ea0c20a803e0570160150050da0473a01d740666937c89e6b165110516f2c827906605a4170ec47401007311f11e0000410790e82ad0c068a5f01e610a00026b4010e80e55432ae2aa2ac0af68a04666885d78905578719b1d778602e04100e10a0730104740820050150164bb6474171d21e611e0000414010e857babb0941881025ec04f0c05b00942191af04a5d52281ab1894e330a03706e29b00200d66a0f02375e14c32392b26aa0814285ad2f828b2b36bb10446d77b11f0fc26310c6940434092400303ed12600f00b0040140261d602d01106f78a85c8580a411a0ab13403c0170130000a20af3201ff2bd5f10c121526425869d0b63d119904e00004126a11e08114a07c2432375e107a3042bd5f118304301106f0a23201841ff3d119904e00004126a0e90c10811a345b16064b18313e1755430c11d817b08600301830a03706e29b00200d,
0x16511052c827906605a4170ec0fa2bf21f6b11d712417531347401009317b08211e0940000410c15ea21f6b11d712404e1e610a16f31308211e06f0110c100004112109476c2ae6940fc0941341043115f004604e16f11e000041121abb0c10465aa37c04e2460f06944c35791a201106f0fa0c10000411210e91045791a24c32392b26aa0b64171b220c2bd5f114310a2375e100026b1212b104e63719006c21a09666885d42d0551757870e02a301402e04100e00501501600c1ef0a50450ad1e61253560821d704e1d510510419900004123c12017b67e0c00206510a21341830463420961ac06c66885d42d0550737870e02a30141d708202e04100e00501501600c1ef0a50454171221a261e19806210a11e11d07800004123caf311b10405d09d27e0997c56a001d01918311f3795af63f01f45e00117b0030742220c224d21323522566a3a047137c40560c0020af6481340206511052c82790664170ec0fa2bf21f1d712417531362101a0041040a803e05748501601500547401008213c05a04e00004123c120af21991942551d40000ae1202b155254d23911f2e51913ea0c20a803e0570160150050da0473a01d712466937c4056b165110516f2c827906605a4170ec0fa47401007311f11e0000412ad1756512e51913ea01000c0c20a803e0570da0473a00821d712466937c4056b110516f1752c827906605a4170ec0fa06f01103711e00004123b1837930020c002202101c02700505c6ca03a2921055e123714310a2c827906605a5f00d136d0520510a803e05703b3a047137c4050af1344170ec0fa31321f6b10821d712411e06f01103700004123b2ac1754f811a0c011e10406e00004140013467617500040026bb6223227823c11a0a95813a36653fd58266466600040027906e1055e123714310a2c829203a68b0020c066885d78905507301047478719b8977861ba06e88927906605a4173b050911e0000412331045f004600c00d07300403301a00026bb630c001d84c6784f867635e4f52471043dd00d5f021f6b11d74060c011a3130821ba11e134000041079,
0x109444808201205205103b3c180e0c131b68a1e722e41718611440100d0010840030040930830002b123d18b2aa2ac2781c234a0053153f43504d81fb26d17b14e02202101c2bc05c6ca5ba0bc40109777b16e5fd0cb2b413d02700513c75b15800d0ee62836566a02a0254301a961401002b0705c65d10c38031464c906f01185685c77a4490b125413400781200c0002b123daba2aa27826a1c234a00535116f8260bd0650060c825413402301e22116e16d11330e0032226260044d902b07085c0bc2b417512463f01f45e0546520776b305c6ca0d12520940070820124ff09101000c1700520510a803e05703b21323536540566a02417102859560c00268a1e610a6484f83dd0206511052c82790664170ec0fa06f0111580c013c05a0001202b123daba2aa2ac2ae26b11e6264d914c1eb4b02220fb1db0630c100716f22c1d066a8260bd0650063980c825411e02301e22116e16d11315830e00d0030040930002b123d18b1c234a1fa26c00531554654a54954f55555b2343f40b035017580e0c10e016304d048000af218b1c20053504d84da03d16f78380302b06a0bc0e50ff02f00639816f02301e22116e16d11315830e00d0630070c20930c10002b123d18b1c234a1fa26c00531554654a54954f55555b2343f40b03504d911e24456b16b2ed34e11e52d17e49b39949c3510002b123d18b1c234a1fa26c00531554654954f55555b2343f43c73504d90ab16f79215c85c0630c11ae70d00003e4d93511340d702202101c09f2060630070c201b0122700c109310470c0002b123d18b1c234a26c0053155462343f40ab4d94df4e54eb38435011e44501e59911382600300475b40b66a14c1eb16d00d34d0ff65980380a0930c10002b123d18b26c0053155462343f40ab4d938435034e1c410480e0c115c1ad0fb000af218b1c20053154d935003b0c20630c11f956400003e7e265a4d309448a1390001cc1c249a65b0916cc70a00035434a49a7e308245236e09148a05205103b0af1340061b90020c01d12da1913ea0c20a803e0570160150050da0473a047137c405020,
0x14e351a5123840751b901b5f74aa00035434a4a035034c7e91b08292956304302441b7000b2a1fa07538519101b7100cc00035434a4a335034c7ea16f02436002827506f011000aba0041fb0c212e3ea01029d0da0474990d51b96284c977a4491b00630c10070c200c1910a803e00a00913606f01180316f3dd11e0001202b123daba2aa2ac2ae1c234a0051d60060992a601f45e00202f34d44501e30e11306b10061401000108400300408316d0ff78380300c0c16485ba02a02531b69359d15841718682b06f01111440100d19d0001202b123daba2aa2ac2781c234a0053f43504d91fb2341b980e67500709318703d22c5c70c18070ff13a2da1a100023d18b1c20053504d92331b02e812e3ea0da04760075b15800d36566a02a0256141b080302700502202101c2521f908201209101005205103b0630c10070c200c82b06f0110001202b123daba2aa2781c234a0053f43504d923426c1fb19d2864bd17a17682b0790243603e827509777b25d3df4f93cb5cd8643fe40e40219d0c31df01713b42f10602501b0120d709f20619900215e05c6ca0232210992a601f45e1051af0ff44501e06b10067336a14600108400300408306f01106a02b16e16d11315830e00d2700c100c0001202b123daba2aa27834a49f49d4b26ca3504d903d1fb1c51b00060d104264f00200d02f34d0311b50002b16ca6cf85711d1af14a3275d10a803e0572be01c06f01109777b14e2bc25d3df3cb5cd8643fe40e1f80d913b01b0120d709f20619900205c6ca02301e22109901f45e16e16d11315830e0362700c10550002b123daba2aa34a4b23506d103d6aa1fe2020751c538d1ca38640111b19d0a01f610111b00635149c0000ae23d6aa07538d55b0b03c74ea1990630c144804804d0fb18366a09315800d0ee17b6284c977a4490b12540002b123d18b2aa2ac27826a1c234a0053153504d81914301a961401075b36502a02500042caf23bc1c20053153f44d82341fb26c1c41831cd2b658a6b40b81e37582242c027b0635655445d101b3f901f45e07d3075ba27769359d59e15b0d1252,
0x170889127722508130f17120212c2977667671740804c21572543fe11d07861e19833f39f1f83174bf11c1c70f62da21b20e0b30470d302065102301e22116e16d11315830e4e945d03102f0ff06a02b6326af08f19449a55a1960381d022c2252f30d933a12544704245236e2fa1ee14f03b0060992a604804d01f45e0020366455cf56a5fa15011501b01227005e5230630c162a2a282a85c5d10936744c506f27a28c42c6f410524d0001202b123d1fa00934e1c64db4a32364d44e34ab4a026c2784011d835b82e40e28005e0b30470e30c982d00356b0c11ff82a5d104406f27a28c85d85c5381d84b000427f6d43773521e90680811a30d21a23781224234e041700042eaf23be1fa00934e1c64db4a32364e34ab4a026c27858158758d3f60e488b89b89351557e57a58a5822720e82546d42de31000049b3fa88b57a27322557a53d6586fd42c6455cf56a5fa1501155230060020364173105551672de22517107f13636e2fa1ee14f03b6e262d48c2da21b20e0b304701b01227005e0d30630c162a2a282a85c5d10936744c506f27a28c1d022c33b43b0384e415218703a2c71253560001202b123d1fa00934e1c64db4a32364d44e34ab4a026c27840111d24d1052c703a15245e01f0990001202b16d16cc0b124608130f61820243f4be7c22975373f26324e64171d31ca4c219721985d85c1c860d49a1871d83fe4b000409323457104264f0cd28f22c0384e41056510201d100600202301e22116e16d11315830e0360001202b123d27826a1fa00949f4a04a34ab1c61c52364db6cb6df34e4e34d46d426c2724010ac3fc0b022511d1031791e918101f34e2ed1ff1d74b022d0662792c87284e92c955a3f76324e60002b1b2a27826a1fa00949f4a04ab1c54db2004e34d426c4010ab3c711d51a5121fe0e52190012001b90184b056b20500f00b82d2fd000b2a1fa0094a04ab1c52004e351a5121fe2045111ff0010d02072fd1930b063324440e00042e3beb2a3824a31c62364db34e50a5121ff1d83445bc626000b2a3824d450c2051d76cf4af10f28e00038e3824ab,
0x18581ef1f01f185603f0560000640ed0140ae0550c60a50453203a73800330002b04d350a51d2ac2af50c51251a0093c01395640630c100782a85c8565d103502c00c0160150050440004d300903c18b3a71b90181fa20f0b409519100136e36000b81144e09005085d1d72d10e433307200501b0122831f91392700c105e01782a85c8565d103502c0443203400004d350a51db2a50c51251a00903d3802070d000f2032a000050a2060091fa1c520020407936e00f5c23c334720500051d2061fa4ac1c52002040733606f643f45a28613021306172807a0674e92c955a3f76324e641700011d49f26a3f24db2760e20e835e0ad1bf1253564171ff1b42ad00058c11d50a51d2af51027734f56a0a50456b001479e09600003daf334001b01206d01106f85c8560002832e60940071381fe0c14740100004d300918aaf23203150c22f91fa20f0b409585d1d72d10e433307200501b0122831f91392700c105e01782a85c8565d100c06c26604406f27a28c0004d350ab2a50c51251a00903d5114a031d11d0681e918104000011d2af2770e35101ff0010d020744e1930b00f50c41ff00050ab2a51251a0091fa4a04ab1c54e32002045113151053a71b51a400011a00949f2ab31309e3066e537c31f39f1b50002b08d44d351c2aa11d30e01b7163d900034a4ac35435034c7f530a51f3fb000b623f22392712ed7457656630003f20e84002772d60290181a93dc2b51920c412300f6263194eb38754f3b424e0630c104804d1914b00390000751fa2002060783ba4a003e1c58594d82d201d2db32452f41f4d85c930200024054d54f5572324af2344df5170b12a200f4932290fd0002061fa4a720020469e29f4174de7cf00070f0e889758628f00f69f2050002061fa2002041c52372020732754943965c826a2330017b23df0000780762065164d94df2005101fa4b32044eb52238d2691c70f60060021d12da02301e2212462a618716e16d113158000b624d93ba4d44dc2b112054d51423d2542ba1c02970812dd37322500026a2782720e926c70370889124d2f420d3ff0000e9,
0x13861fe1c723603b40586440e00042e34f1c53be23603d3f626e1fe3863f986040e00026e3f63be23603d1c31fe42e38634f3ee59337c00042a3f226a3ba1fa38231218a1c303d23234d3e84c900042a31534a3820051c226a3f21fa18b3ba2323e43f90c1000af234f1c72702700c1000af21c534d1fe1fe0c1000af21c334b08508540e31f37c0002b22aa2a42b02ac2ae0630630c100003e03c03a3df1621f361349d1086282d01a003d63c01a1b70403ec1a913401b0120cb2cb1e28032160503f90c13cc1336532ca0b234a2d902202101c0010d048e05205103b0ba64f17d19f0270053a037c03502c5d100f00b3df4a55412ce4e92c93083d22792c82f74b03c00aa4e482604b1b585630e09681100303305b2c700042a11d03e18b1c22af51d2041c43e14170ec0fa06605a00042a57c18b1c234a1fa38231526b3d25814493d20002a442c57eb2a18b1c234a50e1fa1c431534c42a20126a3df1621f32991b801a6130300a32954b16284c93a037c4b003502c5d100042a2a442c57eb2a18b1c234a50e1fa1c431534c20126a3f23d26260040ae0d05bb0004d250a3822053c40018cb1930b04830000765121c71ff3c00630c10e57430181b716c2c217c2ea44f0010e70c33cc2ff41913309215100003e51d50e38266c49f4ad7e72032cb80c85c2cb0c1271058010000af21c21c41c630e05835a0104624ea000af21c234b2f705835a3200104624ea00c01601500537a18f3c030e0aa4e41ed3574b00338113432f71ef2e264f05b2c76e537c31f39f1b50002b08d42aa11d4d33c109400708201209101000c0520510a803e05701601500503b3a032037c00042a4d300818b1fa38234a37a0520515b403b0820121fe0c109400701402601313802402801601500529a0004d300818b1c332001b01206d01106f85c8560002832e60940071381fe0c147401019c0002b04d32ac2af18a1ef4ae0430be37a85002e04100e00c66885d42d8581ef1f01f185603f0560000640ed0140ae0550c60a50450002b02ac2af18aaf319c4ae04300c0be37a85002e04119c06f66885d85c,
0x12a00e703020500007650e1c51fd46c2160504192ff31f20348a4862f70964b00922fd00042a03e18b1c251d50e5121fa2041c52002032cc02901846c0012cc16c1331b74b009215100042a03e18b1c251d50e1fa2041c520020307407848a31f12d0794921938030c30e700042a18b1c234a50e5121fa38220307548637c0045a680331f2d32f70550900505c234706a02b3df17c08e2ea44f00042a03e18b1c251d50e1fa2041c520020338d07346c0010d02071930b03473c300007651d50a5121ff40e2c274301813316c0012ff4191510e70c3000b2a51d50e38238449f4ad4d720337c49637c0002ac2b02aa0e92ae31831837c40e0002aa1212b02a42ac2ae26d3a03a037c00018b42a3821fa34a1c200800431f48631f00050f18b4b211b4d75478c70c146c0c100035018baf20051c203a4e534f48983031f37c0002a42aa2ae58d12155548882f37c0003ba26a3f242a03a18a3821c31fa23234d48581037c0003150053f242a26ab2a18b1ff34a1c23ba23248070331f0002b042a1212b28d547e80231f00011b50f2b018b2a42b24d74b28c74786590c100035049f34eaf218b34c1c44d94d646880c0c1000350af234c34e1cb4628040c100035049f34caf21c734e4d94d64577fb0c10003142343bc3f41fc42c2a438426c34f4547ff37c0001c326a3f203d4b234a31549f57f1ff11b3f42357070ad27834c5474526f737c00070973b2ac2aa0e870257b44e63837c00042a703707abbb2aaf23f270b27872070543b88440e00042e3be2363861fe34e1c60e326f3f943588131f0004300ad2703882003503f82373c143187831f0002703c01ff3503f807543023838942d87731f0004303f82703c02383500731ff38942c87531f0004302700753f83c03502381fd38941f87240e00042e07534e1c62363be26e3f61fd38741a86b31f0004302380751fb3503c02703f838941486a40e00042e07534e1fb2361c63be26e3f638740d86731f0004303882702383511c720003d3c03f840a86640e00042e38626e2363511c71fe03d3be3f640686540e00042e3f626e3be351,
0x150c26a2323f24946a003701106f4850890860e50bc4b001a00042ab2a18a1c334d26a2323f203d1fa48a0890860e50bc48568836100042a18a1c334d26a2323ba3f203d07334f0f525034f4943df09c85d85c03c0130010d04122c327c00f00b3c42ce0bf54313508d24817018f02721605002404402801601500529a05b40e09e0ba64f0aa4e482604b0030040965b409b1ed3570635422f830614c1b52af6742173c148a2c70002b08d42aa11d18b48b56c5190181b713316c0012ff41915117d19f000b2a3824d549f49d4ad51d50c50e2032ce06e04910e02f48b2480b04152961270344c21970714345500aa4e463e5520f61c72416b70012ff3230032c327c1ed35746f7c51352010d55ca0026130300a30170130bc10d02404402801601500529a2954a55412ce62101a08d4e92c96281705b40002b011db2a18b1c349f03d2af51d34f27620149430f3ee61833e3f735e0f40cc1d31ca00011d1c326a3f249f03d1fe34f2763862365853be55554c40148b3df1630e04a24e417c1e230e09639e21714d18a0635422f830614c1b548b3c10002b08d42aa11d18b1c248a3df06a02b17c08e00003e4d64e51c539e3df0ce3d985d85c07002b17c08e2ea44f02901854c0b409531f2f709649434f2f811d1810400f525061e39e0692424165700012c327c1ed3574650d041229629548a04b1b53e14ed2173c440e09e3060ba64f0aa4e44b081100303305b2c70002b08d411d4d218b1c22af48b48b2f902c8a631b04804d0f40cc85d85c07002b3df0fb4933d218f2792c82f709681146409244d0a800800a0091368030002b08d411d03e18b1c250c50e1c52015162765815870054945814494c90001c218b34a1fa31542a26a0052324933e312f18d0e13f135e0491ab07b2c87fc2492cc2c41622991a003d13a0060de00201a0dd0002b08d411db2a18b50c50e20151627658158749f4a126a3f426c4d94db23348b49e2914e92c96863271c006269464f00011d2765814a126a26c4d95460e92cc00f00b0922cc46c2fd00042a03e18b1c251d50e5121fa2041c51fe20048a001,
0x146e4ee0002b042a12134c2af16437a25a3cc3342fc07236921d00f41220707516400144d43b00b6264b02f700c01601500500042ab2a07850b50d51c51051618b1c21fa2290a803e5d149105d00f2290fd0570e30c929f32334812001601500500042a51c51051620618b1c21fa38220407543b32334829f0db0d612000144d3c117a17607902404402801601500529a09b5b400b6260bf000b2a07850d51351c51618b1c341120821d6f00004a21fa31551350d2062040733c16cd03319c01106f0002b034c2af50b50f5282ac18a1ef5bb1ef46e4ee1647b62ae6945406503610012980034516ce03301106f4a770510549d39f3c130e1fe0452840bc85600034f0002b08d42aa34d39e02404402801601500580a29a30e1fe3080452840bc00034d18b34f0cf25a0c504f2661101bb1bf1d20815ad5367997124114df3d626e4176223a039106c26811642813f69d3484182f81616aa0011d948a00334f6a003739e3180f114b4e31ec39d1a56572e465037d70504966f0638c33dd01a0043df14c18f49604301106f5f02e10940072e613830e1fe0452840bc85600069410549d39f0002b08d42aa34d2ae18a3c143b1d21b20040452840bc2c657b44209a1e50060020364071024173050d95d23ae84f0600bb02e04100e00501501600042a34d2780e857b57d57f5805835983f2401abb23339e8130452840bc47485e5a55a45a35a23b73b669a5a100000042a34d26a3f218a03b14c4c771501b01206d01106f85c85685700039e14d08518a3df0980134740100962172af0635422f814c49a18f64f2c71b54e43063c148b0002b08d42aa11d49d49405b50131450249902d85d40e09e0ba0aa49700303301b01206d85c8568578e400002e04100e01106f08504b47401009621700042a73a73c73e74274d4d218a2af49a3c44b000f00b0923430004d220220050a1fe1fc1fa49900147b0e703047a00007634d50e1fd4974ae73900027226a3f349617d0250011d948a34f01b01206d8570170130853df0890864740108096a003701106f01a0923eb85c85600009600042a03e18a,
0x13cd0720053dd4a10483a70002aa74034c2ae18b34a26c00965a65c6612767054d32f901b0123330e41882831f92df0812f913901707502a08b1d210241717f3b54db14b0a603f1200fd0012a00030042055ad4283180f113f1610638ac3dd4a104804d3df00724e0002b058c2aa73b73d74074474634c2aeaf234a38226c26a49c4a73501c51fd41101b0123330a40e42d83da0180e923d11700034caf234a38249c35065a65c69269438403d0757037052772f92b000302a09d0fe2226264d942a21605017a1760792ae2ad1172561b21ec39d3762c62e46501740813290da0474dd2361661a16283bc4b14494b237d7055ad42813f69d64d38e26d3714592f902c2df1d20f110214b4e34173183050d90a70b10060de0020dd4930a800800a0091368035f004901a66f3dd1a56570630f02e137a0720274b00044112f82f700c01601500569416418f10549d39f34f0002b08d42aa18b1c226c00541924036a06a02b6264b021e0c425041933000b0042d504804d3df0070fb000af21fa49d4ad3154a251051c50d50f5135141c542a44b19f00f0010033c100b000b2a1fa49d3154a250d5131fc0741fe20020421e3c100b3c200134621e000b2a1fa3154a251050d5134d907469841900f3c205d4193233482512fe0002061fa4ad51051c5141fc4d90753303df04804d0fb75b6210f93300020d92ae4bb6472df04901a66f6283bc02a4301a91c04c45d105d0b81431a56574172e312417a1760793a03dd2e46505ad4280f113f69d0635150cf25a1bb0010030833182e10940070820124fe09101005205103b69420700c6261100840390d402582b0c20160150050002b058c2aa12134c2ae18b1c21fb4115b61dc0000ae3155485432353300812df6eb2c61bf1d200026a4a24d226c27857b58327026e50a0e32e34c42df1d245941730500026a4a15114d226c2780e857b58027026e8912ae30e67358a000af21c21fb20438c20702925a33400038e3824d238438838a81b1ef05d0b80010030832292e36574110332983304e354065055e80b31142a6aa1ef2ae69433139d4a7705,
0x107231f18f4b00042f734020810602a3ed0c20160150054190002b08d42aa18b1c226c03d34e3cd2f931814b1a51611173330e444e0174304111710720050e30c91910010033da33257d44a5472be01c2d82f84e365769d6aa5161ec39d2e46500630f06943cd04d16410549d39f06a02b85d21b20e0b304701b01285c34f0d330e8565d103502c31f18f4b00040252f73404190002b08d42aa18b1c226c03d34e6943ed5283965ce01800f3cc3de26a29f0e30c92693eb00b3cf17f16104804d0a603f20d1431a52be01c6260043402d33d03f641710211721d14b0633653184305a62050002b058c2aa73b73d74074474634c2ae18b34a1fa26c0091c542c2ac59203d2004eb0786940733da3da00b00409662b3181a513f0633652034302a047c0002b058c2aa73b73d74074474634c2ae18b34a1fa26c0091c542c2ac57f5834d72004dc0792d840924036a3ed6b900f2d80002061fa1fc0e857f5805835844d72004dc0792022773da4172c637656e0b014320d3460c40000e85805830792771ff2d82d84b03da01819123d000b2a1fa49c4d469450d07533301b3330a400034c35434a49c3507e544e62644b4b000f0d4369208106000b2a1fa49c1fc50d69544d43b18f2ad1b42f83cf17f00b62634605d4b00e90008d418b1c21fa5860752775100e542a43b18f2ad1b42f820d1433cf17f41710200b62634417d22d4b00e90008d418b1c21fa0e857d5805860752777042f92f90141e002b1710720050e30c93b242a13901704d0002b058c2aa73b73d74074474634c2ae18b34a26c0091c542c1fc2ac3842764300484a16573a72e169400012118b0096612ad3cd01b0124ac85c8565f821c3df0070a603f1c217f41710208142813f5ad0f14db31814b1610633653dd0002b058c2aa73b73d74074474634c2aeaf234a26c26a49c4a73141c542c1fc3842767042ac2f90481c044e3182df0f10636fc3df21723b1880811e81712aa3cd0720053dd2e12f90002b02aa73b74034c2ae18b34a26c00965a65c66127670542a1880e433301b0120146ab85c15c2831f90811e81712aa,
0x13151c44d200542c3bc4e526c2780e857b57d58058358626e4014df2000781ef1ef37f5fb00038e3824d249a38481b3323c13762c61171024173050d90a70ee0811c20011203b532b28f2f53013705ca0000762060ae26a1fa3154a24a726c2780e857d58058358627026e4014df07820469f23532201b4ac5f800034c35434a3504a77ee2f94171d20fc76b2e169445b1ea2f81432377764a165746e5ea1e722e33216418f34f10549d39f0002b08d42aa18b1c22d800100333323b01721d3ed00b07262611710214b4172f966d1a51614283180f113f21c4ac0e30c903f2d81ec39d2e46506290cb07f13601b01202b85d85c86250f3b431c3930d34302f84e365769d6aa66c0630f016434f24e2e13a769410549d39f3b33df00732230e8565d103502c31f18f4b00040c22f700c0160150054190002b08d42aa18b1c226c33242c78266210b1b42f88dd8dc00f3cc0290182336023de26a29f00b85d85c6263cf17f00100342a20d1434b00e90008d418b1c21fa4a71c61fc42e58058626e38434e2774df0780e52f94171b225624036a06a02b1ec39d1b42ad4cd6c10ce3d908e00f00b0042032f93181a53d626e0630f051b4306944e36576aa34f29831f18f5040842f74195162a04a356654669d10549d39f47c3da30e2703403cd2f80002b08d42aa18b1c226c03d3224174df5377ad27c14320d3462500000e858058b0792772012f91173330720050e40a40172f91a51610010033226c75ce0182be01c44a4ad29631814b33257d0630f04302f86944e36576aa16434f31f18f4640252082f741951630e2700300a34a35665463cd69d10549d39f2950043403690002b08d42aa18b1c226c03d0783da2f931814b1a51611173330e40a40174301910010033da51633257d0630f044a4ad3ed00b4112f86944e36576aa5f04a356654669d16410549d39f34f0720e30c931f18f2f785c30e2703cd6264b00043400c20160150054190002b08d42aa18b1c226c03d07820036900f3691060002061fa49c1fc2042006953ed0e444e34f01285c01730e8565d103502c5bc00f0d4369,
0x168459589506f01106c19023a13f00000313606f1de13600062713f0240440280160150050220215b401c7463df00709c0850be06710929a0001c318b11b57e4d72750f16ca11902202101c5c00520515b403b02700502404402829a06f0110460001c32ab0571a454313508d2481700c518f1b51056573d45d10a803e0570e606f01104639f14b0002b08d40f013607f31306f01104600011a2ab0090e60c202700553e2c71056573d421f03502c06f0112f700c04600042a11a2ab1c24a10c50010030c504f26606c0e605511055b00f00b0e908142813f69d5ad2f83180f10633a00f06940be3dd0ae02d78a8588500c60a50454960435f007330e10206d85c8578e402e04100e01106f85600021e16418f10549d39f39e0002b08d42aa14b01b01208501402601300034c35235034e1c31022342e317a1760795ad41764e44209a05f37d7054b43ee43807e02f5ca0021270340b041529646f7c520146b6282950300a31ef10266d3d626e3222f809b0bf0175431352481703bc62108d04804c2681163a014b4e31ec39d1a56572e46501616aa4283180f113f69d04901a00466f0635153dd2e169416418f10549d39f2672f934f01208500c85c03c0130db0d65b402402801601500529a3df21732004409c2d80002b08d42aa18b21e4bb6dc2014b43ee43807e02f1270343df21709c51b8ce41b5760f106346d7755d14a809a05f7052e13206942981054e663207811d4173050d90a70ee5ca00246b62103608d6281704790df5b402404402801601500529a0002a434c18b1c342c26c0e842e58058b26e40134f07910252467430e44b21e00409621702700517a1760791171023762c64173050811c232b0db0d628f2f53013700df05d0c43462ae5d15ad0d90a70ee5ca0020364d96281ef85d85c00058c2a434c18b26a1fa3823151c41c64d200549f42c3bc4d94e526c2780e857b57d57f58058358626e4014df34e3223b532b12017f4172e30cf33201805205103b08b07500107422262832200300203617a1760795ad29f00b0db0d662600409621700058c34c18b26a1fa382,
0x13b42490000650a04b914803a2c769464f4e92c91ab07b03d62100631e0a800800a00913f8030022943381f318f2c800000503b0733bd11d23a4cf11b08c09656844643a1c30d233f0f00b206335c1ec1402ca65335528941706107e0492937c67fc14b0a800800a0007af4d64e44ea0732aa20423c3c43f254755a2b012057e43811d0e81644881ec16433f0f000034c2aa42a5552b01211de5ea21f8b11704ff12400004e1e610a78480b2f81b44241052c94e95d91826531803e52816284173bb4810003153f514b1de0e120b1480ea18723b03c30e03d0060de49309c18508300014b05a13c75b1ec0745100fb0a800a00201a00400c00e00800913f80318f16100000503b0732343bc3f421e3651610002a51ec0f066a55d00042d1617ae2b608c77226217c1e21311ea33f39f41718637408907007a3c42fc33201837a05205103b2d32ef02301e01a00438c2c027b1b107d30718c06503126012f0546520635e90881ad15c1a545e6b345d16121f03218508314b1e722e11475b2c94e96130741db51036536730e00c00e09c0000fb0a800800a00913f80300000503b0732343f43bc6d66de6e23ba23c0ad42c1de1a91ad15c30e00c00e09c0fb3ec3cc25c44f00f00b6260332ff2d32500f50403c30fe34709e0830000a800800a00913f80300000503b07374174d73e2af1a57840f05ea1645ba10580a00c00e0000a800800a00913f8030000051c41fc3842aa2343f43bc42a7027090e811c11a16106358676d58377a6694ed0000051c40732343f43bc42b14b5ea21f04e1e610a78480b2f81b44241052c81826531803e52220fb1db3c42fc33201800400c00e37a03205205103b51076e2793d247168789959889d1726210c059a13c05a07428141714b0fa0000a800800a00913f80316100000503b0730ab18f2bf21f03277a6694ed36349309c1850830dd0000a800800a00913f80300000503b0730ab26a1612bf21f0325ba40b7a60fb1db5100741863bb1726694ed3633e41852d309c0ec59b0835990dd0000a800800a00913f80300000503b0730ab0e314b543683682,
0x100000503b8d52341fa3bc11b2af2331fc1de28d6ba626000b2a4dd3825152051a61a919225000123f0a315108c2b82ee29900f00b004000af21fe4d84e60724341fa2ac51151f23323c23e50e1fc2022743fc2041a50d90a70b124d53539237e0953f26324e611414b0ad12535606204953a26d37115633f0f01a62491ab07b03d0060de00201a0dd4933d22794b00042c811d1810881ad15c6532ca1402fb0d702202101c01b01240533e3f72271dd36722627851a27030e0736742172e264f2af2c70fb1db1850000a800800a00913f06335c18f1a48031b51ec1a500000503b42a2b02341fa3bc11d1b42ea1fc0fe32c0811dd07c0681c317c1e20d233f0f01c402202101c0dc0010031642232226264d91db1ec4b016118641708a0e204901a0047fc62830e00c00e09c0000fb0a800800a00913f80300000503b2b02341fa3bc57c26a3f25454385815930e81a600147919161300082604b1b50030330fb1db1ec1614e92c914b0a800800a00913f80316400000503b42a2341fa3bc11d2af1a51a633f6bb47e0f000042a2b012118f06358676d1ec77a6694ed23a00000503b0731640636f92921ec6480881ad15c1a545e6b345d1de21f03209a05f1e610a2c82793d22d32f81b44244e906107e11a42102f00620100201a00418f20c3c708907030e00c00e0fb0344170ec0fa49309c18508300003d08721e16414b0a800800a00913f80300000503b07342a23a5ea5ef78480b1050002aa54756142a7027090e811c8d511a1de00f00b3c42fc33201837a05205103b69b2d32d03390716513881b80042500f504006335c1ec0881ad15c45e1051de3b721f47718588a26d37154d1661a100600218f31e6212943381f323a27830e00c00e09c3b447d0830000a800800a00913f80300000503b0733bd1640811ba10b15633f49d59e53656752153539237e0951bf0ad1253565db63d60f6da3f26324e616417c1e22fb0d702202101c01b01240533e3f72271dd25f2262781112703b71a41b53c42fc33201800437a1cb47708318505205103b69b2d315843308907030e00c00e09c,
0x129e1ec0881ad15c30e31c45e10518f2c82793d24b000400c00e49309c1850000a800800a00913f80303d08721e16400000503b42a2b01fa23a06335c1a445d0881ad15c45e18b1cd2b62c027b1e300108400316430710518f2c94e961302a1db38223208907030e61427601000c00e0fb1ec16162101a0390d40250f923a00014b0a800800a00913f80300000503b42a2b023421e00f00b1a64c64ab01b01240528a0f02271dd25f2261112703b73ea0100da0472042d029933907165106335c21f4771851ec0881ad15c45e10518f24d3881b80046212943381f327830e00c00e09c0003b447621e0a800800a00913f80300000503b42a2b02341fa23a4173552890a04b91486532ca1402fb0d702202101c01b01240533e3f72271dd25f2261112703b708a0e20497fc24915623a1253561ab07b03d00631e00240b11d1810881ad15c06335c18f1a41b51ec1b437a47720418527830e00c00e09c0003b41b84766212943381f333f0f08a90a800800a00913f8032792c800000503b42a2b01fa3bd11d24d24d4245dc21605000059e0ad0624170d233f0f008a0e207b03d0d90a70b104953a26d37162100631e0022943381f340b0a800800a00913f8030000052b03bd57a57c43858171423a00f00b3c40ba64f4b02d029916204b1b50330007af1c234a1c44d21fe42a1fa85723e1fc23311d2af1b405a13c75b14b1614931de1a517c1e216409e6b356b0401a64c64ab01b01240528a0f02271dd36722627851a2701db3ea0100da0474b000407165106335c21f0321851ec0881ad15c30e00c00e09c0000fb0a800800a00913f80345e10518f1b400000503b42a2b02341fa3bc21e0012000030041fc2ea2230fe000af21c74e407251d3842041fd1a51a52c027b1644ee0881ad15c18b30718723b03c03d2db0696520e12cb00709e6b304b45d4e96132160500cb37408907007a26217c1e21311ea33f41718611475b14b1611ec56b04045e1a64c64ab0da04700001b0124053a42271dd3672262782a81082701db5032a430e00c00e3ac0fb0a800800a00913f8034b0033071651,
0x130e00c00e3ac0fb0f302202101c0000a800800a00913f8030a014805c6ca26012f2851b120b07d30700600217e0e105465254d0206510ea0990b101f45e00d00000503b2b11fa43811b2342332781fc26e121526626000b2a4df38251720524d6325612901c845a61a2c327c0014f025b2e84c64ab0da0472a408c77e53f37408907007a18723b03c00f00b2cb0072bb0bd06503145d4e961359d1ec02301e38c2c027b0f30a014805c6ca26012f0ea2042160500cb01b0124053fe1dd2851b120b07d3072262a81082705032780030041640a924926217c1e21311ea33f39f22730e00c00e3ac28816a12a4c215714e02202101c18032d6531820e208a27929203a07b03d00600200d17e0e10546524171862220000fb1db14b0a800800a00913f80316154d0206510990b101f45e00000503b2b11fa43811b2342332781fc0e820423a49309c1850000a800800a00913f80304e5724d314510c6940f265718f00000503b42a1fa12121e4c405d0b810b15633f4263ef5cc3545365675213f26324e606226e15b1242744e910e02f0061dc00213212805f1722c911d18108839057c42b6532ca1402fb0d701b01240528a0f02271dd3672261061270342703b659706335c0c55d11ec3e110524d02202101c1ad15c18f1cd2b62c027b30e1e30073484180010031642cd0840000a800a0390d402561427601000c00e00800913f80323a31c21e00000503b42a2b02650811dd07c0681c317c1e230e00c00e27623a31c21e7882650d233f0f01c402202101c0000dc53c3f441706107e04901a0927af7fc6280a800800a00913f80300000503b2b026c54726a3f251e57e43858158f5930e826e06335c1196ca1ec08845e18b3070004b24d82b012051e11b24d0013442080031921a908c44617c2ba0d90a70ee2f02fb0d702202101c0a01be28918028165318218805a3c708907025000f00b1d723b03c05b2922cb00709e6b304b45d4e906107e24742102f0061dc00217220c13212805f4170ec0fa1e22160500cb01b01240528a0f02271dd3672261270342703b62781da04006335c21f,
0x127426217c1e21311ea33f39f28816a12a4c215714e03145d4e961302a3822320890701ec0060026402ef2cf78055710111b2fb0d702202101c01b27015e18032d65318241718611418b1cd2b62c027b1e322d81113c18316162114b1ad15c7c52242a201900d0206510546520f91cc06056f23321c2f91db0125974052140782271dd36722610651a0db0d624f30e61427601000c00e0fb0010840000a800800a00913f8030030390d40251a516407d30726500000503b42a11b2341de5ba80a00c00e00062804e0a800800a00913f8035b600200d14510c6940f26571050000051c42b11fc3bc38411c11a11e07b03d03a2c70060de00200d2650dd4933d22792c810521e11e09c1850004b000400c00e0a800800a00913f80300000503b42a1fa1a56484170ec0fa24742120c49309c1850000a800800a00913f80303d08702f0340063f005f25965500200d1d10d51de02065126500000503b42a1fa11b11e11f3790a965661b2c027b3f542539045f43e3531a261e19814e55723a2fb0d701b2701802816531824170ec0fa01d7c550011e21f0320881ad15c45e09e1a517c1e21916b379300202202101c02700505c6ca03a2922793d22a201902065105465207d3071cc06021c2f90124052140782271dd3672262785f30100db0d61200fd2226264b00014d91db14b1ec16113c05a49318562100d00300416451a30e00c00e09c0000fb0a800800a00913f80328f58521e26500000503b42a1fa11b2341de3dd53f23b03c03a07b03d21f0321de39f26e23a2fb0d701b2701641f624d00421c2f91db0125034053fe2271dd2262782a81080db0d624f20418d02301e38c2c027b30e00c00e3ac0fb0f302202101c0000a800800a00913f8030a014805c6ca26012f2851b120b07d30700600217e0e105465254d0206510ea0990b101f45e00d00000503b2b11fa43811b23423328f10111b2230965682a50010df8560030390760300007af1c74ea0725232041fd23a11422214b16123a24d00421c2f91db0125034053fe2271dd2262782a81080db0d624f20418d02301e38c2c027b,
0x10051fa1fc5115232040731dd0220210a800800a00913f80301c0d709f2061406ca3df00701b01248985c07002b47401016466918a6b31fe2f707300000511b1c21c52ad1ad00f00b4f02e767038112b21817700100306b10008c4ee1782350494432c413a1f40e50cb1dd27019e07013d0270056e907b03d0060020dd13c18032d6531824171861140696521621b77c50ea1321281e50de1db1c15d675b22c1630e05c704b1ad0400b26ca1a612e2a430e3df00716420407165106335c21f0322f71a545e45d10518f15c4e961380a00017b00400c00e1ec16114b0a800800a00913f8030000052b011c1fa2341c22331fc3bc1c41de00f00b29958c000b2a1fa23323e1fc2042023c61b700f00b4f02e767038123002700500106b2310973e714e0f302202101c0a01482890491b71823e92b401b01280a02b3df00700c00e1647710060de00201a0920dd0001a445d1bd13a8261510a800800a00913f8030000052b011b1fa34a2333bc65e34e8c71ca2722788a351750e2040722023521dd0015e806f01102d1510e70c380300000511c2af50e0722031db02301e1624330f302202101c0a014862038625f2c400600234c13a4430ea0de0000a800800a00913f8034e80000058db2333bc8c750e4d64391b702202101c0008562d900f5c334a2500f54830000051fa1fc1c75115232040731ad45713400780330827030e07308814d0000057411c21c473e2ad1a500f00b30c1b7295244000b2a1fa1fc38517b06358676d1ec77a6694ed00018b42b15c02f0340311b511e5ca0025ba02a0251db38223208907030e61427601000c00e0fb14b62100d0f91a50000a800800a00913f80315c26500000503b42a16411b2fb0d701b0124052140782271dd2261061270342703b659710115e1f602301e43617c1e230e0f302202101c0a01be05c6ca1aa0f626119520a0776b30060021d10d50206512453f005f2596550f700d2650010840000a800a0030390d402516461427601000c00e00800913f80331c1de1a500000503b42a11b15c02f1bd01d17b1196ca0882ac11f65745e3790a9,
0x106335c21f4724044741e002b1ec1ad18f2d40000052b011b1fa1c22331fc3bc1c52028c621e0491321281e521e39f06335c18f2d421f4724041ec1ad7fc2496281ba4741e002b0a800800a00913f8030000052b011b1fa1c22331fc1c520257e4380e823a2b51920c474301812300f06b00157e00b0db0d60a800800a00913f8031fe4b017b0bd0651b72db06965205b2921ab07b03d0062c513a10e0024e817e0e12391980030331dd04045e0b26ca00000511b1fa2331fc3bc4d72af2042028c643922774301880329646509206b0013442083eb0000053823844d707250e50c2011fe0815b21ba1600a14c215731b10916807e06544501e0ea69206b74301817b1232b51920c406a1f51c40dc65318237735241713011c1540cd55a1960aa1930b000128d2511fe4ee55209e6b30f32ec2ee38e26d3715530e207b03d14e0220210a800800a00913f80301c2bc45638d1b72db0e10060de0020360dd4740716510031dd04045e0b26ca24d0a603f3df0070141e002b1644ed4b00330696526670000058d511b1fa1c22331fc1c52af20257e0e840121e2303db0e408c2624361ad37b70c0a800a04804d0a603f33f0ff06a09700e00800913f4c12bd1770a421f47240413d1e83f928a85d85c0702a81083df0071642d429600f00b0040141bd80313a1df0270054741e002b0170000058d511b1fa1c22331fc1c54342042028653c23be57e0e889d3f63fa1fe1fe3f93a42a81088d66a321e25f10e0650bd2d052b13a0060de00201a0dd45d04b27929205b17d19f02700501b0120d709f20611b1012d90220210a803e00a00913f01c06f0110b26ca10518f0010033cc2401db3df0071644ed85c07002b1fe00c02d0590c38031330330000052b011c38234a2333841c52af0722032265b141708a0e207b03d3f928a0f02a81083df0070451c60cc1641cb2281f80d90a70b10060de0020dd0491321281e57fc2496281ba4741e002b0130170a800800a00913f8030000052b02331c53861fe3be43857c34f0e821e01c0220212d900f5c334a2500c40f50000a800800a00913f803000,
0x12260060de0021321281e50dd18f15c0000a800800a00913f8030000052b011c1fa2341c22332276863290da0472e03831fb1262ac1661a10060de00201a0dd4930002f701303c02502a1740716510804c21571de2774e910e45d04b82655a1960aa10f0d81633df0071642230142a30e00010df00303307485618f4ed0000052b011b26a3f25551fd1c720454754b2af21e0816a21600a14c21571c11633df0071640ac1981c402202101c0000dc65318237735241713011c04901a0040142a30e07fc6288560000052b011b26a3f226c1c754751354b57e4385820e81de2343c437a4f421e4b31f373460f1de2048a721817702700501b01213408845e06335c21f4771ec0710fb0041b81321281e538812e2a465110518f27030e6928a523a2f73df00700c00e16415c0000a800800a00913f8030000052b011c1fa2341c22331fc2260010d04122342c327c1c83450a300f00b3c00030cd1621b7000b2a1fa23323e1fc85285785a8621c720220421e0012400c38031621f316556c51901813316c19f02700506f01102d21054e2d06d71a10927aa0000053822333843bd5144d52031de00f00b4f42d029958c339000b2a1fa23323e1fc85c4dd5150fb6861ba3290da0471c21b361e1982ac1661a11740716510804c215722785c0702bd4432c416247806a02202101c1b77c50ea13a0060de0021321281e50dd21e22650c1dd04045e0b26ca24d0040a603f3df0070140fb20406965206335c21f3b20a800800a00913f8034041ec1ad10518f15c4741e002b1de0000052b011c1fa2341c22331fc3bc23a74301812342d15f5781f52ee00f12c0d90a70b15842dc10806b00157e00b0db0d61fe4b017b05b29227908a0e207b03d4175772352c41621b72db0696520e113a0060de0020dd04901a0337fc24900014b0a800800a00913f8031511dd04045e0b26ca0000052b011b1fa2331fc4d73502af20420257f50e4380e82276861ba3290da0471c21b361e1982ac1661a10060de0021321281e50dd1740716510804c215723a4e922706a24d0040a603f3df007014164204069652,
0x18030000052b011c1fa2341c21fc26d02301e0bd1f44820270053a201a00401409700e3e718218c1190220210a800800a00913f80301c47405604a6ca00000511b3bc3ba2723fa6671ca4d720250f38a8563521fe5731cc06001946343246925f16e4d80061cf0656430f302202101c1fe03f1df02700501707006a02b22234f00014b1616210c00a800a13c05a3df00700c00e00800913f80316450b00000511b1fa23423226b1fc2ac43420420207807550f81c3fc55b5465573c685722633623e05902901812b23002700547412300f00b85d85c0a40e401705804a60a22606502333838625f4323df00716450b19100401405642e00000511b1fa3bc26b1fc6672ac1ca1c64d743420420207807550f81c3fc5463c68573c21fe02700547405604a25e4b71fe1dd00000511b1fa3bc26b1fc6672ac1ca4d743451152350c20420207888e3c726529f00b00400c00e0db0d60a800800a00913f8035296391210000051fa5175292040792442264b71650013eb06507e0a96562131784403f542539045f43e3531a261e1984170ec0fa47405604a1c98030c70bd23a00000511b1fa3bc26b1fc6672ac1ca4d743451150c2040722023c73c288e0781fe2b51920c474301880312300f00b1fe4b017b09206b0011510000051fa1fc4d751150c20407220207850e23a34d0ff00658908c2b712b21817761923002700521f1714ff1243e70b914e0220210a800800a00913f80301c1802816531824170ec0fa47404a3df00701405616450b10920c1cf00000511b26b6672ac1ca4d74342042028543c23fc81c5460ac85722600c00e00800913f08c1f410006b44554f2ec8031f50650ff02f0000053bc3ba2ac4d72744342048593fc0755460ad21e19f02700506f01102d17d0012400c38031db3eb00000511c2af50c0722031de6863290da0472e02ac1661a11743952e812e2a40804c21571de2774e945d1a545e23855a1964a206335c21f0b72f71ec21e1051ba24926d3710650bd1540cd10f0d81630e03df0071642236264b030e00c00e2d50010df07435d52b82600313a039076030,
0x113f21208a27929205b0cb0e53df21a1644ed05719e80308600000542e11b1c32af20407527227426e0e58a33f63f820238a4d63c650d22736c1cd2b623c22f15d3ee46900634b1ce5eb0270056430f302202101c38112b67408c16e02343338625f62129433808d43246885c03c09670b01701304804c3df21a09c0000a800800a00913f80300000542e1c32ac43451f20407527426e3f64d63c650d3fc55b54485722616512b08c0964ee43a07e02f0063513cb38c4b818b3071493c71bd05b29227908a0e279300228946a67701a16b09700e77014e18032d6531820f302202101c38d0b26ca0cb0e53df79b1644ed1a445d4e906707a13d0270050000a800800a00913f80313c4170a112a4c21575bd65745e00000511b4d52782ac1ca2af20426d07520238a4d64e63c71de2e723d10623a7430184b017b12300f00b09285d85c10d3e93df00700c00e00800913f80308906b0011510000051fa65e1c65112040781fc07250e2024d705601b0121772182af3df16413400708845e06335c21f0b71ec1de28a0f01e82aa05a0b920c2922793d24403f542539045f14e02202101c18028165318243e3531a261e19810518f4170ec0fa49315c2270fe19f02700500002a0590a324f0010030742236260df4b003907603027030e2d547526d0a800a2f700c00e00800913f8030000052b011c1fa2341c204a1073c940625c1fc09e6b319a01a03340a58471e0d81630e001b01227030848223019e80307017721812b16505b3df0070551644ed53e02700547405604a77000000542e11b34a26e27027273c3f63fa3f86a42021fe2001c766707538d2af1de02301e18c16d11308c1f412b2181771fe0b923022628907e4410a96561784403f542539045f43e3531a261e19814e1802816531820c72651df0270050174ee0614e947823a1de02202101c4170ec0fa16505b2922793d20012441c56550031dd04045e0b26ca10906a02b20c24d0a603f3df0071644b006965206335c21f0321ad10518f75b14b13c05a1611ec17b62101a0045004932f700c00e15c2270000a800800a00913f,
0x16531824bd17a1760790000a800800a00913f80365745e0000052b011b26a27851d26c5135820e427426e89327b08107c06837735200058126a27826c51358227426e8932720e32780dc1c44173100004b25930e43fa27326e27d22a09700e4c12bd18e08a0f313d02700506619e0863ee0ef0b528613055a26e27929205b4b818b30738d0b26ca06335c18f0571ec40f02202101c4b52103df00716415a33e01b01285c03c70b0000a800800a00913f8030850140260130000052b011b1c326c2021fe38638a57e50d3528ca3c722704923877722723d0022947313ee26d17074602202101c1de3df00716415a33e01b01285c03c70b0000a800800a00913f8030850140260135740000052b011b1c326c2021fe38638a35257c8ca86786b8553be0e426e08165f66058000026a27826c27426e3f726d00646951c0000ae34f3be0ac23723d41745813d31009700e76f22814e2bc4560f302202101c05722a02700527d3ee1de5530e21ce3df00716415a01b01285c03c70b0000a800800a00913f08501402601319e80308600000542e11b1c32021fe38638a35257c86786b8553be0e44010ad2274175b16a300034f0e426f1de1542b902301e4673a211c00646a0023513cb09700e77018c23d1354ee0cb0e50572890a924833b0f40cc14e3e213055a1960aa22612b1652273a413d02700514913c12907a18032d65318233d1311ea33f28816a12a4c21571de09857440f02202101c19e23106b23c22f46885c04804c05608603c1db04b45d4e961301770b15d0012440696521c56550031dd04045e0b26ca1a612e0643df0070140260131644ed4b007165141718611446b62101a08d00014b1611ec17b0330a800800a00913f8030000058d511c11b1fa2341c32af1fc26516e29402333838625f08c433000af23ba2ac3bc4342042744d63c638c3fc85723d4650290184af10f1914b000f00b0b0193000b2a1fa2040781fc07520238a38c51222679300201a03346a09700e77018c22640f09602202101c0bc4ee18b3072890e20a961c3e51f709801318e0270050000a800800a009,
0x185c01704804c05608603c2440696521c56551dd1da04045e0b26ca1a612e0643df00716407165104b45d10e02f0345ca00204913212805f29557406335c18f15a0571ec40f02202101c00024c3640a800800a00913f8034b00040140260130000052b011b1fa2351c30e420229a3ee3df00709c00085701701329600f00b0040451c60cc00000542e1fa1fc2361c32042023be34f26e3f61fe22727811d07855a1960aa5b211c1540cd1930b000100341768617013e0562440696521c56551dd04045e46801704804c6a500f00b85d85c22722a02700508615d40f24c3c60980874ee7460854b818b3070f307e26e65318214e02202101c0002bc45638d0b26ca04a36f0d51a612e0643df0070140261644ed4b003307165103c0131da15b3b102f0345ca0020360a800800a00913f80357400000512011b1fa2351c32af0e420240129523223109700e00800913f3e702202101c0008571820cb05730e48c27019e80308c43a3e910d38c23c22f3df0070451c60cc1640ac19800000511b23a65e66e2ac23c4342042742028673c288f3fa27234f22700f00b46f58d000b2a1fa2351fc23e2042023c604a11c77700228f28a0a924814b1f72861303fc1550810ef0b555a17014913d22d06657418e21208a27929205b29546301a13522727719f02a0590304e945d04b8261655196740270051960aa10f0d80f40cc01b0120d709f0ca11b85c03c02901825d1012a50b26ca25b1fb12607165125c1fc0fe09e6b308b0bf0010df0030040742650f006335c0571ec7fe70b3df00709c08501402601302202101c10518f59404a0000a800800a00913f8030000052b011c1fa23429811c27b09e6b355a04923877700201a00428f6a626d1707460ab0a402202101c0008570170131de1960aa06335c18f0571ec42b23c22f15d3df0070451c60cc16415a3075740000052b011b2341c326c1fe38634f51323e0e429501d0191133a219a01a0043ee3df0070451c60cc09c08d00085701701300000542e2341c31fe38634f23e26e3f623628f2ad15633f39f68641727811d07826e02202101c,
0x102f0340061dc00217220c13212805f4170ec0fa4932f715c03d0871df02700500003c30e00c00e29a29d2980a800800a00913f8030000052b011c1fa26d07e0614e904910e02f0340061dc00213212805f17245d04b1db34a2d90b26ca26d29506335c0571ec7fe24c2983df00709c08501402601302202101c57410518f5940000a800800a00913f8030000052b011c1fa1c329a4780560862440696521c56551dd04045e0b26ca46801704804c74462113212805f03d08700f00b1a612e0643df0071644b000407165106335c18f15a0571ec40f01402602202101c00024c85d85c2b603c0131da3b10a800800a00913f8030000052b011b1fa2351c30e520226d7812901c804a7c50f76af1ed2c327c00f00b26d36418b23180306b04b45d10e02f0340061dc0021720012440696521c56550031dd1da85701701304045e0b26ca1a612e0644b000407165104913212805f29a6a606335c18f0571ec42b23c22f15d3df0070451c60cc16415a3075740000052b011b1fa2351c30e520234f2b60290182b61cd36c2b51920c4123000b2a38238451151f0780754e638a1ff26d26d66100026c26a27826e3f72ae2271272ec2ee1e813d4384521702480ab0a43b10b909700e00800913f77014e2bc4560f302202101c38d04a36f0d523106b04b45d4e906107e0012440696521c56550031dd1da04045e0b26ca1a612e0643df0070451c60cc1644ed4b00330716510cb05722a02700500008719e8030865740bc10d02f0345ca00203685701701300000542e11b1fa2351c32af0e520234f40129a3ee1de1f80d90a70ee04910e02f00600217245d04b1db5742ec2ee04045e4707c50f713212805f1dc12703410619f02700528a0f001b0120d709f0ca11b10100100334a2d90b26ca3cc5e806335c0571ec7fe02202101c4b013300429a10518f5943df00709c00085c03c24c2980a800800a00913f8030850140260130000052b011c1fa1c30e42950290182b623c22f15d1cd36c18b30723106b2b51920c40010031232272140781272ec2ee04a7c50f71dc26d17015b7460851de468,
0x125d02202101c10115e0b26ca0011420b804045e2421bc06965213d15522d06618e02700521208a27929205b8110030330000a800800a00913f80326d10518f4ed33f0f02980000052b011c2342af29a11c77700201a3f925f1fe03f2710cb10d0a933b2861303fc0810ef0b555a1960aa10f0d80f431b37b4895450cc47401033f39f4e945d04b06b74301803306a02b30e2703df0070551644ed7fc6280a800800a00913f80300000542e11b3ba26a3f21c23821fe2023bc07538d2af38838638438a0e52720e82763fa3fe34f27b41718611475b62101a0f914b1611ec02a0252eb2954fe11b10115e0b26ca0010032421bc06965220700c00e09b0000a800800a00913f8036261101420b804045e10518f4ed03326d27b0000052b011c2342af0e42980d70220210a800800a00913f80301c09f3df00779c20601b01201485c07034f4741e002b01301700000534a4eb34e1c52950067d80024da6b501e01a2246275f57a27191c565542739c6914607fc27414b51c23a3a41de3fd2951960aa10f0d82076b60f45be1db33f0f027929205b8114895450e40a40174e947806b74301811050c3851cd1e318b3072e926b0011420b804045e0030332421bc0696521051ec35c18f06a02b30e09b26d2703df0070451c60cc1644ed02202101c0000a800800a00913f8030000052b011c2342af0e434f27b11c27b10518f34841810f0d80f43df0071643ab20762611000108400308355a04923877700201a00423a33e2ae31b30e09b2700451c60cc12426d0000a800800a00913f8031de0000052b011c2343860e434f8ca27427829501d01957f1133a219a01a0390d43f930e09b2703df0070451c60cc1643ab1060250f90000a800800a00913f80300000542e1fb23438634f26e3f623623a15518837b00058d57c4e44d44d757e2751db0973e714e0f302202101c0a01be2891802816531822301650010030cb0e523a05b2922793d22440696521c56550b922a1db04b1dd1da0400b26ca1a612e2a43df0071644b000407165106335c21f29e1ec1a545e45d10518f4e906107e247421,
0x11ca16a1604c215743415411c0a962833b2863fc4dc0810ef1c113d0663770b518e0270050000a800800a00913f80308a27929205b3e213055a1960aa00000511b3ba26a3f250d3bc6d426c0ad4db5132780e52af2b84171681090621c008829a65318212405d0b815b06b1004296140100010840030390d40250834e907e04910e02f03445d1a545e06335c11902202101c6ca1ec2b81cd30e00c00e09b29d2b63b12740a70ee0061dc00213212805f17227b11d07810518f3ab26d0000a800800a00913f8030000052b011c0e42c00623287fc0003f45813f25492792b64176a28d50001c70e426f1cd26e02202101c6531820977704bd17a17607911c0492381544345ca00201a1960aa10f0d81630e025e4b54063a43851cd1e318b30712703401b01227024c4fe1060252ae15b1242310cb0e510006b00123f0030332421bc06965210518f6140103df0071644ed1a43312b622a0870c31461df02700503c30e00c00e09b26d00029d27b0a800800a00913f8030000052b011c0e42af27826e2b841716810923223e0011420b80033451466140802e012e3ea09b01029d0da0473df00700c00e16429a11d07865318212426d00004045e15b4e907e04910e02f0345ca00201a0330a800800a00913f80327b45d04b4c215710518f4ed0000052b011c0e42af27826e50f2b64c45d120243906241729802202101c0000a800800a00913f80300000558159326a51126c0e427826e50f57e88f27429a08107c0681c40dc13e1680004b258159326a26c27826e50f57e88f2740e32984e945d1a545e61302a1ad34f6002e82e565106335c11902202101c6ca10518f3ab29a20700c00e09b6261100841ec16162101a0390d40250f926d00014b0a800800a00913f8030000052b011c23427b1073c940612919a40a58415f07a01b0122084825f30100db0d61df03c30e0cb0e574301806b04b45d4e961334f3df00716411977028816a12a4c215733d1311ea75b14b1611ec02a2954fe11b27b3a42241242741060250c314662101a0f920700c00e09b6261102e926b3851cd1e318b3072eb,
0x12361c33f626e2023be1fe22622609b52417d0d062f0ba8260030040c30e723106b04b1b512b6740070140260130000a800800a00913f80316505b2c70aa4e42bf05721769464f2c60000052b01c307527b05802b0130982af2c70100e01634a24e419e80306a14d1b53df00707316466900000511d2ad2171ab07b03d0060de0020dd04901a06e2cc4933d22792c81b40aa4e40ba64f1ed35746c04b1b537a4ed3b24b08110030330000a800a05b2c72f700c00e00800913f8030130172742c60000052b00e42342af1b71de85d85c07000f00b27b3a40aa4e45532c020b31b04804d2c41621b70f91a046c0030333c413a74f05b2c70e207b03d0060de0020360dd2b80ba64f04b1b52c62044741e001301750c0a800800a00913f80306a02b3df2171644ed0000052b00e42af4d226a2331c50744012cc2cc3ff11d1810400f50c45d10000a800800a41745c4411b12ef39057c18b4ce36c00123f0590bd06500316b0007af11d0e42af26a6de0ad26c4d90743c75464013fe1ff2c048e0520510a803e00a00913f03b06f01102d0d00012c274301813316c0921510c380300000550a50e3823844d70742032b83f985d85c0704345502992a81083df21716415c4741e002b01301729609234349900000542e51250a1fa1fc4d223323e1c53f626e1fe20227b49948615c27c2c30b019300018b51250a50e51a1fa1fc3821c234a4d20751b41b437a0324b02f73c00aa4e430e26d4ed1f31b862101a61380a00c00e17b81100005b2c782604b1b50030331ec1614e92c914b0a800800a00913f80300000511d2342af1c427462101a00401402608d61301701370b0001ec16114b0a800800a00913f80300000557e2341fc3841c326d07e0614e904910e02f03445d1a545e06335c11902202101c6ca1ec2b80f712481162103d0870d515b10f0d81630e030e3df00716461409b01000c00e29d0010840030390d40250832c02b63b111d07810518f3ab27426d0000a70ee0061dc00213212805f1720a800800a00913f80327b0000052b011c2c602301e01a0330cd2b925e1ce0e21aa0f6,
0x14ed85c03c70b0850140261eb04b82600303326539f10531178027401701309b0000a800800a00913f8032260000051c32342af27b6863ff0c70d024807e26e1c980329a11d0786531821705741de7463df0070451c60cc16415a0ab0a402202101c0008570170130000051c312011b51150f26c54757e34f0e41b707c0684170812d600026a3f227858126c0e427426e4002720e80d00491ab0e207b03d0060de00201a0330dd4932f700c00e1b78113430ba00005b2c72bf1a41b521769464f1cb05a0667fc2f108a2792c80ad1670d01253562c614b0a800800a00913f8030000052b02267451c907e02f0345ca00201a0042742bf05721769464f0170610810ef0b555a3f705a1180e86324e607a1496740070140260130000660b90674e92c97fc2f108a2792c80ad1670d01253562c614b0a800800a00913f8030000052b01c31b73d22794b00334932f700c00e27b8113430ba00005b2c70a800800a00913f1cb2c803d0871b72bf1a48031b521769464f2c60000052b00e40d004a81100300401402605b2c71da25304b1b50343c432029e0ba64f0bf00022636473c1ed35763d5cb5db3f26324e67fc5813a35ca0023f80a800800a00913f8032743dd2172c60570d00170130000052b00e41c327b4170d21a333f0f00ad2dd28a2263642742bf05721769464f0170130a800800a00913f8031253562c60000052b00e41c32780d00d048e0520515b403b0ba00100327b56c5190180bf13316c00467400700c19f02700506f01102d05b2c72bf05721769464f2c60000052b03841c320322608120212c0d90a70ee2971f767400731018e0270052f24d24b705b2c70873ff4bc07e4173f32f619521140e2261272ae15b1704345500aa4e404a09b82600325304b1b53c43200320ba0bf00020a04910e02f0345ca00201a0040140260a800800a00913f8032742bf05721769464f0170132c92c633f0f00000052b00e41c327826e20228a85d85c22728a0f03c40bf03c4993200320ba82604b1b52bf05721769464f2c600300401402601309b0000a800800a00913f8030000052b0,
0x159c4170000051c30e427826c26e4000e811b26508140807c2432375e12d72977612681163df00701402601316477a2f68080b60b913e8260030390760300a800800a00913f8033042bd5f12261051b72740000051c32340e411c2781fd26e4011ef4c42d74085d100005d09d0010df0030390760300740a800800a00913f80310b15633f39f1c004804c3df00701402601316415a06211d0780000051c30e42781fd26e0e911b1b72e329c17a1760793200b70002a10fc26310c6945592383d56500b615f1b22bd5f12260cf3341b71052651ef0750010df0030390760300740a800800a00913f8034170000051c32340e411c2781fd26e4010e827425c1fc0fe32c0d233f39f08107c06811d0781c40dc02901812b09823002700525b1fb12658b29c4c215761e19839045f6531822a16f815d0ca3df00716415a08501402685c03c01302202101c00000100307408b0df0a800800a00913f80303907603042e0000051c30e42781fd26e0e381c11b26555a19603827810f0d80f40cc11c77700228f3fe05903001b0d709f11b02925d1012a532f08107c06811d0786f815d0ca2e73097c51352a201903602065105465207d30708d1cc0602672f947501208585c03c0db0d63df00701402601316477a2261200fd0012003350033585fc0742ae2a129c1c402202101c0000a800800a00913f8030dc6531821051b73814170000051c32340e411c2781fd26e4010e881d1ef2672f901208585c03c0db0d61ef2f828b2b36bb47504e4b003907602502a0173200b70001616210365d21450f26572681162770fc26310c6942281ab1894e32375e15592383d56504c32392b26aa0b62260a30300df0a800800a00913f8033df00701402601316450a0000051c32342781fd26e4010e83861211b73fc1550810ef0b517014913d22d0665740a924814b1f728613055a1960aa10f0d80f40cc18e21208a27929205b1655190980270056481b704045e2774e945d01b0120d709f0ca11b02901825d02202101c1012a50b26ca25b1fb12607165125c1fc0fe09e6b300107408b0df0bf3df007164,
0x122608d0000a800800a00913f8030000051c32340e40e340154927734e38d28a35149c09f0d701b01285c03c70b0850ca3df00701402601316477a01d01979302202101c02700508d00607b2285af00204264f0384e42867c500d1350000a800800a00913f80303a2c71862260000051c32340e454934e55b0b02550067d169439704264f19425508f3572260c814700000511d5492392860d141d7c5000b623ba50a54223f2742b74d10060d136d05205103b07b22803a2c708c77e1f70983df16477a2173c71bd27419f02a22209b18e0270055af00204264f0384e418662600409621a4d901701370b14b1ec1611ef62100d22608d0bf0000a800800a00913f8030000051c32340e488c5492742723524d638a38c23823e27801d52a22816e00d09700e77b22605719e08608d0000a800800a00913f8030000051c32342023fa23627235238a23823e23a27422a0270050000a800800a00913f80301d01900d3c60983df00701402601316477a22603d0000051c323423623823e6cc2283ee57f00d28f3df0070451c60cc16477a3fe2260000051c32341fe26e3f623634f3861b71053d15741b722209b6260040140264d901701370b14b1ec0bf16162100d22608d0001ef0a800800a00913f8030000051c32340e411c1864171868bb0003150e426d1ef5e168605a1e80b980312966158030f23724314a4171ab2782260000051c32340e411c2781fd1b707811d0681056576de12914a0002b111c26f0e31ab1490983df00701402601316477a6492281ab1894e30b608140807c2432375e12d70b913e8260030390760300a800800a00913f8033042bd5f12261051b72741ef0000051c32340e411c2781fd26e2780cf3320184b002502a05205103b08b0752e329c17a1760793200b70000fc26310c6945592383d56500b615f1b22bd5f12261052652a14170010df0030390760300740a800800a00913f8030000051c30e411c2781fd26e4000e827408129c07c06811d0786f815d0ca3df00716415a08501402685c03c0131c402202101c0000a800800a00913f8030dc6531822d6,
0x100100307422209b6260040140264d901701370b7221ec0bf1611ef1ca1d36043290da0472f63f333f6015dc2160502002865af00204264f0384e418622617916921762103608d1350000a800800a00913f8030000051c32340e426e0e340127426d25c1fc0fe2114d65198e00980270051652104d10061b72681163df0071647746940201974c20a11602f63f333f60110b4c429c5d124b07b2285af0020384e428603a2c72cf7800c78262350311b527b20d05d09d4590d901f18111d2741350cf33201832003205205103b08b07504264f18622600100307422209b6260040140264d901701370b3bb1ec0bf16162103608d0001ef0a800800a00913f8030000051c32340e426e0e34012745802170470da6d61fd7202266e03030000a800800a00913f8030000054e512023e54d5550b11b701d0191133a241a2141b72f203a2c71f802912b0983df00716477a2300270052b808141f38f23707c12c1c62741350cf33201832003205205103b07500100307485c03c08b22209b6260040140264d901701370b5d524b06206829c1ec1616211ef0bf2865af00203604264f0384e418622617916908d0000a800800a00913f8030000051c32340e426e0e340127427258120001d01916d467000b6223223423e2362383c11c608c77e1f76742175893fa7c51352780cb8033e90863df00716477a2861866260040451c60cc4d90bc10d14b1ec1611ef62100d22608d0bf0008570170130000051c32340e488c27427254938a38c34f1b701d0192741350cf3320752523200b736d05205103b0d125505c2ca6530dc32f10125d02202101c0295fc28a1b70590305802e73813092a50012000030e907426d4e92c93352865af00203604264f0384e418622608d0000a800800a00913f8030000051c32340e426e0e340154927781d2b801d0192741350cf25a07525232003236d05205103b0d125505c2ca6530dc32f10111b09f0d702202101c01b01285c03c0850ca2a50014d901770b0030e907446b6217651ef1611ec33512b0980133df00705516477a2865af00203604264f0384e4186,
0x105205103b08b07500100307422209b6260040140264d901701370b14b1ec0bf16162100d1ef24b22612535618608d0000a800800a00913f8030000051c32340e426d0812dd3732df5d31bf00049a4d226a26c50a2787032170817417250a97532ae7526164592785d104804c3df00716477a05d09d00100307422209b6260040140264d901701370b3bb1ec0bf16162125508d0003a629c1ef0a800800a00913f8035af00200d04264f0384e428601f18111d26d2d659c21741724b2261860000051c32340e426e0e827b4c41c00004a126a4d926c51127826e27070827801d67b3aa3a9000b6223223427823e4002362382712553e210f4af28f2142370590303a67770020384e40010743521c10f40cc46885c03c04804c1091680c73df00716477a55a3f70a976376208129c07c06825582600322209b6260040140264d901701370b3bb1ec0bf16162100d08d0001ef0a800800a00913f8032792c84e92c91f812c1692d659c24b2261862174170000051c32340e426e0e858126d4581f767400700c0a94ec7227380c71680b980313d02700506f0110430000051c350f57c57e3f60e80e34003f827325511d16917918101f2007412aa14909811f00208f3571b76942741350cf33201832003205205103b08b07500100307422209b6260044d901701370b73d1ec0bf16162103608d0001ef0a800800a00913f80304264f1ca1d36042e012e0642f63f333f6014a02681163df0070be16477a26d2261860000051c32340e426e0e340121725c1fc0fe2114d60232b725e51901808b41f66b85c03c1655eb01e0270052ec34e0983df00716477a1c64d100607b2285af00204264f0384e47c513503a2c718600100307422209b6260040140264d901701370b14b1ec0bf16162100d22608d0001ef0a800800a00913f8030000051c32340e43f82705552380b05492002111fc25c28f3fe0590302556600fe4d600607b22802301e22116e1c611301d01979302700505c2ca65326e02202101c73806206803a2c71b72681163df00716477a6942740cf33201832003205205103b08b075,
0x12261780a92480000a800800a00913f2131c98030c70000051c340050f3f68923f888e2001ce2b767400700c02301e0bd18c06503145d4e90670b980362100d08d5b413503a29227906613d02700506f0110432260000051c30e511b50f3be0ad3c027310408107c06811d0781c40dc6531820004b226a27811b26e26c2762740e303e21526425869d0b622603e39b1731042001860000051c323411c40128f33000b21605027e0993ca30336f1fd04804c3df00716477a0011597c50032fc3320180bf32003205205103b27413528a6480776b307d30705c6ca5af31763f01f11f00265745e3791860206515ba01770b17b00401402601309b14b62103608d0000a800800a00913f8032260000051c323411c4011fc20035149c09f0d702202101c01b0120850ca00639802f0ff46885c03c20015d70b01704804c01d52a22827b1b72681163df00701402601316477a22608d0000a800800a00913f8030000051c323454654a12054d55555755b23623823e28a0063981d022c0f40cc4d753023c22f3df00709316477a22600000566e54a5570b023d34f2004c427704e5d100005d09d0010df0030390760300740a800800a00913f8035ad2f828b2b36bb2430fc26310c6940b62001c004804c3df00701402601316450a1432375e103e2261860000051c323411c40126e1fd10423c22f10427721323504804c01715d5304d70060650bd82602301e22116e1c611347601d2741350cf3320184b002502a3200b705205103b08b07527b64805c6ca2a201905465207d3071cc0602672f947501208585c03c0db0d61200fd0010df00303907603007411f3790206515af00203631763f18601f45e22608d0000a800800a00913f8033df00701402601316415a1050000051c323411c4011fd12003e0220210a803e00a00913f01c06f0110373cb3510061cf02f1bd80300000554655b0b023b27b1053d15740002b11c311c27920001d01927413525236d0d104264f2004353fe8d88d70590305b103c4220ef07730633f0d21a328601f6de12914a3be41727b0ad2171700cf332018320032,
0x122801d67a5904016774f6400000b6223223427840026d19a3e00cf3320184b002502a08b0750010df07402301e6093200b760805205103b0006dc1e42c01868260030390760300a800800a00913f80340028f5741f572a1070060020c813b01f45e1121fd20902065110511130d00d2262280000051c323411c12026e1fd13502301e0bd0652b725e0270051ce03a2922790661490981d400227219a2ca03145d4e90610c78260a98a87631b33b561e1982ae7417621045d117024804804c11d07827705d09d2b82c65747c52a201900d02065105465207d30708d1cc0602672f947501208585c03c0db0d63df00701402601316415a1051200fd0010df00303907603007428f1862264761350000a800800a00913f8030000051c323411c12026e1fd2362281c16d57bb00607b22803a2922790661490980133df0070be16415a01d01927b08d0b555a19603828a0206510776b307d30705c6ca7c52931cf1350000a800800a00913f80322626d0000051c323412011b0b02362755462382ca2ed72125501a00401402601308d0000a800800a0007af1c323427840023e2362712c60624c42d60810004a126a3f24d927840058126e26c5112722742701041048260030045b419a1d400227201d84e4f927b03145d4e90670b980318605c6ca1b72681163df00700c16415a67928f57400d0206510776b310522608d06f0110430000051c323411c1201fd2362732b806544501e30d1110c102202101c46885c03c0cc0f41c170b0000a800800a00913f80301704804c3df00701402601316415a4e90612007410812b85852ae1b152e07d3071301041121f572a1072d64494f52934dc0b555a1960385af0063970c813b01f45e2260000051c30e527840012011b26e50f26c0b05422372c023c22f46885c03c70b01704804c44515d38c0230bd18c06503145d4e90612003fc22662129461208d0000a800800a00913f80373f3df00701402601316415a0000051c30e527840043811b50f3f63be0ad8673c08920e82712b80cc0f433b46885c03c70b01704804c3df00701402601316477a,
0x126e3f885250f1350801734c21575ef09a05f4171ab1b503102f0345ca00200d0a800800a00913f80315a2261350000051c30e418600f00b6261840bf47046f1c71740804c215708115f7463df00716477a08502202101c3275d106211d0780f60d50206517c50f71dc0040140260136a56282472914e945d03126506e15b0565ef09a05f02f0345ca00200d2261da15a09b0000a800800a00913f8030000051c30e426e1354171ab1b503130f43807e1356485ef09a05f22602f0345ca0020360a800800a00913f80315a0000051c34010563290da0470804c215768641703e17057415b7463df00716477a08501402601302202101c0006485ef09a05f02f0340566570f20a70ee5ca0020360a800800a00913f80315a2260000051c340126e1350622250d90a70ee11d0784171356485ef09a05f22602f0345ca0020360a800800a00913f80315a0000051c340126e2770560cb0e505609700e77b0f30a01be05c6ca23106b05726e64866322a0270050870c30e72984e945d03107e0012442801225e44e26914600031dd09b1da1e906811d07832f0dc1a60e912e0640bf58b29c5744c215761e19839045f65318269c6f85ef09a05f02f0345ca00203615a15d0ca3df00716477a22608501402685c03c01302202101c0000a800800a00913f19e8030860000051c340126e2770e313522209b6264d901770b14b1ec0bf16162100d08d00082613e0810ef0b555a3f705a1180e86324e607a1490983df00716477a0662792c80b90674e92c926d24b2261350030040140260130a800800a00913f8030000051c323415a08142821526425869d5ad2f828b2b36bb0fc26310c6940b619a00d5d21450f26571c004804c3df00701402601316450a3275d10000a800800a00913f8032d644904e2431431862375e122822606e28f0000051c323411c1350061b72681163df00716415a0776b30026ee0801734c215701d3a86ed4f701940202065131213522209b6260040140264d901701370b14b1ec0bf16162119a00d22608d0000a800800a00913f80357410528f0000051c323411c120,
0x10ee2101ce03a29227908a1f70980cd15403819655a13033b0f40cc2fc33201836446885c03c24c01704804c1780a94496282ae3fc0ad08124715b0b906727f16706e1c90614e945d0314373e039a1254470424531860561a600412e0643df00701402601316477a0bf1c70f60d50206515ef09a05f02f0345ca00200d22602372f60932029e15a60805205103b0000a800800a00913f8036074b44b372c2280000051c326e2741b70270050000a800800a00913f80351901842e1910922fd02517d4af10f54b28e0983df00701402601316477a2261650000051c351a50c5120751352343c432029e0bf0008417c50f71dc00401402601320052005923f1b71ab1353fc08115b0b92d64492472910671864e945d5ef09a05f03102f0345ca00200d0a800800a00913f80315a22606e0560000051c326e2748522280f61c728d6b80da0470004707c50f71dc00f00b0040140260133661d90d50206515ef09a05f02f0345ca00200d2260a800800a00913f80315a0000051c30792001fe20420000f00b2d902202101c34a1f60a01be05c6ca8de3c334721119520a0776b311e01762103d0873644e66320e81181865ca00204a40306e05600d2266260bf0010030040140260131da15a09b0000a800800a00913f8030000051c32710740781b700f00b47046f58d000b2a1fa2351fc23e2043c604a08c77e1781f41000e50cb09700e77b1c906118c16204a09b0302532310570b90674e945d03118622a0270050c319e08606b7fe24c08502202101c5ef09a05f02f0345ca00200d3c60983df00701402601316477a22608715a62609215123f0e70bf0000a800800a00913f8030000051c327450e0751ab1333ee2273fe09b1da1273c432029e0bf46885c03c24c01704804c3df00716477a17840e0030040140260132112340cd02301e2b97550a94496281c90c715403819655a1302002ae15b24706e0560614e945d0311860f302202101c0000a01be05c6ca1aa0f60d502065126119520a0776b35ef09a05f02f0345ca00262103d0870a800800a00913f8030f700d22615a0000051c3,
0x117607911c1540cd10f0d81630e02236264b00a624f30e2d53df0071641200fd2b651411d0788a30a70b120274d0e207b03d2d71b361e1985ef09a1e50650bd82635d3724d04950010df0030741080390760300060de0020360dd4932f700c00e09b02502a77a0fa0000a800800a00913f80322604c00000526e4010e41fd0561c135211c55a1960381540cd10f0d81630e03df0071642236264b030e2d529802202101c11d0786531822a16674e945d5ef09a1e503107e0650bd82635d3724d04950010df0030741080390760300060de0020360dd4932f700c00e09b02502a77a2260ec0000a800800a00913f80341700000526e4010e41fd0e804c00f00b0043c204804c3df00701402616477a4915d10001422f43232ff2bb1311a333f39f0a965d71b0f165e64a12c10314a11d0781c90614e945d11e01701362103d0878b43f755a0b50ef03102f0345ca00200d0a800800a00913f8032261860565ae13536615a1d915d0000051c309b0010031ab1490983df00716477a1e80c71dd2f40a965d71b0f165e64a12c10314a11d0781c90614e945d03102f0341f60a01be05c6ca11e01762103d0873643f755a0b50ef1865ca00204a09b1da15a31206e05600d2261356260040140260130bf0000a800800a00913f8030000051c307815d46885c03c22f23c15d61b3f553b39045f00024c04804c3df0071d516477a1780614e945d11e0170131da62103d0873643f755a0b50ef13503102f0345ca00200d0a800800a00913f80315a2261860000051c33fd0f100151b00316523009700e77b0cb0e50570b906722a19e0865ab2273fe09b1da1271a612e0641c72ce0040bf2160502110232b70f302202101c0a01be05c6ca5eb01e0f702700562103d0871aa0f60d50206511ce03a2922790c70610a973973d76364906614909818674176205626119520a0776b346885c03c24c01701304804c3df0070be16477a0f10004e945d5ef09a05f03102f0345ca00200d0a800800a00913f80315a2266611b70000051c326e13520052051b0010031351c82905616320e81185856570f20a7,
0x11a212261e19841700000526e4012340e40e811b27415d21e77e2262ee2c41620000052743fc51120450e6ce3ba0750ad3bc2ac4d73c715a02b06a10020709b11e0923df00700c00e16477a61334f38206b00115134a15e1ec16162100d2260f900014b0a800800a00913f8030000052341fc52307850e57e1fb1355f309b0100ae03f0db0d60a800800a00913f8030a63df7975261212446c67b016477a2260000055175295210790d746327303613503e02202101c0000a800800a00913f8031a212261e19866712a0a14c21574170d700000526e4012340e40e811b27450f0780f13451460f100100315a11e16b00000526e4012340e40e811b27450f0783c70d722a27d3f92142952f725f0bd1f816911d07810642f23e09777b22614e3550f338d25d0d709f20611b20709b3df00700c00e1640ac1981196ca1c40c31461df02700501775b54e21017d0252871d31611ec0562eb10115e32f0dc65318203e02202101c0005070f166712a0a14c21574170a800800a00913f80300000526e4012340e40e811b27450f2043c707515a4e945d03122616807e0650060de0020360dd3e40ac2f700c00e4b016b09b33c3f14320bd13e03e02202101c0000a800800a00913f8031a212261e19866712a0a14c215741700000526e4012340e40e811b27450f2043c71fa0f13451460bf05620c13e0010030f111e0e900000526e4012340e40e811b27750f07823e3c613530b626000b2a07820511e0651fe22403f1df0270050170c325d0d709f20644426e02202101c0006632320ce3d908e3df0071640ac66723d0021122a201902065105465207d3071cc0601f226b1bc28012261e19823a21407842f23e1462952f711b20700c00e09b75b6210366db22665745e76512a0a14c21571611ec2eb10115e0bf05620c13e32f0dc6531824170a800800a00913f80358000000526e4012340e40e811b27750f23e3c60752040f104c0044930002f700c00e09b0a800800a00913f80377a2260000051fc26a23e3c62041fa0bf00f00b2d029958c000b2a3c623e1fc2041fa23304c3b53104bd17a,
0x12bd5f11053561250ad2171ef0cf25a1f908201209101005205103b3df00716420711e1bb0010840030040834932f700c00e09b77a0fa0000a800800a00913f8031861c422615a1b700000526e4012340e41ce1053d124b0002b111a2791c42ba1c02970811730804c215710a10b15633f39f5bd6575de1cc0600a800800a00913f80335439045f2250d932801f45e22606211d0780000054010e911b15a0841b21ef0566674932f700c00e09b77a2260ec4170000a800800a00913f80318615a00000526e4012340e40e81b71af36d1bd44501e3a201d01919d0c55d13bb85c07004804d06b10006a02b15d6211c62742245af00203604264f0384e42861ab10517d0fc1d22170cf25a1f908201209101005205103b3df00716420711e1bb0010030040834932f700c00e09b77a2260ec0000a800800a00913f80318600000540123426c1fc0e327811a0781b211d16917918101f0002b14010e311d5481ab1056570f20a70b12c703a07b03d0060de00200d0dd0000a800800a00913f80322600000511a23318626310c6940b60002b18c212117d0d81630e03df00716477a5fe5ba47401030814b85630e05509b2260000052341fc11a38d3bc1c415d54d31e4930840ac4d934f47401073d1ec16111e00413512a0a14c21570561a20206512262952f732e0dc65318270c1340070be0a800800a00913f80325706811d07849f12261e1981c30d233f39f41715d09b00000526e4012340e40e811b15a54d0de4932f709b77a22622280a00c00e0006280a800800a00913f8030f116100000523426c1fc26a54d4e51c420413575b62100d2260f900014b1611ec72438420700c00e09b0a800800a00913f80300000523426c1fc4e51c42041fb0f115a76813a0ea0010031dd1e90060020360dd1ad06a02b75b54d0206512260de1611ec17b3df00716404c3726f57d568070110811e5b507c06833c3f12871d31f812c16911d0784932f700c00e09b13505632f0dc6531821b22560f10d72805e44e26914606f17d364c6c803e02202101c00066712a0a14c21570a800800a00913f8030ac,
0x109a05f0002f700c00e09b77a22675007e02f0345ca0020360a800800a00913f8031da00000526e4011245ad2f828b8080b62430fc17d2785d104804d05d0b80010831432375e11051a50270051c412481100331b06a02b15d02a20709b11e0390d40250840001756210361860a800a3df00700c00e00800913f80316477a0d72261ce00000526e4012341da0811180e86324e61090674e92c913d22d0662792c800049d26e0e527826a50d26c4d711d1a52c810504e2793d24b00044930002f700c00e09b0a800800a00913f80377a22618600000511a1fa17505d0b827e0990010030040830000a800a1751597c52731d207d30705c6ca5af01f1b71d61a40de1eb1a531763f23564811f00203665745e3790206510562262f700c00e00800913f80309b0000054012340e511b0d70000a800800a00913f80381100303305b1892261750d70696521c565570465400000523411b54654254a88e2385442af1a580714d0882e56511a545e09b00000511b73e2ad0de2292741a01523ca30327e0992a20191cc0600a603f7c55001d21da0776b304804d3df00716485c07002b22234f21311e00416162129313c05a4932f700c00e0ac1981b70de02065105465207d3071a405c6ca1eb5af34b01f45e2260000a800800a00913f80309b00000523411b54654254a88e2385440781fa1751752264740102f709309b14b0a800800a00913f8030992a600000523454654a54954f55555b1fa26c4d935023d1da5731cc0600a800800a00913f8034d827b01d0192931cf00000523454655755b23823623223e23c1d201d2745004930cf33201837a0b74b005205103b08b0751d639d1a504b8262f779302202101c0270050002a201929334b1cc0600a624f30e09b2d53df00700c00e16477a2261200fd0010030390760300740a800800a1b700913f80300000523474154254d54f5572aa55b73e2382365440781fa1fd0de0060de34b07b03d0dd0000a800800a0007af5442331b727929203a08a0e20002b14010e511b54505608107c2432375e11090b913e06b10006a02b15d056621036304,
0x11ba24900075b54d0206510990b101f45e2260f114b1ef1611ec0df4791340a800800a00913f80306e12400000526e23411b0e403e2952f732e0dc65318270c85c07004804d0a603f3df0070141640ac1981c30d233f39f03e0220210a800800a00913f80301c4741e002b06e5a82d612441709b00000526e11b0e426a3f21c50e805818d3b55de1cc06035439045f0a603f3df0071640ac06e12410b1b361e19812f00600217e0e105465204c7c50ea00d2d50585bd65750954d0206510990b101f45e06211d0780804c215715633f39f15527929203a1b722611a11e00400c00e0f90000a800800a00913f8030f100000526e23411b0e40781342b032700300402a09d0fe22280a62816106e1242aa5d10000a800a2e012e2a430e09b3df00700c00e00800913f80316477a22600000526e23426c26a1fa3bc20470870c7147051c405821216512b22305801046200100307413502065129532e0dc11e5b507c45814921817702700501b01270c13425706849f12261e1c30d233f39f34f2f709b3df00700c00e1640ac19827929203a1b72260a92871d376303e3b006e12a0a14c21572d66900f11f812c16911d07814e02202101c0000a800800a00913f80335565318241712400000526e23411b0e40780e811a04d0483df0071641831616216282785d105d0b800108400300408306e10b15633f39f06211d0784930002f700c00e09b0a800800a00913f8030ac19803c00d2261245bd65745e11a00000526e23411b0e42320f129532e0dc65318270c13400725749f1220f102a0251c30d233f39f03e02202101c2d611e5b519a06e07c06833c3f161e2871d34c21571f812c16911d0784170844930002f700c00e09b0a800800a00913f8030ac19803c00d22612400000526e23411b0e42320e811a4f811a06e000b6240023226b03c06b10029811d07865318215b7fc3b11090e50cb09777b14e2bc0f30a01be05c5ff17a1760790d81630e061401011902202101c6ca0b922a0870c31461df02700503c30e29d3df0071641684e945d0310010840030040834b10ec41715a6485ef,
0x14e945d03122600000540011b0e56ce3f20ad3fa3f64d73c73f85470f13fc1551045655445d111d07805d09d0014d91ec0741490a92491f721817709777b0f302202101c0a014805c6ca5ff17a1760790d81630e022321f0322f713d0661bd13a19f02a19e07030e09b3df0071640ac1982ae1ba06e18e02700508a27929203a1b70c70614e945d0310650bd82600335d7c50ea00422280a00c00e14b0f90000a800800a00913f80316154d0206510060990b101f45e00200d17e0e105805465222603e12400000526e23411b26c2041c40c12ba1c02970f122510306211d07803e10b15633f39f13400000526e23411b23205844501e11243138f07833620885c07001d4d42240650c106b1004e906710906a02b0060c82a779300202700505c03a2a202065105465207d3071cc06056f2330a603f3df0071640010830193a61d665711902202101c6ca1ad05862102a02520711e08405b29227908a2128110030044930000ac1980a96280a800a7637417620f12d644911a2ae19a03c00d06e12403e2f700c00e00800913f80309b01f45e22600000526e23411b2320e81340a97211783fc1c90c70614e90c102202101c35f01e6a71122558283fb06b10006a02b05862107a15f02a0253df00716420711e0010840030040834930002f700c00e09b0a800800a00913f8030ac19805a2aa5616320e81185850067206570206510020c82a73a967b4033aa06e00d01f45e22600000540023411b0e52323f60e827111a44501e11243138f07833620885c0707250650062a20190206510546521cc06056f2330a603f0020c813b1d207d30705c6ca4d422465706b10006a02b05862102a0253df00716420711e0010840030040834930002f700c00e09b0a800800a00913f0ac19803145d4e90670b980303e3a64f908103c19a00d06e12401f45e22600000526e23411b2322762742700f10d81630e03df00716477a2265fe75b14b1611ec85630e05509b0000052343bc26c1fc38d1c405808110b15633f39f1c004804d3df00700c00e1640ac19806211d0783290da0470804c2157184058,
0x188c2721fc23c89d1c73f82742042ac85651750e0780cc4063fe8cc01b01227034f0008562f709b4830011510cc19e8030703df0070142a30e016477a22600000526e2aa23623a3be3c22723fa1c73f650e0783520d600e00800913f09777b22623106b0c38030e70000052aa23a3c22723fa1ca50e3520750cc4506c30321ba0002ef1b120b07d30704c0bf0046897c50ea12f00600200d17e0e10546520a603f75b54d0206510990b101f45e22614b1611ec0df4790a800a3df00700c00e00800913f8031640ac1983ad0580cc00000526e23411b26c0c118d24d4f4000b2a23338223e85f4df2050bf57e00b00400c00e0db0d618d0bf0df0a800800a00913f80300000526a1fa23e85f0792002040320010031652302124cf25d09777b0f302202101c21f03213d1bd37c2bb1311c370c04804d0a603f01b01217721814985c07034f2f709b33f39f0a914b7631550660bd0650f113a24918e08a27929203a1b72ae1ba06e12474113403e20450c21605006a02b3df0071640ac1981df0270050171f60a014805c6ca00600217e0e105465204c7c50ea00d0990b101f45e2262d50c111e00400c00e0f90000a800800a00913f80305800000526e23411b26c0780cc3f92142851b120b07d3072a81085ab8cd00100311a1c82905616320e81185856570cd15403819655a13033b0f40cc01b0121772181f711954d0206511ad1f60a014805c6ca10307c11d0780bd0650f113a18e08a2ae06a3fc0811ba13d0270052d624915506627929203a1b706e12400600217e0e105465204c7c50ea00d0990b101f45e2262d50a800800a00913f80311e0040f93df0070141642d485c07034f4044741e002b09b00000526e11b0e523326c0781c52741340000a800800a00913f0f900f00b0922fd0c38030e727c2c30b01930000052332041fc51a50e51207511a00115106b10008c00c00e77e2261f41620ff1dd2f40a914b0a800800a00913f80311e16b0000054006ce3f21fa3ba0ad3bc3fa3f60781fc2ac4d73c75232743f889150e3fc1190a914b0a800800a00913f8031780c71622c4061,
0x177a20700c00e09b11e1bb0010840030390d40250830000a800800a00913f80317512535610539d1eb05803e19a00d18606e2260d60c112400000526e2340e423e0de1681780a97227257380b98030000054003f23f64d757e0e80e33fe2730db5af00204264f0384e401f18111d0d02552ed0812d66c40ad21703c0cf25a1f90820122f709101005205103b3df00716477a20700c00e09b11e1bb0010840030390d40250830000a800800a00913f80317512535610539d1eb05803e19a00d1862260d606e12400000526e2340e423e2742720cc01f5af00204264f0384e42552ed6de07c0811091680c706b10006a02b15d02a0256214e92c913d0270054582128112792c82d64494170ad21703c0cf25a1f90820122f709101005205103b3df00716477a20700c00e09b11e1bb0010840030830000a800800a00913f80317512535610539d1eb05803e19a01a3591866661240d622600000526e2340e423e3ff0c12521f90820122f709101009b3df00700c00e16477a01d01900d36d05205103b0000a800800a00913f80341c30055817d0b600614529b6465ef1051b503122618600000523411a23e0ac54705835f11201d0190ff1bd6be18c1f40bd0652c502f06b10006a02b5ef08f3571057054a84da6b501e2246275f52c136815d02a20709b11e62100d1863df00700c00e16477a4515c50010840030390d40250830000a800800a00913f80317522600000527823411a26c23e0ad03e0a323f03205a0cc1a47062a81081bd13a2851b120b07d30718c08a27929203a1b713d02700513c4011311ea33f39f28816a12a4c21571c11630e05d60de18d0bd06503145d4e906707a03e04c2770f90bf00420400059006e12412f0060990b101f45e00200d17e0e10580546522260a624f30e09b31b0c10a800a3df00700c00e00800913f8031640ac19800000526e23411b0d600f00b0922cb2bb1e221605041624248300115116512b08c77e1f40e50cb8032120a975e1f72181770d63df0070142a30e016477a22633d18e02700500085612400000526e2aa3f21fa38223623a3be3c2,
0x185c04804d4f73a81b202a08400d3be41768605a0b932e2952f71de6f222d8110030390d40250000a800a1751e839d1eb05803e1c407a12909106a02b30e09b1cd3df00700c00e00800913f80316477a2261860510820000052340e405241706814a11d0780801734c215700026f0e411b0510a96281782ae3fc2911044495655445d111d07815b05d0b80b91090671c90c706b1000e50cb01b01205227030e24c3df00716461401029d0010840030040834930002f700c00e09b77a24706e03d0870614e945d5ef09a05f03102f0345ca00200d0a800800a00913f8030512260c112400000526e0820c706b10061400108400300408349324706e03d0871681090e50cb01b01205227030e34f2f74e945d0314170a973973d7630802e012e3ea29d0da04747401009b3df0070be16477a4c21575ef09a05f02f0345ca00200d0a800800a00913f80305122666174176208212400000526e0e40c16860d026e02202101c6620a94496281782ae1c90c729a11d07865318205d0b815b06b1000e50cb01b01205227030e24c3df00716461401029d0010840030040834930002f700c00e09b77a24706e03d0874e945d5ef09a05f03102f0341246570f20a70ee5ca00200d0a800800a00913f80305122600000526e0e427408226119520a0776b35ef09a05f02f0061dc0021724063fe7233371fa6142a30e002b0704931270344804490040000ab5f609b0f703d0873df00704571471316477a2ae15b85685c24700d22605106e12400000526e3510520b678e05803e1051a50270050de09103c81100319a06e12406a02b15d02a20709b11e0390d402508400017562100d1860a800a3df00700c00e00800913f80316477a2260d600000526e23405125a1f90820122f705205103b13915d20102a0251b83df00716477a0cf1bb27404264f1051452260011597c527301a00326f0830000a800a20700c00e00800913f80309b36a14617500000511a4d723f0910a96287637417620cc0db4492ae06a02b15d02a6214e92c94170ad21703c0cf25a1f90820122f709101005205103b3df007164,
0x10eb02402801601500500813600011b23440123218b4d723e0ad2af3bc0e32770b050f0210290182ea54a0b304702402801601500500813625b1fb25c1fc0fe00100324112608b4b003907603002502a00018b0784e451551d1fd00a01b0120cb07f13f62985c8621611ec50f3b43b324e3df06a02b30e09621a0448565d103502c34f05e02402801601500500813600023418b26c4d600980303200000500802301e0cd10f0d86140100010840030040834932f705a1e82b91630e03df00716477a15403819655a0b50ef1cd0f302202101c0000a01be05c6ca1aa0f60d50206515ef09a05f02f0345ca0028c608230e00c00e09b29d62103d0870a800800a00913f0f700d22602700049f0050322b22394c317f5340b66aa1053f755a0b50ef0820520322260000052340271190ea0c17427c91083d76fe1ad09b1f60a014805c6ca1090bd0650f113a65d18e0270051f812c10314a11d07804c0bf20431206e12f00600200d17e0e10546520911311a333f39f08a27929203a1b704804d0a603f3df0071640ac19885c07002b75b54d0206510990b101f45e22671b07a1290821611ec17b00400c00e0f90000740d705203e0580a800800a00913f80300000523411b03205a1e80820325c47b500000523e1fa85f2045270790c11770270052181f73df00701b01248916477a22626234f4740102f71d509b00000589d88c4d94df3503fd09118e02700500008a27929203a1b70f113a65d1f812c10314a11d0780650bd8260030a800800a00913f80335d31206e0820390760300060990b101f45e00200d17e0e10546522260000050e511b4002334d71fd07410f0d81630e022330e0cd15403819655a0b50ef00600217e0e105465235d31206e0d705200d0010030742220f96260044d90a800800a00913f80302b06a3df1640ac19834f71b1ec20447401009621a09b16154d0206510990b101f45e22603e07a12908200000523411b4d60580067200026ee65745e0801734c215701d3a86ed4f701940202065131206e0d705200d22608200000523411b23203e01d01919d0c55d171b,
0x100500813645e00011b2342b01fa18b26c3f43bc07905229f00b0e30c924d0040a603f50412106965206335c18f15c1a71501156f41ec18a0ce30a05e09005001285c34f08e30e3400448565d103502c0240280160150050081366b300011b2b01fa18b07920003d03e0290181a93dc1920c433623e05902212300f31900100336009e00b11e00404045e06335c18f15c1a71501156f41ec18a4c730a0900506b31ae1b001205e34f85d2b410d34100924e3b33df00703e30e00c0448565d103502c2d102402801601500500813600011b23426e0e42b04012321fa18b26c23e0ad0780320ce30a05e09005001285c34f08e30e3400448565d103502c18a6b306335c18f15c1a71501156f41ec03202717102402801601500500813602103600011b23426e0e42b04012321fa18b26c23e0ad07803d03e0813fb73d7227653a300026e26a26c3f502701d019158466220111000234b6223223e3bd02100100302200904045e0210a603f02701903604804d36000b85d8631611ec17b00a0ce30a05e09005001285c34f08e07165109e6b330e3400448565d103502c02402801601500500813611e03300011b23426e0e44012321fa18b26c23e0ad07803d2af3f43bc0325731411370240280160150050081362091662ac0804c21572a60a72b611d0783ef42635439045f7fc58100011b23424023218b23e0ad4d93f42790270f86860fa1c21b361e19820d04006211d07865745e02402801601500500813602700011b23426e0e440123218b26c23e0ad4df4e42af3bc50f2780210210810510ec07c06811d07837b00933f39f4e945d04b53d15011557a6584e72a20190361ca1d34c21573e33f161e19844145c39045f41714113702402801601500500813606965200011b2340e440123218b26c23e0ad4df4e42af3bc50f2780e80272b51920c47430184b038212300f00b09215136a0c307f13f0240280160150050081360e706b0001fa18b4d70785111fc20007550e02202301e1f51532a717916911d07811201d0190ff1bd02f6be18c07f13f0361f40bd06507e16813e4e945d04b,
0x11ea33f0f05bd18f15c03200011b23426e0e42b04012321fa18b0210010032d22ee04046336009e6b306335c18f15c1a71501156f41ec0881ae1b001205e34f45e00b09005030e04485d85c10d3410093df00700c0217d824a0271718565d103502c0240280160150050081366261597c52730364b026f07400011b23426e0e42b04012321fa18b26c0323b53107590e30c93e33022db1710a603f06965231675f2f63033ca09e0511145541b361e19841716917909927e04045e06335c18f15c1a71501156f41ec18a0ce30a05e09005001285c34f08e30e3400448565d103502c0240280160150050081366b37c527303611d07800011b0e42b040118b23f27803d0210290181a93dc1920c433623e05902212300f31900100336009e6b300b09005062600404006335c18f15c1a71501156f41ec08845e1ae1b001205e34f85d85c10d34100924e3b33df00708203205202717102103630e00c0448565d103502c2d102402801601500500813600011b23426e0e42b04012321fa18b26c23e0746a85d816e0eb07462d48c18b30742635439045f34c25f38663a49e2914e945d04b02200904045e00100336000b85d6264b00067d824a6861710f81c21b361e1981740804c21574170580a603f06965221b20e0b304701b86316117b00400a05202107165109e06335c1a71501156f41ec18a0ce30a09005001285c08e6b334f05e0d330e3400448565d103502c02402801601500500813618f15c00203600011b2340e42b04012321fa18b26c3f423e0ac03d08202301e4b861164157314113702402803700813612765b3946d1021599000234b6223218b23e4e751f0b05560ab6cf3be3c023c07401d2da1d13c803502c14713b0c817916911d0780062a20191ca1d34c21573e33f161e19844145c39045f14113702402801601500500813600203600011b23440123218b23e0ac4df5174dc0e305829f00b24d00421c2f90e30c903f50412106965206335c18f15c1a71501156f40881ae1b001205e34f3df00703e85d85c4542a01611ec47c30e00c0448565d103502c024028016015,
0x10a865745e3400730104743140f90c10cb00011b23426e0e42b04010c53ac3df00747401007306335c65745e04601106f1ec0c56510843881b807608d03609109b2d40c100011b23426e0e42b04011fa0cb4f404c0333390710007452331fa1fc85c23e2af0c53880fb7c50ea3ae85f16102705168109117b03204f09e6b30b212129f00b39106c85d1a612e0644b000407165106965206335c18f0571ec14009f1a80ca6ca01b01206d01106f85c85685700001701308547401034009b2d400011b2340e42b0b622331fa03d08d31f20440408d47200800042a2331fa18b09b2763df0074740100730a865745e02131a0910820360050150160c200809b00011b23426e0e42b04012320c12763df00730e19c06335c0461ec8e40600bb19b00501501602e04100e0c20080001202b01fb03c2ac0a812b09801333567211e0041d985f1611ec07402a02501b01206d85c19b8578e40600bb02e04100e0854740103400050150160c200800042a2340e426c2323bc1fb03d02107608308203602109100011b23426e0e42b04012321fa09b4170a112a4c21575bd65745e00011b0e426d0910805d70274171d328709165745e4c215700011b23426e0e42b03bc1fa18a03c26c07601b01206d01106f85c85645485e1611ec17b0040840003df0070854740100730760001202342b03bc1fa18a03c26c3f409101b01206d85c85645485e16117b0330840003df00708547401019c06335c04601106f1ec0001202342b03bc1fa18a03c26c3f42ac0763df0070140265a110206d01106f85c8568570170136ae0a30000760590300001fa18a03c1fd0844175a911485f16107417b03204f09e6b30b212129f00b39106c85d1a612e0644b000407165106965206335c65745e0461ec14009f1a80ca6ca01b01206d01106f85c85685700001701308547401034000011b2340e42b02323bc1fa18a03d08301d0191b8158466220111000234b622323bd0824178bf8c00000e434d3f507402901811b1012a525b1fb12625c1fc0fe00100347a08b00038ab2a38234d4ea51551d5230781fd0324170d2,
0x11532a702301e0bd1f418c06511201d0ff1bd02f0587c52a201902065105465207d30714113728012261e1984d407f13f6574440220091e900136032c0d233f39f0810ec07c06811d07832a0a14c215753d15011557a6584e700b09005085d85c4543b28be4171611ec17b0c500366712c0d901f45e08309107002b11e0820360eb31f15c4b035a09662b01301700800011b23426e0e41fa232b2a18b1c54e44df4014dc0780e809200a53332c0811601c30d233f39f2ab0b30470a14c21574170a861e19869717131f15c30909202502a35a09662c0130170081200fd0012a020500011b26e0e407618b2781c54e44df3f81fd0c53b50f82021b300058726e26c00926a2784df3f85170e90a800a07165109e6b300011b18b4e41fd0782af08d02131a09108201a0390d40253144740103400050150160c200807665745e0cb00011b23426e0e42b00834740102763df0070730a80050150160c20080001202b01fb03c0760067c06d877f6ac0020a04b907609b2d408d09114862018217e0e12391980491321281e508306e0c500011b23426e0e42b01fa0cb6126102940820760cb0cc09100011b23426e0e42b01fa23208301a00434008208300011b2340e42b01fa23218a03d0cb2d200100336009e6b30900506262d185d10d34100900b0520271710917c70eb3e60782a201926415723919878545f04906e0c514113721c2f90e30c903f06965206335c18f15c1a71501156f41ec2e53930d330e0446511ae1b001205e85c8565d103502c02402800813634f3df0070cb08201a00400c01601500500011b23426e0e42b01fa23218b0cc6860f81c20a603f1b361e1981740804c21570c144906e4e945d04b02200904045e00100336000b85d86316117b00a07165109e62605202703c01a0c509b0914b000406335c1a71501156f41ec18a0ce30a05e09005001285c34f08e30e3400448565d103502c0240280160150050081366b318f15c00011b23426e0e42b01fa18b3bc03d0cb08107c09137b33f39f37506811d0784172d606e00011b26e0e44004d726a3f24a04e457e0e80c1,
0x16527c77be0eb0821ae1b001e20d06211d07801f45e6260041840812020cb1c221c2f934f01205e2b43410090910e30c903f1b361e1980f80cc44903c00d08306e0cf3930d330e0448565d103502c3df00700c0c52d102402801601500500813600011b23426e0e41fa23218b09229f00b85d10d24d2d112128012261e19808116032a2ab0b30470a14c215741709200421c2f90e30c903f3930d330e0448565d103502c0581712b628723602065111d07833c2f50546520d901f45e2624c730a05e0900500240280081360122b434100909134f3df00700c0160150050c538e0776b308300011b23426e0e41fa23218b4010cf01b01206d01106f85c85685700001701348a77a0830044490bd5740854740103400d600011b23426e0e41fa23203d0c541729c4080000e41c326b0bd0cf66b77e0090e30c918a6b385d44a5472be01c0a876820d06211d0783d07d465318225404804d0eb0e444e07201765745e0206511740804c21571840812021c21b361e1980f80cc21b20e0b304701b8631611ec02709108217b0c50030040ce30a09005001285c08e0a603f0cb44903c00d08306e0bd34f05e0d330e3400448565d103502c02402801601500500813600011b23426e0e41fa23203d18b0d65283965ce17b01800f3cc4b03de26a00112029f26963600b11e0040004304341faaf24d74a74b33504df4d92ac3f81fc2004eb2705162743fc51052223c0780cf08107c09132a0a14c215737506811d0784172d600011b26e0e426a3f24a02784004dc0e80cc6863fc08109174172566265745e00011b26e0e426a3f22784003f90cb29f00b0e30c985d24d4b012128012261e1980811601c30d233f39f2ab0a14c215741709221b20e0b304701b8631611ec08203617b0c50030040a603f12c0d30580911712b628723602065111d07833c2f50546520d901f45e2620ce30a05e09005001285c34f08e30e3400448565d103502c02402801601500500813638e0776b308300011b23426e0e41fa23203d18b4010bd08120212c2970f822506200058126e26c00926a2788913fc0e90581f5,
0x10990b101f45e0d609b77a0830cc00011b23426e0e41fa0d70ae0840040e90cf02700012023426e26c2b154d1fa18a3bc03c27826a0c53b52673d818d02301e2f00a014805c6ca05326012f2851b120b07d30700600217e0e105465254d0206510ea0990b101f45e00d2020cb0911b361e19809204306e0bd88e09f1a801b01206d01106f85c8568570000170130850ca47401034009b77a0830cc0c500011b23426e0e41fa03d0d632e0dc6531824170d011d07809100011b26e0e427227826a3f24ea4000e80923b50430bd2673d818d02301e2f00a014805326012f2851b120b07d30700600217e0e105465254d0206510ea0990b103657420212c0d901f45e0911b361e19841709261d09f1a801b01206d01106f85c8568570000170130850ca47401034009b77a0cc2bc05c6ca08300011b23426e0e41fa03d4010c585f1611ec33512b09808c77e1400ff0e50bc13a03204f5330a14c215732c0d233f39f08107c06832e0dc6531820432b60273b009111d0786901f612129f00b39106c85d0bf4b00047c52673d818d02301e2f009f1a80ca0a014805c6ca05326012f2851b120b07d30700600217e0e105465254d0206510ea0990b101f45e00d01b01206d01106f85c85685700001701308547401034009b77a0830cc00011b23426e0e41fa03d3fc0e30920ae65745e02065108406e0040e90cf02709103c0be08200d0830c509200011b23426e0e41fa2320cc4171221a261e1983a50ae6570842b611d07833c2f505465201f45e0040e90cf09128723602065100011b2340e42b11fa3bc03c18a4010be02e04100e6051901ac06c68604300c0be0001202b154d18a1fc278af327626a0ae0bc28404585800f00b0ae0cc06d8e402e04100e02d01106f85d85c4541611ec17b85600008400023426c1fa3bc03c18a3f4b2a0cf14c89a10285a8576878985b430e8563df00700023426c3bc03c3141fc3521c43f4384af20cc08c77e7683fa01d1441d40026571534200192091fd02065123326a29f85d10d00100343b15c2ad15633f39f0a800b18a4c730a0900506b3324302054,
0x12833d345e3a906e0dc54377a41307500011b23426e38eb6238223226c26a4d7aba3f23ba49b4a04a34ac3504e44db1ca2b14000e81fd50f3840750b027234f0de41f66b1c63a677700203819655a0b51c14d408265701f45e03145d4e937b0292ea60325c1fc0fe2bb1311c333f39f0d60a90277632ae7417620812d606e00011b23426e38eb6238223226c26a4d73f23ba49f4ac3504e44db2b14000e81fd50f38407527234f2700dc22977a15941d0d11a01523ca30327e09901d14411f2a20190da1d86570f416f12d0790e444e0720171fa20f01b8631611ec08217b0830040090eb07f13f0b30471411370ce30a09005001285c08e0a603f0206510546520776b307d3076483795af00203631763f30e3408565d134f05e0b409503502c2b611d0782f12f205601f45e04402402801601500500813600011b2340e51fa03d23226c3f418b2b14010db58f3500197c5000234b622323ba4a44ab54d55223623c0b00da00635f01e69511346c39949b58f3507c52a201901a1200fd0012a0003205000234b2a2324d73ba49f4a44ab4af1c54e44df54d54f5555575465522361fd0831236cf4b00181fa20f01b28e00f82d1ed6af6320e81180811090b907f13f13e7fc24a2910674e945d04b02200904045e00100336009e00b11e0830b409585d86316117b00408d05202706335c18f15c1a71501156f41ec18a0ce30a05e09005001285c34f08e30e3400448565d103502c0240280160150050081366b300011b23426e1fa03d3bc26c26a18b2b00d70010030390d42fe36b1740804c21573624fb0550640ed0140c60a50451840ae60502e04100e0050150161901ac06c02a0252b602711d0784960430c200801f65745e0cc0210be77a09100d0206510830d700011b23426e0e40d64175075080000e41fb26b0cc4f202e04100e5e50050150160c200800042a1fb38c4d71c234a34c2323ba3f226a0c50050150160c20084740102763df0070001fb03caf20210210823144740103400050150160c200800042a2340e426cb621fb03d0be4173b05090c565709106e0be54d020651,
0x10020424471251672a903819655a0b51c101f45e00011b2340e5b622323ba4a44ab4db2b127840023e4d34dc4e30b02750de7205313f01440001200094f12b154d56123e0b10dc1d12da0da006350000234b622323ba4a44ab54d4dc5522360ac0b00830010031b90184b01c865c0381d01073602111953250776b352c08201e1122552ed2905616320e81185850067206570206510020c82a73a90193aa0810830d60272ae3a600d29f2d606e01f45e00b11e00011b23426e1fab2a23226c26a3f23ba4a34a44a74ab4ac4af1c54e44df4db2b14000e83842004d34dc4e32720780b72da1d100619456258f2a267c05465207d3071200010033602bb1311c333f39f0a97637417625bf11e5af0020424471251672a903819655a0b51c101f02065156100d06e6320e842358565745e00011b2340e51fab2a2323f43f23ba4a44ab4ac4af1c54e44df4db2b13f64000e823e2004d34dc4e307869f2750835af0020424471251672de14f03b03819655a0b553212d07901f0830040090eb0b30471411370ce30a05e09005001285c34f08e0a603f30e3400448560b70206510546520776b307d30703145d4e90670b907f13f56100d06e6320e85da0b40950240280430081360df0d658565745e00011b23426e03d38223226c26a18b2b14000e81fd00a21100a43d0a943c16a1604c21573fc2f310307c11d0781953250776b352c0821fa20f0b409501e1122552ed2905616320e81185856570060020c82a73a93a63aa0810dc0d60272ae21b20e0b304701b0de0180090eb03502c0ce30a09005008e0f416f01212d07985c48714f03b13946c08b2a201900d02065105465207d3071411370a603f1200fd0012a000300420534f05e0d330e3400448560b70240280160150050081362d649606e01f45e00011b23426e03d38223226c26a18b2b14000e81fd2720df00a43d16a32a4c21572bb1311c333f39f0a973976374176200011b0e53f418b4e43f64000e81fd0784dc2750dc54910f65c02703877709777b2f310307c11d0780d638772a6572a70193aa10723d0021122557c52ed1ee,
0x14df2ac2b002202409005036000b0011510220280160150050081360001fab2a18b1c51fc4d751151d50e20407820003e52963903e00011b1fa03d18b2b05290790b701d27e2a60991443263030002342402325550094d95115492360b10af00106b10044f2ea0000764e44d751d50e07838d08b0290181992a52892cf7800c723513e20c41f38f2aa43e1c641a21411301d6e82a20190206513e33531a261e1984416232673d81200fd00147a0530374d419006c0e50bc88f4970036485af0020af06210a11d07863f03c01f06335c65745e0571ec2af09829227906605a0de04f09f1a80ca4403f542539045f08b47b0d70820c03e51802816531820d601b01206d01106f85c85685700001701308547401000a50b0b74b000434000011b23426e1fa03d23226c0df03207165109e6b30b26ca47b00011bb2a38238a34d4ea1fd2af0de17b00434085f1611ec0002341fa03d3bc26c3f43141c334d1fc0d731f4ff17017100800042a1fa38226b18b00a01b01206d01106f85c85685700001701348a0ac19800444957408547401034000a00011b23426e1fa03d23226c26a0b71c02ba05808110b15633f39f0f802402801601500500813622510306211d0784f10db0d60270d708201a0043400b700011b23426e1fa03d23226c26a18b00a5af0424471251672de03819655a0b553201f58f0020195616320e85da5854f90df0e30c91411370ce30a09005008e0a603f85d0de0eb0f416f12d0792fa1ee14f03b21b20e0b30470d31fa20f0b409501b01285c4541611ec17b00a4b034f05e0dc65745e2c136830e0448565d103502c0206512596553a67fc2d624a0240280160150050081360db0d60270d708201a00434000011b23426e1fa03d23226c26a18b0e80b755624d4b000f00b2034840b717b2553a62ed00d35337861e1980a902743c16a1604c21572ae3fc2f310307c0812d606e11d0780d600011b23426e1fab2a23226c26a0093f23ba4a04a34a44a74ab4ac4af1c54e44df4db2b14000e81fc2004d34dc4e32742720df19456267c0830206515616320e84235856575af,
0x10e5232b2a0093ba4a44ab4af4e44df4d72b107869f69440103e0290181a93dc1920c433623e05903e00912300f31900100336009e6b300b09005030e09644804462605204006335c18f15c1a71501156f408845e85d85c4541611ec8565d103502c0240280160150050081364b000011b2341fab2a3bc18b26c3f41fc3844d82b00324e945d03106544519006b10006707a85f1611ec5d504315568133512b03204f3952e812e0643493842681160010034cf11b08c5601821f708a14014909806627929203a07b03d0ff0e50bc13a1f612129f00b39106c0bf4b018d02301e2f00a014805c6ca05326012f0e10546522851b120b07d30754d0df0575747c585d2673d809f1a80ca1661a10060024070ea3ae01a00401b01206d01106f85c85685700001701308547401034009b2d40b70d600011b23426e1fa03d0de11c13055a04901a2381540cd04c1960aa1930b000112129f39106c0030f50c400f00b24d06965202d0de4b004f01106f34f04045e2bf1406ca18f2d400011b0e51fab2a2332aa2780ad23e20034d4df4ea2b00df01b01206d01106f85c85685700001701348a0ac19800405a13c7060854740103400e00d60df00011b23426e1fa03d2320b71590dc6572596550b704804d2c13680560c01ca16a12a4c21572f61311ea33f39f0eb0b30470b40950ce30a05e09005001285c34f08e6483795af00268a1a71501156f41e722e63f19a01a0047fc70670830401f45e0226978ab0a603f14d06a02b30e3400448565a002402801601500500813645d4e906707a00011b2340e51fa03d23226d18b0e000635002f0ff39949b0da000234b6223254d5553ba4a44ab4e44d75465522360b00c022977a41d0d11a03ca3030af52a15201f45e2db3020546520dc14525965504402402801601500500813600011b2341fab2a23254d55518b4df4d94f12b15425442360780b10b706b74301807f13f2964650010030f525003e06a02b09e6b304b24d0696520b71c565504045e06335c39d1a715011531f15c4b000435a3400130170086f41ec00011b1fa03d73e18b1c51fc384,
0x10206510050150160fd5bf0393dd0e911d0780373420960931ac06c06335c65745e04600c1ec07300403326f0fb0d600011b23426e1fa23207d1ca6e602e04100e1901ac06c0840f10e00ac1986a003701106f05a13c15f07a16a12a4c215719a7fc7067085bd65745e07d6531820d60de08201a0f300011b23426e1fa232b2a0fb06335c04600c1ec19c07300012018aaf32b00f180985c8560000890864740103df00700042a03c23218a3ba3f226aaf20e02811803e50270cf00059323426e0e51fa03cb2a3bc18a26c07d7630ad08125541e12f18d24d2de27f1670a92ae43f45a6325612901c84cc6bf56732100f00b58574a14f03b43739a1254470424532344993a70f17987117906a97004e51f50060020c87a30197c50e079a71701b48c07d30720378f01e7c708803e6570206510546520b70d600a15c4b00eb0720b30470b409514113717c08e21c2f90e30c903f00985d8621611ec2b611d07824a01f45e03208201a8b350f24e3b330e0441ae1b001205e85c8565d103502c02402800813634f3df00700c0160150050de00011b23426e1fa232b2a18b0f36d97bf73b7ab6bc4fa1c728d251000234232b620094a44e054d55107923e3c03c72360ad1ff0f12ef4506c500f00b4841b152e00600201a0c813b0001fab2a1fc2004e75495570792020b03c72370e00c00206510776b36483795af00231763f01f45e00011b2340e5232b623ba4a44ab4e44d72b10b04010887203243021441590001200094df2b154d54f0790b103e08c77e84b6713a63fa23326a0011202a207d30708859103e29f3ed01d0191447d16572091fd0206513243020546527c706b00301e08200d62c06500b01f45e11e00011b2340e51fa232b2a26aaf20093ba49c4a04a44a74ab4af1c526c1fc4d84e44df4d72002b12780780b70012d20f57be0001fa0762063c83bc03e3ba4a01c54d820007869885906b00f4900c40001fa2064a01fc2002046990651a021d0010031202a207d30715205601d0193243020546521440c00776b364811f6573790206515af00203631763f01f45e00011b234,
0x11930aa19655a0b50ef05100100336009e00b09005085d54586316117b3b207002b62608d05207a12971b0b106335c18f1a715011531f15c4b070e0130170086f41ec18a0ce08e6b300011b2341fab2a3bc18b1c57f47eb2b003d03906220d05d0b80010033620ae11d0786058881901ac06c02a3dd07304628204f0c20080551bc1e315e1103ad0390d40258900206510f165745e0104743140f90990e900011b23426e0b10a203c5080730370463420931ac06c67e0050150160c200820800d05631a05521a0960c60a51f01f10450640ed01410602502065107665745e0e93400de0d600011b23426e2320996a00370c54960430c200801a0390d402500042a1fb23238c4d71c234a34c26a05601d01927e05d0b80992521f92e61380d10b20781100011d900336178028918032d65318222d13c15f07a28833d1311ea33f39f21249431a0075022f205603711f3791ca16a12a4c21575af00268a5bd1e722e63f0d619a5740b102a02508201a00450108401f06335c65745e0461ec14009f1a801b01206d85c19b8578e40600bb02e04100e0850ca4740100050150160c20080216ca07d0e900011b23426e232af20de02901819900215e2cf04f41438f5f91c640d2144ad44a48d79d02111301d0196e80536a701a0040965680370c20080008c923426e1fb2323820754ea2ae43655b3842762703f83f62382363fe0b00b285f1611ec02700023426e1fc3143bc03d1c326a34d38426c0b167212b09801333530c00402101b01206d85c19b8578e40600bb02e04100e0854740100050150160c20080001fbaf23850841a809f0ca11b1010b26ca00100324206965228204f1bc1e315e1101420b804045e03302101b01206d85c19b8578e40600bb02e04100e0854740100050150160c200800011b1fbaf22af07d27929203a07b03d0060990b101f0021321281e517e0e10546520f106605a2b10640ed01421a0960c60a51f01f10450840de8568e400002e04100e01106f09b2d407d65745e0d600011b23426e1fa0e93ac3df00730e00003c2331c61c4af20840a203c00d06210a0ae,
0x108b00300408c77e18a37b33f39f4e945d03105811d0780d926238e0776b300011baf226a0094a026c4e44d754954723c27826e2b13c451d0e420407840105408116037b06a02b33f0f02ab0b30470a14c215713e3311684170a861e19859f12c0d906965206335c18f1a71501156f41ec06107e04910e02f0344e945d02250d69618a6b32b650e11d07824a31f15c4b035a1162680080a70ee0063ba00201a0043403b903e00011b1fa18b26a1c503d4e44df26e2b002547401031408201a00403271b07a1290b10250050150160c200803e00011b23405272902e04100e00501501600c0801734c215705a1e80550931b61d50640ed0140c60a504565d02065107665745e03e3400b100011b234af302501b01206d85c19b02e04145485f1611ec08402a0250600bb00e0210854740100050150160c20080002343f426c1fb3bcaf203211b1012a51f635d00147b00347a0d754d1661a107a12908c77879470f1e155a0b50ef1f708a27929203a07b03d2f00a014805c1406ca1490980ff0e50bc13a0bf4b012f0e10546520df0510577fc65d0801734c215771b7c50ea85d09f1a80ca0063ae00201a0044072673d801b01206d01106f85c8568570000170130853df0073ac47401009b0ac19803203965745e05a1e80b100011b2341fa03e2b10640ed01400501501600c21a0960c60a51f01f104500012026a1faaf303901b01206d01106f85c85685700001701348a0ac19805a1e865d0cf07a12908201a71b0b100408547401003900011b2341fa232af20320b700a15c4b007214113724e1ae85d8c97fc65d03e21c2f90e30c903f0546520880eb0b30470b409517c08e3df0db05171b00907a12903265745e0801730b14c215702065105200708201a00430e0441b030a09005016f01205e12d07985c8565d103502c02402801601500500813634f00011b2341fa232af218b0390067200026ee01d3a86ed4f701940231206e00012023426f0e8232b622b154d40003203207a12971b0b124e3b31ae3df03900011b2341fa03eb2a3bc18b1c57e87f47eb2b005200f49212d0790b0,
0x11faaf226a0250bd13055a3e80ac19861711c0492381540cd04a6e805300647f00240c1960aa1930b000112129f39106c0696520030f50c400f00b1a612e06407165102d85d8aa04006335c65745e0571ec14009f1a80ca6ca5740f701a4b000402e04100e3df0073b603d08703e01b01206d01106f85c85685700001701308547401005800011b1faaf22b002200f00b3c204804d1422f42030a323f5ae02244622c49810906a02b1292b91540382bb0c70614e945d0310a965d71b2620ce30a09005008e1311a333f39f1f812c2f303502c10314a11d0786480250a603f4a20f416f01205e12d07985c34f3df00731c19655a0b50ef05102f0340063ba00201a0043b905450d30e04485629e02402801601500500813603e00011b1faaf218b05808c08b15111e004000af24e44d74342ac23c2743fc3c451d50e07802204910e07e02f0340063ba00201a0043b90614e945d02250d6967fc65d0801730543404c215750e03e00011b1fa18b1c503d4df2ac0e52b002529f00b0e30c952012108b00321102301e5510b30471aa0f60d50206512612450f70c708c44639f43619520a07718a6b322c0f416f12d07949824d55635337861e1980a91782ae3fc08159f10906a02b0b92d62910672b650e11d07824a0a70ee1c907f13f0614e945d03164802500a15c4b00ce30a05e09005001285c34f08e0a603f3df00731c06e02f0340063ba00201a0043b930e04485629e02402801601500500813603e00011b1faaf218b26e05429f00b0e30c90a323f44412105422c0f416f12d07949821124d28012261e1985b32ab1600a14c21574170c106a02b03502c4e945d03102f03405804804d2b602709111d07824a0a70ee1c702301e4365510b30471aa0f60d502065126119520a0776b302500a15c4b00ce30a05e09005001285c34f08e0a603f3df00731c0060023b92453ba30e04485629e0240280160150050081360f701a0040d600011b1faaf218b26e0e406e6860f81c006211d0781740804c215765745e00011b26a0094d92785150e90584442ab0b304706f27a28c0a14c2157417,
0x15453c503e00f0c32c21000b044c0d80002061fa49f4db4d751250e2041fc20007338d02912302901838354a25b63117b4b000f00b525241000b2a1fa4a42041fc2000784dc07351503c1bf0ba64f0ad1253566860f841702210502d00026a0094a00e426e1202742af26c51027802508107c37506811d1810401ff00026a4a026e11d2742af26c5102780e30220a203c5080730463420931ac06c6e824607665745e3400ee0536a713212805f0370c200822b0340cc05631a02203d08705205521a0960640ed0140c60a51f01f104502500011b02d11b10115e1f602301e0531aa0f60d502065126119520a0776b324500100336108c5601821780612f00a01be05c1098090f703d50250131a0674e945d03102f03400647f00201a40c06335c65745e0461ec14009f1a801b01206d85c19b8578e40600bb02e04100e0850ca6ca07d02d3c609801302108705211e0041d94740100050150160c200802200011baf20258e109241438f22b0cb49604302502901811b10115e1f602301e2f00a01be05c0531aa0f60d50206512450f704f40d21407800100336112703426119520a0776b306335c65745e0461ec14009f1a80ca0216ca07d00647f00201a40c01b01206d85c19b8578e40600bb02e04100e0850522ae0910cc5740510841101d94740100050150160c200800402200011baf20e402d1492aa4148e222b00158742e0033611aa0f60d502065143907e02f03408c56018261d2bc2f00a01be05c06335c65745e0461ec07d00647f00203640c12b2e714009f1a801b01206d85c19b8578e40600bb02e04100e0850ca6ca3c60980134740100050150160c200802102208705235b00400011baf238940102560c00268a0461e60736484171221a261e19806210a11d07803c13212805f03d0870390206510f165745e00501501600c02d03e00011b1fa02202f0346480bd47401005803c03d00624604e0250ee08700201a0041d10d503e02065102200011b1faaf202d48a01b01206d01106f85c8568570000170130850e077a02203d0870f701a00403e44957447401005800011b,
0x175c6324e61050816630516a41c402d000b6223423226a0093ba49b49c4ab4af1c526e2b126c4d703d1202740e334f50f20250c1fe23c27205244501e11316d1af2520ff000b623bc3ba49f2b14d711d4d250f23d0251a015203a2c701d0191447d16a102507f13f0e610502d000b622342320093ba49b49c4ab4af1c526e2b14d73f603d12034f50f20250c1fe2723fa23c0515483343f93fe61903f2713401ee28377b0311b544501e0828d100638919408f35738a6c902d4a46445730197c57770020384e4000b622342323ba49b49c49f4ab4af2aa1c526e2b14d73f603d11d34f50f2021fe2723fa23c0b002574301813316c2c20c307f13f0520eb0720051411377d83ce1557fc24a02500a1db33f0f02792c817c08e23b0174e92c90f506500136e00b85d85c86216150f08201a09b3b33c40031b40aa4e40ba64f04b1ed35706335c0e61ec14d00903e1b510518f02d24e30e8565d103502c3a731f15c4b000418509c3df007008051000af21fa23418b0e426e2b00233e06dc0022525d40ad12535602301e22116e16d04f7c527500b3c44b042635439057c18b4ce36c5ac4990ba64f2050823f8000b2a1fa2342323ba49c4af1c511d2af2004d20732790b00e95452020520066423ef57326c644019000b6223423249c4af0b023e54523655623c04f04f1db33f0f02792c80ce30a09005008e0e444e34f01205e07285c0174e92c906335c0e61ec14d06a02b1b510502d03e30e0448565d103502c02402801601500500813618f15c000af21fa23418b0e426e2b003d0514175a85bd0001c50e412026d03e0060a72a626c18708c4ee66503e00204804d7d82b611d18104002907f13f0f416f12d07900136e00b85d1b90181fa20f0b409514d0091d70e444e0720173ce1552792c87fc24a02531d2fa1ee14f03b01b01285c8631611ec02700a4b008201a09b4ed17b46c00304b1b530e0448565d134f05e0ba64f03305b2c70aa4e41ed35710502d03502c024028016015005008136000af21fa23418b0e426e12003d2742af26c04f00663b7327b860a0000ae4d44d90b0548,
0x164f03a2c70384e408f35710502d023000af21fa23418b0e426e26c03d1202040782740e802508125525303008207f13f22b2d61d81270ff0253bd04264f03a2c70384e408f3571051c402d000b621fa23423226a0093f23ba49c4a04a34ab1c626e2b126c4d74db4d44d91202740e80e334e4e350c27205c01d0191a015203a2c71440242660081367d16941e40d104264f058000b6223423226a3f23ba49c4a026e2b126c11d2740e80e30ac50c27223c02501d0193c81470c85af04264f0384e41ab2d60810250277c500600224b000b6223423226a3f23ba4a026e2b126c11d2740e80e30ac27223c0b005800100333321d000b2a1fa49c4d407869450d0520da0201974c20a12ab08f3570af01907730633f0d253905d09d5af00204264f0384e41ab0a951374b6d42de1253562ae1c47257380c71680b905233302a00120503000d69507f13f46c0034e92c910502d000b2a1fa23423226a0093f23ba49b49c4a04a44ab4ac1c526e2b126c4d74d44d94e41200782740e80e34d30ac1fd05434d44501e11316d0ff0311b510502d0062462a6187002000b623bc3ba49f2b14d74d44d91200ac50f23d03001d0191a015203a2c71447d11e40d104264f10502d03007f13f000b6223423226a0093f23ba4a026e2b126c4d71202740e80e30ac50f50c27223c05201d0193c80c84d40820311b55af04264f0384e41ab2d60810250277c50060021c410502d000b6223423226a3f23ba49f4a026e2b126c4d71202740e80e30ac50f27223c0b00303c80c801d0193bf5af00204264f0384e401f6de15f07c000b622342323f24a02b13f411d0e323c23e0ab2710250af01907730633f0d253909005004804d05d09d1ab0a959b1786a47257380c71680b94e92c90da0201974c20a12ab0b30470520b409514113741314f03b0753330720050e401702a05903008f3577770020384e40250eb07f13f10502d1f928313946c00386319180134f08200d09b0270ec1611ec3b231f77a4b00040ab0a400830e0863e910d009270000af21fa23418b26e2b126c03d1202740e80e334f0511184e0,
0x10590023bd1fa20f01b01234f05e0b409504264f03a2c70384e408f35710502d48400f00b20385d85c8631611ec02700a4b000408200d02309b15c47c2a003c30e0448565d103502c024028016015005008136000af21fa23418b0e426e26c03d12020402a01d1591447d10002402342320092b112007923623c0b10250f802a02402801601500500813602505c0272ae00a15c4b00041c402302d000af21fa23418b0e426e26c03d12020407803c14467f03a2c70311b558f0195911c45af00204264f0384e401f18111d1692f43154376d42a92fa1ee14f03b12535608f35725403c85d0010031b90184b061a4e04231fa20f6324e63e23521c10f416f12d07955a3f70a90540515e32c13680201974c20a132a21b20e01b8631611ec08200d0d317b05200409b77a7390eb0b30470b409504804d74176276316810941715518807730633f1db2792c80ce30a09005008e0e444e34f01205e07285c01730e0448565d103502c0240280160150050081360094e92c910502d000af21fa23418b0e42b126c3f43f603d12020407827505c1a015203a2c70dc7697d76060c00311b508f3575af00204264f0384e41ab10502d000b622342320093ba4a44ab2b14d74e44f112050c7210e355554d4010544c21d31ca1970200c00311b508f3570af01905d09d0012055af00200d04264f0384e41ab0a90c746c003000b2a2342320093f23ba4a44ab1c52b13f44d73f64d94e411d0783f83fa0e33fc88e5551fd0520e444e34f01205e85c01730e0448565d103502c0510720240280160150050081360041171552792c81056860fa1c402302d025000af21fa23418b0e426e26c03d12020407827227402a02a44d0520001fa49c4d4b2a07850d0511a01520dc2c13682594616914e25e25634100830201974c20a12ab21b20e0d35af00201f18111d06837505c0f416f12d0790523ed00b0540040ec59b0eb0b30470090e444e07201704804d0ce30a09005008e30e0442fa1ee14f03b85d3bd09b15c1fa20f01b01285c8565d103502c05141734f05e00d0b4095024028016015005008136042,
0x14e410502d000af21fa23418b2b14d74d44d81fc20012054903c4a40ff02f1940063500c87a30197c5000b622342323ba4a04ab4d74d85465525492360b001e01d0191a00510720051871443c51527c706b00301e0822931cf0eb30e8565d106500b03502c31f4b02f767444800811e00409b15c000af21fa23418b4d44d81fc2005445465492360780303750680d024b11d18101f1ab41700026a3f24a00e426e2b126c11d2740e854802a0060a72a604804d0f265726c1870e444e34f01205e85c01730e0448565d103502c04f09b15c0721411377c50eb02402801601500500813614529b00200d4a66c21894e3052023000af21fa23418b0e426e26c03d0201871527201440303bd03a2c70384e408f35707730633f1db0ce30a09005008e4e92c90201974c20a132a35e07f13f1bf2a915518803c4491c45634100f416f12d0790e444e0720172c136821b20e0b30470d330e0441fa20f0b40952792c82740eb7a448f2fa1ee14f03b01b01285c85680108200d09b02700a15c4b01611ec0e724036a0095d103502c34f05e02402801601500500813611e00402a04264f10502d023000af21fa23418b0e426e26c03d120052399325083006350000b622342323ba4a44ab5524dc0ac55554d0b00306860f81c402d184030000b621fa23423226a0093f23ba4a04a34a44ab4b81c60e426e2b126c4d74db4d44f112007934e4dc4e323e27403c0835af00201f18111d0683753bd04264f03a2c70384e408f3570dc0201974c20a12ab25946110502d6914e25e203c417000b621fa23423226a0093f23ba4a04a34a44ab4b81c60e426e2b126c4d74db4d44f112034e4dc4e323e2740e803008125522b2d61d81270ff0303bd04264f03a2c70384e408f3571051c402d000b621fa23423226a0093f23ba4a04a34ab1c626e2b126c4d74db4d412034e4e323e2740e80e327203c3941440192c50311b5058000b6223423226a0093f23ba4a026e2b126c11d0ac23e2740e80e327223c0303b86cb14113764438a4554a47c54cc5c10060250190300eb07f13f0090e444e07201704804d23f,
0x100304b30e0448565d103502c34f05e0ba64f06335c0e60240280160150050081361ec14d00907a0674e92c90231b510518f15c02d4b0004000af21fa23418b26e2b002501d0192741870e415214441c0d102a2f613132c3800ce3bd1fa0e208a2792c84bf45a6324e65af00203633a39a12535611c13055a3f71791031e911d18104031d2fa0ba64f05b2c70aa4e41ed357000b2a2342320093ba49c4a04ab4ac7e47f465c66c0e558d11d2772af4017e37f303d01e24314a2375e14280fc17d21526425869d0b618f15c02501e02030e0448565d103502c024028016015005008136000af21fa23418b0e402303c00923b1ae1b024e3df00704700409b0eb44e07230a09005001708e20f0b409501b01234f05e3be07730633f0d285d85c1de01f6de14a4170ad2dd12535610502d02315c1291a301e03e30e0448565d103502c024028016015005008136000af21fa23418b0e41200250510251a001d0191870e41521447d102a0ce3bd1fa00d04264f03a2c70384e408f35710502d000b2a1fa2342320093ba49c4ab4ac7e47f465c66c7f32b112023654955503d04701d0197c549b6df39914713b0c8006002000b622342323ba4ac5495554e40ac0b002a2914e92c910518f02d4170d233f0f000042a0e47067142b00234175a88bc0001c50e426d0200065755d07a07186255b701b0122b410d34134f6b230e0700890095f27023002523a704f09b0720051411377c50eb31f15c4b000418509c3df0070200081451894e329b00200d4a66c255817d0b602302a000af21fa23418b0e426e26c01e41706825711d18101f0ad2df3a701e03c02323b0171ae5f703502c31f15c4b000400801b01234f18524e30e09c85d2b410d3410700890093df00702012535610502d000af21fa23418b0e426e26c12002a0510720051841171552792c86860f802a44900a1c403502c31f77a4b02f70966744c500810502d000b2a1fa18b0e426e2b126c4d412054827401e18715202501903003a2c701e09b0eb03502c0b409531f77a4b00042f76744480080311b508f3575af00200d04264f038,
0x106d85c85685700001701308549604301106f0bd47401000b2c710502d000af21fa2342b01200e400100909b18f15c1053f755a0b50ef00102302d000af21fa23418b00b06707a00f4e92c910500909b15c02502d023000af21fa23418b26e00100630132421c03f3df0073002523a700144e2f934f01205e85c0e30c901730e0448565d103502c2b26aa04f0721411377c50eb0240280160150050081361451894e329b00200d4a66c210c694000af223418b2322b112100900630132426726c1870e40000ae7e47ef65c0b054554e23d03d0011031791e90f506500136e00b3c41b43a711d18101f03c23b0171ae1b001205e34f3df00701e2d64490ad22d0662792c827f5383770b555a3f785d85c45408200d09b0271611ec17b46c00313e08100a15c4b00041180e86324e61090090674e92c92de14f03b1671253561c430e0448565d103502c02402801601500500813602510502d023000af21fa23418b26e26c12000f01d0191871521447d11e40d10060023bd03a2c70384e408f35700f2740360eb04264f10502d02907f13f0f416f12d07900900136e00b85d1d70e444e0720171b90184b01fa20f0b409501b01285c34f05e17b00446c2fd30e0448565d103502c02402801601500500813609b77a000af21fa23418b2b126c12040150e50c50a51a51234e03d01e38b4555620dd01903608f35708c77e17823503114d1b51090090674e92c91d812d07901e00400a30e02310585d85c8565d10b409503502c31f77a2d32f76744c50081c402d000af21fa23418b2b126c12040151a51223e34e4db4d44e320407338c0ab00f58e21924b07f13f00f00b51d205000b2a1fa26a0094a04ab1c50e52b126c11d40151a51223e2004db4d44e32040730ab23701e03023b1ae1b03df0070e208a2792c807e5af00233a39a11c13055a3f71791031e911d1810400f50650011b40aa4e41ed35736e00b85d3c43a701e0eb44e07230a09005001708e33f0f02d608100a1180e86324e61092de7fc24a0ad1671253561ee14f03b20f0b409501b01285c45408201a09b21306116117b46c,
0x18565ca00200d00003405f00100302d000af21fa00b0063ba3b90000ae2350ac1c500a5ef02d09a02f0006cf6e92b10ad00006605a2790bd0094b01cb2c810500f47401000002d03d0870f701a004001000af21fa2b000307e06100b03502c0b40956e42be01c1be48713904804d77322c0f416f12d0794981db33f0f00ce30a09005008e72d14f03b3e00ba64f1f416204910e02f0347fc24a00300a2792c84e92c959f04b4d24b704a50d7c50f71d74b00e444e34f01205e07285c01705b2c706335c0e61ec14d06a02b3df00731c1b510518f15c02d0870063ba00201a0043b950e30e04485629e024028016015005008136001000af21fa2b018b0001a30d2417000000af258d26aaba11d3f249b4a04ab4ac23a26c3f41ca03d4d94e44342ac23c2742af2043c23c40e80e400b3a10f825615f29115500026a00957c57e26c4d450e5440e900309777076054825a08c2623f31ee2fa31d0ba05b2c70aa4e45e764f5390d282d0030330227fc4171ed357024791008136000af258d26aaba11d3f249b4a04ab4ac23a26c3f41ca03d4d94e44342ac23c2742af2043c23c40e426e0e80003df00748a5d21450f265714c77a01b01206d01106f85c85685700001701308544904e10501900d4b00044740101c401802d00b000af21fa23400106605a2792c80bd00977a6a003701106f00100203a2c7000b621fa38218a1c32b111d01908908680901402648549604310206d01106f85a8570000170130001fa38218a1c342a2323ba26a0090063ae07b03d4070000ae1c35442330010b50ef00955a3f710502d00100f47401000b000af21fa2342b001850a18f0001c32b012100f0e207b03d0063ae00201a40748a0042d60811180e86324e607a0671490983df00714c1cb01b01206d85c85685700001701308547401005a06604301106f00b7fc2f108a2792c80ad1671253562130614e92c910502d001000af21fa2342b026e1200094175a91140d71f316204c6e80530ea3ae01a3c40942e61380ba64f4b048a07449700300404b1b506335c0571ec2af0983df00714c1cb2c801b012,
0x163700301100f00c00500400100600700000900a00b0000005080100060000e900105600d01000200800c00700000100026a00600647300e07b03d0123af01000023300203a0020050005450122c700b00073d0020020040001fa01010500402d00011c00b04e6bd0070110000050001210040ad1e612535663700301100f00c00503900400700000900a10502d0001fa12000200200b0000af00e77a00500042b00d00d005000b6300b58618f0f106300e1ec19c00b0110040002b000570701000031300300500300018b0117090110007ad01001501000062500319000300049e00f0bc00f00034d0010ab00100034b0000130000001c30070460070002ab00e00e00700031a01101600700019201006c0070000060032840030007e700f4a90030007e500102600100065d00021a0000004d600c0730040002ad00b1d50040003fd00a09300400023d00905500400038d00800c004000aba0070450040003540030140040001cc00109600400003e00000647f40c10206d85a8570600bb00e00a00200d00003405f0014740100050150160c200800b003007000af200403255430522e1432375e100b0825b657200200d14555817d0b60f265710500402d001000af20e50071a578d06c0ef0b555a3f71c400102d49400707a0674e92c980988b3144740102f108a85c19b02e04100e05a0662791cb2c80050150160c200800b000af20e511d0044175a98bd10206d85a8571ef0204740100050150160c20080be77a00d00102100b000af22340e400306335c0461ec2af09801302105b49488d0075013145022c710500f4740100050150160c200800b02d000af22b000110504e00977a03d0870f70194b00045b430e00a]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_2 : ¬ FormulaSat F_2 :=
  checkW2_sound F_2 c_K_2 12 c_Sw_2 (by decide +kernel)

theorem sub_eq_2 (i : Fin 4) :
    (fun x : Fin 3 → Bool => LinkN.rowFun 4 f_2 (tableIndex (insertBit i false x))) = f_maj3 := by
  funext x
  revert i x
  decide +kernel

theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨4, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_3 (insertBit ⟨3, by omega⟩ false x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨5, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_3_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨5, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t :=
  size_of_unsat_th4 f_2 false
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (fun i => ⟨fun _ => false, fun _ => true, by revert i; decide⟩)
    (fun i => by rw [sub_eq_2 i]; exact lower_maj3)
    unsat_2
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨4, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 7 ≤ t := lower_2
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_3 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_4_eq]; exact lower_4)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨5, by omega⟩
    ⟨(fun k : Fin 5 => (18 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)

end PEqualNP.Outside.V_meta_78476__k10.Helpers

theorem PEqualNP.Outside.V_meta_78476__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403806380883688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403806380883688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_78476__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_78476__k10.Helpers.lower_0⟩
