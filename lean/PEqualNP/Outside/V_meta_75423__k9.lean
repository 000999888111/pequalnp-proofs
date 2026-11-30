import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75423__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (272015294463 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (1005567 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (895 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (23 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (863 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 3 → Bool) : Bool := (31 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 2 → Bool) : Bool := (7 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 2 → Bool) : Bool := (3 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 3 → Bool) : Bool := (19 : ℕ).testBit (tableIndex x)
def f_9 (x : Fin 2 → Bool) : Bool := (5 : ℕ).testBit (tableIndex x)
def f_10 (x : Fin 2 → Bool) : Bool := (1 : ℕ).testBit (tableIndex x)
def f_11 (x : Fin 5 → Bool) : Bool := (219135 : ℕ).testBit (tableIndex x)
def f_12 (x : Fin 4 → Bool) : Bool := (287 : ℕ).testBit (tableIndex x)
def f_13 (x : Fin 3 → Bool) : Bool := (23 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.not, [13]⟩], 14⟩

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
0x1000005200051d46720e7001c77194551000001c5710e670c00001c2704b550c8500000001c014c0000000210005080000052000e5000006fc0014400000006f868000676f4006f1bb001ba5054000046000000000000000000000002c00000000000000000000000001140000000001b900000000144fdb8001b7000004f93d000000d8000000000000001b6000000ec000000000000000000008308db5000002d13c2088100000140000000000000001b44ec0000000000000013a39000000006cc00000e34e400001b26c400000e24e000001b000000000806bc00000006b800000b34dc000000000000000356b4001984f1fc7e001ac6ac7d1f136001350000000000000e16a8006a400000004d1a800000001334c9a7001a6001314c000000000012f380000012e0012d4b0b22c4650007b694004acdf4a929000de2c0dd6912800000000af68c0000000688006852749925680ae2b59f000002b0340019e000000000000000370276744e6702b00000000001e82166cab36cda00000000640019a1e5996600000000001973640f2a8a918c1a04c1200062001961019565061098600007800124134d848c000002a00077000000fc000e9934892100000001924811f47991000000011d6411c63cd70000046d1a359192a18e0018d000d529c5f460d400000630d345ca662d1600115000764500017800000000007544c000004c00000001126285d294d2000a4001114410f00000001896207400187618a31ccd100185610d04390d0000033c3e430a200183001821c981000ce6017f42ca1000001717e5f50a0017c2805b0017b3345a0000027ccc5e87100179000705e109000000cc000000000029001772786f32c22018110040302c080080404032,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d8000000000000000000000000000000000009c00000000000000000221880000021f000000c4c95d5085d107000004189b8786d12c00875055cd72870000021b000c8000005c4c78697000000000000000000000014305be19862170021600215850000021384800846100020f000000000000000000190bc4410c594120e8360c5b96d82d6c82a0900000000000001e0741c060c640d025ad6a8200000000001013150026899161693fcfe311680b8c30009825c0005e073f40781a05810000020380a0180000001ff0280c10896000fc06c0d095677f83d7f5fc7ec007e800000005980000000000007e4007e00000000001f70000000000001f60000000000000007d4000000000000001f40000000000001f37c800000007c5f07bdee000c2000003044a3ec0000000255ed000c0080bf0000000049000002503915c0000056000003e8000000024cf9000090000012016090000000e000003e000000001046c07c000009200000000912408f000002f800000000b415000007b0000006b000f759400590007adea238007a5e8000bd001e758c8d000f63d4bc00000588f4585e6580f357c8c001e53c8bb0015e5746a00000000f1570f07915b1a400000005695956157558002e80022c8a554000002815400000000003811c0000000551e3001e2001e1000ef54cee54800544ed781df3b0eb779dd771db76800765507605475c0075889755d43a8b90000074d4f53800749d1221d0001cf5354c001ce734000dc0021c00000000003c730002e00052ce921800001cb2dc000014a00149728b6724e8,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003289d1b800000000000000000000000000000000000000000000000002238880000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x11ac349691d6256218079d6076014048c50a60f481101001329002235988a06997d01e3b439088216000142284580906897c01e54c398881420001422845c090679090145f4be1090003586a2cd3f0074298ce00a0240e01b02e00265206450354c48021fc6242e0a41a2001000f85de648009ec070364fa0143247bc0006e22e7dc009ec02a048f90142427bc0006e22a7b8009ec02a044f90142407bc0006e2267ac001ed20a2690e86c0940008e1c43786f8e11c00de79c018fc1121d8471ef1ec2ac6096500888cb4000732131d311d3720d884a0701402c0b9012d2002652222f26ac029ab0f81ec9a80030083dc21ad0065c8d68fc2c0178318553e6570528d80107c8022232d00008e8f519400cb88ca1f856c2e86101a7c47a0a70f2120fa0044465a00011d1e66d4018301f85602587703c7c0f38d61b6250fa8044465a00011d1e26c8b780612e414171f604259cd68ca35e0c0022232d0000e211d3446c4010fe0b082d052094107d80004c3366bc018301f83ccd88630aa7ccae9af1b0020f90044465a00011d33e6b4018301f83c0d686101a7c47a9b20f2120fa0044465a00011d33a328651ee05e5b90c21742c88d0c9f6000718b42013ec000d29674007d8000fb1fc7fcfb0000963f00c8083e4000f68fe1860b43604a0027b0601eb2ca0b09d8ca3dc5a07e96700c3f0da9b93de002769f604a034f88003da3f90a21242088c251b90027b02393d3e40b0409ef0013b4df9b503c0a4001ed1fc84d08a0f41c88cf80013d811c9e1f20806d4f88009da6f4dc9671947b8b40fd3725009f8061f800276bc83d67ecf58004ea594b29eb0009ccfa9f83d6001389f43ec7ac0026e3e67d4f58004da7c8fa1eb0009a8f89f33d6001341f03e27ac002663de815118003927b90222300047cf6a03446000369ec3f888c0040a3d67e45b83c00c7b4f91653d8808fd1eb3fc7dca88fb1f8818f81ef3dc00287a23,
0x103605c031cf0ce2745a0ae0204a84c9ca16a058941c900035457a0d00628411027324060fb0031f83c4709cf026694161ef0027e8508ce03a0140481c03605c3117a3120180b1ec2d00006aa0040c130351710043f8839042e45c50d800056670cf1a0334134cb0390287bc009ec0007b4022232d0038fb8083e4048088004008a4353162f40e40a1ef0027b0238003da658bd1893ee020f90120226940988b22c40c010fe1922703682e3ec7ec0e8050120700d81700c058b40001aa801031a239e074fd0a119c188009ec02a08cf90050120700d81700c058000d540cf058b9a5002320f6047046038f90000568a5e091b2f4418189410a20a00380c2f43305a81d00a0240e01b02e0180b0001aa835012b62fe1a03a17f39e48c1d0913e05a0818021fc3244e06d05c7d8fd81d00a0240e01b02e30c000d534446c35b122160087f20d2da270368433ec084b39a535e42c004ca1aa0acd11a03f61b4030160043f82120c2d85acfb0001aa6882619d34a084b386509c1f83e800400689cc9860043f8820c91381b50e0000573286a9a23401348595230c3547a0e31ea1e4241f40063f0aa1110b60d81a1a5156304b290b0043f80c0303ec328da9b20ec238f79b105e88c001ed190064041f204a034f882903c7c0000ce056460379fa14647cb20031f8224010fe0307d8651b5364150279b93620bd1180005647529a44098355cc9a50144408785409e6e41a0363f002c611b105e88c000ce056474260d42166e41a03009e150871b105e88c001ed190064041f204a034f882903c7c08590910e280d28c700035014228446090158cf3f2004f601f04c7d44784c0007b4022232d07dcf71eb3e000117a242301b8858012e87b00f84d16c164fa88f24420c140570200690fa1e00e030ba89b2160b4f80001a833cbc91934a0040f0d71be4b4f81ec02a2a0989a53e40501c92c0c87bc001792325fc8580a216284000d4,
0x115c0400d10621019c371c42f015c0b03116c5fc2c9410a20a0000d54042b4838da0907d0fd0d0280774c19033806887698528a2bc0e8050120700d81700c058000d556200d002082b2418109670300b8218423ec4fc6991714c41c1102c35e4181d0903e00d4201f1088248f982b0ac080001ed00888c1c8143de7dcf71eb3e8004f61680000ad002084568291686a0dc500461180043f8018fc04e6480020048a938260f01e43d87c13f30c4e4b108a324630018fc1e40010022b45a91526a4e098bd8838021fc41c6a85e17629c5e04b0d000015a0a48e92526a4e09a418001ed008021119680400e0fa0a805407cfa812022054f900040e8b43590320c4000801a1883fc0e8050120700d81700c058000d51622846f1481420c4121030200684c90603a0140481c03605c0309802c0006aab715e4ec010fe1a81785d86d14e2f0158933e8358b184517e7d4009ec192011119eb3dc7dc4e0b31042e4c91072d04fc7409f3825dc280ad13a2e0c10ea30851093810034264420520642600e8050120700d81700c058000d515e014818003da0fc359f1072050f78004008988e112228458348c93f431c0e8050120700d81700c0584d0001aa7083789c0007b4020084461e07c8442d07cc5402a03e7d40901102a7c8002074549303586d0043f8818c91381b4171f63f64ec2a0a306c16c0e8050120700d8171f6770000d541e81d002264541309f8003da0fc7b8353c66b8f883917a7bc009ec1247ccfb9ee3d679cda02204e6489f9403746f07b1b808857c9c0031f85c8dc83409e3380c1f62d000107a074008c113223454130d193b0007b41f86b3e20e40a1ef0027b0601653ee7b8f59e7376198350801022cc9d8821125a000200460899cc91c5fa124b90021fc6448f11d320001078f85f8338001ed37213c2a0a310a1e84f80e3121340f9f51b20e0fa012022054f917132c1f8270650fa0d01b05b03a0140481c,
0x1066124b28003da010042232d0134a40de0200684c0cc0625c01201d0b60a80f9f50240440a9f20001acac0af0dc01cbb09d0dc000592ab0fc01c378e52e01645b0001645610320c0121f41e85301e0dc050172f84240702608c6b4048b703802c7d9512067081e033092594001ed0080211196805a0a80f9f50240440a9f20001ae5481d38a68cbc9fd38c0f00d01d0001acac0050b60f42980f06e0280b97c0404242080e04c118d68092941e80e00b00c0cc249650007b4020084465a0551471ba0400b1660707d01501f3ea048088153e40003595800a5700e80a02e4408790e0003596d01c01402c0b83d0a61c8768732a6002652284588b90002b036720659471b815c0380c1fe2600000595055c0b1060200680b09c248364008c93d84ec000d502e3387405a0307d835066180594019960fc1383287d0680d82d85015a1b87e15626c42c1d09109821c6681d00a0240e01b02e018001ed00888c26949062318940de0483909310700e0300b0a114607cfa9f73dc7acf80011927b09d968000354ad89c0007b4022232d0130438cd03a0140481c03605c0308f3e00e42809c0dc0c4631240483906c90700e0300b0a1146050f79f73dc7ac648001aa1a49d81033e2b45619e000355aa89c1ae41c0380c02c284518003da5b90aa23138064041f204a034f882903c7c0000d50de324648044465a0f59ee3ee004f60004008983506e24a3387405a0307d835066180594019960fc1383287d0680d82d8501581b87e15626c42c1d09109821c6681d00a0240e01b02e018001ed0080211184d2924a4188c61b82bc120e424a41c0380c02c2845182a03e7d40901102a7c8f8168000354ac86b20c20c141070ae040d012624a01c0601614228c000d56ae3649d8cc000354578a30007b4dc84f0a828c4287a0b4038c48aa28c374658d90707d00901102a7c8b89960fc1383287d0680d82d81d00a0240e01b02e018e78b4,
0x104c0dc0e00b00c0cc249650007b4020084462a87389e00e0306201d18c370578bf0707d01501f3ea048088153e47c4b40000d60242d81811662c1096705c10c210583ec001252281f2134001ed008021118202342f0158932d00601096705c10c210583ec2a01c1f409a1f43685b00e0300e89c0dc2741501f3ea048088153e40003595817e00c7e08d2381145f9552240087f0a105624c538a302611c110bd07c7bc3d0351ee0fce81803e21107c87829e4300518830e7809a1f3074244261cd1be20c140050121f03d8463560ecfc0170360801c1f401c0981b81c016018198492ca000f680401088c2687d0da16c0380c03a2703709d05407cfa812022054f91f02d0000359581f02a0018fc174628138a40009292284c1e629c018fc174454138d10009292284c1e228c018fc1184601385c0009392284c1ea284010fe2e61785d85d0d212c3400001291d24a4d1f01343d01b0400381303708c6b4048850f41680e00b00c0cc249650007b4020084465a0551461ba0400d05719601c0609c0dc0c41201d0b60e0fa02a03e7d40901102a7c80006b2b00204e8ae1680c41201003415ce19080012a0ac00415a81c368021fc4688197314a22c098473e429c5e02b1267d06b16308a2fcfa9680da394378e60e04000801a1fe0740006b2b02c44e0212ce060170430847d8509af0001ad03a080981b4010fe14c3c82e0270063f04ea22442270110bd07c7bc369d8266758ea13200a0243e07b08c6ac1d9f802e06c8180e04c0dc0e00b00c074198492ca000f680401088cb40a805407cfa812022054f90000d681d0404c1f0284010fe1a42e8098473e446c4684517e7d4b40000d681c7c0f01e41244e8021fc060fb0a60b8228d61171a6584018fc2be4e0002084449151524d09868c4e03d0a603c0500b02e5f0849e20013291622845c0981201b01e06c070200707d01306713a1041b84635a0244287a13e07005806,
0x11b6250fa8031f80743b8610c6154f99b105e88c001ed0701180c82501a7c41481e3e0004f604d04604c089922d007c0305002a0680b07e0187c800180950014580f80981b80292e18a4080500b18405c5014b25a530591570e8144140070181b8001809500145824848c68c7b84705409c680492605383f8ef0ea1481900518a4088080a0163080b8490006025400549068c7b84705409c680af0dc0400d100188000044a82ac2c42d87f29c4c04d8171de1d4290320012a002a483463dc2382719e2bc2480a02e0f4748721d61cc770001ac8b514a2f04a11c038702866602a9f3064148ca00d3e20a0288d703c7c0000051641bc8c8461ea38cd882f4461e4018fc03a1dc30863000014590f8098c498a3186368b08e83901405c1e8e91521c87599a0907d0398ee338250fa80f1901041500b246078f819501a7c4cc8553e6002653170de46c1c00a02e33cec87129a280a58001ac8911322a04e0a803870286350190520ea0a0288740043f82f1600ba56c25958000014590f848c9212604903a3847898611400c7e0270440b0f780120a6dc5493e0247b0269680008018baee098928089b60c4268001ed0d84f42513c27c5a0009ec09a050088191b07bc0020062e9288d0120007b41c9212400010011623846988811072050f78013d8134001ed00888cb401d3ee020f90120220026520062c07c05071170494fc80f082220eb17d01c0ecfc00b02e0f80a1ef002020f91ec09a0026520062c46c0e81015a2b00015c2acd540a81b0400e0fa00e04c0dc231ad0120700580603a0cc001ed0080211196833a11c2496505407cfa812022054f90000d61344285a00e0306209903a0c42d8b72946905f8000d6838238031f82308c95a2260087f0a105624c538a30442f41f1ef0f40e84884c398428f80441f21e0a790d014288681df1c07cc2681308e0d47b83f3a24bc4203200a0243e07b08c6ac1d9f802e06c1000e,
0x107e000f68044460b4301ee0be0d42000101a054f89ec09a5a04b01c12e0900d80099401c260f2062084b396d2d87d8d7800340130d10f503809c2e0021fc060fb096146088161ef0063f0788e102608c07049062000f68044460b4301ee0be7c80080d02a090f89ec09a5a0004ca00e130d181b08a7a4d98212ce138451b02c234c220923e66bc5f0260360802b02b118634fa0370380cc7d0660d43385b8031f809c688021fc0584b83f06a1004b0460440b0b283b3f002c0b83e0287bc001ed00888c168603dc17cfa80101a054121f13d8134b400099401c260f24501241b81c0663e83306a23c5940d8200ac0ac509f404c2f82288d23600c7e0270b8088161683ea0ecfc00b02e0f80a1ef0027b0268003da328168603dc034f885f02a090004ca00e131140f508c0acb11390ac0800d80e04604c539f204c2f82288d31c7d41b81c0663e83306a23a00c7e027148088161650767e00581707c050f78003da6d4168603dc17cfa00101a054121f13d8134b400099401c261a31e60c40c069228084b3843084160fb00034089d248f902c060181f63620bd118021fc258651b5364000f683805a064041f204a0a40f1f00027b02686b3e2002654a9628054001ed0600601096705c10c210583ec0e02301903e2541280d3e20a40f1f003a1400a81a0fc0301c85b02c0c41e0000106000100608e1a48a12506a100f88013d8134b401804259c17043084160fb0004003e43701d00e0c8290750501443a0021fc294458130467c82e86906a10025868074240f800101a0740f8061002085c9920a00540d0160fc030f89ec09a5a0370003012a0028b01f00e4001ed0600e02301904a128009ec09a1acf88009940145931709a6f18a01d00a4b8a60b22ae1d02882800e0c8291a73b4388f28d428849c081a137e1d47787f29a1c4b51690920087f0ca36a6c80785403813c7b0ab182594208470160e4241f426e5749d1e8,
0x11e618c2a9f33560d04487611c7bc018fc2b8458010fe1946d4d90113246c417a230007b41c0620660641280d3e20a40f1f002407c0e0270ce1f80603c08e06c4a8000106007c0371300400d0ae16801c0606d0620e41e06f28411c0d895000020c00f840e0cc628053526a0ef1ab0141c8758e33cc1cc7713a3d463c5a85900e0304c9662544a46d8943ea03c1b1f802e0d04487611c7bc2082a0162c8ac8770fe3c0308e21e618c2a9f30063f07a0d50043f8651b53641e4d882f446000f68381b4514578483e80641280d3e20a40f1f002407c0e02737a2b02381b12a000041801f02c0ac831026044c901d0467c8009ec09a5a00020062e13037012024174348350807c4009ec09a5a00e8670fc0301e01b02a002650036ec1340e0070180f00d86f2841884f1c71b4120fa05916a66c4a1f50007b418038032020f902501a7c41481e3e00026500309a1bc0a8780482a47c1f30020e0f604d0620087f01503e200408b303803c208860767e0058170662085c9922d0002652006ec134790f8024000f682f4465bc1a0363f002c0b8652081886915e0321b04084a1002085c9920027b026823026048b401f3e40026520009a3e07b82b2340c4001ed060268598190d8204250800027b0268230260481896803e7c8004ca400135dda220660041c1ec09a0501f1ef0013298ba222360c40292b1622c032000300801bb8273ac05c678ea3ae0006b2294560ac120010700480f95e22a7b0268900741a0259683e00026520009a3c40e0003da3281c09a0321b0250013d813411813116294b41f20013298b84d3786f8e10f502a0087f01612e0fc001ed00888c168603dc17c4b05e176110491f30ba1a41a8400961a01d0903e0004068150487c4f604d2d0070004ca00e06c018fc1141381096703625cb59f635e09c520310440b0f780101a054121f13d8134b400099401c2601c14604c1180e0927c81102c3de0087f016,
0x101a7580b8111100380f01f00800057827020014058b11601904301503a03c0902113605c080060320005797e03802808817144548388b801a001168ce0560480785307a3b05100a02226cd501c02439c4f01a2f80180701e03e0100b81003200057a2c0420280881743431c078062a03800280b0f81ec9a81900082d160d07080483d01a0180480c01f0001340b01605c7d8068120003e40f8031f82308c95a226210190021fc28415856040540700e713c014058b11601904301503a03c12011152050030190087d0538a302608cf90082d00003d01a0180600900015ec5c7c01e0760540e80004a064220192d0001260180f0060020004540501a8142d00012401207e0480200044c0341d00d2d00012300c09803002000448004110012d00012200007c00002000444074491f3010001e10191f07cc04000630060201f1010001df0140d67c404000628048481f0010001de00d11e7c004000624030161ef010001dd0010287bc04000620000008003d8134000680100e0090083e40100006f00000c7e15422206c3b08e3de5908f81c0043f80c0303ec6c417a231946d4d90ab182594001ed2e80680c8083e4094069f1052078f800c000468021cb0080680020f03801c0497b13e168002b800801c048701cc65c7c1f3064210c986b3e20a04192211e7c0009ec09a000f68044465a0fb9ee3d60680011a0dc030df00c0340010001b0fc024002ab018030080001660241e0090012a4080100160000401a3f00440b80059a0540d81200001c04809024000c080b016048000d702210409000052018001ed00888cb40c305a018fb9ee3d6044004cb024000f69b11fa3086182d00c064041f204a034f882903c7c0004cb0de0440e8670fc0301e01508e06c4a81804259c17043084160fb037000020c0010020069100310ae01cba89b0140f47496a00a4c4d31d326e790078363f005c2082a0162c8ac8770fe3c0308e2,
0x80302c3f000002000000790010300002380217400803000092000530050000017b8011a4004000005e8008010fe03e010050090003d8000a100e0000b0001ea010158042d0001278070ac01cfa008000f14020200160100031a00e3b00380d0008b0058a700c0000b0001e602851806000058000f1012288048005ac01c098072d0001258060140440b80b00c00069009046024f9008000f040390d00e0006880b21801c000cf00c03803004000c58049db012050068005a801cea80701a00114006266014030006fe0249900100c001be0071cc01c0d00041201472805034001030010e0004002b200e1bc008005620140380903c014000b000200c7e08d2381145f0263c24d05b0593ea554890021fc07c5082b0ac080760d0014428fa0a714604c1180e1107580b8112fc7386f8830500680300101a010f90082d00000b00c0002b4028050160480800f0005f8030b100c000be8121600180017b020190030002f203c4301503a0340037600c03c080060320001300d0140440b8cf1d4050388b801a280438010000ac080c70c84b00d81c02408407806020064000af03c604e912f1080c80d01c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_6 : List (List Nat) := LinkN.enc2 2 1 (LinkN.rowFun 2 f_6) (List.range (2 ^ 2))

def c_Kw_6 : List Nat := [
0x2006c0000359c5c000581500014002609460f7000d0018000160000000000a00000000000000000009000000000000008000e6014000100000c22]

noncomputable def c_K_6 : List Nat := unpack 5 c_Kw_6

def c_Sw_6 : List Nat := [
0x1001203010000060200290305020027010b100100990209030e140012150c0004010012040a0f1a0111080702130d00044a0c190c004b2915180c00084b2714170c004f13160c002b12151100ff0c0c10000711141b007510131b00720f121b00700e101b006e0d0d110f0e00de1b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW2_sound F_6 c_K_6 8 c_Sw_6 (by decide +kernel)
def F_7 : List (List Nat) := LinkN.enc2 2 0 (LinkN.rowFun 2 f_7) (List.range (2 ^ 2))

def c_Kw_7 : List Nat := [
0x80008d1]

noncomputable def c_K_7 : List Nat := unpack 3 c_Kw_7

def c_Sw_7 : List Nat := [
0x420300000020203304]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_7 : ¬ FormulaSat F_7 :=
  checkW2_sound F_7 c_K_7 7 c_Sw_7 (by decide +kernel)
def F_9 : List (List Nat) := LinkN.enc2 2 0 (LinkN.rowFun 2 f_9) (List.range (2 ^ 2))

def c_Kw_9 : List Nat := [
0x80008d1]

noncomputable def c_K_9 : List Nat := unpack 3 c_Kw_9

def c_Sw_9 : List Nat := [
0x420300000020203304]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_9 : ¬ FormulaSat F_9 :=
  checkW2_sound F_9 c_K_9 7 c_Sw_9 (by decide +kernel)
def F_10 : List (List Nat) := LinkN.enc2 2 1 (LinkN.rowFun 2 f_10) (List.range (2 ^ 2))

def c_Kw_10 : List Nat := [
0x801b00000d67170001600000a82809ca3078000000000000e0000d0000062c005000000000000090000000000000080000001cc02900000c22]

noncomputable def c_K_10 : List Nat := unpack 5 c_Kw_10

def c_Sw_10 : List Nat := [
0x1001202010000060400290203020027010c0a01009704090f010095020d050a14001215110004010012040b0f1a0110080702130e00044a111911004b2915181100084b27141711004f131611002b12151000ff11141b00730a0a0f000710131b00710f111b006e0e0e12100f00de1b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_10 : ¬ FormulaSat F_10 :=
  checkW2_sound F_10 c_K_10 8 c_Sw_10 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 2 → Bool => f_5 (insertBit ⟨0, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_7_eq : (fun x : Fin 2 → Bool => f_5 (insertBit ⟨0, by omega⟩ true x)) = f_7 := by
  funext x
  revert x
  decide +kernel
theorem f_9_eq : (fun x : Fin 2 → Bool => f_8 (insertBit ⟨0, by omega⟩ false x)) = f_9 := by
  funext x
  revert x
  decide +kernel
theorem f_10_eq : (fun x : Fin 2 → Bool => f_8 (insertBit ⟨0, by omega⟩ true x)) = f_10 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 3 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_8_eq : (fun x : Fin 3 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_8 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨1, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨1, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_13_eq : (fun x : Fin 3 → Bool => f_12 (insertBit ⟨0, by omega⟩ false x)) = f_13 := by
  funext x
  revert x
  decide +kernel
theorem f_12_eq : (fun x : Fin 4 → Bool => f_11 (insertBit ⟨0, by omega⟩ true x)) = f_12 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨1, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_11_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨1, by omega⟩ true x)) = f_11 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 2 f_6 t → 2 ≤ t :=
  LinkN.size_of_unsat2 2 1 f_6 (List.range (2 ^ 2)) (fun _ h => List.mem_range.1 h) unsat_6
theorem lower_7 : ∀ t : ℕ, HasCircuitSize 2 f_7 t → 1 ≤ t :=
  LinkN.size_of_unsat2 2 0 f_7 (List.range (2 ^ 2)) (fun _ h => List.mem_range.1 h) unsat_7
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 3 f_5 t → 3 ≤ t := by
  exact size_ge_add_two_of_restrict f_5 ⟨0, by omega⟩
    ⟨(fun k : Fin 2 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 2 => (3 : ℕ).testBit k.val), (fun k : Fin 2 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 2 => (2 : ℕ).testBit k.val), (fun k : Fin 2 => (0 : ℕ).testBit k.val), by decide⟩
    1
    (by rw [f_6_eq]; intro t ht; have := lower_6 t ht; omega)
    (by rw [f_7_eq]; intro t ht; have := lower_7 t ht; omega)
theorem lower_9 : ∀ t : ℕ, HasCircuitSize 2 f_9 t → 1 ≤ t :=
  LinkN.size_of_unsat2 2 0 f_9 (List.range (2 ^ 2)) (fun _ h => List.mem_range.1 h) unsat_9
theorem lower_10 : ∀ t : ℕ, HasCircuitSize 2 f_10 t → 2 ≤ t :=
  LinkN.size_of_unsat2 2 1 f_10 (List.range (2 ^ 2)) (fun _ h => List.mem_range.1 h) unsat_10
theorem lower_8 : ∀ t : ℕ, HasCircuitSize 3 f_8 t → 3 ≤ t := by
  exact size_ge_add_two_of_restrict f_8 ⟨0, by omega⟩
    ⟨(fun k : Fin 2 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 2 => (1 : ℕ).testBit k.val), (fun k : Fin 2 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 2 => (1 : ℕ).testBit k.val), (fun k : Fin 2 => (0 : ℕ).testBit k.val), by decide⟩
    1
    (by rw [f_9_eq]; intro t ht; have := lower_9 t ht; omega)
    (by rw [f_10_eq]; intro t ht; have := lower_10 t ht; omega)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 5 ≤ t := by
  exact size_ge_add_two_of_restrict f_4 ⟨0, by omega⟩
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (5 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    3
    (by rw [f_5_eq]; intro t ht; have := lower_5 t ht; omega)
    (by rw [f_8_eq]; intro t ht; have := lower_8 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨1, by omega⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_13 : ∀ t : ℕ, HasCircuitSize 3 f_13 t → 5 ≤ t := lower_3
theorem lower_12 : ∀ t : ℕ, HasCircuitSize 4 f_12 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_12 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_13_eq]; exact lower_13)
theorem lower_11 : ∀ t : ℕ, HasCircuitSize 5 f_11 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_11 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_12_eq]; exact lower_12)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨1, by omega⟩
    ⟨(fun k : Fin 5 => (18 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_11_eq]; intro t ht; have := lower_11 t ht; omega)

end PEqualNP.Outside.V_meta_75423__k9.Helpers

theorem PEqualNP.Outside.V_meta_75423__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (272015294463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (272015294463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75423__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_75423__k9.Helpers.lower_0⟩
