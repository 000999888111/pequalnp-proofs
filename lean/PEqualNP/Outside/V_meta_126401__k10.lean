import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126401__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (1143931760365535471 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (943208459 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (17473 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (65 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (26211 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 3 → Bool) : Bool := (99 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

def F_3 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x100000c1000134832aa8763000001d5c0c005a98ba180000000c0b01c00001ac63628a9002086bd507500039c0074c00626076baff208816b4d6300d544800a14000000000000000002ece66b1d26218700000bf8000000000000bf4002a0fa5a642619ab746fc90684a0dd0a0a408fc00444baa05cf440f95a00059e8073a7f000003510f53d8573400bec008f9cc81a7e539cbbe94d8f400be6f8bdef6bd400611836a800002f460a3c8167dbce3b2e63a27c9e53000bca7cbc4009eef000000bbc00002eebb639bb000bac00000008127aba8008e237000009e678ba400605a90bdca106e872400b9ee6b94002e000248394b41b6002e1e07734c0000000720008d800b90000000000000b8c620589d074e5599c70e1a83e000000008d400b88000000000000b840000277090f70b6344b233b80910d400000d20b0e41860352ce3200900f0005280038820718409d85c0881706400002755fd2b5f97d1fca7438002fedf1a87638469434e01540000000002de9d000b7400b7000001491d4d12dcf64317c23c00000000027300000000009c8000010b270682d90a714540d000710f55208e37c3f144322340051e711817b378672f84723000b6c004260270d2a9c23226d6522cb5098501d000000009bc009b800002018c546340f433d4533800002da00000000009b6d98017a1f8f31ccdd0c6d8b5e308bd082d12969d64699792688a13c460ec009b2d65e14470ad541e2e17c5b50c00002d4000008b66b9a9282654249c00000009a400b4e6800106371261cad299da54956358ad1585ff8b1fe7f4008ae2a8a6d05052433400002cfb3acd691600700000000002285013f299fc99a6568c004f9232ce276880c0485e130710080904c452240104408,
0x1d08000000000341d033fcf800ab400001724deac000006f000001eb00000001ea36c000033d00256aaf3c0000000171000006eccb86800000000000000255aab3b00000001360000066598aa4000000036800001e92ca540000065c000015a00000001592c6a856000001961110394d3509e52000b0865028602916400ce800002a785c00000000003a000ca10c981c1e855f39a9800002a5ce0000000094423cdd1e14c361be16325701ec00855951ea1484d1d1ba120006525cc8a905807a50cd8c7000ef1751c0021112d1b1091a2584a650af3180000000002a3840000000079c881b53428d016e8d921c00cd73400333ccb310000055895289002b8ff3f9331e5e63160f002a26e400795323b8ed218bc3f531838a10a2a1000c400330464eca832f1b11806b2e2b530835b8a7c00cb72c000000024fcac00360524bde478de2ca9b73ac0000000ca4000032800327830853f16f785b6c9a4e5b9b545e9ea75e093725a71df778572b29b6d0000029a21116001b3001155b5dd000002ad9302c00250ea6480064400c93230000000322000006402128299c840000320930000031f0000000000c78005b0d75564ba62970031d7729630d14a5400000004b9b20015430a4a0000000000124006c71c76c000000000000c6e94a4c00c69530004e001b00000092692a440092000c64000000000000000000000054b1876b170000000000000000000091f16a40000000000000000000000063e8f82f1500000c5000000000000063b137671291800c4400c430fc3800828e9a38c100245c370ca368ca2c005ae8a44c00a270b76209c28001901563448c24fb911d73a000c2000c1c000000000000000000cc9315a437580054400c1800a23050000000000,
0x10000000000000000000000000000000000000000000000000000000000000000098d9f00000000000000000000000000000000000000000000000000000000000000000001c10000000000000000000000382e0780b240000000002c8000000000000000dfc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000df9fa00000000000000000000000000000000000000000000000000df53d0000000000000000000000000000000000000000000000000057c0000000000000000098b7cdedf900000001f8000007dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000de95e000000000000000000000000000000000005d800000000000000000001c0000006fc00000bd41661de4f23c5754f13b6780000121b1e607d9f56f80097ca53c25e894ccde00089377dd95d001f4b1ac54e80000375573740dc5adcc00000000000000000000a4b12c3dcb71dc36fdbb6d00000db36bda80000369da00000367d9800d97640036300000000000000000000d89f3976c2b0761b0360d7f5eafebeaf6bcaef5dd72bad6f5ad64000000000000001205d2b9ae22347d9d6715b972b7889f2886200000000000002b67c5f087d397beb596eb496800000000021e876b3872b24e2b19661b096b00aaaf0f8665cd9b0f6580ad9a7b9040c07d6f75895c0a03b57d5b5500000d5353d4b5100000d400d00c14001ed060070147cd3c000400f0101f001ec01b4ed34000000000000000000034c0000000000002ae000000034b00000d28000034900000d2000d1c000000000346d14000000000344000000000000343,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e138300000000000000000000000000000000000000000000000000000000000000000001226862699000000000000000000b32cbb28000000000000000000000000000000000000000000681fb5dc00]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x127a874005ea5146dc6fab50220195a9f03de8780060e0584158d0114faad4f8008008bb8618d72824996714c478003072b7566af149c675e20408c1772da36c0002a566af0161035dc0416214c23050c040044d2261668c34783a80060e56eaf149c6771cb38081392307040002a578758130ff59a044032613525b8a61e324c0405596d0e29642b1fc010010fc93c2bc003072b356eab90120125448d3d95327a8740900359a9e9670c12288997705d01c9ed57800bd4a614b294514bc003b7432248c00006008a58da4471bab340395b642b3400006008a50d94451b6b3809003438b399195b5e0002f52985286c8daa7b3b88a00900343886c039b22289ec005ea5306d4042f02a62c89b812006ac958800bd4a28d9aaf0babc53daf00006e2242260126681b1f252668549300240abd132b017828dc22ae000930bba2860202406a5706c971498004985d1142256001c12c36057cae95cb596b0a4c0007443eac0440bc4ac861218b7376ab5093011a23659f0a3708ab800177446abc440bc4ac860eb0b7376ab5093001a23659f0a3708ab8001774428991333c586b09b8b706dedb9c2373526001272ae6a4a4c0022b524d45498002a6961a82930001cd2b04b66c9601202907a1fc6cb3e3e86f4223332e2c89a19585188999e2b0434abd5700d0129594931a67a0032ba93096cd92c36b6d0d99b238411e3659f1bd63411199971526d0cac28b67a0032ba455244d41a04b66c961b53676cad8db138467e11199971524d0cac28a67a0032ba43634ab91333c56086957b1a526a48068094ac0032bcd8644d3191000652d0da5b22000c9956aad64400192b42692c8800323682d1d91000642d01a2b22000c7d9fb436440018eb3e682c880031a67ad59c20004a2cf1aab840005e59b3547080004bb3369ae1000520644cf5a12ad678d4da233669ed19998176904b807b4a644014068094acd5da033f67c0033db84,
0x129c610562b50e20200231a33245c2f05a25e00096203254b5c14aba09a4909328e68e0040111f1e60942494419a4cc000411b0394006320a080d6f29256cb6da305d46e8d896b2f102255a2199618c84278251f23fc791db14a01cad812006b192f81e126b100708a092abc178990018c96aad75b6b782804d75480d5712968a020021fe13035cfe856678c3455800c1cab9452b75660a1a2008008c686d96d2823a80807b0018395bab30503f81633c020158fe16d0e20015702a5660a07fb0d61a0200231a0b40440314e3082b15a85e22e4bc006325aab5d6dade0a18395d29251ca3014b2f23e02c061cf30a8fcf21d0264004011070e44a0988300f0003192d55ae1414604b6200040111e0160305f8d45ae0942795e1022544d0490018c96f050c1c4055d84d5de984008022e647805b0c3c6728930bf1a82556b82509e124000415de030b71820e2003192d75b6b78282d5c1ca494728c0523fceeb0d0020088f8f319a4cc72800c64b6c2829256c13492126406c30008024445681284f43e0031905076c7ed6b8015ae5e4838b32504c4180780008116bad5518ac825aef0100110f2b34b20030710205875d5a85d01cad50e2af00a3040028a1beb19622af01c014c892300e54c9100a000a28022961ba97c090034ca990d88e21b2cf803b78642078e317068224d6200e2fe6ed56aaf07ac3197a5f000264b8a7a0ba9e9778003646e2232c4020b109785a0000a95d1d804c4054601058a4bc2f1de248000152b157476881a8a6203892f84b66ca283f88f1b2cf8deb0d0005d8ba099998a2d0124558c3659f000133330b9a8a488714cb33d58c12d9b32f3eaa30fa28b37aa28001762e826665b0b4eac2d2f99667a0004cccb2e2cbc221206662c415b3e16007c1b33d0018c8a82285a4b55263232ee3ac080c365e0200231a1ae504932ce00183a33a938daadd5e32200e56d2581b0000194980436436d90953,
0x16823707e82332ecfd36330468aa5a00441b238d9f3330004b09528f90f2264584b5a8248bab5956aad00060e05875dac0a332ccf5c22ae096cd80f83f0b60840b018000ab9452d27e6c90d0a920c42a0ea95008453c320884ac075580005a4a4d572fe5ee1d1e72650204e4efb242c2000152b08c27587fa64024995320001c0369b2b57178c2c000759965d04cb560c02343d18d3d012d9b0a3708ab8a5037194d044819767e0ec58b3e088ccc0014f0ea248ba28d130d540414124c00083104204e3daa30d156cf00060e058ab959ab705097c092c64be000702960083694535300e5d00f093588380131523d2ab496b4d01cabc6e86d1d05619eaae07c0003a8937a37a8a6ac7002008b997633c7016386a3a632c000755a78c8a820128ed48ec0e31b2cf89028b1780003accc132d44008022e65d8cf1c058e18c738cb0e09605f038096cd851b8405a0840b0b067a348131523d2110ddaad666ab8006322e42510087529c520a514c52cffda805948a9000060e2e44a91314e99921158b4f6900146090620a020020291b61683581a1b4ab438884058aa0222606666619f80051533c1697346e1c12c1f257ea4c330bd08c22c0e8884ac001452f744e1c03a2360ba8dd1b0003706ca1eb4d102444ae1f90018395d90525414491b2d0204e5969420000a95d8268d47587faf20ba8dd1b12d476bc80395b02400d6325f01424d6200e55e1f05c14b0007754b1d74c24e4a58b839c2ec1d0100f6984040043f24f0008021344780580c1022fc6a0955ae09427aef02e1048d04901a1f0002de5a67755d82609ad3025b36146e115701a05a3695687f11e0605833d088ccc58b3e000ae94b174130fd5a584432c3859eb331620ad9f0da070ab4002d55a6b78bab4a5884dc0709300e6486600a0902c8005ea52ca2c6db4900e56c609db14a04801ac64be24d622af01c002f529651ea29a40011e40c07f8f92dc60808806,
0x16c006c101656c412d9b36461636956ae9146ac5c22ae1161185e8641109582b86206c05c428c02b00dc0b018160cf4000745a4bdcba0937f4541b2b6307e0680e0007e6ffdfd45e3b85cdb23540087cc2f06b0a2c000792e001178ee2af576ad9b18120064f4910b209001c0f24907a16c003f37f4020b8b626a8010f985e0d60682881c6000340280a07e12d9b02d06e058690002e85d9f9bff7f5178ee2966c0415a410610826c1a98e46eab8382580cc2f42308b6a80102f06b0341440e04b66c16c1b8161a4c000687c6482e0002d22e85d9f9bff7f454038bcf8bc77585a9a6600118d0100f6a640045ec1cabc1630002400c9e92216412003b0003c9243e2390228e84f09d296000ba176126fe8a807128c520a545f5d20480187c2802a8168da55a57c0d8202ca12d9b2c55d20451d09e13a52c1b8160302c19e8002e85d849bfa2a01c4a314829517c04b006600118d08307e0418001c0f60a4003f37f517c048282e6b15aa26a33ab144f05100117c04ab605ac012998d0f2ba1570603be60461357096cd8168aa2800480187c2be06c102b21b4ab41b8160302c19eb3e0005d0bb0937f454038946290528ee809052ba43825828e3780015028c520a528d562f417401c3c453425b362ca000ba1767f45a8b616e3ba0a549ab2616524cb33d412ab8002f72e826558844240ccc650156822c00fb3d000b6d6924c2ea9e0382581e817c369740a00c43d03304400004aaf5eebe97c2d40ea870d0a923e4c0160ac05260d90e2b00018c97b9745fcb496da4c0e89dc442560840c82b862000bdd7f2d25b61d114a1c0ba0390e8d64f2a5d590120064f94b2b1438002f528b00a9242e80e4f09dd74249164002f528b00a36d0e0b24929dc09003438174072035d29289f3600017a94580551eac53c2492441740721b2d6ac40922727e294005ea51601547b676c0021159fd3f80008310470ecc00087d19c6e40a8ca,
0x1692d20150e0212001e9bd77b4a34a6aec0020080ba30112339b50450743b1b5841000b6d6928a56eaed4b84a5bca5c382585d22341f11c6de9286888e2ac184b8341088ccc58b3e1b4ab44425643018c5b84b66c2443b8000e85a8b63f57eeff8b81725608a5462df4f2175763204f2a5c001b8364a4947005528a50e813230c3601814410c5543c0005b78c9472d7096dcc382585d21a4701010664744425642a0003a2bb52ebed811482952a9b891f01603120985264004010f20e41e00063251c12cfd1fc244490282d752801ca9922024b1860a9469a039579b16ae00c005ea514a346d3701109588090c238140000745f2c08a5b6f3262042c88a00200096172c1ca5d5da4a44cb78a704b2444909312a6dc02c060813582fc6a0955ae05c248000001394babb5bc1282836b0028004d08a04a124001e6288334002db09ca5d5dade094ecdb51e5262c40002dbc64a316aad7096a604425620237c8e0310001d17cb022929282e80e40692852a3853006d9081e0017a8d929351e36db41826901f0698b83665b838808008c682f05a25e0440314e3082b0961bb55a97ce299667a8cc9ab3f1c8d6014a60000fec4c9734ee9dc0b8851d007c58151432d99a0aae1805619e8000e8b6d690936ce17501a4a14a4144223853006dab80352849c038c125ad34071a455e6f0b01dd6a8010921160a20718036500cd843002c0804d9a182907e12d9b0a3708b04ac8e84ee05c429513b26e95733d06e240cbb3f0762c59f0442e0d0599ac002a0003a2db5a4fe9b30120064f4910b209001c0f2490f88e40889e13a52c001de01117db28086345dca19c1230b158003f61607002029000fe9f9973560ac95e0096c2d50ce92422c144002b65604180482d61606c101656ae00c1e8c2294d88003fa7e8fccb8ac11d0d957495867aab8000745a4fe8ba093580685493613e497160ac0526ac0000742a2ba40900307a500918aa,
0x15be61c511aa15abf1990ce2003707f26c66200063000c64b7d5d2da5acb616e2e052c128282e3002008b991e0018c82812624449100adf00258cb20b418a1382283a04e001022df574a596984b5a6004bc93a0e413c25030128000962df564b58048514f2cb169b1a000ae30729420a9d57803d3905fd71a75582001ff3f47f4ff20017143004801ac6170d94031f34527706619045a45c0399d2288980726b5404a98d00d00a44da72791a01a4338704b00f9332e91909d89a1a8558d0d0b91c6de928688d967c238ab0611109590c06316e12d9b0914ee5c1a0a7a088ccccbb3f1b4ab56f8760680003a2295beff9fbb6a184d5c01b496ca2e1a400522634db501100c538560101d4d515a9b42c202002374640a2807819000a3158ab7574acc8234e02201869b78254538560101d4d515a9b42c20200234e6e8c803da8a0783403486711a1c12c2ec11c000a8148294f45e9bd77baf6946a663689998d00051b8395890569c6d13331a6d4d39ba00051b8395baba57aac559a966f00406b8980324bc2f1de248003072b7574ac481b74022018c116e0e2538560101d4d515a9b42c202002320032a280060e56eae958ab351c4108136a416495970043dc814e59ef0200645618436c5300060e56eae958ab33b2a29bc90e308cb80c80436c7b9029cb2987bd4501227c5ac03a49362d5c01b496900140500051b8395baba57aac559a9651ed384c0d70202b0a7008008c800c95d3063589f9a93e0d39b500622a8a80280a0018395baba57aac559a965160246f9d8514c68ceb2e008984e518f346b540280a640a280c800c1cadd5d2b152c0246f9d804c769a7010272020f1b54000adc15106200098811d68cc4119715d0100110f01100c003075ea1be760801da2047716a808008d396ab2e1b6588ef0712da0015eab15667794c1d804eda8ef1625180015d2b105476080b2002468cc78f527c5ac0381e4926c5ab803,
0x11225fc3b8760762c59f04426ada99fb331b4ab400074452b7dff2975acb81c3b612b23a00e8460e09605b30c038329a090b55ccf4300b167c1009b34300e6c88a3310068980702f2100040111f0160316f98840c6b4771c20b8000a863212a5cd5906f28c5394bad60a0491701225b6f5826b86000171378c50e6000272df0a0b8091b790244fcaf82014a3583e8fe00e27c67900228cc401a2601c0bc8405c0020088f80b30e288d50ad35a3b80006c56c031be2df6f2003192df574a5d6b050248b816d1226fa02c4028147e790888ae0008116faba5aa80025ab66648395b000c64b7d5d2970a0491702da5a8df18036500cd84300b167c1009b34307e564740570c409c22aae67a145aa0046fadf0400ae0002847f0dc2c813c1481c194d04002295be254b9aba5641bd6b05024ac1c0913f2462a8528d600e550b40fd1b84519880344c038819d2016030400ae31046c0005c2527c5102b666404d960025c6194190422d26502605250ea9183aa62d4654002295bebe17d2fc5fcc01822ba5641c5c2800370698628730001396fad40a048d9900b01847d6fab856e889993790018c96faba5b4b51702970a0490912b60245005515f0360800389f3566e48a331006898071033a446ce100b0182005700018c4006725b56c884006325beae96d2e052e14093b79036080679006ae309171b800e0788a3310068980702f210170000c615c2000580c5be670cd95a002008006325beae96d2d45c0a5c281242444a8933320248a914a283b80014b8e0892a6001b310025e44507209e128180940004b16fab25aca5c28b2c362d5c01b4920e01d3ca49690014050f2002008bc8b3250310180945f8003192df574ac96d2d45acb616e2e052cb8cc411b25202c061f1002008b20b44d83544007318a444572e30018c96faba5b4b596c2dc5c0a58282fc0160312dab60018c8281fa40080893a6c1684644000100447c0580c,
0x10206d492a5a56603c6180052cac95dabc058405c629e284b340002a576af0eb0ff7161c12c17a17a118458002a0ab8a63cf70a1c12c2e90ea1a05e84603a3a0ac83f70e101c401c0c001006805014e2d9e8540b0548f50884ace14c69e831c66123254680544dd2474aa6c0b892c05812d9b0a3708ab848a18194d055534226cd0c3b8760762c59f04426ada99fb331b4ab400074452b7dff38a0108b49216222c5088b80056cae95810652c0b5c436855e49db81bc2c0774d20080080a4921162824982881c70e329a08600804d9a183f2b23a00e8bd0e09605ab8a5d20b03a92c0a61b82a0582a47a8442560a4131c418e330cf425b36146e11570912fe1dc3b03b162cf8221356d4cfd998da55a0003a2295beff94bb8b02400c9e92216412003a4900a550330704b02f40e8e82b20fd8036500ce25be81c194d04300b167c01014b3d55c000a80952e6ac83794629ca5ca428e7140491393f2462a8528d6000a5d47009712d940336138ac00148007f45cd592b05780b157b870104149216222c1c44200056cac95810651c0b5be81227e48c550a51ac2d40381e228cc401a2601c0a8be8704b01f8530002a0518a72977a4f71838802321cc05a1f002e18d516815a61c5107d1ac2947f0ce2000c8378b604006c091402462a8a89ba000285be80c0c415c741596c2329a08600804d80381e228cc401a2601c0a8be8704b0ba43a87e14c4082a0582a47a99eb072582212b1952d4e1cd8171686cb00106505812d9b0a3708ab84897f0ee1d81d8b167c1109ab6a67eccc6d2ad0001d114adf7fca5d6b3880160308fa220018c8281fc4007f895b8600258cb20c54028402704507409c002045beae970a985a612dbe80b0183940e0d85be1381390f1f059c50366194001c32e90a81d42c1523d41bc1937d60ede46332c0041944425670a634f418e3309192a3402a26e9a0a474aad08d81716864b01604b66c28dc22ae,
0x15b41451993f1ac60cf00101f620d980046340444f09d6b00480180501457c100b612e5450c8884ac160341523d2ab55738e198649b28066000a53001a1c80fc5833d0884d519b3f666329c6b8a6820003a2295bea59591735d0004011a51da4e8599281885a509ae819a21dc8b8f0c415dc800c0ca080af81227e358c19e02d4408bf0320de1d03825817a1180e8e82b01502c1523d2ab4442563baba4a8a1931a94c301df302309ab80300a028661926cacf8d82ab080460bb80824a6d57910e0220184f09d600d60080fb106cc00231a0529800d0e407e2c19eb430884d519b3f666329c6b8a682ab800074452b7d4b2b22e6531c738e004de4000c60018c96fab251cb4d702d7098141c880b1cc6acc38a240c6b477000408af549ae05b4135c80012f23c83907808a09c0012c564a3969ad724412dc73861f03545710f1400045a0c509c09c0038e018b45bc8a14f2008006325bea595900957aa4d69ae05b4b59c780b1cc6acc38a23542b4d68ee0008115ea935c0b696b04d71c0007f0dc04e1140004e5a6b58281255a21c12c07412e1f85310d086000a82b75fcbe18214c0e2775a4005014414b01dd01099c4c0d70b41ac38884000a59592bb56eabc16a6069001405105108580ee83f0100101485e0d650493051038b440d0b067a110b83416662c43026067c001ffa965645cdfd38d010260f081c24a6d562b655e43ec41b30008c688701100c2784eb0007ed601480052cac8b9abb7f4fcc162d1010260f092536a5852601053a20d980046340a5c738d2e0d040d01c000ffd4b2b22e6fe9582602c0d200280a6fa775c6a60034d516892422c1440e0007fea59591737f4ac016b8e3e62e1a4005014df5b2806616cc0020290acacc20136686111998b007ecf40009852cac8b9abb56cac15738d36e438088062707b8081e11300200231a718e2dac00f1860014b2b2576ad95e02c5660440310e36e73475943,
0x12ec5d0380704b0000a4150294530a314e088111998001282484c088110958000740dc1c1678011e62cc988cd10c000962d55b64914912a0969d9050f651cab89004b66c9d93b9706829e83f88f1b2cf81a13567e0004cafa52c8a40f8a31b2e101d94a162cf8ac8e855ccf4002d251aab97b095454004010f310c2cc98a280601e0850006acd4c74b4602e2147898f3460489f16b45407025b36146365c202b1e85281b8ca12065c1d8b1290e54ba07a31a7a19f02231c6619f9573605c5a18392a26e9a0a96184d5d678cc32430104aae000ab94b0095744a96f2f75a41d54000b018a007e0bf1a82556b8490018c945ade5a41410104d6ac1c12c3563885ec4700051aae83a94c7a2f4dee9507aee553317b3881d40028d5741d5e8bd37ba541eb94f6ac8a451b8455c0eca534b160cf4222b14caccc002ae52ca355d2de5ee9304a2961b40e156844240ccc002de498250baa65342a48310a80ae2212b09716caf55e2bb526e1574a65560001572f75a4a4d7f07444e3fc7c82c096cd81b8ca682240cb80b018a007e0bf1a82556b8300020084cb5352c4c012849450000788856e65c88502231c6619f8446662c1148a37080eca50c26ae89c528d6696d593c1481808259eaae000ab94b0095744a96f2f75a4a383abd72a28a825b3607e0840b00055c5d0bb16a2e0fcd1480009213c431440001396f2db0a0495140124548a5140001c0dc08a00771245198800530a38030e0892a5dc98446664d81711b1cc4a5a18b003e09c228007262e59e80009cab95e85024a5d44c2037281119993605c17094b4316007c5d84567a0009297513120826b93010010f79ee4b40030702c1fc765c901100c438db9386a80118d0ea2986d80835801e3edc7800012aed4b2b2050add338084ce6742f05a0d61c44200052cac804ab75760b5c78002003381384e00013969ada0a049dc70011344e81284a28833443800258b7c04abb,
0x1400a5d6f2bb5aeb6c282e01a4955149b067e000b82ae5665d0bb21e110c5d70198068878002b32e85c0bb09267e1c13b9ba11e1fcf40883de000b82b32e85d84916a43c1c0160905500dd0c8002e0accba1762d4254f78b86ca28c088063e07bd0f000c1ca2c82aae6346740060e012414518a3708ab8000982eeb0d61b84000934bbac2584e100024b2eecf9b6b840005d44c24d67adb1c20004965d549b697080004c1734967c8f929300089ca8a5c4b8a4c002252a2afd5fa930001d0a7a27676d7d4980044a53d9d35e5260011194f66cd754980044253d5f2be5260010f94f57aaf5498000e8894a6abc578a4c0022329aaed5da93000884a6aba574a4c0021f29accdae2930001d11194b636d6d4980044252d5cab95260010f94b55ad69498000e8884a4aac558d0c004001325c4b8b430002566c93626cd0c00095802aad55b4300136449c013766ed568007fe264f51ea55a0004abfe9ac7a4f4aad001358498da1b4ab4003fe1269552ab420002566aaaa554d08000957fac659db4200024dfecd52e05c1a08007f4264dd1ba6820004acd3194329a080012afed0ca1968200049bfb9a69512a34000025668aa9552d00000957f2c5d9d34000134449bf926a4d59f8007ec264cc19867e0004accf32e65d9f80012afdd542a867e001fbccf1263646cb3e000fd04c9e83d0cf80009599a2c458b3e000255faa534a6cf8004cd126fd4cb19667a001f98992b25659e800994fc84a9582b0cf4004ca1262c05833d000fc8499b0360ab8004d860ac558daae000c126cb12632ab8004d6606548a92ae000c0a6ba4748eab8004d4602544a8aae0013497fa9262eab8002fe9a6919232ae0013417ea8e62aab8002fc9a2638c72ae0013397da5851cab8002fa99e634c6aae0013317ca56624ab8002f899a82504aae0013297b8e81d0ab8002f6996684d0a920008891021e4488a11304b096cd8001722d45c0b616e,
0x1184604ef8100f620d9801113c275ac36500cc018580455c8e51482903407030070076b040b0370005d9f9bff7e85d1fd35f0bc1adaa051000aed5b1062080b58580761624d6210625ad34072af00a304d21160100102f06b28249828b5d000abf072bb56cac1452390220191c89e13ac01ac00055f8394502c6ba088850781e4d201789941a9606c82c71a228c98810349545f02648e368000131f84400580c23c3c4ce19b2b45c8a306d3422c000075126545fd17355e4a564ac90b2a4cc4a076b807c1582302a484318380e08dd8036500c5d1aea5532c3786ca58044425a42545240e47ab2103cd4c01893588abc070180b6374369a1160058109b05863e8700ef012034150441be099238da1102c52b07a4b4230003d029c1d44c1506bc478621070160316499c336569ae03805608c0aa290760b49086a64881c0480f156000bb3f37fefd0a814d44aa594528c7ecfe95735d002e3968b320d8cb801000c64b4d6fad45acb68951286b80041284a28833443800258b7d6d12a250145970881629583d0501b491c1310c0002603a94b4b4020021382c4a71020712dc6a4088060f8d6cde08d0f4958588881b491c130696b097c1e0f01a00004c2bbbd61d559aae7ae53cf725a0accc19700436c7b8078ab40a72ca6000208ab95bab13b2d6d330f405694c188500f4958588224b065c1ca9219455d8a93604c91cf4a65070000baa4c51a1d56f343124d0d80ac20018c95d94c5b45d0bb8746b4111252e96de344f408e1921a4808b73d4b3cf3861374b0c002bb2985dc3a4ae686221540234aa0e0dd09c000b796d2d72ead080894e308000ef1d63b91a9a00445d223864869202b3cf3892680e284137152c929b78bc1a27a05b9ea602b08309ba58600094632298add002972eeaeda08010048c0671e61b85543991a5c00009463256e8014bade576b5d6db4070c6186c185264004010724500c03c36b08200094632,
0x1042b0c0f9460da684581b01102c52b07a6bc001e814e0ea260c299310202c0618530c360e8132114b816f8720601e11436b082003190505bcb6d5dad752ea686b8980104950594222e3940580c5be1c81829a30a6186c1d0264001b70100f6db403083660011572f66d88a0099af5aa5c92e0f117c09923948072a492a00d2140892c0d9256e24039132949250282d0060f43829d6be9541d81604207ca306d3422c0d80da0005383a976126fd0a8a8b7084407e3560018c9690505bca2d5784d6dc3f0880593fe0003c00029c8996905009c5cb072d7494acd57bae534d00a5a9a1a62b0002973bce195d2af052db5ac056660010ef8066d2ab80028b52f8395d2b355cbd87c8ff6ac0003c2f60820080014ec64899690505bc49145972c1cb5d252b26d88306981100c6a526b926b0168040db2dac34080566600105580052f838822ba55c0a159b690004c04c8010e40c0990f90b25e40014e44cb482804e25849145972c1cb5d253af564bd869a0c0bc044031386a80107514c36cd6000297c1c4115d02c04eadd7a3401706cc560005167795d2ae3ac0a4efb8630c3616f985264db8012443be0c1140720f0dac2080029d32f192265a41416f2db5165c94be0e5aeaed6a81227a488240cc32000145a971c000d02812006b54e5a055ecbd0ba8b82964e5a480501477cb91460da684580f117c099238da07e6c0850224b0364160840e2020022ae0522606b85a0d60692ab692900e5492541c818000075126fd0a8bfb5165cd4ea0d22002c0618530c360e8132132b816f8720601e11436b082003192d20a0b796da8b576abd6ba973beb81009152288413a15762a6ec202f129a0800dadf0e41e0668866d68a0099726922f8132471b40692a90a0449606c82c3c060c6b0a56ae00c3e0c230277db281100c2784eb006b00414e8836600115702907e6c0788000ea24ca8adb5165cd5bab0058da5ab8030f806c102b2,
0x10a2c69a9803126b115780e55c0340280a73011c2a86f2244083f04b636ae5580fa0280a16789721611174b973a0c549b2473d2231490ca000f40a72de52cff8a40957320440310e36e7347581023050c042ee566e49c5b58616010078c3000a595dab6578411cc0cc324d5c610de00e028b61dc44c0388a003054d9c003d00e8a598230329ae5d6781d17a25c858000e8bf97b94b72cb3c2c0680865f40007452cc1181a9929ad9c442a81206c00b07006ecbc6902d5860e0f50005bca58b93ff6cc084d80884321c0d3ac30005c8b50982e85c1fdb2f110865b33670001d16d8985a49ed3da864843247aa463b26244b059526b816f82545002c0638601ac85a9803126b115780e00a0286e8c71d0301328fc260384ac8bf1a82556b8490004114c017082378719e81ec661978760ee3dc5a8440a6ba486185118475679d0190a584421953a954003d029cb794b1727a4b6dff2d50603fd20adf04a8a00580c70cc84aa0fc2602fc6a0955ae124002d50d4259b280601a56da9803126b115780e05437463ab153005c208de314850689e8104c05610704f4001e814e5bca58b92db2d85b8b509929aa3838cab2e8cbc7cb4468ccbc408951fe0c00080223ed14880250928a000041530024002dec1cb6d4628e514b5d6aa920a1209d520370c5cdc3000c64140fe1fe256b818000d00a028bc13b00258c5a11a09c370aa83a1d80016f2965b6b496bc5e0a2b543803b43094d8caab1109543b0375866e80a8002e4b6dff3fa53a994269520e03dd3d1a70ee2dc80acf190a58442194aa0003a2de2e4f49ff3db7f6614343074a2548268913d411029a5052c70c7187e54ec48ed1c92e2480382773740d0cc27a11e1fcf40bc30a230003d029c1d4e800b0184407e2df04a124d31b84502fc6a09547ca840020e386dcda429a2e43c45f02648e368a4039524951af81a4aa4281125846ed759200d00a304380180b6e10cb016,
0x1088e59492543422c0340af118b3c1401406c05c2084d070955749d048e368442196c2ab1c62d5000f40a72de52c99d909270a2c69a9803126b115780e00a029570297300680e040376c542187e08814c1aa581b20b1c686815e231678280280d80b84109a0e12aae93a091c6d0884ce6e9c60007a05396f2967f4d840e8463425601fb87080aadbe81c0c094c020295aab3ce80350a6e65c682c550e312c197000f40a72de52cfe84aa67342074232cf06a14dcca5832e561b0a190c094c162a8080aac4425503499c461d01bc309ab807492121cd803692d200280a558e30003d029cb794b28f5aa9dcdd0002e626556398038951493963422c0201bb62a10c3f0440a60d52c0d9058ab114ac33d4348169b059e0a00a03601213574a471b44f41c12c55c0a5a4005014000a314e0e8b794b17351e5315da673c060c0889e13ad6133b6500cc0014a601c8e349600052c5cd47abb55eac95638d3de0b5618d2432220f500052c5cdff9741244f4042ae690acc0200d00a0284c0d7484e702d06b0e2211ce8472242a43725832e12ceb90214cc549b2ac5603e80a02848e7a44425527a1d83b91c48c558bdacf244d986f8445d2740e22d5734230003d029cb794b1727186dc8701100c4e1c90102305dc04004634e31c5b5801e3ec00296576af15902c73a020828db0b41ac388840004195dab251c0b559905690014052ae334211598a973011c2a9120965407d00043ca59104aa9692cd144ae73876071920516344f42090005c8b616e5f13484c93d0e06f54827a1109543b07716e9942695220265d2c035000b78b93fe7a6f6c389220244f4910001c0369b1b9b0244f49104800e309ab8031bc02924b496900a8848007a0a59e994d5aac847a8c9124c05610610e00d0cc27a0ec1dda9803126b115780e00a0286e8c75622716aacf190a58222e9218614e81ba110e6429a556cc230003d029cb794b1727a4e6990927,
0x17ba5018f2f55d2134a900028c5383a2de574c0c37a99246048a01230003806d36e64a048a012315406c101656c41c00c0163602201bac3374994002de52e5c9fd0e04982517c1364ca0d80b841028ba58a9025f0ac0140000e8b795d2997bac0d2606f63c1c01da53120aa01bac30707a4440da3740016f1727f45c26b28809675d0428802811c0021e5bcae94ccb4966be0220a60fc5f40014629c5414cbdc5ea12ceba085100010f29945089a5a2e160e0d52c197086c549b00028c538a829712a1c54c9a46e0da1579bc55c49c829160c094c442550349dd560080080a46d88428249828ac5038a64461d04ced84003d029cb78b9ad260e0d52c197086c549b2cf0500501b00909a385139a12b00800db57184605320604a601d8f2f82d84519880344c0383e1661d67040880647a93916235632bd593ad25c2c5d66a92194ba5239e9034e2c7db58306101558883600fd6a829558000a314e0e8b794b97356cac8162c50245005513e2d6e4c0d82029aca40381e2d84519880344c0383e1661d65dc081e11300449c008008c69590c300ce49ac00052f8395b2b2058af07f18344c039c99662a860d928030f8044e68eb286040da925000a5c151de5640b0eb2bc3b04055901b040ac81c2c30680581bac502400c3e01113c275ac1402462a9b28066000fcd82770080a40e01a4aa2215402c374000a314e0e8b794b9737f4acd4c9060d6c2c0029720cad95d82d4ee174071bf37c4dc090032ba5d4699cc59a1ec201bb62a10d83a990540200210613035c7205a0d6c01b28067122d42205306a9606c82c3c099c0d2cf0500501b00909a0e12aa471b4ba5cb1d0524950d08b01180a41f9b01108653b8007a05396f1737f6d840400420c1782d06b0e22116a80052f83957abb564780f0183712d940880613c275803580203ec41b30008c6800297c1cabd5902c5aae74201bb62a10c532b30080a40d02c1b29601a853,
0x12dc26181a4c5760b2f5ba00e00600b1b0110b0d328005bc5c8b70984985c04a39f1d6734088067240408c1430100118d2ee71630dac000577838161dc566af193b2725c3ec0780d000518a70745bca5cb916e130c0d2660f63c760719e8412995cc91c1103692382863c865ce2e959ee78461d04ceb48003d029cb79fdb9a202e7174b9a000518a70745bca5cb93fb0e2e78220df2183800014629c5414bbda7381c07ba7a34e1fcf40b73d4a2d3284d2a48640014629c1d16f2972e4fec38b037349606c92b71201c0f24940a16cd800307a0d4298445d2e58d08b016c719978f712ea492a088432000a314e0e8a5cb93fb0e25d04c28b516344f42090005d17c0997320d80b8410289942695242e000a82de1281bdedcb363c12d5daba5781105307e1521b983b1e560a486531526c050140d614a4548a0200364dc2e80e37e6f80915d2ea34ce61390104182f05a0d6960cbacf532ba57c00364e0dcdd277008ca5b0a4709a48c0014629c1d16f2972e40b7073fa7181102986e15242c378552805f00014629c878a82b7566be97f3040de8a147a98526f758f0700300f40b1b0110b0d32b1e000518a70745bca5cb916e130c0d262b75677ad938440a61b854a5832e42c378555c2ac00a028204bd4d900562a4d9490ca59ea657482a000518a70745bca5d81ab75677ac4ab1e07aa21938005bca5cb93fa9ac48c3801807a058d808806eb0cdd26509a5494cae959e48cd900563c000a314e0e8b794b9727f4ae981b610100108305e0b41ac38884000a5c16e0e564aed94b93390aac95aa8110368dd28803c00d1300e000b794b9727f57aa6b327096aed5d2bc0882983f140560960cba92194c549b39304006d928aa00e078b61146628980712302811c142cf532ba57c00309a5480014629c1d16f2972e4feaf52ba606c78220530dc62c8586f3aa12ceba082045f00014629c878a82fa5fcc1037a2844ca6147a93,
0x10dcf456735f584560601e94a6cf50c8881b4134002d2130b7926ab406cc512c2961c67a0006325ac8a0a82d4132ac803b892d02b489a4940a7385d83a1aa46439adf71cb44000a13c873dae11e0060016fe325b57a94612a0a0b5969a014fa000569aa1403e00004e0a0b59699fd4780005118714043c0004e5b4141699ff4100040115a43e0031912a0a0498921fb28002c060b95bee381d0275a243c7c16714007cac1a10ae2a16a8a90dcc1d2c197096aed5d2b0614dacbb802046aa09084414c1f80396c228cc57a9022800791300e02a0d80b8410280a18a93659ea6574af8006e81b0b8c63c230e803737491c269234ceb49cd0007a05396f1d72981c84a13a10e000962da5ac4a8048512ee60c2a86f16ca48650a90dcc1d2c1977161ec8904b3ae8215e04414c1f93eacf532ba5c9820036c94550072d845198977612d600014629c1d16f297577838160061c025624a282eab6a5a14029ab857707b64e8f0be112280960cba92194948bb80028c5390f1505bca5d5de0e05825437a282eab6a5a28f526f753e83a04edac00ad10d807cac1a10ae2a16ab4210e530012623f4894120442161bc2a9837163edac292194000a314e2a0b794babbc1c0b04a86f4505d56d14c44eaf15923c002510668002584989412a766530008021664a06202b4a60c04a2b468467cd002408814c370a95649f4a60087168f12c19703e560d085715020d9801018678967354008c680014629c5416f297577838160950de8a0baada52653113abc8ce409708270740040138e5a200050aef0120016f2bbc1cb696b1012504a9698505683acb3327564018081182860200231a39ae49c587b6b04497080043ca5d5de0e0588a25a2992ee3acb301100c4e15a010186460bb800c1c0b14cabc3b040ce6b225f227ce681100ce48c1b270f8e2c3db5863c44970ab00280a0812f53640158a93659ea6574b9f07a000a314e0e8b794b972,
0x14ac1e425abb574ccd5e2cf58e3782c0685f20a9238da0018c9141505b4535468501264a145b160aa391af87007605810ac33d01094931606c003192282a0b69f9bff44e5c038bf42e8c441c0c5168be41788904e001071b845c0d988a560f237967acb096aed5d2b057802c0611e336568006324505416a14d51a141ffad30e87f894b172980083909456441c6202b4a648443815432e68006324505404a9755ee535462f86a836c420a90dc2d46b0a50a2154378b604006c03913492120592921940403db6d00c6310b8e0692e3d7c25832e20d9800455c0341538c05694c5405759ec78ebb3b05caac0aa1956471d8ca3462e12d5daba666af18a03e0018c91415012a5d57b94d518141cd007184d5c89a49090e6c01800bd4a31458da71e270dd3220018c9141505b4265988705580d0cc27a11e1fcf42c206c003192282a0264ba32206c828cb823550003192282a0b5c4aab25e00a8be84362a4d94c88c6769cd0b151554cc425abb574ccd5e31407cb0c442fc644ac8006320a0b7ca6a282a0b514528c5b4b59c602808e4b03803b5822415403748e7a5afa5303e560d0a36432b3c006325be8a0a828a0e889cbb2d212a1c19880059412d5daba666af18a03e0160313e82a4108f0a038e5a2284138896b8484006320a0b7ca6a282a0b514528c5b4b5969b2206c3005801f360003192282a024d692fc73abf14c88c676c508919562a4d9be855084a48650a90a4a14ca256162010cd0b506a960cb800c641416fae029a541e82275b4b596e2d80e22558f33a1de7400014d7a01d58a0013844a40012c2444a8943b8614e3dcc39d0004114b2bb012ac95e30964a6894a8aa00e07924a05006002f528d516a5d7c8b571201c0f24940a00c1506e1527803405833411c140005f453437a8b44eabd81af80f495858b9759c1603431526c91cf4a65070000a6ade4985d54b2e10f295858a6559ed0c1f00029ab7926175,
0x15740b159ab75140200231a0bc16897b3c01e064002ba058acd5b8fe500b35bc34e6b03a9aa008008c69ba32051403c0c80052cae8162b356eac4b631a01e0647834e72a55d8a93611a340338440625b12d1e84a6c203d2561620e5490ca0660892c197000a596f0755744a84a9dc5c0add5c000c64140959cd2cc3aca1b40418169460086347357800a724d551ab586ca019401460da684ac22970e0b1540407100703000401e064158f43ae2912e2c33d00ed0c01a63c5201ca9219494d0cb195560004a8752a2b794b12a5745b00396c3b88980711400601400006010a61782f000a028b32fa1700440300f47a9391627e1d670566b2b000a595e2b83ad1787fb5553ad98003fa5b6b794b17263cd39aa88d1a0630520676340340280a1e0111121d66101e92b0b1072a48652cb586968198224b065c440001245d04c075964541762ec0d00f8003d17a6f5d4b14d610111121d61dec20198673dec581da53044960cb8002e85d84a8752952c8a8297596e2c3db583060719499a3de1015587007694d8b2cb4b8630482a806e864001742ec25513875294aed8bb93390aac95aa803c00d1300e07a0004aa972e2c590c02d432c65559ef0ce0892c1970880c43d2561623bc7d0cb1ce0ed298002e85d84a9500ea52a59a965960d8ec0b105694c006324505404aad55941c0302833c806016af911209c0006c594058109b0586cc415b174aabf0cb2560f2b3d6584b576ae999abc58e3781500b018478ce19b2b4c78006324505416d14d51a14049b110001718502e376c542197d2d8450018072b6dc00f12d69a0395782708a0040112171ccc836038056c452a84b576ae999abc0b66c0cb2560f2b3d638de054074333163422c17e000c648a0a82da29aa3428093250c798a9bb05c1718500004e1140080271ccc836195224c255700d08e2bc0381e492121cd8036922a4292581b208dae2fc0700ac90b113600b52a996,
0x10ec1dc5ba5b4ca134e59524a21d4cba5804419d170005741d4a814f52c9fc0d366000ae94b2de7fe96c3801a076d2c16a5502c084d82ec644b081b00907818c238a458e0015d0752a053d4b2df3969fc8a91400e9242439b006d240280a53e4a8abb153760b82e30a0224e1aa0046343a8b60ef6740e54925402ae38e5b2a5bace4a897038e83d3681003277ce700b1722ec2725b442004c70005a603039a1e478b4409979004bf0318471485b4120231b20182f86d3422c0441974b008833a2e3d4245ac03c1e00015d0752a053d4b2df2eab1c878bb0740040118e016030400d5232000098c52800240781904a0015d2965beb4c950503f8491db21e016bf8400d53380240682f2224645a000574a596f8503f81349498e690014050f21323b40087209e128180940004b14b2df5a6b58950512f2250bc9cd0018c9592d62565b44394539ab1c0aa5405c6ed8a957254a7d3f91522800d7d0135a60317e0090c6638d8047148e3da4b65170d200280a304044031a949ad60159964ac1e846b207240200231a07836cb681061a0655c21e05aadd2a85f0da68458088194a481c96c5143c077b3a586a592809b000ae83a95029eacd171b845c0009d00009c129468095a84a57d30a6641700032e004318006325be1296d2d45c04a8942c7304d200280a56e77cb70710100118d05e0b44bda00066b003c558ac000ae8162b355c0a55c0d3680019ac0ac6d2c68078ab000ae8162b355ca5d5baf60b68a41c0d26cc0fc078ab000ae9599767e6ffd572de31ce25b312b1b2960110336c4951cf8631ce084d828f608c0d4000f0320692a8a960432cc73384e211018a59110d450496f3a0328002ba5661d4a814a9a6928a728c59016400b824c65d8cf1c001200307150494538b914743e8991428058e0a8000757a224ca6a590a07402217b11c340002b60ea530a83d72d834cb624c2c2d000325901e2b0080192da1c540000,
0x124845828800c1cac95b2b005a6f43801a0760b4f4a4704c2f8ee1cd2e43c4482a806e8656182b1e894c441bd6a2824b79d0148970a90005741d54b22e04c2f92da552a491c6d0005741d54b09337a140e82e237a0015d0752a05490f17903e08c6ca580440cc3801a0300b40b021360b0dbf0730020093197633c70031a5b4aa39c6580901e064220314b2220a71526a2824b79d05c40015d0752a0528de844062c20e8039524328198224b065c000752a0538a529612a539b42af1ea0e5490ca212dc17c82a07c11018833044960cb88829cd450496f3a0b88002ba0ea540a52972a402c062c80025d9a920802a9511e01303e500b6b2c004a314903911c6bc1199e38018c1c0700349540c1cb1b29601103302c0856195936039c6580901e065ce2e204c91c6d0005741d4a814a52e24ca729f5f8cb00116d0468a561818396364d80c100a539490392d8bd18d0100322b1760066b03bd9d08832e610319bd012549288754b0088338a84225e96aa7f0788b8780471480015d0752a053d710913d4c88006322a0b7d14099308b751e2d1026a417e32c0045b411815452b892325403072c6ca5836000319150564bed4baae5be8a269dea126538088d329c610001de3aca5e352ec0020084483a176000502c7018820a038e0d8003192ae5a6140951fc248a296d2dd0162e4e7000408ab8fe28a3fc7ea41ac71762e405a084785001d001004e3968800142ad80635c05e40d4802402a951490392d8bd15701015677c033580783c06e9462f40015d07529ea5d572df126b4cbaad60a04a945a9f0020083eb8900e07924a050063f81d0bb0002805c80b0189f57ca08478501c72d10d80031929755cb7d69ad60a04a945adabd4a4003b8925607924a050b600c1e80052efcdfb17139601dc495425636524a056481a81b00307a8a56181836022158a6509a65c006322a135e67a9755d2997bade37a1c1561bd5209e844255,
0x113e01417903000ae914cd75bebdd69ad629cbfaf5a4e5144ecb694510e734049ed000ae96b2da2568b94513b2da514439cd0ca9380d38a35e11c318324585c923820036e3d7c80703c92502803000ae94ba299aeb7d7bad651e5397f28bbd47054513b2da514439cd012035270324580800db8f00e07924a050061311ea2e3827000d17f35e11ca92471b48c92c0d9396e58b92924a8b04712f907a16cd81a11602213d000574a5c4a17146a2011a81714216407819000ae8b924a51e025132df29cb696b12a49c761748540b01b9678520001d181a8f5f4528a74ab47a0043e8ce2003707f073232000bb8021422b80063251e0256fada2552396b2350881180eae972c2d8378540b0b3c210000e8bdd81a935fc53a57a2c1b6211aa00455c1443a0975aa0f1c28be1c08b0190424f20080381e4928140196d0ca1302909b06ab3cb90580ea0015d297bd4a2d7bb035f4bf96fa2929e8b83129002e1b02f86459e07425b3657caf59d33b2e40015d297bd4a2d7bafe5be53d6b2da0a04a9e722c096cd95f2b06748b0f7972000ae8b92f7494a3d7d14a44c8a0e004b700dfd583810b2004012632ec678e000901e064220535d25c85a8005745c92528f294899143d229c8b0259ae29e15d5818b0dcb3c1a8000e8bdd47afa44c8a1e99ef08814c5a8002a0a3ca514629cf48ec03602e10426814070ba4b9000574ffe6bcb35bc704220535d22d41a8540ea2bd679720500015d30351ebe8a54b22a43897c83d45ce116185b73e2f8132471b40692a821360221a89d81e8824b79d0148970a91dc000ae83a9721ca4cca600204a228e680b0186b05f8d412ab5c248be04c91cf481a0003c409a982900e5490ca2e46053201100c8f52722c46ac653f0eb382b34c1840556d60de80f0327bc0e0600e00ed8b22e120aa01ba195867a015a531e81e92b0b12140892c1972a40015d07512a771b42af24edf5b81bc55c691aa004,
0x1406ab89104d4fe45c97b445143e47f8301ca4cc00013012664430cd000ae8282d75b6a2901aae2469e47cb4401e064880fc35e3949994c68e3fc180010047344502545002c061ac17e3504aad7092001b981710a0015d2975bc141692d75b6a3928b9e0a8ab0dd0884f28d53284d4ac1e4eb87515eb3cb902802894523800574a5c4a17645335d3f0700349540c0160426c0002ba2e05d8ba4cd1269e4d79d80dc198220465d22f40e9a11601503a85848eb3c2904c4b036411a7f0e00686923502c084d80883d4e28b9000574a5c4a17645335d6fa510b2a4c238634f2c01b280671203c0c81a4aa17d6ea3c5a22840f9b0382008121af45c9916797203a9f923a513422c0002ba52e8a66badf1265d56b27f010010fc93c2bcb7c0580c4f28211e14071cb445081f3607040102445c991678580ea110230bd1165088bb5d70aba4b906601e064d7800574a5d14b035be24cbaad651cf3d3f354008664828db10829c568511742880006c15c200002ba5beb594702d5b414101a795249500a842064001148932ea1c56da6400ee2524a05006014aa00052ea39459af5249500a84206498c0f9b059e5c82c07535e91c002ba52e8a66badf1265d56b28f4a20005696818a1cd6f80b01820128a08478501c72d13820080b86c45c0015d2975beb4d6b28f5b498c042d413035ca1117000ae95b9042000b52708a094cb80012c52eb7d6d12a0a27052a0154c6a4c0d25508e18d492643422c00f9b0000ae94ba299aeb7c499755aca3ca71af08811974b960cc7052701d0a816123acf0840c9319af034e28b90470c60015d29745335d6faf75a6b594794e5fc991119ac65c009288170d82002c80f0328b8002ba52e9296f97244cb4d6b28f29cb69318010041f47f38e5a21cc8c8000d82b8006325beb4d6b28f5b44aa470504a24644005901e064d78470c6069c5073002e396880065c00850ab6018d7032a2e0648b0b9247,
0x16765c8002ba52e8a0baad751424d6fa8e44e4142e1296f80accb256328a148b1620105088bb9103e6c0171bb62a10cbeaf02a8704010154a8a48210550a2d50021051b6210548524b036411b006ca019c499a150190332363422c0b91214b8090002ba52e8a0baad751424d6fa8e44e5353f27e08ea614fa93000ae84a2282eafdd7b972606be947a864f2244f51041c2564719e81386e8002ba52e8a0baad7514264a90da48e54844296000ae84a28f9645297d27e71c04d7e27e4b03659700202aa194988830875c28075218680cfa5c04811c002ba1288a0babf751e89ca5a9871c04d7e27e382008d02e92e4090a92471b411d4fa9335e06848b423422c12c0d9046220dd09c5300015d2971288a0baad75167002918b096c6d5cab059e5c80e8bd3800015d228494a3cb92f75f48994f8000b8c2813845002008e699f5d2de40982405c6ed8a8430fc5496797205091c6d01f3600015d2282eaa3d6f8935f4140934b24fc3853f1042b2221432930466bc0a800574a5c4a2282eab5d45adb53011ca92471b47000d2554b0365cb172524950d08b0000ae91424a7eea3dfd89350c001b728c50c38cf41cd450214c20245d25c99ea78000ae94ba282eab5d45adb0a0b493f0006dca31431cd45004c32a797145c8f51041c2564719e81ec270dd0705580d0cc2353e8a44faa481103693f000574a5c4a1764529fc7f8f95ec03c558304fed580028639a05d140854f20015d2975bc141692d55aeb6d5728c05e530010720f02197ca980018c94bad55aeb6c9512451612d4336c012a180060e2e4b79250505a4b5e55924516539592764ec3f0008021140940580c3582fc6a0955ae1240011f39a05d140854a20015d2975bc141692d55aeb6d452794f2440002ba0a0b5d6da8a90448d01a766d0abd3b0026e001460a980018c96aad75b64a89228f51412c8f80100447da293004a125140850018c96f0505a4b556badb,
0x101e065749721b69fc002ba52e250bb19e15c2000580c23c6711e14039ab44000131fc1f53f29f5249500aa6350c7017e0245d25c84426567a6607b285000ae94b8944505d46db540089d5832a64e6858a897038e83d368db1081442a84259e0a023a471b412d5daba560af02226272c6845819e5d2a60b92d501e0645c8bb14e9b1108242d02b4000a104e1380f9b0000ae94ba282eab5849a8f5fc14093a9f096cd95f2bd674cec0007445053d4c00b0182008c8732d02b4878bb074004000862980091e14039a05d688a1000ae96b2d35bea3d6d8502504993f2b7276cb0d28ed002b604502509e12818094000ae94bad65a6b7c289c00020087907209e128180943804841204440e07cd827e05c6ed8a8435eaba5781547121505784748e3691b33b2a45c8d08b035e0015d2974505d56b0935bea394300018c170840271129d0006325acb4d6fa8a532b80950503800006305c38409c271c00018c96b2d35beb80950502509d1c70c638007cd832e0040552a29272c5c8d08b034067d3a07e0480015d2974505d56b0935beb80a5a7e002e0c2784a060250e02623f4894a304602e318002ba450b5969adf5c052503801004b45bc8c60018c96b2d35beb8093128254140e004408c2f4330002a0a28a714679e5f5c29890cc190001505eea291387194c41425b3657cce8220465d25f43308b0c8b3c2b9055600003a2285eea29131524fc53c0021e450a29134a720a110232e92fa1980e8540ea16167a072e441532b3d50c6845801a4aa91c6d2581b208c441523800015d2971288a0baad750a12d9b33a08814c1aae92fa198458644fcac0ea0520001d11428a5eebe91307140e12cd72070008791428a44c88253a7e0c881c25b1b572ab56781d17a0003a228514bdd1314b2fa17185379026e445485203e6c0171bb62a10d83b2e0040552a29272c680cf82408814c1aa581b208d2e27e0a82bc23a471b48d8d08b0,
0x1264939348f310c35c92a0b5143e4990821b63946c092192238309ba00004c2488a7147a8e000901a0bc760893fa1a84b1492b2b3cb90c8066a5961b015840015d2972ee51c9495a49c3946c0006dc164c49cd55c495058106da0184199d5ec9d807819558cf9140130ca2486488e0c26e8ad38a3d42086d86a12c524acacf2e432019a96586c05611af3f80015d2972ee51d459fd00258cb211a0fa554270450743b0002ba5bcb5d6928f0a2568008020125e03e9af2aa1382283a1d8a31c51ea0d4258c521411aa6cd60d13d02086d8921923417a2ae020064ef95a00cd602b19d078184dd30158417c639492b2b3cb90c80ce8d54b2c3000ae94b97729e7f17c87c4760450227c0007794b9d6517184d627931485046a9b358479c51ea0d4258689e810436c490c91a0bd18d0100322b1760066b0158ce83c0be31ca49590c26e96797219019d1aa96586c0561000574a5cbb94f514568009632c84684484e08a0e876000574b796928a0a2479bd11e002008e69c04d8670ad3466d0abd2886a12c2086db7000a3051d8114089f114013012e28f50921923417a061374c0561008008c682f05a4180400c8ac5d8bcdac05633a0f02f8c72925656797219019d1aa965860015d2972ee53d454610a06b000095358360e880009ca5d6f2db0a0a490095a0020091115a44287c006320a0490fd99c6f602c06001004734e026c012003070ff3ba140922023f8800fd11e0160308f19c336568006320a0808949c055c7f8042d04567f4fe000c1ce1cceaf022667535aa0254a29a72665d237ce209b2686a0b887511a470689e81a0558309ba59e5c86385f380524acac3000ae94b97729eacd1a9fe5eccc00200f1561595b800574a5d59aae380020021fe5ec03c0ca2b3fa158a111756e19c2f8c72925642224a5d2dbc689e81c04045b9ea0664756797242aa5961800574a5cbbcaa1b61c00d2550308d40b02136022191009,
0x156a03c4c1ca3c62b0080191d40015d02c56ea49c717f64202879b5300624d622af01c0bc4c80052cea9d99291b6121cd80369201cbba49690014050f2128cb8010171428b8c715a3362406d800574b7cb93fa7ec5255900901e065c502d5d25c8441b05821c01db4b2b42401bac3046660002ba5be5c9fd3f65ae36c6d98e2b45fca4800574b7cb93fa2d81416b19b0e034816a9d06eb0cdd015000a58b93fa2d8b6cc721805ac65558885805c83803b6965681bac32646e8002ba2e4fe8b62e15a45fc442ab05c6c00f800130b856917526400401017168e3839a1e2b48b91e2d10d80015d2df0a0b596d2d31b6c28011cd02e2002e000264de4630db000ae96f8505acb80a499b0120341798e2b40015d2df0a0134948804d87b0888d51002b800a312c82d0ad0c5000ae96f85024449025932016030400d52b42b8c411b000170949f144005c63000574b7c282d65c04946daf003c40dc49681fa370e900b018200571882360000985c2527c51037c3820080480f0324c91702305caac0a82b0e05241da5362c241540374326786d800574a5cad158180b4409b7c658009591da26c764652ca06c025c52e92e48a56a9bd052cfd2a81c4321804893207694cbf81a33c36c002ba52e5cca4acf0b01503c88c0001d17c30328e3459ba7151caa4cf0db59e5c82c05429291c68800574a5d6f13237a03c0c8604a6b140e02c550d854c0142645c90c99e1b691c68800574a5d6f1462921d457a995d26786dacf2e40a0002ba52ec0ca34b2264068f4a88432c58cf0db000ae94bade9ac345b42af1ea55830acf73c424c2aac7386e9b82f90540f8ebb8a602b082224a5d2dbcb90d13d02dcf52c33707f0002ba52e5dc6d8000920943c0722649e5140130ca2486488e0c26e88f38a3d41a84b1492b2b3cb90c8066a59619fd2b42086db015840015d2972ee51cdc00041c6e0d300110c530011cd0018c96d8505a849094126,
0x14aa1d83ba5b2b411c002ba2e853c38ad55b44d40080239a05c790b32504c4180780001b09a800574b496aada56eb5d45a8e0a0505ab0170d811c5d0a2000ae9692da56ea2c2804d26a99c3ca561621d457acf3b80a1239e94b611cad0005752c84a92f3d22212ab224b65682683602e10423ae92e40015d1744500697182c550764652ca564a3d54b185547689b0884aaab01b009052e284881a308ba4b915a000ae96f84709653c3208b5603e8ad04715e150221415d2524a80425309904e2cf26a91c6d3962e4a492a1a11602210c99e3d424497800574b7cb918408e2bc3415a096ae999abc2e40015d3030e28a11114d29281d320231b29601a8534f6270171bb62a10c532cf2e4074231a11602210c99e3d424497800574b7cb91492821102301d5d25c83415a0a81d42c000574bdd8194a0de4d5b518401203c0cae92e47a8cc088432200ad19e000ae96f9722e84bd978f72b26c016a55000a58b93fb2e824c400440a60d57487e33643421b153760b8bf88000050409ad30180240781903eb3c9aa982e44bcd08b048e3692c0d931c3d83803405a5692a8163602215414906eb0cdd000574b7cb93fa33c0f9888170d8ba5cb9722b491c6d00057424d6d050450c10a699b614009bc8c639a170006325be140269285c05fc259ae29e15c738fa2b411c14000574bdd81a280de4d42204603aba5cb1e71241a0ad0540ea161679720a4130002ba5eec0d7d2da5ae8a497b855d21a02c01d3422c167aa450e4bc689724ac658158c445edd1238da51c4d51a3345b2c9934354008c68750103bed4c74b2500601405126158514031a56b003c0c93b2980081202509436cad0ed03e6c043800574b7c49ada2ea144a084444a68090ae90127b54c172000ae8959464504bd6213701c014498073243300524b0360014b2931b6498db1ca0220189c3926b003c0801925e1780426a24e5049317f000ae8162b75242b1a0006,
0x14aa96d678750880c5338472b4ba4b91c40663a8002ba2e8f4c9237000a0286e8c7562220978140349552dacf0ea0f8930f50885ed749720a099c2395a11c3a8002ba2e8f5c8b95661011018ae92e414133833190a58750613741c1560343309e84412f0280692a8760ee96cad047000ae8ba06f0ea8b48ba8a69c999748df2184d0d41710ea2348e3991a0558309ba0e0ab01a1984f41d83b867190a584412f0280692aa5b2b411d6797226a0015d17429e3a9a98e964a00c0280a24c2b0ef8066b00400c8ea6a80118d05633add01e0d01922489206a12c17c63ab111a618309ba0e0ab01a1984f4220978140349543b0774b6568238005745d0a787126a0004284904a11c3c072298008b21cd0ca5049a85633a0f04111d0ce6114b27b2e40015d22929e1c5692ae562b6c92008008c68921623bc04186ab80ac674078ab000ae9572b1566611aa00455cdd0750e51b0000429303807b1001e60202acef8891b6568033580ac6740682f000ae9692ae562b6dd99292c82b18600010c8a04284719c7003294119e590002ba45253c38ad2058b6dd9135158c3000086450104a49c001233cb205633a0f02f8c730851ca086a12cac49a98a428e644412f0289552d95a08e068002ba2e853c38bd030c000429301b6568f2283380004e69ec400524a20cd000ae9692b05aa141d99840001042482508e4c459800574b54281272923a592b53006014051262b47440580c17e254c319c6ac52418001004734328ce45011c99800282214430005748a4a78715a40b16d9287645908e8821fe3e433a8a1caa584412f0289552d95a08e0015d22929e1c41604d75d22d0194900258cb20b42b4468238ce3cc1141d0ec000ae9692db0a25040080202e1b0bc13a09c1141d0ec2821a84b08223a19d452962d64f8091a331e01c2439b6a63a59280300a028930ac0ac6741e05f18eac4680c9124184dd0705580d0cc27a1104bc0a01a,
0x156eb798194c0e8064220315d214133ae167a3452b0b148e7a54c1720284bc442554b6568239591c206456000574068441583421d40fa554b656823904158394002ba5a4064999d10160305f8d412ab5ca600204a124e038601e06496b4d00e56da40f633038cf43216a600c49ac455e0380280a0343f0981cd02e270dd0882b06843a81f4aa96cad047158000428c9000ae9690501caa282b19d01e065b70f91fe0c00084f1ec66072933298008128491324c0e689c374220ac1a10ea07d2aa5b2b42b1ab01708e000428c9000ae9690505160680d11f450dcc7b198298008a48e33d07340b88510c270dd0882b06843a81f4aa96cad0471580015d2d20a012c648314ce11174b96524329708d14ac2c5239e94b65694c1720284bd328471803a056000574b497b8750887e974b965243291538f2208344c9c002e21570ab41a295858a473d2a60b901425e2212aa5b08e5c4e4a104024548a00703c9242439b006d241795a1580015d2d20a012d4592903463cd181227c5adb98f3298008390781044749229639a194430002821a84b2b11243248b8613741c1560343309e84412f0289543b0774b6b3cb90750341042391e00e9242439b006d240280a2b4590002ba2e82b14505633adb93b00f032cf8382ac0686613d0760ee2088e92452c13c750e5158d58329640d42595888825e0512aa5b2b4b3cb907503446824847000ae8ba04d23c53001025092264b213039a194998002821a84b2b1082360490c922e184dd0705580d0cc27a1104bc0a2550ec1dd2d95a08eb3cb90750340015d1749142b02ca426182b02b19d26a03c0cb3e1f8c85a9803126b115780e45009424800082dcc490c922e184dd0700686613d0760eed20028c1104474922965583a8e686523c1a84b2b11104bc0a2554b656823acf2e41d40d0005745d1451640b262488000c1c5c92514e94c4aa412af26a375a400501442463ab11104bc0a01a,
0x109400028baa2eabdd6f89351a2a4259504587511eab04c8b3c1103303a22c220311e81407ca471b4a492a0154b0364118fb01e0f0cd0a90005d57b89325448d6d9fb5ae410ee14c448a3d49a975a83a8378325301d028b5459e3c01a89b1f23a9238da5249500ab293685855a81100c7dcfb0080084f0af0810344452c0d9046000baaf71264a891adb3f6b5c821dc29889147a9352eb53070a93de2a42623d3b0ba5cb1d01180017bb035aebf97d28f566f40a70f9096541161d456013054a3d0440cc220311e8140468005eec0d6bafe5f45311228f526b5159ab07a23a8090032ba5d4fc008008cb49e15e1020688895c01ad257c8ea0001449528d2477a87905d01c6fcdf01100c7e0fb9f60100119693c2bc2040d1112b8035b82af00a30400051254a3491a8a1d401c9d01e52833c6db481144b5a680e55e0bc4c8000a2ea9db28d2522b1b42af1e63c84a023550dc01789920e53001024166310158e558294c4381543200028baa2eafcd7b895032110188f40a00cc1125832e1a41301907c2b19e90448ea201f8e11d82e0d981100c11d2f96d04808d5435b634694a288702a865ac1ed276325178c405694c2509a03400028baa2eabdc4a970256394a39d7000ac56f3d0192b380e8661bc064123430005d5262f712a4ad5bade606a29468ac010010f81382c4a71020712dc6a40060e5660b1588293b611c1f2f9054b85469d72f4374239a548ea202509a034070a294c0042cc4c8ac04808d540c40563b44381558286529888160684820e1000b4c289755ec1d5b42af1e63c84a37000a304838014001d45994419a00169851c64bd84aad62e0eb5d9a8a158b3d088280282583512128c19823b5d3da4ed23a880942680d01c28a864002d30a38c97b0955ac5c1d9a8a2561d5c28f14220642509a03400028e325ec25495aae56ec0ca6047088894d00d1530050142cf3baba5490ca4ac2c58a9360018c84a92b,
0x1528039578cf0fa554bc9c949e421783006ca0189d00d20a2451189918841c438db0020081202509e3a84d01a094014899171529959e8880323b470875208001698512ea538980445d2344003035f0520a514c29c1d097855084a492a0152a4991679d003a5f4e1947118000baaf7126a296aadb56eac5e811f23e1682f06b0347cc006325ee251ff92a606a314b201514b56660db8000b4ee1240080209200d206003192f7128ffc95303518a5900a8a5ab3306dc00200408ee10423e990a911e0b203c559213861e88f82452691c6d25632c0ac4081a1aa0fc001757e6bdc4a0937fe4a946296402a296aadb55c41482a361500017ba8a55c5403a2272428d82c80f1562040d0d56a04783c8310a00f800632494bdc4a3ff254c0d46296402a297c2ae2e4f448facf04c1a40d01d2f40017bb0355c1c0a791e59e0983481d2f44848f0310a01e48f9cf080e2d8036500c54c5924c2c20409c8fc55e1ec0690353c5080d2560018c97b8947fe4a981a8c52c805452d599836e001dc2083fc9223669ed40006325ee251ff92ac1ca5900a8a909330b92b1298520a507029c484829c346c7405434f28e0017b92ac1ca2a422d59985c9572b17a047c5406459ec500e8660b20341524548051c1f0005ee4a94628a909330b92ae5625348f05d01c6fcdf000bd46c86d9dc2083fceb8fc55ed242e80e37e6f8088063ee7d8090032ba5d4fc008008cb49e15e1020688895c01a0002892abd4a58918ea0de0c94c0f907c2d9678ef06a2d4750fc48e3694925402a7042b19d652ad4d7aaf04006c9b85d01c6fcdf01100c7dcfb012006574ba9f80100119693c2bc2048895c01a014899e534c9606c8231280c0008020482680d08a04a13c250000a25d57badf126a314b9172de3e50e22c674754002f7606bf96a2d75f4abd5980951ea4d128fc1d4cb8ae0940606f03e02a4ae5504f80a00a3c8f29a60020081209a0342b01284f,
0x142493d44a523505c4382ac0686613d1f461c7d5878881629586d247050050000512e853d14af95bc1bc3a9236cc18d0ba9838a5e80e9a12b0b3c80869034d7d619e94a6864440da732459238c4000b4c2894f0e8be0389cb6c09503802c1b29603709b1081c4690160426c0440ca5241bc3a2cf158e281932e2341304a03053052c28b5456a044031f83ee7d80400465a4f0af081222570008020120f04d01a04a13c54a230eab0dcc916000b4c2894f0e8be1818c40e0d90691cb6c0951490421b2058109b011065d2c052586000ba0987ff2be559dc8bcadc388ac0028c5178c90f22cc940c42d2651678280281294c073000144a78745f0c0c943b7152004599281885a4ca2cf050050250190045cc0483c158a60ae23e39e2a476916000b4c2894f0e8be181a010ea0041284f0004b095122250ed80ca924a8070380160421bc190744728a5618d205a6c00cb9971421c6d88a0940501401a28e1d4011730120f04cacf3285a4621071523b48b298000b4c2894f0e8be181a012522b0c713d432241540880005d04c3ff52cb6c490197161edac1833baba5490ca62a4d86f075652cfc0d0405561c01da5362c24154037432220d80191322d167828028128560016eebedbb2816ea8fd410f22e60241e103530b0dcc8000a2ea8ba14f0e8be181a0151a2a41a89b3c00692c2376ba8a41e07003016c0b0210005d0a7976514a5c38bf3032004560f2032310b4a1309e09425014050b3c3c903000145d512c0e88a57c3034024a9e88752b88f8e780120e0002892c4024a9d692424ca300c89b5660103e955600d940313a07841448a23132310838871b60041284f1d40148986e59e1482629804c1a5238da4b0364119790040908b8a91340682526567a2200c8ed1c21d482130000b4c2897522c110788330449606c82325e9581885007c47c2892722c690040040bc16835af20f620cce90e4c2491238da32c0ada9803,
0x12b26c08b0005a614449adf1bc06c1014d3c4d95c787c3026b00880608e7800812e1066744eb006b0d753b80403400028aafc1c4a95b2b176ca5c4a0011145e40121a1340681284f0941346d0301288286c8754aa950620ed0e00605487102c084d82c222c001698511269345603609a2b1238da72c6845807234a8a4010600120a43801815205810ac32b26c043a925d2210000517545d0a70939a43101001b71ebe403a4940a5f43405808811974b96116075678420060144fa2c3422c1238da0005383a0935fd2bc438db38221d970000a2ea89512c5beb68390520982503914c004194798b612e21c190425249606c82c3c01a0220315d21505782903422058a560f2b49562cf1080a00a0000a25d0a73032e6abc954d22948a56f0ac15e1502203172c0f8ebacf0500501b04d4660080d060012035161a11600800db8f00e07924a05006a492a2c11c4be41e85b05a954d82e910891c6d0000a25d0a70932e22a41b1d9064000ba150c6534a572db0c0e241692b6c41c03aa551b2960110334a8a481c88e0880c428259030058109b011018078ac37325bce80000a25d0a7075108781c682907e068160007e6ffdfb3fa2e61d5b42af1ea0e5490ca212dc17c82a29c0f8220310a0740198224b065c0017429c1d4a80950c0c5d618881b41808b29149091c130691489759b0a90340016985129e1c4382ac0686613d1f43ea2f0001740ea911230990c0004010090782680d08a1001804691c04a13c251a63ca629092cf0ead7d619b032c22058a563d4e284206a0e24594c0005a6144a7874152200e08020ca0c82109a0341287207412ea492a0000a25d0a7a295be24dfd8710ea130bba312345144383208401c8994a4928142d80307a1492c0d9396d98380e40e825d492546be954cb01802c084d82c31102c52b2b112cb3c3aa98000144ba14f0e929d7cade108bc00f02f274421850020ca1cc8d2d611a470f298a,
0x1000140272d65b4b816f929406a583b8773180681401448e7a41c096694958588882b23841d894000b4c492295bc2683d0f45d20016a2f82a2258c98810160316f90f1f059c5008a002008e681709c1141d0276d61040d072000b4c492de52e250a70a44b4b3c3b2e167a000ba89812ab791306e2a0a583bb9d0345f8219bd01a0140509b06a960cb9d73baa486531526c3243ca561620004aade2a0a58a60710ec00009b4c36e439b9b4800a0294d0090e4248f381a1706cc0880608e97c338c86b6c68681560c26e84691c732d602b19d09417d518ac5d2051b508242aa59678bc12c1a980a8d342ac4380a90686613d0990ec1dc4a0005a6248ba03b0e02a41da184a68658caab1101d83b8945860004917413026416b160e02a4690905500dd0c8885867a8000922e8ffc4a301584195a082f0544b88180a00acfc7d80f07a0340d0001245d30784a1bc128768840e22a48b094000b4c2887267e3ec0783d01a02580a1a0ca310003aa2e81d0490515be129c53225d27a84c87213406825002000145d51740e82496fe32188c58c70701520ed298905500dd0c888586000ba0925b62604c899052000ba0922e62a50c8886442a44a04d06c05c208c45d22108b071000b4c28ade2e4378588885622592b0793aeb3c562e9108458388940d4050002d30a2b78b9229188da1578f52ac184380f74f469cfaa48212dc0150dd546ac41f044062140eb833190a584421915291c140002e8538a80925bc5ca53cb20de2b0f4888374d9891800124b78b94d67f42a5c587b6b060c0e2196524f49602c550068202ab110ab000174125838b989959e0a00a03602e104562e910891c6d0793ae3792b1966beb0cac9b04aa950620ed22c1c4002d30a224c4a17d1320041284f1d4014050d14ac659238da03a684582cf0a4130bc8021288a40e2026be2680d04a06c024148ac5d22112c0d90ea9552a0c41da1c00c0a90e205810ac3,
0x119ec303a06f064a492a01559e0983481a4c8311238da1a02500001309a0945a1c00120f0388005a6a58a7924252b6c4d35300624d622af01c0140512624e1458d16033ae603a06f064a492a0152fc408b53153760b8bf88a000135678260d2069320c448e3686809471c04c0080239a0241e071000b4d4b14f244490940280501141d027000b4d4b04b09a1cc628285a20003504c0dc26d2c0d9058ba04520871c04c0483c0641bc3a0e4524951678260d206820b5f09a1c00c02d4aa05810ac32b26c0622471b4340388005a6a58a79741284646a80b0186a8ce073002008ff9c002e284390a715a3707f08a000b4d4b2b35ac7f89304d0d4d25c7805014a08e70bb09c9b0ce001004734e0240542000142d10981b84da581b20b1743320260241488a2d284d678260d20683c947404958cb0c448e36868071000b4d4b14f2e6fd4268015c07b0b18721f043c500b418a22827027000b4d4b12424412c140791928092b1966beb0cac9b0070105b304d4aab3c14014530250352471b4340002d35bc2284b8741c8a492a0001261c4a79737f6104c98810160316f90f1f059c5008a002008e681709c1141d0276d61040d072000b4d6f29709a004011cd112be41503e09c1141d0276d61a02203106c140eb85415eb3c4a0280280ec268384aa05c20a471b43400d072000b4d6f14e0d41106fa5a4b2d78ac9b006c32ce986a0761341c25502e1043481a04c91c6d0d0000b4d6f075128684369465d22c0680005a65441b25e5d20d80024c2e98c91403b1a25382203112cd292b0b10a099d70b3d1283104d2473d2220ac8e10702b01d8005a6248680260d20694c000450c0ca78c41fa29cf01991722800d07d35e224138001521dc0982e556701ae02b4a608d54015432220f509139a0901d872000b4c492df158e4c8405c0fa3f80f00344c038178005acb8094a9709a2a5ce8e61dcacc0219903429c5687d1fc000628b4,
0x109a9606c82c5d0228682cf05000169a962e61d0ff1264523782904c0d4821c706006c0003901301203426a581b20b17404b576ae999abc0aa109492540382283801805a9540b021586564d82cf134340150d205000169a9656e5d0a689472e0f9888920aa164078c35260704e1cd62a6ec1717f1147005d0a20e20a04d0050140008b013048135238da1a01106f8362181604a0d2000b4d4b2b75785d45ea5962800049dea29c5343a89a0aa1094925402a12d5daba560af1322cf00024ca706e56e5d4a6adb0e81c42595029e190459a1160ac07d0af0a891c6d26459e0a02a8871a40e4472924a83400a8a21741c400116026090268005a6a595babc2ea51c4a0cb1ce6300d05901e30d49ae71a4735678280864358a9bb1a00b8bf88a00004c269c0048458002d352caf0ba9474041c4e00ba1440552a29272c6845817f1140008b013048134171bb62a10c3f0440a20d8340541a4b3c132471b40a0680005a6a595b9757b61603b8134c87e81b1c04e808c6ca5806a14c4502e376c54218a61a073412116000b4d4b1750e25242884408c0d85e8680b091c6d08b03a684580d01a400169a960de0a14925402a1bc190a21741d04d0b915802c060d52321cc878f81760e80004d33851d09acf04c1a40d1942d2311238da4ac6586802b66404c0483c1141c42882812800169a9629e3491caae01e4b9cc01a000a5957abc560ad84d160690014052b333ac2d3011e3422c00239d2fc408b53153760b82e1290001344d86e59e0983481a0a4130622471b49606c8235a204c0483c0e2250680005a6a58a7925050c54dd82e1dc3982197e59e09834a471b42b068094730068648ba14470067900134000388130120f026828000b4d4b14f2444902885124ec680060e56ca48828c92045a8622471b45f98a9bb05c3b873000126134a79754061bd5e8ac022018a69e20201ec4199d13c2758011e3422c1ac30b008ab8448db,
0x13e41c00c02d4aa05810ac32b26c06802832a5a81d9da17ac482680901a014050005a6a598205173006835112096aed5d2b05785a8ca8a301a0157800a6cec54dd82e17a91c6d0d0088145678585260a01b0940e2348002d352c5d4268a301a0157800a210171cc01a0d4398771c02fe05c450000e4318268005a6a59700bd730068350e61dc9d5422a23800340280a4dc83ce39702a28596d97f1140008b013048134171bb62a10c86acf0b0a4c140d0000b4d4b17528e1c4ddb150861f9678585260a06802e2fe2280001309a700121160e200169a962ea52c4a275508a88cca6e41e71cb815142cb70bf88a730068350e61dc0b8ddb150861f9678585260a06800022c04c1204d000b4d4b17540652c388753609546ca580440cd2a2920caa000698c03418c450e7196110188360a07404d0d000a028690005a6a59250750b0a0006a93038951490650aac143188a1ce32c220df06c4302c0bd1343400280a1a41c4002d352cadc353153760b8bf88a3806548906a0b20340280a5262e85101500004c2681c4a8a48438d01bc348e682417a1c967828000b4d4b2b70e81c42ca930aa2e85101c1381c4220515d24304a00d00a0280001309a1a9580fa15e161238da1a0b3c140d239a0905e872000b4d4b2b70e92b86f0e61dc0b82ca930aa100ddb1508643400093c1c4a82694e56eaf4baa1e0e2892571471281105303672c6845810d086c54dd8400d4b3c328945249500e0700300b52a816042b0cac9b01a00a0690005a6a595b97417a110bd8360a074047039000b4ca714c5fc1d432a540381c00c02d4aa05810ac32b26c0682920722382203106c140e809417a348328005a6a595babc0d48283500009a3641630955c06803a49090e6c01b4900a028a91a11601541d8de410e38098605d2024078c3084a492a01c0e006016a5502c085619593603405eacf0501c8002d352cadd5e0740ca1482606a0001c809865,
0x1566fd81baf907a389afa550b61c00e01802c6c0680375866e82c0005a65d15bbfa18c000568a701603081a0847850062873002008e682f18c7802681a626634200705c82f5af9b04aa6592b12f48e3682990b0e825c682e55ccb0d4b38e0c00d9232d10260242604b2a07515802206a62dc48580a41542107211400169c002e98395b94c0121c57d2fe1423f43eb896e45357882003628c000ad14e02c0627d114a54d13250062a82c1cd4108f0ce0095a2284390005a78395b94c012acd242245b4b58b82bcbd4318008020fa8c8e58fd14e78006a900b016cd80d0034e381d0270002885d00b0189f44503d2947350423c338b4450872000b4f192b75b4b59fa3fb2e22f4262901147343906008412cd714f3a662c292581b24ac5406470a0d8d08b00e2a492a2c11c4be41e85b0b08a5619590306c0680005a65d3192b7298a3d5704d098a40451cd0e4180048420966b8a79d33161485406470a0d8d08b00e2a492a2c11c4145192581b272c352770080681001b71ebe41e8580b6bc0d91c80e01002681802c084d8180376c54680005a6c14ba60e56c2503291e48e3696781d70a0d8d08b01a000169afe298ab8380713c45340880613c275803580204b84199d0018395b02c526abc352cf2e84d0be03516a00182a9851e0257d14d0a2b3cba2f003c4d0be1661d60d45a8510121f0c124d64e9606c9cb45220cce81023050c0431a5dc60dc58c36b09dc2c004034600ddb150306c0680005a6c14ba60e56caf026ac14a8a483291e48e3696781d3422c026b8506c3897c85b0b08a5619590306c0680005a65d3192b3bd4ab94794c0a2000098ad14e130259ae29e74cc58521402e42c80d4882a0321a11600fc4d8354b036495a295865640c1b01a0734390005a65d3192b3bd4ab947bce0e213474b256a600c930c92c067406805014e600d06a0801c00c02d4aa058109b03006ed8a8511a0134002d352c16167858,
0x15a6c14258540dc130622471b426d6786d0be3794925402a2401001b71ebe42891522801c0f24940a00c17a581b208c7e8a73c02e45001a380024140720fa6bc2c08904e1001b9a11603402a0005a6c1425ab70ca1448a9144b0364118fd14e7805c8a00347003907d35e110fd19f2ec0d86226406e2400482804006dc7af900e07924a0511209c2c00305e101238da1a000169b05096adc38854002008e684e08a09c0017f6f204c048281141c8171bb62a3401b8005a6c1494040002008f684e08a09c0017f05e035bc8130482283902e376c5468037000b4d82e0f0501c01481807a034140160426c0c01bb62a340002d360a5d01b8d9058781149801ee7185b01a4b00dc201bb62aa2c2a07412ea492a0c6128564d82cf04c3802c2471b41945e8d0000b4d82974c1c0a0039152285f09a01e4928143301d3422c0680280060a8002d360a534378651a673026b8959a30c4199d010010830981ae3902d06b034d741f9b01a06bc2c0b506a0a8002d3c1cfeca6abc2e6be838837016030538ad0002404f8052068211e14039ae38300365a204c0484c096540ea0524b0364161e05600e44ba5709a34ce62cd0f620cce8080084182c0981ae1683581a0aa10850a924a8c01b2806452100380f706e194d38c6128084d8180376c5468072000b4d82974c1c5305e8de1a400169b055fc53016abc0e02849b8fc02400cae975000020820ff3ae772f504d5e00781e9c80010000417106ebe41e8e217a0c8378740981b84d8c448e3682d8700804a89a2cf0da17cd08b01bc2852c0d906e78026809712069492541ee69c630940426c0c01bb62a3402c0005a6c14ba60e2980243284408c0d9cb08b03a684580d059e194002d35fc5303814e1bc4d0952cf1e0001828705780b4a78d23722e80580c5be43c7c16714033c0080239a1c82704507409c002d3c64add49ada0962403802c03072c2c0900426c0682c333000169974,
0x10dc130622471b426d6786d0be0694925402a9606c8231fa29c7080d3801f4d7af905e2241380022c04c120540b0684580d0000b4c94aaf5b65d43804d59e1b42f9a11602b00d1af5f2d757894d1da0440309e13ac01ac04d050a492a0154b0364118ad14e3842c00d05e700121161a00016992955eb6cba87009a1507c9a116091c6d0d007c378002d3566bf8382d75f4a3d4614e03412d5daba666af01905510e2686f01a48e368680005a77a957adb56ebf8382d75f40b42686f0643103a2cf1e000181adb56ebf83802d29e0680d82009a0480195d2ea34ce6139010010069060bc1682a01a000a5ef52af5243b40d8206ca0198038f5f2d740680052f7a957a920580698481a000a5804904578ac875a770340014b90656c0b4751e00340014be0e55eac870b9d03400016296578ac86bab30340008302d564a38693980340014b2b657841061a9a034003190505bca5d6dad717a7b80d00013053ef5ab355c1d5eb8a96b4068001742ee1d31914c5b42851981a0004b16f8515b40244a2970340016dad2514a5d6f2b7094229b881a000beca52979541d0a4302102dac0d00009c1416f04a52e1adb181a000abd5b1dc8bc1a57901a0000a8eb0261ff1a832aef034003190505bd838269010b81ac0d00005ae4c2a18c034002592270a62040d00091c80c2892c034000b9bfe0801a40d00029ef681b81b0401a9b2806600e3d7c82f6ba9dc2c00401e4b80d0005a64a557adb56c0a16786d0be1c4d08b02684a8730ee3803794925402a40067820036c945505172600d1300e5e0078179080b89606c8231520b8ddb15080160000720260241405406e340328005a6c14290440a60d4cf85172600d1300e5e0078179080b85d81b0c40981492c0d90462a4171bb62a1002c0000e404c048280a80dd238da1a000169b050e21941001b71ebe4352770081940d0b9140700048280e401c0f24940a224138580060bc20000,
0x11f0820b38bb0001c83601304e0bc2c00300a27c002d35240240580c0122e4350ea0b00100792e356289040f82ce2ec000720d804c1382f000b4d5b293064734f607200258c2684e08a0e8002d37560bc220a60fc434bf0002a05315ebdc0500444f09d000778eb1dc8be09008a3a13c274a58690840d83e028000b4d6d813064090622471b43781501313e014142924a8340178005a6b6d5b83618c054002d35b6addfd02f18c0540d0580849506829205e00169adbbd40a025950574ccc6f0c448e368681d50641541401a0263b42c042000b4d6ddea5fc0bc4d0de10e091238da1a000169dea56ebf8384af0503a80206a01a3b40029755f7a95b01a64a00c0281b0402a82c2f013ebd4868c44c8cbc1f8f72b26c0e301a48e3681b0430a40a1492541a00bc002d35b6ab8212f900a27c0d0e26be9542da2902ab0cdd0183603402c0005a6b6d573fa05e12d5daba666af01908723c91c6d0a80ae684580d059e0e47a81a0e200169adb55c1c17f028096aed5d3335780c8438a80aeb3c4d02a23c684582471b41c409a924a8130d80d0000b4d6daae526068220a606c42c5b10d0861494c03912e0c8210005a6b6d49afe0e204c220a606c42c5b09721a10c290c4064108142924a8130d810019e0800db8f5f201c0f24940a2245d858006000098a0172068e000901a0bc392471b4340002d3252135148155866e80c165000fcd572935b6fe8260cf04006dc7af900e07924a050cc0740190006421c8f04b576ae999abc15015cd08b059e098700580e291c6d0d000004c500b90347000480d05e1c8002d32521c17f0280d43a802090012034000720d84006784c1da160178005a64a55781a1343782108704891c6d2920c00d80480d05e950680c60340a0002d3252abd6d84c59e0981b86f0e81080030356ebfa5794f0482d87685805e25d4925402a110530360fc4354c157086149320d009a0016992955eb6cba81a,
0x1236c280bb790267341380052caf4258505c04a16f82e1320b9559e84a6000492e112a1410e98f3d617576a385d6c7c092cc2be06d2580052600c0f120180025589a100132c4c81c1d2c95a99260b4c8d5912a2aec549b28803891c6201e006898070a90e8134d09651382e0d981100c11d2f867044960cbb5b6342343d2561621552d132076300442fc04e97828058012d602b19d01e2ac002b752732d6d2ae130178729cd04e5e0002f755c5d44a970256135c99d22d03f46e04c7280046711b61433cdc84d664000e0817026e40011320120015ba935b4ab84c1755a8b595eadf00c38224a972541682d1870a42e8d580056ea4c28122914134e002709a000910503fc7e9012000b4da1578f5072a48651096e00a86e86d3420f8220313a0030198224b065c004cb5b41d4a52285c0254a705505610c779d54a62204c85a5862902a892000add572935b41d44c2290a011018b841c4be41e82d4aac90282593a02381ca924a85951481f012060d800055ca4c3a97629c24c2d088194a49139a15f8cc41386201212d748005b4a4d5bccb55c1d02c00102e734e002766a70894a6f000b81013b80a867110027000140fd8523e202c0100102e7353602700080101050250488ff1fa09a02c0118840c6b400200405240260440623d0281d0196bfcc50002981d4a72295a810d6785734210c002b75272983a4cb0969797480045054406120180025588881941094900c0da190d080056ea4e5307199610d6025403e024d80009a61d04984203e024ac0881322c0004ca1300d8443164f40014b8922e20c8222244ba5d000009444880a314e2a01d41784408c9c00490b16c22c3207412e0015ba935ef2997f0710180301380040a008010270004b40b8170260031982710a0240004f0260d836072026001698090160300b8ba0646ac048a24103e0b38bb00009c178005a6138282da06c0800db8f5f201d24a0558e0300b8ed,
0x104e14044058000a582804d5be24807a611f84e4040043f24f02e3006ca01806b240902c8049b00dc1bc999d12983fd209db14a02c010bf1a81481800102e734e00270a22541284f0920000986c01e6406612d69a0389b820036078f59fb344000018db0a0b78388a11781c1560344f423c3f9e81ec660138005b4b58a60990de0dceb83e0d00014b28c5bc534078441be2f8132471b4968778fa19639c318a4312c902a9a10e00602d84816405810ac30c40ec600360b007c049b001e078ed8a53203303782700000c6d8500961b06b8d20080340280a14e3f46e00119c6e45d06c05c0550c823550264260d515c46d850170e6734138b418a14044058000a49472960a012d6f89201e3240792e18600149296578ad83610a62010c222243ac9752189a0660892c237600d940300d648290298140aa120591a106cd992a862076ad00f8093601b8361db14a6406612d69a0389b820036078f59fb3447341380000636c2804b5bc1bcbeae9082b000f80936022c3206a000a297b8932e72983a05529c3c1ae8554308658caab0800e0069eb3f66892d06a3420d8240b20ec25815a534ac2c570ab4012264c80cc110000018db5bc2604906e0c40242bacf2a48d8002f75141c03a06a10c3cc3504a360564508bc0e0ab01a1984f423c3f9e80b409c1f26706e1640029251ca594612a096b784c86c42a209b98a10d0c8813ade0b0a59678bc2022dcf50705580d0cc27a11e1fcf405a000a394b04b132f6c2c9930a21659f053028c056101902e334430a104e0f8eb800c1ca309504b5bc5c8ba1770e84a0a706a38009c3b813000b69702965beb58281290d20040b9781121382283a000a29573ab0c0dcc4e1ba04e3d8cc00051c12c4c9750b40ed610276d42f0382ac0689e84787f3d0244f51980002656f85829c479239e9070968902cf03ae143b09605694d2b0b15c20014b2ae12a5c0b92f74985d56f0551cc1306a8ae,
0x10e8120a60171664c4719e84024548a007092840e497139a09c4309c3741200001303cd4c74b2500601405015000b794b0990e81401281e6a63a59280300a0280a8000260940cab13505c4382ac0686613d08f0fe7a0002de52c2643a0502e8120288956ac09c04800516b782804d03cb3c9a17c22a4500380a09231c6eb531d2c940182a02a0014b2f60e8c14a68190a264c0c8cd4d8148e88d829805c7998f3460480193e2d605403a496900140501e092734430a10e0ab01a1984f423c3f9e804e0016f2961321d0281740965301291d104dcc508705580d0cc27a11e1fcf432204eb3c6403308837d7490c06e1654b00052c2643a1740965314701e5884dc0700512601cc90cc014124002961b6055aa0044d0ca17bb1d5d41750d953024b19392a551caa4f19ca02201823b5b634235ac05633ad100696c072a48650670880c44b02b4a62652d03e362d5c3d2561620cc1125832e220d83241da645622af01cc942439b0060144f81e04a0242c04f02a0000184970a19832062012548908ed322b115780e64aba4351a106c1602784873600c0289f03c094000030e80542203112c0ad29a5a59cad00e86d0660892c19723c6841b2473d20e04c8790f41252b0b11106c1920ed322b115780e64a121cd80300a27c0f025012054000035bc13dc28660c8188049522423b4c8ac455e03992ae90d46841b015090e6c0180513e07812800006b783a04930a424700a16e609c4108152cdbd250bc7322dcf53015841c1560343309e84787f3d01698e2030ba86ca981258c1ac098ec0c03b404991588abc2439b01cc940180513e078129ba00000d6f09902a4ec008171121382283a6ba1807600901a7acfd9a20902c80a80000636c128441be2f8132471b4968778fa19639c318a4312c902a9a10e00602d84816405810ac30c40ec600360b007c049b001e640660000261b03882700000c6d85002a1a40aa19046aa04c97f,
0x10e0ab01a1984f423c3f9e81780003a9741320782b8625f009d74af9054b3c9104016a6bc330e0048960cbb96524328021a106c3452b0b148e7a5328380340715a00903c0016f07404ab3c2b862012a601a89b1c20f1c284408cba4002970e8bdd7d146294f3ca60240c402432298532ba56781d000a5c3a2f712a519e70044523b4152c31ee7185b0045d2e584ba92084191678570c40ec139a106cb00049b01320014b874130930ba01a07acbc208991ee069c28740881184580052e5404c1747f652838bd679e530020bd04e4100e09c3743d8cc004000b783a09903c404700a159e79c490100946c0ac882102a59b781c494e645b9ea64409d748613741c1560343309e84787f3d00016f0741325d0020e12f07fc008170fa6bc020782aa1382283a1d80245e8270380016f60e5aeb6c0801a0c00146088a012070002de5b6eac2528a008834881c01b65300b8862900e5492540320fcd81cd2502cc988432e80bd219d6010d992a89900004c0f35310829029814076d0d5a009008309ab8071d2c9401805014054248270200016f2960384283c03000205d648224b03643a9c50800003a8932e6abc9504b248498a8bfa0321d4d80401b2960110334a8a481c88e0001d44997328e020620620ae1102301d59e1d974b96524328d08365c23452b0b148e7a532ab40120101c008000b794b074020110232e972ca482106815e051238da11619020acf0ae1881dab404e6841b0805800244c804000b794b0742e8020142700128447401c62835c7809b4a0a58eb96f412d4553b123b4724b8a654a61c1560343309e84787f3d02f0240005bca584c804066474411553fe6d492808008260f086521c090033586000403d88333aa582224a6dee645b9ea0be5e063acf4a4a2527ada1868c0f30a10323a00e31a01a0140513b00205c5a11a09c1141d0ec012c8813ae93505c4382ac0686613d08f0fe7a082025000b794b099,
0x1000f700c839032010003d6030a940c004000f500a82202a010003d20241e809004000f400f86d02c010003cf03a9680400400052c0481d0420003a0040ae18804af804e07000af9054b3c1a8b535e1980201002c03c0f8150001d0a301d59e074458160f2230090000e851c1082402ae580c804020058078000e8530a301f12c078090002a20718a81c000c140d2920340017f81951c064002fd0309600c0005f60552b015000be40902b024004002d503c4d8078009b20706500f00134c0d2a901e0026881932e03c004cf0302c40780099a0552980f000fd40908801a0200009401e0c80800d0005c4029b000a0004980d4f00240c801000b6c05132010024008005c201c0f809002001f980573832c7386307609c1b8be018099238da13206808008032000ba001002338dc8ba1863707e8a71d628c0682e0983545711b6147341386926408d5400001ecc80982b4a6220d801f0102500b80c4f00240c81200e3a59280300a0280a849000a58080441be2f8132471b4968778fa19639c3180c0760641385f4520400c02d4aa6c04c8080da0580e00052c5d0090d627e048af8200963900a1d85d2e5949042116190208354b0364162e801820160099010b3c2b8620120ec0c82702c01c74b25006014050150920014b1740e80706000902800126819342050002f602c0d804000994051618080005dc080580180004c8080880c44b02b4a69696701d0da6841b07a4ac2c4198224b065c1b82648e7a532ab40120201c01404a0016f00c17a09c8201c1386e87b1980280016f09901042808148072a492a01939a09c940b326210c77abf1489700606b0263c4112581b20b07081c0528a438018010058109b05862640f0250500016f1740283897c83d038e105225c04ab0c1405b3602653d0005bc5d0b88081b272dcf8080426c165ac34b49601103373829029814076ad004827038099238da132078128005bc5d0a8028,
0xb680000080280400c00000370000004018001b401957800002000d98021ea06001000524014848120040014700407c07c0100051800c6e81d00400145801054008005eb000e4c8430a664d6453afd4e40545d054236000e08170181340b00f00a04c7702200e0780680113e178b601401400d1300e152020338120be0742201a038024108040300400014c004e6c018a9036080a98b8366044030474be19c0935b6342340fb580783c17809f0bc5b0020180280282f81d010748058021cc4a80c84403407004821310818d68002992401108e030000a38212f60600014903455c0d004]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_5 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_5) (List.range (2 ^ 3))

def c_Kw_5 : List Nat := [
0x1cd80000000304908b22b003359c2b7000005962a9bc000000000000000001f86d711c30026e7d9f5ad800195c27d2b54d9c17cc007010fcd1f2ad33300000651bf001f1cc800cc7305912264eb3cbeb200000cba6d0032d00000cb000648f57c000caeb1ca8009b26b0022900000ca400345219a9be4d6289a7286f5343d148480004396347e27ac00051d3358a6889b276451e99dbc7bc00abeae00000ab726585bb6ea2599800996acc9400aaf24893236418f63800c8b21c80006e5ee0000088f1fc7800aa9ed0000000000000007b2a9aa000c771cc6c00a9e22c68000004c3410d1f40051800c6718c5c000f40033c2fc5864a998d00000000000a800300266e025c54de3cc333c8000018c04d8b1031462aa512c630000000189581eb4c80000000000001280000089050ce176a48866418854a8c002fc003748898ea2002a10000023c000f0004302e880a8a81ea29ccd298000026242c87428b357d5e424007a4001f14587cf10021e47400874001d51c184b26dd5d00000c4e1c3c0492f88e1ed31984000026097f12c47100025e51000c3db64205c370742f61b62000c380036f0dc31b5c2c00868007a29f41d431805316cb1168bc6d30a09d8707418080004c0004192f570a56cf0956db22ed1b218a44165d97085508ba26c3f3bc000025bc225a79d8696400000da504731491a2680096000a7a9d6c5e63ba9c95e5628d5a288a141307c18ed61584364004bb054643e40e9b6c29a144ec1b255794eb140cc28000c10008661860e99a608d210b92e00000000c0e5460a53606973a9af3a400c0a96c040085de46000032e16267005fc6b1640094aff85651329e310c00bfa952dc007897e5f650408220646a0c829008080381206c0b01804,
0x1de0000000000377ddb75dd00091800001a84fb73000003f000001db00000001da27c3a00000550000000054c9e000c700000358824a00000000a1000001a73ef720000000097dc4002bc795dc000024500000dc00000000911763e8000024300000001151e2423e40054a41319a6259752bb6f000e839ce65453d3146700000394ad11dd9354d4b7c660013c13c58390f823000a0c00dba0b4ef6d7636cdac46da93a49c9575cf715da500000da5a449adeda1d6310e3001a320471a08ac07925d9c1cd997425080902dd0d20a68adc82550a04e25cc3034c00a023f53e085c9715c01a81e066854e6813930e7f75765d90008fb63b6e7e9f42dd8a058f5245bd3824d14000008f2dab6761b614d67cf69f20448d9e675371149280ce10036005c397535f2475ed75d35b8ab5327b748c2b5f5cb5a023811352d6d52870d6dd17416cd696b2ab59000000027a73f58b563bd5c6fb523a67239b4e38276d2b4756d5400b4279003548dc2466c8bb3c00d4c007385f0008a002ce0400d000000a1cd8d8005a800b3400d484e8d59a002ccd4678b2f5073023526cab274f002c81de019dc000000000000000008004d72f4eb1c00001ff5a4d29dac60034dd3000b1400000386663400000000007f8008cf4b729fd000000000072568660009d512001c800000d2b49002c4d20009d0b5001970000000000d1c00d180015ac337c000000000000d1632b080065b44d0c00000000000000000000001bac1656730000000000b0000afc00afa3100230d0b4100000d033f00000af5118bc760033e000007f1fb59c0044055af33daeeba8bb3c000002d0a98b5fa000000033b000001fc9c7e566002b9ceb39000001105e7e1c79ca7171ab8000007ddc5ce33700000,
0x1000000000000000000000000000000000000000000000000000000000000be6f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b300000000000000000000000000000000000000000000000000001ae785ad000000000000000ecaf7ec40000000000000000000000000004617c000000000000000ec292ebc0000000000000000000000000006b0000000000000002f6003aeeb7ac00000eac00ea8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd5170000000000000000000000000003a900000400000000000000a4400ea2f4e9c00a4000000372624f000ff3f8b01e8720d80000083a3ef35ed2d45800001e050214e9800003a50024e9364c003a4e8c0077c00002f284fa207e12000000000000000000000002c566f1e87a0e7f9e002f000000bbf9d00000002eee70000039be6800e6798003970000000000000000000092d2ca3aedbb3966ae4a8468dbaeeaba795ba3940039300392e440000000000000028ce428b926104ad584aa0f6a97a5e5574a6e700000000000020ea2a0da278f5e2e655a0c5540000000002e592247779dd772e4a22870eee30aee2360d7e393f1a6e1044c91a0b60584810b8da180c0578ce2f8a00000e2788e1f8600000e142101431000c80d40f00c0a001a93f407004090028510784e0c0000000000000000000382000000000000000e04000000000000e00000037f00000df800df40000000002e0df0000037b00000de800000000000000379,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef3bb0000000000000000000000000eebb90000000000000000000000000000000000000101bf6fca5000003b80000000000ede93bec000000000000000000000000000000000000000000edbb5be80000000]

noncomputable def c_K_5 : List Nat := unpack 10 c_Kw_5

def c_Sw_5 : List Nat := [
0x100183959ab705809dc001a1c416542925432158c38005ecbe17d947680989a028e488dd0004cd1325cdbfaef77884418b690005d91314e2d45b0b7170c1c4a9011726fc069429a203a0003a4a679cbdd9181149cd904083f0de32dbb09e0c62401eb780000b48097364406191b2231e638c680051517dbe8074a4a58749ae1d000145387660a7c7cb73062da44128e2f44b08a8005165d92124448c929260996523d48180100883d071782500293da3e6604dd94800c64b5d6e2d23f6dec108643e64d4e01f20008114cabd920b8c0d2135c6a14231b60520e5bb8561782204b375056ef1710002ee52d2781a74a93d428e543a0f07db781164c0c58c66ec0adde2e20005dca4b7a0340d9429254322f9223740ac61c440966ea0adde2e20005dca3b700164f80f12b6f840570b3a104b8d27b3906c0adde2e2000930bba286b402c0a2e003ca35be0004985d1142256740a143b955d4b9dc9391720df00007443ece40d03650a2b19c829072ddc7b26f110259ba82b778b8800177446b8c0d03650a3999d03c1f6de07bab7316319bb02b778b880017744293d27b702b0bc1d039f73ce75de3a16f8001272e270edf00022b5c2e19be0002a6a1dc2b7c0001cd428316d2a1c1d02a1ae1844b37525845408b6434ed69bc9143f693db82e350cb8970814016a15bdb7a6e60032bb7c062da543aee5dae69cc3bc0c4319bb1156f4045b21a72cede48a1fa6e60032ba456f6259510316d2a1dce39b732e5dcb3bc6ea045b21a732ede48a1666e60032ba436f4b8527b705c6a19711c82ce65c0a00b50a0032bcd86b4e09ad000652de5c0b5a000c99bc3806b4001923776fed68003236ecdf5ad000642b7d6fb5a000c7dbab796b40018e3746eed680031a6e6e2dde0004a2dc1c53bc0005e5b4b897780004bb64706ef0005206b4de8e5040028dcdbc2df6e0e21bdb69708df1b20346fcd687e00b50ae31bb3756e80033dbbc,
0x150a3950f2cc37078c2b0733fc7ac01998596888348063ba0dcbeb200200003a2fb6045354a28a1ba9b9c213e454300e313b11a1d82c26e4527e04da2c1cc069428560e65a0210236607f4be003424b15a58b63861b0002275fe1d17b2f85f6c018122929a1416e2d25aeb51461b21b6c841b97c3b6034002463b8002f528a366c800680048e788ffa120068d4b49ed58e7b0005ea51ea59499b236ac690021401a001231dc006b15a631a3fca9c005ea51ea31489b363e1a590b2063e000dc448680488681421c40a14392b6f8d74051371e8d71a021a6d41e96f3875781d55ea2f584379399964e871d60194104b881082025455c94801008cd1c1b82314319bb0ce1f6de1c28301b8911ba0976f60e85f8396ee42c7cb7319a259ba80013289cbab8804208145b8f514920006320a07e895b3466836d1593f050a1c95b7c20e001139460eaf48a414a566d709c121014a481082025455c94801008400219c67084f9aea6e3467e05622c1cc08d9805f0e070c4002850e4acdb04643a3940d2856b8dec1a1aa6f8d01c1b8270a684002275a4b516dadc5bc1416baf65f0bfd803025f61d1c39371e80281829204208095157252004021001808a895b7c0164f8002270a0b5cfd12424c488a6ab26ba01c011e411a13ca48eb5ac409aeb8427c8a87b1c61ee9b9149f81368b054386050a1c95b7c1781589808b00089d692d45b8b78281fa5febeca312424c488a706f6b88340c00e2c2898b6a2540201c0105007a2a8358df00ad71c0000c1cacd5bab0570ae8163840020108012b6f802c9f38400089c281fa2484989106f29a8a1c300a5b03b4490990001396a0505ae48dc282176eed895b7c25455c9480b27c001138503f41bca6a28252e100514e10a2482880009cb70282d724ee0c0514f1483081f00009cb6d6f05024ae080c00e71c5dc0060e058758ee1037028340c00e3728dcdd9ee2d401c0108313832c4f8a9,
0x155ca29471296b8929be1015c2709369f53e82ad9c82850e5082905a1601640e81a50ad70006325eebe57f2ae5144a5462d75f41d18705234470814287354df080ae16b0714272b66721e82ba1a5f23009330e128003192f75fcab9451295aebe83a0716b80a143a495d2df000074290540a514644ad60088976c82040937613c0b9bc0005b61456f17569a0c5b493128a4f5bc8530f0dd4248fa5be0015aa992e85d8b70956980446318a6ecd909e8cf6f21dc16b73000b69692e12ead2c05205270000273b20a12296db4923a7404f81801c550038025928988f16d2300f4551bf41001404b800283d1020722d0108019693da414a792140a08d980a233a3409100a1842e57200802a160f60210404a8ab92941c0d0d0800252020280db5a4b6d6f2d736ad0c0c00e41aa200060e058760ed1055928340c00e44a804038020d637c0060e0580a4801023b07695c2c7006b256380000c021b5442526b90348065c891d23000bd40206fb420d2018f5b4d3d8b242c0030105a0211db0017a80428f52636da08ff21a5b4038021904b48c03d1546fd401056167700a8005b8b789480840612d47a930523758a8073c813ca4a17304d600010656ea4d5a82d626028ce8a206e5f4490723fe7880680062a684bf9cc626002f52d25b6b78282d75b24a404b21014674510373c23085c9cb2fc000272d25b6140948091bec552ca00428034002163c609d3e80a34253c82800bd4b78282d92520254bb136847a9a1882062da4c436b034a1472a835bec69793492f4afc962c322aaf808b6415cdd4ec9115c4de00060e0e8a5dea3db99ec0947384546259bab1318cdd9a0b7f51c6dc1cb7762a3edbc24e0018384c9736340340017e396bc50900346a5a4dc1fe3d61a40331a0017a947a9352c6c985ae406e7843480648e0340026e0c011990b0b24ac800805f0e0000a68745f6c097faf65f0c01148505b8b496bad444e1c56281a,
0x1202b852512b51abb175b7c6720003a1514a840570a4a256a35762eb6f8d64368ae6ea1546ab765c4ce52a000c64ae04ab01606a3c28ada5b8b79261747180a14391b1b62503d0572b83908e0e7150069428d413607800632570be97f301606a3d6e2de4985d03a1506b2e28328551aadd85e0450da2b9baae20ba0787f000c6425428ada4985d03aa5400e951d1ba2718998c835971c32c4f80071ea4d5a2b604ee3c03a885ca6a12a0cb13e001c79d771c8300c00e00ee04d425419627c0038f3b4770161d671801cf204f000a4c830fe200e398180760613cb5a173047380010656cad1488295e40c5b4b1a5e45e89611500091b07248488908ba176132e2c009050660b8ed3780a20b0098786ea0444bb640004b0492979ac4a8289222485d5c3a7111a4fc1428770e4c1300000ea541eb94a95ce29510c3220451b98ad222765bc2e20001d5eb94d51e24dc49f709077c000757af2b8a7b876162350f32002017c003d779cf694794d54429c8302850e1cc5e0316d20ac7cb73778b8931861198a880015028c521e99747e6f39fba8e6f6c2c7506f07e49c968900c6279bc0070041406082413addd911815a2a84bab74062da4f48a619829402809028229be9cd660da815bbc5c41ddb98116f6d906ab76640054001290a25d1454d351edac0d03650a2003e8f52b20ec7cb731ec23d3e1406b4561de088062da58d01454adad900151f6de0308966ea4b118915582000948512e8a2a69a8f132dec0d03650a39859a0925c0f07db781ec23d3e1406b4561de088062da58d014548c2c0a8c66ec1844b3750004a428974364a3c4c96a2d8a59b58316d229cf48a6198294002ae2e85d9453f36d401c1e8aa302b3c00106204ac0822ba052d75c205b090368d20740cc2d0a93770f62b4889d96f00a1438fe0e62f09806530e1158700b220451b9a30486a74898872eadd0369760260b0393755c400028975126bfb0702c,
0x1c1c0b07f1d63b07712cb032047447596c71e0157611b234348a20e71500cc8291170e275859dc01a001a134102a1c4390b9032048408095e4008778570aa355bb25e274654d32593a857c7d2df0020101d0d920e250368ae050a1d2a34f1c8069428d41362d0a98256eeb88160130f0dd40060e0e88a4a51462904889212612a144baadc64a034350220841300180859ad000310918a8c8d3b797202c4002f423a2f42b8551aa7406588c170040780e7150444ed02e0664bc5503d64adb00280970036442019024205bb0790020101d0721b6250368ae05804c3c3756f0b880060e4524889212612a144ba8717b2535a780d42ad3cbfb51000a54700de52e00dc800700423041a397200030728e058acc148fe200c9403802418061929b9702994dd000c1ca38160fe20118dc801801c6e8dca3916e6ece809f00a025c0154001839472b7058acc7fb6c3748e45b81801c550038025928988f16d2302a80060e51c0b159829200ae99c35866ec417583a132144160130f028c69254202b859c2b651a1b45737516854c12b775c4ce40060e0a25d44aadc0e88a17c9655f22743011a1a82d0a98256ee069428941b61c8008042000a1439aa6f8c419baeb0742642882c0261e0518d24a81b4573755c4003070512ea2556e07445089d9c001776bedda000c64488931242a08a0a4b370020117e3b50018c8911262485411414b620c0c811d11d65b1c78055d82c4fc93c222e1d859dc01a001a13410201c4390095e4008fb8e317a2e42a8d566edb18819534cb892c9d42be3e96f8010084001d05107c064090816ec264160130f0dd40060e0a25d44a8922a08a11386f7b2ae4a6af900e6bc8c03d1201ac6080020cae54aabb05abb000bba526be4006322444989215045051d7582850e951082e8726df0ae0d321069516a3234ede40d28509c7142a8d56ecb88000956021d111ab6034a14932b61a8ce0002fa6021d110a8d,
0x150e46c5e87a1c65706991c1880694284e0860786f2cc0162d0a9b7736e444ed0633a2408039e409ee3c988fa5be0fc408b85a4580260420300387994723ea90010220b0de12a3000da2b82e0316d20ac4b3bc54a1c54a8f20a61e1ba8f10aa355bb2e200014413bfcc1c0246d8956020a1438fe0b62bc5e045260980328000a20257d2fe5641d58001a50a1382193c1500792a000c64bf8ba3035b69316f0745cae301995b32c0bc428010082101f0ee0329cd710000a38c89428f12ac04ba2b6570c0d6d2cc70036442019024205bb0790020101d0511463485f89905804c3c37500014413bfcc1c4a04a97554ae3d818d83060e18e9311f4b7c1f8816ec0c5b482b12cef1712951e414c3c3751e200013bfc20ca4c4ac6d2e8a90068c90d4088c48816ec108262200f0dd4018086d8c500634000ca7c000d728a4f5bc811560d904eb77000ff0b8a9501ac054ab00000381b829f702b940060e05877081a6361698c4b375548319bb2a51f6de1900d753e3e5b98002e22655801112c98cff1eb6ead909e9456a00501c1bc2480980634052ade44eab02944c8fe97d69a0645c8760d40cc82acc3701a4031dd3c600cccb6c02addc000515ba77413b95528ab8949b2010375c881a06ca145607e0522542a35a2b0ef025a456f20c5b4b1a0c4319bb0116c8c747909d6ee3c4002ddc1caf5701747f85c1a80316d20ac4b3bc5c41f09eb790a61e1ba80057a5d0b516e2e02558e8316d20906e84a102dd8190491f4b7c08b640eeda8158396eeef171373000a51572b85145d1feab05603d08ba4c0001449560e206ac892acb3ba8d034806444c756580d0003284c3500017a802a946d83d04e0835609308b80100802c5d085208003071dd20609c2892a768a55a8b0b20ac805119e05a1ddb980110a0bc1289d6ee2901982e13cde07691310e5d5ba01112ed900012cbd4a4c2892a51e250bab4f51206007007004e0400100,
0x12ca6dc18b6954a1c54a8f20a61e0788d4034a15c08004a8e4c2ab8c32a6996fab651a1b45737516854c08b926c8275bbae2672e000a0000a209dfe5ea0121d0bb3970022104282f1360f8770190860002892c250ada58cae452e58068ca09a2c43502217a0a14387a2b8000700091b4540a73d928cf5982007004c10e88633b44446211c6f03a4d70e839a29d2111003a1657137300009f0729612a5cc3794772a0346484c1b62503502217a0a14387a0ae974a193a000380048da2a05397f2fa5f81c5c080100802d2d1311f4798ea1f6414654d32df07c3b80c84309c155c601a50a34c8d9b7062da55287152a3c8298786ea3c45a153022e48343816c8275bbae2202b84d5249420a31be33900014413bfcbd40243a14f72618863376062da44bb1a5603c8788000a2ff307176132e4818b6912ec694a8f22588c408b641aadd84eb771e200028bfcc1c5da69b8c0026c43a0461423d43e8801463483f0ac364824598e60783edbc01a50a1582da8e090c500200b0d01c41483b1f2dccc58c66ec2204b375056b89ad158778000288277f97a80487429e5ddc08013621d02309a2de1749d8a31a41f8561031ea1f44001a50a22c80ae13549250828c6f8ce4000512584a03a14f600bd97fbd66280350b1e30003806d36e602174b789a628010058710441601d8f96e60a49d81a50a22d8782850e95106a00428730bf8360783edbc06d110259baae249ede9b818b6b4561de0316d225d8d2951e418863376022d918089d6ee3c40005104eff3070091b6e014738109000013e0e52e1d17db0229ef5d87949152e000060e04eacd5ba8e51cc3d0f000c1ca414b87460533ca6a0d23052c8687b1ca069428560b601c0120d4b2525c71bb2d432c4f8a909000013e0e52e1d17db027aeac8a7b810026c43a046050a1d2a0bd1463483f0ac2063d43e880034a14458000a24b09429328c520a52ff0e8bd98022924cf598a028,
0x10026c4508f50fa200518d20fc2b0d9209166398380000a209cef12c2a0bd98114629052980229726758ec2b80e2b243480654c885198030107f4be159002954508a31a41f8561031ea1f4401db01a001a10ff5921ace68e8034a15ce0041ac9504e0b700014413dea0101d15e9045f6bd97eb0528c520a53005fe8a47fa7c2801cc142870b61593e08f1ec004d989a2de1747b81703e4902a0950001449615057abed7eb0528c520a52ff452ac837b9c0026cc131333a64902a0951345bc2e8f730a9613f1c43ae06942ac90083592a0504c6734748000a209f0707457a0b17daf65fac14a3148294c017fa29206e6c3a11228c4682302850e17cac8014aa284518d20fc2b0818f50fa200380000a209c961505ec518a414a6008a5c89dd55c1c564855592045b209d6eee3015b99778b88000517f98383a2bd5f4e68440966eae48000517f98397d099732e5c5a1536eeb898e8f11e4a54000517f98383a2bd5f4bf84aac959283144800c1c0b082b0500ec14c21831b000083299728e619287a0ae50d2e93a32a6996fae2034a146a09b5f2264518d20a20b0098786ea0444bb6413addc5f8000a2ff3070745f4bf98097572e060de0f328e47c001de5331b1cb28e0b6120142871fcad82f29f000e4c330b42a62f0980650aa355bb18708a1b457375022e000a36413addd710000a209dfe5ea0eae5435076006021b606001a001a13410e6234005ea010f5de9bd829aad82e3000da2b82a8d56ec0c5b482b778b89528710062240780c6800194f80052a3c8298786ea045c001456cd904eb771e2000288277f97a94c3937240d8000517f98383a899700034f08374dc2204b3750783edbc06008c0a42f8700763e5b981a50a5d05904b48ade415bbc5c40a143a5472693dbd37072ee000a00311203c0634000ca7c000000a209dfe5ea5301d15b00d1941355c06a0449c480ae172c0100583f102dd871b041a6e5413b01,
0x10180002882756cae55eb71893110940036bc155ae27c122d78938120322e5bb0116c81e00982c0e45a164832072ddd520dd59400ca4314738055baae200014413abd514021b34445244a5a90116c84f4a280f53e001648326f21ddb52a404a0bc5d36c0560e5ce0156eeef17137300014413abd5144a402b144668843480652076c018710107f4be00d0004587f9801d00558a0000a209c7f9dc3b6a2d4483e032d34672880020100595a224584358852080bc12ac90640e5bbaa40703cc6c0dd09a260069161fe6007400301e031a000653e000200895129293e0000a209c7f9dc3b6a2c9431463a1247d2df094205bb0116c81dd5282b778b89b98002d8261572bd2e05d1648316d229c530a50005b0bb2ae2e05d1f9aa54428ccbe003010e406e98c0d2019481db0bca7c0680022c3fcc00e81ae0c5b482b778b89441122c21ac4f37814ea905303214a1ddb9811072929bbb644a401005a7c15227c1c0f31b0000288271fe770eda8b250a65448010080e8ad15b1480cc1710405e0952527c00014413ab9250ffcbaa880022102883e0320484c82c0261e1bab1d0923e96f84a102dd8a293d6f20002892c56caf49429912a9480c00e446cc1a92a45128314427c00e948749ae1d000013b8739a01c013054f88d8749ae1d07340002755ea90e6a523506687e00004f83d3e2a4004521cb00e11210152815738045c927c6c8275bb8000a209dfe60e494c500200b02a0a41d8f96e662c6337661e8d4203990783edbc02850e9281b02b5c4df1ad158778041ce24f6f4dc00005104eff3071774f8004d98262481504a89a2de1747b9854b09f8e21d7034a15648040169501e0fb6f00f5059552d83ac03b9b4f81794f80060a2441d8f96e662141adf096915bcb706f493c1498b18cdd9ad158778e4808b6415c1b5cd395070e5807398004051c9ae26ea275bb8000a209dfe5ea7380608692e23c52c3d8e5050a1c2f959,
0x15c4a2053aa4318279bc0a61982943bb730001441392852cae449afd00201005a7c4ae9e1322755fa6044282f04a2901982e13cde07691310e5d5ba2a50640adde2e25481ddb9811072dddb239d1382dc6e8242944c8268ca73811c0005104e3fcee92801237dcf00100802d3e0d90a20f80c8121320b0098316d20ac4b3bc5c412840b760a61e1ba8491f4b7c0005104eac8941702e4255ce8116c82b836845178dd4a90b40cc6d8142871fc84857b1e72ab89bb8000a226004abc5621d5cd8116c82b83684530edd521a30348865713740002603a94772a045b20d50aa194983763b244456a1d5c4de0000980ea5258f0116c869d190f810cde521a30348369713740002615e2b10ea53d0900d000784be837424c8023b1e000144138ff3ba4a145289050a1c7f05b56c1985e1300ca61c22b932204505a15228c44835a880aa49c09019108dd8369760260b06c89c16e0044282f04a2901982e13cde07691310e5d5ba36a5480adde0776e6dd408839738dddb225200802d3e0a913e0e0de0d8018d000329f00011c01998512b880005104e3fcee9285140218f01a50a15c3d01d0b4c79c835e0018c97bb01570a5095adb5aebf97d07472613821a934a80694281d0b2003192f7256b6d7f07428ee400d2851288680e8b0000bdd7d074292d7880ae1180498b28e46b07142701a50a34d4825451ace400301570a516bafe5f41d0a5146290c78142872362c4002b8528540a5146290f6548288224519b606b13cde1b52a4056ef1710776e60441cb9c6eed91290040169f05489f0706f06c00f53e000238000a209c7f9dd250a2802a89510279bc36a056ef1710776e60441ca4a6eed912900401603c01b5e15227c891610d6a7da03520703cc6c04263cb91090583d81a40329001a0008b0ff60ac8020198512060071540463a15227c000144138ff3b07716509e510b24192a41bab29bc011072929bbb644a401005a7c,
0x104e3fd2901a50a15c3d01d0b40a143a545fab8146b5e0da5d80982c1b22705bb75720a24080b42a415493812032210008851480cc1709e6f0410178255920c9520d76ec4408a3730220e5253776c89480200b15227c1c39601c9f06c015010225710000a209c7f807628138219015c26a90837c6720694281d284001572245eeb6d7f07444053d7e82850e3f82406536c1998f3950001444c2b6298c057f075512a99cd8065fc0008b0400004107f9dc5160200320c0d2019d3ba601a0008b0ff4189f190040330000138ff3b8765452216a41093b8980ec16006b911740bc12a330640e5ce3770706f00629f548c80019fd1b0d0144aa6010e6c032fe000d0823a21000144138ff3bab3408b6427a515bc8773d2b25b98002d82615728a532af4ba23372c0393e2cd070c500005104ee5624a8a252014fe8034667f400006874021b128b54c1c57e8000a209c7f9dd01288434aa6442c64001b8876e6c0697d2f8000700de6c6bf9c99102282d0a93000da5d80982c1b2dd42a927024064420a913ed3c0200b4f80882c04c084a941902b778a903bb736ec0441cb776c8e746e8242944c82689873ee7023ae21382dc0005104e3fcee928012bf4008040169f12b85105804c3c03e0320487691310e989d0ad455a8017f39b3a64cc2f29f4f09913aa943022b9ba8d522090853aa46e6444ed0633a2409ce89c16e6241106a102dd9bc011072e71bbb645fa09d8091228c8d10a80d00011dcf06b5c4000288271fe774940091b4e7c0d28524c300160512782a00f1c706656c0080465602dd027c73e2a44fb5e0da9d171254000144138ff3ba4a149ab40e933a692f76065d1d0ae50aab886f01907c0cc520000a38c83a4d26065d092b2b4d8cadd5a4b000147070ff3baad0951237400a1439425480745e87a1c60694284e0860786f25472002c33819108155710000a209d5b2930e93497b9482e84adcf8316d20ac7cbbc,
0x100c1794f80008e8cc190396ee4cce99c126aec126a5917020c118e9548949c704f2ee094178850029710603e1dc9293e0000a209c81bb3254b280686a0b01d85c8033fa611a02a6010e6c032fe000d080a871000144139037664a5060316d20adde03f71e13d1d21831212840b760641247d2df0220e52527c6eed91062ca282b8036acd0aa2686f0195c4000288272061d2693015eeec9728422d01c8018086d803400342722611a8b2008e9645c0231d2a912938e09e5dc5119e05a1ddb9871002010058d913820c160132ec29019b4d2080bc12a0c0220e52527c6eed9057375000144139030e8bf9809265b693267acd6a24bca590d3182792c8b810608c74a5271c13cbb918066b94889d96f00bc4d8d4034a142704303c02d3e2541ba275bb8316d20ac7cbbc5c429d520a61982943bb73000144139030e8bf980adb49824cba20c050a1d7eaa44e0a34292a67360197f000684100a407a1c6d782c81d034a142704303207805a7c59a8312a0000a209c818745fca4980af77649317d2e00845a1ae01112ed9040812032dd801b6c01ae452c8b810608c74a5271c13cbb9841740bc12b974f8a91902a6010e6c032fe000d080aaca000144139030e8bf980af7764be80417559a0b06c89c726518890505103392c8b810608c74aa44a4e38279770020101d09a1480cda690405e095cba7c032000288272061d17f3015eeec97d175250b28160d97260040200b1342901982e13cde07691310e5d5ba2a50640adde2e20eedcc088396eed91ce89c0e23741214a2641346500d5fe1a82c0224b22e0418231d2a912938e09e5dd2527c032000288272061d17f292602bddd92fa012831c9910228dcc5a1526001b4bb013058365ba85524e0480c88415227da78040160882c04c084b241903828e361bb011072dddb239d0e23742689801a0008b0ff080831828231d0a9110b1404852933aca59a9293e2e21382dc00051,
0x130601c01305046735522184a42148202f04a9293e0000a209c95175378034350580ec2e40c81224e155ae02339ab89bb0116c81e00982c0e45ddbaa330640e5ce3775480e1cb00e4f80314f8033fad01530087360197f000684054388000a209dca9292d0774348063d6a9cff00d000d08211680017a80400351e5dcb404201ae445d02f04ac81ae05524e045b208102406519832072929bb8383780314fb765c400cfe984680a980439b00cbf80034208e9645c0231d2a912938e09e5dc3880100802c4d2ca59627041a0c4f8d4d810000a209c95103430ca13517b49600028e0e25440d581234180a143afd4e0adc2901d0f438c2181a50a828fb1d44b4078ca02c1b227041a5432a6996fb5e72002c8824259a1b4573750aa35408b640eeda952012032210158c6510dd9de2a6290e3c27a3a430bfdcd8065fc001a10474c619c3ca0c6e6b880005104e40c95ae0050a1c7f04811a1945e04563ce5400051130ad9492fa5fc1d56688d71e13d1d2180caa242aae524e2d0a9110228dcc0883949419dbbb64102dd9710845fe000288272064adfda886001b4bb013058365ba8555ca49c0901954a0c815bbc5481ddbb0b42a44408a3730220e5bbb6473a270418711ba090a513209a3280680008e1a82c02271e13d1d2184c61e5250675c42117f8000a209c8192b0128318080008e260268dd04e6304f37854a0c815bbc5c4a91440776e60441ca4a6eed9166a8e23a5a9318670f2b810625b00014413903256add7f9cc2fe034000472fc72d0aa3428c4482815a05e0952510d2964609783305c279bc01112ed9166a8e23a5a9318670f2b810625b00014413903256adcbaa8801a1a82c076006db0a31120a0a204f3786d4a9015bbc5c4a980439b00cbf80034208e1ddb9811072929bbb6459a2704191d2d498d3e14909e000288272064a15b8085c0e74c483f102dd80005104eac8942b752625566afe684a980439b,
0x14525449592b6f8001139513546a9be0000e889ca7a49492df00022529e8410837c00088ca7a8c518df00022129eaf57537c00087ca7abc5d2df00007429a8955bae86f80011194d54ee51be000442535532e76f80010f94d48a915bc800800264d39a76f20004acd927a4f5bc80012b005443726f200049cd98023ec7db78000ffc4c9da3b4de0000957fd358ec9d96f00026b09313c279bc0007fc24c1c8396ee001fe8992a654dbb8007f82566a1522a4ddc004d41262744eb77000ff0498c618cdd8003fa1323546ab7600025669881102dd8000957f649c93b7600024dfdcd3506a0d6f8007f0264d31a65be0004acd11f43e96f80012afe543b715be00049bf99a22584b375000fd84c8ae15cdd40009599e1e03c375000255fb9762ecdd4000937ef33d222446e8001fa89950adbdba00012b331fa243486dd0004cc1265d4bab74000fd0498f91f2dcc003f313290921373000256653f2228451b980099424c3b8776e6001f90934648c9710009b0c153a34a5c4001824d94e69d1710009acc0c889115c4001814d74749cd710009a8c045a0b45c4001804d50aa155710009a4bfd19ac25c40017f4d332a655710009a0bf43686d5c4002672fb460b01710005f533d0c2bd5c4002662f94188c1710005f1334ff2bc5c4002652f7220441710005ed32c809015c20011022243c891132280620c5b48002e45b8ba16c2ec5a8b8028050a1c0014829c518a814a29804408b6400026049094034069428000e81b8381bc01a32435022312108260033948803c37501e031a000653e0006b94527ade418b69056ef1710242d83ac0380260a08ce6a184a412840b760641247d2df0220e5bbb643d69293e2a4378000288272547f58080016c345501756e809cc609e6f05a1b50d7062da4158396eeef1710a714c0c8528776e6001feaae2e824cf5aa6010e6c032fe000d080028bbd4020b434d0320f8198a40020101d168,
0x179e364808d94b65bcde04e0867344537d6600143c8090ceb88b60000a2bf83a14c2568a5452db316354c5958000bf8bb96c2a6e480d0772d800028e0e514ab96dcca2ec735b501224e4500028a55cb6e6517612a5b172859160074002fe0e853095aae5b6ad837af71b26f00e8b009c10d9ba4b41e9354524c49095172b9057002c808772d011c0c00e23c52c1e92f066d34aaa0b5c236519a8303454c93812032210548cb056090b60eb00e0098282339aa91701fd4a49293e0000a209d7104e0864012a1bc03a14800632256b6d7bafe5141d0a6ab85701803307e1a46c4800fe0164fd4485513a8cd4181a2a649c090191082a46582b0485b075807004c14119cd548b80fea524949f00005104e1d46c88d3965f832a891b202c808770aa27519a834e83ec0d15324e04867b6661274c9985e53e1346500d00011d7117f3984340c00e23c52c1e92f066d340c88415232c158242d83ad2515541601c013054f808ce6aa45c07f5290000a209c04ae137834c5884e0864012a2e572078c0063255c4ad5b2db5eec057f3045281d06c87a5c2364002ae56cb6d7bafe0e8518a414c5ca6f00e8b018a574002f76081d0a49e35fad615e8114a8001572db5eebf83a146298528a40d95fad614685513a0452a07a5c2e4005b5e2021dd6fa3a13c09cf18220d4c01182440260b06ca33506068a99270248dcdd1ff3c40600711e2960f49783369a064420a91960ac1216c1d6928aa82354882c038024f86001b97d39ab80fea52000144138091bab882d01d37815c088484a80015b2f75fc1d0a3148298f5d709bc1883c02b8bd000c0d7f2965261d0a6adf01a3243502231210826003394880bb00f018d000329f00035ca2a88050128938322b01254381a2a67ac003fd55c5c8ba02b056ef1710001305dcac1587780012697759abc1de0004965dd65aef77800125975594bb9de00048a5d5612ed7780012297358095000074,
0x10e8531fea28c649780f0de69a0641f03314800028cd22a08a3191254ba9599baeb4a80003a14c4518c8a512224c4912d01e1bc0647702505e410000519a4541fea28c6448d2b81e45c3d450813058145882574867f8eab0a4b449cbb01a0ee4040e85a37815c3d2540001457f0742542611463229696c0f22e1ea2800901907c000289504518ca653fa24a9680f22e1ea40c439131da000289504518ca653f524695c18abd518ce5ac249022950000742988a0a414629495818bb8772e919cb584920457da935f8950058674ac948000515fc1d0a612b3fa01c0130509e5acfe9831b0059cd2300f0069c916c18c0143c8090ceb88000515fc1d095bfc4a401c0130509e5acc18d802cc740904950e128c5a5224e068a99893781382181910895c0287901219d710000a2bf83a14c2568a5fea5633c958f5a4a0d82ac8087700014495a297fa1bc499891de15cde0ab0222c02c92b0b4c8c3619e4ac7ad251010ee068a99890001457f0742984ad14bfd56e95c280df2b40bc12b5d00495c898871f2c149783305c0e40287901219d710000a24adfe8932ea928089e32024501699e4acb391181801c584aaa254029d09ea5e4b4750af9432741b47d12b0f415cde13c1508e8ec82e0664bc5503d00e009828500d637cad02f04a0143c8090ceb881403f0940c8b604950e62d291270001457f0742984ad14bfd56e254c480d000328268dd0d4160111892d035c0028b7fafe8b898b24e068e696c3d60fc159fd108064c588a6facc00287901219d7124a0001457f0742984ad14a8a4a40452ea5e39c85ca193a0da3e89587a0ae6f09e0a84747640d0970720b81992f1540f40380260a140358df2b40bc129fd108064c58050f202433ae20001457f0742984ad14a8a2ea929cba300f0154a902807e49c790532ec069c90c62d83c54a8000a2bf83a60e56eff0feb922a600028976c1c264e68111605082c85a000540a62ae,
0x168a2742a86643853842a540008109515124e7e8fe1fe09aa801531a0505e84112c22aac00017648891926242132a4c02b13172309362da114df5980a23380293d9221a00841012a2ae4a5072a40018c95782a20c1416dad256eb64949e9014b60768c21dc000270505b6b50919e1002010beb21704e14d0800c641416dad45a4b796c9260137a96b98c0145344d044142000270505a6b689398b66883c006320a04acbe8ef0aee04000091c03695bafe5f4bf0a80712f8028a69412e44b80004e52ca4c282df5b44a46e80730860c6c00020c411ca0d731809d808001301346e9681ae0e40d1273165f1580007fa5c4a280306e750cc00f018d000329f00035ca2a880348c8f48001305c54517c01a784be97c000381b19d46020005b0d15403e41398c0725a0f48d7050750f5b2b4b66551d09e4ba2981916c14a8c8000515fc1d0a63fd2e824d0b8116bc41ceb11c1888e84f2540b4074808773784986002c0e48c12205c0dc230bb803010db176063072ae00288a6facc0b429301200807071002010feae00489f12f00b3fc5d5520000a2bf83a14c7fa24d57924c1c5ccea00709e5ac778112b83908e0e71500ccada3a13c4ac3d05742e608e713112c1b5051f63a8798de0d41360bc4285513a0155c00235a3409a24d3fa025520000a2bf83a14c45224d57e0e2e6ae493ae000e1419106b1820008317357241016ab802278c808772143153a0fb0f8059cc08900abb01219908018c1cae223839c540332b68e84f2540f415cde0d41360bc428010087f40aa7c3fc5d52f00b0541544e8000a2bf83a14c7fa24c9202a20c778b9deb5266f1b3a292263b4270430323b8000515fc1d114af92469f01402a14c2946b8140005d8b61747e783d2e8280542981d03214a8c80d1534ae35c0a00b0005d9fee334b635c1402a09449c1d0532ec12543814016000bb63312a95d2b2f85ee9692ba5d32a9512d9fd2a600028afe,
0x16544dcda8454601e15893843619519881034b0d70a545ceb7800050c645449204b53c00c0436c17481cc997706e750000151446706829e5ceb94948721240040217d70a6d422a304881717425d048a847c80a060b816f1eb3ce30c8087761a690ff1754381982a89d3d02b51d09e050299580cc2b0b0c52a3228a3192a0000a18c8a8924126b8495021040340912b3664821738010085f48214e00014319126248abd692d45b8b7826ae053cb9d72ae15c0010bead30040002863224c49157e0e2e6ae558ad25a8b715904b5d00040220f41cb9800050c64498921fb5ce41103b31002010ab800c644a8931245b812cffae5030039d63aa7525515c0070046b0bd9ab00201094800c644a893124c1c5cd5c84b4047f57088c2ee00c1b9d4000021b601517481cc986e5700144537d660288ce0d00023b5b026b5480009612a24c491579730544195cab15a4b516e2b209680d7001801cbd4c798e1143a0028095485515c0070046b0bd9ab002010be92a04208000050c64498922afc1c5cd5c84b3f47f8fe20253c30cf382d4644043b81a586a792a0002a25d55804536a04cbb2300f0950001512ea2554f1100ea2087129e216908142a00c22b8310d506c23942ab04a8000a8899586c68150001325cd5000a060a81618202fa5e0bc9a95b095000050c6454493ade06c560000752eeb617b0214b2ab13ca2433601c5c2380b8910c11ce26225836a824be9f4f3005570008d69930480a0530a528a81c42a1c0cc1544e8094ba331521eb18c0b51901a5267e8fd8752cc4407129e0882843c23008a6d4490514a80010212a2a249cfd1fc3fc12cbb2c32449a41b9d40060200780c6800194f80016ae58070381ae79c61901228a9552005570090d68e063abc80102a07e4c5963633cc97d4106d1f40847a05c05012829976092a1d0205136a1151807828a54809127034a4cb62c34742b4f414f2b6d106f1955bcc48a689a,
0x12dc7bc8ca30488170cd9600981098080004e588e910200ea44318392d07445a81801c63cc718d11479c0111760a0140482a54829d1905d1840f80f19613a094b80a318c0031912a2a08089297305812d008933d001cd70e80004188110470e79c4537d660001578295147444537d6605a02f29f0002d55a23f4c23e13a0fb0f80586b821040accab12800aae0010243c06fc3183905029852a1c500290f40ad474278be8094ba560662325487ac632b0034b0c40a330ca86c6103e53c028181e74a8000286322a26d41082025455c948010086b0da97d0545144186e0b80a02512756014cbb158092a1c0d2c35c2870e8ae75bc88000050c64544269e70420813492275a0607994723e01cbd9ab36aac5028ee002010be8a206e7500180f018d000329f00010044b9601c0e0ce9e71864048a2a5548014700161ae0098282a05014cbb15863a1254384a24e8715821b0ca8cc4081a586b852a2e75bc88000050c645442682c3a20dcea26924479c61901228a9552021040eb80c0f328eabd3d007204744319d92ac4a00180f018d000329f00010044b9601c0e0029450b845c700161ae008f01b52fa0a8140532ec5618eab0092a1c251274380696189e4742b4f414f14895000050c645442692544001d4c32216e1b8001735644088202d28a8149083f05012893ab00a65d8ac04950e8701f21b0ca8cc4081a5862791d0ad3d053c521454a8000286322a2135019b54be1c800804516b784ca041e81701404a24eac0299762b012543a1c36a11518078034b0d70a540001431915109a80c9214528aa5400171438548120c135e01c4186e0b8c884f86f07e01404b5f070e5807398004320140532b0b0c2a8664385385d36c006020bb85e53e0000a9866ca7058eab0092a1c251274405d9308f84e84f52a0002a225426a03252a3d2fa6c6986196e2611f09d09eab02b012893ada4bea08368fa042080950010085f44c892,
0x126880d3221f2d0744239010ee9d0e48fb034a814407c02c0600718f31c634451e722e01404aa4426280940d7004c141512323224c0ba0507c9880503038a5f4da9560001431920224a5cc162694be70d378c03782ac3624021e07816800c645404c2d75c2abdf98095eec11262d24c808597ab217a38c6c81d26880c360ab202450de25f38c0fc93a6f18000c0780c6800194f800080225cb00e0540e00299a02c1f14404e0868cc4081e3281e009976034a81190a70018c8a82027547e8fe17372a0b026ad75c2b6e45aae4260458f1df72a84c578002a0261132220121d52f8c909836ceb0c04603640e9bc4368cc4085d4147d91e98503c6503c013246464bb06d1f40340006a0b0088b41bd4062813089302e9d09e9012280695023214e97cc90b5042081971a02500031912a2a0808929fc2e60b026ada4c4748b10276020002c0222d07445a90200ea440c00e31e638c688a3ce45c31839034a814407c02c35c0130500a024152a40004a9011252e60b100a9255e97c0280902c1f1442a414e4500d2a00ee40530a743d035c01305054d2c6103e0882803f9350420812f92802e0031912a2a0808929fc2e60b0259c53a20140482a54817c08b1e20c29d1901a1028cd0d8c372aa81099c50ba6f05586c48043c0f075220d2c006322a05cc162d25b4b85822f74c20140482a02c1f07daa414e8c80d2a027a000b9b950585d26c9e801a9453b2ae6ae60898a875289d53227830201c8bbaf4c421ca61e50303cca391f084130f796e23204cbb01e0ea880220a01840f9180780da3e91988120245053aa40060200780c6800194f80016ae580703800a0240b0d7004c141507c510069501e80018c895150404494b982c0968052f84c084e04a10db1286f0558d964686c2e86c000541692da1c0be97e2fe55cbdc04a29440e2832a1338a000a82fe95c1d50db8a0ca8cd4183f39e64011058426714de0d4136154930c0,
0x10005404c00929c1d536382314338ed0280c22b8310d511ca150e0000a0138929722ec26532382060628671da050184570621aa9b0be9b538a23942a6443800028632404494169e03782559e08038684565a695b012cd38911ae08cf380222e7810983b48400095150404494b902d1325dd361bc2e821838106000bd83a305578abca7a69022de83437049e0400a0002a05df07a130222c02c85a6468143406c03c1d5312e31121010130636a40501a0a0602809a0210402d4ab128020051d917d42600028632404494168984c8028919190265d83f81719ea200d23205a0002804e24a26248ad22ea9898e8e01f80b4528a62288700d07700026307ad299480c0520326c0002804e75520969a0a0342742a86636c1e1180451780458f3950005404c14e2981d50281163c848488d75a094dca8bc08a2bd029012280b4220a0474764170e13e29d09e8276020883509007a5f0378cb00e45cfb1e02fa6a01b9d401a3242104c006728f796e01e031a000653e0005a9f30420809a87f02e33d4400a06048c8c813050714251270a65d8ac04950e870ab128466205180780da3e80d20a36a000286324044941689820c84c08b1e4242446bad04a6e545e04515e814808774742793a0fb19e24c0b8276022401e97c0de32c039173ec780be9a8466a0c091a03240883500d000328269f04fe28c128c616c3451423b3ca21c7c96837a2d41082026880cab128460910099232321b44b15f47a614050300882801682838a2986615814a8c90e1b50001431920224a0b44c106126828089e32884706205a03a6f16f8002a0bdd81b0452ca4d7f2ba0e01d10298d4463fcef00005a412f528b1ba3fcfb01a540318122b80045d82e14522e780be82a4d200028632404494b99c54be7e0120c666a6f06a09b4fe7c0268981461544ea0a3ec8f4c281e10e8ed140d116cc04000272c4748810630727947c86d12c4c4e718200ea4410820,
0x10ac0002804e24abfd14afb604c15eb94d0de9fcb4320616ce02d85607a2a88e90d4fe0002381801c478b687b2a06ecf71d0166e082e8f7378a08028091529d4010484f00002804e24a0b17f874c1c8a4811045f0bed8114f522d746d1250f6394001062044117c30229e0a438a8201a5f8e591d3c47fd9c05b0ac0f45517f3984340c32623c5b43d950378398dd9ee0000b03a60e5f6c08a78298ce024704b34fee082e93b166398de08b000140271255fe1d114b027ac9e0038cb13e00083102208e3d3a82809449c29976092a1c0d2324c49d53203038a87000050c64808929764de0a0530cc14a870001722ec5d1f9a6239e6400c00e31e638c688a1de38cde04e0860c54633949201404868548bf5082bd0000b0a7b860e8bdd49afe5b67948501600a024342a4440314de0ab0d80c55ea8c672841248002a00b0a7b950e80257bafa1c0bf97e2da608b489410a02c35c0130500a025522201840f862a7427a6f06a09b062af5462bc4209251e9e00287f9218872987942a95204a5c051a6f5604048a23a3b20b8709f104ec05180780da3e81106a01a3242104c006728f796e01e031a000653e0005a9f30420809aa622ac4a1198810348c8168441400281812323204d3c0000a18c9011251305d53ab840b6114240651b46903a0660f62b400150058263072fa5fcbe58080960653c3aa3d70816c228480ca368d21fe2ea1d03305513a1ec56a7519a9d07d8cf12605c048d7004c140a26f5604043ba3a13c8c12206d12c57d1e985466a0c091a03240883500d000328269f04fe28c128c616c3451423b3ca21c7c96837a2d410820268828ab1280140c0220a005a8c80d1763c0000286324044944c1757ee9e0d290f21405802aa45fa6f027043062af5463394209240002c5aebdd7d2e16080a9caadb5fc53c3a275022d788e0c40b4074de3815be09d80a6c0005404c2f7606be8700095f836949afe29c9bd028af,
0x10f63946d12517ca143a0460b64e447b831102b999a802b62cc7303c3b4084101a92f25e0119e00046b5099b520c1c01da426da7113e9e60140c0a7085002010be92a52855c3f0ac05254dad2cd310698ac1bc5b07e0e28000a18c9011771d001c749ae1d00008310470e781d8a633c0c145aab22701749d848708000952025ff8391494f0e2ae9582b824e12d59ab5402a58161dc16c3458faad5a85a19000d000918ee30b374060071b92aa01c5b89c4ca8dc02b556ba0080060e574ac0822b356b7a94b02c526408f005b1382dc039ab00a08cf39060e00ed21009504008bd9ac2fa84cda83c3b44e447b85060590d18be50ad696688815c560de2d83f071400050c64808bb9232ae781070000a18c901129254781738010085f4aba94254000286324045dc379f807a2a83d95016653cad80a1241441e1da00e140358df0e87603f38306023c7b35a59a0a4a980512235c011ad2fa218ba04b34e025472135bc16c2b08815c5602408b2d871400050c64808bb86f24e55d6798100e6ac6d2dd2c87841805d1eed69668be50a014488d710c5d0259a72b002454a750045ecd617d4266d42408b2d871400050c64808bb86f2464a81082025455c948000a18c9011fa2527801e8aa458541510522d01cc1e1da00ec142806b1be7e0ec2b60bca7c000101645d0259a70ac0a4a98056260084688b66c75cc41a6012a39150f61102b8e30f72d86f16c117022de9b824f42284cdaacb540560be8000a18c90117729c714399770060dcea0000be1c00436c0201802313911eb156c03c3b45b03f0ac05254c3e880076908b21a317ca15ad2cd1102b8ac0000a05dd1394d0e245c47ac50fc2b0149530fa200b21a3422b2ce29390e6a883803b484394de27f09669d3c0116f4a441816c5b045cbeb054267805f2851102b81e1da2b0dc0daa4f6b4b35378000a18c901125528a88291680bca7c000101645d0a80b37041747b873,
0x14882603a94f052250fc007004c142803d1541ec56a3a3b20b8199056162e5901680d637c3a0660aa5481282f174db0018082ee054388720029702882c0265d81f0ee00a3f404ae2001838289752541d4a7bb312a4bc08b1e0e81982a95272a2f022a300f04002e81224e0684b9f84369481282f2b48995803a001838289755fc4ac421bc2782a08005717a474e82751080640c00e2c255512a013fa8381d2b002449d1d1d903425cfc02e0664bc5503d00e009828500d637c028796b6b880060e0a25d57f12b5708988005d4368143d8ad0018c84c1505fc4ad6d2bb6061d50724a18c0002897525624cfc38c4940684095812e003070512ea4ae699ce47a9b00002c1318397d3035fc0243a9505f2c04e280700498d7a11660a0030702cbd437cee1824b22e11c0c83047395627965ad8983a764a2890b019b3225b8a004c19203435022282798e280301003c0634000ca7c0001504c0040228b02e07c3f80a0365cc0063205249901c915acb616d2e0058140e581801c998aaba85e201c0104f2d63fcc81cf2c667d828c801a0000a97e3962e400029406b681604b2520246d3b33cc5500c00e2c0998e7a24336c0c010c81708e0c896e2801302116b2c667ca08220b000014a035acb681604b2520246d9c50140b0288132ec0c0a689a0241fc321c503833d4431d092a1c25127438003192bd9ac254939dc6021601119233e09cf88e105c7640180801e031a000653e0005a8213525e4bc2e30401fc0e0cf510028160510265d81814d1340498e84950e12893a1c0018c95ecd624e8084a9c5716d19a410d030038aa007004c15a39116dc511c41df5b00684e8550cc1d1638681fa0f45522623c5b40014f0eaae8812441280a4548056ba2a53a8000544188202c574ac15b90235c0a15006115ce20310d522a8700017644e90a658992b604d221eb18c001572d799e24cab8cf1f67ac6300055cb866c8931d2c44ee16c,
0x159a0ed211cd14819c0005125734d5702c3782542a1243660586ba5a49683d26a8a4989200584b34ea09318be50a0f0ed0116f4dc12a02c49e7345208a0d4038239e0004104080050f202433ae200014495cd3bd62a4f5b8c2b02100d081000147074d355c2605201831e638c68003bc7722f86a3f08c5028fe39ab600287901219d7108100014495cd32981d41606a0ce0b0000512ea211199ce10800028975c1c4ac3520556025c34010028838350000a25d49502c4ea008280c152034c2a89d1181b8839d61801bc778116bc4706223a13c9503d0e337813821a5e44a014048143a2c38808773fc5d519a830240645c87625e001a129d4609100982c0e45dc01871010db00a8ba14467816a320020101d08505e094630a40660b81c8ed22621c7c81a12e2a5710000a25d4950740d4034350580003806f36b25e155cb8144601e1198812a4094178ba6d800c0417702a1c4390010080e82883e0320489389905804cbb0000a25d49507412a2a45d0b156c0403882f25e2f0c38db0e44c05e8b941c0040203a0a20f80c81224e264160132ec0684b8a90018382897525453512b255f2000a5126244518a41752481d028e0e12ab70978070042303722b0a00f4481f91ce3c082a3a13c1ac609651c82c42a89d00a024e89c26460c5532a748aadc601264609100982c0e45dc01871010db0080ba3788380e8522021dc5119e05a8c8008040742141782518c2901982e0723b4898871f2b880060e0a25d49514d1262a5220130581c80088505e094630a40660b81c8ed22621c7ca3008a1ccbb803010db0300660aa2740d12f0080e9900522d00413620556025c54800c1c144ba92a0ea8391d0ad544e1dc4b0b0201cc22a300f023432a33102264160132ec0f80c81224e000960512ea4a83a94d364f384a92f0324bc091273f0b084b8051fa02571000c1c144ba92a0ea53c548501be1d03305513a2a43d8ad4742780d000,
0x105edec7f39563c1151824410830c808770345d800051130fcd473f70ea0640080414a2e40c84310a0bc4d8e41621544eb2b4742793e03154ca9d9cab73ee138de01d0a485d198842021dcff1750001471928a7faa51492b71273483a0790501289384950e069192622b0870001741305b0b903320a0cdaca300f0b305301e32c0bc4b8a5008cad2ba3a3b218c4812d6162303705c1d41bd9016806a9503ca33102154a903f24ea656b1b70503c8420532ec068631581e28718281408200028898578415fe0a93783504d84e0860017f3010e8b716da2914c0045d0852080009512c52a491da0970c0199448000a22617f30156ca543a8792d0cc0208353c00081180502c0b07e19a1482103cae20001444c2ae0565a14b0230820d55c0020480ac028160583f0cd2c9064870422e20001444c2ae7fa1e40380260a808c21831b0003072bc7280b164832058290e696c46625c0b0d7004c140287901219d7121c1080002892b14a0686331d1e23c90e0002e8af44c3fc148c740b0d7004c140287901219d52084092a1c25127438068a9a321480002892b55eff4160580442f58210a1641794f8001c826c1795a0480a0661580aa2742c85f0ae6f0c49004a802cfea3312e0b0b41d108e1a80708a3c00692131d02c35c0130500a1e404867548210528a64380002892b55eff5f98a463a0586b80260a2945321c3f0b01312d81088147f24215e0143c8090ceb8800051256025f987505801c2796b1d6b549904d1944bc120c6204748b10276020002c02232073c1fa832d07445486a01c228f000260a18c1ca622b02111901a1480b0408050f202433ae200014495cd312e045bd074362349a809743811814b7058693c5905e53e000b41d11528ccb6151378e004a8542486cc0b0d7004c1402879012a91ad2cd09669dc91530ce0002892b55e264520950a8490d98161ae009828050f26697104b34e6f01b0800fa3d52ab5a,
0x105e5a1bd37049e7340a02b00014404295bd40646f8505040085f2850787683a04605254ce682b00a064048685c40002890429e1c45335a50c0a15006115c210310d511ca1415a1c1ac010008a504c0700b81f0001454cbb812c9a41da421fa12cd39cd0562446b8233c0008340000a2410a782d03200c0400f018d000329f000e60010914d20ed213802a612cd3823660045bd37058693ce682b05e5a00cb05028104000510104144280100802c52b6b1088cc39856732268b785d1ee5b0c2a584fc710eb98834c6f1c00460c00a4a9b5a59a7340a01005600028a8a52a5341780100802c5291a1345bc2e93b11a1d897b422d828c6907e1580a4d92091663981e1da37815839977022de93483b484e00259a7122e600100c6800194f800006665b60236605a182b7058693dcc9536b4b34e68140820ac000510104154a0190060d40400f018d000329f000e6001091032c140a04105e0002889805634c58a170aa274de17c466a0c1f96b09e01c75ad5264134651023a458813b010b018c1ca30488170cd96009832436896034a203e1314f2ab93b25125e000111683a21a80708a3c00ac02ab800409004814080520532e20660c852084032950428000a22608202f3683445b30100009c179683a211cea9fe2ea6f02b8bd42e8cd4183f39e6403500e1147801580557000812009054b884281a5101f0198321482100c8000a22608229314c17ce882b1864043b81a40a3f8fc2c000aae0010240120a9712880f80cc190a4108064000511304103a885474b7d0b89e034a203e033064290420190001444c296526bf83a02f00a1e40108405e058160fc1c0b8800051130af00c8830dc5142e0330a65d80d0c60320004c1062e80b482079048ae0198320005d04c10605a411fe8190f296cac168506068bb03f0de3a83b12f000d080ca1f0561703708c2ee00c1a8086d86bc6082460a050208331080c8548000a22615e105,
0x15bc1c442834036110508842986c049051046cc0b405e53e001828140820017004b24e4154c87114a8c12205c12841c3708c2ee00c1a8086d810576002048318318394c45611901a14ac1434000096415018712e88a4a789814c39c540e121c5111d1d90c624096b0b1181b82e0ea0de0fc93b202d01041ab050d00cc2997600012c82a030e25d11494f13025452a3a1ce2a12b0fd288764170e121c24096b0b1181b8838944601e00882b1241441794c360ac00c8ea0de58ccf89a02449c0d0824640b4220a16405a01ab0535a5f41d071028104002e009649c82871498530ba8960342091902d03c1d48806c344148da87127a9d0629090018c96928a5321c57b94d10a00c0436c0c0118149532ee1cc9c88f062a9953b396b070c4008805093802809028744b42a40c22b8411fc0c4354472850344f53a0c52128700882b20c0bd2a0e20e00643b901000b816a2d6bd40214caaf0e2bd8420286fe5e99f88245e4b19f20c24a865b808e50a0687d06d27450d0e0005a81c44914705e0a15017a57e209390621aade88aabe0341e118094434870002d60e2248a482b050a80308ae1047f13a0c52bc4b118a4f22ab040d08146615c3d21c000b803889229606582a135860d4548193780d84a8542480bdad2cd09669c142a00c22b8420621aa2394282b438000288710160502008912c010008a50e22a40e01703e00028bb805e17c1b9d40002a43803b484045bd0a66e0b0d27b922a60501782b000144820710320040200b14a468508f50fa2001da421463483f0ac0526c9048b31cc0f0ed1bc70054c0a0950a84904b00c6800194f800006021b601905e214259a76b4b34142a00c22b8420621aa2394282b438000288081526f04a854248258448404ac0d8259a714c045bd37058693c142a00c22b8420621aa2394282b438040000512097ac1780301003c0634000ca7c000962481504a84b34e6f053085022b0d2b036,
0x17ec490de25f38c0fc9383309c10d102300f01b47d00301e031a000653e0002008972c0387e0384662040d23254a561520051c00590e0002a0b497b9740dc26114a222d8e54162bc2260143c80902c35c012030f8a21520a74c45608a01a14a3c43b8005c1241692d6209328769770061794f800164021b60100c0118149530e64e4478116f4218320e80e20d1b09513780d84a8546b49c9180f509669db82c349e0a15006115c1886a88e50a870002e0920b58ba09914a0793923011e248288f61ea3c87890103a148b403537836076844142294762020c81fc0501b1266b4beb050281056f07118e2ec002e077249c828fe050a80308621aa2205708e50a87000174132be87aa621525608a01a0ee0031904b20a80c3a4ca2e82607901a34e4303b91405a001702d29945d47897137c304d78b160a320129520aa1995b06546620422a300f006949ad82ce720cba734824251902d6741d4880e20a45a0080af0a8ae89f8005c012d69105406a64a68751b041811b302d01041ab05186814da87112c8c03c101228068d390c4640b46c00b1900017004b5a441501abc0e053076a560d82adaf0590b4074de0005a41c0a62fa5ee1d04b2621525608a01a0ee348de20512c210da871046cc0b404106ac1464000c6412d69105406af03814c2e8360360ab2020783a9b50e2003192d22e81be658d26b28c03c233102154a90244745c4df0c135edb0018082ee71c7090e3b218c4812d6162303705c2ec3a83783f24ec80b404106ac14152540018c8259054065d03a17312a2a51d0c42887643189025ac2c4606e0b85d87506f07e49d901680820d5311582280683b9011561b018abd518af1082493783f582868000b48828702e8260a78964d20ed2103609669c08b7a6e093c142a00c22b8310d511ca150e0002a0af15794c2e82644203b484a4cfd1fb2cc298108203e64d4e01f20fe070088b00b2168d106c03c2583a910,
0x1000b81dc9270dc5f0608504ea1bcb19be2e2094a90550ccad8080454601e01082032423432a33102815581bc30624828a7427a5f0a61b00043f07019f1346a4bc9782b40489381a4640b4920c71761fc7f1011e21105080a0e206c499a7218408002e077249c3714e30800c0400f018d000329f000040848110560bd2a0f818a064002e05a8b5849304010538389830841306db8100004008b5e05e064b78940ae8cc40a300f01b47d01a3785ad58079000b816a1045ee2604910605a1b80497c1061b883a750de3bc0010420c0b5e93d629e5bd028fd15e000a809805a0243a96b10c3e1361454e84f498af75f0881180780da3e919881034a900180f018d000329f00010044b9601c0e0028160583f0702de0e20d1030005c049d692f71302496d2bc058568260427024a12a0db1289580c9bc000b81692f7124be97e2da5fcc11ca82c1c0025141462901b83a1450627d0faab556e30c6c81d3842ac001505eeab9141462901bc989d645666cb000501274c999826fc5618b317630870be8710f836c260c912c6f1c0858250714488d70040511d1dc5607f9218872986c02a95204a5c4f804d1944bc1119233e2680188901e031a000653eb8c000b5042080321353807c8091274e84f5198814601e0368fa0348c8168441420031904b92049c822f72eb0004c2bd2482a0709f10420803211319835cd49792f039c780276020005b0d1368da11494c3607f8ba8116bc41d518944609102c85a6468e84f1bc4be70c361683a211c3500e11478002ab80040900482a4c4561192a43d63180d17624840452a2d0a83480f0751da1fc220a11241440501b1263f96f07118e2ec002e077249cba1022c409d80800084130b019b2d0744200895c6748810075ec5f4108200c84d4e01f21708e031839034a203e06a01c228f00055a6171522c9226b783884414235c3c8020540cc29a1c0018c825c9024e4117b9740dc26114a22,
0x128a9d09ea204a88c03c06d1f48cc4081a000b81692da1300b1caaf755c3800487428c520370922f804415a107660c4fa1f56727080c9bc03a8c81681e016320363231b2950002e0246b496b2f749880d570742983c8088b014c1642d1a20d80783a9b510a5a020835378348808f230a610762020c86b0be89a04031c5d97c08840cb91b22041fc490990141c40d893000b81dc92305a3600e8522d01041a896378360808f14601e0368fa4662051d1d90340e4170005c0b496f09805a4154c8742ea61496b0b1181b8838941d41bc77857640240a20e715095808b5e2864e92a01910a0d0d09680820d4002e05a4b78169055321d0492f75f4bf17f3030e2360da871016321028fd1b00017004b5a426016905406a643a98419a2b8528005c12416b099204008ad1020ea3b44d020068684002e0920b496b2de05a410be0211902d40a1353807c80020492183c4d2a20ca8cc408c32022b51d1d905c1cc22a300f0815580fd378268059a82480691902d0f2001702d25acb78169049962608315a36a1c4059a81fc064158005c0b581690420c2484a871248294410005c12416b24c1324082104c1b6e040180801e031a000653e0000810918a9d09e8112864e8b78940ae8cc40a300f01b47d0002a00b4821060e2528a40951fc38cfb86f4ea460481f92780c4fa1f556ad60da87117a0889780042c09c780c4474764171680a40412b0c30d82ac580590b407480a33102068410754640b469000c64b496f02d20932c8306f1344604810e4ea0087e0e00de58ccf89a042080f88e105c7651d0c41e009d8080016c344da1d53fc90c4394c3605a0290104ac30c360ab1601642d01d2f86a4bc9782b40489381a4640b4920c71761fc7f1011e21105080a0e206c499a7218408002e077249cc196f0041a0ad01224e251180780ae8cc409bc1f0218920c71761fc7f1011e29d09e81a34e4311902d0882840507103624c81184,
0x14c81c40daa028a001703b924a29c840a71da3081f2300f01b47d2331024048a187088280ac2a41e46d53a13d0343600180f018d000329f00010044b9601c0e002935012058160c80c81fc0501b126a50388c7176001703b924a260a28861f09b000150578261820090ea3c8a2931440950f18005c0b496d395124be97e2fe6080b1570e0012bdca30741da3b07901a1b008d981680820d5010640fe0280d8935281c4638bb1da001703b924a2601693500e20c1e89021c384ad0f10882805b86e3225b88c8132ec0686c0790043200501b126a50388c7176001703b924a260169041da1a4032a9590c2cf696925a240870e130a00c041771181b8c896e23204c198532ec87c769840882814a0714ae561901680820d4002e00964944c09505aa65579051e40cd210cc152a503882d08828000632096494bb09520a1d1f98ed0222c0530590b4c8c3601e0ea6d44298046c6f0c20ec570008120c64c4014048160583203207f528a90c3958484348638bb05a1105000a0e206c49a322021dc002e0772494498d83125c8d91010ea3b56ba281a22d8b89f009a260069161fe00c0400f018d000329f0002d4f9a3230e5608118d0127803500e5ea0849a9c05cc01c013052f66ac790442062484c8c21dc360be89a04031c5d87f0141c40d893000b81dc923114014452a40000a8163868bcabcc697c1ae0098293121029daf1c5474764171fe48621c2a95204a079102300f01b47d2331026d43880b0340017060e5a4b696f098058bdd262981c00256a2dc124ab8c48c54e84f44b0b24601e0002d25eea604a8747ba29c430f84e84f40d23230e561361b50e202c539022021d476b0554800c0780c6800194f800080225cb00e07001404816058320320005c124091ad25acb68162031e41b0559314a85f08415d1643c9191872b0001701235a4b596d098058e557ba4c406ab94c0e00121d053a6214e0b4002d22ecab9f9987,
0x102e214002e00e8531140a72a4094b811a0aa34c5884d12c1e4de0fe36a578ae8b2034228488d7338340119e00040501a92a1440dcea0af0060200780c6800194f800020098008042fa0d00d87103805c0f8851260017004b05a534531d905c3740d81224e8e96fa3310209d808980444bc6500301003c0634000ca7c0001004c0040217d0741c40e01703e214002e00e85d44a94d6d8259761be2e2468b802518c4387082e0721e5212320040501a80301003c0634000ca7c0001504c4a8008042fa0d00d87103805c0f885000b802582d12624cde0950a812cd38800fad696683b050a80308ae216908310d511ca150e0005c0af157ad30e82644502849c1845710b4841886aad811ca14b59b50060200780c6800194f80002a098008042fa0d00d87103805c0f8854380017002d5a61d43f854574be89f92a40a6d46c0fd00a0240b03872c039cc002134b8c101860fe0280d893152004be8c71761c4c18a7114001703b910a044580a60f201404816070e5807398004269718200fe4a86c0590b46883601e0ea950429bc1a40b4221592d01794f80002a6180097d18e2ecc18a71140283881b1268c88087712c001703b90e82a44812d25c5c8870e130a490098a94601e0808f106614cbb0ed046cc0221592d01794f80002a0686c12a00a0240b03872c039cc002134b8c101860025f4638bb30629c4507f0141c40d893000b81dc8741242582901d3782580028a5a41d17d2f70e02a43c8a905a87c006320964190182d55eb484c07412a5cc768606d800c041770bca7c0001530c1c8491020025f4c18a711411814953022de8430640fe0280d8931d01c4638bb2a26f01b0950a8d696684b6e0b0d278285401845710c34e1886a88e50a870002e07722646c12f6841d846a780787680185e53e000590086d80403004605254c08b7a10c1903fa9418e2eca885409669cde0361ee1746103e01424dad2cd2d8dc161a4f,
0x12fa0e83881c02e07c428005c00b03a146290bdc372ae5a45d41580502c429521420000a8163957b8f3ca7825030038990ba40e64c950f34ce5288d8e4136154a911f070014048161ae0098281402a0040217d1ac1c40e01703e2145d90a18a9d09e81105604cbb1432741b47d2540326f05481a34e430538c604a298518005c012c3a14c126044ae0e4214058028095487ac631084a857862a743d035c01305054988ac2321766f06a09b14c1544e81a126228538005c012c3a14c2e828c479371e84e42db844261fc740711ac5b06d12517c1d0230292a61ec7283c3b42ec08b7a6e0b0d278f53782542a04b34e0a15006115c1886a88e50a870538005c012c3a14c2e82644985d2704849d84800080c25a295fe53c38ab60fed400a1c114a4a8a98931762283f9410444bc5417225c09d808920e47fcf100d1942602691a0060200780c6800194f80002a09800b082fa3585387103828cb801f10a870002e00961d0a62dd14c044f19010ee4280b005012a90f58c623839d2a15e18a9d0f40d7004c14152622b08c8de13c4742780d0005c00b03a14c9645d04a098126405101b526c4809c12107e4a9180780da3e9198810060200780c6800194f80002a098008042fa3583881c02e07c4291454a561520051763800b02c0540cc570532ecc7424a8709449d0e0005c012d1497412a22880928702ac0de13c4747646b80260a8c03c2331021b47d27427a3c49b120548014048143cc0489381a15c3341c82e2e44b813b0117600c0400f018d000329f0000541312a002970be83a0e20704283e1dc0017004b0e8369d9cb25ac5d43fa3a2782a0ec82e1c2439761be2e2468b80a93784900997603424c538a60f2228488d70fe670680233c04a8510373a80080a0350060200780c6800194f80002a098008042fa0d00d87103805c0f885000b802582d1761546a09b2a40940017512a1bd14adc152969880340369500f81c,
0x103e214498a64a80017004b0e82940f22f10e6d438800c648a1faccd5a82582104c1b6251c080301003c0634000ca7c000102123153a13d36a1c41a01b466205180780da3e8002e029a53838895114468268960060200780c6800194f800020098b80a9114068158950a826c499bc14a0040217d1ac1c40e01703e214002e00961d1148a66020005b0d1368754ff17504e3c06223a13c5a02901d2021dc080005c0534378931360a15006115c430310d509669c47285438001703041320ac142a02f47208592c2ce0ed2111532e9cc4a85403426c1586402c35c0130500a2ec048145484809b06c1561c02f8373a800c0400f018d000329f000040130931504a8008042fa3583881c02e07c42a1c000b80258744521c4528285405e8e410b3383405112c2ce0ec3805f3a29088a9974e65442a0b204c0684d82b0c8294950010085f46b07103805c0f88500a2ec0481402024d520a64380017004b0e88a43886e1504a8e58132ec57d4381224e2285d8010085f46b07103805c0f885000b8025a299220a44a82b1505c8970e71e009d8089809a2c41585513a00c0400f018d000329f000040130010085f46b07103805c0f885474278002e00965351487112626cb811a0c026c7200025212ca6a290e2c05ec02b3d62905281a14665cb39c84e65442a075220228158bb210574590700be0dcea00301003c0634000ca7c0001004c24c9b1202540040217d1ac1c40e01703e214002e00961d1148710dcab85303b484a4c002f74849112324c13228c1da4265265cb39c84e65459e87522028c95a2d0a8228159082ba2c83805f06e7500180801e031a000653e000080261264d8902a400a2ec0b02c1f8380950010085f46b07103805c0f885000b80258744521c4372bc14a3311901a226000a802c72a88914af70dcaf169174128260518032f80489381a34e4306b80260a3f0cd23205a0200780c6800194f80002a09800804,
0x12e80c80d0c60645d8298001305b44504329a504718bd0444bd0b02714a060070f328e47c1c0330060200780c6800194f80046620498a542024508415d1646f04388a0348c9529585480143c8930043b01300902c0b00a0100c85cc050962540040217d06806c3881c02e07c42a1c000b80a717429a5b0531d90c69e8b123a1883c0000273ba534b98950dea5852951164098008042fa0d00d87103805c0f885022de9b82c349e6f0438950a8d68fe274050a80308ae21869c310d511ca150e02b000b80a70991260a15006115c430d38621aab60472854d86d40180801e031a000653e0000a826002010be8340361c40e01703e21449a1c000b803a88704ec045b0d15388ed3521210e3e4972db21c1ec56a3a13c0b81c81a2b6b60b31101c40949e81e3f89d07c0860fa674510373a8709520050120586b80260a3f4321732546a8ef80a0362580180801e031a000653e0000a826002010be80b0d01c40e01703e214002e00ea53c499cb00aa90320132ec57d4381224e06815a411260791719c1a0364950a206e7502a2bb10c094048d7004c140a1df0222c02c85a1c4440530af0060200780c6800194f80002a098008042fa0700b81f10a294da8340362ec388005c012c4b2743f8a4d6c1fa3f659815a6c36a00c0400f018d000329f000054130010085f41a01b0e20700b81f10a258528005c012e658a639601404a8e0b611518078090195198810c84a8008042fa02c3401c02e07c428132ec57c0931d10c3e13a13d092a1c25127438068adad83be294b30931761c4002e009732ca789626c480951875b0418619010ee9b0daa420060200780c6800194f80002a098008042fa0d00d87103805c0f88514a8c8002e009624c4981e38e2781717225c09d808b61a2a70a60961f25d41c81a2b645cb31100e017c1b9d40060200780c6800194f80002009800804200229249bc70c0c5532a7672add7387106806c0b81c,
0x110a0082d85c2ec1201f927012058160680641f14401a05c0cc4502b0a6870002e00de5d02a15110c190b980a12c4a8008042fa0d00d87103805c0f8853782542a03157aa319ca1049221c190005c0c1429914202794f0087466204a69410444bc6480301003c0634000ca114fa5001425952958548014b78ec04c0040217d06806c3881c02e07c428020b6170bb04807e49c048160581a01907c51006817033114870298005c0d9c4c04257000812033484331190ec04c0940482c0d021832173014258950010085f41a01b0e20700b81f10a418f58c6064001701741260b86991b5d88d10a80d21cb6c971e53c00087602c0d0190b980a12c4a8808770aa274de04e0860c55ea8c672841248870648cd418121ba06c13b01084088978c90060200780c6800194229f4a00981703903469c86019002010be83a0e20700b81f10a001703672ea14c18aa654ece55ba924a821c0509625414c260033942680780c6800194f8000201b4130010085f41a01b0e20700b81f10a0017014e064910099232800040217d0680700b81f10a0283881b12c8c04a0db37821c4d86d03424c0c832000b80a728f134045af11c1888e84f2540b407480877378498602304880684981902648ca004c0a629c4380301003c0634000ca7c0001504c0040217d0680700b81f10a0283881b12c0c8002e029c5303685903a4043bb0436a34c2a89d1c66f04384e0868cd418121ba06c13b01084088978c90060200780c6800194229f4a00981703903424c0c8010085f46b07103805c0f8850640017014e452d9c2992f192130a01230265d81114129a0489380a0362580180801e031a000653e0000a826002010be83a0e20700b81f10a0017017512a064089e34e87a0199432741b47d0193780746ca5410e4048a01a464a94ac2a400a1e4010ec04c0240b02c13408032173014258950010085f41a01b0e20700b81f10a8705308a1260017014e,
0x10344f53a0c50380004c0740e206c008042fa564501030880280d8c03160c03886c0860c4faa6d4560010f632c1caf082a8a566882554ae94e07c00804254464919ac3228f0be8710018cb07105566b589304d0368c12205c12841c3708c2ee00c1a9996d810576063072044ae9082bc424762b8004090631e80581f07d81a27a06d2a00b0540cc0f88a0002603a0717b807087a404e8078e481900054038974c653600d9f94f4588738f004ec044c04d1620702a89d0300387994723e0e00282e4923b00507106006c1003a05a8c8700160584f95d80301003c0634000ca7c000102129591d09e062ced16b396b05755815e21043d202741f6069440cf0320004c0740e2f70ba81f2944c8301651c800038b0129a89c139dd7b007173a940e20841001c0018c9699263fc801010170020109518b0600b51929403e5f41d07102e58c37a750044f815a3a13c680092834660982a89d000540389462ea24ca6a2729c4100484d05a0b980800020260268b11c85946085004e3c0739f912046000071602c0ca6a270120b48182b2ca304282750044f8379f709c39182000020160110bd0ae000a807128cc04a6a2729c4100482d5fc098038022f66ac0012ac1c4107f20224607c81a0a06089c008044904a4bc9560e2003192d34047f40e021382ad11f81926889d3413600081169a9857812c0d80d22c4cc2f29f23e778fb0373a80000809809a2c4721651821ac00071602535139040120b47f8170269101701a0f08c0930c02465002604205614c0180801e031a000653e0000a826002010be83403805c0f8850141c40d896062af546339420924191bc10e1b4002e003201c010ec04c1401e8902883111d09e0d63048d8d30aa274128090581a0430642e60284b12a002010be8340361c40e01703e2140e9010ee06815853032150190005c01bc369142020741288654a561520052de3b0130010085f41a01b0e20700b81f,
0x10f80586b80260a0147e8090d0a90ac0cf032a208a01a0ee4046190604e0004c14f55e070da87171a000a881b48804c47a303ac07d9c83a2146948798046c364fa01c4ac3bc378ea0ec4bc0034215641c3708c2ee00c1ab6c080665760070041a0280c123634c2a89d07a240a21815a2c30130113c69d07d8594a81681281d2021dcea9fe2ea3111d09e034a206781905a6f00d8001301d013a83024175198e30001bcba893452f5e5781c038000b4052020001e7bd17b65341282c2140940486834a43c0ca560221652a05a0001d037b0479e5201614c04c2d8689b460209c780007a2f6c7000929a0718080016c344da1d53fc5d4138f01888e84f0111604280b1a521e0792d9583920653a1e81ae1652a05a03a4043b9bc0365a0e880554811c3500e31a024f000260a0a81988a04c7ac0e01a0560004c0742e80b5808001301349902714a06079a672940900e11f2d01486ca5403a4048a2a52b0a90de01b080225cb00e070014130e002c0b015033114c7424a8709449d0e0001301d0ba095056c040009809aa40138a50300387994723e0e0b405203a4048a2a5548014130e002c0b0150a44380400895c2366dc1988a1a6154a91082bc6948781e4ae560e48194a89d09e81a18c6f00d8001301d0ba3fc038044ae11b1a6154a91082bc42407a9f0006948781e0167240ca544e84f40d0c6048304d7b6c006020bb84106a2303701c0f2008150331146f00d8001301d0ba02d04c8cd4183f1c607d9c80b122e600634000ca7d4685513a758838ab1de1bc7507625e001a1003010db17600205409063063072045af2304881652a05a0a45a02083503a4043b81a2ec170de01b0002603a17305a4155981c022d78430594a81e82b85234407d9ca5b3008d874a8d0aa274932304881703708c2ee13919a8307e1bc7507625e001a100306a665b60415d818c1cab8004090631e80589744507c4c4560678191f68c880877,
0x10141101283a316818389680202bc16b4b03c0640e0000ea2600906f1d49c43c8020540fd4181a1028cd0d85d4c20d13d81b0662280f241212ae4878196741d40911027e388291680202bc16827000260ba01c5d8090a90633b28e856a1e2d26e0348063d8b919011303607553b980040a95c90f0321f14401a13a154330606d800c0407625e001a1270086ce83a812220388291680202bc9f82d04e0cc0e08a0002616d81e0060200780c6800194f800212905399c90320780582a0662283ea6d2d00405793f0360b4138001305d169812006021b60600cc1544e87625e001a101015e23432a335060689381205a09c000985b65d40e021040480dea0a060284d48712f25e01600b1f8668b401015e0b413800130b4d5701625ed083b11d2d400c2f29f0004ccccb6c08e98c130740cc1544e9ae004c146d1a43fc5d424065466a0c0903230e55d180450b607c3d8ad474278e98861f09d0028fd0121a0fc1671d20655288a2b00710e2320340590281b0001d4a609805a4bc000c90987bd1e022324680050442d00b05a8210404809a2274d08281700b3168183882d001838162ae5a71b56b2da0640054d97d0e228081800c64498943ab05c088979822661794f800282534051362404a8b402c01662d0307102a0030702c55cb4e36ada2520b4108202406f49a2274d08283883004a003192ae5a64994502c002a6cbe8712b228081800c64499453ab04a8840c00e28c5848906b2a801c010266d8100cc0b804ac140060e05809d5c2ba564a280282b28c4482826300183816027570a54818260d2018dc16921aaa1631600300388f14b07a8916920b00ea60418b7640100cc000c1c41013aba564a2802b8b04a1a4031b83da5a401a3521a52c1e977374c80b405e53e00023933030c9cdc95500e0098288316e27132a37001838160275751b55981f10cc74678195101254384a24e8707c27427a09c0009829e2540b262,
0x1036040150911ae08cf384f3c8640f71de606008a48130000b55be0e200a4c16a0d400850e617f15e0f00f028040094130244388c07a884036088059db0d201979a8f01a0008b0ff026003071041fe75d5e2af3b97a81518c0583700b10b0243380f1ea034e0c180bf03a1c4668170018caf50092ea0889985e53e47cef11600ea681a84f2923ac978000805201102d0000b55be0e714e4549027002010be9e901242c091ea034e0c5f81d19a05dc10ce03c7841800b0e20b06e01604e08d98168122e600634000ca7c002990543ac200032900702794953400016ab7c1ce29c8a920100b4de036116234b60460c02100d8130520741402004a0981221c000a4957abc52a5d01380d000d087faf3556b118e2aa0d2018139de6405a00380005a40883100bd402001904054a3d55ac4636aa80680048e774005ea01000c820ff3ae6d41390d2d27b557a8f3bc01d4bac65502e0068002fcd38ee86900caa5643202d0100a400005a4088338a5240200281c2d0cc0208353c0008119060e00ec093844260a82413b1b44945f0160e81181481d0f63941e01e3783dc2ea5606c04cb60116f4dc00da4f0500801298a0380981221c04e0016d02c34058c2413b0ba5b0051371e83a03883440c23c9c9bc0ac16c0881b1ea9581b01304ede9b824f0500801298a0380981221c000b695902a0ec4bda108d27600c1b9d400017c3803b024021b60100c01181481d3780d8098f70bad696696c0500801298a0380981221c000b68a68270c40700016d04c1840b8002de094470160005ac122320240004982154004c0017304069c0980080007ced013000ffc0f153026001fe81d1aa04c003fa038698098007f006857013000fd80ba85026001fa81648404c003f30240481380013004d1e1910dc20c038021d41d89780068432c4f86f2c6680c6809028cc1be81602e4d0dea0a026911180450e65dc018086d81803305513a069440cf,
0x10bca7c0017409607ce21d73100682883e1840b04c89211e3d87a80a016488680e80e21f5409bc06c04c3802a076049ad2cd0500801282201c5a1be8470d4008c681401808c130244380015782d022de88337003693c1402004a0880716808e1a8010260488702fb7d31a05006023000abde702a3c00240780070e08d8281c0180008280f05a0240780005a0309c1210640709500104e010f080a5c0039c18cd02ee080582c0e208c858121b80585f81d19c0780600005ae180794e12e010138b107cd243f1d856c0dcea00002017d4088b2d81587a8840362441502903a6f01b0131001f4910d00460b40483b024d696680a0164e0908320383a03880e050080128260488701600005a5d00600306a2240780c6800194f80008235dcc0090000b5ca02a2fa038388002560100200e0004b41383001c0002780b0160700063301c0380e0003be0080101c00041c048090380001581400201033815028e0c5f81d528321c28300743700b07119a05c1402004a0990981b0488700060f0384886807d038010be8f56e0de92796c06c04c1d8120780782581f1e8d59ad2cd0140c11f9c112209c170e80e202c1402004a0a81182d0040981221c03200016ab7c1c0c8b43300820d4f000005a419c382d01ea7c00003112e60bb84106a2306b80005a419c5b9404e4158588d6400402f94f166541512810e600428a7f1160442d8560362650200a0e24dc478f63782000004e2584a9592fb28c520a52ff0e8bd98130545321a5381c0fa4886800a0608fce08e80e202c0c880076048de0360ac1cd4b884036245cc00c6800194f8000060707a8136b4b341402004a0a811b302d0100a403500e008279490d609c168b804c0910e00005aadf0738a05c0040217d3d20240110b0247a80d38317e075c102c19c079c28300743700b07119a05c002b7c1cabcba82a002010be8157062fc0e8cd02ee086701e3c20c0058710583700b084,
0x14c804cf080b0e20b06e016050080128260488700014c2ec0a9b60030101d8978006840545cb492420b05d14e01402c3f92a0e203800071248b717f9290108a4a7ab60241d4858280400941303b0240910e0a32cc7e8fd9100260017b80705c01c151bc00053038074004378161951164c0410280400941337a0040910e0130001d03794c294518170de05865445a601040a01002504cdc01221c02600037947054650668174301585e0820500801282649e0910e0130001bca58070469580881b0005303a06f290518a50022c8b653580a016384870e80e20396e8da6ba0248c0aa01e1eca80b300e0f00f0050180514701c0b61587a81309022cb60be02c0a010025032008130244380003787445253c1180a29c410610ee00209c0201a70608c1481d1d00380280c028a380e05b0ac1204596c05008012826048870478f61ea06409b820161c4160000de8a4a7a8a5bc01cdf8aa07a01c0480f0a01ac6fa080141c40597137c1d0ec07e0001bd1494f60080c14ade5ba08c0380901e1401e8aa37e820358df3268f8050710160600028a406b5c14ade252b700d3844d6b64c9a3e37e8200501800a0514701c0b61590c19409022cca8de10404c9500e00209c0238317e074668177043380f1e10161c4160dc02c0300006f29ea28ba81901ad098a92a0e2039a085e53e0000a9865b80643909217230816000514b5d6e2de2520a425818318038858123d4068b401500209c0238317e075c10ce03c784058710583700b0cd02e08c0006f4521d0a7a8b004630162d74d4d519225300e2dd1c9b926c480599500f65b48f1c43ae6200d16802a00413804706a445f0160780784c89201402d1f1931d01c40707e3b01d100961030008dd9ee3a09d404a63446b381680f00a0300a28e03816c2b0481165b01481d05008012826048870478f61ea04c000740de8a4a7a8b2e808c008270087a4048481165b0088b00b206c2d0b2,
0x100400038a290328893b898006055b6069000d0c00827008e0d323850163700b07101a021a102201c9b871126180444e386008c2d0cb0bf03a2080987d1000b06701e050080128260488701532001217c3800700400038a292ec0483b12f010d08468ef0246546f02c00209c023834c8e14058dc02c1c41503102004407a49006088070156d802430046168658158820266f09fa1003217ca102d0500801282605c0910e00200053c118ef0245b000827008e0c15b820582cc7303c03ce14059643462f80b0710542343b12f010d080183704217ca102d02adb00486008c0a40e9bc046b61ad2cd004000a797705c6f0118ac0fc0c40801101e9249fa100040a41402004a2fc0e8260488700014f5ba0ac018156d81802302903a5dc0483704217c380070e64e4de0361ec23dad2cd050080128260488707a8cd02e04c010005ac0a8ea008000d8c10a9f010001b800600c024001b9000000048001c20200400900001c0aaa70040011181154c008002210209140100043e03c080020017ac0483605403c098002980080500b4786443f8e80e2038b638403816c9c88f012958440171b44945f0160e81181481d0f63941e01e004045bd37003693c1500c0005303a00f3a80000a8371446743e88000e0283f81200209c023830fc2b01481d0049e0b603c03c120773490164847407101c0b12b036026045bd37003693c150210005316b8096161c90211d2d4c3c028df0a02200b8ef64011d319ae028024078a233a1f4400070144dc7a3840383689287408c1ec728110360307400e00209c023830fc2b01481d7040b0598e6078079c280b2c868c5f0160049581b0136f4dc12782a0e2000a62d756e0843b12f000d088e96a4c66b80480f0060201580502806895384038048ca8de4b436892a0c45e1d03d81143a394889c719c0781782136c1185a196104008710d90360b40380c2d00880701500209c0238317e07466817,
0x2a380e004002000000001e8008030005640049080100c0015b00026e0a80000090c0089c02c000002450010141c4058010001280014f0000480004d0024140100d000ed80030b01200001801000a580107300e0080028e00023400002000a4801856006014003d200e22c09805000f58001bc01c0000006e00a01406014010000130041c4010038000ea0380d01000c0a80900d022000148080a40400100079e01190009020000d980100209c0200f0100380012801a860068005f400cca803000bf80996801204c0028b020e0c058110e20a80012701e784058710580400012301c6501500f001338068de05803c004d20068440e00301a080118040008080302201c0240300001204c6701e00c0016f81217e074030005ba0446e01600c0016a8101040180980049803dc401300c0011380d5940180024b0069903880b04000c0980024a0201402004a09801824438000ba00600a0300a018166541510522d01cc00b831322494701c1e84dc151212700b00514e12e010138b14fe02c1e01e0fc7615b0090bc0185917409607c4596c0ac2200b802052074de2d80000207407101c000bb80359ad68018004500217d01b01c0c40801101edf9c402303800800827008e0c5f81d4c804dc280b1b80581402004a0981221c0e20a8002282ec00c1402004ae200982622e1c41881002203d5b8e20e001c0c802048870000710008893b898006055b6069000d0c00827008e0c3f0ac704e14059643462f80b07101a021a10370429b81b01311005c300460520743e8800582cc7303c03c0481532001217c38007]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨2, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 3 → Bool => f_4 (insertBit ⟨2, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 3 f_5 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_5 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (2 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    9 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126401__k10.Helpers

theorem PEqualNP.Outside.V_meta_126401__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1143931760365535471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1143931760365535471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126401__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_126401__k10.Helpers.lower_0⟩
