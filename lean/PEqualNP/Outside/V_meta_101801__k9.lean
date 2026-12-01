import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101801__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282346559300692482839639341343440896 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18441958926087680000 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4210752192 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (52424 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (65528 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 5 → Bool) : Bool := (4294965952 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 4 → Bool) : Bool := (65480 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 6 → Bool) : Bool := (18446744069414580224 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 5 → Bool) : Bool := (4294901696 : ℕ).testBit (tableIndex x)
def f_9 (x : Fin 4 → Bool) : Bool := (65272 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [14, 13]⟩], 15⟩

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

theorem upperHalf : HasCircuitSize 7 f_0 9 :=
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


def F_3 : List (List Nat) := enc2 4 2 (rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089000000000880420380000000000000087000000000000000004308510820c410001020804000003e1fc3f07d000000000000000003e07b0f41e43c0770ec1d43a0730e41c43806f0dc1b4000000d81ac350690000003406700019800000000000000000000000000000000000000000000000000001940000000000000000000190000000000000000000018c0000000000000000000188000000c21800005f0bc1740005c0b60002d01e0b21602b8000000000000000003400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b0000000000000000000000000000000000000001542a000000000000000000000000000000000000000000000000000000e81c00000000000000000000000000000000000014c2900000000000000000000000000000300d8000000000005101602800000000000000000a013c000000000000284e00000000000000000048000000002680009800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000258000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250000000000004900000000000000000000000000000000009011c0000000011800000000114000000000680000000000000019030000000000000000000000000000000000000000440000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043000000000000000000000000000000000000000210000000000000000000000000000000000410000000004000000000000000000000000000000003f0000000000002e0f81e800000000038000000001e000000000000000000001d800000000000000000000003a0720e01b80000000000000000000000000000000000000000000000000000000000000d8000000000000000000000000000000000000000000000000006a00000000000000000000000001a03300000000032062000000000000000b000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000178000000000000000000000000000000000000000000001500000000000000000000000000000002e000000000000000b416000000000000000000001580000000000000000000150000000000a0130240440002905009c130000000000000000000000000000000000000000000000000000000000000000000250000000000000000000000000000000000000000000000000000024000000000000000000000000008c00000044000000000000000800000000000000000000000000000000780600401000803]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x8000720101b85706a00419802000000299f30bea080080006a0040d1e80b89e401000066008170c800200141001058320008004f2008008cd0b032c130c500430c080c7006000640010000d4288330349e816a790560dc2b8390087ac2e9e80b8000638030549dc0100018a008010320000d4050370ae0e4021e70b60013b80200a4a41a12502a49c192de092b5c0c2db08c010010030906ec0924f04624801923022024041d000e6f8201b700cc800630e038c1c049e70b67b82f20009a5680726004a01c0f12b0400013b83300400c4b82112a03d2404448e05c020020060644c87b5b20c49400524a0509381336e019838093700598400b246044048083a001d9000c0640001a80a13607c0381e7e6034958204c0094ad00e4001341c80406e15cf385b3d01700027712400c018990f225c3b0950e826c0fbf301a0000409224a0500ba4601e0100109400600c0c8990f425c3bad90606dc033070126e00b308016024041d000ec80060320000d40500703c26c0fbf301a9801295a01c800268390080dc2b9e70b67a02e0004ee2489381306a498029290664940aae6094b6823ad70300100100308a95c1224b0446dc03307012718213160aa48c0880901074003b200180c8000350144ac1000703c9801295a01c800268390080dc2b9e70b67d8300004ee6ec498120062643c0970ea254398930e4fcc0689b03e000041230220001981b06a1393f8144e80a41b857072010f705e3ca168000c3020010f181d4e6040000390080046481318e048628111860406582619a160002730200080184b00a130e882f012221488560702140381e4c009578036400136118432b4038000cb04c00c4c82812e09c4a8261260944d81f000980128052520e49383824a0dc91836256080002f006c038ac8842ae20caa8822a6204650862ba166118437e60340015a01c1a9f980d0004ac100697e60340009b03e1a1f980d00001c0f00119204c6388718a0806180d4e40101c00006a1501980b6241058483d2b0038ab81f2aa078a983a2b61c46587019a160f181d06e15cf985f3d0170ae859000fcc0680118e04862820186035390040700001a85206602c648806140f98483c2a60e8aa81e19a160f181d06e15cf585d3d017211843000328ab81f002314088c301a9c8020380763240f8c703c54c1d0cd0b078c0ec230860006515503c050610014fc06c6287d0640006381e19207c1a85060c0ec668583dc17a1184306e15cf385b000328aa83807601139810070000610010660701a84f1921fc6387e18a1f18783f6080e8f181d06e15c668583dc178f285a84610c000ca2a60e832b6c09a0010004d0c8db0268003ec18031b6c09a000f985f0c4db0268003dc17830b6c09a000f585d0bedb0268003d01702e36c09a000f385b0b4db0268003ca1680eb6c09a000f181d0dd08c218002ba16436c23086000668580d908c2180006e15c33423086001b604d0b0da82b9b2086db40e8060ce78826bf20de0d835b630b2d942db670bada42f36f0c000211843]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 3 ≤ t :=
  size_of_unsat2 4 2 f_3 (List.range 16) (by decide) unsat_3

def F_4 : List (List Nat) := enc2 4 2 (rowFun 4 f_4) (List.range 16)

def c_Kw_4 : List Nat := [
0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000000000000200000000000000007f000000000000000003f07d0f81ec3d0790f01dc3b0750e81cc00072000000000000000003887000000037800000000000000dc0943686c0d61a8000000d21a0338660000003286400018c00000000000000000000000000000000000000000000000000000000000000000000000000000000620000000000000000000000000000000000000000000000000000061000000000000c017c0005e0ba1700005b0b40002c8240b015c2b000000000000000001540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6000000000460880000000001400000000084088000000000001001e000000000000000000001c034000000000000205200014400000000000280000000001000003e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013800000000134000000000000f0000000000001d098000000000000000000003812c0000000000025049000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c000000000000000000000000000000000000000000000000000000000000000000000000001180000008a1100000001810c210000000000d80000000020800000068000000000002000007e000000000000000003e07a0f01d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a000000000000000000c800000000000000300000000000000000039000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000000000000001b80006c0d40000000005c05800000000000000000000500000000000000000000048000000000b03402a050000330640c418000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e0b8000000000000000000000000000000000000000000000000005a0b0000130100000000000000015800000000000000540001482804e0980900700400c00806]

noncomputable def c_K_4 : List Nat := unpack 11 c_Kw_4

def c_P_4 : List Nat := [
0x10023342b8cb022314048c3010324000c7004000000164f0000000c90000293c00000031c010392500196c04c24e1b92480712c0084c80c24a0604a82a24605c498295ae0712384b5aa06d2284a37002cdb81a36a0658400460e03d8280d06800019810256090020057e605004813136088ad0303d016cf385a3ca1641b85607200c002780000189487024e1bc918175aa06cda81960a034928185ae070db81a60e03c958247e605004813008014ad0303ce168f28590000d44c80c00a01c1000902600c060000080140109505824c1589902425c03a4a09a9200e9ba08a6e005b0a0a4c20020340000cc0827b06c9e40b0c800231c0609b044568181ea0b87a02d8370ac0e4018c3010314048cb0223342b8000060300109505c24c1689902425c03a5209c9200e9c208c6e005b120a6c20020340000cc0828306e9e40509b044568181f20ba7a02d8370ac0e40180000631c060000660841a80e4f60d53b00906e1581c8033d4170f385a000314048000660841a80c4f60d13a00806e1581c8033d4170f285900030c0404f4c00bce80130000240983e606140d9049068000040050661500181e00a07d908472b40c0f182348604c1b85607200c038204001453002f5e00cc001d00260084c82812e09c4a8261260944d82200090c098033c608d398130000e401813192054658110009cc0987e7e605065811000568180302b4044ac87c2ae1ecaa87a2a61e4ae858846120000cb0220140181e00a07ce8838012201488550701f611848400145780334c00bc0382000032cad830004264190970622541809305e26c110004c00bc0312907a49c1e12507648c1d12b048001780330cefcc0a000256090333f30280004d8220cafcc0a00000e080098c902a9c80183802832c121e3046001f981400231c050c501230c042780089dc072750183243c0340000cc103090845600895702856c3695504454c1f8cb0483342b9e80b679c2d1e50b308c240370ac5742c0007e60e00a00118a024618084ee0393a80c18e1d01a00007200d3981306608064877612104668573ce168f28598461201b8563c608cf405b000328ab81400231c198c502830c098cd0ae000650c84e604c008c502830c3fa720060e0000330440d4078c90ec31c39b0b088c182015307e3342b9e30460dc2b1ea0b879c2d4230900006515504400d39813070000610010660881a80d1921d46387218a1c5858436080fcf182306e158668573d4170f2859846120000ca2a60fc3136c0a2001000510c2db0288003e41743036c0a2000f505c0bcdb0288003d016c2db6c0a2000f385a0b2db0288003ca16411b6c0a2000f18230d708c240002ba16035423090000668570d308c2400006e15831c23090001b60510aeda82b1b2090db4118060c878828bf20d80d8343630b0d942d3670b8da42eb6f0be00211848]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW_sound F_4 c_K_4 11 c_P_4 (by decide +kernel)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 3 ≤ t :=
  size_of_unsat2 4 2 f_4 (List.range 16) (by decide) unsat_4

def F_6 : List (List Nat) := enc2 4 2 (rowFun 4 f_6) (List.range 16)

def c_Kw_6 : List Nat := [
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085000000000001080640000000020c41081000000000000000004007f0fc1f43e07b0f41e43c0000ee1d800075000000000000000003a0730e41c4000700de1b83686c0d61a8348680ce198000000ca190318620000003086000017c000000000000000000000000000000000000000000000000000000000000000000000000000000005e0000000000000000000000000174000000001700000000016c000000b4164000580ae158000550a8000298180a414428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e138000000000000000000000000000000000268000000002604b00000000000094000000000000000000000005c0b00000000000000000124000000000540a00000000000013024000000000000000000009004400000000000020470001180000000000000000000000228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000010c000000000000000000010800000000000000000000000000000004000000000000000410800000000000000000000000000000000000000303f000000000000000f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a00000000000000000000000000003c0000000003b0000e80000000000000000072000000380000000000006e0d81a8000000001a000000000198000000000000000000019000062000000000000000003005e0b8168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000000002b05400000000000000148000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e00000000000000000000000000000004c0000002500000000000000000000000000000000f0000000000000009011800000000000000000000700000000000000000000068000000881080c016028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000f80003c0000000000000000000000000000000000000e800000000000000000000e0090360680400700400c00805]

noncomputable def c_K_6 : List Nat := unpack 11 c_Kw_6

def c_P_6 : List Nat := [
0x20100380b0120000180100a0080000007a90c041b200200001801088bc0081d1004000028021080e0000ca006000048000429c8008ca006000d900104e32801a91004000e88020129c80080019400c27a0008c0e000000522008019e302e0e0000004e40040395b0fe5643f1570fa5543e1530f63280015d0a508c1f00007000021a4f03e00802092004014200950da264388970deb581412400c4a40780900a6f81d9b806c6f41c9bb0706dc199b3060c3826308090c3424b0b02cc1c0930308a0d0000330269fc12a790463200095a10030c060c501a31c0700701626c0a3f301490c041ee0b07a02a9ed0ae7ac2b1e70a878c0b8370a0334288000703280001124c0189181501201495818486020001b23746e49412400c0084986b1321c04b86e12a1b04d8147e6028000082460540109503825c0f09303a91c1fa4d0842643980400800c07ad905426c0a3f301401c0580036c6f0dc80825203c0109903625c0409503424c0c89b0280012180800425c040931022544124200a0200200508200c078990e4b6815ad905226c0a007016fcc050003646e8dc92224849c088062520bc9382e24a0b49182c256060002f00200001a81506604d3d00e4f20881b8503d6158f40550000e06380e0000cc26835022a0c1327601a0dc281f20b279c2a000070314068000661281a8104fe0913a00c06e140f70583ca14c0003818603031bf3014000958180c4fcc0500013605030bf30140000380b00231c070c501a30c0627b02a9dc08a750203243d0340000e401a730120cc0a30906a560039570305541915306256c350cb0d2334289eb0ac79c2a1e50a708c1f0370a078c0b9e80aa574290007e6028008c904031c058c501430c048cd0a2000652730120046380b18a20c618184e400c1c00006a058198141921e5850376120d0a98312aa0c8668513c605c1b8503d6158f40558460f8000ca2ae060008c501430c0c2720060e00003309c0d4090c90f031c3b313078c1819153062334289e302e0dc281f20b279c2a42307c0006515506400d398090700006100106612c1a8471921dc6387518a1d18783a6080c4f181706e140668513dc160f28538460f8000ca2a60c42f36c08c001000460badb0230003e41642e36c08c000f70580b6db0230003da15c2d36c08c000f58560b0db0230003d01542ab6c08c000f38540a6db0230003ca14c0bb6c08c000f18170cf08c1f0002ba1483342307c000668510cb08c1f00006e1402fc2307c001b60460a2da8281b207cdb40b8060c0788233f20d00d8323630a4d942a3670acda42bb6f0b20021183e]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW_sound F_6 c_K_6 11 c_P_6 (by decide +kernel)

theorem lower_6 : ∀ t : ℕ, HasCircuitSize 4 f_6 t → 3 ≤ t :=
  size_of_unsat2 4 2 f_6 (List.range 16) (by decide) unsat_6

def F_9 : List (List Nat) := enc2 4 4 (rowFun 4 f_9) (List.range 16)

def c_Kw_9 : List Nat := [
0x1000000000000000000000000000000000000000000000000000000000000000248000000000000000000000000000000000000000000000000000000036a0c8001b4000000b612b3664a80000013a00123800000000000000000002f80048c0000000048a0000000000000000000000000000000000000000000000000000000000000000000000000048800000000000000000000000012185e0005ac000000009092096a00037c13169114000b41672526c92000004a6c4b30000000000000047e0000001e47c6c0000000000000023d4780005c9af1bc8ec0023a1ba2706e0db000404801ae1fe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002390000011c000000000b284846e2240016446c8d400000136000d6800468000000000fa000d623325000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003691909a1fc364939260001741e87c08e2205c0d81ae000371ab1ac58c002311aa0000005c0002dcb10000008c06a0000782d83692545e490000000008b80022d3548b115800000000000000000000000000000000000000000000000000000000000000000000000000000004541ecd4923000000002292c2000d4228000000d38001a6000000000000000000000000000000000000000000000000000000000000000000000000002c0000d3000000488908fd240348af8000b6000000001320000006c000000000000000007e2272bc575131a500069112a244460000000000000000000000000000000000000000000088800000000000000d1000000000003463400000016a00000000000000000000000011080000000000000000880000001300005a21f0005707d91f2b60010f00023c0000000043a8710d800434864d121800025c0011d19e85c8e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b0000000000000000000000000000000000000000000042c000670383421190a831428568000000000005980019a6803d00033e0000021308a000590000200000000000000000000000000000000000000000000000000000000848000000000000000000000000000422000000000000010800033c088000870000003c8960005640008607656042878032000000000004681419d0600000000001c000000002ae155078340000000000001e0000005a03a0e8178fa09a150220430000000011933883858a0d41800000000000000000000000000000000000000000000000000000000000000000000105a0a00000000000000000000000000007c8002ac14c5803715e2b800209000000cd80015a55400000000000662081580000000000000000000000000000000000000000000000000000000000000000000000020700081800000000000cd0f8332660aa11800065d028cb1561ac4aa042a6000000000d480c0000012800000000404149008000000002c8000003dc7b093400658ca9ff00045c001522a2540a7800000000000000000000000000000000000000000000000000000000000000000000000000000003fc000ca077000108000003fa0008b0aa000000001fc098000000000000000000000000000000000000000000000000000000000000000000000000003f664c490ca000538fd0911203d442000000000001f905c000000003f07dcc90000a2000c899029a7d8c798e000530c6915228000000000000000000000000000000000000fa80000000000000000000c61f43e620c0000000052c001f2316000f898a00000000000000000000000007c000000000000000000007bc7a0690003cc79113224000f718911e444001ed3d87ac548002203c4878c93102a00b01a0180a80381200c02806805,
0x100000000000000000000000000000000000000000000000000000000000000000030c00000000000000000005960000000059400000000000b2400000000b20002c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000798f280000000000000000000000000000000000000000000000000000001e430a00000000000000000000000000000000000000000000000000000005280000000000000000000001632c5000001622c3000b080000000000034149582520870c8000000539840ce12c2c0570000003b14730678d600000000000000057e00000000000af95eabc3040000000000000000000000090782bb574ae55c2b73c4ad800000000000000000000000000056aad159ab2562ac0002af00000000000000000000001de0d8f09e03be77847181300774ee2ae55aab1559db3b4764ec2aa55200000000000000000ee28c434769d728a510a1aa8218509538c754ca9400000000000001412804fc9f0a62fe4f49e1d6276a909d1d5104a8c1180900008408aa2216a8476050540a7d4f000000a754e29b534000002990300040a800000070018020080014c0c652e0014b00000000000000000000000000000000000000000000295000000000000000000000000000000000528000000000000000029300000000000000a48000000000000000000000000000000a440000000000000000520000000000000000028f000000000000000014728d0000000028c516a2800000000a2544000000001439d450ca15422830cc00000282000000000eb3a60000000000000000000000000000000000000000000000000000000001408000000000028000000000000000000000000004e40000006a0000000018a2953f80000029000000000748bf0004fc000000750405f400000000000000000000000000000000000000000000000000009f4000000009f0000000000000017c00000051800000000620652700000002d0000000007409e000850000000b00b9370000000017b0000001381b212000000000169ec0008d0829e800000210000000003a23a93c8e93a0000000000000000000000000000000000000000000000000000000000000000000000001cf000000000000000000000000030cbd0000809e13b9ce1020a53b000000308000000004d883800000000000730e4734002750000000000000000000000000000000000000000000000000000000000000000000000013a1cc4e6000608004e4000460641d09c40013518072c9a03f0947280000000018c400bf4e09bd3726d000000310490fe0013626b0289a88302b392720e38a21420000000038c9a5340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007153380017c5e53300020a184000000004cd32800000710738004c8000000a009c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e1800384000bc0bd2ee98c0f9c11783993110413e985300000000e41f1c0000000001bf000000388560000000000001097cbb1320fc9792e9312060012e00026096c978000000000000000000000000000000000000000000000000000000000000000000000000000025a000000000004b2000000000006f8de8001ca0012c0000006f0002570006ec00000000390001ba000000000bb000000001750000000000000000000000000000000004ac000000000000000000000000000000000954000004a80004f0004a6000dc8e30e0389292512e822d280e12e693cb900049c4b85d0000005c5269b8000001260e00006dd2580002640819800000000378600005c0db24a2de0012492d2dc4b0b6800,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea0007a400000000000000000000000000000000000000000000000000000000000000000000000000b35661e8000000000000000000000000000000000000000000000000000000000000000000000000001e730e00000000]

noncomputable def c_K_9 : List Nat := unpack 11 c_Kw_9

def c_P_9 : List Nat := [
0x10de0209d418222418089093aa43c00800e3cc548510c41685c0ca1143283d0c20d34282d0b80042545cd09a141806507ac3a2c0c90593a0080100486f00617d08ac5830446098c820c044869e42166108494900e00c878014260080071e61ec54a12464864ed4800627a2449d8c989c708a0944aa657ca2800001d48a103c6960e49f2453843249d00689c7089e8c62825089f941aa6694a2800001d48a103c6960e5209ff1da9180a83d2ec914a2a432189047644c29a9240b800ea48f98ab492867f8c82773b41b00486b0921c409c811291eccaf871d61bc9c80061fd493eb766fade9bc1780725ccc80292ea7fcb89942de7f8bda3b0005e0bb1728f67200aa4528890ca194000c4fd47b480796114713b0a09044c13d05a91c7d83d00e50cc84490ab53c1c44b07b52c98c470fa8fd15b450b65bc2c3470da5c449b430765dc7ad810c31f4245830c51fc3fd7f0551ece41450009240b80061fd493eb766fade9bc1780729d8369901f89100ad5038090c85c4d11e9240b800ea40e51f03c48c901a493f51e1a8ba0299004d0b9a402f68ec0037d2f09d8369762e05bac228e14e9ec1aa793c09dcefa753bc9ccee978577e1c75a7f47c000d67525609f1318090d61243898290225037939000df53b06c2e6984fac820c65e47706a013e1c7586f272001bfa7d0d85d8b90704ba024369c80e21d63d0f50de4e40030f6ec9e835177488024369340e260a408940d60f837939000df53b5842e69000486d0fe1c4f147e1261bc9c8006f49d03517140c024368480e2afe3e0580de4e4003784e41a8b798d31a504a600028850a2394c00c4f44893b1925044813f11f1385e44c13c0d80603d00e50cc800061e0e8a2038684d2da4c4640a05522945486431208ec48e3eca118da96638a094c28a0012481747e8ac0030fea4c781c3426a511cc70292ea818b8a052f68ec001782e45d8b74853f60a4ba9982e254cb79172f68ec001782e45da419f54c715cfd83c018508c68374ba504a603b02851400000ea4c781c35268552e2398e00c4fcfa93d31c4ecc6800288500a144731a6389e00688c01c9dabe0788b0a18ec2825089f94128a0011fa2b001d481c3486849051688327401a26a6127a3181b00c076050a2800aa03449f941282508a18ec001d481c3484820f116007078a922398d274018a19d6282a9c9faa627aa94a2800001d49a123f45605523a2d48a8b1219a94828ad1fa2a00092196d68454a6fc38eb0009fd1f29af0e3ac0017b476a67c38eb0001bc9ca403521325700a1480145087413e1cee1244b72599561875564e554a3e54e8ed57aa25627538f04f566a8fa90eb75674c51a7a776a29d828656aa0c007871d602cd280d34603a59816962068d3ab11400145280a95e9004f873352ad2dc92835e4e4d688135608b8f04fea43acd8a8275ea15d6a84f7697851a7a75674dd8286001e1d5593901669c299a508668c211af2726b4409ab045c7827f521d66c541000f0e6a257a40016694219a30ad2b8050a400a27c618a10566a5599a75616ed205b647c6bc9c9ad1026ac1171e09fd4875aa74766c5413ab3a628d3d3b250eebd42fbb4bc003c3aa947c02a57842148014d100b13e30c50826352ac8d3aaf34aabadd969b688ecd793935a204d5822e3c13fa90eb75674c51a7a362a09d928775aa13dda5e001e1d53a3b52b8a1348007909a54a6284d2001e128d5278a13480077ca31496284d2001de28b5238a134800776a29486284d2001db28951f8a134800768a21476284d2001d92875198a134800760a1944e284d2001d7a8550f8a13480075aa10e9e284d2001d59d353feed2f00056aa0d4f7bb4bc000d8a8253beed2f0001469e94b7bb4bc003142695078894130e2038954200618ad092f62750bc782783a036dd934e293a7d487586e530ea93d7865402894e61b50d8754461f51588545e2b51a003dda5e,
0x153c044838a821223a0a8df82e2e402004006a700486f830a440380321e0040071e62ac41893232184294e93b4180648401142256d078fa20e20a8e0e084c6ed0980241685c0486f830a4487801001c798ab2321842801a9c08ed5c5ed9207f57c3d48f0a40013e9770721b62d247716c894d9c06a61f1a386db1e1cac186270e179bd824b861d2db82b140a605280a95ea65a285bb02185bc81db6a8f0d6a96070791a403c6860eec2134afe0a95796755a599559280d8026dc0de0d6125be2839022aba9808e3e04159187776a29d7a8575674c379390009f5bb3612ee1c18731453402cd58f935e164d484c34e14cd2843346108d8a82000dd9871ac95ea64059af0b268c211ab3066a4331a70946942bcae0142914c0a104caa51e1b1504eace9bad508001bb314554ab1571acb6a8f0059a50f068c4a9ab1086a43b9a70312d8324b409c278029af0466c5413b250eec1430a34f5eed2f2b230e0018a1ac1402914c10813c016da01d142069bc061960152c005b688701a3a956a67e45280a95e0e7a980875aa1051a7a56461dd59d30009f58a06d684d241c9ad52c4d84f005b6c090508166f418a59027b041b5d7a851469e9591870009f4369ad148d1d4a97c13c016e105e14207dc307297c112c707c776a2851a7a56461c0027d0da6b4523533f24e90501901204908ac441eb0906ac18263208301121a790859842125249d00627a3192001548e481228fc48647ca089027e23ea81038982781b00c07a01e2394c2867e41d81428a0012481721e0050980247e8ac00752e3cc398a3426920e0f20659984705200535802cd7859142100d484c34e14cd284334610a571a5356a4c4f873b72095e42691469e8d8a8275674dd828656461c0027d6ecd843830e628df14185db74289bf88b96e086c38d96965dea99a54800552392048a3f12191faa040c1b00c07a01e2394c2867e41c9c00d4024368bfb081711fa2b6a6111a403a68e09da181c35802cd381835203cd280d34603a5a02c97e07e59816962069a2a9435e08c5000514a0281d81428a00124817ea6020d5a9313e1cedc82556461dd92870de4e4d8a82760a19dda8a75ea15d6a84f7697851a7a75674c0027d0e0c398a37c95c6940603713c0f403c4d3f311cc7800074c398a3426920e0a19f902a91c76a432185080313f380914691410969044c13b0a04f41683d00f56c4fc5709b53c1c4490ab12c1ec470fa5140024902e8fd15800ea4c51a234268cd25a9039380482a81c048ca3e2688f001d498a34947c0e41e24027e700c3ab11deabd5d2ad572aad5c2a956ea9d5b1ae578ad541fbb4bde1c7580056461c059a70306a4079a501a6b42a1a301d2d0164bf03f2cc0b4b10346bc118a000a6c5413b050ceed453af50aeb5427bb4bc28d3d00068aacedc09e3542914a0051420b05280a96a212578f91469e9d828675674c0030e6296e04f1ab52644c83011212452189020100100288a830a458a9e521aa4085a180061b99619b93073c3524400e00c87801a2e68509802e3e040003956ec5dd3d30f5240448491220e4440010e2144320c2913ca82d0b800e3cc3c8510c62a794020092040141943029704c8780700600c3751734284c01000e3cc3d9690d5200100490200a0ca1818c8263c0038030061ba8b9a14260080071e61ecb485a1802242487107191048190040080250c00700643c008030dd45cd0a130040038f30f62a8288610a3ca0448490e20e3220903200801004a1821a794859e300e00c878010061ba8b9a14260080071e61ec54a120a48c4f4f1811212438838c88240c80200401286105a1721a794859e32780189da9028250d2101548a7089fa8f4827fd238fba964c41c2050760512481700e00c878010061ba8b9a14260081e80788e530a19fe47e8aca2800001d4b8f30f684c55a4b4b4320448491220eaf60c86f0004398a90a21882804a18,
0x10009f4bb870072d25a114235ac894da9b48ca3e2d87647e8afa980807a01e2387d0009f4bb839692d099138b0da9009fa9e0f55785ea4651f16c3b13e00c50425a411304f41693b0a115c26d4f07112c1ec490aad581bb53088d1c13b450a93081a4bf03f2cc0b4b10342800289f188514003be518eed453af50aeb5420a34f4003a90396928f8a103c35a291915c649a02cd584534e0c0d480f34a034d180e9840d25f81f96605a5881a1400144f8c4b8e0c5c582891e149919cc0d402436a9e35e08c5280a95ea6486a9f2169438f810362a09df28c776a29d7a8575aa1051a7a56461c37939f76979d59d30009f5bb1770e0c398a839692d08d61cc02a914a22432865000313f2829044c13d05a91c3593b0a153c1c44b07b534384490aad1c36b450b760c5f5810fcdec1237903b6dc15db504c2800289f1876ec2eb7f0c720c7bc7c0a2c5c4eb101bf06c344141511f834906022c489690927747c59d1a23a8300ca0f43a844e600400800d4e1450009240b80700684c0120b42e02437c1852243c00f1f02050cff23f457d4c0403d00f11c3eab230eebd42bad50828d3d3b250e0013e97762a43085039692d08d60a40d6c8ce600b34e1e4d480f3560bcd280d34603a600a397e07e598169620685000513e746e289c71241a4699a6426e9890b984a52a0b08e2100448388284c392958d0a5268887801e3e040d7823362a09de28b776a29d7a8575aa1051a7a56461fdda5e0005dc8610a35829035b2300a83d0e8062765249fa8f28212d2385a4822609e82d8ae136a78388960f5a987c68e1b6c79ccb062f9c385e6f6092e1874b6e0ac5000513e30edd85d6fe18e418f762e2760d8f32100448391082c9363f069624a82450cb63c2ea930b4a3e25e8da1d28a000a19fe47e8afa980807a01e2387d00801001a9c0121be0c29121e00403803e3e04159187776a29d7a851469e9d92870009f4bbb152184281cb496846b05206b646844e61a7484056ae13248231a2c8a92780189f9416a826ac813548a348a084b48e1ac9d850710272ad89f8ae136a6870892156e20a36a61f1a285b9821e6c79ccb021f8d300b70e178d480f34a035bc81d3560ccd180eb861d25f81f96605ada8269620685000513e30edd85d6fe18e418f762e2760d86820c0448488e8f81460b8b9620a74a280049205ca19fe47e8afa980807a01e2387d35e08e8f89791432d8f0baa4c2d002004006a700486f830a448780100e00f8f81056461dde28b362a09dda8a75ea15d6a841469e9d9287f769780027d2eec548610a072d25a11ac1481ad91a11624a8147a412828fd1583d00f11c3e800ea40e5a4b4248c4fca095ba3894108019008011078a50065c80481241a5f90593c8323c6098f000e00d09802001c79873152169402f3860e370cbe48a1972f858b1e53c4294eb13546c455132208a6a8059a50f068c4a9a90ee69c0c4c21492d8324b409c278028a15404354ff1f0206bc11ab230eeed451b1504ef9463b250eec1430a34f5eed2f0004fa5dd87315072d25a11ac1481b54f0246f41fedb9368fc1a65902f56461dd7a850005dc3689f356c4d5181db6a421bc0489600ce3e05156461dd6a840005dc3689f356c455100b356114d38309840d2e3831716a6d91a9d216a792328f8b61d89f00628212d2089827a0b49d8508ae136a78388960f6248556a61f18f8cb68e1b58986968a16d88851b1e1ca45871b0618a3f87fb021863e84870e178d480f6f6090d280d6f2074d180eb861d25f81fb6e0ae59816b6a09a5881a28a00086a9fe3e040a19fe47e8afa980807a01e2387d362a09df28c56461ddda8a75ea15d6a840009f4bbb0e62a0e5a4b423586b8368a1540501080190120490793f41a4f90593d82643d09802001c798710d53e2d2938ba4200640200441e294019720120490697e4164f20c8f18263c0038034260080071e61cc558f10b,
0x138450ca0006276105239602867f09f91527a2a62d060ab870e2c0e66ac11daa09ab240fec80c17140c5c409cb8c0d2e20a39860c26087991a668d300b64238cd5a25a5233d060199063dd078fa62e7328e0e0004010029f242256e47852646a758f8cb6261a5888519161c63f87f8fa120360090d669dc385e35203dbd82434a035bc81d34603ae187497e07edb82b96605ada8269620685000513e708d782314a02a57a9900e00d0980241685c0486f830a4485a5021aa7c87801e3e0411fa2b06c0301e80788e510a2800076052c283c4828b41c941ea60215918777ca31de28b362a0837939776a29d7a8575aa1051a7af76979d59d30009f5bb1770e0c398ab426906b0cd05db74289bf8c096e21ac38d96965dea995f4880552387a48648aaf1046ac11ec903f7140c6e303498611524817ea602159187764a1ddf28c0009f51f03748028436b2291cc5a411ab44a044838a82127ca0a8df84e95c0010e2184298832200a7c80ca0d16683c7d51e37147070000424c550521062e00ce600400a2e8018e0a4c2d28e95b0000198a80863c844ad831b8c0d1c582898611647852646a758982f6220ccd500b34e0625a02cb72095be83ee3e040d180e962068d280d966058d480f97e07d5918777ca30d8a82760a19dda8a75ea15d6a840005dd8a90c215610d61ae1421acd3831b8c0d1c582898611647852646a758982f6220ccd500b34e0625a02cb72095be83e0d40243687270e178d480f34a034d180eb861d25f81f96605a5881a1400144f9c235e08c5280a95ea64d69a7b1c1f1a909fab43492201548642c9f00628250d23921482344a194d27a3d09d883aa22ee268e5b0a0f01e8076925051fa2b6865d486a9f2169438f81088e510a2800a9663d24817ea60215918777ca30d8a82760a1837939776a29d7a8575aa1051a7af76979d59d30009f5bb1770e0c398a839282a7589aa3622a88360096441143583e35402cd2878346255be0253521dcd38189842925b064b701ce5a04ee3e04037939362a095918777ca31d9287760a18001770e0c548610ab086b0d709f3840145081f13e1385280a97c1125a83a95e0e451a7a776a29d828675674c00342690d4cd69a702a91d132452ba90cae24144a8fcd2000490c3aa598f29850cc7800288c3a2394453ac4c2d3110d753c1c54d0e0d1c13b450a92cc0b4b10342800289f2829183eb22536294054af0726b0e61433fc8fd15f530104354f90b4a1c7c083af50aeb5420a34f4eace98004fadd8bb87061cc541cb496845040486b0fc1b42437903b6d4844b00a96002db440e153035c7c0a2c414eb130b553c1c347283c7c0806f272ac8c3bad5080013e9770e0c548610a0726b45232348e27ca081db6a421bc07e960152c005b6881c2a606b8f81458829d6261a63f8be6f609035009b6e4d836a9596409ec106de3e0415918775aa103793975ea140027d2ee1c18a90c2140e4d68a464691c4fb472825109f94147e8ad2089814a02a5783907a01e2387d75674c00752072d25a114235a9183e8051420584f86496409e5b82168c0e1a59ffa9c26051a7a75ea15d9287001d481c9420786b45224113069d21015ab84c9229c26a82c9a50219805f65b06413c0145081696409da303d8b22a62502d278018a0943276a78a280049205dde28b764a1c51a7a75ea14007520728f8a103c35a2912313e4805100aa4528890ca1a4902e003a923e0789192014128648921015abc2f5229c26ac0dda50219842925b06413c0145081a960151a20558b61062405049205ddf28c764a1c51a7a75aa10007520728f8a103c35a2912313e4804ed4f01548648923a9babc2f62d8412740189fa9e4822609e82d48a348a084b6ac11ea78388960f6ad89f8ae136c903f68ea55a99f90d8024358287140c6e324d91e148a280049205d1fa2bea60201e80788e1f45280a95e0e43793956461dd59d3,
0x10005e0bb47b2823f9969184f41d64c9070e03dece1000009f5cab766c25dc7b9162840199619b2825449f95027a53c9d94e93073e328a00d40241e00c0da0a81b930afc0eda10cb07250623944628a6987a924f62341d81428a003a98080de4e7c38eb0009f5cab766c25dc380f753ac4c34b110a31fc3fc7d0901b00486b384e204e5c41473043c9a6016e2818b7b048de40e9a301d7181a5b70576d4134b1034280029ab34027c521a942869509cc32b26bc118a50152bd4c9ad334c887ba451f890c8f9411204fc47d502071304f1433fcd20658360180f403a3f4560ec0a10d53e42d2871f02111ca2145001d4c040392821bc9cab230eef1459b1504ef9463af50aeb5420a34f5eed2f3ab3a60013eb762ee1c18731568432c0313d1524ec20c581cd16830354134d5823d9026b64840145001d4c040004fa0dca113e280e2dc486b3840189e891276106270bc8b4181a50d96ac11ec308bb24200350090daa8d8906f35402dc50316fc174d28783521dee30c4b7430e5b0649681384f005142708d3830346564a2800ea60238f81035e08c37939362a095918777ca31d9287760a1851a7af769780027d2ee1c18a90c2140dca113e280c8cd60a4986565105224aa8400cc1f3de83d0e9060221a80490911c8348e86d54505c5cd1b25ac414ea1300482d0b80400800d4e0090df0614890f00201c01b1a4226a8059a50f12d8321a70606a43bcb409c68caccba4f8278028a13846bc11f1f0201bc9cbb651228d3d2b230feed2f1b1504ec1433b250e000bb87062a4308532335829261b120dea758982f6220ccd500b35203cd280d97e07e59816962068d195934e0c0d8a82776a29d7a8575aa100071e62a430853233586ba618a13841463e848620a74360096261683588ba9e6fdbf05d68e09dbc81db7428a59816b6a0985000513e1925b821b0e365230156962f1208c689e2462502d2780189d8418b4181ab0379846685280a95e0e4a280049205f8f81047e8afa98080de4e559187764a1dd7a8575aa1051a7a75674c0027d2ee1c18a90c214d081e0372844f8a0242488c8cd699a53ac4c34b110a31fc3fc7d0901b00486b100e2818b7b048de40edc60696dc15db504d64c238a000ad5c6689f149c7c0806f272ac8c3bbe518ebd42bad50828d3d0004fa5dc38315218429919ad149308cd0051420d05280a9860de578393585dc4f8c4b8e0c5c58280d40243695f6ae3de4785247e8ac1e80788e510a2800ea602051a7a77ca31d59d356461c379390009f5bb1770e0c39a10372844f8a0242488c887b80b356114d383035203cd280d34603a6103497e07e598169620685000535e08c5280a95ea644f8c4362a09df28c776a29d7a8575aa1051a7af769795918775674c0037661cc8ae31ac2ee02cd584534e0c0d480f34a034d180e9840d25f81f96605a5881a140014d782314a02a57a9913e310d6922b8e0c5c583fb2611cd8a8277ca31dda8a75ea15d6a841469ebdda5e56461dd59d30009f5bb30e684c8a473560da57c028a138427c524c306e294054af07228d3d3be518eace98004fad0a473560da6b4910c64800549e00648e1e89d841abc4122d06028a00124817001d491f03c06e5089f140484911913571ee176dd0a26fe3025b821b0e365a5977aa657d2201548e1e921922abc411ab03798470a418f762e7300100400a7ca4785242256d91a9d63e32d89869622146458718fe1fe3e8480d80243583e6f8095c385e6f6091bc81db700b2e1874b6e0aeda8261400144f84e14a02a5a83a95e0e4d619a4828b6c283c49205c0380342600905a170121be0c29121694086a9f21e0078f81047e8ac1b00c07a01e2394428a0001d814ea60201c94156461dd92870de4e5d8286776a29d7a8575aa1051a7a75674c0027d6ec5dc3830e62ad09a40cb07ee2818d9308f7181a35719aac8c3bbe5180013e9ad1421b6474c2,
0x10da0aabf06c6ee60cd5a0c2f68ed5918775ea15d6a841469e9e42690de4e7c38eb000d213db0f215740f604095c0b8501cf75674c003484f6c3cd5a0c0166b41d1a70306a4079a501a68c074b40592fc0fcb302d2c40d0a000a6bc118a521c27c751b1504ec1433bb514ebd42bad50828d3d7bb4bcac8c3bc84d2001a4376ba16e0d510f1bad081cab03de6b0059af0b2284201a90cc68c2b1a70946942bcae0156ccd72a72d8aa495aab2daab4961b1504eace9ab230e001a4376ba06a85290e2825dc86c7a026000bc3760121c47801121a43c858f0212438838c800043a098c853a4354f90b4a0c88293130d2c4428b0f1eac50551763ea5cc4a47f3931f536c8e2f3209394804e11ed3507041ae2cda37f484de8d837847ae54b7b7d1bd71cd9dbb2d56d8b2db435f744b75b9112d5c66b4b33ad18ce34441cac0f79ac0166bd061a90cc68c2b1a70946942bcc32712dcbdcb22132c0bd0a44166ace7b61306284462ad1b8aac4daa91b6a9c6d5b2171c7c1017906aac8c39b1504ef9463b250eebd42bad508eace9f871d6001a427b6ee60cac9731612647486c0121ac50c7b2825dc4697906a1bc9cf871d60013db777281c1069592e62c24c8e90d8024358a18f6504bb88d0e219dca8962f20d6668650de4e7c38eb7909a40027b6ee294d7a0c0166943c1a312a6b41d1a90ee69c0c4b60c92d02709e00a6bc119b1504ec943bb050c28d3d7bb4bcac8c3800690280d50a44160f13e263b081ed5888935a0e98a084b701ce5a04e13c01452911ea606c1d81ee3e081d82861469e8003484f6280d59cf0224348790b1e04248910722304819419114010020030dcc54abb0e1f2025604b526f2b80500700643c00d1734284c013b050ceace9800e3c6ac52911490cb50b2ae3066a8059a90cc68c2b1a70946942bccd0ca2900289f0e66bc77dd04936e444ab04c66b4fe27d39fd4c0d83b03ca9c6d2a91b6aac4daad1b8284461b1504f21348a34f4ec1437bb4bceace98006909eed9b61306784528655607be6611cf76979e4269000d205036135a7f0059a90cc68c2b1ab30669c251a50ae6bc338a45306b4f7ab1474d0c1daaf4735fc9230f204c543db2c1fc1c0e7d850796708071f040a9c6d2a91b6aac4daad1b8284461b1504eace98006909eed9b614fa73c0486b1421b482b7639f1eca097711a5e41ad7f248c3c813150f76141e71f040cb07f59c2001bc9cf871d6001b0b484fa9ec381cf0224248a1072270c481008008014454185224354810b43000c3700700643c00d1734284c0100065bc798a30f2040285229895ea64d69ef1420aedb0246f4818b80292de635bc81db6a59958889b703783583e6f8a0d398d64ea35cbc8352ee234b98942ea1aa401cf62a1eec283c75674dd7a8556461cbda3bf0e3ac003616909f53d8706ecc38e780513e138528a696a0e851a7a760a1800348560280d69ef00a27c270a514d2d41d1ac478284132ab250ab4b32af2ceac4448a34f4ec1433ad508001a43146ed6e6da96600c4f44893b1924fc47941120000a214289b13ceb031716202e3177b2622191a9d62670886a9f2169438f82056461c003764f6c558706b13d6e1881ac3840448491420e44e189020100100288a830a4486a902168600186e61ca0dbe934b0a119960feb384000380321e0068b9a142600b8f8200009f5bb3610e09ee4031439e024369340d6124379390001c2405846fa4d0059a70306a4079ab05e694069a301d2d0164bf03f2cc0b4b1034280029af046294054af5326c5413b050ceed453af50aeb5420a34f5eed2f2b230eeace98006ecc384f5b86266b0e101a1400165805414a299d6a841469e80009e560d14d699b3ca4354810b43000196f1e62ac3ccd0ed48c0541e8a048a5152190c4823b11f9d68c845924817001d49b0b2d2866541497541a5c50616f4165ed1d8002f05d8b94982b2720b9995,
0x103ccb07800902504c6410f0024354ff1f0401c409c7b2825dc89b0f0dc5e41ab773072cc0b4bf03e294054af0802808727d0796103dbb250eac8c3bab3a6eed453af50be1c758006909eec35924e8c56c827235a5bc0313b0824f454c5a0c11607335606ed50594c206930051dc70637144e38b07ee246094159923c1b48d1585c81497515722c3886c0125c50316f31a5140037903b6d41337b0496dc15b870bd70c3a13f2deef9463bc516ac8c397b4761bc9cbbb514ebd42bad508003a91782ec1c050d924e96413927c35a5081b86a2fc0a4b98362ea2ae4703f9161c4360090d64d5c5031710272e3034b8828e618379822c9ab8606aa398b89e62de61a2d8768b2455c385eb861d0bda3b0de4e55918777ca31de28b776a28007522f05d8380a1b256413e1ad06e4fcb790b4840549f00648a348a084b48e4849d88327a0b6ad89f8ae136a88bb89a395208988960f4a280049205fa981b07607800348148c54d6b466a48f81e142072260060374ce0e4e2d684549240bc64238514007530360001d32d078d80b7006286458a095127e5409e94f2765380014465b1908e16e5607bdb091c358a66e810e99a1965700a14882cd59cf6ee60d8786e7909a5d59d3000d213d8a021c5b9581ef6c2470d629999a1965700a14882c50966356452e810f4e634ec2846b025858a8e06226da8e8faa32871bb98361e1b93a8d4b065898997082e4413b8d8b0e2658b8e28361a13c927b1e8c98f974846625e426975674c003484f600c83a0f21e02cd683a34e0625a02cb72095be96635e08cd480f34a034d180e14a02a5f81f96605a5881a95e100388138f6504bb91361e1b8bc8356ee60cd8a82760a1959187f76979d59d3776a29d7a8575aa13c38eb000d213da744ed611391aa142598149750d45c50316f31b2009a1734801ac1f37903b6d41337b0496dc1597b476ac8c3baf50aeb5420002f05d8382744ed611390a16fa5980486d51c5c50316f31a1ac1f37c04adec1237903b6e0165b70576d4134b5108280e78710271eca0977226c3c3717906addcc1d8508c1bc9cab230eec1433af50aeb5427871d6001a427b4e89d98a27235645009c7b1241c046f871d60013db7661c5dc898922ec0a4ba9468f404cb8a062de634380092e69003583e6f6091bc81d6f8096db82bb6a09adc29314073cd510f0da741ca96f13e3a8bc8356ee60ece1ad6583c0048128263208780121aa7d8786ee3e082c28462f68ec3793956461dd7a8575aa11e4269f0e3ac003484f69d13b2786289cae810f1245d81497528d1e80997140c5bcc6870012dec1237903a5cd2006b07d6dc15db52ccdf0128a000b6e0878a521c5e41ab773076142309f1d41b4e83952df670d6b2c1e00240941319043c0090d53ec3c3771f0405ed1d86f272ac8c3baf50a28d3d3c84d3e1c758006909ed3a2764f0c51395d035443c0890922841c89c3125c0080200525e42c7800700643c00d341fc84c01000e3c4300432c1e0065089a341e89106a2341688800212a683f897534346008022100320152d20f14a834bf20b2790c0c600700684c01000e3c0219610b1e00a4b88932de1623f8be8fa1fac10d5b002d8ba86a6f6091bc81d6245c5881b7900124b9a61b6e0aeda82682e6220a9eb6f8094500052147b2dc10f14a4384f8eaba26d5ca8e8b3a3f996902356830350092ee234388f00100103682a4ee48c02832afc1b00186e2f20d403803a2e685098026ee60e098c821e0078f8202f68ed5918775ea15d6a841469e9e42690de4e7c38eb000d213db0f0dc4098a99a001c7987b2d2040a4b88932de1623f8be8fa1fac10d5b002d9891716206de0b9ed82a7b0861e52ea1a98a0466f6091bc81d900124b9a61b080fadb82bb6a099be025140016dc10f14a4384f8ea4ee48cbb88d0d4024388f001001002832826320878010061ba8b9a142600803803e3e080bc835,
0x11d60013d2764f09f0ba89800c504f393f30c51400000ea49f0bc1422744f0b789129291d6513a00c504f393f30c4f4c296e0525d43514332b200249734c2d80b737c04a0f403db80585c449b430392d41d47f17c6b08786a0129f41e06d0c49dd185840f66ac17d821aac50453121730608941611c4204880400800c7d37b0496dc15cb302d2bc200a021c1c409c7b2825dc89b2c1e0024094472884354fb0f0dd04c6437730643c008070065e41af1f040514007530360ec0f17b476ac8c3bb050c1bc9cbaf50aeace9f871d6001a427b0dc88696a5842006592a3841e296caa3741a4790595a214a453b110a3a5ce0c88a62a1eec28914ea49939925b0c3250980221aa7c020040063e80481261e1ba098c821e00403803e3e080003484f642048891278452270bc276105a50218b41825b0a26ac0dedd85d9840d01b00c2e00a5bf863b8e0c41c8982ea1aa419f5716200a1995900124b9a61b26221b016e6f8094b78586463901e80747e8aedc02c8fa1fa958d06a6111a38276860725a83a0d40250701935843c3686142225d068b33560cec00b6a3c275880df84e20a0d8688282a08301141685c85a504fa0f18a0464ee2dd0980288e510a2800ea606c1d81e6583c086a9f0e204e3d9412ee44cbc8356ee60e5881a96605a5f81f14a02a578406f2076da826140438020040063e80481261e1ba098c821e00403803e3e0818b099b0c325d928756461ddf28c2f68edd82860de4e5d6a8475674ddda8a75ea17c38eb000d213d908b0a244149750d45c48a13d1224ec64c4e1780d80603913050ccac800925cd30b602dcdf01283d00e8fd15db8058d2810b53088d1c13b430392d41d1ac21f2d85116f0b16ec2ec7d0fcdfc4586a0121b4309ab0676005b27d078c406fd840f70505431411441808c1852242cf741b4a4c5d18a771b111ca2145001d4c0d83b03ccb07810d53e1c409c7b2825dc8997906addcc1cb10352cc0b4bf03e294054af080de40edb504c2808700400800c7d009024c3c3741319043c00807007c7c1017b476ac8c3bb050cec94386f272eb5423ab3a6eed453af50be1c758006909ec84586192018a0acb27e798a2800001d48bc27c2844e89e1712280b25a818b72224d300b56098fa981b076078d180e962068d280d966058d480f97e07cd782314a02a57840760a18d8a8256461fdda5e75674ddda8a75ea15d6a84000d2050a7c3546b0878d84ec442c38994e63598b93ab0a1198a90f4ea450848fa21aa7c0481261e1ba098c821e0078f820000d213d8031f42948501141c0648386842225d068b341687a0d0e2a3c6e0878014260080071e2180200190862e4e887906023060b910b4a043c0090d53ec3c3771f0404247d0006909ec01b1521ea7085a506442218a046b248d6c20d721aa7f8f8200009ed870034ea4506ba74221614233151c09dc6c2731a761c4cd812c2c7cba3171c4c452520d27682ceac233e106c79c153d401c01a130040240930f0dd04c6410f003c7c100006909ec019091f4065078fa42256e8e0e0000019090080068290631e62a380b31ab229614230a021c001a427b4e49d93a314220450d51664e635ac284662a56d0801941a5bd0790f4ee3613a8d4b0e266c196263e5d18b8e26265c10593a8466260d86882e440038034260080481261e1ba098c821e0078f820140438003484f600e0c90721e024368bf0d6709be8de13e1cedc88956098cd696f4fa0f1398d3b226b2c207bb02585908e362893d889b6a5233e8e11ea3286fa981b076078388138f6504bb91361e1b8bc8356ee60ec389962e38a0d868b26221919bb84e2093a8d4b065898997082e4403793956461dd8286f0e3ac003484f600e0c90741a5bc031413f44f44893b1931385e34a0432d8515bb0badfc4586a2fc4fcb78360180e44c14332ad80b703d00e8fd15b53088d1c13b4303911ca2145001d4c0d83b,
0x172a259c32126fa561bb0594f8524d700b35a543a981b07607a5a93797c9f666865356444d184234a10cd38533521325700a1484480380382632087801a2e68509802e3e4ec37939f0e3acd8a8275674de4269776a29d8286000d205031529e535ab8cd6840e41e94895c02a6193877ca31d59d3000d2052b1535a5400313d05a4ec209411204fc47c4b4c11693344c4c450c6383c29ad5cb2346354d085ad9339b60937d7e38c1a80486d4ed238aa9762cc9f1319ad3de1c433ab11dee544b38b42ade88c945001d4c0d83b03d2c884cc3271334328a4224c88de0081e0cb48130e4a109cf990a2c5c7c9d86f273eed2f3c84d2ef9463af50a001a40a062a430bc37735e53c85a4202a4f803245350504c9a411a28fcaf13d1e84ec41a4724250ca6d5f2f116d32d51177134728382de5140024902fd4c0d83b03c001a4315686d581e14d00c504a893f2a04f4a793b29c000a21428c85380aa471da914aea432b88fcd21422995292e446260905160360185140024902fd4c0d83b03c001a43430780e0b79592e62c24c8e90d8024358a18f6504379390005e1bbb940e05d8b31592e62c24c8e90d8024358a18f6504bc8ee0e219dca8966ec1653e14935c02cd693b65896cbb81000c317a981b07607a66865356444d184234a10cd38533521325700a14844837939f0e3acd8a8275674de4269000d205071f2763b8bc1610e219dca8966fa561bb2994f8524d700b35a4ed960f001204a098c861e79487801ea606c1d81e96a4de66865356444d184234a10cd38533521325700a14844bc38eb362a09d59d37909a5d8286000d205031521842b8f1622b25cc5817719526474c813941b00486b1431ecb086f2720018ab0e6eedf1ca0702f058449176282001871788f6584b703d290d84fe03b03c29089000690281969ad276065078d042225d068b3a543928f09d84e20a0d86820c0448491000801001a9c41685c85a5001204886a9f826321879024260088780100e00d9611b628211900cc6441158b086e3e08a661d29842926017d96c1925a04e35482c4f0057909a5df28c778a2dd9287760a1851a7a000d20500a4224065079a242225e941baa3c2750693b84a52a0d8f34260080071e62ec840420a00a424880e484e20a958d020c045070192122390691d82e2e68d92d000c8c8721221842905005420c48489592e62c24c9072ee1d40027a72a5e03888900a294b08a11180e472db217113041b7602711ca613a1221c1541433d04f4c296e0525c554a7214e9d44489f2251ece417721c5e47d1731925d44c27d0789e443a7716e514007530360ec0f27b0dc28d3d3ab3a6ac8c3f871d65ed1da7f47c001a4585078070d62636848ad5888947c056dc0de482b19be1330d4635bc81db6a09a578401400145296107239522ac8486b1d23ac989820e2394c274244a19e827a616401522dc0a4b89104e634ec0a2f28a00124817ea606c1d81e2ea2623d9c82ee438b98c92f23e93c8874ee2dd3d86e13e4493e83c56461dd6a8475674c51a7a2f68ec00348b0a9d44493006c031a103907a520d614995c02ba981b75674c0003a4f91181c0a52c23bcd700b56098cd184234a10cd38533521325700a356447dda5e362a09d59d3001d493e0a535852488f1f044000529ab22298d5888935a0eadc07396813ba981b076079d8286000d213e09f2244478f82235402cd6910352198d384a34a15cd185635e19e591091480144f873142231568dc55626d548db54e36adb9b0b72096d90b86f6725be8e76ec04c381d790080e3f093362a09d7a851469e9d828675674d59187f0e3ac003488f49d4b89102cad18ce2b03de001a45b61412ccd691014e9d4ee2733b69fd1f7871d60013d2764f09f0bb90e14e9d4ef2733ba9fd1f7871d60013d2764f09f0bc8fa14e9d4eca733b09fd1f7871d60013d2764f09f0b98c914e9d555a735549fd1f787,
0x151000050dbc97053cbdbb250e0025b8a5294289d9287000286dd4b614430dd92870016e84f8c30c8ec94380096c27c32137760a18004b514a4dc163b050c00050db89680b039bb050c002dc09f0e6139d82860012d04f84e212ebd428009642948482b75ea14000a1b6e0ac0b3af50a00050cb302c4d9d7a850012cc4fdb726c5e9d6a840012c05294804ceb5420001436d41301a75aa10000a1962068843ad5080025889fb6a420053ab3a6002570a5014231d59d3000286d988c080eace98001432bc2027975674c004af13f6cca29b556461c00394ba24ed23ab230e001c75cb2726d159187001719c5938062ac8c380071571c1889c56461c00388b8a2702f2b230e002e13870bc90d59187000e02de9120baac8c38006fd6ec2e8de56461c0037db7037812ab230e001be5b904a091591870016d9bd82403aac8c3800b68de40e8b856461c005b26ee2e0d72b230e001bb5b31e229d3fa3e0009c93b2744f49e13e0a70166c5410003446b8d61a8348698d500b0525ed1d8002e05b8b91762e85e0148051469e8000a013c290028090de4e40006a0e01b00481120e2088494a84c6f2122566468a590a28abe5e2aea646ae3e1aaa0891e30a46a757140c5c409c21a3c8858f1b8c0d2e20a3830386618309821e40400434c02c0283200617cd582e48c0558718f48a5752195ca945d62394c2863b1208d147e57aa88bb0705bda10f607a51cbc1418f404c381349024303583e6f8096dc02c96a448bb8eda2e686098c842600887801e3e31403a5128a00124817ea606c1d81eb0a0f1bb8b8b66230d180e962068d280d966058d480f97e07cd782314a02a578401403a4d683a56461ddf28c778a2cd8a82760a1bdda5e75674ddda8a75ea15d6a84000d218a0ed0166ac421a703068c074b103469406cb302c6a407cbf03e6bc118a50152bc200a01d26b41d1b1504ac8c3fbb4bceace9bbb514ebd42bad508001a431496a448059a70306ac174b4058c38d2db904adf49a4811549f0870710ea9e4c02772fe9ec3758507868c074b103469406cb302c6a407cbf03e6bc118a50152bc200a01d26b41d1b1504ec1432b230fe1c75fbb4bceace9bbb514ebd42bad508001a43142ee3b455480268c54768710ea5d88937c04b6e0164b50749ec3758507828074ab230eec1430006906b41d1412f23da3d0130e04d24090c6ee2e2d988c686072578400d60f9be025b700b25a83a1403a6c283c56461dd828675674c0034835a5d8890292f2810ba86a2e6250b798d4e6359bc81db6a098b8a064ea35ec283c6f6092db82b1403a4bda3b56461dd7a8575aa10003480d45da4090c196c3d2227c21c1c43aa793009dcbfa7b0dcddc5c5b3118d0c0e4af0801ac1f37c04b6e0164b507428074d85079e1c75ab230eec1433ab3a6001a41ad62a5dc7681548e3b522945486431208ec49205c0075247c0f0a18ec02a91c76a43352508a724535090468a3f2bd5a4e2c654d157cbc5511760e0b7b5719ad081c83d290d84fe1ac0166bc749a909869c299a508668c211ab22330c9c4ae014290891450009240bf530360ec0f1b1504ef9463ab3a6001a40a01d20100192e0123861814b8323c88615100a4bd8b99965a46241a719323a4360090d6540bb1662f23b93e26335a7bc388675623bdca8966fe83dbd1196f0559bb059ea606c1d81e95c02a5817a9644265b97b99a1945211200e00c87801a2e6869a0fe42600b8f93b62a53c37939f0e3afdda5e7909a5d928775ea15d6a8475674c003481406bc748112123cc838682163c60d253830384040f021e0040071e628cb18b10c2a20448488e21a3c8858f120e2a20ba4e8303860aa4c0100100283200617d88200624809870928f89ae3f26e8f4286098c800001887516628dddbcb7b2ee1aca827491681c3500963e6e4040040da72a1118a00a0c80185f9003288614f61c584bb1662f23b838867,
0x10e76e412b7d1cf200cb348036003a90712f22901e00b352198d285735a298d384a346158d78673564440007154caa9582a85582941d00c0725d41b930a9663e23944076050a280049205c00752078d0d8701e29ad087b03d28ed5c7c17828323c6147a0261c00d977218e2818dc62eec8d4e90b4a04354fb1305ec4419b0f05dc7c111aa01669c0c4b407cc50769ad0746bc119a901e694069a301cddc5c0a50152fc0fcb302d2c40d5b31192bc200a01d2001a401b1d69f053a791fa5e0fd97306c5bc8ba772c761845c844e7238144820c76484006a0369ec372731ac9d46bd85078e2818dc62eeddc5c5b3118df82edba1452dc43317398844adb802256f0a7cb9420c652a52143e8307020b42ec7c58a130040080200902504c640053e4c8d4eb1305ec441990b4a0c507690d53ec3c1710f00201c01f1f0446a8059a70312d01f1a501b2cc0b1a901f2fc0f9ad0746bc118a50152bc201a301d2c40d0a01d25dc860006901c00d8154823452190b27c019228d228212c9e8f427620ead89f8ae136a88bb89a3941c19a48e485aa09a6ac57ec80c191e0da468ac2e40a5a987c2f23ad3e0a74ee55ca18ec07a01d1fa2b68643d3c9272ea2aec78729161c6bf82a0d8024b8a062de635248174f61b9398d64ea35ec283c6ee2e2d988c6f2076da8266f6092db82b70e17ae187488e510a2800ea606c1d81e710272e20a3982331908e3a5233d060e041685d8f8b14260080100401204a098c800a7c991a9d6260bd888332169418a0ed21aa7d8782e21e00403803e3e088d500b34e0625a03e34a0365981635203e5f81f35a0e8d782314a02a5784034603a5881a1403a4bb90c000d203806a0360189e8a927e1d89d84128250e2c0e68b418120a2c06c030a28002863b3a981b07607923921000d211f03c6aed541c19a0180dc8203917757c3d5502420ec0f32353ac4c1790d53ec441990b4a0c3c173141dbc7c111aa01669c0c4b407c69406cb302c6a407cbf03e6b41d1af046294054af08068c074b1034280748006900f1aba472420a4b997b2f2618001760e05b8b81744ee55d31a7d076ac46ef530360ec0f5b3118280749ad074001a457e68643c1557e0761b004b421961acd3a7c21c1c43aa793009dcbfa7b0dd6141e3771716cc4610d53e42d2830f05cc5076f1f0446a8059a70312d01f1a501b2cc0b1a901f2fc0f9ad0746bc118a50152bc201a301d2c40d0a01d2001a41772180eebf82a68432c3600961e910388752ec4303583e4f843dbe02535655edc02c4f61bac283c6ee2e2d988c1403a4d683a6283b4003489680f8a6b421ec0f4a3b571f05e0a0c8f1851e809870269204863771716cc4606b07cdf012db80596141e38a0637181a4c3060698059ab2aec50769a501b2cc0b1a901f2fc0f9ad0746bc118a50152bc201a301d2c40d0a01d2001a44b42ec4314a2b230e002dc09e1486a9a2987046ac8c3fbb4bc000521af0463bfdda5e000ac4d78ef3c3eed2f0001486b55898c56beed2f00055e6b4770eef0e3ac0027d0e05e475835f0e3ac0027b2f20d4f07871d60013c97931277fc38eb0009dcbc98611be1c758004f65dc3808d301e1c758004f25dcc017ff0e3ac002772ee5fcee7871d60013a97730a76fc38eb0009ccbb98355be1c758000e05d53c97d559e1c758004ee5d4be1daf0e3ac000702e69dcbd9d9f0e3ac002752e65e8ec7871d6001399732f075fc38eb0009d4b88702e8195e426900133452865502f2134800143742661721d4f2134800ba027c751d27909a4004cc13e5c1403c251a00050dca98c5bd3fbc251a0026309f2c40d1df28c000286e34c2068311df28c0017184f8c4148ef94600098427c5227e778a2c004c114a58451bbc51600050dc498028ce8bbc516002e209f2bc5f5de28b0013004f95d0e8eed4500014370c3a01f776a28000a197e07cbe3bb5140004fdc397e5713dbb4,
0x11cc018a18ec27a2a4a089007a7109f8762761062c0e689827a2d06028a001a401b001d491f3576aa0dc5489c712306e20a3b2226a608b20009f4d686d143231aa0ed00c4ec281410964f41693f3251242ac5709b12c1ec4f382000a235268cd29a21420723a46383c1d850874b151ca02078039320cb48127b0d88fd15f530115fc5a8004fa5d8bc37d354ab9a13466aedd9bc37a2e64338f30f1ca40c1b00caa24801e80748c6062394c076050a280069006c007522ec6a957342e3c9e81c3142843a40313d05a5044813f0ec4ec20c4b37f1304f45a0c15382d036018c48b883d00f05cc424630311ca610a3ca50cff03b0285140023f4560207832d204d200d800ea45d8d52ae684d19ab90ce3cc3d3d03862a3948203601957c3d03d00e918c0c4731c50cff31f372c8cdeb141c2020a00393209ec36210032c394fa0f27e8349f20b27a84c0171f52e43cf8c26317088c54191e40ec0a23f457d4c0457f16ad200d8004fa5d8bc37d354ab9a13526aedd9bc37a2e6434708e10105018aa194200658729f41e4fd0693e4164f60c8f221824509802e3e37ba980869006c0027d35ad0836b5268cd5da58911aec388094321401862800ea46b5a134be3e378638081e00f07632d2045086bb0e1228fd15f530100013e9ad6841b5a93466aed2c8671e1220189f8762761062d0bdabe1e99189142256d8f9a628212d8985a27a0b485a5048c1f6ad89f8ae136a78388960f58a2960700301b8bc2863b01e80701204a23944076050a280047e8afa980800e00e098c821e005a401b0009f4d6b420dad49a33576964338f30e12201002891006a700380321e0050980241685c0010ce3c0218a90a624841918910121b41506b0515f81db77170e2818b420736cca2dc61886b00589e00a6bc118a514c284201a909869c299a508668c210004fb238382b06fa6aa578b00166bcac1ad14d2d49b9a3084694219a70a66a426000560df4d54af14a298059af0b269c299a90cc6942b9ad14c68c2b1ab2232b8050a41b3260582ad2d65c814dc70625bca938b05120499b771421a80486d17edf46f2a9362a9d1fd840b85c45717515f1eca09791d61c41f3480360013ec8e2ecac2dc0a153a42d2810d53ec8822b14108c4c17b11066c3c1771f0446a86ccc20692d0164b302d2c40d4af0802800289f0e60013e870b7171a4c8a41b20650793f41a4f90593d422500860f0426008048c7e3e42996916284532328a088c01c1e0d9694359b00ffb383a1ca0d168e09da181c68a61cd600b28a003a98080d4024368bf6fa37ac205c35e08e5784034603a5881a34a0365981635203e5f81f34e0625a02c1400144f87369006c0027d0e16e2e34991486a86ca9d6221ad8985a644936a687048c1f6a78380700301b8bc21aa7c85a50e3e3158a1a500e405878d72863b01d81428a0011fa2b686073a980869006c0027d0e0df2e30a495c6b5a23466960f06c9d689827a270bc69006c001446965081b8bc40a0e46903b02911ca6145000d200d800ea46b5a134b284c3c6b85db74289bf88b96e086c38d90009f4358a135ad286b0fb48c1f6a593169006c0075235ad08a130f07234867361201330b959d4f17449d8004fa1ae4c8a135ae506880b35e164d486634a15cd68a634e128d18563564465700a000ac1532a86ecab1550a51764edca907ba01b958968142232dc825b642e1be8e76ec04e401529305663d9412dc0a4bc83e5564a953929b8c4e1c51792e660ba98084ee2dec205c2e22b8ba8af69006c0027d91c5d83883e0742900289f1d4ab4962a925600038aa6554281585d00dc02cd484c34a15cd68a634e128d185635e19cd591195c0285203c5526c6dc8255626cdbe8e76ae3e24019654e4a55592ab8c4e1c517969006c0075291c1c4bc83e05c6a8c3b0e03cd1100b421ed1f13647a026de40eb771716d4135b31192bc200a000a0f4a389f,
0x16f60918982f6f2075888336ee2e18782eb861d25f81fb6e0ae59816b6a09a5881ab6623257840076050a2800ea6020b88ae2ea2bcbc8eb0e20f9be025b702840380342600a098c821e0078f8223542c1a401b0009f6471765606b05087c3800e0f2348036003a971e61cd09a23466a4c505c8f38343888413a0004300471e62e00c540a541c064850114222d105a1a20e2a08488e41a476938baa3292e0a8df82e2e68d92d21e00509802001c798831263c4300400511c065078a54222d10691e41656885291a4e2ea8e973832228020040063c98a8e964c46a6316fb964e58b08671e73a5b0a26445de49a09b76176e38312dc0a5bfa5d7160a0b9a610d40253b8b7b08170b88ae2ea2bcbc8eb0e20f9be025b7028403803426009bb8b8b66231888339620698982f9660598f8b197e07c86a9f0120498782e95e102098c821e0078f8223542c1a401b0009f6471765606b05086c16e7d2152592104e886a9f01204a098c821e0040071e61cc5d938031e4a7485a5021aa7c0071e61cc418932362a3a4031433ee504fb13f323120df3450b76043f47c0b05b81493d1e84ec419734c21a804c4d2ec1b41503c03d5f81d945001d4c0427716f6102e17115c5d4579791d61c41f3480360013ec8e2ecdf587376620de1a18e50775fc153421c21b00486b050e2818dc606930c181a60166a4079a501a68c073771712fc0fcb302d2c40d5b31182800289f1ec6b4749af046294054af1601c41f37c04b6e0508004fb238bb2b03542c07290d1c2c38a22af2cf11803b153fc0f07671f2145087923f45651400753010df012b771716cc4635608f6481fb470db60c3137b0496dc15b530f963c393870bd70c3a1720525bc2c47d0901b00486b050e2818dc606930c181a601668c074b103469406cb302c6a407cbf03ede40edb504c5d4579791d61c41f17115cd200d8004fb238bb5b93546b8d60a168438462f1e1e401c80b0f3200e00603d00f11ca603b028514001791d6ddc5c5b3118de40edb504cdec125b70560dc54b5413564060c8d158e204e5c41473043cb5608f6481f86c0121ac1438a0637181a4c3060698059a301d2c40d1a501b2cc0b1a901f2fc0fa3f457d4c040004fb2383837d3546b8d60a12e6d08a10f20166943c1a312a6a43b9a70312d8324b409c000d51ae35827c7b29d6441e98985a6221aeaf0bd48ca3e2d87627c018a084b2169409e82d4827fc9d8508ae1358a1c0a9e0e22583d69439aa6870892155a987c68e1b5a285b6ac11ec7872b0618ac0861b240fc360090d60a1c5031b8c0d26183034c02dc385e35203dbd82434a035bc81d34603ae187497e07edb82b96605ada8269620691fa2b21aa7c1c00c0760501e80788e530a2800ea6021a401b0009f6470703546b8d6342285c79870361423c8060371780e47703d00ec3c6bc4729850c76b601ff4d07f4131916707421300443c00807006e5068f1f1bd260acb4a1ac5cd3086a0121b53bd922c8d581bcc2068d14cd8a000a27c625c7062e2c74b430380ec0a145001d4c0427716f6102e1791d6294054af160df012db81421c41f3480360013ec8e2ecac0d51ad1d2a758886b62616885a50a9a1c19124d48c1f6a78386287011fa2b68e09e598166a61125f81f1400144f8c407a01e2394c28a00086a9f69006c007521486b5a15c6689c78a130e0723b82f802008c38a200525f11803b2d32a0246383c1d85140023f456003a934200d04a9ab612863b472f1f214c38a21422991180383c1cc0dc54b541da43470c8d1585c81496f31adec1237903b6dc15db504cd14cd8a000a27c324b7042d2c48a73468ddc82d9207ed589134752ad4cfc86c0121ac141450005c45717515f1eca09791d6294052af1dc8fd15f530115fc5ab430392bc5837c04b6e05087107c0013ec8e2ecac0d51ad7163a47483801850c7603b02851400000ea48f9a9346694d101b03c,
0x1a2e68509802e3e0400027d2eedd8350450541b004d7e0761c409b4213b1ec4906b050ddc5c30f05ce2818db31192bc205c606828002cc308a27c088a52226a8413232aa5d81f0004fb2381f0ca9024cd8a1500d4024368bf0e219dbd1196f0559bb0596fa298d700b5621f0d6885352130d385334a10cd18429825865a9379644265814895c028520a113e20ac205c00e00c87801a2e68509802e3e040bb03e69006c0027d91c6a8410ca62811a408e74f41d4380090da0aabf03b684274358287140c5be025b8c0d2dc02c9860c25a81834c02cd688435203cd280d346039bb8b897e07e5981696206ad988c140014d7823b08170bb03e13e209a401b0009f6471aa14828465b14534d80b732c1e01c40983d00e0240910d53f1ec49447288c3c4ed7f16a0ec0a145001d4c0441319043c00f1f0200013e9776ec1a9a109d4889ec360002eedd83557e61e2746b34b1ae1a92214312e0200227b0d8014190030bec384257f16a8fd15b53088d1c13b43038d14cdab1319d4c0400700704c6410f00345cd0a13005c7c084af0812cc0b4bf03eddc5c5b3118280028004fa5dc4f0a435a2106383c1d8003a923e01250c4b8cb0e204d8a0b98f624ba9808e3e0400027d2eedd9a234268cd4987084038d0850caf28a1c444db21709ec443761ee5e47c5922c8d806735606e6b0059af046e509d9a50f068c4a8a526e6a43b9a7031740754cc2e1308524b60c92d0273232aa5d81f0004fb238d509f104630529373583da5a04e13c208d586835e3bd5803eea60200027d91c5d81f07c34e12a6096114820955928b705a0d58685600fba980869006c0027d91c5d84f0821bad0870db3118280029ad3186bc77db82d06ac342b007dd4c043480360013ec8e2ec278520820166b4429a50872d49bcae0142903e1a933e68ccf1af1ded200d8005626a84f1a69801f006cb302c690058a000a6b4c61af1de68ccf1a933e001589aa13c69a600a40f8582ae13248ca3e2c91527c018a084b27a0b49d8506a891a2b84d8960f6248554827fee20a3070032608cc06e2f1908e36945aa948cfb74289060e096e21905a1762e2a085a50004010a19fe6282e40288e07a01d1fa2b01204886a9f88e511a9a4563e2c5a39656260bda29af6220cda18dd61e0bae187497e07edb82b96605ada82696206ad988c95e1005000513e046098c84260088780100e00c52911e3e0881d81428a001a401b001d49589ab0d0065078d042225d068b3a543928f09d84e20a0d86820c0448491041685c020040063c885a5001204886a9f61e4099611b64c469910456403318b0866282126617098c58a610a49805765b0649681380380342600a098c821e0078f8220006ac4f8112e027802ccd2362842032d2052b81730e15c6b03e0a5223c7c111aa1601c41f0004fb238bb2b007c0a1c50310d4026e30340da488500056ae3344f8a4986115918ae686072578f914a4440027d91c1c0d59ad61c2b874b1305ec4419cb302d2c40d0a000a27c50b5606f308d071f04429488b141092d042b430392bc7cb480360013ec8e0e06acd6b0e6462b848b4752ad4cfc86c0121ac1438a062d2810dc61892d8320004fb238380a435ad09ab89f142065078d042225d068b3a543928f09d84e20a0d86820c0448491000801105a170063c885a5001204886a9f61e4099611b64c469910456403318b0869985c2631629842926015d96c1918a29813c0145087c14a4440380342600a098c821e0078f8223542c00027d91c5d9581ac0f8582ae13248ca3e2c91527c018a084b27a0b49d8504827fe2b84d8960f6248556943981c00c06e2a5aa09ab20305c409cb8828e608cc64238e948cf418381ab15f41685d918e92169418a0b90040100288e91a2b0b90296a61f1a386d68a16cb7858b1e1cac1862b021863e8480d82dca18ec07a01d1fa2b6863940481221aa7e2394470e1798f8b1,
0x10964f41693b0a0e2818b130b4c4435c5709b53c1c44b07b534384490ab718772460fa0e0063141720f403837178c3c6bc4729850c76d341fd04c643601fe84c0110f00201c01d9c1d1c7c6f3941a2d286b06a0121b4294982b25e47583b028514007530105cc1b48e07c5dc22b430392bc1cb45336ac4c634704f2cc0b3530892fc0f8a000a27c1d8a50a2ddc1d3480360013e9ad0e011c149751565c449c8b0e31fc3f96f15a5cc1b48e07c5dc22b7b0496dc15b870bd70c3a0004fa284bc06d0a4245a3a956a67e43625d0e2309c50316ac0ddbf05d694086e30c4984292dd0c396c190b983691c0f8bb84514a145bb83a686072578390009f4d689f0760a83625dafc0ec388c26840e5c50316fc174d60f6356046e30c4b7430c4f005142100b983691c0f8bb84535e08c528516ee0e80027d95e0e4059ad10a6bc2c9a909869c299a508668c211ab2232d49bcae014d200d8006ec294289662f23adca8960e20e8d700b5621f0d688513e514d384a346158d486634a15cd591199a1966096196a4de5700a55a3715589b55236d538da148146d90b82ee115a401b0009f5bb83a194c50a84812661a80486d17ede88cb782acdf4530710746b805ab10f86b44289f28a69c251a30ac6a4331a50ae6ac88cc12c32d49bcb22132c0a44ae01429028aad1b8aac4daa91b6a9c6d5b2170dd822d1734284c0110f00201c01f1f0216102e3480360013e97708a245a3a956a67e4360090d671abf8b5694085ab037686070388c23583d9c503195e514d5811b8c312610a496c1904f00535e08e4703e142232d90b80009f5bb8a40a2125be1a59022a98a8e96261a5888518fe2fa3e87e6f6091bc81db6e0aeda82695ea645000535a66c528bb13e3a95692c5524aec106db0016ee893b68c97da21be72a3a2259f8892646ce8ff27c019b08a02867f4a099327a3d09d8838c84722d9c489a5d9960f00780780481221aa7d878f58f671ebf03b562375a10826ac11ec90807140c55592a54e4a6e306f0e21d435045b663c4a2800ea60219105291c0fa098c821e0078f81069006c0027d2eedd8228401400165702e14a444d508413e3aae893b72aa49870824f6234388750d41164703e0009f4bbb76684208a1a412845000313b3084f4f193f32491c7dc4f38352c9883801882c9e037152428f2b4b432d504d3141556409ac80092e204e37c04b71051db80593043ccb5030698059a901e694069a301d2fc0fcb302d2c40d1ad108280029af0462944903b028a9c94aab254d5823d92100e2818dc60de27c755d1276e554927b11a1c43a86a08a434c5c2737ac882948e07c0f403c4729850c4b8080080141951734284c010030bec384141319043c00807007c7c0823f45651400753010d200d8004fa5ddbb3423542103e1a7094ac05dcc12c2aa495aad25827c750006eca99555d03542944900b35a0e4d785934e128d1856352198d28573564465700a1482495596d54e5b2e893b72aa49870826861bd5696b5526c93d88d0e21d43504591c0f80027d2eeddae306f01669c181a901e694069a301c6ac174c20692fc0fcb302d2c40d4af0806b4420a000a6bc1189f1880013e977b8cc3c520922dcd854d32c1e00f403b151960240910d53f11ca203b0285140075301104c6410f003c7c080710ea1a822c8e07c0013e9776ecd09870820de42d2831305ec50551aa017200249a70606a4079a501a68c0737c04b3081a4bf03f2cc0b4b10356e06c9ad108280029af0462945daab2daa9cb65d1276e547459d1fed84504982311908e32c1e00f00f0090244354fb0f1eb1ece3d7e076ac46e945001d4c043220a504c6410f003c7c085b31e21c43a86a08b2381f2a9364ab4b589f1880013e9776ed719a186f39b6491b38b1849e83ab220a4002479770d61c43a80400a0c80185f61c4900490d4f41d4380090da0aabf03b6842740380382632087801,
0x1000284bb5c602a2b0b91f591841a41063710271bf05db8828edd0a29822ca5b8216aa2a5a58bc06c0301c8ee2867f81e8076282e62394414a029a2854962069a3827966059a984497e07c1d81428a0011fa2b68607257840ea62078f8060d40243680e0e204e3d9416ee2e2d988c6ac0de61034358034bc83369006c000a12ed719870152fc0d8065913580e4773211c771c18d2919ee2c1fa0c1c01ac24d9311082d0bb7c17ec8c7490b4a16103d802008014473141720240910d53e0f403b1f356c4c6ab1116cc3c364472989e8539433d323c1b4811289dcab9720529e493a751a89cc699751565c44996f0b163c395830c560430c8b0e31fc3fc7d0915fc150a5014de40edb504cdec125b7056e1c2f5c30e8d0c0e4af080d142a4b1034d1c13cb302cd4c224bf03e0ec0a145001d4c409ac01a1c409c7b282ddc5c5b311801c01a1300504c6410f003c7c0327d0105e4198001425d83680e14e9dcaba751a89cc699751565bc2c5830c560430c8b0e31f42406c0121ac07a7901ce2818dc60685c417cc306ee204e3570c171051c5b0833045913a00cd54e193d18d57513a4002a9147e24323e5044813f11f54081c4c13cdf82e8360196e85103d00f2dc10c472980e46930e202d2c6f27b04091d5094321401862b7903b6d41337b0496dc15b870bd70c3a03b0285140024902e8fd15b430392bc207531026b0068710271eca0b771716cc4627d010d200d97906600050976e3e018fa97306d20831c8e0505e4198002ecdfdc586b01e024368720d622ec7127b0e3f4003860e0dfd3c80e0166ac111a301d2c40d1a501b2cc0b1a901f2fc0f9af046294054af08069c160001426b0068874f029ec22404ee5ed3a97a4e65e0b902e2e20bc388138f65053d8202ee0438f030710271be025b8828edc02c9821e65a8186ee2e2d988c6f6092db82b4fa020bc833000284d382c008014190030be02486b0e2261c046a7a21c9e4c02772fe5d81851734304c6421300443c00807006ddc5c5b31189f40400014269f8f0301d2c4c6ab1116cc3c36322110c502327a14e9e443d830c560430d7f0556481fd842681b130a772f69d4bd2732f123c1b4811285c81717105e1c409c7b282ddc5c5b3118de40edb504cdec125b7056df012db80592d40c38813971051cc10f2e2818dc606930c1827d0105e41980014269f8f1760603e93d8354f26253b9864fa02000179066418352064ea5d246954000de9c48702e20bc149751565bc2c48b0e31f42406c0121ac1737903b6d4133870bd70c3a37c04b6e0164b5030e2818dc606930c1800014269cbb0702e45e0b802e0525d43516f15b20024c8e050001beb8b2ec5c8bc1700d60b8342b04c7d4c27f1f0449f4040003586ac110040062a00481200a7ca098c86463a485a5021aa7c8780100e00d8a2936260bd8883362c2198782ee3e088d500b34e0625a02cb72095be84996c28a4086ab76174ba0296fe9743500935203cd280d346038b883c0da14a5f81f96605a5881a1400144f8472f23ac3880835a0ee5783935e08c528516ee0e8bb8452e60d8b78ad91c0f80027d0103d8d581135e08c528516ee0e8d683b0009f44f8470080144700902504c640031e44354f90f00201c01b1f162c4c17b11066c988d31610cc3c1771f0446a8059a70f3318b7cc01472d8515cb2737144e5bb0bae3ce738920cdfd2e86a0126a4079a501a68c0706d0a52fc0fcb302d2c40d17306d2381f17708a6bc118a50a2ddc1d4af0726b41d9791d61c40448d2a924d050004fa5c45083c3285c0149790791e80997528dd4c0427910f6102e16f15a5cc1b48e07c5dc228a50a2ddc1d3480360013e8710100a4bc83c2ea518b89e20e011d3a8d4b066a9a38279660585000513e0efa98084f221ec205c2de2b4b983691c0f8bb84514a145bb83a69006c0027d35a0ec5ec5b0ecd5823d5f0f44f803592100c8c74941,
0x104b718625b80e6278028a50201c40775309edf82e97700e5e4198a100c002ddf1e0003a58981a6220652307d6860798786c0700301e8a0afe0a99108806e2f23214e6ee056c903f2867a53a97a4e65e2478362e47d6410c0b0e0053d017076050a28007140c6e30c4694085b00ce35802cd581134a1e0d48773462565b06435e08cd381896813a6617013c01452810ea613da401b2f20cd3e8082ee01c50806000dff8f06d62a9d93c0001d2c4c0d3223e4c440ca460fad0c0f0380180f4500371780100246423850cca803150cb07810b4a00240910d53ec3c3657f054ddc0ab161329d49327324a01c01c1319043c0083b0285140034a042d80671ac0166ac089a50f06a43b9a312b2d8321af04669c0c4b409d330b809e00a2940875309ed200d8a100c0038f06d62a9e13dd870024da59027b6c091a30386f418aa705ab043540009f0da6b53d83948ec4c0d108960152da01d6881c1bc061a981aec00b600027c369ad4f60e523b11032058b997b0001c04f86d4ee05853a7524c9cc92d8618120cfa9731929f40417700e5e4198006fe1b53c27a4ec05c64a7b08c9e443d844809dcab9723ea5d4cc1712a65bc8bc82004df012db80e6278028a5021d4c27a7d0105dc03979066284030006ffc78383140045725f044b84179a909f70c1caad1a6b1c6ad8f0baa4c2d10801941e2952307d41a4790595a214a45a181e0700328e9738322281e8a006e2f0020048c8470a19950062a1960f001204886a9f61e1b18b0994f429d3b816afe0a9bb8154f23f53a9264e6496c30c00d8024358632e665c0380342600a098c821e0041d81428a001a502196c191b00ce9985c04f005358a6052810ea613da401b4fa02050806000dff8f070629208010292de2b4b895491c0fe460c12ea5f2c9963b228cdc409cb88579c5031b8c310bb8072f20cc0009f2e41b53b8161aec38921431da9e853b430389dc91caf28b5f882db217001c01c1319043c00d341fc84c0134a0432d83236019d330b809e00a2940875309e9f40447b01a28403000e3c6b436a724e89e1bb81510a6b0a4cb526ed200da7d010003a90a5020674d614996e529a516a1480155806e13e3aae893b72a41e4c15955626cb9997b642e2419cb6ec04d539696fc1753e808142018bc8332ee01e3d80d0016efa907101c504bc8332ee01c0047b01a214d614996a4dc5200513e01fa984fe3e041a401b4fa020508060005dc0392e0040121814b00a4bc8615165a4618b99962a32a4c90790672e408e77284edbf05d6f8096e80eab7430edc07300e00e9a0fe42600b8f8100124343808d4f429d3a9854ee5fd3c9804e660d3e8080005dc4f807008014190030be02486b0e2261c046d1734304c6427a14e84c0110f00201c01a793009dcbfa7530a9ccc1f1f0205d8033771716cc4627d010000508061309e4bea7b1105d014b2353a5c48a13d05ac443593b0a0c4c2d54f07112c1ed4d0e11242aa460fa0e00603717850cff10b4a00f403b1417311ca210d53ec3c0bb4a0432d8512772c65cc1b16f15b6ec2ed921012381437f01ee2818dc602a1a80486d01dc7c030710271eca0b771716cc463450a92c40d34704f2cc0b3530892fc0f83b0285140023f456d0c0e4af081d4c409ac01a9f404179066d200d8001425d8030c70783b00400428435c0283200617d1fa2b68607257840ea62040380382632087801a2e68509802e3e019a502196c28add85d6fe03dc5031b8c054350090da038388138f6505bb8b8b66230d600d2f20cc000a12ecc3c0b90691a2b1c409c2e47d6e20a390418e608b26fc175aa8a9b742881b0e696e0841e80769635e2394c28625c0400400a0c80185f61c055ab0379840d1a2854962069a3827966059a984497e07ca280047e8ada181c95e103a98813580340380382632087801a2e68509802e3e018350090da038388138f6505bb8b8b66230bc833,
0x4b3179066dd80317700e1c40039500400000067148000d70010001c40009699a010d7001000e540100b356014d3801346020d480235a00cd28090006b80088569006e5a8030006b40184c95c008001a900410e570020006940484295c008001a301012955801148000001a700214452000000dd803111148000001ab00a1945200000133402137148000004b5006028520000012b8010051420184f800000290000c3b760000009f000906dd800000aac0086e55626ee893b562752d90b872a227a900e6ec04c380014f60838f00054e5a4508062f20ce3d80d0016ec00051148015bb90513e058360090d618e419f52e65eebf9234ec005bf05d14201a3d80d2ee01cbc8330016ec380010c720cfa86a0125cc6486d02e9ec1071e0009e400b7e0ba5dc039790669f404000b761c13b00104b6e039b7d51c278029712a65bc8b8a50a32086037720a1b00486b1169dc6c5871fb61443d7f45c5e41997700e2840347b01a001bf8704f2004fac821805cd205871fb61443a780009dc0b3140041b00486b01ee2818b7c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_9 : ¬ FormulaSat F_9 :=
  checkW_sound F_9 c_K_9 11 c_P_9 (by decide +kernel)

theorem lower_9 : ∀ t : ℕ, HasCircuitSize 4 f_9 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_9 (List.range 16) (by decide) unsat_9

theorem eq_2_0_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_2_0_1 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem eq_5_0_0 : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨0, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel

theorem eq_5_0_1 : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_0_0 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_0_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem eq_8_0_0 : (fun x : Fin 4 → Bool => f_8 (insertBit ⟨0, by omega⟩ false x)) = f_9 := by
  funext x
  revert x
  decide +kernel

theorem eq_7_0_0 : (fun x : Fin 5 → Bool => f_7 (insertBit ⟨0, by omega⟩ false x)) = f_8 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_1_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨1, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_1_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨1, by omega⟩ true x)) = f_7 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 5 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨0, by omega⟩
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    3
    (by rw [eq_2_0_0]; intro t ht; have := lower_3 t ht; omega)
    (by rw [eq_2_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 5 ≤ t := by
  exact size_ge_add_two_of_restrict f_5 ⟨0, by omega⟩
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    3
    (by rw [eq_5_0_0]; intro t ht; have := lower_6 t ht; omega)
    (by rw [eq_5_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [eq_1_0_0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [eq_1_0_1]; intro t ht; have := lower_5 t ht; omega)

theorem lower_8 : ∀ t : ℕ, HasCircuitSize 5 f_8 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_8 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_8_0_0]; exact lower_9)

theorem lower_7 : ∀ t : ℕ, HasCircuitSize 6 f_7 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_7 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_7_0_0]; exact lower_8)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨1, by omega⟩
    ⟨(fun k : Fin 6 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (12 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (12 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [eq_0_1_0]; intro t ht; have := lower_1 t ht; omega)
    (by rw [eq_0_1_1]; intro t ht; have := lower_7 t ht; omega)

end PEqualNP.Outside.V_meta_101801__k9.Helpers

theorem PEqualNP.Outside.V_meta_101801__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300692482839639341343440896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282346559300692482839639341343440896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101801__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_101801__k9.Helpers.lower_0⟩
