import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95513__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (443075978171388636783353407999530839 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (23946637459526487 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (56038231 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (4951 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (5575511 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (1399 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.not, [14]⟩], 15⟩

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

def F_3 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_3) (List.range (2 ^ 4))

def c_Kw_3 : List Nat := [
0x10024761000002460000000000000004446e9164490c000001a000002f800908940000000000000000000060e410000000000000000000000026078bd4410f00019000000018200181000000000000000060002f0006006d002400023f00000000005fc00000000001700000000005f8005f50e000000000000000000001257c434000000000000000000fc008f83e8f63c8ec008ea390000024c1f2497b244360d40000000120005e8258e237000000d0000005d0010c0f50b8d800000000cc005e4000000b8d50a0000000000000008d2332ec0000000000000000000232000000000000000000008c4008c10900000000008be2e5e1085dd0700000000000000000000000008b5764183c5d4ba8b090000000022b000000000041400000005d00023e2a8a62800000000000022700000000008980089400000000000000224002231b22223a210000088000170000021f00000000008790423573875032e4000000016e1c0021b1ac00000000005a86a19862175c8005c400232165c0595bd0200101002155b96d40000000000016c0021400000002132e0ff0000084800000b75ad6a00000000005a40084400000b62d46a2d0690000000210000005a00083c00160fe59d6600000000000000000000000008388b59400000008356411c8a2cc0058c00830fd3f1620020b584b23ed6015c0057c003e8f91a20a000b18255e576083e0000015c56cf73d8f50020781a058100000000000b00000000089000003d15a0000000000000000000080cf380846000000000080400566007fdfe0000000000000000000056000000f2000567f4000003b0000055c55090f13c000000000ac00000007f1fb0c8003bcee3b4af3b02a03c1d01803024050040201008,
0x10000000000000000000000000001200000000000000000000000000000740000000000000000000000000000000000000000000000000006da8a800069c0069800a7c000000069400000000000000000000000009800000000000029e000000000000000000000000000000000000029d000000000000000a70000004ca6c00000000000000000a68000011fa640000000a61a4a5e96000140000000000a540000000000000002d00000000000000000000000003140000000000000000000000000200000000000a5293a4a910029047800a3e8ea368ca2c000028a00000000000000000289a2000000000028700000310000000000286a16840000068c000000000000000004751c00000a0da200000002820000000000000000000030e8100000685a0a027f00000000000027e000000000046c00000009f40000000000001cc00000009f0009ec0030a7a0027900278000000019f46800000000019e00000465180027700000674000007245c000019c000009d800304c00027566d9a66674002730019845a729c40065c00000000000000196002700000000000001959be6e00000000000026d000000000025d949b26b0026a00000000000000000000001150000000000000000000000000000000026900000000000007164e6899c00000006484b002660000000096256656451464000990700000000000002631298f98a6144c009802c97e5e9765c0025b96a5996000000000025700000002560000063800000000000000000000009558d9525300000000009480063000000000000000000000000000094400002500024f000000018b00000000bf448000000000000628000024e0024d624006218761985000001bc370024c0024b92a4992000,
0x10000000000000d8000000000000000001430003a00000192e8b9c000002f000000000000000200220000d0000009c531fc00000100000035c000000018c4405400001de00000001dd1487e00000358000000010c0ab9ae50000000000002e43540000000b8c000000000000001dc002e200000b86e0b7d4200000001dbb7add00141000000000000000001da001d91f400761d7502dc4fc517580000000002dbb68000013e00000b653db62d7001d5000000000000000002d6b56d400000002d3002d200000b45d4b413c0007c0013b4e9390000000138351d300000000a5002cf74850001d14dca400000b39d028dcf73acd4d800000004d534735cc72dca00000725c834ecc3483971c00000000006213c0000000002cb00000001c6002ca002c900000001c54cc00712c80000070ec74cac6001c2000000000000000b1400706c413800b0d3170130b086100000000000012f000000012e000004b40028800000d100000000000000000000001bf00000b04002840000000b007b001be4b042342bf4adbd000001812a4a400af9bcaf5286eccfaf0a0338cd330cb0000027ebb32800ae9ba1e89e00041275b900000270006e0000e2b900000ae0793240049c00000781dc00000006dc000000000000addb6001260000000000002b66d52500000001b4000000000000000ad4000000000000002b41d800aceb2ac4006cd240000000000ac2af00000001b2ab800001b1000000000000000000000000000000002ad00000002acaac0000000aa85f0000000000001b06bc9b00000001ae3200000000aa45e26aa800123000c72644d00000001ad48800000001d400a9ea66b0c6002a56ac00100000b80000000a9021002a3a880000000002a16a9a948400,
0x10000000000000007d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccc00000000000000000000000000000000000000000000000001f30000000000000000000000000000000000000000000000000003029000ae3af32000007cb31cc1f1550ea0032fcb8e93a0e754c00cb72c7c1ef7b8000000000000caf2a0000000000000000000000023038e6394e438ce23840000329ca32700000c9b25c9000c8f22c8400c831f0031e0000000000000000000004ce0549515431d37d4f5394d7b40000000c70000031b0031ac640000000000000014c378dd52dec19c66194887adea7a4ad52b18000000000000317c5b15c5149c4f1252000371e836de70c5e621c0000311c40ac51f0f518abc3b0dc30000030bc2b09c2000003070c08621400003062a8da51400000a9c1704000000000000000001e5003030000000000c0800000000000000000c04000000000000c0000002ff00000002fe000000000000000bf4000000000000002fc000000000000000bec00000000000000000be8000000000000be6f80000000000002f7000000000000000bd8000000000000002f5000000000000000002f4000000000000000bcef200000002f1bc2efbbaed00084000002a01c0000000000792ec0000078c0000000000120000078883bac00000a700000784000000036544001e000000002ea000000000001c00000450a08200000044000000000000001df0008100000ba40000000298540001600000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf33bce80000000000000000000000000000000000000559fa555f900000000000000000000000000000000000000000000000000000000000000000001f87ddf600000000000000000000ce738cdf36cd400000000000000000000000000000000003347d40000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x1000b280da473c80851c2f0000290d18e900ab3cf8b3065e7c0a98e90006b9582a6550ab9552ac14a898008da38e5e03eaec5c61b8419e4044cf0f2800afe1c2ce1af3ce0393919722a9c538000490cb6b417e0023a0f38da5ae2385d8805e8b511317e02abcc1133c3ca000d79753cc004739e61b4b74838bd14cbe0280b904a0197b022678794001af2e63ac008e61d63685106a08e03d772de21044008af9044cf0f280035e5c54a8010163696d1043020417a85011e094032f6044cf0f280035e5bd43329154c40f88df3520a4d41e73cc3ad3e80b044cf0f28005606bd3e2850045158e1ec636c698cb18352000382734fa004058da2786805d8805e8b553e97e02abcc1133c3ca000d7a793ce004058da3b4a145e8a65f04f8d082500cbd81133c3ca000d7a773cc004058da39e6702380f5dcb7d43110022be41133c3ca000d7a751d63ad7580d1ca390718e21c2cf1951a9000ac8f2b093520013f9a86106a40017b28ac1cd48000de36802acf1b40c04301602abccf81531d2001650a75687903fa971d6bacf39e63ca2a8a29a852aa8178000f0e6a402acf1b4ca192b22678060032f62a6a5474aa0000b28539a93c82954eaf4001e1d559a800ab3c6d327648c858fb3c0320457c8e9540001650a73507903fa965e0003c3aa952a0400b80559e36993323640c798eb3c5ea001650a72407903fa955e0003c3aa754079475aeb3ce799501a935048055145001e1ee82b4606ad0003c93c87915a00078ebe980ab4000f157cb00568001e12f85fead0003c15eebf55a00077ebd97e2b4000ef17aafb568001dd2f45f4ad0003b95e6be55a00076cbc97c2b4000ed578af6568001d92f05eaad0003b15debd15a00075cbb979ab4000eb176af1568001d52ec61acf0002b55d6c319e000362b3d85b3c00028d65304678003142b45fcad0540aa5d8bc8f22eb614bdd67b06604b298294561cbc177aee5da003ddb3c,
0x102abcc0c0065ec06408af902e0417a9fa3a21345a879160021959ef3dc7b400144622c558732265a9012124447cd0c1e97a000b282917a5de0248480559e0899e1e53e27c0a98e95d80018ab0e358290fd000050b281381d5ec1441e2ed0000f5abb4435a744039ac312a912600000c0218931141a6a80e0a962cc558a313001c780410d33ca952681c1525218931100e510d51fb001c780431121661c039210546a8fd00000c02188b122126180725e4ba9712d80049091aa595a0105687b0f5000510a113a88e3b8e899e12204c3f2ef3ca000d6a7d0da27e5a8ed59a9d8149a833ca08eb19f5b0674e8a7d434008a297311c4085c04f002368ea000624c7dbdb870e0d25be38a2f12287617039207cf280228a3a84713d48e1a85197126a00004b145616cda1b796f6e1c388ae0083b8768ec15c0008741330a010770ed1d82b81680746a3651d8215e08fc29af40001f51a2ec594148bd21e5de51151a431522180030f3566100e18730c614c200042545d218042b06c41d09a1e03bd5400021cc558bb1f0128d41390f0ea1151b08615cbd80000c120bbd6505146a8704ca435da001879ab628878020d91dc3b51b0860ba3c10f00061e6ad8a1064860705498730c614c202d00e2641000061fc798a0088248d80000c120bbd65082486494442f90868d82602a00e264910201d8010ab054046bb80030f356c508341943c01c3a0312443bc100ae000c5187b1100c41d0e00044c3ad48291528a4949aca04c04c5221c5de1fc8f13843c795780000e36cd583142e691ce42380246a4008da1a20013eb0e6ef5f83823e0060dd5b8000740f22354a6868e80415a1ec3d47a00028850a2644747252c9396001c0bc6e8dc2947ac00752628d20a1a150045150a96f0b05b88080061c5e23da38000b280da4a3c80851d2f0000290d49f1000b280da493c814d1f2f4000290d39f0000b280da483c80851caf0000290d2953,
0x12a49e83908639a45c0017668ad1850b48698ded3e8e9004514091a92e84fc0d0445ec2343d84b0c6bc4810b809e04c132ef3ca0046d0002ec2853e86a0e02180900b352a1406b3c004515879e61d6a554300559e0580aaf30300197b019022be40b8105ea57043000e3e6b01100559e0899e1e53e27c0a98e90006a8d60a42b8020ae95c0005089d13c289124b600559e0899e1e510c7c4f81531d28695f8b23a2134340791eea985400007bc7c9d9560102150a8301623e8939ed31e7f07a9ba2260000483635a291a4314aa02641504c0de2787c024086bb80221c07e614248402b8020b19ee046150ab05d21a5097916c0781457695a05e0dd1c80a012bb0002ca0360d8309fb10a8541805613e790019ba1320000483635a291a43142780f0fe1575589a16020d010118021fc552648de800012510a110a2184389e039274d3d23b4d8a07b90e03f30a1242015d01011820899008364558540461742a85e0e04ac00009288c50a113c0724e9a2a476985b0019ee13e57c00036074d212013d1ea000060915deb280d83609c454b61e4012029020cc32003817a3b1661e07a8ac0f44a8449495d8003a91aa6289189e83747e000060915deb281381d25e9ad7b009014810662645d8000d53148b60dda134c48a8ec02acf044cf0f29f13e054c74a1e0006a98a3483588100e25a4b29612b8004254d10180440880c0010e21842a1823459c230011450246a4f30eb52aa180080b1b47408ca8501acf04900559e2401a834018bbc1980f5dc0c80a2ed0006b052b4862887899859004514091a93cc3ad4aa860b8004058da2741c94280d6781201caf100ab3c850350680317783301ebb8190145da001a61ac14ac450d00007243178aca0a407977809014bb000342698d24d6a14010850b696c000510a113a8c87ec0189c21605176ac11780197b0000780eaa6d5e35a294fd1e718002c8e9c6200a1406b3c00ab3c87016,
0x10fcbbcf281e13202804aec00035cbe0a0114bc96502703abd80003c88c0e5b0b5748e0d89f9ad2ba008a28ea1d039c731520000253a2764f09c8bc0712ac724b8012352001a1b774fa5e4a302935037ca895029e6a4a31444fa54c9380007291c9fb776f6e2804b7c4f83d0011451e8cccfa0a90000e52393f4f85d8ba17828c0046d13f2e80e0b78006eee28381752880a4d40de1d4538a694c3d86a4000094f85dc93829350ce19bb3666acd05480007291c9fa7c2f05cc7a234060819028008603b8770841e8000a144705e0384294b1ba370548ee1081584f83705e44cc7abb0064980003c35a291a18366902651b02b1502644a95a10a2a8001ad1480d9a4550a960bc178a900092442885152000a28841082a40003b24c80c55800a683d9218ab00145c6c985060002098aa1542a0007531522a4540004262ac6c8a800043c18144150000038220002992093116cbe1650820da7105baf90120281b95a05e2ac7b15d00649c4203028c08976000e3e2a00d83609c5f81783024c2a0b69e40000185e0600d2bd9650530d83407e95d044bd00071f06e5180002859409c0e84d0d2bd8a110d37c228ae8225e40038f83d24e0205892703c149778fe5901b4412f90062103084e2fc0bc930a83f62141814606c06cf21560446740071f27c574040850605182b92d0d814d7a06719409021aee0000a1650222ba6740071f27c280ab00319219cbc80f5dc70c7f0082ac91008af9000b280480a4742107708528c674ad02f0602ad76022001c7c9f0a00785740702f1561983286410e0c011000e3e0f0a09560064b8b3980020bd4300681780197b0005945740480a474210ab0f42b40bc180ab5d80880071f2766742717e05e498540ff06c06cf20032ac2101809f0ac078292ef0440038f93b1425740114565c5c8520b90d428c4787c0005d9be38a6f69f0389530045150e8a4026099779e51d066c388e74f6398ce919,
0x1072e19c427d2ee1ac04005214838a091e3a416c2505f0023689b8c10000e523c4e0e0df93e97769643c040844163ec001422744fa278e750a0359e00559e0580aaf30300197b019022be40b8105ea5703f8e72503f020846140228988b62ba184fd8600102105a0b30000f2231422740e5aba4764716874009212bb0b803f154610003233561fc878275ec0016507f5e0570731a35304789c21f536a7169a2534a698d39d8458a654d2d0446048d496d51e305420c34f8468f28000791181cb616ae91d91b4b69ad3dad9ac4fa39c05a260001c5552b0550ab1572a614a398128065ec8994f920542b951928e53c698d19a534e7608295c2e01fc8f1380b69e19680228a3a0738e62a479578156342471419570000f2230396ae91d919ac4fb676c3d8bb2e9d13c1782da008a288b5960046d1c7180ae12f9e61d6a554300559e0580aaf30300197b019022be40b8105ea570c203f1545e02101f2da795760000791181ca476466b13ed87b1765cbc0702ae36c0e0ab31a6cd172dc17a2997c18a35a941558040600e86385b3a455d552245a25f46baf200e088ba19e1502309b092018bbc359390900e5788011b44dc1f02e5e0008a29e61d6a554300559e0580aaf30300197b019022be40b8105ea570b80006466b2c3d8bb2e5e03809e0105e0020300462602a9ae08a48c00323218c558c8032e801018023130240062ef1106d1210115f22bcdaa453c6be8038222de6785410a028bb51b80f5dc8f0172f0000b281390f5ec0019189e0106acb80040600e86382a2420c462800218c418931600a5bd1d1260562fd1f1841e80001e44648e6b13e8706ee5b402acf2f01f57601602abcc0c0065ec06408af902e0417a95c0006b1bb9aa1e8008a2905326b083494445eb814411f5d41b4e20b75f28ad6d91c20c500398d85f0004ab198332669398c028c368768f403e108160625dc068408070440b46c8201540ac1b813,
0x15da3044e9b8224270000a53580e5a210e21c1fc004c3356468070852963746e14a1520001e23e286304bc0c125299461ac64da03842920076141339bd1121c89d048072bc45609d1524484e0c81dc2e86a0011b4b488d0a02c84e07b9b81760243eaec07c0b97802500cbd8370833c85f46baf20045140900b352a1406b3c3cc3ad4aa860000e4529ac6886bca10e81903b85d0d42f00ec280011b44dc609281f84685008a1864c45b0123520001c89e3581c1bf38b72a9f4bb93f1761401d80228a048d49e61d6a554302500202c6d13c184a1406b3c1760156797f14215c402f421c3a0070850cc274648650c82a4041121380580aaf30300197b019022be40b8105ea424309fb1080001c9422744f1a213e2704e0a90006c2d105210900e0fc550220ee1d87b0ee49606cf2000594024849845d8570000a4358548002ca0360d8f2051078bb400361688290d6938000b281381d2602597b0510785703f9205da0001c942274d109f2476463a002030404acc1d09a09417c7383d042bc01504c0de2787c80804810d770310e81240382205a364100aa0560dc050095d80016501b06c184fd8843c85703f9200d23a09819301c214c726a4c010064a690000f22314227557c1c93c68a478b6207108000a113a892324040840ae284bf8805e819c6497900ab3c8f07f06a0d0062ef06603d77032028bb4001422740e523b2327c2949000810815c508c227819c6491839e0046d1200b80517684701ebb84900c5de1201caf11762017a181020bd4370833c86449490f1ce0f8172f00045140900b35279875a9550ca1406b3c0005089d03948ec8c9f0a535e4783889c4c47302c96f0b47388c0c90ce0204211e07431cc51ad00e088ba19e150320770ba1a82309b06b272000a113a07291d9193e6f0de9beb8170ce21caa7d2eec583592028e0705598b3605cd6b0c214215d28aaf0080c0cf0a8400ab9152d95024b907800,
0x10be0f410af000e088168d90402a8158370140257613c2a400c9300e10a1983286410e2a40044689c505a2836078d34520c2004515169241e6010181ff3fc7f5569440b00e0bb1062801cc6c2f80025593f99f3361c53f0c228c0280481f084bb0f28da1da001a2b5335a27dc54b5012c793e93801c2149000324c26c6483b0a0008a29e61d6a55430665862d08d93e04a0046d1340e255c2e00559e52c8d0065ec0d41a00c5de0cc07aee064051768650c821c54808108000a113a27c4f13e9780e02949b80313a4989c13705e324fd8e7140020420002844e89f13c68855c0182824c4e0858145da4dc178c93f639c50008108000a113a27c4f0529ad296b9cbd9525e20016500013cd345213c0007e88f2ca0360d8309190921009c00324c4dc178c93f639c070850cc1e8500650c821c54808108790001422744f89e09e6984c50d152000d31889ac23236c0e0ab17c4446324e35e010180231308782a9ae0d64ec39048072bc4038222de6785403f15422c690f44341685104701ebb82d8d307c0b9780011b47408c8cb162248062ef0045140900b352a1406b3c3cc3ad4aa8600ab3c8d01602abcc0c0065ec06408af902e0417a9522621e04d9bb01c2143307a25419432087152002234488cb13a2814106e4dc011452887dcfb1f514e9f4a99270260997781a0880b06b0245dc448dc8f903e354052ec3ca1742a0040603c84412532a4c90906d104be42287512c4bc5a01d04ebd8002ca0420f5780070441dc3b0f61dc5f84284e2120e4862f11520023294106ed09a234a69891cd69310526a06f9512a053cd48004f89c8bc8a7466b91510a73c8794ab28b518a354511d1d03445f800684d11a534c68c285b0377012c553e91209e40c4301304cbbcf28011b400050b154fa1a8380e8010210b18890005089d13e8a2280b20a0270000a113a27cd11a70391383a002acf2340197b0350680317783301ebb819014,
0x1444218258635e2794008da0002858ca7d0d41c04c8011b41ec468380b0008a29440c27cc53a7d2a649c5480027adf1c038a6ee025bda7c0ce0046d04f2040e0b70006f8ddc381710c20e84d04a0be3ec1e8215e00016505203cbbc020301e21542f0702560c43a049080424308070440b46c8201540acad08506e8507a8ac1525480192600111a2446527ad301e0a406c15c0114524e5100fa294503b00987e03cbbcf98a70ae2640d08103a6fc59af60980a8020f32b2490ca1c22d424ca1af80621d0248401920f028a7d15c8d41804a0be39c1e8215e0450961660c800c0382205a364100aa05656842a3a24c328338240860bc7033c08402804aec2a4310ee2ed0581897709714abd09e066254280f28a90ca000a113a27cd344380228a048d4a1b5980b0312ee2881601c01f084bb0bb1062801cc6c2f83ca0046d0ed03c000d689f692c7dc50706249f42b89c2160517697c1aebc8018280ae498001422744f81b0a50cc0ec9000e10a639308401922b0a48a90ca140128011b44d03890e006020179fb1084982e00228a048059a950a0359e1e61d6a554300559e468032f606a0d0062ef06603d77032028bb4001422744f81b0a535815cf38c036e474e328501acf0004468ca6bc3803d010048d493750a0359e00b00ab3ca591a02c0557981800cbd80c8115f205c082f50c81e85012d0ae020420b10005089d13e2781942986c2a4bd09e00069ad48520640080c07885e0e04ac1d09a09417c1e8215e00a82606f13c3e4120435dc0c43a0070440b46c8201540ac1b80a012bb0988c205e39ca90a109210001926136324ab80e10a1983286410e2a4040840005089d13e2780f0588123524dd4280d67802c02acf2964281a834018bbc1980f5dc0c80a2ed0005089d13e278c44528a1004514a201f0847dcfb1f514e9f4a99270261f97782c0c4bb89c0a10ae0684081d37e2d17b1e503c8d41809419c2c44c84a,
0x1104be4579b632c714b59833c4be8dc8f800e0883b8761ec3b8bf08509c0d80d9e41207ec420a903e3540507805e00c339260821184c93c5d80016508a2a47940014227491c520400080c0ac1b12284b07e86c0a6bd07907512c478448460541303789e1f009021aee0621d0248401920f028aed0061e00382205a364100aa0568e8930671321f41780a012bb00014227491cd689f114338fe089006498680fd0d814d7a08a0461502e88708c19ca90661f4250004468ca4fd23b14120010180550bc1c0678af36c658e296b3067897d0005945480186724c1042313c0004fd238a40124288609e11401c110770ec3d87717e10a1381b01b3c8001650030824f00480a47449815a361502a8a92ec00111a32c5148ec505203c01021c002ca04e074268695ec508869be1145497900027e2901e8670061046793c0120291d1262a4bb0004468a2292a55550781940182824c33865891018bbc3280088d19626314aa0294330e601000c930ce1968787180d1c4390728e16780156789006a0d0062ef06603d77032028bb4004468cb1318a55014a6b0328941988791f8a90ce220da25556a8c170a873863f88824f35e1ac9d8070445bccf0a807e2a8458d21e84642d0a208e03d7705b1a60f8172f00023689d072090008a28120166a54280d67879875a9550c0156790c072bc48d01602abcc0c0065ec06408af902e0417a8661380bc649fb1081943d0a010e000a113a27c2646d81c156444630040606785402313000004003210831083150ce2550f0cd0011345283735891da40572ea1f0ab19c22e9dd3c9bb1f6681400d02cc9d48b0990bc154688bf0ce04c132ef09618d7881a0880b06b0245721bc2602a0080c02a0230ba2546695f4281143a89625e2cc0e8275ec01c110770ec3d87717e01c214cb91509c4244d8ac2922a57701f1aa0283c2ec000b28a18933825a82b9525f0794004468911949eb4c0782904e07b,
0x13b8bb49e04116406c0192601c794001421480f0090293500486f9512a053cd4a7d0001c0bc84e0023683d88d070160003777001c0b9849002368278b80704040037c6ee1c0b7846004514ba8600d03a8bb9410e6780499c12d2be1238e0678420ed91f3c2be44787c0341117b04603e354002ca012029761e50ea114020300a808c2e8550bc1c0678871fe2c84a8cd0ac8503c02f0c8340b281b2a40d8001421480f01b80e0045142c1010700046d040288068222f60c204c132ef3ca49c5380e4fa001a10a16ee0259187008c008a288d0f612c31af117013c098265de794000a12e85c0bb1780da1009f90510c068222f63ca0046d0d117e001a10a16eec8c3827d01c039362c442090174af7000b29330652263342b2140061045913c0120291d12605e568429525d8c5c5481b0005085203c48c0d89926f01c7a8f49e81522dc368825f2001650030821189e0090148e8930672b4214a92ec0920bcfd8841320d80014227406c0d828018bbc172f00800022346527e91852849002368ed0c358a9b8070853d47a4f40a916c2f4532f83b2688e0168006020930bb0121f57603e05cbc01286e1067900114502402cd49e61d6a554328501acf0c11df5ee0156791a00cbd81a834018bbc1980f5dc0c80a2ed00111a3293f48c294d60400e4af8c913b0d65d01d9d7236180348070445bccf0a807e2a8458d21e81649985c028bb42d0a208e03d7705b1a61201caf1002368ec9a23805a00192617614c402f407c094370833c8008a28120166a4f30eb52aa18c11df5eea1406b3c00ab3c0d9ef3202544802f3f62104c80c5de0b97811a02c0557981800cbd80c8115f205c082f5080000a113a48e0d8019262503f11e8cb1f42440013f0792d65b1ad0360046d07b11a12c31af107016001145288184fa0a74fa54c9381304cbbc0d0445ec0b06b0245dc4484d8c957a1284d03a0080c07885e0e033c4412532a4c85b86d,
0x1332660e427d0023681c2380402a82701f084bb00901b2a40bd7b00c3ca0000187001e51c158a80382ac5f11118c948d90040600b81189808a48c0000362ac8c0697416a1340e8275ec0b90a8a903c149778005945490607a2780bc0d81200000c4f00c1cc020ad8201544003b0f61dc0487180d1c4390728e167801567828036468032f606a0d0062ef06603d77032028bb40000314a0bccf0a80560008682e6620480d8000120ad960120360012302518200c0900007806c6e8a90240012280e1b82a409000486028a50a9024001208093d62a40900047e00c0180a24c4b8b3980020bd4300680362f0032f6012038001420243185f01c156630d91474acad84a0cc0ae158f90040603c89183b3ae2bcdaa315c4a2564a1348c78d7d0070445bccf0a807e2a8458d21e81649985c028bb42d0a208e03d7705b1a60f8172f00023689f11b0c01a00d8030144980928501acf01280228a138059e61d6a554300559e4680b0155e6060032f60320457c817020bd4a90002846b007004060cc8f900e2c211c07aee07c0b97801b0623142c9cc00e088ba03b0a0094cf0a81903b85d0d40dc20cf208c26c248062ef0d64e4240395e20046d1340e24394280d6781700a2ed0045142700b3cc3ad4aa8600ab3c8d01602abcc0c0065ec06408af902e0417a952000508d60390244615d26339c168b799125243c0044e0e0de9bf27d2ee0e435b102180152380e1cc020178ff03638c068e21c839470b3c00ab3c1411a02c0557981800cbd80c8115f205c082f5012000a103d014744268680f23dc0d8122a4000a10a40120046d0ed24e7290ca1c004514271440342040e93012c1d4228041e6564921943845a4499435f00a82606f13c824120435ec12425ae62f6bc4308460261f80f09f0acbbc0f8ae46a0c02505f2c20f410af02284b0b286400e088168d90402a81583705e0d87033c08402804aec2a40b0312ee12e2957a0c4,
0x10023682790303e08c9e09d4100842702209618d7881a088bd8160d6048328af027024bb8098265de0001401b594078f28006466b40100228a554fc9543f03a4100a902400050b4c68cdeda29782ec08c0114515a06c2d2213a62e4350a311e1f00037c700e2989b7b0e20880114515a1649a97214804c132ef172420ed91f3c2be44787c0341117b0221887741e0791600497680005006d6501e3ca000d6b110420a4d40de352ced9d33904a008a29553f2550fc02109c2a40927d000285a23790e0088e59161d007c000a1688de43827d04272c8b029350378a714d2986a53e8011b413c8181f05408c258635e2310ee83c0f22c1768975d01b096a0e36062d7a0733c024d63a113666340e0ab318ac8229aa1b60101802e30e2a0c3022056084060125f004c132ef0000a00daca03c7940032335ac481380228a1390c21742c729139d404e00050b7970e1c0bb02a080554aa086152048270011b4000508702ec1a81380228a2b40d8592ee41ca0a203a65c49a800700c45bcb8771e1c4118be54e08c0f81c156520158a80080c01702a2420c462989358620d580c000c49880212de0b8580790781457695e19409021aee2c46f01e8215e006c0900c0006b44f81e5780780d8006920810501f0240022601e07a6f0b10c70740101802e1e03bc9100c036085780005941480f215152bbca906602803cb00121280940031403e6dc0a01b000d080e95b01a04800447028400038120011900782d1b22a80600061e0343b8ee0180019600700e0ac1101d000010060a4118008a28ad0362389e89714abd1238425d83819e06a1460b0312ee208754d21de5ea04c3f01e42a2a40681402454817aef018794078000060741d87c0342040e84d16a048a902f5ec008a28ad0362389e89714abd0839410e63617c06a1460b0312ee208754d21de5ea030f280f00000d910140347588e08103a1345a80d42a2a40f0ed0526a13a19a,
0x2520158a800a000000000080c017002006000850000382ac03000002001070053100140020b0020c40080020e00d0080300042401254004001088064a60080020d0006ac0000c001464028c500003000415002ac00080c00109c01ab10020300052b0045e84201f01a004038090140380181d0360018880000ab3c0007f02c0557981800cbd80c8115f205c082f52a4008003230020200a00f01606c000a535e000e69170526a06f14e29a530d4a7d]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_5 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_5) (List.range (2 ^ 4))

def c_Kw_5 : List Nat := [
0x10000000000001c1000000000000000000000000070000000000000000023149bf3f0000000000000000006f9bd6f1bb0000000000000000c000001ba6e4000000000000000000a475000be001b86ddb6000001d0006d5b46cdb2001b100000000003edb06bdae001ad6b000000001cc006ac00000000000000000001aa000000000000000000006a4000a0006a1a7699a56900068da20000007451684502f40c02da067c000bc00678bc0019d00000028000001c0019c1c99b66800000000240006800664441c59865d96655940000064c001c1926459063c00000000000000000000000000000000000000000000000000006382e00000000bb000000000000000000000000000000634006300062c00000000018a13d892e8b90000000000001883e800000000018700000000f961800000000000061400000006100000000000000000060c00000000000000182000f800000000000006f0e4f7604b82dc00000000e1805fd7e0017d00000000275f17b5e9793d8005e000065770dc3610c4200176000b62d4b42cc0000000000000000000000000000000000000000b2001755d04e00000000003d5730000000000000002c400000005c8f43ccf25c400000003c5700000000000000005bc000016e000000016d2c0002bc00000005b0002b80000000000f000000000005ac6e1b56a5a4002b400000005a000000ac00000000002ad673bcee59965590ed001635896158000000000015f000000015e000000015d2a84d000000015c000000000056c00000000006c568003b0000000000000001595600000000000000000000000001575586b00000554a90d4a829d5454c000d0005495100000104003ac6a1a4a62941704c150080104007014040b40e,
0x1000000000000000000000000000000000000000000000000000000015800000000000000000000000000000000000000000000000000000000000000000000000000000000550000000000000000000000000002000000000000001ff000000010f7f9fd00000000000000000000001fc00000000000000000000000007ec0000000000000000000000001fa00000000007e4007e1f70005400000000000000000000000000010e000000000000000000000000043400000000000000000000000003a00000000000000000000001f67d4000000000000000000000000000000000000000000000000000000000000007d047000000000000000000007cc000000000000000004300000000000007c8000000030c00001f17c1ef0000042c00000007b800000000000000000001ed7b000000001f400000000000000000001eb000000000000000000003080000000001ea00000001e911800001e879de6000001f10a0000000000000000007b794000000000000790001e909000791e07714d08001e3001e2785e077c00000000000000000000000000000000000000010700000304000000000000778000000000000774000000000000000000000000000000007700000000000000000000000001db000000010641400000000000076800001d900000761d77580000000755040000000000750000000000000001d30000000000001d20010340901400ff00000000000000000000000000000000000000007440000000001d0000000000073c0000000000fe001ce000007340000000000007300000000001cb00000000000000000000000000000000045729c9720000000071c00000000000000000300bf3f5c6000000907600000001c5711c370800,
0x14e8da000000005d000000000000000954004e4000000000000002540001e0000000000000002345c00003000002302594c0000008000009480000000944d90180000250000000024f22c110000036000000002281b000d70000093a4d0024c4e000000000000000000000000000000000000000000000000358002264b928004dc88000000000000000002490000000000001364d64800000000d591d3491933000d421e4500000000d3910000024390a41000009023f0023e8f63c00000000d20023b000008e800000008e400000000000000000000864c800002388dd31000d13405b0008533e36000008d5302112f4ba344b400002334b03b4ae328c6308bc004a929338003345a8b800000008b62c8ac00000000022a000000000000000000000000000000000000000020c008a4008a000208cc000000000000227002264a225000000000089223000000012700000001260000032e22884000022087c000021e00000000000021d0000000000000000021c4961b0000000000000000000086800002190000000000002180000000124002170021600123164ca00000002158500000000204000000084d2200000001210c449324000000000120848000000000000000000000000000000000000000211000000000000000000008400047c00000000020f000480000083800000008340000000000000020c82c00000000011e0000082800826084751c00000002070000000000000000000000000818000000000000002050000000000000000000000000000000011b00000000008100000000468c831d19000c680d1845d16001150020216000000004500044c0000080000000000015cc531000000000007f0007e0000000000002014491144000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7c003a800000000000000000000000000000000000000000000000000003a400000000000000000000000000000000000000000000000000e8000000000000000000000000000000000000000000000000001329e5400053c6400000538000029d534e700000398a027c9e394002740000000000000000000000a7014000000000000000000000001803e9ba6a99a62970000000296a569400000a4e92a4400a428fa3800a368c0028b000000000000000000002709b390e33889a0cd4c52d4aa280000000a24000028800287a180000000000000003218c9926062524e15228551d4651544a128300000000000004b25c962549424c92a0a81381432454237d4118490002800b0405027f3782b9fa7d9f0000027b9ea799e0000027708812376761803f0580d084009d45f9d2730000000000000000013f0027200000000009c40000000000000027000000000000026f000009b800000000026d00000000000026c9ac0000000000009a8000000000000002690000000000000000026800000000000000099c00000000000000266000000000000000994000000000000002640000000000000000026300000000000000098a61000000026097e5e9765c00026000000f83d96c000000096a59000000000000000002580000000000000000000008000000dc1793e000000013d000000013c000000002a000000000000000002570001f0000023c3c958000004a0000000000000004ecdb0008e00000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290a3288a1000000000000000000000000000000000001a0671986500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_5 : List Nat := unpack 10 c_Kw_5

def c_Sw_5 : List Nat := [
0x1000290d29a10088a41e1c127c16cd0a5f000290d19ac0062409401902096d2582304a4f80ba9f21e002bf870b386bcc50301d8a08078110c2a10a2283001d49a123f280048f11e13c077cef000490cb6b40fa00627ca00904863e4398494c68f07c0fa11a9880ba9f21e000d797522000c4f1101204c47b82703a97c430b90500793201753e43c001af2e62900189d1482409a18a05e0a5328861700a00f26402ea7c8780035e5c4d40030962401d0f50360152e0871740880fa6702ea7c8780035e5bca60130549fca689a22205873140220290a084b02ea7c878005606bd3e1420003744ca89510a1d432852220003827328200c258901a47b4398494c68f4f60fa11a9880ba9f21e000d7a7928000c2589010a7a41381d4be34cf782803c9900ba9f21e000d7a7722000c2589026a7c4178294ca34cf702803c9900ba9f21e000d7a751482912c00e534a654c29752ca7d4d911000ac887a792220013f8e64f04440017b1ba9dc888000de24000a46120378301ac11a9894e14c1cc0111483d41a4f8461f8148960a11412800a86e91021e8012f800f0e44400a46120a554928f53e6d80f26429843c732000088a41e91127c4e8ff263001e1d5591000291848294522a394629f36a079320e64000111483d2204f8461f74be003c3aa921e4e0d400148c24149a9051aa2d4529f4c00111483d21e4f8461f64be003c3aa7400500522582845050011122043c150dd001e1ee820d4e4834003c927c4f90680078e9a53820d000f153426f41a001e1a674dc834003c14cc9b10680077c99535a0d000ef53226941a001dd2634d0834003b94c499d0680076c9853320d000ed13026541a001d925f4c8834003b14bc98d0680075c9753120d000eb12e26041a001d525b4faa7c002b54b09f14f8003629193da9f00028d14a7353e0031420d4da8342f02a4b69849f2584f49a9232764e28a41f0dd4fc97d2f25d4b8003dda9f,
0x1012318000dd1364441b03508410494803120330003774fb5f8bb07017a018060ec0e01a9019a503a97cad20a3700a5328400fe66802a5c0088a41204f4bc06861a5b001c798a805356298d92063980341011708812531804452090278a64bc06861a5b001c78d580842229c0300c0940d0ada0c39e6e89da662b28207e8bd076990020021789791481a18696c068c618a4580071e35602108b1414c035048fd17a0ed3220e3a05700300c09429c530fb0ba99c020021783f0100444bc8a40d0c34b60038f1ab0108460c11601a4608b00000c0228e41862a3f0250561d40500a89612a2500071e61c4347600402096d1482409e31c5425e1b46c48d8eb0940500a89612a25076263001c78d5caf1860ec5e91d0d60193200402096d148d83386d46191917e0305f07e32e9740071e3572bc860ec00853d1485d1f647826267114664898404b8000d5caf012c50838c300c29c5300021c4308541817e6d8638342341a8001ab01242c5f0ec2a81a41a0060183f0b1800e3cc3c860080fc0500a8bf17c30c068200fc1a140a80001c79878082123f00a01517e2f87e0c301a0803f0a51be0038f30f01041cb181402a1108c00d04045849892122018060a714c0038f30f218c54044181d85dc76163000510a14472ca048809001fe3f80024848d52cb200f2ca590001442844e89e4472ee26d1797702c3984d0e31c43844c911000d0dbb979348010a7a2904813d2f05b34897c00315012c58d59b60280542f0bf17c3f0e28c301a3183f00061ec50044122a80348a83318c3143f06800c55054034000c3d8a31320d064da80f02238077a1715e868828ad432764091d83ae7540075247cd29a634e2849181bd532d40c49196a0240843109812e18400752628d20a1976000374bb03606a1082080061c5e23d9a30088a41e1c427c16cd1a5f000290d49b00088a41e1c327c368d8263000290d39a20088a41e1c227c16cd125f,
0x14ba02002a5c01a4502b91c0d654ca9033000295893212122984681902096c1182527c2640e02703a97c178294ca12ca61a80029184d0a70160280125e01201d2e80800a970069120fe11c261512a0100000a5620c9c838a50303b4180700c60c41513f000374279101486a0a600148c2685380b0140092f00900e974040054b800052b4248e50c4d831024084819223ba8946008101e044368583400092f0f424e6ec9e2662e6134659be03e99c160dc0d0a74cd8054b867403a5d34e0752f9aa0b8984da0494c65006f19802096c000a535a2681881204276d0f90520886c078111e0878b60af2482a890800ea40f1a2346694d39a923e0721a0030690d02942b0180003742798b2683dc98803120338300006fadf9c50708f45b8b800921c4304c8bf0d21580c1190700006e84f1ec6000047a2dc5c00490e219204300060180acb11612c057d0886f26e00c3009019a0006e84f06c0d4210410e0001bb37d72b1ec4681402a1284b0951281f8158001ba0d81a84208268c278008f6020380ea2a81b83f02b346538000dd09e0d81aa2e16e2d91b0006ecdf43886002c3983809a1c638870899222000bc84f482618fe9fc35c2353114d0960111486009e43c4d9110005e53e8703241d41e00148c05c0129f14e6dc1da643563653119f33c0912f0d60fa0f49f10f1360587309a1c638870899222000bc8a10c010cd203911200523017020a7c878a732c654ca19303496c0017913e13c00a4602ea7c878a7360688d09ac09e000389ac0960052304b14e02c050024bc02403a5d0100152e0000e26b05284f00c030760702ba83cdfa574d0579081c04b29a4068c60402985e0024bc011148be09e068618604b6000d58a70280545389318c248488600006ac8584f00c560aba053960500a8a739071d011ad1b2988068c60403145f80c1d81c06186009e0912f000356284850be00c030760be0d02942b070186180001ab,
0x101ca7c1101f4ce018060e91d039c158001ba13c880a435053000a4613429c0580a004978048074ba02002a5c0002941ba460da5089d88114a0981d01b05a2202308118004c0729f04407d338060183a4740e70560006e84f220290d414c0029184d0a70160280125e01201d2e80800a970078112869d4ed1040002941ba460da5081e14027c9041502618a0e80d8030962404c89b17c1b42c04518604c1503f01ca7c000dd09e440521a82980052309a14e02c050024bc02403a5d0100152e00014ad081ba4717e03c0888f1e2328610d30500793204d1961189b02203e99ca100e53e0052309a14e02c050024bc02403a5d0100152e00014a0dca113e2801ac4c80d13233c1381d4be0bc14a650964482b83306e20c17047152018060ec0303340c8104b60006e9101486a0a60bc3a8488228c30260a81f80e53e005230a70160280125e01201d2e80800a9704d04f14a2fc000a506e91d8806d18a034300200ae0cc1b88305c11c548060183b01f81811a0640825b0460949f0bc0703405282607406c000dd09e440521a82982fc0184b1202100e00148c2685380b0140092f00900e974040054b80005283748f6106188808c204830130540fc0729f05a0006e84f220290d414c04407d3380148c2685380b0140092f00900e974040054b80005283748e1b5930bf08c2048308805a2941303a036018060ec0302340c8104b608c1293e1780e0680a606e20c1704e266308650f2050079320001ba440521a82980880fa6700612c4808408a1603601c0260a81f80e53e005230a70160280125e01201d2e80800a9704d04f0002941ba4727e2f8220fc0400d00a0151262641381d4be0bc14a650962340c8104b60701182527c530d400148c2685380b0140092f00900e974040054b8554490914e85583500014ac54858bc11a0640825b0460949f09903809c0ea5f05e0a53284b2986a000a4613429c0580a00497804807,
0x11822141381d4be1f0688720b8984850d20e6125318030962401481301ca7c00a4614e02c050024bc02403a5d0100152e09a09e0b0181650220a8a003e090204000a5684918100120425207000f0220802288403820c2c03a05423c2313604407d3394201ca7c00a4613429c0580a004978048074ba02002a5c0002951f2460780e435829206858360120425180075247c9181e0396929009f820028054e720b31891c85a231600bc14a65394810c223a0f84903905c4c27190080d04011c2602d10e0880fa671be1800300c1d80ac0c08d0320412d82304a4f85e03819c0705303725c1ed0996702617cb68af01ca7c1704e10c0a00f264000374279101486a0a600148c2685380b0140092f00900e974040054b8000528390d64f4418a504c4a83d12115404c2f8ae15a0394f81b05a21c1101f4ce018060e91d039c158001ba13c880a435053000a4613429c0580a004978048074ba02002a5c000295231420721ac9d85809a8a06000f02251ca2943001d48a103c072d6d2083a1323d0939f24906f49e2660da1602288403804c0729f0029185380b0140092f00900e974040054b813c0184b1342401d02a2800f8240bf000295a10371020481086213025c0075247c918a182a024084a40e028e2205f8302ca0441514007c120000a56840dc369420740500a84439245ce6a0701a0803f84004c0e80d8df0c03340c8104b60180629e0c4048108be28c8810e96f28a510158bc070340228580d8070530371060b827133184328790130be2b8b580e53e0a00f264000374279101486a0a600148c2685380b0140092f00900e974040054b8000528370da4fc151dc4442c00781110242c9a82f052994090213ac5a8478c110a09c0ea5f3d48e0d49384c01f0688720b8984a100e53e0052309a14e02c050024bc02403a5d0100152e02a0002951f03748c1b4a103c2804f8440a504c0e80d82d1101186584d02617c570ad,
0x13460e444a5b0a694828176016158348c40149788784f0020240034307ac384f90b0220006e84f1ca1e04f9e713c7984e8521c841c3c80312033cf4000686c38353496f89f40680d0ae0cc238a90000200331264e4240800d0fe1002384c0000200331064e41c0701402a1107e0341262484885e0000200331521602c068570664703580001001989321212020078051e0884d98da4c63bd0c1a60b697c58224372959328aa1001c44525c008071148080140001e94201203c0286d0d848c280244bc3c493074076990268820a21753380a0000f4a10a10100840080049201c08801000514028dc0020001d8021bc028007530020052300214e0240400700a000d600a360070001a90126880e00034e020d081c000694039ac038000d180502e0714f90f0006bc0100f0225d4379370460949f0031204a00c8104b60006e84f220290d414c16a2d0598b245a7d0c50790960b06e08f2840394f80148c2685380b0140092f00900e974040054b83200e91f02606c000a5038060811643a22340c8104b60701182527c0006e84f220290d414c0029184d0a70160280125e01201d2e80800a970000a5a96074090210624800d86213025c3085f2ca598000a588e04c3da143a60b01816502226c4092e06e29827086050079320060183b01f8200302340c8104b608c1293e1780e06701c14a0741688704407d338001ba440521a82980b80184b1200a40983e0900394f80148c29c0580a004978048074ba02002a5c13413c000a568406c3d2123a40b01816502226c10081254098000dd220290d414c03600c2589005204c1f04801ca7c00a4614e02c050024bc02403a5d0100152e09a09e00052b426220743407a25606c3d92f05c3044282703a97c3e0d10e41713090a1a41cc24a630260394f80148c29c0580a004978048074ba02002a5c13413ca002c0605940883e13608024081000295a106d0521a03d12b0361ec9782e,
0x102c398f82453d68fcf28cf2820006e84f3104c82a08e4c86151f10e2729885b8b60b414c45a5e21e000508704f81b4040161cc4203c0770ec14894803120164d184f07235c0201c4520682180a4b643ca08006841c1870010620c00402a0c2004003422860380a0150942584a8940fc4fc768630620a80096500a0011f44701002005800070d0c0681200e0c49006213025c308012ca0140034388e02c770100120b00111f0000e1a1c460100006e84f06e8d47b1301722e06a05411c9905d0d50aa36c09853116435288bb1922b00680801618c621760021401225e1622082885d4ce0240525d0080711480e21e001a183d61c040000dd0ce198328642120440804f002000a1b7c62ad19bd8700260006e84f2fc5f45b85a2f88d00189025a001be37b0e05dac101125a4240b0e606452ca5149222504018900b41b80037c62ad19bd8702ee0401912c04c4440b0e6146288508a01380006e8670cc194320100a622cbb0500489788624f0e22005580a4b80100e22901c43c27801012001a183d61cc44040001ba13c3717a2f25e1190b60b400c041e30a41d83b8780f2241189e4000d0d8737c62ad11bca7d0200006e84f1ca27c4f09d1c8001392744ec9e13d0710100006e8e50f027c3b89e0ec274290e420e1e40189001004c410b101a18c558800e22292e0ac1922ec6c25d0140440485934613c1c8894b643c0034307ac384f80e00c0307605e0200388a000010c3988312214c9c068554947cc9e85101499c8780013e9f436b5b0104f42a8d505a0c8888161cc28c510a1140270000dd0ce1983286409e004878511042c4070ab1001c44525c00c0307605e01018c620ac1922ec6c25d01a024052670000f58709f2149f0098d409c1512a87424c5c40526421e0c8888161cc28c510a1140270000dd0ce1983286409e0040480007a27d3e32001a0c898038222058730a31442845009c000374338660ca19006859,
0x13ea01401000b380243800f000020000161cc0380600a0000240027c004060010070011e807832024444038004f6038a591100e0013c80c294444038004ee028a491100e0013a8000003742783606a1082085902600c09090498038008002ec01c3e80721e001ca8014b40049f00c0017440387500a028004cc0028ac08001000d800280f00a01c5a8b41662c8004640200006e84f322640c798e0005da4c00e282048002730120006e84f0123e5220113048e4071834760407a92c008000388123fe0488780070c044fd81121e001c10103f404087800700038fc80e21e001bf00d21a034878006f402c8600b21e001bc004072010878006ec04c9d263018002e10124a898406000b7c04529a60018002de01011897c06000b740392825d018002db00d49c97006000b6802c44a5b018002d90040080711480b0002780600f00a01c799250e80ed3216e4386bc6ca622d25a10a850048978050010002840580c0160008780807e0200071f0163b80100e00050c0396400e02c002460100200580061c0080100d0015280580b01a0022380e01e014070f32e889c2885d4ce5c9131bc276998b81250e80ed320040388a40d0434b6028008006840346400b002002a534300402c640080301c0a704303496c0201c452008050010001c4bb80902401c811012003fc7f00061d52c0406f1f401d16075078028008d60fa0f49f10f0001c4bb8a100403c028b51682cc5922a1f401c378d60fa0f4000dd09e3e12010e2729885c8b81a8150472641743542a8db4ce43c040750784f80201c45206821a5b0140b00480e01a008000380020180602b1500d06386e0b414c45a5e0d6474c49320a82393204c23c635248551b699c018901981c00c00117a0e46b8040388a40d25b21e42008043014001a10700100c8888161cc1dc3b052198504000dd09e0d81a8420821641c8d721e00c480080080711481a4b6002570704f804019111,
0x80601000800804000000000eb006000868020d40080010b0020cc008002120102000500041c0011b008000004230064680180000106c011150040000041700244c008000010540298700a01c0031e00860402007000c580197f00601c003120045ec01007000c4000a420220040048a00a8dc06801001208022330160040047e0068c0020010011f001003024240010000d40052680900200036802]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨4, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨1, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨5, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨5, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨3, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨4, by omega⟩ false
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_5 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨5, by omega⟩
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 6 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_95513__k9.Helpers

theorem PEqualNP.Outside.V_meta_95513__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (443075978171388636783353407999530839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (443075978171388636783353407999530839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95513__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_95513__k9.Helpers.lower_0⟩
