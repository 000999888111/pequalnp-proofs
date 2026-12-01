import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101769__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282366919314577416326805424749674496 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446683089200480256 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4286627840 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (63616 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 6 → Bool) : Bool := (18446735865758613504 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 5 → Bool) : Bool := (4293574656 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [12, 14]⟩], 15⟩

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


def F_3 : List (List Nat) := enc2 4 4 (rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x1000ac40000000000000000000000000000000000000000000000000000000f682d00062c0000056000157aae0006281f0001b60000000055a0000000007a0000000000000000000000000000600000000000000000000000000000581ec3d600000000558000000000001cc089893d4000469e91b41c86c800048aad550000000000000000000000026552aa000000000000000000000004618830e00000000000a9c000000000b1532a5000000000000000000000015e618c280000000000000548000000711b035c002a3000000000005440001592815ca8400000000000f400000000000000000610c1982302000000000000000000000000000000000000000000000000000054049d4f9e70000006b0d5000a78380003cca746a000000000f2800538000c00000000000017f000a6c0029a0000014c8000000014c0003c8000000000005f819800084054be97c2f60009300024a000000d33c60000005f52e5e8000002f2000bc0003c40014b0000005dc000000000d94aa94000000001243c20014980000000149000246000000d2000000001e0000000bb000116a44001222422b4688ac000a400028f51ca354600000000000000000000000000000000000000000145a8a00000144a88000000902873be0000000050c000000000000000028500000000000000000000003bc000000000000002f049508a0d410002eaa040017450000000173000000b9000000000000000009fc0000000047d3f0000004793e8004f8000000004f60000027a000000000004f2000001712e05bcb716d0009e13ba764ea0000000000000000000000000000004e8000ee9dc00076cb60000000008e8004e60000011c000001390003b4000000002d62283788915600000271000000000003b2000000004e09bc000000000013726d000001360004d60000011b4d49a5340002d4468b49d80005a0002673ae0013300000000000000000000000000000000000000000000000000000000000000000000000000132a643ac07c0016700000044087000598001190460002e80010c000000000000001e00015400131a624c2980000000001b8000d000000000000000000001182ca7552f8003a8000000000002a40005c0640ec1508515029c5300000000018a5e10800000000000000000004ba0d52e05b4b6000000000000000016422e58d2d000000458000000000012c8294b01680000000000000000000588679612c0000000002be000000002bc1648a9d34ae000000002280000025606829467113090748e89d0000954001120000000000000000000000000950000000000000000000000000000000000000004a60008895d0000000d822000000001100b03340c000000000002524a20006600021e00000000000940000cb000001278000000000010e1480000000000020c8685708e050650820da000000000d800000056146000000000001ad27000192000860000000000010b000204000000000000005549a000000c8214000000004984240000010000000000000570ad800000000510000002848404120e4188290400073c0024b494925240000000000000000000000000000000000000000000000039c000638a00000000015a18c00000000000000ac80018a00000000000734000002b0000000003980000000000055c0006a13e150348000000012389e0d000000000000918620000fe0000024548840c00000000001219564842744e2410000000000018600081000480554000000fc0000023f2a854ca91010008f8e59ca392000000000008f400000000000000000008f0a89c80008ec4da3a4720011c000184000000000000003e800200000000000003fca814f1fc000000fd1f8000000001f60004d00046e71c000000008d80014e1f4000000001f2000001c638a7104c80046a5347c0f738605c0d01c0260180400f00601403804,
0x1000000000f6298000000000000000000000000000000000000000000000000000000000000000000000000002960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019a80000000000000000000000000000000000000000000000000000001bf2940000000000000000000000000000000000000000000000000000000cd000000000000000000000000033300000000332000cc4000000000007a8984668c8df330000000200c137a3003e07b000cbcde2312925205f8000000000000065c0000023037651d9694645e00000000000000000000000859632b45cca994b2837400000000000001168000000000000064ec9992800648c8c00322000000000000000000000028a6e45f3216406e0339b717a3d079a2c63e8acdb1b5454510da0f236600000000000000001434528a1139b21e26c4d81af44c8951222335c6b400000000000001ac4448851021f3566a90f1a9350c78a131d0a6c700ca1d43869c5e21b434c6c7800c634c658c000000c5d8b3156280000031301a00805000176118058010126980000e624001888000000000031000000000000000000000000000000030f00000000000000001870000000000030d00000000000000c30000000000000030b00000000000614c2400000000c21838000000000000060c00000000000001828000000018230300000000000000c0800000000c05800000000017fa195fcbf57e2fb282000000000000000021834a00000000000000000005f40000000000000000000000000001a40000005d0000000001f82512e000000ef0000000006603c0017c800000258180ee00000000000000000d19401720000000012a0000013f3446840000005e00000052000000000280240017c0000001e87685100000000217000000329a00f200000000170000000ec12885800000000854000000f03ac3b8000000005b8000003a832214000000000760000004983a4260000000002cbdc0002e040bd800000424000000005ea8457a0000000000000000000000000000bcc0000000000000000000000002100000000000033e000cf0b627c000000005e44f40013c1d2001788000006744919c000000002f00000009d8e841e000000000000000020e1cebbc0013a0c62d4000e641a1410604f08abb8cd800000394310e400000176aec0000009c8b41c600175a0b5d40000013826eba4001365d0b9c000001c4244708005cc82972800000668702e40004d57180000000104934410b88cca0704eb850319840a0017004e408000000005be0016f0000000000000000000000000000000000000000000000000000000203000000002dd00000101044402000002dc5b6b68000df1bc0000000000000099ad900000000000000000001325b000000000000000002003fe0000000009a000001fe5aeb5800039166000000005aab5026197000000002d3120000fe88f262000001fc5a4000002d13f6000000000007e8002d032c1d49800059e00000000000b38caacd00000000194000001661935960000000007064859000594001648b1000000000001ba000978000000000000000000000000000b2000000000000000000000000000032200000000000b1cc81f958c7e00000058a0016218f25c00000000000b0cfb92d000000000000000016118e2580000012b000000001f6000000000000967d408000000128c68613e800160800000000952c00000015f80057c0015e88e578000001f3576ae80000000000000000572ae0000000003715bab60007c800000000000f8800000000c62b5000000002b40004a4f800003a7bc218000000003a037000accf70005640000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000468cd800000000000000000000000000000000000000000000000000000000000000000000000000708e09c0000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x1038834d520b35304ca62130140038f21061c42ce48030064b80481c860726098f700e020028dca689d10980a001c798732c2127200180325c0240e43039104c7b0070100146e5344e884c05000e3cc3996107374038859ca212724839c88624b80100300ab119691164a43e4ca109224f0360040d6134869ab8f66e804946a58768bb0052ea9b9c696598a258b9a6b2e29a8b7a6770a2a25e82e2f28bd3c9834ee6093a9814e6602cea7572a59e6694070c45e5f0946fc58e5b0b76f4586590b66f0576580750e23d05202000e02087800a689d10980a0de504bdaa156470bddae075abf5d7afe766c01ddb04790bd9dc303780c1c001af6efc79089460081b49e06b09b2406647b20c1bca08006ee1c1c61754dc0103684f0d6136440c98f641437941000ddc383842e69ac0206d09e1ac26c881031ec8206f282001bb8707085c5350040da13c3584d9101b23d9030de504003770e0e10b7a6702c9f4a227b3709fd51f871de000382724e89d93c17945e0388594c2123dc838f6824108869ab00800c049460061cd8704000e02087800a2e5a4001afe3c8463d977374010359390da13e4590d9101598f92a6387d2110ff8423f88600e20e518849ba2168bc388f470a2a25e82e70c45e5f09414808105a67a3246906a6aa369ad07a6ea3e9bc37941776c11591c2f76b81dc3030006bc872112ee024a300e21a3fc839462126e885a2f8464a8040030061ce8b96942006d07a7741a9d905a7500a3729a27465a4458f10d62c42989108620569870402ec014bcaab4260288780000e0238faa64f24813b8ac4ea341398ab2ea418b99052e2410b7903932bce451399044d63f1348f8662bf2df8f4134350040dabd0bdaa10de504003770e0de5bdb7f70ee52cea7501c42ce310728c424dd41b3e4020018030e643510d1723201c0410f0000038f30f62e0110520c41e9dc071091f041ca34173e2020018030e64351010b35545cb400701043c00000e3cc3d898044148353b18b8282600400320c0380187321a87c859a92126a28b9d700e02087800001c7987b1100882d3a81b4229dd07a7641a9d505a7400084a9a27402c9f4a227b3709cc55a751a09dc562792409fd51f871de0003857f2f2aaca227c02c5e002a7b34c5dc5df871de9fd5197b5420003816e2e05c8ba2724e89d93c71f54c70958b2b55eca956a2d556ca554b2854ec9cd732c56abf3ddae0f0e3bc002b2384c57c38ef0009fd51b14f0e3bc0017b542c4fc38ef0001bca081235211cd38bf34a1ecd187a95c054520021424f84f827b84aaee09e855870955aa6552a8d53aa155ec6cd5818562c70d6852e3c02d59b1d35e507a90ef362bedd5a18146be9ddb04770c0d5aafc001e1c7781234e744d287b3461ea570151480084f8651423acd4b26b92ab2dd2a635e504d68523560638f00bea43bd53aa1552a8cd8afb75686051afa780c1dd9b00f76b8000787556a98091a53a068c3d4ae02a2900109f07c284749a964a69d91dcb55d6d9519af2826b4291ab031c7805f521dea9d509b15f6ead0c0a35f4f09843af5fdeed70000f0eaa55181595e73c520023440484f83e142248d4b2434ec88d2b21b96ab6da2a135e504d68523560638f00bea43bdd5a18146be8d8afb784c21d6afdf76b800078754ea85886285ec001e42f661f8a17b00078cc25876285ec001e130861b8a17b000780c1d866285ec001dfb066178a17b00077ac15856285ec001ddb046118a17b000770c0d836285ec001dbb0260b8a17b00076ac05826285ec001d9b006058a17b000762bfd80e285ec001d7afe5ff8a17b00075abf50c6285ec001d5a18633eed7000056abf18c7bb5c0000d8afb62feed70000146be988fbb5c0003142f65f78897d30e3dd8957e00601ad08c8e275fbc780583a08add970629431d487786e624ea97b7866342898b61b5fd8758061f60788583e2b612003ddae0,
0x1770c0d591c2f0e3bc0027c4f3d48b886b3780fcd61450009f0bc75214aac12694a2dc014bc9b72ee3c8ba9b52e650cb88f12f6a87c38ef001d489ea7c4e66dc039412b250cab13f13c4f42993b0d117500455098000a23516b2c741ea4c00e50d1f1412a64fca913d2a2000a230e27511d1f019482a211fa874867792385d48a122b1201ac037aac038000921a8b596b6c701ba3a00c0dc218393240f41bc5f13f1203ec472000001d35b688d089da343d2d442dab007e6b0091a9378290011af15027c089a714e694531a314aab4f45c00e46c57d8a35f4ee181ab2384001c28a03552f0f400300a2340192d6321699205c9721e26201d0121284f0026380a45282e8383ea1014f852269dab01780c1c51afa770c0c005bd140018859ab97a5300206b16a1b459c930432108586f282001c7b800e05bc7b80e21a8d08594c2123dc838f600043a098f600a5dcdd9754605cca417128e5bc5f17b542001392744ec9e13d1780e28bd710703651f05096e00a5e4db9771e45d4da9732865c478f871de5ed508006f29cd0f012356958d49bc34e2fcd287b3461ea58075362bedd6afd0006b9532a8554ab1881ac14a6a83acb1228290dcbad5fbeed70000562d10d69a942a278014b622c2941f9ac28aecd800a35f40013e178ea4281a5dbb5606600206b5d01c4a44821001bca08006fd61d3b06c2e660c0206b40e1c45f47c1421bca08006f16053906c2de608314881041c0a27871de001a8b854fa5e4a201235e45cd484735a25e57015148600d38a734a298d18a5362bedd5a180000f5a19aa978604091a93a66b419cbf3432bc0f8a00046bc101a314a694531a714e27c089b15f6eed823ab43028d7d7bb5c0ac8e13b8606001a19aa978290c000213e0445081f97a0a6570cd14a8c851afa770c0dd5a1800002587b1c35659c0ca4751e9154724351a9054623f5160012432dad05940710d47442ca790929d0a562c210940008731d64a418049632bec48844b34271f89a5b615cebd7f2b2384000bb86b35627dbd9613a4c40ad4b14251f0cc5b40e0eb57eab2384000bb86b35627dbc95a45e9e45ea776409d58fa7336fe1c778000e05e4aeaa6e3c518baa6e2e69acb8a6a2de99d3c9834ee6093a9814e6602cea7572a59dc696570c45dc28a86fc58dbd1616f0574388f499a5026289697c2525e82e96c2de590b69601d5bb255148081e42f6780c1dddb04770c0dd9b0075ebf9d6afdf76b81591c20012bcd79170081ad7506d27921526c9021ec655f3243ee0210f20e036834d520b3530a44d41c1f44280710949841d3790d43e844a321301443c0037c4b12d10a3804b92e10b38f4c931cd197600a5d53738d2cb3144b1734d65c53516f4cee14544bd05c5e517a793069dcc12753029ccc059d4eae54b3ccd280e188bcbe128df8b1cb616ede8b0cb216cde0aecb00ea1c47a0a40401bca097b542ac8e17bb5c0eb57ebaf5fcecd803bb608f217b3b8606f0183bc2610ed580bb15fe000d7b77e3c5180206b5ca1b4cf48149924888315570c98c80084ed0aca841829a1bca08006ee1c1beb7f708e38bbf1e4204252627700a1098b10a61c102411358f4134350040da13e440566388869206ea2e4650701b41a8740380842602a098f7840539059a80de504003770e0dfdc2177e3c840848084ec9dc0284262c429870409044d63d04d0d40103684f9101598e221a481ba8b91941c06d06a6f41669c04a208403f6098f600e0210980a0de504003770e0de5bdb7f708e38bbf1e42041d37a7600a1098910861c1023f1348f4134350040da13e4405663888692088a2e5a0038080de504003770e0dedc2177e3d04a10808414835378030066300284900001a10808a4ac71108040d66603699e8fa56a4911062262d93190828262159c70de504000706f2e38bb9070128800da0f4428351020b43e84c05000e3c84086a1f43c8380d809,
0x109e1b0e94880d91f05089f022c741d0a35f4eb57eab2384ee1818004fad0c381ab978d2da896f3a40652397048a5bd2196e4825b51f96ca942c41c00607a7b81b8b088e77ca19d668a346c09826f21c1889d261e336da8929620e65781f140008528c055e232e007270882c35004076024a2801492033a9a1c4e62aebf08a13e0458e83ab185f64406c564709d6afd75686051afa0de505dc3030009f5a18703572f1a5b512de1b0e90072825509e8532761a09f90289064e2a84c89e7ec00144696d45a214207a7b80ca452de90cb72412da8fcb654a1620e0032473ae0ec04a490180dc584473be51400800ea4d0d873276b40f0eba3e2764000014461d11cef806072b701bac8ac4a2aa59700000e9a1b0e64ed681e2473ae5081e99348c06624a3f48a8a121a274828991f9b149203000752620d10a19d600a5dc231750272202206a0081c5179733065ed5086f282001bf278b0e9c83627a4e85c0b731c70a5e13b1ce3945e0a2800359d495827c28a57438b2e0009f0bc9ca28a9f44517917b5fc907871de003a91ac686ac13c8bd1f24180741956c4250ed1c4d88300d90b3924350f90f00084c0571f01a01cf700061c02001b1441483908169036834ee20b3b683cb5a111134b8c7d2c31d490303262ccc902e31c0526a8091a510e68c431a710a6a4424c60493100ecbc022278011af0406c57dbc2610f0183bb860628d7d7bb5c0ac8e1000006848d60a01485a00710d47a42ce510939041cdd43125ccb4e7465406d80eb4cc348278010a103f2b819b4206f11d1f30f06c008018052d02944b80701104c7b10f0014d13a213015c7d0c80965ef217b0a35f4ead0c0002884e8a183d35a4b8010a103e27cd24ae067334eb34206ed8501c4747d190e730f084cb06e4131ec43c005344e945c8ca13015c7d0c8a512e28d7d3ab430f217b0002884e8a183d35a014b401b4225a50791941a5a1059d700084a8b9192849180c94200e914ee94139690d3f13f2049053d13d1848fd3c55b3ff15cff5535a113cfd54f59b12cca54d5960f41bc47592d4cb234b22cd1c673450b0d0c19cbf3432dc49cb30c72c41ccaf03e280010a53be27cdb145002924063bb608ecd803af5fceb57ebab43028d7d0004f89e7a91ad2e44e81c9b628450803a46032504aca4550c4fc4f13d0a690d41a415048fd40c5d5b35856d4555ab5656b359230d442d83d12f3144b4bd05c51400a49018f0183bb8606003a91ad2740e4529df00e4fc7a9434665c00296f49a504ac13d18916c9935707730c76dc6078e28ce06c0085d5158713be1ac2738c07ae10085c80cb70013d8d029648bf97736c5e45e9450025ed50bbf60cac8e106f283e1c77bc060eee1818004f89e7a91ad2e44e81c89f36c01c9f94b286cd4a280127a310a09580009f0bc752275168b7a4d1985d002c9127a5c4a396f17c5dcdb17917a9ccbad813be9d4915835225ed50f871de0013c97271a1c4ef9bc2e0014350042ea8acbb9b62f22f4bdaa10de507c38ef0009f13cf522e41b0b70703780103693a0d6139c485f708042e28b8b8009c4f0021420e66006d960161aa13168864ac6814b20a6437941564709deb05770c0c51afa75abf40027935a290384498b20e4f79ef82a710010032149340496320e62c0380821e0000071e63ac940231131606d07a6941a9a108889a304a29206041669c0100301262e0a09800e0210980a001c798e80462241cc580e21a714849c38287bc0100301258c0000621cc75928046224288324d01c4351b90b1f841c7c9091f109cfb41f2530646dc173e000189314634c888700546e30157aa2354049881aa35a6a5a28d6560934d79173526f0d38bf34a1ecd187a95c0545200214225556aaf13e09d558d95521c5538d8b8c0f2e582cb6a35ee081071466dc78b56f2b85c284eb0277ec6814b245fcbc8bd91c43a4981a362bedd5a18146be9dfb06,
0x13b628416db2054dd81347b080c3c1b2751e69dc5e4131ec43c0071f1774b0ed52e4e65bc36179370e105a0700cd224232b2384f09843c060e28d7d3b8606ead0c7871de000bb90c422c713d80337087d089ab001c780410d356014bb90f2ea3324893d2e6520b89472f6a840038d64a5e0b72744ec1c4f700e212538838fd0004388510c840538030390e80dc1c349050d4018cb50ed2f00889e0042843bbb15feee1818a35f40001e03a89b560d68a4b727a40889e0052f4148a5224ee1818a35f40038f31c1406aced81948689520a2447e88d2480c001d481e24448c4fce90072825609f89d27a2709d89b8b64ca2984b89a1d000144690d39ab1420725600180508400c1b30e224025194ae02a01c044131ec43c0051723284c053ab4300038f1ab14a44814cbc0a2c74600a0004abd1609f04eee1818a35f5eed70000e3d700d58a4350048d484734a1ee570151480085082f34e984d1a5f98457cd8afb75686051afa77ec18001ae358aa04f1aa34e048d391534644e5b8939620e45000214abe0d4a6234a980d8afb766c01d6afd146be9dfb060006b8d609e355308af80300a8dc018d0012071918a963620d8c85a62a1658995f61e3366182f9763b25c99f96a3aa5986395e07c5000214a300038088263d88780077ec19dbb0276ac05d8aff75ebf9d5a18146be80071e13cc75571ab1800181b8430721d22f89f89826c0003a078d6da413b2e00181b8dd0727ea2e8c589c4080003a078d65a513f2040181b8430726522f8c68943080003a078d6da313d2de0652394248a8a121a274828991f9b14920300075207850ca11454fa0c9589e935a0c40075297b706c6b502dc038848fb20e2660fabf83aaee91270a40761071694162f4859c921a3f9088898407ce92060012072098f621e0000071e61cc518c31a006c746800e20e69c849a821e0000071e0104308520b17a7362fa0228001dad0ab2865589f89e27a14c9d8686b29322a84c6380a65e16d0780181c8b1a965b12480c0760241b8b088e77ca2801ea602f8f8180006acbc06c61cd0da88ab0081c51786b2769ec90a771589d46827315765437d7e1149f0a2a7917aac46d38c07b7203289e004284b7753017c7c0c0a502a6b419caf2241bca0ab2384f01838a35f4ead0c000356d0d871786b0d68360ab2d282ceda0f2d74b8c7d2c31cc98b33240b93185ccc41dd72c165c907ae3cceb8d2761a8022111121c517d240c09ec90a771589d46827315600801d9724d65437d7e1140151ba7c28a9e45eb23152c6c41b150b2c4cafab115b30c17cbb1d92d4754b30c76cc16807011d4c0580903904c7b10f001c7c0c1ad0672bc8931c0532f0b6bc2610f0183ab23841bca0bbf60cedd813b15feebd7f3ab430000d5b4361c5e1ac35a0d8284b71ce2e25b4b79d2b0c785a52d189e5b89f89e27a14c9d8688aa131a8032b18138350040e28bc369974f64853b8ac4ea341398abafc2293e1454f22f5c20106fe22d8ba595622b5bb82ab80146dd8eb96e24ed982d1400098e83a13e0445281535a0ce579120780181c8b1a965b12480c0760241b8b088e77ca2801ea602f8f8180de505591c2770c0dd9b0075686051afa0006ada1b0e2f12f0b6807286910a0a430005118b13a2784fa2796e00e50d211412aa4f42993b0d04fc8144c3f31542644f3f60f00303916352cb634906a0dc585851c111cefb7d056c542cb0f19b6e43bcb51d52bc0f8a0004294602af119700393844161a80206d3dd22040c8018e0ec0494500292406753439630be89f022c741d2b2384ec57fbab43028d7d06f282ee1818004fad0da5b513561c25e1712da0652397048a5bd2196e4825b51f96c0009218754b2d83005200255e23050895b801cae303c70813dc509113e0458e83a9102064710e146be9dfb06564709dc3030006ae5e1710da7b8010a5180284492af1196d0385c00e4de099b84,
0x1384f0183bb86060004f9762e05e0b706b2b2738369374ee34d3a8d54e6352c31e1b28a76cb29f4f20513d841000c72c6b856b6d64b8178696df8b727d29001ca192e2825649f89e27a14c9d8688ba8022a84c000511a89ad6b20f487033684a40d60124f8058d2887346218d38853522113b8ac95ebd6630249880765e1e8afc814d7946b640a84f10535676dbb1040d8010509ee0d64393a9b34e63c53c8144f6106239df28a006a596c492033a980b00400c02849840538869ab012072098f621e0038f80d00e03e3d9032f2574388b1362bed3faa3756861e1308780c1d591c20de507c38ef000c72c697661ce14b88ac00e4eca493d37c4fce92470ba914241410d35601c4541640d8030392b042807143284424609070f80f41bc2725909495b43156c8c54b2119e6a8833573c8d3c92b4906ad401927c02c9dc6959333762c71d851c01b46f9af4c6e2c1e383046df415b7b15d3185cdc712b30c17cc127f6fc3cdb90ef6dc74cb10732bc0f8a020a27c1f5cb058e3c5a83b0129e40a27b08311cef945003d4c0580200601424d282374a88e21003683c3720b15483444525443080a710d3560240e4131ec43c00213015c7c0680701e5e4aeaaf1197003947e0ff20063c86145238874930349cc78a753661c458a7f546ac8e13c2610efd833bd60aedd813b15feebd7f3ad5faead0c7871de0018e58d2ecc39c29710d64381c03600d5642e8392b0919171433ac0f41bb450b0d0c199ac2be0ec04c473be51400f53016c44945192348400da0f0dc82c5520d11149510a1301400801805093080a710d3560240e4131ec43c0071f01a01c078006389e8bb30e55c27a574b09846b9a8b4869cd58d510605d2f0f40a40046acedf1f01a01c07bb860628d7d000638e144f0a020a5601c0062865081e8376864101ba3a6ae0edad01e6b0089a78306920a2618ed9761425a87698c0926201d3585a04f0026a053c5282eb8c0f2df023b700ae5e1e8afe65dc5091704185be09035676c360041427b90980a076024a2801492033a980be3e0340380f2f2576400c790c28a4710e77ec19dbb02762bfde1308780c1c51afa770c0d591c20de5040031c2ed11aa50030e0e14b8b760d44100393d0a64ec344550984fc7a943466504e003c1609f44503b01251400800ea511aa51782e35f9a8b43208014ba9062e6414b89042de40cbdaa10005d8bc47b206014b99052e2410b79038f4099bb9da2f22c6e081070a18a441482ea8c13c8142f6a85591c2000c72c697661c1c4588b06842901e89795c054d61a7148008d59db1420b4d7946b640a81d80988e77ca2801a965b12480cea602f8f80d00e03d5487113e09dd5a18146be9591c2770c0c0031c61d701bb9da07e6b0d38a40046aced8a105a6bca35b2054dd81347b140d0c582b1310d408603d4620ec04c473be51400d4b2d892406753017c7c0680701eaa43889f04f704083850c428d7d3ab430ac8e13b86060018e30e0e3224bc8b100c0e4588371600001d446a940f1a18b0064d444127c3945e0029731925c44096f0d85ed50800b1a5d8ba488290014ba9062f22823d0262e6520b89472de2f8381ee2ee7683584e4ee5f13a97b4e65e9bb82ab660b4bdaa1564709d5a18000c71870a1684e16c614700a5d4659730aa5bc849710ff23c48c870c32044847f1be1b0021792badec575b71d2df415db90eee0c11dbf0f2e2c1e5c712a5ed5086f282ac8e13bf60cedd813b15feebd7f0001421a8bb0703dc010388260da3963d8409121183584e0de5040031c61cdd9c2d8c2ee768091a722a694af1a32272dc49cb30c72c41c8a02d06bc101ad0626ac148a505c6a4421b15f6ecd803af5fceb57efbb5c0ac8e13b86060010931c006d425e94f29c42ca780021c4321014e4764280742b58c4251c907470c9c8842958724d07b253dce381638c07b7281f5c80ca278010a505d2f0f41ab,
0x13841bca0a7f547e1c778001416358e1770102302ea46033560fea451e11543494000e90cb893f187554fe45111cd342f5891629048ea3f4f84f44e55132b1343a13b2e0d241ad8515650ca103800c0f487037474d601135a03c6b0b40a505d318124c403b2f0f409e20ae11062130146aced83b01251400a49019d4c05f1f01a01c07b50064ee181bc2610f01838001416358e27d0061b483078b780965c0347004e1a629676ac05591c20009f43689f35b62458876b700ae5a0286f8385a4294762bfd591c20009f43689f35b6145588c562621538d8b820405200270a415591c2146be80031c6a2c40502a8558aa84f08c3546bc8b9ad07f2b80abab430001882a8558aa9532b014a230039413984f44e13f1864ec3f4592631343a45111c0e003037396d6037d94276e301edc81dd3142e32525b0a44d10a01c424609070f80f41bc2725909495b43156c8c54b2119e6a8091ad20c50ceb3552fcd1468b4906ad342f3500649f00b09f07c9dcbc27524772c1659141d624715851c0e3c7bd813049ccd948c49d21085c802120ec04a790289ec20c473be51400f530165e4aed282374a88e3112514648d21003683c3720b1548344452544284c0500200601424c2029c434d580903904c7b10f001c7c0680701eabc465c00e41a80206d2901c458cc127f30c179a32272c41cb790e16d4491a52bd2cc31b7d0576e43b9a722b2dc49b8104b6f4321a93a72fcd0b890bf714d11af0402940acaf03eac8e13c060e6c57da7f546f09847871dfeed703ab430ef582bbb608ed580bb3600ec57fbaf5fceb57ebbf60c1bca0800639634bb30e70a284b787200e4eca493d37c4fc62a470ba50434c5c1bb5601c45416451400f53017c7c0680701e0018e35128442dac837396418d58296ae0eda783097816e588399763b26182f35e0805281595e07d591c2f76b81d5a1877ec19dbb0275abf40031c4f45d9872ae142279a8b4835a4185096e3971f499b8104ade4385bd0c96d4490a0290eb57ebb5602ac8e1000b1a5d98731c70a1b4a40d2b163913b01670608d3e8354ea48d399e0b7e142c28e19740c1be82b69c12da4074b727a6290678982709e0072821a62a1fdab21749d95948c8b81c0062865081e90e06e8e89f9486b0089ad01e3585a1a816e14a0ba630249880765e1e813c414d59db4260281d80928a0052480cea602d3c8144f6104388b100400c02849840538869ab012072098f621e0038f80d00e03cb88ac55e232e00724fea8d591c276ec09dc303784c21e0307000c72c697661ce14368a029001c9e8c428272e2d9328ae7f89d959070018a194207a4381ba3a6ae0eda996427e521ac0226b4078d616814a25263024988076618ed97e6804f1056a00cae303cb842bc509ee4f8059c509170c398358444ea8aa470cb91428e448132e80153b9784e65dcb98c8b124e2428b34260281d80928a0052480cea602d3c8144f6104bc95d0e22c40100300a1261014e21a6ac0481c8263d887800e3e0340380f2e22b1ddb04784c21e030777ec19591c24fea8fc38ef2f6a840031cb1a5d9873850da5b9c01cb00a5d46517319123473c851661b00206b2b25bc7bb890bee0412dc51716f43c4c00db2e01a354262d30474582af1403f38e0597281f1792ba5ed5086f282ac8e13bd60aed580bc26100004f9ad0725d8381702765640b2732ee9dc692753c56249c58b1c81b00206b2b29f4a416f1eee0c11b8104adfc45dbf0a16f43c5bb42b2e8184b80692d88b34e096d304734a2051484ec501869e40a27b082e38165ca07c0e00303d21c5140083b0120dd1d3580453100eb502dd2f008b5a03d31812249019d4c05f1f01a01c07971158e10085c004e5e4ae8711629fd5186f282ac8e13b7604ed580bb3600ee181bc2610f01838006396344f9ad2ecc389f94800a5cc0b97502724074488088e10085c004ee301edc80ca5ed50ab2,
0x169c12dab132b6e84c1c0069643381b8434e66dcb794a68c5be2f8c68b4312290676b407a630240760241e90e6b008a6201d6a00c65e01128a007a98522f27293e8abf0e3bd3faa32f6a85591c276ec09dfb0675ebf9dc303780c1de13080001b44f9ad27a3640b2771789e4f7a7b0cc5d8aca752469ccf00715cc5c463d851c32044837d0576e43b03800d2d014037086d20b845f13f160abc480fad680f4c60480ec0483d21cd60114c403ad4018cbc02251400f530a49f455a7f547e1c77ab2384ec57fbb8606f0183bc2610000368a413e6b49d8d802c9dc5e2751e69ec3317600a1c5779751949cd4c48d1cf6449d3890be9e4db5c51700e0034c00da0dc5913b0fad50461733825c4e016f37f15434c492a80ec0483d21cd60114c403ad4018cbc02251400f530a45e4e527d1569fd51f871de5ed50ab2384ef582bb8606f01838000da27cd694116217ee28b87104ea6006db205f9aa08c28001c9f8bf27a25c9d97069a179a4835b122c6c28ab6b407a63024076024a194207a439ac022988075a8031978044a2801ea6149591c277ac15dc303780c1de13080001b44f9ad4fa2ac030371ba0e44745d18b140618006b20e81e34c27e2fc030370860e43a45f18d1304e0006b60e81e34827a25c030392620dc59458399154348006a20e81e35428223072d8d1192242317612ee10085c00f40240e30f06d04c7b10f001c7c0680701e1b00206b20cac8e106f2820005031c0e000c3d0072826fc9e94a27e52cb707b276564b89046ee816bf8972ea04d3e97d9103953b97c4ea5ed3997ab1a5223d9032f2574360040d641a239dfa965b1589b90700181ba3a6b407a630244920301d8092865081e90e6b008a6201d13c414d616814a0b9a814f9787a1c2010b801e9878368263d88780035676d0980a28a007a980be3e0340380f564709dc303780c1de1308f76b80379410002818e0700065d84b8164f64853c9204fea8c0030e4e49d13b27cafe25c33c530964f003b4f0604fc814bb0a0d2ccc5be0476e845b820c2df89b1413832182ac821005c80293b2b20ec049450025e4aeb580453100e943284edd812b23845ed50bc060e000507520e01b44f9ad5600f01c9764f85d0b71700f62c1a10a407a25cd601235e45cd48473461e8d38bf34a1ee570151480084f8275563655487154e360d59db076026239df28a006a596c492033a980be3e0340380f362bedd5a18146be9dc3030002818e30eb801e8583421480f44b9ac0246bc8b9a908e68c3d1a717e6943dcae02b52cb64473be2900130f06c27c13aab1b2aa438aa71b0008835c1020e14841ab3b704c7b10f0000ec0494500292406753017c7c0680701e5e4ae9b15f6ead0c0a35f4ee181ab23840005031c0e01ac830052e2068b78212e605e490b59203a1c702c7180f6e503eb90194bb8462ea04c4f105910110bdaa1564709e1308780c1c000a06385e035b85210038868ff216718848f820e8821192a8367ca0b9f101000d8f10d62c4298910800a108bb0059144e6411358fc4d1871da2ea9b8b8a6a2de99cb9a6b70c7adbf1876f4615bb12771e7b1c69896f035ee11eab7461adb184b642b6e598ab9236ada0d66a4751a516268c581a2114684291ad9d56b24615803f358048d791735211cd187a34e2fcd287b98e68e6289697c2525b0b79642da5807595c0545200213e09d558d95521c5538d8b82040d59db8263d887800a2e4650980ae3e0340380f2f2574bdaa1564708d8afb784c21e0307776c11d9b0075ebf9d6afd75686051afa770c0c000a06381c035802708418d39af45a6b41faac118290012b131027c13aab1b2aa438dc1020e142206a0081b4833112514648d21003683c3720d11082c5500200749510805093080a710d35643c002130146acedf1f01a01c07c8908c1c4ddb500649f00b2771789e40a27b0829cc792751e7eed700a35f4ee181ab2,
0x10d521459b8104b6f432009038c3c8397600a5e4aec131ec01c0410f001c7d5317514722c7316f1431f499a7524560ccca732eb605043790e16d4492772ed61c9ba793c763d06b8715f70c9f17310120c9b37f1176ec759710ff1fc6fb7b15d6dc7487104d1ed023770556cc168a009eac8e13ab430ebd7f3b3600eed823ad5fa5ed50bb5602edd813bd60aec57fbbf60c9fd51f871de00036b510f60388589a212540868fe8507de1519020e882101f401000c028dc0061ea9a27465a4459290f64e4418e8564260288780000e020bb005e3ea993ca9c2ea9ba4999e9328424893cb2abc5bc0d76ec49dc79ec72aac9c69892f2576da0d6b642b6e598aba2ac6e48da0e22d0b98c92e2204b786c4ee5f13a97b4e65e9a2114684291ad9d56c2999ac9185600fe4484fb1a830d601270a7a0d58b135e45cd484734e744d29d034673e6694098e68e6289697a0ba5807595c0545207b756861d6afd770c0de0307784c21e42f6362bed591c22f6a840006d14013c8971f030000529ab162014ba8ca2e231e468e7902241c485f6fa0aee28b8b721d8bc95d98033e5a0592ee1a838aeb2e6320b790b6406358a0db90a2ce1207c8303e5c082520c03ade8782163f0848fb97016a0f9296304118d8b100800c869ab0122ac019684260288780000e0219205c6380a78f818354048d687b34a21cd188634e214d488498c0926201d9780444f00235e080bdaa1564709deb05762bfddab01362bede1308780c1ddc303146bebddae00001b4500a40f6328ba00591a39cb78f771217dc0825b8a2e2de87898033e5c05a6406358c08d8481f20e09920c038858d82122c4bc95d2ee1ac3899a2e6154b88a290e185c1823b7e1425d08371c0b2e503e21a6ac020030122ac878006481718e0290065a10980a00e0238f818354048d687b34a21cd78203522125e01134e2166201d34621a6302413c008bdaa1564709deb0576ac05dbb02362bede1308146be9e0307770c0fddae00001b4500a46362c47338715f22851dc33405d002cbe4bc5bc7bb1e3eae0412d263b36f4a6210392e38165ca07cc3c2100400602455b240b8c70148032d001c044131ec43c0051723284c0571f0305c4511730aa5dc359792ba1c4cd4870c2e0c11dbf0a12e8419aa0246b43d9a510e6bc101a91092f0089a710b3100e9a310d3181209e004ac8e13bb6085ed508a35f4edd811b15f6f09843c060eee181fbb5c0000368a0148c6c858d800a5d46596f21323c48c81120e2c1e37d05771c76db90ed30854cb40b2c88fb3141b709860c1829a5c4511730aa5dc359792ba1c4cd4870c2e0c11dbf0a12e84197b542ac8e13bf60cec57fbb76040003689f3560158d9091623f4831638421280031d64a438048ab1fa418b1c210940200180306cc3868315210c908fa46032914eed5b3fed4cb24bf34170857b1c082014823861cd63072c8a14722409c131ec5d03d90f00001c043192f2c6c921770cdc7cd327a02c9d4f158b1c8e0c11a732ee9e4db5bf0a16249c2772ec1c5749731012e81838104b61c9bc8326d5816db4e0976f43c37f1160e0034b80696eccc0371bad305f96f2965c47ab4a20490d12a414488fd11c5d18b1484e93e00e4f46c93b1b0504589793949f4559432840f4872490185140083b012d6011350062ac4dcf530a52f008cc403ae10085c004e278013bb608ac8e17871de9fd51bb7604ed580fbb5c0ee1818a35f4f01838000da280521ad0f600c018d0012070038088263d88780000a4100071e634c618eb1461c3403b4b40516e015b4832adf070d5023d61149bb15feac8e10000da27cd68394f691d8a90801c434d59071320256010b1f84247dc1d11b07c9490f0000038f31a630014820664f4058bb0054ee348b98554f25fcba8cbb1639243861b266724789170608dc583c4ea48838ae42e21fedf850b8e3b6c19998fe37e5d0309840edbd8ae,
0x1978c700e05c9883b99292db920f61489a71a3a08500e92205c848c120e1f0b900584e4b21292b2e22b0b78726462a5908cf2ee118ba81335457e44044b1851cd782070804052815b801466182f9824fe5781f1401e8350042f25744f81135a16da80416862c2a596c4920301e88a88e77d878368263d8a2801076027a980ba5046e9511c42006d0786e41a221058aaa4a63001049840538869ab0120708780042602b8f80d00e03de0307564708bdaa1f76b81d5a18770c0ddfb0677ac14379410da13c004bc6381c02082035c57c528159860be5781f140418350040e21c4d596761c0704f8118263d887800e3e0340380f35a16da8041f76b81591c2756861dfb060de5043684f770c0c004bc6380240e0f4148008d71a714214554871b82041c29444f8728bc07713e044d685b6a0104d596761c072098f621e0038f80d00e03c51afa770c0d591c20012f18e0090e21c424c2029c0100190d35643c0071f01a01c0780063800804049093080a7004006434d580908200c4810f001c7c0680701e0025e31c6a01057848f4a2e2c1e3570766b0afdc712b30c179af15028082b84169224861780ee6acb3b0e03827c08c131ec43c0071f01a01c07870082ac8e13bf60cee181800978c71a8009082014b98802e21fcb78be90682a3fa094e6879bf1876f4615bc0d7b7461adb184b68358ba813694589a31606886a6440b496c2de590b65600fdc2905148008d61a71420b5549e735e51ad902a6ec09a3d90335659d8701c8263d887800e3e0340380f2ee6f4bdaa1564709d9b0075ebf851afa7568600009e6381c4049780ee3493b016b1638d3a9b34e63c6430a22e0014b78ae2e6284bb8462ea04d3e8324f61053c814910112c604e708041c1823702095be82bb80146df879b7a192dc877140418350042f25753faa3f0e3bcbdaa1564709dc30376ec09dab01762bfc379410da13c004bc638d403804102c9dcbc275247624715851c09ccd94842172008486a0089fd51f871de1b42786f2820003837c7009e13d27c2de2b80b2773689d514a732869fd51f871de000382784f49f0b98a102c9dcda2754529cca197200a5c45616f0e45dc231750269f41927b0829e40a488089630a3b84021700288a00f41a80207104cddc4947b1225e4483431600f44554b2d911cefb0f06c27c08c131ec43c0003b01251400a49019d4c05f1f01a01c07a7f547e1c7797b542ac8e13b86061bca086d09e0025e31c6a000c481057080405082db8076ad902a564709d5a180002798e30e6ee24881977080001871788f6244a38a020ae105a58d065224860702ba9f0e500013cc71a830e6845e44807b2f05b4d51816840dc004bc61d1181e88a2ba1c51880007a5e43d8194866c1209af47e6b8a000727e748a2801492030a1942001d492313c0784e922061020e1472dc00a3634194bd29ed443dc8908c00801b1d1a0014820090389f00b4131ecc6c35b190d4c542a30f20e9ec3321301443c000070105d802f1f54c5e4ae9751469e4f1a772ec5cc402752445c43f96f1429ccba87104d22c7358f41b21c30c8516761c9bc8326d204485833331fc6fc7d2676050447b408e1c57b83046e0412b7f116df415b7b15cde43837705570c9f5bf0f36f4325bb1d76e43bdb71d36d4495b305a28027ab2384ee181a7f547e1c7797b542eed823b7604ed580bb3600ec57fbaf5fceb57ebab4300003684f00e4eca493d37c4fce92470ba91424558070504463552fd6449d03600c0e4ac3573c964cce1433acd1468b112b6d241ad851c2d3c92d8b1c80ec0483d06ed0c4527c02c9ec3357f32f11cef945003d4c0590a01c42460c272594a88e3234a123c48b8b07971c4a9070f909495d282368400da0b1548344420f0dd494c642029c434d5b1d1a0c542a481120df415db90ee84c0532149f23473b890bf714d10020060148231b0d721c30b830476fc3cb19,
0x1040ac8e17bb5c02940e00035e080173b86072f00880014a070424bc022000d48151a0c6c35b190d4c542a30f20fc7c5d97600a5cc401710fe5e4861750265bc5f4875db2157648341520573c7f4131ed034881681c01927343ce0955380550df8c3b7c54ade8c2b781aedd893dbe5536f153dba30d6e1525b63096d06b5b215ad392eb4c4b6d28b13484aed18b0344228d442dab007ee14f41ac0246bc8b8a103e6a423cba5ef2e10b4b616f2d10a4b216d2c03acae02a290c03420226ac1d31c03869c539a514c68c5297b542ac8e11b15f6ead0c3b7604ed580bb3600ec57fbaf5fceb57e8009780447f90c29d08c954210940200180508545c8cc131ec84c0510f00001c0471f176c7886b0e1225d802c8a2731e8269754dc5c53516f4ce5cd3586a0085e4ae803082e14f40a103edd893db215ae18f5dc23d4d48ea4be128e34c4dc91b4d648c4c512cac01f9ac0246a4239a514c6bc8bcae02a69c539a314a290c03420226ac1d31c0385ed5086f2821b427ab23846c57dbab430f0183bbb6080025e07006401ca192e28254c9f95227a5449d90088c0dc1e0320e2199c201035857dbb82ab801466182fb660b45000235e080a280114a057a984595e1b81d99113e044d583a638071591c2770c0ddfb0675686051afaf76b80004bc6840442b1762065e4504890c51e81300063ad09bb3850e21991b10c29d0695d4210940200180520843c00007572c64bcb1b249c7cd331752b62c71d891c49e850d873069dcda4860ab2106417200a5dc231710ee5bc391750269f4192790292202258c09c1a8021792ba00c20b7f1176ec75b8104b6f4323830476fc3cb8402170028b510b66b0afcc305e280011af0402940acaf0dc6ac1d31c03827c08943285d4c2283b3221b427f871de5ed5086f282ee181ab2385eed703ab430efd830a35f4edd813b5602ecd80000978d081e0700640593d8664ee2f13a8f34e63c93faa3f0e3bc000704f09f0bb84602c9ec332771789d479a731e45d8029710ee5bc391730e25d409a7d0649e40a488089630273510b6e10081ac2bf70028cc305e280011af0402940acaf0dc1a8021792ba1c41347b08cddc20943284d0c5803d11552cb64473be924061450020ec04b0f0e7d4c05d17233c7cd2a132d54903009f0226ac1d31c0389fd51f871de5ed50ab2384ee181bbf60c28d7d7bb5c0ead0c06f2821b42780097800c208072768d09e96f6b407a630b9b960b1c78b527e3d4a09c09260681d80928a004a194268a1625883968e33a59863784c21591c275ebf9d6afd001d481e3422f01ac509ad4f85c43b81e6b68d2630b927401ee582c2826fc9e94a27e52dc78f7076024a28012f2575c0825b7a191a28589620e5e1308564709d6afd76ac0400752684508380a135a9f0b787200e4ed1a13d2ded680f4c617372c1638f33b65cf332731f4bcee20c0364fc8120f4dad601151c56b310773141a17241eb1b248c64bcb8d1d162c71d891c4504e0a7a1432440bc860ab2106434316152cb624901911cef9450020ec04a0b17a42ce4b0f0e745c8ca111124347f009095080f9943285d4c05f1f34a84cb55240c05e4ae86a008e0412dbd0c8e0c11dbf0f2d142c4b1072d1c674b30c6d2c8b4b7126f09842b2384f0183bb3600ebd7f3ad5faedd813b56021b42786f2820018e8030781c0509ad4f09f0b98710246b4521af22e6a4239a314a694531a714e6ac1d31c0386c57d800978d0a5786e2065e450177080001873428f61181f8a40046b0d3ab154028416aa93ce6bca35b205427c089ab074d0c5854b2d89240603d11511cefb0f0e745c8c9450020ec04f53017c7cd2a132d54903031c03828d7d3ab430ac8e13b86060025e0036ee104819791405dc2047a04c1c020b431600f44537712552cb64473bec3c1b0020920240e2490185140083b01304c7b75301643c0071f01a01c0789f022ee181800,
0x1700e3cb78872c21a80200013e5dcd5b7b10c5683500400027cbb9ab6f22155307102a000b81744f09d9391722dc9d38f8841ea5e40e8004f9d489f97103a8b05281cf76b80001ab55e2098f7871de0013b9751028abc38ef0009d4ba88036be1c778004e65d43faf978cc24005ce13e1ec5cbc261000050dca98c1e81f3c2610002e509f07c091e13080013184f8241dcf0183800143722620790caf0183800b9027c3289577ec18000a1b8e1e017bbf60c00050cc305e689deb05000286e287727eef5828001433043b13e776c10000a1b861d413bb8606002e009f04e1e5dbb02000286df8731d8edd810001432ec3805076ec080009f9776fc2806476ac04000a1b7a190cfbb560200050cb90dc1e1dab0100027e5cdbd0d83a9d8aff0002865a8660ecec57f80013f2d6dc8630c6ebd7f0001432cc3103975abf4000a19620e5093ad5fa0004fcb1b6a17c0fbab43000050caf03ebc835004000e4e4b05c33a1a80200071f6582d8b50d40100038f9241589d86a008001c6d940a23a035004001241c684e3361a80200071523ec984d41c1a802000711236c88495dc1a80200070d22ec784709c1a80200070b630220440d4010003859101087186a008001c1487b161047106a008001c0485b121007006a008001be481b0a0fd7186a008001bd47fb060f50386a008001bc47db020f1582b2384001c95cf0640b1591c2000e3ae582c07aac8e10007197241883c564708005c67160b82fab2384002e238905a2bd591c2001709c382b020ac8e100070970408023564708005be70608c12ab2384002de38104a0ad591c20016e1be82a0e0ac8e1000b68de414831978044001ad6a009814cbc0220018e1ab0400593faa30009c93e2744f09e93b01600a5ed5097903a000b71722e05d8ba0050042940e0a35f40004f0a00040103684f0de504388150001a80215d0e20540017903a055c2010b800c9591c20001c40a9032ee0ba3d0266ee074bc8826a00c4d60123560a58e81591218a5e0110001c5c281501c42ce490939041cdd2113700082490d356cb488b0f20e9e8dd80937a5d80297519926508c9127ae50f6b8c07b7410bdc80ca278010a105b1ed035b20545bc361711025cc6490f001c7c0680701e5e4413500626b0091ab052c740ac890c4e10085c00645ed50ab2384f217b3c060e28d7d0a5038ead0c4bc02200038b7703a01ca0a4a27e9249ea4827691e32add06c0181cadead059596265354048d68312865092480c28a0041d8096c2951a888207a1efa9a1b2f0014ba8cc9328464893d7287b5c603dba085e661a4b901944f0021420b6d902a6ec054bb8562de1b0b88812e632644862708042e0032978044bdaa1564709e42f6780c1c51afa14a071d5a180001c58e8150246ac0c71e07e6b418b511045e081c7a04c5dc2b4890c4e10085c00652f008ab238400038b1d6ec05417cc22be2800109f0242940e0a35f46bc103bf60c000d61aa024048d2887346218d388598c0926201d352054d7820362bede1308780c1c001ac35427c0904200800d871d70122adada5264c5999205c92683cd501271c0b0d2887346218d3885b940fa630249880740196813c0085083aa2e466098f64260288780000e021a1066ea686c1e87b35a0c5a88822f040e3d0262ee15a44862708042e0032352054d7820362bed591c2784c21e030714a07051afa9780440007163addb8f03f1a0c6c41b190b4c542cb0f19a6a8091a722a694af1a32272ec764b933f2dc49cb51d52cc31cb10732bc0f9a902a6bc101b15f6edd813b5602ecd803b15feebd7f3ad5faead0c00063a6b38f0a10746a38f81835457cd6833684280bc1032ee0ba3d0266ee0aa6182fb660b65781f1400084f82714a070d7820564709dfb0675686051afa770c0c00071b800c80180508400c1b51723304c7b21301443c00007010c382000937bc7c5d8000e31ecbb82e,
0x171c0b2e503e00027ec49ab9720b81210713001001c1508c00c15b112b6c542a3190d51f41e48107f21420379052df41538104b6d42fdb90c76f4364b00b12d0144b806801c043262b96202f58406b60068a7c02a9e40a58c088434d5809156c902b97600a5cc0b9710345d409c88084e10085c004e5bc10c920ace38165ca07d2402738c0637203290f000c700200068ad25a6f1e13e6b414856926069c702c2e022ae503e13c0085086e9700d0d6012356060bb8bb69823a2807e0004ec1cf1f04c0652083748e86b8f02648a122ac0384860812480c47e6b1a8011ea62e8a29018901f4001420784ec1b8200f84181242531a01001803056c908fd601bcd60114c40f372418b8d09d2440b97209e9e00d90d3560241331523cc64b9321508c453ca7d24c5c40d2460325bc43d960b72482b24123ae381655125f554985ca0f55756bd4d594d241434d06931c0f3550dad142c1ac07443c000070111304dc500fd160aba490188fcd624304091424558070d4008cb10732d4334b90dd3043b38104b6f4320a000427c0e35b08717c4ff5317451480c480fac70020000784ec1bf1e04c2f5051692162690796b4222261412da5863987836a48182098f621e000869ab6380100071e628021928030560388494d2163ea0c8db83a2340010e630c508610600a0900da0f3b08353920b4e2844ecd215794ad6152958349cfa80400600c2a907131054233263ccc8d4db1f52e9e80b59309b63c23a7710323865c8a1465d0029730485dc0ab8705770c3ab8b05d71c3c00701084c052731a89d46a90d3560241310f0000001e037143c7acb96e48e5c13e310640c613c01b01c42ce49092a084444c2a3f0c3c1b5240c104c7b10f000c7002000e3c43193906006154fc42b38e0080190601c0155990b388424e180904c0000310e62043193c1508c7148614e828ad21084a6380100010e6200241311fac0379928ab6b0088040039881e402904b920c58d92471a13ac58410061c53d08b92205e4305570608edf87300e020878003580e98e0040000f01b8a1e3c91d3e3184f05cc121264f8516cb05b562629c702c35a07ae503e98c090007526b427c0e044b1a045c2010b800738f818354048d6826001d49a80110042843309f0492d0144c703c6b0091ab031c781bb4825f5408ec4c136d6c21c5f13e000a113b06e9192083703682c5ea0d66083d98a116640242510601d080a71096664359a10b29284c0510f000c70020002844ec1ba46483c781b86f4f8516ca051562369c6031b901944f0c055e20b8f818354048d680f6b2379a6130ac277aaa1718a01fba98ba28a4062407d6b610e2f89f6380100013b06e90c100021421b84f8249700d26381e000d69a69ad01e06521971482476aa930aa24bd1f9ac8a01fa2609b27401c9e89127e7492385d48a122ac03806c018a088c07a0de23890072560a1846492030a2801076025ab83b6aa1b5a783069a0d1a48286860cda8026ea602e6182f9821da5d8709721ba5a86695e07cd6012e3e034500043560800380f000c7002173484066ab9964828891f9ad8a419d2480c48a1212385dab00e01b00607a0de238906860ce5781f0760241c958286119ab83b9860bda482896a199a78309761c05000428a007a980be3e0340380f6a0098d60123560800031c27a244039412a64fca913d2a24ec80145003d4c05f1f01a01c0794308c0018e4471204b89db2d0785091f9b1358048d582028a007a980be3e0340380f000c70a184608c1c40a8004f09f0bb8150e41c40a800ea4d08a10a135a9f0b78720e21c40a80063a00c1e0a135a9e13e1730e2284388150009e13e27a2e622c8306a0081c40a800638280021590e20540017613e5c0d6839276228d40a5038002e071e356070b74bc022003a95c16a16340896814a070001ac424280018883781b42787102a000b916eea49f13c84f1ee1c40a800,
0x107530c17a450915601c350023d4c22a414fe90cb9b1c0080001e03a143c781bd5627a0351a90c29d0615bc21094c700200021cc500480d2e69080cd5732c9051123f35b1483393c0c2914245580700d8030392b0d5c1db4f060d24141ac0246ac0c2474344ec1014500292406350023d4c2283b11ed3404cb50cd2ec384c305e000a103c143c7c0506e14000a5c03413e0dcd6012630af4d581800c0378f0090005081e34d0120d0d603a9721b85000213e0258e0040000f0a134de3c0240393f13a5047845309691030b4f04691c8f31404841c4cb1a20907446b1906e01001803065544ca83800c0dc1b10d35602455b580dec902ba7c02a5d8029710345bc1097302e5d409a790292482b5940a3240274880856302213d12ee381638c062e100835a0397281f5c80cb7001393b04001c0410f0000ec04945003d4c05b49014c70020002840f1a6f1e13e024091ab1066b4184bb0a16f811b8208362892a7c02a9e40a58c0892183597600a5cc0bc9009ce3018dc80ca5c40d175027220213840217001396f0432482b38e0597281f00013ec6da78230246ac2d1ad0692e4365bc04ae00204840d56202f27c02a5d80297302f2402738c063720329710345d409c880845bc10c920ace38165ca07c9e40a58c088e10085c004e001a689f6320dd1e42e58e4182ab262b8ca929c960b8e48195ce0f6434d5809156c902b97600a5cc0b9710345d409c88084e10085c004e5bc10c920ace38165ca07d2402738c0637203290f000c7002000e3c27c0183200e4fc629410d31706ec5416451400b50022000a113aea44f1ac83706c01c9fa4127a318a0869898b3a2f0438a82c81b0066b40701c80a13c0085082e2760801d80928a005a8011ea602c00142078d378f3490140a0d603a96a1998e004001c79a48a105c9f523061aa0b3d228f089a5558a85428001e4083f27e275be82a8a612edc86369e0da5a02835802ac2035b101793e0152ec014b881a2de084b98172ea04d3c81492415a4804e91010ac604471c0b1c6031708042e503eb90196e002713c0089d82028a007a980b27a0dc00142078d378f3490722800502a6f80fedc8639001525a0596280908389983a2358c85a00800e5c82e006220d501200e0210980a21a6ac048ab64815cbb0052e605cb881a2ea04e44042708042e00272de0864905671c0b2e503e920139c6031b901944f00221e0018e004001c7850589b0a6b0050f821003a0b9f02163e88389962692e0e88d63216a3f83d00800e5c82e6f621801888354048d683621a6ac048abb04a4ac405e64815d3e0152ec014b881a2de084b98172ea04d3c81492415a4804e91010ac604471c0b1c6031708042e503eb90196e002713c0085082669c12da31948a419e250c200e020878004260298e004000d378f3490724f41b80300a4100182b6361ad8a8546321aa438419020fe4284070608dbe82a702096df850b7218ede86c9740c25a0289700d003808b1017ac2035b144953e0154f2052c60440122ad920572ec014b98172e2068ba813910109c2010b8009cb7821924159c702cb940fa4804e7180c6e406521e0018e004000d378f34969e27cd683619c6b01d4b30c4c7002000e3cd1c50826053c7c1334c11cd203a3443240e0030370400ec04f5317451480c500fd1304dc480fa000a103c2760802c1ac0752c41c8a0052c7002000692d35a2f1e0520a9be03fb7218e400549681658a02463216a5c82e20e2620a84662256e3e83c00800dbc885006220d501235a0a4869ab0122aec00d1b080d6c405e64815d9315c4f8054bb0052e2068b78212e605cba8134f20524905692013a44042b18111c702c7180c5c2010b940fae4065b8009c4f00200e020878004260298e004000d15a4b4de3c280148409081a9c082563096ade86c2ec014b9817920139c6031b90194b881a2ea04e44042708042e00272de08649056,
0x1098d400183c0011500080000050ba98022840000003c0005598e00428400000454002000a280100050800011ea600800350006007a980200051400812356060d6852e3c02c0075300401c9f89e2761a22a84c6a0047a98ba27a008a080307800000142288000091ab0306b407f1e052d6d0134c5a4d20fcb44327178e6c5148b134aac492a80001e941006047a98ba6a2130a2a408a814e250c20000f49e8020c72d02cdb80546a80937c07e6b40b58406ad204b93c00d2002a3141b70607c90601c42c7e1091f707c94b1b046d3806804006434d580915600c1910f00001c043240ae9f00af1f1085d802a751aa9cc6a1710345bc10a771a65cc0b9750269e40a5960b72482b5940a3240274880856302238e058e3018b84020d680e5ca07d72032dc004e278010a1015d4c2283b11ed3404b1c008000a103c000a0123019aacb501c00648a3c1219b04826bd1f9ae8a69181b83628001c9d82028a0052480cea61149f8bf6b01bd3e0152ec014ba813910108b881a2e605e4804e2de0864905671c0b2e503e4f2052c6044708042e0027b28145c6031b901941d88f69a0258d82369c0344f002142028001420784f00302a6f80fedc863b080d65a0284f8054bb0052ea04e440422e2068b9817920139c6031b90194b7821924159c702cb940f93c814b18111c2010b8009c0009f9026b5a481600c0dc2183909717c634520ce4f006b5a038278010a1015d4c2283b11ed34048002840f1a700d208c64b931b2e955d69d553f89180c83800c91478243360904d7a3f35c0dc1b14000e4ec101450029240675308a4fc5fb580de9f00a83b11ed340480400602455b240ae5d80290f00000c19007011c7c422751aa5bc1097302f240272731a96582da771a765028b8c06372032a790296302217502722021384021700139710352482b38e0597281f09e0042840531c008000a103c69c4f00680727e2749e8678a665aab00d06c0181c958282231ab83b6aa1b5a78306920b8d603ae3e02a6182f9821da5d870276080a28016a0047a984507623da6809638010001420782840501e6b68066307aac6a26e582c64ea79c785bb2e06d8898b64879590a9a4f405ac88494ea2013987f918328ba0052ee0553c84f2de1c8b881d4fa1bd3b8d32e605eca051920138029047180c58c972b901e6aa93098a08a280c36365d1ac83627c01d2306127a0349d8207120b6e28776860ce5781f282231aa86d9821d922848ab00e01b006072561ab83b9860bda482e69e0c0d603ae3e02a5d87028a005a8011ea61141d88f69a0258e0040005081e0a1aac034f2a7a02c9e427a771a65cc0bd940a32402738c0637203ccc5044d646f56123ec941580200602406a7d24c9d46aa731a85bc43d960b6e381600546f7283d31b2e8c548f32350ac4d3dcc703c9180cd5f5b154497d4f598d6c4ba3f35b1686244c13912861249018e0412dbd0c801c0410f000d1c1334905cd5c1d9ac]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

theorem eq_2_0_1 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_0_0 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_5_0_0 : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_4_0_1 : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (11 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_1]; exact lower_3)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_1_0_0]; exact lower_2)

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_5_0_0]; exact lower_3)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_4_0_1]; exact lower_5)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (44 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (28 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (28 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [eq_0_0_0]; intro t ht; have := lower_1 t ht; omega)
    (by rw [eq_0_0_1]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_101769__k9.Helpers

theorem PEqualNP.Outside.V_meta_101769__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919314577416326805424749674496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919314577416326805424749674496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101769__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_101769__k9.Helpers.lower_0⟩
