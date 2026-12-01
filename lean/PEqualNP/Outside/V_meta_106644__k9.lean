import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_106644__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 4 → Bool) : Bool := (61056 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3939016704 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 6 → Bool) : Bool := (18369884778947149824 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (63680 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (64192 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 5 → Bool) : Bool := (4291358720 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 6 → Bool) : Bool := (18446727447874371584 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 7 → Bool) : Bool := (340277154262133867514717777006231027712 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

theorem upperHalf : HasCircuitSize 7 f_7 9 :=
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

def F_0 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_0) (List.range (2 ^ 4))

def c_Kw_0 : List Nat := [
0x1000b3c002c3000000002c80000000000000000000000000000000000000002200000000000000000000000000000019200000000000000000000000000001a4002c20000000000058e9740000006800160800000b193226158a000438000000000000038e0000000000000014800000001781c65d0b9d730000f40000000000000000000000000000d600000000000000000000000000004f80056c000000000007100000000041400000000000000000000000000010cadc0000000000000000386000000f857000000000000000000003840005b1ae20eb10f80000000000000000000073a3b6364d4bf9342660000000000000000000000000000000000000000000000000000114d69130002c280d692d10000000000067400000000000000cf0d45802ad65a015947a0000002ae000362bf3ce7980000022ccbcdc80044000000000000800173231cc1a00031f6400002b36036e000002d6000000000a7000000000005ae0000000014c8bc0000037869da9b520004540011a000000002b26a20003a80036c0000000036200000099000d8800000000acd0f8002c60018580039472ce61cd000a598b295528a4d49000000be000000000000000005ee0000000000000070a312bad74000000000000000000000000000000568001fd0007f0003341580005499a0000010f00012e000000000000001385d000000000000fe00000207458d10001110000019100000000089b55000000000000005640000068289d6c0001fed8c0000040c000000aa6b6b40000000000008b9ad3fcb9171ae20009d139a724e2000000000000000000000000000000146d7000000000000000000000000016b57a8a00018128c68d5e0002d80000000000017cc22810000011ab2c3ca0000000065c001530003ac3c57eafc0000000022a0000013c8002540000027a000000958001382f8761700005f80030d0c4000d50000000000000000000000307000000000000000000000000000183000000000000000000000000005a0001d3570000000000000000000000670000000000000000000050a0000000b5d82580000000064400180000890062e9070000c818f0000000012d0380007d0000b8000000000003c80014e00c834239525debb97680000000009000090000000000000000000050e07800049000000000000000000017d0ae0006280000016c000000000014481900017800000000000000000005ec0b0001f2bac000000b4000000002f40cc0002f5d4000000000b200178a8d2b00888818e24247c8f11d00083c001296340000000000000000000000000002cd000000000000000000000000000000000000000522e10f01f0000000000000000000000000000000000000003b65240020c000154002d30004dc800f511a15000000000001169760f2d2000000000854000c10e6098618f41e60000000019a5b8000e90d4d3c0000000052d45b4e67cd34aa000000000a512855850955aaa000000001b5506000000821a4000000003165d4000000ccad0000000003a0ba00000000050800422851878c01e02fc938ef0006b0002a1540a7d4f0000000000000000085800000000000002fb000000000003400d5ac3590000000000066c000000003eab240019d000220001f6000b5028874662000003683c2000000000007d0000415b6b696c8000000000002a08c8e400000000d1436800100000003676ac510001ec0000000000068437c4a0000007e16e000112d94000003ee8c8001fa04a000002a353aa714da9a626a9ced1d93b0000002f4000000000005e60000000057224d803030000019e0000000010d98a4300f8001de276100b40003aa8700035000075cc39391ec000001a536859c0000030abfc6f0005bc3b56e9e9000000000f71bac740030917ad298e00061000091b11620278bc8c238a07c0801102a04c0200a03003c02808,
0x1000001941030000000000000000000000000c9c000000000000000000000000000000000000000000000014f0000000000000000000000000c84002b1000000000005600000000055e0015700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022262a8840000000000000000000000000000000000000000000000000000001a49190000000000000000000000000a5c0000000000000000000000000000e40000000000000000000000000dd0000000011a0000008cc000000004b98620e5ca35ccc000000418a898d2403ac5c800404318cd98931077c0000000000000000000000ea17124a9b0a80390000000000000000000000056724e42704de9b936800120000000000007c400000000000002654c6980002624be0012f000000000000000000000016f134a454828f51c238a610219c33cd41a1416828d12a95507bcf71ea00000000000000000aa9953284fcc98ca192280641b327c6c83d99f1a200000000000000bc1d13a0738c19242443105e03f4cc46d3384a4d0084fc9a90c8050429564843a80d24d49892c000004829ad3526900000122009002008000000c6038018070008e01ea4a000970000000000012d800000000000004b40000000000096400000000000000004b0000000000000012b80000000000000000958000000000000025500000000000478950000000008f529800000000000004a400000000000001288000000011f2500000000000000093c000000008fd27000000001201c048c91d24a48264000003180000000015c1c8000000000000000000059cc14000000000000000000000182000000000000e21b82940000000000000326000000000000004e800000214000000000de2889b0000002a00000000012c3b000258000000bb0404f4000000e00000006b0000000004c122000000000004303090e00000000286000000ce0af2cc000000002f8000000ba03677400000000a200000020811592800000000988000002e00e93c000000001300000008e02430c0000000002e90c000b506484c000002b6000000004ec9f13c16a632b3000000000000000000000000000000000000000000000000005c0000000d904622c000000000000000000000000339000af80000045c0013f0000a61486d0000002c80012f00019c2100068e000000e312a6e0001731180000009800027512836058001a60006be210188cc0000000034b00000115858196001460002120000014d2a650c00126000000000001660ecc60005080000000000020c409410003b8000000000005b877280ad4b9212168914001625fc0013b84d5e4d9800000420c38d5b17000000000005f400000000000cc800000000be40000000000000000000001180d808682400000000000000000000000000066e7cc000002ca000000003f63f0f90000002b4002d5666354638006d20000007d3c4000000001a6000000ae000cf4000371fc0000000000036c140e0686000003460000018103c224000000003daab5aa217548698000000000000000040a1f885b3f680000cb8006c85147e9a4000000001960007fcb48303320000000001a1b8af118000000000e5446c498a0002ee000c1000000bd800000000000000000000017a800000000000000000000030a432000001472106ec0000000000000000000000000006765913e90d37eae80000065413c7d9dc00078c9c35e000820281d3360cd40016d000000000000ca9ec000005769fd400605440010d36100079058b2b46c8dd45301000001528b065a000001d211ec794c1483240000029950400000000000249148000009d4d78000006f880800000000e7a1d660000de9e00000000000009c704388000000004d914000000878004740000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca4000003d6000000000000000000000081000000000000000000000000000000000000000000000000002c057c6800000000000000000000000005be00000000000000000000000000000000000000000]

noncomputable def c_K_0 : List Nat := unpack 11 c_Kw_0

def c_Pw_0 : List Nat := [
0x18fa5ce471da6227399127c82848a1383d0de3a4000706f2e28bb9070127340820f3a0834e7a0b39a84c06800e3c840869c93048380800909a83491a0b24304c4ea1301a0038f21061c42c92009216764849d820e75e1898100401c0293765a4a1909369329ee4692e0d80383584c21a5de3d924012726941802ec048ba9cc7125fe609352e672cb89ca2de5b9c28f197a1bcbc9704f24d13b97e4ea4cd39932b3a951ca97d99a4c5c312c97c4adbf17c96c5edbd17a9644c1bc1799604bc3892d1480a80380621e00a9a24f426034378e92f64695924ef76da5d69bf75e901d9a42776919e424d770915de2470006bdbbf1e4227480706d25c1ac2648c1e91ec7786f1d2001bb8707105d4e600e0da2703584c91030a3d8be0de3a4003770e0e10b99cb01c1b44e06b09922079c7b24c1bc748006ee1c1c21713940383689c0d6132440f28f63b8378e9000ddc383842de5b80f27d2dc9ec4ca7f477e1d280000e09c93a2764f05e4b80092162748497820e3060907021a5dc020070127240189a61c2fc0380621e00a8b89b0006bf8f2118f65dc9200e0d65c83689c9165d6440c063e7498e27a844752109d6218024839242125c0859d30e24b5c28f197a1bdc312c97c4ac5202a4164aa8ca7941a4a68da7841e3c28f9d50de3a5dda4656493bddb69770914001af21c844bb809392024869d420e4908497021674e119d201001c0189aa2e26d0801041e94d06a5241694402976a6893d9692863c5d58b1276245d18817361c2fcbb0122f28f90980d21e00803806e3e7113c9c94ee7293a9cb4e6730ba8ef2e62f8b89262de3ba4ca779145ca411258fc3b63e171afc9da3d04c0d403836a752f6468378e9000ddc383796f6dfdc3b94b3a9500490b1d841c921092e106ce880800e00c4d10d3a145c5e80700c43c01000e3cc3d8b80441483107a530124245e10724905d3a00800e00c4d10d39e42c91d171d601c0310f0040038f30f6260110520d4a473a0a12201001c83009006268869cd216484848bba2e5bc0380621e0080071e61ec440220b4a204108a7341e9c906a714169c000212a6893c0f27d2dc9ec4ca733989d4e5a773949e4e4a7f477e1d280000e15fcbca3e2dc9f00f1780249ec31977027e1d2827f4765ec8d0000e05b8b81722e89c93a2764f1c7ce21c4562721579c755a9bd55a6e5529b553a6c35c9ad5aa3ef76da7c3a50000ac92726af0e9400027f4769a7c3a500005ec8d268f0e9400006f1d2050d492034e47cd28ea3462e25701614805c508ba13e12ee11c6b82715561c455693d54a4e54e8ed57a6735608158a6635a1278f019566994d791aea43a4d8a3d7568fc51a3c776919dc24556a8f8007874a0050d391e34a3a8d18b895c0585201713e128508b9352992e2a63b7470cd791a35a124d5820e3c067a90e954e8ed54a4e3628f5d5a3f1468f1de24776690bddb69001e1d55a4f0286948e9a31712b80b0a402e27c250a116e6a5311a74c3715305b63846bc8d1ad0926ac1071e033d4874aa74766c51ebab47e28d1e3bc48eebd207bb6d2003c3aa949c05a5791c14805cd101413e1b85091b35297cd3a5e34a976e3a5cb68704d791a35a124d5820e3c067a90e97568fc51a3c3628f5df24875a6ffddb69001e1d53a3b4b78a11d8007909352d628476001e324c4b38a11d80078892d2c628476001e1a4a4af8a11d8007809252b628476001df2484ab8a11d80077891d2a628476001dda464a78a11d80077091529628476001dba444a38a11d80076a90d28628476001d9a4249f8a11d80076290527628476001d7a4049b8a11d80075a6fcdfe28476001d5a3f499eedb480056a8f925fbb6d2000d8a3d495eedb48001468f124fbb6d20031423b49188923b0e38189523006078d0836e2748bc780c83a0c4dd92262937fd487486e486ea9217864822892061b47f8751f61f47b8851e62b476003ddb69,
0x100e018bb0122f24af8f9c44e679cb78544ee7993a9e52e6230b88534f219c3888b2ea096c905291c146c8066918106c60359100ad3fa3bf0e940bd91a000d2dadb4d69ee15c4b8b6fce39c03820d673c0820d3c882d52a1114483c785233c74855252f28d47ca3800424c5993318634014e7043b96291c708a98c0b2cb0896b41081c00406e31a2f0348b21409f17f282731a39cb92428d93146a5c2890801041e5163f18aa507898910041a30d058bb84a0fe0b0bc4260341d801ea6065aa00b9801d5ab00a984285900ff918105c4033b881295924e786929de24777c9200071e35a1ac1e1422ee9f5a235113e0140410939a512a70fe0700112300f06e3f5228c94863212089f47e31e2a84007600524808001d481e351626d18a09cc10b6dc9db7a2812c80ad820e8ac9273af480000d686b4fa27e3fb473960101c9e106e3f62b1e08aa1000003a078d45a91413940101b8c6072a8e2c85089c50c0003a078d55a513f38000c9e888276092258fc8920bc1c00406e5f81d80128a00000752078509a23556aed18a013e2fe00c9d88727a1ce2d0fb8b031800144284d55ab94027c0dcbf179286a88a2800ea60678f83c00e7000030e88e5f4038053be02426c1424504c6080000cc398800220e5f00490d3ac4241f90b31241c1ec2054309027c2609c0008731d642c8c0197b0065055013f53e4f54f13b53a000a21428c85e8019415384fd4d93d5344ed4c80028850a2397901c1aca1071311208a086f1d2002c3a766fc1b0b997501c1aca007130f1f83286f1d20013a5836f41b0b897401c1ac9f8713bd1f05006f1d2001395816f01b0b79730561a8074890e41c46286f1d20013d31c70a1b0bb97200e00d4c00552e0000341a0114798b9710064ec3893d52c50c9f14113e4fc9e945001d4c0c800e3c42508a464825c007a4752a9154a2435269054923f5220012432dad05b80490d3ba42cc31092710947d4210c80008731d642418049271f2c78bacbf279228b95c210ceed232b249c000bb86b35627dc3925188c5893cb73b920892dba13cecd212b249c000bb86b35627dbf92e1f0c48ba4b32771f876db610aebd202b249c000bb86b35627dbd92d05cc40b9cb130b1f0b8db41eeeb4dfab249c000bb86b35627dbc92c2e09e54827751e9d54727351be1d280000e05e4959c4e3c734ba9cc2e672cb89ca2de5b93c9344ee5f93a9334e64cacea5472a5f5c497f70c4b1c28f16fc5f1bd17a6f05e43892d99a4c66093597c4ae5e86f96c5ee591309604bdbb28c1480a9e424d77891ddda46770915d9a4275e901d69bff76da55924e0012bcd789c01c1ad4586d25d2154548c26cc6544b203b6020c120e02083491a0b2430949d41c3084280490913841ce810d392844e921301a43c0137c5112d143b8050d2e142b8b50930c9c9760245d4e63892ff3049a9733965c4e516f2dce1478cbd0de5e4b82792689dcbf2752669cc9959d4a8e54beccd262e18964be256df8be4b62f6de8bd4b2260de0bccb025e1c4968a40541bc7497b234ac9277bb6d2eb4dfbaf480ecd213bb48cf2126bb848aef123bbe490ed521bb1482000d7b77e3c7340706b5061b4974815052309b315502c80ed80839b0941fc181ec1bc748006ee1c1beb7f708e20bbf1e4204244e25300a1c18b12761c2fe411258f41303500e0da272440c063873a92183a2e2f50701041a30c03806426036099788404e1058bb0de3a4003770e0dfdc2177e3c8408480839a94c0287062c49d870bf9044963d04c0d40383689c9103018e1cea4860e8b8bd41c041069cf4160f8049cd8403d6098c100e0190980d0de3a4003770e0de5bdb7f708e28bbf1e42041ce825200a1c18917461c2fe3f0ed8f41303500e0da272440c063873a92280a2e3ac038060de3a4003770e0dedc2177e3d04a10808414834e78070069fc02a7e00001a10808a4ac70e700e0d65c436a7d,
0x12442ad909226380998a95848c03d218a84826652285caa242aae0d4ab00d81b0046227a41c82f47e342260938900909d00327a7a9910aab24149c5068b8c4266180a27e701ab9834920238f86368a0ca5882368e0565981c6920625a84469615a5b81a2827281e80c88e5e4a28006a606e5f81f076007a9849564939df248776919d9a42762905d7a4075a6fc001ad0d69eda10a16a2c98a13553be3d4831278421900423e0065ec87802001c7993323620c518eb21244024848f620e488858928322460a9df85641c0200721a76c0380621e0080071e64cc418a0020108f80203718c0e47e4590e712844000074d181e35527a7a807a4715290c542413329142e54d3315706a55806c8fc680360084e80183905e4f4fc83b00251400249010003a93446a25081e1406aa4f988c493d21a2e310971614a6180ab2634dab9836a8725a981b68e055a58566a0015a283268655cd601435216cd58c434e168d28593461625e06a97e07e5b81a9660725882395e0c45001735e0a84f84bea67e15924e77c920d8a3d770915dda46766909d7a4075a6fdd5a3f1468f3ddb69000c5c35dc04fa290ee033b8829dc486698202ec8956564939de2470001ad3e8a135ad50e489ae3e554049976247dd881f66427d5919f463a7cd8717d2845e6251968b67ca241958b27c62a8d288c0301e1c928a00000752684d11a8b4a68cd49abb553060410798341aaf105abba4aaea95ab9a524dc021e9422770038064260340030f638c8990311627c780409a02083c5ea0d4a54584d20b4a20080380700c84c0680061ec4589f1e010840021e900e0149b8031354a0c051713600187b2000c021089dc01e91caa24532890cc9a4127c8fcc91422fe4fce01413940ec00a49010003a93446a2d29a33526aed541e1c90245e4959710d25bca99750ee1c48417729321c184850af24c114832a45ec8d00062edf9c73807045c836977392844bb800e3c020869db186830081080128445110d5714bca342b20e43c0121301a83c7851f28e42c7641b3220038f00800a4190531664c71c0a1a332069cc79a531c6a4a8cc21433003acbc1206acf809e02e6b4479af38e6c51ebbe490ef123bb848beedb48a3478000502af14870c17c480480e00203d0184e8018372fd11cbc94119e4f4a713f20450cf503b00251400000ea4d09a23556ae5e13e16f3827bd8718d55c540d501435a085a1906560704d789c34e47cd498c34a3a8d18b895c058d8a3d7568fc0027c2f0aa9565b2550a98529c2041c780c9aa029d48a79ad20a6bc4e4ae02c6c51ebab47e0013e17814a688d21a834cac0e0820e3c064d5014ea453cd789c34e47cd6905352630d28ea3462e25701614805d539c113e1b9549c2b6aadee3868b6ead958ab56f2ad1c58516f63b5a51d655670e3fab391e152c0ab2142762c22b14e8079399e93628f5d5a3f1468f1df2485649393fa3bf0e9400027c4ec9e0bc070b74ab0b7a7a0d67640706b3161b43b37d208de47bdb92076d48dc7c1412006886f1d2ac9273b1482eb4df8000e05bec28a13b00793a9ee4e67b53fa3bf0e9400027c4ec9e13d0702e275c6823e01e0f4f624756091557a4355c90556c4f3d64e801a7403c5046793d29c4fc811433d49ccf4945000924047530c40ed561792569fd1df874a0001a527c4ec9e13d0700d65bceb0122eaaacb8aaa2deaa4bd91a0005c8bb1789067500f2755509cd53a7f477e1d280004f89d93c27a2e674c0b89f3b829437cb60ad2f0a68a3478ecd213b848a00050351b76d2cd69d20124355310b3b2424ec1073ae000874303a02953e01eb0e5313d88d0d8039398ce4ea3353b9014f252d3fa3bf0e940378e9000d2dbf06a2ee1c0e21e820c49e0d08e01001c029ce6363318c94a64e28d8b94990e32e428ca92622a41942b14156c40a6b2c226c30a50065ed3e01e644521900ff6381c93d88d42603487802,
0x14828149e888ab61f2ab8da8a609ea8a0489a1f6a79448963f0a09ca0700101d80128a00124808001d49a334869cd441b3520786211f00309e02426c2527504c4e800e3cc9987310628c84859810245c43496f2a721c65c851945ccd086a01ce046adbd336e0c3cdbf2176216b58a5aa5d4d01772025ec8d7874a01bc74ab249cedd223b5486000bc0a10d89dc3817601242cc31071ea0008710c211080860070066040297686074087802a6893d0980de3e0f000006010cb04c88b9103003808d2ec048b995f2e2578b78cf2ea80d3e99db262a8bc8994f46218e026ab02b5c78437080a1a8005b96292e004b9782404f01714207e6302c97c06dad0426a8b51a91e18bc67e2c2d38ac7822a840ea60678f83c00e430529396ac02bc3a502f64695924e786929dc2451468f1dda4677c9200032235b30c1ca4728261c0f27519a9cc671760249e4b02774045d43bd971b124c111732be5c4af16f19e1b0ed1792561c4c3a7d4a5d4c0cf1f07801c863880677102527f477e1d2817b234ac9273bc48e00191357282d55ad89f6a2e393d1880245d47a1732be5c4af16f19f2346c9794025dc6297b234003a91417129e93e07130e048bcad22e6620b89872ea66a468d92de778bb8c50e07693ba004f219c368d84eab4539ad0b24676c61ffb2c225c4033b88128bd91a564939de247000c89abb556b627da8b8e4f49f5290122ee520b78542e6230b88532ea096470519181064402b0d4038bc92b7080a2e004b7100cee204a7141a2e306e2f6468378e9564939df24877891ddc245000c884f86c0e076807a4519290c6424113e8fc639400064f4ed14500092404753033c7c1e007218001911ad9864e89f1420780e5231f91b16584486c01c1ac28a7c03c1c462c8f2909e4a5a772029d466a7319c5d81c27b4a4e3c21b8710d72c525c3279318164be036d686bb520f8d14ff3432bb588ae55a12d53567d4b3fa91007a43151570563830f2e508739259ce28343540176fc86dd02b773966dc60dd3003a89e02e2840e4ba0232c80ab4e04ed187e2410f48fccf4590e714822c4a111124fca49010abc478a52726ac4ab5601511cbc945001d4c0cf1f07801c8606f1d29fd1df874a0ac9273c3494eed233b7488f2126bc6498ef9243bc48e28d1e3af481eedb48006446b6619420780e52313d3b401c0198100a5d8048d665a4a0bb0122e6b324c95a2e261e4bacb0e0768ba9222de704358524fa6753caca4eab26c98aa2f2267a981986074087802a6893d0980de3e0f00390c2f646bc3a50000c89abb55716e4dcab82684d11c338e4f6948091710d25cc3dc8706124c1117711a1b0071791325ec8d7874a01bc74800704e393d86a2dc5d0381da0f49000793c00691caca433f88fcfd9435904fcce13b10e9142e03d1a45042055e3f51687dd5806d1507e94500092404000ea4c89a8b5706e7200a1ab12a6a42d9a70b46942c9a30b130884cbf03f2dc0d4b30392c4118a002e6bc1509f0dc6c51ebbe490eed233b3484ebd203ad37e28d1e7bb6d2ac927000645718d60a4384050d583735216cd385a34a164d185898029e5f81f96e06a5981c96208c5001714a70955ac7552b184f84a55ab1553ac4b66b0cd79c8b9eb0ae3ac1b8ab015814f35a7693e8d3b24afcbc899b221acd8a3d77891ddda46766909d7a4075a6fc51a3cf76da7c3a50001d49aa351684d79ab3204f69d991a510245c43496f2a65cca0c870612142bc832a45dc4686c01c1c5289752441ac3338a0d0e2019b8710ce0c3cb811aadfc4f5c621371053dc31756fc85dbd3376ec5c8a002e2943789f0eb30c054bc29b304059791329e55f17b235e1d2806f1d2ac9273be490ef123bbb48cedd223b5486ecd210a3478ee1228006a8d45ab27bb209d9919ad3b4768bb1d491eaf4b9988904420001784ecc8dbf38b0e29440706d1281c4cd48a0f01bc748004f0e1835175,
0x14f891d3d1d30245ccd09753409d8bb2793a65bc811793e05ec8d7874a00013e070ea44fcb82474f45d9008122e6b78ba9a72de408bc9f02f646bc3a500009f03875227e5c1239764f274d051740249d1009733a65e4f87874a05ec8d0004f85c0b727a2ec9d93c1762981b0bb58634cdfc4f5bb172ac9273b3484000bc0701429dd278122ea824b99d34e4078bc9f02f646bc3a504fe8ec0027c2e05b93d1764f09d13b2012561c5008004f85e4f80143567c0d688f3461625882334a1665981c34e16a5b81a35216e5f81f35e0a85281695e0c4d8a3df76da55924e7568fddda46766909d7a4075a6fc000a155e7e00821113683c5ea0d1d74583800400e82c1f0032260243230e3f10807ac1318241927b1c3c201c0321301a0038f3211429e8a014297a5d95720701242c9d10907f0902780200e0150390d3b60249380700c43c0131c3c20038f3211429e8a014297a5d95710649e7398c84863611d9383962e310d52524260365b81a9722ba5d86098e36de1a4a76e911daa437669080071e1429e8a014297a5d95710621801503809216610848f683a2be0c8916324418a958aaa446a890a8a01fe2609327400c9fa4f27a81c1b1de6a0015a781169a075a5856692061a38156b60b123038358050878024260341d80128a003a981996a1125c8ae976182638db3461625882334a1665981c34e16a5b81a35216e5f81f35e0a85281695e0c4d8a3d56493bddb697568fddda46766909d7a4075a6fde1a4a76e911daa437629040071e1429e8a014297a5d957106218014d525239cc9c7031b0fcc648831722558d045571bf55488d5334b1781a4520531403644e2860010900548ed69a534c69c0dc9fa4f01242cd210917907c58417200c6c3f3131fd55c6fd4f34714822c4a1100008710621801523b4669c0dc9ea070064fc3613d1bc4ec12451223134854493300d8ef554221540ac54c152d4002b4f022d340eb49030d1c0ab450649181c1ac0286ac1731815ec5048b102f8010038033d082c1f00909b0706ec181b904c6080700c84c0683b002514007530332d4224b915d2ec301a30b12c4119a50b32cc0e1a70b52dc0d1a90b72fc0f9af0542940b4af062c70f09b147aac9277bb6d2ead1fbbb48cecd213af480eb4dfbb7488ed521bb14820038f3211429e8a014297a5d95730e20e7e06a55d1560d8ef246070d4002b54016d3c08b49030d1c0aaaf11e6b00a1ab06f2d4224bb0c068c2c4b10466942ccb303869c2d4b70346a42dcbf03e6bc150a502d2bc1883b00251400753033eedb49b147aac9273ab47eeed233b3484ebd203ad37eedd223b1482000509764f53065ef1e284501901f70208442f20f28a834d15240bf4a10380042482990b1d0067a01b0363bd5641335000ad3c08b49030d1c0aa460706b00a1ab08d2d4224bb0c068c2c4b10466942ccb303869c2d4b70346a42dcbf03e6bc150a502d2bc1883b002514007530326c51eab249deedb4bab47eeed233b3484ebd203ad37eedd223b1482000509764f52f78f142280ab98e1e10124356e9095b841cf400021c42a0d99604c91807d5815a914648380080f4cb2431909044fa3f18f1542044b5b6500ef037390d4016d8c06ae10145c00d52f42331d0bf4942f210020c8c2720b07d09c1e9060124241fa0f28a834d142409f4a10380247c434ed83b0025140024901043c0121301a42cc0b150bb2d42231105d2c411b0f21f2bc18b2707331c6df1f04050c7e3131f12cc0e7533f0ac9273b848aebd203c3494ead1fbad37eec5208001421ad3eb46690d38d5b216ae020f015407a6592300f8967dd2299448664d2093e47e64924808001d49a33122863f00193f0524ec4993d11114c13c4d0fb12c7e0380080f46945433a001a334869c0e8a235106c500a11de0064fd6d13d5b24ed6c000288500a145433a5512300f28400d228964868189f82947eb5c9d893,
0x165a6af8f9552845ea32af1000511b083d1e222e442147080a1a8005b8012e5e09013c05c52905358050d789c1420c4d492034e478d291d3464725712f56241ad99ad6ee8463d21068447cd58f10e04ad5924e77091451a3c3628f5d5a3f0005e49801435216cd385a34a164d185897e07e5b81a966072588231402e0d782a35a55c528163563c5a111f3628f5dda46766909d7a4075a6ffddb69564939d5a3f0005e65712f02868cc81a731e694c71a92a330850cc00eb2f04d09e02e6bc151b147aef9243bc48e28d1e2b249deedb4800354290d60a0170015a8a143580524488b346640d398f34a639c2028352546610a19801d6e004b9782404f01735ebc05281695e2e0508b4b642d5bb0b38f684c3812b3563c4d8a3d564939df24877891ddc2451468f1d5a3f0005e5a111f2f450cd5c653540d80203941ed85074992b55a0b739421ccb0d4dd02b73307189e02e2940b4af1702845a5b216add859c7b426d0c8f83d3fa1c09583b00251400249011d4cd42b249cf21268a3478ead1f8002f26ac788ea35a0844fa121422d1d5a3f000d0ad9caf1705405201755e7bc50831b666b65710f6ee8444f8b861c3c63d2100e04ac51a3c7568fd5924e0005e4d5b4323e605239aca945741c00406e3922397d07a7f41d801492023a99a80005e5a1b0e1e21bc52017978269dc2451468f0001ac13c280751ab2845e6329aa88c3901b00407283db0a0e93256ab416e728439961a9ba056e660e307a7f43812b076004a2800492023a99a8564939e424d0005e5a19ab13e2e177aae2a0c75061aa0286a4c60a402e6bc7889f12069d771a55da68d762ad38ae10145c04a86c51e8a3478ee122ab249c000d60a09782684d3235d6c49753105d202506b0e31ac857431d419c7c101aa0286bc4e1a924069c8f9a51d468c5c4c32733049acbd0df2c8984b025f2b80b0a402e27c25aab5ceaa5732a75ca6c51ebbe490ef123bb848aebd203ad37eead1f8a3478000d60a0b80950958715c80001e9793fa03d229fd486b8d20ae247eb840024848d52cc08772e8522498220d8038389e00d694ba98196ee2d6d98b46f6216db8b76fa412dc9036fe27add8b97061e6df90b70e21ae18ba71e10ee58e188e5f5c2028b801aa5e84663a7a10583e20c0248483f84813c869db00401c0488e8366588598162a1765a8446220ba5882361e43e5783121e008029ce64e0e6638db63611e5d8606321225c8ae62e3125b81a00e0190980de3e080378e9564939dc245766909daa4376e911e1a4a7568fdd69bf762905dda4675e900001ab1420d990b8b4fa5e1299d42e62f8bbae09044223d0b3924b7c003766fcc99c71780e278016d8c12ed44c44890e40f406176024d0cb135322ad248a34f0aad1c3a16f1a25c4329730f75fcb0d8f1c56145958b10760c414810751fc404930445ec8d000ea4dd9bd37c704e19c744606cc71c2a7d2f05d0369483c0d3c2ab49228d1c3a58b197614c5d8328121834c801031f8329700245d4129772905cd0596f0a8d5869c8805723828d920a4dec42db716edf4825b9206e0c3cdbf216c8c2742707ae10145c00d52f42331d3d082c1f1060124241fc2409e434ed80200e0244741b32c42cc0b150bb2d42231105d2c411b0f21f2bc1890f004014e732707331c6db1b08f2ec303190912e4573171892dc0d00700c84c06f1f0405ec8d2b249cee122bb3484ed521bb7488f0d253ab47eeb4dfbb1482ebd2000035628590b8b4fa5e035a520245dc7f96f1a25c4329730f723058c810751fc404930441b0071752441ac3338806771053cc106edec42db716edf4825b9206e1c435c3174e3c21dcb1c25ec8d06f1d2ac9273bc48ef0d253bb48cec520baf480000d597814364038278640804020390840dc6335b058d50058000751622f83c983318d69f003c9e4a5a772029d466a7319c5d900f874a09fd1d8000e1d489f970,
0x114026a5f05b97a545dda460006b0d485a1702840d0a502d2d82d4af23cecd213ab47e000d51ac34e1645c0a10382940b4b20b32bc8ebaf480ead1f8003546b0d2858170284118a502d2c02c4af238eb4dfbab47e000d51ac3463040a1a90b669c2d1a50b268c2c4bf03f2dc0d4b30392c4118a01706bc151ad2ae2940b4af182ead1fab249deedb4bad37eebd203b3484eed231b147a000d53431d60101cb0d06e3923217a88e5e4a191f6c2c301eb0b99a4c45201713e3c0a2800076007a9849358050d789c1420c4d492034e478d291d346471e424d1468f0d8a3d7568fc001aa6872bc6081e4ee8093ca1f4ea6c139a1e4fa5893db0ab2e362c78e2b0620ac08b6afe5843600e0d673c389e07061e5c08d570e219c7843b7e436de9656f6215bc8f7b864f2e58a49740465c01db6e4eeda98597c06dad04298c7c1a70276980ee590159600c9a907c8bc0d22c8508a40a62806c68c511a2168ab48749f139a9c3faa60a964ec258f1af62e745891ae6208721509284686e0d0ec82ec220ab072143ac868bd0101c1bf89eb76749a50c161c6b38f88448c606a515d0700101b8e488e5e4a191f07a3c5bb8b56c0185af3066b8c15c50687100cdaa00b7080a1a8005b6684a660e3994c1264303b8c1ba610a1b8812a60075b8012e5e0901420c41d80128a00124808ea61253fa3b0de3a4bc930564939dba4476a90ddda46786929d7a4075a6fdd5a3f790935e324c78892ddf24877891ddc245000d0e579ad13e3c00193b10e4fc2813d0e7168b2458158504c3d5f2b357455b232c6c847d426435090ee945001d4c24b56014000d6cc36aa5081ca470124345e87b2e45de498220d8038388b38f626c359cf702356de965970075a603b71e10e2807f7061e6e58a427400edf90d98c0b09f85027a1ce5d0116b435e2c0ac69c36ab10e0aba2aeab07e64c861908fa63486615b0284859e0f96620c024848bd2821022a0adab20998e8648404bda8005978241c2028b8012daa00b9801d5c4033b88129c5068b8c1b8a191f07a3c5b006199838ca2800ea61258b08e83665887802e3e210378e9564939daa43786929dba44790935df24877891ddc2450006b44fb7607291da5b7e012428860eb0f65c8bbc930441b0070711671ec4d86b39ee0c3cdbf21b2e808b4e04ee3c21c5208ae046adcb1484f001dbd2cb3181613f3384ec43cb803ad686bc5a2c8d3180d621c157cacd54220c990c3232c6c618042b5ff0990bc1d5fce10145c0096e2019dc4094d58054c2142e28345c60dc50c8f83d1e2d8030ccc1c6514007530921bc74ab249cedd223c3494ed521bc849aef9243bc48eee12280035a27dbb03948ed2dbf00962e500848bd1ac1c0071760241b57e9751de5cc5f17124c5bc7706f1d25e49817b234001bb0090d51ec4d93e2162760911300401c028bd21a76c0380621e0080071e61e0203809b4200428b07041e609069234164860989d2143ac0380621e0090980d21a76c0071e61e020028bd02083c5ea113aa8357e20b5f74583851e2e304c9f41b32cc58aa00061e018872120104300290a1d60410889b41a3ad0596f41e3c28b070a3e51c0200700644e0993e2164d40030f00c43909008218c58aa01042226d068eb4165bd078f0a2c1c28f94700801c019138264f88593521a76c0493962e44aa9a1627e7001d80128a000a191f00e018878024260378f884001d49a8b556bad7c1e03948ec3da50c1012424bc1071820008710c21504c9f0032768549eafa8c4be6302f8acebdeb2af628210195af5652bd22a0ad85cbce162f2ab20988519663a4ae0d08e21e00b8f884000511a8b5d6be5081ca4727cc580493900e014c88032270687641313a0018780662c020859352184249c00021c4321012f32c42cc341a11d0843200062cc748700925603d2395448a651219934824f91f9924920200075207850c8f89900e01804997,
0x16fe27add8b92f24c15924e766909d5a3f0006a8508090b647c1e997001d48049430b2c893d09b63809b8f88448c276c685948a172ac0362827281b18807a0322397928a003a98620761b5a18eb68e0565981c6920625a84469a0765c8ae69e0465d8606a606e5f81f6a00165e06ab820a1c285b3580a9dc245564939dda4676e911daa43762905d7a400006a8508090e05084e00f4866c92093d47e6c49f0032762709e81428a00124808001d49a434c69c5081e0372809112309d01e90d90a4144d55488d512148fc684500ff13049a49010003a93486980f01ba4448c4ec4e20648403eab8df4821e91f99e8a411524808001d49a703c06e9112313d02800c9db2027a538b70122e214e4604127e50dc403389e696e20a7aa444a609f762c4ad8e1e148c0e190a0721e0095788f69615a5b81a06c621a7811976181a481896a111a3815966070a09ca07a0322397928a003a98626a606e5f81f0761b5a18eb2ee168ba9a72e61ee4988ab2c5813c01e4e6c7d3e9ff6a00165e06ab820a1c285b3580a93ba4f4eac7ac685971e10ee58e10d40518704d2f24c0bd91a564939de247826161e1a4a4fe8eddc245f0e941dda4675e901d8a4176e911d9a42f76da4001aa142024381424f5c784d81e4f62353c94b4fe8efc3a500001c13b2724e89f0bb85a230428cb13a0070684713d3d44fce03173b8d50e4a4704c9f00f10f004c746027b11a9d466a7319dc7c099760b5225122790ce2940b4af042d2c2b4b70349dd2786a028c38269413955601b0363100f4064472f25140034f0232ec303530372fc0fb490312d42234702b2cc0e7530c40ec36b431d6d4002cbc0d5704143850b66b01527f477e1d283b848aac9273af480ec520bbb48cedd224130b05e4983b3484ead1f800354284048702856342c8667100cec886bb8829d9092798202c838f56aa77e1086421e00993a256383978f8634f4166cb88a9241dcba0126863adc7843b963853ba4f6a00165e06ab820a0d602a4f219cb78f22e23ccb98c2912891c285b0d40518704d564939de2472f24c0bd91a826161dc245786928001aa14202438142b1a5d82d1f764281f8f83c00ec766022362e771aa1c94f85d95788f14a05a578212827281e80c88e5e4a2800ea6189a981b97e07da80059781a8d602a0761b5a18eb770915dda467568ffddb690006a850a760d7700a12782dc5c0bb27a0b275cb81762de7593e8594f618cbb813286555891ae6208738f00282ec720ab1b21c74218a226581693c867b180d5a585696e068d602a4ee93c3501461c136098582f24c1d9a420006a8508090e0e142d82427400e249e927a7a89f9c0282731aa1c96a00b5a283296208da3815966071a585696e068d602a07a0322397928a003a98620761b5a18eb766909d7a4075a6fc001aa1421aec6b116265093e8592ec5bceb1713ae9f47327b6345dd8cd9c2d32618c39421d7418bccd0c2d842cb4b0ad2dc0d1ac0549dd27c880569e433d8c06a1a80a30e09aac9273c849b04c2c179260ecd210003542840487070acb02d00407245c1bb16a9445ab4b1548c1681e8f128a003a98620761b5a18eb61c136098580006a804d8d912cb1b085901e91464a431909044fa3f18e5000193f4424f58a13b440430861092710843231c0b251400249011c7c1e00762643d8943062250c8ff530c40ec36b431d6000d5009b1b2259603c48c1681c1770e49ec72aaf11e6b0157bb6d2000d558d913c78a12466381649f10f6204358790b13a002098580245cc3d9750f05c43296f14124c1148b1291fc4047d0ec5dd8706c01d1ec4db7716b6cc5a3791ef6d48db7b10b6dc5bb8710d70c5d38f08772c709792605ec8d06f1d2ac9273c3494eed233af480eb4dfbab47e0005080961e1c0350140286a42d1a70b26942c1a31826c51e9af0b6000d51ac05405a5789c1480a9d5a3ff76da55924e0006bc2d81f,
0x14f81693a8ce4e64838f813076005bc89bb6a08dbe885b72111c089eb7a2b9c18b8b7e181c78c0b9636d3b93e0e24c01e80c6863ae2397928a001a38159663a5a481896a3c1a681d9723dda7811976411a981b3580aa5f90c00050ba90a10106a8bb9510f2e144bdc009763416cbd00a000509ad4fa1b64435029004107b2d41a8a690b2ca3a8a10583e8383760c0dc20c024848bf21649087802426034869db61e1c000008e3cc618a31a0068409332b41c04291b2a41a30d058bb83c6cd0980d0000238f31a006840848bf1868300810801283cb520b44e41c1ed2a6530982710f00484c0690d3b642c9230f0e00000471e006841918b30f2e141adc009763416cbd00ad44c1b56166d50e4b431d6d14194b1168d1c0acb31d2d2c2b4b71ead4c0d9ac0552fc86000ea4284d527d0d62f819b8b0a5718375931a730c050001426b53e86b6ac2cc3830e17fc7c098090b65d80b9ab0725d47797317c5c49316f1dcc98a447a16731c523770db6cc18b7f16b6ec0d38f18172c6d8001421c4982532f24c0001ab1420d93eb2171653cf0179260001bb37e71cc98389482905e498000ea4dd9bd37c704e19c74462e8e158e0360da9f4a72522f24c0001ab142c85c5a7d0d652d00979260000d58a10e09e2c832028e93cbc9300002843827727c704bc930001d49a127c688d5daa96f278764bc9300001ad3b2780e16e95627c4f45bc9d9d42f24c0001762e520c9cb282f24c000143ea49f0ba9384065e4980004f6507a927c48e0e4ba9352be5e4980004f9d48a0973262578bc930001d493e1412e233c679792600013e7522825bc95b272f24c00027cea44fcb89022045e4980004f9d489f96f24ec98bc9300009f13ca47ea44f4b892329c5e4980004f9d489e96f24253cbc9300006b3a92b04f823c47fbb6d2001579ad11a237c3a500001c13d977202407c3a500009dcbb8cd19be1d280004ea5dc670cef0e940002732ee480d3f874a0000381754f2478d07874a00013b97523a82bc3a500009d4ba91c413e1d280004e65d48d9a1f0e940000704ee5cc8d1eef0e940000702e29d4899edf0e940002732e2438adbc849a002e809f1c638de424d0013304f8e11c2f0d2500014372c6d8db786928000a198e290523c34940004fdcb98e43592bc049200050dc898842484bbe49000050dc69841b8373be490002e309f142285df2480013084f8a714eef1238001437126004a094ef123800b8827c3a87577891c004c013e2e85d3bb48c00050dc303e07ddda460002865f90c278eed2300013f70e5f86f0deee12280097a2943506a770914000a19797002584b770914005c013e240483b848a0025e09f21642ddba44000286df8600c0edd220001432ec8210d76e910004bb13f6fc8199b76a90c000a1b7a2b8573b548600050cb91ee595daa430012e44fdbd1722e5d9a42000286dd81a034ecd210001432dc7a903762904000a1b72110223b148200050cb51e0c91d8a410012d44fdb916e2ddd7a40000286db81c038ebd200001432cc7493b75e900004b313f6dc6a91b75a6fc000a1b6a08c11bad37e00050cb1168615d69bf0012c44fdb502c059d5a3f0012b852858168ead1f8001436cc188317568fc000a195e13426c130b000004b0e1824395924e000e52e8843086ac927000b94e3c603235649380038cb921a0342b249c001c55c70660cd5924e000e22e288610cac927000b84e1c1402856493800384b821e43cab249c002df3831703555924e0016f1c089e13cac927000b74dfc5a904564938005b86fa21442ab249c002db37b1383dd5924e0016d1bc89b16aac927000b64ddc369ad56493800376b660780f27f4760013a2764f89c93c27a024048bd91a2f24c0001742ec5c8b717002e05c51a3c0002905009e01c038378e90001c03506c0c4750b98be904420bb8d68f42cc3809c286167a98620761b5a18eb6ee2d6d98b4,
0x108cc742fd250bc8409331b08f2ec823190912e47b80247cc44174b1168c9c1ccc7148c542ecb51e1c7c101aa0d0000a17521420213e86d0ac1693a9b04e6878bb0beb0620ac08b60d8188358566f226eda8236f6272db81c4ee4f8389300002858e3852e09f03713b2dc5d8bb8724f63953c8679100aec6035b76069569c6b8607d3b93e0e24c0000a1638e14b827c0d61599e3513100e002037215150ce9410ac5bcad9712bc1a83106d17c9f4a41772a2d4c0db4f022d240c34702a0f4061ac054d0c7583b00311cbc9450012cc74cb51e12ec824bf2181c498000285d48508083541a015b840f322412dc00965d00bcbd00a5cc98b513940ec00b530372fc8606a0c41b45f071260003a90a135a0f0bb27c2e05b8a08560124241f90707a42d9dc2409f0982742867400803b24672c885500539cc803590d3b684c0690f00401c0359467164829319220c5c8931b0fc9e8e9b271c1c7c425900cce303438a0669184eb8810d72084dc60dc914ae5c40953159bcc301558d044c13e0d659b3571f755c6fd5522354cd2c5e0691759ac5b339164284520531403644e2864f80193d2564ec9083b0020f4063431d711cbc945000d240c4b51e0d2c2b4b71ead340ecb91eed3c08cbb208d6c161ac05531c5227d2901a83106d17c5dca88712605c4af000285d48508083540dca010a0dd71c19cc3014e2c2935739164c55323238c6c3f3131fcc54ac31c04c9184ea450b95601b35000a434ed90f00401d9a4bc096c8035f1f0c6c7cdc5c10f29e80958f36ee1415a7923c9cc8dc8a0f12241297402e5cc462753cb23020d900cce20435c409530405d571bf5448554f346d54f545208b1306f44a1100ec00b8705170c0fa7727cd1c0acb31d2d240c4b51e0d340ecb91eed3c08cbb2085c4af16f2b61a83106d17c1c49827d2905dca883d018d0c75c472f2514001ac054000a1752142020d50372804f49595400801c8387b0065ec000086420188710c63ac518931a64647199a4613ac8128d5d6649142e3553bf5601b35000b2f025b22154c9d12dc10f29e809597114e1415a7923c9d48e4920ef2241297402e5cd05a733cf23828d920a4e2819dc60dd30c0535f662d5c7dc6342b16c43c58660e3c605cb1b69dc9f3490312d47834d03b2e47bb4f0232ec8216f2b61a83106d17c1c49803d01911cbc945000000a1752142d08d69764f85c01b9402764847d836008d580503905f3083745b10f120125c70664e801b8b0a25049593d2424fc93c8f0a80ec00945000d14194b1168000a17521426b41e27c0d65bcada076407df8f83c00ecbd889e96a00165e04bb821e5c2835b1a19d3c0124f656eae0d4b241481b0047140cc1c82fb8c1ba240249860289d0036ae5fc9e9ea6a802e6004ab8a219c4841b1632ec298bb065d0a08cf4ea44c9f9024e643a4685390c1a640081076005579f86f6272db81c6fa216dc8447062e2df8604ee4f81e80c6863ae2397928a001a28329622d1a38153580aa598e94fa520350620da2f8bb9510e24c000142ea4284041aa2e257855b2109e91838c2507e4200490b3130982700200e014aa1070f6434ed90f00401c03322154c6cdb315232c4cdaf1f0c6000a1008b05612c513bb275753d95b01242cd210917907c584172000018931a21c430830052a801c0184e00a2461383d83037000008628c8c031070f605cb987b2ea1e0b88652de282498229162523f8808fa1d9bc89bb6a08dbd89cb6e071c3828b8607dc78c0b9636c000a12ec1b45f0172e61ecb88652de282498228fe2023e8762ea488360624f287c358beb1ecb9bc89bb6a08dbd89cb6e071c3828b8607dc78c0b9636c389306a606cd602a97e430007521426a8bb27d2902752382648a172ac0362827281b1886a05224487263a17e9285e4204980123e6363318a9b4632529938a362239e438309020ea4285792608a3e8760d8188358be,
0x17081e6e009071021ae207528216d23916a9645c1c00406e1818e8648404bc8684d21e009ab00a98429daa00b9802e9a800597842c4f00e14a162578213580a924808076005870c107a031a18eb3560505084a88e5e4a28006246ba0bb496348660f9666423ea1216700050ba9009e3c41d2086e0c41b44106b0cd608dad910d69e81c1770dcabc469ac054000a11aa70ae278f31c48cc4d8db206f4e08380720612186606c2e49ec8080070ac718db820e05dc370032763409f9b127a678a280000050ba903c2808fc3400f47e7ed218a84826652382648a172af1faab8352ac036000921a8b556aec701b8603709e81c58f1c45dce206c0c41c43038705170c3786b39f2f80db83170e044f3520f8e3c605bf2076f45cb7f16b5684b5cb21b2e808cb803b6ece924401ed68214c63e0d3813b4c076d28e02433649049ea3f3631781a4590a114814c500d84f8019410b64f5a413b23091c8b54b22e0ec00a49010c386083d01911cbc945000abc46b5000b2f085b840f3700483540173005d38810d7103ab8a0677185089e01c2942c4af0426b0153431d66ac0a0a1094c78d7c23436000a1752013c78858390ce4e4b9b472ee35a41108914d18000096fce183886001e91464a431909044fa3f18e92404000ea40f1231410b60248598920e0f40010e218422138563f24fd1093b44091c5e8380080dce43232c70990d03b0020f4064472f25140035000b2f085b540173005d3560153085389e01c2942c4af042d0c759ac0546ac0a0a1094000a1752013c788684d352cb5114cc1c30c0e809e01c43c010a541bc7c10000140024d581421e6a82db0e1820200a4af09a000a17521421283d906012c88e110907f71c19c2409ee2ca59ad29ac801bb5005b3002527c0257144327b1ca9e433b890836301a86a0c41b4402752269cc8748d0a71f8329700c0e103cdc009642c494bd08d0acdd31d0bf4b8515250bc8409300247c434ed90f00401c03327072c6c23b19090c542eb1105dc7c101aa0d12c45a4b51e12e47bcbb20931c520a50b12bc26b7b1396dc0e27727c1c498000285d48508080280992300fab02b5228c90700101eb454863212089f47e31e2a8408a2d10a00aa06e051a68a6b1232a420442ee1c8ba8256a00b64402bb180d4350620da1593e06e0760052480870227ade8ae0e24c1c2079b8012e5e84663a17e9285e4204998d8479764118c8489723dc0123e6220ba588b464e0e6638a462a1765a8f0e3e080d506800050ba90a10105c0300e82e405e438cb2de762c5055b08451a70276901f6290458983789e00327e1b09d87f8a20ec1c00407a34a2a19d076004a28007062e2df8600e24c1a68a6b1232a4204470227ade8ae00050ba90a12e09f435b512e85d81b140154351aa156aba2a2c814748403d9084f4825c21283f2100248387b64470ae3833716146478542dc05cb98e847ed0e438cbaacd0ac505569c2a8a084048e0992285c8a83f6ac0364920205285895e135c18b8b7e1800380621e008869db21624a159baa5c2893c86735a535a802db180d5a68a6b1232a420442ee1c8ba8259100adc089eb7a2b8350620da158389304f81b9c2079b8012e5e84663a17e9285e4204998d8479764118c8489723dc0123e6220ba588b464e0e6638a462a1765a8f0e3e080d506800050ba90a10105c01b81437241804a4001e42438a3f1a04e80193f68290da044c67f5419f34813a4f40a24901043c0103d018d0c724472f251400000285d4b8f10c422429a6037488918a034e15405cb9b3d2de54c001702e85da4204413a91c132450b95601b141394d4016d8c12e0d8a703d0192243934f0aad248a34d14cd4c8a9750f0d0cb117617d62c41d851656251558f1c522c4a57f2c20ec00c472f2514003770db6cc18b7b1396dc0e37d10b6e42238113d6f4573831716fc3038705170c0fb8f18172c6db840f370025cbd,
0x12ea096470519181064402b0d41883884c7140cdc40867081e6e30a1b881d6e025413c3a8d6814000280361760b005cba8f42e6308b88f32de3ca468d991222c0017670ae243884c02e5d47a1731845c47996f1e52346cc891161c03106b042e20433840f37103adc0120278070a503c0005006c2ec6b40a0172e6230b8853918104b78642ea051c4086b881d44f00e14a078000a02ec6b4358211d6d08109ab2a12b82c2af11a000d68a503c419a1021560416570581480384f8a1b8e0ced981e716145bb84c91e1523d8ee000280d686b2de19083342042ac082cae0b02900709f1217043cdb303ce1415b7709922412c7b1de000501ad0d65d40a0172de150b988c2e214cba82591c146460419100ac350620da190bb813e3c1b83889f7140cdc40867081e6e30a1b881d6e009013c0385285895e084d602a6863acd581414212800142ea4024091d26948badd0b54f8049bf14c4f26ed3ab524e6d46c30aa4ee19da800597842dc5033b8c2843889f71021ae20757081e6e009013c0385285895e084d602a6863acd5814142128bb8134f618f8f06e00050ba90090da190020372fc0e43213f09a0ec00b540173005d3560153085389e01c2942c4af0426b0151770269ec319410b691c4271e0dc0f4063431d66ac0a0a109511cbc945000000a17520121b6c30aa2ec5c4eb8000e05d93d2764f85b93c0a002d6d04dcb0064de03b3442791f0503540173005d35601530853800ea4d08d689f0da9f0b788e2345c80b96f0a85c429c8e45b2305897523b64d005913cc001c4b8b0e05d836a770ce4793c1762e8110b88814fa260b78a090a15e4083ab022da3e876702279be8856f226ede8b9b722deda8169700765a0189600c9a603b6901f5a202f8a01fe260938900909d00327a1809f84d4ee6983889f71021ae20757081e6e009013c0385285895e084d602a2ee04d3d86347e1a12187228216d23884e3c1b81e80c6863ae2397928a000d581414212800142ea402436839b0c190b05971b09e00938f1809cda827d0e89d4d85cb21b614595831053181637d10adec4e35a1af6e45bdb71ab588ae4b40312c80aa4401ed203eb463d49043d44c1bc0ec00a49010d5005cc0174003a91ad07827d2327a47c1b41ca424ec4f430160b2e3613c17671e300b79272e240ae590d4fa296631f06947022f0348b21401d8016a802e600ba4ee6980075235a0f04f9764f41b6c313f09a5dcb99417062e1c089e906549c78c0b7e40ede8b96fe2d6e590d9740465c01db7674a631f069c09da603b6947022f0348b2142290298a01b0361da27c7e5919632761c613217210024838ae62c23a0d99648e45885867a9645c1c00406e1818e8648404bc8684d21e0081d801492021870c107a0322397928a001a800597842daa00b9802e9ab00a98429c3889f71021ae20757081e6e009013c0385285895e084d602a6863acd581414212800142ea40278f06e1292291606c2e45d81c27b154e1c145c30df2f80db520f95684b24401e904373211f4c78d7c242cf08da7aaf11a1c44fb8810d7103ab840f37004823f0d090c391410b691c8b54b22ec38608380080dc3031d0c90809790d09a43c0135601530853b540173005d35000b2f08589e01c2942c4af0426b0152490100ec0083d018d0c75c472f2514001ab02828425000285d4804f1e20e2b83106d1c41ac3358e371644358007121c18fb2070c9ec550172ea3d0b98c22e23ccb78f291a3664488b2ee3580000970ae243889f0064ec4393d0e7168b24581584fcd955f3f95745403d01911cbc945000d5005cc0174d58054c214e278070a50b12bc10b431d6284251ac054000a17523540e4a02430e405cb98c22ded38bab4d2e2d324488b2ee35a4334b908d283807270227ade8b9970075c18b86f6271a603bb7e40edb8d58a01fe5d0119640549d00369c369a314427a1e89f93daac8aea7205,
0x120c024859182121c49d00327a1e92000f48e1411f86848a57121b5c28267c9f834ac635e2f8426b6226cb88d00801c1c0040065ec1e8f106e191900ff6c0185ab00a6a802da802d918104d60ae6385cac6035710219c207964476a660e198429ee20759802eae0090076004a28004920200380621e0090980d21a76f8f813012048350624f64053e05a4e64813b8cd4ea338bb05814212800142ea41b03809f0a4041068c34164a884009216249088a241ed6e8c9bc20e5f215907a5e5198886664e38087802426034869db61e1c00200700e01b8f813000020bb86b4fa27cd68020735892385039ad14ff108013535ad1072f8c44332460b7125189401164ec3710b1250ac83b2714724c4538f18172c8693f0a13181635a6b22842510f004434edb0f0e0e20435c40ea0100380902401c0371f0266ac290380080dc3235601530853b5005b6301ab840f37004803b0020f478b600c333070945000d5005cc0174000a17522ee1ad3e89f6466b40159711a0ca588166885a2da09ba982a5bc09f0005dc35a7d13e6b41ca47622198332430e4000a17522ee1ad3eb2335ad541c805354d6c9f326274500458e76205f23e93f20c025bc89b2121c6da81648e8c2c00989600cab122f6880be2fb588900900380621e00b8f813000508bb90c61c1ad3e9ad13e0081cb5b64c4289d86e0372fc37b520f97081455a12ce1846a4401edec76a474611fce5d6245ed18f52410f517dab93c0060ec00a490108fc3403d1e2d8030ccc1c2278070a503c28425145000000a17522ee1ad3eb5535ac8c028396b6c989f1404844e8331cf7062e1c089eb7e40ede8b96fe2d65d011970076dd9d269c09da603b694702290298a01b1c5033b8c285c78c0b964366302c13c0385281e0000e85006b712d55c2b5135a0f01cb5b27e14045d96112c99ab35a085318f845e0691642813e11a5045413b0dce1c92b7b25a0ec00cc04460f478b600c33307089e01c2940f0a10945140000400e0240900700dc7c09800285d48bb86b4fad54d6b230040e4d585213ce00655bd173210a54b8090c6057c1c1ba41855327116c5ca4c8328565844d8814d61852b5a084d301db4a3811781a4500d84f8469411504ec370380080dc3203d1e2d80733561a601003d9c2d3648290032f6e5021b8a066e1c92b7b25ac88ed5d01c771850b7f25c278751aa0540ec009450000240900700c43c0171f026c807fc8c082d50ab5900ccc70b927b202d4016d8c06a1a83127c0b49cc9027719a9d4671760b028425000285d4836070712e14d60ae176828e390801243c0110d3b642c7641b3220000471e00ac5993106154301c708ab96436490a398c0e4001770d66ac4fd9764e22c9520a117464de1072f8c444fa460b713daab0f0e0de49600400e01c0371f0260f478b601cd670b4b9408774071945000003a90082ee1ad3e9ab13e0081c941150261a2168b024fea60a98f839c001770d69f5bc03948ec444f80f48e87522896ab61f1a9915b1e6de4522c63c5b29316b4200410796a41689e951be84e158848bc41a4a60b900a366f58998a8fe501218a8b041d2ae0ac68c7a92087a8b21cc9e00347e1a01d80128a0012480821e0090980d21a76f8f81301204800142ea45dc35a7d6aac8dbd38600a0f01c93a27c500468092164608487148e22d0592aa326f08397c62239e3e93fb00261a202f89e7ae2402421e008869db61e1c1bc92c00801c03806e3e04c001420105dc35a7d35627c010392761b845596112e3c6035a1af72c86c92147588704c6072c98e3b1722554d0b34b14b61c3771f026dfc970000105dc35a7d35627c0283989c41905247116d52a935362e525a522e906508001770d69f5bf03989c91ec386e2fc4fc28141081160634541fa000a11446aad45ab8370c80101c95d06e3900003a88d5281e3430a26b1231810009218754b02805cb78542e6230b8853,
0x121a76c8780200e0193b8cd4ea33939920e3e04d2480888e5e4a280001204a5e10b98429c3881e0d8039c4086b881d5c2079b802404f03514212800142ea45dc33009216690849b30004388610683c1045c5bf206e08184ba08f2186600013e1b4bb9ab6360bca637f16b61852dbb3a4d28c1b53082d1c17b430a20f478b450ccd8030b56014d5005b5000a0ec009450012f085cc017530853ccc1c22781a800ea51185006d4fb528d6850050e18715c30df6388acbe0360004f86d4fa6b5a9841138de8415b71ab6083a4b202a0004f86d4fa6b5a382f0065042d93f0d84f46f2471524ec124510771343ed4d2d1124178380080dc3234d03ad240c3450ccd5805354016d400283d0186b0153431d66ac174b91732d45bcb102d6f04f5b810b6d04db800aedf01d3780ed210a54803691f073b1815ec5048b102f8010038030830706ec181b80ec00c472f2514004bc2173005d4c214e01c0330f0e1c7c098090249f02d27519c9cc9027719a1c40f06c01ce20435c40eae103cdc01202781a8a1094000a17522ee41c2618748c7e4a000327e0a49e845276092298278920bda7855070012c588306e191c185068a199ab00a6a802da800507a030d602a6863acd589590e5b59184e6368d81d80188e5e4a280097842e600ba98429d3e05a4ea339399204ee3343881e0d8039c4086b881d5c2079b802404f03514212a0f96684e0f400142ea45dc8380308261d231f928000c9f82927a1162982769e156c58837061424396d6368da0f96620c0248584c64613a138562121b89d8248920bda286600401c028410700101b8646ac029aa00b6a00141e80c3580a9a18eb3560dc1d80188e5e4a280097842e600ba98429c0380621e008869dbe3e04c048124f81693a8ce4e64813b8cd0e20783600e71021ae20757081e6e009013c0d45084a00050ba9177640148cf94000717c2113f0524f422b5b05914c13cc721ad3c2adca18162c41b8e044e0c2849214721cb6b26374c6d1ad2e14548d1a2102490a84930f0e0008038050820240900700dc7c0993b04912417b450cc9f02d27519c9cc9027719a1c40f38810d7103ab840f37004806c01c0e0020370c8d58054c214ed4002cbc216d50059ac0540ec0083d018d0c759ab06f3005d09e06a284254472f251400000285d48bbb2021613056d5904d154202460a45000193f0524f422c5304ed3c2ad8b106e0c284872dac742fb1b46b4942f5234688402600200e0142080902401c0371f0264ec1244905ed143327c0b49d4672732409dc6687103ce20435c40eae103cdc01201b0070380080dc3235601530853b5000b2f085b540166b01503b0020f4063431d66ac1bcc01742781a8a109511cbc945000000a17522eec808486e136de05b5b502d6004c4b00640004f86d4fa6b5a28660064ec389410b651400000285d4b8f03c2124f09f2460a4045a735f97640ec535eb7c2e00009f0da9f4d6c86706140fc93b0e24fc14a470fd14c13d571b4d3c08cbb2076f85c3820612186631a17ec8c5986c01c0e0020370c8d58054c214ed4002cbc216d50059ac0540ec0083d018d0c759ab06f3005d09e06a284254472f25140000200e0142080902401c0371f026000a17522eec8084a10098778a09cc69e045a481868e0565d90396a2de598d5b7c2e2dc085b6c271c10306f80e9bd08090c332401b48fc6298d0b06282458910083c6ce0c0f682c2f0840092164910898020e59e9493784ad741d8010d80388780221a76d87870e3e04c0481207a031a18eb88e5e41b8646ac02a610a76a00165e10b6a802cd602a3560de600ba13c0d45084a28a00000142ea45dd900050821aec80b16424d93d0c52ec132468d9000e15c486d0e2078ad0700a52609432c13201c0371f0265d82c009024e5021dd01c62781a8a1094000a17520d80380f1ac1d4290070001402781a8104226e507a3341a8c90583e,
0x14f24793b8672ee1983881e7081e6e00907140cee30a171021ae20752de239a185107a3c5b00619983841d80113c0d53e850a9605187870e3e098048124920203600e14212a2397928a00000142ea4c6cd697503a1149e0038a609c9d87f69e0449f9c08a20ee5d903696749a681db7c2e2dd0b59722e5c10306fc54ade09e2824c6430e8904505c00572e405e420442ee1981c00406e191ab00a98429da800597842daa00b9802e8b788e6861441e8f16c0186660e10760044f0354fa142a581461e1c38f826012049248080d80385084a88e5e4a280000050ba91ad2e05d01c0442e2206428579020e9c089e6fa216de8b9b722de5c01d968061a603b6901f62807f89824c9d00327a1809f84d4861cac39bb0700111f8682ea1013c0a02de2381b86428216d3e8506ac029aa00b6a00141e80c3580a9a18eba966058d3603560813d86348e2100303c0760052480888e5e4a280097842e600ba98429d3b8672ee1983881e0d8039c2079b80241c5033b8c285c4086b881d44f03514212800142ea5c7c130032768e09e9238a40fd230384f02813d86b27e408a08cfb202c4b802691a158ba8406342fd918b342217a9205f6381b08405a64213e1284c2de2393e8503580a9a18eb35604ea581400401d8787021a76c03806e3e8dd2480888e5e4a2800012049579c314a1aa5e10b4ee19cbb8660e20783600e7081e6e00907140cee30a171021ae207513c0d45084a00050ba91060084383700f48e1f920a2baae369a781148a2592187247e1a25d903ab61f0a09cab7c2e1a981b70420e5f86fb146dae10284f4281c31224f2479248084ee19c3881e7081e6e00907140cee30a171021ae20750d6084bb8662de2383600e0700101b8646ac02a610a76a00165e10b6a802cd602a9802e84f0351421281d80107a031a18eb88e5e4a280000050ba91aa4f8c6cba840022d386d4bb2075583f5be1709181c3820609ec35c861d16405897202f2342b38810d7103aaaf386294351770cc5bc4727d0a152c0a30f0e0024092490101b0070380080dc3235601530853b5000b2f085b540166b0154c01742781a8a10940ec0083d018d0c75c472f251400000285d4b8f1aa640c6cb817404c110b888190a15e4083a702279be885b7a2e6dc8b79700765a0186980eda407d8a01fe2609327400c9e8732821022c0ac8a82b49f84daba2aeac826b0e6ed230384f02813d86bb202c6468562ea149579c314a1a93b8672ee1983881e7081e6e00907140cee30a171021ae20752de2393e850a9605187870012049248080d80381c00406e191ab00a98429da800597842daa00b3580aa600ba13c0d45084a0760041e80c6863ae2397928a00000142ea5c78d53206381b00b9731185c4298002ec5b8ba48d0ac3953d0a0b1825d3c91e912094003850da1c0bb2764f85b98e1750a43953d0a0b1825d3c91e912094ba0172e63a0b886990e0c1c18b8b7e40e5d01169c09e2905263a17e9285e4204919184e214026138564ee19cbb8660e2079c2079b80241c5033b8c285c4086b881d4869db2de2393e850a9605187870e3e8dc048124920203600e0700101b8646ac02a610a76a00165e10b6a802cd602a9802e81d80107a031a18eb35604c4f03514212a2397928a00000142ea4418870032101688c13a3f291c1f93f0520e0020370c8d58054c214ed4002cbc216d50059ac0553005d09e06a2842503b0020f4063431d711cbc945000000a1752e3c6a885b228a414843c5a2c84e801d5f2b2504c38380080dc3235601530853b5000b2f085b540166b0154c01742781a8a10940ec0083d018d0c75c472f25140013d08a4fc14800285d48d53228a491c1f8092164e88483f0004188710c84a130bdb2212ac801bb1c08d2f085cc01753085380013e438019ab02601c0197b00a2c18e04683c1058d82f644254d502a35a1408384c64014aa58144f816987870,
0x1120e2819dc6142e20435c40ea01c0321301b0606e20b07c4181d86b0425dc3316f11c9f42854b028c3c3871f04c024092490101b0072430e40e0020370c8d58054c214ed4002cbc216d50059ac0553005d09e06a2842503b0028fc341410120f4063431d66ac0ec472f251400000285d48ba824232c5048d8516401003b7d10a00cf45b916ec8055cb4031570563480fb16439c4c1bc4f00193b6c9129b1d4f6c4c4cdad83104dec4e5b71ab2c80ab4604801c0321301b0606e20b07c4181d941012c702927a1409e48f16f11c9dc33b8a06771850a7d0a152c0a30f0e1c7c13009024924041770cc1c40f38810d7103ab840f37004813f06917c2135b05931c86dca180e38114920ee1b0070380080dc3235601530853b5000b2f085b540166b0154c01742781a8a10940ec0083d018d0c759ab03b11cbc945000000a17522ea91c13b616205f2c08b6006139bc89b6440feda8168a68e25803227400da217f27a7a80380684e0f48303b2820253d0a04f2478b788e4ee19dc5033b8c2853e850a9605187870e3e09804812492020bb8660e2079c4086b881d5c2079b802409f8348be109ad82c98e436e50c071c08a490770d80381c00406e191ab00a98429da800597842daa00b3580aa600ba13c0d45084a0760041e80c6863acd581d88e5e4a280000050ba917548ed18120a04f24793d9352e80e12305b2e233d3b8672ee1983881e7081e6e00907140cee30a171021ae20752de2393e850a9605187870e3e098048124920203600e0700101b8646ac02a610a76a00165e10b6a802cd602a9802e84f0351421281d80107a031a18eb3560762397928a00000142ea45040499507873224a31280025a3874b06209bd89cb6e356590f86246f68d1294180410896ba4e5b18f8f997e1bda2898b840a1a802d4f8281c3094b1825d3c91e9141e2448252e8112428574f6464b88812de346c08b670227ac28b29020e9bc89bb7a2e5be885b6a0590796a970122dc8b79600ba951be6302be5a05d6205f0020076281ec01813644256610a74ee19cbb8660e20783600e7081e6e00907140cee30a171021ae207513c0d45084a00e01887802426035878708383761383d4160f88303b01204b8f82600050ba91ab03a00c9f8292760909e8888a637e2499889668eab07ea982a6a70fe48c2752285cab00d81e8d206c77a2a19d076004a28006a00b6c6097912095a491468a262c08b66f226eda8169600b98817c61e1c1a68a6b128a9a3874b06209bd89cb6e356590f86246f68d12969e156c58837062e2df90397411d8d1e3a44791060104225ae9396c63e3e65f86fb840a1c30949141e10796aa546fa1383d4160f90980d4f82813c91e2e81124285770227ade8b99701218c0af00801c0181321e00a0e0dd2e2204b78d19020e93b8677140cee30a14f6466c28b26fa216dc8b79681758a07b644256610a700e01b8f82620c0ec048122ee1983881e0d8039c4086b881d5c2079b802404f03514212800142ea46aca000917642004a0a02042c492112d70ac83d272d8c9c1cb1f1f331c86cbf0df728605c2050e38113861292483bc8a0f05d00ea0f28a834d15283c4c801b9aa0546b413b1a1610942641e082010374c01742781a8a10941b0071770cc43c0121301a434edf1f04c02409000285d488303b1ec42004c1912242cc23150bb07457cb516ec64245b810b2e45cb7c0756f04f4801a2e002b96e02f210221710d25cc74487060e0c5c5bf2072e823b1a1610782080013e1b4bb10e218418029ab2e8074ef34f022d240c34702b2ec81cb516f2cc6adbe1716e042db6138e081837c074de84014119f21834c801031f8329700705d40e8370c89f428356014d5005b5000a0ec00c472f2514004bc2173005d4c214e2781a8a10941b00754b028c3c3871f04c02409249010000a17526366b4138b870420edf903b146da5d0474f4280d5040,
0x20b53e003b18011a88010000004bc89000e100386c004002c60041a40f00445400c001a88010c41c40086b008000360023e650802b1c0040022a0060572240038400e0003580408c6a8024bc00c0018e0020f37000100070801c4d1ad020284048009780192a1ad02028404800b800088ab526d163cdb86a24515db3b87050c7c7cdc303f2fc8627c0060f00448a0045d00327900e508029aa008000508093345d00327900e00038801269674008004f201c7336101a9f001800b3a0049c14200bd4c0097400c0013e0030f05d0030009140081297400c002448000f2e14b95c00965d80bcbd08c5ccba96f2e6c742fd8614a5c4ba5801301b4b0a7b4749d499a732654942f34a3d96083a34432b5f8b159d1cc8409344f6cc0091f3461f9124fb27c11e9dc9f327072c6c23b19090dfc5ab17188c542eb7b138c4c7c379136c44172b120cddc3687126131c524bb2092e47bdbb0352dc7acb51e16dc0e4b31d36d411cb11696cc188a006a27c011aa008cb00703c010d080036101bc7c0180901250802f530026b4080002e8018628700c45d82c06d01e9ed1d06b2d2284a7d9d1cc9f047ab1472e5021b8a066c801bdd01c771850cc0174cb0070370186a80236101bd4c009ad020000ba09f00426eda8166f01da5802e8f839d8817c20c1060f8b06360bcbb0172de150b988c2e214e4722d9182c5c4086b881d5c5033b8c2840200700604ec89566aa7c62c1f56400de600bab2634dab9f28b47d19109598429d3e08f5628e6e80e33540118780b00e0288680221e018d6810ea6005b080d078020a10050120240017413e1b4079576840025780f0006b40818d61e02cd50040012bc078eb684000001aa0086aa320046c2036b40100000dc0600c0780222380f000d080016e4920019600e0015a00817d61e02c0044701e2640480900e0280032c01cd95b080d078020004640083c4a28040780200036101a1c004809e3e00c0030f01676c04809e3e00c0010d00400b8f80300043c03006e3e00c00007014167a98012840140000901247fa98012840140003c010554a1005001c7c01803ea60040014200a023a980100092400000ea6004001450080a8d582035a1278f019001d4c009de69e045a481868e0565d90396a2de598d5b7c2e2dc085b6c271c10306f80e9bd08090c1a6400818fc194b80382ea090a080906e191ab00a6a802da80053580a8d581d0d803a610a79802ea5e10b13c0d45084a28a0001d80100050ba9003450c548c80200f6145900546547114b7d10a830085b916e844dca0f4672d00c13a006d210213d0f55411324001e91c1393f0689144b45f08556c3e35b058d4c0dcc721b2fc37dca1817081427a140e38113862449e48f4920ee9dc3387103ce103cdc0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_0 : ¬ FormulaSat F_0 :=
  checkW_sound F_0 c_K_0 11 c_Pw_0 (by decide +kernel)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 4 f_0 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_0 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_0

theorem f_1_r1 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨1, by omega⟩ true x)) = f_0 := by
  funext x
  revert x
  decide +kernel

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 6 ≤ t := by
  have h := size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (7 : ℕ).testBit k.val), by decide +kernel⟩
    5 (by rw [f_1_r1]; exact lower_0)
  intro t ht; have := h t ht; omega

theorem f_2_r0 : (fun x : Fin 5 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 6 f_2 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (13 : ℕ).testBit k.val), by decide +kernel⟩
    6 (by rw [f_2_r0]; exact lower_1)
  intro t ht; have := h t ht; omega

def F_3 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_3) (List.range (2 ^ 4))

def c_Kw_3 : List Nat := [
0x100000000000000000000000000000000064a0017b80000000000000000001a481e00056c0000000000143800000d200900010c000000005140000000002a8a864800000000000000000000006e000c500000000000000000000000291b544c000000003bc00000000000d1c3b80039200000000000000000002c8044000cc000b10bd20640aa0c0001f66c3cc00000000000000000000001b91e240000000000004cc000000001080031300000000000000000000000f858d2080000000000000264000000de2c4d4c00000000000000002620002411d1d6000003320000000000000000000000000638c698c316000000000000000000000000000000000000000000000000000000039d1b917000001298000002c0231bb2b88b92922f000000201ba18cc489217046c5c40023f0005800000000000000000472c20af80061200000000000001240000000000000000000000084470594e9000000cb00006d3786cc001c02d07051880028ac00ac800000c04000000004a4001ad0000000032e00000124b0f358000000006200000000060600000000000001828002f225c749d33c0784f11e3000ab8002ad558aad55000000000000000000000000000000000000000000e1a0e5e6000d220d0000005580011e000000002d80008a30c47cc2c00216000534000000000017d00000000000000000000000000000000000069a54493000000ca0001186088f4a630249a00195000000000000000006a40000000052d8c8005ae0000033d67e000002d10000019e00067c000000cf4b87552da5a000a6d4d299530000000000000000000000000000000356b5000000000a8c3a00000000037800000000001b10000000000036000000000000718f92a700000033aa95504480032434ec8d7800053c7b400000000000002100000014f800540000002a1000001510003085fcbe1e4000414001f600000095800000000000000000000000000000000000000000000000000017600000000000000000001220006a418c0007900000051800000368002620740000d0001440000000000000011a2907e000000000000000000000043000030000000000000000000013a662894df0001500000000000063c002613e80002d00000000000000276000ea04c00008850800000280000000000b19a819000000000000000000014206a6517d80000029c00000000000000e1000074000000000000000000050461b511960000000014c0000000031466d2c0380000000000014a000000b90b80941e19f1663e87c8b10004b0000ff49e0000000000000000000000000000000000000000000000000000000c9c00000460000971160000004aa00000000001441823602b246000000000003880004122b114000000005e2714001270000016c8000000016c18317eb84002e7000000001922ec000000002020011a32d1aa338718d716e2f0000006222152380010600072800000000001825c823113ae600000000125000000000ee2bc000000004364e171ae0148b940000000092cf62e25be6dc848006747386406426e6047f136000000002fe5fe8ed1d00000000000000000000000000000000022d0000000000061a8c8358c000076d303460d0d15a200000082c7315411a6a0000000009017a8002160000034c5f0d0983000000b2400000682b095d000424afc3da5e0002f4000000005b8789551be0000000000068800213000000000006803d470000000b0502203438af80000058e0010a800334000001523f47e4fc1f7000001529ef3dc0000000000000000000000000000002ba4642688000087c2232063e001283210a0b78002bd0000009400030eba974add000d40002c83e20004f2da36816c0017429c000ab0004327a90c2170000000010e1540016d8000f000000000000b149a000578624c413e3ba0ec1782e0300280580e00a02404006,
0x1000000b31990000000000000000000000000000000000000000000000000000000000000000000000000014800000000000000000002bb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003154a265c000000000000000000000000000000000000000000000000000000160196000000000000000000000000000000000000000000000000000000021000000000000000002ce00000165ab3000001662b259a001588005604005d0ea4b247d04000000260cf1b61a62c8690005e8264918ec2443b40000069c7692e9d7000000c318026aa490d19d000000000000000000000004e77d4ba9652aa514980058600000000000d2c000000000000028b512a180028850a00142000000000000000000000004b13a5410094f3f61b04989212024497a562f0ae0bb9b956ecbd5b2b500000000000000000a991121e4406e115484698ca8ae2d436c611f33fc000000000000004f9e83ce7955317d2f61a45a1065184c1468d051c0400033b09410ce89f54d23e009a744e69c8000004d0a454828f000001358160020ac0000000806c0100d55e00013271000a080000000000000000000000000005020000000000000140000000000000000009fc000000000013f000000000000004fa000000000000013e000000000000004f60000000000098d3d000000001320004f2000000000000013c00000000132a77000000000000009d8000000009993a800000001339dc4da9b93826f1700000000000000000087254000000000000000000000000000000000000000000008cd75a43000000208000000002485e1b20000002d00000000020042001140000000a41903e00000000000000000638361de000000001a8000000530fa8d400000286000001c80000000009a0ba1940000009c0000000002e0a0003340000001881407a000000002080000003307241c00000000000000001880d03b000000000a000000027027969000000001030000006881c572000000000189a80004704895c000001e4000000005386414e80049c0000000000000000000000000000000000000000000000193167000000d28003940004086119a0000007f4aa408000580e4ce4000005da15c3988b000ba0002f20000018e96b23800000000000000002fd41246c000fd2de0000031b0004fc003183a02bd998001e00006b2240b21c19c1720000004a06215ac700000000000000146226560000b60000000000037e328740000000016a800000c68711ae0002d4000000000000010a0000007e33712c9b18b09b39e584f5854000000000001ba000b68000000000000000000000000000000000000000000000000000116000000000000000006f4d18511ee764001cd0000000007e112000d00000004b4549a161455c000000000018f1733380017b0004be00000000000be40030728e0000000000000000000000761650000000000000017c17c0020a0000012608e2948f0e100059e00000000418ca400214000d0c000004943d0a480000000101000000000002d6000c3800000000000001fd5a000103b4a00e00c7b000000000eb0bb0000015a000272000c880000000000000000000000000000000000000000000000000000001aa398000002d35a49140005544072c00000548000000750c0001118000002b035175000000000000000010e90d62e00000185444950001b2000000000005dcd3c00000000000c99c70008789e0000007c1980000cc1e80000000000177845422c88001e92b4cac002fc00000000000000000000000001c5078000005f96e00000000062800000000f3000000000001ff0000016300001e0a89e8000000007d8e4000000440000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008848d1b83300000000000000000000000000000000000000000000000000000000000000000000000000035e484fe000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_Pw_3 : List Nat := [
0x131084c0d000e3c8418710b3200140199001203a181ee82661c0380c00a4e29a2754260680071e61ccb0849ed00a00cc800901d0c0f6c1327a01c060052714d13aa130340038f30e65841cee00d216a90849ee20e7b61899000401402aa365a3f99294393263e489010d80203585321a27a3d934012772962a22ec024ba9e171a366628d82e6780b89df7064ea5d8642de5fdc298e97a508bc8fa4f26353b98c4ea62d3998ab3a9e9ca90499a2ddc313997c34dbf14196c40dbd1409644fdbc189960408388ff1480980380c21e0069a275426068378f72f64bd59274f76d4dd69db75e99dd9a697769b5e42737709b1db26b7809c0001af6efc79089e20101b48086b0a72406bc7b26c1bc7b8006ee1c1c61753c2020368d50d614e430d68f6600378f7000ddc383822e67800406d1aa1ac29c8616d1ec7e86f1ee001bb8707045c4ef8080da4f8358539104023d9350de3dc003770e0e10b797f0749f42527b1389fd317874ec000382724e89d93c1791f40348598821261c8393d8244f08689e008014049dc0063e98706300e03087801a2e60c001afe3c8463d977268020358fc0da3564598290c3518f9846344ee1118683e2748600d20e4d08497f216614388ff7064ea5d86470c4e65f0d314809905aa1a32a8106a9fa36a79079eca3ea74378f77769b559274f76d4ddb26b0006bc872112ee024ee00d21a618839342125fc85985846610040050063ea8b9834200b507a7941a9e105a7700a4e29a27565a3f98f18262c605891376207ad870632ec024bca654260688780100e0338f9dc4f277d3b9e04ea785399e22ea4d8b99802e23f4b7935932a72450fc9042d63f0b48f83eebf1ea8f414c350080daa6cbd92f0de3dc003770e0de5bdb7f70ee52cea7a01a42cf4907268424bfc1b3d0020028031f4434f3d172fc01c0610f0020038f30f62e0110520c41e9e4069090ee41c9a4172fa020028031f4434f310b2f945cbd80701843c00800e3cc3d898044148353c1e58284cc0400520c034018fa21a7908597a2122ce8b9e300e03087801001c7987b1100882d3b82d422a6907a9941aa6105a9700084a9a2750749f42527b1389ccf12753c29dcf02793be9fd317874ec0003857f2f29942527c0745e004a7b0925dc217874ec9fd3117b25e0003816e2e05c8ba2724e89d93c71f3b8771589de55ea5956a95556a5154a9354ea48d729156a997ddb53f0e9d8002b24e8a43c3a760009fd3128ff0e9d80017b25ea3bc3a760001bc7b8173522c8d38d234a2c4d18d195c02c520041421484f816b84776df97955877155a755529d153a6255ea34d580f562a30d68cfe3c04959a8b35e4bfa90f7362991d5a6614698ddda6d76c9ad5aa65001e1d3b01734e3e4d28b13463465700b1480104f81f1420c8d4a8ab92a26dd13235e4bcd68cf35603f8f012ea43dd53a625529d0d8a6475699851a637809c1d9a69f76d4c007875569d40b9a51f068c68cae0162900209f0902844d9a951069d43dcb50d6d8989af25e6b4679ab01fc78097521eea9d311b14c8ead330a34c6f0938baf4cfeeda9800f0eaa53a00b95e2c05200434405c4f816142340d4a8534ea10d2a83b7ea0ada13035e4bcd68cf35603f8f012ea43ddd5a6614698cd8a6476c9add69dbf76d4c0078754e98940e284c4001e42735018a1310007889c93fe284c4001e12714fd8a1310007809c13ee284c4001dfa6f4f98a13100077a9b93de284c4001dda6d4f58a1310007709b13ce284c4001db26b4f18a13100076a9a93be284c4001d9a694ed8a1310007629a13ae284c4001d7a674e98a13100075a76cede284c4001d5a664e7eeda980056a995397bb6a6000d8a644e3eeda980014698d387bb6a6003142624df8893730e0538953680604ad08016274d9c780903a006dd935e293b7d487b86e4d4ea934f864d028933e1b4cd87532e1f4c988531e2b4c4003ddb53,
0x15805050193f405154a344a4020f0038373ee4ecfb03b054514007530240038f10b624c69a7b466b2d441c1f80144f55f93f0ce91ca814357c5043d45c1115585ec520bc514007530240038f10b634d3dac93a06e7dc038370bc0f500c5317912d5e800074d3da30382767d87d27929e9dd0027529de1d3b0000e09c8bc9f332042806a110cc4242610d13a41c2d5220cb0a82a41e0f2c983c31a043318204ba09b72c0edbf020e3c303830de1a80406d21324cffc871771f0843791bb6d46800200a014c6b2105f3041ab190312e409b150392d419b1106f2c40d80901d04cc610f003c7c07807052c3c1dcaf046f0938bb64d6ac93a06f1eeead333ad3b6ec5343b54d4ef5370001426ac3816f31c03486abc2165348490d20e4ce1290c83a1120c87082a7f800310628c619010e00a6340690b0864242610d13a41c2d4280bf0a82a41e0f20008731b64ec940193d4ee4355d90727a000874133180b92294c48652d2094a48eaeaae99baaa526a89480d40201b00747e7f43690907a019aa90b69a0ada48e06f2375a185b9820d65c81396a0ceda8d095e08c5000413e6281c9fc68a6681d82a4920563e10888e4ea2419989837e280de8b04289d00a27a51c9f9982827eca199728a003a9812e3e126589890de3dd5927477a9b9daa6a7629a1d69db75699851a630001c0bc27c4f65bc521ad31601c1e94606e179a81f369c12e5e05c97409e298bc8a8ae5dc26c76c9ac0003a2766b41c09f314020369090d61bdbc8dd704042daab8b7c0584f00414206e3e10890e2ec378f75649d1d69db76c9ac51a630001c0b78a4962624049793f45d55b97356c5c55a96f5685ec97f874ec000bb0704e6620051413f24fcfc13d3ee4ecfb0002845122393a014504fc93f3f04f4fb93b3ed1185d03600e0e46e5683cc9240a9450000ec153613ea0f45cf5319ed08121ac02e6bcc39a916469c7c9a51f068c584cd16f2b8059433e85dc211ab01ecb15980604a6c5323c84e6ead33000e3e2949c8fa4f26353b98c4ea62d3998a2f0026cea7a2ea784b797f2e6780b89df72a411c68d970c4e5c298e7064e9bf1416f4501bc1896ec2e0388ff95c02e581029644fe5b1039761925e94297c34e628d899a2dcbd92f7909cde02707769b5dc26c76c9add9a6975e99dd69db7569980017614a6bcc380d216620849870004388310c8269dc0b9ab0f0694511a71426a4501a313f3182ecc40412e8139b14c8f0938bc04e0ed93580035cc98d609f4ca0104f85c14208e5e9f395c16c51a637709b1d5a66000d0da80a435a7bc16a1156483d58a0d56082d5790601a434cb10b32a4248393a01450c6d9413284fc6d13d3e443c00945001d4c0971f55c00002a1248c8fcf582e48eab522aac486aad20aaa47eaa40024865b5a0f3145b0c511bf83669464edd9065649d1d9a690006b43689f4fb2dc6a805006648029ef63a6458d8d49124fa438d50d8020359e5a487c6912a841c0b5069e6416414049e42ec024bc8fa4f26353b98c4ea62d3998ab3a9e8ba9e12de5fcb99e02e277d089e272a411c68d970c4e5c298e7064e9bf1416f4501bc1896ec2e0388ff99a2de628d897c34e5e9429761925b1039644fe5810295c02c5202600e0310981a8264f6101f00de3dcbd92f7909cde02707769b5dc26c76c9add9a6975e99dd69db75699bddb535649d00071e20e6bcf3a7900a4f18b18161c18e410b58f414e8b97e001c7a093776fe5dd0520c41e1acf2a7800a4f18913761c18e3f0b48f414c350080da7968b97b00e030378f7000ddc3837b704e10bbf1e8250840420a41a79802803324014f7b1d322c6c6a48927d21c6ad2254f49153000704e10bb8068420210686d3ca020358fb0da3563e9eb90c351889e56344ee0a13383e168378f70001c1bcb822ee41c049e405a83cf3a0d3cc82cf22130340038f21021a7b952a0e05a0240720d2f882cbd413,
0x131843c00bab4cc0009f752078d58a1038485c79230034fe842901a66320610702d97204d06a0f1400128ea0e13e9958aa8035405cd6a7f34a5f8d193c34e60cd499276a9a851a633629900003a0708480193b6ab0660e9ae4148405232650405cd599e35a090d48b234e3e4d28f83462c0d8a64000d09871ae95ea04198a00092d00e09f4ca6a80b9ad4fe6a4c91a7306694bf1a3278ec5340a34c66c5320000740e09db5535cc998a8a45000105083513e62a6010b14698ddea6e0000e81c13b6aa290d6a7f05a8356620f5968456520b20a4180690d32c4248390b32a4e80513d182504d294500043c00a130340009f7520785081bf1e48c021209fd0144ecfe9413288f81713d4f45140024902a0009f752078d58a1037484919222403e20b92395248a4412190e48243d1f8db2849f49fa7b07a7c5ac0456b4399ab83f69a1b1a5944b281facb1a4b2615ac4893b0e515c60110d8022e402c0d618262819922301c701d64a1d2e5040a5a1ce638789264550702d64e15106868856130841e34221990591120e16a9106583c1e4010050120399183e61e0ec0380c42606a0998c21e0041d82a28a00124815ea604b8f84295e08e618316fe0dadd83270207ade830716052e38284f80e93d86b4f22493b8914e62413a88f5649d0378f77809c1e12714fe98bc3a7677e9bddaa6a7669a5d5a660005dc0231b69c284381ab4fc4512202e2800292188e48e835209a347e8309e86a2762feb007dac468a2f05006c01c1ca7c0760a8a28004920540075264cd31ab35b6b20f09f1424fa0289d8de2823949e88c8a22362d8a8000511a635627c5081ca7c00e0dc4403941717433c4e3420001d34a6b20f09fa7b01a42ca69072aa42427c1d08909c3480021cc898c10c00a7c889a4405d57cd023f3e51684624902a003a935606e9012124627a9e80513d2a850d0513f2a65043d13b17914104c5a33f14964800288d39ab3226980f4f88092e2224ba8be2de390b988b91e1ca45a0890a186419120d8020bc9f34e6620bd92f0de3dc003866fce29c006a2ec1c0c800d216640869ee21e0040071e61c420832103c60105087c13e09e5f0a797628051a637769b5db26b000290d499200827c100a107131450cb614c28d31bc04e0ecd3480014869cc180413e1745084e98e28a590a514698de127175e99c000a434a5f80209f04e2840dcbb13f2c0520a34c6ed935bad3b6000521a327805cd48a734e298d28a53462925f87c96e0e25984e96206c5000413e994d69ef6a251a2a2c863864a921f141c0b59385441a1a21584c840b1c8400d216641088664164448689d20e16a9106583c1e4d782621e0050981a68401a2395161e5ec04a070785492302e48a4412090f4864391f8db492057a9812362991dda6d7669a5d7a6775a76c51a635649d3ddb53000c6c5271e2866a80193800a0149e0031c601c0641331843c00d1727084c0d000e3c0218797b05a844c1a0f2fc834bda0b3c6001095172704e8a195188c2e81b007072372b41e66584e002005012038000068254d41d1444900f1b0343004c393c93a286b1a230ba8908181b007072372b41e6622b15961ed82ab108400d2166410886621a2748385aa441960f07961e38e0998c21e0041d82a28a00124815ea60480031be3c0f1b034368a00d3b8092e6154ba8e22de2ee4807190c1bcbd92f0005d8bc170706e343599c00827c138a533b2ec109aa338abd61dbe4ee28d31bb64d6000bb0a0e3cc398d27a2849193c2c255c670d6017356678d48b23462c0d38d234a2c4d798795c02c5200413e05955a05552813ddb53362991d5a6614698ddb26b0005d85071e61c9e8a1246b7c9dc0209f040294cecc50326a8ce0a34c6f0138000e3cc913d14248c5d8502ae4020203588a0da385c58146f61eee3828b6e26e3f0a391c224378f75649d1dfa6f75e99c005930e05c4509f90144f560943,
0x190655e3f9adb2e45aca95bb0c562c11ab64e6a592a1f62c565892db2de62e1515c85087a0da1882eb68bb8c70e22548600d8f658085ad92126cebf0e883e8758700e010658bc89c826630878010760a8a2800ea604b8f8496ee11ed98466f61eedb89b6fe0dadd83268616da583469a0ae5c8136ae088d601735e0985280b95e08cd28a5966138d18a496206cd599534e29a5b83835229e5f87c9860c5e12717809c0bd92f5649d1dfa6f362991dda6d7669a5d69db75e99fddb53756999daa6af0e9d80027c6361ad3d8a120c66c414851585c804d883645c44496f5b05dd6b97517cc602248f1152348dc8b235070a6d9218b640afd8e2bc42806b22156c810e31e3624344f52a0dd4a0d852635e840f19093fa01002b0f2f65e44e00701843c00f1f092e040f5bd060e1c28dc30a4e2436dc518ce2c0a5c705000ccd97b25eac93a3bf4deef5373bb4daed5357874ec0013e31b0d69ec509060106596b2464f553d6aa411831290da4311c4f0055600fa4eccb03600e0e53e13f4f6d601ccc40580f4035c902311c9d38d0e250c8c94135d2442a9720125d44096f2ba5dd0d0715a85c451c8f11520473c7f35b64862d84359608d5b220d2c503831218909827c1821b0583b9791380ec15145001d4c0971f092dec3ddb7136df420db9186e2c0a5c7050d0c2db4b068d3415cb9026d1c613570446b00b9af04c29405caf04669452cb309c68c524b10366acca9a714d2dc1c1a914f2fc3e4c3062f01382b24e85ec97bbf4de6c5323bb4daecd34bad3b6ebd33fbb6a6ead333b54d4ec5347874ec0013e31b0d69ec508052127f416a0d0d082c5990801a844d520f5a6434ae10b2314bd6942b5a243c00a130340038f106010015931384fa4fd3db58073310165c9022d683138d0af318205952b772c0eb250e8e3c4052d0e765c8b20e05ac9c2a20d0d10ac261083c60f4032110cc82c88c47274024075220ca50c9c30f1c684c0d41331843c0083b05451400753025c7c24b430b6d2c1a34d0572e409b570446b00b9af04c29405caf04669452cb309c68c524b10366acca9a714d2dc1c1a914f2fc3e4c3062f01382b24e8f0938bbf4de6c5323bb4daecd34bad3b6ebd33fbb6a6ead333b54d40018d86b4f628483003336075c7880b94102cb91698e1e193854856130841e34221988385aa441960f0790040140298d0120399082f6320618a81c6220dd8783b00e0320998c21e0078f84995e08e5881b96a0ce5c8139820d5592747849c5dea6e76a9a9d8a6875a76dd5a66000c6c35a7b1426acca9e34221988484c20e16a910658541520f07964c1e00100598c1000298d01203ae595a6420bd8c81862a0718883761e0ed5821935405cd69956b61422f8bf00e033a981282663087801e3e124d78263464f0d297e34e60cd499295e08e5881b96a0ce5c8139820d5e1271362991dea6e76a9a9d8a6875a76dd5a665649d3ddb530009f18d8700d65e13d8a41420dc9d99601a42c8c10d4304250b90742d0acd4c1a2b20200280327ac90555600fac5cac35807361cabcc405920845dc9022014c6972012e34ce315350c456831922ec850ab2622c5c44a1751c4918f8d96101248304860de904a538e03a914a6243296e080855129153567dca081574cdd552936f826b491c0d14cd16f31731c31355216d3415cbb0965dc3580701843c00f53025c7c24cb10372d419cb90273041ab7f06d6ec1944c1bf1406f4582144fd0a4483320f56734b42713d09143422d3c2f453178d5cab45b34ed6c2845f17ef01382b24e85ec97bc24e2ed935bb34d2ef5373b54d4ec5343ad3b7e1d3b0004f8c6c3806b2f09ec520a106e4ecd69950a8c99410a50172bd40a1159a82c829af3cf0ac3fc1c2ab0605490601ad50cd90d32c4248390b32b1608513a0145048a55c298910f893d4f4904fe80901cc3c71b431740d80383b05511c9d14500084c0d413,
0x1286464a09ae28a003a98030760093a9b86b00e6620206b8bae642ea6960d25b90669a0ae5c83c13c0105280b95e09050832b740d9bf11290422ede01e7001864208277e9bd592744fe989daa6a7669a451a63756999e22727809c3c3a760009e9a11780da9c8b9a7635a9f0528092ea4d8b99802de4d4bd92f0005d8bc1708f6290049752445bc761731d65c49097b25e000bc1764e89d9392780e22702845f0d4d683103600e4f0054c60800f40313b3ed72c0ec472740e53e38f0c050cdb9412404fcb2c931285c00497517d22c8d58e2bcc7910c231a45cc5896f316d3825a7d12d2e826b57044d1c6134d056d0c2ddbf0201c44a9ac02ee0c2c47b2c06bc1358b2c90789db870a26a4539a714c694529a3148ddc239ab07629405b1b32d30c18dc30a52fc3e4b90272dc1c4b309d2c40ddb308d2bc118a01f65e44e03b054514007530255f87430e01d04cc610f003c7c249771a2f0938ab24e85ec97bb64d66c5327bb6a6ead333bf4deeed36bb54d4ecd34baf4ceeb4edf874ec0013d8090d64c00690b5d2425741070b44344e80021d07e118d23ee4ecfb03600e0e53e13f4f642806b580724250bcc4059068ac83d00d72408b172b111c9d38d0e361cab9432332442ac821160ec15145001d4c0937f06d6ec191070b44344ec1e276d2c1a34d0572e409b47184d5c114c30629f44b3430b75f87434e0972e826dbf020e0c2c58b2c8c6ccb1ac02e6bc130a501669452cb309c68c524b10366ac1dcaf046c380741331843c00f1f09269c534b70706a453cbf0f82807d9771a25e44e3c04e0ac93a1b14c8eed36f874ececd34bab4cceb4edbaf4cfeeda9bb64d6efd37bb54d40013d8090d65cc588092e68a8b8a2691cb9e410b57148a5bf11db8c322dd11f6ac8a1a519356025cd60173522c8d18b034a2c4d38d23563a4d798798489e5b10395c02c5200413e05955a05552812df810706160b7a162ea7f6c593176c9ac51a63756999d9a6977e9bcd8a645649d0bd92f000024bc1760d62807d91e0e01afc3a760009ec049771a23a9a102456025cd601734a3e0d49b5346344d38d23563a4d798795c02c5200413e121569795564c953930b96076df163b76476da961b66471c786070488dbf8b56f23edbb853926252430b690689a3e9b68f63f4b80092de858ba9fd2e6654d8a6475699851a637849c5592742f64bc0017801362c358a02ec4c475342048ac04b9ac02e68c581a71a4694589ab1d26bcc3cae0166a4da8a4008ab4ee89f02caac992a926370cda5bf0216ec8edb72c56cc8e3871f8e0c37b7f16adec5a3770a722d7348717720d72c7f5c91ec9a9b14c8ead330a34c6ed935ab24e80000486b1405d8b7a161d4d08122b012e6b00b9a916469c691a516268c689ab1d26bcc3cae0162900209f02caac992a9262a9c985bf0216ec8edb72c56d4b0db3238e0c37b7f16adec5a3791f6ddc29c871c520d71c7f5c51f570c7b26c6c5323ab4cc28d31bb64d6ac93a0000121ac501762ea7f512b52448ac04b9ac02e69c7c9a936a694589a31a26ac749af30f2f869cae0162900209f03eab4bcaa9262a9c985c902370cda5be2c76dcb15b52c2e3438b871f8e0911b7b168de47dc910ab22d704861ad1fd6fc7d5bc6c5323bb4daead330a34c6f01382b24e800004d8b0d6280bb17332a024ba8be2e622cb89f991646a41957b24316c715eb0c5619122263c8858b15984eb7611adc836858b798b20c66d3e89668616cbb8c70e2254d60178f6580d782670e144d48a76fe0d8d38a634a294d18a46ee11c5280b356656e185297e1f2dd83296e0e25984e96206ed984695e08cbc89cafc3a18700e82663087801e3e124bd92f362993ddb535649d1d5a667769b5d9a6975e99dd69dbf0e9d80027b012c6c358a132c9f49fa7b07a01a2393a6b4189ac039286882630409880b0ba009b96076e48112e622cb88a371e201c6857,
0x182e3118994d2ec024b993b2ea4d8b88942de7fe491a40d8020bc84a0e24d4358804f68dacb8e66b6141208c18be1a89e00a2821e89d8bc8a41781e80688e4e8a2800ea600c1d8022862c5c1010b7c059c701db941218797b008014048a56381665e05c0064f5920199880818d02197409c8780100e0338f80f4ea8d53c923b266e55927476a9a8bd92f0de3dfc3a7676c9ade02707709b1e1271000d084f9ab64ed589f0374fa9c93b34f2ae1edbd0e1b6e5a23f21a9643295927475e99c0009f3561b4bbb1329a1a61304f6465ac840a648c9ea0e8444862398c818ac01f65c83c6b0116de01eb281f9c006192215642082718046e401fe3e03eaf9a08b4231daa6a5649d1e0270001d484f9ab010015ab0374fa4f52006d2e64ecf190909e41c93a1135f09c34c2521949cd8b2307cc8417b1f37b30c1ecc11dd2fd1a5c602971036dc20a2e28393882d4e190448e1032309348a17dc7c07bbf4deef5373bb4daac93a00013e6ad870050da5d49b2332f04ca438ae000e0d392764e89e1a7a7a0e24d40513d4585043d13b17918115c520bcd717b34e19650c58945001d4c0183b0056f80b5cc464f11393b64d6001a109f27c0dd5889c1a49f44e2b110ad557ad55292d644403600e0e446a4315a904b4a3f1b517918c5d0cf1657a4501e09240a83d00d11c9d145001d4c0183b00450c58dc803e0100280914ac702ccbc0b800c9eb24032c9932b1a04243c00807019c7c079aa02e6bc130a50c8694514c60ba68c4f9a7143310101a91412e8139b14c8ed935bc04e0f0938ab24e9eeda9bb84d8001a11ac13ed309f8fa1f41c579a7929e9dd0027529c9ccfd178433e1d3b000ea46b15827c1a478d0886e20e2a484877a562ae0c87082e3119183e62a071898ca9860f65a8759665a2e3014b70106db07b7141c9be0c96f4386470899003b63f0a32e0024ba8e22ee210b78e42e6156430ef90a1864807e0d8020389322f24c6c58836b46f1a78bdac4bcaab9257020792202eb7a0f1239179700618c0d20d615d3d9ba4f28b53aa2e4ee59d39a30b2a116c49bb704042df016718046e401f71c076e50486480666202061e5ef8f80f77e9bdd8a6875e99d592742f64bc378f776a9a9e02707849c5db26b0009204f9ab010015a645f47c901210376b1551aa27d138270bb8980009c93b2744f09e8bc07126459a4922f0e012bc3a76000e3d3eb5b2f24c578c8d5e01c0251781f6e2436b8b029714775c707b30017b7d082c810e5b90eb4a0d84c207d2d00e21005ac8834b140e08343442609f0608690814c83cd320b5df4857741d088e3008dc803e84c0d71f01e9ecdd324033310107874ecac93a3bd4dcefd37bb14d0f013800013e6ac040056a89f6ca2724ecc606909c2ee260380080da3493aa2e4f28b4358570de3dc0038db289c93b27a62adf1c51781f6206478722e8024bb9242e23b4b795d902324b98559201f8bd92f000e36ca3156f8e28bc06d1a4279081e32180348780161e5ec839552165340071e011070840a601a41cf8109366434ae10b23108576c1f43b0acd480064ec6d8e90e0122953d93e14ed5c1fd930ace2c5327c14ad3415b4b068d601ccb90792dc834c4040278020a50172bc1203d00d11c9d143162514007530060ec0148f4556f00f3800c3210410a10656e81b37e22520845bb54d4ecd34bc04e028d31bab4ccac93a0004f4d08bc06d4e45cd3b1ad1a25ed8715101281e230060785492302e48a4412190e48243d1f8dbe3e7d124815ea600c1d802000d08a18b10145043d13d0d51482f45e0a00d80393b3140f4030394f911c9d145001d4c0183b004d3825cba04ed68314c60baf0938bb64d6001a11ad13ed31ab13e28429c1135637330c1ed925d97180a3bf4deac93a0000db238d689f4fae2c5322c8c08ac9e00a06c01c9d98a0729f1ab8229860f6e301427e9edc505607a01ac912388e4e93c03a,
0x10333101031a0432e81390f00201c0671f01e1bc7bab24e8ed5357874eced935bc04e0ee1363c84e6001a109f356c9dab34d4fa41c5693e0149081723f3d64ec83a472d6c8834c2609e9240a83d00d11c9d145001d4c0183b00450c58a130349051ea45226001a171e00b5789e140212564653121892ccb44160ef6d83d90829ade87086c0101ac3016f21124c4a47e1471f4db38e03b728243af4ceac93a06f1eef093880013e6ac040050e05e0b890d0e0c540e41821b2d43a90814d6e020c1d088df064b19031200aecb90785b804dbc03c5d49b3801261b00406b338e08085be02ce3008dc803ec3cbdf1f01eec5342b24e8ed53517b25e1bc7bbc04e0ed93580013e6ac04005b121c0bc1762e45c0ab8092f24acb79002ee350b98d69323c64496e90e2b8ba9222e2484bd92f000e0dc2b956369d13c3610e24ec6b1720125bc7617713121c571752445c4908700101b449b8103d6f41e1792632e00c35a3781ac2ba7b3749cd82318607588e159508b6058124605cd644434540c90c56a3f1b517918c5d0cf1250a13e2b2d80b6464264504b693d2a89151e241603140e0d544760f40344727451400143162e08085be02ce3008dc803ee380edca0915a0f332c25533094a4902bd4c0183b0040100280914ac702ccbc0b800c9eb240333101031a0432e81390f00201c0671f01e9d4e027937f6203617b25e1bc7bab24e8ed5353b64d6f01383b84d8f2139bc24e2001a109f356c9dab34d4fa0dc5e1882ee4d53913b0d8020bc84a0e255c358584f68dd3bb00b1620ec3aff69e179a5a138a62f227a12274028a18b128a003a9803076009c1010b7c0598d02197409c378f7f0e9d9db26b5649d00034213e6ac040056ac9f6c4837278501b093e2b2024bc92b2de400bb8982e63ae4c8f19125b8ba9222e2485c2076b80265ca087ba02193a9c04f26fcbd92f5649d1e42737709b00009fb12d853b27a0e255c0513f5fc4ed1c943162514007530060ec0113d2a8504b6800685146321320145057e93d4744ed1cc652d8d8495c991e21c02517827762c41b4f2ae9dcb3a73461624dda7c1a4ac44e03600e0e53e13f1f40f40344727451400143162e5043dd010d5a0f332c25533094a4902bd4c0183b0040100280914ac702ccbc0b800c9eb24032c9932b1a04243c00807019c7c079aa02e6bc130a50c8694514c60ba68c4f9a7143310101a91412e813f874ec6c5323b64d6f01383c24e2ac93a7bb6a6ee1363c84e6001a11ac13ed59a60fb351544a424620f1306f93a0144f4ac9412b0d4d1c58f5f8e1c28dc34692f8deb1e363498d7a1005a83cf651f5f6c5d7d4b720d6e81b37e22490c474821175803e972012d6022b492505c451d941f7614df47f1c2e2c0a37d082dec3ddc707b6e43adb72d13081f4b40392c8653220d2c50383121888343420b16709827c1821b0583b90829a5dc9a96f1765d49b4861de1b00407126450c58945001d4c0183b004e3008dc803e84c0d30f2f7c7c07a7546a9e491d933729ed1bb1a0432e81386b0b0e08085be02cac93a3bb4daecd3497b25eefd37bb14d0ebd3386f1eeed935bc04e0001a109f35602002b5627c0dd3ea724ed628bc13b2769046083d00d11c9d145001d4c0183b00450c5880068427cd580800ad581ba7d0da5cc9e9595f29181755b5f09148a24134a8fcca4565ee9240a83d00d11c9d145001d4c0183b00450c588006840dd2131f6a4504ac1e34221b8838a9a562ae0c8706460f98a81c9860f65a875b8c052dc0417141c9be0c991c226400ed2e0024b988290a185c081eb7a0f25c0186301120e0a62ea4d98797be3e03cbb93577e9bdd8a685649d0bd92f76a9a80009f356020029780da5b88414d03ce0030dbd079210424b8030c602241c14c4243bc17188c4ca6f1f01eac93a3b54d40004f9ab0100143697726a079c0061b7a0f2420849700618c04483829884877,
0x102e6bc131a514469c508a50c86a4501a313f3182ecc40412f02e4ba04e0f403447274514007530060ec01143162ef5373b14d0efd37bb54d46c5327bb6a6ac93a3b64d6f0938bc04e0ee1360006846b04f8c40145051f93d1e84ec6fc592e51347983800e0dc7593f1f4d343635547cd24945891596448dd851cf2104248c3892009234e1065d8ce58a0b01a80406d29a5bcc497121a1c46e3890dadf420dc51dd6e43acc005f2d00e4b006ec80863140e0c40ff42424f06054c14266418f1a110dd4ac55a7b622c8c911791889dcb7a732e16481f83d00d11c9d14500050c58b820216f80b3840ed7004cb8c0237200fb8e03b7282439410f740435683cccb0954cc2529240af530060ec0130f2f6d58acb8103d6f41e4b8030c602241c14c4246a00400a02452b1c0b32f02e00327ac900cb264cac681090f00201c0671f01e6a80b9af04c294321a51453182e9a313e69c50cc40406a4504ba04e1bc7bab24e8ef5373b14d0ed5351b14c8ed935bc04e0f0938fbb6a6ee1363c84e6001a11ac13e9f47600a2821e89d9a78a41789e8fb8b4558a18b128a003a9803076009399704ee5bec903f000d09c1b8f72ac9eb4b574fa1b1a793e06e3ac049751ae5c45b1771305cc7596f1d92446648715ce08085be02ce3008dc803e5ec97ab24e8f01383b64d60004fa724ec5e13d0711b84ca3296c8a07041b007698c401c8dc9085c5b093b0e01293c94f4ea5381e80688e4e8a2800ea600c1d8022862c7c3a76000d09c1b8572ac6eb4b804fa5e46213b0e01293c94f4ea538bc1226c03701c00706e41c36856b240fd3e0d2562321c5814b8e0f66103e6441a5890c484c13e0b07707a01a2393a28a000a18b1704042df0167081dae0099718046e401f71c076e504872821ee8086ad07999612a9984a524815ea600c1d802008014048a56381665e05c0064f59201964c9958d02121e0040380ce3e03cd501735e0985286434a28a6305d34627cd38a1988080d48a097409dab159f0e9d95927477e9bcd8a6476c9ade02707849c7ddb537709b1e4273000d08d609f212350049751ae5dc6a17116c5cc7596f1d92446648715c1c090b820216f80b38c0237200fb1a0432e813a732e09dcb797b25eed935ab24e8f013800013e6ac0400564764cbc12238723c451763381a80417121ae08085be02ce3008dc803e1b42b38b02971c1ecc207c1bc7bab24e8efd37bc04e0ed93580013e6ac0400564764cbc070242024ba8d72e2484bb8982e63acb78ec922330bc9310e0021ad1bc0d61613d9ab4eac3eb11c2b1620ec1b0e48c0b9a785e68ec35229144826962f30c8a61ea25a032800289e8fb486c2d1fb0a27e54c9d9a7abcc262d1564920541e80688e4e8a2800ea600c1d8022862c5399704ee5bec903f2f64bc378f7000d09c1b8d71ee5593d696aec4d3e86c06e41c049792565c45b1771305cc7596f1d926478c8715c5d4910700101ac4027b46c9e5845971cd63d83b602d8d6c2835360d1911d45f0d515d8297b25e1bc7b800706e3dcab27ad29f5392760d80dc9e8fb0cf1704413e1380d8038391784205341d088c640c4b90796f07935810aac06927d20ed307d83d00d11c9d145001d4c0183b00450c58dc803e0100280914ac702ccbc0b800c9eb24032c9932b1a04243c00807019c7c079aa02e6bc130a50c8694514c60ba68c4f9a7143310101a91412e813bb54d46c5323b64d6f01383c24e2ac93a7bb6a6ee1360006846b04fb562b2564a08e527a232af92c8b62a000342e3c015ab1090722f0424851585d8ce06a0101b449b8103d6f41e4b8030c602241c14c424ac97121a5e4250712765047293d118d806e55f25916c5403800e0dc5e27937e9d4e05880d80f40344727451400143162e08085be02ce103b5c0132e3008dc803ee5043dd010d5a0f332c25533094a4902bd4c0183b0040100280914ac702ccbc0b800c9eb24,
0x188e4e8a2800ea600c1d8022862c400342648d65adb5627cd341b8d44fa4fd3db5808ad68735940fd658d249118124c8a9760125e42534b2885d4409711461c4b89731045bc7235707ed343658728b23c3947f1c321430d930ad6244983d00d11c9d14500050c58b7b0f76dc4db7f06d6ec1938103d6f41838b02971c1438e03b728204c70f0e3008dc80593140cb250e94b439a0e05a8443752b2e909827b2307d30c18a0b166834341081610ac512130340080280901cc3c1dcaf04704cc600531ac8417cc106a43c00b1106f2c40db190312e409b150392d419807019c7c078a00082944e1aa1426bc5057f12c9f0692b102fd4c0183b00427c6217b25fe1d3b2b24e8f01380a34c6ec5343b54d4eb4edbbd4dcead333bf4def0938bb34d2ebd338006846b19306d1640b5089b041a83e94b16a3a839079a6416416121278302a690a1020c0360e0a621e0050981a2164608695c001c798a31864002001c2a2102c0d52103c74bd2210909841c3f800e3cc3801b268562880690909842c21c2a3970a0e50082f6c9c96b25286c3831c9339324480c7a62a434f706c010844f106b3d441cf390f002e3d21b8d1b2dd85c71f2725d8c3cc74853146c4ae0161c47f8a404c1bc7bbc24e2f01383ab4cdeeda9ab24e8002bf1af140284d58d435e7784f8c4f76d4c00342358ac40b8173522c8d38f934a3e0d18b095c02c520a0756998d8a640006b0d71aa14205cd499234e60cd297e3464f0d8a640006b0d71aa1482800513d0d44ec5fc5e0a050520b5a2b49093fdca08091c50cc70f0c9c2a42b1404fc5103600e0e44f80200a014c680901cd5c6432105ed3479319030d2c8fb15038c441bb0f07771c144c106b6f4184b90276ec194b50672c40dcaf046280020a513904cc610f00201c0671f01e0f403447274514007530060ec01143162f0938bbf4deef5373b54d4ecd34bb14d0eb4edbab4cc28d31800684279589ab1a8215ac9f8b900b1a81c869c32e62819b8071edf04d64a17e5e8599760861484363a7198d865214036929c5a461988697342078e0e0a62121308387f62632a5984e68e902db89b0040140480e61e0ee578238266300298d6420be6083521e0058883796206d8c81897204d8a81c96a0cc0380ce3e03de02707709b1db26b7629a1daa6a75a76ddea6e756999d7a67000ac4d58a10710ac501732180360e0a62121308387f854151930a148c2808584385017d920199880b2e48856b29ec010050120398783b95e08e0998c00a6359082f9820d4878016220de5881b6320625c81362a0725a83300e0338f80f06c01c1c89f6ae322e382869a3cade83069647edd83207a01a2393a28a003a9803076008a18b17809c1d9a6976a9a9dfa6f7629a1d69db77a9b9d5a66000d09589ab1424fc5115a6b668ae5040ac6836638787849c4002b13562841ba4764c2843420c05a42006a110cc82c889070b548832c1e0f2c6810cba09b6fc65b4f17b55c92a4405c4358a24902a84c0d03600e0e44fb5719171c1434d1e56f41823f1b4904b4a4315a83c39d2c0e842c21c280bec900ccc405972442b594f60f4034472745140075300650c58b4b23f6ec1903b0040080280901cc3c1dcaf04704cc600531ac8417cc106a43c00b1106f2c40db190312e409b150392d419807019c7c07bb64d6ec5343b54d4eb4edbbd4dcead333c04e0ecd34bbf4de001a12b13562849fa461406849f27c89e82ca18b128a003a980307600800342694d31ab03913e5ed8719e0123a65700be3e03dd5a660006ac5289c0145051f93d1e9164b944d1e6d5589b49625714775b90eb30017cb4038c80863140e109093c18152418f193b1bc8443745111b4ac5583800ec8c1f03713930c1e93f1f57186434d1e4ac06927d1d96f41e4b8030c602241c14c4246a3562b201002b0f2f60245280327a43c00807018c900cb1c0b2c6810f1f01ec99329aa,
0x19023263e9098f6739ab8227121b5a58346fa105bc8dd6ee11e61831b8a31a5b838b7230eda8d0b661181e80688e4e8a2800ea600c1d8022862c4d60a300e0320998c21e0078f8425649d1dfa6f77a9b9d9a697629a1d69db756998003422eec9036b4c630d645081713e0e0fc35048ed3841b5808ad2ca2347490d5c1fb4d0d96318d58a1df6503f58728b60d8cd930ad6244986c0101ac37c892eb2446048719a5d86a071144e3008dc80593140cb840ece08083250bf700e3dbe09b0a421cbd0b32ec1090a01ac74e331b0ca4344f52538b48c332103c6424261070ff0a82a3261640080280531a0240738b028c8417b8103cc640c37f06cc540e37b0f6c4c6531106ec3c1ddc70513041adbd0612e409dbb0652d419db71372cc274b10372bc11c133182800210f00201c060a5139c7c079aa1426bc5057f12c9f0692b102e27c627530060ec0106f1eeac93a3c04e0ee1363b64d6efd37bbd4dced5353b34d2ec5343af4ceeb4edbab4cc28d318006846b0518aa48c0bab01cc4862b62e86727c029229132823952094a47ec609e8f427637eaf92c8b62a2a8a4989a3cc1c1f86924a1a3a486ae0fec28e7b066b5a824769c20dac045b267e6400ed8fc28ec6317b14162ca0572e0670351904920541e80688e4e8a28002862c5898ca966139bd87bb6e26dbe841b7230dbf836b760c9c081eb7a0c1c3851b86149c5814b8e0a1c1010b7c1365d821636196918667081dae01c797a1658e9c6a4a715c6011b900b26281964a17e148432140348689e42078c8484c20e1fe1505464c2c8010050120398783b95e08e0998c00a6359082f9820d4878016220de5881b6320625c81362a0725a83300e0338f80f1400105289c354284d78a0afe2584f8c42f2128388a24f834958817ea600c1d802f0e9d9592747809c051a637629a1daa6a75a76ddea6e756999dc26c76c9addfa6f7769b5d9a6975e99c003423585d86a0a42f2734bba462e29163d0959085c6488cc6ee11ed984670207ade830718046e402c98a0659285f85210c8500d21a279081e32121308387f854151930b20040140480e61e0ee578238266300298d6420be6083521e0058883796206d8c81897204d8a81c96a0cc0380ce3e03c5000414a270d50a135e282bf8964f834958817ea600c1d80213e311592747809c051a637629a1daa6a75a76ddea6e756998003423581c4510a42f2734bba462e29163d0959085c6488cc0e0351c6011b900b26281964a1d29687341c0b50886ea565d1068684162ce1304f2102c2158a2426069bb847b66119c081eb7a0c19183e9860c4010050120398783b95e08e0998c00a6359082f9820d4878016220de5881b6320625c81362a0725a8331400105289c13e3100380ce3e03cd50a135e282bf8964f834958817ea600c1d8025649d1e02707629a051a6376a9a9d69db77a9b9d5a6677e9bc00342358c985902e48e2a922913ac0732af92c07001c1b8884862b52096947e36a2e86727c371ab83f6aa8fac988ab2246e47081918498ba0096b4398b88946b0114bb8c02e6156cb080924182ca0579201c4350082de638bc84a4920541e80688e4e8a28002862c5c486db8a319c5814b8e0a1c701db9410263878718046e402c98a06592874a5a1cd0702d4221ba9597484c13d9183e9860c5058b341a1a0840b08562890981a0040140480e61e0ee578238266300298d6420be6083521e0058883796206d8c81897204d8a81c96a0cc0380ce3e03c5000414a270d50a135e282bf8964f834958817ea600c1d80213e310368b22f64bc378f7f0e9d9592747809c051a637629a1daa6a75a76ddea6e756999dfa6f7849c400342358c98380d40144ec851411ca4f4464592e516c5403800e0dc6a34c4fa0f403447274514007530060ec01143162001a1326648d65adb546ac4f86e1f148a8f1209a348e2a92188eaa88eeb11a2ac01f41e806,
0x107a01a2393a28a003a9803076008a18b114a02e5782435828d5927477e9bc378f776a9a9e027014698d3fa62f0e9d9d5a66000d083838d2ee1ed3db5808a4f84b5940ae1a80406d0cce2c0a3890dad2c1a37d082de46eb7708f71c145c518d2dc1c5b91876d4685b308c2800209f136c903d83d00d11c9d145001d4c0183b00450c588a50172bc121ac1469f01d2791249ec35a7511e9dc48a731201bc7bab24e8efd37bbd4dcecd34bb14d0eb4edbab4cc28d31a7f4c5e1d3b0006841c1c69777001a0069070fe434b9c2a161070531090ca42c21a0f0e70a02fd2c0e80080280531a02407323386c84e2315248c452530f18ec644248f0e5234b54811931f484c7b39d2143080701904cc610f003c7c210002eee0192b766f0df1c438a0da1983721005b4acba20d0d082c59c2609e84c0d000e3cc880400341c424328684180b48400d4221990591121a2748385aa441960f07921e0050981a001c780400341c4298d81703ae3c405ca08165c734c70c4d6c2845f0d44f0051410f51482f13b3ecd380bb471852cc2703600e0e44fb4b0692dc1c35704530c18b4d0572e4099ac1460f403447274514007530060ec01143162ac93a3c24e2ed5353bf4deecd34baf4ce001a127d1424f835896020e0c2c5be09b62c41cbb096ac93a3b64d6000d6a7d1421ada7017014504b693d1f7140e083600e4ecc50391784205341d08801002d683cc00c9e80914ac644232c49cc988ab1c2eac6866c8515926126c920c1220e7c860de1a80406d1276203634c14e4fc4b35702ee5043b8e03ae103b382021740435ca0917004cdbe02c9240a83d00d11c9d145001d4c0183b00450c589ac14601c0610f003c7c2127c0749e44927b0d69d447a771229cc4806f1eeac93a3c84e6f0938bb84d8ed935a7f4c5e1d3b0006841c0bbb8064a27c4d8a683a110848bc0080140193d0122958c88464c4558e175634336428ac924182441cf90c1bec406c0d4021a608d0da3541c00796c0d01b8886949ee2e8678a03c01e80688e4e8a2800ea600c1d8022862c40380c21e0078f8424f80e93c8924f61ad3a88f4ee24539890704042df0167081dae00996b00e66202035828dc701db94121ab8170de3dd592747849c5e02707709b1db26b4fe98bc3a76000d0838177700c944f93f12c01c1b9560722362d9538a03c09f09b692259a686c900492c48ac6281c2420848302a58c1f220c78c86a4f21213d0886e84e1a6958ab0080158797bad07980193d012295919c3658939931156385d58d0cd91e22a4c24d924182441cf90c1bc350080da159c5814b8e0f6c903f9840892481507a01a2393a28a003a9803076008a18b135828c0380c21e0078f8424f80e93c8924f61ad3a88f4ee24539890704042df0167081dae009971c076e504872821ee80860de3dd5927477e9bde42737849c5dc26c76c9ad3fa62f0e9d8003420e05ddc032513ed5c0b81748e45d2194b47e9309d8deaaa92e2888d07001c1b8eb07a01a2393a28a003a9803076008a18b169c12e5d027704042df01671c076e504872821ee80860da159c5814b8e0f66102235828ec903f5649d1dfa6f7909cde127176c9ac003424fa27dabb27ad2c65a634827c26c20b7c1cf6e43ad842512d0702b24e8ec53400035a9f44f86b902d244b1144880b8a000a4825289e8f4aa2926268f34920541e80688e4e8a2800ea600c1d8022862c40034227c0e49d23e484919a4017028e282b5c707b6481fcc2044d585393f4f6d2c1a4b71aa278020a102ed6022b19108d34365940fd21430d891261b00406b0e32446003d00d11c9d145001d4c0183b00450c588a50172bc121ac1469f01d2791249ec35a7511e9dc48a73120ac93a3bf4de28d3186f1ee9fd317874ecead330006841c1c6977700c903da7f48e2a92188e0040140298dac01f40480e6427101b00762a49188a4a61e31e4696a07227c9fa7b,
0x125eed935ab24e8ecd34bab4cc28d3186f1eeefd37bb54d4ebd338006841c1c693c0e0480a000a4fa2589f8702762fe2f0506b418a63040b96075c78609262501b00707227da682b97204dab8229860c5a583496e0e0d60a307a01a2393a28a003a9803076008a18b17849c5592747669a5dfa6f76a9a8003422f01aeca8a12785c4468454f8595aca7b07a01a2393a28a003a9803076008a18b1000d08bc5956945c49f87064d25192970338e4192382021731195be02cac93a3c44e4ed93580071a5d8bc06b13e1a00b90b08683c39c280bf4b03a00200a0144db19364c68b227a07562877a7925c9d4bbc871c40244217401243c008070185c4b2b24154c8cb5f1f3a09f43624605d580e634c11a90c56a3f1b517433c501e04f80513b11091489a4147a50472d5f25916c540380e04f434357044d601cb8202130c1ecc40416f80b09e008284145c6028e283948e0ca5cc4116f1c89dcb3c850c362449b8103d6f44ea4902a0f403447274514007530060ec0114316229405caf0486b0519793e69ccc41770f69fd317874ec5ec97ab24e8efd37bc04e0ed9358a34c6ead330006841c1c686d14e024ba9262e23b64696a902325c486d6fa106e28eeb721d66010b968381aa1726903ce2c10a89837cbd92f5649d1dea6e7629a0001ad2ec5e03696e2e427c1c93b1100289f8672821ea2e0888a41781b0072766281e80688e4e8a2800ea600c1d8022862c5a704b97409dac0399880804f0041420a05280b95e090d60a327a1a1e027075699851a6377e9bddb26b000d0ae38380e001c1c8a806e1422f86a8b42301e80688e4e8a2800ea600c1d8022862c5ad06298c175ab8229860f44f0041420a05280b95e090d60a377e9bdd5a6614698de1271000d0ae393d0d0024ba8812e2224b78e42e6208bd92f0005d8bc48491c194038370a00e43845f0d44f00513b0ca504169751025c444a7d07f23c395930ace2c0a5c707b3081135614e4fc3434d056d68314b90793182e89e0082841803d00d11c9d145001d4c0183b00450c588a50172bc121ac1465e4f9a733105dc3dab24e8efd37bb54d4f09388a34c6ead330006841c1c686db7a274468383151406f03b004d3415cb9078278020a106029405caf0486b051bb54d4ead330a34c6001a15bd2761940497335c5bcfd97b25e003a91762f09f0b81742820b482a0a05a41806a116468359110d4a042432d2064291c8b90b08683c39b181450a02fd2c0e800802805160c3cbd809108c844eb1535884c0d10f00201c0658537cc90adb2318bc7c24b7d0829e868d940fd6e43aa772ed2442acb41c05c804b481e65bca3a411831307a03d00d11c9d145001d4c0183b0045e4f9a733105dc3da7d07f64c2b1711125d440c8f0e4e2c0a5c707b3081135614e4fc341431628fd2624329755525b4d0572e41e09e008284180a50172bc121ac146ac93a3b14d1e1d3b17b25eed5353ab4cc28d31bbf4de001a107071a1b6de83927a1c0f190715242427a110dd064384270d34ac55800e3cc898a30e00a2c00690b6404350f10963e41d8f4264450a50f800644c94870091080380408461e38e0998c21e0040071e644c958a32063000c5102e48e8552294cabac75aa90b9823bae206d710c72c815f492057a9803076008d60a377a9b959274000d083689f0728f9212404f6c844ea4f2187ca13869000c888731800a26c069070fe434b9c2a161070531090ca42c21a0f0e70a02fd2c0e843c00800e3cc8992b146300219000310801c1b8880722362e8678a03c01e80688e4e8a2800ea600c1d8022862c5ac039988081a682b9720f04f0041420c05280b95e090d60a376a9a9d5a6614698de0270000d0ade93f0d0051c5056b8e0f6c903f984089ab0a727e9eda583496e354360080d6c6ec49bb69a0adac0399720f26202013c01050830b78079c00684f80e93d86b4f22493b8914ea23d39890,
0x102971c143870a370c2938103d6f41837f06d6ec1913f4f6d601ccc40580f4034472745140075300650c58b4b0692dc1c03b0042800209f03f72408b8d09e29405caf0486b05180701843c008030a8ed935ab24e9e1d3b3ab4cc28d31bc04e0ecd34bb54d4eed36bbf4deec5343af4ce001a1070e3c9e42000a27a1a89d8bf8bc141ad06298c102e581d282481c785e2e0024b78e490a2b0baa552e65dac41674ec0e81b00707227da682b97204dab8229860c4bc9f34e66213a8602ee17d3e89627e9ec1e80688e4e8a2800ea600ca18b16960d25b838076008350176b00e66202c716052e382870e146e185270207ade8306fe0dadd8326fa106dc8c31400104f81fb92045c684f14a02e5782435828de12715649d0bd92ff0e9d93fa627629a1d5a6614698de02707669a5daa6a7769b5dfa6f000d083827a4f0198ae96e013204739752ee5ccdc17165d611969793e69ccc417b25fe1d3b0000e0df0359764ea1801d27b0d69e4492771229d447a731209fd317874ec0003827c2ee17c1d27d15e9ec35a791249dc48a7511e9cc485954a85d8c806c0109fd317874ec1bc7b8000e0e31bf38070ce29ac86a02e198bb1900d80203586069e2f6ab95063605c8584341e1ce1405fa581d1920aa0120392327f61e38dbb847b66119bc8ddb6a341be841b7230dbf836b760c9c081eb7a0c1c3851b86149c486db8a319c5814b8e0a09fa7b48623ab007d06c01c1c89f69a0ae5c8136ae08a618316960d25b83807a01a2393a28a003a9803076008a18b16b00e66202c1400104f81f14a02e57824b92045c684f35828e0998c21e004378f77809c15927475699851a637669a5dfa6f76a9a9dea6e7769b5d8a6875a76c003420e1c780185405a5c4901400144f43513b17f1782835a0c5318205cb03ae3c2f1796585dc669751c45bc5da793a29cd95c860df6282c27d12c4fd3db580733101603600e0e44fb4d0572e409b5704530c18b4b0692dc1c03d00d11c9d145001d4c0183b00450c58a7b0a8e08085be09b2ec25b8b02971c143870a370c2938103d6f41837f06d6ec190a000827c0fdc9022e34278a50172bc121ac146f0938ab24e8ecd34bab4cc28d31bc04e0ed5353bb4daefd37bb64d6001a1070634d38358602ec5c804a760745c44a2754a524830596101e1d3b17b25e9fd310000e09e835a7c4e49e0b71742ec5e1c785e0b01a8c858b2c85dc35f874ec0003837e700e19c531a7069ec2a2502181692395021610e150546364f61405f0040140284c61e5ec8780100e94eab0bd64c4599095f64856d918c50124c38f84963e579a704b4f40eac988ab2246ec791a9741353c92e91c206461269142fadf8102e8025c199c2e22513aa52924182cb08071c076e50402de51e638624fa259ad85027e80a2f86a89486c9e07006c01c1c89f716051ab8227121b5c385169a0ada5834b8e0a261831b8a31ae185297204e5b8381400104f8684ee944b9855b2815e480710d4020368a72f27cd399882ee1ec1e80688e4e8a2800ea600c1d8022862c45280b95e090d60a34fe989db26bf0e9d9592742f64bde127177e9bddea6e7769b5daa6a7669a451a630de3ddd5a66000d083838d09e78c8392721213d0886e84a43213869a562ac0071e644c81870050980348484c20e1fc0010e2144321585a0f200802c1f0b40144d906336c8c628092609e81d5931149e4972752ef2384097401243c008076545bccc31a2a1c7ce831922ec5d94a7d08a9181755529354d943594f690c56a412d31407844e3424f8051410f491492a3f64f1482f55617a4ecfb34e0972e826dbf020e0cce17111a9240a9730ab24038a774a36502bb471852cc2738b02971c1403600e0e44fb4d0572e409b5704530c18b4b0692dc1c0a000827c3406a0101b4539793e69ccc41770f629405caf0486b05183d00d11c9d145001d4c0183b00450c58a7f4c5e1d3b17b,
0x12ec6b0d58a10064ea230f528643aa59d44840b92080c48a0191f80328a001248156840080075248c0e40b93a88c3d4a190fa96968a2800684008007520729040613a88c3d4a1910a9696ca2800684008007520729140313a88c3d4a18dba96964a2800684008007520728fc0193a286546230f507001c1b9d5a96030a28000760a81ea58ea6048bc0a42e23f58783be3e03e3d095354285bb84735a16ed984695e08c5000413e05cd782614a00cbb8066840095927475699851a63f76d4c0007103a0b9238ce48a96d219d44829691fa5961e0ed24815ea604b8f80f354284d685b95e08c5000413e05cd782614a00d59274f76d4da100275699851a630001c6a580c2f6c393cd344ea02452c1331800c9ea1303443c00807018c702cb1a042c900cf1f01ec99329aa1426b43124902a5140003b054d8495b5b45e0f52c7536745e0049751ae5bc801731ac5c45b4991e324cb3491199224b748715ce5043b8e03ae3008b840ece08085d010d728244c60bb7200fcc40417004ccbc0b96f80b4ba04e5dc031af04c29401b420045ec97ab24e8f2139bc24e2f01383b84d8ed935fbb6a60003889f02e194bcb3991ece242b378f6cd9c5229700cd5bb11cb8c322de0f2b643a9ab228698cd158097358284d589c35e61e61227970cccbb8066840095927477e9bddaa6a0001c45280319b2199931b4eee0cb18024f36fc65b613ead3ce9b444ae0f45cab012e6b0509ab33b3345bcbb0c92c0810a400827c018a108cabd98db208e6bc5037612b5fce947b0c69240a9450000ec155344eb04cc630f2f7d4c0921303443c008070180248f27a131c7c21342004ac93a3c84e6ed935bad3b628d31bab4cc0003897700c4b593265926598d685b71c07657a56b94120d78a0afe7493d098b6411dbb0958f618d8797b01247b8f84268400959274756999e12710001c4bb89f00600cd60a3000d080111821403615a440040148689ea5c6a80293842078c849ed20e7708780100e031968fe64e4b5878c701247b8f8422ec024ba8d72de400bca332e6358b88b69323c6499669223324496e90e2b9ca08771c075c60117081d9c101069c12ee8086b94122e401fb80266df01697409c4f00414211ad90476ec2563d8020e01005280b95e091d5a6614698ddb26b7709b1e02707849c5e42735649d0bd92f000d08d68032f60248f71f084c38319761485e4e69711fa1c0200006851ec0127a4823049e00a2767d9a704b974136df810706162c59d12825613c06663c94d3d84948e74003025e3c1783501748623ab007d06c01c9fa7b07227dac039716051ab82270e145a9b30702079a682b6fe0d9a583468e30a6202cb8e0a261831b8614a5f87cb7a0c25c813b760ca5b8389661385000413e07ee481171a13c1e80688e4e8a2800ea600c1d8022862c45280b95e090d60a376c9ad592747809c1dfa6f7769b5daa6a7669a5d7a6714698dd5a66000d08380400125c47697524d20473c8d237610d65902bec8026314160c8c62d931152383297310521456588364c602241c0a001002b0f2f65bcc58092609e83327908000c2a007018df420db9186e2436dc518c5e4f9a733105dc2fa7d12c1a80bb8b02971c143870a370c2938103d6f41837f06d6ec1913f4f6d601ccc40580f4034472745140075300650c58b4b0692dc1c03b0042800209f03f72408b8d09e29405caf0486b05197b25eead330a34c6f01382b24e8ecd34bb54d4eed36bbf4deef5373b14d0001a1070e3c17997c1e366c6ccd90814c41caa8092600005086b4f9c793d8058381405800400ac3cbd809108c8cb5b15350c905555f341544a42463e290460c5a1191307a24524a4f00555617a4ecfb34e0972e82694105b6fc081713f2e0c2c17525d64891d8b3a2d1c614b309cd24704b506690c475600fa0d80383913ed3415cb9026d5c114c30625e4f9a733105dc2fa7d12c1a80bb8b,
0x10040001cd4a88c194eab420040001bd4a0c42e9a10020011181b860690ac93a000b94e3c2f3475649d0005c871a04408ab24e8001c65c902805159274001719c58510a2ac93a000b84e1c2d9b45649d000386b86161a32b24e8002e03850a858d592740016f9c1810020ac93a0007056fc0f01e5649d0005bc7020d81b2b24e8002dd37f0a047559274000dfadd84f2c4ac93a0006f56dc271615649d000378b6a11c23ab24e8002d937709a47159274000ddad984c1d4d0801000b64ac4249786840080057e4fa1202db42004000d6cae0740e93fa620009e13d2724e89f13b0090125ec978002f05d0bb1702dc5c80200414698c000a4140278040080e2074378f70001b0350441fd264c7b2c3da1b0041083c61ac29a113c4e548237617041cf39ae1426ac4e4cd16f2b8058a407f65422c7b0c69f02f9ad02a0f00383717511c9d1450000ec1535908050c20a430700e40bf53025c7c128070521bc7b87103af2139bab4ccd080100061c918bb82e00827c100a10473141c8a51732b82d8a34c6f01383ab4ccd08010006b00f4d681505c9148824121e8fc6da4902a003a924648450c2080c8ba3d89f9d907801c1b8ba88e4e81d82a28a001a1002001d481c2426b2508200c064a28a480710040143500800a6343689a6460f99082f6320618a81c6220ddbb8479860c66083597204e5a83396206ed984601203a0998c21e0078f82500e0a6bf1784f817c378f70e20755927477e9bddea6e76a9a9d8a6875a76dd5a666840080030e2ee6adc68a10480b262819b92045928a271a15c010050d40200298d0da2699183e6420bd8c81862a071888376ee11e618319820d65c81396a0ce5881bb661185000413e0900480e82663087801e3e09403829afc5e13e05f354284d78267809c1592740de3dc3881d77e9bddea6e76a9a9d8a6875a76dd5a6614698fddb536840080030e2ee290d659407e4d436008008014358570064f5c60116480658d02164c996e401f9880825d02701203a0998c21e0078f82500e0a4d50a10de3dc3881d5649d1e027076c9ac0030e2ee6b8d659413e0900514168a4f5a213b686000a214227d1700601964a4f6620200040140293564c9944f0041421198d0cdb6411e430ef6ec268360080d6161c1010b7c090d50a135a7bcd782614a01aca0afb1620ebf1788f618d3e05f2ec031ac1d86ac67da925e6a2519a79d7690d0a2e8678b654e2bb418a8d022925d89acfc9f00a27a9709d9d607801d20b3e47ecf41b9d5286438a0a41a9ecf2a6b3ba967501d82a28a003a981201203a0998c21e0078f82500e0a5e027014698dd5a665649d0378f70e2075a1002f76d4c0030e07090c1c27e00a6358d0216420bd8c81862a071888379741366083597204e5a83396206c5000413e0583881d76c9addea6e76a9a9d8a6875a76c51a63000439a71771486aedf0240101b52a06b0a6e346cb761706b8509ad1726ac4e4c51b12b80586f1ee1c40ebc04e0ead3300007b1eaca8a500c284d68b9356270d79871480180030e07ad25a73506a6d5cbb00c0eb2d00e5b8082c505837c37cc8c9106c0116481fd842500100286b0d09f06900327ae3008b24032ac465b1a042c9932dc803f310105be02d2e81389e008284019aa1426b4f79af04dd4c0900901d04cc610f003c7c128070525e4f9a73310ec5342b24e81bc7b87103af01383b64d628d31b42005eeda980061cd25a73506a6d5cbb0a400c045c6871b900b24885598a064b90092ea2f9928a22e27e64591a004016c903fb1c8e00298d0d46413e0d27160519183e6420bdc38517020798c8186fe0d98a81c6220dd588ea2de63ae38289860c660835b8614ade83097204edd83296a0ce5881bb6611ba981201203a0998c21e0078f82500e0a4bc9f34e6621592747809c0bd92f0e2075a100277e9bddea6e7769b5daa6a7669a5d8a6875a76dd5a66000c39a9b57,
0x161c5d8a19702de018021754405cc8c97136e5bccb942080d600a9ac00c5e446a7310c5dc48f53025c7c1280705290c1c0390cb11c3303c00752c672460940018727c02e0b9ac085718052e402013c02050823b641245281d56034ba9812e3e0940382907800cbb891000c393e1ac00c18e3d0062ec0745204135a0904f820b92051c681764a768a10408ba3d9ac0452f21f2bf048ea604b8f82500e0a5218380721962386607800ea58ce48c1280030eb2a9f40c81998807cd50a1140020d787d13e08000324b906b052041010284338a51732b81d00007a278d6824181240389760d01a82206d134ddc26db3004278040a10ce2945ccae0746b0173253b4508202430700e432c470cd52c67246095d4c0971f04a01c14c5d1ec0f00180061d5fcbc35971a05c9d4460ca50ca903800e0ec15145001d4c0971f04a01c148370c552c672460940018703c00600dab19f6a497a2da0a8aed2d9183e63e6f4bb8249860f65f86e14005d929da284101218380721962e8f688e19ba9812e3e09403829a963392304a354284d787d14a0680030e6b2e34d603d05c284d78d93562726282c000e34d60a5034066620283542844f00835e1f4001ac6482805201708b6501727c1a4ac442dc80346b40a83c00e0dc3035908111c9d14308290c1c03902e0ec15145001d4c0971f04a01c1480061c9182505f0d8110358577180513e0d2562216e401a35a0541e00706e1822393a28a0001d82a6b2100a18414860e01c817ea604b8f82500e0a40030e48d6501700500a634018a26480659183e6420bd8c81862a0718883798807e6183d9821c25c83c96a1aa5880b1400204f82001203a0998c21e004d50a135e1f45281d2ee0b8d681507801c1b86088e4e8a28000760a9ac8402861052183807205fa9812e3e09403829000c39235c8034028a096d27a5522820969a1b2c488f276758b889047e7acb98550080164807e0064f5c601464c996e40206488058d27813c02050823b64135bb09a4260680480e8266308780127e764bc88d4e62195784a354284d787d14a074bb82e35a0541e00706e1822393a28a0001d82a6b2100a18414860e01c817ea604b8f82500e0a53d9d2afc1200030e48d6513e86d0be284d7987356270001ac2ec2940e85f0e20740027c2ee2448687103a0004f9ab0105e00297112055c3881d001624d58082ec5c8bc09f2e0014479900e207400176700e29bf06a70c238f987103a0013917911a6383881d0006ac5096f1146243881d0002925896f10e6203881d0005d9398863c81c40e800704de4bb80920e210f087103a001c63772ea204f007103a001bbb822e6200ef87103a001bbb822e21fcbf87103a001bb96f708098132b24e9eeda98001486bc3eb4af76d4c000a4356abc2504a0e2077c3a760009f4bc87c25c1c40ef874ec0013c9750f6957c3a760009dcba87a2efe1d3b0004ea5d43c9760e2077c3a760009dcb9876371e1d3b0004ea5cc3a8b77909cc004cd14a1d1213c24e2002638a50ba175e12710013184f8731b0f013800098a2941602c7809c0000a1b913100f81f7809c0005c813e080103c04e00026209f0500a1dfa6f000286e3831062efd3780014330c1e83d77e9bc0009fb8f30c1a83577a9b8000a19821c069bbb4da0025f0a50a4149dda6d000286e186f0f8eed368001432fc371427709b0004bd14a1702e3b84d80025e09f0c8191db26b0012ec5281602ced935800b7c27c1382776c9ac004ba13e0c0183b54d400050dbd02604ddaa6a0002865c83c078ed53500097227ede86d206ecd3480096c294190327669a4000a1b761ac833b34d20025b89fb760cc19bb14d000050cb50d44fdd7a670012c852869204eb4ed8009602940d81b75a76c000a196202c05bab4cc002570a508c119d5a66000286d9823046ead330001432bc33a56756998004af13f6cc013496840080003d88e1987ab42,
0x19721b65b833b2448ede036b741413c009700185bf1122864653b8764ea1d64208290422d3e8484f63a2bf89a0d8110358682f22353988669c009ac006076020d600313c02fa980161c015bb80d718048001762e60400383d1ec0e53e45c0180dc304472740ec0435800c51407000284d31ab13e01e0253c87b4ee1e93a8794fa1213d8e8afe268360440d61a0bc88d4e6219870056ee0344f00b718048001762ea010fe038315120cc93a014d14cd14332e4f4a393f3312c44396e00850416a7d0915fc4d06c0881ac3417911a9cc4303b010278059ac0065140775300229408b7701ae30090002ec5c0b9174000003a98010005140702aea60040003b010136d9808000ddc06839988034d6003000d600304b974018d6003000d38010cf35800c007530020084f00b95c004005b3010284d780e35604c001ac00600cd58130012b8008a50105ec8780164c1e18e0596340878f80f61c016630109780225d0060006ac0987d14a044001af01c052e400e000e3009016974018000a50221cc4f00b0013180802013c02c005c801c0a04f00b0013100686413c02c004bc0100c04f00b0012e8030671400225703b14a270d500661c0140009e016010ba8812de098b98802e21fdc68116ec131c2854706042e4885b64126e09c8b7e32d580976b2985a8a6069e74cd601d98a0b25e85c9760585200814219e570032f2235398862ee02c0009e354018509af0fa6b41d0a508c000d54ae006034869862167a4848778466120d9e882e5f58f18262c605891379143f2410b58fc2d0350440da00c8388471e179c305870a151c18106fc13dbd04e6f011dc6811b9656ae1225b82722df8cbb7447edb240b68d4ae48856b6d45aca616a4891a8a6069e74da519368cd41a225756025e6385d98a0b25f05297a1725d81696c0ca5906996006c5200814219e5703a3580180417b21e0078f84261c0140009e3545dc0585a21610c86b4f85472e141ca840d399392d64a50d8e991926726489019124f8878010105ef8f84261c01400177718e11c706d0064043604492050c359e56487290718541a5f10597a85210c850036fc505bb0b871a06a5b03295c1185207d35c2840417b82663087801e3e109870050006a8bb9ac00c2d0350448fe4dc369c96265f64912d82c1dd931cb2100361585a21e0040417b20e79c869ee4224d23d0c7e3e109bd1409641a5c7a4398e1745207d61c0140017735e428018fe93263d961ed0d8110841e30d614d089e272a411bb0b820e79cd70a13562726687495c1185203f8f618cbb00635a055ac8afb2a0653e01707800f8f82500e0a40030e00a15dc60140d423ae4041716145c385b7020d9bf85064a07ee3831b861bede813b761ac5000813e014d50a135e1f45281d35a055ac8afb2a0653e01707800c0030e2ec0180514169a4f52e13b3ac91492a413468fd06556699588e131a042c9932cba06051400753025c7c128070524fceca430700e432c470cd52c672460946a8509af0fa2940e9ad02ad6457d950329f00b83c00650c0300061c5d84f8051205c00580400a00c9eb1a042c9932cba060278040a103ec912f80901d04cc610f003c7c128070525e43e45c3b06a8509af0fa2940e9ad02ad6457d950329f00b83c006001871762860182a9720092403f17526c1b02206b3385bc031790f8e080f5be04ee300a5c80400100280327ac9932b1a0432e81809e0102840f9aa1426bc3e8a503a6b40ab244bf170ec35915f6540ca7c02e0f00180901d04cc610f003c7c12807052001871762865c00580500a634018a26460f99082f6320618a81c6220de6183d9821c25c83c96a1aa5880b01203a0998c21e0078f82500e0a40030e356c945081f1df62c4186c088d3ceb86b33914908b8c028e080f31a043720105be04f2e81809e010284454871765e43e1aa1426bc3e8a503a6b40ab5915f6540ca7c02e0f001800,
0x2110368000d60040000039cddc06c7a004000368002c15f80037701b1e8010000d60042427c002002bf00018ec38029760000023d0021225d8000004f80040117911a9cc430002ec0004613c01516c5413b110d5c1103800f30c1a8370c00f47b5c60a311c9d45c018e283916f21050cdb93f2ca5049048e1131f4db1700005cc081750089f42457f1341b02206b0d0e300937701bd4c00b5800c0ec041ac0062780594501c000bb17800475c1e27b8a49749f00f6ae08a61835b8c145a682b6960d1c5056]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_Pw_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3

def F_4 : List (List Nat) := LinkN.enc2 4 3 (LinkN.rowFun 4 f_4) (List.range (2 ^ 4))

def c_Kw_4 : List Nat := [
0x1036000000000000002484400000000000000000388100c600000000000000000000940fc00000000000000000e003c45800000000000000001bc07115000000000041840004f91a06a0000010900000000107000000000000000000000000000000000000000000000000000000000000000000000000000000001b4240000000000000000000000000000000000001244a400000000480000000000008300016e0b800000000000970ab0000000011f0000000000020a0009980013c00000000000410000b905a00000000000000208000000000000000000093861000000000000000000012c0ae000000000000000000000016000000000000000000000004180000000000066188000898000003dc7b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005180000000000000000000000000000000000015e2340000000000000000000000000000001ac0000000000057000000000000840000000000016a00000000110000000000004ec00000144000000000004bc2e800000000000000000005909500000000000000000000000a800000000000000000000001700000000000000000000000430000000000003002c00000000000000120000000f40000000000000000000000000000000000000000000000000000000000000000000000006c0000000000000000000000000000000000000000000018800000000000000000000000001c000000000e31be0000006c000000000e700000000000000280000000000000000000000006000000398000001b4000210000000000000000000000043000000000001c40000000007c000000000000000000000016400000000000000de00000042800000000000000003640002b00000000000000000000000000007a8f41e63c80000000000000000000000000000000000000000043c5c0000001f800000000000000000000000000000024400000000000880b6000448000000000000012d000000000000004c4000000000000010e2681f4000000f8000000000000000000000049800000000000000002560000000000000000000000000000000000000000000000000000000444000fb1f43e47c000000000000000000000000000000000000000000000000000000000000000000000000000000b100000000000000000000b0000000000000000000000000000000000000000000000004c0000001660000000000000000000000000000000000000000000000000000000000000002060000003b0000000000000000000000000000000000000000000000000000000000000000000000000680000000000000000000000000000000000000000000065000000000000000008100000005c0009d138000000000002b400015000000000002020009d021000000000000004000013901426c000001340000000005200000000000000000000000b0000000280000000000000014000000000000000000000005a000000000130000000000010e00000000000048000001f80601282003e0780e8002100000000000000000000000000000000000000000000000000000000000000000002e85a00000000000000000000000000004a000000000000000000f60d029000000000000aa00000000000000000000000001e80011c0001443c8780660000000000017c00124000000000000bc000000000000000000011448c0000000000000055000000000000000000007f0000008e85009e13826800000000000000000000000000000000000000000000000002949a800000000000000000000008c000000000a126c00000000000000000000000008b8530000004a116148000001250002380000012600000000000000908890000000005b000000000000002080012208a1001787403411c0080801600c03806,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c918228000000000000000000000000000000000000000000000000000000015840800000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000001fe4e00000000046c000e80e41300000021a4308590a000000000000003b00000000000000000000000048f11e03bc770ed26e00000000000000720e11ba000700dc00036c00000000000000000000c8350690d019c4c89812e2583009011e00000000000000000000002a4540a714c00000000000000950e50721cc01000000304188cc196328000001803ac750e90000006184600a0a80000018a324000d800000000000000000000000000000000000035c0000000000000000000000000d600000000000000354000000000006a000000000000d3000000000bb1a4000000bc00034400000000000680000002f467800000000000ce0000005f0cd0000005f86e18c320638fe000000000000000001e03a00000000000000000000000000000000000000000000000000000000000dc0000000000013800000000000000000000000000000000000000000320000003f40000009600000000044098000000000003a81115800000077000000990000000008f0230ec0000003800000000019]

noncomputable def c_K_4 : List Nat := unpack 11 c_Kw_4

def c_Pw_4 : List Nat := [
0x105a3448c1c90be71c479c511cd9c19b5e0bcd702e8070535ec00a68040e50111cd194aa81e46c0769e01d3a40729c80639e04ca780dc600429b00b39804aa6005c5a03099804b92034a341544f068968121360004e45e92f0384d40f93103a4cc0f2d318eb1c60ac91848003883906073c25dad1984ec5e2bf17cb2861ad018cb58642dc192b306200070e19c8203a202148028050b800c11b2c11ac8c170ca014334290091749681200705234c0257b0024d80013917a4bc0e13503e4c40e93303c4ec5e00070e99d348d04c89b8670cd00a01446003046cd845b2307e968120070535ec009360004e45e92f0384d40f93103a4cc0f13b178001c3a6e0103342900500a16c0182364c1699183f198028658520122e92f8594c209dc588a71a0fa290588a80f5480575241581b00606a0b46891719e155b38516b4225ac05400e0a469804af600534020728088e68ca5540f23603b4f00e9d20394e4031cf02653c06e300214d8059cc02553002e2d0184cc025c901a51a0aa278344b40909b0002722f49781c26a07c9881d266079618bf58a301000710720c09d8bc57e2f9650c35a03196b0c85b8325660c4000e1c339040743fc6580500a14c018236502219182e4b409003829af60049b0002722f49781c26a07c9881d2660789d8bc000e1d30008196148050cd22c32c290001a4338683301060286585219a4559888365e21c000d24ce9a4670d00122e84325c10ae248a00400b1404200910600c11a8e104cc029324102c8c1703600c32805035058344898cf1003343fb61064d583f00705234c0257b002a6005c5a0309a010394044b0436a000e20e4182cc188b286180026e96c339cc2080e87e87300e404198ff0a240c280fd064d9816b600580d00303b17441439837224724889c70fa72c3e1c50f70708842e21f0d08742821a41c1c0390600012da8c4cea6536a9f4e69e5559cd19401c8190c20242c7f90a1fa42483838000710e51c63904101d8ba2100e818b7220f6b4660004f2aace69050e60c4820073981cc8187a1fa1e4808781fe1de1d9066ce415b19046c240c1b00606a2e95590253e4054d9005323fc1d8fe74a3f5cc8fc72a1d9c98755183ec36008b5a330838380720c16e0c95a0319660c459430eef93b4001c4003872722f4189cc032410039cb1f47247c9c71f07147b90309e404270ff09a3f42641c1ecd507adad19873c259070700014683a06a2e80c9cb1e8724799c71e4714789cf096000e643a0e61ccff8f03fa3bcfd8ee3f23b4fb8ec2703ad018bdbbe4eed68cc000800388eab5a330001cf0963a6d68cc00041c1c0e8b5a330000390600009a81f26639c9887125e12dc30030d8008348740ce0622f0e68b6394fe0733f632cfc8ca3ee2e8ff87226e005008e42720e2bd0302762f15f8be0d62ed678c559430d018bd0016b4660002660789887125e12dc30030d8008338210d21c09a8e38c238a2b0e12720e09b801af40c0fb8ba3f23289d8bc57e2f8358bb5a0319638c1bbe4ec005ad3f632c0013103a4bc25b860061b0010670421a4379351c04cc6fc611bd1486e9390704dc00d7a0607dc5d13b178afc5f06b176b40632c317f77c9d800b5a7e46500370e0703600225c000338180d21b89a8dc26636c988da8b6366280d82720e09b801af40c15f8be0d62ec9d8bc59430d6086dbbe4ec005ad3ee2e86bcbe1740016e0c91ad2f85d0005ac3206acbe174001698c71a92f85d0005a031869cbe174001678c51a52f85d00059831068cbe174001650c31a12f85d00059230867cbe174001638c119d2f85d00058a30066cbe174001618bf1992f85d0005821b436cbe1740015f8be19777c9d8004062f4655df2760009d8bc19377c9d8000d62ec645df2760025f0ba18f2e86325a02b2f462806188a3061cbf0db5e818038184af860dac1801a85fcb317d2d45ecb71792e45dcc1174002ef93b,
0x11a20eccd8451a6010038154e4031360164d008133009af60052d81726c0009989c26226c9a89a25e265cf026730095ca0227240689c8080da00c828390760d1698c759e31500071592309638c139e12ed68cc20e0e01c8302762f16b0c85a0319660c459430eef93b57e2f8003860ce0f8028030620245d00509c33c2aa66012e480d268040e5011272018e78130d30095ec00ad6190b30622ca1860008206726e018680373983fc10819396260e489738e258e289539e12ed68cc0000e8e610303001c808331fe144818501fa0c9b302d6c00b14c00b8b40614f01b8c0084838384001c5680c659430c001040ce0d41e83d8aa0f94912b71809e1112a4c00e93282872210e2c04152c101af05e20001c7f84e206134cb8b27e62c4020050060c4048ba19e0a93184c1fa0f13300972406934020728089360167300953900c73c098038151a60106883baf60050007158a301648c220e0e16b0c85a0319660c459430c001040ce4dd2d1cd06e13c050cb1103342d3290a6c9c2da6104e97c2cb8d07ce2c4545407b1482c2920aca402bb5a112d602a0d30095ec00ac5180b0c5fa000e2000339371a00dc670051fe138948ca014648231951603344599915effc57337118fec56a6f0c89ac5639b0c6e5c55c620c317835aa0250a705536824ed905499b08a0245d268040e5011266012e480d0d30095ec00ad318eb3c62a000e2b2861acc188000339371a00dc6700532c40c2684252849a2b862848495c702b4001c5638c100019c9b9cd06e98c260050061a80285c0120bd9a8a06584919184419c0e9328284c209dc884371a0fa2c0418a80f54b040524159af1236b44893300972406934020728089360167300953900c73c098038151a60106883baf6005648c258a301000715ac321680c6598311650c300019c9ba5a06e3f41e0a83301180482f32e29cca8a6326295919213361140025aaf43441d80a19a4806588d65214d9685c008014018310122e8002674d29cc030d24c0990670d0074028668a419628d9d0a265c284002674e6348670d00060c4028030d40144a00905ecd45032a124c8c2200702a0012d26d4c433c150072061e87e8792021e07f8776ce47db191e6c22754f01b53427d4c00b8c00862e11d8b4060330020d227a2702a518194368036aa0c48283920e0e1000715a0319660c459430c358bb57e2f8003860760d00390309e404270ff09a3f4261070700008235506205d2d11c26c001aa06526a050998132620489781151a0a9cb81071e03dc580e7120362789e0d0008338340740c4e60193961a4e486838e19ce2866272020368032762f10007159e315638c15862fd6086d57e2f8358bbb5a330e784bbbe4ec0038620a0e404a672364d80036113a4cc4e131136a60059351344bc4cb9804b1680c3920340e8189cc03272c349c90d071c339c50cc4ec5e2000e2b40632ca1876b4661cf0960009c1050ce0d00c9cb0d2724341c70ce714331040a4734652aa0789e01d272018a780da6c02ca6005a66012a341546c076e901cb9e04d18010b9804b1680c39203513c1a0660041b48d25a0484d80013917a1a48c93503e4cc0f13103a4bc0e1cf0976b4662000e2b7064ad6190b40632ca186afc5f06b1764ec5e0003fce1c3980720613c8084e1fe1347e84c6a81941d08751a0aa2783420e0e10007157e2f8003870ce41029019396260e489738e258e289520401c808521fe32c7e87339a3295503c8d80ed3c03a7480e53900c73c0994f01b8c0085360167300954c00b8b4061330097240694682a89e0d12d02426c0009c8bd25e0709a81f2620749981e39e12ed68cc20e0e09d8bc4001c55f8be59430d680c65ac3216e0c9000e1c3390407421c0280910e0144a003046cb849b2a124c8c220ce19a9bc322630569941439b0c6e3c3139108718830c5608516020aa0122a50302960810c04803600c7280c835,
0x17120349a81472e0409c80826604dc780f0d00083383e0da00c9d8bc58e3055f8be0d62ed00071bbe4ed678c55821b5618bf000e1867002044014028850120bd920816460b92e88600e0552d81726c00098812716038978117120349a81472e0409c80826604dc780f0d00083383e0da00c9d8bc58e3055f8be0d62ed00071bbe4ed678c55821b5618bf000e18010cb042028668a41964d0698041a20eebd8014b605c9b000262049c580e25e045c480d26a051cb8102720209981371e03c340020ce0f8368032762f1638c157e2f8358bb4001c6ef93b59e3156086d5862fc0038619ccec0c85f3900648000738e1f47f8b98681b1b604720a0e41a00606e0681d8341fa0808182539a098e287b3961f2d68cc39e12c838380720c000386852a940c00b8b40dd4c8b8726026149334ce0e93901819e0a9360214d00893082771a1253182b4ca0a1c884800e054698041a20eebd8014b605c9b000262049c580e25e045c480d26a051cb8102720209981371e03c340020ce0f8368030680181b81a0760d10007159430c1c8302762f1638c157e2f8358bbbbe4ed678c55821b5618bf592309628c0000e18e682606b1981b2a50d8e7c0643516e4d800131024e2c0712f022e2406935028e5c081390104cc09b8f01e1a00106707c1b40183400c0dc0d03b06880038ad61900e41813b178b1c60abf17c1ac5dddf276b3c62ac10dab0c5f80070c7353901806b1981b2a50d8e7c0643516e9cc1d0cf0549b010a66012e481bc5b0169a0112990587300c3610a098413b8d09298c15a65050e442400702a34c020d10775ec00a5b02e4d800131024e2c0712f022e2406935028e5c081390104cc09b8f01e1a00106707c1b40183400c0dc0d03b06880038ad6190b28618390604ec5e2c7182afc5f06b17777c9dacf18ab0436ac317eb24612c5180001c310304a06d4f8b68c012a178b57320589b000262049c580e25e045c480d26a051cb8102720209981371e03c340020ce0f8368030680181b81a0760d1000715a03181c8302762f1638c157e2f8358bbbbe4ed678c55821b5618bf000e18e6a6c04206d4f8b68c012a178b57320593682a19c0e9340223980853900c4cc025cf0367240de338358b602d528475320b1b68b36c20c93082771a1253182b4ca0a1c884800e054698041a20eebd8014b605c9b000262049c580e25e045c480d26a051cb8102720209981371e03c340020ce0f8368030680181b81a0760d1000715a03196b0c859430c1c8302762f1638c157e2f8358bbbbe4ed678c55821b5618bf592309628c0000e187e82013ea6c9945c2630ac983950404d800131024e2c0712f022e2406935028e5c081390104cc09b8f01e1a00106707c1b40183400c0dc0d03b06880038acc1880e41813b178b1c60abf17c1ac5dddf276b3c62ac10dab0c5f80070c7353402200a02417805168c8c1726907400c18b30106328050cf1003343f90507298413b8d0929941439109001c0a8d30083441dd7b00296c0ba66012e481bc5b016a64163610649c80639e06d19c1aaa508edb45983400c0dc0d03b0684d800131024e2c0712f022e2406935028e5c081390104cc09b8f01e1a00106707c1b40193b178b1c60abf17c1ac5da000e377c9dacf18ab0436ac317eb5864039060b2861ac9184b146000070c3f4e602100e40c549010ba3fc2a0fd0fcd945535d0c0d642bb571044141ca8f109144372910b114c37a9508515c3829d0d717c3a06800419c1f06d00641c1c2000e2b3c62abf17c1ac5dac7182b0c5fac10da001c3037034118c992f32e2c8ca8b03322bdfa92e7e62c5ff8ae7f62b4020054de191358ac0060c4048ba73618dcb8ab19e0aa310618bc1ad328284c60ad500915384b5c884371e18a180908584b22c0418ac108e501952c1014a06039217ce388f38a239af05e6b8174800071fe0848181839a13c7e83c06c0181a83d,
0x846336010c980132a014cc80732e0180000015002401d7b0003400100033201c53d7b0003400100032e0185357b0003400100032a01452d7b00034001000326004050cd07e32c1732204600802805168cc0418cf01234c03a5a0020240180700c9a4040001a00080280527400c11b2e126c8c2200900601c032670049680080019e0249c936016e54048004d20209c136016e4c040004ce0083b2cc1881b00100072a0243aaca1861b00100072602022d7b000000cd8040095ec000001a601c14d7b0000000380626e1b0011360160000480326c7f8045df2764d8058000d8008123860124d8058004b4004391fe010002bd8000004ec5e1330064e40393500c4bc009310040009b00b0e6e18048003fc0205eb860120009c80703ee180480026a0180f3860120009980303ae18048002620080e38601200097801036a7c16c60094d9c19b9902c40003a6d0543fc2a8ce02a7341310304a3f41003400c0dc0d2630575ec00a5b02e4d8001350284cc099310244bc08b97020e3c07b8b01ce240686800419c1f03b0684141c9390101b401a000e2b40631070700e41813b178b3c62ac7182b0c5fac10da1ac5dddf276afc5f00070c0249ab340d43300526c02c32c51b98094cb850c6103699804a9f05ae481bb6706716c0590000ea645c0ff1730a40c36c08ea901ac6606ce7c062731440081133b0324141c8d30083441dd7b00296c0b9360004c40938b01c4bc08b8901a4d40a3970204e404133026e3c0786800419c1f06d0060d0030370340ec1a0fd04040c12ad018c80038aca18641c1c2d61900e41813b178b1c60abf17c1ac5dddf276b3c62ac10dab0c5f80070c3380a80500a16c0482f64c1699183f198028658214be164038151a60106883baf60052d81726c0009881271603897811]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW_sound F_4 c_K_4 11 c_Pw_4 (by decide +kernel)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 4 ≤ t :=
  LinkN.size_of_unsat2 4 3 f_4 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_4

theorem f_5_r0 : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem f_5_r1 : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 6 ≤ t := by
  exact size_ge_add_two_of_restrict f_5 ⟨0, by omega⟩
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide +kernel⟩
    4 (by rw [f_5_r0]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_5_r1]; intro t ht; have := lower_4 t ht; omega)

theorem f_6_r0 : (fun x : Fin 5 → Bool => f_6 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem lower_6 : ∀ t : ℕ, HasCircuitSize 6 f_6 t → 7 ≤ t := by
  have h := size_ge_add_one_of_restrict f_6 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (18 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide +kernel⟩
    6 (by rw [f_6_r0]; exact lower_5)
  intro t ht; have := h t ht; omega

theorem f_7_r0 : (fun x : Fin 6 → Bool => f_7 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem f_7_r1 : (fun x : Fin 6 → Bool => f_7 (insertBit ⟨0, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel

theorem lower_7 : ∀ t : ℕ, HasCircuitSize 7 f_7 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_7 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (25 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (24 : ℕ).testBit k.val), by decide +kernel⟩
    7 (by rw [f_7_r0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_7_r1]; intro t ht; have := lower_6 t ht; omega)

end PEqualNP.Outside.V_meta_106644__k9.Helpers

theorem PEqualNP.Outside.V_meta_106644__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262133867514717777006231027712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277154262133867514717777006231027712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_106644__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_106644__k9.Helpers.lower_7⟩
