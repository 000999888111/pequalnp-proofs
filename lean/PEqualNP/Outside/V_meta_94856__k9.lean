import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94856__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (28023254538752955798149238894219433279 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (1521958559758095679 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (354358591 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (5407 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 6 → Bool) : Bool := (1519143775630726455 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 5 → Bool) : Bool := (355940151 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 4 → Bool) : Bool := (5431 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.not, [14]⟩], 15⟩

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
0x1001600000057c0000000000ea000008be2e0015e000000000000000174008b4e90022c0000000000000000015d0022b8a80000000000003a00000229002280000000000000000c42a89e2639e252a485000001700000029890e60000000000000005722300000888a80000000000000a72122156d5a002205661f0000020c1c878a62948287400870002900086ca3205580008086a190015700000860000021785800000001fc005587e28955000001f400000a10021508d5416c00000001f00039400000a08505a00000000000000084e1254d5254459540000000000000000008461000000000000000000000000000000053c00000e427c000000000000000000020f000000000083800538005354c000000020d1ec0038e0c0000082c001ea0a38a09386080000081c000014b00206000000000081479810003814a000000014927800000df0000000000522038094700000000000000000000000000000000000518de80400374000020000078515ff001fe1dc0000000511fd370db274da001fc50d423645815c000000000000000d80000000000001fb7e80000000504457e54000000001f87ddf64fc007d4007d0004f8007cc007c8d71589c000000ec0026c000000000000000d67c400001f04f53c7bcd54ec554e9394e0440009a35137265ee4d87634d35001ed001ec7ac007a8001d400001e9151e800074001e7799e514de478cd2344d026052001e2785e077c000000000134001de774cf00000000ce771db000007680000000000004cc000000010d3200000334000000000000000000000000000000cc000cb000ca4c4000007300000000000000076400000001c80000000000000a0004c12f4b8c93201b03c1a008090140a0040306407,
0x1a5400618000000000000000000000000000000000000000000000000003d0000000000000000000000294a4c0000292000000000000000000640000000000000000000000088000fd00000000000000000000a441e002900028f00000000000018500184a3a8d00000000000000018c00000000000000000000000006260d8200181000000000000000a30ada2d80000fc00000a2a8900000a20000000000287a1800000005fc47002850017ea1283002820000007400a0400000000000000000a0046000000027f0000000000000fb184000027e00000000000027d000000000000000000009f0000000000000000002b0fa000000027b000000027a9e40000278002779d8009d57d00000000005f000000f921c000017b5e979000002ad78000009d000000000027300000002720000000000000869c400002709bc000026e1826d000009b0009ac002a8000026a0000000000001779a400000000026899c0017e66002650000000000001765d4000000000000000001780000000000009900000263000f83dcf65d000000000000000000002629840000000980003d5735ca5f979710025d9725b0025a9640000000960000000095e56954003d0f30025494c005c00000252000000000000000002510016f9424f5b8005b64e5b24d9324b92800924000000000248000000000000247002465ac009164490e420024190000000008fc008fa3d3c8f13c16a000ef5a4ee5a000000000000000000000000000000000000000000000000000008f0008ec000000059e3a000000c800000000000000000000008e5668e0000002c8dc000000000165000000000000000000000000059000002368d634000003b56358800000003b02b5843c3ae338ca318c000,
0x12f2fe0000000000464000006d1b2fd0000000092000001ac126fc000004c000006f800000001a84b6f400002fc00000001bc6ec4a000004600000000244901a4000008f0000000040094bb000006e800000001a03fbeefa000006e435be5176e0000000000000be000bdef6000000000000000002f5001b700000bd0babcdb66d516000000000000000bcaf10011500000002f0bbeeebb5b400114002ecbaeea000b9238b800000ba4b7ba1b3b9c8d002e60000000000b96e4b8c006c8006c4002d800b8913b8512b82dfb7add00111441b0000000010fb72db001af00000000006b800002da002d900000000b543ad8b5cb412400002d6b55ad6b1ab43400b50000010c6a8000008c2cda96a00069da6b4c0000000696d20000000000002d1000000000000000b4000b3d0b002ceb35a442accb2da3b2ac900000b22c7b18000010900000002c50000000000b1013b0ec200000002c16882400000002c0afc0000000af908000000000000000001a12c800af6bcaec00ae9a067cb10019e00000ae6b841c8b676b7000004180000000adab50000000000ad00000067acc00002b22c2b1000000d00000000ac19c0000066eaf19800ab800000004159aab40041000ab048228000000066400000000000000000aad03000000000000000002aaaa400000006600000000002a8a9c000000000000002a6002a500197a90000000000196002a300000002a2225950019400033a840000000000000000000000000000000064c000010200000a829f0010164800a79910002d6429d0029c0018f2bc000000000000000000029b000000018e000000018d40000000002b800a680000065000ff000006329962c0000000a603e0001762800a5cfe002966258861c00,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000351d40000000000000000000000000000000000000000000000000034fd3800000000000000000000000000000000000000000000000001d80000000000000000000000000d340000000d30000034b00000038274a9d731c1600000d2830d25d6754c600000314963105130c00d2000d1f46750000000000000d1450000000000000000000000000805744d0f42d0740000000033fcfb3d00000cf33bce800ce738cdc00cdb3500334000000000000000000004a5d3ccf32cc7300bc3a0e4381080000000cbc000032e0032dcb0000000000000000717492874527741cf49925cadce4932a48dcd0000000000001cc72dca30922485c9ca5c8305c7301c6031c50503700328089c4047274800dc9b25c900000323c8b21c80000031f06004084bf2f8bd0800602c000004fc7b1d000000000000000001c30031c0000000000c6c00000000000000000c68000000000000c6400003180000000000c5c000000000000c5800000000000000315000000000000000c5000000000000000313000000000000312c44000000000000c4000000000000000000c3c0000000000000030e0000000000000000030d000000000000000c330b000000030ac2708c1f06000700000007c10254000000025305001c2c13030000000302000000011f000000011e00000c0400000001391d0030000000bfd1c000000011b0000000000000001bdc100026000001b82e700000011a0000024c0000000104360004d00000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003570000000000000000000000000d5b55d5353000000000000000000000000000000000004b52c25d2b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003520000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x1000290d2a18000b4407a2f3841290c309000290d1a1e0042fc858e4174c148b0eb0de70803b5730e002bf870b386bd058650a27300200324c49091922001d49a123f388039310f71ec3d4b9800490cb6b415b004254e20bf5ce3842d91961ab88a515b098c3003b5730e000d7975376008619bb17ebc87185c23ac44468e2060095870076ae61c001af2e631c0105018e2fd7714c1ce4698788d4160c012b0e00ed5cc380035e5c50780201a2fcd60761401a1832f541e57c49b1300ed5cc380035e5bcea04f018c9da49d2310068c31c437631ce280d00ed5cc38005606bd3e1c601047d9784165ccb59632b3100003827338a008068bf16c9cc2d91961ab8d3895b098c3003b5730e000d7a79388008068bf1729e82e11d6222e0bc83004ac3803b5730e000d7a77376008068bf5de5ec7391a61e2e0bc03004ac3803b5730e000d7a7518e31d82014686d09a0b4067ed5da2188000ac8c3b213100013f9866406200017b23ec7cc40000de2fc00adf17e02c098a7098c30ea9d418a0016881e54c708dda8618ec10e31c53880308f98730ca5584000f0e62000adf17ecf99db386ae2a012b0e3a861862a95000b440f1883846ed42b08001e1d55987002b7c5fb3d674cdd9ab57108095870c552a0016881e30e70834a89612003c3aa930c4610f0015be2fd9e33966ccd199b576160016881e30c70834a88612003c3aa752a71063b0438c7154a98830e6180611f001e1ee82a6638a98003c93847095300078ec4d8d2a6000f158931954c001e1311630a98003c1620c595300077cc3d8aaa6000ef58731454c001dd30d626a98003b9618c495300076ec2d88aa6000ed58530f54c001d930961ca98003b0610c355300075cc1d862a6000eb18330a54c001d530564ad5c002b5608c91ab800362b7d91b5700028d68b1d6ae003142a662ea982700c60ac2ce1304644c416fb1e636b445e11f64cc258430760c003ddb57,
0x1108095870e9126c4c9723d1de96d2cb4525a0100180c3a67ec0003d285c789f14048e4bc002d12368a98803e0b20056f8076ae61d0aa194308798280061cc94d60a425c000132d102206c580996147011410827ac3c0003d27a6b4968005a20440d8b0086c281a8280462698680035a2901e9411900249792e25a3200010e8267480d18625074999331660620e28000e05e4ee00925e4b8968c831650cd48e4174c14010bf36e549561da00a0847586f3840208f9283107180a35737631d079d4000024380a535e76c049e13c077cef00021d0c0ed0015be098948a7098c305408404ac387489362676858854066148c90cb15a09d0585d0ca1443001a30c0b8630c003207da634b6948c49c8d33ae7ece981834e6942b0210720e01b841310000bb83627c508a013b6c03f800adf04416812306000b44358fe6168550ca1843c001a7b44636c40d70a43b40056f8832b48550f95843c001a7b1b35c2925d0fe012014ee9dc5549812f9db3b4aa07a1701fc5a920a4848e94928a3f47c0038f23f48e7ec04805182720e38c003207d1a2333f664c0071e624c598f3110103f8030320623f91a80000cc79888084228d00318e2c83f91a00000cc598880841e8cc0318c2c63f91980000cc498880841a7ec021fb2823602b85600051196c644860208f8db1b4000bc16e2e05da3da3201c05cb8a5e596110918bc59a001a12460780dd2035a27e8c00235069e02402a300005112371e2105088314027c8c40234e69a000a2246e3c508a013e2168c0030ad04e644c813007a3200030f630c44839e93d2acd23004006494e680e48a91121853560003a923e68cd20a124606f53d1781855a4100003a07911aa534342c1c05813701c05ce89273a049800752630d30a19fc01047cfe0db1b42706c80061c5e23d9ba000b4407a323846e90b308000290d4a15000b4407a313846e90ab08000290d3a19000b4407a303841290cb09,
0x10201188b834180aac7681603c708002d111e1f43307431858d839872f202c000a435a0f4a1b5400a8349b00823e311380952f421861a6b0a09b8428c24d417c010bf5ac994001786a8c6da334e698dec3627d2680208fa112a25402c14f0005e196c98180024028c139071c60000e3c0210592e012014608422622206001903e5991caa1001c780432142000c7e0043c634428865000c381e93c2804f9a104f03207c2786b6163b4b38893b40140983b01e708002d107c165828000108405230e0066ac7d800230c2d6880f076224b41da3840f82c83d3a40140300a026404b295a60a000d5cba01083c278041aa41cc18bb61826c090fc0dac386b9a430a705898005a24d0278d20060300984b6121d44c1571f64b8bc80007a6ad3e13500826811a8f080c342986650824183852066a001fb060000f4a213e284ac44f934000b4435883162151858240440cc290041904b58300007a5105213e2846b4690043f8294089810d4c289a8550243f036b0e00012d688692fec24278bd26c288450fb2f23489a00007a6ad3e44f25ca355e9f05188842630c05e13c0601304c001689bd338228090550084d8f688026a3489a12e094c24bc80007a6ad3e4b61f60b41484f178ad8bfb0e0000bc7dad10005e0d5a7c13cc59a5355b76670020033f8294089810d4c286a9073062ed860751360487e06d61c35cd2185382c4c0002f1f6201452d1094c242780c026868ce1790000f4d5a7c96d138971d33383480909b5927d5458fb100a4948a295fec40c384f17a7bc9d2961fa3a8379c205e0056f92e0ca25c590571022458507f096c243e04960e1ec343062f20001e9ac14a4f4eb1d63b80001e9792f20208f9d61889a44aa771865e47c0504ec3093a80217e43854af04f00001eb4b6aad618b37e71a9f4e9a0b0ba034301c6028d5c000a5686d80d792e4161743289701a1805905738c051ab8015be3992a8f214e131860a8,
0x13581b0528c52fa28424b0705e0056fb485067554108404ac3862a812fc4346e0c241e0581a05830e000b880800d0c6091ac0da4ac030470762501e85907cc14002d103c70800adf42a8650c21e0006b804006863048d65d1148308030150140401903107408c1403561aa7d1c0c30241409d8b1106bf0000265a21b0310b51be308c3b0b0000f4b89434fa6b47c0875d43e0df82961c61c0027d35a1b44fb550a00f08a89e004140bc0f817e135888005a20b41481218609895b0e30e0001e9712869f4d686c1840f08a89e0041413185d09ea5c7612d190d18938bf09ac44000265a20440d9fc0160b01580602a028080c261461c0003d2e250d3e9ad0d88449588c1c00744900004cb441a8280460e81903161a61c010502f65f0841f432c8ec5f80007a5c4a1a7d35a1b1088051840180a80a0200c81883a0460a04901d11881d8682c0567f00581b022c28002d10dc18cd994b0043085f98761e000521ad07a50d08a720d85bc4a80900a72c390ae130228511bd1586b900b090e23fc3a0660fa45c230b3400c1c138640e60cc1108e038430ff30600c054050100580acfe00b036045850005a219c2288b4640084a80823e5e45f98760a000521ad07a50d089764f01b0b91702dc4a80411f2584ac4b12a001d48bc1432ec9f08080823e4b095896254568cf13853a8d8d013c20259543afb42ead4f629a3b0c209803418011ced01603c7080e08e0440cc3986404e024029ca2424c55116660c0016884a1442284c18e2c80640f9365864b80300a1f80400a9f161261cbc80b000290d683d287165080c301047c4a97a10c30d378850a099c612660042fd6ca680005e1aa34c69cd203637d2ec9f4ad1743540085f81a30c0b8240770720e01b84131000188b440d8de4bb93005c1203b81c11c088198730c809d83188034619aab546a6d49a380823e4b0958962544d0d013c2028dccf1383204c00480539248194015,
0x10fa098010c44d87f00585f17ec1cc380007a1b13e97735ad30a184c2764d0bc82905ac380d8116141188b98716220c35b0b000b4447b0700800c058c809e7a0969e75645540003d0d89f4d6cb204c2c92180306c548db80823e5e4dd8c71bc750301161d61bce100201a2fc329c6028d5c00adf04c130408916141fc25b090f81258387b0d0c180003d14a13c279433520208f97937631c6f1d43ac7acf52b42ec6b4ab1bc610174858e4174c14e30146ae0056f82609820448b0a0fe12d8487c092c1c3d86860c0001e8a50da194020d11a033ceb0260a21942e90b004b4cdd1794fe9f9098ba60a2fc8b06016490c0180c0266247e8ea0de7081798726a0001e8a5356130be8a1092c1cbf10d1b8314c382f002b7d0782614e131860a8108095870e9126c4c4b00007a5c46f0d26acd44bc80b2620056fa0f26a3790aa194308780003d2e22904b23125e1c4c695411ec1c999982bcc094a2f7420c4c61103076250e11da3a4014098015be83d0aa194308786900306c4c40b0340b0268119775d03800e84061a110850f95e62781e04d6220016886c0c42d46fb0b30e0086a8bf12c0001e9711489f46f0005a21a8309111bcc28480465b0370c3b070005c4520711aa4086723125e7a4528116141684701c2187f5830d520e9c9722053082ed8615d23cc480310308e7681d80f3840f4e9005026164dc8015be83c6900306c7d9642795e283949afe6200016886708a22c4e30530e4c50aa194308780003d2e22913e86b12c0088a14c0c61b9878bf1183800e84061a0006292b02a028ed1d200a3e04b1790180416892c30e0001e9712864c4d414207603c00adf41e3e11202d61c870ac06b4360447d2f80b00580f1c20044446f0610d4c285f8b51be1883630b30e258bc80c0200001e971286284960025f4160c48fd1d41bce10bf21e378c11801480bc00adf41e20448b0a0fe12d8487c092c1c3d86860c61c00171,
0x10763480180b0ba0056f8076ae61c9aa154328610f04f0c00001ea7c09821c8987a1f80400a9bf0520486182b0581301701a30c0e41c037082620809791a400c0585d002b7c03b5726a8550ca1843cc380004f5a20ecc380007a9f00186037c1848889d30e06cfe00b614000d69432ee1c44fb180982480e8b70f20b80d1860720e01b841310404bc8280460e81903100c054050100580ac618120520b58713716006c08b0a1a400c0585d002b7c03b5730e4d50aa1943087827b0d0000f53e0a10760a01183a0640c4030150140401602b3f806c0889203a2310412a4fa1801500f3843784a8c31a400c1b05d0240a4169c50041303086a6141883630b10e1b5870bf61a0056f8076ae61c420005a21941da154328610f04f0000f43627d0de1bc05005026000520a13562100411f2f280c711131bc524d880007a5d9c03827101c42600823e5e4a69140c61b9878e336c0f026b111bc1d82401c07ec18010bf1161302286760a61c0003d0d85d84f86501047cbc8db1b42706c80007a5da3d84c00800c1b04c3e6110850f93680f026b1127a420be2ec0c61b98780216e1e47283503a101868bf0a40cc9805a0480701fb06000b443780a00a08400adf00ed5c32a154328610f04f30e0001e86c4fa5dc1d80919440052811614108caa2505ac38671022ba4798913333057981b1304c768e903b01e708000a400c438d58a10de3b8448fb07a0182380014801a18c12356cb0040261dc2247d83d3a40180a80a08e7680281007603ce100009eb441300007a1b0bb9ab286130198732601681201c07ec18c380007a1b0bb9ab28627c13046166374010c44c81d03305e0fa0985f89060e001688110361306900301613c2eb0a30e0001e86c4fa5dcd686500013d6882d0520482ab0e2383a0850446220001e9ad27e1740eae62ee248140230740c81880602a0280802c05630c0902905ac398680009eb44480461663743a066,
0x10e05d82ca321b2270001782ed1ec23a322966cc3186e61e2788a83c09ac441080a11611433b050040ecc98ac0d2c240e84061a2fc1a0c004c0881201c07ec180b094000b440782a0b202c818015be01dab81242a8650c21e38461c000a400e0f4030471120f40f9da00a1641500f3840016883e13e13c0604e0a0c1400adf00ed5cc381242a8650c21e000290040060b40ccd3a4300656c0b800ea4d81968590323b8b40ed2ce0010953407a010f31e53c8000a213a2851241d0063140e80f92e07a7480284e0000200330f0a00380ba3c1e23c07796942c0800a84c006003a934361c13c020d11a033c4b851000511874470981c00a80e02e9692716d576961638040067dc6a13a5744f963000ea4d51ac34e0721280411f0f23845b94635e3543b0480002918fb796fee1cbc071076064761622c20010920aa2e0e80c01534cb480003a8cb5a5b00330907fcee00068ade4bc82603207ce59c91820000471e41c4341181903e3b0b11613140180503d3a41641f30525c040028130b40918315411ec1cab84a6123941ab0d000b44420001486ac090091986503929c0e2634138ad00043988b1362ec7c04810012014098cc3283941ab0d19aaa51591c6224c952a27380c3c138ad0b4091830005a221000adf00ed5cc381042a8650c21e09e0480003d02a0d06017904c0586100a3b474802813002b7c03b5742a8650c21e02013cc386f0980001e808024300bc9423500a8078d200602c2e83402c078e100009eb44119870de1300003d35a04030add4da6f80d9fc0580ac618120a01bc2600602a028080331a400c0584f0bac28c380007a6b44f8230640c4618120a00e81182806ac34002d103c0581a0c02f211ced0050201bc261873843480180b09e1740003d35a0141980900a040662a007408c1403561a1c857098114288253090e23fc3a0660fa23d838270c81cc19822048c18030155307895709f07cc14002d1,
0x143c0a0002d102c0005217605a158198201ea0a81d8015be01dab9870248550ca1843c0100181d24a7359481517c940b680014890414804006074921232447300a8be2d8924000a447e0980200303a73c0a8d80ae1581982017c94cb78f70540ec00adf00ed5cc381242a8650c21e0002912282400800c0e9ce6540542b8560660805f16c4963d81503b002b7c03b5730e0490aa19430878000a4486078070170e0054e89273a0498007522860743800e02e3c47810413e0f982a5d2e0b281d00327e6887411c6226681102460c0056f8076ae61c092154328610f01802a0800604e07a040000a413e0583801501c05c7b8f61ea5ccd30040060302703d2823602b85634a0a81d8015be01dab9870248550ca1843c000520390201c0070171e23c077969208010018d019e25c2899913e6e42285902c078e11dc30ec140c0150401280582905ac38ae11b62020c35b0b0006b4bb07014203c0411f40c8897e8015be01dab81242a8650c21e294b94c20bb6180016884003a2dc1330d30e03c6a810000290bb0710500780b2f94240a81d9c2000b441a8284140208f8e101e354080015be01dab9870248550ca1843cc34000a42ec1c645026000b44360623625258583f0381203b18760c000520712de040002d10da21c898e261c1a4561af28c61d848001481c4b980f01047ca69140c61b9878e336c0f026b111aa1d82405908a19d828260440900e03f60c0402d03d2c00056f8076ae0490aa194308780e84061a0584a0005a203ce1187068000524cd0763e8dc00217e2310481a30c0b8630390700dc20988000025b0b87728c78bb8100200142714421837459846120c1d011ae0042fcdc0fa2c0068c302e0720e01b98838a1642286760a0584a03b1581a58481d080c34130220480056f8076ae0490aa194308780e03f60c0016880f38461c2d03d00029266b1f0680208f9512a0160a78340042fc45847000dddca178,
0x1632c6cbb8700640c04687a002b7c198e606407015029050098003196365dec786b625c78043100786acbaaaf4801dc500015be0cca98000540a4140260000e5239774fa1ad8883b002b7ced83325204415029050098000700120e80480505a0e81a0355320038f3196365dec786b624c8588008064b5c2f2b12d45143f0015be0cc508070540a4140260000e5239774fa1ad898313641e41903103207c9092025c018440420b606c00adf0662001180a0200a81482804c0038f177b1e1ad908082160e80306404ea786580000cc6d8800820e0d4030ff0e263c6480000cc64043122120d0030ae0e42202100000cc840431621608ce5023001c780410d05aa391181b5202d8c382f002b7c2e0b90440cc1502905009808800b1f65c3680b00800c0e940088425160220a62bcaa8070a466d0a0000300541000b05a000d683300800c0e80b086154d0a260382648321d024150cfa2002c000d683705a204090003520a83f81000069c1487c00e000d28280f6000001a304c24d8981100132812b01624044004c80484758881100131c1111a61e044004c303c095870110013000e11961a044004bf036461858110012e80b091614044004b802412d848110012dc081bc610044004b501e125838110012cc0386860c044004b10000246504232a831748870dac38649003d262ce9005290b703086a6145116a80217e6a8ba01a30c0b86305a07a0e41c0370826200e08e0446681d00301e0740c01504003010810002b7c03b570248550ca1843cc18002d102c61c16800148045021921960240282119440126ab8036045851d954e9716293e2b846d880ce204985679f945a4798900e02e0900f02904c2d43106c6160085f9b41f2068c302e18c1681e8390700dc20988078c00741a227e3f86a05403a2f49c8431a60a81d8015be01dab81242a8650c21e6220016881630e0b4000a427603c078015be01dab9870248550ca18,
0x1ac491c058040060745e0d605e1d4828a921c28c0805315e1785a07e00e0080681117e2e0430300387180a35703005561037002b7c1981b0160a81482804c0001b13a0260680995902c0018c9ab0360240282d0460d0188350760381c05b03639c0f0782241e84683003851d6d0a920a1d4021f806400c0b81d0be4404101229c6d4518101e63c8e204f0a00281080217e2e45582e1ac02c3f00714c0580411f3b86ec63a0f3a8b041781802a0801b1c6028d5c2e0220740340880006c4e9aa9af06e0195193231e3240480505a08c1aa9b06e0843c9b2154afcb7a0d5da9d162257000c65c338a0109f4bb8390d6c6d90b1648a0e0cb23a03207d1992e00c3f11a2a40000238f32162cc799131106e930ce899008110071725980009d140288920a10394809091f35b69ac9a2f03200c65c668f41101080480505a0d0188350140843c1120760085f8b40bc2bc29a5401c958b89a31e63c8910040060741b0442120009d1406321c1bd3830109f4bb839abad68170040060746b02f0ea4145490e146040298af0bc2d03f0070042fc8789d01047cee00d0226ec63a0f3a8208e30146ae0056f833148048150290500980c015040030271910000d89d3180160080681117e2d85505b0364402f99d2d610ce30146ae20800adf0662901710928002cf72be1340601000e02e73c0a9ce24a4900201d17a7c82a89b0240a81482804c0001b13a8b20bc0100d0222fc5b0aa0b606d708855785b8e30146ae29800adf0665640b02a0520a013000073149a9a4763402c9400d022620e30146ae0208f80b37631d079d4002b7c1981a3860a81482804c0001cb536b691d8cb1b05c0240282d0463980e0800200d05080706a028a98002520440071e632c6cd581a05e600c12e029061c00adf01a0c81982a0520a0130110000e5a9b5b48ec658d9770160f0188210740ec010bf0162a85581a30c0b81c83806e620e2800072d4dada47,
0x100641801823001140032b700608c0055400a17c0280c000d3001ade00608008000b100144e800048002428031e6b00432eb0f43f00582b0580183202702c03801a4f4848bc09811038020b72b910a6c03c03501e0240501800e0d00a02201a0900901001808c0e8006320001602b0320149092001605c030220282b839000000c648580728e01c1200062e000bb000018001a481c0bc0700600068e044a28110480018980d156034060006b60083b8020480018880f5b603c0800090601cd6807020002c280016800008000b06070868000200023f81117207008000b2e034d600d0200023e8020040785f81f0001b008004002020219060be440100553422185c0163f4b393daf402035d6827c5ec044060230001ac0f9c402606c0023f03a6640e823000d0c0d84c00206c0044703a14011014000c3c0d82d0160880010d0304b80582200082c0b81f0160010980500a02c0010f0140280580000e05010824001c7c0581d026000a180802e04c0024900600c0980028a0040411f00206c0c014016000bb02406c030007530267700f0002f2004e30010260013e00c01804c000360460e80f0000120882e022026001c781c0600700980071005853016026001c101210404809800700080af825026001c901145c0900980072004051810026001bf80f2ac03c098006fa01c3f007026001bd800140000098006f2034068130220003881e37604c0017503631c098002e6061078130005c40a1d4026000b780b028d5c0980056200400adf06602c15029050098001ae0262900d8120006ac059b515668ca7172016274878820241e8468300380681a80a0421e0890a602c1dcd583a01047cee1bb18e83cea05c0440080681117eb50ba99b0a404c0c0150400d8e30146ae2800000006c6bc0623100675c0e80c08634c6a0540004ef8f10648c0680319719a3d0440420120141683401470c188000720213e9770d6c6590906,
0x13600040101202000000078000090004870042140100c00162c0083502803c11001000c6c0019f00008c0034f0040680100b00e000830010a8008004530000100080800a018000002740091801b00e054118030040009f8060860180014100a2640300027a000b580000a0012380749401400241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_6 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_6) (List.range (2 ^ 4))

def c_Kw_6 : List Nat := [
0x1002250000089000000000022300000000f3002220000000000000003c800002210015900000000000000000158000000000000000000003c400000000000000000000000000020427881573c21f2b8ad000003bc00879563ba1d000ed555540000054cec00000870ac00000000000021b09952868eb0021900000002180000085c000000000000544002ac00858803a8008540085213002122a81a540a93a54f53a118400083c00534485320e0000052c00000a80020d1fd4a83000000005240082c000e81d29c331f8e839ce600000000001f4000000000000000000000000000000a600000000000020a824000000000000294000020800000000000000000207000000000000000520000000051c0000000000e5184e41f060518000000038c0038800000000000081a05000a48100051400000005107b000a380d4300000000e1000008080000000000001ea015094100000000005007911ca23805f17800000001e0004fd3e4f60000000000777fdfe7f4df28400281fc7ecde374dc1185d0013c001fa7e5f87dc0000000000000000000000001f67d5f400000000007ccdb0000000000000007c9f100000000000000036800000000009f0005c4edf000000364000000000000000007bc007b800001ed4e9394e07600000001ec7ac00000004dcd80009e7a8000009d7a4d71d49c26c004d8007a1e71d1e600135358000000016c00795e4355e378934001e17813377c0000000001de0000077400000004c931000000000000000000007700000000000003505a000004c000001db0000000000000004bc0076845000000000076400000730000076072269d74b800000000e400759d5751d311000748994b45934c320141100c060200c004020100b,
0x13f8000000000000000000000000179000000000000000000000000000000000000000000000000000027000000000000000000000000000026f00000000000000000000000189b800000000026d9b0009ac00000fd00000000000026a00000000679a400002680000000000000000a40000000000000000000000000005e000000000000000000000005dc8600000000005da675d4fc000120ed749997300265990852d8000002300000000000000000000001720b0000000098e6298400000000d0285c5709825f1986521083000005bc000000000000000000000000000000000000000000000000000000000000002d400000000025e0000000000000000000000000000003ec000000000000974000016e2d000000009725b000005b4000000096800000000000000000002590000000000960fa000000000000000002570000000000000000000019256000000000000000000f920a550000000254000003e0b30000094e520000000063944000000000000000009416c0024f5ad6a938000024d0024c92e4a9240000000000000000000000000000000000000000005a64800000000000000000000000000000091c000000000168918002ca45000009100090c00000000000000000000000000059e42598000000000000904000000000000594009016400000000b10016358800000008fc008fa3d8f0000000000000000000023b0016112c4a1263a002398e2378d80000000000000000000000000003dd600000000000000000000057c0000000000000015e00000002358d0000000000000000000000000233000008c8008c400000f600000574b03d4000000000000188008c22f8ba2d570003d22c8ae2a0000056caf0015a002298a22789800,
0x132eb76c400000001bc000006e0dc9500000474000000000000001b0ad854000006bc000000014c520002e000000b4191b4000006c0000047000000000d8510fc00001ae000000003e2501b0000046c00000000f40d000ca0000000000001adad400468000000000000002b40000000000001ac000000000000000001ab6a919000000000000000002b300000002b200000001a9ac5a800000ac050abd18ab84fab5174591500000001a769aac00000aacc900000001a5002aaaa40032000692a81ac00a9ea668c0000000002a5a90000011400000a8cc7689a1a8aa144c93001a067c4e67912248c600000676a0a7d9c44510244000029e3159b66a9d664c40d4002429ca6c0043c8f660000000030c00a680000000002990000000000000000029800000001970000000297001960019565296000000029500000002940000000000000000000064e930000000292002916486a0008e309910000000190a40000000000000000000018f0000000000438000028f4368e4308d000000028d0028c00000000c142cc0a2cbf63800000002f98d0018c42909a2a894208c0018b0018a62400a228722d07000000010600000002862f6851a400000002f04da100000000002836200000000a080000000000000000000000000000028100000001870000000105a027f00000000009f80000000000000000000000001869f400000000010400000000000018540c00000009f0006100000000000000000000000000000027b60c0000000000009e88a000009e4009e0009dc0000000000bb001022240000000608ba2e400001810010140276002750006813000000003fe74600005fc88002739c8002e17e0f000000005f487000b70000000000002715f17b5e800,
0x1000000000000000c14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003047440000000000000000000000000000000000000000000000000303740000000000000000000000000000000000000000000000000012b0000000000000000000000302000000000000000000000000010cd110800261cf000004a9ce0c42b088170000000301c02ff000000000000000bf8000000000000bf5cd0000000000000000000000009342fcbeefabe6f8bdc00002f6bd6f400000bcef2bc400bc1cc72c00729c9001c800000000000000000000094cf4a52849eef71dc6715c4bb800bb400bb2eb002ea70ee9ba0000000000000000210801f0781c709c149897b9ee6701bf495be000000000000124b96e4b8dbd6f1bb6eae2161b9339b8259b70a810002e105857092e048c15b7edeb7400002dcb6edab6400002d801c0f05000b5ccd0380a0c2d600122b56d4000000000000000001b6002d30000000000b4800000000000000000b44000000000000b4000002cf0000000000b38000000000000b36cc0000000000002cb000000000000000b28000000000000002c9000000000000000b20000000000000002c7000000000000000b18000000000000002c5000000000000000002c4000000000000000b0ec200000002c1b02bfafabd001b5000001042f00000000006d2bc00121aec00000000000000000001b36c800001200000000000000000011f0000000000002baae4000011e000000000000000ae00000013000000e0401c40000056000000000000000330700005500000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2b094b0d20000000000000000000000000000000000000000000000000000000000000000000000c200000000000000000000000000000000000000000000000000000000000000000000003070000000000000000000000306000000000000000000000000000000]

noncomputable def c_K_6 : List Nat := unpack 10 c_Kw_6

def c_Sw_6 : List Nat := [
0x15300b9139b50de3b16200014869d098005300b9131b50a284d60000148695090005300b9129b50a28496000014868d038bc2666f40380e036258df924001d49a123f36e0112624b49492524000490cb6b4152002c00db8cd34a38477055588aa0519520a8b0c0430a2f4000d797536c0057f9b619a6a5038f123eb208a87b100049628086145e8001af2e634800afe1a4335581461e0475631150be200092c5010c28bd00035e5c512001084334cd0a014e0f95eab314a890d9aca010c28bd00035e5bd2c9cc028b80948ce2f60c4bc9b736c348dc042010c28bd0005606bd3e25800a489772ed5d6ba5742e72f600038273370004210cd34c96477055588aa52c1520a8b0c0430a2f4000d7a7936e004210cd3549747891f5904592d880024b140430a2f4000d7a7736c004210cd3509707811d58c4592d080024b140430a2f4000d7a751a43495d8cf5f6be97caf85eec297e17b000ac8bd2da2f60013f9795b25ec0017b244b60bd8000de334012ae19a254148ab0a8b0c1502102c0014c0404fa6d4291751a4aecdc1b736c0509117a2f29c160000f0e5ec012ae19abd5792ef6142b4092c50425e40b270000a602017b36a32d34ac4001e1d5597a004ab866af45e272ce4b0a158049628164e00014c0402f46d429174580003c3aa92f2470a800255c33579af0394720e3b0a5820014c0402f26d4290fb580003c3aa74e06d8692bb3706dd3817b2f45e40a122001e1ee827d5a69f4003c936a6d53e80078eb2968a7d000f1564ad04fa001e12c859e9f4003c158eb353e80077cb196627d000ef562aca4fa001dd2c45929f4003b9586b213e80076eb0963a7d000ed160ac64fa001d92c058a9f4003b157eb113e80075caf961a7d000eb15eac14fa001d52bc5bcc28002b5576b7585000362ab96e30a00028d4c2d46140031427d59c9f490814578b08daabb5b6b2d572d75a4a60661225beb015fabe57a003ddb0a,
0x13b487037ac4000a600c0a857e028179320b015cc092d30e0a4001ab14841c81a353041107f0430142e0c012d264160058092b20a4ab1030006ac5231430e48c5c871020035722e35c40038f31421a564060320763cc0800d3786ecdd0295780014c1b2442a00ee00a1722645c132130b24001ab148c50859562b261d1400d3ba0241482e36a0014c00c0642195e000356292090032640014c02e2b261d1400d0524c8da80c0642189600a3bc2e0c01d6578000d58a4628424818005300fcab1030b2b142820d4ea0e15f000356290848093bc02cf01df2647780010e8607740592e1a61648184430400087314634c80048db016024148711722a00c2bf1a61648195607eb14eea81446ae965000082a611b83c5785c0138c313e014910971b68d90c9fb2f400004871686815028eb56c0095700861489509a1240e320330ca5860006e2982f40003897913cac0d5237004ab82112929c53416abf2941ad5f14807caf4000715606a8528dc004ab8db039034af0208300ca0a8320211060584103306837000298058044490a157e32c7e1141c25e9620000121c5a19751b6009570d20720695e0410601941506404220c0b0820660d06d8005300b0088921beafc29085226500bd2c000002438b432e68d8012ae4480e40d2bc0820c03282a0c8084418161040cc1a045000a601b81709e17d628350443149e17a57c000048716865c50c80255c9641c81a578104180650541901088302c208198340b80014c06d05031ca12c207a0ac480a02f4af4000090e2d0cb79fb00a488fd8dc1b61142e0002ecd0a3da0b0001054c036432b0849a0b57a00004b1b6206ad1a8104708dd1b23500084a9a22811e8501217b002334870004fac39bbd7e0e089c018681760001d03c88d529a19e8040630f400400c07c0f01d036003a931469050d130052443746e0db08a1700030e2f11ed0a0005300b9141b50a2851600001486a512800,
0x10dcb087781258a009570420725580d2bc29c53416abf2941ad5f14807caf40007100c294320a6034af0320005300b0088922f4afc199420001c4bb30f06830c4f95606809c1e2bc2f40003897690027c199702ac0cc6e0000e36e4d50a50c8014910e12283f065ac4402688bb9af5825e82f05d0001c4bb4802f027c1a00255c1081c956034af0180650541901088302c20800071b726aad98a5066009572240725585301a5780c0328330681141526b0422100b0b50744480029806e05c27ac506a0886293c00a488970a11be514ac17a57c0003897661f204a100255c9641c95614c0695e0304d80a832033068170108840744480b26a4daabc002980da0a0639425840f4158901400149112e1421ec2f97a57a0003897661f2064695846e0f15e17327e0e8890a84be09c6189f2ac5e80007161f204bc92e206734001ab55c2a00292246e28c64066194b0c3d85f09e05c1bac514a4647e9205940014c00c0380095700861489509a1240e370b783306882c9612e150af0bd0000e2d08ab0f30121604c03b01425c1797c25a0340a8000e2c3cbb92c00e78c6a0bc3e2a50abab958e7cd4b8f2364b257e9b70063094c95200c34c070cc5081f0648b608001491237146320330ca5861ec2f84f02e0dd628a52323f4902ca15c0b8da8005300300e2bc004ab80430a44a84d092071b85bc198342585e8540000e2d098712e00e4ecfc9f83ee7d80014465b1906980b25c34c2c9020882240010e62ac6d9080326482c6e800684c3a3d92c416811552684ce86c2a2c30680cd2f0a6034af0e69032f400038b423562a0051862605608f2c805e0ec9680d0520c8062bc000a600c0a830eafc99098258000d58a420602c989862b0479641de0140bc1d92d01a0c8062bc000a600c0a830eafc990f30120a4818003562908512c0167449600021c418854131e604079a2b4548a400212a2e4b40800d1e60ec1900c5788d119a7b,
0x10320615f803026308a90060281f0648b60802b8171b5000a605080255c0218517a20689509a1240e190178150682ec411560001c58b839246040068f52021843395b2fc02c3908807012c2188701425c9900924211849011058afc3d0c70501b56106009e05c1bac50001905d2981425e81a0000e2c498831606401c1c8da52c8808f2c80e622c2385057c1684507e126af4f40130f60391301402a06436011124118502bf004ab80401a6145e81912c0681f4738e61ca0315e0822ac0003889f142580960340088e8250490908e400071a96209200e03445dcd7a8c3d68595aac100604c260d42ac010031c132055437ac4004ab80401a6145e81912c0681f4738e61ca0315e1c024a2596b1ef1b00003889f2820e40190d2721a44f00713e1fc2888308e140410130fc24c1307002e13c301842ba040068af1e815d6284c0f60382101404a250140c70f42242200b0e22647f8392000284b82f0660240a8761200ac1eabd0ee3141103557c1e4898850a4b00711141f832d622c2004ab80401a6145e81912c0681f4738e61ca0315e1560001c44fb1514000c6009d2184e00003a696d381b13f13e00c458732184dc0003a68ed381b13d10600c4505a0d24e80003a68ad501b13b10401c6a1e23c24cc0014428511c3d8071ac1d0c605b5221d486800288d39aa1426900f43280713c1a49c10c13626884000288d39aa1426900e42f82021a7b00200603e0780e81b001d498d34e286108080af1e86e44b8345c2b54ae0000e3474848390164bcc18721100e02584310e00087310624c598f0050660149109f2ac30c1383c5782846f83328cac5372b758c2804802b07aaf41c97a0001c4bb03400a4891baf6004ab80430a44a84d0920720628c64066194b0c3d85f09e05c1bac514a4647e9205940003217d068a60bd0000e25d84f0390164bcc18ed0aab10390881d214d6003809652c2188729202902932012484740ea,
0x10d81f4062bc1d8550a986f58819131a64058afc7d97618c18c542622e231031001120334888813989941d17a001d49a5b1068a6b1a4178b720a8012ae14e0f95e8300542b0092c502c0014c000358aa9560a06f2a98d509e0c80046699f1022f44e0200080180f81e03a06c6618a1220e8500390c418c1a8220c82c8278241205ec200780ba1795f17a00050da5b4568cc564009205a2a408abf010c28492604c25c4620011203344b8b51082a0b917a0006b18a96e2e05dac0d872f027adc0a0004ab81802a04205800298104000d609e54caa0d52aa5586b84900255c2ac2a2c305499842aa02825e810816000a60411b600a488490003585b8b8176b0e5e04f2a65506a835897004ab8181752ec680a017a15a0496282102c0014c0821a4000d658713ca99541aa0d65cc4900255c8781fac54300d96121041e0615f8003586a8d70a1104004480cd33843c005828fcdec320052444f89e8002dc5c0bb1788fe13c029220485ec9f13d338004480cd2202c8200320bc1741a0110580888d97a44c0640c2bf0003401000400c07c0f01d0362554c05008eaf80014368c6b41c8312f23389412724c5ec1c82e0005d8b71432e09f020005244c2584014046000a19762dc5c13e1780720c4bc8b24a8949289104a66740089019a1341700068cdf1bdb159020d0880b20625e4e31c538870cbd82e0022406684d0f0001a337c6f6c54bb8323702400027305c4d4458472360886287706413d5f06501c0941b2c204c0fd62819030afc018131845480301402a1f0648b60800d05702e36a0014c0a1004ab80430a2f440d12a1342481c320ba0722ec411560001c4481341141f8d682b1201d95e86501c0941b2c204c0fd62819030afc018131845480301402a1f0648b60800d05702e36a0014c0a1004ab80430a2f440d12a1342481c320ba0722ec411560001c58884f26c3003f9ae10a44c3cac00ca038128365840981fac5,
0x125a03411827078af0000d05300600ca2608011044a324f21081287d014738bf8140424286b8200080180f81e03a06c07897054afcbd000286c5988052372604118102b82bc7a10001675c388991fe000a180320c8298a8402469cc0800d1ea404308672b65f8058090461c844038096148850d70400100301f03c0740d80f12e10c43800286c59880050281001c8d1256338bd8312f22104908205c050118002869f04b8052440e5762ea1204ac689272f6050118002869f13b8920800e46892b2505ec0a02300050d3e279108344930140461001c9c21205ec001434f89d4410312f2718481c538870cbd82e0009f0bb8390625e52b95154e0a04a24e2d45a52688f0022406688e0607914281c0180800200603e0780e81b12a09c1e2bc0001aca603957ca601b2c22f40b80014335b2ec3e8241205ec200dd0b81150a000286c3a3d830014104bf8330c83b42aac4264024148e805aafc7506e5843bc092c5206000a1b166206ac1509c08c2441d00119a318318aa0a6b000417a00a488db0d24489645e82a20c354120902f696067b0a02c0c01000400c07c0f01d03605011800286d2d881ac35408448846042014910242f66d8692244b20e8180011203346206220c3552c0cf14e0f95e8086145e80b0391164d41000400c07c0f01d0360501186400050da5b106261488e150004ab8e51c838ec2960800530208290fb0fab00001ac3546b80b00255c72ce4b0a15804962816000a60410522e8249600003586a8d72a60fa0d00897a1242d4420003586aadc030004ab83e80c5783b0aa1530deb101800054caa0d61ae3542483594b57c40c00313356190168a957e0218517a000df0d783405a2a55f8086140c05a8841505c81a8220680441503927e2f44e09220c3541000400c07c0f01d036330c517a57c000a1b4b620d198a821004ab8558545862b4092c504205800298104000d62a65506a84f1ae06000957211,
0x15167a80181301e41c3a0004fade9c038e2ee1ada483c00a4292393f04015c0800d2bc614308670160242b1db4f851cd38fa3243641c04b01000c0980f18216c0027d6f4e28bb86b6aa0201e0052148392393d03e5b0c7a43556388198090ac1d8cc86220a1680400302603c460750009f5bc37a70c5dc35b4f0780158b2472760787b98947c66c3b8004fade8bb86b48e0e58980800e0380105b1821d4460030262f8b201b0e83580400f40018cd00004fade1bd37e714e38bb86b692d3daa8080780164181d2be41052118168650b400400c58c5f1be2480400695e30a51cd38fa324364308670ae02c04b036040541c04b0ee66c7b9880e600c5f8c10b601c0700f0040500027d6f0de9c538e2ee1ada7b550100f002b4a27c5012301b3321888285a00604c0788c0ea1d843843016024e81cf2540080a8004fade0bb86b69e0f002a46276050020062c82f8b11613164944b00701c0084e98d0062fc8389b134003a9349078c5da544c0100100300803e0780e81b01e25c001430042f44e046122204888a905aafc008cd3421e402922048240bd9b61a48912c8aa004ab8748300a6b00558545862b45601258a888d9aca0460504b820001d48a1a47010009570086145e881a254268490380035829011805244090bd87844c0640c141544288350280da1782e84d0220b15f80112033550a5512e214d70000dc1f5612980a21fc601360600800200603e0780e81b12ab00bd0002866b40a005244090bd87844c0640c1fd3f83794e85d09a044162bf00224066a9c4a00acd68001a0a604987e1144d00b02105418c850d72dc65c9da823ba0241180a39c2e80a0520400100301f03c0740d80f12eaf4bd000286c5818001120334630aa0a6b00d615a3686d40430a2f4002c3d9c35e0a81f14957a40c003113560842b8fe04604117a2e45a8b13900b3aa750e99d24e2000a1b110060500089019a6787c0110d82381817c,
0x1100049628f023ab187891f590568da1b500a488120902f66d8692244b296067b0a000294d78141f242d209a30f40013eb832ee1b523837634040038021b0a3c4e98d0e66202d105000511a5346688d481c8080066512388d1620100300f010654599170c0610ae81001a10918a763b015c0582a040050050b703e0240aa780009f5beb837125dc36b4a68cc398c3526acd691f03c008429230400066251d88d4880001d346078d552080803cc04010150100100300f0802fc4099f08c400578004fadf4bb86d6948f81e00348c91083a1108400c5f1635105840003a6940f1a4a430803d93f130020034de1bb3740038f32601000c858301fe1c4ac800e3c00c8682a1e61604c00021d04c0f80317e07c468b10080180f12a0040540400f16645c301020b20013eb892ee1b5a523e07891922003212080050b70b02242200000cc380231b20e074050b70b05f444844016024e81cf2540540380e004020078da52a5a06ca9248c1e8d18f92165940199531e9080027d7065dc36b0e6a4d59ad03c0089192281400604c1010b2ca0100303003c0500402a0f207440911166458052833ba0bc9900902a1184887a54a1808a81b32e34c0700f0f8ad0b71ac1f2a980027d6fade1bd37e700e0dc3389714e39ca9770d60e00181303e23458800ea4d25aa83c2745012183000e0380109637e490de800ea40f11f81b3d2a291f81b00e0380100801e1d0c59620280013eb786f4e29c71770d6d25a7b550100f002a460729141005b5202c40380e004b98007526aa0f09d14007290c0f80701c009729be001d481e13a2809040f00400c704e012512c003a903c48c504040570200347b1040c219c058090ac4c53f8a42302d0c99f207012c040030262309c80701c03c0102003e1c8440f52020780027d6f0de9c0386714e38bb86b692d3daa8080780158b247054040068561ec57c820a42302d0c98da0c219c042304ee38151a56,
0x113e5d9a480801004d0a85358053035abe4180f95ea1d0aab1007800072294058b00244240c86c02202cbd2bf008038250490901a00301c018af0078030280740d8100000f13e97761e27c0a9091600100704a092120340060380315e00f0360407c19d0022406684d0f00480001a0745e94c0200060500e8000789f4bbb0f6f802c218fe3fc078a180b2b22645c9d94f40840200e0941242406800c070062bc01e00c0a01d036040050b80764b40688603e0240a8000789f4bbb0f13ec5009001120334272ac2da3900b87004c644b38120ac03d6297a0009f41c97761e27d23b146340842f81304a0d96102607eb1401019030afc078000722841002551c5980200e0941242406800c070062bc0360404a0280d4004480cd3300ac1eabd2f4b08078000780e58dc878f827c0f14f2e64a416abf01e002dc0a503439009227160a244d819030afcb328d26e01c098023cc0941b2c20ac0100723d478a1c0f0bc3ca79d4301a36e0402701706eb150588f0022406690e2d609c8d00002ca600601c09801807abc2f40013e83703a049138320220b15f82223650c350280dab087204e02e0dd6281541623c0089019a438b5827234070260065780000b2980a011c07abe2f40013e83768c068050db05e0ec9680d10c07c0480061ec518d320e3c048038130043583a10729e0b55f85b18287c092c50ea230a886e58403c0003714a0583d8130040022380600c0400024901c0380800028a04c098100000ec0a09501e003a98100141053a033042190748535803b42aac4264024148e805aafc7506e5843bc092c502c0501180035803c5988d48a45c301020b202c1501d020100702a41f46a05a1aa36e0c0521a90062f03d80249ea6c0980801c03c318c61eea7c310c42d8698050b703e7e94d20a034af0178330120543b19a0eea783c9a11c4694008cd0700d05383e57a83835abe15414d60217238b050d06e5843b82aac4,
0x101e001a30000fc0000780068801037ac40080025f0050a2b000200096c00c282be00800259001126af4020009600000000153000c0009e0081940982506cb081303f58a0080c81857e03c0500014200c6800f0140005280100a488040e309c05c1bac51441a81406d5841782e84d0220b15f8011203344720b0720a41391a0381300300f5780000b0030280114c0092f40001e00a00002d4c0200002781c80402a00c2600401c128248483d00500301c018af00781b0200201480007827c048312f23389412724c5ec170004f85e40430402008c029220140340089019a0481583d57a0881aabe2f40241c8080009f04f83948e5e00a88302811c282be04a2501406a1445e9610210980180e00c57803c0009f0721b49d17301a55d499f0034ae137ab240c5e96380f00027c1c86d2745d40500524438c270170e00983493a58a80ca21a40cc6c07598e3da03d618011203340902b07aaf41103557c5e80017613e0e4bc1702760244d1080321b00884d0bcafc0780702600983b0660a040189792d45a44780119a23822827078af0bd1c21205ec170004f827c1ca472f05c40401755a5b43802632259c6d8b0212079010de00a4880d0210462684d90801000466812048240bd82b07aaf41103557c0540502f0764b40688603e0242b160008038250490901a00301c018af00d81001eb140000b5300800181403a5e80003c4fa0a403813004278348260e005c2714558a7b8c70eb360198d21442f4b0c0000b530080078000724e89e06d2de08cfa9961e46c4bc1ab410b240381300427c0a07f0a2b00128940501a85117a58400005a9804003c000360724e89e06d2e608403813004278348260e005c270e358a7d0cb0f23625e0d5a092f4b240000b530080078000724e89e06d2ea068279ff1bc660878002f0de5bd9760d60482785c08a2381383c578090bd90f0440d55f001120334cf0f80221b00c80f57e5e80027d,
0x201c09802000010028030000006c0010005040009d0000009f8040e60100013d00a1680280027600cc80030140022b8011800040500089e000458000140022580411401005000892014aa80501e001a90030fe00c0780069400423801]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW2_sound F_6 c_K_6 11 c_Sw_6 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨4, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨4, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨3, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨3, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨4, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨4, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 5 => (21 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 4 f_6 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_6 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_6
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_6_eq]; exact lower_6)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨4, by omega⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (6 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_94856__k9.Helpers

theorem PEqualNP.Outside.V_meta_94856__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023254538752955798149238894219433279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023254538752955798149238894219433279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94856__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_94856__k9.Helpers.lower_0⟩
