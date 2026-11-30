import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94262__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (4439806073713929773043855888221689687 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (221524479188341591 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (320017239 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (4951 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (51577687 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (5407 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [14]⟩], 15⟩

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
0x1001600000057c0000000000ea000008be2e0015e000000000000000174008b4e90022c0000000000000000015d0022b8a80000000000003a00000229002280000000000000000c42a89e2639e252a485000001700000029890e60000000000000005722300000888a80000000000000a72122156d5a002205661f0000020c1c878a62948287400870002900086ca3205580008086a190015700000860000021785800000001fc005587e28955000001f400000a10021508d5416c00000001f00039400000a08505a00000000000000084e1254d5254459540000000000000000008461000000000000000000000000000000053c00000e427c000000000000000000020f000000000083800538005354c000000020d1ec0038e0c0000082c001ea0a38a09386080000081c000014b00206000000000081479810003814a000000014927800000df0000000000522038094700000000000000000000000000000000000518de80400374000020000078515ff001fe1dc0000000511fd370db274da001fc50d423645815c000000000000000d80000000000001fb7e80000000504457e54000000001f87ddf64fc007d4007d0004f8007cc007c8d71589c000000ec0026c000000000000000d67c400001f04f53c7bcd54ec554e9394e0440009a35137265ee4d87634d35001ed001ec7ac007a8001d400001e9151e800074001e7799e514de478cd2344d026052001e2785e077c000000000134001de774cf00000000ce771db000007680000000000004cc000000010d3200000334000000000000000000000000000000cc000cb000ca4c4000007300000000000000076400000001c80000000000000a0004c12f4b8c93201b03c1a008090140a0040306407,
0x1a5400618000000000000000000000000000000000000000000000000003d0000000000000000000000294a4c0000292000000000000000000640000000000000000000000088000fd00000000000000000000a441e002900028f00000000000018500184a3a8d00000000000000018c00000000000000000000000006260d8200181000000000000000a30ada2d80000fc00000a2a8900000a20000000000287a1800000005fc47002850017ea1283002820000007400a0400000000000000000a0046000000027f0000000000000fb184000027e00000000000027d000000000000000000009f0000000000000000002b0fa000000027b000000027a9e40000278002779d8009d57d00000000005f000000f921c000017b5e979000002ad78000009d000000000027300000002720000000000000869c400002709bc000026e1826d000009b0009ac002a8000026a0000000000001779a400000000026899c0017e66002650000000000001765d4000000000000000001780000000000009900000263000f83dcf65d000000000000000000002629840000000980003d5735ca5f979710025d9725b0025a9640000000960000000095e56954003d0f30025494c005c00000252000000000000000002510016f9424f5b8005b64e5b24d9324b92800924000000000248000000000000247002465ac009164490e420024190000000008fc008fa3d3c8f13c16a000ef5a4ee5a000000000000000000000000000000000000000000000000000008f0008ec000000059e3a000000c800000000000000000000008e5668e0000002c8dc000000000165000000000000000000000000059000002368d634000003b56358800000003b02b5843c3ae338ca318c000,
0x12f2fe0000000000464000006d1b2fd0000000092000001ac126fc000004c000006f800000001a84b6f400002fc00000001bc6ec4a000004600000000244901a4000008f0000000040094bb000006e800000001a03fbeefa000006e435be5176e0000000000000be000bdef6000000000000000002f5001b700000bd0babcdb66d516000000000000000bcaf10011500000002f0bbeeebb5b400114002ecbaeea000b9238b800000ba4b7ba1b3b9c8d002e60000000000b96e4b8c006c8006c4002d800b8913b8512b82dfb7add00111441b0000000010fb72db001af00000000006b800002da002d900000000b543ad8b5cb412400002d6b55ad6b1ab43400b50000010c6a8000008c2cda96a00069da6b4c0000000696d20000000000002d1000000000000000b4000b3d0b002ceb35a442accb2da3b2ac900000b22c7b18000010900000002c50000000000b1013b0ec200000002c16882400000002c0afc0000000af908000000000000000001a12c800af6bcaec00ae9a067cb10019e00000ae6b841c8b676b7000004180000000adab50000000000ad00000067acc00002b22c2b1000000d00000000ac19c0000066eaf19800ab800000004159aab40041000ab048228000000066400000000000000000aad03000000000000000002aaaa400000006600000000002a8a9c000000000000002a6002a500197a90000000000196002a300000002a2225950019400033a840000000000000000000000000000000064c000010200000a829f0010164800a79910002d6429d0029c0018f2bc000000000000000000029b000000018e000000018d40000000002b800a680000065000ff000006329962c0000000a603e0001762800a5cfe002966258861c00,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000351d40000000000000000000000000000000000000000000000000034fd3800000000000000000000000000000000000000000000000001d80000000000000000000000000d340000000d30000034b00000038274a9d731c1600000d2830d25d6754c600000314963105130c00d2000d1f46750000000000000d1450000000000000000000000000805744d0f42d0740000000033fcfb3d00000cf33bce800ce738cdc00cdb3500334000000000000000000004a5d3ccf32cc7300bc3a0e4381080000000cbc000032e0032dcb0000000000000000717492874527741cf49925cadce4932a48dcd0000000000001cc72dca30922485c9ca5c8305c7301c6031c50503700328089c4047274800dc9b25c900000323c8b21c80000031f06004084bf2f8bd0800602c000004fc7b1d000000000000000001c30031c0000000000c6c00000000000000000c68000000000000c6400003180000000000c5c000000000000c5800000000000000315000000000000000c5000000000000000313000000000000312c44000000000000c4000000000000000000c3c0000000000000030e0000000000000000030d000000000000000c330b000000030ac2708c1f06000700000007c10254000000025305001c2c13030000000302000000011f000000011e00000c0400000001391d0030000000bfd1c000000011b0000000000000001bdc100026000001b82e700000011a0000024c0000000104360004d00000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003570000000000000000000000000d5b55d5353000000000000000000000000000000000004b52c25d2b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003520000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_5 : List Nat := unpack 10 c_Kw_5

def c_Sw_5 : List Nat := [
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
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨3, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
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
  exact size_ge_add_one_of_restrict f_2 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_5 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨5, by omega⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide⟩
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

end PEqualNP.Outside.V_meta_94262__k9.Helpers

theorem PEqualNP.Outside.V_meta_94262__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806073713929773043855888221689687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439806073713929773043855888221689687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94262__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_94262__k9.Helpers.lower_0⟩
