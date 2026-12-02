import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126486__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (18374967889354812576 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (4043089312 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (52784 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (180 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4043089388 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (52794 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 3 → Bool) : Bool := (164 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 3 → Bool) : Bool := (183 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [10, 14]⟩], 15⟩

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
0x1798f948c0029c1f88d0f001755d3088880043a84a0c00000000000088400150962e84e79573489215cb077913ba0a81881ac000000dd711be8010c68c1800000000000000000000009fc9587f05c10b9c0c004821e9f800c0b01c02ff4e822874b814e7d00000002fe00000000000000025170bf5e34e4f8788009f21c9ee7a9e40029a1b86a78000000000000000000006acdebf2fb000008667700218beaf93dca53d8006a800786f89daf7782f66a5df9d61785800bd6f4000009d2f3000000000000000002f200000000000000085400bc400bc2ef000009ce720000037400370189c4934e1a800000000009c0b70491f1350d2da6f77a6e85000000000026d0026c0026b00000bb8004300042c170002f0005969c5fbb4000010a069dd47aec3380000213bac0036c002480c770295bc2e1780019c000016e125db3d6ea2d400000009a800000f40a06614a1269a1112040174005b6e9220655b087695a476800764f3144860d91d244cd68c00000000000000000ba2e79a40068ae63c87a760da0008575c00001a1425a05ae10758f14dc00756e51706e2d04783e6867c00002e483a674720d002e35a800b89691e4cc131084d99e99a653c2e132d0775168676e0b7d9c2cd674184646c000000000000b780066c0074c00749d1468a432addb7264002db830a366ada3bed9364584650528800002d8002d798c0066400599d0460b23b8ed362d6989cf82e0a826d54d6081b4782c4000000000000b52d3984003b0b032400b4ad1594c85926081d172847714000b42cfb3acd662cc73acb7360697ecab265eb225d410af28000000009700096d343ac0058c84b1c003a89f1d800b1a0565ec596962586592400616c830703f0140a044150980403c38,
0x1cf000cef3a0000000000ce502000007dc00000001f4e7000e6ce00070d0145800003370000000000000006398d7d800002aa000000010018c004cc0000244631c20000045400001c1000000009c0e80055000001f54c9c0000000009b000001888d54c000007c000005498b4c5f40d0396288ccd9bf158200cdf31eea900000cd4000000000000546a80008b624e5cd04209f334c00000061308c190d50302a70006b620ab61c3206c00a98000012f2fdf200186cc86a002a513c316f9bd4b82da912d000001cd4f4b1146f0d40c3312283d34d856ed840000000000000000000039242a8d2b7c6a2a84ff1c9ba7c0fecc2a05394d9072f18183900be531b97bc241572e8fc00cb4007b8000000052c458f9824a913cb14a12814001490023d1049a8f000349121c72b3f4d14a69f6e32a000000000000000000004a1eda7948ca4008edb751e3a6da9dca29c49e390032734111518bd8e29b7b14538e9a8df26002367ac0000000c9581c92996d400002986002cc8d7f00000a5e96000002f09922400513227a8000029500000000000000000000a5143003210000000000509b45f80000000388000000033caa5f72000293002926ce358d00000000a4400c7c000001d8ce320000000290a3c00a38e1000fc002318c31e5057c6c8002ef1d7a71c0000000000c6f1a7a0000022f0022e000000000000000000008b526001400000000000001b18b0005ee8d79f19c6000000000028cc5c00c5898c55250031400313c4b11a2c004ff108af0fc38000000000000a28002a62a2a0006c13e002294f57a5e4003802a5e0fbc36898a288a1c00084df1c2274400049226a1800002258930c0000000000000003e844c2c97001afc29776b8001a5764f1ada1709,
0x16580000000000000000000377dd800000000000000000000000000000000000000000095d9500000000000000000000003750000000000000000000000000000000000000000001cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000256955cb00000000000000000000000000000000000000000000000000952c200000000000000000000000000000000000000000000000000b040000000000000000000000002c0000000037400000dcc000000000000000000000000000000000000000000000000000000000000000000000000000000000094ebf000000000000000dca5200000000000000057c000000000000000000037100000dc000000d62799440d5e2088123c75dbc000008e3a5ca31c80190007255d64dc8946010036eafb6daf600002bcaedff57000000000036c318c556c000000000000000000009d31250daf6ada76800367d9800aeb650024fd92b9ae00000363d8800d87600035f0000000000000000000056857649fe7f5fc355fb93a4d7e959561576475eadeb6d775cd6c000000000000001c7641f963dc60783c0d47fad64cad0c3d6ab300000000000035992eb2929f8926b155ab0d6000000000024891e46556afabb5791756027551d2ad0643bd502b058ae039c53a0ad0942316b53ab00703752d475000000d3f4ed374c00000d2c080040b000002b01300c100034a1f83e0086c001c412f49003480000000000aaf4700000d180000000d1400000000000000344000000000000000d0c00d08000034100340cfc00000000033e0033d00000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037a00000000000000000000000000000000000000000000000000000000000000000000d78125880c00002c40000000000de6c3de000000000000000000000000000000000000000000058202]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x1516135592b67fc4a901a8e06e221908ae51c5840028b52c0206eb4d1040f5392714620dc35a8e2c0ab40028b52d7a8040db6980412e25a5262786709f1300014b28f526025a588f5da14cde90e06209522030096560401572ac6419b000516ac969af65f6024a6b4a028cd4988483da6619c8390162f450b3b0005d42689890c48da419b1a6d040012c5747e8fe1fe400b7828b4701ca60bf8000540b22f38655ed1804a054bc00083104204e1da285a024d61252b14920030702c20ad10049cc40a5fc581b701c52020306004003072af576af01610468606d9b89c6f4c44139a52a41742f06267a1981cb3b028cd430b3a00132d45ad32e42618d19166cc680007494e545a100457adb15e1ff0004b0fd1fc3fc4a9000516820250520941000083104728c1802b065007e0c71c51884e80024a2e58cb0714e5788994c49152e31d1c809004920ad80e01ea5d0b000c1c41157ab5050758ecb4053265c04802560abc0700f52e8540060e208abd588283aece02d27a4f29e0001de3b91b19288f5da5642b336242480b88000e929d121516345659b08f5da0a85683e5560540680c0001d0a314829487910222c1e9612c33818693db53696d0d9dbd36b66c0012731169acd80022b5dad319b0002a6aada5b360001cd2201b66e9100407303011c4d33a0fe18c0a335384c699f89b6229619c3566aad515600c00caad76b256760032bb36036cdd222b9570d89b037a07e2699d06364a0519aa43516cf07f9b067a0032ba455dacd97681b66e911b22b76c2d7daf37a67c0519a9f4512ce44da8a6760032ba4364ad1d92800650aa955325000c9d9fb4464a0019233e686c940032267ad0992800642cf19f325000c799db3c64a0018eb39672c940031b674d45bd0004a2ce1a837a0005e59bb4f6f40004bb35690de80052064ace19faaa66ed39a3335694d047e8ab676c943eb4511012806006556d499eb406740033db7a,
0x10a048daab446dc0030700920ab9c5e0a42bc13c0486c0ee3400701360c00838268018002f528e1baacd5eaba208ac409b06004ac4070701f89dc0060e57a0995d1d95505546785a0242907a9a92880240111614013c71000c1ca39598274d023d769590accd80021e4408883a2242a299c1f2ab3a8b9d338bf4d0aa0002d75f6bfd8094e2981d5aa08f5da439108005648a1102224492ada903e556760480cc33c0016f94e298f4ded35104c2101f2ab2b2cd90719e55a4947fb3d04a9102a8201744559fb11000ffd6f89329c5303a2296a00815686d11ebb46a08b10a2e88ab3f6227e926a4c3f2cd8002ba564ffd6f89329ed3412a440aa2e88ab3f03425c4db3b622001ffbd20e92cc49aad07caac480cc03e09539244000c083714e2a088111146298a3c1f2ab38e9400014e2a0881111462981d53903e5567504389964a0883d80d3aa4bd338bf4d0aa12300004e779caadf5aebed7fb01604c157e06ebd69c46a33611ebb4100ad2461547c1220c00f9559d801a2400f8f026c30412a44000b7d812fc0dd7ac3a2461884381886d0340012512ac1cac8b92025f61bd18810698584b023106e1ad47a721040f4e1a4648a001458081c091cb023106e1ad47a71020d30aa1c3000a2c040e036a9180834c55cab4e1800010380d9a451040f523a4648a000045ea1bed304103d48e91922810002d35a604a1100014580852cd3c0b12a1703240200006892c610080c4cf40a11412252d3e33b66a000ba84d0a04a84a1fd5640100007e566d6559000c64140951fb69c014039c63f0638e2800c648002812b642014039c63f0638e2808642000baa8b400134282b256cff9470040001f882845078ac802807010a38210671120440017551680026850564ad9ff12a6422081ea4748c9140800169ad301234b16415c5e80b072cece812a1280583133d028cd44602722445d9d00400002082845078045a40e567e08400175,
0x1012c35899db228ced8a1822303a00db37186de8810c60fe18c0a3351fe4fc7191967a000288092e89352124448c25093ae961aba4a9b3961ccb4cc0e8036cdc61b7a2043183f863028cd4c6a2d3066699f0000a2024ba24d484911230942469b0021191c60583133d20817c05839676668c1a6c318cf80a09d66a230138446bece8000512584a8941756c2010768ec1ae0009612a250eadaf8040001d0768ec1ae1101388c6740504eb356c2b9c0620f36620ceb942266d7c6b26701023d769582ae558c8336096070b091b4668104302b4ba0400080d1d21d4548b30005343a2280125d5e936004a9107222c27ebe46b267320558ab95866c0205994f5187984681466a62c0cb60096cf18880029a1d1141042eaf486ea8b7a8f5dee0920a0d855880d0424e8958173ec3801c2aa06c3480280716e2cc290230060f0228c2008001ac88f5dad580890067ed547e80b38025c0d0254880c054061674c459d848262ce40a1323b8cf19ab4e1ac99cc81562ae5619b0080005343a2282085d5e90dd79ef70490505b0d8002ac36f00741d8340fc0181500029a541142270a01bc94b5912e06812a440602a0309c0016d641388c67412098b390224019f819316cf19d8143ea4299eb35622003190742545d5e928e516f3c490505b6be4520bc140168091f701231cb192642ebe54d93b0c05e8e08196b241c1f2ab0ac3519b1a43467640583902c1899e84837e4f85f339022ab437ab102000474875152d78000084d86319f0272a42a01833a67803809b06004b9c7d1511c01f15500f4d00a88706a04a9100d097136ced88800bd41d0952270125d5e928e79ef45ee0936be0103a0ed1d835c220002584a804add5a4145af00322445c2a057008001ab3586aa3f400632254a3945ad75b6b496a2de5b0141ac80329a288388a30001396dad80a0495ac0030784142a1180001396bade0a049dab0033da6602a0a10001396bad4,
0x16741f07d8c500c0a829a5d088c51320b94500b18b85666caa80005144f2998c00439e3b4760d70004b157128756c500db37138de81384439e548491a71ccaa82e85e0c4cf4330396760518a1782f24f09eaf40449ed928121320380784060c009a208e66a184540691962e46a03e55635901a5740437d518fa1de1599b004000018152283a659cce31167400028a2794cee18ba9513a354000510ea909222464940244cb140720a18d33b028cd430b3a000b4e65a8b5642614b01b66e3a0810c60fe18c00242488919250092e85d84ca9552ac501ea4506e5f94b2f3002d30005ea5300217a0370d6a594ab1407a91579b4c1940b1638b90a611058a470e8004120000a289e5312945006d9b8c36f43a09e9c9450318a007f2f618cd881466a18453b3a0f83ec628ab2589742b33655400028a2755ca2969a285c0b1c0a09d66a23013b3a1cc05d550000a2b4d701754ba0412eac70003806f3705e62097a2f30006e0d9448628364e88e302c188131251fecf412a4409c2a0a901413acd4460270882c53630e20e91d868d66840181500101a1359d311000144a6a2844e1d253b1305a3602f92413606d9b8512a41742f06267a1981cb3b028bac61b7a2f05e49e22866a184538441623140333a000147072282a0a2894aaf2e89b0021191c64fc7fb3d4d8668c1a2d31acf80a2eb186de8bc1792788a026aa404a91096a29622cd4308a7088d7d9d0c56c20000305666c00028e0e45089c9528a79c1d09430e5d243072b3f3269c080aaa036cdce48c60fe18c0060e2e85d92124448c921578995d6d0da200055eaef0702c578ba40db37186de88606f0aa2e98d9bb08ac4472b3f3923183f863028cd43e0fb05859d550000a289cba24d484911230944901c492a6c62ebac9933c6306e4510e8036cdc61b7a2043183f863028cd43e0fb05859c022e94d85e0bc93c0c229c2235f674315b08000e8aa800051c648a0a812a,
0x1000464718436140b83133d20817c0f2220500e59d99a30689111a6b318cf80a3351181459d01b66e271bd2ae2ca528270a8622ba9712ca5581358c0c500c0a85385666c00028a275a6020ba4ca6c8c5c0003a5e825c4db3b1c01f15501466aa406a31104aa482b3362e24809097268c03d8d81252a0081524700206026b1848800028a272540204c0704525c5572914282081e95448a0dc70883020005a63620d60605a1316720b5570cd316cf0001500105c4a706f12aa401ba9032c6c83a8000100194628f1b6d881308407caac2320e33c0684b9c0676495548586860605a1316725b99eb110005400417129c1bc4abf655c0f95588132471d282000005410f220444890168755247a53988207a551570ae06e5f14909e000022f529651c37596837524278a0933020005a632d2f8000045ea518a3949b4306ea40cb1411d400004006518a4c6db2d1040f5b836f0b4048080012bc024012bb5747f80060ebd4378d902d3b8760ed31d0b47793a21642a000ef28a8bec6c020ca3a659cce02c0520cc000512584a914a995f6c1437b17028cd4801dd67e0e42eb3b000260b7aea028cd4c5a126781882f33d000260b6ae2028cd4c5aea6780e43333b000260b5aca5e80609b90155406d9b8f3150c44741af59411c1f85c134ce80022755e020ba09955806d9ba4e6f44dd8eaeb054370702ac622405550c62781fcbc8632f000113aaf0105d04cccb5949782b16d2a6ce4849326782d872b3f1a8cd963a2951ac446aaeb0546c4bd94045000113aaf0105d04cccb9b0ab15600d000bdd820080e8535638254884c0b5af425a41d238010000217bb040e8536f52ac07caacea94f5c4614d107a04a91098205000541822f95fac0c3a14e2989781f2ab34868cec8002a0538a63dc40a025651cc40a97800106514e1d4aaf45588bc000089b092514018036cdc740c60fe18c00a4758ea54d897b2804f461b7a028cd4308a7,
0x12c00416425d2ea6e4510f948228d1101e0be4100700f080c18bb82905859d8685666c5fda28025ce94c498f731c0195e02a09ac615633e00014513ad31c037892b0e0284099a9311688cd023390720b46709e5e4070b0b3b00129d57ad30125d2564af5640b46eac8028cd4460516740e41401b66e271bd3115d4b89652e6590cec004a755eb4cba4ac95eac816a8b2e0bc8128d54889088493267806d9b99308e0fc2e09a674000ba4ac05a5c0380995cc06d9b90b3eacf4c98c62781fcd80634568b0c42961501398880094eb4cba4af5640b5459700e2b20021d32ce6700012c2544a1dc2ae5e6b20000e06e09cd7a0241940b12eb610000181516509ac60a527300014513ad3010ab0081332821603133d0ea6c81b9436260f585acc1a8a482b171240484b933661c1a80f05f41c0000302d072b4d192e668c03d8d81252a0081534c48a0040c097136ced5730a2ca5298d01b66e271bd3110a25480a3350c2d919d2ea5c4b295604d63000028a275a6020ba2731049cd790003706ca2331317407c1a91516acfd888001265c43894d52ec2c020d82080009612a51e498913ae41c0f955a0e33c000a814e290531e9acc598b00e509309ac60f09ff01800028a272557a8168de36448d730371c220c669c12f4180341ef416cf0a0933020005a604a6c42d0df93e25c4351f262622ce4168396761603133d000144040932e201838a2924eb4d8eabf6e4dcc0480258224c26b183c27fc060000a289c955ea05a378d910020848d6608207a9453b0cd3825e8608f067885cff154020d31b10b437e4f89728246cb30048020549802c0621d649c4b08a1084947fb3d5a6ca585b345cc8b8c6b3e622ce4168396769140084a0001451392a01024cb880605a1c51494961c0f9558d46264d4cea6561ca48b89202425c9a300f6360494a8024d80a82b33609ac600005144e4a8ba28a450c297a0241940b01497712439955004,
0x111cd84000080488900902a0441358c0000a289cbadeb42a1693a21642a000ef1dc8be89047004000020588ed1d835c221ff68c03d8d81252a0081504d63000028a272eaa2911af4048328160fb0f8aa8020ed1d835c2235e0003b8140390be4904db3b45a6359f01466a2302884d036cdc4e37a622ba9712ca2cace8628060542558c05666c7fc0005144e5c0ba19a186de86280612a7fc2b336036cdcc602a09ac604e84707e1704d33a000145139701325952f0dc202aa8b69536724249933c16c3959f81b66e6302383f0b82699d1836c20606a2922e2480908ad01c03c2009964a04811306004b9cbb829058ab80007461a018150562ca1358c14a558cd80699a00014513ad33fe095220aa1662a4748da228cec3d11c17640d2f0dc202aa8b69536724249933c1a83545b0e567e06d9b98c08e0fc2e09a67460db09770520b1570000e8c340300c0accd8b284d630528b382b4e60040e2593feab00005144eb4ef519a5d693c742b7570d8d2737a001839579741325ccc601466a23028b3a1cc2480db37138de988aea5c4b295500055e5d15e17013060c0a10266a230d2b3a1cc69d55000012a61459712ce6940e16102059c4633a0284099a8e634e0ad79aaa334d846f1bb20a4385318223088d121835ba0100007461c004c630d00c0302b3362ca1358c14a55800028a275a77a86f1ff04a355221871b47c85b0e567e06d9b9db228cec2383f0b82699d25b000abcba4ab964acd5c17033406d9b90b3103e5208c95cc5d4dc9993eacf4c9ae944c0806991a2ee0a42383f0b82699d25b4ba0b0ce22344860ccd30d0accd8b38100025795f809004b9d562c158024c26b183c2714031ff01800028a275a77a86f1233180519a88c0a2ce8c626b036cdc4e37a622ba9712ca67c001579745705c04c25b0284099a88c34a070b033a3189a94a25b67c000048db2e259c0a10266a4005a89813ecfcc626a52896d7901c,
0x11d03109e9716ee0f95595f402654fd18f57a0519a86114ece83e0fb18a974220b148e004160ca5e80903a19166c23d7696549e8b4f080655400028e0e4504a52d83e556934ab95f402654feb360018c91412944693c1f2ab4985595b20132a7f19b000c648a094a2145a0f9559f9320ad5ad9953f6cd8006324504a50f9e12e214cf0a5d0882c4160ca5e8165738044aa950e50933007fc0000639a730473440001470710544623d769653227f4fe1fb66c9b00060e5148a09485155e5d0b898614c6082b85b220459b12cf532998c296d2a6ce40834c15c7a41b86b286c4c1ea450024d0688850f4095492444463688a33b16c3959f8c449ede80db3708e0fc2e09a674630c1a5d12a85809a610520b0652f40b2b9c022554a8728499803fe0000321511ebb4b297239a730909202e2239a20000a383882ca73c2041a60ae3d21d4d911622016c550370d650d8983d48a004121e10001448282d0104a514afa60653c38a2337c378dd8b210a3449a0000a241416929452c0ca787152e784f0972134ce82898039884000226c1ca2816808254af1014a7968540b8a162b25759b0000a28a4a8a152a21906223004a910198e00f8aa80a335334600e629250ca1d13b1100089b0702d0104a95e20294e8925a1711305c8a81e16827847b9383c40002892c5144aa419ff0f06f54802548813854061674c440000855f29cb89500e8254cd19a596001c39cc48ea5573b490021650b00020ce1ccd3446481358c2160040a8cd0000a289cb288e61488c4a9ff68c03d8d81205491cb280103073026b1800014513b86334c6c091670569cc00818398d180788e61a018150953fe1599b04d63000028a2770c024b28142cacd4fb0170583bc3e0e00f621c2030601c2380797f42c0097384d1a80f9558d640695d0130d00c0a84a9ff6301599b2474460050a99a622aa80005144e5c0e63453980008310470e859a28020b2731a300f,
0x1126530959c50be3b814039676078cf01466a7a410347000130f09014e0b8151aaa3625659b0290a6974221cf38a638fc18f00c5c400051c1c88910074256530a72e055c8a0b49f121a8f96b8f42624f8fa33907caada10901980c85d1c267e0952204e1501859d31100014514874256530a74a72e72cc4a9e9108228218e33a40b8311251fecf5662150d40952203112e26d9db1100014514874256530a717395424ccf06a03c17c77028072679478ba22a8544b89b676095220331c01f15501466a4019fb1100014514a224401d09594c29d2d0b98987fe7841b8e1106334e097a1824d99e141266041b10b437e4f85f16951e2e88a8b52ce1ada631307a914b0001030cfc12a440663803e2aa6720b41cb3b0b01899e81466a5840db37138de988aea5c4b28bc8002a08891007429853a5a4a72e85c8d881015c7a43a9b206e50c000061c00206f44751ea58b384e1501859d31104a911481600005403a14e94e5c44a9612ce0ad3981c2040040c0002e2024b00104b2584b00001c0d8c812f40304dc80aaa20406d9b97808e0fc2e09a674000a8074298538ba1721325e52f0dc202aa8b69536724249933c16c3959f8002a01d0a614e1325dcbc08f5da595169fd3f87ed9b13c000147072282e27246196545a35803171000147072282a04f047aed49a930fcb360008991422429e30c9eaeb3c230dbd1782f24f11430d028cd4308a7088d7d9d07c1f60b1570c56c20000325b55400028e0e4505409517127abacf08c36f46c4bd94045ebd056b0d028cd4308a7088d7d9d07c1f60b1570c56c2000e48063f45c52d99166caa800051c1c8a112a2d07caad01a574040031922829c540a612b39206d9b8e83923183f8630005d0bb2424889192424a1327840db37422bac61b7a13472517af401a200ac0c62801fcbd8633620519a86114e111afb3a0f83ec162ae18ad84000d600c96cc8b3655400028e0e450894a6971,
0x10527755a8fe564a4992a1a53c264070400000b0151de72aaed4b2bc5225087501000240c5d89e19c6a91d0eb0121d8f58f61dc2c0db99b1a6bd01132551e0484c80e11ca74e90e3080c18012231ce3bd570001b017c1627a0018c96badb5c2b7a47a8f52e9ec020004f02c9ab0451a42842a00305e224006325aeb7a47a970a09e99098f0018c82812b4f00384731701e8f04ca8f024c18012234f0000962fb5c2c17072990de8a428a791de0b18b800258bed70b055321bd14abd0a29e02d27b4f49e53c0003bca663628f6a4080191562ae5619b03104a2fc4b89b6769100f8351744540a3352000453a33f622003192972a0535e9ab21305c96f8c5064080629e806a2e88a82517e25c4db3b488c2c0a3352002d59f81b66e271bd3115d4b8965000c64a5ca814d7a6260b92df2e89d00a3352000459f839016cec000985beb58baa70598210131251fecf40d097136cec1287b1c01f155311488000a71507ba530380934d82c58a0005144b1573ab364024012484a2168091b245e579a200c0017a8028dd36e0b0ee26b012008fbb712bc92806000bd40146e9b7058770ed9b22a82081ea145e0a44080016981d4d90000117a9478034d40f95589003e2e8e133f1e0304bd2436785a45f13e3e8ce58880029c540a607112a9641f2ab2d6690d19d90005394c9507b895d638f3134ce86e1015545e06a80029c020a80992ee93cb3b1307a9140084a05a0e59d8b5036cdc4e37a62205c732aa028cd4eea6d5943959f8005c05c8030de010251ff24d0d41b41295c4880c4002b25f72a91314f49802401249560abdab800c1c0b0eba2f012008e686c0ee340cb9ea01c600e6070001839572b0574a2c1322d33cc5022000258ab9690513f0024500af28c13c7100020c4115bab304e7a44b81a0da7001433b622000b994f0de255591e148e2c43a00104800028bab2526782f8ee0500e59d81e33c5c4738002e61443a14e,
0x12f4c44004d05faa3146311000bf268a9962ac44004ce5f625c4bb11000bea6793e27cc44004cc5f291187b11000be2668a8150c44004ca5ee8a514b11000bda659cd39a7300028b20a23c47aed000889122264408791401b036cdc0016a2e85d8b616e2e05c81f03e556000a7150294530a41460280519a8001302484a02504a9100006e0e01d1430251029106090836a5901307924e3ac002ff5f80b48194f4a26a97d2513fc002f52931ba6dc169042028504121463e1d578b201d400147a933706c8028db2cec180100c50c100b380e0e0a64002ba20824cba2b3058a8d4a8a52501dc2d2f81ea554048a009e6a4a2268018a18b001b66e2708a37a6220b8f4a5f1c41742f06267a1981cb3b000ae8820932e8acc160275320b8a38dd6963200db37138451bd3112c0a54528a417813c048020d81dc6805a0248647e00e0e0aa11780c50c1742f06267a1981cb3b000ae8820932e8acc162bd04c59d8983d48a59c44001698002f529651e0214aa191f80382d012044aa0490e65547a40102e036cdc4e1146f4c440c05d0bc1899e866072ced1787d0e00015d1041265d15982cbd6a19aa1251fecf51718d67cd41a6b4a1dc17d380a8634070810013f00000417f3980384700f080c18012231de0b00b8e65544316f1bb12e26d9d81413acd48001150ccfd88af40945f8b88e70005d42892b5309d93d8080160e59d8160c4cf40a09d66a230139f85beba59d0366da2a43a81000240c570bb5e8128bf29111c03c0930600488c7782c4ec66c698de2e239c001750a24ad4c2de50c094c91e412a97522030096070810015e8128bf2940de855430a80c2ce8198291c07d80a09d66a3980baaa622000ba851452a615dcb25c09d82801f1747099fb114b20953b244000898a82bb9642543721e298a513915c44a48d0000044c5425921e2981d53b1b3106040008e91523d91ba7664e59004876534bd01100020c4114c0da,
0x105aa545a91521a4b9221315780000309c290c6c0900c48e00434053036558ab8b933460d5c025320ac0000710e92b0a75ea0105d0492af5785354809857a0104719e1da3b06b8440004b016a905b0b4828abc04a5e52c80029c1c43a1502e8248b914c57299c6a1fb3f87f4000749585455c2672443e03012321e1540a09003eaa0c68b5616a541698338054c7813618200157abc29c1c43a2fcbd4020ba093398d18e6000055178162af138271bd311000260bbab76ccde80024b2eaad9b2b7a000924baab5572de8002452ea9392737a000924b99592b2cd8002290e85442b05666c001139513226459b00044a544fe9fd66c001119513f87f19b000442544fd9fb66c0010f9511a83519b00029e1d1139fa3f4cd80022529e7e4fcb3600087ca79582b0cd80014d0e8894ab95766c0011194d2ac5599b000442534c819066c0010f94d560d759b0000e888ca5aaf56ccd800221296ab15ab3600087ca5aab6b8cd8000744425255535a66c0003a21f28e40480aaa0010044c9f63ecaa80040012b3603e07c5540026c0931cc3995500080024c728e567e001ff0993847099f80012b35c8010067e0004abff22a4559f8007fe24e6b98d31acf8004d41267d4fab3d000fec4caa9552cf4000957f53487f8ff67a002690930c41899e8007f424c99132678001fc09948690d9e00012b344c598b6780004abf93827059e0007f224e68914228cec003f7132700e033b000255fb4ce13626d9d80099c24c1c839676001fb0932a654d9c8007e8264fa1f46720004accd2624c59c80012afd4df9bf67200049bf599a2684d33a000fc84c8610c2ce8000959962304633a000255f99522a4ce8000937e732cc01803980015702d530a60e60008bcabc1497f2fe730002af04ea3546b11001361828e01c0c44003049b22e85d31100135981aa8638c44003029ae8b917311000c026aa2c458c44004d25fe49492b11000bfa6997a,
0x10863fc0b00012a5d51486f5b48640036111c020001752500b4289f70b40490ca771f80383822f0007701360e72aae816177016d547e84837ed8402000048650e581412026c9f01a5983301906f2222c00496436a1d8679f73920215c00e5384ec2009964a048113060040a82c97703689d4d8ad1f048954100582034005eb12b2b0a70744505d56c2486aa3f40589b27c0c4b984837ed8402000048650e581455e33019123490724042b85504016080d0017ac4acb529d2b03a2285b05d54d9550b40487a94445e0250b82209e388fb80e5389c89d81360c008150591f406c568f8244002f589596b2b037a285b04a8baa2249000c1e045008000123566aa3f4241bf0460840280715810833a7a0224544404a69c020b887d28a02c4d93e062d4856800bd62551006f450b6095175444ac8fb85a0247dd2422f0007730702c20685cfb85a0240890ba9b45e0240134418e58c93000bd78395a02c0529c8d012f51862d39200582000a60955b0879102220dd2b0a72c84b2ae143000298254374ac29c1d16084a2fcbd000008530a2d7a01826e580004002e264c129931ca248a90515300015e02d2e682801a3d25224c9593a000af170aaf5a414101a0335c50475010698cb54a8370d650d8983d48a00487832120aa0800412f43fc0b3580327040200040657dab01122ad54050080906fc9e00c036ab155800bd4022561500de5d44aa262968896ba2841206cab157320ac0004ac0e88991414d398b00e629857ec5945a9957091c008134c200016dea01053a560715f81d0ba2085e8af57380900403105209410002f53944c202530a0a41282000106532e515eabd4b2ae0669c104a60c000710e92b0a75ea0105d0492af130af16003e0c693c3f847420184c9800484910a814e010a28ba02d132afc2b8540064a4498c435e230289520089e1ab0200aaaa0803580862286c97a1fe161a18b437ed540501e0d41189f09b,
0x10c40589934e4f0020b2800bd689d5b0932ea1352300e10203c200870f6d5006a464e204983002054164dc10427c0e4bd0624587d55418d0220f0228ba1cca308a01929a288005eb44e24c3717509a495598bf0b60845e9fa028dd80180a0a846002807158ad0b2a4b5660352b19432201815000bd689d7dad745049d3927223a03809b060041644900f5080b8005ebc1cfddfdc017f05cd589501e27e80022756ebfca7a930120082ca17044a61468af190518005ebc1cadc13a84008001ab0450782845e80305e08c10a5006c014038420ce9e9a727800c000821dc2508014be0e0a0add6f2d74b4024759270ec33c581112ee7a583002000410ee60e56eae959a5035847c028ac0a406cf28ad4b401c20832120aa08034e18408ca60a203270469003078114023566aaa880589b27c0696604837ed84001c92be0200a2e504c5e87f8161e04d86028c3160448a80029cb69144ad12a1bca622043c5d4a08ea2826b81b86b286c4c1ea45020d3196a9521e06c919ac23e015048424a0004002044512b51021e95f2c8fd1fc90f222475ea4b4a54370b700121e475ea010805048102c45f53e89e19c2dc4f8980dc0148f9ac03679504842000811144ad44087a579fa3f921e4448e1c0025280104b4a4cd708358c6cd8400095b2bc7000944a8240b92b274ac5a59ae082040b117d50827c4c10f0642415410004208c1b0d208a0100015f6ea020089155ce1f05d0335100ad398014129200c9c101626c9f01a59806d57814570210eb0262f43fc7c1225827314e229118a30c5a9b04a4c80b000c1c898a71751304a90184b244b6a5620050883cc901439075497a501f08009100029cbd97e2289581d54e10748e2000080d0d2a193ba2911891098aa82005e87f8165908814184837e3e1848434325d40c9c1000538baada12a8a54da9506a07da191b17c3644501c2040040684b0600017b2f8604bfe5714d0e29dcbd041,
0x12fa8611c0c723a7041293205c7a40800113c3384f89852a294940770b40487a9442aa0240134414013c7122f4d01cc005ea566260b9aba05809d6e8a452a2947e01c204004d41b417813c048026881b03b8d001cc8cbb80c4c2002f52b35740b1570265aeacc0611d0980b81403e4d26fd5b8612a4848e09dd22a821210161f2620e6122520ae0c389b27c068230ff2f40986cb432362f92213152a0d40faa82000708100101a12c182291180004a86f29c1d16c4ac29a1c5110040009e00302a6b2299ab01122ad600b3551fa02c241bf07cbb15baa90bc174142222ca0004a86f5b0540a6970954fddfda272443080280716e14811b4e0080013c0571662a82a356022455aa80a01002c4d93e358a1939229118b200c9c1244c1c241bf2ca00113a029592a91109529c5d42586e59691c83869100004068005ec5343aa7252a0d40faa82001183501c2040040684b0608a446000954254a6afb0e26b04d80b0460849f06a6a4acce20964ee9109897a1fea605c84e2ae1194a83503eaa08001c204005390c22ca0202104b060b20910f82468981b0d208a0448aa86596a711488c5369194618b35847ca60a2032704128610ca4c80b07114600113975096b4892a0359e26c058230424f81890e5667108f83612c104bd0ff58c985390c22ca020a60a2032704210d208a0448a8250c2194990160e228c002272ea12d691254061bd6587c02e80d4c1651740cc7d01300089cbaad212ae550186f05ab180486c0ee340b192601c1c0f4802688003072b4574add5982c566a711488c4906b14da4651862c8f80500e020562ff0327041293202c001139751307f16d4883fd7ad3912f33e7e8002275f8ad0a7a460080013c0244e44f81c8f912c28c38816142150058032ca0280302a48c0f8332b73801789905d2a6060005eb44e5c95b0934e201403894158149a41c01704a8648040000913913e07202ca98f95661044b17a,
0x15c2b7b070502097ad728111bc7c8c6aa80005d44986f452c0d3aa2930009c270530005d449871452b4d2a2674425d82097a0c45cc1893e0729b01c0ba1cca180009329c5303a2240e089946114032300340002ea24d1486f7aab647da2930009c270534a80310507853041da78fa0269846fae544c55c4517a0c49d4088fb1b2d0d700171ca1a94301a08ca540693e072000ba94d05a0207f074126a59731661a67dc0017505aa596f0515ca3115b2034f001800175c1cabd5e17229cb85132d20a095004802018035039110de3ac938960366b43b0cf6a48949180029a0b47f22452d2ae57cb24508980280703a0ec1a004000d581780b2a6950e5203026984139804521385ca98012008360d144c06c3b0cf6a4d38b880c01a3586f26750a640b9957010000ba94d0e80b56f0fe5c224c38cab9669d58e80c5eebd93a800bd4378d928c05b1855f8251cc2e83d90055022c000987b4f743aa8a248244e008d57ea284baa6360495539fd324205a782531aaa04591c5cc4540014d7a4a58043d605affc7d83e42693c3c10769e99d581902ac55c1f8470c260d4c0fb1c04c0b5a8b50cb948e20c5c09b9050134c20340014d7a4a58043d605affc3a2e60120080600d40e3ac938961145e83107619ed483513e0722c08886f036558ab9905600808f2ad04aa248a80029af494b3d605affc3a0719b25d47d8fb1b67d8468009b25d44ca8914e194309cd25a41c46abf5122a18ca2e0f499d581902ac55d529850c804d3080d2d6a2da783504a188bd02622a000a6bda7ac021e802d7fe1bd728101d22a4998ea2840007028e524024a18825debb98f03711050d8983d48a004005ea52ca34042e06867813a8f61ea3757d800bd4774041db5be82809a615bc70826000bd4acdff1735ba375a58a417813da79de1382947e147190024013440d81dc6802e264094a90515ae038381775ba1cd30800bd4acc4c1735740b16f162,
0x14492bd7b81438e67434a29118689450612a4814e40800002551414e4440243aaf61867e40022645053d3e88a0861e4bd0ff02ca190c95c536000baada12a8995b229412040009622fa9f44f0ce16e27c4c06e4122b00048791d22100af300a01ce22e502c4c80b8e50b22b02127a11012861004000091798954a8d580500b2a6bb9a7278074000ba850452488498715e80740280708419c44b4e0080013c04507800d7880802c4c9ab02f01654d018134c205c72a985e4000ba85024424c38ad25bd29af52f303a014038520462e1810fe0080013c0a30e200319050244b5d6d92640412d788fc14abc41b27a52a15c2a02b4e60048311302e3940700f3d2009a200c1280840280703a010003561461c4290231703f80b1320060bd7780b2a6d393c0080005d428122126b496f5ea058bc96b83613803d8d8124d0030108bd0aea545901c2040048b91200a01c0e8040004142283c08419c44b4e4f000319050244b5d692debd40b026aef17a085341774c20d84480500e0741d83469c15d4a8b20780708100122e44801af002e395a200c0080013c0086ac02ca9b5805e05899019382bbc001750a048849ad25bd7a8161dc5e20d92800c1283f8108234f4a542b8540569cc009062260140381d0760d03f000c641416badb5c2b7af51043b84a425af055063408855040000ba8930e28a56faee06c941a200c1280853d2950ae15015a73002418898171ca0140381d008001ab0a30e2148118b81fc0589900305ebb80595369c9e0040002ea24d69050244252f502c3b8b79778214d05dc0626106c2f42ba951640708100122e4480280703a0100010508a0f021067112d393c0080005d56bad20a04884a5ea0587716f04d5dc9104d04825c434001751261c514ad55da568370b5164001242247fc530825ea3b8eda472975d8010003561463249500305e3f84a25a0440900280715810833a7a110129a72780018c96badb,
0x1578ad91320252a2d416960000fddff5ea2e2774ed2ed4d200049871452b78ba9073f00004e00f3ee0912a1715ca0180595302c4c80b8e50220f9652b73849b4ee8181d8164000930e2ffb0745ebd640528059044b743982e2641301415300024dff1731d8014038364041b8210674f4894f023569c9e076043114758bd06203c0001d0a41782810b80918e4988e9973d43d00700f3d2009a20134c2ac4398921ca0b81403e0cc9a4102f80aa1a96613e0724055b9c00bc4c82e9fc2a6451461071349105f1690282406601f44c0003a14c1265411214e6048100800158a8111989f130a54005ea518a3d4b22506c34978b560060bc1e000c64b6d6f2d7576140913b738a010e28d823238c8205f23434c0007429824ca72db5bcb5c9617351e144762e93f0848739f71de0b00b8e50080000419e1da3b06b8444a8894000930e2fd114ade2ea9a5339530140217a0001261c5fa2292ea1411280433634ccf0ed1d835c220005bc4b1692ba0a284958add21876c990e500024dfc60e574accb9a025baac4990e56a44303783e4d299cb280a008de50119532872c0302a0365cd12ab7424ba8fa1fc2a6000499504492c9fc147956879fa2285f0d5405848000fddfa05009c48cbaa67106384668374d404000b4c6c4580358181680b4003f77f0fd0b89fc3f49f4000744488a0a79fb0282400f8f026c305130000e854112093604bf0a614e20ea189690748e00585a9501a0b4a99600001d0b8af71265346a2671a87ecfe0004481d0a898c422630398610005d04c97354cd4553097248244e018945c7a08f1c211a000a7075298264baa650289c8cea650d2000a71500ea5297b1c70289f4e3a7250cdd0e59fd5f08a4462a82005e87f9e50c0a30c58250c2194248ec264058388a30100011422695a1b90184b2ea4957b8144fa720e3a7233a1a4d108b50c1057b80044cbd9812ff450888382245f006cbb1ad00089914222,
0x155e06c5c84e452600138f80c0880970141e030546114032534cc96917c9104d2670081141e003092d7d018134c2a600280746605c728522be2e14100002c9a5ab00a016d389e1c900c41c0883e0ccadce005e264174ee9530448047618d550811130000e85304995044853b0702d52e375a5a954da02ca9a9701e02011344404008d48f51ec08400093c1c774baade0a07e9d548740080d5ba8f5741b06803611200c1792a0122bc6414701c6d80009305441b195ea2eab78283aa406acd5b9048cc0b14b871192bc82481626400049dea2eab78283aa05812c95004146324950031fc0002712c5b6b782812a25049a452821924a9779812dea340182f1fc250f480020d8caf52d75b6b78283aa2080b101ab304e9bc04b440d81dc9404f1c4039010023523d47b02101e3f05283600abf8290674f40180060e3bab5d6f0503f521d0028f52e9b404a065741d86795b000419479d63b4acc16a020dc9e9010006ac0bc5b800c657a96badb5c2b782812a25121d00a3300828c6492a0063f98234b52a0002712cbd4b6d70ade0a04a894126402a3d4b20216e8cd0101602e394af9c00164f0e495a56a9a4031070220f83326f0bc4c82e9dd2a6405120121d8635541950005304995044853838b03c1c77100b44576003071dc20a6542283c008001ab3480060bc118001318c8baad75bc1409512890c57c0a15f4026540014c2a053b192282529a57815a0dc00c1783c5d89e80014c448ffb191dcbd45c1242d75b6b856f050208a5d0100400057c0a0843ac2284b17a0c4d600c9145181809d9b52c899c4d24425ca091b2cd404ad80b0171ca725ab00b0569cda581360c49c75a17012009292be0200044f0ce13e2614a93c20e0440500607c1993785e264174ee9530942207618d550000a60932a053838b03c1c7708228f52c8cc020003a028c6492a1283100182f256a5c0300029c5cb0724a5b6b856f0502544994c292,
0x141a9104d0f446a781128225760a4198ba1ccd385c28200010c2097a0c49e1ab00a0740781893e072080190505506342600012653d149283baaec149730dea3c282cd00a01c1b06e0849ec00632576b6d6bae15bca3cfd1fc52eaec0280706c1b8210674f6078188430825e831020064a5416b4e4f09e40013e0720a4198ba1cc0314596050c07d5418d3ba54c000741268a7195ea576f6d5e9713526a47b20205ab7cb018353004d30822380001fb9062e8accee82d5468181698353004ce0153012b54759270ec33c581111f600049e0e2e8acd5bb955748cd51b4400024f07174566ae8160fb0089e08c358014058990a15764554b80001002ca98fb210acc528fc01c03cf48024a0d1009a6155e1901c0ba1cc0543c8262f4188280324eaa197706d55a044102333f60003a14c126890a79282eab153faf300a01c8fa9f0a42f5590031fa151a72780018c8baad71281415aad852ceb95da500b20880060e566add5d5eb55e3b82fb610004b0941755aeacc28a973a438c0b1326c2a5c0a87904c5e83106d0344f81c8640702e87328620e7ec000080001d0a609344853c941755bc8cd7280801654c0b13202e3942ca3300053049a24c1c4a0baade56eacd5e85052e024360771a00d84480325413c5e0a4574d7c028070a42e1410006ac0bda715a56a8980b13202e394af9c20169e0041dd2a64780700f3d2009a20134c2000a6093449838941755bcadd59abd0a17a919a3315863c00632250b5d6dae15bc14243a0144c014039c415810833a7b0160580b8e5022635542042f82202534e6c20000402407c1995b9c00bc4c82e953030030398e755e0003a14c1265411214e402024360771a00d84480325413c5e0a45742500700f4de009afb4452e0840280746605c728522be2e14100002c9a5ab00a016d389e1c900c41c0883e0ccadce005e264174ee953044805130ec31aaa1020000e85304995044853b072af,
0x1070a188398353004d30859688aa5a727807488c0060e20a1d1e7bdc4525c1fda0711809480a29060001e7a291305d43890720ebb8002292ea1c4499015d642d159b024a5005d0383064282184100183957abc7b88a4b82ff490fe8378660e432945a030269840c053334580c600500e0741d83469c00c2a0572dc010002786ac0801905022281c5a915550401ac0430825e87f868180420daad019aa30c5b55014018869f141a8d9670b44884c51181e0624f84d9fc3826fd430300f0a611488c04a7d8c99320b07ec40b4402a7e40014f20aa48b885e0129450a0c83d80017f90629f7a9498dd36ebf15b10405a17528a8c22833470883020d30b385807a9141b86b4d40b404995546008578c83d83ec282df6360480aa472c00040c03e0ccb155b9c00bc174a982e264a18130792025e8310000e853049a2429e4a159acd5d8b34e280000c0781893e0720a4198ba1cca196fa24024141281955aa7ed628150001d0a609344853c942b356e404ee90107c1995b9c00bc4c82e9531d86355401f00024f071748bcf6c38adf3520180c03e0ccb155b9c00bc4c82e9535be054fd8500c80e05d0e60001d0a609344853c941dc576a3c282d75c21bd76226438568ac9a95ca0e8218412f418810032550634261950001d0a6093449839149283b8aededa8f0a0b5d7086f57a5cd6f80431ed582283c0400c8508bd006714000290662e87300a0462dcad04a2f8c480f03127c0e54301f5506342603e0ccadce005e264174169530001d0a60934488a7191282e8accee104576f6d472cd006534cc8711920113c3560400c9ac00a0d03008428c228474930c7012280278bc148b34e280003c0c49f0390520cc5d0e6086104bd06250c07d5418d0980f8332b73801789905d3520e8282330809841100e01e7a5a22a32a60080a8000e824ca7a292505d159ab73bab547705f55c0b00012c250acd6bae10a2714229c5008d54869f1,
0x1018000a7893bd4a4c6e9b75f85d15d2b324e014038210461b8210674f40792634e4f00e80014f5f6a5d14ade44c14025ab211e01059105078288cc94d0004b14bade5b04a82685e0782c941000086229430260f25e83135612849d3000500e1083380301408d3699569c9e03727a00cd34689343ba88d4a81e4988080102d2a69252513e07209430a1011e1982cae70bc8d8fd1fb102d100a9f900053c829a62dcd0c5a1fc3826fc005ea0105c5498950cc378c217000a01c0e83b0681f8018721946f8428d1268a548b1100b62a86d1c016ca18de0953604b1158f307c84d26a14464d31739ca00c23d119ce07e184129321fe5e8331a640e1e14c06441404d308593f6205a20153f2000a79052e08d85314b27200c0504916280c0280703a0ec1a07e4566182d91022ca549a0d110a1e85b1c25ce368e028631437c6e1f607c170e500611e88ce703f0c2094990ff2f4198d32070f0a603220a0269842c9fb102d100a9f900053c829705c28505314b272014039e22703dcc0b4e00602824b5f0009e04a9bc1e66182d91022ca549a0d110a1e85b1c25ce368e028631437d0a0dc3ec0f82e1ca00c23d119ce07e184129321fe5e8331a640e1e14c06441404d308593f6205a20153f2000a79052e04a1158de3085c00280750287cd594e69c6f8428d1268a548b1100b62a86d1c016ca18de095092d7c0187255c0013c0f307c84d26a32698b9ce50ab25823d119ce07e184129321fe5e8331a640e1e14c06441404d308593f6205a20153f2000a79052e04a1702140061c9570496be0013c1b001436cfb0650c20031928a0a0a644c97539400c390ca0922c40004e5141414cad35c04a4d813f2142341f06345642c3f9b024a698e5000c1cabd5e07479e5c9ee2292e0fe97f86650c1995a907306003072af5781d1e7bdc4525c1fd2ff1307280280703a0ec1a004000955ac00a02c064e09ca40605c3e0272a4094730ba,
0x128a80820306004054d30870f62e8731fb3f249c0014f13024deda0721c2980583e594add712ea05054cae2860341b50113e0723ecb021400053c4c0937b68a49383824e2e8732861f65810a1fb3f22fc2d93e072000a7898126f6d59a021d86355401f07cb2880ab75c4ba8000981265c1eda290e23ec1b08511200c0511320c0140381d0e80ec1a07e00c055668861f610c2097a0c40a4198ba1cc07818820064840b021450c7ec5f85b27c0e4fc80029e26049bdb566f74381270029cc15ae5074054939a600053c498094521c16dae15aeb794c8fb04081c938430820a41981e0620c8282133d21e41317a0c41b40d13e07204d8300234c1901c210404a187d9fb39c2e87328f024055459f900053c4c093010850ef247002270382d755e941a2000c1c0215bab304c0b15d2131d86355403e5949d55bae25d40004c0934525c037b034202241b00500e0741d83469c9e0018540aea557281534cb345f85b27c0e48e1341560bc281f900053c498080a0b6d70ad7566aed6f20700a01c1b06e08419d3d34e4f0003190505aeaed6f29726807c2823305054c1713260c008d32a831a3b01f2ca2027ece70ba1cca3c090155167e55bae25d48080014f13024c040711f64d18da470020607d9fb3f27385d0e651e0480aa8b00053c498082e28084cb060046980708101e0551e0870f6000a7b058da1d4e70503520e96b89c01e04d308183d20080a9a60f2098bd0620da0689f0390c80e05d0e650c000a78932e3179148700e84d014a790000e89f03902a0cc5d0e650c570b280029e24d4ca290e014493a0e0000e9319081827bd6991a1a617c0f24c0ba4f81ca95040154340603f422d5418d3ba49c41154518450668e1106041a61670b04c81ea4506e1ad3502d2a61416f9016360480aa470020600014f126020b8a290e23ec2f0004f00e8018fd11e000a7afb52e8a56f2d844cac82805d0ba5e831002466984d30fb,
0x134c1901c28630e2980583e594add712ea3f8704df8281360947e13e3f67e40014f1301d15d3055f4ac8938230420140381d0760d0023566b0064e0b4e4f000d77a6737e02972a190520cd0901122a000030272a404d8300202a6983203850c61c5300b07cb295bae25d4580141271364f8fd9f94200947e00029e2603a2ff574c14049ce5bcabc3c82607cb28058a630c7ecfc89b27cadd712ea2c004d8300202a6983203850c2a82da1004a3f00014f1301d17faba60a02559927020004b117d4308e06389e19c9a04f89814a4a03b8090046985004f1c4b5c1120739ca60fc00000c0542188a0f249c3c0300a61391488c41a2f88692e4884c4340602103054618b0401555410050c808fd9f900053c4a8745feae9828095f6840aa85a0243d4a222f01285c278e22eec180101534c000a7aba058accee20704208c01aef0942202e80500e0741d834008001ab3586aa079261fa3f67e5a72781560bc0014f0e8bed692d45b0b78160505b6ac8e7057696374db2170a8011ab25304208c01aef0942213c009004698578c828c8b40e1024b82602eb5503c931598155307e8fd9f94240005582f00053c3a2ba012bed572d2560b516c2b45bcadc93a3305054c1713207cb288092750c8089f0392f41885d0e62b87395bae25d45810a306004054d305040e000a78981263f1a58a51f82905e04f1ba51c640090d81dc6800e026c18320380e07a40125034c0543c8260da0680014f5f6bfd828095741bd010161f22589383e594add712ea2c0850172932f41889900029e26049a2739cbf094a8e00602803071192bc94b2290d232d4680e01e1018300234c21c3d8ba1cc070810010229c44081607cb295bae25d45810a02e2645c40a85b17e4f81ca934fa5e83118d55022d039fb3f2000a78981268a0938091d68e8d51421d41d8f58f61521d4080014e20a0a9a934fa5e83110315c2ed48a1464a048e70b036e21407081,
0x1004054d300029e261149720deadd6dade5660b1821d2008748b31191c64102f91a1a6000962b75b6b794b2d70a23f4d82020080013c3566b081c7e800c64b6d6f02c5c17a94ca92514b5d6c05033200ca69990a82840004e5aeb602812340e740388035de010002786ac8f4006325b6b78165ea524b5c281245a448901009004054d30a015e51c6e84f1782900014f56eacc14a9251c774e700e0e0101830873e67a40101534c1e41328631437c0b87c1740f9652b75c4ba8b01de5bc089039ce51862c128fc3f67e50820200053c4c0745feae9098095a86992887619e2c08880029ebf17faba5660b4e700500e80c4392e02e1f05d21003a0ec1a0046ac02dac0430820653380a69c9e10901122a0f9652b75c4ba8fe09b27c068369c137e144a900000c054299bd50c0c03c29839c8a4460251f87ecfc80029e2603a2ff574ac901021046bc50cb56006bbd339bf3f00014680e28a1018300234c0280300b1364f80d06d50c6286f8173f67e4139520224541f2ca56eb89751a751e2483e0251f82e8113250240542e88725c8400014f1301d17faba5640b0e703e59405c6f9f33f67e43e0ba56eb89751fc1364f80d06d3826fcf0a862600947e00029e2603a304564f7497306004054d309901c5211e00029e0b236abc0ba308028070422dc2902369c0113c05752a15001aef0942202e8680c0a61ab0200aaaa080355014079261fa21a4b9221313f0000030150f00c02984e4522314301a0da7794618b04a3f0e72023f67e40014f1301d17faba60a8400480202a6992887619e2c088a0d00053d7e2ff574021599de0ee4a052a954d00240101534c280278e25ae270381de48e0041120700053d5d0085660b106a1339c7a43c826026c180101534c1901c28615416c9380029e2603a2ff574c157d2020460840280703a0ec1a0046acd600cb4e4f000d77a67014b950c8290668480891500001813952026c1801015,
0x1228474930c7012008af1950e60400080d1d21d454a101b22282197a0c4d393c03a000a38a69dc2e640814893452b5c38a960a04996d0bc006a84e891320c000270505b4a4d4c2e1252290c00513686a114830096070810010448401a81f50c0682313e072540eb8dd28e2bc048020e613c5e0a405c4c8bd0620005cd59904126c0814a8e204534eea145c0d0c25088000a3949a96010840520bc14085c0060e5660b014a8e206780190202689e40003a0520cc3990c06aa542302b4e6004068860702e8732cc0ac2101317a0c4aa0c69d017e4f81c82522a3ec00098452b5c161702e6acde994e3a45542d0121ea5111780942e13c71177044b75830026881cc260000585cd59bfe1f60250ba523c08d40800113c3384f89852a65cf50f41349105f11b44a034230355983307d80e01e7a4013440e60b89902539c159430001308a4161702e6acde994e0dc1d0e800d4b2b748a8002e6acca71500e2254e72026b099c178007ef8c96bbf40597a8baad25b0b796da920a069ce00da56e0017d9773323fc2c03e5948655bae25d4b748a97a08210ccca8603e1415410004a3f00002cbd4a4914ad729eadd59874576260d283e0167f04d93e062078e09bf0005d8b516c2dc255149720deb58718740084647190423434d45b170000e87705f30c2982d9d25ba454100320a0aa0800251f86940014f1308a55d86f56eb6d5982cbd4a496b9991120d80280703a0ec1a34e0061c4e80040009e1ab35840e028ccadd22a4d01d0200641415410004a3f00014f1308a55d86f56eb6d5982cbd4a496b85034a0250b9ce52a5801f2ca0327055bae25d431cb19262103003428c3160947e00e01e7a40100c34c000a78984525c837ab75660b2f529252cb64cc80942e7394a8c72c6498840c00d0664d3866030580d29521fa0001d0b522a0781893e1367f0e09bf07cb280b8df3e621c203060f82e95bae25d4a30c58251f8038079e9,
0x11b25e87f8580cc034b00252a60b41f2ca56eb897500051c534b90710e8260ba1925660309d86f12c731a91762e6820069fb2ae1800028e29a1c43a174010bf2594ab95e8a0c198353040409a6101a0b4e01533240014714d2e40b43887445247c1f2ca0162995bae25d40b44d82524cc409f06a23e1180028e29a5c8168710e88a4491923ae50c0080d58e734538651c0a247212527e4295488d07c1705e07f08e184c99f6000a38a69720e21d114a44132498a180101a75c7210b552b1c798611b87d80028e29a1c43a0992ee2f01f05c122700cc98707e11c309933ec2f00f00051c534b902d0e21d11489295647c2a057008d5810055550401ac29b5800708100109604d30a0700602894893188030069af1721e14c0304f0af00003a2d43043406051862c2984e4522301280051c534b902d0e21d1148925ae2605e0134c2035050bc000a38a69dc2e63f46100500e0845b852046d38022780ae15001aef01ad590380a03c1a03028c31684810055550400000060a6139a91902ac55cd62860341189f09b4e48a44604c22a09430a1113803d120120e654c140fd000a38a69dc2e60b05e01b2ac55c37aad320ac05e21721803807a680e61a94301a08c4f81c8c9174398129c03b64547d80051c534ee173058acc7ea8b1005ac3d80029ac143a8c910c0ad3980101a8406c88a0863f4171322f4188a882938a0001d1661a63240f02055a0d40faa831a1305d0e650c0682313e072648ba00051c534ee173204acd5d8291268a6558bc1120d80280703a0ec1a34e4f00e8018540ae28c5e35605e0014714d3b85cc812bb05224d14ad70e2b794b0501922f45b80500e0d821089170a09a70a10081141e0030e229000278156d581780051caed6bade0a0b6c940a300828c648002584a8931287662900280723e530510b70a408c0183c08a081568ec08c648ba0a6184010000a40525444302b4e62e8732075441a03028c,
0x15240ad398010441d4548f646e00004906208ad55d8293baac8d39fd3180502d8aa3480a84b924122700469a33b24c07028950c00004975132acc3a06e326978ec0e05122a1151da3e8a64f31dc4869942802a12e490489c00f48b8f411e384234000092ea2655dbda28ed80e60aa50c200000092eabe83714d0540240106c1a01bc2a8af19051c0700f36c3748fae70540404f0ce13e26009a611f45444302b4e60044b08a1b2d2d4a80d06a07c0014d0e2bfd80b0551e89d811260120090b80c4a4af8005ea20837c161dc23e8940691b17c910989c54e48a44603503eaa08000029a1c4baa2812a41cd38911d0118df8193820448a92668646c5f2442627e00003a13803d8d81201864d4a83503eaa08001c2040040684b20e09ca902523e4040014d0e21d0baa293985e93ba2911891098aa820010c7f816000534389754522556d12627c1a80f09b01600038975452255e92d61d02a8599261d0ad927097248244e008d000534388742ea8a44c91f02698406a0a23e0014714d0e21d11482d32677d5fb4c48ab80adae6306d386b18c40604d308171ca09cc002539402123801516d802308c4521385ca98036558ab9905605c40600d3260014714d0e21d0baa2838a0140386e08419d3d00b2a6044c6aa803e0d40063229a1c4ba8503f424d0129730608411acb036ac001aef4ce6fc0500b13609ca901122a888fd8193821814618b04a728041715160e49f06a6a428c4e070636048062476c000406983320558ab846000a38a68710e85d51402c326b5c2517c4d01f43800051c0b1572ba56628d610030144a8d900013803d8d81200a01c0e83b068d386b18c14602ca981131a05899025394021238012e203006a8b6c0118802a80aa1bc0d9562ae6415800051c534388742ea8a0162bb3068081035808681c0501e0d0180fc00000c27007b1b0240312380123e14c2722911860d4618b0aaaa08006a08c4f84d88a,
0x102e394e29340104f0060f201654c8e0134c23e8a88860569cc0080d1743980d9562ae641581cc000024babdb0e81c44c0932e4b78a68e00060bc1e0b22389a41182100a01c0e83b0681f80402a2781f4a28f2000024babdb130539142d75b6b856f2b212e0140382144c148af8b8504001ab02f69c9e0040002ea2616badb5c2b79590502500a8fe98c02858cc98e424a4fc852a93480a84b924122700469a326038144a862fe624d10000125d581bdb1323ac08001044c942e90315c2ed488eb28a0498300202a698ce88510e3c4000097b6ac9ee3d629e58cb18a90ea508750eb34c00004ab229eaed5e2b61b667404a5f0d81dc6884f220001591045760b4758091d68e8d50763d63d9928120ba2c0db80e53a1018300202a0015910429eaed5e2b651ea4c161630121b0688c72c68e400106208aed5a82d1508a8ed1f41506150623432c040818ae176470468251cc2e81c0860569cc0080d33a625429f2200aa0000092eac0ded86f2feb307901131a3f0420262f41880d13e072094bf900000024bacd77b61d037a1e2986740486c1a27f9a015b670998c28a8454768fa00e01e820010124b0480909a633e53d4c9e63b890c42a8d196051a11bc26a674969cd14e1943088d34400004975128f6c3a06f43c5304c97f00a01c0eb5f000124eb90a5523dca4803014808ed9d90ca184489c023c7086d9f6080c180082234e890bfb4e4f00204e8000125d44a09920c778822af56aaec14a0855c0013c00813a360dc0913801c86d9f60005d44a099404a3c26a0243c50cf800500e75c852a956400c050ed0001943091e3842ec570101d21d454b4e4f00204e8000125d44a0991c0809471db6be598dd0490004b169adf254a58258ed0203a4570bb2cc6e9af875152838001c61da35c249ee0064b0a5939000027190505a6b596fae057a38159a033b200cf83032924e00004e0a0b4d6d1ff3ae8685d8ae0203a5950b0,
0x12a62e8730253ec36c392ae00602824b5f0009e00409a2a409c000092ea4a1698d76a84f81c97a0c48b0fa8d7000c084994e5aebd94594c1ac791a118c1ac0004994e5eca2d8114c0e835c271e44029b10280060424ca72f65165303a1501ac804c635427c0e4bd0624587d4068ad00024ca72d7bd62f807040132a3d5e8021de0b12e9f813803d120121ce08800a730569d8fbb610000203a0000125d42889a0f695c7e2766c20000407442a2e8732860f4404b88d70fa5144d02517c358802a8000024bab031c09a5708304a8a183d3542f4189161f51f8d2914b1a0504f81c91222e070810015cab9c3e9450060281182100a01c0e83b068d393c00805402ca981626405c7281131a0945f0d6200aa04d0000125d5818501ae0915707200225c0009138036cfb27800628ca391e38475c0500813a1943090a552000049757b42645f01d00a01cb80f7292c14c235f0009e024800c641415d2d35be7f8258a3286360dc1d1542ab8390000124b16b2da5c04a87004d12eacc3e870210cc94c9e63b890ca387954e4949f90a55223440a6510064c4b87a1ac00004975606acc4d2672a6269220be236894e283501402179171018c6914830096070810ec02263409a611f45444302b4e6004068ba1cc094802a8036558ab9905607314307a10028c6b0000125d581ab313025cfe98c12e3b00898d37c4054307a6a802ca993e0725e83122c3ea3f012900550000bab037b4acc4c14c14626933a9701654c1780400072534994396021220be2d2050480cc4d8814001757b4acc4994e2e4b78a64b34505404b8a35749417380c6be2514c093252c691484e3c80708100115a8041b0890061c45200500e8982915f170a09ab00a69ca5c00269392020790e01d825c7e10150c5fcc480b2a6058990171ca044c68251d6401540000125d581bdb1ac9bc010d75e4c6914830096070812e72ee9b49c8971f860da70d60dc9ec0b132,
0x15287e82b2862102551488c5908814184837e3e0918de022454ba8193820947a8e20c2194001750a04a16914c452428658b92b81a4004a65ec53c3a9086a802ca993e0725e83122c3ea3f1431010005d44c14c4521b8498f54d8159aa00b2a64f81c97a0c48b0fa8fc0702e87310104a31c001750a04a04c14c4521bc7113e0620784d80b0b40013c04837e0448ab580140e90c819382000ba8502508a43789518e011ab355000138960502544a16a2de248b5c2d0040009e1ab01122ad610ca0701401871ab7594b897505119612c0e102002035431cc3f67e4400193820947e05a0c21946b89a000024bae0e250534278040009e08283c022455ac0163307b4241bf0060280310a134a181804b0384080080d4522304004f1c0064e089e19c4207f8250c21946b8622f4494000092eb8389414d29c1680700f3686a14f21a23eb9c0809f1300d41906f5304894618b1726f4871262c0631430300960708100101a8a44601b2ac55c4019056000004b02c1c5344aad81b8fed1404f2768e10c0c71805a8be9620200044f89814a4a03b85a0243d4a2155012009738a009e3896b80d45ea6000009c1c5357e06f1b889d572b35744884d92227c0c40017029a5404aad80defed13caa24c9b52d34e04602c4d93e062d48920025ce2e4de8960821bc19035036ac0851902ac55d4012b02e1f05d0380060282f0000224540c9c14f00184d34b2103641328606012c0e102452230128610ca35c758e010c0ad3980101a200000092eb8389414d29cbfc92ad75307a4001062097a9572b7574acc9213e0620784d80b6ac028089151480013c03a0e2864001750a04a04a86f29c12d1490a1d63804302b4e6be53c0080960708100101a2694db60100118000092ea5344a94e51c4209317a0c48b0fa9c5036558ab99056073143038174398001756045343a3dc1263ad4303810c0ad398300963246b0e04526000e1020022f87e00b,
0x130009c891170062680500822641815a7302e3940e102002090128e245c380910000125d4948f838e6800c9c13aa4bd4618b23c3e03080500e0741d8340fc2e83e01722641815a730062680500822445c0e10200209013952452230000092ea4a44a92250c0e0430300964211488c0018c894a985165384aae060a1d08f2695d00e0148330ac0031912929c255703050e853084060582a30c5a860005384a8742981b82b0561f8000ba85013080d45bb875653c7c1e823c708468002eb3584c8e24123e4c40f11c884d4a1fa318378089152b012d430330522e83e0172267ec348cb126cac0180a01044813952452230129f90005d428203516ee1d594f1242602b0251f8184328d70ac420000092eb8389404f4d8814e401f1163801284d1c430c308652142686b84f1f000004975c1c4a0a71083307b4241bf0061c4520040009e12b0086b08fc0b0ff2f4098422cc5c80689f09b03270412953016000ba850250260a62280de5396b0c3400b3c028075e6348a60a20a457c6134e0060f022a672824286b97635a104bd0ff02cd600c9c10b40280027800c268241bf022454129c012230c278f8000024bae0e2505383a2d71c46314402b4e60045f0331743996608404c5e83101a27c0e4000092981bca70745ae24c61994214050ec3560080013c35802c4c90380a00c0648a28c1c43304801f1c0a19aa00b2a64f81c97a0c48b0fa8fc04a184328d718613c4d0000125d7071280dc3e00a2b80c04d8608002985383a0712905297e0e20c0b054618b50c1348509a1ae13c2b0000125d7071280dc25461a9c4522314618b3cabd800009450254a707509abcc690452982880c9c100a01d678035de99c110522be184a90c20b40280004837e0448a80b1364f85f85b34e008d324651862c4288b1c003946a240242700788109a4211488c1867ecfc90a1ae13da727800c268000092eb8389409529e159048f93103c472213,
0x14522304f0000125384a84d05c5185780900485caf21b0569cd1d8920f82e83d96c0e4ab9738101d21d454a2d1e86fc261e21fe5e8a81a13e0878a1801112870a59d417e4f84d8281f6a608a80500e5bc9c0f7302d393c00342a134050496280000309a0a2548b41c726a1a51488c13013c5e0000125384a92813c0140396f1584e07b9810068fc24b14000091a72780018c9570505acb4ef5889108098bd0ff05ca1000a2d1343d0df84c038b1044acc1d60689f09b0503ed4c0512a4454278bc0ac35c0000929c2543a09855c0000326323a704f78740582780f0681803c14618b0400c8662a82000a4198ba0f82491da1b0569cc0d9732e8d2c529280d8374db217530024012e715e320a302e1fe5e81308445a268289521e86fc2601c204439552cc1d60691083127c26c142dd386454278bc0ac35c0000929c2543a0e01120845e85700a01c0e804000288a6842112c014f80313081dab02f69c9e003000c1cac94c10351cb5d6c2de5c21404f25304208c0226420c44c0060e564a6081ad75c24a891126096260508bd5de00c050230420140386e08419d3d0200640d55410013027c0811f5cea610da3b1241f05d03810c0ad39a2d1e86fc2609e19c1180d34e4f07e000006134144a934a03cd48c81562ae0c49f09b050b748a84f178a181804b0384080080d4522300000929c2543a14d1ae040008d72062ec8e07a16c708419b341e53c84a4332c8d1061852da7d1430f82f03ac6a83e0b80fc238612c0a985f0000125384c8bc1662f06a8aa3320004c97729a1c47c18c3fa0003a1511d65e4c60ad01aa980017429c2643a5eb1ae630569781aa0340603e0b82f81f8470c213cb0073000024a760f1340f9650be56eb8975160000024b909809e4d0040c30ac1348509a1ae0343807d022454128e245c3806b0151101280604f1f00000497517c02c5f1530005d6f594e126358758c9174398430d61f802ca9a29,
0x108e184b02a61c000004a29606f70388e013212c4b80015600c3a04b258000048e05acb697012a0941fcc12d84f0003192b25ac4ac268a42306092080312e0005592c000024702d65b4b809404a25412c04ad234c280880af1907b00014f564ad81682b5d232c968f30c22a00101534c2143d19f29e4252183e0c679c3f97b18c500b02a61c0094730ba0704015408711400004b037b81bc0e0fd1667400d9562ae1bc8605555063476190560580d41b40a2601148300960708128607021815a730020344c0ba1cc2000701360c2487280f3d20097389a05c4c81415304a134278bc000024a708a35cd2c878552e81a96613e072228eb0141203300faa831a3b02797a0c49b102a0104a2f0268eb1000000494e2982610200d1d62b40014e126c083a5eb0ea014039e31242b180a403404bd4611456254c990e509e6aca70030141c9570000485b1a727800c268aea572fc1283a87b174398128bc09a0000494e0ea200028073b23c845aa831a3b0490e503ad7c249d71ee524b4069452600289b43500708100e5462f84f00f3d20097382e2640a0a984f0060284b8006a84f81ca2c3ea684a817a0c45b000b4e4f00180615d40a2003d8ba1cc0945e04d000024a7075bd41d48caa043c5087520e2346e8f721c1521d4080ae1769fcc20f2116aa0c68ec2b4564fe96013047c09a61124394279950060284b8006a84f81ca2c3ea684a817a0c45b13c006018575028800f62e873025178134008000125383adea3b8278a1a0e0009e0e999c20c0ad399ee3a2a813f02e264684a82050f62e87300301452c9c8282a613c0280703a1d01d8340fc0184d35427c0e4bd0624587d4128bc09a2000000929c1d4700de2522600800104840c5d9666605c0261151e422d541001066cd6d32f43a474e09a025ea30c5996468b59962fd1e86fd71aa54884c40180a2925bc2895209e2f00280703a1d01d8340fc0184d16838e4d434898,
0x106e1ad3504b05a18cae96c4ae13c3d8ba1cc0948a9dd0300003a8982e45c4a714c7ee200048026885919321d4801d8f58b036e5c0c200e01e8dc9c9ee41cb7105b2e2346e80060e51eb596f92a5b20b101c630961fd68a39150008b818443a90001929126311180134c29e055a3d13803d8d81201891c258010005caf514e9b2898282df522b65692af0e800c392ae092d7c002781566c09624709600427800bd4141702d30c6774a981807cb287a96b39095c2684f5141e8c4ab75c4ba87618d04a18c802a80001d58185107c1706a83f08e1849b84f3eca98289890001d5818990c61e04489138000523b3139a29c3286111a9941ab4f3940204e84f0960003abda1325d428a8b0960014c04f07c18cf38d50e80fc238612c0a985f04d114401540510000242584c10a22c3a11509a2282784b000025810511e20b87f97a1c884c262863c23ed4c0512a413c8a84d096240450000121d03a03e0b82d8e103f08e184b02a617c00004b0213212c0280703ad7c000493ae0287b9490fe3e5998f10e87644a9bc1bc7c800822216aa46f9f369c218531860b669c4287a01ca351201213803c09b06004698320cb25a3cc6d1c00960180a99f29e5d521109486a18980801b87d81f0633ce0fc238612c0a987004d200aa0fd9f911400004874606241570001b050cdc07200607055a3f17640c080010444cc75142354ca000009576b7d702d30527756b12a0a08095b074008b643a1181446e4509820000256cad6254144431b95b69e00063256ab649584b4f0528248ed000003192df5a6a582581c05616c550da3803c47210b5520f8319e707e11c3096054c3802ea8f024055912c90967ecfca86038134802a810e228000090e8c0dee0801f80940014f1282602693829228cdd9ba0a0255520cb51a038158f101e0302026138621c798de37c58c7207f1f262085aa91be6286e1f609a0e82d8aa114298c38da3800f82e03f,
0x149e12c288001325dc3d0a8004054d30850f467ca78005fac0ca782d0de1ec6589c01e20409b06004054d312d50c4c043869000bdd8214f57a1d0758690005442883e0b83541f8470c24dc279f654c389170510e80003a8692ba1ec348000ea2603a24716212c008246be0013c35303825c430920f60003a8980a01a45600500e5bc3a34e4f04e07b9810060280304913803c4081357a0083984f100000b98505a6ea80e1350d271d1488c04a9b12b88209e0700f88b0a20003a8982a01ec128e61741ecb608c4521a4b40000ea26170ad22a225c028073c62004488d35653801872120001a72781564b0001730a0b804300e4145202009951e0495e8020e613c001735782001f2ca10cadd712ea1000003a8982e42486504f55c0009612a770241570000765390f8005c18c89504b3fe2340200031c0d1258c20018c8281223fa228a728109eab80018f03a001706320a012d0088900a01cf18ac43e6aca70030e4ab80002469c9e05580009cb80282bdbd61fdaa00b2a64f81c97a0c48b0fa8250fe2080e0000ea260ba88638e3c8089151161449a8694522300007529c5d44a87f5ea1fc0045f10232c4e00f0fe0480a8810d28a44604d0001d44c14f10400523b1b096089120003bd17c3f86919627007b1b0240312384b00206040a291181343f81c0001d44c1722e2200128e6174324462294e40003a89829a0700480222c5b8501102722bcf627e3e0310d79912b677d5fb4c48a2d0df89c01ec6c092470021d1a72783ae684a817a1fe1603304b4f852cea0bf27c26c0195d0140700300c0303c8458512d071c9a8694522305a91504a54c400000ea260b917129c5303f80500e5bcf118136491c2580100001806000bd4b4cfd1fe09a7f15707455c0006c1b80e400c0507f6a84f81c97a0c48b0fa8c427a8a4349684f0018060f64d6208aa2980e86447908b0a268097a8c22833470883020d30b38582640f522801,
0x10005d428128128b78391cc38aa180d04627c0e4348002ea24ca6a8e0c86552d000c1c140942d75bc8015ba973b80a9281954da57c3e838128a08003560140140386e08419d3d34e4f04d00402a01654c0b13202e18408aad21ea540a1740d4b303213e072a182c84b4021a42884d04a0fc001750a04a04a14c0e0010002784ac40428b5802c4c90380a01002ca9819228a30608f00005d4281281261c5129490c82101317a0c4b302884d0344f81c82507e0004a14c0de1646b04d04a0fc320000a05d4945eb028505728081860fc0b8610224543e8380b2ab1558140a23c09b0c0490064e0a8c316158fd8ad21409ca906901a000ba8502517ac4a86426830c63b61000020738240ac1a4068700224541283f1ac0544404a01803c001750560e03f80a1b6d84000081ce090a407d0180e000175800184fb99e088270078813f00000325d1b61e8001758018381c28607019018078530420308ba0f81d00700f0802654781257a008279e300a01c4488d3565380180a0e4240000db69c9e0032291180941f8e50d2000bac00c1c1403d0291b60cc5d07c0bab181395250c18c1283f1ca1a400175800e550182d29a1d1430380c82e83e0172564e818078530194071480802654781257a00827a291181a40017512b8382804b406af0940610c6159430610d20004ae0e0a012d0182d2ea4a0a70653981a48380012a5d4a68710c6505002072ec6b42097a1fe059ac0193821680500038c018241bf0224546183f0bab181395257a008278c70005d44ae0e0a012d0182d25053837861036558ab869320ac00022844c5342eaea07e000b785c5c40fc0016d0b6b281f8002d611d5b83f0005dc1582b01016c0009907e0f82e07a07e11c3093709e7d9530001325d02d8496be090318650c200c050721200013c09d1b67d800099c645d41582b0b62a8cc8f11c842d54a860f6425218b63841a42ea8f024054278741e61846e1f6,
0x15301e018229118a196082a1c60ac2385b0b802c2517c00a01c0e83b0681f81d0272a4120df81122a15c3a175032704348002e45d42822912aa380a2981264a577b550060bc2a000c64142f52035a4b516f3ae5ae02c49a985ded54241bf25209ca90030141502b81601a8640c9c10224547182b08e16c2e02507e051431cc0161a40280703a0ec1a07e0101d0001722ea140a682a32abc00b8614da711a7023008d59ac2070060bc2f00052a12ce30080005d4285ea3f880101ad75b6b616f28f02c80c09a6102e3954c12a0922c5238010060281e0b20400c81aa9501a19025a7550c7303480b00a01c0e83b0681f8040002ea1409494d12605008af2142360248b148e00409a612744ac0b861006029610055860741d8340fc020c682507e18d5401f06aa54069c5096a19ac8510ba1a4001750a04a4a6a2801649001344138204328451280140386e1a44155a0a40e22e07f0161fe5e83907d0700041eb4c51862c1b86b4d400c0505e0009c01f819382d393c0080de0c81aa950281180d04b5504000dab06a438c158470b6170c81562ae0c49f09b0161c1430630b40a8348002e45d4281280e8024012062c86d43b0cf1604455993b1805a87088302059c6c82648a12c4b041001838701b81bcbf0a686f44eacd47805574bfc392861860fc3825908a428139520a21a4001750a04a04a94c0b47ec349f90008a0a7845282174bb1ad082bdd4da000fa0e1678272a47794618b2f43fc0b036096085ac00500ebcc6914c144064e08522be0fc45267122d380183c08a168050004f0020241bf022454001750a04a04aad70e0490013440fa2701c0810269847d0331743984b0412f41883781b2ac55cc82b00400c94301f06aaa0c68110d23140429502812c288b30c80943803f0e4000b91750a04a04a02a1280a93687d070a080035605e01403a2602c4c80b8610a457c33a7a01654d4a8140c80941f870096d393c008,
0x107e02c0017205a2540a8771a284c34809004054d32512f43fc2c06651862cad9df57ed312284b0020605a1bf09a0fc0017105a53c0907619e8c49f09b3f8705430300f08a446069012008d32512f43fc2c06651862cad9df57ed312284b0022d0df84d188030092980269840c03f07c11c0582b0b6170001722540b5132020280941f8e6460230d780055eaf1258120d01793a0b300602824b5f0009e00300c0102546016a518450668e1106041a61670b04c81ea4506e1ad3505d1f404d308331743994330b52a0b4a9a0104a5c923801030134cd04b5300f82380b05616c2e0510d20fc001722500b65381142c59409a61126a60ffa47096004298446be0a4162ae000018470112780300c05107c11c0582b0b617000172250144042860662e87330b04a0fcd89212400a53724d0582400906b69812cb08080a67e00000613803c4093c0180602883e08e02c1585b0b81a4001720a20b0089a51c61e41306d0344f84d9fc3826fd4304e0a67e00000613803c0a88108a8a4462130d25e87f8580cc0602584d07c11c0582b0b61701f8002e41441614f0103b89703305221c2f8e350c138299f80000189e0514522302681113803c738810583bc0401807c11c0582b0b61701f8690005c82882c25604943033174398270d404a0fcb085308873d1422750e0a49e0e70a21a4001710a2ab895ae029c0444ca8f0240302780e29010130800bd40b15e00801c2382009951e0495e8020fa0e0278ef1200000402c02e1840a0002e45d4058110e80201500b0005c8ba8500289a4288450004a71914c4500447a8590540941f8270005c8ba85045202c0b0e305611c2d85c43202c150df06c348590134c24e8958170c200c0505e000a541204b4f00140381d0760d03f03a0e8064e081122a050001722ea1411489504e23c9383f314a18fd20d0ac1a4258000a053114cb512ab794b84b5740b03700b41a1400faa820012c368e8,
0x129e0544e01110201c002af028d10058070004140981300c0300002d00e01c0100040a000000020004b40500a0040002781257a03c278007280180300b0018cc010020160008380f01e02c0002b022200040005780303980800183c0580c016000b90084265e87f8580cc0900904b07c11c1585b0b81400faa82001341fa8602a1a4040002e45d0061fc2dc6495c8513826fc1283f022a180a86907c11c0582b0b61700017229c021ac85d0b2a402884b07c11c0582b0b61700425b0180900a0120005c837815466030108231283f9788a123000c2f8d80140f05926157610c2097a0c40781893e0720a4198ba1cc9d0598590fc0d01d2950480481695304a0fd480510100f82380b05616c2e04b0005c837a290286940a8e308a1e41306d0344f84d9fc3826fd098692f43fc2c0660480482584d07c11c0582b0b61701f8002e41bca780834a058718450f20983681a27c26cfe1c137ea180f850550401098692f43fc2c06603012c2680807c11c0582b0b61701f8002e44a00916e324159432900a212c349fc3826fc1283f0280f82380b05616c2e0002e44a0a7008248009a209c01e2040b0960de0c81aaa831a7740dab06a4048040412f41893a006018a545983f1805a94611419a3844181069859c2c13207a914008370d69a82581805a54cc81562ae9b12b84f0a20c49f03950c0441f0470160ac2d85c0d2000b912829c24c0a0040009e1ab35808681c1781e0d0003191280a12ae57ade9588a40910f0aaaa0c69dd4021a585a950300b4a984b0a2000b894e1261c40890f52a0b4258554d895c27a040d2174090134c20513c0060180205ca9802214426aa831a774a981807c11c0582b0b61701283f02a000b912805a05985a860662e8732010d21458604f05280c29a950300b4a982507e0f82380b05616c2e04b0005c8282af5792990194e1288a40919252a0605a9150aca19480510960481f04705616c2e069,
0x40100000a000001e00160180380401a000818005983300f86a2e803502069006001360150a2058008002980147ea1400c04c0080300803404000204534011d207e0781880000e6a40085d0de0c94301f0061a40100906a030040061660294a8050960540028f01a43c2aa6c02c810348010a20540180052e5300507502a004018690017ac0280e00e0440280005001154004000c0c019e901e04c0180600009c0290c00a020002ba0126340280100135c0202e008020002b60064f8018005f400014000010001590061d8004040007fc01499001000fe802039002002670032a6004003f60000941f80000024800826108b302881a27c26c140fb2f43fc172842ee08805806098454038080ac0543480d0080004a800420a546e9b614a4a0070111a01b0262170160240781300200c7a1bf05c3fcbd026108b30288150000689f09b0503ec0391550c05c348080960004adea008038038113d465ca30c8000ac15b8ff006038038115341d8a30af000ac95b90100220c7096a1801a0f7a0b51862c1ba6a020005a63620d646cf890d47c9880200a3361306c1040be4686981803c0801903552a12d541006a4640ab157062910988460344f84d8281f601c8a80850c05c3480012b7a8a68001422f57781c0106c92384b0020280a0070060481182100a000370420ce9e9a7278004001595ea52eb5d6f0500300140002116ea541a81f096148118035de01c452070240783406051862da7278004848100555504000505309c8a446352320558ab8693589649f09b0507380a8510984540400012b7a8388174ae05427851000f700b02e1e2391431e11f601c7f97a4261a42611509a0fc04000]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_6 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_6) (List.range (2 ^ 3))

def c_Kw_6 : List Nat := [
0x1000006dc00001b6001326d400001b46cc00000006c8eb3a8000004e00000000e94c4006c400000004c1b04bdaf6b8000007900000000000ac78090004b8002904d000000a8006b400001ac6adaa0003d00000000000000000000001a9054003a000000006a0000004c0000000000001a700000000104b4a3000000000069800001a50240028800001a4001a300021688e70000000000001a10001b680e6000004b12b4a9290000039400000e438ce2001280019f0019e49c000019d284000000028000000e100000000e06719b00020001260000037d25000000600049065000640003c66923000000007700063001990012266197000000000000000001210012065800000de0019500000001940000064c000009f64800374006449e1d8756418f000dc6398d0018c0011f36c621d11e0011d62d8a000da6258861d1c46c0000186000000000000000614d96118300000000000009d270d8000d7000006098112c000000000000600d60017f5f80000000000d50011a26c001cc005f40000000269195f04a000d4000000000034c615ec290000034800000990011808d7a05d790017800000345175dc3b45800000d0000005d8601c8715d43a0e438000000005f5d1734540000000000005c9711c170000cf000ce3349812497000000011444c5e5bd6e0000044837444000d8cc000cb000ca120145b42e000005b05d44000000960016b43cc91bcc831d0e0010d0010c5a9695a0000010b59d66595640006e1b4950000058cc600000314005886c1ac945850a000931706a000005815f42492578c45749116c47000c32408f0015c420c20000056d5a000c100159000c01688e001582fcbe0000055c35001562f4bc41c0f0381f0680101c0b0080301805,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021885c000000000000001558580000000000000008d000000000000000000008540085213000002ed0684859414ba000004115454d032e4000000000000000000021154951000005410284022000000000000000000001620f83a0d8320b828000020982000002078180081604002030000000000000000010153e028060009cb8230b72d9007fd4e0000000000000000008b7f94d7f4571a54c2294b3fc000000000089529493f8b52d1fc3f548221fb049fa51d460d087219f95140d7e1f77d800001f57d1f37c800001f104c11059f02cd440280403000000fc7bc007b8000000050c000000000000001ed00000000007b00000000001eb000007a9e9001e879c000000079800794007900078de278400001e02c80000000000000003311800509df00085778fb0000021000001410000000019114002c40000083110fa00000000b0000000b4320b0000005600000208000000007808000af0000015443150000000007400000310c0ae00000204000000077540770f976c0076800000f82b53f001d9201d8001d77587f000531080000000000f71f8f67553e7513d000000bc41100004f0ac74c000fc003d4000a01c749d100000148ab2a9d04edcf145ce0007d4e9cd730681f0000000000000000000000072c00001ca3d139000001edc93cc003c8a9720002a00071c00000003c40000000000f07180029c504e0004dc67001c53bdc470dc23b826000ed705c03b0a6001bf000001e80013d36000006f8250f800000002953519800001bd4d1bc001336ec00001ba6e5b8,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000864000000000000000000000000000000000000000000]

noncomputable def c_K_6 : List Nat := unpack 10 c_Kw_6

def c_Sw_6 : List Nat := [
0x10923d0010fc1e8324980bd27443c9703400013123a481ee2b40491c03c024a49480012a0ad0b12363f4150bc03c0245a000950569000af2020284408f11c1948e05e27e010908030166d88d8cd0fc0087e067202000a20a31c2388719971a02b8f08d215e78c4c8b03c8358589422624484c0553c44005d0d41067942ba193460008ea4595056c9e8021f81f84b86718e0012284c49c3d4988021f83d0b606718c0012284c4903cc890021f81f84b06721a0012284c49c3c48000e340400a71a2000130cd19c33c3e45180a1102f05d8230084840180b1462703700023b2a0adaef1ee404011041f83d0649302ae2602a9e227a448988c001453c8d11b20261c6c8991607902ba193460008e8b22b63dc049211804c48900a00653c8080401628c4e01e3144409d98921e4e852196012418cd19b3a84842f06e0ce000a21a53965c8ed96e2da4f4010fc3b80012284c48e92d26a5274e65c2c9b101400ca490100802c5189b0012a100a07008558ac98a25c0d0050032902d00200b14635c004a840280c021573120788e18a312000ae36232c038d010029c6889099732c000263991f2694801a201c680a28002880cc0004c1e03c87a19a33867a5490620c77d0720d41882d0521941e688001c63467ccd100034a680f91a20003eca21f1344000258fc072070f00193bc3f0438112042e0009cd104698f201d346418ef9fb28e7e806144340700f10009da6881c01c3c0064ef0fc41081902219170700009cd058694f181834e794004ed37e6800e0370327787e20740a80d012193c0004e68543407840e9a23c4002769bd3807b4e00004e8508a11c00009ccf31ec380001381e53d67000026f3c87a8e00004da78cf31c00009a8f11e4380001349e13c2700002673c07dd0c80039277cfb21900047cef1f5432000369cd3dc8640040a3807a4748fb01877cf39423bc7d0f01cd3e078ce01432887e0f29e83c400287a19,
0x13bc5e0be0443ca5dc039e20004688e1180d238c030102965287f0009940a86a1791c4034091fd2987f0004ca2fc354708060202284805a08c090028f21e2374004ca05482d162232fe324068121921843991d09c0142c015048350081460e00bc0c9de1a20c4f190e0a0068181e0346000268f92344488b11c0d63580315c120168230001ac801668d400c040450900b41182700502a6f46d0009940a911a002fe3240090339a0c4301e3088268f28004527111611b132000a20ce1921d47706904401c55897228200148322842583f8d4010074f10140307941005322c264f08da01a0483087309c3f80782b0c013c4980502a090231e33460026506948846d11a2d05433c5800e340188cc07c0043f00d81316a3fcff1a20005104c0b01a428c0024449293d11a46402928260d40043f0200350821200024f494130798d2398188071a004c2dc458b63440087e139190001222234021307b8b00043f0550950360b40024948c130788a301a0483087309c0140a82408c3f83d0a31602144307110e088039e2134110f2801206734179e00327787a0110720e01b800388c46548d00c21382d00502a29c068121121982d94a00c04036894000350bf22399489d16ad6160034090560f41a0a58062c81b0000d42fd329168ce5ae28c0287a1282944882408c0011182845a890678991467fd00201344000260f913028c708e21c665c680ae3c2348579e31322c0f20d61625080014406619c98912130154f11002ea2e86a0833ca15d0c9a3000c448e8f40043f03f0cd36e568ec17137841c7e81e0122d00500323643c9e80028828c708e21c665c680ae3c2348579e31322c0f20d616250898912130154f1100174350419e52fe504f305743268c0011d48b2a03380401608c4d84c1761b8338021f83d04718303c0245991c0009142624749092d290f79505685690f00802c9a06532c6102f13f000921290f7950ae404359,
0x11100a8968fb0ee2f4d80d8156058039e21fc23c5880009a1a5000050e601808068112160001441741b82f0803de640c780009a3506717b0c201808068112161098e10181cc308ce0fe0500c1e52d6740100530741e01a1e115c4449e00f0560a02688d1fc23c589e3346000a20ba0dc1784001e0122cc1512d01400c8d9011f61dc0004d0d28000295a1560180808a0d64d82d9c112871c6e8720883383f8140307940285802a030431c313a058038fe11e2c4650ab010074f11a30005105d06e0bc2000004d0d28a4bf8ae1c41607080d024518001441741b82f080000134be17a2fc1cc2c0002882e83705e100014790f13286f8c600009a8b11297d0c20346d0610e647400180400ddc280ab1940880380803a788008b139a0c00d05021c17c570002882e83705e100780d180009a46c478011627344203c3b25bcf30180281fc4b1a33ca000268f1100004589cd060068280c73c00600a07f12e68cf280009a3d4370011627341801a0a0318f00320522008a1a3284000268f30bc0780489c13635c1188e0dc1400d0303c0004589cd0640a44005e2682bc019423460108200b06623c0004d1ee2e8008b139a0c00d0500dc130471e00640a44005e0ca658048af0060ccd19420001347b80311e028aa8bc176000592ab11c0286108f11c000592b815e028018c211e2383280420802c5219601234104a190bc20014832284000a20ca04401c5580803a788638c621a1400d0ad0022c4e682f3c068c0004d236c445700d0241843984e00a710120d4020320710e119221c828cc3ae6a0738002885a8e719f1ca04ce91a414245c2a9e206a74c960a22f42bcf18953a26847317615c784819a323220cf28710327785d0e30720e01b81c3c00002686f162028018c211e194609b92fa504f300442202c52196012044c00b1284000379191c6064ef0d3086790688313c633c211e10027347185743268c0011a0dc4607f019,
0x114819400006010ae5b1a0e08c0105c88f01608c308090982380188500c2402d0461a8574004ca59a228450e1001328150d511e0180806842a230c99922980305584b1f2124399e43460ac1404d0b278c050880fe08c3080911c0d03c00407a2bc250452846b41d0580060440b0073c41c8221e51fc00037069624468400250d20180808a1301cc1a09b1ba05c028803166343a09d02a0305309e11e078048fd35c5585a01f07e0d8071a004c688001440dc04c1681b0c827c2906304e0200e9e20043f04e04d0b23480a0183ca03cd185e0001a48d4a840a82d010054982bde017a156000a206e06c1743e8cb080001262074943c82489c1c03c06280504a2480b8271ea44c001440dc04c1681b000924142094983c8150d334611c4c0002880d81f8130363480a0a3010074f11cf3326fc840021f80b80f82114413c0281514e1b04c0183ca1a83700f3461780006923532903bc0702df5bc02a1a226c0105e1f80b80f93700a3c8788521400847386e02868c003c5235329253816fa0a969a2c130000a203608004c690140307941683e0041787e02702e08450866212018082102a25403700803a788d18000d246902a0b99481d2517a2f05f0158800041787e02e03e03cd18521401e8368211443bc35806020544460e10182003700049e46a540052b62bde017a2fc23c030100ac550068121c42307080c0012a00295b15e5e8bf02a1000280191b202002542001585683f90130a6cc11861012238050031806c8004a800a2b104073130178000f90dc1cc118610122380203d15e128229420161600181102c01cf1072088794009cd0fe3f8478b10001342f0d60005105d06e0bc200478cf084784698433c815c58a193460002686b0fe0784e09b1ae000ae3550c2078c30d82346d4c112f0002c902a0b006160030100ac550068120c23882c08c1c20305711127803c1582809a164f19a30005105d06e0bc20005003,
0x102c01cf103d15e00c25045284004719cd0680082f0fc0f81881080c0223943701a0ce68c0011923488c1587300c040fc8ae0d63bc0f83f06a03c161e30b61980b8272ca7289393e0de000a206e08e2600202a11c00c3802f3c002c28011074108248433c804c0d8a3010138100543c21781e0843cc68c0011934611c1586b0680d03c0730012a10120800a1401a078074108f08730080a8470030162603802f3c00440b08109210cf20011c67340e9e2000465df04e0041787e051076080138170cc16c108e61d84200301015c15c148322841180b0070542380180502a138280120e02b41208a018044298803c21b80401d3c4004719cd060780d180023246911bbb0ce0082f0fc0a20ec101a31f03903d90b0423987615e0dc0026511a4a6ef0158d30ae07804a144242cc0500342c2304e98e2a02b8004a840a020158cf08c000a20ab0260f80b866212058038483ac2803d1630e41100a0183ca28c0401d3c4080298803c2004a992b186290339282544a40d07c0c40087e0f81c8084d60650f22283d90c08c02c5c8af0066580488f018214370290ae7344d9a30bc0006a8ae1541708a8200a6200f08012a64ac618a40ca19c9412a2520683e0620f2228e689b0043f07c0e40f64302300b1722bc0199601223c0603301c6801305e16e22c5b1a205215cd18001aa8147b8ab032778a91021703f80011a2386f0e01be2302900c9de1e8070f010511e030428e32a46ac811aa1706a4009cd1360c8a10001aaf202b8340f01cc020b9016260618900005102e8f51c0718b104b1040d41f81f1de5841400f0582545483b1d857c1d0200a80082f0fc0f8188108e50dc068180490327782b81c43268c2f87911423c0608505e780698433c8344189e319e108f08001aa1ac4d87f17a6bc6c12f0008025400340a2600401b08e2040b1e23460008c86b08e3dd02090002414e682f0be7802298128400015a2346046c32804,
0x107e0d40782c3c63880603401c680918980080a8470030ee11828011074108f08490867903214d0bc6883182700238ce6818028104240002881b81d81305a06c0404e3467945700023211c2500d0241d43a0ee1b8298029c504a388570009948111382a450b402280615c248348001ac341688330080a8470030161401d0423c2124219e41301181989000238ce6853000464238f70763d47017b10038c071a004c1785b88b16c6888984b1f21242803a0760101e8af006128229420162602303302c01cf11e43460008c8471ee1a42985f2e81183987911403019868000464238f70d2c4c1d80a42e36c7583b1521702c88d09a0d81f81f09e1a80281514e1b0030100182b83306722a080299e11401480a0183ca038d00260bc2dc458b634403c2b9a30080f457803094114a100b1301181981600e7880011908e3dc34b130541a08802805678c9d92c3460008c8471ee1a5e085700a0540601114a2441d8a90b80943481701c680131a200051037013036120208a30c827c2901403079431827010138d18020bc3f02b8002321a501a4605433c3380502a030088a51220ec1286902e0f80980809c68c071a02442d42f0ff344000a206e0b81884a8aa0ec144001190d280d2302a19e1242b80502a3ac6d80d024158340e20180445703b04a2480b83e026038d012216a3fcd10002881b82e0aa0c428c0404e0ec1440105e1f815c0a0183ca68c001190d280d2302a1a61983f88d09a0a01580f0800d4f18d92645f87d03c1581bcd19e60080f457803094114a10771301180881600e788001190d21247986200a054758db01a0482b0681c4030088ae0762a42e02512405c071a004c688001440dc04c0d84808228c2f06413e14831827010138d180023293d01a4605434c2385707a2bc25045284004719cd05e1c0f000401608c30809098238018110004650084600c040570570520c8298803c216c3301704e02027046,
0x11a40500c1e501e0ac300fe3c6004e683a3461780022f4524603704004c178d100e34007cce9261ee490170002881b8b80ac196100002294949407904907607c1700f3460082f0fc0940845102c0c00c4f18011c67341d86e001329149190502d4d100e34007c928de2480b8001440dc0d8310cb08003c158280680440b0073c4118f19a30041787e04a0008a48c8690760ac0782e03e084370020bc3f0251a3002734188281fc2647384426e1a819991076034090740a62c8b38a70a0090f1800598b456b2d92f05e8128571fc180140313c6004e68183ca00114a070dcf10220441c6070f00004441bc280002881b866872280050f289706a1000782c3c6004719cd00e058f11a312c1f81784d1da0082f0fc094140090005b3328bc17a04a8891637a0a61001b00028804c3102d07c05c108a10445e43700809c03c158011c673418828068044231e33460082f0fc094002652262328142681707c11c071a004c688001440dc1743e8d2146020270df1ec12c411e41bc0b80782c3c61d8288200a8784008e339a01c0b1e23460082f0fc0940011311949e8101781707c11c071a004c688001440dc1743e8d201e0b0f18a31be3d8258823c84987b83c1087983b051040150f08020bc3f026814280268f2808102088768fe3c468c4e80d23e4e01d02f038110f00005b2600bc17a04a8891637a230140001440dc11c098480820b40d80044c93d24a0408e134001440dc3209c85d0fa0012224c1e03c900849092064ef0f40e20e41c0370008888c311088064ef0f40e20e41c0370387801783a08c4e0901331820285f8ea17c3a0020e90461840484c11c00c1a0860ea27806874000b64c01782f40951122c6f8dec1d8441343f8f280139a001161180d41b8178fe1aa774f301c05e7800011845e1ac1d0880fe0282c88d09a0101508e0061dc4c00095081503200068034090750e83b40281509e1a8448330201140b81f,
0x1020000150f30060285f8ea17c3a06093333c4f83783c1087980200b0461840484c11c00c1a1452464941f83501e0b0f180e340534d10002881b80686402e04c0d8a3040150f085e0c609c040810027340382204a0cc0a81f1fc1401201200a0a80a04a3c468c0002a08e040071a004c178459a2000668cf1a21ee034108a109c6705406d3aa0bc228330041787e04a2303c0628433c8004719cd00e0581a01113c0340805600c0540f89309e3705302b1c40305704605a7883700005409c0a0480820780401d028060f29b42b06e0ac80a17e3a85f0e80083a411861012130470030041787e0280783e86a9e60963e48c0f018a7900d0ad0be4d48f03410c114110073c40cc4f00d0201586e0a61c40307f1e00020a45406d39a0e87990a00c0545701f12613c159a30000a81391805a860938f70dc0302486f15800069a2f4a093100a440920a0001440dc3302081305a06c0002a1a692527a4c4128287904703c1007990a0520a0060a80da0180a8ae03e24c0282a26c0780002a4520ac4500c000b3409012018000c0810020030000d702a50c150009960300e0d028e7807f0870220300a8000520a8009cd062180f18070440941981f1fc1401208a00a05419028164310f10000548a56981e166078048d93104c80515b20e6e80202a11c00cdd9201304789a85f0562183a8ee066088039e20027342111614a244f08fe01a0488f995392100148281502500306b03e388590c415c000152295a609c190b010e068569e03461c4030c415c1ac0f800054b4d1691b0d2c44158193bc3d08c8833ca0e41c0370387800011845a1bc148193bc3d08b9c20aa7881c83806e070f00401e60a02786a00a0542b85a0d8598710ae1122c8b005b0000a86881f0680d81f81f01c680131a20461840488e0080f4579733b40a419142016160019060c627c2906404e11c660410005103701305a06c0401d3c40087e03b0783e86a9e6,
0x2064ef00600800802803000000000f40020008e8060720040011700a0e00080022a00c1b80100044c0001c3c00000031000200c020000dc0003980400200000119004194000010040008d8040f6010000004620080301515c42c01168000b68020731fc004000000dc468018293901b07f0730ca1ecb4801000000688020f2048000004440040b04d0183f8110250660540f8050540502a8043c40001500007c05c1283302a07c068470684183b0511bc0b86f8f613803c161e3092068181e00005103705d0fa12c411e400628c100543c2020408010a009009005054050e68073c468c0105e1f80400002a628010110250660540f8073c43f8310010a009009005054050e68840782b0379a33cc0082f0fc]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW2_sound F_6 c_K_6 11 c_Sw_6 (by decide +kernel)
def F_7 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_7) (List.range (2 ^ 3))

def c_Kw_7 : List Nat := [
0x1000000000000000001ba51400001b900000001b83c85051000000f16dd430003e50941001b66d4003c0ef501b4000000013f001b300000228ee4f800000006c8bf001b10b8006c0006bc00000000000c6b93d00000001ad000000000000000000000000000000000001b800000000000000000000041b44f001ac001ab4f13b0000002c000000000000001aa000ed138006a4000013a4e400001a80540069c0000000000000008928000699a500000000881b138690be3b00000000000000000000000001a30000068800000000008727c9e00000275a10013716c004d8000000000000680000019f000000019e2199d671354d133000eb000ea4c931000bd2f0bb4c12f0000000000000000000066c00000006692e2152d6652c0012b210ba660e9001976599565000000e820cb939c0000193649910012a6400000000000000018f000000018e63400000e6630e50018b0000000129629890006b00128115271a8000000000000620291105a61c8200000000000000000000000000000000081000001340061800000000000061411390354982d2007f001250018406d830f4000a000000e3000b81a5824918160026000e2000e1040000f0e037cb70017f000de270001a12300000374b60ec671643a00000000000000000000000b5000000009b000dc000005f89a264580e434000db0017d2d1220ccda0017c000005ed7a5e47e000005e121198982cc97000d9001201951f001775d8643602c00000000000000000175000d7001745cd72478431f432000005c51d18cb25c16f000b15b87c0011c00057188425b51b46919000d63543100000000000016c5ad180004c35096001170c0b0000005a8af0016934cae458210502b0344b014080080100c17,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020100000000000000000000000000000000000000ad00000000000020000000000000000000000129671ed152b056000001e91444d124440000000000ab000007fd664400000000001fe7f42f7f00000000000000000008079595fb7e9f943d64001f87ddf6001f57d0007cdf2001f100000000000000000163589615815f1e0771d87500000000d23455e0000000000000d04390d430aa33d0b154ce33400000000015d5710a254cc32df0425ef039ee184ca0015b1d0382a5ed5681e7b1eb7a800001e97a1e779800001e50580707400790a804c060640029c9478c007880000000565e17800000000000000000000000001df0000000000001de000007740000000770000000000000001db0000000000001da7640000000761d7759d5104000004900000000c91cc00101d40000f060c80000000000000000000000000000930000031c0000000420920001a000000280924400000250000004800000001c854070000010700000000602989000000090000000023c1f41800001d3000531c4a5318000a9d2744c50dca4310a300000000000000000000000c3000000000074000001055605f0000023827179574103f0000040c000015628848554000000000154001cf409537380040400734005482328400400003fcfe3f400001512345d5414f1494e3f07000000000000000000000000fb000007300072c000000023051171ca534477248b3e8f97214c3e1c73ddc652cf6309c5711c3708c10000052949301c11bd4800000000220d9c03d4006fdbe51c0000146118f4001bd6f1bb000f300000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081e0681400000000000000000000000000000000000000000000000002045a000000000000000203000008080000000000000000000000000000000000000]

noncomputable def c_K_7 : List Nat := unpack 10 c_Kw_7

def c_Sw_7 : List Nat := [
0x14468a0674a8230800d02d219e04c0a8cf21a430858009940a86a94900e0148d1192305180b14903414cec1d50380740786814a75c080900187500fa0735837c6f0b603c758009af3a26a8d89ae3a6024ec9be308048498f400091de0bc941c5b00981519e4348610b0080185816f2d86fc5385b0a01f0b680041c8c512a274503380494907a0bc0384b09e4b45713f32a20c7b91c0080186781302a650c99c22565300105b292000594ca44a89d140ce012340152ce2de190500042e41540105b2927742304200083918a2545033804ad32da04c0a8cf1824348610b3c6010b796d00083918a2519c348132cf3ba0086087b08c0c4108410000a111a2545033cea80c3a8388938402b0448138243b00940d9d700091ce01184621bcd780c3a83883c9af22409c121d804a06ceb9bb00091de49c00d4461181d10187500fa07358110391581be3785b01e3ac004e98000d44611806e3761c83495800244ce98000d4838e1119362128ac9211b20007b0f81e4bccc90163fa2f8568004020180215615a644038d51a86ec4a8f0000819060b200a6202283000e014848cb02c6c4c40004028325400600855cc802a324644c80002b8d88c20193087640fa073580012511d22a454ea8782c87e8fc9f840e7f0ee00038c6b0f39dc000694d49e63b80007d9593ca7700004b2100b00c9d90187508400d0c0444880013a6038d61db0be4e48a9d53de7b8f681d2b26a4e89d70013b4ee027048760061d42107dcfa1f240e440e88013a60249d9d90be4e0eb8009da6fcd481b04a030ea1083ec7ccf89f040e75c009d30124e8ec871352760004ed37a744f09d10009d0ac1583a2001399db3bc7440026e3b4774e88004da764ed9d10009a8ec1da3a2001341d73b0744002663ac7ad03800392754f520700047cea1e940e000369d33c481c0040a3a2770a189303a750ec9583a67a0f01d13c877c2e0a72b27b0eb9d63aa00287a07,
0x10f40b00c9d904e090ec02503675c002f55f41200486f17c6987008f3ac69ce69ac0f2030ea04900042051139058064ec8270487601281b3ae004e991a3665a4a216a17c0f4178005e4bb97aaf65f4120340b20128385794327810cd69ac0f2030ea18707e76c160193b209c121d804a06ceb8002301bd281390005502685f3ae4201101411c758d60005dcbc4240691c40084602b0503003d821082010030e2232448260c60da410ed10d0380745301a022028239d802003c118140440001480b01c420eb00c3a807c0ca073582040b9db0fe1f8041d9000bc9772f65f4120590094068248c06b2341402116f160010030a721a7542d8001640251422344e351129190000a40580e3b64202380a0220043d1d30a60f0ec1ac000bc97d0480128390211917c4f49402a024250658160302f8690071d8298000b215880404109054048ae15b212002540081623b0150122b856c848072320d49f8052700ec1a0900c048c061d403e81cc017f16c078eb0010365c89c8ec3265b0a987d360148eb9d301200c13033358764002fd1f03c4248f002c50c780d317c3480020140c0205791900e4688c8001642b15c13f27e2b8b680040281a5420315a4e07d17429200104cca4563548919638200810856026054549c4160338850a738600101a2444634c7100c3a8388930402b0448889381d86b0009d314a75c1280048e7003520f234c48b90010f26a05b8ec2a61f4e9809006098199ac3b2294b91d70003e07884941e46cc980b18821cb38c7050144318020a010810856008018860440e45608681a0a6760ea81c01a1a00809001e078eb1db00206ceb9d301200c130333b26b0000f81e21250791b6265c80b0181e02545f0ad000805030089502b4b68460f842c0002844689d140d121a2806c14900083e652311aa430010f80c40843080005088d138261a242c0105b0dc208fd96340e0842b00400c5240e8500f80007b11b,
0x11f03d87a0f214c304b713e15c058a21170303c8181530d0468ae9dc13817401809342448d104c18c1b4820db3b4810a480400c55c8681a022028239d82b80700e8100107641401701e08c0a0220000a40580e3b6420d61d600233c199d317c5081c8e212c1f45315b0003e07b2f21e21205916300423015846062084208000508a11722319e57001050084144318210ac0001422845c88c699571185d4a48009948b9060d52a6030ea01f40e6b0408173b61fc3f0083b2004ab9d3000be8240682304685f0140440001480b01c4201183b2da0d0041d908a1640b9db3ac0045f01815c0c0e99ac000bb97d0480d12a0569192840583d13e30206ceb8f230c0fced80000cab55b1190de2f80b0183680bcc10243b0508928193b255c67833072004e98be212634c702a024250658071d8298a98e212c1f4000f81ecbc8788481642b0ad849018750160193b209c121d804a06ceb8002102889c8005f41203791a23055cab86c09c38c0c9d90f26b0001081444e48996340e0017aafa0901bc8d8cf0042301582808c0c4108412b6174198030121306306d20836ced10d0380740d01101411cec01001e030ea01f03281c1d8230280884b0000520e40580e2106b0eb08102e76c3f87e010764000f81ecbc8788489500210035a6ba1ac5f16733a66c67804292140a180601a2f8000f81ec3c654008400d69aeb9e23046d142234563406715b008474210001ac340672065a650c891b802c3b4a100400c034210cf13a0007b4a8010801ad35d73c4608da284468ac680ce40e2f8a481d14c1548c81001e08c0a0223ac0680880a08e7603411a2ba7704e09d0ba00c0480005202c071080187500fa073580d02784b00e50c6d83527e2040b9db0fe1f8041d90022f8198393a63884b07d000bc8788481642b0049530406a4cf8b733c738269063ae6b00006b23611ccd19c340c488d04e1c61b0ab9ac0f2030ea04900042051139,
0x1006024ec9ac0003e0262221e41ad22a07234080d488513a1749a1332645440010804c0002622249491503af52325882f17d0406a4b09602be578ee0004509287c91809456433036016038ed83304c00c049d9358000358f81e43d824912004144318f52380001402a44e8b86990d008018ab90d2b816c004ca1a88b9142274464108c81001003c1181404425ceb01a022028239923b01a08304d2025e40005e0ae00c049d92100d8330a61360d45f00b01c76cd61d70002c86a0092361ac7c0f25fa3880880a07c0c83e80f2b86b00d0f51620082e0460620100314912c3c0080083b2760004ca0541b88da2e0d63e0798ae00e0150020201a36c2182f07a4d41804526e2b8ad020352168508bd1461600580e3b60008402607000c049d91a20f81900a022004e9853034760d60d03b8388288d70003e07986e2368b8688f013c040041d900274c0f1d61388045507d01e42c098151725280101c0a83e0310cd01a0007c0f30dc46c6882644e3884a02a024394720ef00e3b0578ee26a0580c18813a1749b820352168508bd1461600580e3b60008402607000c049d91a20f81900a022004e9853034760d60d03b8014000f30dc46e5400844c2b80010804c0e0018093b22904f82d090110860cf030154a49840242f8028a82b02b81f9db0b254c550eb0d60a10280d3580007c0f363846c6a8db02c6f4a300000c021b1ab941c33c9f9180002c95c0be04c0e00196c09a17ceb8c82b0430dd8002100885901411c758009d33580007986e9943548c04c0d42b84884c1f4358010510c60842b1da00274c040102ae1700787d1543ac35a0301a764000f81e61b88da2e1a62580010804c0e0018093b208859014046004e981e3ac6b0000f30dc1318807d0080185415721a0680880a08e760ae01c01a040041d905005c0782302808800029016038ed908358758008cf06674c5f0391c42583e86000a58cc90f0094564002fd,
0x106c001252504443e0792454928197d92a0bc15c25159000420239920009287c0f24923c0240f62140040d8b71801eceb9d302e0a0ed81e01e1b8730410043380e00d0de0aceb00023633cbda2f182294340c10f675c9988c056438b320700046c6782b19c04c0a8ce2140026517e2f834c758203521acd18b526a0d00c9d91321d83a8743b800103b1645c8c17d0f713a27c5202d090110061d403e81c408170fe1f8041580406a44e8bd1d66802e80301276400029016038ed9bb3584209500023081dd206e5f4bd5181350021e8e9808068764390692b000103a0e0124649a009006098d61d93764e4e8000460bd57d3a4230124951341f8190951c50c404c0a92c1141500202b0de4b87d802296484031491921e4440700ce6480022f340bcc23918384948d18f844c8a4150f622c01c8b0d31e22105794119e610090be00a24ca00ea02666474931260000d01183843507b37d7088109a0040c84787e80044c3586a0d246009c908670e02207e91f0945645992a38c008a58f908404c0a8a919c428649211b2001798474a468c7c2264520a86987902e0a0ed8010f274c0022f3881a08d9330081583084117e0006b37b4443501591a00e12c2782f07a4c8101a90ee1d83a8743b8424c89900ca060c40b506c02c071db0004208c8982345485901404603ceb1ac00a1cc0011b1ee888358f85de4705f8610a8010030ce0260545c8e815820c9580722c504849913201948008502808c079042a6324140172382cceb1881322d41b00b01c76c891180200201c026006024ec9ac00a24ca00002361ac249a34084c8a180621e1045f8500047009901532e528004ca4508b903227444805bd12b02639ca38ba29c4aca60003008a1172224025e8139320144082d011034760d60002361ac249a35e48988e0773b8080d48852684cc99151094564bb8970440e0198000988897a04748a46411097094564198002104484c919,
0x1054048ff81302a660660ca2f80f8050110343d4589d802c0607903000e014760ab1584b44c05e006024d613e3900082e0460621cc020062922582803a0944dc068100107644b8002368b8150f20d62741d0bc29a3ac5480d0940842b0020a218c4b80107e10ced9d30a60688685c3b00008da2e0543c8698960742f0098151745342a0cd01a1284b80107e10ced9d303c03c10861004170288d73ac0008da2e0543c86885013e2900010804c2648e8203521dc828dd05a1202210c19e0602a9840242f80287301a2744b118006024670420a0040041d92b06b03b0750e87704b8002368b83582b14c4146e8cf0302acc201217c0143982d090110ac1ac14c3e0310a00c80100300d084140080083b23380011b0d63dc158f21a82744a02a024394720ef00e3b0578ee2640587111802000c049d213e0b4240442b0060c409d0107641401716a0d80580e3b6000840a10b4080d48770ec1d43a1dc0140440d1d8358014398002361ac7b8f21a88991804c14c0100300d1b63c01f8433b60008da2e1f0338690f312c0100300d1b6258780dc0b04881f8433b6338530002368b8358f612e0b45209f40c1202210c19e3b48d9480aa298c201217c0145410401a0680880a2140e4331d801e08c0a02212e0002f05723842089118020020018093b2758ac1ac00046d1706b1ec3c8910000bc15c8411204425c8e0ae07e10ced9180060240a02301e4dc06810010764eb1ac00046d1706b1ec0a85313e05202c071db23846008008006024ec9ac0cc0008d86b1e48897d04a244298251590003c87c0f41ec4701111c230040040030127640a02301e758d60002104d4101a90ee1d83a8743b80008d86b4441307b93e0043d8311040421840200629255cae05b0013291702a45088c9b91c230040040030127648008502808c079d63580008d86b1ee68c24a2226a4885304a2b2000358f81e42c87a0f62324640005e1304281c908,
0x13a605c140963b6078078973ac0008d8ce0ac000841cf13440c2b800496930260f5084010031490843e4320fc0043fc7f00099433815229460e14220a91d6110000ce05489a652302fc14c748fc0c80087f9210260542a0cd008018a4800994338152264605f86904400e5a0690ad0002c95583f00e0146a8d428a0e8510951e226081800210730900430e600125a514881307ba010344705a04c1222686106d20e7682e00a0e202c638283b61402501411c0b4b786814a068299d816000cb604d0be75c6403517c014219ac06e208370020380842b0eb1520100314901a2301f8440e45609989621c23c701d640e0008d8ce44625c8e0b40982444d0c20da41ced05c0141c4ec00b18e0a0ed8500940504704d0be75c168c82b000c4801008c1f0ec93312c438478e03ac81cd603710404c0a8b80dc0080e0210c21506680d00046d1182a1a22301b06623800084047324098002494a03d87904c0b8080d49622c2580af95e3b8000260f904c0001f0320141c4ec10804c0e08097809a17ceb9ac0001a5250f30a00a8091283124f456991030328848050012a10080808633c0c0553080485f0051503600200601a47c320a000046c672310560fc678ed2365202a9840242f8028a81b0280220722b00100300d1ac3e8260913b442c2e00f03c7580d0533b00041f8433b674c53051118338280002368b84b00304c0e00003e064028389d82100885901411c2400813701e078eb1d900274c5700d07e10ced8dc0b0264d60002368b81505000e014b59b933472cb984c1227681783d1063dc5881a0a67601804512e0dc5e14e10404c0a8b81cc1b80105c0421040781e3ac0041f8433b674c4e8cc008018a480d12c1400011b45c0a8790990540489498f378644798ca212014004a8418804040972124e04c85d2f44041a8be00a26c62800210234430203521dca91200ec1d43a1dc00091523a5345292a542011ee128da98b,
0x105c1383202601e00cd6000452f008c8b29941ad24a2745e0240f11c0643681f0570bc2ac0024a1641ad24a270121340783517c014348722b010c1d81e3ac0008cca80d2034850032280c81f03906c0e81480b01c76c2084e2a610c038ec0940582a80400c5945d10f25e2ec28002038074450841e66201a0083b203c0fa07358034009d300a0dc002297801b8bfa0c04c924340220441942e07d02808c1d9d60004206208705c07432026016038ed8013a66b0001c40dc4665420c4921a117a0015a1302080a08c2c41580b01c2ec418021160c40e01d1142100883c07a0bc0384b09e4d0180450b205ced9d83620d45f00506e104019f502007d039ac0008a5e006e2fe33c28000210234430a10b43dc1704e0c80982600335853c00229781329682d8418941c137a49209c2300a0a02085d8071d81280108b0620700e88a1080441e02802c060c40340107642c8173b6014ec0013a60781d84306e0408a9d635800114a4a0dc5fc678080825083285c2541f40a023068020ec88d10c0b8270460621b0320260982f0098151744bc660bf0dc1040e80b01c76c009d335853c1581e07675808115000928374a819e801bb3824922b4138502143701903e0720d81d029000929062504928b82684c2526e86a02a024250658009500210600315e1284a02a024394720ef00e014760af1dc002540080068141400c3a81906f8b603c758009d301e0340011c0dc4600800c3a8190408173b61f8041d90004708a1180d603c009d30101fcec81e1bc7580006e22a0348e0b40982444d0c20da41ced05c0141c4ec00b18e1402501411c1342f82d19056001890020118189d93580dc4101302a2e03704101e078eb0010362dc6007b3ae74c0b8283b60080e06f0563044b0cc19c0342b000236190038d528a2ec7d8d312a3c44208a004070a38e71120fc678183080485f00506e3a8220e303276429966306090ec00d24e100ac001,
0x104c124061d40c803c04822058064ec8270487601281b3ae0011486f9500201506f056110010ff1fc00114cca70a8bd1802a050470338dd0003e07a20f5f80040108b0620707f00102a1bc158281101c0358c3272000840520d4100ac02e0f081c130490187503200f012088160193b209c121d804a06ceb8004521be6517e5fa0a4020063fc18ca807c116110008150008a66517e45e8c0670280263a498930000600bf384002498678180f4610090be00a100ac0013a6034300000d4464079ab24a44c061d422a00cd6064058064ec9112764409d00f0008a5e00222841941d05c0fa0ec2188d10c0b82706404c0e41401d01603805011078078ec06d18c614db9173b413483123364628150123186d84a8ca3ae00c038ec094058208183100d0041d90b205ced8013a60340286002007d039ac0008a5e006e01e010031491ac7285a0621ec3680102201e070261142f65508e03207c2686103a05200114a4a2fd3290320c4a092526a4709a0e4098152582282a14300c3e4970fb0008a4bf4ca40c8bc150ce04a088010c00f61bc158000508bc1522419e03c561490a64500797e21400c339050720d81480b01c2ac1101d05a120349580140441e03d05e7601400709613c9a03517c014180450b205ced8013a60343001003e81cd6000452f00370090824281c05d1b211c4d8c50004204688605c138320260066b00022978132907253492130110170b2088ed8013a60340801f40e6b01b800452f003717f05001c2584f05e0f41804503c6201a0083b20141b83c022004e9871014118ec01003e81cd6000452f003717f4180880b0180500025400440a0200f10a0063681903e0720d81d029016038ed84109c10c038ec0940580f0f60c41446b94300c074281c910808879988068020ec8013a60340801f40e6b0028370008a5e006e2fe83124846232160330a310e02c071db136314168480d20d45f15800042046886,
0x10161981d00f00e0607604a02000c0b0350241a42402d3585600a81f012030000f74a40648c01c01a0007c80b310038018180000140480b02e6b0002510101640480c000834018030106b00024b01a0d00680c00081c0700e3b6054003c702e05ced815000c74048093b2054003c1010020ec815000c5c0680d0180400006901e03c060000d40540a8050004600601a272384479d623819c4482219e07c14012002108400923b4148350402b00008415613c0701701d0f081c1304922a030ea06401e020160193b209c121d804a06ceb8000de014c2005000d881403f0300015582217c060002b8024048080002ba014028100002cc0c0180200000381f00042029001084200491da1e824c350402b05584f01c05c0743c20704c1248a80c3a8190160193b209c121d804a06ceb8150c00025481003e81cd60100004603701502a0740018100c0180e8001ae0845380200132c0e85b0380001480202007d039ac00403c048223b20011481c3481c0001080a41a8201580406a46482906e0047a0932b4344681dc2380982106c0446b0400923b4124061d40c8180160193b209c121d804a06ceb8730420011486f004008458310383f48f0880e01bc158390d630c001080a419c8e042100248ed01a0d8088d61391c223ceb08907e014350402b00b80e87840e0982480c3a81903d02a058064ec8270487601281b3ae0011486f95008410861008214ce1160d630cb2002038484a487926c55419124050018730b81ce0a44407000042029067238108400923b4068360223584e47088f3ac2241f8050d4100ac02e03a1e103826092030ea0640f40a8160193b209c121d804a06ceb8004521be540ce0720102a96521e0006b0092f45f06702b0504d8e397003c620bb1550644704c171008018319500f80c4458281d40a4358c32722203810324800084052002108361ac100248ed0cf030610090be00a1a82015805c0743c207,
0x10406a40100100a010000000001d8ee00300067c028753b800c0019d0081d0ee00300066c0007700077001800342004020010b8020000050003d80184c01a00c0400500c00026800014000d6000490014088053b0054003be0000f00000c000c540280703012c2780e05e0f418045006078080090008140002d148694101a90042f4518581a2340ee0002101203483502410c0803b0fa0142600d0060200300c2b0054d60000903cd2480427805c0200045e0181701d004190058003880103e8051542704f01c23802c2b8140140441e01e0127600a9ac01e0ec2181002c030001a3004010868020a84681081300c2e4740ac1064ac8205a1422241115303a21c518580100005509c13c0708e00b0ae050050110780f41780c3b0054d610800203c0800703012c2780e060114018003460240b10a01a02c1c0330020007b2495e80502c0360104480a80b0003d82480100843401054234084098061723a0560832564100e05a2042cc050110780f41780c3b0054d608904454c0e887188020000ab2103144d8350240640800703012c2780e0601140180100068c7b80f20854c0e8871880200e05a2042cc05011078078ec0852000501183b3ac054d61420ca10c1d00f00e0607604a02000c0b01f012030001a31ee020009420ca10c29001]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_7 : ¬ FormulaSat F_7 :=
  checkW2_sound F_7 c_K_7 11 c_Sw_7 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 3 → Bool => f_5 (insertBit ⟨0, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_7_eq : (fun x : Fin 3 → Bool => f_5 (insertBit ⟨0, by omega⟩ true x)) = f_7 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 3 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 3 f_6 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_6 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_6
theorem lower_7 : ∀ t : ℕ, HasCircuitSize 3 f_7 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_7 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_7
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_5 ⟨0, by omega⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_6_eq]; intro t ht; have := lower_6 t ht; omega)
    (by rw [f_7_eq]; intro t ht; have := lower_7 t ht; omega)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_126486__k10.Helpers

theorem PEqualNP.Outside.V_meta_126486__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967889354812576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967889354812576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126486__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_126486__k10.Helpers.lower_0⟩
