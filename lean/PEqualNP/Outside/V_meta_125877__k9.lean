import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125877__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (12297641816946311187 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (2852628231 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (41361 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (145 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (161 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 13]⟩], 14⟩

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
0x16dc006d9336d5b46cc00001b2000ae00000001b1000006c000001326bc00001ae4c5ad385ac6ac00380006a8df6a5300012f00046000004b8004b400000006a0000012c114004ad2a0000069d2900031000000000000000000000002569800000000012800000001a537800690000000068da2000ad0000000000000000000000022375a100127001a0371260001a20d250012467cdb48cda0008207800204006799d00000000d92b000000ab2a88000000000000019c66d9a0012248520000d86651f00000000000000000000000006600000000000000019735cd6000004780000000474000019600195000652a4002a1940000064d92001916418f0018e000d50018d00053000a74711b000d4630004698b0018a0000029989000306207f61c640007e294a41f47c000001484410c63000d361985000a346584000d246000000a2000000000060c000007b60981000a145c00001166017f000620002428051454000000000000344610017e0000000000000001e8270017d0017c00000000d00017b180000000000000000005e8420017900000000000000017c2133d145e0005dc13000001e41c1e1133381114176000410002f04000335124451000000000775d4761784000000000cc5d17343c9f000000009e4389d2705d000000010d000755c800000000010c000005c570000000010b32cca1703f00000429091d02e0f83d0016f324c831c5b13c730009b00108318c5000000016e1c800000000003c5b4710009a0016c000000016b0000041cc4000005a8002642d001691687026097000005a0c33086f0016741905000005990400103408c100000001650000059101000004006e000c0258bf000ff58d623f83b03c2c00805010180040803816,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021157c000000000000000fd0000000000000008420f838000020d000000802b254002fa0c000000e89424c92138000020b82a09578000006d1342600000574fc8204c5700000000000000000006c3956e0781a050015a5655881000002038080080600001ff000000000000000001577f86c1ac6a3ecfa3e4f87f5fc7edfa7e4000000000000001562f4f7554bc2ed5454d523d80000000000913d5515414f7e1f73d1f60e0f3165f57d14e3c94d241f3530077c9f17c000001ef7b9ed7b000001eb0340305400001ea0500604800000377a4007a0000000052c00000000000079c000000000000001e60000000000001e50000079000001e30000000000789e178000001df7780000000775dc76dda030000014a000000006923c003c5d90005823949000000008d0000012c4a23000000ba0000052000000003c0b9001d80000051c575180000000028000003607d450000000009000000741975c0000017000000d400000001240b1580000000510683bcb87580050c00001d522dd474cee749d1000002dc34741422d94100000000002d400001cf0000000000000b4001ce001cd3b400000ec3ad404fcb37302a72c0072867000ea199c922800224884f9c83a423120000000071cb2718000000000000000004f4e80000039dc57100039887218000008500000000000000070c0070800000007053c39400001c011ce4000b14edbf6f93a6f4336f0004e5384dd364d4000a0002c000000000a432154001500038caf21000000006ec00000e2001ba001b94d1b8,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005840058000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x10e82d0678b93ba16c1f8670c202ca500703e3cc591020bc024ed81a4246840024423b2a0ad8ca02a3f40281115a284860b419e2e4ee8df0f43280214b29a2a45507f30a3242e8670c202ca500703e3cc328fb0f0020ed01a4246841f0004884765415b5e64080b89012a4bc368e00f43280a8fd00a044228a00e6010a594d03e069091a11522a83f98505a0f41f0004884765415b5e6bc47d80717a3cc9e8c725a3f85a90d2664080b95c22e3447d9831441e4461de034848d08004884745915b1ee0247e81700a4089990d2b83ec0a81108a280159803083285905e01276c711560263f43b0730ca010a594d330504ca8e90f0020ed1993a41d47709b16a1e4461de13c3b4680f03be01c0f8f32861840594a034848d080023ae9cc28ff35a05c028f41f66100a81108a458004a8406814021593006a45f01700a540a701502237cc000095080d028042ae610158d230a6100015c6c45581d19c2ac7f4d1000098670cf19a1f2534ab1a2074670a68042963c40004c1e43d0ce19e1e066a548fd00852cf98f100c1d47709b16a1e4461de13c3b4680f03be01c0f8f32863f43080b294069091a1000476659af074670fa14d00c2a85487f00132dd30fd1fa7601c15a40c8150221240e688001c63427b4d100034a670f61a20003eca59eb344000258f3020020ed0013943cc1b858122134001bb09449cef0483383f4ec1f63ea3c80314b3426bcec8009da688278083b4004e50f32ae8090021209a6bc001bb06a36ced8ef344774004ed37e6840481200272879a034027fcff2123b6000dd81c1b2768779a13ba002769bd35e79cd78004e8528a51af0009ccef9e635e001389de3ca6bc0026e3ba790d78004da770f11af0009aced9e135e001349da3ba6bc002663b27c509000392760f821200047ce51ef424000369bb3d08480040a35e78cd783600c764ef14a3b07b8f01ca3d477cdd9e92967c8ee1db3b400287a12,
0x10dc81423bbc44c88c7c0f52fe4fc4c9610ba5606d8dc10817ca38dd39c5c4ee8003761200e82209c764009ca034848d09042043b8018020d828c2607c0fa0943180d1c62c0178280a243008854152414028fe026570888062463549f85b00083c7b19a4072a03720508eef113248446678ce0f32ca010a58693f47e0d10001e03d8cd96213411c558b71fa0e8ce0030041b05184c0f80943182f01a0509c07d036060ed0280a2430d8854152414028fe026570030d527e16c108353b603c1a01d044138d09d9002728889042043b80020f238bf5de06e384700df4a8406815040f60d611ccf19c3343ccb080e0182f07b1542b60008c4ca3852a07b1a02fc5700719132063cc700041e601c215029a474758d716c650e4804296270198240947782d8ea0420d4ed9a10003c12304c1ec1ac2494e074670540a711035ccd1d406015cef91e16c090251de00e3cc1113305c0741a1d93420007804c2368007b06b62050c0214b190168270001e03d9112ef2660ac511181c2054881780ac770be0493bc5f4469df0006ec050cc218044828fe026764868541520142c00041e1b88c91102e01448165372288601b41a20ac0990f21a0025400840c82906003220400d718202e0147a14f0012a0042060065648781700a540a71f70012a00415721a054961a7000018042aa6a88048602b22a5fcbf0002b8d547f0171fc588b0800164aac82800376124bd9de014444ec8000dc45c82000376078bb1db014440ec8000dc45481000376060ba9da01443cec8000dc44c7700139427c6c0ee2925286611122043c1a0001f64a4221a1376120ec80041ebf50011c34611ddd3bc37c701290fd2481dc041da072004e5093124244268d9000471de1be380708378fb00e07c798670c202ca50650f0020ed01a424684002fd5e0474550172cc41482000164ae054817120414820831a41d80a8fd00a044568a1218010a594d1522a83f985,
0x117a414028fe0263c41c8013942a849926124368488db1b87308504d250000dd81c0320a4399da0d01102a8763425280020f404814268f71c605c028f429e000044a81585646402b1404580015c2acd5c418151c420c0000800cae5b1a0e0d605c5f8951bc4480c1da0da4c08981e3b6000dd88e2285280a81115c20cab0131520142c1110001b88c86a02e2fc4a8de224060ed06d26044c0f1db0006ec47114294004e501a424684641042043b87e81515c20cab0131520141b0532700007c8690524240d818032070ed0001fa6ec719a129a1a8358693440007c91b190204448c81000b80b1d9072004e501f29a1a8358693442500a8ae106558098a900a0d82993802013c041da024024ed9a10003e4378fd1022246408005c058ec8390027280f94d0d41ac349a20a002ca501009e020ed01201276c7e9a10003e5079380524240d818032070ed00037638c009ca034848889042043b8d094d0d41ac349a20003e50786e1fa720b700f014074241d93425343506b0d2688000f92361a47194d1c664c7416200852c2d04e044074241d90006ec7e829104194d083c00083d780f64072a03720508e48c871d33360c02b9df342010a586b3f86889c0e300083c780f64072a03720508e131de06b1fa010a586a3f67e4d10001e03d82619d1c61bc190030041301280d02839453028086038060e304c124ef0fd036060ed1600c829cae12327e0180214b29a594b102003c0841a9db01e50c860110a82a4828051fc04c009ca034848d09112084087700041e3c07b2039501b902847098ef03599e3384e0b61c40060085d02501a70c58186050108004ca44c8b1118d42f05ec7184605800c011532a2034719380f60a031000994891132231a85e47e8ab08e2685b8fd0ea0741105a2ae560009ca034848d0911208408771600060080306c0fc1303e07d04a18c068e31600bc140512180442a0a920a0147f01300083d01ca8,
0x14168a11602714e00caa8c21821b85780d1b20082f8b83ba1ec5207e05e46469814050144ae0372b28485388800e3cc1101d090764d080095080104a0b404814260f623046d11aee0d21b04c8840061b02602500035904a2b2f05f0bd02b1b2010a58690b4138000f61e0bbc651430027280d2123421a8821021dc000dd80a3b20010004c1ec3c037310072010a58690e82d0d21a32f42e4ee85d0ce4ac950230165281c8013942040b1d902013c090093b601c798651041fc668083b46841e00095056d04a020983d97806f1603282000095056d8811d102328200163b2004e508907c0fc0214b0d20b41e8cd02013c041da024024ed8810012a10015b41680902a070983d97889100e3cc3392b25408c0594a164370d00ce01276c1c9a1000131792fd0de46c449240ee0e4009ca0f0064d081009e020ed04d1b2000379187781fc2c832036060018020d81f82611b0a40943d8a401a0505802f040078ed8280a25700315923e73c2e0240947780783403a088390042961a41683d00e3cc33019038768ec8003761fc009ca034848d086a2084087700095080105a0240a81c260f65e21b84085906406ceb0190cc768018020d81f81784c2360943d8a401a0507285204c22c120330b8778140512b8018ce8a711001c798220e4010a586905a0f40e84801e028ec801394069091a10d4410810ee0012a10020b4048150384c1ecbc4370690fe3ecc287f2ba208e59a624e694e885c252000dd8570605084f1df0d01102a83f00852c3482d07a3c4719a129400107a00404814268801000b80b1d91022242d039002728550931243684892209a494108ec0006ec0e1da0d01102a87500852c3485b1b66780c829078684a50004041347b2f01e2200170163b22044484e072004e50aa1262486d091244134940003760700c8293b41a0220550ba010a58691920f8d094a0001347b2f0384bcc6d88005c058ec881112318861a8,
0x1050358c038559882d0220723635111379144038c48a314a6200018040ede5be07e01c61c3f07c0c6000c02046f2dec1400d15e0a000028598dd8152230a2144de84f0000a06b18070ab310591b1a8de9beb816f2888350013942040b1d92ee040041da122048049db1000025415b4084680d001394069091a10d4410488ee000468370800060ec42826092778830e4082158ee09626c06c0c1da000024671db376028079d90003586a37d702de51102544c46c288071e62205403a3383e87c8f81ee688110c603a0d0000080ee4d4520e504e768dd80a01e0c4288d9004334060061c2288580aa0ec1cc6d0ad1426d4689312c6200979aa1fe05c028be122764d080095083d0035600a56c582ac1b800c010ba2bc038060dc1c63f06d8060012a00295b15e0a8bf0e5006008a99510013286a0ce2f238c018021768407e0bc00c002540052b62bc1517e2fa3700700c2aa2f07b154001328150d51b6000dd8180360c82c9da17017c420991b81300b02e3b20345784f028540060373ba0025420f598dd8ada09416835010af236090288030040186d8510012a0ada0941a2bc158d21a8370001bb03006c1906f3b42e02f8842d67740011b0dc0ac6984c1a6464af04c0012a0ada0915e0ac6a0d11b6634c60251f80025420d15e0ac6a0cf0a20382884308418800180400ddc6685608229c361dc00002c119c601a09ca51bb01403cec800050601c2acc41646c1222209e020279da2040008a89100272866810010768090093b6244002022384688a0b0002728351041dc0008e11a2281b84880001608ca51bb092098ef00a01e7640023145a8888d86c0061643789706406c0c1da0581181001e3b60340a0a70181042b1dc04c124ef0003761b0650311b20080300f0720f0009ca034848d086a208408770b0122002542002b682505a0240a81c260f61b400cb38c21821b8000d6400b346c80e0a4298529c023439400180,
0x1016528080083b4244090093b62001280200c1e0004a841eb30ac8ad40a8346a02b108130150030f60006b0d40563388d8250980a8318e607600c01025001329078d40563382387c2405043c88c3bc12c1c2120027282800b294040041da122048049db1001a4004ca41e11d1611a0c6358df89827c17825838424004e5050016528080083b4244090093b62003d8690013290782b08e3441282f0c68301280095056456a051a80ac678780c60bcad8d51d6330860110a82a4828051fc04c1710a1d4094018020980a83d84d0426849307600c0025420f40a8346a02b44612436801394178498100107684881201276c400004907088d04d0c821c200163b212c1c2120027282800b294248cf89109a4944006d0041a4004ca41e35015a23092efc3b04605800c2607b0405100002a3760d4ed8001ac35015bbf2361b40381f1e621c32027080058ec8e92386f0b40db0960181c2120d21e0009ca0a002ca50100107684881201276c4007c0012a107acc40a80c6a86a1562dc038f30746707d0550ec3e47c0f7344010a586905a0f43682106a76c221490cc1a80c81c3b4000151bb11c27c2389a1b60dca51a10012a107a054063548d87c16e2acaf86900e1541f8f30013286aa3049094c240f10da5381e0070520640e1da3423cc919080012a107a054061b835af00d4000dd81e040118b49db17017c420990f82b45084c0541ec351501b20086680c00c4b80d0e00f41b40b8951b83886912c22a414028a012077400008950014ad87e1a6629068250060080300095056d048ad056348680d40f8000151bb03006c190973b42384f84718a5280011b0563443d8e71a81c4018bb41e0381407d0f6180469df0000203b935144008989001b6768dd80a01e764279922643000d0e00f41b42881400c00254385598dd80295b4062b41506a41c00c010f61745480300095056c5682a2fc5ec1400e0a428c3e11a0d40a03f000,
0x1022140000089501307806b0920e48810b1662b0a31dc10832c450300ae77c1c83c0cc0640e1da3420a00d045106434001bb0147640582329403c49078028540358a92ac030368db04e0c46c80200c430828051fc04c0a8110a0000044a804a1480e8220e416c038f3068000dd80a3b2684002006201b826048050010a58690e60b41e829032070ed03e1d80841a9db34200107a004041ac2681a00852cb99b8206508180570e85006e9470be708c59b02c87744d9d00b60a10887e032070ed02003c76c1204a3bc0741a1a10d200c1d8850a41f40b8902026c87186a0c0234ef84f0d81042b1dc00002c11878028540358a92ac030368db04e528dd80a01e0c46c80200c430828051fc7640d0df0f40ac099173664340a8110a0000044a804a82c4201d0443181c8071e60d0001bb014764d0800400c40370f00901302d8042961a44e89c066090251de0b63a8108353b6000dd80a3b2684002006201b9058f00920a09985c13a0cc440070504786b91f2404746b0f31d02a0002224589191324e48a82cd187e00852c34a0a412820ae800334678d019c09a0a00700c00c0a0004a805456c569782f85f83e8711ce350018021782ec004ca04a0a9170ce2fa1a80700c0a42984287014a390618f50013281282a4588a1058cf09e0383e93612c06c0c1da14c214380a51c830c208563b83d41784f2643003602003c76c3008d3be000058232946ec0500f0a2334ec8920f0050a800c1083848c06d0d42b8548d90040188601120a0147f1ab3024b85f0c805604c3f10d000022540050a01484283b01c0305d8ba006008280e300132902a0b1a80a812a2c44c8b86702f01c030179be130350738712a4002652050540951322e2f0344280d830a12c1c2120027282800b294040041da122048049db1001a4004ca41e8c48d09201a2c4e2800050e14152db4601e00190718a310000d61a8b683680139407c038f30da09c3e050,
0x10f0050a805306c0306214a3760547a8370500025482a2360a80714c0861082881a01e028ec80001608c3c0142a014c1b00c0da008a51bb02a38c1b88f0012a41511b19c0a0018c21820006a0d619cb340d04f05e6b04780d02829c0603736c0d8208563b8098249de040078ed86011a77c004a905446c3581500852c3482d07a0a40c81c3b40f87602106a76c001bb022684000f60dc134098042961a43a1401ba3bcee85d07e15422068294684000f609a1a40880001608c3c1502946ec0500f0a20506c8cd0180ac1c80200c068358a92ac430828051fc0a0228830264340a8110a00a8ec8000112a0190470be0016d86a2360ac1581f160244400004041348d02800e3cc438642be1a4350271b21000b1d91002c82695a4242c04882808a20c868150a011c1c8020a4018358a92ac4300890500a3f80983c07c0fc158000112a02602a0061641901b0307682602a0f60b02302003c76c2f8001ac80815a302360a00c866050070ed0001126ec0500f0a2364668920f0050a800c072008ec9a100132907a00098bc5792fd0541482d80001608ca51bb01403c578cd018364861051fc24835811152014ab0131621b4010db01a1cc0a0060a4764000089501307802b32e704b510f0562043506b152558e69793ae770038f310e190138d9004430828051fc1000b1d910012c030384242c0228830264340a8110a0244360690000225404c1e00ac398390040dc35811152014ab01308e17c2d82a0000225404c1e00ac8d86c0e03983187c00e3cc3b0210bc024ed880160244d080099483d0104c05688c6a11a0d4000151bb11c27ca50000568c03511b0be00c4d10718a310000d641eb681c8030b21144190d02a1401901b0307682607b0581181001e3b61440a0d90043340600601e0a08601120a0147f013072200000089501307806e0d616c8810b1662b0a31dc13a0cc1204a3bc32c450300ae77ca7019038768d0815,
0x101a0a81583105a068ed9a10003511184c0d20dc120b624222c131de3420008d86909268d168360060501d88604c22c120330b87788313b082514560b32de684ee00c01a0c407002086108310510560b41508904a0f81f81a000351118690923c41a8030280ec430261160901989c3bc1c49e0602900c04517234277c0600d062038010430841882882b05a0a8448251921d40d0001a888c348491ea0c8018142da1c49e0602900c04510e34277c0601a01a0c407002086108310510560b415016014764000d44461a4248f305e010a58690224845b09c2e02cc561450824ec619dc0b80cc1208b04c218381de34201c128f304e000dd8180364dc4b1da00046c1397f0dc33c060042961a4ba00c3aa1103414a0b41383902203a120ec9a10001a4238270746707d0f91f03dcd10000986887b81117a044030000d21341282008c0b01281e3b617c2386d0280681382d0003501582a0027281c2120960143202a0d2250030100107684881201276c400004464680d01a0281b8000d459a0b40214b0d231c0a9c705a1944107f34226c5a8791187784f0ed1a03c0ef80703e3cc4384002c764009ca128018080083b4244090093b62000011a7320a89682a00c001000150a80540300041e030060050006040100200a0006b81402801400029056414140005560a854828000ae00a83202a0000400600c054004cb00a0140a8001660a0009ca35e160080083b4244090093b62001b8280012a40a82008c0b01281e3b60ac3680211e054150009533281400703e004e5058020020ed091024024ed8801e61d81381a004084268f23421f02983611e054140009533288d02a00e07c009ca0b0040041da122048049db1003cc3b08f04e1b81084d1e46843185306c398380150012a66511a19e0a03c0142a00301c8021246bc009ca0b0040041da122048049db10014c1b02a0012a41501501c530218420a21b80780a3b200005823,
0x236c028000040000020b0040180002b00000000808000350010bd0260180006e09a000020000026ec0100c00e3cc018001a8130040170502fc6f1082026dc4e833048128ef10337432c450300ae77ca703c0521980c81c3b4684030000d6124020111503a0650720440741a00f018010ec8000026ec139a10003502604700600c378972681dc041da0584e4670093b60341502b1621b40a023016528020001a81bc008030de25c9a11c1d22083f9a10584e46b13e0bc01c0f8f30140341502b1621b40a0d830a12c02838424004e509400c040041da122048049db1001a4000d42340100214b0d231c0a93d080058ec87416833c5c9dd0ba0fc33861016528009ca128018080083b4244090093b62000011a0920284000f02c028ec8004441a40103704a0000b02e034764dd8020003511180c0060501d88604c124ef0982740800f1db12c4dc0d8183b40680682a0560c4168001a888c358020423accb1440404e84c0030280ec43036022010a58690640bc1a8071e609c0600e00410c210620a2058051d9]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_4 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def c_Kw_4 : List Nat := [
0x1000000000000000000005b6d80000000000000002d60000002d400005a4d80000002d000b3b7ecc520000000de0037400006e596c80000002c60000588560000002c2000000000db00000000000000000000002c000000000000af800001e0000000000057aba0000570000000000000000000003500000000000002b60000055b55a0000000000024800d909002b200ac246af5600361ae006b556a95300000000000000000000000000000000000000549aa0000002a350000000000000000000003529f4e00000000000144d6d3a6d3000000052c7c00a5349a2d00052520cf3533800000052000000000001470051800cda2a3d98cb000000000a200000ca64b218ec6002391a8c62d0c00000eb11874200506813f004f80000000000000000027a0000002780000000013b004ea7200004e26f36001400135154d2660000000000099308013100000000000304013097800000000000000034864012e0022c00000000000c0004b400000000000005f9a2588a00001123400000ce144413c00291421c00be004ac272a434a651270000000854220d040000000012692c900000000000000002040080000017a005e2ec9c4d0000000000000246000000244005d0024320000023eb92612d704a0047a3a66329fd6eb65a9f8007d249f000000047236000000000b40046966008c8ce30b2000000000002c40000000f4c8630045d607b2411c0000000c95eae0045a2b140044e251100000000000000011000000010f004395a3c001888c7a0043618ac558300a310482c06100101c081c,
0x10074c000000000000000748000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a2000000000000000000000000000000074000000000001cf0073b9a00000000000229e7990a84f2c00005572b93083c00001c80000000000041cee76000038f06e32a78a00000000000000007675e270f85c1547037f05df00001bdde00377ba006e400000000000000041370613017c7430178bb6fb6da8000000000000000000444e2612978ba5c81a9e04000000001b45329602a4d9ec947b107c005a5b7f968724421ec1fc0ad7ebb5a00006b357aad480001a80081836007ee9c48081180000a2d30034a0000001f8000000000000069000000000347a20000001a10000340000067c0000000033c00ce800019ccd8000000cd66731971c00000740000000732c8032d9500651f793000014200000000000003eb24003900000220c3e40000000000000003e32200000004200001086ef700000000e00000340d7b00000580000082000000040175000000f57a1c5e6f278800000000001e000006431e000000000ef00000000020638018d770013e9e000000000006300000000013a00002731600c5624005700621365600269329876800ab87760012e362a3ac00007525b0c95000000000000030b840000306000000305810000000e97400300e7385fefd7d000000000005f2f600005e87e53bcb99cb78bbdd9c86f4a38dc4e1bab80dc00498002c0000000586d0f802e800b9dcae200005c2de0000000016e000000000,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001da00000000000003b20000000000000000000000000000085f63ae000000000000000000000000000000000000000000001d6ea8000000000000000ea0000000000000000000000000]

noncomputable def c_K_4 : List Nat := unpack 9 c_Kw_4

def c_Sw_4 : List Nat := [
0x12b62b4bf17922a010a40ce0d23340020f300e108710e2d24ec0780714a400004a80108180195922803c038a41466c8004a801055c8981b2c658800006010aa9aa2012180c09b93626a000ae35521603c8610b156000592ab224004c681711466c0b12832e0003711720e004c68361106640b12732e0003711520a004c680c10c6600b12632e000371131e65644380d3302a404194392720838771220008e3bc37c700e106f1e4018220a20e013c1b8fb13019806998074768ae8005fabc08e8dc01e4548a1130002c95c0aa01e01c8916f24863c9899533a7188281b0443709c8302744f85c98817c080cc97220608c55084096260050fd2a6540a58990cc034cc14f13c2087904d09827434071336018220a21e613c1b8fb074768ae80023ae9c9c0ac2d003c038a520a4f80d8221b84e0004a8406814021592745943c80f00e2905181b0445989d00095080d028042ae4f81814027e4f80015c6c440c059552066dcad000098670cf19a1f254c8195a0165542c80a1fa0e00004c1e43d0ce19e1e066a548aa0143f47f0380122087904d09827434071336018220a21e62a8278371f60e8ed15d000476659520165542d059012550a995200132dd30aa1546583a1c3384704e01da38a568001c62ba6a8ad00034a554d495a0003ec7e9a82b4000258a2050034cc0083282880702c20e1dc0098d042574cd81f1202a8cb1b13603fc048fd2aa5a8cb8009da5681380d330020ca0a22086f0dd1da0ee5a80098d082568cc8f92bc670004ed37e55410033010650511bd3766e4dc1da332004c68191226600f95532e002769bd2d4690b50004e83ec7d96a0009ccce9a32d40013819c3445a80026f336680b50004da668cf16a0009accc99d2d4001349983345a80026632e6b8ed000392658d69da00047cca1ac3b40003698d34a7680040a2d467cb50a1012658cd8fb3286acd098d34e670499a61fa6bccc99832e002879da,
0x133a0047f18d1c40b00011915e230078070c21142884e0186601d86b1120d8cc8013966347102c000464048600143f42f04b09c030250b70ac0500c99823e2701a0413320047f18d1c40b0ae8002321342f917058230000f90bc3607611c2b04a82b997152020ca0442a617c3005e2b40a01380d3300cc10199178574000f92302304b91d02405804194074768839051e60440f9970026344615d2a617c3005e2b40007c9180dc2f00c0bc07e074109530be1802f15a0106501d00d3b4574450173362201b19910c030cc0001f24603588c1900242700c1120d88f056028064cc1211380d0209991780fc0e8213360047f18d1c4574849530be1802f15a1180007cca823245c631290ae65c998371f60008c86f1fc078551320b03ec8602222401c8582310a058cb800950464348e2020424a985f0c0178ad004000098128241fc0007c8d51182307107a0080002e85c0b60088b920006068818050013290120444a89d1582a1a83200200019031cbc0621965fc58901001329022274560a8138cf2400100008c1163882390214c0026520244a0a8138d122e0081e0470da188ba8001ac895138d404a40c050fd1743b40e821336480c5034082664ae8000d63c07c0f609236c0d8db2245c4b81030462a8038a12e60010020e18c0287e8640fc001000f01f03c9778ab0dc2bc2809a020498a108c18c3206f03b03636c5596c1ba1e48a81a0120704714422e0f42a15131834c4d8061440d43200b2aa0e41782e05a568002460992a1002454049210320849856c568f724e0083b0750060680a92400a0ac004ca446dd8bc17a1a43509300215c2b4000d61a4351669240064180a831056000142236ec5f0699150780f80100504c1d83a8030a43984702b18601000009248454004a82b62b511a2a44c5f88b9171ce00c290e518c0ac6100200a170e68250120025415b15a88d152262fc5ec921cc0040141205b14c024004a8,
0x10b03ec0c0f83360480b1970026340419409c41c828f31e45800f0aa00e5843802b01217c4281d1da2306c956120360ae89a1b61782a0061440d40004c1e09187b2ee5eebf4cd19c33c47122875008000081ca04c094120009940246a82b0060f81e0150621d4158621421480286b07603c308450a2348059550a02380f0aa000000cd19c33ce69008b299402518a2a4468986a076004120298461c61e4018152480ac000281ac8c511a261a8dd869075004418638760d21d4628031ca3244a08f000804140d641c8c5130d440a5fc508020641bc318e408c3800186000a24c4a08f0c40004480099483918a2a4468986a22411c22421050058004c6808328138839051e63c87f8620860002d03d0165542c800778668ce19e2386f8e00497341a9ccca9118174301150f2014290001a9329122266ec88c44804186308a08002fc601bb8620040f02386e0c40f8000d44483591302b0c04301111200e42c118004020225405f1ce460660100f21408a88e0c03180281a0120ac0e05f1425901e8290b03ec0c0f83360b005955292004c6808328138839051e63c8ae0902ae001de0f6334670cf11c776125cd06a732f0d0008500411c3706207c00c0a924056001122231acdd8142261a43503c8020fa14c1e03e0ec32c3a8ca0063980020f1ac0a012231454899bf86000800013025048024e204e0003da541c23405f82f83413634c7b067332574000493461a48da27058290160002321385b0ab06a018510db09228c2f1270280642f8110802148611221665c1a0413324b40b81d04266cae830046450960f733406c110dd0f2138061980023f8c68e222618007807112230004a82322901a8b50143f42f04b09c030250b70221004290c0441808900721608ccb8060be2882a814032660008fe31a3881615d000465788a306008cd986014a290160002322c44481b04459c5608906c664b693d06008c80060146444980fa,
0x11ec1b83e8c60be0ac210530200100002604a090004ca462354348100f0010001460d23a4a2981004014070b30902549a0371f6464c012f1406701d00004e1bc338101d4010000ce0d23347480200a1f02407b12a35c9c0a82a41d0ed0083281381402701a660198203320d82f00004e4681d03a3b4574428002341b81b0083280e8069da2ba19c2708a02e66c440363322180619800089c3586b0143f42f04a0ac1342603f00c2881a8510009152324c0903d83200a1fa1783f0b616a0007b2ef0a2018e38a206a19000245090681000f708a1442280f21a0ec358a111a3840186000a24c4a08f03c2a80385f03810c31000112002652264468c46a2240c203c0386108a1448816e24a3bc6d19333a17c3205400c2884b03d0165541c82f05c0b4ad0110800483708201c04c0619832e5741c0000983dd0111b44c1ac3b0061441d43b00b2aa0e41782e05a5680004c1ee46d1306b1a888c370100dc2bc0200004c09412000405329120d510420c0f0aa00e17c0e0620002241c0f41ac0a8398291200b41702f2b40380c0173361a80980c3303ecae8001ee68c8da260d688c248d40ea17c0e0620002240980c33007855007136428070590165543b07914e018510db024100008f22086f8df9da31a07c088750fc2e8cb88c122364ae8dc1046d8da9b42b40287e85e092000262f048c3c87b08e0522380701802e66c0980c3301cc150f11aa5747d8002361ad13047446350d0a0e1361f46305f05610829810008000130250482402d01802e66c350130186603b800334670cf11b0d689823a233461d83b0070be070218620002240019a33867a652264488a911b9a4623504802a1e2358398291f65740011b0d611cd1a300ee020ca04e05009c069980ee214001bc23846846008328138839051e60008e11a0dc2141b0673320045498d0001a1139c42361e41d86b29a26c1a0f60ce6640786108a1446900b2aa0b03b029,
0x1028064cc15d00034c8d86b03c1242a8db0bc1900a0193300741099b2ba00035a451ec054019821664b8c899c0343f0590320381b01881206c15c0b19700034c348090c40b00000e02a1f45a01f03c0480b1970120e8000270381bc1905003c0600b99b00219cc683a00009c340092463bc6d1921826108d99d2ba0287e9d53a81643705400219cc68170301bc1903a336178048350be0700a87d16807c0f04300009cbfa230581b82802c0a8078000274460246903500a0080f07c0901ec0703a00009d6d01f1d425434810008000130250480242100004e3540f00612e1940881f1441641a8f0106078550070be0700a831024058cb8040001747405c0b60241c02a0e43ec0086731a05c0c06f0641441d19b2ba000138f71a81507808303c2a80382a0e43ec030970ca0440f95d1440b02f81c0c40000a87d00a0241c01202c65c2803a00009c7b8d41a4144230e0026030cc00131a0080280e0c63903c8a70ce7681d00004e350690680a01d43c8a73b40043398d0b20d42801e15401c218620000543e8050560381d00004e024692230920b02a8491b61780a0193300043398d058574000271a834911a0e0923d82809f1e8354059551a2340678540a20440f9970541c87d95d0fc188000150fa01407059074000138d41a488d070491ec1a4160141341407a8130c2168160290b03eccc15d00046c6a2230921a4d185917e5ec5800200a74c2f009086640ad98b2441644100b2aa344680cf0a81440881f32e574cd03a00009c6a0d22fe1247b0690986883f04a0fc0287e85e00009cbf8491ec1a4261a11e03c82c8023b2748e885e012164000271a8348bf9a23423c4410e111a530c38131ea0504715d3300e8000272fe1247b069098684792f00fc008188ae15a0006b0d459a1f4059550724201782e05a568000093443dc1a80a1fa1784008113e0a8390fb0fe638af8f9338018510350a20440f9972ba00034848,
0x10443781d830046738020052865e85800301c0708080d01e01ce81cf226001144a81a80a8042054125f86780c004078319771921ac2317411a04c0619801000c4907d02005c0701c0001ac6a20340a5fc0889f108318150730521a4040fb2ba0e4ad0450be0ac0684202a0000006b090354050ab0be0ac0684202e1302f04d07e0741099b1d80185101a0241000895d32e0200006b090910000180143f4851d73ac1783b8080000100282604a090068170001ad1184703402caa9d80bc0341782e05a568000471ee354d117f03000c300130186600406b01c0703607d02000035a231a805c3086b0d20340980c3300200006b4468c40000001a000c080500a034000d7020068068000520380700800132c068360580008d0080040148b04b0143f42509809a1304e8180c65e4a718917c1187181f0d4264330d413c1a03899b00c110510101505483a1da0106502702804e034cc0330406640b85e0001bc160c60ca3ac5e85732e210050fd0bc2004087009e0dc7d87f1dc3005019c0106500b84e05009c06998066080cc8000de12408010008000458c41be328be80200a0602386d1625f00181a2a4020ca01709c0a01380d3300cc101990380003782a44a8ac0f804000040818051163106f88701a66062976256080cc8030f00680701c0001bc8d817008000080170ba1e02e05b01c07c0006f1a6060030a230c5284903113c350740030340700c0bd0ae65c33044180280ce04f06e3ec6b9381503f0590320e87682f0680e266c0419409c0a01380d3300cc101990001bc6991a03e0287e85e0ca318870000b46143e0eb1002043807f1dc018510990d41b43d0001a69112384c49c948d1a3004a0603687a10e034cc0030f0004c681e0120680701c0003506991b02e2581e80b2aa0e41782e05a568030a20aa2e03b03f176330bf03203005c020000ba1702d80e03a084cd8150221000906c06200c1f03c0a41ac0e197,
0x40101000201402000000000240030003440207b006000678000a6000020005b600c0180e03801c0002a0081b0030040000940387d020004002cd00c1a40680000035400829002020002300000480000800088802009008000698050b03ec0200063c0040b197008001880000020b0c68000001a0020760ac2e06d8490aa0500c9982ba178020080d60003580007a05c0509600c2880595507201c1782e05a5680a8000001ac2400428e60c8d0c11f46740180e0380100290214c0340101e0182fc7b99a0100e04907d02005c840bb07e0741099b02202825856028064cc0b91380d0209992ba054000000d6120268072785ac8781b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW2_sound F_4 c_K_4 11 c_Sw_4 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨1, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨1, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_4 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_4
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨3, by omega⟩
    ⟨(fun k : Fin 3 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_125877__k9.Helpers

theorem PEqualNP.Outside.V_meta_125877__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641816946311187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641816946311187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125877__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_125877__k9.Helpers.lower_0⟩
