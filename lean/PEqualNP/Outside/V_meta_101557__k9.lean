import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101557__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282304885142143696044516185890357248 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18441389452082282496 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4175429632 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (63712 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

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

def F_3 : List (List Nat) := LinkN.enc2 4 5 (LinkN.rowFun 4 f_3) (List.range (2 ^ 4))

def c_Kw_3 : List Nat := [
0x10000000000000000284800000000000000000000000000000000374000c6c99d0829341e309cd4b60014880035e3958d04835c14283460000002829486322862f8ab8bc45a8200000140cb50001700008ad0200057c000006306b58bb73a023922ebd16e4000000000000000000000000000000000b228025a130f403386630c7302100028f3fc8204f4541381e8d30ca40c000003961ccaf0328b8b1c32201520000003cf228f3823800394964690eb0000012c1c96e2f367f4fd51e615e6000000a38c22297973f1e531662a5180045b1f044c5f0534502dc550dd152001b80006de38de4b6e791168000000013ec00000000000000000000000000000000000000000f1c0036d44e001b62262640018a00058c5a4e4017400894000009f4c4c0036b9f2a362c8000013e1e300038f3de2c0910000022bb126d479962bc58ac000000000000000000000000000455000da47b886448b10428006d1150ff91218aa3088a579ed3d5458e23fcc44062c3514000004f438d14db3b66358280000008a5145884506ca5a279800000c3d8728989ea22270f69e4714988972201a83c8780ee001e24f189af0e2644b0000000000000000000000000000000000000000044a7853c1e09831a2001614496c80ddb1b0d000002779ab78043d8600000000143cee0003d4004ed0005758580000000000000000000004ec0013ad851c43cad88484ea582a185b2231a07f4002566129541a2223c8001b0ce99d139d601fc0000000000089065c000009cd39623abf88c570001459c8af942a8444338e22ce29c3380000000000000000000000000000000efd5e98219ec20cb06928848c00360578655af800888c1e218e1000d79df442882000000000000026fb5d2b68806e4de24470c9821f8803a8478f41b6d71833053c659c0043f608709ad8006b4d65de92f0010f941c3d7790f0748763541f04b0f306c1c80382d11c17462003,
0x1a6275400118001208000003640014f53025400000481000c9d933df00045c000000000000000000000000000000000003de136a74768ca9011fdc28003d812dc212914b1f8ea47d000104a78b95391f04d47b5a8000523831931ea97800412820002d35a40023c800000b440000040e8c9eed2e8f11de3b29b00028cc69704627acf523045e0023ab82a5b4b295d2a000000000000000000000000000000000000000000004c40000029a000001171284c263103000000538001d30008b400000458000d880000000000529000b400000000000000000000000000000014a0a696f00000000000532320761e93a4f700014c3a281592b240000009a000000000b7527000e0400526a4a000000008e8f6c00000000000001b0a48c8d912988e600291d22a4348000000a3f4780000000000000000000e02393daa3a0023887d8e00000016d6fef64000003160000051c000a5c00000000000000000000028db7e0011be3751a59f1b5bed19000f60c546ca3000235bd78d4000000000011a400000a2e000005160011a233c668ca000a58004c017e32095a2a8100000000000000000000000000000000000000000000000000000000000000000000000000000000000000a580051406b44c510001bc0000037c6f6000a55123a0029bd033a2273c000940000000000052a07400093a202b80000000143c00000000f582f00015a000560008c60000050e000000cc8746f249c0025f0000e000000000000000000000000050d000000000000000000016ca18b38043d50300002c3d4a174284900024c000e700564202c000511320004f000000000cc0124bc0356686d6f09741c8bf18e000002cc0400003600010e000831253126200000052831990105000b2c0000000015de98000005ac1d31f1f31892e0006eedd9ba8560000007300e1a81ad650547a47a1159e74060014980030e8096492463ca498eb1c00000000000,
0x18029040000055556c000000000000000000000000000000000852a994127e4f400000e5ca886e372b8aad3ff6720019c2e12ec1a066bfe31e3f0005597fae58ba9d90000006649d72b271542400000024dae00000000026a5bf26800558418002ab80054e06c031093b0304003943e4001fe2690006e0003930000011fb3747d26400000aac0000000000000000000000000000000000000000000000000000000000000000012616f00054c002aa800000000000000000024ba0b00067c003fb00000000554000000003fa000e48005530000000023daa48f2a88007f20024b000aa000000000a9e00000495000b76a72dc00153400000000b6c00000a98000000000000000000000000000000000000003f836f250db000a9600000000a94002a480054a4e2499f1000fdc00000476fd91d3910004ddfaa397e8e4000000000001f9800924001f9548548002a38000000000000071f51800238922cd80054500000000000000cd6a200046f24134000a8600000000668fc599b8e0004b1991f0662fc00048fa84b69f7ad9660000f78d754675df72d865ecb996c8e000002a0800000000000000000000000000000000000000000000000000000032c0eb500ba53f46c0029f48da7a000da82465616e4615000099c000000000f96b8df7da67a45b8d00000000000112e30c753c3ad4edf60000014e80012b5446d29cbeb000e2e450000000000000000000000000000000000000005cc11b8a0f4fa865a357d2fa1f38001ac0696b05a0002e8f7538655224000191aa1124413690f218d980000000021b2915e0009a800a6e001f30000006756aa66000e269b485a6af969a00018082932d33542002423e400120c0009d1103b87399c210580b919b334001940fb710e1dc32644688cc0000000000000000000000000000000000000000000000000000f8c7d0005414c8001ed000001318597c45c54f89c7c2f8000107,
0x12fe0000024b5f3058000000004f00000034c55d3b0000000bc000004949d4ab2181b44b4000000016080000000000000000000000000000000000000075560400083694be0000d90b85f80000011abdcaacbe04c0a0003a9b012f42484a0a50557b000978000000d80c620a0a000000d24004bb34a4788ec132fa0000000000000000000000000b2ba80000865d2746900b00a88174e0000b2f52a885c1382b9723a00041202007c54347380000f0000afe1302003c970d1abf2730012dcef95342d2d90a8003ea0017a0b52186fe089a496a050001a305420179a140aa1c400000afb5f109af22175eebd000000000000000000000000000000000000000000000005e32d0000f20000020817c16877a59b45202925784b205c09658ba6000000538622015e6bc4b095f5debb0f117a59000000aead100040f1e06fa570006860000000000000000000000001094adae82cd392b574a1181f9bd5695cc5e2713babbc2283181c5ee5616303c03dd22b3344001770009562301d8b2ae400000342000bb55919081a002065714e0001762112f4ac5d1aeb5d418574a481164eeb82471c01fe553a2000000a92b07420000000000000000000000000000000000000000000000000000420d040020f0000000034023846cee00067e001741db1fe1c1d02e7ade0007f13a55e00205d6eadb5b0002462c47d00000041d0280000055c9bc000009535ac000000000000000000000122a6e0009b40056aad2468589192732a0de2e6488e7c3008a3423beb41a02c21bd56b9e377026040000005e4619780000019f567acc00253aacaca000002ab73a00253000487296b2407ac60a4001774840000033d18400a5239c000e6d06c060009b000000000002b1000000000000000000000000000000000000678e68004a3677014004a216029935ae5001011ccd610fc2eeb02e480757cdd1daabd009cc55d5c6ce8001f31fb2840055c,
0x100000000000000000c080000000000000000000005dc000000004db000000005db000000002823f70deed1943c4c0a1b0843260000019286b7655da544a66a0003010610d1801e1502878003b96acae95cab85000026d4d95ff0cdaa8000013626bc32bb10c6eb9fa000000000000000000000000050e184d69ab75aeadd4ba60026a4d3ba534a68cd0001744005d0b9f73800000b9b732e5800b95726e4000b8f718005c500000000000000000000000010bddc4cf99d336664cb2b4484a11412804fee25c3b85706e04cab7f326645beb7b6f2dddbab7200000000000000000004a4add0ea514387e48712027c47c9742e76eed9aa4c785b0b215bb598c000000000000000042a8530a213cc584ced212c24766ec9a9c238453100000000000000421840d4a6193d6a307cfc3b19856e1d85b74ff6d97f5b509b6d2d9c1e34e08808b504fc1ec0989f3236ca60a1b19d6c6d85af000002d75adb596ac00000b54600813af0016a53eb4f2b2bf6d45a7b4c0240081cb4aeb8025a400168c00000000000005a20000000000000000000000000000000000016840000000000000000001680000000000000059fb3c002ce80000000260000b38002cd8000016680000000000000000b32000000000000000059800000000000000002cbd9600000000000b2a002ca00000000000593b24000000000000000059100000000000b2163c00000000002c758d00000000000b189f00000075a0000000069c940000000000000000000162c00000000000000000000000000083a0000041c000000003ac4349ec00000756000000004f49e40058a000002c4b4d83600000000b1161c0058669906800000000ad8000005f8bee5f80000000000000000000000000016157d000000d2c00000000864fb9580000013c000000000b310d0007d80000038293d27000000002c200000160e0cc180000000024d0000013ba4c82e00000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000307e0ec1b83305800000000000000000000060ac1382000000000000000000000000000000000000000000000000000000000000000000303e06c0b81000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180f014dd0000000000000000000000c03802ffdfe00000000000bfb7f000000000002fd8000000000000000000000000000000005fa9b80000000000000000000000000000000017e400000000000000000000000000000000000000bf0000000000000000000087600000000000000000000017dc005f6beb7d2f9800be40000000000000000000be200000000be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043a776d618180000000000000000002f780000000000000000000000000000000000000000000000000002f75edbd800000000000000000000017aef5000000000000000000000000000000000000000000000008730e0000000000000000000000000000000000000000000000000000000000000000000000000017a400000000000000000017a2f3de6bcb7900000000000000000000002f180000000000000000000000000000000000000000000000000000000000000000000000000000000bc40000000000000000000000000000000000000000000000000000001786f03ba00000000000000000005df000000005de00000000000000000000006ae6a40000000000000000000002ee80000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_Sw_3 : List Nat := [
0x10aa6f91f539300600035d4005004d74d643100201b39346707b52145b5204fd51f4fb39a52c0082c82270005b55b75b95bd5c55d28de1f152208e17500600041f4d643100201b3934660008de3cf3d700428a28c28f5211c12a700600035135043100201b3934650008de3cf3d300428a28d52026912e0060004c241e3b000201b3934640008de3cf3d100428b51f07b52252152051f00029267452c0354353552b92b82b727f0001be03f2f62f82fa2fc2fe07552b0331a00711583b34323540c32fc33c32100091418440540d03a2c02c22c552a2aa15b0711584233524210c32fc33c47200091418440540703a2c15291a952c52b52a5290002ca2c86aa59a0e854842e3b755315f17119a1990000aa6f93341f559942e5530e854841d0210f24c01a60100cd0000aa1e81ea1ec1ee32c32e33033291543b0f24c05b21a60100cd21a0b60a90dc0a805408d3af27443b0004710aa48e94b5860e85485b341d0210cd21a32e32d32c48d00094b71643b43b58642f4d54d45d55d45d35d260f5d755300037056e5ac55300033b5485ab5530001f74c05aa5530000a93af09557f3af27e2fd04c37617e58c2532521a702c5762fb2da59316523a43b5865b75b65b55b40cd21a4c059954856e59000098155309557f3af4d15cf5cc5c960f37517e58c2525481a756e02c5761c03f258f27955359500098136759909557f3af4d05ce5cb5c85c660f37417e58c1a756e02c57627633458d16523959000098136554813b20209557f3af4cf5cd5ca5c75c55c460f58b02c57624a38d58c21854859100098136356e5a256e0004c45985a156e0004c25975a056e0004be59659f56e0004bc59559e56e0004bb4bf4bf56e0004b959459956e0004b759359856e0004b459259756e0004b259159556e0004b059059356e0004af58f59156e0004ad58e59056e0004ab58d58e56e0004a958c58c56e0004a758b5b060f0003735865af60f00022f57f5ae60f0000df5765a360f0007aa56e58b5964bf5865ad59d57f5a959b57627c59c56e5a559a3390030cd21a4c05b159459258f58d0009b760f,
0x134b46259410c0985900000e022551702c57624e03858f2780935950000e022350e02c57634c50e4bf21937b5960000e022150d02c57634b50d59421937a5960000e021f5150f24c02270b60a90dc0a80001f21f43ce5b54fd13c07b0083d746b5175580060000e90f30da3fc0008de0080033d74ec4110d440d0e115d1a02554ac0834ec16a17e58c4fd1982b55930711581a60b51381031531251575900361db1ae15414927a5951820d034031a2f729541c5961971f558f09557f1fa4365d82ba2532521a702c57634d2682490d607036e39a52c0080120e85481591e112014114013f13e55356e5980001f31bb03f5d20750a73623643663680dc36a0054e520957030d2f32282aa4e50e85481591e112014114013f13e5530001f31bb03f0750a74731853d14ec2a15743114ba31620d4ec0e85481591e112014114013f13e5530001f31bb03f0750a74811853df4fd1f707b0082962a918918e51555700600035d55a08e0fb12e20b0008de0080053d63d03de4ac3471724ac0f625926d30951f0834fd0711581a615c20d0331a019633d15b2aa0008de0753391f31bb0a547a47c40740940d41500303f52013c07b0082ce37c33746d39600600012112f2e00db1500008de0080033d93db51f2160d52b31111031382850000753391f31bb0a547a03f1853d84fd3b75530e854843000094a22a36e33233032e32c3343384fb4ac0f610d0351014393ba3573022b607517f52051f5004fd0fa4fb17234725926d30900047c94a0a59143391f34594223ed03f1853da52103510111f4393ba35730221c00094a9141853002fd52003510113d3b63ba35730225000094a9141853002fb51f03510111e3b542c35730221b00094a9141853002f95003020351011f812d35342b3b400094a9141853002f74fd2713dd07517f05c52b10123223326338538757310a00094a4593ed03f4114466e04fb00635f08e0fb1941d90e00fc00014e3d63e03e20054e30714d915c20d0331a019633d15b2aa00018640740940d4152c803f4d60714e32bd2842832200001863ce5494314ce553599000,
0x107517f1eb10d2b311f47d11e27c57247c27000040f1bb0715884445a11eb2701cd15759007517f10d1fa11f13d11e12d27e0000e140f1bb07122b5a003941558c02c57609557f14260f56e05009850e09d5151575900003d843d0dc2287315f54f402c1573205905761c024d00c58f00040d40f7372294e908d3af01e0a70007015bd0aa4784ab0bb1284f50c403543843704001d5a64e922205c59e10127c4ab00b4f442e0003d844744540d1814420741ba59f0350c411003008403e0001be4474451b61bc1ba06f59e07517f42d3b63b535303510121a4384370009141810741b61bc1ba2fe3004f507517f5a84f50401280c90993a31d304438404505c4ab00e0003d844744540d44207458742e0e854842e3b75530000aa32e33233432c3301f55194c13ad07b5192ce37c33700612112f2e000000814e00314a28e3d951c59914c26c1c30171f65910c71bb0b500a10c59002c5762fa12626e15c5930000080062c900403b2290e01834a113c07b0082ce37c33751c4a100600012112f2e00c71bb0cf0ce0af26120e1820a121959602c15732059057634c09213910e4bf00022940f8de2c903b00800317f46d13c07b00837d3d94a146d39600600035c1810af26120e0d00a121959602c57634b0ac1610f45940db15014c26c08f0002290e08de4112c903b00800317d59d0060e906826a0f30da06700014e3d63e400959c0060000030e91c206d0f30da0675990000063d60043db3d959b51f0030020000060043db3d900859900643d28243c3bb00014e51357400619508e0fb14312239800014e3d63e40055730c31603240fe18b00003c03e40c41b2c55702190a120e2990d00711584264243b142259602c15732059057634c0920fd22c0c32fc2fd05f1d14bf00022903e40f2c34c40711584c44233524214c300091403e2c156707115842842503306e0cf1bb08f26c16e0c356705f0eb00091440f41140c03e2c755a1a934e4294284274264c400091403e18555800239a52c0083c34ec0031923080712543c207e2211e30ee00018640f41141b42340c00603f55702c576,
0x122046443102800018640440e8de03f44a0711584d92bd2842832200280c33a12af59a34e4df47c00091440443d44344444645007440e42243b8de3d803a3c20711585584a944c3c244b44a00091442256647c25107517f3e129e24847d47e27147c2700352c526a0681c72ef28b2c32b42561dc05c3444c210139d1d017508e00612112f1b84e121a0c35141580c72973221af01a5740004c13a100091440443d44344444645007442243b8de3d803a2c94df03528a1fd1a10690780770760df0001be44343b3d640c06f4c203510130e2882ea0690780770760df05c3444df17f4c22a80db5633da26912e00094a43d44344444645007443b2c90090391474e103528b2560001be1b41b81bc1ba5884e007529c29e47f2713e03df2480003024444464503db3000714df0351012513682b444e28744d2eb2561dc05c3443a223100094a43d4444464500743db4063014c200201b20c40552c0084670004742af4664290c30284311584643a10009144044228de03a2c90084c10064444e14e04df00014e53046707144c3c244b44a0001861845664660060004c241e3b04c10008de00828b46500201b1085a00081f15740000008de0083cf46407b4674664654640002926575a05a004c0000e12275a52cd1b51912f95910000e173b22b5a308d2813af27316b2f95910540e513b58b14260f56e0005b45c122d5a20711924d82fe1e84323543db0001866960092c22c603f51400600001235d4003693421c21c12a730f40b21e0001bb00951c43f44b06f39a0025d901b39a52c00851427b5981f15740003d113b58b0000e18de2275a02160d54fb21a0cd01214114013f13e12055308d3af1531035a25a01fe5a142f60f0e513b58b16a17e58c29324c58d1971f558f1982b559314a27b5982811251575900000e140f1bb07158822d58621236e1231ee2175221a32141bf17c0120f24c00b60d20dc05410208d3af2f40d54305861465720001bb07122a3d844536e47147347547947a48148e0aa1f25a20f24c039321304d03c0a90640a805408d3af1530003d847147a0aa1f25bf572,
0x12e50002c840540e03e2ca2c069756505c13a0960301111f90032e11205535252e80001f336a44543a1843d82c82263cf1f007456305c08a16f04412800007244543a3d83cf0742ff52505c08a16f00d0441281f90032e14d260f12055305315658b44a0c524b58d5250000721f31845b45b73d82c81f03cf3d33d722b0740dd4e14e10040001f35b45b722b0dd44452501902613727759008d3af10b23624a58c0e854815901312b1a558b56e12014114013f13e5530001f35b45b74445f40dd4e10710b51bb03306e0c356b05f3561a85584e11580cd0008de40440c41640f0092c814b6965140711922bd2fe1e82830283543db00018640400969603f4e12971af01a5740005141580cd09e5250c35654a638005f0c70003d83d340840f0092c94df25107517f3dc1160ef09901d2d02b129a2100351011e51bd00b00e16718f0f517900094a4420743d143c43e44a1ba0714d959e0160244530300001be40e4454474511ba06f4c205c18f4500301110000720743d83d343e4451bb44a07119044a0b52840cf13822002800018640440e03f47f0711585584462be4454061e31ba0c32fc00091403a40d40703e47d2371de19c4160c558d56e0003390a722b0db43f4552dc1a412a4be07359356e0003390a722b0db44b44c2360b40bf41503958c56e0003390a722b0db43d3c224d13600f01856e02c57624e01158f0003390a70e022b4433a13a11a631e17e58c31f24c58d25d1f558f2cd2f95913782b55931cf27a5951fa1031532a41f01cd1575901861553fb1b725f27b59819156e0d309557f2c95a51e722a1e620213b58b0001f340422c0a70e13440351011300120690df2c43c445534205c34444b21a2e100344c00091440443d43f44344444644b45007440e42243b3a139a0351011300690df2c43c445534206d4c159a34e2af0c344a1583a105c34444b21a3c215147c00091440443d43f44344444644b45007440e42243b8de44c25107517f38327029e47f2713e03df2480351011fe1dc1c72232b41ff2242ef00094a4444464500743d907144b1920710b52840cf138,
0x124a58c3e41de23727658d1b200f1361c058f38a1a42dc2fb59308d01312b1a53af5ab1b634a2dd41b0340b313159620a3aa00902d09b59502c13b0d358b5761f600703e08405c5ac4e00990f509f09003510127d0120cd5334c627c2e85a93db59156e00091543a0741b42fb53c43b17d25a1cc05b04f02706501453c48c0d826602523402b00091544647d4894870a55ab0f24c01461dc0801a60100cd1c92581df20028f0e75391371655901b621859120a2795955ab3f141701f03a58e13624d01101d58f3f841905d0bc59402c13b0d358b5762f80391795a93db58c56e00091543a5896cb5815855910715ac43b04101406404f02703c02a3e602b3292660251ed02608d3af00091547b47d4870a60aa53943b4bb15e0d103f06301e1140625393e504b1b200f3eb0d700091522b43d0db4764784820a75ab02c5762f80391790f558c2190340f11ec13105c3932081d309f03510127d11e53342c27e59600091507207422b0e01b42f95aa02c57641801f0b158e10c00404459000022b0e06c96cc58506f3930f24c03931a21a60100cd1ad15414927a5951851cb5a210215312515759008d2813af0540e513b58b09557f2fd5a537637537417e58c3d224c58d5a70009155b422a5a90351011f812d35342b4c500091507494a1b42f756507517f34f07a0cd42d3b63b535300091507494a1b953308d3af1a20870a80e513b58b17c3711982b559309557f2fd04c0cd37637537417e58c3d224c58d5a756504121d53319c18f16743a27c2e800091543a0711f41e91b55a809557f14260f56e2fd04c0cd51750e50d51500091522a0e05a70141b621859156e08d3af45502c13b0d358b57624b0c558d00043a5c033943f0aa22b5650100f24c00f71a60b60a90dc0a80cd00091543a5b53db0711585582bd28428322017656b3db1e80c32fc5a70002c869603e4050382ca4a70711582bd2842832201760c34a733c56b1e85653671bc34e56727d4351300350830690780770760600001be44543a0091842c80755a61a93222970002c82ca2c02c468d56b33c3211a90eb1d10c34a7,
0x115600d5a958b5ac00091543b0aa5b40a627c08d3af10b14523624a58c05b25a0f24c043b0211a60105652dc2fb5935391361c058f20a3aa00902d09b07517f34f07a0cd1170ff28c01c34c4bf42a3b427c59553323727601312b1a51372770040301105902dd41b0340b322505c2e818f16741d0c524b58d59602c13b0d35a93db58b57653c06056e00091557e43a5a808d3af11d0e302a03c0004800aa47b1ef56508d3af01e06302704f0004780aa4871ed53908d3af15218402a0640004740aa47b1eb5330f24c01a60100aa0493f941a01c06128c4bf06301e1841522374160c518f16758d5391b621859120a2795955a843b02153313716513624d01101d09907517f34f07a0cd0a40bb42a3b427c05c2e803011000410c5905a93db58f56e41d00091543a0740db53c0f24c01461a60100cd2c60d208020028f0e700091544547b4780ab5330f24c014600410c1a60102c60d208013716559002c5761a512b01320028f0e71365ab0a40c956e5ad07517f34f07a0cd53c5aa13b0d35a93db58b56527c2e800091543a0741b441d3aa20a5391372770040445901b634a00704559100902401603510127d11f53327e09016312905d34b59405c0ef1160732fa59359502c5765ac41d1365ab0a40c956e00091507207422b0e01b42fd0aa5ad5391371655901b621859120a27959556e0009150aa0a60db5ac05c0f012905d4193f806215e5940440a400410c59002c57624a23610b1450f24c043b0211a60100cd5ac1b200f06301e51956e58c00091507207422b0e02fd4780aa0a741d05c0ef11644c0e854841d0210cd4c94c84c75530440a400410c59002c5762fb2dc11d0e356e59300091507207422b0e02fd0aa0a73301ef5ac03510127d0120cd53327e00b00e01124d0840b20071f659105c04400410c59002c5761c058f00091507207422b0e01b46cc6ce7375ab05c0a611701c41a3f90491154bf0440a400410c59002c57627623715218456e58d00007207422b0e02fd0a71eb5195194cb4cd4ca4cc5530003340aa1f543b43b14510b18415206301e0e311d4820b4236,
0x12f62f82fc1bd3750751012512b621c21b1f827d0352e837506907807707600057f40f41d0744524442fa4433760060001211b81fe2ee1eb08e1751fd1a11810ce39936c40f3e207510110d11f11e12d27d05c21a2bd46401210f00057f40f41d0744524442fa4431bb37510d27d0751012313a20352e830e2ea06907807707600057f07406f2fa2f62f82fc40643d3740352e83675a11dc06907807707600057f40f4440712bd25127d07510129b4774764753a22d32b20352e81fd1a106907807707600057f07444343d3d606f28425127d07510152d4774764753a22d32b20352e82882ea06907807707600057f07444343d3d006f2830711a62bd28428322000018454934f0711a64273b33b227e28322017632100040503e03b2c533c4a70eb1a933c56b56727e15800040503e2c22c82c434e1a91585233223212971764311a60004052c003b3ce2fd4640103010f24c04fd0000ab5b51e81ec1ea1ee1f21f42fc15147c46327b59847d27e2cc1f558f46117e58c43609557f2815a51e722a1e620213b58b0000ab22a0e117f17f27d00030310110127d0001bf2e83ae27d00007321a21a27e00094b27d34e27e0002cb15815827e0001871a62fc27e00003d0cd0354f127d0120cd0690780770761a600091527e09557f28127e2fd04c0cd37637537417e58c3d224c58d5a734f00091557e1a60f24c043b0211a60100cd0b60a90dc5a934f3db00091557e0aa27e03510127d0121c71dd00927859528b2c32110071f65912561bc00410c59002c27c2e10030cd57615600d58b05c3ae2472e817f27e0df5a800091557e22b34f07534f07a0cd1ea1e922f22e0009153026c32e844b1cd1575904935a31911cf27a59505c1fa3ae27e0003d906e22b0e127c1f01cd1575902a415310219102c57615627512b2e845a27c56e00d5a85a90a858b00091557e0aa1e93db05c1bc4e000410c5903ae03a09f03510127d0120cd4dc4db43a09c02927e01f4173f103f0ea58e02c1911ef33156e57615600d58b5a907f0df5a800091557e1f41e90a74702e81911ef33105408d3af56e02c576,
0x146401224618c07510110d19311f13d11e12d27d0352e81300690780770760f72fc0a80a90dc0b60bd06a09557f14260f56e0533a23ae51750e50d51517f00057f0ab22a40f5b535d00600001235d40036940e3251262fa3173482dc2fb59308e1751fd16214e00c24e1ca0e71361c058f1c12a730f2ec2d125712e2692882eb2310f82f828d1f423624a58c05c21a24618c07510110d08311f13d11e12d27d0f701312b1a558b0f24c037010424b30103c28e0643cb27223727658d02c57616513708059056e0000ab0e02294041bb0095bf41d0711a655815c26e1262fa59303306e00c24e58f1962ab10424b58d1fb0c206b41858e02c57616513708041d3db56727e1af24106a59009557f14260f56e0533a23ae51750e50d51517f00057f0ab22a03e03b44b0711a655827e13815c26e1262fa5932221962ab10424b58d02c57610c00a5901fc2430000e02292c003b2c840e3db3a93db0a12192dd3ab59602c57624e00c14e2b21ca05c21a2bd1460f24c01033012c60d22000e71363d21af24110207510110d08346401211f13d11e12d27d0352e813006a06907807707609557f14260f0533a23ae51750e50d51517f58f56e00057f0ab22a03e03b5be40f41d3763731461ca0f24c031a50646020028f00057f2fa1f00745be40f5bd41d5cc3db55a0171f659102c5761c058f1a91583241604e94c456727e0000e022903e03b2c840f7373d22fd56727e0c352b2b63752501f821b21c27d0cd0c14311a61300352e810f06907807707600057f3ce3a246700000120346404c3d109557f14260f3a210c1f627821924f08013716559017d20a2795953a92dd3ab59602e26834d59801312b2751cb1641b621859102c17f57615658b56e1e722a1e620200057f0ab22a5eb3ae0060001211b81fe2ee1eb06826a2c54b12620322901810ce39936c40f3e20a107510110d27d37346401210f0352e83751e922e22f1ea2460f705c19321a2bd00a1462fc0a80a90b618609406907807707600057f0ab5eb5f55f76016036095be5ca5cc5d25b51ea2293a20751012512b627d0000742fa,
0x108013716559044656e00057f0ab41d0c134f5580bd0c31e10cd15147c27e1862fc0000ab5d21e81ec1f41ea1ee5b537613d27d37604e3a62a41f01325804972a51fa51341c5961cd1575900352e81301120f24c045a3300523a20650634b83f423825d1f558f18457d49033531f24c58d1910413a73f75a302c5761a512b01341d58b44b56e06907807707600057f0ab0da4461bc3670042771370801034452281f423624a58c15d0e71361c058f5903752501f821b21c27d0352e83da13a05e3ac26802e1861514661a659802c13b0d358b57600146700046409e56b15856733c1760c30cd0c134f55827e1e10bd2fc0a80a90dc0b60f735d44b3314b456e3a206907807707600057f0ab0da5b541d05c08321a57a0e20000700094593ec1bb3da00600009e12108e1751d019f25412f12e2693da4a54460711a622241d1b82982e51fc24300018440740d03b2c900940e4450064dd12108e1751d019f22112f12e2693da4a544500040740d03b2c900951d17f41d0711a636322236230c00018455255e40002c1911ef57615600d58b00022b0da72e43b35d2fc01312b1a558b3cb28e2000e71361c058f4fc3701042570c524b27223727658d02c4344d360f57635d56e0003cf0ab22b2293ae0522fc0f24c014600410300a10c1ad17d20a2795950d21cb1641b621859110208013716559056e0003cf0ab22b2290db35d34f19202840000a10c59002c57635d41d4640120352e813006a06907807707609557f14260f56e0533a23ae51750e50d51517f00057f0ab22a44b0060000121211b81fe1dc14608e1751fd16214e00c24e1ca0e71361c058f1c12a730f2ec2d110424b25727223727658d12e2692882eb2310f82f828d1f423624a58c05c21a24618c07510110d08311f13d11e12d27d0f70f24c00bd3010b60d20dc01312b1a558b56e1020000ab2294041bb0095be0dd35d0711a655827e0b503606f0322785950cf08908f0b00171f659102c5761a512b01335d58b09557f14260f56e0533a23ae51750e50d51517f0c30cd44b00057f0ab22a03e40f40005c21a2bd14641d,
0x10c134f55827e0000aa1f340e40500947347948e03e4361514661a655846327b59847d27e2cc1f558f46117e58c4360000e122943409557f1251cd1575904343f65a52ba23a2532522392a41a744b00146700047601901532f3ee1a512b07f08d41d3af02a56e58b4644753a200057f3395be40e5b540547b4772e54a709e1580c352b07a3752501f821b21c27d0352e80120690780770760cd0c134f19000057f40e4058df47509557f1251575901fa4343f65a52ba23a2532522392a456e1a74752982e55a61dd3132e74002430c30cd0c134f55827e52b2b63752501f821b21c27d0352e845a06907807707600057f40e40547b4453623660dc43a00947609557f14260f56e00927859500a05010c59002c57651750e50d51500040e0dc3d84500e04750a256f05c21a13a07510110d08311f13d11e12d27d00057f40543a0091bb45a05c21a13a09c02904404a07510110d08311f13d11e12d27d01901508d3af02a13744645a1034640120352e81301120690780770763a256e0e854815941d12014114013f13e55300057f1f35be5b447404404a07510110d11f13d11e12d27d00405c0834640120352e813006907807707621a13a00d09557f14260f56e00a2770533a215658b02c57616559051750e50d51534400057f40e40447073844635d16559033156e0d309557f0e52c95a51e72533f51e613b58b1a73900004044707380e134400612106826a2c52ef1b42f614927a59512f1b81fe1dc0d52f44460db2a83682b41724b916b2f959134444b00146700001212b56e05c21a24618c11207510110d08311f13d11e12d27d0871a208d3af0540e854815912014114013f13e5530000aa1f340e5b41bb00947145a09557f14260f56e00d27500a10c59020324f59802c5761a558b51750e50d51500040e3ec72f43b0e044b1251575903440001f34040a747b0e14464743da13a00d27512b01358b46401205e24f0352e813011206907807707659a1582af0c31e10cd15147c27e1860f24c00523a237602e26834d59814600410c44b1ad17d20a2795950d21cb1641b6218591102,
0x158f20941016a17e58c05c2e90872130e513b58b21a2bd04e0d521608d3af1534361251575900e854815928112014114013f13e5534643a200057f1f38de0e122d3670194740352e845a09c36704e43607206907807707602613716559008d3af07f11212b27502c5761564773a214260f51550d50e51747658b56e0e854815941d12014114013f13e55300057f1f34050093ec40d0e04a509557f06a0530003cf40522c21e22022222422a5ea47708d3af01e1364e92f212b27506a09557f20324f59858b56e0000aa40f4055b53ec40d5bd22c21e22022222422a6f90db36724d1364ab01807201136758f02c57615600d45a0352e847404e4751121374630e854815941d12014114013f13e55343656e06907807707658b00057f1f34050093ec40d0e022b47612b07f08d3af0260191a558b02c57610c00459056e0000aa3395b50e022b47b44447505e3da01d04007510110d08311f13d11e12d27d24f59802c57615600d45a58b00057f4050093ec40d0e022b4421bb3673751bc3672501f821b21c27d00040f4451bd4740d500427702c57616559021608d3af1532a456e0000aa3395bf0e022b73846344547d28a17a01124e58f30e26f0392f858c5a600455827e52b2b63752501f821b21c27d0352e845a00d09557f14260f00a27705315658b02c57616559051750e50d5154763903f51374770e854815941d12014114013f13e55356e0690780770764644750bd4743a210300057f1f35be43608d3af1541ae1db03614927a5951bf15d52a2433523b127e2fe0711a61920b50cf13846116b2f959143616a17e58c14a27b5981971f558f09557f4634345a51e72531e613b58b1a70000aa1f340e4050093623660e147608d3af1541ae1db03649619e1cf27a5951bf15d52a2433523b127e2fe0711a61920b50cf1384613f75a343648f26731e17e58c3fb1b725f27b5983f423825d1f558f19156e0000aa1f340e4050090e122b46308d3af27325926d08f1a32282aa15b0000aa1f347c47303f17d4614452281a315d1bf08d3af1551861514661a656b15856733c1760c30cd,
0x103e2294fc1a91581af2413241600003cf2c04042c240c2c603b4f105f47500040f03e0060042c240c41118217e0394ef05c21a13a09c02912b1a558b04509a07510110d08346401210f11f13d11e12d27d02202008d3af0140971b634a01759156e0e854815941d12014114013f13e55300057f1f31bb2290dd4104dd59b14b2ac03314c1190c71a91580eb3b20711a655808f0b056727e00003e0060042c240c03969717e1824114750711a655827e0b503606f0322785950cf08904e43608f0b00171f65910c30cd47500057f1f303e2290db4a71a915855a0171f65915700cd42341d4640120352e813006907807707626834d5981363d24341af3a224128356e0322785954c404e43656727e00057f1f303e2290db03b4753da01d04007510110d08311f13d11e12d27d0184ab0d60d908d3af01e0720e854815912014114013f13e5530014670000120000aa1f31bb00948f47840d4231a91584253b342327e00003e2c22c81833670711a64ef3c000018417c17e56028420324f59802c57615658b09557f14260f56e2c91e722a1e62020004040e03ec22a5eb26909557f01726c14c10915a08f1f659105010c59002c57615647714260f56e26920e26133b2bc0d00711a60b503306e0cf1bb0c706d1c20060e90f30da06714b1604a50014670004643a204e43658b51750e50d51547609e56b15856733c1760c30cd0c134f55827e00057f1f303e4052830340f10f907510110d11f13d11e12d27d22605c08321a03011121959602c57615600d45a0352e847404e4751121374630e854815941d12014114013f13e55343656e06907807707658b00057f1f34050090e03d83e641c22b26900600012108e17528412f39a0352e83751e922e22f1ea2460d306907807707631f24c58d3782b559312e26928325d1f558f31e17e58c05c1fa21a2bd04e4361cd15759009557f3674345a51e722a1e620213b58b4643a200057f1f38de0e147600600012108e17528412f39a0352e83751e922e22f1ea2460690780770762d44b529324c58d2a14121982b559312e2692830d43461971f5,
0x100018417c18017e18202c02c5760000e00da0dc08d08d3af0000aa0a60a405c05c21a00007407006e0c30c30cd00003e03803a4350711a62542222211e30001845525514230711a62542222210ee4a502834f1920014670004643a24760120352e82690690780770761fc11804e43644a00057f1f32833754352501f821b21c27d00003f1bd26908d3af0200221b634a00704509a07510110d11f13d11e12d27d05c08321a5910d90d62683ac05e3da13a00d15658b59802c5764230e854815941d12014114013f13e5535064760014670004640120352e81302830690780770763a24fc09726956e00057f1f303e44a12b02909c08d41d3af0141b621859127500d13a3da05e24f59800146700046401210f58b56e00057f3391bb22b5c00db42308d3af4550e854815912014114013f13e55344a00410c59005b13220e2990d02dd3ab59602c5764e121a18324215b06d21e0520bd23f35a0670da0063b91a81801af2410711a655842403306e4224f156755a27e4230c30cd4dd41d04e4361085a00082a65064760014670004fc0834640120352e81302830690780770763a256e00057f1f303e41126924d1364ab0180e854815912014114013f13e55307256e01101d04007510110d08311f13d11e12d27d58f02c57615600d13a3da05e26941d5064760014670004640120352e81302830690780770763a24fc58b00057f1f303e40d4234232683ac1361c058f02c57624f59856e0000aa1f31bb0090e040d60826909557f14260f56e05326951750e50d5150003cf4040e03ec22822a50609557f14260f01106c24d02c5761c01364ab0184a704007510110d08311f13d11e12d27d0e11d039d1a915816e1193b20711a655808f56727e0e854815912014114013f13e55307247501b0121d105f0cf0891c30b056e58f51750e50d5150000aa1f340f03e1bb0090e00042284110394dd05c21a00e3a30000746cb5874424a747501b1085a00082a646401205f0cf0b50890c30cd4f13a25674c455a27e04e43600c24e58f4dd0352e813028306907807707602c4345764a700057f1f3,
0x10dd6027463ab3ab5960007460db2192195960006020db27a27a5950006010e13aa3aa5950000dd6007442792795950007440db2782785950006000db4bf5894bf0005fe0e15135884bf0000dd74334c34c4bf0000dd5ff41a41a4bf0000db5ff7434fc5875940005fc0e14e15855940000dd74134b34b5940000dd5fd4194195940000db7415fd2b52b55930005fa0e12fb2fb5930000dd73f2fa2fa5930000dd5fb4be4be5930000db5fb73f4dd5845920005f80db2f92f95910005f70e134a34a5910000dd5f673a21821859100073a0db1f61f65910005f60db1571575900005f50e12772775900000dd7385f41651655900007380db10c10c5900005f40db1f51f558f0005f20e11c01c058f0000dd73724e24e58f0000dd5f324d24d58f0000db5f37374c058358e0005f00e14a558258e0000dd73541841858e0000dd5f141741758e0000db5f173524c24c58d0005ee0e127627658d0000dd73324b24b58d0000dd5ef41641658d0000db5ef73317e17e58c0005ec0e124a24a58c0000dd7312f82f858c0000dd5ed41541558c0000db5ed73113b13b58b0005ea0e11a51a558b0000dd72f15615658b0000dd5eb27527558b0005eb0db72f3fb3fb56e00074c48f26826856e00048e74d49755556e00048c74b49649756e0007464892dd2dd56e00048874749049656e00074448720a20a56e0004867453f93f956e0007424853f83f856e0007404832dc2dc56e00073e48148f54d56e00048073f3f73f756e00073a47d1b61b656e00047c73b2a42a456e00073847b13713756e00047a73913613656e0007364793f43f456e0004787373f13f156e00073447744a54756e00047673523723756e0007324753af49056e00047473323623656e00073047333148f56e00047273112b12b56e00072e47110133156e00047072f0e80e854800033032e32c3363343383320750751010002fc2f82fa2f62fe3001a91a91580002c82c22c02c62c409509557f00021e22222a22022c2242282260f20f24c00001ee1f41f21ea1e81ec1f00350352e80001b81b61b21b41bc1ba0710711a6,
0x117d1b32f943043027d0001f422a36e33856e5d627e00022836c3361f21bc30014214260f56e0000e022d42f42f60f00036f22d4d54d560f00036d22d4d44d460f00036b22d4d34d360f00036d22b4d24d260f00036b22b5805d160f00036922b4d14d160f00036722b4d04d060f00036522b4cf4cf60f00036322b5535d060f00036b2293b73b75530003371f54ce4ce5530003351f54cd4cd5530003331f54cc4cc5530003311f54cb4cb55300032f1f54ca4ca55300032d1f51591595530000aa1f33371201205530003351f31411415530003331f31401405530003311f313f13f55300032f1f313e13e55300032d1f357f5c35530000aa3351f157d5c25530003331f157a5c15530003311f15765c055300032f1f156f5bf55300032d1f14c94c95530000aa3331ef5555be5530003311ef4c84c855300032f1ef4c74c755300032d1ef54d5bd5530000aa3311ed5485bc55300032f1ed5475bb55300032d1ed53c5ba5530000aa32f1eb52d5b955300032d1eb52a5b85530000aa1e932d25125127d0000741bd3012b62b627d0002ff1bd21c21c27d0002fd1bd25025027d0002fb1bd21b21b27d0002f91bd1f81f827d0002f71bd10d10d27d0001bb0742ff11f11f27d0001bb2fd13d13d27d0001bb2fb11e11e27d0001bb2f912d12d27d0001bb2f742d42d27d0000742fd1b93b63b627d0002fb1b93b53b527d0002f91b935335327d0002f71b94c64c627d0000742fb1b742c42c27d0002f91b742b42b27d0002f71b742a42a27d0000742f91b53b43b427d0002f71b54c54c527d0000741b32f742942927e00003e2c918542842827e0001852c742742727e0001852c542642627e0001852c342542527e00003e2c71833b33b327e0002c518342442427e0002c31833b23b227e00003e2c51813b13b127e0002c318135235227e0002c118142242227e00003e2c317f42142127e0002c117f4c34c327e00017d03e2c127b27b5980006090e13ac3ac5980000dd60874c34d34d59800074c0db24f24f5980006080db52358a59700074a0db41c41c5960006030e141b41b596000,
0x160b27d0001f41bd3381eb5bc60a27d0001f41bd3381e95bb60927d0003371f43011bb1f10a53385ba60827d0001f40713011bb1f13383375b960727d0001f43011bb1f13383355b857a0001f43011bb1f13383335b75760001f43011bb1f13383315b656f0001f43011bb1f133832f5b54c90001f43011bb1f133832d5b460627d0001f41bb3381ef5b360527d0001f41bb3381ed5b260427d0001f41bb3381eb5b160327d0001f41bb3381e95b060227d0003381f41ed1b95af60127d0003381f41eb1b94dc4dc27d0001e91f43381b95ae60027d0003381f40a53373011ed1b75ad5ff27d0003381f40713373011ed1b75ac5fe27d0003381f43353011ed1b75ab5fd27d0003381f43333011ed1b75aa5fc27d0003381f40713352ff1ed1b75a95fb27d0003381f43332ff1ed1b75a85fa27d0003381f40711b72fd1ed3335a75f927d0003381f41b71eb4db4db27d0001e91f41b73385a65f827d0003381f43313011eb1b55985f727d0003381f40712fb1b53311eb43a43a27d0001e91f41b53385975f627d0003381f40a53373011b31e95965f527d0003381f43353011b31e95955f427d0003381f43333011b31e95945f327d0003381f43313011b31e95935f227d0003381f432f3011b31e95925f127d0003381f40a53352ff1b31e95915f027d0003381f41e91b32fd3315905ef27d0003381f40711e92fb1b333143943927e0001bc1853001b93ba3ba27e0003001851bc1b735735727e0001bc1853001b530230227e0001bc1853001b358f5ee27e0003001bc06f1832c92ff1b958e5ed27e0003001bc1831b758d5ec27e0003001bc1831b558c5eb27e0003001bc1831b358b5ea27e0003001bc03b1812c92ff1b758a5e927e0003001bc1812c92fd1b743843827e0001bc3001811b543743727e0001bc3001811b35895e827e0003001bc17f1b35885e727e0003001bc2ff2c917d06f1b35875e627e0002ff1bc03b2c917d3001b35855e527e0003001bc2c917d1b32fd5845e427e0003001bc2c917d1b32fb5835e327e0003001bc2c917d1b32f95825e227e0003001bc2c5,
0x13aa2681b71910f20c61240be1c056b1054a54345a54d900146700045a02834f47f0fa07e5701921a913d12d11e42d11f08346401210f00057f1bb03f43b5221a32141bf17c1230014670004643a203503c51947606443b0a80a905405c2815254361252772932760e51a516a24a1971c016b34a1982fb1493aa14a3ac00057f8de0e122d56b03531d51941d28331c31b29115522915300057f47a47c48e3d90a752500600012106826a31912f1b80db2a83cf0351ad1545191cb27305c43b1020d257241d2834643a200057f8de47a47547147347947c48148648e3d84361230014670004643a25220541a32140352c61bf51941d4363d017c1020d200057f8de4754714734794815be0a543b43b4cd0000aa1f55190f209420352308d27547742f51550d50e5174c20003cf3ec42240543b4580e04d908d52305e27500d00043b4580e022b4c20e200146700001257c0c308310a0001bb0096e045947f0f201715720352308d27547742f51550d50e5170003cf3ec4050e041022a21a51921a00007422b0e00a72fd1eb15856b1580002c82c02c468d47d52521a0000744453d83cf43a2ff27d4d927d0000743d11ba43c43e07144244a2e84c22e800040e4454471ba06f4511a647f1a600003f40e40427e47d27e00003a03e40d40747c47c27e0004225664e04e02e80001b45881b81bc1ba4c14c127e0004044228de00803a2c94664661a600018456657059e2e80004471b606f4451bc1ba4f54f527e0001b60742fe1ba1bc1813000cd5700cd00003e40c41b2c556756727e00003e2c155a55a27e00040f40c03e4112c755855827e00003e1855575571a600040f40c03f00642341141b4fb4fb27d00033436e33233032e32c22a33852152127d27e0003390a51f33da03f4223ed47c18545950050027d27e0001853002f94d64d61a600040d2c840903f4074154314311a60003ce54952b52b2e80002fc2f62fa2f803f2fe07552952927e00040518403a4072c159a59a1580002c86aa5c060e27d0001bd1f41f13385bf60d27d0001f41bd3381ef5be60c27d0001f41bd3381ed5bd,
0x108346401210f13a59e51941d0e802957200057f1bb22c4730a77001ec22a5c156e1ef09c0001f472e6f822a43b59e0f20c61240be1c01054a54345a500022c73122a0e157c0014670000123da01d2381b70001bb00974d7366cb36f47f08d31f49824f00022c3643663680dc73974c4360751b25b55b40435b85b70355b32835b15b05194d949724f18c00f05c4365393f441d3f927806d47f0401a913d12d11e42d11f0834e939a0171571af24147715b2420f813b3314353f500146700055a4c443b00a1f50940324bf0f251550e37852350d5170533fb08d31f2d83ee2d913747632f15610146401210f00057f1bb22c4734715720350b651941d2830dc0a81a20872460c30831232490d63da01d01800146700046401210f00057f1bb47148f6c26cb1ec0a77003394d90350b651941d2830dc0a805404d02a00057f47b4711ec3d80a543603556548f4dd1262ad2cf0953b14353f500146755a0940324bf2830dc0a805405c00f5393f92780314ab01856e5193785233fb1012384a70830e10670f30060005e002c5574363674c443b00a1f51c221e46401210f41d3f400057f1bb47b4710db2296cb7362c817c51c47f0350b62835333af17e1042ab1964350890cf00a1f50a805405c00f5393f92780314ab01856e5193785233fb1012384a70830e10670f30060005df55743b1c221e46401210f41d3f400057f1bb47b4710db2296cb7362c851c17f4360953813a00eb05f18b0fe0003ec2c040f2c242341b0393f53a03810955674354f155a5580003cf3ec03e40440f2c242341b41140c39a0014670003da13a00d05e46401210f00057f1bb6095ea22b3781f01cd2771910f21a72532522ba4345a500022c3643663687393620e131f39a06d46410f27c43601223633531f2760e835d0d31a53f123825d1c01b65a33f72db3782fb20a19e1cf3aa2681b725f3ac1910f21a73902533f52523322ba3334345a508d10c1362f833100057f1bb22c47347a47639a06d27c4361371f01cd23633531f2760e835d1f527712b26731e24a3f123825d1b65a33f72db3782fb20a19e1cf,
0x10954df06d1c223f3034c455a0008de00903e40422940c4084162c414b40f4761013fb47751550d50e51708d24e02933245a10f00146700043b31e4915533743f401e4640123a200057f1bb22c5bd0a73780f21a71240be1c01054a54345a500022c36222a7370e131e39a4c400a1f50945230324bf01715700c4c008d24e5060003cf3ec03e22a7374040e010f05c01e0633f424e0d90d63da13a00146700046401210f5b251941d47649734d08d5233780d331e24612b00057f1bb47222b5530350e311d48f2fa5192831841523af24b14510b05c41d0d90d63da13a3f033300146700046401210f10115649734d08d5233780d331e24612b00057f1bb47222b1ec4760355b32835b15b051941d00057f1bb1f01ec3383f007f0523a205c41d12c12300057f3ec47048f1f133303503c51928306402a13610c0410142a41f604f0273f927805210f2f205c41d0293321013fb08d27500d00057f1bb22b0e043b31e26731e24a19100073022b0e124624618c0ed0c35b90755b65b55b419b10f5b71a913d12d11e42d11f2e90355b32835b15b05b251941d09c00057f1bb43b6f83320355b32835b15b05b251909c0d337852308d31f3323f03331374765532f83315c202905210f07f57205c41d5c100057f1bb22c47337439a45a59e5190e80295724c443b00a1f50940324bf01715700c4c03f437405c41d5c10f251550e50d51720300146700046401210f52308d57c2f833100057f1bb22c47322a5c257c35d0e857213a3da0d60d95b008d1f62a40140410353c951941d2833143151a312300146700046401210f12c4974363323f03331374762f833100057f1bb22c4730a55c10355b32835b15b051941d09c0d337852308d31f3323f23f13331374765532f83315c100f02906301e05210f07f57200057f1bb22c4734780a73740f610915a0060e90f30da0670e13a304039a4c443b00a1f50945230324bf0171571a911f01803e0220200410353c92833142f320937411e42d12d13d0f813b50645a05207f2a41f608d57c56e1b73da0014670004363323f03332f83311374760c3,
0x111e42d11f08302202b2a421801747f01b1085a000857400c24d4c444613653303539a5192832bd3da0d60d905c41d3323af24b48f2fa3f033310115608d45a0f205310f43b47751550d50e5175533741a55b75720014670004640123a200057f1bb22c48f4d947505f0cf0b50894354f155a5580003cf00600403e40440c40f2c241147f18211b0a13ab49005b25a47501b1085a00085744354f11e809555a55800c24d3674c443b4df23f35a10441604a0bb11106d21e0060003593583bc2de30d1790bf1be14501902647f0540a81021a913d12d11e42d11f2e913a4640123a20172182a401404100057f1bb4722294040dd3390a50711e92bd2bd4461360d521600057f4044703390a50715bf47a47f47501b1085a000857400001205f0cf0b50894354f13a255a4c45584460540b613602a03c00c24d43b0172182a401406500057f1bb2294040dd0a51ef39a0350e311d51941d28318415214510b00057f4721ec4744801f00a733203503c28306401501903011106d1c20060e90f30da0670e14a70c301d01813610c14510b3334d918c00f3f405c33256e51941d55347f24f04039a0014670004c443b00a1f50945230324bf0171571a913d12d11e42d11f0834640123a200057f1bb47248f1ec2294047360db45a03503c51941d28306402a13610c0410142a41f612312c00057f3ec48f1ec0db0a533203503c51928306402a13610c0410142a41f605c41d02933245a2c95723331013fb08d4340f220222a5533741e61e75b50014670004640123a227500057f1bb22c48f5eb5b752320308d5a50003ec0dc2275b50f21a738d12b1244a555337425233423621428e2ba2da3f717c45c4345a55140540a93f902704f3da0d60d905c3780635b251941d0014670004640123a200057f1bb22c48f1ed5720190bb04a1a913d12d11e42d11f2e913a11106d1c20261364464761044160ac41956743b00c24d0322790f20530060000e90f30da0670e100e0180a73f424e4640124773a251550d50e51755337427508d27805c41d37800057f1bb22c5bd3394707440710e05140eb514,
0x10c134f5572691300710690780760772bd3a21013fb49724f08d37827500057f5eb39a3751fa0f20c61240be1c03741054a54345a521b10d1f82500710690780760772bd00057f0e13782130872e937521b10d1f82500710690780760772bd56e5191914d50e51a505c41d52512527716b34a14a3ac2e100356b42f00057f22d37442f56b01237800057f1bb2bd15608d1a51012bd13a0014670004640123a255337424f4974d900057f1bb22c37843408d0f220222a1e61e75b52750003ec22c22a0da5eb13a05207f3323af24b48f2fa05c41d13a3da01b1085a000857400001243b47700c24d08d24f4974d90f251550e55337450d5171a50533a245045a00057f1bb22c4705ea2bd0755b63295b40595b85193f037804a1a913d12d11e42d11f0834640123a25333af24b41d39a1ed02613644600057f1bb4724700dd22940440e1ec0a513a0522f259e15655313a03551941d2832bd0c30834640123a204401900057f1bb4724700dd2294046cc1ec1ea1ee0a570333937801904404a1a913d12d11e42d11f0c30834645143f902704f0261364463da01b1085a000857400001243b00c24d08d24f4974d90f20534504773a251550d50e5171a555337405c3780635b251941d00057f1bb22c4705ea1ed45a47f4c40003cf00600403e22940440c41140f3da04509a1a913d12d11e42d11f02202b2a421808d24f4970170f251550e55337450d5170530c30834640123a25140635b25193f902704f05c41d1552913da4d91a500057f1bb22c4705ea41045005207f3323af24b48f2fa05c41d45008d24f4974d90f20534773a251550d50e5171a555337400057f1bb22c4705ea4101ec3da0c313a59e5191562f20525533312f804502207557656f3e607957d41d3da32709434d49709a1a913d12d11e42d11f0834640123a239a04101423402b2a421801700057f1bb48e4700dd2294044101ec0a54501ee57b0c30834640123a204502221731c03551941d2833f000057f1bb48e6e16ce1ec0a51ee7051e81f03da0f610921f00643e30335a23f45018f19c2151840b209a1a913d12d,
0x10ba2e92fd00808641707c07d1ce27900201b4e306c24d0ab4190ad41a46501a57400004c05327508d5a527800074422733207b18a4a00e046949c1660002923d43e028a00328e1472fd16c55d19407b0081f74650008de3e200800328e1492e91f707b00837d39646500600035c0db1500008de00800314a28e3db2bd0af18100635c0db1500572182a402b0224f50dd3ab4900d80740b31310710c411003000201a57405327501b4e300004c06c24d0ab4190ad41a0000a53391bc2270dd14a44506f1ba1b62ba3084230003d65525512524350c152b2fd55a0003ce40503e1304c12c21bc3101fd17a0001bc3d644244507507651c0680ba07c07d1ce27900201a5740050532754e300004c06c0ab4190ad41a0501651360260194740760f251550e50d51700c28a17a0180a70633f424e24d08d0775a218538d12b1a331533423621428e2da3f717c45c35d0e80540a906028337521b10d1f82502783f902704f0001ed0a53391bd0780f21a71244a52522ba4345a500022c36236436822a0e10770951d032355a20419f4235572431e82e543506926906c0f251550e35d0e80540a906028350d42f51700c28a17a0180a70633f424e37521b10d1f825024d08d2783f902704f0001ed0a53391bd40e0e00763b10951d032355a20439d02c5571e32212541ba00003e40d3d603906905c01e0633f424e0d90d65bd51941d2e949734d08d52305e07036f1515704350c134f55726937521b10d1f82504773a21300710690780760772bd37451550d50e51737839a00057f2830355be2835bc5bb5190d60d905c41d3323312f83af24b48f2fa33300146700046409e47d55a33c17610115649734d08d52305e07036f1515704350c134f55726937521b10d1f82504773a21300710690780760772bd37451550d50e51737839a00057f1ec2e904f08c0231dd3130324bf3f927803506528306401501947400a1f50f220222a1e63741e75b513610c04102002221145421a2a41f605c0d90d656e51941d0d32e91b707036f15157037521b10d1f825033300146700046409e47d55a33c176435,
0x10a52260e00dd1f00038de3d83391bc44222941b4451ba0714d938d0c71f93b712855704a0002261f00038de3d822940640c41403e3341ba3016cd42809516d1771fb06b41755a1b01f30f40ac41943524215b02c58958858b4280841281f93b74d95570f841556702852b1f157400006a27500c24d0000a52260e00dd1f00038de3d83391bc22941b0743341ba0712fa1b61b351402b0220b209a2a421801743b56700c24d1eb0000a50e00dd33922941b03e07158a2c86cc3014282a402b0223743b721801711914c24601a07c07d1270fe43539610441642838d0f841500c24d1264be02852b1f157400006a2750c70000a52260dd1f00038de3d83391bc22941b0743341ba0712fa1b61b32c94d902c1fc2222431962ab15c26e00040841418440e03b39602c42815b24203306e0cf0b51bb43505f0000038de22940640c41403e2c969640f38d07b00837d3963502bd46500000300828e8de3db24607738d24600022c7303643680e145c0160244f50001bc4514474451ba06f45a0c303a1c50301110003d83d54400744451bb45014205904a0001bc1f222836c7036cd40e4460710c400b00e0f51791101110bb0c30440001bc3d844243c0744456cc3db42109516e11902c55708f03606f1c30b04353db55a0000e022941b41103e2c440e2c843b43505f0c71781330003d83d540a03e40f2c941d0c32b35a111103e0f60003d63d83da44244744440f1bb3f004a05f0c74351781331f90c83820bb1100710850b209a3a237839a3745570c34f50002261f01bc8de3d83da3d536a44733440a41003e4450742fa1b61ba3b41100bb0a40713b60001bc4450740711b61ba1b22fd39a1280bb1101a94c507139a0001bc3d84450712fa1b61ba1b22f83002fc3a21280bb0c41a94c60003d84450712fa2f83002fc1b939a0713533b40001bc0741b61ba1b22f937802c5821f91a90c94290cd0ec58858b09a0b20840002261f01bc8de3da36a4473344101840740712fa1b61ba1b337442c1a90a41d338412804409a0454f51110300001bc3d844741044507406f33307b420351006068,
0x118403b4754751d105f0cf0b508900000600440c03e41140f0395b41f701a5740962830060003513500120001bb14628d5a107b4203510060000680ba2e92fd00807c07d4650008de0083d43e03e20033e55531205531011560960a20355b35b15b05b25b942811f0711e51bd00b00e0f517903941516718f37509901d4d951e2d02b10c54161160ef0734be56e4ce56106028308a0000dd33743a33807157b1205531011560962830a20355b35b15b05b25b942811f2672f80711e51bd00b00e09f1ab03a37509901d4d951e4ce20808b2a34181160ef2db2fa0000dd3370743380716c236f5612485610c300006e07444241b4503e059e00d00072e5ea1f46f843b3df11f0711c700b00e2241ff3132ef1a929e3e009901d0c33df26200006e44241b4506d807456156e01124d23824e0000dd1f433844351e0f251550e00450d42f51705016508d34410c0004043d844422847073851d07b51e51d5610002923e628a2903ea00557206d1c213c0008de28f3d914b56b07513f13e57f1201411400003380aa1f355d0bd4fd3000130004703ce4043380ab55305c02f01504e14232a02302601900036c1bc45044447b30040e22841b33952507128726f27f2b70002f82f61b81ba1bc43c07551417a2894290714c642a4c510d42d0004422f74d91a909901d29a2100002f82fc2fe30044243c0714280bb04a1a913d12d11e42d11f0c30764ec01a03011142801902613616500a38d0f84151264be56702852b1f157400006a27500c24d0320000a52260e00dd6011f00038de3d83391bc44222939643505f0eb2ad2cf0953964c455a0000038de3d822940640c41403e2c440f38d38d0c70000038de3d822940640c41403e40f2c93962a402b02233321801711914c24607c07d1270fe43539610441638d0f841500c24d1264be0c71f93b70b90d51280440c30764ec01a4d955702852b1f157400006a2750000a52260e00dd1f00038de3d83391bc44222941b4451ba4280710c41100bb4280f841500c24d1264be02852b1f157400006a2753a237839a51417a0b90d509901d00b00e000,
0x170922a0e00a75c50713102c20001bc1b61b21ba5875c407714a3ac32f2d82d900072f48f22a0e156900201a57420c40552c00846700000339b0003ce3ec50b02c28527c08f26d3dd2712cd34a0cf0b51381eb2701cd27708d3fb00d15600072f03f18006e07130143b22b4b41070524330352ff15f4ce1124b45c428019a21d1991e01710ed0003374050ab4452b02061a90a41d304409b02d4d901124d38600146700010a05e34d0f50710c40160240092793f917d1ae2e75b71e45692591642a45c51100300041651360801034452281f43312f815d0e73f424e46409e47d55a33c1764350c134f5571c40960394150c306028357b08700d4771301e12fc42f51550d50e51727508d50b0e824f49702e3760a80a94ce0dc0b60130ed0003374050ab4705c400146700038610a05e34d49702e3761a90c90450072180c300e42b42c42a0404a700b5c401124d47742f51550d50e51727546409e47d55a33c17634f55747c15d0e73f424e2281f43312f808d50b0e81f61301e12fc0a80a90dc0b60134ce0003374050ab47073a0745c535d0d31a517f0000ab72e0da0e150b13608010344546409e47d55a33c17634f55747c15d0e73f424e2281f43312f81650044f50070c357b08700d0ed1c40962834771301e12fc0a80a90dc0b64ce50b1b621818718841703824d0374be2750003374050ab5b573a0741b60dd5c42fc0a81e03e82803e72ff0bd0130004701f47044043320ab4200350e311d48f2fa0d10ea03f44a41806301e3f424e0000dd1f41f01f20a735107b00842041f3514650008de00814d5c30c72e012f1800008de18417d0036971495c202c30c36236300018418055e5b70f218703824d0091b45b73df2754ce18842f4a54170374be0322793323f95b805a0131011560003376f841a1bb5941f15b45ca0dd5c105c08c02700070e5ca0aa4875b80f218703824d0090240c357b18842f4a54170374be0322793323f908c05a05c5ba5191a913d12d11e42d11f06028300033741a1bb5941f15ca0dd43a0aa3385b702c15b24203306e1962ab15c26e00040640840c414,
0x11642a42180173da01b1085a00082a600c24d00a16508d10c46407a0000ab0e01f53000711b62ff3cf40422903e4437384eb00600007a08e17529b1622891c12a74782ec4f20000712ff00944343f14614c1b34b13da01b1085a000857400007a02834f35746647700c24d0172182a41642c72b422300a1650f251550e50d42f5170532302472830f70131011561a952e4aa3653ce1df44a41842b42c19342a27508d10c1360801461dc28b0000ab0e022a1f53000711b719129b17508e00600012112f1b83832ee28b0db2a829c3a42232c71642a41f646407a2b21ca0e73f410f02834f35721c4b119147750b5c919329202e49724f42f51550d50e51700414608013610c1f53fb08d1562813301010130f70df2830000ab1f53002ff06f2f956a4eb02c58f58958858b46619350c2f90f25b510f3f40e71ca1a128947750b42f51550d50e51700703e0841573fb08d1562813301010130f70df2830000ab1f530006f3ec1b31914fb00a00c4c010f47750b3fb01b07a0945230171570324bf0f251550e0040300c40711913f40e71ca1a15c421c11f1f550d42f5175b55c919329202e49724f08d2813301561010130f70df2830000ab1f53002ff06f1b61b24b14fb00a00c4c010f47750b3fb1010130f70df28301b07a0945230171570324bf0f251550e0040301101f550d42f5175b55c919329202e49724f08d2813f31a12c224e0000ab1f53002ff06f7371b519117f1910000ab36e0e128128143623d33623e08d24f1560000ab72f73974c40f0713b636b40f5312241ff4b129e25013d00007406f4504522fd5ca0713c836d4593c72f138721c11f0003ed07406f4582ff5c937521b10d1f82500000741bd46646601a5740000030055c02af43502852b1514e00003ce4044225c805422705c4330003ce3340a64711f15c707b00813c35046500300501a2820003ce29014b5c656b07b0082962a925e4dd46849a4650065c31c12df2ca17e3af1de12e20b25b13b5990571570f251550e50d42f5174f400a3310b41f508d2fa48f1a401a5740000030050003ce40e43d6f96fb6fd,
0x16095ea4444582fc2fe3cf35c0713c836d4593c70001bc1ba59c2f94c13c72ee1eb3c82f13270001bc06f4444581ba42340f3012ef0943273862f95230f251550e50d42f5175b55c929202e49724f08d17f1911561010130f70df2830c31932ec0000ab1f52ff2b447723018c2472830f70131011562b442f51550d50e51727508d17f35c11f1932ef1910000ab1f50712ec0801460041f513610c2ec0000ab1f522b1914ff2cd34a3a71b65a308d1910000ab1f522b0da2ec1df3ce01f41744a4180000ab1f522b0dd1914485530864170ab4190ad41a0020054ac01a5740000121db26224829017d3f933202c15b2aa2312eb28825b41528d1f43312f80331a014e1621fd06c24d1ca0e73f424e19633d2d12ec30f2ca4162572723af24b15c20d32540e36925e4be0f251550e50d42f51706a27531734848f2fa13018c2470f701310115608d17f24f49702e29221236e50b0962831a913d12d11e42d1910000ab1f50712fe22a2ef02c35459a44855308641700201a5740054e300004c06c24d0ab4190ad41a2e72312eb28728d1f43312f80361db26224819633d2d12ec3642572723af24b15c20d32540e2c40711c72241ff2ef29017d3f93320f206a46619331734848f2fa13047742f51550d50e51727518c1a91ea22f1e922e2472830f701310115608d17f35c0000ab1f50712fe22a1ba1911914772302472830f701310115642f51550d50e51727508d35c11f1930000ab0e022a1f53000712ff2b44c12c32b42c71642a41f61dc14608013610c1c72ef29017d3f92784661930000ab1f50711ba0db35c34f19246407a02835c0000ab0e022a1f53000712ff3cf4041914c145757552f55c0e05024bb2dc34b3664aa4793951663ce1df44a41808d1f62a41642c727129c2a80db00612108e17529b1625c42561dc12f1b83832701460801364eb1915061ca0e73f410f00146700046407a21c0962830000ab0e022a1f53000712ff3cf40403e35c1c12a74782ec44f0712c32b40060001c206d3a221c4fe3a61371e90962834b12572723af24b35c22f1ea16f0db2a829c2712c7,
0x10374be01756e00703e2182a40c357b3df2750001f433858558a59147c72e3003377347400742f63ce6f84100dd3c80755935965950001f41e932c3381b30a532e3323013c407559359514206a3ef0ed0001bc1f41e932c3381f21b372e5ea32e3326f84053480140412a421800703e08405c35108d1a50d30df2830c33172f90f50715ae5a65975bb2ef0000741ba1f40aa1f21f01e933822b34208d3ac25f21241503917900059d58122b0da07131728d05c0140412a41f60c34f50071575a60041f55bb0000741ba1f40aa1e933822b0db2ef0714dc4db09f03a01f24c44a03f0d116718f0c517e3af1521840001bc1ba1f40aa0a722b0db3380711eb2ea0391790f50715ae5a659713b33110b1450001bc1ba1f40a722b0db3380711e928d03531d31c31b2912c80003ed1f41f25d227244502f0bd4fd0003ce1f40ab5b52575c811237618602e49724f0351ad17d3f92781cb1642a41f61020d22290501f508013610c0003ce1f40ab2270db1f45c62962a925e4dd48f3483173422c40065c31c12df2ca17e3af27225740b36412e20b25b13b3311f428d2ea2870710c42ef1103c45990571570501f50f251550e50d42f5170943271a95ca29017d3f92783733a94902192332632322f12f946629202e49724f2b452308d17f1911561010130f70df2830c32ec51901a5740000030050003ce0741ba1f53c707b00816c18918e06c4c03f40e71ca1a12893d81b90ad4fc3f83a85045774585990050571570501f508d5a51561010130f70df28351946501a57400004c0003ce1f506f2271b32ef0065c308e0fb1c12df2ca17e3af27225740b44f12e20b25b13b3311f428d2ea44e4c12ef06c4c03f40e71ca1a15c428b2565990050571570501f508d5a51561010130f70df28351901a57400004c0003ce1bc1ba1f506f2275883c44ac5990cc0571570501f501a57400004c25b13b3311f428d2ea44d25e4dd08d5a51561010130f70df28348f3483173423c45190003ce1f506f2273d61b52ef1a92332632322f12f92ef09628309400a0f20530001bc22a22c21e22022222406f5f5,
0x12f80753c40c327f1790f500043c2f606e1b338e02c55715b2421e43612861614350b000041140641603e5543480290ed2c91013fb0000db0a73372295eb3343c42515925940715ae5a65975bb3480001ba1f40aa1e93380a52da43502834f06a2750b008f01721824215b02c58f58958858b0f84150f251550e50d42f51733219e02d09b1a91291630904952080b14295910c303a09f0715ae5a65975bb2a356e34206028355d57d07538e3e52513c803b0ea44a4183eb08115e2dc34b08d2aa3342362143cb3f23f11bf28f2da3f717c3713440e80540a81f62a40140410001ba1f40aa1e93380a530034843502834f3482512753e44851b20b008f0172182a401404124215b02c58f58958858b0715ae5a65975bb0f841508d0f251550e3420602833440e827813f57650d42f51731f2131713342364b55342da3f741248912b4103e33323f90252660001ba1f40aa1e93380a530033138e57c0e531f0d31a500047036436636843a0e12aa0772cb4a554538e2374b72da3f717c3710d31a508d34b2aa0602833440e80540a81f62a40140410001ba1f40aa1e93380a53003376fe3c856e35d1ef0001f433872e0da43b3440b00172180f205343502847751550d50e51727508d0774d556e49438e3421200523440f509f08409005454e34f5b715b1fc08f2374b74290a81f62a40140410c21fb02c58f58958858b0715ae5a65974660ae0001ba1f40aa1e93380a53003376fe7400742aa0c33172f903e0072180f251550e50d42f51700c0ee1e302c58f0713664571e43610b524d08d31f38e12b4105322aa1f62a43323f902505a11a1300e63ce0001ba1f43381b61bc58158558a5910a547047c36830054855f54b55355433773403a7400742f63ce3440e51a545c0004703643687300e131f31f2cb44a4a538e54934449408d1f62a43c80e80b04350280ed0001f433858558a59147047c36830054855433773403a7400742f63ce6f83ce1a91291634952080b12a309b1705530860ab4190ad41a0024ac01a57400000300506c25b41525e02d19e3320f218703824d18842f4a5417,
0x10071574db0041f55bc5b15190000db40e0aa22b3380a71eb42803503c06402a13610c0410142a41f60000db1f41ec1f21f00a541005c01505907557656f4c957d57a02a04d13610c0000db40e0aa3da3d83381f140e4750f84151044161264be55743502806a27500054840c0382290dd3e405901504d0751b200f3e41de4820b457d03556555d53314510b3312f853940e4660602833df27551902910115638a1a44103af24b3f424e48f2fa1362a40003da3d80dd40e73941073b4870aa22a22006601405c2200003da47447848047b41048747d0aa0a64104281d30a412804a3db01800f3f424e0bf0b43312f80c33330220200660190150602833df27551902910115605c02a04d40b0003da3d80dd40e47b41048747d0aa3391bc40e4281d30a412804a3db01800f0bf0b43312f80c333302202009701901504e3510602833df2755190291011562203af24b3f424e48f2fa0003d80dd40e47b41048747d0aa3391bc1f040b0c31932ec0df2830f72570130003ce3d647040c4780ab27b03556551909753304101405c53900047447848047b41048747d1f00a60aa2200022de35801b3972bb40b0ad0780180a70634734a415b0f84151270fe3ce22b1330005a000809e09516d1771fb06b41727b1b01f30f40ac4195670280c12201ba1e30322793f95393f424e0350650971150410a005105c04803d56e5191642a421801c50f40a30b3913f834c08d4341570170b008f00003917d2295c13e344f3f200600035f19455f1220a53f20002290dd3e32263390a51f01bc4426018de3d03e500414a40b51c00037e4013963aa00201b0002290dd3e32263390a51f01bc4426018de00414a0083f25c610857418a1f20064430fc1e21660cb0003e03d414e6560053ce1f707b00818a1f218918e4650060005c30100670e00fc0b70810880bc1c60713c808e0fb0003390711ba1bc1b21f14760a51b60054744823d63cb0065c300120c4670000101c12df3cc21519c18f1671660cb04603b04203a1ab0001f14744760a533907100514a1b53c830e26f5142b935500040643c2f62fe2fc,
0x10f10f920f2843081e322103427a0715af5ab1100bb04a1182524ec0ee04001d0114c03f45393f92780c35291ea22e1e922f2300a202852b44e45a0094bf0041f55b217200715703503c0640150b951c30706813610c04102005c02b0ca24607c07d2a41f657d02e27250b4640210a50ba4cd14149724f0000db3350033e50041bc22b03a3014280710840b209a11914c1100bb04a05f0c742844803427a5af5ab4350c30702f905e52345a0094bf0041f55b217200715703503c0640150b951c30706813610c04102005c02b0ca24607c07d2a41f657d02e27250b4640210a50ba4cd14149724f0000db3350033e50041bc22b03a30103e44e0711312250f10f933f2990001bc4454531b81ba0711b63010392c34480715af5ab0840b22250f10f911b0d002c5573b109555a0eb05f0cf08936703427a0c30702f905e52304509a5b401b0694ec4485b217200715703503c0640150b951c30706813610c04102005c02b0ca24607c07d2a41f657d02e27250b4640210a50ba4cd14149724f0000db3350033e50041bc22b30103e0392c82c242802c55708f0b03b109555a44e4883e726648b0694ec09a0b208418211b0f90f11310715af5ab1100bb03427a0c30702f95b203503c0150b913610c42804102005c02b2a41f640e02e27250b4644cd14149724f51c3070681720071570ca2460a50ba07c07d02105e52304404a0041f53670000db3350033e51bc22b30103e0392c82c240e4480063593583bc2de1220a50003e514e3d000942755301a1f157400013404b44a24c01f08b0a31d50d72dc2b505d0f01b12451b019d0483f84fc01c0a61060fd1d214200a4d214f4482ad2cf44d0c30702f905e5234f50071570041f52ab1960c22bf02c4271fc24303306e3b343511916e0000db40e8de22b3381f20a732c32e3301b81ba1bc70f1b640c03e4110032c744e07109f1ab03a01f24c44a04b0ae0000db22b0a71b81ba1bc0711b640940b33744d0730ef32614200a1f54d24dd48f1a438a0750000db40e22b3381f20a732c32e3301bc0714153343364480c30702f905e5232ea4f5,
0x14be3f902514f0a51950060003bd4414402403ea11c0e348f2fa08d31f0540b64cf4d112b1a33c946402100022b3350da0a53cf1ef3302180074f54db0c32e80602de3bc0394150c541651e0734be00416513602a0645bc4cd08735d0e805419b0962832a402b0ca10921f00600030530417413403b0d144a41835e2e319d0511153f834c08d45c5a20dc1cb12b1a33144cf4d146402100022b3350da0a53cf1eb2810352ff15f4cd14128019a21d1991e017119b3014640213e700022b3350da0a60ab23803503c0640413a71b65a30634b83f123825d1c004d27c0df28333028108d1563a613740f1010134fd49702e27250b4cd14100022b3350da0a60ab3ce3e703503c3a613740f49702e2724cd1412803e70411e03e80663e93a71b65a308d15610101342800022b3353ed5b47040da0a60714570355b31415b15b05b25190711e51bd0734be00b00e01124d09f1ab03a01f41746606028317200721808d2aa4cf4d04d135d0e80542a402b05c57d00022b3355b47040da0a60710aa42808d2aa4cf4d04d135d0e83514cd57d0131a214100022b3356f85b40da0a740509514d22c55a1d20fd1060a601c4fc3f804819d2e90065c34595af5ab4570330ee06e32416004001d0114c03f45390c30702f905e52345a0094bf0071575b20d50041f542814f08c04f03503c0640150410200ca2bd01a1f15742a41f657d3f927805c02e27240552c0084670004cd14149724f02613610c0000031bc22b3018de14a28e0043357020db44f01f03a1ab07144f0c30702f905e5234f50071570041f524c44a04b1342fd00851b4a00e00000031bc22b8de28e3350db0a71b81ba1b63e014745942109522b55a1b024502c5570f42861611b10f005d2b52dc0d71d500022b3013350db0a707103b18003e2c43e14572fd00813404b44a24c01f03a09f1d50d72dc2b505d0bc09046501a1f13bb00000322b8de28e3350db0a70711471b344f1a90c91ec0f11310ec0b208444e0003da3d81bc4474454532f60741ba0711b62fa3003a23a237839a0003d81bc4450741ba0711b62fa3001b244e131,
0x13e802b2a421805c1e03e80ca35108d1a50d30df2831570070450ec4cd06618514100033522b1ed06f2ff3da4571a913d12d11e42d11f0003000741bb4200f129f1a939a3782250714660003000710741ba1b81b64454532f62fa3e61b240535157d05c0134fd14119b4054cd06a27510115602b0ca2a421801735d3e70210003353da41b0dd22940f05c42015f0290001f47044704040a46f940519246452b55734f0008de5493e74c443b43409514c55a16e1193e456702806a27500c24d0003da0dd22941141b54835d4c443b09514c55a16e1190173e456702852b06a27500c24d08d0f209150e50d42f34a3d305735d3e70ca4fd1414cd19b0003353da22a0da6f87096ff6fb3f105c17f1a20540e51a50f20c61c050a5091054a54345a508d3c900070422a0da6f85b46fb5f63e705c0131011560b43312f802b2a42180007045b46fb5f60dd3c90350e311c48f2fa4cd1410d103b1451be3312f805c04b44a4185393f424e3f92790320f209150e50d42f3d305757d01310115608d34a0003353da22a0da5b47096ff6fb41a5f735d0f20910934bf09d42f27709800a1f505715700040e3da22a0db2380350e311c48f2fa4cd1410d10ea03b44a4185393463f927908d2aa4cf4d04d100902d0c306028335d0e805405c45757d2384050006d83ed3356ff6f85b46fb70470070922b0da3bc3b12e609513322c5261781d20fd02c3601fb0c210e1aa13900040840a4183d503b3a70023ff21f2e012f0000060083d93da14931f3372ce5c60020fb08e0000063ce0083d63d914b2814f50072182a402b0ca10915a0160240092793f902704f0c32e806042759c0394150c541651e0734be0041651360260b906d1c20060000e90f30da0671350a70633f424e08d45c5a218512b1a33154cf4d14640215bd08735d0e80540a903533014128131f4cd05c19b57d23809628300022b3350da0a63cf3a635d0e80540a80872da00022b1f40da0aa0a51ba6f91e931f27900945a5be0072182a401406500416513602a03c0c32e80602de3590962830394150c541651e4cd08735d0e819b073,
0x109f0005a000800201b4b10210ec0b208400715700022b0db0a70712ff3353e50081b34b507c07d2460008de3e50083db0034b107c07d51c00249419d0483f84fc01c06128c07128101a57444e0c34f50071570041f54664202f900022b0db0a73001b62fa3d600614e2923353e53ce28a1b81b24aa07b16c18918e3d81b90003d629228a3e20054945393f44c00800d213610c3f927808d24d0001ed0e05f329e10c1360800d24943b62f908d3aa1cf24829e4be0730ef11600022b3001ed0712fd4a00340f11ec13127a31736e0f53781f82f942b12d00022b3000712f949500e00b0710840b20c90071571100bb0a40041f525013d0114c03f45393f927808d3aa1cf24829e4be0730ef11600022b3001ed0710aa1b82fd49405c1e017102919b2301a91ea22f1e922e2472831013fb02704f3f927808d3ac25f21236e4664782f927500d00033522b3001ed43b48207036e3b84c20602831fa00022b3000752f92f94590001bc59c36e50b09628336e0001bb59c4590714c60160244294c51a93e845709b02d0093931a50d30df2834590c346642000033522b3001ed0700744785393f424e1df25844a4183f927908d4bf0001ed0e06003933931a50d30df2832081d309f3781f842b00022b07406f1ba2f94570240160713b609016312905d41928c0ff11701c41a2500092793f95393f424e1df25844a41808d1a50d30df2831f50040440a400022b1ed07406f1ba2fd3e84573e800022b3001ed1bc06f3351ba2ff45945a0094bf0041f545900022b1ed1bc06f1ba3352ff4474570065c32811354ab1941d91d40ff28c01c41a1660cb0c80b11ab07108501602408403e01f41759901b4570b902613616500445a0092793f953905c1df25844a41801a57400007a3a601e0633f424e08d34a2cd00033522b1ed1bc06f1ba2ff4470da4591500db0063b91a818058702c58f58958858b00201a5743a601e0633f424e01b3ce29d16309005d4190c80b109f0715af0223e94cd2232c33a429c45701f41708d1a50d30df2831570070005a000807a00033522b3001ed1bc06f1ba2ff446,
0x145a0094bf0071570041f500022b1bc1ba06f0db4cf00d4cf25f4b857d0003350aa1eb30022b0713f200b00e01124d3f23a635108d28b4cd1410f531736e4662f90003351f030022b0710da4b84b819b08714f1b41350d41e51bd44c00b00e38e3c24d93a12ea51905c4b757d27745a4660094bf0071570041f54202f90003350aa1eb30022b07143a0db4cf57d2fc0350b64cd1410dc0a80a90003355b54822fc01321d19948228019a2ff15f05c02919b1013fb0d92d70014670004640212301a91ea4951e922e2470c32f90df2830d349724f1414cd00033530022b0db5eb25f0c321236e46625f3ac0df2830d31a500022b0740e128b1cd1dc28b27725308d51e01800e00b0001f46f85b40da7000711b748a08d3ac25f21236e41a01c0611a74664204d10003353ce0da3000710741b61b23f209538053519c18f16756419610441642155a1d22ae10e02c5573f218543758c5670323930350aa0ea03b04203a1ab0714cf48f2fa2dc34b0920ac4191150513e400c24d02852b06a27544a41805c0483f857d0131011560f251550e50d5170ad48a03d56e3910611a74664204bb42f41a08d2531074fd1414cd0003353ce0da3000710741b61b222a4d109514d42155a1d22ae10e02c5573f218548a03d03606f4c553a5670323930350e311c12a1bd1e54cd14115e0810880bc1c60003353000711bc44f0e04804823391f00a522941840c4161ea03903e1b94cf22b1f32863673b200041603903e3e11834c502c0cf0b500018417c18055328c05c17f1a20540e51a50f20c61240be1c01054a54345a50006f85b422a0e125307136a28c0001bc1ba1b61b25921a70f21a75502535510be1c01054a54345a508d34c0000da22a22c7434bb29e0350aa0493f84fc01c06128c5333af17e13610c59745501101d0994aa05c4b757d02e27250b4cd14149724f08d3ac25f21236e4160c518f1670714664200cc00846501a5740000210003353ce3e53d63000710741b81b61b222b4b804f0273f92784104cd1410003350db1f00a54b73ce1d50d72dc2b505d0bc09013404b44a24c01f03a,
0x155e4264002c111811a0003e540f41b03f42439c2be3b102c1805dc3805244264240008de1493d32914062c537a0283e702106a27556700c24d37a0003350dd3d841b2295041a746648a4cd48238e0610c30003350da6f807470043c44e2f61ba1b806e5020710160241312250b30001bc4511ba1b845306f4ff0715af5ab4781312250b30340c32e80c541601124d0734be4660602833df2751074645b22090394153f23934a54173e73ab4900d82354f218918e4940084650210670da0351140811d50fc0e02dc34b4cd1410d103b1340cb16644a4181451be05c0b42a020b12e3312f857d0134821011560003350dd0053d63db14737c07b0082ce37c55912f3b00008de00528e3d914937d07b37d49e0db3d94a20ce00029200528a28e3db3e71474f21140811d50fc0e000600035f5c646416c1b91942dc34b05c3510354cd1410634ab1354940084650212e31d93f424e57d0134821011560000dd3351e81ea0053e24eb0063be2bc33b21f10921e06d59900000614e3e73db3d900437b0950c74c455a02806a2750eb05f00a1651360260b905c3514cd57d0134821011561413e43e702100c24d0000dd3352292c43d837a00201b4e306c24d55301a5740000532750864170ab4190f237a09337b42f51741b4f23f24eb3e702100022a6010dd3356034fe59b4024e30001350a706303556548f2fa5333af24b0410142a42180170b01c33f424e4c50ac41902c18240f0b902613616500a08928c55702806a2750d011b0a103606f0323e43e702100c24d05c3514cd57d0134821011561410006010dd3356033e22294f236729933f1270fe02c55702806a2750d003606f03218211b0a13e400c24d0f237a09337b42f51741b1ce00022a6010dd5486033e44eb14d2ae1aa09236729933f02c55702806a2750d003606f03218211b0a13e400c24d0f237a09337b42f51741b0ad41a00022a6010dd5486033e33f23f90250234db2790090240160710c41310b30343ab49005b1cc11003000416513602a06405c35108d28b4cf51957d1414664200c32f93f20003350aa1eb30022b4d1,
0x13514cd0461c914118842f4a50374be0864170003350dd1463d51ef1c23d63942e900239540200635b3053040008de0041463d53e25191c10350aa05119d1d91943f834c1842153882df1c13af24b0ea03b1340cb1e200600041f56b0213fe46c1c244a41805c3514cd1410634ab13518e1893b03f424e57d0134821011560003350dd00537c4eb1451be0d103b1340cb16644a41805c0134821011560b42a020b12e3312f855e37e3b035e0003350dd0051471c228c2c111a30b3bf2e61384243981223500583bc09a0453a72d240c1670c54160a30b11ab0715af01f4171060ff1a74665b25ab20903941508403e0073c901c41a0c34784283f13ea2a929607b46e49d4650ca37c1350a70630351140811d50fc0e02dc34b0d103b13444a4181451be2a020b12e3312f83f424e4b705c35157d1410134821010602833df1562754cd1071085a00085740cb1660061c23382a75c300120c4670000215040003350dd00528e3b042109514c55a16e11918b0fe02c55708f03606f1c30b04350003d63da41b41103a03e3500350e311c3ea2a929648f2fa4cd14111505119d1b916c3f834c15e0811d51f218a07b00856b35041e0212dc34b05c00f0634ab1350fb08e3f424e57d0134821011560003350dd0053d914b1c20061c221e00014e14c14851c2a74b84785093981434863fd3d707b0081f73b00f30f218703824d18842f0374be37a37d3934a54172ca4160350aa05119d1d91943f834c1411842150ea03b1340cb1e244a4180602833df2754cd1074640212a74b757d05c0134821011561de3882df1c13af24b0003350dd00528e1495045040320003350dd3d860122937a09516d17855a0eb1bb43508928c1805570364261b116309005d41941d0a30b109f42405802d0093934a504a3db37a0212062b00f50715ab1100300041651360260b95bd5024b705c1e01b23513cc28e14106028300d27503941501c41a4d901124d5b25af32801f4171344cd0003350dd6f81493d83d33d53e52917001ed30122b5091b024543506f09535202c55730c36236355a00041b4162c403e2c8,
0x102b0343ab4900d82350af0ce0c306028300d2754280ca1500db2e00021d837c4b72dc34b05c3514cd57d0134821011561410003350dd3d400822b1c111103045a4660090072182a402b0040c30602833df2751074280f218703824d18842f4a54170374be37a2793f902514f0ba0680501651360260b92814644ec0ca2460021d837c13c0065c31742df0001c12e90214b705c3514cd57d1410134821011560003350dd1462e000630530400014e1461485192df03240f10921f2793f902514f0a51430f218703824d3a64b705205c0134821011560d71d52dc34b01a43c18842f4a54170374be0ab2e24423b04190003350dd3d41491c15b402806a2750172182a402b0ca4b100a3e43e700c0f218703824d4632df1020350aa11505119d55355b44214f0253f92793303f834c1c11074640214863fc0f33ab4900d82350af18118842f4a54170374be0501651360260b92e012f0021d837c05c3514cd57d0134821011561410003350dd3d41490083b02da5b04cd05c0e728f3f424e03f0ea44a4180003350dd1ec1e93382df0c40304ff4660090342df4b706028300d27503941501c41a4d901124d1c21c10d500416513602605c3514cd57d0134821011561414fe0003350dd6f870070260360133036a0610c35020003350da6f870007443c44e2f61ba06e2df0355b31415b15b04cd0003351f01ec3381bb1c250210c03941501c41a4d901124d4ff4660602833df1562750095b25af4631e01b20d24cd0344fe39341b0003350dd6f87007386031ed1c107b00846a39437e4011c100201b37c1f70060003053044650213952df3934a54171350a70630351c24cd1410d10ea03b57d3f424e05c01348210115604b13444a4180003350dd1463d52e937a06d2a70e90671e20f25150933a64b757d05c01348210115604b13444a41801a5740000210020cc37c49b50d42f5173aa0864170003350dd3d56013d65182df3da0283e747727500c0172182a401406500a16513656548f2fa0f218703824d3304100632c601a57400000201b49b1c102137c19d0510aa3f834c05c1df44a418,
0x100507414a28e3e62e01a71c257d29e01101d32b03427a01610038e03913b3310b406101c4fc3f804805c02e49724f0d84902190c302d0094bf08d28b3240003351bc2f66cb5d307471070d6fb6d822b27c07108501610005811a2c10094bf0840b22e91100bb04a1182c00041f508d3244661c257d0134821014b429e27c01101d33309c08a0a20283e71900c32e03e90fa07e3c309a2444ea00033503f1803016cb3ed6f80743e63db3e53d91853580f251550e50d42f51706a3fb59e4cd0dd27a08d2534823240003354056f83e643b22a3331f61b556e4cd08d2534822523240003356f80743384462e91f61b556e4cd02208d2534822520453240003356f80747056e06ce06f2e008d28b1570070000dc07444622b2520da3fd46b0060005c32bc4041f707b00837f47133a44900201b4ec3084651922841e32210008de03f5605511c12523fc0da1180ee29942e00b4f545001f0f917b0343ab4900d82350af0ce04a3db0110394151424d23893330070040c34280f218703824d18842f4a50374be3302182a402b1651360260b951c00035812e3d63940864174b757d05c04b1342e944a4180134821010ca1500db2e000201b37c1414660602833df1562754cd1074640211c10003350dd32408f26c14c28c5571bb0c709537a03306e55a5583241604355b40000060043da3d841140c41d40f03e2990d020e29902c4254213b200041d03e03b1802c337a5b401b02806a27501700a3e43e700c24d0008de0dd0045f75f522933037a06d21e2793f902514f0a51220f218703824d3a64b705c3514cd57d01348210115614118842f4a54170374be05301a3bb2e02750003350dd0091c13b109514c29933f55a16e11902c55708f18211b0a13ab4900d82350af0ce3e400c1c33480170f84150ac4190283e702106a2750f218703824d1c118842f4a54170374be0572182a402b0ca1500db2e00021d837c05c3514cd57d0134821011561410003350dd3d40082e91d555302139735e14f0253f92790811140354db0710842250b33421723934a54170094ff4660f608503e0072182a4,
0x114a3ac0544820e513a1a508d2ce5b53240003355d33ec41a22a3370f209115709309d42f2770981f50324bf00022641a22a0db2ce0f251550e50d42f51709452305751f2e915708d2531074644822ce4ec0fa14f07d07c35846607e2e000200146700001b02132400033503f3010040745d33ed33351f00259c00002148b0cc0b901503c13610c0ca0200650351412ea28d1c24cd1b40094bf0c310a05e52304f5b857d2a41f605c02e49724f0253f927808d28b3240003351bc0040745d33d66e070e22b2ce03503c4cd2010640150410200ca2462a41f605c0260b913610c04f5b814f0ba0683f927857d02e49724f08d28b2e91073372ce5c646433300201b0213240003351bc3010040745d300842228e35808d28b44f2e91074640b951c00000201b0213240003351bc30100407400842228e14a3330f251550e50d42f5170945230501f508d2534823240003356f84223d822a2e93c35700003ed5662e02e908e0fb18918e2e027220c4674cd1411075291ea1e92301085a00085740000a20283e702100033503f5603012f62f800527c00f3f44c006c0f251550e50d42f5170324bf05c4b757d02e49724f08d25348227c0400ee13505811a5b72551c10213c032400033503f5603015d36f80743d72e03f44c001101d0c302d0094bf00f05c4b757d02e49724f08d28b3240003356cb5d30747016d822b27c0065c337d0b901503c13610c4f24650010ca0200650352ea28d4661c209c08a0a20283e71071085a000857429e01101d0c302d0580094bf2a41f605c4b757d02e27220c4670004cd14149724f08d28b27c11a5b74493242e03c00400ee1c102100033503f5603012f600507414a28e2e90065c337d0501f54f246500120c4670571570f251550e50d42f5170324bf08d2531071085a000857400002148232400033500514a28e3e741a22a27c0f251550e50d42f5170324bf0dd27a08d25348227c4662724cd14123519d1b93d82a020b12e00605811a5b735850b10746449d46e40346f3382a70003be1f707b00837f33a46502139940432400033503f1803012f66cb,
0x107e2e03ed14126905e52310746400146700002122257d02e37c49724f00033503f22b0db3710715af5ab0351412ea05c4b72ef07036e05e5234cd57d02e37c49724f0003351bc22b0db3010713381b21b41ee1ba35857313500f3f44c001100e00b2c15b730a4093260ef0734dd48f56511a0581000161a75b34cd09c08a0a20283e71074640014670000210900bc05d2b52dc06211406101c4fc3f80490aa05c17d1ad3f927802a03c13610c0094bf0c310a0fa3331420944d21d607e2e03ed14107036e26905e52331d22200033503f22b0db1ef25f4c206028307036e2691fa37135800033503f3ec2220711e51bd0734dd48f56558d58b58c02c1441fc22211805901503c13610c3612440790200650354d12ef4cd08719b33716f08a00d0c34cf2a41f605c02e37c49724f4b705248214206a0283e702125f08d28b3244d23581413bc46609650b28300033503f3ec07437109901d1a94a04954d901129e00022b3000e00712fe1ed33705c17f15514a3ac0544820e51a50f20c61240be1c01054a543421a0282441e45b714450b3e702111a33737c5b532400033503f3ec22a3580f20c61240be1c05a21851054a543421a3a61e032d2d70353b04cd1413713bb0a20283e711822209a2441e435820c4a346402137c05250b4825b532400033503f3ec0743013bc0f20c61240be1c05a20dc1cb1054a543421a50b3a628032c2d75b53240003354053ec0746c340e4106ce1eb37105c15445f1493aa17c3711982fb0f20c61240be1c01054a543421a50b3a621d48d2d75b53240003354053ec0746c340e4106ce1e93bb05c1541ad1493aa0540b60e51a50f20c61240be1c01054a543421a50b3a62ff32e2d75b53240003354053ec0746c340e4106ce1ef3b044b10102919b05c4b757d08a0c34cf46609650b28308d32428b0003353ec0746c340e6ce0aa22b3a605250b27248203531d4cd14131c31b2910003355d237c02919b1014b408a0a20280c34cf0e236e46605c02e49724f4b708d28b33711a5b714450b3e702132412333300033503f1803010040745d335805c17f155,
0x106c00f1354940084650014675b537137b01b0000210dd27a0571570501f50f251550e50d42f5173b005c4b757d02e37c49724f08d32400033522a0e027c1d50fc0e00020cc39735e0065c301a5740001a81800210d72dc2b50ac1610f402c3b109514d4c455a1d20fd10e1aa1390924fc3f804819d3333a627c43522255728b01715700a1f50324bf05c4b757d02e37c49724f08d32400033522a0e02293b02e929e00c2990cc0fb0171570a127a00a1f528b0410200ca10915a0060da2a41f60150b906d2a70000e90f306727c46402113610c05c02e37c49724f4b708d32405248200033522a0e02293cf3a64b757d05c02e37c49724f04819d3f84fc0ad0003350db2273e337114b1604e93d243522255728b0171570324bf00a1f53f400f13505c4b757d02e37c49724f08d3240003350e02293d727c02c08f0b003606f0cf0b508900018441140f41b0392220822350af0ce0065c328131f1cc0350650200ca51f0b90152e913610c2a41f64cd14127c0020cc04f08c14f22249400846501a5740000213f927849021905c4b757d02e37c49724f08d3240003350e03ce2293e23d633303503c4cd1410640003351f01ec1e85bf2e90060005c313c2460211810af23508225a4902190db1500ca02005c08010213610c0140412a41f60003350db0080031e927c03503c4cd1410640150b913610c04102005c02b0ca2a41f629e00c2994b151c0000680ba07c07d00201b0210171570a127a00a1f528b57d02e37c49724f08d3240003350e00082290043e52220925305782d64fc3f80480000db0a730106f33922970d1fa56e2a521907417b0f920f27c59901b0571572e90c35293852322632333870fa08a0a20283e71423921d63ed1412693df0e81a205c4b757d02e37c49724f3d14cd53e0dd27a0f251550e50d42f51709407e2e052308d2531074640014670000212224821fa32400033503f28b08d25f37132400033503f22b1fa1fa28b00022b0e125f0355b15b05b24cd3581312250f10f920f27c23223333303427a25f09c08a0a20283e70c307036e10a0fa1420944d21d6,
0x107021235e5c813028b03d0480350aa1150493f84fc01c37105c4104cd14135901a28208e06818a16c5c657d02e37c49724f08d25f3333240003353ce14b0711ba19d2460020051b916c5c619d2d613c01a2820210ca1722523243a506133336f0003353ce14b0711ba44e3711d50114c03f400f1352810050b90152e913610c05d2b52dc0621140352ea4662ef05c4104cd35901a28208e06818a16c5c614157d02e37c49724f08d25f3243333a50610003353ce14b0711ba44e33836f36f36e00042359c35e1a700b00e0900bc0610c34cf46608d25f33332400033544244c44e1ba0741d51a700b00e0900bc05d2b52dc0d71d51f206101c4fc3f804819d1b905c0270c307036e05e52345a5bd0093930071570041f55b24cd0d401129e1350fb00201b0210ba14f5b804f0800d213610c3f927808d25f33332400033500851b52866966b1ed3591ab03a01f24c44a04b1341742df0da35833716f08a2e957d2ef4cd0870f51794f43310b42a042759c0c345a46606000d3fb1010094bf0071570041f503c0150b906d2a70000e90672de23546402113610c0961071a205c02e37c49724f08d25f33332405448228300033522847127c04f08c14f0a512200608e1753f92782e957d2ef0600962834cd08700d3fb1010150b906d2a700027c0114c03f400f1352354640211071a213610c05c02e37c49724f08d25f3333240544820003354713d72de0350650200ca10921f2a41f61412ea0c345a4660094bf0071570041f52ef0600962834cd08700d3fb10104f08c14f0a51434640211071a23f927805c05448257d02e37c49724f08d25f3333240003354711492354dd0732e803913b3310b42a02de3590c517e3af1de38823f43e0c345a4660094bf0071570041f548f56513610c0351411cc08223533b3be49021905c0544822ef06000d3fb10109601a43d2834cd0d41350670e904f5b814f0a519502e49724f3f927808d25f3333241230014445c302137c00033547144214d27c05c17f15537c14a3ac0544820e51a50f20c61240be1c01054a54345a527c00033522a3333f44c0,
0x157d02e37c49724f08d25f3333245b24cd10701a57400002114f0003353ce0ca24c01f32844a04b1340cb1410005c337146459901b0210ca1720071570b90d50041f505c4b757d02e37c49724f08d25f33332400033500833910724c01f32844a04b1340cb1415c33715990050ca17225206028309c1070b90d50041f513501a57400002105c4b757d02e37c49724f08d25f3333240003353ce1ba14f4b54aa05c0275a90990b801d01129e3374782f91d500500814f5b804f0800d213610c3f927808d25f33332446501a5740000215af4cd36f0003353ce1ba3381350b951c44f07c07d14f5b80020050cb1415c301a57400002137113404b44a24c01f03a1352c60630c307036e05e5234cf5bd4cd05c0800d213610c02704f36f3f927808d25f3333240003353ce1ba3383011d50061e216600014e14c14a51814108d25f35833309f1ab3240003351bc1ba0713381ee3015841351b01f30f40955da02c35928255719d20621003913b3310b42a020b12e03606f4c51b10fc0e055a18b0fe0581000164353a72d22b10c517e3af1de38849a46807b37f33a4f20a308b01f24c44a04b1341061a91160ef0734dd48f56548142c1a70900bc0614800f01d44940084650a60cb1660065c337137d18918e13500f3f44c00111d505d2b52dc06211401c4fc3f80490aa5990050ca0200650352ea0c345a4660094bf0071570041f52a41f60b90152e92ef07035e5c813028b05e52313610c05c4104cd14157d02e37c49724f08d25f33332401a5740000210003353ce1ba3381ec36f1d22ae10e0954214c300003e4180392c42c817f35902c1fc39e29810e2ae14d0001843d93e341803918218040e2c92824a44730951d155a0eb05f15b28c55708900003e3d14060392c418040f19d0c319d45a46607035e5c813028b05e5230094bf0071570041f51c257d02e37c49724f08d25f33332435901a28208e06818a16c5c636f0003353ce14b3713a105c4104cd35908e06818a16c5c614157d02e37c49724f0d413528100501a2820b90d50041f508d25f3243330003353ce14b33936f28d466,
0x123a2fa48f56510102905c02a03c0354ce12019b4451c21361350e60754d552110715f17119a19914f0003cf3380096f91ec1f01d54770e60754d552110715f17119a51550d50e5173fb08d56915531b35155d10102905c2da09628351921d1990003cf3386f91f022a1e91c247751550d50e5170775433af53323923a3fb4bb3f804911510102905c02a0641361350003cf6f94050aa22a22c1eb19b47751550d50e51727508d07739023b23c4bb10c0003cf40522a22c7381351cc05b4903ab0340b31310ca0300350650142a42180074f51350c357b0041651361343af24b48f2fa1c405c02910115634206000d27508d25f0210962834ce1204450e607517119a19910715f0003cf3380096f91ec1f022b14f0355655330001f40aa1f21ec1f04744801e847b1340710c41100001ba1bc1b61b25890ca47d09e55a56717634f4354242e40032221901340400ca5800531b311c0e309a04a1a90a404442b42c42a0b900d2754a700416513656548f2fa0450072182a40140650351204db5a605a0253f92790090240160c32ed36501f41700e00b51e4ce05c4450e602910115608d25f02107517119a19910715f0003cf3380096f91ec1f022b1b71354231180ee4350c116014b1f91070962831443e70003cf4051f036a2262fe40c40f3d78de1342ad5282403bd0060e90f30da1f910709628314443542459c43f0670c13e70030cc0003cf0094051f036a22641441b2fe40f3d60ca00600007a0e915a21f1090ec0da0670b80003cf00943a6ca4456cf2ff0b942c1a91160ef0734dd48f56513610c4954800f016f0a208a00d3fb1010291a70900bc05d2b52dc06211406101c4fc3f80490aa0352ea2ef05c4104ce1204450c307036e05e52345a1c40e607517119a19910715f0094bf0071570041f50962830003cf3386f91ec1f022b0db0210150b906d2a70e90672de2352e929e00c3da01b1085a00082a628b06a01715700a1f527c2ef06000d3fb10102919b0962834cd1ee05e5232d700146700046402113610c05c02e37c49724f4b708d25f3333240520ca4820003351071c2,
0x147d55a33c1764350c12901204450001ba3383374051f05bd5ca1b85481843d83d53d33e622b44245147b03e23800b00e44d05c0273f92780c323536e4cf0001ba3370aa1bc5ca1b822b44240b4090db21a29921a00c29e0a127a42423813a4770323930f251550e50d5171e623923a1355a20a91851c20003cf4051ed0063ec0043e53d83da22a2c607e57014409452313a4772a03e700c29e0f251550e50d5171e623923a1352c65a20a91851c20003cf3374051f21f01ed1b88de3ec3d72c945c57c00022c22a3643680e11e61c120f1730d84903ab0344ff00939305c3514ce0ee2a00434ab0634453f424e08d25f4cf0960c323536e1c42831e60c13e70003cf3374051f21f01ed1b88de2263d722b2c634e29717614b16033c4350c10004055483d740c03e2a04c206028307025f00059d22b07523502c3544722fe3214322974d83221af43516014b1f95801070962831443e70403370b801d01129e25f0003cf1f01ed8de0382263d722b0711e60840b20c900715739a0041f500b00e22a4950114c03f401e03106727c06d04d23516f0a208a0c306000d3fb4cf5bf51909628347d55a33c17643507e5701441d62490c13e70e607557656f4c910757a05c12c49724f08d25f1561011e73010521e61231c20014670000100003cf3380096f91f128b2a70e90f300014e51c51b27c07926c14c08f02c03306e04300f0cf0b51bb0c705901513610c02006610915a00612112f0da06703101e3f44c001122a4951160ef0734dd48f11d37224020200009e1b82292a41f60000093371f118422b0db0710a72fe30003b2c95be23509901d1a94d90000712fe3002f82fc44222a0061213bd44144000014e51d52320205c07f2f20006f90aa5b54701e719b0e60754d552110715f17119a1990003386f93ec5d222622a1e62755b50530003cf3ec2271c247750b51550d50e5171a514f4450003374053ec5d222a22c22619b2f20ed2c905250b03531d51912031c31b2911013fb05c33413a0f220222a1e61e70003370aa3ec5d222a22c2265eb14f3fb47751550d50e51708d07754b239,
0x14ca0001ec47b48948f47032f23a25a08248c05c0354c751913e52d56f0001ec48932f0a40aa1590130a825103554d15957f52a4c90001ec47032d2392fc21d2800b60131351404cc0751070003383361ec0db47033032e32c2380355550640151ed13610c0410202342a41f605c41051914057a0001ec0db3330aa1351a95a72d02b142c0710f517916718f3352364b648428e29a21026712b2f348307554854753c0ed10731505c02704f3f916f0a208a0c306059e3fb4ff1c419e2780962835af2a521908d27547751550d50e51725356e5190800d21361355a20a91850003cf3386f840522a1ed1d500a42426a3070323932a034f00c29e1f508d2754770f251550e50d5171e623923a1350e607517119a19910715f21a09628306743f19007a5a20a91851d528b04c0002380003cf3380096f91373fb00d08a0a23370c323536e4cf5bd10102905c02704f3f927808d1370e607554753c10715f0635af5191e017100939325f0001ba3386f91f01ed3d71842fe22b21a17320f2841e32210ee2a034f0434ab0d84903ab0344ff1c40c306028357b00d27505c44501e3f424e0001ba3383374051f05bd1b83d718422b4510dd13709b02d0c357b1a90a41d34d927d00d27504a2d521605c1e01530d21373db03941523536e1c400416508d10c21a09628306304f5a21851443e71742df23f30333b2bc01129e00939325f2c601b20c59c06d27c10915a0060e90f30da0672c91120e60a95af4ce07517119a19910715f1d528b3ad0014670003cf3380096f914e23808a0a23a22520041f503427a4d900b00e09901d44b42405a5b83f927810102905c0d91d607e5704974362394d023a0c323536e4cf1c428308d25f1761204452380e607517119a19910715f1360001ba3386f91f05bd5ca1b822c5483ec1843e53d83d53d33da3e622b44245173921a1184230ee0434ab3f424e05902605c3515190003370aa1f21f05bd18447b03f0dd17617320e2610d028c03306e0434ab3f424e1bb0c70590260d84903ab0344ff0c323536e57b00d27505c35108d25f21a1c42831781334a6380,
0x12e92ea51905c0c323536e4cf0750003cf3381bc33622b0db0aa0a430103554d4c90001f41f21e81ec1ea32d2f21a700b00e01129e25f0900bc05d2b52dc0d73eb06101c4fc3f804838c13e53c54854705c02704f3f92780c323536e4cf0001ba3381bc33622b0db0aa1ed2e94f50072182a402b2345aa0041651360261ed13e53c54854705c01e0632dd0c324708a0a214206a4d255d19113f10115600d2753f424e0960750003cf33840533622b0dd2de13e4c84c755503510705c3510300041651361343af24b48f2fa3422471c40750522a055d19113f2391011560003cf3381bc33622b0dd06f1ec2dd0b31310ca4db13f0343ab49005b1cc0001ba3381bc22b0dd06f0a55891eb1075c71070003ce1f10a64712d73b41070002261f01bc8de03e4471b636a4452fa1ba3da0743d53d840a4102c93741070001841bc2268de44736a3da1b60740711f02fa1ba4101b32c652110700036e33022a33832c32e3322834331070001f10ab1f91f910700036a1842261ba1f08de2fe2c806006028300043a07524724728300007143b6c20df0df28300043b06f1c41c42830004051bd0960962830003cf1bb07507510700033632c33833032e33213e07513e56f10757a0350b60dc0a80003383361f41f21ec32c5b52a02fc0a80a90dc0b601302f0003361f44700ab19119151900022b1f513f51917f42f56e4d51d513f0003386f83cf40522a28b47751550d50e51727508d1e623b23c4bb0003cf40522a0da22c1d528b0a205c01313e0252663f916f08a0c306059e45a1c419e2781b51f61f056e4cb2380ed23a13610c49021949724f2391d51013fb47742f27709115709d0934bf0981f50962830003cf3386f840522a0db13f1ec0f11312a52dd34953d1a95904394290715ae5a65970354c813f2845764cb0001ba3381bc1ec33136f0740713000a72fe28b1a91160ef2db3f74ba4893d037843a0714dc4db4cb0f517929a21026712b2f33e33140001ba3381bc33136f0740713000a72fe1eb2840350b64cb13f0dc0a85760001ec3315b513e2fc21d2390dc0131590263294c713e,
0x10591730d84903ab0344ff0093935af13e53c5471ed0261a654805c01e01f41728f0750a923536e5bd13f4d901129e03941501c41a4ab0631e131b1373f424e08d25f0003cf33800922b1ed0da31d09509e1d155a0eb05f4353a72d240c1670a31060ff1a71d80035671761903070532750434ab3f424e0581a909b2af0b11ab0710750003cf00940436a0aa1f25bd1bc1b81f02f60dd43e44044e06f2f82fc6d947b1b633740f41d1b231c02c0d011b03606f0cf0b50894350282411af0601443e70750003cf40436a1f022640f41d2fe41b8de3072df00007a1221430a51701740c80000096d96c82ff2af1a748a38e0610c30001ba6f81f45b41bc0742f60da43c44e70006e28f42717000007a3dc2b00f50ca0160240300394151a93e84572471c409b02d4d901124d04a2d52160d213e53c54723402b2a421800745a5bd13f00939325f0440041651360001ba33800922b1ed3300dd0a547a06f1a608d25f24f49702e2911561010130a91a60003cf40422b0ab1e10351c91df44a41813f0bd01310115620028f0e73f424e08d25f28b1f90003cf40422b0ab1ec1a628c1e34384665c02af1a942b42c42a0581ae1000164235571ba15d0e73f44c001100e00b30716f08a0c324700d3fb1010133761a61030041f50071570750094bf4351e11514e018602e49724f0351ad17d3f927813f1cb1642a41f610208013610c1f90003cf22b0ab1ec0db28b5c058302c0cd58858b1a90c91ec0f113103427a42909a2591642a41f60b208428b0071570c34cf4662af4351515705571e118602e49724f0001ba22b0ab0db1f30742fe1b630742328c30b40a3183a83f84fc01c0611a70cd1ba15d0e73f44c001122a04a10308013610c0bb0ca37839a0041f50c34cf4664351515705571e118602e49724f0001ba22b0ab0db1f30742fe1b61b228b08a0a21423ae4d202f00d3fb10119113f3070c323536e4cf09607508d25f2de0ed28b0003cf3386f840531b2a04c90524105192e907555d30109608d25f2de0ed28b0003cf3386f84050aa3070354c813e1594902191350522a02f255d2ef,
0x146700001049724f08d25f13b13e4c957656f57a0003cf33800922b3000711f134e00d57b27500033822b0713370dd13b03159c4273ca10b33113b0391790f501e3f44c001122a4950c90b208434e07516f08a00d3fb10107f05205c12c12300146700001049724f0003cf00922b0aa3000711f11b84454470db3170060000100e92bb2e30a00493f84fc01c0611a70f30da06703101e3f44c001122a49539a4662f93170001ba00922b3000711f11b84450db0a72fe1b234e5c42890001ba1bc1b658731d24020227c00001006703101e3f44c001100e00b37211d48f4dd0730ef1161a942b42c2f942a00000922b3000711f10db0a72fe1b73170611a70f531736e01c41a08d25f31d0001ba33822b0aa1ec1bc0711f01e81b633c1a70900bc05d2b52dc06211406101c4fc3f80490aa0352ea05c41051955d0001ba33822b0aa1ec1bc0711f01e81b60db31d10915a0060e90f30da3a206d27c00007a0670b83370071570041f503427a4d900b00e09901d0c323536e4cf34e5af0520a901129e25f05a5b82e90755bd13f05c1e131b13702704f3f927831d0003cf33800922b1ed0d30530d30df18c33c5800041f500715703427a31c0c323536e4cf0752c90003cf00940422b1bc1b81f04420db33741b0a730134e34f19202800000940403f2c92c909b26217a1742df06d2a735017508e10915a00600009e1951431220a51270fe32407500b00e55a56743533304001d0003cf00940436a1bc1b81f044244544745307141b30122640a03e33c1af2413215570003cf40440c40a03e03b33324c01f08b0a344a04b0ae00022b0db3370710a730140b31c0b209a11916e0954480840ca0bb04a31c0001ba1bc1b84454474530711b63012c82c02c403932403306e1a600040c1842c803e40a03b3210954480eb05f0001ba1bc1b84454530711b63012c82c02c440f03931c36716d17802c1fb2bf0c20001842c803e40a18003b1a616d1780a343522209509e55a55807902b2a421800703e0845671761903070532750430581a909b2af0b109f31c58055d0520c54164573e802d016024,
0x155d0642da07513f08002a0d33540003cf33800922b0dd47b0a536f1d105f3f50002c040f3ec42341b03935a2a719514300051c14e5283585b407902b2a42180074f54353330a30b109f0ca07547403001f4170003cf40403e22b3010dd0a533700640f06f00440c4451b63174355b401b1085a00082a607902b4752062b00f50ca0300394152652153cc23f35a3af24b0430a70310670da00612115a1090660142a42180074f53172b62471c407512f3f424e1b311c3722402020000101b82292162d504a04400416513648f2fa05c1f907f0521011565572c90003cf00940422b3010dd4421f133706f47a34e03642618d0810b72e23060061952dc34b41d2292162d519d2641be3ca4273312f84353330ae03b0461742df0000101221430a504702744a4185672c90403a300b05a0253f927900902401605c1f907f05210115604a0440041651360003cf00940422b3010dd4421f133706f47a1b73171360260591eb16500404400022b3010dd3370a506f6cc0b90a51952a721f1090660142a42180070450c906d04d02a1361650040440a40470273f92790090240161a709016312905d4190ff1171a94570b931b13713e4c957656f57a4d951e13f38610a05e34d49712c12300146700001001c41a05c1f907f05210115608d25f4cf4660750c32f931734e0003cf33800922b3003540074f542c51d37905a0252130e613602a04d06d2a72182a401406610915a0060000101951431220a50470273f927908d25f4cf21b00902d09b0001ba00940422b07406f3371f10a52fb0b90b91c44a700b0451a90a404445742c4f50072182a401406503510703005c3510041651361340d33af24b48f2fa34255d1e131b1374d951e08d25f4cf4660750c32f931713f0003cf33800922b3001f034e2a71951430a51701000160094bf20200007a2403de1a91160ef0734dd48f11d0e30354db05c41008d25f51e00e00b49542c42a33c0d34663422f907513f55d1e131b13734e0003cf33800922b30007131700d08a16f1a93b64953b54c63170041f52522f93fb10107f05205c1f912c123001,
0x13cf3380091f134e02b0793d42a421833005c2414ce0003cf8de0aa3371f20042295f50dd31702605913616505c2414ce08d1f500a0003cf0aa3371f20e022940e0d308c05a5673240c40bb04a0041f500715703427a00b00e3813a055a0470a535806d04d01505935a1d624943533304001d0d331c0c323536e4cf5bf13f0753542c931b13713e4c957656f57a13610c3f927805c1f912c12300146700001031749724f08d25f34e0003cf33800922b36f0063b91a818002c5573b10953813a00eb0cf0b50891220a50475b805a3f500146700001055a1d105f00000903e0aa4871f133742303940f35a35a55a05901504d06d27c06703101e13610c1d624905810001631d16214e0094bf43533304300f3f44c001131c13e4c957656f57a0c323536e4cf5bf13f07505c1f912c12300146700001031749724f08d25f34e3542c931b1370003cf33800922b4430d304333331c4352225572c90790200652a41f605901503c0352ea13610c05810001635400f3f44c001100e00b33c2ef0c323536e45a0094bf0071570041f507505c3012a041008d25f34e13f0d355d1e131b1370003cf33800922b1f03170355be5bc5bb0003381f41f21ec1f01bd2a000b00e01124d33c0c32dd2b63540d334224700d27507555d19131713f1011562a00003cf33800922b0dd34e22c0fd0de0510aa3f834c4f155a5580404a700b4f551e4352225572c909a04504a0b905a0253f927900945a0072182a40140650351072b63540300041651361340d33af24b48f2fa3422a00750c324700d27513b05c2414ce1201e10ed1370003cf33800922b0dd33731734e31b13735401124d0c324700d27513b13e4c957656f57a36f05c24113f55d1f90003cf33800922b0dd1f12a007f0523511011560003cf1f41f20dd0a72410951af24122c1d20fd1060ff1a72b62562ee1eb31701b1085a00082a601602401c41a43535a55a0590260fa10a05e34d49712c1230014675672c931b1370430a703106727c3f424e05802d0092793f90270470a535806d04d0000100c324700d27513b2a023910115605203503c,
0x128031b13742f2771f53f92780d336f34e14f0003cf3380090db10f09509e4c455a55820c01756700c0f20911570384c009d0981f52ce04c00046700110f2c931e4910003cf00940422a22c0db73728038e26712b2f33e33142d316231d3f33f400f1b20714dc4db59828416f08a1ef0e80c307036e1b724f45a19e2781b51f61f056e0354c82381594902192391a213728005c02a13610c1022a051955d0d336f14f0d234e0750003cf3380090db5be2830350b60dc0a80a90001f01f41f25be5b52800351ad17d3f927802f1cb1642a41f61020d208013610c08d17f15610119130000033822a1f03360ab0d308010320c13610c08d17f1561010130bd2830ed13734e4d556e4ce36f0d30003cf33800933714f0351020d208013610c4bb3f83a81e04ce2803292ff1ed2d514f0003cf00940422a1f033722c0ab1f228303550345d0001f01f41f21ea1ee5c91e02fc01310115621d4881e05370592000e73f424e1c91df44a41808d17f20c4ce0003cf00940422a33722c0ab1f240e14f4d556e5192830ed13736f34e1200003cf3380093370aa0d305327508d0f251550e50d5170d31e623b23c4bb20c14f00000940422a1f033722c3cf0aa1f228300046700150627704c0f20911570934bf09d09800a1f50003cf00940422a22c40e0db20c5584f155a4c404300f05c4105195393f43d22773f92784352225570170f20911570934bf09d0981f52ce13a2c909e04c0004670012830003cf00940422a1f033722c0aa1f240f14f3f902505a05c2415192790325670954c455a0eb05f3e434f55700c24d08d0f251550e50d5171e623b23c4bb0003cf03e22a33722c0aa1f240f2c82260da13a31700339b32050608d1a513a14f2c920c4a30003cf00940422a1f033722c0aa1f240f3ec28300f0433da39b01715750605c4105195393f410f2771f53f92780003cf40403e22a1f03370aa1f240f3ec0040db14f00f04347f01b4c40171573f410f0283e705c12c49724f08d3171085a00082a63200d355d50631b1371a514f13e1f91234d52835764c956f57a1c200146700001036f000,
0x12770c323536e45a5bd13f0094bf0071570041f507a0210750104642840d314f06403c13a0003cf3380db15923536e2a034203551955d0001ba3381f022b0aa1ea1ee1ec0214352220790200652a41f605901505810001632104300f3f44c001100e00b09e02834f19031b02131c3011a91160ef0734dd48f5650352ea05c02a13610c42b42c42a33c0c323536e45a2a013f55d28b0d20094bf0071570041f514f07501010207a4642840003cf3380db5be13a02e29128b49724f0003cf22b0db0ab0d327239b0033001ae2ce04c46428417d3f927802e49724f0d310f13a0003cf33822a14f2f225152a13e1371b200f05c15949021941051955d0101355393f43d22774354242e40032221900172ce09e00a0f20911570934bf09d0981f504c4642843f92780d310f0003cf33822a0aa13a4f155a06a3344c455800a1f50430171570003cf0db22903e03b0a770033713751917f42f56e4d500033822a22d10f1e01f930031809241a0f251550e50d51704c4642842000e73f424e1c91df44a41808d17f3a83f84bb10f0003cf33822a0da22c0d30d81735122800f251550e50d51704c4903ab3f23930d334f19040200346428405c24151955d08d1e623b23c4bb0003cf33822a0da22c0aa10f13e4c84c755503528313a0281d509e3f823910115608900a1651361343af24b48f2fa3e434f19000c24d0f251550e50d51704c2da07505c24151955d08d1e623b23c4bb0104642840003cf33822a0da22c0aa1ec0d313e4c84c75550352833f823910115608900a1651361343af24b48f2fa3e434f00c24d2da0752805572c931b13705c24155d0f251550e50d51705327508d1e623b23c4bb4d556e5190d314f36f10f34e0003cf33800928406f03602c0d011b0a13ab49005b1cc0cf0b50322793f902526613e52d38c0511153e434f00c24d0003381843360aa4840dd0a522932c5531eb2832220172182a402b23400a1651360261ed13e53c5485470323933e434f00c24d0003381843360aa0e00dd0a52291ed2801b200f05c13e25103503c06428315949021941051955d1355393f4,
0x12a006215e03503c14f55d29106429e5a506c2812a62dc2b50ab1f218a5c61590065c30014672035231e21662a037b01b00004c0dd27a0571570501f50003380db0a72275bf2c92df4f200846501a57415937d18918e06c29e03503c14f55d2910640ea03f44a24c0860cb2a65a537b01b04c35b0dd27a0571570501f50003380db0a72275bf5192a02dc2b50ab0620b73ce2a00005a00080008de0db0a72270051f12a644a24c08603f0460000db0a72271f13d52a022201715700a1f50324bf0000db18403922919a22201700a0f20911570934bf09d42f2770981f52ce0000db18422a0392261991a24fd55d14f28405c2912130003386f847117113e0e619917119a15f0003384046f921a1125c821a27250b02e49724f08d28b1561010132572843000003380ab29117f25f0000ab0e128b27250b28414f1860003384235d221a3005190003381f514f2de4451e121a08d25f14f1590003cf33828422c0fd0de0510aa3f834c43522219009509e55a55809a0455674242e404a0404a700b1a90a404445742c4f54d907a05a0253f927900945a0072182a40140650351070300041651361343af24b48f2fa2da05c2412dd0c32e823536e2a055d0104990034642840750394150c541651e5190734be08d25f15914f2910003cf3380aa21a22207904a0b943532104313e23402b2a421800703e08428b1d853c5475480580d84903ab0344ff05c24155d09e02834f31b0a30b12515af01602401f4171a93e845709b02d00939328f21a0750520cc0031900a923536e5bd51903941501c41a4ab0633f424e08d1594d901129e25f14f07a4642840003cf3380aa1ed29113a17305913e1ed0261361650040300ca4353a72d240c1670710c54160a30b125101f4171060ff1a72b62471c401c41a0001ba3381843d522b0dd06f0a532c32e1b833003e1b630141b7111b228b07109f1ab0001ba1bc1b81b658425102c0d011b03606f0cf0b508900018441b41d40f03913a4353245af03427a5ac55a56705a5b832104001d01129e09e02834f31b21a0cc00319031c2e905c02704f3f9278337,
0x104b0ae22a0b801d49531c0c34cf4660000db0a722b0744473373d740b4421ba2e90b20c908439a00b00e22a0b849504001d0c345a4660094bf0041f52c90114c03f400f0430000db0a722b0744473373d740d2de0404a70e14200000743d740d4421bb2c91a700b00e09f03a0610c345a46600007444744545144244e4401ba2a03673b202c1a803306e35614b1605570008de03e03b3d714b40c28e2e95b213f2910003380db22b1bc3361ed2362a056e24759e14f0e83001590f20911570934bf09d10f0981f54351995572032371712360003380db03e6f832e0a722a26723953c00047032d23723a54713610c49021900048f0db47032f12b02c59d01703306e00c4c046d0024a100146700000350b00515912b4c85765482913d22dd00a3f400f1b24351995570f20911570934bf09d10f0982032771f50003380db03e0a722a33123603514f55d2910d10ea03f44a24c06b1781332f21590003380db0a722903b1ee1f01ec2c93d600512b1a95a72d02b13352364b648428e42c29a21026712b2f34833155a85aa2515af03a2a323757e53613e2580c345a46619e2781b51f61f010c5b214f2380003380db4700a736f07433632c32e3302a04a100146700000350b0053212f22a02de43402c5571fb03306e2ff00a1f52bf0c22c90003ce0db03e0a722903b3373003f44e900f0430000a722940f33740d2ff0060005c30030cc06708e0fb1e21660cb0003ce3d43d60052f214b16032104300f3f42dd5570000e003e0a722940f03b33740a3d72de14b1604e93d20000e003e22940f03b3d77372dd44a24c06b04b0ae0000db0a722933740b2c900f0433215573f43d21331780000e003e0a722940f03b3373d540a2a01150493f84fc0ad1b916c03556548f4dd25e2a92965c61592a037b01b00004c0dd27a05715713610c14f55d2911020d22290501f52c90003380db0a72272032df0e00fc0ab2b52dc0621141941d90ad4fc3f80490aa03514f55d2910d103f44a24c0860cb1020d22292c937b01b0dd27a0571570501f51415c300146700004c2035230003380db0a722714a,
0x118418018254e3041a70900bc05d2b52dc0d718d16128606101c4fc3f80480de1391aa0000db0a722b1bc03b3371ba0711b61832210ec51f00200146700000350b00544e0990b208525122a49504001d39a00b00e09f03a01f24c44a04b0ae1a61d02de19f3015572e90041f50c34cf4660114c03f400f0430003ce0db03e0a722b07444703b3370041ba40d1e302c1e32212540001841805513010b20ec59b0050b859f0cd08507100b00e58943704001d4660003ce0744474450041ba07140d4421812e90715af00b00e58943704001d1a60ae04b44a24c01f08b0c80605805570462582e901129e25f0c345a0094bf0041f54665b24ce31518918e1410005c308e0fb30449400846500300501a0c02f23011592030003380db03e0a722b07444703b3370052f31331781a65572f330503306e0008de0db03e0a722622b07444703b3373e33d540c3041a91170a649542c1a709f03a06101c4fc3f80490a00605802070c808b01f24c44a04b0ae31c1a65573040c34cf46603306e0008de0db03e0a722622b07444703b3373e33d540c1ba30542c1a91170a64952070c808b31c1a746609f03a01f24c44a04b0ae17813306101c4fc3f80480de0fd14d0000db0a722b07403b3373e33d51ba0712c930400630530437d4505713822f30041f54f20084653ad35b3950f603e2260b303427a0c301d0404203140114c03f400f0430003380db0a722b0744473370053e33d528e5191ec40d3152a00041f50094bf01c4fc3f80490a001f24c44a03f04633c2ef13f29100b00e0c34cf4660003380db0a722b0744473e33d51ec4421ba3142a00041f50094bf01c4fc3f80480de0fd14d01f24c44a04b0ae2f31781330000db0a722b07444703b3373e33d54422c92e903101e3f44c00112e90605800c808b01f24c44a04b0ae0c345a4660094bf0041f52f31a655703306e0cb1410005c301a0c028e00300514b1602de0003ce0db03e0a722622b07444703b3370053d730101f0b10a31c50c331c42024c44a04b0ae0000db0a722b07433740b3d51bb2f339a0041f500b00e09f03a01f24c44a,
0x131b1aa2ae14d3041771330001840391803e33d540a4182c931524c01f08b0c844a03f0463ce3172ea13f00007a1d715933c2910003380db0a722b1bc1ba1e80710051b62ff1ec30544a24c01f03a2513b51a92d316231d03f0462f215903101e3f44c001122a49533c29133725f0003380db0a722b1bc1ba1e80710051b62fc3002fe2fd0840b20c939a2500000744474451ba0711b62fd2f324c01f08b0c844a03f0463ce3172ea00007a0cd1d715933c2915af07158943728d46613f0003380db0a722b0741ba0710051b630018123803555d2915b15b013f11f4c85762382364662370003380db47032e0a722b0744473361e32ea13f0c34cf4660212910003380db0a722b0744471ec1ee1f01ba11f51f00200146700001250b0051592f31110300041f50f603e0c35b94200355b31202915b15b05b24ce11f0003380db03e0a722b07444703b3371ab0de13910e02c18031b0065c30680ba2fd00846507c07d0483f84fc01c0a61d45530c83172ef2ea4ce29129e25f0111701000160094bf1a91ab42c2210041f54ec00200146700000350b00530549503a20708b01f24c44a04b0ae31c0c230455703306e1e31592f33150c34cf4660003380db03e0a722b07444703b3371ba11f02111f23536e21c0b72911140622dc2b505d0f029d0003380db0a722b1e80711ea1ec2ff3e13173f84fc01c0a61d40480de0fd14d55309e2af3e14793170003ce0db0a722b03b3370030712ff3d43e52c931b2dc2b505d0f029d0d718d24522b0000db0a722b03b3370712ff2c93e131702c0f416118d0d72dc2b505d0f012910e1390de0483f84fc01c0a61170000db1840a722b03b3370711801822fd1ab1a939a3b50711ab29b1625c446609f0000744453d61ba0714433002f85842f61b62214fc01c0a610658d2213f80480de1391aa0000db0a722b1bc03b3371ba0711833150ec51f00200146700000350b00544e09901d0b208525122a49531c39a0041f509f03a01f24c44a04b0ae0c230422100b00e0c34cf4660003ce0db1840a722b07444703b3370041ba18044230502c1fb2bf000,
0x13380db0a722b0744471ba0052f62f82fa1ec5bc3003d42382f21590c838231c0b814e1ba3012ae55731b4351ab2f30041f50c34cf4663200003380db03e0a722b0744473371ba0051b62250b209a0b01c330417713306058020304625800300515931c0840ca0bb04a13a05a08c04f3f92780f90f131e5af23816214e1ba30131d2252ef4ce29103427a0041f50c34cf2b60003380db1840a722b0744473370391ba0051b63011802fe2ae0bc1c625103a01f24c44a03f04605d2b52dc0620b70fc0e000600000300535f5c615916c1b91941d931433c2ef13f2910c34cf4660003380db0a722b0744471ba0051b64423d51ec2381aa2ae14d2823382a70de0482de45d13a1da22d4034705b70f90f131e5af4ce33c29103427a0605802032383ce1d71b916c5c61590060005c31741e21660cb0031d80003380db1840a722b1bc3370391ba1e80710051b63011802fe3d42250711312250001bc1ba1b61b859731e0a61063ec4bc01c4fc3f80000db0a722b3370713015c84852de0900bc05d2b52dc0620b71a706101c4fc3f80490a00000db0a722b1bc1ba0711b63e13e31f12382ac14b0953524220eb05f04a0bb0ca0041f52383b10332de49400846500300501a0c00a00493f84fc01c0611a709f03a01f24c44a03f04631e15933c04f08c05a06f0363f92780c34cf4662ef4ce2914351ab0003380db03e0a722b0744473371ba0051b61813205de55709514b2ac0332de2f23524223b15c60060005c30031d81741e21660cb0003ce0db03e0a722b0744473370390051813d431e35931e5671ba30105a08c04f3f92781410005c308e0fb3155572382f20ae04b44a24c01f03a2515af0de0483f84fc01c0a61d44940b801d01129e30525f00846500300501a0c01592fd28d4664ce0003380db03e0a722b0743370391ba0710051b62fc30031b3673b231b0000db03e0a722b3370390710051802ff2c451940a8de2c817e31e2dc2b505d0f029d0fc0e02df35b1800d718d1f31b009516d17730455a0f402c5570008de0db03e0a722b3370390710051802ff2c451940a2c817e182,
0x10ce0af29f0f131e5af33700200146700000350b0051590041f503427a4d909901d01129e33c2bd4351ab2ae2ef4ce29125f0c34cf4660003380db03e0a722b0744473371ba3001b63175b40694ec0790200662a41f640e1f94b151c0680ba07c07d31745e22500200146700050b15901b0100003380db03e0a722b1bc3370391ba0710043001b61f12bd3673b202c3141592a41f62383590de0482bd55703606f18b1270fe05a5b80471f93f92780003380db03e0a722b1bc3370391ba0710033001b61f15c83e43171500db0065e13b91800100660200790b008f0003ce47d1840a73370390031f12c814a17d31402c30b40a3ec4bc58858b1a706101c4fc3f80000db1840a722b1bc3370391ba0713001b65c81804852bd3670280c134f3b202c1a83560100003380db1840390031f11802c814b2380795b40694ec40e1f951c0200662bd2bb39737e40100200146700050b15901b0102a41f60003380db03e0a73370390041f13e32251f707b18a1f218918e0060005c308e0fb0e00fc23835956704300f31503606f2f231c1060a601c4fc3f80490a049403100846500300501a0c015903511f5574351ab0581000160094bf1202914db5a64ce15842a42b42c29e25f01e3f44c001100e00b2250c34cf4660003380db03e0a722b0744473371ba0052ae09516d17730455a1b01f30f402c5574c51b10f005d2b52dc0620b70000db03e0a722b03907130140a2c41801f12c817e3e12382220790200652a41f605901503c13610c0000db1840a733703941b1ef11f4fc01c0a61d41d91940060005c307a01a0c05c615918a1f20e00fc3172ef2ea13f2913f80490aa11f04603f44a24c01f08b0c82381a92ae0c34cf4660003380db0a722b0744471ba0052f62f82fa1ec5bc3001584e30000030051590310b70622dc2b505d0f01290a00493f84fc01c0a611703556548f4dd0730ef1160c34cf25013610c55d15825f2ef13f2910003380db0a722b0744471ba0051ec5bc2fd2ae0730ef1161a93172ef2ea13f3ce0000031d81d70c34cf4664dd48f56529113610c11f0312f2159000,
0x11f543522255706c4c03f40a70432ae05907902b05a1730d813e2372660251ed02603123804d02a13610c0660142a41f614805b49021941014f04f0273f927855d05c29122502852b35e5c815912b17121a00033848f0db0dc4041ab1ab04001d2f300b00e0c345a0094bf2520041f52c92350114c03f44ab0310000aa0db0dc59d1f11bc3d740d70122b2bd09514b16037a03306e43522255755a55856700003e40f41141b41d3d740c2ae0060005c308e0fb37d4f200846500301a0c018918e59b0cc0003ce3d93db3e73d62380b801d22a4950114c03f44ab0310000aa0db1f122b0713002fc7013d71ab22255709a04504a0440041f505802d0094bf0c35b90355b355d2915b15b05b214f4202c64351ab1e31712350071572670003380db0dc03e59d6f832e0a722558d31b23842a42c1000160094bf0352bd0051594351ab2ae04300f3f44c01202914db5a64ce29e25f01100e00b0c34cf4662250003380db03e0a722b0744473371ba2c62c62035804b11270fe32455a56704000200146700000350b00515909901d01129e25f0b01c302c0d003606f18211b0ca0bb04a13a55705a08c04f3f92780f90f131e5af33c2382ae2ef4ce29103427a4351ab3170041f50c34cf4660003380db03e0a722b0744473371ba1b62255b40694ec0790200662a41f640e1f94b151c0680ba07c07d31c0de0482de45e22500200146700050b15901b0100003380db03e0a722b3370390710043011f12383673b202c3141592a41f623855703606f35918b1270fe05a5b80471f93f92780003380db03e0a73370390031f14183e431c5b40790200652a41f605901503c13610c0000060db03e0a733703900440c1ef2bd5b40694ec0790200662a41f640e1f94b151c0680ba07c07d2bd00200146700050b15901b0100003380db03e0a722b3370390710043002f62fa1826d91f131b3590de0483f84fc01c0a61171a949517018b02c3141592a41f62385571270fe03606f05a5b80471f93f92780003380db03e0a722b3370390710033002f62fa1826d91f13e42bd3a224613c2814ec0065c3181,
0x13af24b5b02a02471ef1b51f61f019e51e39134c2a341856e14f1ab1f51574bf27a13610c12b4971011561355393f424e2363f927829100033874d0db1e32382841110300f603e2260b30340c35b903101e3f424e05c5ba13e2391011565b642003556548f2fa55d5333af24b2915b02a024700d27500700400951e13f01c41a01f4170003385f55f760160347b0dd32e1ec33222b1ab2253920070f20911570934bf09d42f2770981f509452320305c2911e307e2e050b1301591ab49700033874d0db0dc23613e1d60d93e602b2a41f62660253f92783291ed02613610c00033848f0db4220a51e323a23613610c4902191e31013fb00d08a0a214209452355d2912580c323536e15809607e2e050b13015900033848f0db40536c22b4470a72250fa10a05e5234202471c44cf0000db1bc42222b06f15842335711805901503c0212ea44529e25f13610c0ee04300f3f44c001100e00b1583f927828d4200a208a00d3fb1010290ed23536e0964ce2251301590003380db40522b4473370a70712580715af4ce5894375b725211a05a5b804f33c4451302840964202f900033848740522b3370713001e81f01b615806651f00200146700050b01b01015842042a42b42c23536e29e25f01e04d01505911842313610c0200792441e43013570a208a00d3fb1010290ed0960ee04300f3f44c001100e00b2c61301592a41f60003380db40522b4473370a70711f122506651f04d01505911842313610c0200792441e43012520ee25800200146700050b01b0102252f30041f54200a208a00d3fb1010290ed23536e0961301592a41f60003380db40522b4473370a70711f11b62c651c0000680ba07c07d3a24b101004708c05a11a5b72520331a01303f927800126b50b0041f503427a4d942023536e09609904001d0114c03f400f0430003ce0db40522b4473370a70711f11b600340d2580713ba58f3020001bc3001ba1b61852523ce0b75010462583052fd28d4202f913f0000101d71590003380db1bc22b0a70713001f11b62fc0052250f20911570934bf2bd5bf09d42f0982dd277,
0x118323a0de1b20ae03b0462f24350690510a04940310a704300846501001a0c02840003384764784840a503e3371f100540d2361aa13923600040a3d503e03b4181b208118d1f31b009516d17730455a0f40b70fc0e02df18002c35918b0fe31555703606f05a0254352360ae03b0462f244a4180de0510a04940084653f834c58d5bf1415c308e0fb0b84a700b51e4ce00201b4b10470273f927900902401600146700001050b2840ec1a90c90450c313b42b42c2f942a1b22dc34b05c1f91ab00033822b0dd03e3373001f14472393b109513317822c55a1d20fd3045570c200003e1823d540a41803b2360065c32814ec31f37b04d02a0ce0af14805b00200146700050b28401b01023644a4183f424e30458c3014352255574370710840590261361650044f51730d84903ab0340b331e5bf4ce42008503e0c32f913b05c1f91ab00033822b0dd03e3373001f14471b61b22032841b20003384764780a503e3371f154f55003b00523628c0d011b08900018418040f41d03922528e2f21410005c301001a0c00cb04603b0ae0c20003ce4760a503e3371f154f00540c03b2030462f22840310a704303b0ae0c24351ba0003384764780a503e3371f154f55000540d1b21a746601609016312905d4190ff1171a945716802409b4d901124d17005802d0092793f908c05a12b0ae18d0d70de0484354752640b43312f82651de3af24b0431b355702852b0ed0290475530b70622dc34b0a00493f834c00200146700000350b0052f228404603f03101e35113f55d29101c41a0c324700d27513b13e2371011561b200f3f424e3e504b44a41838a1a448f2fa00033822b0dd0a71ab1a90c904537846608403e09b1700002f607406f3e46d91b61ba3004471593673b21270fe15900040a40c41641803e3e403941b12b16d17730455712b03606f00040a40c41641803e3e403941b1821591a909b1700002f63e42fc3002f86d91350f41f31b009555a02c5573595671270fe00040c41641803e3e40391821802c241b12b02852b1590ed26702905c5ba13e2375b642003556548f2fa55d533,
0x133706f3000391b644728e02c0f416118d0811142dc34b10e1390de0510aa02139325f00902401628e28d0d103b0ae0c230455703306e23944a4183f834c05c2911ab23a4d951e4ce4570c313b4202f900033822b0dd03e33730000503b2671a93e845709b02d00939325f4d901124d0c82c62840b12514665af0350650142a421800726705c1ab3424202f913f55d29101f41700033822b0dd03e06f3001f000540c03b1ea1b628e0060005c317428e0031d82f21e21660cb0003ce03e00540c03b3d42c628e2f21410005c300300501a0c02840cb0c80b125108503e01f4171a90c945709b02d0093931343af24b48f2fa34213f55d2911361650044f54664202f925f38404500033822b0dd03e06f3001f000540c03b1b64472673b109514d49400846500300501a0c028422c0fd55a2cf2ad1b311c0e302c5570f416118d0811142dc34b10e1390de0510aa3f834c4350690b84a700b1a90a404442c4f50072182a401406503510703005c1ab0041651361340634ab0433f424e3af24b48f2fa34212029128d46623a4d951e4ce4570c313b4202f900033822b0dd03e33730000540d2391354d90a43db5bf51e4ce03941551d1303d407902b10115613602a04d51f45742002d0092793f90270474b10660142a421800723900200146700050b28401b01026705c1f91ab0c32f913b00033822b0dd03e3373001f128d02605922255705a0253f92790090240161361650040440a41a942c29c0660143a422326608f0b016e11907902b2a421800743525828423a4d951e4ce45742023644a4183f424e3f834c2390c32f913b05c1f91ab00033822b0dd03e3373001f100526716513602605908928c0040300ca42058846602c55720301c41a2f90003ce22b0dd0a503e33706f30018200540c03917c2c61b62661d449414b2ac0330953524223b100846500300501a0c00ff1a75890cd4204660003ce44e07403e06f30000540c0392c61b618120330455703306e2030003ce4760a503e3371821f100540c03b2581a93b63b558e3673b207158d58b58c4664200002f607403e06f3002f8,
0x10214204db05c1ab1a90a404400416513613412029139325f00902401628d3af24b48f2fa5a64ce0c313b42b42c2f942a22c00033822b0dd03e33730023902c08f0b05895880ca4660300041651360260595b40694ec00200146700000350b00528426607902b2a421800728e5574352de05c2911ab23a4d951e4ce4570c313b4202f900033822b0dd03e3373001b622c51d1303db46603941512851f0ec1a90c904542c06b0c230403306e23955723a4d951e45741710115613613439325f00902401622c00200146700000350b0052842660072182a42670c313b3af24b48f2fa3424202f94ce12029128d00033822b0dd03e33730003b2de1360260592994b107902b1730d84903ab0344ff5af51d1303db46603941512851c0680ba07c07d13500200146700000350b0052841a93e809b02d0093930350650140d103b0ae44a41805c1ab34212029125f06b0c230403306e23955728d26623a4d951e4ce4570c313b4202f941710115600033822b0dd03e33730003b47d2670ec4b100300513500126b50b2841a90c945709b02d0093931343af24b48f2fa34213f55d2911361650044f54664202f925f38404500033822b0dd06f3001f00031b644722c58a09522c0fd55a2cf2ad1b311c0e33b107e15157002c0f416118d0811142dc34b10e1390de0510aa3f834c1a90a404445742c4d951e4f50072182a401406503510703005c1ab0c313b0041651361340634ab0433f424e3af24b48f2fa3424ce1202914664202f900033822b0dd1843373001821f000403b40d23902c5570d003606f05a0253f927918211b1730d84903ab03417b29f2381280ec0450072182a40140650214db0b84a700b1a90a404400416513613439325f0090240163af24b48f2fa34212028d42c2de28423905c2911ab43526723a4d951e4ce4570c313b4202f900033822b0dd03e33730000526626608f0b016e11907902b2a421800728e5570003ce22b0dd0a503e33706f30018200540c0391b62de2254370710840590261361650044f51730d84903ab0340b331e4664202f908503e00022b0dd0a5184,
0x13422471c42de13f55d29101f41700033822b0dd18406f30103b1f01801ee1b63023041aa1391060ff1a70840c20a30b125108500044044e1bc18406f30103b1ba1801b658b25851c0680ba07c07d2994b10470273f927900902401600200146700050b01b0100404a700b2580073021302842662fd5ba51e4ce30504a0b905c1f91ab0c324700d27513b23900033822b0dd03e3371f13143ab03417b0f94900d817300022b0dd0a533706f30141c3053ab0344ff4662471c40092793f90270474b10c403051d3d410115613602a04d59949005b1480af1810065c313c2460db1500660142a421800200146700001050b0050003ce22b0dd0a540406f4110041f11ba5f63020065c32814ec31f51f04d02a1361650044f50ce0af14805b4903ab0340b331e46621108503e00200146700001050b0050003ce22b0dd0a506f0041f11ba1b64472582512b65af5ad03523648f2fa2dc34b03306e0d103b0ae3422de4ce1200b10a32ef2c628428d26744a4183f424e3f834c43522255726604a0b925805c2911ab23901f4170c324700d27513b00033822b0dd03e3370052fd32155713317800003e03b40c3d540a2ef10705c2911ab4c14dc5bc13f00033822b0dd06f1ba1b41eb2ea02c0f416118d08111410e1390de0510aa15c26e1b311c0e30004804824840a518433703b1801ef2365b214f2360003381f01bb2de0350650142a421800722c00b4a704051e1072b605c1ab0300041651361343af24b48f2fa0c313b34224700d2752364ce1200634ab0432913f424e00033822b0dd3373011f040d28d0355b355d2915b15b014f0003381f01ec1bb2361651361343af24b48f2fa34213f55d2910044f546621103e00033822b0dd06f1f01ec1b64471ba22c22c2362840003384764784840a503e33703b0051f126721800704509a2a402b07900022b0dd0a533706f30141026627900902d0583f902505a00022b0dd0a533706f30141a2581781333673b22580ae03b0462c60004760a503e33740c3ce0051f103b22c51f00200146700000350b0052842661280ec0450072182a4014065,
0x10b331e08503e00036f0dd1bc06f1840391ba3001b62294472ea2f208641706c24d0003ce0dd0052272674750f841510441600c24d1264be0f223900200146700050b01b01026744a4183f424e05c1f915f3f84bb10f51550d50e51708d2530e61302272841ed1e355700033874d33703e1f103b2c355304c00126b50b0864170ab4190ad41a0470273f93320003ce0dd1f10a50032272390f20322793323f908c05a12b0ae04b18d0d70de0484354752640b43312f82651de3af24b04300f1b31a448f2fa5570475530b70622dc34b0a004900200146700001050b0052f204603f44a41803101e3f424e0003ce22a22c48421e2202222240dd33703e1f10a715f02111505138c3f834c2365aa14206a02852b4d22fd28f2de13b23710115615f4fd55d26924700d2754d951e13f03941501c41a4851401d607e2e050b2843050d949705c2911ab08d25f1e300033874d22b1ed59813f13e52d14206a02852b2844d255d2ea0c324700d27528d01124d01f4170734be2693050212de13b2912361ed23710115600033822b0dd3363321402fd0c328d01124d01f4170734be5aa1422394d22c346603555511505138c3f834c05c1ab34224700d2752de13f29114057a30200033822b0dd03e30559813f13e52d1422394d255d2ea0c328d01124d01f4170734be46624700d2750212de13b2912361ed2371011562c300033822b0dd03e33230254829113e54700033832c3363321ed1ed4f50072182a402b2340041651360261ed4662471c400022b0dd0a51ba06f1b63332fd2511e51bd00b00e03a00044244044a1bc1ba07128d00a0892833f834c3e434f00c24d1651365333af24b0212de13b2362371011562805572c343405c2911ab00033822b0dd03e22923955529113e4c84c700033832c3361ef23613e57656f57a00033832c3361f113b0212de4db5ad4ce30223648f2fa2dc34b3f834c55703306e4355b40052842fd28d31426604a0b905c2911ab0c324700d27513b23900033822b0dd03e3372c32861611b116309007105d4193040c20a30b12515af0352ea2c325801c41a2b6,
0x10003380dd3371841f022973a3173f902505a2790320000dd3370a522941a2c32a54ff4662471c419e08503e1b52180573ab0dd0af0ce2df31f51f1415c328106c24d51d4921711361345393f424e3f93323af24b48f2fa2da2de05c35100200146700000350b00526708d1e30f251550e50d10f51725321a4fd55d29128456e14f1ed00033874d06f4041f02282394b112b0ac41909241a35d07902b2a400200146700000350b00523942a42b42c4a700b51e56717730403606f58d46606b4173e434f55700c24d1b52ea1850351ad4bd32a0322790f251550e50d10f51733220a19e0240160c307036d1b757b1ef0e817105c35108d2530e61304fd2841e31202914db5a62c331456e4ce1ed00033874d33703e3001b63890172183471b60000dd3370a52295c173a2ea43b22255707902b2a44931332f20b81a90c90450003ce36f0e02f633706f03e0a53002f82fa6ca22941b0392c469200544723928c08f0b02033914bb10f33000300516e11908900a1651361341853473890172181b61b52ea4663af24b48f2fa2da2de05c3513e434f55700c24d2390c307035e5c81b757b1ef0e817156e31408d2530e61304fd1202914ce2841ed1e300033874d33703e3001b62c351f51d4921711361345393f43f33f93af24b48f2fa2da05c3510572181b51594d91a131d4662471c45530864170ab4190ad41a00200146700000350b00526708d1e302d19e3322de56e0f251550e50d10f51725321a4fd55d29114f2841ed00033874d06f4041f03001b622823913602605916500a22255707902b2a41f03e701005a0253f92394352c30f22fd05c1f915f3f84bb10f51550d50e51708d2530e61302272841ed1e300033874d33703e1f13143473893cf35d0172181b60005480dd3371f10a522941b73a1f000a22209a0451651f04f500036f0dd1bc06f18403922941b1b61ba30144730231912b06b41700c24d0ac41909241a4bd32a03227920a0000dd33703e1f10a503922974423900146700004c50b0020052672390003ce0dd1f10a52272fd0a122543707108400a1651f04f53ab2a5,
0x15b73570fa10a05e5bf11a05a0251305c83f834c0470273f92790090240161b70c324757b0f251550e50d42f5170942a221713b4c934d2fd08d2aa23d33623e34414f0e82d724f05c1f91552c850b2842681710003381f11851354d90a43db5bf51e03941500416513602a04d51f4574200fa10a05e02d0092793f90270474b10660142a421800718500200146700001b0101b60f251550e50d42f5170942a221734d2fd05c1f90c324757b08d2aa23d33623e13b4c934414f0e82d71552c850b28426824f1710003381f11b61b702c30b2e60de0510a049400846501001a0c03f834c3614e74070ae03b0462f20310a70430ee3012525bf4200fa10a05e0c357b2471e424407902b2a42180071850f251550e50d42f51709434d2673f424e44a41808d2aa23d33623e34414f0e82d724f1305c82a221705c1f91552c850b28426817113b4c90003381f11b60051b609b02d0092793f902505a11a5b71a90c93784d951e0ec23804d02a1361650044f514805b4903ab0340b331e0310a70430ee30125243707108508403e5bf4201305c83f424e0450fa10a05e0f251550e50d42f5170942a221734d2fd05c1f90c324757b08d2aa23d33623e13b4c934414f0e82d71552c850b28426824f1710003381f11b64471850c307036e08a0a21ef15610a0fa14206a02852b27508d1e623b23c4bb10f1e339207e2e050b2841b655d2912691851b756e14f1ed00033874d17100a0892833f84bb10f0352363e434f00c24d1651361342805573af24b48f2da05c3512390c328d51e2a34182db2fa08d2534fd55d2911e346607035e5c81b756e14f1ed2de13b23717121a1302841b600033874d03e1850290ed02852b10115608d1e623b23c4bb10f1ed1e305c2910d91d607e2e050b28418549700033874d3371b60350650142a44db2da5ad3022b63e434f00c24d2c305c3512de1b53175572390c356108d2530e64fd1202911e307035e5c81b718c1b613028456e4ce1ed31400033874d33703e1851651361341852ea3af24b48f2fa2da2de00a2220172182c305c3514ce1202913e434f00c24d,
0x10dc3ce13b0061211b822915312527706826a3191541493aa1810ce3995072f729541b1e62d82d910107f05213e01b1071085a000857412300146700046401013b00033703e1f10dc0a71403da2ff0171570f251550e50d51720c19b1c242f08d00033703e0060dc22a0a73cf0090043ec5d20e013e3000f251550e50d42f51743519955710f00146700001050b08d2530e613022710700033703e1f10dc0a73ce13b59901b2a604c0571570501f50001f10a70080db22710f0432bd35e1d61ee05e5234742ae17332b03427a2381085a000857437b01b00001004d02a13610c0660142a41f614805b49021905c1f90e84352225570791720071570590d50041f505a1b40094bf08d25f02100033703e1f10dc22b1074752642093c22652d44550430d43a125f1b32a144c02100033718422b0db03b0a70e82a54ff19e08503e1b52180570c328d51e2a34182db4662471ef3ab0dd0af0ce2df31f51f1415c328106c24d0501651361345393f424e3f93323af24b48f2fa2da2de1850020014670000030052670f251550e50d5170942a213e23710115632d32c32e21705c15527250b28455d29126834d08d07710f49823d23e24f17156e14f0e800033802130a4091b311c0e30212de1854db39348f2fa5b73570fa07e2e010a05e34d46611a05a0253f92790090240160c323536d00e00b13b51e13e23710115632d32c32e21727250b28413f55d26805c2911ab30508d25f24f1ed00033822b0e800403010702106501416513613455d0630a70430ee3012520fa07e2e050b28410a05e34d0c324700d27528d51e01f4170734be2691e424407930514023402b2a42180070e83f424e3af24b48f2fa2da2de18513f05c2911ab08d25f24f1ed00033822b1b613b17613e23710115632d32c32e21727226805c1ab55d29106322c2520fa07e2e050b28410a05e34d1361650044f50c324700d27528d51e13f01f4170734be2692de18530508d25f24f1ed00033822b1b64470e800201b3ce5a000855300146700001004603b0ae4074e644a4180b708118d56c4ed2dc34b0a00510de2e63bf,
0x14160430d401124d1b32a10734be08d25f13e55702100033703e22b13b2571e10130001f422b4704040ab10735151912005c0003371f00dd0a40aa0e804f0273f927841012014f05c10713f0590d50041f50210e843513b55700033703e22b0db13e27250b0d310308013610c02e49724f0001f422b0db40f0ab1072fd0532750f218703824d17118842f4a54170374be14055713e05c1f910700033703e1f114f13602605916500a22207902b2a41f02c33e434f00c24d0003371841f10dd0a522914015f2414ce1201f917142f4a53f834c18718841703824d0374be13e00033703e1f10a710728d01f4174660751400c324700d27514f4354752642090394152652d40c54160430d401124d1b32a10734be02155705a0de13e05c1f910700033703e1f122b1712790091b40213f90250000dd22b0a570e0de02401628e0de0b902332a0210003371840dd22b0390a506f41b14f2a402b0220212180070000dd22b0a54460b904a2222660b90003371840dd22b0390a506f41b3010de5c112b0ae32818d38b0de2d64354752642090394152652d40c54160430d41b32a15571682270475533c50bc05d41931206101c41a00200146700001050b0052f21c503a0e100e28d01124d01f4170734be4660c324709c0e613002113e00033703e1f122b3ce06e1402220791720071570590d50041f505a1b40094bf02100033718422b0390db13b2790091b43f908c05a12b0ae32801f41718d38b05d4190de2d601c41a4354752642090394152652d40c54160430d43a125f1b32a10734be0215570475530b70622dc34b0a00493f834c00201a57400001b0102f224113f1201f904603f44a41803101e3f424e13e00033703e1f122b0a71075220521a316a24a2142932761bf1971c017c1982fb1e610723d23e08d24f49712c05c1f914012300146700046413b01000033703e1f10dc13e0f251550e50d42f5172dd43522255706c4c03f40a70432ae05902607902b05a0253f92781730d803123804d02a13610c0660142a41f614805b49021908d2530e613022710705c1f914000033703e1f1,
0x11f20a52273ce15f05b1cc0350650410142a42180574903ab0dd0af0ce0065c328131f59b06c24d00200146700004c50b0052670001f41f00dd1f20a52271ec3ce3d913e13602605916500a22213e2c33e434f55700c24d17600033703e0a52290792a402b0792180170003370dd0a522941013e1e03d017c1982fb0b60540e51a52f52945130f20c612413b0be1c01054a54345a508d1714ce14f12015f13e00033703e0dc17602704f4103f92780001f41f01f20a50db1711375c844518602e49724f2ce1ae0351ad17d3f92784ce1cb1642a41f61020d208013610c1f913b08d28b00033703e0dc0ab13e0350b65190dc0a80a92530e60c134f08d19955713b43513e13717112005c14f00033703e0dc0a40aa15f14a2742a21515705573ac0f20c612413b0be1c01054a54345a517600033703e0dc0aa0a703b13e0f213b15f13713e42f51550d50e51708d00033703e0dc0aa0a703b0e01764670000011c246404c0000dc3cf2271372ff00a1f548713700033703e0aa0a73cf03b0e00db22915f03503c06401505911f4655c31ce4bf04300f3f44c015f13610c1405a000859900146700000300550b29e06c2380501f50571570dd27a19955743513e42f51550d50e51708d2530e61304fd4ce13b14f00033703e0dc1f20a73ce1714da0951d155a0eb4f20080060001a818022d1da5b702c5570ae05f0cf0b508900003e8de28a14c0393db3e53e70053d740c41a40f11f14b2ac0330953524220eb3b100003e0393d740c6971810ae0150590ae2a41f649021906403511f5574ce14f13610c00033703e1f20a70db0391ec1e841b15f3ce0ab2b52dc06215e08624c44a03f0ea0000a714e6560db2270051e91400354ce1cc08217313a04102007922255714f00033703e1f20a747d4890391ec41b1ee40f0ae04b0ae2ef44a24c0862c637b00000300504300f3f44c006c2380501f50571570dd27a0f213b30000033703e0a73ce22c21e2202222240db03b13e1651360260040d50592220791720b905a0de0e814f10713f1011560ed08700d2754354752642090394152652d40c5,
0x136c44544744243e43c44a0060740081f222803941b2c43db0e84ac0035990c70951d155a0eb05f0e119d20621003606f3111bd0710850b200b00e38e4d916718f0c304509a2225572b600003e44744243e43c44a00607400830103941b2c43db40f0e64752062102d22b13260ef00018443e43c44a30140c03b0710792381110300041f50f603e0071572260b303427a0e14a74cf2b60c301d04000022b0db4423ce07430140d05915f4ce2fd12005c0291011560f206a47742f1a505541505641603824d0374be00d0870ed02127505944502804307900033705a19034f3e700054904302c1444fd5190545620e62130e51a50f456d53b4133d54e10331a048734619710e39f3ec41429451315c20d5384121982fb0f20c61240e80be1c01054a54345a508d04312005c13b0790003370dc0aa0594240470271714ce05902613610c05a0253f92780790003371f20a50db04328c4f02725191201554a92a227414a3ac0d034053f34929541b0361db32a2f61493aa1382d52f41252770f20c61240e80be1c01054a54345a50430790003370dc0aa0a713b4fb2ff2e442400a1f50790945230171570f251550e50d42f5172ce13713e1200e808d0003370dc0aa0a70e00434232c011805901503c0354ce1cc08217320f1c14902191405a000859900146700000300529e13b13610c0ee04300f3f44c006c2380501f50571570dd27a0f251550e50d42f51709407e2e050b52307900033722a1f20a70e00db3ce13e10f01a5740004770f206a3fb1010290ed0283e701014f00033722a0a722c21e2202222240db1f113b4640032e44241924001180590d50041f511a05a1b40094bf50b2e007e1d61ee05e52308d25f02113b0003370dc22b0e82fc21d2370a90dc0b60bd44501310115617613e4ce00033703e07915f5191200530f205541503824d13b05641642f1a52750374be0790e814f17600033703e0aa13e0065c313c2461810af0dd3ab49005b25a0db1500572182a40140411343af24b48f2fa13616505013e5393f424e3f933200200146700004c50b0052670001f41f00dd0aa,
0x10990840b20ec1761e80951d037a13205b49021955a20419f3012e94352225570970142a41f604e02a13610c0e40273f927800200146700000350b0051730b801d22a4952f300b00e0c345a4662f90094bf0071570041f500003e22b0db0a53ce40d1f31ba3004421670060005c31a80c75c20031675990db15000200018444544700607400840d1ba0713002f84420046973db1761471b211303b04244a24c01f08b0c82f24352225570970142a41f604e02a13610c0e40273f927805103d0213f84fc01c0a61d449400846507a0670fb00003e22b0db0a53ce1f30712ff3d600517302c59f58858b44e46600b00e09901d00018444544707440d1ba0713002f844217c3d816714200c25d4d205a0590182bd46623804d02a13610c0660142a41f614805b49021917113f08d25f0212350000dc0aa22b0a53ce59d40d1f213e0751670ed00022b03e0db0a713b1013fb00d02909c24713e0210000db22b0a71ba0ed04a5b409a0ed4b14353db46651c0680ba07c07d1681000024ac0e100e30d1793111bd0c302d0580e600715745544c00146700000300550b05913b0094bf3a125f3c20210041f542013e23535e5c813000003e22b0db0a73ce16700e0e114f4200c303e0f616743556700003e44544744243e43c44a0060740081bb40c03a41b0e64ac0125993db4660e100e30d1793111bd0c304404a0e642000003e44544744243e43c44a0060740081bb03941b2c43db16709a3500ed00003e44744243e43c44a07430103a3d641b3da14f0711e51bd44c00b00e38e3c24d93a125f16718f4550210c34cf46600022b0db0a70741ba13e2ae04a04409a04505802d0094bf0f917b2381110300041f50f603e0071572260b303427a4cf2b60c30795574553c244c0593a102125f23535e5c813000003e22b0db0a73ce30103b13b43519a4750f810400c12655700003e0db5f25ee5ec5fa22912007108500b00e38e4d916718f4660f60b20c304500044744243e43c44a0743da6ce0ed4ac0035993db0e130d1793111bd0ca00b00e38e4d90bb0c30444460d50210e614205a46600003e,
0x119b31e0850b209a2220f10f913a0001844474531bc1ba0713011b603941b40f18d08b0a31a655714b05905b49021916003306e1900462c65990050660142a41f604d02a13610c00146700001050b00003e22b0db0a53ce40c0713011f103b1732dc2b505d0810880f01291a942c22149503a20708b1901130c23041730c345a0094bf0071570041f502116924522b0fc0e00020af0ce0065c328131f00146700000300550b0c71bb28c26120e18202c08f1c326c14c19e2ae09537a13205b49021903306e55a5585674352225570970142a41f604e02a13610c0e40273f92781422cc01118d4d205a4662f900003e1f422b0db0a53ce40c1ba30018f0065c313c2461810ce0af26120e0d028c13205b49021900200146700009e50b0cc19b42c22149503a20708b1901130c23045570b51bb43505f0c718f04e02a13610c0c345a4662f90094bf0071570041f500003e22b0db0a53ce1ba3004431f33d61802c93db19e05103d0211470fd14d49400809e5183fe43505f0c704e02a13610c3f84fc01c0a61171a949517300003e22b0db0a53ce0713001f33d62c93d82f62fa00519b44a24c01f03b04202100022b0db0a55bb44119022118d13f19f1d03014950c345a0094bf0071570041f53664c607158b58c58d4662f902c0d018220e26123813205b4902194352225570970142a41f604e02a13610c0e40273f927800003e22b0db0a53ce1ba3001f33d61802c93db3d918f4050850b20ec03427a4d90af0ce2df31f51f1415c328144e09900200146700000350b16755709537a13203306e4355b400517355a55804e0975670e441004f0273f927805902a13610c0142a41f605b4902190b801d22a4952f300b00e0c345a4662f90094bf0071570041f500003e1f422b0db0a53ce40c1ba30044218d02c58558858b0001841bc3002ff03b1802c91b316723804d0661480005bf5c15cd3ce3d61f105942016705923517907213e05c13b08d25f35e5c813000003e0dc0aa22b3ce40d1853f44c00114ab0180210000aa22b0db5bd4431790af0ce0065c328131f3a240508503427a4d9,
0x12fd5fc5f01b319e09558255a43002c4d658858b3781f800003e3001ba0741b61802c22c62f91900f20911570934bf09d42f2770981f54e93f401e03110f00022a0db00840d0a73d740f1f112349512303427a04001d0c323535e20145a4740094bf0071570041f507517907218504e02a13610c0970142a41f60e413205b49021941013f04f0273f927817312c49724f19e05c13b08d25f00003e0dc0aa22b18f10915a0060e90f30da2990fb06d27c0000674640030cc2ae00003e3cf40f41141b41d40c18510915a0060e90f30da3a206d27c0000670b84664d909901d46407a22a2f342000b00e0004454474533cf3000740712f84421234670000011234640100005d33cf1f11732381110300041f50f603e0071572260b303427a0c319042023535e5c81301732ae04e02a13610c0970142a41f60e40273f927813205b49021917113f18f05c13b08d25f18500003e0dc0aa22b3ce19e2ae04a0440041f509a04500715705802d0094bf0f917b03427a0c300e0e117903142023545917305902a13610c0142a41f605b49021905c13b00003e0aa22b0db3ce40c1f118f17903105902a13610c0142a41f605b49021941004f0273f927800e00b19e1900c345a2b623535e5c813018f13f05c0ed0094bf0071570041f500003e0aa22b0db3ce40c1ba17351f00200146700000350b0052c62ef0c71bb28c14c26c1c302c1fb03306e2bf0c23211734352225570970142a41f604e02a13610c0e40273f927800003e22b0db0a53ce40c0713011f319008b0a319011300022b0db0a50713011f340b1730810880b73ce04619003a2510c45a00082dc2b505d0bc0900ca0bb4460d502111f4655c300146750b0470273f927837b0000030051480660590142a41f605b49021919b4d203427a04d02a13610c19a5574351731710c34f50071570041f52b623535e5c813018f00003e1f422b0db0a53ce40c1ba1b61f219e02c1fc39e29832455a56703606f18211b0f90f131e0c41c30b009a0b20840ca0bb4460d502118d55700003e36c4454474531bc40c1ba0713011b61f23d903922841b,
0x12292f817e1822fe10f18843506910f0f20911570934bf09d42f2770981f51b618700003e22a0db3ce40d0a73001ba07407144200519e07c07d12733e0362ce09555a1d20fd3b151c00228100146700000300550b44e00b00e09901d58946602c5571fb0c206b24c44a03f0d11962ab10417e3af53313610c1aa1390924fc3f80491150350653c704102002219e4c410f0212a41f629e00c1ab00a0f20911570934bf09d42f2770981f51b643506918700003e0aa22a0db3ce1f240d0a73001ba0740714424451b549400846501a0c01b500300500b00e2f21b618700003e22a0db3ce40d0a73001ba0740714421f000510f05710f1570000db3ce3d62271b619f1d00603b73015570cd1b30f20911570934bf09d42f2770981f546643506900003e22a0db8de40d0a73001ba0740711b63d61f03d53e32261b51b206b24c44a04b04208b0c80924fc3f804803d0a61d402100003e0db0a707103b3d53e32292ff1b32380501f50dd27a0000db3ce3d63db22710f18058422a47e02c5570cd29c27158858b44e51f47400b00e09901d0065c313c2460db15006602002219e4c40212a41f60020051884350691870f20911570934bf09d42f2770981f510f00146700001050b00003e22a0db3ce40d0a73001ba07407144244540f1f11ab03a2514660850b20ec1760014670000030cc50b1e809555a1a92f319020409901d4d900b00e04204b44a24c06b1a61d019f3015572e943506902100003e0db3ce40d0a73001ba0740714423d64452292c200444719e0921b206b24c44a03f0462f24fc3f80490a04940084650100670fb00003e0db3ce0a73d603b1f12290051883ce0ab0860f20911570934bf09d42f2770981f506b0c230458c07119e2b52dc0d70880f012924c44a04b04203a2513b61a919032320419f4351ba3015570cd4660994d90b801d00b00e0215a00080024ec00146700000300550b00003e22a0db3ce40d0a73001ba0740714423d71870860cb1410005c301a0c01a858400300502c5880f218750e18842f4a546206b0c230458b00018422a0db3ce3001bc00518003b,
0x10051cc0351cc25a0001f41f21ec1f01ee5cd1c23b109522b2454c400a1f555a2cf2ad1264dd48f11d0e302c5570f41610ac2b52dc06211410e1390924fc3f80490aa00003e0aa0db0a703b2291823e11ef1bd0744ff46602308c04707d07c51c3f927808503e0220200662a41f60821480af0ce2df31f5991415c328104d0150191bb13610c00200146700001050b0cc18849021902100003e0aa0db3ce0a72f63001ba3d603b22907406f1f11b707c07d04708c0230240160213f927851c2811281a90a442c1b755746600200146700001050b0cc18823a1d304400003e0db3ce0a72f63001ba3d603b22907406f1f14451bb0060005c31a818059d43401715700126b50b01002c5895880ca0300db1500660200224f50212a41f60001840db3ce0a73001ba03b2291bc06f1f10034451821b61b703503c5190640150191bc4c12c231013610c04102002221122331d3b817a01800f1b70212a41f629e2771f503101e3f44c010f00003e0aa22a0db3ce1f240d0a73001ba3d71870b84a700b1a90c90451ec17b42c31e46608503e0220200412a41f60b307408225a03503c0640150191b53c713610c29e2771f503101e4902190c31874d901800f3f44c010f02100003e0aa22a0db3ce1f240d0a73001ba3d70741b70b84a700b1a90a41d304442c19e4664d90001f40db1f21ec0a74423001ba3d71f007406f4451b51cc0820740b331e0c40304902190350650410200224f50212a41f60001f40db1f21ec0a71ba1f01bc06f4451b619e1b606c0f251503850d42f5171c000c00022a0db3ce40d5f210f5531b222b2450ac2b52dc06215e14d00200146700000350b00519e12733e0362ce0954c400a55a1d20fd3b13040c206b24c44a03f0ea03503c3c706429e00c04d38327010f55737810e1aa1390924fc3f804803d0611a746600b00e2561dc0150191b502113610c0f20911570934bf09d42f2770981f51b643506918700003e0aa22a0db3ce1f240d0a73001ba0740714421ab2b52dc0d70880f012922a0210ac1610f402c0cd00b00e4660001840db0a73001ba07407144203b,
0x10934bf09d42f2770981f51405a00080024ec00146700000300550b03506436b2f00740821c203c01501913610c49021902127f2d32b31ab2b747a2b947b1230310001f422a0db3ce1f21ec40f0a75bc4426cb1ba3d71bb4c11bc47400040f1ba0751b41b84451ab09529839e42332355a20439d3b13015571ba4351ab0500f20911570934bf09d42f27709800a1f500003e22a0db40d40e1b709529832355a20419f4235572431e82e500003e40d40e3d903b1ab08503e0220200410350642a41f631e0b30740821c203c01501919e46600b4a713610c4902190210c301d0001f40db1f21ec0a74426cb1ba1f007412337f33a57200836c2f00740821c24902194654fa57954058150803503c5190640150191bc1fe07613610c29e27712300a1f514238f05a3b849641c0024ec0030050831fd17a01800f3f44c010f0214201ab00003e0aa22a0db3ce1f240d0a730018707b0083d73fd27c46c3fe5a121e3380022e14ec46500146700001250b0003ce1bb3d73d80761c251929e2771f50590200222112232a41f603c01501907618713610c0820742f036b31d3b817a01800f3f44c010f1bb02149021900003e0aa22a0db3ce1f240d0a73001ba1ab58a0954c400a55a1b02450ac2b52dc06215e3b130455723a0c206b24c44a03f0ea1a90c90451ec17b42c31e46608503e0220200410350642a41f60b30740821c23c71b703c0150191d629e4d94350690f20911570934bf09d42f2770981f51b618713610c4902190c31ab01800f3f44c010f02100003e0aa22a0db3ce1f240d0a73001ba0741bb08207417b29f0af0ce2df31f1415c32810021c20650200220450ec5991cc23a1280014670000030cc50b1a90a41d304442c19e3c71bb4660212a41f649021900003e0aa0db3ce1f21ec0a72f63001ba3d603b22907406f4451d63a710417e3af53313610c06b24c44a03f0d10924fc3f80491150350410200220450ec23829f17b0740821c25191bd0fc0e00060005c306708e0fb37d07a18918e4902190212a41f62f200003e0aa0db3ce1f21ec0a73d603b22906f1f01822ff3d9,
0x12770981f500003e22a0db40c3d72261bb31e3530f11ec22a0b804001d2f300b00e0740d80c345a4741b70230253f927802202b0190262c907035e5c81300d60d949724f0180a703105902a13610c0142a41f605b4902191715193f44c010f05c1d602100003e0aa22a0db3ce1f240d1870065c313c2463f00220200410350642a41f61b71810ce0af2260b30740821c204d03c0150190301111e129e13610c49021900200146700000350b0051dc4350690f20911570934bf09d42f2770981f51b60c335529b1bb5191cc01d04018701800f3f44c010f02100003e0aa22a0db3ce1f240d0a71d60b32260af0ce0065c328131f00200146700001250b0740821c21d606502002203e0f659b0cc2a41f649021902100003e1f40db3ce1f21ec0a71bb3d603b22906f0043d91e104b0420b10a31c544a24c06b1b22f21060ff3124940084650120670fb03d1fa02100003e0db3ce0a73011bb3d603b22906f0051dc02203e0f602006659b0cc1882a41f602100003e0db3ce0a71bb3d603b22906f3d91f11d629f36c2f00740821c24902193e20a127a0f20911570934bf09d42f0981405a00080020054ec00146700001250b03503c0640150191bc1fe07613610c29e2771f503101e3554a70400e101800f3f44c010f0210001f422a0db3ce1f240d0a73011bb3d71bb1c20590200222114540172a41f603c0150191ab2b747a2b947b13610c0820742f03c60a127a31d2b809b2622ce17a1d64350690f20911570934bf09d42f0981b61bb51929e2771f51b701e01800f3f44c010f04018702149021900003e0aa22a0db3ce1f240d0a71ba1cc0744ff02308c04707d07c51c3f927808503e0220200662a41f60821480af0ce2df31f51f1415c328104d0150191cc4660c301d00b4a713610c00200146700000350b0cc1881233c749021902100003e0aa0db3ce1f21ec0a74426cb1ba3d603b2290741d61810af1480820740b331e0c40304902190060005c313c24600126b50b0100db1500660200224f50212a41f60000db3ce0a71ba1bc06f1f11b60034451cc0ca3c60a127a0f2091157,
0x100146700009e50b5190d10ea03f44a24c06b18814055743400a1f50171573f927802100003e0aa0db3ce1f21ba3d641b22903b2c62c918040b0a71e31a746601602409f0b10a30ff0c30a61061ed04204b44a24c06b03d0483f84fc0920fd14d02100003e0db1ba22903b2c62c91803d53e340b0a745107416701602431d4661a11e34c400a1f50c316703d0483f84fc0920fd14d02100003e0db1ba22903b2c62c91803d53e30a74404510743001ed42c1a91174810a620708b1b325146636a06103a00003e0db1ba22903b3d53e30a744044e0743000711670ff1d41a71671a91d655723a19001602409b02d4d90c319b46600003e1ba2c203b2c62c91803e344044e4510743004421e302c5845881a70ff1170001841ba2c918044e1bc30006f1b61822fd1d60c80b125108503e1a90c90450001ba3d54401bc3002f606f2fa1b62f84471c325136a06100b00e03a0001ba44044e1bc44207119b02c59d46d0024a100146700009e50b0050001840e03ce22940f41103b2c91800041401d60180a70314105193f44c007035e5c81300d60d949724f05c1e137b0000030050dd27a05715705029e2771f506c1bb18702100003e0aa22a0db3ce1f21ba3d70840952980ae44855a16e1193b102c5570d018211b0f90f131e0c41c30b009a0b20840ca0bb44611f4655c300146750b1ce4bf19b0740d849021900b00e43514037b0050000100dd27a0571570501f51422cc06c1cc05a0c345a4660230253f933202202b2a41f601902613610c02100003e0db3ce1f240c1ba3d72270a51f14420741d604208b0a32ef03b04644a24c0862c602100003e0db3ce40c0052270a51f130107103b1400065c301a0c05c62962a925e4dd48f56513610c1941d90ad4fc3f80490aa0e00fc0ab2b52dc0621140355191d61400001d72a604c0000aa0db3ce1f20052271ec0a71e15c616c1b90ad4fc3f80491151410005c304c01a0c00cb08624c44a03f0d10000db3ce0052270a71eb1d62ae3f610c54a1f63fa27855421900003e0db40c3d736d1cc2ae00a0172ce0a127a0f20911570934bf09d42f,
0x10740d80c301d0404201e30f20911570934bf09d42f2770981f51b60760184ab13205b49021902202b02302547401902613610c07035e5c81300d60d949724f0214352225570970142a41f61b70e40273f927805c01e0723f44c010f18700003e0aa22a0db3ce40d0b20b20ec17600146700050b1901e80954c455a20419f30108525103a0421671a61404340171572e91d01dc0030051b645b0760a127a0723b704001d00b00e43519a5570c307035e0945230d60d949724f45a4740230253f927802202b2a41f601902613610c02100003e0db3ce1f340d40f0a54422291ba1e349400846507a0670fb1882f200003e0db3ce1f30a503b3d62290712ff0051d019f1d00603010cd0001848de40d1bc07403b3d62261f036a1ba3001b62fe1dc3f84fc09205103d0a61d41471b216704208b0c802100003e0db1f30a503b2290713d53e32ff18844a24c06b03b1130000db1f30a52296ff40b16720419f30155719037a0cd22a0b804001d2f300b00e0c345a2c900003e40d44241d4454474511bc07403b3d70762ae44628a2cc1cc04401902609a04502202b05802d0230253f92780f917b0740d80c300e0e10180a70313f44c006c1bb4200704590d60d949724f02116705902a13610c0142a41f605b49021917151905c07618700003e0aa22a0db3ce1f20841dc4200c31dd2c557302308c04f0350aa0493f84fc0920fd14d49400846500146700000300550b5190d10ea03f1883f927803a1c516704204b44a24c06b2ef2c60211400954c455a55800a0170f20911570934bf09d42f2770981f55672ce03306e1874351995571b608400003e0aa22a0db3ce1f20a70761e137b0000030050dd27a05715707616729e2771f506c1bb18700003e0aa22a0db3ce1f20a73d708405902a13610c0142a41f605b49021917151905c1e32ef2c61400954c455a55800a0170f20911570934bf09d42f2770981f55672ce03306e1874351995571b608400003e0aa22a0db3ce1f21ba1670711c74f84583a503d0481ff3131dd1672c61870ed02308c04f0350aa0493f84fc0920fd14d494008465,
0x137b0000030050dd27a0571570501f51bb00003e22a0db3ce1f340c3d70a713a07417b0f908213213a55711f18713610c0c342049021902100003e0db8de28a14c1f340c3d70053db3e53e70a70391bb07007418d2225570970200222112235c427f4d92a41f611f1ce4bf04e0150191bc4c12c231028a17a01800f3f44c006c19a4655c300146750b02113610c43510f37b0000030050dd27a0571570501f51bb00003e22a0db3ce1f340c3d70a71ba17607417b0f908213213a55711f18713610c1760571571ce4bf0dd27a2cc01800f3f44c006c0c318d49021902100003e0db8de28a14c1f340c3d72270050a70391ba07419a01904404a01504e02100047b1f30a706f30140e1870972225575251cc4660440a413610c0e408c0230240163f92780200220450c91a942b42c0b84a700b1874d90212a41f600003e0db8de28a14c1f340c3d70053db3e53e72280a74420391ba07406f30017608f0b00970200224f52a41f602c55758958858b0ca03001901504e17646613610c02100003e0db8de28a14c1f340c3d70053db3e53e70a72f60391ba07406f3001b618731e08503e0220200972222a41f60b307408213213a55711f49021902100003e0db8de28a14c1f340c3d70053db3e53e70a70391ba1bc06f1b640f1763ce0ab2b52dc0d70880bc0900ca08624c44a04b04203a2510c40bb04a01901504e19a0571571ce4bf0dd27a4661875574902190b801d17613610c00b00e01800f3f44c006c0210005a000800003e0db8de28a14c1f340c3d72270050a70391ba07407118d18d0220200972222a41f607408213213a55749021902111f00003e0db8de28a14c1f340c3d70053db3e53e70a70391ba1bc0711b630140f19a13211b0d002c0cd58858b3780820740f11ec31e46600b00e35322a0210001844891f30a74420391ba0740712fe2fc3001870863ce0ab2b52dc0d70880f01290005a000824c44a04b04203a2512503b60210000db8de2270050a71ba0740711b62fd17603f1132ef44a24c0862c600003e0db3ce1f340c2270050a703b10f2381110300f603e2260b3,
0x106401501919e4660640350650410660200220b20212a41f613610c0001841f40db1ba22636a03b40d1ec3d63d83da0a71f207406f3001b610f04d0150194f50211dc00349f4660ec04500018447b1ba22636a03b40d3d63d83da0a707406f3001b64470b20b209904001d01800f3f44c000c0211b300003e0db1ba22903b40d3d53e30a70740710760180760a127a02202b2a41f60230253f927847400a1f501902613610c07035e0945230d60d90a707241029e43417312c49724f3f44c000c05c13a51907502100003e0aa0db3cf22903b40d3d703c0ca3c60a127a36b2f00740821c207229e43403101e03c01501913610c4902192892b31ab1b70ed2c231017a01800f3f44c000c02110f00003e1f40db1ba22903b40d3d70a713a1a90c90450220200410350642a41f61ec17b0740821c203c0150191b513610c4902190c30b20994d90b804012307229e43401800f02103101e3f44c000c00003e1f40db1ba22903b40d3d70a707410f30415c26e1264dd48f1a412a0ef1160c206b24c44a04b04203a2513b61a91904c41b70ed20419f3015570cd4664d900b00e01800f3f44c000c02100003e0db1ba22903b40d0a70742fa3002fe0710b20b10a34200c307035e5c81300d60d949724f03a1c513a0fd14d49400846500146700000300550b04216705c03f11308444a24c06b2ef2c61400954c455a55800a0170f20911570934bf09d42f2770981f55672ce03306e0b24351995571b610f02100003e0aa22a0db3ce0fb42c1a91170a62082071884940084650030cc0670fb0a32ef0b218f41a02f05a2f208b1a709f03a06103d0511473f84fc0920c307035e0945230d60d949724f45a47400a1f50230253f927802202b2a41f601902613610c02100003e0db3ce1f33d622903b0054190a54401ba13a2ae04e02a13610c0970142a41f60e40273f927813205b49021905c13a0840b200003e0aa22a0db3ce3d710f2225570970200222113682a41f604e0150191bc1fe13610c0e408c0231dd2c518d4655c300146750b1ce4bf00e0e117601800f3f44c006c0213f927843510f,
0x13460904af38b4133d54e14b02d64140931ee21718615157055747c15d2281e00da1bf1971a316a24a21429327617c1982fb0dc0b60542f52945131c408721305c0b251906714a3ac0e51a50f20c612418f0be1c01054a54345a508d07602100003e0dc0aa0e95221730100003cf5bd5b55b75b95c51f10da31e4531030750164b21b42f60c42b30d52f44b332b3490931ee2741c40871a20bd0c104343515157055718615514a3ac0351ad50545f4602f729541b03c15312527727316b34a1541493aa0e51a50f20c61240be1c01054a54345a502100003e1f422a0e13cf0a70b221236e4660c300045806e07409300600012106826a31912f1b82290db2a83cf4640100003cf5be5c05ca1f103c0bd4fd05405c15503c51950b5c813000003e0aa48e4713ce0672721860001f43ed4235d203c3a210915a0060e90f30da06d27c0000674640030cc03c0740d84902194d900b00e09904001d0180a707241051929e00c17312c3f44e91850170a127a0c307035e0945230d60d949724f45a47400a0230253f927802202b2a41f601902613610c05c0b22ce0f20911570934bf09d42f2770981f54351995571370210750fb18f00003e0dc0aa0db0762b809b3e159c0004645c421c30747742f51550d50e51743413b3fb10102909c2473b71732490d607035e09452349724f0030cc13a51928907517a01800f3f44e902107618500a1f50171570a127a00003e0aa0db3cf22641b22903b0a70b20224f500b4a70c301d01901504d06d27c13610c46602006610915a0060000e90f30da0674640030cc03c12351907201e29e43401800f3f44c000c0400b20752a41f602100003e0aa0db3cf22622903b40d0a70740764df23f30310417e3af53313610c03504100a1f506029f33b2bc17b0740821c20660200220450644d901800f42b42c2a41f61bd58d46610f5575193b729e43406d27c10915a07201e3f44c000c2e23064902190210c30764201742df2e32bb0060000e90f30da0674640030cc03c00003e0aa0db3cf22622903b40d0a70743000b21a90c90ec0003da2f63002f82fa6cf,
0x113000003e0a73ce1f222b1092a402002206621800714f3a125f0c54160394150734be2471c403101e3f424e51f00201a57400001005207f10115604d01501904404a05f0f355a18b1270fe05802d0b204743502107606700003e0a70061f10043e422b03a30106f1020951d10eb0002c02c42c86970f312b06b4170ac41909241a06703200003e3e460103940c2290e900924d37511e42d12d13d4d201d3a102125f0795570c54160394150734be4200c32354590241680e90b20475530b70622dc34b0a00493f834c00200146700000350b0052f204603f44a41803101e3f424e35106713f00003e0a73ce1f222b03b0db4900820741480af1810065c313c2460db1503ab0344ff0c403001901504d51f0660200222a421800703e25801f4175571420d205a03306e00924d4d20960160240b20475530b70622dc34b0a00493f834c00200146700000350b0052f204603f44a41803101e3f424e35107628f08700d2754fd13f46623535e5c81304d90ed03941501c41a0670d43a125f02100003e0a73ce1f222b03b1ba0e94750f84151044161264be06755700003e03b40c2290d214200c05a0400005f21bc1f236c6ca40d0093f908c0230212790090000dd0a75ca22b4500b20040d52f40211651360000dd0a722b47a0764900820741480af1810065c313c2460db1503ab0340b331e46600b4a70c403001901504d51f00200146700001050b0052f204603f44a41803101e3f424e0660200222a42180070760c324700d27501d3a102125f0000dd0a73ce1f122b6cb1ba47b0960af0ce2df31f51f1415c328104d0150194f51480820744903ab0340b331e46600b4a708503e0c324700d27501d3a102125f00200146700001050b0052f204603f44a41803101e3f424e0000dd0a73ce1f122b6cb1ba47b4470765c813035c13f42f51550d50e5171f55233fb1010130f71c41463271a95ca2903733a94902192332632322f136e46629202e49724f0c31932ec2b40351ad17d3f927802f05a1cb1642a41f61020d208013610c08d28b1f90e900003e0dc0671a70960bd07500b40d0d4,
0x100200146700004c50b00526710928f51927b0af07f46624709c0291011564d90181b606c24d0bf0b43312f803d0483f834c02100f3f424e06743510f00003e0a73ce1f21ba2271101a70901631290880d72dc34b0ff1171a91902052601da5b75570cd01602412b06b4170ac41909241a09b4d901800f3f424e17002d02308c04735151901307f1011563f92790e90844662471c403d0483f834c06702100003e0a71f23e422a40c1ba06f0393000db3fa12b54641854f34b55234c3320f205541503824d0564164d40374be06714205a00003e1bc1f23e422a40c0393002280841350a40db0160242e75b755703306e0301d304401901504d13616505010202d02308c0475530864170ab4190ad41a00200146700000350b0052673513f93320f205541503824d05641642f1a52750374be0d20af28f51946624709c0294d901808401307f1011561090bf0b43312f803d0483f834c02100f3f424e06700003e0a73ce1f21ba03b10f0190300db43506906c00b4a705802d14205a16802402308c0475530864170ab4190ad41a00200146700000350b0052673f933201504d13616505010235151901307f0c301d00946624709c02910115638f01800f3f424e0f205541503810905641642f1a52750374be00c24d06702100003e0a73ce1f240d0af0744ff4662471c402308c0475530864170ab4190ad41a3f93320f608503e0220200662a42180570821484903ab0dd0af0ce0065c328131f59b06c24d00200146700004c50b0052670210000dd0a73ce1f122706f3d910212733e03609516d17855a1b02453b102c55715b2422062b00f50bf0b43312f82bf0c20a30b125104204b44a4182861611b11630900710c41102b62471c40880d72dc34b06702100003e0a73e430103b06f1b641b1ba5890db05812b0a308b01f4171b10f005d4191060a610016828f08700d2754fd4d913b03941501c41a0d43a125f0210c31021420e91cf0b20475530b70622dc34b0a00493f834c00200146700000350b0052f204603f44a41806903101e3f424e35106713f4350db4d205a46623535e5c8,
0x146700000350b00511e1470493f834c56717730403606f23a11303f44a41843547518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa55711045709b02d28f08700d27513f0bd13010f4662f94d90ed03941501c41a0670d43a125f02100003e0a73ce1ba22b3004513e541b12102c1805570064435c618a1f20e00fc3591333ce0000033391d700003e3ce4180391822c41806923e000511e1f322b0f355a56705f0f428c03606f08904e01501910905d41945728f08700d27513f07f1011564662f94d90ed03941501c41a0d43a125f0210761690622dc34b43547518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa06755700003e0a71f31ba22b30045141b3e111016329d1a90a404409b02d0900ca01602403000044c2f61bc1ba06f2f83004513e14451091a701602409016312905d4190ff11713545702d0b20475530b70622dc34b0a00493f834c00200146700001050b0052f204603f44a41803101e3f424e28f08700d27513f2274662f94d90ed03941501c41a0d43a125f0210000dd0a73ce1ba22b3001f10af0e92793e40430f205541503824d10905641642f1a52750374be3323f908c0230db0af42024709c02916811e0210475530b70622dc34b0a00493f834c00200146700000350b0052f204603f44a41803101e3f424e35151901307f10115606700003e0a73ce1f210f12b0a308b04204b44a4181b10f00880d72dc34b1060a603d0483f834c43507955719c1de3af24b0bf0b43312f812a1a448f2fa0581000c324709c02910115606702102400003e0a73e440c3015944510db08c02302d05812b06b4170ac41909241a0db28f46624709c0294d90181995570bf0b43312f803d04800f0210473f92790e95530b70622dc34b0a00493f834c00200146700000350b0052f204603f44a41803101e3f424e35151901307f10115643510f0af0f205541503824d10905641642f1a52750374be06711000003e0a73ce1f21ba11e04a05f0f355a5671270fe05802d02308c0473f933204401901504d1361650501023510db5530864170ab4190ad41a,
0x10763504ec4b112b00200146700000350b0051231690622dc34b1470493f834c56717730403606f23a4d94573e03a125f11303f44a4180e41540b206411002f05a0214662f90af43547518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa06710f55700003e0a73ce1ba22b3000070071724b90212182a40000dd0a722b47c1100cb11011e13312116d00003e3ce4164180391822c41806920051231f31b009555a0f402c55735900003e4164180391822c41802c22c81212823382a71b916c5c608928c35602c1095570060005c300300501a0c01e216600003e3ce4164180391822c41800053e151811022b1f30f41a80001848de4160393e114b17d1091d60605805571ce1cf0af0030050cd17001602423a13511045702d28f08700d27513f0bd13010f4662f94d90ed03941501c41a0670d43a125f02100003e0a73ce1ba22b3004510640605800501cd0af12851c0680ba07c07d04401901504e5b407614c1190970200222a42180070450644b100200146700000350b00510945709b02d28f08700d27513f0bd1304662f94d90ed03941501c41a0d43a125f02143547518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa06710f55700003e0a73ce1ba22b3004513e511002c55708f0b020316e1190970200222a42180071c301f41709b02d5880ca01602403001901504e11f4352ef3ce1d711303f44a4183ff21f33a47118e18907b0081f70060005c35c618a1f20e00fc11046500300501a0c007201e3f424e12107623a45728f08700d27513f0bd13010f4662f94d90ed03941501c41a0670d43a125f02100003e0a73ce1ba22b3004513e50051092511c616329d0b10c80cb1410005c301a0c01a828c0890605802670af00300522d1da5b72030eb05f04e01501910905d41945707601602412143547518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa55701f41728f08700d27513f0bd13010f4662f94d90ed03941501c41a0670d43a125f02100003e0a73ce1ba22b3004513e50053e11102a40200220973504ec2180070450644b1002001,
0x13df2755190291011564d90180fb02f05a10f09a0bf0b43312f803d0483f834c02100f3f424e06700003e0a73ce1ba30018140f12d0300ca01602458802c1fc39e1e800711303f44a4181690622dc34b1470494352e75b75570af01901504e13616500a12f0235b80e43f927903212d0f205541503824d05641642f1a50374be28f0bd1304662473df27551902f05a10f0291011564d90182ce26712309a0bf0b43312f803d0483f834c02100f3f424e06700003e0a73ce1ba30000513a02203e0854ff0740821324903ab0a122528f0bd06a4662473df27551902f05a0291011564d90181204164154be0bf0b43312f803d0483f834c00f3f424e0200972a42180170b008f28c5570893e404300c24d06702100003e0a71f31ba22945118040f12f1360150190300ca58904e16500a05f0eb2030160240235b80e43f927903228f0bd1304662473df51902f05a0291011564d90182ce1230bf0b43312f803d0483f834c02100f3e404307201e3f424e10f0f205541503824d09a05641642f1a52750374be26706700003e0a73ce1ba30000518112d0f205541503824d05641642f1a52750374be00a05016522005f0c751c0680ba07c07d12116d17730421811e3504ec4b112b00200146700000350b00500711303f44a4181690622dc34b1470493f834c5670af03606f43547518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa0675571541ae02f05a10f09a00003e0a73ce1ba30041b1230f209150e50d42f34a3d30170570000dd22a3da4105f711e23a4d90c328d01800f3f424e04204b44a41812a1a448f2fa19058d46624709c0291011560670213b23b300003e0a71ba3001801830af17712330455700003e3ce40a4164180392c41800051820070b20e402d05822206411018707643547518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa55728f08700d27513f0bd10f2b600723535e5c81304d90ed03941501c41a0670d43a125f02100003e0a73ce1ba22b09a02204509a0200970210000a71f306f47d30141006405f0c712116d40b51c0680ba07c07d,
0x10230db4202473df27551902f05a0291011561681280210e412b11303f44a4181690622dc34b1470493f834c43547518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa06755710f00003e0a73ce3e402002214f19c1de12a1a413d3504ec4b112b11303f44a4181690622dc34b14704943500200146700000350b0051230ec28f0bd1302b62473df2755190291011564d90180fb02f05a0bf0b403d0483f834c00f09a02047518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa06710f55702100003e0a73ce1ba12813618716500a0890b500711303f44a4181690622dc34b14704956703606f0ec28f0bd1302b62473df5190291011564d90180fb02f05a0bf0b43312f803d0483f834c02100f0203e404307201e3f424e10f0f205541503824d09a05641642f1a52750374be26706700003e0a73ce1ba0051235b802302d0580210e43f91400000dd0aa1f306f22a30141a0ec00a16551d1360150193db12851c0680ba07c07d04e5b407201e13d0220450ec4b113500200146700000350b00513a1a912d0880d72dc34b1900160242052601da09b02d0235b80e43f914028f0bd1304662473df2755190291011564d90180fb02f05a09a0bf0b43312f803d0483f834c00f3f424e0670214352e75b755714d12310f00003e0a73ce1ba3000202a402009721811e0000dd0a71f322a3da70441013d1a70901631290ff11700044c44e1bc1ba06f1b62fd12d13d13000200146700000350b00513a04e12d0235b80e402f05a10f3f914006709a12302100003e0a73ce1ba30018114d0f205541503824d05641651120a0374be0322793320000dd22a41a74414000a16551d51c0680ba07c07d17002d0cd1360150190300ca01602458928f51907f46624709c0291011564d90180fb02f05a10f09a27e1f15740bf0b43312f803d0483f834c00f3f424e0210000dd0a740414e0081ba30000318140e5be45113d1a90c942b42c07108503e5894370ec0450220200972a421811e5275681e40f34223b105f4ef00513a35225419644743506e03307201e28f0bd130466247,
0x119c1de3af24b01800f3f424e12a1a448f2fa06702100003e0a73000af06d3580a556348e01901504e13616500a12f22d13512d0880d72dc34b1902052601da5b75570af12a1a448f2fa02d01602402308c0e43513f914028f0755190134664d90182ce0bf0b43312f803d0483f834c00f3f424e0000fb3e404300c0f205541503824d0db05641642f1a50374be05327505207f24709c02910115606702146412300003e0a73008de11d2402023580a51703de4ad1e50715894370cd46600044a0741ba06f3006d91b614e0091810af49e51a5a44de3ad49f0030af0003cf0051081085a00085740000003cf0058de0af0332540af07512302000003e0a730041b0fb4ad3de2402023580000a51351e52510b12af46407a1a912d05d41901602409b02d0b20e402023a45724112301f4170734be28f42008700d27513f07f1011564662f94d913b03941501c41a0670d43a125f02100003e0a730022b0db2df0001221430a512b17413346409e1211690622dc34b1470493f834c56716d17730455703606f43533311207201e3f424e11303f44a41835151901305207f10115606712300003e0a718241b02013d02203e0f63504ec4b100200146700000350b0050fb0ec0c309a01800f04204b44a4180880d72dc34b03d0483f834c0210200db4202473df27551902f05a02910115612847518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa06710f55700003e0a73ce12313618716500a0890b500711303f16906214704956703606f0ec0c309a01800f04204b44a4180880d72dc34b03d0483f834c0210204202473df51902f05a0291011561283e404307201e3f424e10f0f205541503824d0db05641642f1a52750374be26706700003e0a73ce0050fb0b20e402d05822206411018707643547518310b3312f81c81523af24b07201e3f424e1ac11d48f2fa10f5574200c323545909a3a102125f01f41705d41901c41a06712802000003e0a73ce22b0db5531c503a00200146750b0054e30000120e100e3c50bc31206100044244044c44e3ce1bb3e507109a1400b23f908c,
0x129d0fc0e02dc34b0d103b04208b0c82f244a4181453ca1be0bf2103dc20b12e2df37d18918e1410005c300328100501a0c00c71a94384660951d14220eb3b142b42c42a10b0fb0ae0d70213312f805c19105a3c710115606710f00003e3003ce1ba1f207407140c1ec00518169710d16229b0cd31d4660003001ba0740711814433d61b610b15e0810880bc1c60714370350aa11505103d0611a73f834c3cb02158944a4183af24b2dc34b0b801d0cd00b00e4660000dd3001ba1f20741f40710a51ec0051814420fb0a70183963790210631340663af24b48f2fa0410142a421811e35d4b104313616500a38d51c0680ba07c07d12b06b4170ac41909241a00200146700000350b0050db0f81ba30155703606f12618b0fe0f205541503824d05641642f1a52750374be0af3f424e05c19105a10115606710f00003e1bc3ce22a1f20391f441b0071941d93155573ce1d73673b20060005c300300501a0c05c618a1f20e00fc4c500706b4170ac41909241a06718b0fe03606f00003e3ce03922941b0050db15f2fd0000a50dd0aa1f23ce1f42270af1420480670af43505a0b400003e3001f20380d71a92501f821b10d21c0003001bd0b44755422f854424b38f24e54c2fa06755700003e03b36d0af00c3e404324d0000dd03822904828d01124d01f4170734be4660c32f90000dd3001ba06e22b02013618716500a0890b50200ec35105228f07551901307f2b624709c0291011564d90181200bf0b43312f803d0483f834c02100f3f424e0af3e404300c0f205541503824d0d705641642f1a50374be05312327506700003e0a70640ae0cc5b410805f28c55708f34806411018310b3312f81690622dc34b08918707628f0750872b624700d2754d913b03941501c41a0d43a125f0210af43533311207f10115607201e3f424e11303f44a41824112313f06700003e0a722b0d70b12082513531a912d0880d72dc34b03d0483f834c46609b02d4d907a01602402308c0e435151901307f0103f91400db0fb04204b44a4180c32e824709c02910115649900311d0751230bf0b43312f8,
0x11264be06700003e3ce0a52295cb0032c41f111004208b0c80cd03b04655300300500126b50b0b70a00470350aa3c711505103d0611a73f834c15e0810880bc1c60715894374662dc34b44a4180210000dd3003ce1ba1f20740710a51ec5cb0031811b610b42c11d20720808b4940084653cb46609f03a04203b04644a4183af24b2dc34b0310a701810b2600213f424e05c19105a10115606710f1103c75100cb1410005c301a0c010d00300536720522d0fb1da5b75571203934340320d700003e3003ce1ba1f207407122941a0051230b008f28c08900a1651361343af24b48f2fa0172182a40140650350d10ea03b04208b0c80603b755702144a41805c19105a10115606706400003e8de1ba1f20391f40712262291ec1802c83d51f011002c1a83560001848de1802c818214b10d0060000032e41955c64704031431223980003ce0053e40fb0350aa11505103d0a61d43f834c0ea03b04208b0c802144a41811d4d90992f24940b801d22a1900fb46605c19105a3c710115606710f00b00e00846500300501a0c000003e3003ce1ba1f20740711ec0051802c22c644210b3ce0b704603b04203a2513b644a4180350e311c12a0ef11648f2fa11505103d0a61173f834c15e0810880f01290212dc34b0001d71080000dd1bc8de1ba1f20741f40710a51ec0051b62fd0fb1a91290f008808115e2dc34b0c808b04203b0ea13411d42a42b42c1102f249410b3523b12ac0330a70180fb3f424e00846500300501a0c03af24b48f2fa13616500a05f10d00c24d0d744a41805c19105a3c710115606710f02100003e3003ce1ba1f20740712291ec0051811201a91170a603d0510a03f834c0c808b04203b04644a4180210000dd3000710a52f62f82fa3d53e31f111d0140411340313af24b48f2fa2a421801711916e09514b55a05c19105a10115606706400003e1f20391f42291ec2c22c46945bc47b3d710b0810880bc1c607158943746615e13408002a03110b0a70180213f424e3af24b48f2fa2dc34b0000dd3001ba1f20741f40710a51ec18144347b1b61100351140810880f0,
0x105a0640215894370b400003e3001ba1f341b3e407103b1811200db0480f205541503824d05641642f1a52750374be26706700003e3ce22a41b0050e43f90270e41400000dd22a1f30a541a1152ed3650711c72241ff1dd02302504203b10b0410271200030053f91403931a52750320070b40d711d02044a41805c19105a12310115606710f02111500003e3003ce1ba06e1f21281935190000751f51233ce0b70810884ae4f62dc34b04603b0422ed36544a4180350e311c12a3432c448f2fa18421519c3413643af24b1451be0bf26f2870711c72241ff1dd0230250213312f805c19105a1011560670640001d710800003e1bc8de1ba1f20750054871ec1f41205530864170ab4190ad41a00200146700000350b0052670f205541503824d0564164d40374be08438f24e06714205a0b40d700003e3003ce22a1f222811d02c5570d012002302500200146700050b18211b0a13ab49005b1c258d1101c903a04203b10b0030055393f424e0410273f91231423fa1400074660200d744a41805c19105a3c710115606710f0210c300003e3003ce1ba06e1f207411503511505103d0611a709f3f834c15e0810880bc1c62510212dc34b0000dd1bc1ba1f21f40710a51ec1f01ee5841b61103302182a40140650350d11651361341df3453af24b48f2fa0ea0000dd8de1f21f40a52291ec0041f05ba10b0350e311c12a0ef11648f2fa11505103d0a61173f834c15e0810880f01290212dc34b0000dd1f21f40710a51ec1f02fd06616513602a04d51c0680ba07c07d3302182a40140664b104700200146700001050b0050000dd3ce0a52295cb0041f104109514c4b135242216e1190172182a40140411343af24b48f2fa13616500a38d51c0014e226b50b0680ba07c07d17010001611d5570030050af3b742c10b1104062be00c24d4a830a05c19105a3c710115606710f0d73b100003e3003ce1ba1f20740712291ec5cb4510031811204380b40601a942b42a0001843008de1ba22636a1811b72fa1f02fe11d13602a04d16500a38d51c0a50000100680ba07c07d0470f841500c24d,
0x10a111b0d00c70160240230253f914002136720522d0fb1da5b75571200d70f205541503824d11702005641642f1a52750374be26705c19105a3c72471c40bd10115606710f00003e3003ce1ba1f20050eb0260190300ca5880b402c02113616506700a08928c55700003e3001ba06f0a50392291b618018217c0c749005b1c25393f424e0a049400846500300501a0c00aa05103d2030eb3f834c3ab0a133f2612380c714c1190172182a402b02203e0850714370ae00c0f34223b105f00a1651360260190300ca0160240230253f91405890b40210f205541503824d11705c19105a3c72471c40bd10115610f06f0360d705641642f1a52750374be26706700003e3003ce1ba1f20051811201cf0230de0210321424d205a0b40000dd3000a51f241a22b1171420db0d74d20e405a0b400003e3003ce1f41f200541b0202a401409721811e35d4b112b06b41700c24d0ac41909241a00200146700000350b0050db04811711502006705c02f05a12806404300003e3003ce1ba06e0bd51f51d1011561360260191bc4c10573c90222112230bd1300bf26f2870711c72241ff1dd0b40c312d0230253f93320f406c5530864170ab4190ad41a00200146700000350b0050e411505c02f05a1280640210f205541503824d02005641642f1a52750374be06700003e3003ce1ba06e2281172a401409735021805751f00259c00004c05016506713602a04e05f0f355a18b1270fe43505c02f05a06400003e0061f341b0043d62273e403a0f402c5570f41611690810880f01292dc34b10e13914705103d0a611713542a42b1000160213f834c06705c02f05a06458d0b412e12000003e3001ba1f341b3e445107103b12d07136658b58c3045570c211303b04203a12d02144a41806705c02f05a0640b400003e3001ba1f307103b1801b612e02c5570f41611690810880bc1c62512dc34b10e1aa13914705103d0611a709f0213f834c06705c02f05a06400003e1bc1ba1f307103b1801b658412d1c60bc0880811694263b112733e0362dc34b07100b00e0180a707206e0333f424e06705c02f,
0x101817a1fd3f424e1ac11c12a34336925e4be02148f2fa05c02f05a0645570f44ec55304c0864170ab4190ad41a06700200003e0060081bb0751f341b0042270ce56046f1225a107b00846a3d63944522ed04203b10b3931a527503211d04702744a4184650030020830050fb2c51dd0230253f914000723536e0b40d705c19105a12310115606710f02142008400003e3003ce1f20bd0202471c40bd11506705c02f05a0ce0640eb00003e3003ce1ba0842a401409721811e3504ec4b112b06b4170ac41909241a04800200146700000350b0050d200c0f205541503824d05641642f1a52750374be0840e40200672471c40bd05c02f05a0ce06400003e3003ce1ba41b0eb0260192ba13c24613616505051f0572182a402b0221594d91a131d0b42471c45530864170ab4190ad41a00200146700004c50b00502d0160240230253f93320210000dd3003ce1ba06f0a50042270841360260191650042a00b90230de02101124d01c41a01f4170000dd1ba0740a522b0200d011b0a13ab49005b1c21c910b3931a52750320c723a4d91a131d1900cd0160242052601270603b75570af0410840b40694ec0d70271700f302d0230253f914011702000200146700000350b0050eb05c19105a3c72471c410115606710f0210bd00003e3003ce1ba1f20ce0d011b0a13ab49005b1c21c910b5393f424e0410270c736720522d1da5b75570ce0694ec0f205541503824d05641642f1a52750374be0af0160240230253f914011705c19105a10115606710f02151c0680ba07c07d0203c72471c40bd00200146700000350b0050eb0d700003e3003ce1ba1f23e50f31360260190300ca5890b402116500a38d4062be4a830a3e40430673b100003e3008de1ba06f0a500340c2291b63d81810ce3504b112b06b4170ac41909241a0172cd0b905c10710115606713010f0d20694ec00300500126b50b1424d20070d705a0b400003e3003ce1f41f200341b0201c25393f424e1484a23d907b0085db4da09555a2604650ce2df1801410005c301a0c010d0030050650142a42180170b008f05b4903ab,
0x13f834c05c08310115606706402100003e3001f20740711b60bd0d011b0a13ab49005b1c21c910b5195393f424e1080c75060c10431a500146700023a4d91a131d1900cd0160244662973221af06048e5570532754200470271700a50f34640eb02d0230253f91400840d20d705c0831011560670640210c30bd00003e3001f20748de08e13602601927d06d3581c40cd46616500a47606917508e1044163b10c74200160240230253f91400d205c0831011560640214c51095570ac4192e23060061951431225060c10431a52750670014670004640eb08400003e3000390748de06f5280f310013520706620808b0161104664201c903a04203b10b5195060c10431a52750014670005393f424e1080470a50f34640eb02744a4180230253f91400840d20d705c08310115606706402100003e3001f20748de0710bd5dd4df06d35823f30347606917508e1044164d728c1095570ac4192e230608900a1651360bd5060c10431a52750670014674640eb0840d700600019514312200003e3001f20748de0715280f31a906620842c11046642056548f2fa03a2070c81742df12214308b04203b10b5195060c10431a52750014675393f424e3f91400840d20d710804d06d3580004640eb02a44a41805c08310115606706402100003e3001f20748de07152847b0bd17716d12109241a18b0fe09e30455703606f4c50ac41933900306b4170f205541503824d08405641642f1a52750374be06704c0bd00003e30003941b0d210d3152e32bb1742df4c52e23060061951431220a512b06b4171ba30155703606f0ac41909241a5060c10431a52750670014670000844640eb00003e30003941b8de0bd08310115605c0640200674202f900003e30022b0840c31232ec1c40f701319105a0004700ab0832a401409721811e3504ec4b100312b06b4170ac41909241a0480020d200c0f205541503824d05641642f1a52750374be0ce0050830e411506723536e0b442008405c02f05a0bd06400003e3003ce0eb4751831be0bf26f28825b4153312f81c821519c34130f2ca4163af24b0720a7,
0x11a52750374be0af05c0134fd3c710115606710f02100003e1f21ba0743ce01a0fc0e02df1941d90a005103d19b16214e06631d3f834c0b70810880bc1c625103a04203b0460cb1410005c301a0c010d01036720522d1da5b755704544a4180212dc34b06705c1f906400003e1ba1bc3ce40c03941a0711b61f13e500507a16214e06631d07a2ac03300003e1ba1bc3ce40c0390711b61f10051810450350845190d10ea03b04204502144a41805c08310115606706400003e1f21ba1bc1ec0711b64421f008e1a70900bc0880811142dc34b06103d0510aa3f834c05c0130b610115606706402100003e1ba1bc0711b61ef0840e311c12a28d02148f2fa11051905c08310115606706403a00003e1f21ba1bc1ec0711b64421f044004505103d19b04203b0463ce1d744a4180a01d91940060005c301001a0c05c618a1f20e00fc0b70810880bc0450212dc34b3f834c06705c1f906400003e1ba1bc3ce0711b64420051816941f107a1b916c5c63c83af24b44a4180711c60a005103d0611a70900213f834c06705c1f906400003e1ba1bc3ce0711b60051816941f15900450480d211505c02f05a0450640f205541503824d08405641642f1a50374be0530eb27506700003e3000660350e311c12a3432c448f2fa12318421519c3413643af24b1451be0bf26f2870711c72241ff1dd0230250b40753312f805c0645393f424e3f91400840d20d70520eb1e709c24706602108310115606700003e3001f20450220450c91a91902052601da5b755709b02d4d91a131d02b2a42180170b008f0c70cd0160240230253f91400d20c30d007a4204664c50ac4193390030d70f205541503824d08405641642f1a52750374be04c08e05c08310115606706402100003e3001f207406606651905c0645393f424e0831011563f91400670840d20d70101a942b42c42a0bd07a08e00003e3001f20740710d01a70900bc0880811142dc34b06103d0510aa0350d10ea03b04203a2513b51a92d316231d22a1902052601da5b75570cd42046606651907a44a4185393f424e3f91400840d20d701008e,
0x14172f21060ff3124940084650020cc4b11680240230de0210014670000120e24590f603e0b905c10713f10115613007506401c41a06706600003e1bb22b03b06f3d60130094d201d01124d0795570c54160394150734be06706600003e1f21bc22b03b0710060350e311c12a34345648f2fa12318421519c3414510712b92b809914e00c27f2b73af24b1451be0bf3c429a2310f81163251262d02d11043312f805c06439303200616f18c4770660f205541503824d00d05641642f1a50374be0532750520131e709c24704502108310115606700003e1f21ba01a2790e95530b70810884ae4f70ac4192dc34b0a005103d3a54f909241a3f834c00200146700000350b0050483f90270412f204603b0422ed4f306b41744a4180310a701817a28a3f424e0350e311c12a34345648f2fa18421519c3414513af24b1451be0bf26f30e3312f80780210712b91163251262b809914e00c27f29a2310f82b72d02d11040f205541503824d00d24705641642f1a52750374be0af12306604505c08310115606710f00003e1f21ba3ce01302502302d0580c30130213f91400060f205316f18c47701a42f1a505541505641603824d0374be02027506605c08310115606706400003e1f21ba07404528d04203b0461742df12214344a41812a11c3722402023580000a504702746401008e39303216214e00c31d0161000580230253f91400060f205316f18c47701a42f1a505541505641603824d0374be02027506648f2fa05c08310115606706402146600003e1f21ba07407101317716d12156709e3044c50ac4193390030455570532753b709241a0e937900c24d03606f01306b41704806700003e1ba3cf2292fe41b0062e32bb0061953151742df0001221430a50604640001841ba3cf22636a40a4180392fe3e51801f08de04513602a04d06d3580a505c1f906416500a19d4270e93790004640100f841556700c24d03606f04806700003e3cf22941b1f101307a04704102708e39303216214e00c31d0161000c302d0580660230253f91400074660480f205541503824d02005641642f,
0x107403a00201b0db0324b10e91cf0230de02104800c24d0014670000120e24590f603e0b905c10713f10115606713007506400003e1bb22906f22b00608f0b00172182a40140650350d128c5570ae05f08900a1651361340633af24b48f2fa0ea03b04203a1c504500706d5190fb07500201b4ec0014670000120e236e4660311fd16214e00c24d0664ab0180063f424e01a02144a41805c08310115606404806705200003e1f20740710081361345193934340323af24b48f2fa15e0810880bc3c53ce5a00080212dc34b05c08310115606416500a11f4650483ff15a4042bc1415c30cb0024ec0014670000031d80e245901a00c24d06700003e1f222907141a3e53d71f03d40450613124940e100e0084650014670000e236e10b01203d0510aa0350d10ea39343403200746607506d04851905204603b04203a1c504501a44a4183f834c05c08310115606706402100003e1f20740714420063b138d04001d1264be22555700651c2eb2310f841528855651607b00807c07d46949c1415c30680ba1681000580660230250214650020014670000e236e0a13ab49005b1c21c910b0031d83934340320410273f914000746606d5192f20750e100e01a05c08310115606404806705200003e1f20740714423d40450260193db46604a06602113616500a05c08310115606706400003e0742294423d843c40e0060de05c10713f10115606a2750520640230064664d201f41701124d05d41901c41a06743504502100003e1f207407122b06d1360260191650040e80c503907301b0014670000120e236e18b0fe05802d0660f603e0b90c30064664d201f41701105d41901c41a0230de0214350450f205541503824d05641642f1a52750374be0af05c06407501a51908310115606700003e1f207422805205812b0a308b04001d1b10f01060a610016809a07519b06600003e1f21bc36c44044244c44e4510390710060b10a31a655714b16003306e0661c52c607500201b4ec0014670000120e236e2c901301124d01a01f4170670c300646600003e1f207422b03b0451b20a30b11c501f,
0x101301f41700201b4b11680240014670000120e236e4660f603e0b901703a05802d0230de06705c02f05a00806402106600003e07406f22b0410b10a32ef0661c52c610800003e1bb06f44000540c03b0134350690132c901124d06701700003e07406f22b40d03a5530864170ab4190ad41a0020014670000e24590f401b0120e407511505c02f05a00806406c0f205541503824d03b05641642f1a52750374be06703a00003e1bb22807100705812b0a308b0071b10f01060a643503a10016809a01124d01f41705d41901c41a0750230de06705c02f05a00806402106600003e1bb07122b03b13602a04e16500a22255701a11502005c02f05a00806404806704500003e0741ba0170140972a421806701705c02f05a00806400003e22941001a05751f51d1301011561360260190300ca09f2182a402b02203e0852510b10a306604203b1130c230455701a0414660160240230253f933244a4180c303a0f411506c5530864170ab4190ad41a00200146700004c50b0052670530210f205541503824d02005c02f05a00806405641642f1a52750374be06700003e0741ba2280451a70901631b10880811691612862dc34b0ff10606603d0511471391aa3f834c06705c02f05a00806402100003e1bc1ba03b06f1b61830410ff1061a70901631b10660880811694262dc34b03d0511470fd1d209512733e0363524223b13f834c06705c02f05a00806402100003e1bc1ba41b3e403b06f1b618101a04208b0a306603b1130c230455703306e00715c26e01a44a41806705c02f05a00806402100003e03b07103a11c12a0ef3260660211ac48f2fa06705c02f05a00806400003e07141501a01801d0400664ab07202f05a0083f424e06702100003e07140d00710b0123930320410273f914000721c0482f20b814e00c03b0422ed4520c838206b4170f205541503824d23545905641642f1a52750374be0af07512306635501a03a02144a41805c08310115606706400003e1f200802502302d0580660213f914000746607500601a0c300804805251905c08310115606706400003e1f2,
0x104115527250b14a3ac0f20c601a0be25c05c17f08d2ce0283c70170130000741ba0dc0a42281f241a3ce03e37b00500004c0dd27a0571570501f51e129e05c1f408d5a50000dc0a41f23ce1f45f32270282741ee21200802114a3ac05c17f42f03a0131370280000741ba0dc0a42281f207141b03b0f209115701a09d0981f51d500700022a2283cf22622c03a2f61b42482620211493aa05c17f42f0f20c601a0be25c3774ec00200146700000350b0050fb0383c714201f05a0060170130000741ba0dc0a42281f207141b3ce0281543190604d300300523022d18b2fe1493aa05c17f42f0f20c601a0be25c01702801309c08a0a200721020639c2be19c2b12d256644712a0ef32640930a28c2c130c11a1384240110210001ba0dc0a422807141b3ce1f43013e503805c1f408d5c50bf0215a50000dc0a422a3ce1f46f940e43d6fd70922702824f39207e2e050b01108d0774d432f2d82d93ef0070000dc22a2283ce36d01f4a512450e00022301a1b608d06c0f251503850d42f5171c00002280dc22a3ce5f201727250b0d313f02f05a02e49724f05c0ed08d25f0001ba0dc0a422b0130c104300700003900c36e00600059c0080280430110004040072690110001bd0060060ce00500146700004c50b1152670531dd0230253f93320f205541503824d00d24705641642f1a52750374be06700705c02f05a00806402100c00003e01113602a04e16500a22255701a11500d24700c27505c02f05a00806404806700003e2290072b809b2620660711c72241ff31311500d24727506705c02f05a00806400c00003e1ba5940060c303b00601701100700003e07400c4b112b06b41700c24d0ac41909241a35d01a0430020014670000e236e46601b0120db07501704801111506705c02f05a00806400003e07422a0070241685530864170ab4190ad41a0020014670000e236e46601b0120e40750ec0660230253f93320f205541503824d04105641642f1a52750374be06705c02f05a0080640210c300701700003e0742280111360260191650040e601124d0c54160394150734be,
0x133202202b2a41f601902613610c08d5a503802114201f00a03505a0060110000741ba0dc3ce1f22270044232c004d1184460d50210bb0c431e00b00e1790310590142a41f605b49021941013f04f0273f92780f10f920f1c10030051420354d205a03427a0041f50c34cf0060ee13e08002a13610c00820107e2e050b12c49724f08d25f0130110000741ba0dc3ce22b00a50b14404340011800a1f511a0324bf2e007e09452308d4340110000dc2290350361db1ae1541493aa28c14404346116b34a16a24a13810315312527742f03a01313703505c02f05a03e0110000741ba0dc0a42280380d42b214e1a95ca1b42f632b3492332632322f10085c950b0931ee27414a3ac41115d1a025523828530926d2592733c134031a2f729541b28c46116b34a16a24a0361db1ae1541493aa13810315312527742f01119701701303b05c02f05a03e0210000741ba0dc0a42283ce0354232c00501f511804e01501903537701800f0fa10a0d624920107e2e050b49724f1ec17b1310b307408213220f1c10030054902190c303802113610c0ee07201e3f44c008d5a50f20c601a0be25c01701305c02f05a03e0110000741ba0dc0a42283ce22c03b0b84a700b1a90a404442c0ca0060304d90000741ba3d744206f3002f81b24450350c40bb04a01901504e1182c00501f513610c31e0f10f925200600b00e01800f3010361db03507408213220f1c10030050ee07201e3f44c001149021908d5a50f20c601a0be25c01701305c02f05a03e0210000741ba0dc0a42283ce22c0710380cd00b00e0b837701d01800f3f44c005c02f05a03e02100602c2c130c36236311a0110383c71ce4bf08d5a50f20c601a0be25c0170130000741ba0dc0a42283ce22c07141b03503c15312527727316b34a1541493aa05c0350b651917f0dc0a80a92530871c404102142f03a01313703b0000741ba0dc0a42281f203e42f2530871c40410214fd0f20c601a0be25c0283c70170130000741ba0dc0a42281f23ce03b2741ee09302114a3ac05c17f42f03a01313703e03b0c30000741ba0dc0a42281f206e,
0x10ff10603d0511472e64ee0ad41a3f834c0210c308a0a201000a11a11501100200146700004c50b0052673df1e71120af4770075190f205541501a02005c08300905641642f1a52750374be04800c1011560040000741ba0153572520060001ba18530001011e1cf0230253f93320211ce5530864170ab4190ad41a51f04c05016513602a04e1184002182a40140972441e45b70110000dd0a52271f355e00800318400a4074e840011844604411a05802d0a30b12510c403001901504d13616505010201602402308c0475530b70622dc34b0a00493f834c00200146700001050b0052f224104603f03101e3515190833f93320f205541501a00a05641642f1a52750374be0c328d01800f3f424e04204b44a41812a1a448f2fa02114204800c3ef05a11200707f1011560040060110000741ba0a70091a70160240b20475530b70622dc34b0a00493f834c00200146700001050b0052f204603f44a4180f52b020639c2be0394150ff1062e63bf30130803101e3f424e0ee00924d09624135113f07601114204800c4d205a11200707f10115600601c41a0001ba0dd0a706f22b00a01d0350000741ba0dc00402c14404346116b34a0331a015d19633d37015c20d3161e00da0540e51a51a316a24a21429327617c1982fb51917f2001bf1971c01c93452cb4a52f529451342f03a00a1370040380110001ba0740dc22801d41013f04f0273f927820107e57014404301117312c49724f08d25f0000dc0a53cf22b00a0d52701eb1a91ea22f1e922e2300df0c32161031382855992f23604083cd3452cb4a52555000931c40872130e51a500146700000300502c46102f05a16b34a16a24a0331a015d1bf19701710e39f3182f529451315c20d31617c1982fb1252771e600a23d23e08d24f49712c20107e2e050b01101d0380350210000741ba0dc3ce0041a50e50544fd3c703842f0f20c601a0be25c01700a0350040000741ba0dc3ce1f201d4232c00501f51184460bb0c431e00b00e0f10f920f1c104c0740d84902190ee04001d0180a70311b61713c73f44c00170c345a0230253f9,
0x101b0122f207504603f44a41803101e3f424e35151908311207f0c308a0a200742000909c02910115602105641642f1a52750374be04800400c0000740a700a5861382850c311159901b2f23604083cd3452cb4a525550002c46102f05a16b34a16a24a0331a015d1bf19701703507510e39f3182f529451315c20d31617c1982fb0931c40872130e51a50210014670000121e600a23d23e08d24f49712c20107e2e00e200801501100e00f0000740dc0040544fd51917f0750150e51a50f20c601a00a0be1c01054a50355a500400f0000740dc1f200e01800e0e10c310a0fa07e2e00e20080114200d60d949724f0a70311b60f251501a50d42f51717151908002a13610c3f44c008d01703500a07501500f0210000740dc1f20e000400e0e117908310100403105902a13610c0142a41f605b49021907541013f04f0273f927820112c49724f00f0c315808d25f00607e2e00e20080150110000740dc22b00a0d42b214e4200931ee27414a3ac41115d1a025523807501528530926d2592733c134031a2f729541b28c46116b34a16a24a0361db1ae1541493aa1381031531252770111970f20c601a25f0be1c01054a50355a500a05c02f05a0100210000740dc0a400f01800e0e13770f251501a50d42f5170c310a0fa4200d624920107e2e00e200801149724f00f3f44c008d01703500410107f11200707501505c02f05a0100210000740dc0a40e000a0c308a0a200742000d3fb15808d25f00607e2e00e20080150110000740dc72f22b0041552720e200801551914a3ac0f20c601a0be1c01054a50355a505c17f00400a0000740dc0a41f201002c2551b608f26d3dd3a43680571572c71642a41f60331a014e2b21ca0e73f44c00cf0b51381eb2ee1fe0501f514608013610c08d0c32ec5190280170750f251501a00450d42f5170354200150110000740dc0a41f20e000a1013fb00d02909c08a0a20074200c315800607e2e001102105c02e2720e200801313f49724f08d25f0000740dc0a41f222b0041a70060160240230253f93320f52b02060bf1be18339c4e425b3312f8,
0x100e0000a400111200700d0001f300047700700600100201a00500a0000003cf0090f200101a00a00200600500900022600802900800c0000a700e1e700800b00c0005b500d08300c0000ab00b42f00b00022d00603700600022500505600500022100205500200021f00110100100047100c1a50000000e100b04800300c0002290094be0030005fb0064160030005ef0054150030005ed00215600300072f0012750030005eb00000219201b2f21440433604083cd3452cb4a525502c4610331a010e39f3182f515c20d52009e4311a700600b40d0d43460904af38b4133d54e14b02d641429451302100d12527716b34a2281a316a24a37021429327615d1bf1971c031617c1982fb1e600a2d82d91011e700811200708d24f4970d900105c02f05a00000e0110000dc0030361db1ae1541493aa28c14404346102f05a16b34a16a24a13810315312527742f03a00a03513700900e0110000dc0a700037b0000030053c134031a2f730926d25927328528c46102f05a16b34a16a24a0361db1ae1541381031534e50ca0060164b21b42f61493aa1314b332b34929541b2b30d52f41252771e600a08d24f49724900102120107e2e050b01100e00d32f2d83ee2d95411010290080000dc0a73ce0090712b93852b826327f2322b72330fa07e5701440430111424d403a00a03513705a00d0060750090000dc1f200e5293852322632333870fa07e2e050b01114201f00a03505a00600d0000dc1f23ce0090d600902100071700109c0010210006f800823500800d00022b00a07000800d00045900912300d0001f500424700d00043a0010c308a0a24203df1e71120070af5190241685530864170ab4190ad41a0020014670000e200801b0122670750150230253f93320f205541501a00905641642f1a52750374be04800c05c08310115600400a02100007400d4970d90d602105c08310115600a34d05e10a0fa07e2e00e20080110c308a0a200742001500d27500400007422b0093323f908c0230f205541501a0b20470241685530b70622dc34b0a00493f834c0020014670000e2008,
0x10af00100300b00000900400800000005c00b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 12 c_Sw_3 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨4, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨1, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 4 5 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 5 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (21 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 6 => (41 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (41 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_101557__k9.Helpers

theorem PEqualNP.Outside.V_meta_101557__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304885142143696044516185890357248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304885142143696044516185890357248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101557__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_101557__k9.Helpers.lower_0⟩
