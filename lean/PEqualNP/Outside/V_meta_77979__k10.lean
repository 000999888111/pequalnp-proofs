import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77979__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (16918027640609237120 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3938510976 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (59520 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 5 → Bool) : Bool := (3939035264 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (59520 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [13, 14]⟩], 15⟩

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


/-!
  Symmetry + Dep-After-Kill + 3-Gate Elimination Addon for `LinkN.enc2` (`n = 4, s = 6`).
  Reuses `LinkN.exists_nf2`, `LinkN.meas2`, `LinkN.NF`, `LinkN.LexNF`, and `stepGate` from `gate_elim_raw.lean`.
  ZERO custom `inductive` types (100% auto-merge compliant).
-/

section LinkNSym4

open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

theorem exists_min2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} (h : ∃ M, LinkN.Valid n s g R M) :
    ∃ M, LinkN.Valid n s g R M ∧ LinkN.NF n s M ∧ LinkN.LexNF n s M ∧
      (∀ M', LinkN.Valid n s g R M' → LinkN.meas2 n s M' < LinkN.meas2 n s M → False) := by
  classical
  have hex : ∃ m, ∃ M, LinkN.Valid n s g R M ∧ LinkN.meas2 n s M = m := by
    obtain ⟨M, h1⟩ := h
    exact ⟨_, M, h1, rfl⟩
  obtain ⟨M, hv, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', LinkN.Valid n s g R M' → LinkN.meas2 n s M' < LinkN.meas2 n s M → False := by
    intro M' h1 h3
    exact Nat.find_min hex (hm ▸ h3) ⟨M', h1, rfl⟩
  exact ⟨M, hv, LinkN.nf_of_min2 hv hmin, LinkN.lex_of_min2 hv hmin, hmin⟩

def swapWire (a b k : ℕ) : ℕ :=
  if k = a then b else if k = b then a else k

def swapRow (a b r : ℕ) : ℕ :=
  if r.testBit a == r.testBit b then r else (r ^^^ (1 <<< a)) ^^^ (1 <<< b)

def swapModel (a b : ℕ) (M : LinkN.Model) : LinkN.Model where
  op i := M.op i
  s1 i := swapWire a b (M.s1 i)
  s2 i := swapWire a b (M.s2 i)
  so := swapWire a b M.so
  w i r := M.w i (swapRow a b r)

theorem swapRow4_lt : ∀ a < 4, ∀ b < 4, ∀ r < 16, swapRow a b r < 16 := by decide
theorem swapRow4_testBit : ∀ a < 4, ∀ b < 4, ∀ k < 4, ∀ r < 16,
    (swapRow a b r).testBit k = r.testBit (swapWire a b k) := by decide
theorem swapRow4_invol : ∀ a < 4, ∀ b < 4, ∀ r < 16, swapRow a b (swapRow a b r) = r := by decide

theorem swapWire_le {a b k m : ℕ} (ha : a < 4) (hb : b < 4) (hm : 4 ≤ m) (hk : k ≤ m) :
    swapWire a b k ≤ m := by
  unfold swapWire; split_ifs <;> omega

theorem swapWire_eq_ge {a b k m : ℕ} (ha : a < 4) (hb : b < 4) (hm : 4 ≤ m) :
    swapWire a b k = m ↔ k = m := by
  unfold swapWire; split_ifs <;> omega

theorem sv_swapModel4 {a b j k r : ℕ} (M : LinkN.Model) (ha : a < 4) (hb : b < 4) (hr : r < 16) :
    (swapModel a b M).sv 4 j (swapWire a b k) r = M.sv 4 j k (swapRow a b r) := by
  unfold LinkN.Model.sv
  by_cases hk : k < 4
  · have hsw : swapWire a b k < 4 := by unfold swapWire; split_ifs <;> omega
    simp only [if_pos hsw, if_pos hk]
    have h1 := swapRow4_testBit a ha b hb k hk r hr
    exact h1.symm
  · have hsw : swapWire a b k = k := by unfold swapWire; split_ifs <;> omega
    rw [hsw]
    simp only [if_neg hk]
    by_cases hkj : k < 4 + j
    · simp only [if_pos hkj, swapModel]
    · simp only [if_neg hkj]

theorem valid_swapModel4 {s a b : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (ha : a < 4) (hb : b < 4)
    (hsym : ∀ r < 16, g (swapRow a b r) = g r)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M) :
    LinkN.Valid 4 s g (· ∈ List.range 16) (swapModel a b M) where
  op_lt j hj := hv.op_lt j hj
  not_eq j hj h := by simp only [swapModel] at h ⊢; rw [hv.not_eq j hj h]
  s1_le j hj := swapWire_le ha hb (by omega) (hv.s1_le j hj)
  s2_le j hj := swapWire_le ha hb (by omega) (hv.s2_le j hj)
  so_le := swapWire_le ha hb (by omega) hv.so_le
  w_eq j hj r hr := by
    have hr16 : r < 16 := List.mem_range.1 hr
    have hr' : swapRow a b r ∈ List.range 16 := List.mem_range.2 (swapRow4_lt a ha b hb r hr16)
    have e1 : (swapModel a b M).sv 4 j ((swapModel a b M).s1 j) r = M.sv 4 j (M.s1 j) (swapRow a b r) :=
      sv_swapModel4 M ha hb hr16
    have e2 : (swapModel a b M).sv 4 j ((swapModel a b M).s2 j) r = M.sv 4 j (M.s2 j) (swapRow a b r) :=
      sv_swapModel4 M ha hb hr16
    rw [e1, e2]
    exact hv.w_eq j hj (swapRow a b r) hr'
  out_eq r hr := by
    have hr16 : r < 16 := List.mem_range.1 hr
    have hr' : swapRow a b r ∈ List.range 16 := List.mem_range.2 (swapRow4_lt a ha b hb r hr16)
    have e1 : (swapModel a b M).sv 4 s (swapModel a b M).so r = M.sv 4 s M.so (swapRow a b r) :=
      sv_swapModel4 M ha hb hr16
    rw [e1, hv.out_eq (swapRow a b r) hr', hsym r hr16]

theorem pad_swapModel4 {a b j : ℕ} (M : LinkN.Model) (ha : a < 4) (hb : b < 4) :
    (swapModel a b M).pad 4 j ↔ M.pad 4 j := by
  have h1 := swapWire_eq_ge (k := M.s1 j) (m := 4 + j) ha hb (by omega)
  have h2 := swapWire_eq_ge (k := M.s2 j) (m := 4 + j) ha hb (by omega)
  simp only [LinkN.Model.pad, swapModel, h1, h2]

theorem ind_swapModel4 {a b : ℕ} (M : LinkN.Model) (ha : a < 4) (hb : b < 4) :
    LinkN.ind 4 (swapModel a b M) = LinkN.ind 4 M := by
  funext j
  unfold LinkN.ind
  by_cases h : M.pad 4 j
  · have h' : (swapModel a b M).pad 4 j := (pad_swapModel4 M ha hb).2 h
    simp [h, h']
  · have h' : ¬ (swapModel a b M).pad 4 j := fun x => h ((pad_swapModel4 M ha hb).1 x)
    simp [h, h']

theorem meas2_swap4_lt {s a b j0 : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (ha : a < 4) (hb : b < 4) (hj0 : j0 < s)
    (hsym : ∀ r < 16, g (swapRow a b r) = g r)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M)
    (heq_pre : ∀ i < j0, LinkN.lexKey 4 s (swapModel a b M) i = LinkN.lexKey 4 s M i)
    (hlt : LinkN.lexKey 4 s (swapModel a b M) j0 < LinkN.lexKey 4 s M j0) :
    LinkN.meas2 4 s (swapModel a b M) < LinkN.meas2 4 s M := by
  unfold LinkN.meas2
  rw [ind_swapModel4 M ha hb]
  have hv' := valid_swapModel4 ha hb hsym hv
  have hw := LinkN.lexWord_lt_of (B := LinkN.lexB 4 s)
    (a := LinkN.lexKey 4 s M) (b := LinkN.lexKey 4 s (swapModel a b M))
    (fun i hi => (heq_pre i hi).symm) hlt s hj0 (fun i hi => LinkN.lexKey_lt hv' hi)
  omega

theorem swap_s1_ne_of_min {s a b j0 : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (hab : a < b) (hb : b < 4) (hj0 : j0 < s)
    (hsym : ∀ r < 16, g (swapRow a b r) = g r)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M)
    (hmin : ∀ M', LinkN.Valid 4 s g (· ∈ List.range 16) M' → LinkN.meas2 4 s M' < LinkN.meas2 4 s M → False)
    (hpre : ∀ i < j0, M.s1 i ≠ a ∧ M.s1 i ≠ b ∧ M.s2 i ≠ a ∧ M.s2 i ≠ b) :
    M.s1 j0 ≠ b := by
  intro heq
  have ha : a < 4 := by omega
  have hlt : LinkN.lexKey 4 s (swapModel a b M) j0 < LinkN.lexKey 4 s M j0 := by
    have hsb : swapWire a b b = a := by unfold swapWire; simp [show b ≠ a by omega]
    unfold LinkN.lexKey
    simp only [swapModel, heq, hsb]
    have h2 : swapWire a b (M.s2 j0) ≤ 4 + j0 := swapWire_le ha hb (by omega) (hv.s2_le j0 hj0)
    have ho : M.op j0 < 4 := hv.op_lt j0 hj0
    exact LinkN.lex3 _ _ _ _ _ _ _ (by omega) ho (Or.inl hab)
  have heq_pre : ∀ i < j0, LinkN.lexKey 4 s (swapModel a b M) i = LinkN.lexKey 4 s M i := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hpre i hi
    simp only [LinkN.lexKey, swapModel, swapWire, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  exact hmin _ (valid_swapModel4 ha hb hsym hv) (meas2_swap4_lt ha hb hj0 hsym hv heq_pre hlt)

theorem swap_s2_ne_of_min {s a b j0 : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (hab : a < b) (hb : b < 4) (hj0 : j0 < s)
    (hsym : ∀ r < 16, g (swapRow a b r) = g r)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M)
    (hmin : ∀ M', LinkN.Valid 4 s g (· ∈ List.range 16) M' → LinkN.meas2 4 s M' < LinkN.meas2 4 s M → False)
    (hpre : ∀ i < j0, M.s1 i ≠ a ∧ M.s1 i ≠ b ∧ M.s2 i ≠ a ∧ M.s2 i ≠ b)
    (hne1a : M.s1 j0 ≠ a) :
    M.s2 j0 ≠ b := by
  intro heq2
  have ha : a < 4 := by omega
  have hne1b : M.s1 j0 ≠ b := swap_s1_ne_of_min hab hb hj0 hsym hv hmin hpre
  have hlt : LinkN.lexKey 4 s (swapModel a b M) j0 < LinkN.lexKey 4 s M j0 := by
    unfold LinkN.lexKey
    simp only [swapModel, heq2, swapWire, if_neg hne1a, if_neg hne1b, if_neg (show b ≠ a by omega), if_pos rfl, ↓reduceIte]
    have ho : M.op j0 < 4 := hv.op_lt j0 hj0
    exact LinkN.lex3 _ _ _ _ _ _ _ (by omega) ho (Or.inr ⟨rfl, Or.inl hab⟩)
  have heq_pre : ∀ i < j0, LinkN.lexKey 4 s (swapModel a b M) i = LinkN.lexKey 4 s M i := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hpre i hi
    simp only [LinkN.lexKey, swapModel, swapWire, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  exact hmin _ (valid_swapModel4 ha hb hsym hv) (meas2_swap4_lt ha hb hj0 hsym hv heq_pre hlt)

theorem dep_after_kill4 {s a b opv j : ℕ} {g : ℕ → Bool} {M : LinkN.Model}
    (ha : a < 4) (hb : b < 4) (hab : a ≠ b) (hj : j < s)
    (hopv : opv = 0 ∨ opv = 1)
    (hv : LinkN.Valid 4 s g (· ∈ List.range 16) M)
    (r1 r2 r3 : ℕ) (hr1 : r1 < 16) (hr2 : r2 < 16) (hr3 : r3 < 16)
    (hreq : ∀ k < 4, k ≠ a → r1.testBit k = r2.testBit k)
    (hrkill : r1.testBit b = decide (opv = 1))
    (hrdiff : g r1 ≠ g r2)
    (hrnp : r3.testBit a ≠ g r3)
    (hop : M.op j = opv) (hs1 : M.s1 j = a ∨ M.s2 j = a) (hs2 : M.s1 j = b ∨ M.s2 j = b) :
    ∃ j2 < s, j2 ≠ j ∧ (M.s1 j2 = a ∨ M.s2 j2 = a) := by
  by_contra hno
  push Not at hno
  have hso_ne : M.so ≠ a := by
    intro hso
    have h3 := hv.out_eq r3 (List.mem_range.2 hr3)
    rw [hso] at h3
    simp only [LinkN.Model.sv, if_pos ha] at h3
    exact hrnp h3
  have hw_eq : ∀ i < s, M.w i r1 = M.w i r2 := by
    intro i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hsv : ∀ k, k < 4 + i → k ≠ a → M.sv 4 i k r1 = M.sv 4 i k r2 := by
        intro k hki hka
        unfold LinkN.Model.sv
        by_cases hk4 : k < 4
        · simp only [if_pos hk4]; exact hreq k hk4 hka
        · simp only [if_neg hk4, if_pos hki]
          exact ih (k - 4) (by omega) (by omega)
      have hsv_any : ∀ k, k ≤ 4 + i → k ≠ a → M.sv 4 i k r1 = M.sv 4 i k r2 := by
        intro k hki hka
        by_cases hlt : k < 4 + i
        · exact hsv k hlt hka
        · unfold LinkN.Model.sv
          simp only [if_neg (show ¬ k < 4 by omega), if_neg hlt]
      rw [hv.w_eq i hi r1 (List.mem_range.2 hr1), hv.w_eq i hi r2 (List.mem_range.2 hr2)]
      by_cases hij : i = j
      · subst hij
        rw [hop]
        have hb1 : M.sv 4 i b r1 = decide (opv = 1) := by
          simp only [LinkN.Model.sv, if_pos hb, hrkill]
        have hb2 : M.sv 4 i b r2 = decide (opv = 1) := by
          simp only [LinkN.Model.sv, if_pos hb, ← hreq b hb hab.symm, hrkill]
        rcases hs2 with h2 | h2 <;> rw [h2, hb1, hb2] <;> rcases hopv with rfl | rfl <;> simp [LinkN.gfun]
      · have hne := hno i hi hij
        rw [hsv_any _ (hv.s1_le i hi) hne.1, hsv_any _ (hv.s2_le i hi) hne.2]
  have hout : M.sv 4 s M.so r1 = M.sv 4 s M.so r2 := by
    unfold LinkN.Model.sv
    by_cases h4 : M.so < 4
    · simp only [if_pos h4]; exact hreq M.so h4 hso_ne
    · by_cases hs : M.so < 4 + s
      · simp only [if_neg h4, if_pos hs]; exact hw_eq (M.so - 4) (by omega)
      · simp only [if_neg h4, if_neg hs]
  rw [hv.out_eq r1 (List.mem_range.2 hr1), hv.out_eq r2 (List.mem_range.2 hr2)] at hout
  exact hrdiff hout

-- 3-Gate Elimination directly on `LinkN.Model` (`n = 4, s = 6`) reusing `stepGate`!
def modelGate (M : LinkN.Model) (j : ℕ) : Gate :=
  if M.op j = 0 then ⟨.and, [M.s1 j, M.s2 j]⟩
  else if M.op j = 1 then ⟨.or, [M.s1 j, M.s2 j]⟩
  else ⟨.not, [M.s1 j]⟩

theorem validGateOp_modelGate (M : LinkN.Model) (j : ℕ) : ValidGateOp (modelGate M j) := by
  unfold modelGate ValidGateOp
  split_ifs <;> simp

def stepModel (M : LinkN.Model) (acc : List Gate × List WVal) (j : ℕ) : List Gate × List WVal :=
  if M.op j = 2 then (acc.1, acc.2 ++ [.inl true])
  else stepGate 3 acc (modelGate M j)

theorem stepModel_map_append (M : LinkN.Model) (acc : List Gate × List WVal) (j : ℕ) :
    ∃ v : WVal, (stepModel M acc j).2 = acc.2 ++ [v] := by
  unfold stepModel
  split_ifs
  · exact ⟨.inl true, rfl⟩
  · exact stepGate_map_append 3 acc (modelGate M j)

theorem stepModel_len_le (M : LinkN.Model) (acc : List Gate × List WVal) (j : ℕ) :
    (stepModel M acc j).1.length ≤ acc.1.length + 1 := by
  unfold stepModel
  split_ifs
  · dsimp; omega
  · exact stepGate_len_le 3 acc (modelGate M j)

theorem foldl_stepModel_len_le (M : LinkN.Model) (js : List ℕ) (acc : List Gate × List WVal) :
    (js.foldl (stepModel M) acc).1.length ≤ acc.1.length + js.length := by
  induction js generalizing acc with
  | nil => simp
  | cons j r ih =>
    rw [List.foldl_cons, List.length_cons]
    have h1 := ih (stepModel M acc j)
    have h2 := stepModel_len_le M acc j
    omega

theorem foldl_stepModel_map_len (M : LinkN.Model) (js : List ℕ) (acc : List Gate × List WVal) :
    (js.foldl (stepModel M) acc).2.length = acc.2.length + js.length := by
  induction js generalizing acc with
  | nil => simp
  | cons j r ih =>
    obtain ⟨v, hv⟩ := stepModel_map_append M acc j
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepModel_preserves_const (M : LinkN.Model) (js : List ℕ) (acc : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < acc.2.length) (hm : acc.2.getD u (.inl false) = .inl b) :
    (js.foldl (stepModel M) acc).2.getD u (.inl false) = .inl b := by
  induction js generalizing acc with
  | nil => exact hm
  | cons j r ih =>
    obtain ⟨v, hv⟩ := stepModel_map_append M acc j
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_all_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g)
    (hall : ∀ u ∈ g.inputs, ∃ c : Bool, m.getD u (.inl false) = .inl c) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  have hex_aux : ∀ ins : List ℕ, (∀ u ∈ ins, ∃ c : Bool, m.getD u (.inl false) = .inl c) →
      extractWires (ins.map fun u => m.getD u (.inl false)) = [] := by
    intro ins hins
    induction ins with
    | nil => rfl
    | cons u rest ih =>
      obtain ⟨c, hc⟩ := hins u List.mem_cons_self
      simp only [List.map_cons, hc, extractWires]
      exact ih (fun v hv => hins v (List.mem_cons_of_mem _ hv))
  have hex : extractWires (g.inputs.map fun u => m.getD u (.inl false)) = [] := hex_aux g.inputs hall
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs
    · exact ⟨false, rfl, rfl⟩
    · rw [hex]; exact ⟨true, rfl, rfl⟩
  · simp only [stepGate, hop]
    split_ifs
    · exact ⟨true, rfl, rfl⟩
    · rw [hex]; exact ⟨false, rfl, rfl⟩
  · cases hgi : g.inputs with
    | nil => exact ⟨!false, by simp only [stepGate, hop, hgi, List.map_nil, List.headD_nil], by simp only [stepGate, hop, hgi, List.map_nil, List.headD_nil]⟩
    | cons u rest =>
      rw [hgi] at hall
      obtain ⟨c, hc⟩ := hall u List.mem_cons_self
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hc], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hc]⟩

theorem tableIndex4_lt (x : Fin 4 → Bool) : tableIndex x < 16 := by revert x; decide
theorem testBit_tableIndex4 (x : Fin 4 → Bool) (u : Fin 4) : (tableIndex x).testBit u.val = x u := by revert x u; decide

theorem stepModel_inv (M : LinkN.Model) {g : ℕ → Bool}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (i : Fin 4) (b : Bool) (x : Fin 3 → Bool) :
    ∀ k ≤ 6,
      let acc := (List.range k).foldl (stepModel M) ([], initMap 3 i.val b)
      let r := tableIndex (insertBit i b x)
      SimInv 3 (List.ofFn x) ((List.range (4 + k)).map fun u => M.sv 4 k u r) acc.1 acc.2 := by
  set r := tableIndex (insertBit i b x)
  have hr : r < 16 := tableIndex4_lt (insertBit i b x)
  intro k hk
  induction k with
  | zero =>
    have h0 := initMap_simInv 3 i b x
    have hw_eq : ((List.range 4).map fun u => M.sv 4 0 u r) = List.ofFn (insertBit i b x) := by
      apply List.ext_getElem (by simp)
      intro u hu1 hu2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hu4 : u < 4 := by simp at hu1; exact hu1
      simp only [LinkN.Model.sv, if_pos hu4]
      exact testBit_tableIndex4 (insertBit i b x) ⟨u, hu4⟩
    simpa only [List.range_zero, List.foldl_nil, Nat.add_zero, hw_eq] using h0
  | succ k ih =>
    have hsim := ih (by omega)
    set acc := (List.range k).foldl (stepModel M) ([], initMap 3 i.val b)
    set worig : List Bool := (List.range (4 + k)).map fun u => M.sv 4 k u r
    have hworig_len : worig.length = 4 + k := by simp [worig]
    have hworig_get : ∀ u < 4 + k, worig.getD u false = M.sv 4 k u r := by
      intro u hu
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [worig]
    have hnext_w : ((List.range (4 + (k + 1))).map fun u => M.sv 4 (k + 1) u r) = worig ++ [M.w k r] := by
      apply List.ext_getElem (by simp [worig]; omega)
      intro u hu1 hu2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : u < 4 + k
      · rw [List.getElem_append_left (by omega)]
        simp only [worig, List.getElem_map, List.getElem_range]
        unfold LinkN.Model.sv
        by_cases hu4 : u < 4
        · simp [hu4]
        · simp only [if_neg hu4, if_pos hlt, if_pos (show u < 4 + (k + 1) by omega)]
      · have hueq : u = 4 + k := by simp at hu1; omega
        subst hueq
        rw [List.getElem_append_right (by omega)]
        simp only [hworig_len, Nat.sub_self, List.getElem_cons_zero]
        simp only [LinkN.Model.sv, show ¬ (4 + k < 4) by omega, show 4 + k < 4 + (k + 1) by omega,
          show 4 + k - 4 = k by omega, ↓reduceIte]
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change SimInv 3 (List.ofFn x) ((List.range (4 + (k + 1))).map fun u => M.sv 4 (k + 1) u r) _ _
    rw [hnext_w]
    by_cases hop2 : M.op k = 2
    · simp only [stepModel, if_pos hop2]
      rcases hsim with ⟨hfan, hwlen, hvm, heq⟩
      refine ⟨hfan, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        exact congrArg (· + 1) hwlen
      · intro v hv_mem
        rcases List.mem_append.1 hv_mem with hm | hs
        · exact hvm v hm
        · rw [List.mem_singleton.1 hs]; trivial
      · intro u
        rw [list_getD_append_right, list_getD_append_right, hwlen]
        split_ifs with h1 h2
        · exact heq u
        · rw [hv.w_eq k (by omega) r (List.mem_range.2 hr), hop2]; rfl
        · rfl
    · have hnp : ¬ M.pad 4 k := fun hp => hop2 hp.1
      have hnoF := hnf.noF k (by omega) hnp
      have hs1_lt : M.s1 k < 4 + k := by have := hv.s1_le k (by omega); omega
      have hs2_lt : M.s2 k < 4 + k := by have := hv.s2_le k (by omega); omega
      have hgt_eval : (modelGate M k).op.eval ((modelGate M k).inputs.map fun u => worig.getD u false) = M.w k r := by
        rw [hv.w_eq k (by omega) r (List.mem_range.2 hr)]
        have ho := hv.op_lt k (by omega)
        unfold modelGate LinkN.gfun
        by_cases h0 : M.op k = 0
        · simp only [if_pos h0, GateOp.eval, List.map_cons, List.map_nil, hworig_get _ hs1_lt, hworig_get _ hs2_lt, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        · by_cases h1 : M.op k = 1
          · simp only [if_neg h0, if_pos h1, GateOp.eval, List.map_cons, List.map_nil, hworig_get _ hs1_lt, hworig_get _ hs2_lt, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          · have h3 : M.op k = 3 := by omega
            simp only [if_neg h0, if_neg h1, if_pos h3, GateOp.eval, List.map_cons, List.map_nil, List.headD_cons, hworig_get _ hs1_lt]
      simp only [stepModel, if_neg hop2, ← hgt_eval]
      exact stepGate_simInv 3 (List.ofFn x) List.length_ofFn worig acc.1 acc.2 (modelGate M k) (validGateOp_modelGate M k) hsim

theorem model_restrict_hasCircuitSize (M : LinkN.Model) {g : ℕ → Bool}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (i : Fin 4) (b : Bool)
    (hnc : ∃ x1 x2 : Fin 3 → Bool, g (tableIndex (insertBit i b x1)) ≠ g (tableIndex (insertBit i b x2))) :
    HasCircuitSize 3 (fun x => g (tableIndex (insertBit i b x)))
      ((List.range 6).foldl (stepModel M) ([], initMap 3 i.val b)).1.length := by
  set acc := (List.range 6).foldl (stepModel M) ([], initMap 3 i.val b)
  have hinv := fun x => stepModel_inv M hv hnf i b x 6 (le_refl 6)
  have hso_lt : M.so < 4 + 6 := by
    by_contra hge
    have hso_eq : M.so = 4 + 6 := by have := hv.so_le; omega
    rcases hnc with ⟨x1, x2, hne⟩
    have e1 := hv.out_eq (tableIndex (insertBit i b x1)) (List.mem_range.2 (tableIndex4_lt _))
    have e2 := hv.out_eq (tableIndex (insertBit i b x2)) (List.mem_range.2 (tableIndex4_lt _))
    rw [hso_eq] at e1 e2
    simp only [LinkN.Model.sv, show ¬ (4 + 6 < 4) by omega, show ¬ (4 + 6 < 4 + 6) by omega, ↓reduceIte] at e1 e2
    exact hne (e1.symm.trans e2)
  have hev_so : ∀ x : Fin 3 → Bool,
      evalWVal (Circuit.wires ⟨acc.1, 0⟩ (List.ofFn x)) (acc.2.getD M.so (.inl false)) = g (tableIndex (insertBit i b x)) := by
    intro x
    have h4 := (hinv x).2.2.2 M.so
    rw [List.getD_eq_getElem _ _ (by simp; omega)] at h4
    simp only [List.getElem_map, List.getElem_range] at h4
    rw [hv.out_eq _ (List.mem_range.2 (tableIndex4_lt _))] at h4
    exact h4.symm
  cases hmout : acc.2.getD M.so (.inl false) with
  | inl c =>
    exfalso
    rcases hnc with ⟨x1, x2, hne⟩
    have e1 := hev_so x1; have e2 := hev_so x2
    rw [hmout] at e1 e2
    exact hne (e1.symm.trans e2)
  | inr outIdx =>
    refine ⟨⟨acc.1, outIdx⟩, (hinv (fun _ => false)).1, le_refl _, ?_⟩
    intro x
    unfold Circuit.eval
    have e := hev_so x
    rw [hmout] at e
    simpa [evalWVal, Circuit.wires] using e

theorem stepModel_no_emit_of_read_const (M : LinkN.Model) (acc : List Gate × List WVal) (j u : ℕ) (c : Bool)
    (hread : M.s1 j = u ∨ M.s2 j = u)
    (hnot : M.op j = 3 → M.s1 j = M.s2 j)
    (hop_lt : M.op j < 4)
    (hm : acc.2.getD u (.inl false) = .inl c) :
    (stepModel M acc j).1.length = acc.1.length := by
  unfold stepModel
  split_ifs with h2
  · rfl
  · have hu : u ∈ usedInputs (modelGate M j) := by
      unfold modelGate usedInputs
      split_ifs with h0 h1
      · rcases hread with rfl | rfl <;> simp
      · rcases hread with rfl | rfl <;> simp
      · have h3 : M.op j = 3 := by omega
        have h1u : M.s1 j = u := by rcases hread with h | h; exact h; rw [hnot h3, h]
        simp [h1u]
    exact stepGate_drops_of_const_in 3 acc.1 acc.2 (modelGate M j) (validGateOp_modelGate M j) u hu c hm

theorem stepModel_const_out_of_kill (M : LinkN.Model) (acc : List Gate × List WVal) (j u : ℕ) (c : Bool)
    (hread : M.s1 j = u ∨ M.s2 j = u)
    (hnot : M.op j = 3 → M.s1 j = M.s2 j)
    (hop_lt : M.op j < 4)
    (hkill : (c = true ∧ (M.op j = 1 ∨ M.op j = 3)) ∨ (c = false ∧ (M.op j = 0 ∨ M.op j = 3)) ∨ M.op j = 2)
    (hm : acc.2.getD u (.inl false) = .inl c) :
    ∃ b1 : Bool, (stepModel M acc j).1 = acc.1 ∧ (stepModel M acc j).2 = acc.2 ++ [.inl b1] := by
  unfold stepModel
  split_ifs with h2
  · exact ⟨true, rfl, rfl⟩
  · have hu : u ∈ usedInputs (modelGate M j) := by
      unfold modelGate usedInputs
      split_ifs with h0 h1
      · rcases hread with rfl | rfl <;> simp
      · rcases hread with rfl | rfl <;> simp
      · have h3 : M.op j = 3 := by omega
        have h1u : M.s1 j = u := by rcases hread with h | h; exact h; rw [hnot h3, h]
        simp [h1u]
    have hc : ((modelGate M j).op = .and → c = false) ∧ ((modelGate M j).op = .or → c = true) := by
      unfold modelGate
      split_ifs with h0 h1
      · constructor
        · intro _
          rcases hkill with ⟨rfl, h | h⟩ | ⟨rfl, _⟩ | h <;> first | rfl | omega
        · intro h; cases h
      · constructor
        · intro h; cases h
        · intro _
          rcases hkill with ⟨rfl, _⟩ | ⟨rfl, h | h⟩ | h <;> first | rfl | omega
      · constructor <;> (intro h; cases h)
    exact stepGate_const_out 3 acc.1 acc.2 (modelGate M j) (validGateOp_modelGate M j) u hu c hm hc

theorem stepModel_all_const_out (M : LinkN.Model) (acc : List Gate × List WVal) (j : ℕ)
    (h1 : ∃ c1 : Bool, acc.2.getD (M.s1 j) (.inl false) = .inl c1)
    (h2 : ∃ c2 : Bool, acc.2.getD (M.s2 j) (.inl false) = .inl c2) :
    ∃ b1 : Bool, (stepModel M acc j).1 = acc.1 ∧ (stepModel M acc j).2 = acc.2 ++ [.inl b1] := by
  unfold stepModel
  split_ifs with hop2
  · exact ⟨true, rfl, rfl⟩
  · apply stepGate_all_const_out 3 acc.1 acc.2 (modelGate M j) (validGateOp_modelGate M j)
    intro u hu
    unfold modelGate at hu
    split_ifs at hu <;> simp at hu <;> rcases hu with rfl | rfl
    · exact h1
    · exact h2
    · exact h1
    · exact h2
    · exact h1

theorem foldl_stepModel_len_le_sub (M : LinkN.Model) (a0 : List Gate × List WVal) (k : ℕ)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j < k)
    (hskip : ∀ j ∈ S, (stepModel M ((List.range j).foldl (stepModel M) a0) j).1.length =
      ((List.range j).foldl (stepModel M) a0).1.length) :
    ((List.range k).foldl (stepModel M) a0).1.length + S.card ≤ a0.1.length + k := by
  induction k generalizing S with
  | zero =>
    have hSe : S = ∅ := by
      ext j; simp only [Finset.notMem_empty, iff_false]
      intro hj; have := hS j hj; omega
    subst hSe; simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hk : k ∈ S
    · have ih' := ih (S.erase k)
        (fun j hj => by
          have h1 := hS j (Finset.mem_of_mem_erase hj)
          have h2 := Finset.ne_of_mem_erase hj
          omega)
        (fun j hj => hskip j (Finset.mem_of_mem_erase hj))
      have hcard : (S.erase k).card + 1 = S.card := Finset.card_erase_add_one hk
      have hsk := hskip k hk
      omega
    · have ih' := ih S
        (fun j hj => by
          have h1 := hS j hj
          have h2 : j ≠ k := fun h => hk (h ▸ hj)
          omega)
        hskip
      have hle := stepModel_len_le M ((List.range k).foldl (stepModel M) a0) k
      omega

theorem no_three_readers4 {g : ℕ → Bool} {M : LinkN.Model}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (i : Fin 4) (b : Bool)
    (hnc : ∃ x1 x2 : Fin 3 → Bool, g (tableIndex (insertBit i b x1)) ≠ g (tableIndex (insertBit i b x2)))
    (hlb : ∀ t : ℕ, HasCircuitSize 3 (fun x => g (tableIndex (insertBit i b x))) t → 4 ≤ t)
    {j1 j2 j3 : ℕ} (h12 : j1 < j2) (h23 : j2 < j3) (h3 : j3 < 6)
    (r1 : M.s1 j1 = i.val ∨ M.s2 j1 = i.val)
    (r2 : M.s1 j2 = i.val ∨ M.s2 j2 = i.val)
    (r3 : M.s1 j3 = i.val ∨ M.s2 j3 = i.val) : False := by
  let a0 : List Gate × List WVal := ([], initMap 3 i.val b)
  have hi0 : a0.2.getD i.val (.inl false) = .inl b := by
    rw [List.getD_eq_getElem _ _ (by simp [a0, initMap])]
    simp [a0, initMap]
  have hmi : ∀ j : ℕ, ((List.range j).foldl (stepModel M) a0).2.getD i.val (.inl false) = .inl b := fun j =>
    foldl_stepModel_preserves_const M (List.range j) a0 i.val b (by simp [a0, initMap]) hi0
  have hsk : ∀ j, j < 6 → (M.s1 j = i.val ∨ M.s2 j = i.val) →
      (stepModel M ((List.range j).foldl (stepModel M) a0) j).1.length =
      ((List.range j).foldl (stepModel M) a0).1.length := fun j hj hr =>
    stepModel_no_emit_of_read_const M ((List.range j).foldl (stepModel M) a0) j i.val b hr
      (hv.not_eq j hj) (hv.op_lt j hj) (hmi j)
  have hbound := foldl_stepModel_len_le_sub M a0 6 ({j1, j2, j3} : Finset ℕ)
    (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega)
      (by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h
        · rw [h]; exact hsk j1 (by omega) r1
        · rw [h]; exact hsk j2 (by omega) r2
        · rw [h]; exact hsk j3 h3 r3)
  have hcard : ({j1, j2, j3} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton]
  have hcs := model_restrict_hasCircuitSize M hv hnf i b hnc
  have hge4 := hlb _ hcs
  simp only [a0, List.length_nil] at hbound
  omega

theorem no_two_readers_kill4 {g : ℕ → Bool} {M : LinkN.Model}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (i : Fin 4) (b : Bool)
    (hnc : ∃ x1 x2 : Fin 3 → Bool, g (tableIndex (insertBit i b x1)) ≠ g (tableIndex (insertBit i b x2)))
    (hlb : ∀ t : ℕ, HasCircuitSize 3 (fun x => g (tableIndex (insertBit i b x))) t → 4 ≤ t)
    {j1 j2 : ℕ} (hj1 : j1 < 6) (hj2 : j2 < 6) (hne : j1 ≠ j2)
    (r1 : M.s1 j1 = i.val ∨ M.s2 j1 = i.val)
    (r2 : M.s1 j2 = i.val ∨ M.s2 j2 = i.val)
    (hkill : (b = true ∧ (M.op j1 = 1 ∨ M.op j1 = 3)) ∨ (b = false ∧ (M.op j1 = 0 ∨ M.op j1 = 3))) : False := by
  let a0 : List Gate × List WVal := ([], initMap 3 i.val b)
  have hi0 : a0.2.getD i.val (.inl false) = .inl b := by
    rw [List.getD_eq_getElem _ _ (by simp [a0, initMap])]
    simp [a0, initMap]
  have hmi : ∀ j : ℕ, ((List.range j).foldl (stepModel M) a0).2.getD i.val (.inl false) = .inl b := fun j =>
    foldl_stepModel_preserves_const M (List.range j) a0 i.val b (by simp [a0, initMap]) hi0
  have hmlen : ∀ j : ℕ, ((List.range j).foldl (stepModel M) a0).2.length = 4 + j := fun j => by
    rw [foldl_stepModel_map_len]; simp [a0, initMap]
  have hconst_prop : ∀ (k : ℕ) (c : Bool), k < 6 →
      (∃ b1 : Bool, (stepModel M ((List.range k).foldl (stepModel M) a0) k).2 =
        ((List.range k).foldl (stepModel M) a0).2 ++ [.inl b1]) →
      ∃ b1 : Bool, ∀ j, k < j → ((List.range j).foldl (stepModel M) a0).2.getD (4 + k) (.inl false) = .inl b1 := by
    intro k _ hk ⟨b1, hb1⟩
    refine ⟨b1, fun j hkj => ?_⟩
    have hsplit : List.range j = List.range (k + 1) ++ (List.range (j - (k + 1))).map ((k + 1) + ·) := by
      conv_lhs => rw [show j = (k + 1) + (j - (k + 1)) by omega, List.range_add]
    rw [hsplit, List.foldl_append]
    apply foldl_stepModel_preserves_const
    · rw [hmlen]; omega
    · rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hb1]
      rw [list_getD_append_right, hmlen]
      simp
  -- Step j1 outputs a constant b1!
  have hout1 := stepModel_const_out_of_kill M ((List.range j1).foldl (stepModel M) a0) j1 i.val b r1
    (hv.not_eq j1 hj1) (hv.op_lt j1 hj1) (by rcases hkill with h | h; exact Or.inl h; exact Or.inr (Or.inl h)) (hmi j1)
  obtain ⟨c1, hc1⟩ := hconst_prop j1 b hj1 ⟨hout1.choose, hout1.choose_spec.2⟩
  -- Helper: if wire (4 + k) is constant at step 6, k cannot be 5!
  have hne5_of_const : ∀ k < 6, (∃ c : Bool, ((List.range 6).foldl (stepModel M) a0).2.getD (4 + k) (.inl false) = .inl c) →
      ¬ M.pad 4 k → k < 5 := by
    intro k hk ⟨c, hc⟩ hnp
    by_contra hge5
    have hk5 : k = 5 := by omega
    subst hk5
    have hout := hnf.out (by omega)
    have hso : M.so = 4 + 5 := by rcases hout with h | h; omega; exact absurd h hnp
    rcases hnc with ⟨x1, x2, hne_f⟩
    have e1 := (stepModel_inv M hv hnf i b x1 6 (le_refl 6)).2.2.2 M.so
    have e2 := (stepModel_inv M hv hnf i b x2 6 (le_refl 6)).2.2.2 M.so
    rw [List.getD_eq_getElem _ _ (by simp; omega)] at e1 e2
    simp only [List.getElem_map, List.getElem_range] at e1 e2
    rw [hv.out_eq _ (List.mem_range.2 (tableIndex4_lt _)), hso, hc] at e1 e2
    simp only [evalWVal] at e1 e2
    exact hne_f (e1.trans e2.symm)
  have hnp1 : ¬ M.pad 4 j1 := by
    intro hp; have := hp.1
    rcases hkill with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  have hj1_lt5 : j1 < 5 := hne5_of_const j1 hj1 ⟨c1, hc1 6 hj1⟩ hnp1
  obtain ⟨j3, h13, hj3, hr3⟩ := hnf.used j1 (by omega) hnp1
  have hsk_i : ∀ j < 6, (M.s1 j = i.val ∨ M.s2 j = i.val) →
      (stepModel M ((List.range j).foldl (stepModel M) a0) j).1.length =
      ((List.range j).foldl (stepModel M) a0).1.length := fun j hj hr =>
    stepModel_no_emit_of_read_const M _ j i.val b hr (hv.not_eq j hj) (hv.op_lt j hj) (hmi j)
  by_cases h32 : j3 = j2
  · -- j3 = j2: gate j2 reads BOTH i and (4 + j1), both constant -> gate j2 outputs a constant c2!
    subst h32
    have hboth1 : ∃ c : Bool, ((List.range j3).foldl (stepModel M) a0).2.getD (M.s1 j3) (.inl false) = .inl c := by
      rcases r2 with h | h
      · exact ⟨b, by rw [h]; exact hmi j3⟩
      · rcases hr3 with h' | h'
        · exact ⟨c1, by rw [h']; exact hc1 j3 h13⟩
        · omega
    have hboth2 : ∃ c : Bool, ((List.range j3).foldl (stepModel M) a0).2.getD (M.s2 j3) (.inl false) = .inl c := by
      rcases r2 with h | h
      · rcases hr3 with h' | h'
        · omega
        · exact ⟨c1, by rw [h']; exact hc1 j3 h13⟩
      · exact ⟨b, by rw [h]; exact hmi j3⟩
    have hout2 := stepModel_all_const_out M ((List.range j3).foldl (stepModel M) a0) j3 hboth1 hboth2
    obtain ⟨c2, hc2⟩ := hconst_prop j3 b hj3 ⟨hout2.choose, hout2.choose_spec.2⟩
    have hnp2 : ¬ M.pad 4 j3 := by
      intro hp; have := hp.2.1; have := hp.2.2; rcases r2 with h | h <;> omega
    have hj3_lt5 : j3 < 5 := hne5_of_const j3 hj3 ⟨c2, hc2 6 hj3⟩ hnp2
    obtain ⟨j4, h34, hj4, hr4⟩ := hnf.used j3 (by omega) hnp2
    have hsk4 : (stepModel M ((List.range j4).foldl (stepModel M) a0) j4).1.length =
        ((List.range j4).foldl (stepModel M) a0).1.length :=
      stepModel_no_emit_of_read_const M _ j4 (4 + j3) c2 hr4 (hv.not_eq j4 hj4) (hv.op_lt j4 hj4) (hc2 j4 h34)
    have hbound := foldl_stepModel_len_le_sub M a0 6 ({j1, j3, j4} : Finset ℕ)
      (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega)
      (by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h
        · rw [h]; exact hsk_i j1 hj1 r1
        · rw [h]; exact hsk_i j3 hj3 r2
        · rw [h]; exact hsk4)
    have hcard : ({j1, j3, j4} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hge4 := hlb _ (model_restrict_hasCircuitSize M hv hnf i b hnc)
    simp only [a0, List.length_nil] at hbound
    omega
  · -- j3 ≠ j2: j1, j2, j3 are 3 distinct gates emitting 0!
    have hsk3 : (stepModel M ((List.range j3).foldl (stepModel M) a0) j3).1.length =
        ((List.range j3).foldl (stepModel M) a0).1.length :=
      stepModel_no_emit_of_read_const M _ j3 (4 + j1) c1 hr3 (hv.not_eq j3 hj3) (hv.op_lt j3 hj3) (hc1 j3 h13)
    have hbound := foldl_stepModel_len_le_sub M a0 6 ({j1, j2, j3} : Finset ℕ)
      (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; omega)
      (by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h
        · rw [h]; exact hsk_i j1 hj1 r1
        · rw [h]; exact hsk_i j2 hj2 r2
        · rw [h]; exact hsk3)
    have hcard : ({j1, j2, j3} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hge4 := hlb _ (model_restrict_hasCircuitSize M hv hnf i b hnc)
    simp only [a0, List.length_nil] at hbound
    omega

-- Clause builders matching `test_clean_n4.py` EXACTLY!
def fSym4 (pairs : List (ℕ × ℕ)) : List (List ℕ) :=
  pairs.flatMap fun p =>
    let a := p.1; let b := p.2
    let esc0 := [P (ix 4 6 1 0 a), P (ix 4 6 1 0 b), P (ix 4 6 2 0 a), P (ix 4 6 2 0 b)]
    let esc01 := esc0 ++ [P (ix 4 6 1 1 a), P (ix 4 6 1 1 b), P (ix 4 6 2 1 a), P (ix 4 6 2 1 b)]
    [[Q (ix 4 6 1 0 b)],
     [P (ix 4 6 1 0 a), Q (ix 4 6 2 0 b)],
     [Q (ix 4 6 1 1 b)] ++ esc0,
     [P (ix 4 6 1 1 a), Q (ix 4 6 2 1 b)] ++ esc0,
     [Q (ix 4 6 1 2 b)] ++ esc01]

def otherReaders4 (j a : ℕ) : List ℕ :=
  ((List.range 6).filter (· ≠ j)).flatMap fun j2 => [P (ix 4 6 1 j2 a), P (ix 4 6 2 j2 a)]

def fDep4 : List (List ℕ) :=
  (List.range 6).flatMap fun j =>
    (List.range 4).flatMap fun a =>
      ((List.range 4).filter (a < ·)).flatMap fun b =>
        [0, 1].flatMap fun opv =>
          [[Q (ix 4 6 0 j opv), Q (ix 4 6 1 j a), Q (ix 4 6 2 j b)] ++ otherReaders4 j a,
           [Q (ix 4 6 0 j opv), Q (ix 4 6 1 j a), Q (ix 4 6 2 j b)] ++ otherReaders4 j b]

def f3GE4 (killOp : ℕ) : List (List ℕ) :=
  (List.range 4).flatMap fun i =>
    ((List.range 6).flatMap fun j1 =>
      ((List.range 6).filter (j1 < ·)).flatMap fun j2 =>
        ((List.range 6).filter (j2 < ·)).flatMap fun j3 =>
          [1, 2].flatMap fun e1 => [1, 2].flatMap fun e2 => [1, 2].map fun e3 =>
            [Q (ix 4 6 e1 j1 i), Q (ix 4 6 e2 j2 i), Q (ix 4 6 e3 j3 i)]) ++
    ((List.range 6).flatMap fun j1 =>
      ((List.range 6).filter (· ≠ j1)).flatMap fun j2 =>
        [1, 2].flatMap fun e1 => [1, 2].flatMap fun e2 =>
          [[Q (ix 4 6 e1 j1 i), Q (ix 4 6 e2 j2 i), Q (ix 4 6 0 j1 killOp)],
           [Q (ix 4 6 e1 j1 i), Q (ix 4 6 e2 j2 i), Q (ix 4 6 0 j1 3)]])

def allSymPairs4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def enc2Th4 (g : ℕ → Bool) (killOp : ℕ) : List (List ℕ) :=
  LinkN.enc2 4 6 g (List.range 16) ++ fSym4 allSymPairs4 ++ fDep4 ++ f3GE4 killOp

theorem s_fSym4 {g : ℕ → Bool} {M : LinkN.Model}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M)
    (hmin : ∀ M', LinkN.Valid 4 6 g (· ∈ List.range 16) M' → LinkN.meas2 4 6 M' < LinkN.meas2 4 6 M → False)
    (hsym : ∀ p ∈ allSymPairs4, p.1 < p.2 ∧ p.2 < 4 ∧ ∀ r < 16, g (swapRow p.1 p.2 r) = g r) :
    ∀ c ∈ fSym4 allSymPairs4, ClauseSat (val 4 6 M) c := by
  intro c hc
  simp only [fSym4, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨⟨a, b⟩, hp, hc⟩ := hc
  obtain ⟨hab, hb, hgsym⟩ := hsym (a, b) hp
  have ha : a < 4 := by omega
  have hne01 : M.s1 0 ≠ b := swap_s1_ne_of_min (j0 := 0) hab hb (by omega) hgsym hv hmin (fun i hi => by omega)
  have hne02 : M.s1 0 = a ∨ M.s2 0 ≠ b := by
    by_cases h : M.s1 0 = a
    · exact Or.inl h
    · exact Or.inr (swap_s2_ne_of_min (j0 := 0) hab hb (by omega) hgsym hv hmin (fun i hi => by omega) h)
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Q (ix 4 6 1 0 b), List.mem_cons_self, ?_⟩
    rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [hne01]
  · rcases hne02 with h1 | h2
    · refine ⟨P (ix 4 6 1 0 a), List.mem_cons_self, ?_⟩
      rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h1]
    · refine ⟨Q (ix 4 6 2 0 b), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [litVal_Q, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h2]
  · by_cases h0 : M.s1 0 = a ∨ M.s1 0 = b ∨ M.s2 0 = a ∨ M.s2 0 = b
    · rcases h0 with h | h | h | h
      · exact ⟨P (ix 4 6 1 0 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 1 0 b), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 a), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 b), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
    · push Not at h0
      have h1 := swap_s1_ne_of_min (j0 := 1) hab hb (by omega) hgsym hv hmin (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; exact h0)
      exact ⟨Q (ix 4 6 1 1 b), by simp, by rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h1]⟩
  · by_cases h0 : M.s1 0 = a ∨ M.s1 0 = b ∨ M.s2 0 = a ∨ M.s2 0 = b
    · rcases h0 with h | h | h | h
      · exact ⟨P (ix 4 6 1 0 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 1 0 b), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 a), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 b), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
    · push Not at h0
      by_cases h1a : M.s1 1 = a
      · exact ⟨P (ix 4 6 1 1 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h1a]⟩
      · have h12 := swap_s2_ne_of_min (j0 := 1) hab hb (by omega) hgsym hv hmin (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; exact h0) h1a
        exact ⟨Q (ix 4 6 2 1 b), by simp, by rw [litVal_Q, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h12]⟩
  · by_cases h0 : M.s1 0 = a ∨ M.s1 0 = b ∨ M.s2 0 = a ∨ M.s2 0 = b
    · rcases h0 with h | h | h | h
      · exact ⟨P (ix 4 6 1 0 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 1 0 b), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 a), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · exact ⟨P (ix 4 6 2 0 b), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
    · by_cases h1 : M.s1 1 = a ∨ M.s1 1 = b ∨ M.s2 1 = a ∨ M.s2 1 = b
      · rcases h1 with h | h | h | h
        · exact ⟨P (ix 4 6 1 1 a), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
        · exact ⟨P (ix 4 6 1 1 b), by simp, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
        · exact ⟨P (ix 4 6 2 1 a), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
        · exact ⟨P (ix 4 6 2 1 b), by simp, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h]⟩
      · push Not at h0 h1
        have h2 := swap_s1_ne_of_min (j0 := 2) hab hb (by omega) hgsym hv hmin (fun i hi => by
          have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl; exact h0; exact h1)
        exact ⟨Q (ix 4 6 1 2 b), by simp, by rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h2]⟩

theorem s_fDep4 {g : ℕ → Bool} {M : LinkN.Model}
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M)
    (hnp : ∀ a : Fin 4, ∃ r3 : Fin 16, r3.val.testBit a.val ≠ g r3.val)
    (hdep : ∀ a b : Fin 4, a ≠ b → ∀ opv : Bool,
      ∃ r1 : Fin 16, r1.val.testBit b.val = opv ∧ g r1.val ≠ g (r1.val ^^^ (1 <<< a.val))) :
    ∀ c ∈ fDep4, ClauseSat (val 4 6 M) c := by
  have hxor_lt : ∀ a < 4, ∀ r < 16, r ^^^ (1 <<< a) < 16 := by decide
  have hxor_tb : ∀ a < 4, ∀ r < 16, ∀ k < 4, k ≠ a → r.testBit k = (r ^^^ (1 <<< a)).testBit k := by decide
  intro c hc
  simp only [fDep4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hc
  obtain ⟨j, hj, a, ha, b, ⟨hb, hab⟩, opv, hopv, hc⟩ := hc
  rcases hc with rfl | rfl
  · by_cases htrig : M.op j = opv ∧ M.s1 j = a ∧ M.s2 j = b
    · obtain ⟨r3, hrnp⟩ := hnp ⟨a, ha⟩
      obtain ⟨r1, hrk, hrd⟩ := hdep ⟨a, ha⟩ ⟨b, hb⟩ (by intro h; cases h; omega) (decide (opv = 1))
      obtain ⟨j2, hj2, hne, hr⟩ := dep_after_kill4 ha hb (by omega) hj hopv hv r1.val (r1.val ^^^ (1 <<< a)) r3.val r1.isLt (hxor_lt a ha r1.val r1.isLt) r3.isLt (hxor_tb a ha r1.val r1.isLt) hrk hrd hrnp htrig.1 (Or.inl htrig.2.1) (Or.inr htrig.2.2)
      rcases hr with hr | hr
      · refine ⟨P (ix 4 6 1 j2 a), List.mem_append_right _ ?_, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [hr]⟩
        simp only [otherReaders4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
        exact ⟨j2, ⟨hj2, hne⟩, Or.inl rfl⟩
      · refine ⟨P (ix 4 6 2 j2 a), List.mem_append_right _ ?_, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [hr]⟩
        simp only [otherReaders4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
        exact ⟨j2, ⟨hj2, hne⟩, Or.inr rfl⟩
    · by_cases h1 : M.op j ≠ opv
      · exact ⟨Q (ix 4 6 0 j opv), by simp, by rw [litVal_Q, v_op M (by omega) (wd_lt1 (by omega))]; simp [h1]⟩
      · by_cases h2 : M.s1 j ≠ a
        · exact ⟨Q (ix 4 6 1 j a), by simp, by rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h2]⟩
        · have h3 : M.s2 j ≠ b := fun h => htrig ⟨by omega, by omega, h⟩
          exact ⟨Q (ix 4 6 2 j b), by simp, by rw [litVal_Q, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h3]⟩
  · by_cases htrig : M.op j = opv ∧ M.s1 j = a ∧ M.s2 j = b
    · obtain ⟨r3, hrnp⟩ := hnp ⟨b, hb⟩
      obtain ⟨r1, hrk, hrd⟩ := hdep ⟨b, hb⟩ ⟨a, ha⟩ (by intro h; cases h; omega) (decide (opv = 1))
      obtain ⟨j2, hj2, hne, hr⟩ := dep_after_kill4 hb ha (by omega) hj hopv hv r1.val (r1.val ^^^ (1 <<< b)) r3.val r1.isLt (hxor_lt b hb r1.val r1.isLt) r3.isLt (hxor_tb b hb r1.val r1.isLt) hrk hrd hrnp htrig.1 (Or.inr htrig.2.2) (Or.inl htrig.2.1)
      rcases hr with hr | hr
      · refine ⟨P (ix 4 6 1 j2 b), List.mem_append_right _ ?_, by rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [hr]⟩
        simp only [otherReaders4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
        exact ⟨j2, ⟨hj2, hne⟩, Or.inl rfl⟩
      · refine ⟨P (ix 4 6 2 j2 b), List.mem_append_right _ ?_, by rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [hr]⟩
        simp only [otherReaders4, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
        exact ⟨j2, ⟨hj2, hne⟩, Or.inr rfl⟩
    · by_cases h1 : M.op j ≠ opv
      · exact ⟨Q (ix 4 6 0 j opv), by simp, by rw [litVal_Q, v_op M (by omega) (wd_lt1 (by omega))]; simp [h1]⟩
      · by_cases h2 : M.s1 j ≠ a
        · exact ⟨Q (ix 4 6 1 j a), by simp, by rw [litVal_Q, v_s1 M (by omega) (wd_lt1 (by omega))]; simp [h2]⟩
        · have h3 : M.s2 j ≠ b := fun h => htrig ⟨by omega, by omega, h⟩
          exact ⟨Q (ix 4 6 2 j b), by simp, by rw [litVal_Q, v_s2 M (by omega) (wd_lt1 (by omega))]; simp [h3]⟩

theorem s_f3GE4 {g : ℕ → Bool} {M : LinkN.Model} (b : Bool)
    (hv : LinkN.Valid 4 6 g (· ∈ List.range 16) M) (hnf : LinkN.NF 4 6 M)
    (hnc : ∀ i : Fin 4, ∃ x1 x2 : Fin 3 → Bool, g (tableIndex (insertBit i b x1)) ≠ g (tableIndex (insertBit i b x2)))
    (hlb : ∀ i : Fin 4, ∀ t : ℕ, HasCircuitSize 3 (fun x => g (tableIndex (insertBit i b x))) t → 4 ≤ t) :
    ∀ c ∈ f3GE4 (if b then 1 else 0), ClauseSat (val 4 6 M) c := by
  intro c hc
  simp only [f3GE4, List.mem_flatMap, List.mem_append, List.mem_filter, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨i, hi, hc⟩ := hc
  rcases hc with ⟨j1, hj1, j2, ⟨hj2, h12⟩, j3, ⟨hj3, h23⟩, e1, he1, e2, he2, e3, he3, rfl⟩ |
                 ⟨j1, hj1, j2, ⟨hj2, hne⟩, e1, he1, e2, he2, hc⟩
  · by_cases r1 : M.src e1 j1 = i
    · by_cases r2 : M.src e2 j2 = i
      · by_cases r3 : M.src e3 j3 = i
        · exfalso
          have hr1 : M.s1 j1 = i ∨ M.s2 j1 = i := by rcases he1 with rfl | rfl <;> simp [LinkN.Model.src] at r1 <;> [exact Or.inl r1; exact Or.inr r1]
          have hr2 : M.s1 j2 = i ∨ M.s2 j2 = i := by rcases he2 with rfl | rfl <;> simp [LinkN.Model.src] at r2 <;> [exact Or.inl r2; exact Or.inr r2]
          have hr3 : M.s1 j3 = i ∨ M.s2 j3 = i := by rcases he3 with rfl | rfl <;> simp [LinkN.Model.src] at r3 <;> [exact Or.inl r3; exact Or.inr r3]
          exact no_three_readers4 hv hnf ⟨i, hi⟩ b (hnc ⟨i, hi⟩) (hlb ⟨i, hi⟩) h12 h23 hj3 hr1 hr2 hr3
        · exact ⟨Q (ix 4 6 e3 j3 i), by simp, by rw [litVal_Q, v_src M he3 (by omega) (wd_lt1 (by omega))]; simp [r3]⟩
      · exact ⟨Q (ix 4 6 e2 j2 i), by simp, by rw [litVal_Q, v_src M he2 (by omega) (wd_lt1 (by omega))]; simp [r2]⟩
    · exact ⟨Q (ix 4 6 e1 j1 i), by simp, by rw [litVal_Q, v_src M he1 (by omega) (wd_lt1 (by omega))]; simp [r1]⟩
  · rcases hc with rfl | rfl
    · by_cases r1 : M.src e1 j1 = i
      · by_cases r2 : M.src e2 j2 = i
        · by_cases hop : M.op j1 = (if b then 1 else 0)
          · exfalso
            have hr1 : M.s1 j1 = i ∨ M.s2 j1 = i := by rcases he1 with rfl | rfl <;> simp [LinkN.Model.src] at r1 <;> [exact Or.inl r1; exact Or.inr r1]
            have hr2 : M.s1 j2 = i ∨ M.s2 j2 = i := by rcases he2 with rfl | rfl <;> simp [LinkN.Model.src] at r2 <;> [exact Or.inl r2; exact Or.inr r2]
            have hk : (b = true ∧ (M.op j1 = 1 ∨ M.op j1 = 3)) ∨ (b = false ∧ (M.op j1 = 0 ∨ M.op j1 = 3)) := by
              cases b <;> simp at hop <;> [exact Or.inr ⟨rfl, Or.inl hop⟩; exact Or.inl ⟨rfl, Or.inl hop⟩]
            exact no_two_readers_kill4 hv hnf ⟨i, hi⟩ b (hnc ⟨i, hi⟩) (hlb ⟨i, hi⟩) hj1 hj2 (Ne.symm hne) hr1 hr2 hk
          · exact ⟨Q (ix 4 6 0 j1 (if b then 1 else 0)), by simp, by rw [litVal_Q, v_op M (by omega) (wd_lt1 (by cases b <;> simp))]; simp [hop]⟩
        · exact ⟨Q (ix 4 6 e2 j2 i), by simp, by rw [litVal_Q, v_src M he2 (by omega) (wd_lt1 (by omega))]; simp [r2]⟩
      · exact ⟨Q (ix 4 6 e1 j1 i), by simp, by rw [litVal_Q, v_src M he1 (by omega) (wd_lt1 (by omega))]; simp [r1]⟩
    · by_cases r1 : M.src e1 j1 = i
      · by_cases r2 : M.src e2 j2 = i
        · by_cases hop : M.op j1 = 3
          · exfalso
            have hr1 : M.s1 j1 = i ∨ M.s2 j1 = i := by rcases he1 with rfl | rfl <;> simp [LinkN.Model.src] at r1 <;> [exact Or.inl r1; exact Or.inr r1]
            have hr2 : M.s1 j2 = i ∨ M.s2 j2 = i := by rcases he2 with rfl | rfl <;> simp [LinkN.Model.src] at r2 <;> [exact Or.inl r2; exact Or.inr r2]
            have hk : (b = true ∧ (M.op j1 = 1 ∨ M.op j1 = 3)) ∨ (b = false ∧ (M.op j1 = 0 ∨ M.op j1 = 3)) := by
              cases b <;> [exact Or.inr ⟨rfl, Or.inr hop⟩; exact Or.inl ⟨rfl, Or.inr hop⟩]
            exact no_two_readers_kill4 hv hnf ⟨i, hi⟩ b (hnc ⟨i, hi⟩) (hlb ⟨i, hi⟩) hj1 hj2 (Ne.symm hne) hr1 hr2 hk
          · exact ⟨Q (ix 4 6 0 j1 3), by simp, by rw [litVal_Q, v_op M (by omega) (wd_lt1 (by omega))]; simp [hop]⟩
        · exact ⟨Q (ix 4 6 e2 j2 i), by simp, by rw [litVal_Q, v_src M he2 (by omega) (wd_lt1 (by omega))]; simp [r2]⟩
      · exact ⟨Q (ix 4 6 e1 j1 i), by simp, by rw [litVal_Q, v_src M he1 (by omega) (wd_lt1 (by omega))]; simp [r1]⟩

theorem size_of_unsat_th4 (f : (Fin 4 → Bool) → Bool) (b : Bool)
    (hsym : ∀ p ∈ allSymPairs4, p.1 < p.2 ∧ p.2 < 4 ∧ ∀ r < 16, LinkN.rowFun 4 f (swapRow p.1 p.2 r) = LinkN.rowFun 4 f r)
    (hnp : ∀ a : Fin 4, ∃ r3 : Fin 16, r3.val.testBit a.val ≠ LinkN.rowFun 4 f r3.val)
    (hdep : ∀ a b' : Fin 4, a ≠ b' → ∀ opv : Bool,
      ∃ r1 : Fin 16, r1.val.testBit b'.val = opv ∧ LinkN.rowFun 4 f r1.val ≠ LinkN.rowFun 4 f (r1.val ^^^ (1 <<< a.val)))
    (hnc : ∀ i : Fin 4, ∃ x1 x2 : Fin 3 → Bool, LinkN.rowFun 4 f (tableIndex (insertBit i b x1)) ≠ LinkN.rowFun 4 f (tableIndex (insertBit i b x2)))
    (hlb : ∀ i : Fin 4, ∀ t : ℕ, HasCircuitSize 3 (fun x => LinkN.rowFun 4 f (tableIndex (insertBit i b x))) t → 4 ≤ t)
    (hU : ¬ FormulaSat (enc2Th4 (LinkN.rowFun 4 f) (if b then 1 else 0))) :
    ∀ t : ℕ, HasCircuitSize 4 f t → 7 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  by_contra hlt
  have hle6 : C.size ≤ 6 := Nat.le_trans hsz (by omega)
  have hv0 := LinkN.valid_ofCirc 4 6 (LinkN.rowFun 4 f) (· ∈ List.range 16) C hC hle6 (fun r _ => hev _)
  obtain ⟨M, hv, hnf, hlx, hmin⟩ := exists_min2 ⟨_, hv0⟩
  apply hU
  refine ⟨val 4 6 M, ?_⟩
  intro c hc
  simp only [enc2Th4, List.mem_append] at hc
  rcases hc with ((h1 | h2) | h3) | h4
  · exact LinkN.enc2_sat (fun _ h => List.mem_range.1 h) hv hnf hlx c h1
  · exact s_fSym4 hv hmin hsym c h2
  · exact s_fDep4 hv hnp hdep c h3
  · exact s_f3GE4 b hv hnf hnc hlb c h4

end LinkNSym4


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

def f_maj3 (x : Fin 3 → Bool) : Bool := (232 : ℕ).testBit (tableIndex x)
def F_maj3 : List (List Nat) := LinkN.enc2 3 3 (LinkN.rowFun 3 f_maj3) (List.range (2 ^ 3))
def c_Kw_maj3 : List Nat := [0x1000000000000383700000068000000291c67000066000000281b00000000651ac20000640000c1000000270f0000000063194700000000000062184600000007c00061bf450000be000000bd0000000000000000000000bc36bb00000000ba00603500000000b9b8000000b700000000b600b55f00000000b4440000000000b300b24300000000420000b10000b0af000000000000000000000000000000000041ae000000000000adac00000000ab000000002600000000aa00a90000000000a85e0000a70000000000250000000034a6a50000000033000032000000000000001700000000a4000016000000a300005d000000a200000000240000a10000003100000000a000003000000000009f00230000000000000000009e9d9c009b9a00005c00995b0098000000009700000096005a0000009500000000009400000000009300929190000000000000000000008f00008e0000008d000000008c0000000000008b8a00008900002f888700000000000e000059008600000d0058850000008400150000008300820c57000000000022000014000000002100000013000081122e201f1e00800000000000000000002d000000562c000000007f000000000055545300000000400000000000003f00007e3e3d3c000000000000003b007d7c7b000000007a797852000051775000001100762b3a4f061d010205030804,0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0ef00000000000000000000000000004e0000000000000000000000000000eeed000000ec00eb750000eae9e800000000e7000000000000000be6e5e4e3e200e1e000dfde00dd000000000000394d4c4b74737271dc0000000000706f6e00004adb496d100000da6cd9d8d70000d6d5d4d30000d22a0a09006b6ad100d0000000cf00000000ce000000cd000000cccb0000cac90000c8c7c600c56900c4c348]
noncomputable def c_K_maj3 : List Nat := unpack 8 c_Kw_maj3
def c_Sw_maj3 : List Nat := [0x11d04c12c4a2184e008eb000bf23c1f0781d2c8be30c0052243110011ac3d0f03b10422110c3210800024310ca8138051d0731c871218011ac77138660b422110c302c0e08c263140c0681509cc70341b058283202e0d8002fc8f07c1e074310dcc92100090c432a028200030205d140211183010c3f01c480d02b310320a804144251fc093bc660884430c230980c0681509cc70341b058283202e0d8310dcc92100f02c0e3142d000bf23c1f0781d0024310ca80a0a51dc1c0a48a224a400c080c8390b4002fc8f07c1e074491a84f0400090c0820c510107714400220868207f08024040030945102c0e314080c839010093b84d03c450bc420f807120350b0160a0c821068000c960c434a0a80a0a3138011ac541782b0d02c0d4071385b268592549726047120b02480060da2625a9635ad63daf645b14a4660046b3a4e839c0048926490a80a44e2f47f0e086001916c5292a4470e086138bc22047324011ac552e485198c714c522d48218cc501c4821c803b40a3c0840024332c8f0e086014742449023caf0046b0f43c0ecae001a30a02321c051d09d2709b00128ac04e138c2394e438ce23c0e62180052884350860012b1d0d3218002ac6b3488600027120002fc4803c8711cc93a874008b2190a1318262804e308da1b06b210a531400e8c86000bf120e0378f02184732474294022c86227cc409ca231c00e8d4521066210002fc4837cdd370f031c022c861278680a0a332000e8d43294cf29400740c9338a5001ce320cd29400730c7330a5001cb318ca29400720c5320a5001c7310c629400714681a0a5001c330cd83c000534c235cf0000cd2fcd63c00011cb2340f00030c294c3294691acc232c682fcd5314b2344d9324c731000f0cf0,0x1064c604c183101205c6831402018c32c828210070d8480380090808030011ac2e09c5a17c2b0d0151940c000bf028f00501931813060c4048171a0c70080630cb20a08401c361200e06c009098c0941517c5a1342e1940c08808084330a804024370440f0680d19c160d42c01c361200e320002fc0a3c014064c604c183101205c6831c02018c32c82821000908a306c030cc39044081a84f09010080002fc0a3c0840501931813060c4048171a002018c32c8281003a0024263c83068011ac2e1f8b7170643183f10c30188c40f8420bc611a002018c32c82821000908250381c0a48d2a8833045c2e096014741c0db218c622ca700c400e80d124040880c084460c0430fc011ac270ec26020070d8480e02e310251fc090dc1103c0b000bf0280630cf021056038c515c1a31c5806cc80024210c28014741cc721c486000284a0a709c0309424040a61d8041343b0c40b038c50301a31c0d06cc8080450bc420f8841a07f02469000a810cc901886094a3098011ac5417823098c50ac340542731c2c0d4160a0c8210002a04308c380bcb124c450803102c0e3140c068c70341b320790e0682100010cc901a094a4250ec302cc9411821310840004332529095870e06f0cc75070291b86d00182e08870dc03090101003a0107808825001896358f01888611868243100c5d140ab1ec006340661808214220046b154ba0542731c53148b608c2631402018b218022104310b8c321000908290d8011ac3d0f03b000a888c310447d1042218038014741304b12886000bf0501931813060c4048171a0022c84e0280630cf021000908a90b82e11c310dc84014741304b128860d8c9000bf1580e31457068c71601b32000328a910c4e11c2e0d8310dcc921005,0x10c800008010000000c0601c04000020042a0240080c002a40000400014040100802805000840247f0200a002080001c0246f0186e1b40000087028810280b001890045100406000830146331405002490282900000424090240000089020080000001c073b00b0140002406384f00280b000480142d0040b001820086c02800e0c00000bf01c0601402000c802c44004005200a23c01000cb01c1f0040031c0607801000c50141d0040030c020a833044040240f000bf028f021014064c604c183101205c680080630cb20a07c1e8ad0940c00242004b4164051d070218011ac2e09c9906c5b2ec1619c0d068c808cc002ca82301c0a48e2b04900c240400402437044220940803c21080002fc0a3c014]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_maj3 : ¬ FormulaSat F_maj3 :=
  checkW2_sound F_maj3 c_K_maj3 10 c_Sw_maj3 (by decide +kernel)

theorem lower_maj3 : ∀ t : ℕ, HasCircuitSize 3 f_maj3 t → 4 ≤ t :=
  LinkN.size_of_unsat2 3 3 f_maj3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_maj3

def F_2 : List (List Nat) := enc2Th4 (LinkN.rowFun 4 f_2) 1

def c_Kw_2 : List Nat := [
0x12082281ba1853d35f95173220a800010a2271651093715165f87413d274032100013c0af44f00000073f00000032000073e1990933d15150000000005f70005f60001b900026000000000000000073d0000005f500000051473c00000073b73a7390000f700073800000044e5f444d2e044c73712818444b5137360005f32a63d05127355f20ae2265110000000007345f10000007332df73244a44951073131f3cf4480003700a72a536f73072f50f3ce4471eb72e5f04462de31e00000050e31d25f5ef44536e20713b44450d72d20650c1760005ee4431b836d14936c50b2a425e50a2a35090ba0e31b72a25ed72c72b72a0007295ec5eb5ea4424415e95082a13cd5071ea0f672800044000016472743f0612a000000072672500050631c36b43e00072400000072343d13a36a3cc0000000007220003cb0000f543c00000043b0005e85050000002053ca00000000000029f5045030000005e700043a3c943929e1e91e85023695e672143829d3680e21270000005010000000004375001e75e50005e472071f25d1482254ff71e5e371d2044fe5e25e11750ad3670003c80002241b60cf0601e60a10001980005e01e50f41080400004fd4fc2dd4fb4fa2dc0e11390000000000000004f971c0000004f800000008a03c0000004f700071b0811e40000000000001e331b4360005df00000031a20329c00000071a00000029b3660000000f30000004f60f20000000000007193c720200071800000043509a1267170000000002db0770a62da0007160005de2010b95dd0005dc0001b509913800025c0000001b409805601600071500001c0070c10480003c600003f0410155db4343650003640430460000000000003c51630000000000170000000000000395da00000000007e71400000000006f7130000000001e20000000000004330000000000001e100000000000003820000000000001f0000000000001475d900000000007943200000000001a4f50000000000280310000000000194310000000000215d81e002201b00a3190d40a001000d1461621b30b8003002004068,
0x10470000000000000000000000000b000000000000000000000000000023200000000000077200000000000001d00077100000077000076f0000000d076e00000000076d0000003dd00061d61c3dc76c61b00000000000000000000000061a00010b02b32e06276b18c00027076a76937b0d60002ea00026f02a76806600012b00037a0000000d50000000000000536191790003db00000000000000000000000076700032d04552b0e500052a0000000007660000000000007650bc6181677640000000000000000007630000000000001c60002b00000000000000000000000000000000007620690003da00000000000000076100076000000061700019f04446218b5292e975f23175e00075d75c0000006160495280a961518a00000000000000046175b00000046012a0001c50002300000000000000000000000000002af05d6142e852745f00000000000075a0007590000007580517570bb3d90f900052600000000045e45d0000002e708c26e1c400032c6130000000000001f10000000005250c42e61c326d00000000000000000000008b00000061202f19e20c1c226c3790c345c32b32a08207000000000045b00000000000000000000000000000045a6111c11781c026b3781f052461052326a0003290002690f83280c200019d26822f0e452200000000045952152060f00075637732760e7550003d860d22e2ae51f2ad3d760c1ef19c7547530000000003d675251e00000000045875132600000000000000000000000000060b00000000051d00000000075060a74f0006090002ac74e0000000004570001892ab32537660860714f22d60651c0000006052aa1881873756044566031ee1776020000003d500051b45545400060145374d00037400000074c74b22c51a51974a7496001bf7487470000005ff2e520b20a5fe1660002672a914e1be00000022b7462664522e474545100026509b5fd0005fc2e32e218645026400019b19a1bd14d14c00051822a1ed1291bc1ec3243232632a814b22914a5fb0007440000007435fa1bb2e17423732623d42a7209372261,
0x17bd17b0006447bc27e64300047e47d47c00054c6427bb0007ba0007b90000007b854b7b76410000000007b60007b500000000033d21047b7b454a7b37b27b154938847a6400007b000000000000000000000000000000027d0b27af27c7ae2b87ad7ac00000063f27b07a7ab23a0001cb7aa7a933c0005480d87a863e0003ed7a712e2f638747900054711900027a0000000007a60000000001ca0003ec7a50000002797a47a300000033b7a200000000000033a0000000007a15467a047800047700079f00000000000063d1505453eb00079e79d54479c79b0000c62b720f63c47679a0001c954300000023938633900000000000027879963b0003383372f579838500063a3ea6390000000e62f41f20001c80000007973366384752b61a42f35420000000007961c70000002f263700079500063679479354154047413e3353e97926350003342f12b547300000000000079100000000000063453f16b38420e2773834726334713820870002b447053e3e86326312760003330002383810000000003e711879063053d33200000000046f78f46e00020d00000000000000000000078e2f000000000078d62f78c53c62e62d00000000078b1a327546d53b2b32ef62c00078a16a23738053a53910d00078900053862b00000000027478800078746c17a00000078618e78500000008d23610c78462a6293317830003e62b246b53753678246a00000062837f0003e54693e47813e378027346853577f37e33053477e00062700000077d77c0001a253313d0002ee1a10000d10000fb77b2ed1a00d700037d53246753177a00000023532f00012d7790000003e20000000000000000000006260000000000000007780000000000000005303e152f3e03df46677700062537c00016962400000000046500018d0000002ec62362252e2b10000000000547767752eb0fa0002724643de6210c50a277462000023400061f0b116800023361e77327152d00000000000052c00000000000000000000000000002c00000000000046300000000000012c00004e00000004d000057000000086,
0x149580113080000000000000012f0000000001f65610000000000000007ff4940000000000000000000c800000024266a00000000000000066907f0000000000007fe0b300000000002e21100000000000000008e1520000000000000000002410000000c76680000000000007fd1f51f449334400000000001e00000000013f00000000000000000003605856055f0000007fc0000d20000000251a57fb0000000000001cd00000000000000000000000000000000000000000000000055e7fa55d2f90006670007f90007f80003f44926660004916654902830007f77f655c00048f7f555b2400000007f46646630000000000000000000000000000000000006626617f36600007f20000000000000002827f100000065f65e55a0000000000000000000000000000000000007f00000000000000000000000000000000000000000007ef00000000000000000000000000038d0000000000003f37ee65d48e0007ed0007ec00000065c00000000000055955848d7eb00000048c7ea7e90000000000000000007e800000000000000065b0000000000000000000000007e765a0000007e60007e50000000000002810000000006596587e40007e30007e27e13f20000007e000000000065748b5570000000007df0007de0000000002f80000007dd48a48900000000000000000000000000000065600048848765523f7dc6546536525560000007db55500000048600000000000000000000000000000000000023e0e765115148528034323d7da4845547d90002be23c6501cc2bd34200034138c3f14837d80004827d77d600000000000000038b7d500000000064f18f7d43f07d35537d264e2bc3ef0007d10004817d03ee0007cf00000000038a7ce0000000000000000000000000000000000000000000000002bb64d0007cd7cc0007cb0005525510000000005502ba64c48064b0007ca7c964a54f7c87c700034023b3890002b90007c67c500017c00000000064954e0007c46480000007c300033f0000000006472f77c27c164600064500000047f7c07bf00027f1f354d7be33e,
0x169284640b00040a4b439f5876914094082ca00084539e1100bf4b330d6904b200068f84430c35068e4b130b28b00084384234f0005861fa34e08000040768d15930a1d511c40600000000084130900000000011b8405855840003084050b50891f940421a28a83f24e58306308800058258100083e1d408383d83c34d00068c21983b39d68b16e0be83a00058000083940313200000000083800000000000024d00000083768a2c983683517e2c80008341d357f6892890002884b024c19457e4024af0004011580a357d40000083300000083257c19357b57a3ff4ae8314ad4ac10f2180001d283057900082f24b1ab0eb6884ab0002c782e68782d2c62173fe21682c24a0005780004aa39c6862874a905f21534c3072c539b5770bd6856845760000003fd00082b82a1575750d368357410e0c90ea0e930639a4a830582900039909c0558285733040006821f81560003033984a70004a60005723020db1d18275713fc0000003971428260000004a55700000004a43018250000006818240006804a367f0004a21d000056f67e67d24917d1aa34b2c428621482367c0ff0962c315582256e8210008204a121367b56d56c4a000000056b39600067a28530081f49f56a3952480722ff81e5691a900049e56881d3fb49d1920000fe49c2c281c81b81a8190e800015434a3fa2c181881767909581600081500081481367800000024711a34900081224667714105e2452440fd49b67681156708f0da0002fe0000003f949a4990005661cf0000000008106752fd0fc34880f39480e0000003933f800080d0000000006740000000000006730002c056500080c0000000002bf07c00080b00080a2fc2124980001f72843f70008091a816d3471318088070004970006721910003926711538060006702fb0005640941ce66f80500039180403d2fa5631a70d934666e00039066d38f0713f63458032430000000001a619000002314038e49600000066c0b466b00000000000000056200000000002916c00000000000000004f03a00080200000000000002d00000007b3f5000000000000,
0x141489b13359b4c889a1031af6aa21b8990cb00035759a8985998978963565984134c72514122d32953a64c68955972504116a93a52d28944c559605c0000000000000000003554c42943a441000000000000017f2936a80371110330000000000000000000000000000000000000000000278934c389200f89105a89017088f06e5950005941ae59310215c05203e2921010ca06b04a0b60900750350500dc88e6a701800100c88d88c88b00000088a88988888700000088602401100e30f0ac09e01200500835403b0ab00901300b0590060ed02601407403203406a8850008840000000000000000008830000000000000000000008820000000000000000008810000000000000000000000008800000000000000000006a600087f00087e00000000087d00000000000000000000087c87b00087a00087900087887700000000000000087687500000000000000000000087400000000000000000000087300000000000000087287100000000000000000000087000000000000000086f86e00000000000000086d86c00000000000000086b3a300000000000000000000086a3a20000008690000000006a55922d10000008680000000004c25910006a40000008675908660000001d90000006a30000000006a258f0004c18650006a14c08640000000000000000000006a086300000000086200000058e69f86100000029100000086000000000069e69d0004bf00000058d4be85f00000000085e00000085d69c85c00000000069b00000069a4bd85b0000000004bc00000085a4bb8590000000002d000000058c58b8580000000002cf00000069969885700000000007300000058a4ba8560000000000000000008558545890000001ad3530003a11d816f4b90aa09d40f2ce00030e2901ac8531200676970000008524b835228f00000024f2cd0004b728e15b85111f11e6968500000006956941fb84f00000000000000000084e00000000000084d84c0003512cc69384b00014340e00084a28d15a0001d710040d1d600058840c11d0ec4b62cb00028c0008498484b53a0847,
0x13ae0000000000000000000000000000000000000008c40000000000000000000000000000008c30000000008c20008c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c03ad0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ac2970000000000000000000000000006cf8bf0000000000000000000005b00000000000000000000000001710000000000000000000000000000000000000000000000000000000000000000008be0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008bd0000000000001352d621d1135af35a2d525515d1341db1053591213ab0000000de2543580000008bc5ae4180008bb6ce4178ba3aa6cd6cc6cb0006ca4d28b93112530ee4d10008b86c95ad2d40dd4d00000000006c80b71810000000000003108b70a41801121040000000000000000000000000000006c74cf6c65ac8b68b56c56c46c30005ab8b48b38b26c26c15aa0008b18b08af6c06bf5a98ae0000006be6bd6bc6bb0008ad6ba6b90008ac8ab6b80008aa6b78a96b60000000000000000000000000000002523a96b55a86b45a76b35a65a55a46b26b14ce8a85a38a76b08a66af8a55a28a46ae6ad8a35a18a25a08a159f8a089f4cd89e59e89d0000000000000000000000002964cc6ac59d3a81da89c4cb3a741621c4156ab59c4ca4c9,
0x18cf6d78ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041c4d84d74d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035b41b6d60000000000000000000000000000000000008cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d55b28cc0000000000000000000000000000000008cb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041a4d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c86d56d46d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c76d28c68c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004195b14d30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d16d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d80008d18d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b40005b3,
0x10000003139141dd5be00000000000025691319635d00000000000012391209f21f00000000000000091107606c0000000000000000000ef00000000000000005b9100423120000006dd00006490f04c90e00000042100004b90d12290c0000004da00008590b1456dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a0009096db3b30000000000000000000009080000000000000009073b23b10000000000000009069055bd0000000000000000000000000000000000000000000003b00000000000000000001440ce0000000000000000000006da0000000000000003af0cd09100000000000000021e1fc0970000000000000000000000000000000000000004201821950000000000000002d75bc0df0000000000000001dc35c1060000000000000000000000000000000000000000000000000000000000000000000000000000000009040000000000000000000000000000000000000000000000000000000000000009039020000009019000000008ff0000000005bb0000000005ba0000000005b90008fe8fd8fc8fb8fa0008f98f88f70008f68f58f400041f0005b800041e0004d900041d8f35b78f28f18f08ef0008ee0000008ed8ec8eb8ea0008e90000000008e88e70008e66d98e55b60000000000000000000000000000000000000000000000000000000000000008e40c08e38e28e18e00000008df8de0008dd5b58dc8db8da8d90000008d80000000cc8d78d68d50000848d48d38d2020078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x100000000000070270193f93e93d2d942a93c36229993b7000000001171360000000000000000000006ff0006fe0000000000000003c10003c000000000093a6fd6fc4eb4290000009391734ea5ce3161b25cd6fb00000093825a0000000000000000000000000000000000000000000005cc6fa4e90000006f90009376f84e84e74285cb9366f75ca4272221de9350000000004e62590000000000000009349334e50e03bf0009326f69311603150f14260009304e492f1ff2d815f1fe92e92d00092c1253611162216f592b00000006d07d00000000000000000000000000000000000092a6f40000000000000004254e36f30000000000000000005c94e20000000000000000000301830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009290006f20000000000000000000000000000000000000000000009280006f10009270000009266f00000000000000000000000000000000009250000000009240000006ef9230000009226ee0000000006ed00000000000000000000000000000000000000000036035f0000000000000000000000000000000000000005c85c73be0000000000005c64244e14230000000000000000000003bd0000000000000005c51240f00000000000000004e01151720000000000000006ec15e2580000000000000000000000000000000000000000000000000000003bc3bb0000000009210000002573140000000006eb0000003ba2200000000000000000005c46ea0000000000000000000000000000000006e90000006e85c30000000004df0000003b935e0000000000000009205c26e70000000005c100091f1971b10000000000000006e600091e0000000000000006e591d5c00000000004de0006e46e34dd00000000091c0006e23b83b700000091b1140006e10a506500000000000000091a3b69190000000000000004dc9184220000000000006e06df3b53b40000000009170006de1b01fd0000000005bf4db916107092000000000000000915298000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095b95a0000000009590009584f400070f00000000000000000000000000000000000000000000000000000000000000000000000000000095700000000000000000000070e95643042f00095522331895400000000000000000000000000000000000000000095300000000000000000000029a0001740000000000000004f395236370d0009510003c41619504f200000000000000000000000000000000000000000000000000000000000000070c0004f100000042e94f00094e70b4f000000000094d70a3c30004ef00000000000000000000000000094c0000000000000000007095d67085d50005d40005d300094b3c242d0005d24ee70700094a00094900042c0005d10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009487060000000000000000000000000000000000000000000007050000000000000009470009460000000009450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009440000000000000000000009430000000007040000000005d00009424ed1df94170313731742b9400000004ec5cf000000000000000000000000000000000000000000000000000000000000,
0x100000000000000000097200000000000000000000000000000000000000000000000000000097100000000000000000000000000000000000000000000000000000000000000000000000000000097000096f71296e00000096d71100000096c00096b00000000096a00000000000000000000000000000000000000000000000000000000000000000000096900025b0000000000000009680005d700000000000000096700000000000000000000000000000000000000000000000000000000096600096500000000000000096400096300000000000000096200000000071000000000000000000000000000000000000000000000000000000000096100096000000000000000095f95e95d00000000000000095c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_2 : List Nat := unpack 12 c_Kw_2

def c_Sw_2 : List Nat := [
0x13891ff0758fa8fb8d708300042e2a63f626e3be23634e1c63891ff0758f98fa5b48db0cb0004302a83f82703c02383503891ff0738f88f98d708300042e2a63f626e3be23634e1c63891ff0738f78f807700042c2a43f426c3bc23434c1c43143891fd0758f68f75b48db0cb0004302a83f82703c02383503891fd0738f58f607700042c2a43f426c3bc23434c1c43143891fd0738f48f507700042c2a43f426c3bc23434c1c43143871fd0758f38f48d708300042e2a63f626e3be23634e1c63871fd0738f28f307700042c2a43f426c3bc23434c1c43143871fd0738f18f207700042c2a43f426c3bc23434c1c43143851fb0738f08f18db0cb0004302a83f82703c02383882003511c703d8ef8f08d708300042e2a63f626e3be2363861fe3511c703d8ee8ef8db0cb0004302a83f82703c02383882003511c703b8ed8ee8d708300042e2a63f626e3be2363861fe3511c703b8ec8ed07700042c2a43f426c3bc2343841fc3143511c503d8eb8ec8d708300042e2a63f626e3be2363861fe34f1c503d8ea8eb07700042c2a43f426c3bc2343841fc31434f1c503d8e98ea8d708300042e2a63f626e3be2363861fe34f1c503b8e68e907700042c2a43f426c3bc2343841fc31434f1c503b8e58e68d708300042e2a63f626e3be2363861fe34f1c303b8e48e507700042c2a43f426c3bc2343841fc31434d1c303d8e18e407700042c2a43f426c3bc2343841fc31434d1c303b8e08e15b48db8d70cb08300035034e1c62018df8e08db8d70cb0830003511c68de8df8db8d70cb0830001c95b48de8db5b407700035034c1c81c43142018dd8dd8db5b40770003143511c48dc8dc0770003198db8db8d708307700034e34c1c61c43141ff8da8da8d708307700031434f1c48d98d98d70830770003141c78d88d80770003178d78d75b400031831218a3511c28d68d608300034e34a1c61c231631218a1ff8d58d508300031631218a34f1c28d48d408300031631218a1c78d38d307700034c34a1c41c231431218a1fd8d28d207700031431218a34d1c28d18d107700031431218a1c5972,
0x14c625000c0040348dd5ea87a8da81571b09e12203200900804f8de8d91450120db5b48d38d797204c04d046056031018030033000b2aaf2abb50b50f52834c72a00156805f5753fc0940e000c5ec72a0348df8de8d997204c04d8d38d7046056031018030033000b2aabb50b50f5281fe1fa4f06b187a1df80d2513a85925a787b54838747963f0000e888baf327986425187b1df80d59359215b09f6a61ad10105100b0000000e826a26c26e2703f23f43f63f8b2b5d75d78644ce6c55ab8b58b46c46c36c29028b687b00043a87988887b00040380d88787b00027b6a688687b0000e74c20d384b4c200e05916f06d32a07286a8bb5ad4171b282358d38c87269d65b5d786489289189088f88e00b0000176a687a87980d871000b9b87b0d384b4c26c16bf6bd8ac8ab90232907286a5ad87941780d1b282369928086e6a12816a5000b9b42f87a0d384b4c26c06be6bc6b98aa8a990208107286a41780d1b282358b2f786c4c123f876000b9b42d87907206f0d384b4c25a95a86bb6b86b76b66b590286a1b282369865586b6a4665877000b9b42b80d88380d0005d087888280d0005ce87788180d0005cc87688080d0005cb87587f80d0005c86a56a580d0005c787487c80d0005c587387b80d0005c387287680d0005c087187480d0005bf87087380d0005bd86f87280d0005bb86e87080d0005b986d86f80d0005b786c86d80d0005b586b86b80d0005b386a88c90200043d86488b9020002b584b88a90200011f82388490200094480d86a8776a586488987a84b88587e57f09d8798230aa87d80d0ec87866906900b0000176a688d87587186e86c000bd39029038d708300042e2a63be2363861fe34e1c63f926f0e39019028d708300042e2a63f626e3861fe34e1c63c12370ad9009015b48db0cb0004302a83f82703882003503c12370ab8ff90007700042c2a43f426c3841fc34c1c43143c12350ad8fe8ff5b48db0cb0004302a83f82703882003503c12350ab8fc8fe07700042c2a43f426c3841fc34c1c43143bf2350ad8fb8fc5b48db0cb0004302a83f82703c0238350,
0x11f964168d7b55855481d40b74c200026a3f249c4a026c3f44d64d858126e3f60e457b57d57f2702760e864b25187b1df80d64b28c2bc28f3421d709f6a61881596163271ab2e937716e6190d384b0dd7662908712d08763a18772bb28d2cc32a3291ee15a00026a3f22a24b726c3f42a44ed2ae73b1212aa2ac59026e3f65190e576825187b1df80d64b28c2bc28f3421d709f6a61881593f248d19e3271ab49028226e37716e55d2f810a0d384b4ce90276976887900026a3f22a24b726c3f42a44ed2ae73b7487547562aa2ac26e3f65190e53f82700e843976665f32c6618790dd0d384b7660002a22a42a62ae2a87501212aa2ac5917631b24c07638748234b920b86a58e0e46a500050b51e5202af76501a27253400038249b38e3844d338838681a72400c72431b0001fa4b32061fc2042006aa7608df8de0c40a10b600c0040003581202d311514501200b0330300183aa5b48d808504630f07510600000918b04138607975d1532db00c5983a50013036813800001fab2a1fc20420050a5220723877591b282369e76087269c75d8710001202a97571b28234bc75986e58e7656a50001202a77567e37566578790dd0d384b7574bb86d32a3290002a22a473b1212aa2ac2ae58081301a0113553585974124c6000b2a38204138420581214756b00c0041205eb04a0570181f3019121000b2a00918b1fc3844d820050b50d52851351120477c56923501a0112d22943a54fd0010e75df00c00477b575000b2a1fa38249c4a01fc3844d820050b50d5285112040785eb0013fc5eb0942db00007650b5280781ff77b3540090088de77c77b8131450125b44f8812003814000af21c234a1c64f003a0407281453c55b404018f0001cc1c249c1c64d34d503b6db8e390e90d90c90b90a6db3180258db8d70261610130cb08307706707300042a2a226a3f2aba00200868309f6a61eb0b304500306b3221cc0200671446db2622a714a19400070303e27800618b2760401c35ea01a0113556830744124c625041100c0040347285eb5ea5e9000b2aabb5286b071b01a011355683074412,
0x136c57783e06400200d6855be0230170aa49b16101306955e0cb0830770004d63be5473ba3c43bc0b049c23654550e50c6350216366357930003c83be3ba3c43bc49c50c8555be57763502102313200200d28644200f0108158147e35be0170aa49b0004d63be5473ba3c43bc0b049c23654550e50c23223483e0210236ab59c000b623be3ba3c43bc3c623f8150210233a6415000b623be3ba3c43bc3c623d81402102359b4c9000b623be3ba3c43bc0b03c623b7e300f0103a721b4c859a000232b622342363bf7aa0022871830bc0e20000ae5435500b023776600283e7aa3fd5410000ae4d64ed54755c0b03c561600f01029525e6865ed44257763600200d3fd1a300023249cb622344d65455470b050c50e2363c75be00c0048120aa0d25be4715735070280163cc7661e910d09100000918b0412ae73b12152607548d48d19e3f28790dd0d384b61629087132a3290002a22a42ae73b1212aa2ac5897b548d19e2908713f240d14e8790dd0d384b1340b74c230c2668139713290002a22a42ae73b1212aa2ac0e427176926211b0b74c264b1f30191cd0977690571a60062c07245be0240200112d10220426115242ce86b2e62cf86c1340d384b7b58130f30ce3a456b39503a5e41478f995994d4ef3c276804105a0280160f015f24308014501200b0330300183aa5b44ee0757631d86a54f070b24829d1125ae32a95808106f00000918b0410752ae73b1211ff7660b740d14e3f248d19e2908714c211b2627667690571a60062c07245be02402001100012402204214501200b0330300183aa5b48d808504630f0754894882e52ce86b48a55626d2cf86c48665419d0dd87900000918b04107573b12158169469626e3f63863880e42b17b501a2b149d2654b03e42c11851f90b734d1ec4c200038249c38e3844d60756946963863880e450b57b57d57f27776951734d09f6a625415c64b05a0571f301915f1a60061cd0970f014501200b0330300183aa5b48d808504630f07504100000918b04158126e3f60e454357b57d57f2702767661df80d2513a887b09f6a62e34b019a,
0x10002b18c212132907232986a7560002a732a07232a86a7570002a96b75480177937b06b501f40f00000b03104d04c0000031fa3152322a226a1c26b67fb6a80001fab2a38340f14501240f5b46a7110000af21c234b6b50d384b6c25a95a86bb6b86b76b66b59020002a242b7b00b71964c21b011b22800057b18b26b4c36aa4c3000b622323bb54800f01089b89a8996a9898000b6223c2323bb4c325134d87b1df80d7b37bc4b27b05483874791d40cc09f6a61285fd1cd25b01d01c01930c81325608145b1123540090084c32933a340f00b1c107286a3222622a714a11b83e8151cc0200100941380011060070914fc01703a0a003f3180258db8d70261210960901610130db0cb08307700012123c57b0031cb1fb7c900f0101d94134c71ae21a5cc00023cb623152323bd4fc25187b1df80d64f2bc28f7c92bb28d54e28c35f0cc09f6a62683983813ac4fc02236429f3272434f602c02b1ab2e92d08766070b20af0371ee15a7631d86a522c1597b50b71340d384b19d0bc0020ed00d0172591c109413800110600703a0a003f0911123540090084c32933a340f00b45b1cc02032a3292564c235e87a08107286a3180258db8d70261210901610130db0cb08307700012157b0031cb1fb6ca0e23bc83e2725330bf55448787993a11683e10703f0b63180258db8d70261213ac4fc0223641cc0201610130cb0830773540090084c32933a340f13800b0db0002a457b0031cb1fb0e23bc23487a2725330bf5544878797141350b74c210703f0b63180258db8d70261213ac4fc0223641cc0201610130cb0830773540090084c32933a340f13800b0db0002a457b0031cb1fb0e23bc2340e883e00f2a35080b90e21b600023c49a24023250a6cb81500c895411894893595000b2a2001fa3837fb09f6a65a55a25a15a059e4cc59d87b8e20002a21fa42a3ba23234a1c231500318b38226a7930b74c26ff1d447900031557b0e83f57141457145b401b0c00001cc49e1c465f6360673aa7fb0181cc02016101306955e0cb0830773641455da5b436304204502200049c4d64d2041577,
0x13cb22d62b17c00156e2481e776816b0690fc0ec05b1531381ec09f6a68644067db10105100c0045d735275215a52252316e7d028d76306f08107286a32a6b71d86a55537d91d759206d08f03400b0001212acaf32001fc1fe26e3f63862ae7020e54790015740f51c016e59256e2481e776816b0690fc0ec09413800c0045d708f03412809f6a64797c67c728c7b52bb28d76332a6b71d86a50b734d7db06f08107286a06d4c210105100b26214a2280001212acaf32001fc1fe26e3f62ae0e27036192f810a55d8790dd0d384b6193a18776b732a08106f07286a0001212ac2aa2ae5975921df80d2513a85925a787b000af33f60e83f23f43f827947901a0110b507441e41c7b06de3b30d60d005804605603101803003300100709413812805b2ff0ac20a09f6a686410105100c0045d740722814a11b26630c63f4791d46434b208f03400b0002a21c2af357b2001fc1fe26e3f63865810e33540090083548de2933a31455b46b50050001c40401c21c61cc76c06730f04608507303104d04c7fa76c1cc02001f8d861d00900877238d00300a0b336317e2926b50055dc1b40001214d30401c21c787a4342fb52829087100300a7286b516f75737807286a61a3a28780706122cf86c112000aba12165e2ad83e65237807286a35783e6114868790001212a22a42aa57a7db1c17db25307286a0001218c22af6110d384b61107286a3294868796b732a0001212a22a42aa2ae2ac57a83e1b28236e95910d587700018b1202a37fb1b282393f4c123f87600031512042d7bc3540090088de42c92a6b51450125b407c00300a00b3180258db8d70260240201610130691a40cb08307700049a1c22371c603a0407b300307500a00b06b1610130cb0830770b3045000aba4d31c375700110609109413800007618b50b1fb7561454f65b40800d903b05d0001cc4b41c64ef4ed03b6c20029372590bc1b60005430ae3bc3152356bb1df80d5a45a36b16b04cd87b0003f20e83f44002776b827f3a01ef1df80d8a387b0004b63f24ee0e80e53f44005973f83fe3f627365419d6540dd07286a,
0x10d210d50701a0112d21202943a54c5000000af20093824b76626770405265132033aa3aa1455b476c0001c21c61cc0091c435409f6a65a55a25a15a059e4cc59d87b3540002a2aba26a49b00845b0675ae0737fd03775e2908711cc02016101306d0cb08307745b07286a0001212ab63f35406f4cc87b14b1bc45b07286a5ae06d63f0001212ac26f3f21cc0201610130cb0830776837b00002a23f226a49b008aba3547ec4612908713f28792537b515922c0b73544c211b2a77db06f08107286a0001212ac26f2aa63f7e552669a86e6598451be87925376306f08107286a32a6b71d86a52cc19b0001212ac26f2aa0e93540b72cc19b76332a6b71d86a54c215922c7b535408f11b2a74798df8de8d21a01a107671604c04d8d52ec0d60d00588d70460560310180300337db06f08107286a06d00b0120001212ac1c21c61cd61909f6a65a64cd10105159f87b6cb7bf6ca7be47e0b74c21d748359235408f1d43876197db06f08107286a06d00b0001212ac1c2af32001fc1fe26e47941d7b006f07286a4db4216de3b30d60d00580460560310180300330014cf3e23e30074792ee33100c59835378618d63f35408f03400b0001212ac1c2af32001fc1fe26e3f661976835d4de16b06952216e5531d75920fc0ec76325608107286a32a6b71d86a506d00b17c1e76190941380da0001212acaf32ae26e3f68298301fb07347909f6a68641d412814a22811b7db0b747910105176925608107286a06d00b4c20001212acaf32ae26e1fb50a5200e461909f6a661010a3a18770d384b1343525922ad2cc76332a6b71d86a514d40781325608107286a3b80001212ac2742722aa2ae26e1fb5202700e947900121c0073fc71b3db3a287809413800c004059034653611253000121abb2042001fc1fe2af3540012d43491ec81a03f2e130a4894882e52ce86b0dd8790e80f500c0041ad08f03417709f6a651719d0d384b1346b732a10105176914d4072693525920b74c24796193547db81306f08107286a06d00b0001212ac1c2af32001fc1fe26e3f63862ae63f01a0110b507453c301,
0x13e709b00c0043c807e0371617137ff0cb08307734a2aa40d7b51391d02ad0600540f72cd49028226e2d08760010077720002d41ec3d569565d5596174c08742a940c55748c5274be8704586966636626186a387509f6a660c32c1d86a52cc76300a0060b652c34d7db68f48a55626d2cf86c0dd0d384b1346b732a87915c76906f13607286a63f54e5733f23610001212acaf226a49b0091fa3824b04b31c57e37e72002ae0e968135501a0113322373806816f67600041dd1f7000b2a49b1fa3824b31c520007850a51e51652207577200338f66c45100003e65f7e37e704070270627576300121c10d0c832d3a18770001210768376af2af6617f152a66187925376306f08107286a32a6b71d86a563f0001212ac59157315a2cc0000e50e959054e77222d2e109f6a675e2bb28d54e28c7b53424841d71bf37716e5921ee15a76306f07286a13632a21c6b71d86a563f3f20010075730c87850040007862982d80001212acaf226a0091fa3f24b71c57047f87e42000404ef8370e50e87be53e3f21ee15a2bb28d76332a6b71d86a554e28c7b506f08107286a3773421bf16e4841d759263f32d3a18770001212ac26a3f24b74ef0e526c3f40e85277867524400002061fa4b72004ef6ae78500300a24218f04019700c0a01200f30fd221000af20091fa1c57f87e420004052050c0797721df80d2513a887b0003f20e83f43f83f63fa3fc27975e25187b1df80d65009f6a61c000026e26a3f20e871e8a626c2703f43f83f62723fa2743fc52753e01a53e38327638247100038e3824b74ef8366796791e90002061fa4b72002046ae75200c1202d32210002060091fa1c520020438607971600c1202d332f2724950010d25730c8679356220000b2a0091fa4b71c57e320052620438d83703d50700c5075060002061fa4b72002041fc6ae67900381167600003e6777ff0404ee56b00300a24553e09317901a0113830c87856790010d210d5063a456b1472d1000000af23824b76626770405265131ff6de0012211dd2842240000761c55131fd5ae00300a24553e0c8093179679001,
0x155f0cb0830772b138101a0113832763824890f015f11515e1fe1a600624308024608944f3440407520048120007e01cd09765881387937716e3421d75920b74c21f971312403663f6b732a13606f07286a0001212acaf226a0091fa3822323f24a44b73ba49c1c57040e820034d2ae56e00257d0ad23a5871872c22361f607601a47046a13e0272763824891120ec3452460893540c001b0150d85ab3e740f6154be87000d3081ba4858543dc3a28782861b76162e154f2bd47c68e26549c00156e48d16103055f0cb0830772536c507286a53e09f6a62e62cf86c54a0a30170dd4ce90275e7b42bc28f2e92d087600012126eb2a26a0091fa2323f24a43ba49c7040e820004126c3f41fc2343bc4d64ed2042746af0e589871e8a688d2703f82723fa51807881e8352b352400f0105f352410412757e5be2197aa000b620092323ba49c0412343bc4d64ed51850c55054555c50e5472366166166350000ae3ba49c3bc4d64ed50c54555c50e5472363be0b05be6354ca1da000b623ba49c0413bc4d650c54550e5472363be23d5240f30fd2e109f6a675e00c44112000100700048d00334838f0060d90803541448d808504630f16103055f0cb0830770120c853e3f216e2bb28d4831d75922bc28f2e92d08760d384b4881ee15a57316a63f6b732a08106f07286a0b74c21f97130001212acaf226a0091fa2323f23ba49c7040e820026c3f41fc2343bc4d64ed4ee2042746af2ae4342723fa83748924d3211115a387b0026855be0237aa76623e3290dd19e29087161600d00e26d2cf86c26e2d08762d52e109f6a65fb3f22e52ce86b0001212acaf226a2323ba49c70426c2343bc4d64ed20427443427027238c2b14884882e54898790dd0d384b5242ce86b63f6b732a08106f07286a0001212ac2ae57c7134882e54898790dd0d384b5241f90b74c27be32e2336812322ce86b6610076790117850040008df8de0c446356b00a0895320b677937c63f6b732a13606f07286a0001212ac1c6af226a49b0091fa3823f249f4b04b34b749c1c570435354e35501a01153a2b21a93310da,
0x14144134c71ae0002321c5b623bd5a75fb5a65a76b387b0003f23f40e82796166b487b75e0003f23f40e83f63fa3f82795fb09f6a62291881421eb15c26207f22200026a00934f57a5195894d226c5420e95be8ea94b32a5d55d494a42c9499480003141c542c34f2a403d55f7850043cc66100767901100056b00a0892ed00900854e04102402012104a05a13e02712f06e07a07d0280160578de03655f5170840423541448d808504630f01200b03303001800070400918b04012155672861a3a28780b337807286a0001c234aaf21c665a0401212ad51735501a01153a2b21a93310da3e709b00c0043c807e03734a1391d02ad2cc5730600540f72cd49028226e2d08760017725240070002aa2d41ec3d569565d5596174c08742a94586966636626186a387509f6a651719d34d7db37700a0060761680090088de03640c55748c5274be87068f48a55626d2cf86c0dd0d384b1346b732a87915c14e40d7b55c308107286a63f3f236148908404b1f301915114606354e02402004a05a13e02712f06e07a07d0280160573541448d808504630f01200b03303001804112100070400918b0401212ae2ac55f0013963ca34a43800007607851e51920152400338f45116c18600003e65f6670407ef70e7062753770fd1e42e109f6a675e96c42e3424841d71bf37716e59263f96b3f200110d0c87862982d80b74c21f971366100767901100056b00a0892ed0b60a10c48df3cc5248de0001212ac1c6af234a26a0091fa3822323f24a04a44b73ba49c1c57043520e84891f97136610077850040b74c27be12c61e67901100056b00a0892ed0090080b64890001212ac350af234a26a0091fa3822323f24a04a44b73ba49c1c57043520e82005245eb1151cd0971c107286a26c2ce86b3db3a28783d84bb86d81200012403621c56e0001212acaf226a0091fa3822323f24a04a44b73ba49c1c57040e820034d48900100781b62749c5be2e109f6a65fb2e52ce86b26e2d087626d2cf86c7aa76600d01719d19e2908712d50d384b52428c7b58421ee15a2bb28d7685733f248375d161030,
0x12b10b02366628e632a42f22266200026a1c526c3f41fe03b34f38642e2363be3f22765916850b74c231711d19b46a6160003f226a1c526c3f41fe03b34f38642e2363be2765910e866209f6a66ae6ac59f87b8e632a00026a1c526c1fe03b34f38642e2363be27627826e46a0210230c520e16c1680760a20ad3840c60782170a605c4bc86e12d0820ae05258f87500200d1601026620240200ce4f35aa90202e4b986a0484bd87008b58a86c0bb4bf8743fa46a13e02705f09537f02d01e0e114146d1f51e10f46956856ed2f92ea0030b60a10c400a55f7035cf0504ba86d2fe7831f301900122100700000b0741dd5a704b8d95c800e06300000918b1fd34f2ae11d2b138638b64109f6a65a418616c1680766034571fa3ed14146d1f51e10f465e6a08741ed0eb38809537f02d01e0e155858c8700b768f35548758986a3a887b64138e0030b60a10c400a00b07455f7035cf7b94c284347b3fa46a13e02705f0012210075931dd65658b86c8799238d95c804100000918b1fd34f11d38b3ff69509f6a612807f41615c3a922200000926a26c50a34f57a2783fc3f80e968f00f72f50e4461045ef5783c30a400000918b23434f4d85485100b168500f2612a62070002322402345274ef23a2366e666300f0102a50a20c561816c1680761b81311c900257f82c2b517f65d61a5a77aa0170002323ba49b4a7b2a1c52341fe03b34f2ae42e43654254e54655638650f51751f3fe0b02366628e632a4cd87b7503d50001c51fe03b34f42e38651f2363be27765d0b74c26943ed1d647f00058e51851f0e85893ff6350210232954cb6ab59c0003bab623bc0b03be23f61a0210230c520e0a20024ae15751159b4c90003ba49b4a7b623bc4df54254e5170b03be23b61801a16946a3fa1c358a86c20c1411664bf87410c0950a84bd8701b266182359006587600038249f07638e38469769f6a76af0735248374df2af61700c8962504c54102d14c49350001fab2a1c53854c60011dd0940e00001c507650b0781fd35501a0113555974124c6000382b2a0783842055fb21a93800f0101d9,
0x11201fb2af68390f0670736837b01610130cb0830770002a226aaba0080027838153ce36e1d10bc00024049a4da54354b50a0ab77906b00300a01f8d976c17e0120582eb2b000034f1c403a0407630030b60a10c400a0050150068ea8e632a00042e34f3f626e1fe2363863be1c57500b742f4c242e1d438700057b34f3f772f0a354f28c456159000588b625512b04380e560c32c60c2cc5731d86a50d384b1346166b287b63f6b732a08106f07286a0001212ae2ac3f22797031450123ac5b42961700582eb2b010500034f18b38c2041fb6577e23d84bb86d6574071658792535923521ef0b74c215a3d65732ca4550005872aa1214a14a64b14b62ac2736e91b27db6ec11b14a8234c16640660b71164c213587987600071c11c2aa3152a226d6c55903798761b263f8230004b411c4322ab641411641000b2a38438c2056ab01a0112943a5103000b2aaba3841ca43235238c38223a3fa2722aa3c238a6a30db1455b445b3540001cc26a49b2a21c41c61c26955fb8b7000384382b2a38c20564111155b341000af238c2742ac23c3c42048dd8a54ec5cf0eb2b811148b0b74c211c5588790000e8af270f38c2744df2ac23c3c42048ce5c88f538c58d8726ad87b2623231030330300185555896955fb0b30423ce09309848b58c2322702a20e22dc0e029336f52d01a1690950c502102320e0a20ad0483840c60782170a605c4bc86e12d0820ae05258f87500200d1601023c30ab1491ba9210636410d384b6c607290287961713e0270e10f41e905406067901102801656b0892ed18916c1680760033c100a0582eb2b042c4bd8700c20240204b986a6b732a5cf6e99464c612104a00122100703a36605f1dd8d95c800000918b1fd34f23711d6961117b27b16af87b00049baf22044d223c2ac4343c438c3fb69509f6a62291eb07f15c71000000926a26c4d226e54257a3892760e968f00f01031f0fb12c0bd0446a26606858796a55f51b813100200d8381c917f5aa90265d4f361a5a77aa00e0bb4bf8740002323f23ba26a4afb2a1c523426c3f41fe03b34f2ae3fe51f38611d,
0x100011d7488d069d69d8710008d011b69c69c87100074811b4be4be87000074612158c58c87000011d8cf4bd4bd87000011d7477e685e87000011b7478cf7e585d86f0007441217e285c86f00011d8cd69b69b86f00011d7457e085b86f00011b7458cd69a69a86e00074212169969986e00011d8cb4bc4bc86e00011d7437dc85a86e00011b7438cb4bb4bb86d0007401217d985986d00011d8c94ba4ba86d00011d7417d085886d00011b7418c92cf2cf86c00073e12158b58b86c00011d8c758a58a86c00011d73f7c785786c00011b73f8c72ce2ce86b00073c12169869886b00011d8c569769786b00011d73d7c685686b00011b73d8c507207286a00073a12158958986a00011d8c34b94b986a00011d73b7bf85586a00011b73b8c355d55d8790008de5977be7f98790005968df4904908790008dc5956646648790005948dd7b97f38790008da5936606608790005908d965e65e8790008d658f7b47ef8790008d458d6a67ee8790008d258b6597ed8790005888d15585588790008ce5875575578790005868cf6587e78790008cc5856567e68790008ca5834c26598790005828cb48a6588790008c85814876568790008c657f48648a87900057e8c73187dc8790008c457d1df4878790008c257b16148687900057a8c31451df80d0003f83f44003fc3f23f63fa3fe0d33188db8d700031a3143120cb0d384b6b732a0002aa2b02b22a22a42ae2ac09f09f6a600027427626e26a27027826c2720831455b40001c41cc1c21ca1c60771610cb08307700019218a1b21b282300012011c11a0b70b74c20000e20e40e87b20b71964c21b009c26900059718b26b6100a30e60a961009c0002b0b6259755e4380e35df00c5df0f310700020649c1fa2002046957b16414ba52586d6ba9020004a14b41202ab7171457175b44340001cc1c21c44a966862714501200b3c55b403e34462781903f1c269786b01a01110b2ef3002042af69f8732732121e61c469b86f3300710ac0ba4ba86d1b28235910610e80f587700100709105b1061610130cb08307705909e000041aba1c449c4a1,
0x16c36c390200042d2b35aa5aa9020004372b18588b39020004352b18578b29020004332b18568b19020004312b16c16c190200042f2b16c06c090200042d2b15a95a990200042b2b18558b09020004352af8548af9020004332af84b8ae9020004312af6bf6bf90200042f2af6be6be90200042d2af5a85a890200042b2af8458ad9020001204352ad6bd6bd90200042f2ad6bc6bc90200042d2ad6ba6ba9020001204332ab6b96b990200042d2ab8438a890200012042d2a525125187b0000e82794013a83a887b0003ff2796b46b487b0003fd2796b36b387b0003f92795a65a687b0003f72796b26b287b0003f52795a55a587b0003f32795a45a487b0000e82773ff5a35a387b0003fd2776b16b187b0003fb2776b06b087b0003f92774cd4cd87b0003f72778428a787b0003f52775a25a287b0003f32778388a687b0000e82753fd6af6af87b0003fb27582c8a587b0003f92756ae6ae87b0003f72758238a487b0003f52755a15a187b0003f32756ad6ad87b0003f92736ac6ac87b0003f727381b8a287b0003f52735a05a087b0003f327381a8a187b0000e82713f959f59f87b0003f72718198a087b0003f527159e59e87b0003f327181189f87b0000e826f3f780d89e87b0003f526f4cc4cc87b0003f326f7ff89d87b0000e826d3f559d59d87b0003f326d7fd89c87b0000e826b3f33a23a28780007591217fa86987800075811b3a13a18770007571217f986887700075611d8de6a46a48770008de11b59159187700075611b2d02d08760007551217f386787600011d7548dc4c14c18760008dc11b59059087600075411b7f186687500011d8db58f58f87500011d7536a586587500011b7538db1d81d86a50007511216a26a26a500011d8d87506a16a16a50008d811b58e58e6a500075011b4c04c087400074e1216a06a087400011d8d74bf4bf87400011d74f7ef86387400011b74f8d769f69f87300011d74d7ee86287300011b74d8d57ed86187200074a12158d58d87200011d8d369e69e87200011d74b7ec86087200011b74b8d32902908710007491217e785f871,
0x186f09f4ce18a4be12a7f10b70002a22a44ec2aa11c2b051812086e8df8de75024f01b006000b2a1c52363f626e42e3be1fe20186d00c8c86d28c44d26cf000b2a1fc1fa23323e3c686c00700110609101f0e80f503a0a003f0003155271fb6ff0020a400d00e0640881846b67fb01f02a2d00b70000033151c226a11c1fa2b112052205303c09720900307c0090088de01b16837700a00607611c5574bd03686a5a91f026d3350ea0507d01bf5770d10cf45130b48658a1bb1581614b91500d355135065969e6af0836b860f1b052352216501d01c01910f4874ba47e4b34c24bc0b70dd2d002a0a309d5842f87be0e66165c06ff23c04e01601f3a06b500b03104d04c0000e80e55970031fa3151c26d12340ab54655e71e86b00c0042504c54102d10000bf29201f32a76c0120ec3450000031fa31526c3f41c223442c2a43bc4ee4d60405271c486a0e916a3ab3c70ec3450014e500703a36605f2580003154ee4d65271c71fd32a90132a00042e3be2363861fe34e1c626f0e33f986990032a00042e3f626e3861fe34e1c62370ad3c16b78ff6b70004300ab2703882003503f82373c18688fc6b70004303f82700ab2003503882353c18678fa6b70004302702383c03893503f80751ff8668f86b70003893f82703c02383504300731ff8658f732a00042e3f626e07323634e1c63893be1ff8648f56b70002703f83c00733893504301fd2388638f232a00042e3f626e07323634e1c61fd3be3878628ef6b70004303f82703c02383882001c703d3518618ee32a00042e3f626e3be2363861fe1c703d3518608ed6b70004303f82703c02383882001c703b35185f8ec32a00042e3f626e3be2363861fe1c703b35185e75000026e3f642e3be38623634f1fe03b1c585d8e432a00042e3f61fe3863be23634f26e03b1c35b48dd5b400035031434c1c420185c8d68db0003121c218a35185b8d58d700034e34a1c61c231218a1ff85a8d48d70001c234f31218a8598d38d70001c731218a6c66c69028790001202b34ce4ce9020004392b35ab5ab9020004352b36c46c490200042f2b3,
0x11491ba13a2064c603f1e403a3c929e05f1b50033c100a00501500655f8df8de8d80001c542c2012a423726a31426c5d478303104d04c02f6b60140400001c51fa23226a2a231553b0cb0257937b05480176b578340f00000b0262411e053b1b20130740001c21fa23226a2a282a38b5960cb0257938455480171486696b501404078308a7c60262411e053b67e1b201307401a0111170fb12c0da0e46a10012134a229e3d97ec0b758e8704cc09a26400370700a0050155d414b1bc7ff80d2228df8de01b00679458c6f66be14725c59628529c0a824f4c640f0590001c52af1fa2017463be2365d546a37339f33e65669b1760eb17b5574bd0b758e65e11e3ee7b242e42f00370800a0050155d58df8de01b00624f6b286d03a3c929e14725c0001c542e2011203be23627626e79446a37339f33e65669b1760eb17b5574bd0b758c58e65e11e3ee7b242e42f00370800a0050155d58df8de01b00624f6f60a86b286d0591b76be14725c7960001c52af1fa2017463be6cd66906702f66953b67e18279308a84553f7944d22b620e2051c27c66b50148e55a84601c654138e0c41118542b80eb1ed5574bd7b231718916c1680765180930981be17518f0405fb36c05f1b51b201307401a0111170fb12c0da0e46a10012134a229e3d97ec0b758c58e8704cc09a26400370700a0050155d47ff1b780d2228df8de01b00614725c59628529c0a824f4c640f05914b1bc0001c52af1fa2017463be6cd26f7961ed18786d842000b2a1c542e1fe2015162363be2776f66850ef12314365d6be3963ca2277960e539410b01d01c01901a01116916c1688df70f01b07600306c00a00501500607c67b59628529c0a824f6f640f4d226110d3cc1840596b606702f07303104d04c1827fb61049059101f01404065e58e0b758c7ec3d94a229e0003151c52af1fa1fe2017460758716858df8de01b00624f1871ed86d28165e000b2a1c53f426c03b26a3f22363be8d93f65161fe2018703a761a0174d086c000b2a1fc3bc1fa2333ba3c679a61a79a01754386c63c000b2a1fc3bc1fa2330b0519860,
0x10076693ae0ba7d00a87e60907b21b001f000b2a2af20023726b3151fc3844d24b649c4a10e88de11d6f64fb1537b10fd0002062004d249c50a50c1fa0796a808609b00100711155b3415fb000000af23843824ec23c2748dd8a53c40745252ac0786a600c0045fb2850fe2032474ef000b2a2002371fc3843824a15105161fa0756690cb0250260410330300184a20001c526b3146010560469720310131b20001c531418a4a291e7b209c26997201f6100001c526b0e85974607b209c26949059184d51c6a67ed2af4a35041d56016a85a875a75f3d96696be4a229e65e58e67e7b95905577e50b76a252a57143c0014d200705915429c6147e64600001c52af2016ca53b03f1e41481b75d40001c542c2012a22a423726c26a6a87b20660e32983610001c559526d67e7b211d19b3172228df8de01b00659a0001c542e20151751b12059123666984275014725c24f7945d503a3c929e8df8de01b0060001c542e20112023626e59a7651534f98263ca39743c0002af2010794d200f01021b4c859a10270c5b03a701779a05f1b51c679503f1e453f7924d2007000b2a20134f3bf5d55241534f913d2f01c97a314f5430000762013bf3c74d200f01021b4c859a4185b04d22b60a81c83a701767e0590001c52af2017464606a10b758c59149061065e11e18e0bd0927b21b001f6ca6420e40da1170fb12c1118542b823a57c20e2b64185f20ad18916c3770761686015fc3ce0930980a65fb6a800128529c2130a88718e55a846027d1f24aa4454d32e228666900225200d16014c14b6f61ae01713a20641005905f1b50033c100a00501542c5d58df8de01b00603f1e414725c0001c52af2017463be67e7b20660e37b95902983615d45a84605d553b14866903f1e40d52d00b758c67e0001c52af2017463be26a6f62b924b14f4187302e77dc0a61d655869d18a52421328529c0a81667ef7b229836141922a21520600225200d1608df8de01b00609a0170595d45a846053b14866908a7c65d503f1e40001c52af2017463be26a11d67e0835a15a270559e5a55a08e55a71481b70ab,
0x12421977b10fd0090088de8d855f5a831600300a0b30426a80571c27c60010d210d0c867901104a7850040591210280160260cb0250330300184a275f6ca0362460896b50050150060140400001c52af23750a11d5264ef7070090085328de01b0062ed56b3480891bf0360220421bb1587b209c1101010001c54b757a5970e827571e7050023593072274590bc0e22290000ae2370e971e7032796f600235900d01724d1643280bc0e22290831eb0b30427b301404001b00606c12875600705995626740e0ef32245b03104d04c02f07f1614b90b72d00616ff53b1481b76f67fb01f75a7b97057070001c52af23731575f75600705901f1c153b1481b76f606f5890001c52af23731512170701a0110860d90807b345b01404001b00606c09b0654c110b01d01c01978303104d04c02f0710ac0ba7d02ef3002042af7ee2732121e61c47e00b759000100709115d05b10605953b1481b76f67fb01f0001c52af2373158dc1207054b618e6b82ad08318616c16807611c5574bd16510f4874ba7b273067e02c02b6167057081230d908004e0164906690cc65969e9470bd0920023c300d01716065e6a10e40da1170fb12c00900805301d01c01978303c09708c0710ac0ba7d00b72d00616ff8de0366b57b345b03104d04c02f01404001b06c1705fb05b15d00501500600110600705909153b1481b76f67fb01f7076640001c52af2373150e859575a0832ac2ad11d19c06600026a26c4b459527826e4e85205912700e37300d359f18e11e34111f23c1500a97b22cb2ab0003f44ec4b60e85955973f252658a3f65585912717087f67677f32530002af8dd1217076ff0616a40b75916b67fb01f0001c22af23226a3150038de1206696693bc19601f6010001c52af23726b6f66f60596ca25715d0b304200306c00a00501500607c04e0160d10cf01d01c01906702f07303104d04c1820b76111454c301f6015914904600001c52af23726b2a40e866911e18e0bd09200295100d3624d36163a227d0be1bd4874ba01765e6a10e41d013900c5fb2a00e80616a40016a800420b7bf1c27c6,
0x16ca77b3db7fa35521c7560070594a275f6536112537960001c52af2374ef0090080fa49a8de8d855f5a808100300a0d908008630416303903803607b09927467d3c801a0112d229400c4ef35594e00153200407e03718a4be0e44c00657f15fb7926ca0260cb0250330300180612d00b77bf20b4c640f7560074a275f7a30596b50050150060140400001c52af23712079600478570502801675d42d1560000050150060001c520023718b0091fa5270797927057850040590280161560612d075d42d7966ca12104a02402007e0370260cb0250330300184a275f18a4be0e44c00657f10b77920001c52af23712050a7a300c2dc8174ef1dd0015320045fb4c60aa3490001c52002371fa38249b4a850a51952152507879600c3c834a1391d00600540002062001fa4a85195215252040735326243a409510c01a01179502d01e2460897671f51e17655fb4c600134977202402004a07a07d1567850040591210280160260cb0250330300184a27076ca75f1c27c65321667ef0a87e61786a50001c52af23750a11d7921697207940360956243560000b57920001c52002371fa4a751604020407338d79516c0760033f68080001c50407ef4de72000c7200e10002062001fa4a72041fe69e6240090086248de01b1686b50050150060140400001c54a734c7ee79416c6240090088de94494503611000300a0b51a70761690953670001c52374a751604007338d1ff7920f414146d7601553320002062001fa4af4b351e52220407338b7677600f414120c1552370002062001fa4b351e52220407338976501a0112752fd31a3322373801550011567521f776007a07d0041158127050280164c61210aa30304a0260cb0250330300184a20001c520031450c5225274ee70701a0112752fd31a3322373801550010fd7b10571c27c60d21f776007a07d0041158127050280167076ca1786a54c612105904a0260cb0250330300184a275f0001c52af23750a11d5265320090085328de01b0062ed56b0890361100ec3480001c54b74ee04070570526a0001c54b757a5970e84ee27575a233,
0x127572d00f37261a7aa5f05793d428b72d4aa5fe2c900235900d3074590831c01ac15c745000b6223600926a2323f23ba49b4a04a74b04b43bc5274ef4df51759159559758626c2344d73f450f4ec4dc57e50b58057a26e3f65846e72703f823827475f00f2612a63712070002402362324b75274ef2346e673d0831ec61632373d000b6223600926a2323f23ba49b4a74b04b43bc5274ef4df51759159559758626c2344d73f450f4ec57e50b57a26e3f62703f82382740e874566301010411a67d33c33f0eb2a947d34f74508361660b11d3c80e60a918e23b0d334111f64d11e47a3097b2158000b6223600926a2323f23ba49b4a74b04b43bc5274ef4df51759159559758626c2344d73f450f4ec57e50b57a26e3f62703f82382740e870373d31c2c500282d00f01061a6187aa000b622362323ba49b4a73bc4df5172344d723854254e5460aa0b067d00f01061a1f87aa0a708773d0bd000b622362323ba4b03bc2344ec23855f55955d0ab3c800c3c867d18a4be1394a51171ce2020e44c00b77bf20b2c07240240200220420010077922752fd31a27407b09901a01179607e03712f06e5980067f932d61176007a07d4a202f00478c6ca5fb12440f0591150001c52af1fa07800904153a0b77dc2e739514700c2d24c00e475f00100779276059933253a000b2a2af2001fa0782044a84b04b31201fc38b7960b76a51781554be18a1a90002af1206ab8338280737920b76a51781552374be18a1a92b20010070596536bf00065f2af2001fa0782041201fc6ab38959800c5983a53a4000b2a2001fa0782041fc38778c1394a562f00c5992d2000b2a2001fa0782044b01fc52107538b75f00c89729435378c62c86696496296396196500065f4302001fa2041fc0753896531552752fd31a01a38327638276007a07d1157056790110c81786a50b769826c0e77b10570182d00610010d210d7520040280164a202f6ca5fb40f4c60590001c52af1fa0780095266111cd09777c26c6983d87d93aa0050150060280160260cb02503303001809808932d7f952669900c0045fb40f4c6,
0x10951697207940360050155a602d01e0010073d953a01a01179607e03712f06e5980067f932d61176007a07d4a202f00478c6ca5fb4c640f0590001c52af1fa0780091fc6016243670002062001fa2044a769e5a60fb32e12f06e0090088de3c21101174a513900c1633040866c201203903801b0060657f10e44c00b77f932d6a51781f776007a07d3560596ca00300a60b70502801672079402d01e4a202f0360b50001c52af1fa2040095270401fc38638838d0753d969a1c44a04366565a660105a0631f301902d01e12f06e55869c65e58e7b95904905915577e54964641511462004862ce1c35673e538f0064872cf0ba39408c8030976592903d967f62e80b7772411e04f070b00c3561633040860657f16ca73d0100170594ef04b02801672d49a0fa03903808016155d0b77f932d7e60a867b20b2c07247887891694952320240204a20090088eb8e95a83be3144252d71fd36002f1100b50001c52af1fa20400952734c4ef4df1fc38638838d07503d60b7b20ff14e2cb2ab07f26260b00000926a2323f23ba49b4a04a74b04b43bc5274ef4df51758959159559758626c2344d73f450f4ec4dc57e50b51b58057a58a26e3f6584236b626e72745a60834cd5a66ac64d00023600926a2323f23ba49b4a04a74b04b43bc5274ef4df51758959159559758626c2344d73f450f4ec4dc57e50b51b58057a58a26e3f65846e7b6227427060b00235939c1983d724e0bc0b922907f0831c01ac15c60b00d1270f675f000b6223600926a2323f23ba49b4a04a74b04b43bc5274ef4df51758959159559758626c2344d73f450f4ec4dc57e50b51b58057a58a26e3f65846e72742703f864d0831ec6163237450000ae26a3f249b4b04b458959159559726c3f44ec50b51b57a58a26e3f66e72742703f86d86db0e860b17d2ba69274f08361660b11d00211a0e60a91932b91d60d334111f64d11e47a3097b21580000ae26a3f24b04b458959159559726c3f44ec50b51b57a58a26e3f66e72742703f86d86db0e87037457b20660c17b95901581bb1ac1bf4905910004ef11b4d34ec57a,
0x106509b08616d11879a1140ca6161431231ef52317131d2154430881845960ef1cc0201614b953a0bc2a10020a400d01705906453b6104906a40610e916a60b0d908018f03c05301d01c01909714013c04e01638e3dd0350272fc23412e12b06e0672101820090088de01b0061686b50ec0140402020033f61a70760b75891c10942db4c00e41d013901f08a26c0e70f300c5015e543779462372060129c2573d932d0001c52af1fa07807369f0406117088190003f44b658a5914ec5265975953f25580e82715987b209c86b0001c21fa3152340035976d10ab54655e0e871e52308312870d5231ac22932207f00026c49a1ff50a57a59726a2745420e95960836b16cc3f03a938b6b30ef60024023128b65669b7b211f5cf7b94c106509b2b302c02b39d33d1110ec3458541f12f379a1140ca0a40170f83d881d53a1751485960146104906a40610e920d08a26c0e70f362d6681e001f06716b7053440401823d932d01a0115980066ca05f0ce31b3a44c640f0595e25e04874ba0b75891c10942db4c00e41d01390001c52af1fa0780731ff4ec4d44d94ee4d64e938c60b7b209c26a10f2094874ba4b12e348658a00011d4d94ee4d659727553a7b211d2ac0fb12c65e6a111c18607f1eb0b304253a8540ef5574bd0d90807041894c106509b2b302c02b2a66762ed00900837b3468de01b0366b508900300a00501507c18420e2b679a1140ca0a40175960140406104906a40610e920d04e01608a62d6681e001a0111690950a87e659800631b78c1614b90b769826c0e77b10d10cf4c00e41d013900c5015fb40f4c605943708d01e01f06707303104d04c18229c2573d932d0001c52af1fa07807369f0404df6010836b13a938b6b38b97c47b211f5cf7b940b2b8111000af243420426c4a65864ec4df26e2ac38c8dd26a23c3c427453a0cb0250260330300184a20001c50083143d916c79402d01e03607661740f13e0274a202f0114c605f0e10f41e90540600e96110010070591dd00353a00a0050150062206010001c52af1fa07800932d53218a4be0e44c00657f10b77e60a8,
0x131456b01f4a21060001c51fb07932d56152b3c401f72906716b7521823d912000c00405932d0d54905911560612d068476b3a16ca29d1cf18a4be0b721c59622164d0001c52af1fa2ed56152b3d93c46266774f872801404072b0090088de01b0062ed56b00a08903611008f7836100280161b201306916b7054403580001c50792a25976ae6b020532d0570184a22332421970fd1c27c60090088de01b27038d0366b50140403d907c00335800a0050150060b30424fb00c00405932d6ca2db15320b7bf22164d0001c52af1fa11d5961cc0201b20134fa0670730341823d91200001c507969320332d62d4f075834637b08d01e0090088de01b3c20366b50140405577e50a80fe36765669a1c44a04364905910b77e746124829d7dc2e739514700c00460178c01d01c0190b20af03701f02c02b06707303104d04c1820d908000306c00a00501507c6530066bf5fb40f4c66ca2573d932d0010070595960001c52af1fa07864d64819223879a2571140ca4498477b20a36161431231d56110ef08d01e3ff51060b55869c0b75df5220140402f80881840020a400d0170000ec3f606453b61001f7be0001c51fa31500326e5135155175192a211c1204de58658459762d39d27e0ea0e54872cf0ba0002af11b6d10ab3c70e540151161408337460260445500026c4a626e4de26a54e27670f6117b211c2a91421880005175195895860e227760b7f106530408601a0112d21630b77e74612484397d00ba247203000b2a2af3823840783864a14a94b44ec07538820360152317131d21544308818400200d06407f1280944fa1cc0201614b91776850ef1236be4ef3e933628471e1f407879a1140ca0a401714353b6104906a40610e82a004e0167fb65e6a10e40da1170fb12c00900805303c09708c07120301d01c01901f0ba7d00b758c6141547f106505416302c02b06707303104d04c1828de01b0366b501404000300a00501500607c01a0112d229400c00436761106c78c6ca5fb2573d932d4c640f0590001c52af1fa0780735967b211d19b95508317759865969e65e6a17b94c1,
0x166058f14013c04e01634637b08d01e0487e66681230cc15412600132d0d26ff09110a09f71702c02b4ce5897bf37a5960f803c05301d01c0197833136104906a403104d04c02f0090088de01b6020361db01f09700306c00a00501500607c56b7d05574bd0001c51fb75611d67b0d338a28e3260e627f80d23c1500a97b211c07f2a76110003f426c52626a3f24a64b657a5865925974ee4de54e55e27670f60464d0930981f407805c7dc22240a4c24bc7b26bf0ef04e01666058f6681230cc15445560404811c67b66653149446253053908d01e1692fe2352f92ea00300a0582eb2b007c65736812600132d0d26ff09110a09f71701d01c01902c02b7836104906a401f03104d04c02f4ce5897bf31337a59618972006c56b1687e65574bd0001c51fb75611d34f60232628e38a0836ae0d30e62b817b0eb23c1500a96020003f426c52626a3f24b65865925974df55e27670f2722780e36bf1c72f317f0aa1505965b21037f77be23c7175897bf35a0e60a909d5840831ef04e01609c7b267617601d01c0196686ff15412600132d49e2470ac1ed1866160cc1231d55574bd16302c02b78331361003104d04c02f29f2930090088de01b03606c0050150061db01f56b0001c51fb11d5974363524df38a51055e70e67b0832ab2cb65969e16510f4874ba00026c26a4a111d27626e2742780e56763a00e66b87b209c1771d51870003f45263f251658659755e2776680835185ff74b74800026c26a4da4a254a26e27670b64d18d1790930986573687201681266850900ef1230f300306c00a0582eb2b007c7aa09601703a0a003f1710cc01f56b0001c51fb42e34f59127623662d7b211d19b3172220001c51fb42e34f59126f2ed85d1be22b2844fe8426850ef1230cc65e6a10e40da1170fb12c6be7aa09601717118d1790930984ef00900805301d01c0197836d909003104d04c02f03c09708c0710ac0ba7d00b75891c17562d00616ff00100709101f1705fb05b05932d15d8de01b0366b50140400f303f00306c00a00501500607c56b2ed0001c52af5961213d94a20001c51fb,
0x15906b058c10b3797f116501d01c01920a2fe2352f92ea1705fb05b15d00132d0071ad09116302c02b7830d52d061049059103104d04c02f29f29300952f3df46a0361db01f0f303f00306c00a00501500607c56b0001c51fb35211b27761500225200d01716085d2ed65e84228158e2f57a649446218d17909309865701f5fb05b1ad32d15d0f303f0621ca02909f37902c02b06702f0731824ce5270d52d00d47f15965290fb12c00306c00a00b06a07c56b4c00001c51fb34f11b2773c358c4c24bb05c4b364600011b2b10e540154b5610527d68511d866000011b2b171a0e540159352b68c33c19d16155d00011b2b10e540173b4f818817c1a221146a09900300a07c1705fb05b1ad15d1e700132d0911597b55897b211b1287560d27db2561363521776ff5925170140401db01f00501501b00604206c56b63f5964f80001c51fb1215270b20af0373e00090080050158de01b0063de4657767836d909001f03104d04c02f56b0001c51fb7f046a45339120000300a07c69145f7e27b213409f5270833f276958946a7030cc0ef6e960259601d01c01908d01e12e12b06e04e0167834c37db25613663f03104d04c02f5170140401db01f00501501b00604206c56b0001c51fb1212764f80090083e00b20af0378de3de2110993241597b55890833f21ee15a5737034de2986e960259613663f01d01c01908d01e12e12b06e04e01678325635d03104d04c02f51701404001b04200300a07c03606c0050150061db01f56b0001c51fb1212760e546a74367762656152b3c40090088de01b46a0ef0f318d1791705fb05b03a0a003f32d15d6c07035960cc3f23578570361db4f830861c7fa00f61a1fb1147aa44b0b20af03778328719839c32c6a200277901045b25603104d04c4c314502f09309800306c00a00501500607c6136997560d26ff76600d00e23e3290dd19e7e72d517109601f56b0001c51fb1212762b152748c5276580dd09f63f61558c0002ae2a42a21212ac5866020d359f0e627f8190831ef09c23c1500a97b26761ed53a38e3dd0350276161d56040ef1614b9,
0x102f17109601f56b0001c51fb2360b02b155f2767080e80e55864c800200d01724a0e527e0d327d33d64217a0b40b117f54c07108c03c05301d01c0197837fb52709004f02f62609700306c00a07c1705fb05b03a0a003f15d0050150060ac00132d0d26ff09101f56b5960001c51fb0b023e43655f2763f63f88902ed74c4b465669b6767b252f1652096162c94c80507d005c7dc4c24bc2ed5574bd65e6a14874ba0b74c0044000b623f423426c26a2323f24da4a24a15161204d95112360b023e2b155858c19312704369d5580ff14e00268b25a00f01041b35a18e11e08319b11d65e6a1044000b6223426c26a2322360b023e2b155811d2762722742780e352f0836ae2665fe6ac0d318e33d3ee11e17a54c0be7b210f40a64d2a80003f426c26a3f24da4a24a14d951155854858054a5825912767094c818e11e7b210f2e46b81d51870003f43f25165115585805865912772ed85d2ed8426850ef1230cc65e6a104461501d01c0190fb12c0507d060f0107560d245b2be3c602e7bf0687ec2804bc7aa09617118d1790930981705fb05b32d15d58c01703a0a01146ff1fb02a0480526a509f26f04e01678309003104d04c02f67b4ce7fb3bc59618916c1680767e60b75274c800952f3df46a0361db01f0f303f00306c00a00501500607c56b0001c51fb35262681573968905e00024023250a49a4e25425520b160f00f01061a7aa2a51571ea1aa0f617d0022c860f000b622343bc5262323ba4a14b64df4e855f54854e5522365590b06151320210230b127916d2b70b47aa00f0103d331f0bd260088000b622343bc5262323ba4b64e855f2365590b00ab60f0210230b120e0a20ad2b70b412d0820ae0025801601023c3000b623bc5263ba4b634f4df55f54e55a23758c0440bd0920023c300d01703a0a003f16062d28100952f3df46a0361db65e58e6154c009f37902c02b78361049059101f03104d04c02f4ce5270d52d00d459612a0d908000306c00a00501500607c56b7f10001c51fb35211b4c885d60f1776ff84228158e4c801718d17909309822726004e01610348e,
0x123420200306c00a00501500607c2a82660ef3d612e12b06e7830d510a09004f62602f24e64261a1fb1147aa09601f00e17156b4de0001c51fb2360b02b155f2765913ee0d31f22ed6ae6af82382c1cb09b0861705fb05b03a0a003f15d00132d0d26ff09130d0c10d908000306c00a00501500607c0832a80902660ef3ee4905910502cf7b95900b75274ba48710f7b25fd8586160cc01f12356b0001c51fb0b023e2b155f2765917090e86421506ff3a01ef65481a14013c04e01601f06702f07318262600306c00a00b05107c56b5a01f22ed6ac81b0001c51fb0b023e43655f2760e80e55975482733ee0b74ba4870be2ed6ac5907b906619c02c02b7837fb52704f62602f08354f3ee11e2a809001f2660ef56b0001c51fb0b023e43655f2765917092780e35fd7b90660c10d90800031cd0975fd00a10107c56b5900b75274ba4870be2ed6ae0001c51fb0b023e43655f2767090e33f627554f19312704369d00200d25a00f01041b35a1f20507d00b769c5580ff14e2ed8583ee11e59f08319b11d62d6164c858c1230cc0930981f407815412652707108c1705fb05b03a0a003f15d0ac00132d0d26ff09161a1fb1147aa00e20903c05309700306c00a00501500607c14d16501d01c0197830d510a1bd04f62602f17109601f56b0001c51fb2360b02b155f2765917084de55814222c0831ee3d724e69c0b74ba4872c900026c26a1205592765917082722740e94c82cf0501f248739d2ed85817b23a0487e564954f0434be0b75274bd5574c861514d61a1fb1147aa09600e17116520903c05301d01c01901f7830d510a1bd04f02f62609700306c00a00501500607c56b6164de2d87b20001c51fb2360b02b155f2767080e20e862d00f0104d741a4d40835fe000b6223426c26a23223623e2762722742780e540061500f6d741b35a711000b6223423223623e2780e54002715fe00f01041b35a1f20502cf0b752767648739d2ed61a1fb1147aa85817b40b59f00e71108320903c05309700306c00a00501500607c1ed11c6164de2d814d16501d01c0197830d510a1bd04f626,
0x10b02b15fd0b752767b2d00001c51fb75654f0b769b65628b51a67a62a39120069c55814218817c1a221146a0991e762d00e1231711140961fb83802c02b52714013c04e01652030243d0f709b0860d90802e407108c03c05301d01c0197830d510a09004f02f62609700306c00a07c1705fb05b1ad15d0050150060ac00132d0d26ff09101f56b54f0001c51fb2360b02b154e55f2ed6592900683502ba2ed00f01061a7aa61158c00d0502cf0297f17b20667b95900b74ba4875fd1776b8000b623f42343bc5262323ba3f24a14b44b61204ee4d92360b02b155f27771a71c7090e862d0021aa3cd0882080000ae4ee4d90b055f54823d6110021aa3cd08820800f01061a58c00d27e0be0294c12ed7aa0687ec0b75907b90667b210f000b622343bc5262323ba4a14b44b61204ee4d92360b02b155f71c71e7090e84015805fd0021aa1ea0871090000ae4a14b40b054855d23b58c0210230b127b2b70b40022c817d0f6132000b623bc5263ba4b64ee3be0b055f5522392ed0be2ed61a1fb1147aa09600e17185881b6ac7b210f16501d01c0195fd4de0ef34637b08d01e7830d510a09001f04f02f62600306c00a00501500607c56b4874ba5574bd0b752758e65e3ee0001c51fb2360b02b154e55f27654f00f0104d741a4d41f20507d02ed80d8696c018d1790930980f353053149446201b08320903c05301d01c01909754f3013e62fc23412e12b06e7830d510a09004f02f62620200306c00a07c1705fb05b03a0a003f15d0050150063cb00132d0d26ff0910446a162d58c61a1fb1147aa00e8584874ba0b752758e65e3ee6160cc1230ef17109601f56b0001c51fb2360b02b155f2760e82725fd0d359f64e7d28197d17d38501ee0003f43f24b14e95215595900e80e327154f54f7b210f8230832a80902666160cc01f1230ef56b0001c51fb0b023e43655f2765800e827270958c2a82c96111d500026c26a4a64de54e2765805860e94de3d758c1230cc0930981f407815412652707108c03c05301d01c0190971705fb05b03a0a003f15d0ac00132d0d26ff09108351e2fc,
0x10ac00132d0d20910022527ab3ee00d01703d0b40b16ff46a02a09f26f4ce5273bc59618b14013c04e0167830d509001f04f02f62600306c00a00501500607c56b54f0001c51fb49408351e2662c93d73d624e00026c26a4b14e926e5595915802760e94620210231f103c0530971c701d01c01924a6b77df29917318d1790930981706d43d36ff2270f353053149446201b00200d0bd0920444c01025784450502cf09f26f04e01678309004f62602f4ce0d554f3bc59612a0d908000306c00a00501500607c7f10b75274ba48765801703a0a003f3ee1141fb01f56b0001c51fb3c646a0834533912001733a96436b40ef60024023128b65669a12957b2de7b211f1cb39d54c17f85865715412609b0860d908007108c03c05301d01c0190971706d40ac00132d0d20917b95905577e50b77dc05c10e0a60481570ad00200d5fd02346a1141fb1830ae10211a02a01703a0a003f09f26f4ce5273bc59618b14013c04e0167830d509001f04f02f62600306c00a00501500607c54f3d36ff56b2273ee0001c51fb3c65806587b20660f710f2e41d518700051652451159558658027765702127b2b70003c83bc3ba4b64ee3be3c03c686f62d0210b127b2b70b479c24b0003c83bc5263ba4b64ee55f3be5510ab5fd08212d0210230b127b2b70b40526a50b74be043002688287000b623bc5263ba4b61204ee2b155f6d96e30b03be55046a60f75645b2be3c602e7bf0687ec0b74be0431d22ed01001717109652e17c1a221146a0991705fb05b03a0a003f15d1e700132d0d26ff09120711a02a5fd09f26f4ce5273bc59618b14013c04e0167830d509001f04f02f62600306c00a00501500607c56b54f0001c51fb2363ee00f44d44c44b0002402342324a94e15192362386d82ed62d00e1231711140961fb0cc02c02b14013c04e01652030243d0f709b0860d90802e407108c03c05301d01c0197830d509004f02f62609700306c00a07c1705fb05b03a0a003f15d0050150060ac1d518715412600132d0d26ff09101f56b3ee65e58e5577e50b75277e60482ed02a54f0001c51fb236,
0x11d759251701404008400501501b00604263f5961bc0411995317d814c19a0570185563bc4940001c52363be0090400e81215838a76460c20240207bf09f0484ce7fb3bc3165961897e60b70001c50094df54f11a12064300f2a63712070002402362342324b74ef23e6e63d700f01061a1131723597aa0172a637130745919839c3d70831bf60000767901104a1ac49059178500400000501500649402801659a2817e74be22c14255869c1961ee24e65e58e36115c1b10643bc0001c52360ad0094ef0e911b6420012d410d0c81c00000768370e971e6af27760061a6c9000b623bc3ba3be3c623f46a00c71f0c607814739574a5866461dd00100753207e0372aa0ff55869c2ad11d65e58e0f70667b95905fb40f1567850047050280163bc17709c7b25616b88385a246a4905914c24bb05c4c61ad4940001c50092b104020054b11b27753000c0045fb2d44c63aa6de00501500640f0280163bc0980891c01ac5ae0071ad22b40a4940001c50090402005975822770e946a7e50481575fd44836f55746a72079402d01e77853067e61a5481723fe7aa36e00e2a454f65e58e54c0c60780390387b95904c24bb05c53105a3bc0001c50ad26a0092b12360407f87fc54b11b6d32760e85fe00f2a55110002402342324a72364df23823e6d65fd7b211d19b39e1be0005915820e826f54f7b206619c39e7490004a34b45955820e827354c6165a50003f20e82795313ee083000b6223423226a2b123654b11b26c23e2760e827426e27227853000300a10149a0800c10667b95900fb2ac11d65e58e7b211c1860001c50404df7f87fc11b0e858627546a5fe5617b20ff14e55869c000b622342322b123654b11b23e0e82782713ee4a201f0001c518a3bc5c37fb53b4940643d912f06e0001c542a0ad26a4b118b1707b20ff14e55869c3513760832096160cc1231656423d32276601d80521d30ae4620ef17383a5463013e62fc23412e12b06e2023cb65e58e65715412609b0860d90807b95905577e50481570ad4872cf0b77d005024a0e507108c03c05301d01c0190971705fb05b15d,
0x16570170000050150061fd2d706411302801624508930a5563bc7135282fb0997e75965110001c50090ad71d04003d23649a33650f4ac46a7aa00f01031e4475fe04132e12f06e6755308df01b45801700011366f6220c60780090088eb8e94e43140e32d736022002f03600501500608449a64224508909f23007e0374be4ce7fb3be59612a3a87f16461a70761fd0643bc0001c50090ad71d04003d23612051100f01061a4ad7aa31e44710e000b622323ba4a33bc0ad2344db23623854a45876007a07d5fb1f745828e4816a604a0a75902bd24d2262f466f6220c607800900895c8e95a93be2d71fd36022002f0360844ab5300f712a7f11567850040000050150064940280165d624508917709c4905917b23502ba6b865929006817d0f60830c13a846065e58e6601d80521d313b04125a61605a3140e319c0390383bc0001c50090ad71d04003d11b0e82b123949a7b211d19b3513260000e859159226f4600090080fa03903849a8de01b8e94e43be3144252d71fd4c649400022002f00300a0d90800360050150060843bc0001c50090404ed3a800300a00501500639229a51d0d90800c10835117850040aa34949470502801609c0661fa48028e19b11d4603a867e6082411e03bc6922ba7b24b74810001c50090400e859159559720027055355755b51951658a58e59250a40167700134977202402007a07d3d545853244107e0373bc2ad0f75fb40f1561774c60f51ad0001c50092006af51951650a71971f71d71671a27751117d0f600f01061a11309d4ae1724011c84002a551102d01e1576431b10640687ec09f0c20240207bf4ce7fb3bc3165961897e60b70001c52360ad0094df12011a64623d6462ae6990a30170005ab09f63f06f58913659651701404008400501501b00604210a7f953105a3bc0001c52363be00904055f0e812165861a83f7aa3d7010307000b622360ad2343bc2323ba4b74ef55e6572c336872079402d01e0361872ca6025fb4c600c0043aa86d3871d47da1617db06f5891366de04a0980891c05ae00700022b4080831bf7050280164b87b2,
0x10e812166f6587aa6570170000050150061b11720641137050280163bc0001c50090ad0400e812123642c18916c79402d01e3bc03616f0760030fc61d7e60b77f112a3a842c0001c50090ad71d0400e820012049a16155d02e30933c30613d1ec6777b959049059114f2881270430c502102320e4751327b469f0bb4021b87b23502ba6b85a20830c146065e58e6601d80521d313b04125a53105a0e319c03903865929006817d0f65fd0101b106461a11309d4ae1724011c840009f23007e0374be4ce7fb0d47f16460ad15749a16c79402d01e3bc0360050150060760030fc3a861d5960001c50090ad71d0400e82001202ac42c0fe5a62a90eb0010075322aa0ff2ad11d0f75fb04a15678500470502801617709c4905917b240b33f6b85a26220170410641b10e319c0390380c153105a55869c65e58e5577e504842c09f23007e0374be4ce7fb0d47f164316c79402d01e3bc0360760030fc3a861d5964c64940000050150060001c50090ad71d0400e82001202ac54f49a08319b11d14e0ff7b249a000b6226a23223426c2722740e827854f5895915862362766225b20831ed11c61533f40b000b6226a23223426c27227427854f5862362760e549a7b20ff14e55869c3513760830c13a853010e0a617304153105a0e319c0390383bc6601d80521d30ae0001c50090ad71d0400e820011b2b123742c7b20ff14e55869c3513760830c153010e0a661605a19c0390386601d80521d30ae09f23007e0374be4ce0ee59612a3a87f16431a70765fe17328718324d1645115d404123202402046313e0270090088eb4e43be3140e32d71fd36022002f42c0360050150060843bc1570ad49a0001c50090ad71d04003d61d8522bd6b80830c13a804119961605a0e319a0570185567b21ab2e97f309f63f19e7e706f5895965170140400843bc00501501b0060420001c500971d0403f42a426e55155d0e81215fe68151701404001b00604264372079402d01e5907b940e05819661d0092716200c452c77349404a12f06e07a07d3bc5960001c500971d0402007e37e754f0e95116587aa,
0x149b4b44322ab67b22d1182180920444c06d161a1131fe1024053081ba00e00c0045fb04a00000501500675d4f21245d45a902f36211549424e65e58e0b75115960ee6642cd0df7dc05c10e0a608325422e1963bc26732824d16467b61d0f015c0001c50090ad0e90412b167700f01061a1131fe2497aa00e50b3440404a90c30721df28a1850e77b10570185ee13e0272c508b2ce4864b126549c2b11a61b84020bb69f7b484f75182578e80e29a01a01138327660078c1150012d400710d7520044940280168df8de0c40a10b601b81200000501500604a1241c01ac4905915fe08325422e1962673286770220421520985115960ee6642cd0df61d0f015c15e0643bc0001c50090ad0e90412b123667b5fe7f102916424d0001c50090ad4d32a44db1202b155c67728226e7f30dd09f63f1341120002ae2a20e98dd0412a412151100f01061a1131722d57aa01700000501500632137102801630710a7f909f63f13435722624d48f49a5fe1520985905115960240200ee0220420df7f524308066f7b940e1b10643bc0001c50090ad0e971d61d0f617d0687ec4580170000050150060641130c60781721b105c7dc09f0c20240204ce7fb3bc59626b7bf0b70001c50090ad4d32a44db11a2361205fe09f0c205c10e0a67dc4ce26b7bf0b749a48f24d1645900002ae49b2a20ad0e94d32a48dc43423751109f63f0dd1343570002ae2a20e92a443443812149a51149a0030fc3a861d55a23202402046313e0270090088de01b1600360050150060843bc1570ad42f5907b940e5fe0001c50090ad71d04066f30a55671351701404008401b04264672079402d01e3bc0360050150065960001c50090ad0400e911a23642f85d22242f5d524f03a3c929e1608df8de01b00614725c0001c50ad03b0e942e20149a4cc8e523f5900d47f10e31721b14c649400000501505f1b502f59a28158e64616c1680760030fc3a861d1608df8de01b00649a66f0001c50090ad71d0400e85fe5a25fe13628718324d1640830c13a817342c04119953105a0e319a0570185563bc0001c50090ad71d040,
0x10210234ca3844ab41500f4470c607804126753105a67e60311c5577e50481575fd01002d01e53061a1131724ad61d64159a28158e22e7aa0640170000050150061b155b09f23007e0373bc4be4ce0d52d00d459612a3a87f17b206666f1f60767b959042f0001c50090ad1204df11b6080010dc0071dd0540608e55a90d47f11721b14c649400002f0090083e11f51e13f79660360050150060840030fc39229a51d6937b469f0bb4021b80836b822e04125a32824d22667e6082411e02cb1cb0d39682d82ba35065929006817d0f63413a805a7d44b76601d80521d313b3400390383bc30d7b206666f7b959042f0001c50090ad04011b2b123953047502d01e4000487e555711c1860210233367c14b30d36ae2d85616af82382c79751939e7b206608353054f65e58e04126766f1f607653105a67e54c0c60780390387b95904c24bb05c42f6394ac61d7aa06400e1b155b1721133bc0001c50090ad4df11b2b120054b6415577e50481575fd44802d01e36f61a5481723fe7aa36e00e2a455b11c18608353022e04126753105a67e54c0c60780390383bc4c24bb05c10e7b206666f1f60767b959042f0001c50090ad4df11b2b12006d361d18611c5577e50481570ad7b20660835308df8de1604f117304126766f1f607653105a67e54c0c60780390383bc7b95904c24bb05c10e0a642f0001c50090ad4df11b2b123755b05c10e0a67dc67709f67b02402048e0390384ce0ee0d47f16431570ad68136159651155b3a86642cd61d72079402d01e3bc0366410050150060001c50090ad0e942f7050280163bc64242f6410001c50090ad0e923668130a5563bc7135960001c50090e90402ac1213615305d423f59002f10e0a66420831bf7050280161ac49059122e19626761d45604309f23007e0374be4ce7fb3bc59612a3a86417f114255869c0b736115c0001c50090ad0e92a411c1206770b73577e61897f112a0004ec4344df2ad5110b77bf26b0220424be2e807b09909f67b02402048e0390386774ce5116642cd61d0ee3bc0df5960001c50090ad0e90416417bf6410c2000,
0x125d0220420b981204a4c649400000501500665929006817d0f609f23007e0374ce7fb0d47f15962e807b09953002d01e3bc55b4be60342f0001c50090ad1202396417b20a927f3507cb0000e84e34ee59758a3fd62300175d3bc32f3492c02720220421a927407b0990001c500904151950a38d4a530933c6b815f7b21581ec3340214733ea79d2881270433332f034b0b917211308375a02801649059124608946065e58e6601d80521d313b04125a53105a67e4a50240200390387b959016155d02e09f23007e0374ce7fb0d47f15962e807b09953002d01e3bc55b4be60342f0001c50090ad12023954361d7b206619c15832300049b4b40e859557a2734a533c3091ec60b6b80003f20e83f458951954350b57a5175862773ee72401165365b69c78c1152c01ec30933c00115675200417709c7b24f86b808375a02801616155d4905910410074a567e15f1ce20224608981204a4c64940000050158df8de0c40a10b601b0063ee53105a54f65e58e54c0c60780390387b95904c24bb05c42f02e2c453202402002204236f61a1131723fe10e7aa36e0ab4482a45fe09f23007e0374ce7fb0d47f15962e807b09953002d01e3bc55b4be6030001c50090ad1206d360800f25d2a200024023249b2344d323623823e6ca5325320040000ec34849407e0372aa0ff55869c73003903865e58e0f70667b95907b24f86b808375a02801616155d49059104161605a3bc0001c50090e826c3f44e84ee20411b2002b127026e27207373b4a50010074a51171ce20201a0112d275d2944f21d072212f06e1182180920444c009f23007e0374ce7fb0d47f14ef2e807b0994be6036d161a1131721024053080ab1491ba00c00481204a4c60000050150068df8de1604f136211553002d01e3bc55b4940001c50090ad1202375fe10e0a65fe15209805c7dc09f0c20240204ce7fb31659626b02204253002d01e3bc55b7bf0b70001c50090ad12011a6037946237200001c54a74de0405305306080000090ad1c51204df55b0ad1576436460001200ad0091c54df11a5300831862680792890a7029,
0x13625ae22b4082ae69909f1872ca60200100710d0c867901104a7850044945d44ec02f1c00831bf7050280164b823d3072270a35927b260c01700061c3081ba7fa65c28718342c5587b50ee13659658963f51701404008400501501b00604222e04126766f53105a42f14c19a0570185563bc6030001c50090ad0404ac5eb7aa06415e1133bc0172911fe4ac50f55b59c0001c50090ad23c0415fe46a0003be3bab623bc23f3c65eb5eb11512811b18545a5884853080a36163dc7fa20a30c7b264b1f30190f015f1a61cd09781317329960c7b55890ab1491ba55c3072274905927db7132e658b09f63f19e2871837e70ee0df19956e1126030414941481b705a1511460280161130570188df8de3c14ed0b64ef42f5fb04a00000501500612475d3bc4f20001c50090ad04123759c44701703d0641130c60783bc1fe15e1520984ac50f0001c50090ad23c0413c723655b77c11512811b18556e4941841511460280161135d60b645a5884853085f93dc7fa22b4082ae69920a30c7b264b0410570181f30190f01a61cd0978135893f25502ba17d0f628d64e0a30ab3722077f265e61605a15f5737db7132e658b09f63f32c39c1986a20ee0df59611260325a42f81200000501500604a3bc1240001c50090ad04123950f0012c35a602d01e1872ca60200748d1c04b87b20e77b100481212418564b1f30190f01a61cd0978135893f25502ba17d7382411e01d723d0a355c49061615f5927db7132e658b09f63f10a30737100f01001700015e7f90ee0df19956e11260300501504149404a06405a1511460280161130570183bc8df8de0c40a101b0060b659642f0001c50090ad23c04123623e2384ac33650f4ac3fe45831059c295000b622323ba4a33bc0ad2344db3c723623f44733650f4ac45846a1721137aa00f01001700000501500631e15209853002d01e55b4470c60786086415fe1b10643bc0001c50090ad1206037b20ff3755582cb74e1117eb69c6232bf3c62460894905914a514f28812704313d0210233e863402402030613205e61d7aa1840ab3722071b15fe172113,
0x107f1614b90b758b26d21525e1a60064be0431932df07b0990021da00d01703d3071725960240200390380ee3bc0df0f015c3aa0001c500904123d3c72ac28d09f63f1342ba0002ae49b4b42a22a42ac0e92b01720012c35a602d01e18758723a3ff3cf1f60760a35ab60200748d58953e16e2bb28d5734833421d75922bc28f0e77b10048121241850833272430801ab2e97f309f63f3f219961615f0f019a56e2ba0240200390380ee0df17250b3440403d12fd31a21525e1a60882082460890bd31f1ce2021932df07b0990021da00d0173077b224d0c904140f49403d04b05a1511460280160630570183bc8df8de0c40a101b0060b65960001c500904123d3c72ac0e83aa6b967b09f4ce0002ae49b4b42a22a42ac2b01202ba6687078df8de0c40a10b601b00602f2f139b0c37c60d70820526a52a911c5574bd08375a0280164906a402a24608954f65e6a10444c24bc1b02ab2cb65969e6165c015f0f03230240203bc1581614b90b758b26d4be0430001c50090416cd6e30ab3c754655e5585500e80e52b11726b82b91d608375a0280161614b94906a402a54f65e6a10440bd31f1ce2024c24bc04114e0f060607e0370ff55869d0b758b26d4be0431932df07b0991720df21525e1a60063ff3cf1f60760882082460890021da00d0170000c930761605a3bc15f0001c500904123d2ac0e80e324d67b7e802d01e7ea09f5ab0a309d58411302402013e0270390380ee3bc5960001c50092a454654e55e2ac2780e32b017267b7dd31868d47c09f4ce6024b523a0002ae49b49f4b42a22a454654e2ac0e32b04011134858407af0210234ca1da3a64157aa1b159c17258845a77c1158df8de0c40a112811b18522b4082ae69920a30c81212464b0f015f1a61cd0978135893f25502ba17d73a2bf3c67db7132e658b19948901b08404149404a0641f301915114602801611305701823202402052c0b63dc7fa7b228f2bd2e90a30170000050150065ab09f63f0ee13659611226e24d3212430805fe4ac7f360353105a3bc42f0001c50090ad3072c336853002d01e00c3aa098089,
0x10a10b601b00681240f49403d1241332ba5960240200390387fb3bc0df34202204207b09900f50c1da10444224915e2a105e0001c50090412361203c75420b154450f0021041937360000ae0094a80ac55123b4ac00100710d26111a0e720500f50c442249000b2a2322346946af23623c55f54254407823a0b148900210439a2a20000ae00949b0ac54285323b42f3e42c101a0116530010070e77b100478c8df8de0c40a10b601b0064946ab00000b06955e11512404a3d906c3bc0001c549c04143038c50d0782d22a377b00782a79066a3c400c5995972d203d8df8de0c40a10b601b00611549405e00f01009d28d34202204207b0991043103397a182478d49343200221430716d1180da62f12f06e15e04b3bc0001c50090412363c754255907807338b33201a0113322374c640f4940000050150060001c54b338c38683242c01a0112753322371550010071f77600047d578c0fd7b64c640f03f5930001c54b31fc4eb20420069488c8a23ff3aa7b20ff3751581bb48504107e0370f065969e42c42f01703d04b15e28d19e4c24bc61605a15f3aa65202e7bf2ba5960240200390383bc75b75c34202204207b0991614b91df69748658a4874ba55869d0b74be0001c50090412361203c77484830832ab2cb3231587b20ff48300026a49b4a826c57a58a5890e827827626e27448508314e60600026a4a826c27827626e27471148300f0108ce41a4d42b91d67b239e1be000b6223223423623c5505825890e827826f42f1110050150066b13ea63c4a52aa1ec1583758497b21d62b96b88385a228d34202204207b09981240f4941ad1240001c50090414343c755057a5890e827742c00c4fd1f30195692351cd0971110050156b15411a62b52654b128d34202204207b09920a29d2481880012d40070e77b10040570183bc8df8de0c40a10b601b00681240f03d12418528a08325422c51b1422662c922907f0f015c1154940001c50090414343c754257a57c57e5805890e93aa0b71127bf26b4be2e80000414d34e02ad34208325412813d39a25d0220422a704126222902e7bf,
0x14c004434c0020bc0b77bf02e0000ae0ac1202b16ca6e15432d20434ac00d00f28d4a84be0b77bf02e2d25320105eb7aa000b620092323ba49b4a83bc0ac0414d32342361202b13c62383327e33e839a00221400f28d07236b5eb7aa000b620092323ba3bc0ac0414d32342363c62386cb5422d24ca814000b623ba3bc3be3c60b023d28d00f1da1040b905e00024000923204123423623e5420b107208325418572c82b00f0100b905e1bc04119928a1df0720b77c60c350f3592ce01703d04b0631fe15e28d4ac2142d207e0373070434832ba5960240200390387fb3bc0df34202204207b0990f015c3320001c50090412361203c73837b20ff2aa44d1d200f0100b905e55869c8417b76b805a15f4421df0720b77c60c350f2ce01703d04b0631fe15e28d4ac2142d207e0373070434832ba5960240200390387fb3bc0df34202204207b0990001c50090412361203c70e833243e39838124308001a3835f81f80297f100c2dc8167240112760c878c50a4a800113300710d75200402801681240f12426111a02a2d000f01019834c0444c00b77bf02e2ce0631fe28d4ac00d01703d07e0373070434832ba5960240200390387fb0df34202204207b09915e04b3bc8df8de0c40a10b601b0061154940001c50090412361203c75432d212719300200d00f01061a7aa000b622323ba3bc0ac23423623c55123a0b02ce7b20ff37534e44f34404062209d2140410f02d213e0277b95904862ce08b2c650d49c2b11a661605a15f55869c65e58e5577e50484015f22c22361f607601a0113320444c029400c77b2a35fa40561b3a178c11500113300710d7520040280168df8de0c40a10b601b00681240f49403d12426111a02a2d000f36b1da1040b915e2a105e1df0720b77c60c350f2ba5960240200390387fb3bc0df34202204207b0990001c50090412361203c70e82765420b14427b206619c30b74400049f4b40e859557e2732d250e5692351cd0972d26c14fd1f301900c29d24844d1d20434831150010070e72055780507d00b72d002a4897b10570187520040280168df8de0c4,
0x10a101b0060b65960001c50090411212731a615a1ee57376906f0df59658963f1120001c50090411212711724a52aa40d7b51ec34d7db63f0833f27034880f015e1fe1a624308081200012444f3440407e91f607655760217202402003903806f5890df56e11200501504152704a04b05a1511460280160630570183bc2e98df8de0c40a101b0060b65960001c50090411210e22722703327b233233c06f5890df30a7131125960001c50090411210e22722707052e928226e6640dd09f63f2e97f30002ae2a22a42ac12159533c1394a622d15a57300c12000100748d5891c016e59211263f5960e77b10040570188125d73f038b04a3bc1241850833272430801bc5216167d728f15f2cd1ab14c8df8de0c40a10b601b0061155270001c50090411212722707050e559433257e5f376815f24308057338733c0a360c7b55895ab09f7b21cd0f01f60767db63f7033f260250a4a800f0100170001da10411315e19919a56e00501504149404a0a405a15114602801691a0570188df8de0c40a101b0060b61725960240200390380ee3bc0df1122d54420001c50090412365430b12460833742ca12811b00026a26c4de57b27826e58750a2702720e31cd84a64c8360f60a370305a76158d09f7b260c65c57e1275587b563f1725960240200390383bc06f5890df1122d500200d0ab3722073070bc0b92460001c500904112123911377c1151cd09712840620f7db18545a8533dc7fa22b4092f61d136f2ae69920a8441f24aa5ef8130833741f607658723a6027b211302402013e02703903821536d3ff5f100205e0b93070a309d2145ab3f21997030f019a56e04152718420705a15114602801606305701813409f63f19d06f5890df1128df95d0c40a101b0b659681200000501500604a3bc1240001c50090411212395422460210234772bf3c64762411e02c70f60687ec0b74be0432ce20824608920774266a3c45f900213205e2d200d0b919833207e0373072ba5960240200390387fb0df34202204207b0993837aa04b01700000501500615e1fe0633bc0001c5009041236120442,
0x12ce0635a704b00e3071fd0df1bb2208df3f837c07a07d2632422330570180090088de01b00627038d0361100400031a600a1010b304225d2a20240203bc05e6ad82382c0001c50092752044d32b13c45426ca11371675947a3090d70010070fe5a60c502102347502d01e0a20ad6431a707600380244f0b30421eb12d0820ae0526a51021ae6a90e76403aa07a07d7b100400010105701849428e51f66058f0d36ae5a118e11e65e6a17b21581614b96af28a1df6970b75563bc1a64c00440bd09200200d00e3076ad82382c0001c50092752047031fc2004eb7042b13c40b02370df7b211d2ac1581bb2541150410f01ce2026ab0000050150061248571614b965e6a10210232f41520983840c60782170a605c7dc12d0820ae0526a50b74c00440bd09200210205e15f00d3070e21832ba5960240200390380ee0df34202204207b0991130ab1491ba2e91fe0633bc1720001c50090411a60836b18ca20f01703d3a92bb6b315c7b211e55268c54911125d0e2000af200926a4d326c4e82042ac23743454257a5913c43c738c27411500175d32f27200756a46b3371552752fd31a76049407a07d35611581204a1245d493204102f0f00d70210232f41520983840c60782170a605c7dc12d0820ae0526a50b74c00440bd09200210205e15f00d3070e21832ba5960240200390380ee0df34202204207b0991130170000b52e91fe0633bc0001c500904138d1720431d20020bc4be0b77bf02e0000ae0ac6ca6d91202b154315f00257d0ad23a4b500d0ab1491ba3074aa4452e91f24b281363f6b830a1f971315f0833741f60762ca6020df06f5893323f204117270359611205a3bc0f01a60001c50090411211131ec01700000501500604b0630570181fe30715e11324d54a58571324620f1d47db63f6b840c15f0833741f60762ca6020df0ee3323f204117270359611205a3bc0f01a64420001c50090412362e95ed28600200d00f01061a7aa000b622323ba49c3bc0ac23423623823c5450b01ec56e11200b05104152704a04b81a15114602801606319a0570183bc15c8df8de0c4,
0x100927520438c2b112011d3fc0e33c42362bb15542c78c7604940040aa0013030001c54b320438c2005220741fc07824d00700122105406003a36605f0001c55250741fd1150073552a322111505e29100f4484d110436f31536e4ad0001c500920438c2b112054254a8dc3c42362000b124650905e00f0104cb8b86340240207913107a92527a80ed5a709d0022143070622393a81a604b3bc0001c50094d254255d3c51721752490c37c600f01042f31033325200200d0620294c17b90660c17b21581614b928a1df6970b71f63072394cb0170002f03e817202e1242450893a82ba5960390380ee3be54e2281bb02402049404a6ad13e02712f06e07a07d0280162632422330570180400090088de01b00627038d0361101fd0031a600a1010b304204b3bc0001c50092ac27520438c4d31fe3d701025211a02a2d000200d0620297f1000b622324b70ac4ef2342b186c23e3be11b1f616155d72d0b77bf0004ef4ec2754d312073b1247b21581614b928a2632422330570180090088de01b00627038d0361100401df6970b77f10290df0630390385a700e30712404b67901104a2450897520040004940280163bc0b90660c13a87b91151b62200031a600a1010b304259a6c00e22a71bb58919d1130001c500927520438c4d32b13c454217200113300710d0c826111a02a2d00b74b91611587b241654920f5b32291bb00e00f36b05e4d1104000b2a0092324b74ef8372754d32346af1202b13c45422362380e20b11243e42c101a0116537f40010070e77b10040570182052490c37c678c13300f36b4d11040b90e20df5480390385a72a100e3073a81a60294c10b75904c649400000501500604a3bc0001c500920438c2341fc2001202b13c46cb8dc11500f36b61a7aa0a710908700200d0b90e2000b622323ba4b43bc0ac4ec2346cb55d0b00df71675947a3090010071f77600d708213b0526a50210234762411e02c70f60687ec00221413200f01061a7aa0e76403aa7b100400049428e51f66058f0d36ae5a12b91d655869d7b21581614b96af28a1df6970b758919d4be043,
0x17b21581bb1614b928a2632422330570183bc0090088de01b00655f02f5a91fe0361100400031a600a0b50b30421df6970001c500927520438d1202b111d4d31131132390620022140df0630390385a704b3bc00e3073a81fd0031a600a1010b30420001c50092752042b155d5424d30b033223d02a6a44900d36504b80003f23f43f63f83fa71f2b111d5273fc0e35962e900900823305701824204026328a1df6978de01b00655f02f1fe00300a39120045328b65669b7b20660c13a87b94c111c18653002d01e3bc5574bd0b77f10361a61101010001c500927512042c7542460b73167f10d40001c51202a51fe7f10d40b73162ba5960240200390380ee2462e91bf7050280163bc1a61eb1fe0001c50092ac27520438c3097b211b7db06f58913616e59263f5963611a60001c50092ac71f7021212e97b211b1eb14532916e1bf7050280163bc59263f5963611a62e91fe0001c50092ac27520438c2b12460011333d700710d0c867901104a75200400010149411522e0c10d467e7b959073d0101831d27050280160ed11a00200d3072bb06312f06e5a704b3bc00e3a81a60434be0444c00297f102a2d02460001c500927520438c4d22b11202e93c80920bd108087127193000b622323ba4b03bc4ec55155955d55f0ab2bb5d45a959a6c00413bc02f0001c500926e2b11202a426c20111542d71624d07a07d0d71150790620fe5a60040001015d45a931604102f41918e11e65e6a10440bd0926166ad5a14940c50a20ad0487e60210233840c60782170a605c7dc12d0820ae0526a500200d30710205e0e22bb6af17202e7bf0294c17b90660c13a87b211c18653002d01e1a65574bd07f1eb1614b90b75a704b00e0633bc0001c500927520438c4d22b112011a24629d1cf47f00c12024d07a07d0d708213b0526a51150790210231ca06213200f01061a7aa0fe5a60040001013880eb18653002d01e5574bd0d36ae5a12b91d655869d0432ce0635a704b1080a71090390383bc0870294c100200d00e30724602e7bf05c7dc7b906659a6c022e0c13a81a66ad82382c4940001c5,
0x10361a611008f4f500d00e3070001c50093f82701202052b155d03d3232381922de1297e00210238686c14128de01b10200e2e900008f1c57ee00065f2323ba3bc3f82702052b120023451551d23a23c0b00ab3c23c411d30924c33a8c75f400f01061a7aa017000b2a2323ba3bc20523451d23a23c0b00ab5542362e97ee0b72d002a11a3d71c583773c00f0105f810422616400200d087000b620092324b70ac4ef1202b152555d2344e46e422e0090082330570182428de01b00655f02f4ec13600300a18f0402635563bc0361a61101010001c50092ac27512111573d0101831d22e953d08611522e0c167e7b95907050280160ed11a00200d3072bb06312f06e5a704b0170001013a81a60434be0444c00292465a902a2d00b736f3092ba5960240200390387fb3bc1fe0001c50092ac2752041201130920bd0446a165e11d2ac0fb32e12f06e2ce0635a704b0a704369d5580ff37549752e07e03700300a0b549523234d1fe8563235340240204671081ca06210903903808700200d00e30733253d0863a817202e7bf0292465a96af7b211c18653002d01e3bc1a65574bd07f1eb1131614b90001c500927520438d1202b111d36f09a2e338e0c48e55a15a704b0174c66260000e02dc10303303001882c67b0390384330240203bc04200300a55f02f0090088de01b0060361a61101010001c50092752a442c43227238a23423a3c235234d2322708df8de01b0061030330300183bc2dc4f94330420001c549b3fa4322aa27238a23a3c22013440c867901104a7051a600171610d7520040aa0d24940280163bc0001c50092043865262002e92e91bf70510d00100767846711330912a2465a92a30a90e64897b105701875200400010149402801659a6c022e0c13a81a60c37c61335b375e6ad4165a16ae82382c00f01000e4d11040b90e205e02e7bf3150a43bc0001c50092752043861202b111d3c43fc0e30b13320a90e65b322900f1752490c37c60b94906a402a11a66304b01000e1fd50700049438d1152a714a67977f77d2720280162450891040e205e33202924602e7bf,
0x103a3c929e05f1b502f8df8de01b0060001c500912042c42e2362342011013447c50eb1ed5574bd7b23172228df8de8d84e259a6c067b8561130c60784c24bc7b946d1f51e11410010070000050150063963ca1c91f31646ef2a22d21b63d04c11016ed0030fc3a81fd0c52b521613a08b7c70e50ea2dd0507d002102320e47527813125f0bb7ef0b71c80a222564353002d01e1a67f10290872ba5960240200390387fb92700231500d3075a73700ab1492e00633bc0001c50092ac1206e42351155ff1be8646c03f02ec0fa86538b6a60050150d908031f0fb32e12f06e1158560b30421614b965969e1130c60780390384c24bc7b955869d04324b14f1a92b230939846f43e79e79f4a150313b0820d724d07a07d0526a58de01b0066c100c29401a0111695301a637f0950012130fe5a600402d01e3bc78c5fb4c640f03d4940001c50092ac2b12366e11fc26c23a5420ab03b11d8dd3be3c43c23c75160782001f37b21d67c807e0373507ca2411e068f0417040090088de01b0060360ec13f0846b06a303a5e41470330300184695354330420863a81a646f3e246867b0240200390383bc0001c500927443226c23a5424d257a58a3c227238a3891ff58935211515c54c0000094a34b45825952731130090087751f30192f971c8de01b0c438e3c71a800c71d1205e15e081e32d0361a60050150060843bc0001c50091fc03b51650e5100791010020ed22e70502801639900d08733200606312f06e5a704b01730772643f56d5003912004a443a6724f500300a3236ae2670c13a81a65fb04a4c64940001011130292465a92ba5960240200390380ee3bc1fe1150001c50092ac2753092bb0434be0444c002a2d00b73091081090a71ca2390620021f800d00e00065f2323ba4b44b03bc0ac4ec3f82701202052b120055d51551d6e53322bb12f06e0434be0444c002a2d00b73090638df01b00656d5004964641511462004a443a1090a71ca0390382390620021f822e04b02801624508939943f3a85fb04a0006736254934323bc0090088eb3144252d71fd36022055f02f5a91fe,
0x17b94c10290872203142fb0996742022b521631c38f00608b7c70b722e0a73a81a62a624508900200d30728d6aa2d721b00e0000091c52362340b02b123823d12003d33208322c1424523d41297e028b65669b31604102402007e03730932b3c77c71614b94c24bc65969e66805a5574bd4906a402a0b40b11567857050280163bc1a655869d04324b14f1cf5e665e6a104416d11839772300c3661200ce1a832d0000091c50ab2b13c720011d51626c2721fc3f44e14e950e07932348553154f00026a3f249b4a827457a58258a26c2765895910e83167720aa4940013030001c538249b4b320051651e50a52207207829e0090082332428de8d855f00300a18f04037e01a0113e42c16530066c10010e77b10042052490c37c678c5fb3550072a305e02e7bf13300f01000e29e1de3164ad05c7dc8321297e01042261643704c60000361a60002b111d6e4af200934a1fa38249c4a43141c52342000b12eb0090084644962005f08de8d855f00300a0930983ce03600042c2a4af234a4a43141c50406d36d523d29e00113300f2a637120710d0c873d2273700002406e40764b72344ef8376af0b16e62937b206630d23b7b94c10290000e84012b171c11d55c26700211a02a2d00870297f10000ae0ac2b16e46e711b22e00f6d75b241b000b6223223623823423a2782714001f317909309818d5af5fb04a0010dc4c64940071dd85d1be5867b24b36440c607833e7c215114610303303001823227067b0390382dc0240200e02930ce05f1f31fe53105a22e7aa04b3bc0170000582eb2b00001c500927412042c42e43223623423a3c238a2720e858203b34f24685d26417b0eb1765574bd3a50002db2dc1030330300187ba13e02734f09a48658a0b75907b967e7b229823227067b0240200390383bc2930582eb2b00030fc3a81a64250001c500912042e4322363be23a3c238a2720e834f26d22e0835a24cc04159e8e55a704b3bc0174c64940000582eb2b002f0001c50092742a442c23427227803b34f1fc26c1f30030fc3a81a655f8e51fe4cc09a26459a5a704b3bc0174c6494,
0x12ba5960240200390383bc08a7c61fe32b38f0067c72203142fb0996742020000091c51202000ab11d51627226c3c750a50e51e52203d2452eb0b722e00d0ab5153072a624508911049404a05701815114602f8df8de2ec67501b00633216444e2ba5960240200390387fb3bc1fe34d3211a70760031a600a0c956531a73f0000091c51202386e36e423d29400c29436f01a16937f0955a60c50a25fd64300228d00f61a0635a72eb0b722e00d30766301038376008405701815114602f7aa00e32007a07d0ae3505113a885753002d01e04b78c5fb1560c86790117850047050280161a64c600000501500604a3bc4940000091c52b11200732001fc2386e238408609b51642c1555f700f3d20a73200ae0001c52324ec4b32340733866ab2386e26e53830a70870294c100200d00f01061a5810526a50b75907aa0ae0000ac2323ba4ecb623bc2b11202342386e223a8dc37159d93c0835a24cc59e5a55a00001c526a2743f53445a23445a90d731604105a02402007e0373091614b94c24bc65969e67e7b94c102908755869d04324b14f1a92b265e6a104416d1181d013928d0635a77aa0022eb0b722e73d0c82765067050280160a70050150844943e246805701815114602f00d3072328de01b00641500f01000e5f715523731b32007a07d0ae3505113a885753002d01e1a604b3bc6c10000091c52b11200732001fc2386e21ff38936f1151080000091c52ac1202353505116bd0004ec4df1202ad34d8654cd2ab6094a150331604105a02402007e0373095113a885753002d01e3bc1a61614b94c24bc65969e55869d04365e6a123213b0820526a50b74c004400268b3078de01b0066c10000091c53f426c23623442c1200733891fc1ff86b3c00b05505582b134486596d7100003500733891ff3c04302380e923227515576000429e24d5fb77200049404a13d39a53201004b49523202402061a02e7bf1c91315f639229a0bb7ef0d70823d13f837c07a07d0090088eb36055f07c1fe0361100c90526a53231015a96c00c50a22a56431a70764251130c60780390383bc4c24bc,
0x12d702f11007a07d0360b51de08213b0526a51311b80bb7ef4762411e02c70f60687ec5a71840ab37220706309f0c20240207bf4ce08a7c61fe59634d3a853002d01e3bc1a60000091c512038d2000ab11d3be2393c05892040733533142676b80f73161614b94c24bc65969e00026a3f249b4a82b12743f411d58952455c59126c0e82201552753f837c0090088de8d855f76056b3562200d70210230170000b53eb39229a0001c531434a3ba4b334c3bc2a442c38d2003be3c086686a3c220407303d2d74a443a2e95fb0003822323bab2a3843bc2344e40b00ab55423a23c23620529e0090086256738de8d855f0036724f50360ec0001c531404034a4ac03e2a442c4e52423e11f51e13f70030fc3a839229a3eb0210230ab3722077a20630090088de01b3c200c8c60d71f776007a07d1dd0017160040070004940361a60050150060843bc0000091c53862003be23e2393c086686a3c20722042330090082332428de8d855f00318f0400360ec0001c531404034a49c03e2a442c4d52942931f80297f111a02a2d00004b74ef0768372402342b16af0b111b20222e00d0ab3072930076790117057520040280165fb13300f5152941043704c60000b72eb00501500608449404a05701815114602f1015a96c02ba5960240200390387fb1fe34d3a853002d01e3bc1a616444e2020000091c51202386e36e424500c4fb0b30420030fc2451130c60784c24bc67e7b94c10290872b52165ee13e02708b7c71202db1530dc29e13d42f1fd07a07d4c667901104a7850040000050150061015a96c061802e7bf1c91315f51f51e10bb7ef0d70820526a50b702102320e0a25fd64322e2ba5960240200390387fb1fe34d3a853002d01e3d77050280161a600200d30759b4c900f61a2947aa44e1645a73700ab5150633bc4940000091c51202386e36e40b020201a63316976776510c0955a64415fb1560c80001fa3824a74af4b3b2a4df3848372006af51651e5220731fd2753f837c0090088eb8e94e42d71fd07c0361a600501508415576000429e24d5fb36077240f49403d07a07d323,
0x120522013b0821e016c0526a509f0c27bf4ce08a7c61fe59600f01061a7aa0a708700200d2a20240200df0630390385a701700000501500630715c1011de2804bc17235034d3a853002d01e1a604b3bc0000091c512007311d55d58920420718953002d01e1a67e62ba59602402003903808a7c61fe2eb1f800501500608449404a0570181511463bc02f3150000091c512011d55d2000b115c15c0838cc02163e3ec07a07d12d48504107e0375b11614b965969e6b14d423a0487e609f0c20240207bf4ce08a7c61fe5962b86b311100501500648b4bd23900f3d261a06309d58083c33b0621f82f50a710903903810808704b30934d3a853002d01e3bc1a60000091c512011d55d58920423686a38c0ab1e00fe5a60040004940c50a20ad24d07a07d5d41de04102f41923a0487e62b86b311100501500648b4bd08609b3090a70d70603050540790210232391ca03903806212d0820ae0526a509f0c20240207bf4ce08a7c61fe4ef34d3a853002d01e1a600200d3071021f81645a71481b70ab1491ba0633bc0000091c512007311d55d20423717202102307909b06217202e0294c17b92075344670b30421a22113de00900831455869d0432ce8de01b0060990032d707a07d03623353d0861311b80bb7ef08213b0526a529e04a4c649400024202f11049343200a0b51de1c57ee4762411e02c70f60687ec09f0c20240207bf4ce08a7c61fe59634d53002d01e00200d30713200f61a0a73a81a61090390387aa1085a704b0ab3d20633bc0000091c512038d2000b011d6e523616c17c1e88e53445a704b0174c649435378a02f5be04116166b27067e02e7bf2ba59608a7c61fe2463091de4f35550240204b935018916c1680767e61130c60780390383bc4c24bc0000091c512011d23a2365893c207303b38a34f82959520708351a67a62a39120070d00c3560007210f414146e1c949496e3d457973228b65669b22005a07e03734404130965e6a104416d1180da1170fb32e12f06e67e1130c60780390384c24bc7b94c102906207909b0860210233eb3f73e11f51e129a00300a,
0x121930709f0c20240207bf4ce08a7c61fe59634d53002d01e19805e0b900f3d21330a73a81a64031461043150a43bc0000091c512011d2002360790b110101a01137e29402f0840fc1de3e42c165338c69e0010e77b10040570182052490c378c3550072a313300f01030e5470a74031040b905e02e09f0c20240207bf4ce08a7c61fe59634d3a853002d01e1a60ed38604b0022191463071014c649400000501500604a3bc0000091c512011d20086b23620415136a3023840010df4c67a70070fe5a60040000050150064940c50a25fd0487e628d00f01061a4783865817aa30e54732007a07d35004b13b0820526a509f0c20240207bf4ce08a7c61fe59634d3a853002d01e3bc1a60000091c512011d20086b2362040ab1017600dc8270001fa4b32063842002045230790df0821e055869d0436ab4c649400000501500616c13b00f01061a7aa0a70872a20df0630390385a709d04b0526a509f0c20240207bf4ce08a7c61fe59600215c1011de2804bc35034d3a853002d01e3bc1a66881722463070000091c512011d55d14600900846415114649620050056d2381922de1297e08de01b55f02f1de0030fc0930985e349f5fb04a4c64942070c50a20ad0487e62410070002330d73372170a605c7dc0210232391ca03903806212d0820ae0526a509f0c20240207bf4ce08a7c61fe4ef34d3a853002d01e00200d3071021f81645a71481b70ab1491ba0630361a60050150060843bc0000091c512011d55d23724600149f25c1f750500007607252251220124142d7160010fe5a60040aa21349402d01e3bc0000091c50722042375162002070a70870022ce0635a704b4ac00d01700000501500607e03730715c1011de2804bc35034d3a853002d01e3bc1a60000091c512011d55d5512361722ce0a708700200d04369d55820709f0c27bf4ce08a7c61fe5962a20240200df0630390385a704b01730715c1011de2804bc1722204c649467901100000501500604a70502801635034d3a853002d01e3bc1a60000091c512011d55d0732331560c84405fb000382b2a4ef384837073,
0x14b93ec1130c60780390384c24bc2dc0e043304266205a67e7b93713070635a704b3203440413090ce05f0030fc3321150090086ce01a16937f3842450a78de01b0360050150060841fd1f51e107a07d4c667901140f7057520280160d715110c0950010070fe5a60044940c50a22a51e029501703d2330487e609f0c20240207bf4ce08a7c61fe59634d3a853002d01e3bc1a61720000091c512011d2002040783c70ab0b02421f776000424d20708440f49403d1f51e107a07d0360050150060d715116c2261721c91311b80bb7ef09f0c20240207bf4ce08a7c61fe59634d3a853002d01e3bc1a60000091c512011d2002040783c70ab0b02392330090088be8de01b5af00501500601a01176776536605f0011dd4c64940aa3fb0001c534a3824af4b334c20020407852238c51e1fd20724532007a07d10903903800f01001700000501500635034d3a853002d01e1a604b3bc0000091c512023623e23c2381e00090086ce01a01137f10c0958de01b69624d7950d70fe5a60fd0e77b100405701820715c04a4c649400027a5821640c502102320e0a20ad0487e609f0c20240207bf4ce08a7c61fe4ef34d3a853002d01e0022522191463073ec07a07d12d2f51515a71481b70ab1491ba0630361a60050150060843bc0000091c512011d20023717239943f5fb0003824ecb2a38452420515c00205e0e202e2191463070820ae15c0526a509f0c20240207bf4ce08a7c61fe59634d3a853002d01e3bc1a60000091c512011d20086b15108322c1424523d41297e028b65669b3161614b965969e66805a2c33685574bd4906a402a0b40b115644070502801628d7aa30e54755869d0431932df49752e07e03765e6a10440bd31f0fb32e12f06e0090088de01b0068e53440413090dc03600333222616c6ab2e904b4783863504a443a24202f0844934320fc1de32007a07d0820526a51c57ee0021015fb04a4c649400008f15121930767e1130c60780390384c24bc7b94c102914609f0c20240207bf4ce08a7c61fe59634d3a853002d01e3bc1a60000091c512011d20086b23615c2d2,
0x10091c511a12010129301000e1f80297f100767901104a0394947050280163bc1a600400000501500611a02a2d00b70382d50000091c52342b10b10c27853cc0001fa4b74ef2066ae0397b967e8e53440413095a704b09d2193504c649400000501505f1b50030fc55f02f1de8df8de01b0060394c102914609f0c20240207bf4ce08a7c61fe59634d3a853002d01e3bc1a60000091c512011d0385727253d12450d728d1e061a0635a704b09d2191462f515122616c6ab0381725fb04a3bc4c649400008f1130000091c512011d2000390030fc33266c46313e0270090088de01b70903600501508400631c2162b51a80ce08b7c700f01029509d42f02e13d1532db0f62c754568050300c00403d1202214941010390687ec09f0c20240207bf4ce08a7c61fe59600203821914630717235034d3a853002d01e1a604b3bc0000091c512011d2002041130030fc3f837c63d3f73e11f51e10090088de01b70900c00400012022110149403600501500608429a3eb1311b81e01725eb28d0bb7ef09f0c20240207bf4ce08a7c61fe59634d3a853002d01e1a60020383070210233ec07a07d12d2f51515a704b09d2191460633bc0000091c512011d2002043c603968505a65d0ce05f2804bc5af20704a30236a0010071dd16c2268e51de34404130967e7b94c10293504c649400002f65e6a104416d2790fb12c0090083e11f51e13f78de01b0360050150060840030fc39229a3eb1311b81e01725eb28d0bb7ef0210230393ec07a07d12d2f51515a704b09d06300203821914630709f0c20240207bf4ce08a7c61fe59634d3a853002d01e3bc1a60000091c512011d2002040781010395fb04a4c64940000050150061016c900f3d20a73a81a640314610431012d1511723150a43bc0000091c512011d2000b10380525817400d700f01001703d0a740314610431012d15117231504b0386a509f0c20240207bf4ce08a7c61fe59634d3a853002d01e3bc1a60000091c512011d2002040783c70390022191463072420000091c512011d2002040783c70b00387c05ae644103033030018555,
0x113604102f14c5563bc1a604a24f5d50000050158df8de01b0060570000091c503811335012a7f10385967fb3a81a607e0373bc1010000091c512004a7f112a3a81a63500c210104a0000091c520005720f0bc1b600231500d0ab1492e03071d47db06f58913663f7b20636b83619250833091bc04119970359651701404008400501501b00604205a6ef0c219a0570185563bc1a60000091c520012104a00f01001700072e20a30c82f1f24b28135892a553002d01e1041b88397cf84e7646a009f63f0ad57d23a4b56021367b20636b83613440833093f204119970351701404008400501501b00604205a14c19a0570185561010385960ee3a81a607e03711304a04b3bc0000091c52002340c22f057600200d01700030711520f1d47db13663f7b20636b83613440833093f204119970351701404008400501501b00604205a14c19a0570185561010385960ee3a81a607e0373bc1130000091c52002340b004a1394a622d15a57300c15c3a82681ab33c06f5891360833091bc19970359619a0570181200dc4c600100710d0c867901104a03900400078651701404008400501501b0060421b05c07050280162982d830a34e5563bc1a65270000091c52001210e50631394a622d15a57300c15c2681ab33c7b258554a0c229402f0fc1364ec0b96b83447130833093f204119970305a14c19a0570185561200dc4c600100710d0c867901104a03900427c0210237ae7ad4043d701070502801661a6580e20bc36151701404008401b0421010385960ee3a81a607e03711333357600200d3075a704b0170000050150060633bc4940000091c52002340b03be5431152861751ec00200d0000ac2323ba49cb623bc2344d40b02362385450c209f2304ce7e74be0d412a7f10002ae2a24ec4a82b011b0382bb12f06e5a70434be0444c00297f102a2d010103802f08404b0630570183bc0fc3a81a60020c200d00e3070000091c52342b11131ec5a73073d976600d00e19e7e70b90bc19d5891752941365a92862e56980001c531404034a2323ba49c03e2342b10b00ab1210380380b7000,
0x12001212ac1c34a74b720238a2723fa34d4da26c26a4de4d44ec4e14d92782772742702ae1017b22ca1872c35a615a22d4a613900c00410140f4275c9115000200590b2a4a720238a34d4d44ec4d927758158759450d0e81fa12f7b230c20a2ff5e21ab26815c000b2a4ec4d92775815940e83820793842051012505fb40f101000200b2a20238a34d4d450d1fa07811501a01137e4683e32c15ca0010070e70ee00440f000200b2a20238a34d4d450d1fa07820410100c0f31070002002022061fa2046950ee01a0111a217c29d18815946f39843e2681ab7b22cc2ad1d013900149b1015a675278c0fd0f32d100c0045e32240ee2e140f0c21f91ad00020026e5901c34a74b720238a2723fa34d4da26c26a4d44e127727427058857d5875945967041137b216e1c010d40c2a90fe0002775875960e269f6af07510100c0041970fd5c91011ad1470c200020026e1c34b720238a2723fa34d26c26a4d44e127727427058859459650c0e269a0ee4260010070ee00c0045fb40f0fc00020026eb2a4b720238a2723fa34d26c26a4e12772742705885945960e21fa1fe07810100c0042504c4000200b2a2021fa1fe0783850fc01a0111a22760c87521c016e2ee17c1e81881597b22cd0f705406000c0045fb40f00020026eb2a4b720238a2723fa26c26a4e12772742705885945960e21fa1fe0780733840ee01a0111a246f39829f2681ab2ee62b17c1e71881597b23521770e80f50010071fc05b1af1ad0001c338a4e12775885945960e21fb0c27b215932435226a0004ee4e15885960e227508476906f08158963f15a1ee5730001212ac2ae27107e0836ad8388115a400026e27226c26a3f306300900800504701404f0131b28e88e76d891491391235c91121e91006b0000092a21c334a26a03d05a3fc71b3db7fa00121c007284526699000121abbb2a69a2af05776623e3290dd19e7e70001210ae2370b02b104a3546198d802f0380000091212ac1c204130f04608501f00000931502f01f8d98df8de1443540380000092011cc1c601575095772f7db0ee63f1bc14725c5d44ec,
0x112a08e19f00300a10d6ba00900804f0131b21448dc8d903276c0388d802f01216f0000092ad0401368e193393193092f92e92c92b00031442c1c334d03d10d00311280a2fb1255287e70b30453548d802f01216f03837858916c0000091210410832633f51f97131872c36242ca10d02d1ff12015b67901112211903b75200400000504701409e0281621b21448df8dc35860233c5928da8d90b01671808d803802f3f21dc07e7033121017db7b581306f08158963f21c1510517570220451360410000091212ac16c01a37e2c10ee18507437d32f3f90010940e000c5fb12811b0832633f51f971310d02d1ff15b60233c5923f21dc07e7033121017db7b581306f08158963f6610076790117850040281621b214411903b0510fc8df8dc00000504701403475702204509e8da8d90b01671808d803802f1221360410000091212ac0781510010fe6242a940c05406000c5fb0fc2d40f72cd08325414600744100020026eb2a4a72022723fa26a0414ef1fa3823f28376af5875945962782701fe26c0e210d0603992681ab08300c35800110d0c853e55338b3f028f1bf16e4841d77b200020026e2022723fa07620626a0414ef1fa3f28376af5945962782701fe26c0e20e81467b211b14a15960540714d00057b58858126d1017b211b14a15a75357342900900804f0131b21448dc8d902f03803200504701410112f7db06f08158963f0410000091212ac0401367b211b2286e65c100057b1c326b12f11502d1ff02816203407415b0931371300a508e19f03c0f905511305d03b2114651257b508171359263f7030c28df8d80001a50b000900804f8dc8d902f03800300a05a06f5890320050470140633f20510131b21440410000091212ac04026c26a1010831013f207e0002001212ac1c34a74b720238a2723fa34d4da26c26a4de4d44ec4e14d92ae2742781151f92630840004ee4d44e158857d59627511311503407426c6984fe05721c000200121abbb2a34d4d42af0c20941381cd7db0c20011af0071fc12f1ad81318530a1133f25737b558960233c3b994059263f713000,
0x10a515100200d42821a4ea00c0041360000051220347570220450150478da8d94e303e01415e4e209e0ab1492e02550000091c30412a475607823521900f0101d94140497570220454c71ae30e4741c62191950000091c304142c11d75626c3843f42341dd60000767901111903b1ac5a31ec7b44bf75200409e02816201503e8120000050470141221e04924311b20750512074c24bc1dd1521371dc3933654906a419910a1fe3121614b902e7bf09f06d7570220454ce04129716616c37a7ef1510000091c304142c11d75626c3843f42343bc2197b239e5192540000414db5820e227520707f2296160003f257a3f45422791fe6933d57b26cd00058e51f0e23fe2771ec08374d84c65969e45228b65669b7b21de0004a127226a11d26c0e22742782761e039e1be6764c24bc0004a126a11d26c2742782760e51de1de1ac09c0e60a9000abb4db26a3f24e711d59726c3f451f51755e0e31dd1d71bf17215b1dd0516166b8000abb4db26a3f24e711d26c3f451f5170e30e84001de0d36ae6af8230003fa3f23f40e84003fe2751721fa3ed51d1727b44bf00027226a4e711d26c51f5170e32782763ff1dd01a0111692830a50950748f48f10010dc00c0347570220450fe62400401504709e02d1ff1b20758120aa2138da8d90b016718003e0141a602f1220000091c304142c2a426c3843f42343bc5161990d33897ce19915b000abb4db26a3f24e711d26c3f40e32784002762743f63fe1d708380d81900027226a26c0e82782762743f71bf0d338a28e32666058f6455861be0834571fa7b44bf0514c24bc7cd15b000abb4db26a3f211d26c3f40e32784002762743fe89f1990831ed0eb3885574bd4571fa3ed7b44bf00027226a11d26c51f0e32782762745173ff17201a01146e3933651410748f48f10010dc3960f400c0048120aa3fb0347570220450150478da8d90b016718003e0141a602f09e1220000091c304142c2a426c3843f42343bc51e16c250812000b2a04138220513634202204507b1253548d802f01216f0381360000092ad1510b70417d00f803c0f90557f1,
0x102204512d0820ae0526a500200d10e0a605c7dc10211a2271ae00e2550000091c304142c11d23423755f2b10f00210230790622f421712d0820ae00200d10e0a610205e0e202e7bf2290c65d806a1521372fd4352441e30c86790117850281621b207511903b05c7dc0526a50687ec02a2671d70490171956f15317fd09f06d4ce7f90d59430650540600016f90074e84c17b90667b230b09a48658a07f14a1614b91510e392800c0041360000051220347570220450150478da8d96f503e0140f092909e2550000091c304111d75726d21902102307906263d08213b0022c817d0f613221911a73d0107aa0004a34b723a3c2b624ef4db4eb2323ba4ec2343bc52752454a55a55255f55d2362290a708700283045800f01061a7aa0004a323ab624db2323ba4ec2343bc54a55d2360b023821900f8d06d64d65b141900023ab6223226d2342784001d700f0106d64d60495b14190e610a09f06d4ce04129737a0650540600016f90074e84c17b90660e31510a94906a47b230b09a48658a53131207f14a1614b90176f100c0041360000051220347570220450150478da8d96f51d703e0141a602f09e1950000091c304142c11d7561dd0d36ae0e66af25482315b1500a92074c24bc1dd49243115213739336566815678502816211903b2c362402d1ff1b20755574bd4906a410a1fe3121614b92210511dc02e7bf09f06d4ce04129737a1c20fd0ee0042500fc01500000504703475702204509e8da8d992d03e0141a602f2297c61510000091c304142c11d75626c1d71d72210e61bf1ac09c1500a91e0051000abb4a14db26a3f24e711d59726c52655e2762782741dd0dc00c0048120000051220340150478da8d90b016718003e0141a602f09e21937a1dd2210517570220451dc0000091c304142c11d75626c3842290835a15a24cc59e5a500027226a26c3f522102102327c0c84041b910a2f20d80c021613a08b7c706a27813125f0bb7ef1c80a22250487e60b72d009f06d4ce04129761713e4f40fc05f62402d1ff0f47850540600010074e66790110281621b207511903b283,
0x109f06d4ce0412971f07c761713e4f40fc05f62402d1ff0f47850540606790110281621b207511903b2830a515100200d42821a4ea0ab1492e025530236a0014e70074e600c0041360000051220347570220450150478da8d94e316c03e0141a602f09e0000091c304142c11d19909f06d1994ce0412971f07c72290c60497570220450170000050470141952301510000091c304142c11d23416c00f0101d94144c700023ab622322342363bd0c639a13d1530e000c1208da8d90b01671801a602f28d00f04953202443061a00200d4580c65d815213707206a7570220452bf2012557aa0687ec02a1dd15675200400000509e0281621b207501504703e01435816c01000e19523002e7bf24205c7dc0000091c304142c11d2342b13bc1990210230b10b44772c70022c817d0f61320003c2b624e33ba3be55255f3bc5260b02390720721330000092400412322342365420790b116c4890ee13612278500402816211903b1da02a0c37c60f002443002d1ff1b207504906a00e0d80c02bf2011952552830a523002e7bf0526a50487e608b0687ec0bb7ef16c1991f07c70fc01500000504703409e8da8d90b016718003e0141a602f2210517570220451dc2191dd0000091c304142c11d2342b13bc07824217d0f667d00257f23300049b4a723a3c2b624d74e32323ba4df23423654255a54e5465525563bc51f5170b00f04772c70f602102313200f28d0f001061a7aa0004a723a3c2b624e32323ba4df23423654e5525563bc51f5170b00ab2331b81311c95fd0a20c50004a72402324df23423654e55651f51723e0ab3c70f002a0f01dd09f06d7570220454ce0412971f07c72291ae0ab1491ba1510000091c304142c11d2342372300fc8da8d90b016718059602f0fd0ee01504703e01403400409e1360591221c27c616c1f07c72210517570220451dc2191dd1667ef0000091c304142c11d2343bc2af2290fc49f22400c0041360000050470141220348df8de8da3c10b01671804ed1a602f09e3371991f07c72210511dc21910a0c50a20ad0487e60210232f415213721706a757,
0x10ad3bc3be23d23028907928d0a721906a0511dc31256a46b15213761a2557aa2300fe62402d1ff2481e82c072402443067f62e2bf20100220200767911903b7520281621b207500d1dd04901000e07b1251950290434be0444c013e3040862441e301a0110748f68f30d47f15cb4e86f716c0b704119906000c0048120000059160347570220450150478da8d90b016718003e0141a602f1fc0000091c304142c3840751ba7b20ff14e55869c2cb2ab1f53125577e50481570ad4c24bb05c10e0a665929006883454522905100700d1dc67901112278500400000504701409e0281621b20758df8de49059112411903b2441e316155d02e30613d0210232791ce29b2180920444c00b704119906a7570220456b79522991733621604f11024053081ba00e91b13e0000091c304142c51751926c3bc3f438650b51b0ad2372300836002626f61ac07f0002720760ae26a8376af59726c23726e27457a0e922908318822c45614255869c1f525a1245577e50484000c516155d02e30613d4c24bb05c4ab3370210233ea2881270434be13200f0107aa00012023a3c2272076b624d34ef4e026a2323ba3f24ec8376af11b2342b10b051751926c3bc3f450b5130ad23c23e2362190833ee55869c54f65e58e61600027226a3f211b51751926c3f450b27054327458657a5820e81f500f5160872df1271930920bd00023a2404e023223455d5515595240ab1dd01a0110862441e33040748f68f35cb4e86f716c00100705406000c1360650fc0348da8d90b01671801a602f15678500400000509e0281621b207501504703e01411903b0612d009f06d7570220454ce2970d47f10b70411991511220000091c304142c2b013e61713e4f40fc05f62402d1ff0f47850540600014e70074e66790110281621b207511903b2830a509f06d22e00d0ab1492e042800c0041360000051220347570220450150478da8d94e303e01415e4e209e1081b94ce0412970d47f11510000091c304111b23516c1fd1f571207a5d90c51c90210232f20d80c021613a08b06a27813125f0bb7ef1c80a22250487e6,
0x134d58026c3f515615642700007634d52538516c0015ca09b3e700007634d5250783851560b794159023f00012034d42d13e09f8435a94ce2972510415a824d1510000091c30410240832542d422c1ee24e65e58e4560434be14255869c29002443006a1dc2553122441e32020076790110101567850281621b207511903b0c604900e13e19516c1530e02451dd2621ba00c0041360000051220340150478da8d90b016718003e0141a602f09e7b95900b70411990517570220450000091c304142c24d08312402e24617709c49059119b11d65e58e14e0ff55869c7b224d53100012049b3c2272b624d34ef26a2323ba3f24ec11b2342b10b026c5263bc50b0ad2360e82903973691180210232791ce29b2180920444c006a6b76c02991734f21023fe10e0a61ae00e13e2552451ba00c0041360000050470141220347570220458df8de3c14ed3621dd09e7b95900b70411990000091c304142c23726261561a7aa6b82211245314f802e24600012049b3c2272b624d34ef26a2323ba3f24ec11b2342b10b026c3bc50b0ad0e80e523624d13202102313d3e83067aa00f01050a25d2a22c400049b3c2b624d32323ba2340b03bc50b0ad2365422462ce1952559362451ba7b959000c1360348da8d90b01671801a602f0920bd0444c02df07b12519300200d0434be04975702204520200767901112201000e16c13e78500400000509e0281621b207501504703e01411903b0b70411990000091c304142c0ac1dd7b20660e37007010001fd59526d1ba0210231180da1172791ce29b2180926b76c029917310224206a2441e31a927401a0748f48f10d42210511dc9390022026790117850281621b207511903b00d1dd04901000e07b12519516c0297f10434be0444c00b704119913e0540600010071ba0fc00c0041360000051220347570220450150478da8d90b016718003e0141a602f09e2550000091c304142c07826c24502102314f3ea28812713200f01061a2307aa00023a3c2b624e02323ba4ec2340b055d5515240ad3bc5182362420792890a728d000b623ba4ec0b055d524,
0x10091c32b016c27a33b8e01b916c86c1990070000582710a102d2611840003141c334d42c03b2a452552726c3f42332510660e31ee00034d59526d24d5480175b540f0000582710a10001c318a31234d03b2a242a26a1fa3f22321ff0070011af1fc0e80f503a0a003f0001c35271fb02d01a01108c03c0f900900804f8dc8d902f03803205500302400a21e0742ef3002042af7ee2732121e61c47e03300710ac0ba7d009f06d0131b21444ce04121f1f07c71510010071fc05b1af00000504701402d0000091c32b011d07a4270fc01503e0342d100000900804f0131b21448dc8d902f0380320240050470142510000091c32b011d1fa02d8e02210511ee5df2f80880023b700d0173b61c61a31c36cf20514800c1b918424d4d92454906a40610e916a05d03b17407108c03c0f905501a01176510c0950ba7d00010fd0ee0070fe5a600415c40f00020201503e07a5d90340741a50b008e19f1c27c61c47e02af7ee1667ef1786a502d1ff0a87e609f06d4ce04121f1f07c715100300a10d2f758a00900804f0131b21448dc8d902f0380320240050470140000091c32b011d1fa3842517b293b42900034d0e226d1ee5480175b56ea21f7fd1ee40f0000582710a10001c318a31234d03b11d1fa26a23224d09c2691dd0001c359726b2457ff0630510131b25b56ea21f54801740f0000582710a10001c318a31234d03b11d1fa23226c26a1ee7b26e65c10001c30e226b1dd0ee0041970fd1ee0aa1991dd16c3030002001c34a74b320238a34d4d44ec50c51451651c51e52252520208609b01a0117650013031f776000478c5fb40f000200b2a4a74b338a4ec51651e5225253841fc1fa0781ee01a01108609b2ef3002042732121e60011fc05b1af0aa56f0001c338a4ec51451c5253841fb1dd09b08608e19f00300a10d13e0411111510010fe5a601503e5fb40f03a72730516c21300900804f0138dc8d902f03803202400504701402d1ff1b21440000091c34345165252743fc1fa23c3c45276ad1a60015c942605406000007634d5251fd1990be27d1bd2217b293d93e000272,
0x12905a925101503e00003452190870202e7bf0c37c605c7dc0687ec1560514874ba26d1dd0630493b25313a25c125500d00e1300a505d03b03c0f900900804f0131b21448dc8d902f03803205500302400a0050470145bd0507d00487e602a6a40b704159149024525416c0000091c31fa2a226c2624013cf6110000ae4de4ee4d954854e55f23d25526285826e2bd2550003141c323a34d42c03b2b138426c71d2323ba2a454254454a55255f3f440155d23423c2907b911f23b4c10290002b10e311d40155c26d4891071e92520dc8e061a1d93a70172910003141c323a34d42c03b38426c2323ba2a454254455f3f423423c23f25517f1cb07906200205e0e210e0a60650f71990070000582710a18e01ae09d2c82550003141c323a34d42c03b43638426c71d2322a454254a5523f423423c55d7558a523e26207906200205e0b917d0f600f01017f1cb0650f71990070000582710a18e00c609d2c80003141c323a34d42c03b43638426c71d2322a45425523f423423c55d7558a523e23625500f8cf8cd4d58cb4d38c900023ab6226b2322784000634c10290620797b906340f1751a50b01481fe1614b915f2a151253a05d03b0700c04906a40e50210231f103c0f905506a33924c5131c57ee2771924491297e00ca1990078e05a91f026d2154432213350ea31d0507d00b70412d002a0880023b700d00e16c3b61b91841ff4d97b007a05100300a05a25101503e00003400900804f0131b21448dc8d902f0380320240050470140000091c31fa2a226c26a2540fc2d1427000200b2a20234d1fa3852511e049243111f5cf6b111185716c08c03c0f90550711740010dc4268e023f66422105115115c08e19f00900804f0131b21448dc8d902f03800300a05a21f0320240050470140aa4a70000091c338226c26a23423c11d2782743bc3c45102a45955243840630637ff00027226c26a3f307a7ff0631ff4d966502d25123f00300a05a06506109f06d4ce0d52d00d47f115122105124549059124d00900804f0131b21448dc8d902f0380320240050470147b95900b704107a000,
0x106a00f01009d0240c904900b3103332522f00ed2b44d047234b4a8000af30ad5430b11448357a030e73b0ab00d2c80000ad0af02417f85815023d1d75314290b10b406126509a3d30880022c617d0101911e508b7c72976f002e7bf05c7dc0687ec25500d1300a50507d00487e60b75907b924d2945a91071dd1971a50b003f25429306a90402a1a649243104905115b00e05d03b0700c003c0f900900804f0131b21448dc8d902f03803205500302400a21e5bc3b03b102d1541260011af0070000050470141fc15601504116c0000091c329a00f50d36d20600023a24023250e23423c6cf17d61a6893e94ab00f0100f617d0a610e00023ab622323ba2343bc54254a55223c0ad2972622210003141c323a27234d42c03b23226a1fc3842a423426c2940210230b127b0b427813125f0bb7ef1c80a22250487e60b722e1081b900200d5cd21a4e90001203c2b6234d4ee2b13ba52655f2352930c61ae30e4741c68e00003141c323a34d42c03b2321fc3842a426c3f42342620b77027f10d400012034d2a52540014270d202d5ca8bd2b14690ec3450001c334d4d61fb2043851dd58f0b769c5581d664966028e38a32608359f0d327f1bf17726a1500a96162211ac09c0001202723fa4ee26a3f252626c4000e359705a32628e38a66058f08359f0d30e627f1bf1ac09c1500a91e053a6685574bd1fe1614b922102e7bf05a10a08b7c74906a40b72d00001204a123a2723fab6234d4ee4d64d92b123226a3f25265167561a60e60a91ee1d792622a09a00023ab6234d23255e54659726d05a0b721f2d00d50001201c32a30150fd1972f139b0c37c65fb40f25100c00403401503e43e1a68573880790620294c179a0006f00ca2e30700c009a1751a50b01481f10ea31d0507d01500d33891fa3257b44bf59d4290e60a94906a402a0881840023b700d00e3b61ff4d97b016c33d03c0f905500300a05a14b14c0be14d4874ba7fd17b0eb1765574bd0b70415907b924d1ee15b92426200900804f0131b21448dc8d902f0380320240050470140000091c31fa2a21560871080024e95cd,
0x10b77c71f07f10d40001202a512003d02102309d02410006a5ba5b95b86e591d6e45bf6e347234b2a100400c08f0123540340131b28df8dc85a8d98d88d28d16e130729a02f6e00644dc1200000090ad54316c3f937d1560012ba00709413800c00403d08f0348df8dc8da8d933434b1b602102310006a00b8fe8fb6fe6fd3c03bf6fb4281a01a105821a16c29e14401235429a8d802f30754809d0240000090ad5432321200b77bf02e7f102928907930529f10809f06d4ce3b52a204133434b1b61cf1e700c00403d02102310006a00b8fe8fb6fe6fd3c03bf6f821a08f1208df8dc8da8d91a01a10584e716c29e14401235429a8d802f30754809d0241510000090ad5432320792ba61a1d93a7000b620b03ba23f29e00f36b0c904900b01235429a8d802f3070b90e22ba0000090ad54323223423e16c3f937d15600129e09200709413800c00403d08f0348df8dc8d936200f01009d0240c904916c8d21a01a10d60d005804605603101803003333402147310006a00b01235429a8d802f3073332f02b447234b0000090ad54323223423e6ca2ba0b77bf02e4c00442181183973cb2ad3b52ff0ac2a20411cf1e700c00408f1208df8dc8d970a00f01029514401703d0c90491983d05148d21a01a10d60d005804605603101803003300b01235429a8d802f3070000090ad5433c750b6e007929e0b77bf02e4be04328814f1272ad3b52ff0ac2a20411cf1e715609413800c00403d08f0345d68da8d98d21a01a10d60d005804605603101803003333402147310006a00b01235429a8d802f3073332f02b44729670000090ad54323285323916c00b06d09f4ce04145d29e15101235416c8d802f0380000092a25102ae2b02ad0b77bf20b4be18a00012050b5182af2a206d09f4ce0d47f10b70417d03d815100b01235416c8d802f0380000092a25102b074129e01a0110b507441d41c9199184db42100100705b00c00408f0348df8dc8da8d98d21a01a10d60d005804605603101803003300b01235429a8d802f0380000092323bab2a0723880781564476670698050ec021473100,
0x12c416c09d02400400c08f0123540340131b28df8dc85a8d98d88d28d16e130729a02f6e00644dc2d70000090ad2cd00c00405909f06d2d44ce24612004115108f0348df8dc8da8d98d21a01a10d60d005804605603101803003300b01235429a8d802f3072cd0000090ad2322d70b77c608a2d00d50001202a324602102310006a8fe8fb5a91200413c03bf47163321a05e2c416c24603d3490aa38063035300400c08f0348df8dc8da8d98d21a01a10d60d005804605603101803003300b01235429a8d802f3072cd6c054800e0000090ad2322b12d42d00d50b70413132d70000090ad2321fb2cd0210231000123548d806a0131b28fe8fb5a91203c03bf78010703f8d142012129a49402f21a05e2c416c09d0242462cd3e33e24cf6c02ad2ff0ac2a20411531381cf1e72d44dd0000090ad2321fb2a22d70c64131ae09d0242d70000090ad2323c650b38642e2342460210231006b72991738da1a01a10588d91022461a406906a00b13f0ec01235429a8d802f30705e2c416c54809d0240000090ad2323c650b38642e2343bc2d72972dd1aa33524a27e0be1bd4874ba7b235d06304909d0245313a23b816c05c7dc0687ec09f06d0131b21214ce1200610e80f52ba6a40b70415914902ca2cc4dd1510c901235429a8d802f4940000090ad2321fb2a20782d42dd1aa27e0be1bd4874ba7b235d06304901703d5313a23b82bb01235429a8d802f4941c61a31911e57dc7ec09f06d0131b21214ce1200610e80f52ba6a40b70415914902ca2cc4dd15313813d30616c1510000090ad2321fb2a23c72cd29704900b54800e05c0680c9000af30ad5422323bc74274a2342b12bb16761f0580123548d802f4945b77b01560510131b229a4201212bb2ba0000092323ba1fb2a207826a2cc7b209c26935d3b80001fb59726b2ca01a0110b50744d85b67b01560510131b20d60d00580123548d802f49429a4201212ba05b03a0a003f0000092323ba1fb2a207838826a2bb07a7fd00027226a3f315641e7b04db4216dd29a42012115600100703a0a003f0000092323ba1fb2a20780722ba,
0x10022c617d0490101911e50c90123548d808b7c70b75914902ca2cc00d2cd8d142029a49402f2ba05b02816254801725209f06d0131b21214ce2461200412a215103a0a003f0000092321fb2ad02102310006a00b01235429a8d84e203827813125f0bb7ef1c80a22250487e60b722e1081b900221a05e2d200d2cd0411b63d0000009b623ba2b13c62351620c60490131b21061ae01703a0a003f2d40000092321fb07923402873d0101831d20281621b25740f53480ec0123541af6c64da10632d11a02a2d010401703a0a003f0434be0444c00b70412db2ad3b52ff0ac2a20000092321fb0792343bc2d400f01029e5480c904900b01235429a8d802f0381271930920bd00200d2cd000009232b622343bc5515590b010400f01001703a0a003f1330c90123541af6c64da10632d1040b90e205e02e7bf2ad3b52ff0ac2a22d40000092321fb0792343bc11d2db0210232521000123541af6c64da32d06a0131b210612d2f52d701703a0a003f28512657043b02e7bf08b7c70487e60687ec0bb7ef0526a52ad3b52ff0ac2a26df0000092321fb0792343bc11d0b02d40b76a44902ca2cc2d00610e80f52ba54801705924616c0410000092321fb2af2a22a21531381cf1e70001201fb2af07916c7c70b704122e1081b908b2162b51a81e513a0020ed2db28512657043b0d757243d07930529f3332d45482b42f013d15313816c00d00e2cd0000092321fb3c72b125200f0100c90493102522d702e7bf08b7c70487e60687ec0bb7ef0526a50b70411f616b06900b2cd3480ec01235429a8d802f038000009232b622b151751f86b86c3bc3be3c023e2342db00f01029e4780c904900b01235429a8d802f03813b0ae08200258083d000009232b6251751f86b3bc23454254654e55255655a0b02d729e133000b623ba0793bc3be23f2d417d0490131b21210100ed1c61a31911e50c901235429a8d802f4942c608b7c700200d2cd0b40b10e80f52ba02a6a40b75914902ca2cc54800e2460410000092321fb3c72b107816c03d02102310006a5ba5b95b86e52460416e45bf6e30ca05e,
0x13455644783f60ec0487e608b7c70680bb7ef0526a500200d00e2bb02e7bf7dc7ec0002323bc2b12340b051751f23a3c2af349b4a786b11d0280b77d00500ea33531d7f102906233b02800205e2d22a151400d0ab1497412cd09f06d0131b204b1044ce24612004103815100000902f01a0110b50742ef3002042af7ee2732121e61c47e03300710ac0ba7d00b70412d00610e80f50010073b305b3b400c00405908f0340131b28df8dc8da8d98d28d10d60d00580123548d859629a02f6dc04b1040000092af03801a0110b50742ef30020433a2732121e62383300710ac0e50ea31d0507d000149b2f139b1480c37c63b305b3b400c00403d02102310006a33924c5131c57ee2771924491297e00b72d002a0881840020ca05e15f00d2cd2a151204100e08f0340131b28df8dc8da8d98d28d10d60d00580123548d803829a02f6dc04b1040000093bc2b10280c60491ae25205e12129101016254809d21409f06d4ce24612004105915103d00400c08f0348df8dc8da8d98d21a01a10d60d005804605603101803003300b01235429a8d802f0382ad02800000923210400f0c90491982d218315f00d2cd12129101016254800e09f06d4ce24612004105915103d00400c08f0348df8dc8da8d98d21a01a10d60d005804605603101803003300b01235429a8d802f0382ad00000923254302816254803d10400e0434be0444c00b702809f06d4ce24612004105900400c08f0348df8dc8da8d98d21a01a10d60d005804605603101803003300b01235429a8d802f0382ad1510000092323bc0b025200f0c904900b0b90e2000af323223e2402346cb12102102310012d2d708b0526a510223321006904906a5643f60ec16203d0487e60687ec0bb7ef3fb2130aa00221402e7bf2cd54800e09f06d4ce04108a7c61f07c705900400c08f0348df8dc8da8d98d21a01a10d60d005804605603101803003300b01235429a8d802f0382ad1510000092323bc11d0b002801a0110b50744683e381818517f8581500e80f523d02a6a429e8f05a94822bd14c14b33b06226d7b235d0635313a23b8,
0x10cb02502602f4906a402a0b40b10e80f50014cf00703d0911b201301200b0002323bc2b11fb2342a42a23823c70ab11d23aaba2a200302236327253300a2fa1b446b7840702b14692962500001517870001fb382af21c24a465e38529a0e60a97b21351161d722a09a000232b6223454623a31555e59726d12d18e11e65e6a10440bd0927b21351161d700e22a21520609a1f65a91202924692b107063601203502749429619718f03e0034ed00a70603f15100b1052402310cb0250261b201378324612d05b0c50a20ad0487e62732122ca4906a402a0b40b10e80f500100703d4a01e62381922de1297e002f0002323bc2b11fb2341200783c70ab11d23a2372520bf22116210703f4940003bc42c1fb2342a426a00318b31534c38426c1f67b20660e313511600031559526d1e709a4500350270bf5a010703f4940003bc42c1fb2342a400318b31534c3842731625378067153ac13600076c0774940120001fb382824af21c24a41c615103c0f90551a634306915b00e00900804f8dc8d904c04d03205d03b0700c01560510e80f500309e00a21e0774940120382460db6c60460560310180300330002322b11fb12038223a51607338675626aabb12d01a01103a0a003f0b50745b75b67b015605154800e0d60d00580b82d90050460560310180300330002322b11fb2a238207338626aabbaf303802113200f01029e7aa0f06c00f36c68593e33e24cf04b0c90434be0444c00b702804102300e10003857243d28512657043b30529f1cf1e73973cb8211e604906a72a03a0a003f1531381a81e56845e98d101f4da1af1a421016b0690131b21066df0002323bc2b11fb2340b01200791040210236b72991731020003bcb6242e3ba1fe0b01c634e3863c23c43c60ad2370f00920bd00200d2ce5480002323bcb622340b023a23c5515590ac04b02112d2f50003bc3c83ba3c23c43c686a04100f0100c912728814f0434be0922181180444c01f63480ec07929500e2773850b70280d70002323bc2b12340b012052351751f52451852051423a3c2af349b4a74b73c70380820ae0f0,
0x12ba2bb02e7bf7dc7ec0002323bc2b12340adaf311d2ad2974dd02e7bf05c7dc0687ec0b75907b924d2945a91071dd1971a50b003f1202085830b102a1a600e05d03b0700c003c0f90090088de8d903205500309e00a21e3b03b102d1541260010070001fc07756b0120002323bc2b11fb2341200783c70ad1ca35223a2723fa4a13141c6af20721aa1ea0720507d06c50e371701d01c01902c02b1f65a912015129a05b10403d1052402310cb02502663601200b0350277832460901b201302f49400200d00e2520002323bc2b11fb2340b01203c7aba2a20770123a32920001c4af21c234d15109b08629619750b4a90c37c603f23008e0fa02c02b0090084664981e23d11d30526a517e1db0030d831c2c500a2fa1b431e10e26d7b21351161d722a08b7c709a1f65a91202921512121e62388311297e029a05b1052402310cb02502663601200b03502778324609002f49421b29754802e7bf05c7dc0687ec00200d00e25200110400703d0911b20130002323bc2b11fb2340b01203c7aba23a11d0720b501a01107441e41d41c8552464db2ca49059154800e6dd91505b01207749402d0db0131b209100110400703d0e80f58d86ff0b10b402a2d00b70720002323bc2b11fb2340b01203c70ab25276c6f42921f65a912029a05b10403d1052402316360350274941e77b94c102958c00d00e01d01c01902c02b0cb0250267832460901b201302f0507d001200b0492ba0002323bc2b11fb2340b01203c70ab11d0724d89201560d60d00580b82d90050382ca4906a402a07206a5640ec5487aa0687ec0e80f50010074a320433a24c5f400f01029500e0c92ad0db04f05115b3430696c60460560180300338d98dc04c04d0312a212024605b03d4942521041c57ee0002323bc2b11fb2340b01203c70ab11d23a2ba03c0f90551a600e00900803205d03b0700c03b03b11541260010070001fc02a0b40b102d00309e00a21e0776260120002322b11fb1200783c70ab23a1ca3522723fa4a11c634e350af22ad76c6f42921f65a929a10524023163603502778309049412d00e08b7c7,
0x100e75600700000b05e02e7bf0b75907b91e70cb02502602f1b20131045a92461202942520002323bc2b11fb234aba2620381af12f47912d0db04f04905104c04d6c60460560310180300331045a91011453297b581325608158963f2538581e41070f303f3f23578570002323bc2b11fb2341212521971a50b01dd0700c02620090088de8d903200309e00a21e10703f2213b007756b01200023242c1fb2342a426c1ca35223a2723141c6af212d29a05b1060002402316360120350271f67830900cb02502602f15149400b1051b20130003bc42c1fb2342a22a426caba10400f0100c913b0ae08204102306a1000526a500200d2ad0b75914902ca03824625229e54800e1042bb0db04f04905115b34306904c04d6c604605603101803003312d0002323bc2b11fb2340b012029423d02a15017f8580611a605d03b03c0f905502d1541262651911e50010070001fc09a1d700e5313b14292945a93b01071dd0700c01971a50b00090088de8d903200309e00a21e07756b01203f1200002322b11fb23423e1200783c61ca35223a2723fa4a13141c6af225215023d02a1d75310cc11617f8582bb0616ff07258c00d0507d00294c16c50e371701d01c01902c02b7b91e72651911e500100709109a1f65a912015129a05b1040001052402310cb02502663601200b0350277832460901b201302f49429e54800e0002323bc2b11fb2340b0120aba12d12d00e08b7c710a4906a40002322b123431526d11d23a7560724902ca0382465910b72ad07210400200d00e2520db04f04905115b34306904c04d6c60460560310180300332a20002323bc2b11fb2340b01203c72bb01a0110b507441e41d41c7b015605154800e0d60d00580b82d90050460560310180300330010072bb05b03a0a003f0002322b11fb2a2078abbaf326a0384d87b015605154800e0d60d00580b82d90050460560310180300330380002322b11fb2a2382abbaf326a0732bb13b1d34814b752b60d4585480a610e5617b20667b959014260555869c1d700e3280297f10e30002323bc2b12340ad23a4a34db11b26d,
0x11b310b2351f110c2360f303f00900812d0da11716d27934731900300a1a72da20e17e0d801b2f221613a1045a93135ce08b7c702102300e1440ac0900cc1541260011060d26ff09101f8d82961c71c82926a700b0003bc2b13ba1fb236aba26c3f44a64b64a14b40ab20423a2022aa55c11d27885885e3c01c71386b0103138000432aba26a26c4a14b423a2022aa11d5952783c21ca38a35227215f17282c2670c13ef4b62ac1de7b27301ed6041614b966058f34731959865969e65e6a104408e0fa7b94c10294de0487e66684906a402a0b462d02300e14013c4874ba5574bd0003bc2b13ba26a3f252626c3f44a64b65164a14b40ab55c11d2783be3c01c73c64de03b52055835312d7b206619c10f1654874ba07f32245b08a7c602f1388567b94c10291c725b1b310b12d00a0b508c0710e56685574bd4906a402a0b40b11614b90002b1699aba26a3f207352626c3f44a64b65164a14b40ab23a2022aa55c11d2788581c738d3c71441e011f34082c103000432aba26a26c4a14b423a2022aa11d5952783c21ca38a27635227213817282c2670c13ef4b62ac1de7b27301ed6041614b966058f14013c59865969e65e6a104408e0fa4906a402a0b40b17b94c102916d1180da1173473194de34637b00366e1b33900530487e64874ba5574bd0002b103e26a3f207352626c3f44a64b64a14b40ab55c11d2781c738d3c74d827635312d02e05e2a309413800100703a0a003f4217bf0b75914902ca03824613312d2a22942520db04f04905115b34306904c04d6c60460560310180300332620002323bc2b11fb23412100f0c91982d218315f00d14405e12101000e0002322b12341200b123aaf323e12d17d0101911e525500d1300a50507d00487e602a1a600e05d03b0700c003c0f905500300a21e3b03b102d1541260011af0070001fc2c608b7c70b75907b924d0090088de8d903209e07756b01212d5a91200002322b11fb2341200b11ca35223a2723fa4a13141c6af22a281071a76c1053211f80294c10031da00a07063601203502778349425e2c608b7c781545b090010,
0x12724dd2760e80e22071bf82300026c26a2782722760e83f71a60838238428198646c054f65e6a104416d1181d01394c24bc2326c136d20601a01116a20d0e978c00c0045fb40f2a00e803803c0538df8de12c2340002b11fa6cf120b2a1fc26c3f43840ab4b64a14b155c11d3be3c026a6613f21c603b2784ee4d60782723c751607335312105a23c0a926d1e053a6685574bd4906a402a0b40b10002b112026c3f40ab4b64a155c11d26a3f22784ee4d62723c75164d95260380020ed00d00e28744a19e7e70bc1b612123e3290dd0380002323bc2b11fb1380020ed00d2c513a08b7c708710826d7b235d0b75914902ca06304925254812100e5313a23b82070002323bc2b11fb12003802102307930529f2890297f18fe8fb5a91203c03bf6f810703f8d11af22e00d1081b90b71a61001a81e50382461380db04f04906a05115b3430696c60460560180300338d98dc04c04d03125212149454800e0002323bc2b11fb12026a2070210232b521627813125f0bb7ef1c80a22250487e60020ed00d00e2c513a08b7c70003bc2b13ba2353c23c450f11d1a61a60700c003c0f90551561541260011af0070001fc02a29300900803205d03b00309e00a21e54800e02d0776260120002322b11fb2351201ca35223a3c22723fa4a11c634e35026aaf21387b21de2074c24bc07f32245b12d1525db1f40786681541265574bd4906a402a0b40b16ff20e7b94c102955869d04324b14f1a927407b6270b20af03765e6a104416d1180da1171ce5de12e12b06e3ac0770010070910210232f20d863603502776c49410513820635e08d01e5fb05b00010642326004e0165e70c708520471702c02b0871fe0cc35f6bb01200b21613a08b7c71c701d01c0197832460900ea2dd0507d027813125f0bb7ef1c80a22250487e60020ed1614b90b722e00d00e2590cb02502602f1b20131081b90003bc2b13ba1fb235120aba25273019b11d14e0ff00026a26c4b45952784e85205895910e320e2074c24bc1e000026a26c4a111d2780414db2762720e212d85e70e81b2a816515f8567b94c102925b,
0x104605603101803003315605100023242a1fa2352a2abb26ab2a51651eaf20391fd5603f42830a50fc67901103916b11903b30236a0014e700c0348da61e1671803fb0fe5a600485c8de03e01401f0754e315e1361222100690001fa235abbb2a51651e1c304125226d7b21b019606326004e0162e228636c14b25213a42235e35f4234df6bb63601200b0350270670736f21710ea2dd0507d00a22250487e613125f0bb7ef0b722e1b912113829e5480871080020ed00d00e2590cb02502602f1b20130002323bc2b1235120aba29429408d01e04e01601d01c01912e12b06e02c02b4440550b803e0140f20c70850f10321fe1811614b91300a505d03b29300403d03502707000307500a00b06b6b60cb02502602f1b20132460002322b11fa6cf120aba1fc26c3f438434c5420030ab55c11d65e85885e8663c726a2526d300000b2520001fa23523eaba3c61211211a82b521608b7c72624874ba5574bd7b94c10290002b11fa6cf120aba1fc26c3f438434c0ab4a64b64a14b14b455c11d23a85885e86626a6616653f21c61ca34a03b2784de4ee4d66963c729400c3c72231b50ce0001fa2061fc49e4d66972937b206619c10f1651d54550004a64a14b458058659527326242200c0048c55b06d000000b0cb02502602f1b20130001fa23523eaba2043c625200c0045fb40f2032470e53ca3961c93670fe00100703d2521c71c82780c50002b11fa6cf120aba1fc26c3f438434c0ab4a64b64a14b14b455c11d23a85885e86626a6616653f21c61ca34a03b2784de4ee4d60782723c712115f8562a00e87177b94c102920d0e923219018c00900800b8de12103d0002b11fa6cf120aba1fc26c3f438434c0ab4a64b64a14b14b455c11d23a3c23be3c026a6616653f21c61ca34a03b2784de4ee4d60782723c751607325205a34002c02b0cb0250261b201378324606916b02f11f7b94c102926d2074de57c2b66684874ba5574bd4906a402a0b40b10002b112026c3f40ab4a64b64a155c11d26a3f22784de4ee2723c75164dd5262324b44541e065669b7b200026c4a111d26a278,
0x10010dc0072580bf5a915e0390cb02502602f1b20131f340f13803d0002323bc2b12a4aba26a0031c466167534a2aa1c61ca03b4de4ee4d634c0ab26c11d27823e3c76e423a2528bc3dd0a100302204513f75706b0cb02502602f1b2013000aba1c349e1ca34d2162215a000026a26c3f515e41000000b15e0001faaba3851f38632ab6094a15024cd1e01a105406053a4906a402a08820841501a01116a20d0e90385897bf04e01618179308a7c685554803c05300900800b10c0950e10010dc21325840f03d6c10bf5a922126208d01e01d01c01902c02b4874ba5574bd7b94c102908715e1388df8de2ec56632100f01000e1640390cb02502602f1b20132260002323bc2b12a4aba26a0031c466167534a1c603b4ee4d60ab3c711d23e34c26c5166e427823a1b10f70667b94c10290834d71f300e26d0002322b123426a11d26c23623855c27227823a23d2745240e31a11ec7b44bf1e000026a4a111d26c27227827451f3fe0e21a09340fc4c52d100000b0cb02502602f1b20130001faaba20038515e0020ed00d00e28744a19e7e70bc1b623e3290dd1a00002323bc2b123503926d7b234e1df69707f2281614b90630492e228636c14b0390b722e1b90871080020ed00d15e5a902354800e1381202940002323bc2b12351201a010002103d06a8fe8fb3c03bf1b12590001225cd4286fb0003bc42c3c83ba1fa2352a4abb0ad15e03200900804f76c13640f01208f00c00403485c8dc8da8d96c60460563bc01803003304c04d0310001faabb34c1fc384b2a12200900804f92200c0046d30348df8dc8d904c04d6d029e0000320d80c02f22160773bc01210002102312285513824606a27813125f0bb7ef1c80a22250487e60020ed00d2c513a08b7c754800e0db6c60460560310180300332940002323bc2b123512026a11d03900c00408f0348df77a85a2ec6c68d21a01a10d60d00583bc0b82d900503903d0c51c904c04d04605603101803003300023242a1fa2352a2abb26a85e8663c712200300a6d854801740f1ff00900804f8dc8d904c04d0322520773bc0120db6c6,
0x110f4874ba7b21e000918c19020700035426a4a166166534a03b35034c26c11d2782722760e80e22262676b81d51875574bd0f70002b13f23f452411d55c51627716408326a09c0f706641a35a26d29412e12b06e0b84906a402a08826063b0c501a01123610b5382c222604e0160e10f40ce05f5fb05406038556c4ff7aa1640711740e50ea1ea0507d00010dc0072580bf5a90391f340f03d2521200551e303271703e0141300a505d03b07063601253b00307500a00b06b2160350270f20c70850f129540300e1fe1816b61381614b915e02e7bf26208d01e01d01c01902c02b0cb0250261b201378324602f4874ba5574bd7b94c10290870002323bc2b1120aba26a0ab26c11d3c76e42707b24b445465669b07f1eb66b2701b18573c705f4462f92ea22f19018c0090081a095a8de7e01614b90002b1af226a4a14b166166534a1c603b4ee4d634c26c1fd07311d2783be2722366d159738c3c43870e22946b11111e0000434af226a4a126c20411d27827238c3c40e223c2ac2741b18628421be22b2842241e053a03c05312c23400042e26a4a14b16611c603b4ee4d626c1fd07311d2783be2722365973870e23531a01a014120c01a10b7c32386470a927f11185733816a0e92321300a522f19018c0b87e01a16c000900805303c0558de03e0144461b101103d05d03b0700c01fe1614b922102e7bf06207910c0951ea4906a402a0882600002b1120af238238426a1c34a64b64a13f234a03b34c0ab26c69f6a71fe20407352411d3c785c3be27223623b8205162265180931371be5b482300042e1c303b1fe3be23638634f2751a10830f70667b94c102941a35a26d1a153a14120c01a08c10b00e0002b138e38238426a4a14ee4d626c6a707352411d27855c27223b8205975163864d91b11d51875574bd5a31e01a000026a4a126c11d27827251627451f0e21a18626c08421be22b2842241e01a126202c02b4874ba5574bd7b94c102908705406053a03c05301d01c01900900800b8de4906a402a0882082ec56632100f0102267aa00e16401a01123653908d01e5382c21b1,
0x10f706611f0002b1120b2a38238426a4a14b43f24ee26c6996a707352411d23e3c62720e338659517211c2a91725574bd7b228a18503800800b0487e61fe1614b922102e7bf1df6970002b1aba38238426a4a64a14b46616653f234a2aa1ca03b3504de34c0ab26c69969f6a720207350c52411d0b02720e218703c05315f85658c00d00e0507d028f2bd6b83280f71ca0621645a208c01a0111ad10b0712e410f4874ba7b220c1411ec7b44bf5a31d51875574bd10c0950002b1aba38238426a4a14b46613f22aa1ca03b0ab26c69969f6a720207352411d0b02720e22775161724de4874ba5574bd22600035426a4a64a166166534a03b3504de34c26c11d54e2782720e22760380842113e00b20af03712517200817c2ee1e81a06c012e12b06e3e93362842240ad0a20487e601a0115381b18571e023663b0a708e0fa0f803c05315f85610922305f7171fe1614b902e7bf7990c55392c20380b81810328de03e0141300a505d03b0706360125fb40f27026208d01e01d01c01902c02b4874ba5574bd7b94c10290620790540600010dc00703d2580bf5a912015e0391f32160350270f20c70850f153b05500307500a00b06b6b67831380cb02502602f1b20132467d00002323bc2b1120aba26a0ab26c11d3c72075cf0c106611f7b9000af22048dd38c3c44ec23c2ac0e31e02264de60b4874ba5574bd00035426a4a64a166166534a03b3504de34c26c11d54e2782725175195890e217215f85610922303502705f0bf5a91205422b61087172b727c20d0e923219018c0091e004e01617234026d1cb11f22600800b07f5ea3451fe02e7bf07316415e1800772002d91b31614b926208d01e01d01c01902c02b0cb0250261b201378324602f4874ba5574bd7b94c10290620790002b1120aba38238426a6616653f234a1ca03b3504de4ee4d634c0ab26c20407352411d3c76e55160385cf16a0e90f87d00a727b27c0381fe1614b948202e7bf03c0534c102908e0fa0002b1120af226a4b64a14b46613f203b4ee4d60ab26c20407311d3c755c2726e55168a52743531e005303c209,
0x129758c00d0507d026d18740f08d01e0550b871701d01c01902c02b1300a51740e10f422305f0e71070540606b807a07f1281614b905c7dc28d54817220760f01000e0940e045b2be20102e7bf0687ec8de03e0140321be22b2842240010dc0070002580bf5a91202210391f32160350270f20c70850f153b10200307500a00b06b6b67831380cb02502602f1b20132461297e00002323bc2b1120aba26a0ab26c11d2721ad0532ea8626c01a607f5ea0731ed0eb3885574bd0920bd0446a165e11e3ef0da3311ad85671722305f58c00d0507d01ca02c02b0620294c17b911f1cb05406003800808d01e01d01c0190550b80328de03e0141300a50481fe07a1614b917f8582070a809510c0e17e629e54862825217260f01000e0940e00010dc0070002580bf5a91202210391f32160350270f20c70850f153b45b2be20100307500a00b06b6b67831380cb02502602f1b201324602e7bf0687ec0002323bc2b1120aba26a0ab26c11d2722761027aa102000232b622340b03bf1723381922de1297e00210238686c14524546291b55517cc4a15021a16c00ce2325fb2bc1cb19018c0fb12c2352f92ea0091ad85671722305f17f8580650fa08e1a00526a51ca06229758c00d0507d00294c17b917240f02c02b05d03b1740f405406046a03800808d01e01d01c0190550b80328de03e0141300a50487e61fe07a1614b905c7dc28d20760f0100940e00010dc0070002580bf5a91202210391f32160350270f20c70850f153b45b2be20102e7bf0687ec00307500a00b06b6b67831380cb02502602f1b201324654800e0002323bc2b1120aba26a0ab26c11d2723862763be25252f2de19233812929e54800e16d27911185722f7e00002322b1234af226a0ab26c20411d2780b02720e327623c3fc4dd4e838c27423217a7bd2fe10310b000432aba4a12aa1ca20207327223a3c23ff3528201ad37103913202108204163e54800e2390002323bc2b11200ab55a0b03c68dc23a86d3c23be0ac4ec1a06a406149005a3400e916a01a01110b0710ba7d020c1411667ef23b26e06517f8581cb,
0x135034c26c69907311b3c723e0ad23a0e223c27227838d2742761f86601d80521d313b4604c87e74be0444c02a865e58e08325a00f01000e1f82fc2344872cf05024a0e507108c03c0530002322b123426a4a14b166167103b26c69907311b3c723e0ad23a0e223c27227838d2742763532323513760836601d80521d30ae7b24621730444c065e58e0002b126a4b126c11b0ad0e22722782742764e95802371f800905303c3cd18c19073357b1297e02971ea1aa0507d054803905c7dc00260f01002e7bf0687ec00d00e0002323bc2b135449a4a166166534a03b3504e234c0aa50a11d18765e11e18e6a104404b1f81ed7b21351d75317fd11629754800e02e7bf05c7dc0687ec20805d03b00307500a00b06b6b613808802a07203910902c02b7832460870294c10b75907b91e70cb02502602f1b20131870002323bc2b1120aba26a0ab2075581d62b969d0430002b111d0e34015501ed0ae0820d71f75055b414725c8df70f0015ac03e01400042e0761c303b0ab26e55a3f63be0723863883c72011ad6ab000111000434af23842742ac3fc3c423c38c10200c0040000b55e54372852d338210216a0001faaba4a64b64da4de4ee1fc07252751620038d1a000c0045fb40f0aa4712a06823670fe0012130001faaba4b61fc07252751620083607810220805d03b00307500a00b06b6b61380cb02502600f01029e1d254800e26004e0161b201378324602f08802a2d01271930434be0920bd0444c00b71020390002323bc2b1120aba26a0ab26c1870ae0820411ca06227b0526a500f0105160540600010dc0070002580bf5a912015e1f32160350270f20c70850f153b28d10913262d02354805d03b00307500a00b06b6b613817200e1f80870294c17b926208d01e02c02b5574bd2070b402a6a449009c1ef04e0167b210f16501d01c0cb0250260191b20137834874ba07f32245b24602f1ad1614b90390002323bc2b1120aba26a0ab26c11d1021923381118576b13812b322f19018c3275fb2de5b46c08420ce62810b1038566b00090080fa08e1a00526a57b90660f71ca062,
0x127222b40e3286160003f23f455d5952791f80093e03de21112532414255869c13b07a22160e56543526a1f80550b88de03e01480c36518b05d03b2d022b0082771092890790297f100313f06b1b201303202204575700b0002322b1234aba38238426a1c34b64a14a94b14b42aa1ca34c26c6996a16a76a91fe20407351252411b3c785c23e0ad0e223c2723862781d30fa08e0c130d1cb7b95906a303d8562b727c20d0e91503a04905910d36ae22c1092890790297f17b26af82382c0002322b1234aba3823844b64b43f22aa1ca03b3f407352411b3c723e0ad0e223c27238c27571a71e0e813b13b1d34814b752b00f0105940a610e5610002322b123411b23e0ad23a23c71a0e540122c10f2e407110b4872cf05024a1f103c05300900818c1903387b214218817c46c01a01103d20c1411c97a41028576b11be55869c0002322b1234af238238426a4a14a966166534a03b3504e634c26c6996a16a720407311b2ac3c785c23e0ad23a0e223c27238627838c2741f808322c14255869c2664c87e74be0444c065e58e1f80002322b123426a26c11b23e0ad23a0e223c2722782742761be6601d80521d30ae35137608317300f01000e1be7b20002322b123426a26c11b23e0ad23a0e223c2722782742760e81f86601d80521d313b46065e58e08325a0002b126a26c11b0ad2722782742760e82391be1601a16c00091be1f805529b8de03e0142520002322b123435426a1c34a14b134a03b34c26c6996a91fe07351211b3c73be23e0ad23a0e223c27238627838d22b2cf05024a0e507108c48710f20903c0537b224e51e2fc23465e58e0002b14a14b166167103b69907311b3c70ad0e238d2753531be5b46c084216000923205529b8de03e0141be22b0002b13541c34a14b134a03b34c6996a91fe07351211b3c73be0ad0e238638d2772524872cf05024a0e510f2e407108c03c0537b224e22d3013e62fc23465e58e0002b14a14b166167103b6996a907311b3c70ad0e238d2773532327b231722208325a00f01000e1600092320002322b123435426a4a14b166167134a03b,
0x13be0ad3c623b1ac3ef0da3311a16c01604b62ac0fb12c0090fa08e0c130d1cb3df49765e58e7b21423241be1f80297b959055869c17f8580657f11d34a70112210002322b1234354b2a38238426a1c34b14b43f234a03b34c4e126c6a16a96af1fe07352252411b0e223e3be0ad3c623c27223a19b01a1a217c18814255869c78f30122d24e65e58e2763826001ac49059119b5200002322b123407638e3823844b13f24e13f46a16a96af07352211b0e223e0ad23c23a2771d322c7b26b80002322b12343f23f411b0e223e0ad23c23a27771a0e819b19b3850002323bc2b1aba26a1c34a64b24b64a14a94b14b42aa1ca34c0aa26c69969f6a16a76a91fe20220407351251452411b0b03c711d0093e03de0003544a934a35034c7f007a5b46c081b2272a816510385617a11d82e2f32fe62901a01116a3310da11821831f0fb12c0444c04462f92ea0090088de03e01403200b3a620d0e90b158320802a2d00fa08e23007a03940f03d1f343b61a63a27713b05d03b55869c65e58e4905911f818115e7b95901092890790297f100200d00e00302204513f75706b1b20130002323bc2b1aba26a1c34a64b24b64a14a94b14b42aa1ca34c0aa26c69969f6a16a76a91fe20220407351252411b3c785c0b019b0a63ce0931375b46c07bb4d71f200e0002b11c303b1fe2783be23d34f38654889111d08326a0f706619b11d14e0ff1ef09c00026a4b64ee26c5245895915955972780e313b65481a05d03b00302204513f75706b1b201315e22c1092890790297f17554905916ac1cb30d19c7b95907b214260755869c81b22b0002322b1234aba38238426a1c34b24b64a14a94b14b42aa1ca34c26c69969f6a16a76a91fe20407351252411b3c785c23e0ad23c0e207a13b17909313718d60e56543526a05d03b1d53741300a500302204513f75706b1b20131be10928907960b17c2ee55869c5577e50484000c509510c1d31f807a2210297f17b95900002322b1234aba38238426a1c34b64a14a94b14b42aa1ca34c26c69969f6a16a76a91fe20407351252411b3c785c23e0ad23c0e2,
0x16101b201300e2e20c37c614b0390002323bc2b12a4aba26b11d0ab19b0bf1510003bc42c2342a4af218b3153841c226c0033f41fc1c41872580010dc1f303f10700700000b0cb02502602f1b2013000aba0721fd07c00306c00a00b07c3d902f000aba03a1c511d00c00422040f0e916343834a1391d00600540001fab2a3844b44ef52552751952107307d65e11e18e6a10440002b10e311d4015580722b149d0011330071912930040003bd17d2c608b7c71028571f32e307063601203502753b09a18b27f05d03b23d02a0721d75317fd1164cb00f01000e5080b90e203950975705e07d02c02b18700845b01d01c0190550b80328de03e0142be20100307500a00b06b6b67831382465c420702e7bf0507d005c7dc0687ec0294c10b75907b91e70cb02502602f1b201311d0002323bc2b1120aba26a13b28d17213d30629758c54800e0390022c80002323bc2b14a14b40aa50b54254854a55255d0b007d01a0111a246c2760c826111a02a2d000f44c44b2ee17c2ed01000e21107a12518319834c0444c01d20434be19b08d01e80007d04e0160b20af03712e12b06e71702c02b1740e11e80f43691e90ce22305f5fb28422456c4ff30236a0540600b718700845b01d01c0190550b80328de03e0142be20100307500a06b2070940e00010dc0072580bf5a912015e0392160350270f20c70850f16b653b0cb0250261b201378324602f1f340f13800000b0002323bc2b1120aba26a26c11d1d540f0aa4a71f30f521107a00803200b8de03e01412513b55869c65e58e4905911f818115e0297f17b959029e1ac05d03b00302204513f75706b1b201302a2d000200d28d54817200e03911d0002323bc2b1aba26a1c34a64b24b64a14a94b14b42aa1ca34c0aa26c69969f6a16a76a96af1fe20220407351251452252411b0b019b30d1cb17f8580657f11d34a701115e19c7b95907b224e3d619b65e58e0002322b1234354b2a38238426a1c34b14b43f234a03b34c4e126c6a16a96af1fe07352252411b0e223e3be0ad3c623a23c1d562d0234c95832600003bcb623ba4b64ee55f,
0x15a98565480391f313819441f14c14b60a0c708551c71701d01c01902e7bf08b7c70507d00487e648234002c02b0cb02502606702f0733112bd19b26d7b21b04d55313a219600e2081d31200b75914906101b201313b0002323bc2b1120aba07d07d58c02c02b0e524a28d21b17406022303502705f25b1b376c01207c1870200c901d01c0193cd1aa2a51575770d10cf0cb02502602f1b201331c2c525d2c40024ae0003bcb6242c4323ba2342a4aba3841c234a26c0032722aa54254654854e3f43fa0aa03b23d55d0b01680fa08e23005421b1033a610b0710003bcb624323baaba4a14b42722aa3fa03b23d55d0b00ad23a5106996ac2021ca07307d00900805303c0978de01b006168720036000af234a4a103b4d84de0401c502000c4390b20af03743c57173e34c07229d24844d1d21ed7b21b00635313a219600100707c1d500407d2052490c37c65fb3ae00000b13300f0105081cc0200b90e205e03900200d00e1ac01d01c0cb02502601906702f07331102e7bf0507d005c7dc0687ec19b1200b75914906101b201313b1f31380002323bc2b1120aba23c20800c4fa0941e40f31070e70001fa20649a50b50d2040731d52971ea1aa00e63724a0390002323bc2b14a154254854a55223c0ad1ac2fb6270b20af03744c1d21ed4d52e20c37c60031da00200d00e1ac0120d10cf08b7c707d1cc02001d01c01902e7bf0507d005c7dc0687ec0940e007c1875a90390cb0250261f313819414c06702f0733111b201327d0be1bd4874ba7b234e14b1df69707f2281614b911d19b00a00b0002323bc2b12a4aba26b11d03a1d31b42fa31e10e00376c57731c2c525d2c400003e1cc1c249c54254654a03a1c423d0ad1ac1ea1aa29754803900205e81501000e2c80002323bc2b149a4a154254854a5520aa50a23c07d0d90800a708711d1875a919414c27d0be1bd4874ba07c07d00000b1f313802c02b0cb02502620807906226d0b10b414f24b11816d28d17200f01029e11a5481271931ed0920bd0727b234e1df69707f2281614b906326004e01606702f07331108802a6a4490,
0x104605604c04d03116800429100f01000e0490b90e205e02e7bf0f60390418555a913824607d0002323bc2b112026a23c11d0ae6950121a40693bc2920582710a11ff01803003304605603119b15605100023242a42c1fa2a2abb26a34d0410410232f42170a60820ae00f1d306a1721cc01029e49f2246805020010070280e10f40d80c02bf2011521372830a503200900800504701404f8dc8d93bc10d2461a406901803003304605604c04d0311681380041671ac0526a500200d29704907d54800e03902e7bf05c7dc0687ec0002323bc2b112026a23c11d0b034c0f64772c70f60210231320003bcb623ba3c25520b03be0ab4e33c62391d300f0f62c75450a621733700023224023423a23c54a55223e0ab51351b3c71cc0410232f42170a605c7dc0c50a20ad0820ae23321006904906a54800e0390487e60687ec0bb7ef3960fe0526a50002323bc2b1abb11d0b00ab69f6a74d74e34db4df07502804102354800e10003d0280392133fb0aa04906a0001a42100690002323bc2b1abb11d0b0b2b1670622392441e35c81761bb14a26b0220455fb4bd26d7b27007011d722a08b7c709a1805a912007440f0fc1b503a0340ce05f1530940e01670e10f40d80c02bf2013933651521372830a503200900800504701404f8dc8d93bc10d2461a406901803003304605604c04d03116813813b00200d29704907d54800e03902e7bf05c7dc0687ec0002323bc2b112026a23c11d0b034c0731ac01a01103a13b8f48f115e0003bc42c2342a438a3141c426a34c0733821fd38438c26c1800410232f42170a605c7dc0c50a20ad0820ae23321006904906a54800e0390487e60687ec0bb7ef14146e0951690526a50002323bc2b1abb11d0b00ab07369f6a74d74e34e74db4df38d16705861f1676b58d24a20002a249b18a31231426a34c1fd1c210d0031801670b000a0582710a110d8d104c04d04605603101803003300042cabb03a34d19b00c2500344102d112203a0001faabb2061fc34c1685758295ec0aa00400007320713b3630b36db01200b0d10cf50905e1752490c37c6168,
0x10b70ae1240390418555a913824607d0002323bc2b112026a23c0a60321ce29b2792180920210230a601029e1cf1e839736906a6b76c029917342d6c617254800900800504701404f8dc8d93bc10d1a406901803003304605604c04d0311680040f670a19310e04b00e0390490434be0444c00b70ae0418555a913824607d0002323bc2b112026a23c0b012403207b1253ea02102314f1cf1e819328812706a13200f01029e7aa00900800504701404f8dc10d1a40691680040f68da8d96c60460563bc01803003304c04d0312ce54800e0390434be0b70ae0490418555a913824607d0002323bc2b112026a23c0b023610e00f12728814f09221811800023224023423a23c55155923e0ad5185203c70a60ff14e1f54c24bb05c10e0a61be1f80297f13ee22900d49059112455869c16155d02e30613d0210232791ce29b2180926b76c02991731725577e50481570ad21906a07b1251560512441e367916b11903b1e90fe0e12481e82c072402204556a46b15213703200900800504701404f10d1a406901a0110748f68f31205cb1ba7b95901680040fc8df8dc03440f0010070f68da8d90418555a91382466c60460563bc01803003304c04d0310f029e54804b00e03904907d0434be0444c00b70ae0002323bc2b112026a23c0b007819300f1271930920bd00023224023423a23c55155923e0ab1670210231180da1172791ce29b2180920444c06b76c02991736c624204906a2441e30297f10434be0540601a927407b12503200900800504701404f8dc8d910d1a406904605601a0110748f48f11202210511ba7b95903bc01803003304c04d0310fc1b50340ce05f1530940e01680418555a924607d40f13803a13b17203954800e0002323bc2b112026a11b0b00ad0730f000f0102910c90491320210231720f06c054800e1b45dc0052ec0d005838063035306a10000003d0390002323bc2b1abb1fe0b00adb2b0f63f537e2c11072052490c37c601a01107437d32f3f90010070940e02a30fc8df0348da6c613340f03200900800504701404f8dc8d93bc10d1a4069018030033,
0x134c0444c01831d20434be08f0120770348df8da8d28d191f7b209c26914251b55869c2454905910b705203912007204b0db04f6c68d98dc3bc02804c04d04605603101803003307d1380002323bc2b11200484891071e916800404852114c05c7dc0687ec26d0632e229102a6a449009c2697b234e14b1df69707f2281614b90c37c613300f01000e0b90e205e02e7bf0490002322b11fa2342a4abb26b23c0b111d0522518df6200c42920582710a10342908d104c04d04605603101803003304919b5a95480174822bd0002322b11fa2342a4abb71d26c23c54254454a55240155db2a55f34d04825500d00e1300a505d03b03c0f90090080320550031dc00a5bd0507d00487e602a6a40b75914902450770120c90002b11201ca3521c41c634e35026b23d04b22c29e54804b0390434be0444c07547b209c49059114251b55869c06304907d00e45902a2d00b70522690280002323bc2b11200b023c0721670101ed0727b234e1df69707f2281614b90632e20c37c614b02829e00200d29704907d54800e03902e7bf05c7dc0687ec0002323bc2b11200b023c11d05201a0863040602300297f10748f68f31202210512ba0496670390010070f00fc8df0341cf1e814f2882df07b1250434be22e00d0a72441e32a60b70ae8da0d80c02bf2011521370e00e10f41e916800425d02204567901116b06911903b5f63933652a52830a53d12fd43528d54821b00e1da03200900804f8dc8d904c04d0418555a92460773bc0120db6c604605603101803003307d40f1380000c90a60002323bc2b112026a0281fd6322105603f40690fc0340f529c0c50a20487e61c91310bb7ef0d70820526a500115313d39a00702800200d0172c402e7bf0002323bc2b1abb1feb2a4d74e30b04db4df69269f6a76af6cb8376df3c76d76e311d0ae03211903b67901116b0c81e90090080b51801200740010d226111a02a2d03fc71b5fa40561b3a140f0fc8df0348da6c61331ba7b959004f8dc8d93bc10d1a406901803003304605604c04d03116800429100f01000e04919834c0444c01831d20434be,
0x103b38838626e0e504906509b08608e0fa02c02b4c17b911f23b08710817f6661500b10b40e605a1ef23c0a917709c4900725482250490174bf38c69e1fe1614b935f0bc1b62b21a202807a04a14013c06835e1d12a44874ba4c24bc5636212fe2355621b30036c70480395257d07dc1b40530094df0002323bc12003e354b2a31523e2350030ab4a24b64a14a926a6991c234a3f252620066907351611d1c738d34e35008205c7b20003bc2b0b623ba6d726c3f40ab4b64a126a3f252651611d2784ee3c08df0e80e207220a2c964d95340a00026c4a254a26a5805821c74da5100e90680a348c33f0a21c80210230b127b2b70b404b40b5574bd0003bc2b0b623ba6d726c3f40ab4b64a126a3f252651611d2784ee3c08df0e20e505c26a3a00e60a32f81de6685574bd4900002b0b6226c3f44a126a3f252651611d2784ee8df0e20e555e04b09f4ce2465ce66918b6a40002322b01203150032aa26a1c211d4ee8de04a1fa4577b26944807b496f86755164c8337370a355913127825f0002b0b622350ab2008d64302783503883c10490ba07108c09f4ce45c45d0f83900002b01202aa69907374074266338d7e903d04800380921100003e6690407f14e002809f71702c02b4ce1206830d10cf01d01c0cb02502601978326b02236445b24609002f07776c4941051b201301200b0002b0120aba2351fb73a1c600e00265716b06911903b10a7f92861753f501403200900804f8dc8d904c04d0415a913841785512f1450773bc0120c90db6c604605603101803003300f01029e54804902804b23e3290dd32c6a204a00d00e2d50392e56980480002323bc2b105200239c1980bc0b90000ae0b054355823904b00f29e54844c21107a0080328de03e12544b0b20af03728719e7e719839c32c6a200277901045b09313700307500a00b06b23e0dd6136990940e007c0bf15e1017b58135ad5a958963f3578572538581f32160350273c50d10cf0146b653b1380cb0250267834178554c31453291b201302f04a00d00e2d507d0390002323bc2b1aba02800c00429100f01000e049198,
0x14d93c40e20495df4902f80726a406109f7174ce24612022f19018c0090492c22367ac0b40b10e916a7e00003bc2b0120354b623ba6d726c3f434c0ab4b64a14b455c26a3c76616653f203b34a3504de4e24ee11d2780730e838d04a5df4902824c106509b08608e0fa0726a40610e916a09f7174ce2461200f803c0537d00003bc2b0120b623ba6d726c3f40ab4b64a14b455c26a6613f203b4ee11d2780730e838d5163c055e35304928b3d457973165669a22f6715dd6160cc35f0490ab1492e035e28208710839838112a7f129f6601d83da4991e207108c0ac00100709126208d01e02c02b4872cf0f839005301d01c01900900886028158e5d35d25d120613a3313e62965fb05b0001064230f303f17e1511db5577e51891a72da00300a34731976c07b6274940b20af0372e84be10501200b5294c009f26f04e0167831384ce2461200616ff0cb02502602f1b20132d07b95900b704a0002323bc120aba23e2350ab26a1fb05a0834162bc6cd64f3a938b7b211f23b0a300e0002b0b6226c55c26a5954384ed52526e4df58659251158027227804908318611c2e410f37635100026c26a26e4df5865925115802722780e500e09f71702c02b4ce9426834940d10cf26b02236317e04900a0081f407804e01601d01c0190b20af03778331302f03f0ac1051db0cc6ff4341541260010070912965fb05b0001061b20134238d800b00e1387bf0002323bc120aba23e2350ab26a1fb11d04a86138c69e96095f95e36d95b0036c704a03913a35e1d12a45257d01fe1614b935f0bc1b60825e10002323bc12003e354b2a31523e2350030ab4a24b64a14a926a6956991c234a3f252666907351611d1c738d34e0490833752aa14e0ff55869d18a1a92744973df1ef09c4906697b204970e97062c78b2be71818d17954f65e6a10e40da11734731909f4ce2465ce3da4984661e26a50684874ba4c24bc56352d2fe2352f97740002322b01203156cf26c0034a24b654a2aa26a6951c252607311d2781c738d35103b04a6393e985e9542060f385f96a96936d1e40006cf69542e4301c7351,
0x10600540f50e800038e3844b43824ee51952152552707304a00900805303c0f87d08de18c19022f7e009f4ce21f1201c31a80a27170550b803e01404a1fe1811614b97c700313f06b1b201303202204575700b0003bc2b0120aba3ba23c6d76e71fc26c3f438434c5420ab4b64a14b14b455c23a26a1fa3c71c31ca69611d08200c0042032470ba7d02411786a52e77dc09f4ce24612022f19018c7e03c20825fb40f0010070000002b0120af21fc38434c4a12aa1fa6616651c603b34a11d0720780a200c0040002032470ba8df1473952e77dc09f4ce2461200f803c0530090088de7d00002b0120af21fc34c4a12aa1fa6611c603b34a11d20407534e0820ba39408c09f4ce45c45d0f80002b01202aa74007538d4d90722654b148658a5ea07f1614b90a60550b81e318103e01403200b1300a52be20105d03b00306b1a819113f8011b20130220457570003bc2b0120aba3ba23c6d76e71fc26c3f438434c0ab4b64a14b14b455c23a26a1fa3c71c31ca69611d27807304a10323c0a91ef09c49055c40427c0a30a23f14ba0532ea0fb12c5662ec65a69b1c76872f30ba7d020d0e92a00e80a10825fb40f3383851c409f7174ce24612022f19018c07204a00800b01703d8de7e00003bc2b0120aba3ba23c6d76e71fc26c3f438434c0ab4b64a14b14b455c23a26a1fa3c76616656753f21c61ca03b34a4de4e24ee11d2780730780e80a63d62ac1022bc23b6a300000b17a1f2000aba23c3844a14b155c23a2aa3821ca43220438c3524e84ed2ac4343c25483c438a4010a25df4902f80b40b16a40610002b0b620ab3c711d2af0e35260a11b165a16510f4874ba22f7e04544b465669b7b2000af223c26c4a126a11d2782040e838c4dd3c40e208215523701a0112b309b78c40f31b00c13b1630540654c11e008e0fa0496ab03d1f12f30ba8df1786a509f7174ce2461200f803c0530090088de7d00002b0120af223c1fc26c38434c4a14b426a1fa3c76611c603b34a11d2780730780e838c34e0721b17e11650f87d020910f4874ba7b2000af223c26c4a126a11d2782040e838c,
0x10a725b1b35fb0aa303000aba23c1fc3844b64a14b423a2aa1fa3822724323fa3c251003b1c72742ac43452551252286d8a70780ae10200b3e727f14013c23908608e0fa1032b316305409b000aba23c4b64b423a2aa2724323fa3c203b1ca2742ac43452586d8a72040730a700913c14018b4664983da00035434c4b634a75275703b34e6732ad0826161818ba0a32825900ae2dd20608d01e68a5460e44c03d040427c0610a702812507a0080b20af0370328de03e01418a4be09f7174ce12018b05d03b2d00b70825480ab1492e02251b935e35f1f34df0bc1b604e01601d01c01912e12b06e02c02b08710844413a1210f20c70850f129300400042207063601203502753b00307500a00b06b6b678305a0cb02502602f1b20132460390002323bc120aba23e23c2350ab26a0a605d03b27f0a623b23c23d00302204513f75706b1b20130002b0120aba23c6d16d71fc26c38434c2360ab4a64b64a14b14b455c23a26a1fa3c71c31ca11b55955f0784010ae00c5e64394d229d1cf0002061fc4a91fa4e12af5190790a710348e1ca27a10b3940fa08e0c119c30d2032476147b241611100b7f859127b27c0a73f011f7b95905fb00100704a01140f03d18a4be11816d0657f106109f7174ce01512018b05d03b00302204513f75706b1b20132d00002b0120aba23c6d16d71fc26c38434c2360ab4a64b64a14b14b423a26a1fa3c71c31ca11b5594018a43fa3fc0780a67b23176cc5b428158e3c218d1797a516d0a605529b03e0140320931371300a505d03b00302204575700a0b506b1b20130002b0120aba6d71fc26c34c2360ab4a64b64a14b12aa26a1fa3c71c311b5590724013f60e220407538d0a74622fc2344f000c00403d2a068216a65e58e4872cf07260b18a4be55869c5577e50a81a00618df7b261409f4ce24612018b2d02dd00f73529534c5943cf7345f10920bd51039408c03c0530090080b58de0002b0120aba6d71fc26c34c0ab4a64b64a14b12aa26a1fa3c76616711c603b34a4da4de4ee11b5590724010e220407538d34e0a600c13b5e816343834a1391d0,
0x11e717a0be14d4874ba17b0eb1765574bd3891fa3257b44bf7b21351167c76c50e371701d01c01902c02b7831047bc0cb02502602f1b20132461200002323bc120aba2343be26a0ab1fb0480530480ac1b429600900886070642b0f303f76c01200300a7634940002b0120af23be4a12aa1fb1c234a34c20407326e74074242e3f603a0400870bd09285e2732121e61c47e00f303f0090fa08e08609b06518e0d355211e65e6a10e40da1173473192960011060070000910cc1506ff0a949066909f3794ce0d403900802c02b1db6a517e1e276c0d807063603502749410501200b0cb0250261b201378331302f0002322b0120aba3be26a0ab1fb11d34c20426e3f40e342e7553fa3f63f803b0630090fa08e12a4664983da0003544b434a34c75275503b34e6732ad03900c0041366c85362411782e72d37810010070005673e51a927407b6270b20af0371027de3184b04515fc54b47c3fd2f21a31c307209f4ce24612032b0d86360120ae00b20613a7171bc3f348a40874647e2f61d12a47d00b90391714234df03502702c02b19441f3ae19a0d10cf7dc6a56a43f14c17b911f23b08710817a1c701d01c0190e50ea2dd27e0be1bd4874ba7b21b019606326004e0160670736f21b92e228636c14b1217c70b75914906104220900a629e54800200d0ab1492e02590cb02502602f1b20130002323bc1200b0aba23c2350bb1d62b924b14f55869d18a0000ab0e33c740111d2af51807200c5fb20307108c5051552754991e21780011a829300400066d3dd6361c309f4ce45c45d49e0721027e451945e6452fa1b41f13900530090088605d142b7635d000300a76c0120002b0120af223c1c41fc38434c23649e4a12aa70a1c234a1fa38226e42e8928ca3f673e74074275285851003a0400ae23d40427c0610ae26318f03e8542e717827a0651a829300403d1c309f3794ce0d50d408200817e1e276c0d807063601200b0002b0120aba23c6e71c41fc38434c0ab49e4b64a14b423a7051c234a1fa3822723c740173e7427527574327553fa3c251003b0b900c0042032472414ee001,
0x13be26a0ab1fa1c31c411d5420780730b95b424f41800c004000b2a23e3be1fa1c303b42e2041fc26e3f62023c634f1fe0b46d51d7000b6223223427826d4000a64185b418d17909313700c13b43621253719018c0b8000b2a23e3be1fa1c303b42e5142040731fc26e3f62023c634f38d09223715531b00c13b01a47008608e0fa0090082b378c8df8de5fb40f000000af24b41fa3841c634a03b34c5220780731fc83520234e08a64719018c00954d57a3851c47e06d510384b17a1c72f30ba7d005303c33d0be14d4874ba2a004e0161b201378308a7c614b14c02f0e810285406300800b27b27c16a0e90a101703d7b230b09a48658a07f14a1614b90002b0aba23c4a12aa0ab3843826616651ca34a03b35034c4ee11d2af20407326d27227427838a3c70380bd0925b428018e0d359f55281973054f4c24bc34011f3ef11e03809d21404e0160ce1b505f6a406165e6a10e40da1170fb12c00905303c08c0a61300a50e916a05d03b01a01103a13b10b07117420c1410f41667ef10c0950e10a87e626208d01e5574bd7b94c10650540600bf2f758a05c4874ba0ba7d009f71702c02b4ce12006300801d01c0190550b803200b00302204513f75706b8de03e0142160350270f20c70850cb02502678321f02f0f11fe1811b20131614b915e0003bc2b0120aba3ba2343be26a0ab3843821c31c411d54207326c0b15ea07f13f0731b201320a2c9022045757000aba1c357a5805102780e905c86838c2ab2cb65969e4cd2260550b852d2b005c0ad5b44f342e31722105d03b7b20003bc2b0354b623ba3be26a4b64a10ab1c33f234a03b34c11d51626c2781fe2003863885262728df34f5913c60e20e803803800857c2b60a101703d6682210a87e65574bd4906a40610b40b10002b0af226a4a64a10ab6616653f234a03b35034c4de11d2af26c2785262723c70a600905303c0f87d018c19022f7e00003544a166166534a03b35034c11d2ad06309f4ce6830d10cf32b0d86360120350270871db0010070917d07dc0631381514941055fb05b00000b1065c726409a59d55a4c17b9,
0x127e0be14d1b84024801fa3250ad15733f0eb1767b21350a6531116000232b6231523e23c2344a10ad58058658e3f226d0b45b46b22226161810921614b96be66058f0ce05f26208d01e02c02b4874ba5574bd7b94c106505406016065e6a10e40da1170fb12c00900805303c05508c01a01105910b01d01c0190711740ba7d020c1410f41667ef10c0950e10bf15e0a87e68de03e0142160350270f20c70850cb02502602f0f103200b00302204513f75706b1b20130003bc2a4aba42c2343be26a0030ad1c411d3843821c32af07326c05c8421bf1a15b446005c763040014022045757000aba3be26a57a58042e5921c351026c1fe38627234f23659127809200f0101ea1aa27e0be14d4874ba1b84024801fa3257b44bf0ad15733f0eb1765574bd7b230b09a4860a609d0245310cc1b201307f14a1614b91042f758a3131200002323bc120aba23e23c2344a10ad11d1fb08a06505406007c0bf23f15e1e77b95901f32160350270f20c70850f153b7f109f26f04e0162074ce12018b05d03b00307500a00b06b6b67830480cb02502602f1b20132462d00b708a0002323bc120aba23e23c2343be26a0ab0386a80044d27570d10cf1c27c603854853b0bc81545b01001700020b7bf09f71702c02b2074ce12006300801d01c0190550b803200307500a00b06b8de03e0142160350270f20c70850f16b67830480cb02502602f1b20132460002323bc120aba23e23c2343be26a0ab11d08a0a207c1f32160350270f20c70850f171701d01c01902c02b0cb02502678321f02f0550b803e01400313f06b1b201303202204575700b0b90003bc2b0120aba3ba23e23c2343be26a0ab1fa1c31c411d54207803823715531b01a0110921c47e03a40b42804bc26417b0eb1765574bd7b21350380f20c70850f105d03b5fb4500350272e30700c009a5311811162b308a1786a53bd09b1630540654c17b91e709f71702c02b4ce12006300801d01c01978321f0550b803200b00302204513f75706b8de03e0145c40b10cb02502602f1b20131f340f03a13b0003bc2b0120aba3ba23e23c234,
0x114086a06185e3f333e39f37365669b1bc4f100200d08a17201700010c0950e10a807c0ce05f18749117e76c0d807063603502759609f71702c02b4ce24612003804e0160d10cf01d01c0cb0250260197d06a50b407d0bb3ae14c14b06702f0733111f30907bf7c77dc7e67ef6a427d0be1bd4874ba0b75914906107b21b019601200b09d19441f0241b20130002323bc1200b0aba23c0b92da1a716900300a76c0d86360350273e53fa05f1c301a01100020d0e906120c1410f416610c0950e10a809f26f04e0164ce0d50ad0d10cf07c1877bc7620cb02502602f1b201311d01200b0003bc2b0120aba2341c238226c00338473a73e74274674e7573f403a0b41b42fa45e00300a76c57732b26b012000af21c249c73a73e74203a1c42ad0ad06c0363d902f15100b000aba1c234d09d1ca06223b11f7b94c10650540604d35313a20170001033f117a10b0711740ba60a0c708551c1ea44585e3f333e39f37365669b1bc10c0950e10a807c0ce00900813c14086a06117e22305f1874911f309014c14b27d0be1bd4874ba7b21b019625b1b376c0d807063603502759609f71702c02b4ce24612003841f04e0160d10cf01d01c0cb02502601906702f0733117bf7c77d07e66a56a40b75914906101941b201301200b0003bc2b0120aba2343be26b0ab03b34c08a08200817e1e20770200f818957732b26b0124f705d18b000af21c234a4b649c4a173a73e74074675275703b34c2ad03806505406007c0bf15e1f32160350273c50d10cf0141707b012e12b06e7f109f71701d01c01902c02b07d4ce18b05d03b00307500a06b6b67831047bc1201e77b95900cb02502602f1b20132462d00b70ad00200d03829e54817201700000b0bb0002323bc1200b0aba23c26a02405c40f00009f71702c02b07d4ce0630080550b803200307500a00b06b8de03e07c0bf2f758a12015e1f32160350273c50d10cf01417065569712e12b06e0b409d0244874ba5574bd7b44bf1816b608a01d01c0197830cb02502602f2461b20130002323bc120aba23e23c2343be26a0ad11d0ad00f0101ea1aa,
0x131e2a400307b6272df44a07063617125e13a00003e1cc31523d1c249e4a923505a0540600657f109f26f04e01607d4ce18b05d03b2d007c0bf23f12015e1e77b95900b70a113a25e07063601200307500a00b06b0b91f32160350270f20c70850f16b653b05a0cb0250261b201378324602f0002323bc1200b0aba26a02425900200d02429e1fb21b01700000b0b910423f2461201e70cb02502602f1b20137b95900b70a10002323bc1200b0aba26a1fb05a05303c3cd1033f117a3a62b309b4501ea1aa27e0be14d4874ba7b21351160a622a6861a31c37c709a1630540654c17b91e705c2f758a00200d0bb28d5bb21b01700013a25e0700c00b90401f335b09f71702c02b4ce12006300801d01c0198de04807d0550b810575703e01400300a06b03207500b2160350270f20c70850cb0250261b201378324602f0f105a0002323bc1200b0aba26a11d0a11c31a82930040000706362d90350272000a207c1f37c709f71702c02b4ce24612006300800b01d01c0cb02502602f0191b20138de0002b0120aba00311d6616651fa4d21c603b34a34c07204801a01116a05d03b20d04e0160e90a12b21a978c5240071667ef0727b21351160a622a3fd1a309a5fb1a829313b0700c01c37c73bd0b154801704057633420b7bf09f71702c02b2074ce12006300801d01c0190550b803200b00302204513f75706b8de03e0142160350270f20c708578321f0f10cb02502602f1b20131f340f04803d0002323bc120aba3be3c726a11d1c32340ab0730bb08608e0fa1033f117a3a610b0710ac0e524a28d1621ea1aa27e0be14d4874ba5e70c708520425b1b309b06509f4ce0390086a54c17b91e708707d71701d01c01902c02b6b52647d07dc2804bc17b0eb1765574bd17e1e20010070912965fb76c0d831c2c547d34f09a4867b21350a65310cc1161f62f758a25912009d29a05b10624023163603502749400200d02429e54821b0170006b67830cb02502602f1b20132460b901200b0002323bc1200b0aba26a11d1c205a04805a0002323bc120aba23e3be26a1fb0ab02400900813c,
0x100900804f8dc8d904c04d0313bc0180300330321dc00504701408a9060a205202d0002323bc120abb0b16a40610e80f50019170074210b75914902ca00c00405909f06d4ce24612016f08f0348df85b8da8598d28d10d60d00580120770db6c63bc04c04d0460560310180300330002b0120abb26b1c20a20417b013e08a2460a107d0520002323bc120abb26a02d01a0863040748f68f35a82210511ba7b95904e60010070540600657f10b70fc85c0348da1cf1e886e2441e302d1680042830a567901116b06911903b09f06d4ce01512034202204507b12503200900804f8de03e8d904c04d03104040f08a0000050470140003bc2b0120abb26a1c334c0a11fd6322105603f40690fc0340ce1b51e90a87e61667ef1786a50011530e020b7bf00781c05f1c37c7000abbb2a1fa1fd4df8372af11d02d09f06d4ce9071200612d012a08e19f7f10b70240110ac1e62040010d202d1fc05b1af03a0a003c0f90551dd0700c01971a50b000900804f8de03e8d901f10549403200309e00a00504701421e03f0002b0120abb1c31fb08a01a08c0710ba0742ef3002af7ee2732121c47e009f06d4ce2461200f87d00002b0120abb38e69969d6a50733824d938411d02401a0b507441e41d41c7b01560510d60d005800100702401154801705b16c00c00405909f06d4ce12016f08f0120770db0348df85b8da8596c63bc10d2461a40698d104c04d0460560310180300330002322b0120abb26a1c207d01a0b50745b74d85b67b01560510d60d00580120774940db6c60460560310180300330002322a2abb26a1c238e1fb3ba38207302400900813c14086a06185e3f333e1bc2de57b64839f37365669b4d55313a200200d08a21b01700010c0950e10a807c0ce05f18749117e76c0d807063659609f71702c02b4ce24612003804e0160d10cf01d01c0197d06a50b407d05a00a0b90350270b20af0cb0250260373ae14c14b06702f0733111f30907bf7c77dc7e67ef6a427d0be1bd4874ba0b75914906107b21b019601200b09d19441f0241b20130002323bc1200b0aba05c2fa1b476c,
0x10657f106109f26f04e0160524ce18b05d03b00302204575700a00b06b2d00bf23f12015e1e77b95900b70100ed05c1f31052160350270f20c70850f10400140cb02502678324619400f1b20130b102f0002323bc12002d3cf1300a540133f0eb1765574bd0a65311810380ed01700045b20b7bf1c37c734f09a4867b213511602d05c2f758a04810509f71702c02b0524ce12006300801d01c0190550b803200302204575700a00b06b8de03e0142160350270f20c70850cb0250267832461941b20130b102f0f100f0002323bc12011d01044417d0102c647d0a66167fd6cb7b80002320b1234b6249a49e50a50e26d88e23c03835961618109270c1614b96be66058f0ce05f26208d01e02c02b4874ba5574bd7b94c10650540603c365e6a10e40da1170fb12c00900805303c05508c8de03e01403200b00302204513f75706b01a01105910b01d01c0190711740ba7d020c1410f41667ef10c0950e10bf15e2160350270f20c70850f15960cb02502678319402f0a87e61f31040ed21f35b1b20130003bc2a4aba0b142c1c311d0732af26c02d00900813c14086a06185e3f333e39f37365669b1bc95094f10c0950e10a807c0ce05f18749117e76c0d807063603502759609f71702c02b4ce24612003804e0160d10cf01d01c0cb0250260197d06a50b40520ed05c3ae14c14b06702f0733111f30907bf7c77dc7e67ef6a427d0be1bd4874ba0b75914906107b21b01961b201302d01209d6b500b0b10002323bc1201c200f07063601249425e0870527aa6b509d5fb05b5c72647d07dc55a7b91e717b0eb1765574bd1da00f01050d1911e500110600709144403502736d2062c647d34f09a48658a6c50e371701d01c01902c02b7b21350a601700000b5310cc1161047bc6b67830cb02502602f1b20132461200ed05c0b10002323bc1201c226a02d01a01116a0e906176510c0950010fd0ee0070fe5a600415c2023f40741a50b008e19f1c27c61c47e02af7ee1667ef1786a52100690a87e609f06d4ce24612018b05d03b00300a5bd6a40b75914902452518df6c6046056000034,
0x102502606e04e0167833b919402f37875758902d1f310535b00f1b20130002323bcaba0732ae01700c4390b20af0cb0250260377832484617e743c57152a6a200177b0073db7fa07c1d500445b3b919402f1c158926c6985fb35b21c03829e01700000b1f31051b20130003bc2b0121aba3ba1c30b001000c0045e85741c016e16302c02b3992681ab33c1ad6c383b44e47e2f61d12a45432b21212d318d17909313700100767c1a21026c46b15444af44a60c00225925e13a1881597b20830845921d420f6bb00d0bf5aa7141341f30a30170005ab09f3f207e7031017db7b58136e960208158963f01d01c01908d01e12e12b06e04e01607c01035b18104083e0700c01300a505d03b00306b02813f12507a0080b20af03703202204575700b8de03e0142160350270f20c70850cb0250267833b919402f0f11051b20130003bc2b0121aba1c30b023e2ae03845b4c37db06f08163f1b20131d51c158926c6985fb03a13b21c0381f302f0003bc2b0121aba1fa3823f21c42ac34c4d64de4ee4e10b023e07301001a0111a246c0b20af03753c30136922d15a2ee17c1e81881597b20830841cd0940e00bf7f065e5737140100350275922e658b1340a301703a13b5ab09f3f207e7031017b58136e960201d01c01908d01e12e12b0cb02502606e04e0167834c37db06f08158963f1b201302f1f30003bc2b0121aba1fa3823f21c42ac34c4d64de4ee4e10b023e0732ae03868e47c3fd1a312100225926519129313b4220830844c37b21d420f6bb00d5940cb02502602f1b20130003bc57baba49e1fa26e4d64ee4e10b023e07358859627027826c27257f0e840123501087a1eb08307e6e960201d01c01908d01e12e12b06e04e0166701b464d1f40783f21284064092f61d12a40020ed2592ae6997b21d420f6bb00d0a30175ab7030cc13409f0520777c905a00a0b20af0371f642a09d29a05b1062402311017b581383e6360120350275271c175600700000b6b67830cb02502602f4c37db5c308158963f02d1b20130002323bcaba1c200f07c04a01100002c02b35b18a4be0e44c0,
0x1b6306350c02500024105c1b702500023705a36c0250002350571840130006e70563700130006e40525140130006e004d5130130006dc04c5120130006d804a5100130006d70484490130006d404636e0130006d303831d0130006d002d4430130006cf0261480130006cc0252a10130006cb0102d90b800f0db5a78d80050001220100250414fc4144e94ea6fc21a0c64131ae30e4741c603800023201300000504701412208a0132d200d34b2b43d005e1b60414fc4144e94ea6fc21a0c64131ae30e4741c602d00023212002507d0a20002b0232abb1201c201302602f0cb0251b2013000314aba04101a37e3f52c11071851f971307437d32f3f90010940e012811b0fc56805f2654b02e658b0834538070b869145f7e21468df03415b00767901116b06911903b1e933c5928da13409f0523f207e7031561017b581311203200900804f8dc8d904c04d0572241680040417b055416112f7db06f08158963f05140f01000000504701400f02d0db3bc6c60460560310180300330480002323bc0381151e421016b06903407405115b09313710181312f7db1300a508e19f03c0f905511305d03b1a50b002812546500900804f8dc8d904c04d0327b525608171359206d70305703a0a003f4fe3780b304500309e00a00504701421e5893b100f0db4946c6046056031018030033000121abb1fb01016f6190120770001211ca1c41c61c200f6c50e37bf63f01708158942a0400141f31052160350270f20c70850cb0250267833b919402f0f10ed01005202d5bb1b201300f07c0380002323bcaba0480bf15e0003bc2a442c18b26a3150031c438434c2341fc26c0171d545b3b919402f1c158926c6985fb35b03a13b21c01702d1f310500f1b20130002323bcaba07303801a01103a13b1a246c53c30136922d15a5732ee17c1e81881597b208308405d03b02812507a0080b20af0370328de03e5921cd1300a500307500a00b06b0940e00bf42a71413409f0ed0100525bb2160350270f20c70850f10400143f207e7031811017db7b58136e960208163f01d01c01908d01e12e12b0cb,
0x184b17a1f26870a32820620791fe1431614b915e0bc0101c72f33ad29e0ca06326208d01e4874ba5574bd7b94c110905222325b1b300300a1a72da76c0d86360350273e53fa05f1c37c701200b16901a01103a13b10b07117420c1410f41667ef10c0950e10a87e621d0ba7d00b77f10650540600175961f31047bc09d0de05709f71701d01c01902c02b7830cd02f4ce24612006b0880560020a405c06401f041013000aba1203bc2b007326c0237d00b77f112a0f802011016f01d01c01901f06702f0731825110d908011d6bd06c041023000aba1203bc2b00732ad06b03900802c02b2d65c46a54c10ad0d10cf7bf7c77dc0b75907b91e717e1e276c0456270b20af03763603502706702f0736f306f0de01301f04101216f000aba1203bc2b00732ad1c40230456270b20af03763601203502706b0177830cd02f1f31046ba24612015116f0de01301f041057023000aba1203bc2b00732ad1c426c06f0b77c732b0d84be2e807b0001202ad66965e04104545b3af0cd01301f0413640775da04536302f000aba1c465b00e00e6601d83da4991e207108c17426208d01e02c02b7b96161435c67b24620cd68a5463013e680f23412e12b06e36904d65e58e4872cf0f839005301d01c01906702f0734e10090088606bc5d35d25d105a42b0ce05f7636eb2d660b0951690e117c1a22fb4343ab5fb40f4e51f303f1e855869c5577e51891a72da5df0634905910880562820620790540603ad2050e71070250000020a405c0645900b77dc45e2fa1b476c0de01301f04101200300a16f000aba1202b00732ad1c426c1fd03a04006b04b01d01c01932a2c22361897e61fe1431614b915e0bc01076a7b25df4906a408200804e0162d66a517e1e265f16d1180da1173ad29e0ca0636a10681f40781d10384874ba4c24bc45e7dc0b74c05293473192fe2355621b33ab5fb40f0000dc0171f31046ba12015105776c0d80706360350277832460cd02f0de01216f0880560020a405c06401f041013000aba1203bc2b00732ad1c426c03b0230230630003c900d00d0630000af05c0ab05c000,
0x104101200b3ad2050e710702503a13b013023000aba1203bc0731c403b0450a717518f03e02504e01610905271702c02b45085617a0be14d4874ba1c70ea02d0507d025b01d01c0191b32e309a03985707979a0ca0630620294c17b91e70a94906a402a0880560020a405c0645220687b21351160171207bc1510575fb21d03a1a819129313b0350277832460cd02f07001b76c0220b300e0de01200b1f309601301f041000aba1203bc0731c403b1fc0232c02721028541bb14a54920f0bc3e833425d02200e0100010fd7b10040d10cf1360456be7472647c74bc17b0eb1765574bd7b21351162f61d10380a348f58227a0654c179a0ca0630527b91e722a2150260020a405c06409a02320b7bf0ba7d02411786a52e77dc21d1c27c66c50e30177bc5961f309609d0de05709f71701d01c01902c02b7830cd01301f04102f4ce24612003907c00700000b04b000aba1203bc2b00680ae31e2fa1b476c01200300a0381f315100b05a03502771701d01c01902c02b78345c0cd02f0de2d621d2f386c0aa49e09601f04101350e02d000aba1202b01fc42e1c470a26e73e7407428ca7525103f689203a04004500c5fb21d1f320301d01c0192474ee0016a80040aa0d10cf7833af0cd02f49e76c0220b300e0de01200b07c09601301f041000aba0721c450a50c51020003b0237d00b77f112a0f802011016f01d01c01901f06702f0731825110d908011d6bd06c041023000aba1203bc1fc2ad0390390082d66a54c17b91e70ad0d10cf7bf7c77dc6c50e371701d01c01902c02b0171206ba1f309615105717e1e276c0456270b20af0376360350277832460cd02f0de01301f04101216f000aba1203bc1fc2ad1c402311e18e16d11865e6a10e41d013900c5fb21d5c71635240073050541667ef0720a348f58227a0654c179a03a13b0ca0630520020a405c0645317fd0b75907b91e73bd09601309f71701d01c01901f02c02b06702f0736f34ce24612006b7b2135116041023000aba1203bc2b007304b6a406104b32a14013c04e0167b211f23b0681d10384c24bc5636211f4078103,
0x12090201100b501d01c0193bc7833ba5c202f11d06c04110f4874ba1fe6e80131614b92d802e7bf000aba2b111d0731c538d0e54de02363507f1280940e01ec7b44bf14146e3937197fe1e10f412d1525db1f407826208d01e01d01c0194874ba5574bd20e3bd02c02b7b94c10290620790540601fe1431614b95c62d201004d55869d04324b14f1a927407b6270b20af03765e6a104416d1180da1171ce5de12e12b06e8bf07701205f00b5fb5954c44e50236c03e93362842240450711740e50ea02d0507d052206702f0734e10de0cd0963ad2050e710702503a13b04b0020a405c06401f041013068000aba1203bc0731c406b08c66e1b33ab000af21fd2048200411c705f05301d01c01906702f0734e139008c3ab5fb7820000dc3300090088605d35d205a42b0ce05f76c0de01200300a00b7636eb2d601301f041000aba42e3be1c403a1fd82004002369d04324b14f5581d647f1a927407b6270b20af0371028571bb02200e14a0392f21a347b4d622a2150260d30e60a94906a402a08805654b0d863601203502702304559d3891fa3257b44bf16302c02b5fb21d3050540790620294c17b91e700205c06479a03a13b0ca0a406334f09a48658a14317b0eb1765574bd17a01d01c0190be14d4874ba5220687b21351160171207bc7832460cd02f1f309615100b0de01301f041057000aba1203bc0731c41fc04b5581d647f0d30e60a94906a402a0880562b81a72da14317b17a01d01c0190be14d0173350ea02d0507d01f07c75a97833ba0cd02f1f31510574874ba69d04324b14f34a43800c5d000300a76c0de01200b86c03a13b09601f04129e0ca06301300205e01002e7bf05c4a90250c37c6000aba2b111d0731c403a1fc0e33f48963f820220404002314417432a14013c07001b2c223634637b15f8563bd1c725b10b2355621b326208d01e4874ba5574bd7b94c10291090522a004e0161e971701d01c01902c02b0620790540601fe1431614b95c62d201004d0ea02d0507d052206702f0734e10cd0960680020a405c0643ab5fb5954c44e576c0220b300e0de01f,
0x100300a23886c00000b07c09601f04129e0634d001363a000aba42e43485c0722ac1c471a26e3f488e8963fa4003f823c03a0400201e47b10040aa0d10cf7833af0cd02f0960fd00156f02007c02318f03e76c0220b300e0de01301f04101200b000aba07250c51051c1c403b0455fb4110fd19725000008f000aba50c4d420502320301d01c0197833af0cd01f8d802f24700c0040aa56f5044a34ee3b3013000aba1fc51051c1c720407502014013c1032b309b16326a0a717518f04002510905271702c02b8561c701d01c0194f708985727a43f0540201230d90800230ef0930980e50ea02d0507d079a03a13b0ca0631ef09c23c04e0160a94906a402a0880560020a405c06404952206702f0731820de0cd01301f49406803925704111d06b000aba1203bc07304432628e38a66058f0830c106659f0d33411a60cd6b826d1cb11f7b94c10290620790020a405c06461614301300018b2b111d3f426c4ec3c70e82720e33fa5240200e920d6a31f34f708985605303c09721d10905217a39d4874ba1ef04e01671702c02b5891c71775230140400574906a402a08b7c70880561de18602000b2d601d01c0197833ba0cd02f04504406c11c5574bd1fe1431614b912302e7bf7b20230ef09309811d0e50ea02d0507d000205c06479a03a13b2571140414940ca0a43bc063013000aba2b111d0731c52ac0e204904917518f04002501d01c0197833ba02f0cd1fe1431614b91230bc0100020a405c0643bc6ab1f30230ef09309811d0e579a00000b2570413354940136371f1000aba11d8581c50e238c4d90451d103864d7fc7717833ba6e702f2a707f1614b920a2c94874ba40a4c24bc0020a405c06401f041013000aba11d26c4da5100e90232676b807f1580f71de01d01c0197833ba02f5c229837700a00607606c34602311c5574bd30b48658a1fe6e81614b92d802e7bf06207909b0860d908011d79a0000b52571140414940ca0630020a405c0643bc013000aba2b111d0731c538d0e504416406207909b0860d908079a0002571144940ca0630020a405c0642c22361de298,
0x10731c402211b14a7db3bb0136ec63f0237b2135116041000aba26d0200500ea33502d0025cc05c6fa7d052206702f0734240de0cd09601301f041022020026000aba1200231a72da76c1140de01f0123682c32b65426d21d90630135fb5c504100313641100000a08f023000aba3bd20502034d23682243708d01e2b654209f7174ce24612060101d01c0190b20af03702c02b38182827a33b01a01153603502775913d2b45c521d53549d00c1473950010fd7b10040d10cf06702f0734242410d73863376382f15400071910201a31c686c00000b1d90634e006809601301f041000aba1202b020402201a0112b107063653603502753549d94c0016a80042410d73863376380d10cf06702f07342413d2b42f15400071910201a31c686c0004e00961d906376c0220b300e1140de01200b5c521d01301f041000aba3bd03b02300c5fb40f5681a31c686c03a3660131d90631f322303502701f06702f0734241b50ce4e00411e5000aba3bd6970200010fd1e40074a35040200e50ea02d0507d02381920461297e00232f139b0250c37c618f04011d33a24c04c1c57ee52206702f0731820de0cd06800205c06479a00000b07c49403e0ca0a401f041063013044000aba1203bc02600c20301d01c0192474364a00010fd7b10040aa0d10cf7833af0cd02f82007c09601301f041000aba07250c51051420420002000c00413621d6c877e45b5ac37d2d332f2720010075673e51021bb02200e14a2f21a347b0d354b0d86360120350270206c08571920461297e003960d26459d3891fa3257b44bf4d60e60a94906a402a08805622a2150260452f139b0250c37c60e50ea02d0507d033a24c04c1c57ee00205c06479a0000ca0a406334f09a48658a14317b0eb1765574bd17a01d01c0190be14d4874ba5220687b21351160171207bc7832460cd02f1f315100b0de05707c04409601301f041000aba1203bc1c403e1a829300466d3dd0350277833af0cd02f00900886027705a42b5d07631512d601b47b0d314317b00100781f5371021f351f4991e22b81a72da3386715dd76c0de012,
0x100e0180003510308d900e01800034f02f6c600b0160001c702c3bc0160001c501876f02c00031500e76d00e00031300b01800b00018b0167700160007af02c76e0160007ad00e03000e00062500b16b00b0004b602b3f400b0004b202721000b0004a602634300b0004a00231a400b00049a02206d0060002ab02015b0060003fb01f05100600027301e06a0060003c301d07400600038b01c03400600020301b04f0060003530190db0060001cb01703100600031a01603300600019200e06900600000600b84654d57a7980a370314345f7e27b260c7b54af79b04a23e1617db13409f63f19d0bc0100025cc05c6fa3bb4eb1c113d2b486c0004e00960131d906358983e63601200b03502701f06702f073424114016041023000aba00616302c02b39900c00415c21d0d90802681ab33c64d1f40783f24095ac2b22d318d17909309800100767c1a210232415964a28c54402800a09907a0080b20af0378de17518f04002586f0004af04a60c7b57b26902f61d10380a30637031432ae69909f19d5895172d600b01b0060b649a5966510b304211d01742a7830cd02f1f309d0de05702023e0bc0101617db3bb4eb63f0230020a405c06407c00e09601301f041000aba3bc01646767812840620f64d0200cd0930981f40783f24092f61d10382ae69909f10215d32415964a28c54402800a09907a0080b20af03706702f0731828de0364af04a60c7b57b24b523a3ff0480a306319d5897031436025170de11000b01b00606c49a5966510b304223e0bc0101617db3bb4eb63f0230020a405c06401f04101317518f04011d022025000aba3bc07300e00f4f602c02b2433271ab33c1b467064d1f407840900300a2fb6270b20af0373241597b50b300e1eb40620f08351a84854d57a38556c4ff3ad29e0ca03a13b45f7e27b26902f61d10380a306323e1617db2ae69913409f19d0bc0100020a405c0643f207e7031436e96021c10940e001742a1f30961510570205894eb63f01d01c01908d01e12e12b06e04e01683e63601200b0350277833bb0230cd02f0de01301f041000aba3bc,
0x101002e7bf0630130002a23bc1fa2b11c226a11d0330010dc00742603512013e25103100000504701401b24d7b90360a10063b201302300e0220001203bc2b002409f0204ce24612005900403416f01207701801702c0001201fa2b01c20230070013b43b301303a0a003f0000721fb00e1e04c10290620791b185702315c40f1990071fe6da1614b92213b22d201004d01e08c0711740351205a900e25103103a01b08e19f0e502100d01d33924c04c1c57ee2771920461297e00ca0631f10ea02d0501751a50b00250f87d053a03c0f900900801903002f03205505d03b0700c000319500a00504701435c4906a40b72d002a0880560023b705c3b601524613b0240130370001203bc07302209b0861028570f833d0be14d4874ba1ee1f10ea02d0507d00790620294c17b924d0000732b10abaf234d38411d4d94ec23c2743c726d00e90910d0220138d20181680068d100e00b0160002a22061fa1c201509f0204ce24606512a7f10b701503c0f90551740e115c40f08e19f19b19900730236a03512013e25103103a01b24d7b90360a10063b201303413b0330001203bc0732b003701a01108c0710ba01c7655010310271667ef10c0950a87e609f0204ce2461200f87d040f0aa3030001200731fa2b03844d969969f20452211d01520203102602701b01c1a50b008e19f1c27c61c47e00a87e62af7ee1667ef1786a50654c109f0204ce0152540f803c0f905519b13e0067d00b75900001202b01c334d8dc0368e022101e3b201305700e19b0060002a43bc1c334d42c3841fc26c03510d2460220a21680068d100e00b0160001202061fa2b01c203401a0110b501c2ef30020433a2732121e62383300710ac0e50ea02d0507d002100d1000120770185bc01702c01d33924c04c1c57ee2771920461297e00b72d002a08805603300205c4dc0ca6e206305b3b401303a13b0001203bc0731fb0240713300240060111e620405b3b403a13b8040ec0ac0ba7d00b72d00610e80f509f0204ce24612016f0120770185bc01301702c0001200731fb2b00338df03002f02c0002010318dc,
0x100026b01503b00b00067701412500b0006680120a500b00066701113700b00066301005500b00066000f0c000b00065f00e01400b00065c00d0810010002a500c00f00201701802c0001c200b3bb0020130002a300758b00200073e00458900200073a0010012d375913d2b400c0071f776002700415c90508e19f00300a35c25101b27a33b0310d738686c0006ee00900801903002f03219500504701401000d0131d906302500e0001200020024d053f54005c5b88fd7b015601e02e02363147035300401524600d0d60d005801207701801702c00b0160250130001201c201000c15c40f08e19f00300a35c25127a33b01b0310ce1911a31c686c03a1d90636ee00900801903002f03219501300504701401524613b00d02500012007300e01a0118c301c8c28c18c01a31911e51c61d90630026e205c4dc05b3b401303a13b00e0003bd1fb00d0010dc0074260351205a925103100001b00e03315601e02100d1f103c0f900900801903002f03205500319500a00504701435c0ea02d0507d001d33924c04c1c57ee2771920461297e00b72d002a08805600205c3b60ca3b701002e0240630130220001203bc0251970fd0df00420202602701c08e19f2f139b0c37c62381920461297e038833a24c04c1c57ee3ed0d33891fa3257b44bf59d0e60a94906a402a08805617b0eb1765574bd01f0790620294c17b90660e300100739408c10285725103103d01b00e2e30700c00f833d0be14d4874ba7b230b09a48658a07f14a1614b91f103c0f90551751a50b000900801903002f03200319500a00504701435c0250e50ea02d0507d00023b705c3b60130000722b13f21c311d3c726d0330b76a449009c2697b25c26e72d002a08805600291c05c5bf0130001202b126b02e02100d03d10001d5ba5b985515601e6314703530040150d60d005801207701801702c00b01600205c08805602a2d00ca1d204a0434be0b703324600e0220240630130001203bc1c226a01002100d03d00401510001207701801702c01d33924c04c1c57ee2771920461297e000205c4a90250c37c60ca05e,
0x111503100201900b02602b01b01c01e01f00300a01001500900000500f00400d00800c00000011300e00000f00600100700027500810101300600800026d01070300200d01901600027900c59200201902000d00059700771300201900d00057c00181300700c00100202001900d0005800087b500700c00d0010020200190005890060c20310020060080030000002af00d08e01700d0004ed0050280050120180140004e000f03c01100f00d0004d80041a501000d0004d50006120000040002ad01919f0030007fd0174650030007f00140f90030007e80110b00030007e501005d01400d0004ef00e09301000d0004db00a13001100d0004df00907000e00d0004d700000900a01903002f00000034c00300301800501700003a00d03201800d00b00034b00000000d000b2b00800800d00035500a00a00d00003f00500501a000af300d04700d0001cd01a7db00200700c02000057a01319501300b00004101835c01300b00003d0176da01300b0003f30163b201300b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_2 : ¬ FormulaSat F_2 :=
  checkW2_sound F_2 c_K_2 12 c_Sw_2 (by decide +kernel)

theorem sub_eq_2 (i : Fin 4) :
    (fun x : Fin 3 → Bool => LinkN.rowFun 4 f_2 (tableIndex (insertBit i true x))) = f_maj3 := by
  funext x
  revert i x
  decide +kernel

theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨4, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_3 (insertBit ⟨4, by omega⟩ false x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨5, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_3_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨5, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t :=
  size_of_unsat_th4 f_2 true
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (fun i => ⟨fun _ => false, fun _ => true, by revert i; decide⟩)
    (fun i => by rw [sub_eq_2 i]; exact lower_maj3)
    unsat_2
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨4, by omega⟩ false
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (7 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 7 ≤ t := lower_2
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_3 ⟨4, by omega⟩ false
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (7 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_4_eq]; exact lower_4)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨5, by omega⟩
    ⟨(fun k : Fin 5 => (19 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (7 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)

end PEqualNP.Outside.V_meta_77979__k10.Helpers

theorem PEqualNP.Outside.V_meta_77979__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027640609237120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16918027640609237120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77979__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_77979__k10.Helpers.lower_0⟩
