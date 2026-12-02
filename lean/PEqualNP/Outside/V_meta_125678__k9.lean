import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125678__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (10358278627811917568 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3220846576 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (48668 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (28 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (190 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [8, 13]⟩], 14⟩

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
0x1ba002e60000002e461b8802e00000002ded0b700000000033eda00000019c00b60019a00005ac0000000000000005a8000030000760000000002a00032d3680059c0166b2d90008743000008500002c6000017c00000000000000000001620a0010800b0802c0000057c440000002bc0000000015d098019800ae56c015a005640000000000000005600018ab8000156000000000000e8015500000000000000bd540054ea400000019751000000000000847200a820d048100328000000000000000080ba00003240000000029e0000000014e001719000000029b4ca5d280149a451c0080a3514005b005100143a1000007f63800fd41000000000000000140004fc013e000000000004f40000000000000004f2773a000000000004e40000000018d38000026e00004d80000004d40000004d2673200002621b001f660000000000003e168012f2c8025c00000018a7b004b4012c00000012b004a871291b80250000049c01262c49648000000000c40030c25232bc88012100000007a0000000000048000006105e3ec160158aa790047800548e8da38bf000017c785ec6e34bc0000176005d4663117002e62cb88aadc6a53004500077898016c52002d6242988c421e51000000000870000000000021ab41a2cd64b10000000b08642c00000042a12af0000000765700001088387ca0ad0000000005613c010682aaceaaa820000000002a40103541389a740040a0300003fd4e4c00000e6fe0012ce4a600001fa4a000014a4900000000000291f8fb388443416028100606010041a0b,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dbed0000000000000000ec80000000000000fa000000000000000000ec00001d70000146f9eb3e145d500003a81e0074dee0000000e06f3700001d27b284000000003a2f5000000000000000000e873f9dcde672c00000072b9200007238e00e371401c4000000000000000048369b0d6a0239188a6a003d38600e1704000000000009f4f27538f3e00037e000000000000026d3499793c530f04bbbc3aee221a77ced0cef779bb4b04375b9dc00001b7db6d76800006cc50091380001b20401c2a00006c761afd7000000000001d800000000000d680001ac0000001ab0000001aa0000352000000001a8d38000000d30034a00d200347a20000001a1006800000219a03800000033f9e003acceea00000019d00001d2957400000e700001cc00000004c0f728000000000000025210cc0000ce0000000070280000000033694cd0000000120000032189040000cc80330004988c8000cbb912400718012396713840066006540194c9e480090c88032065478007e301780000007037c0000c7991bc00c70f8c78d1e8f0018c0000000000000000006e801b88e6d800002e00003160046e2b120000368000000001b3886c35f0e00000030d85c260dac2d6a8030400c0e02fe8c458000000005f80000001891400000000000005f40000be002f6d400000017a448000000000000088bc8000000000b05600005e1a77700002ec000034aead1,
0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bdddee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 9 c_Kw_3

def c_Sw_3 : List Nat := [
0x1136002652094563548081500e4d4b584818a5bc528970012a00400540a8245690000a3e8388cf06c038d20482d4158049a20025ec3387c0544140392700c10c758000dc464018c01463e82b00934448c209a30025ec180c03400280a03a1f601c148ff00c10c0006e2328047e0152664c8988002b8d547d8051f8124b68001642c102a0701228c0097b0603002f8a33400381b0600942680a807132260219a40001b88c8b11f4014518fb1f4000592ab1fe014809001fe000592b824e0549d93a272000ae36220a0080406820a1842e03c024034d10ee3a24f87a87d0fc0d8071a41404f49f8002fe0acd184740a464349210025ec4a12b34a024909a20001b88b9200025ec3312d34c038939a40001b88a91f0025ec4991f342024901a20001b889947000254310c3064688168c100865c7c0bf0aa1503c02334000015a00098bb97986f28c064a494828e5180018041ee10ad00012a2385b02d1640012284c4983d48700012a1888702d1620012284c4903ccab80012a3782882d1600012284c4943c47b0f401e3b0361590203b4001c4234670cf19a3443bc0189613e1a4e11c13805640004c3361c03819d39c734e61cb394778e8159000718771b52b2000d28ed368564000fb12c6ccac8000962542a823340010cb89603810ce90f60025ec211731d6034ad07033a3bc770ed01e254ab963344002769590a808cd000432e258e49c738a7787b1630025ec7516234c094af9a40013b4df9570461e00219712c720e31c4386778d00012f6668ab9a101a564d10009da6f4b18ed0e0674778ee2ca590b180f12a00276bc82e66b8b98004ea3ac759730009ccd31ac2e6001389a53545cc0026e3486a0b98004d868cd31730009a8d11a42e6001349a13425cc002673406e4ef000392674dc1de00047ccb9b73bc0003697b35e7780040a2e66acb99b001e680d38eb33a6d8d699736468cbd9b112a6e8d29a9344002879de,
0x11281942f0e834a1bc4106e2a21742c86634c1b4a694e0f224cd08f5016108758012f60381b87e3483b81c0000dc3d926a503468a81b12b02602c440a713c0644e89c1364b4419012325681380f01a06c108243462187492e2ea298d305e1ce4b0b913802a01c788f034a48c028fa200158049a206c038129a40025ec3387c05649c0505f1fe0187e0140863000219739e7787712023e51c758000dc4683f07e2fe0780c94a1e4008568d515c358a09821741942d0d717a2440608c1f244c018960de2085a85105c3d41c0b602404c968f404c020078ef0163b80011a950e15dfbc379092d048af41a56d2824e1ec3508c80203c6005584e2fa0006b0d44548991402711823c5c0472b24684083c1182001005c232000140d670a92526a524a03d86a02a3468ac5b00312c2d84786e00025448132000935280f6338118780f82340003689531a1401e000492669ce0f111800c4b03507e0d02902f0004c4100c803e3e44a892072230061070000a06b385492935290f61a80a8d1a2b44e46401896234464000f61f03c17d1320062583786e1021b4400001ece84cf0f809a4c4318b408e5640024934689c7c8f9018230b390710632c000281ace15dfbc3790350151c51e84b44192b0263b84404d0580780100801e3e4908002352a1e1a094a42bd0695b1ec350158ef1de1a83589f2b23d00011a994710d112d0062587b86f1041b8a606d29616c7a838000935290f605688d151a325600c4b0472b20d4110340a463c0009507c00126a521ec68dd004c1ea1f83e9d81ea0025420915e56c6a02b1a23e43f85a1403e4004a815e8346a02b19e4840101e0581d0308f92420301308c2b409c1c83f20e0202e03c20203c1b00e0700f8098253480004a8220a602c0d87c1d6040768460c60a02b009024034d10ee08a110349590300008ca0f0d22bc7b9230042a82788b1525f0000d645689c6a02520e2781610703209c4e89c,
0x10001b8d1a445fa1241a89a02a01c629372dc0140307114a33c004a801000d0480e01417c7f8b31b40501582a20a01c9380603014c1100b0843ac0009507c0e0080ed08c0c80b831340114220692b204c728012f60381b87e3483b81a8000dc8a81a00a1420501d0fb00e0a47f8060300cc6e0004883dc268320002444a99322c0bc2903206805c189a00bc3a0d28590cc02c210eb06c218751a60263940097b01c0dc3f1a41dc0003722a1ec0d432917006258799591760004a89007c2043e0bd0009112722e4a0949268f6344bec1a005094180a78721a0540c9118096348a980a0280ac1510500e49c030ec2a80fc1a80312c0d0178101da548ca88007c4685d80049c9412924d1ec6897d8f83381f0080ed0d81ac3509f2b24c8002501e03d8d12fa0640082684c0e621c8f0233400301308c0101580e0f8252398d20c2064688928e43460008d86f0c232c611d300865c61832344184ae0ee0aa150119a00001bc892490e8488ad81d0646880006f77e4643088d0b67700101e0581d03084e11415c209a302e1000b06e0101b40e03701c6900d01b0160888d80312c20c758110fc0c8049a23403b8000e32641f04a8001ec3e0780460d22204685b3ba0080f02c0e81842708a0ae104d1817080058370080da0701b80e3480680d80b0440d4758110fc0c8049a23403b8000f80d21247a8830000b8288950442f81d85000092525a521e2208018961e65648d01304a6905a82e042090d18ee00025448132086000348f64a03e07807c0062588783b024034d103405e04c129a41dc000348f61f03c0238430062581a83f068148178002620806401f086254490390008ad13a3149a9487b1a30de028ea0140743ec038291fe018dd8a7004134260731100006b2220561b8010af216428c480c31441c0405600132915a3044e0a83681904e2784e89c1360026502a1aa158478b808e5640024d3468ac7c8430062585d07a,
0x10025ec170ee01c00037231056220218001ec1a4780f80540407686c0d61a8ac8003346887c82200a128300c60e4340a19830ea1e84a1a5096348051760fe0ac1510500e49c031bc032510c387d2805f8ad0273102bc0104f1160d00d0671d6030130d806c15837008038058181a0044164331a60fc0003706b05c0303710302c0c0d002603834c540791266843f08b1580d00006e0d633c1100312c4300b0300fc038590b11603700b831340004bd8221dc0003704d058220070b40220243f05105c084121a307618c0900d3443b80006e09a1a41100500c078520cc05018c0900d3441246707605c084121a30025ec188170646807700a1420b00a018070000370f701c3180718109e0641394230a6f8010753081e87385e0ca2e4b887200a0180f04b1a22f0488861d21646c03634c694540d32785e83c9992b062c869692680540382f0ec0b810824346088509a101809883834022024d10560dc0200781802c1000097b06205c1902c1dc6803f0000dc3dc01838004424840001ac350672d806c124b613600a0184c8f10012a0042060065641780500c260780970012a0041570440540389a132260004a80102c40f00b1240e40009503c0407684608a110ac87003606836834022024d106e01003c0c0160801f8758012f60c40b8223403b80006e1ee1301600a0be3fc598da0280ac1510500e49c030180a60d40009503c0407684608a110ac8700001b87b84c488088250601464401d81201a448c70210480280a02b0544140392700c060298360da0dc0880934415c209a30fc4043411405e04c129a40025ec110ee068000370f734611c0f0020100703f01e0580d05584e11400037227452350158370160fc1c81b0343ac7700023668c238695fa8c41b012078170cd8110da0d00d0671d61b80406802c0c0d007e3443b80006e34611c358220da0d00d01b022024d10012f6108058221dc3ac3f06e0101a02d88d,
0x103e2245502c0380380b01b03405c09800056e90698081780200480041802c021970f602c0b0580ee0240881b03405c002fa0100d81310616e238048ac1a8080320231b21747100004e2547002c0100017d2510160140a1da0061c4b80b711c3f4ba0b93283286a8ad188038050240740a81482506636c638870980080585a28a35c570d60ba3880602b1180982b0070401901181f07a070648df0020b01080004e2547007b00865c0b0580ee0440d81a02e024002fa0540200c8081e46fc038000545e0bf0d301604076822030034058003440b0230272b2024001a10441603b8220120440219714404c0b01b03405c0004d04e09c038003020200400700035c1302600e0001482b1f6018003550543fc0a00055609493814000ae00780f0060026580700e00c0015d00c018018001660500a00300001c120452b20240019f030110ac809000674068692b20240019b0160600480095200c068030003d80499823a1b4de91532008c888dd0383dcb416625e0480e80432e2880b01b03405c098ee0160007c803006258870232ae08411132038024000f61f0034b01282c23b80e80432e4a8068160360680b813000934118840b0044428e31dc074021971440580d81a02e04c002fb09a0886e8500383d8108010003c40495d2485787701d00865c9300902c06c0d017026001258012aa2fcab0ee03a010cb8c10020580d81a02e04c002440421d0098170009240e0550020008b81b0a8004001150341e00080022605c3081300046c0b19f1d604c0031e024678d3013000c700899c34a04c0031a01c398d2013000c64068e434604c0031701208cd0013000c400081706a76c1b85708268c5f00012a0ec2802a01c02c1601201a1000b06e0101b40e034056044049a20fc6800097b05c3b80006e026040768470d81ac351590e0000260f90160a84101201a084121a30441c01606f068044049a2026094d200b0360683f0eb,
0x99600000c008000004c0090020009480191c006024002fd000010cb81600006c0d0170004700117801e0080020f006754010130004640000a04800c000000100081d02a04a008000050060a41280200000c00033000024002000040b410801000bb80000004e2540380008c0041982904a028120cc1480140a01e006008068280c436c638870160300402b118098030200c808c0f83d0383246f8010580840480009201c26007000b34058ce0921d86f001012028010241a212c058000922b40684819a0a03101c0120140a0fe14c5dc058000920240100204c01826873000341668070ac01c040001aa0183702600c0001580803e2248202828c04c1e81c00009c4a82d066408bc8080120841600005688c030cd0900a0c600004e2541e81f1122a41601c01225c0a8063ae758028143b21fc2d0a024200c0580d0000ac6a00803a210058851dc010cb87b1c2000138950c80806a04f0040202e8d906c098160230220580d81a02e04c0002b1a83380681d10802c428e11dc010cb8c4322328c307500009c4a83d]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_4 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def c_Kw_4 : List Nat := [
0x1000000000000000000a03a9c33a5c2000007042a000000000000000000000009f2f4003a00070000001652f1bf00128001640009e58c00041be1a8000000049c84000001a4000000000000000000000f0000000126001bd6f000001bb4940000000000006e9b9001b8025b7000006d9b500000000006d000000000000000000001b30356200000001b2585b1000320700039c00491b06bc00000085815f00123001ae6b5ac0015e6ac00000682ece600041394670006620daa000006a4000000000000000561955d275a82715c0000000000000000000000064489a73909b56d2100120208002e855205a60004d2e4e30008018ce20015a47ce14795900040001586951d000000000000000690542691c188e00000000000001a3000b855cb746d56000991847f1f87d00060468531f05f001a2685a00015567d9e00000000000019d2d99c0000000000000df0000000098464000015454d52001510019b2d59a0000000000000002d01800031000171ec000000000000000000000000000000de000dd0c00025c005401f00199001186600000000000000009600117148004594f00025001972cd150a5964519565000000002c8223705164c501784c0000064913538db2c51200000000b02bc5d1e9110000000000001910014d000da00079170780fc160019000000000000000000110000d91dd0f63c3e0010e0018e1d8280e4ae00000530950f4ad360d7000000018d6318b000000007552d8a00000000006240000188000d64350c000000000000000000000010b4289400000000ac52874000004244b13c2400187354ab00149420d400000000000009341d060000000000001481cc4a0018634c72001856118351c130381e0180400c05030020040b,
0x1000000000000000840000000083e0e0020d8320b0020a000000000000000000000000000000000000000000000000000000000000000000000000000000000020941400000000000000000000000000000000000920000000000000000000033c00000ce000002a946410a9335810000033180514cb328005fe08324711240000144244480000081d7e818a85f40000000000000000006d438160480e02000000020180000001ff7f8007f5fc001fb7e8000000000000000270bc5b1c1421bcc831d41318c540d404fd3e0000000000000471b85a085024f4384f0230f000000000013b4e9014e4c430df94e1f8401f70b8a75f090068591b5f65eca67d5f47cc00001f27c5f07bc00001ee1181d4dc00000ff23c58294000017a7b4007b000000005e4007ac0000000001ea0000000000001e90000000000000007a000000000000079c0000000001e6795e400000001e3789e17800077dde3f8000013600000000c23f400305dd0001101c8e00000000000000000000001780008d0000005400000001148c3f0000000000000001dc76c570000009800000000dc4e3000000036000000003b11000050000000a04935000005dd76000004d1da5d4005d000000000002d0d48b5ccfb5c80000000001d9001d80008a0000010d715c0a43e83a75c000000000000000000013375800754f9000f8224343dcbf00088750f60003310800065d3748873d56f4c8864c400000005b8f47456d001d073dce0002c28d6c0000000000000000000000000734f34c16b3c8f15a8003c02b00000000007300000000001694bd2e72d2d728004b0ef3b800725c85a12b00085288000812a284be000001b06b3b40071c003b0004a400001673ac0000166719c57100000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084982348000000000000000000000000000000000000000000000000021134400000000000000000000000000000000000000000000000000d0]

noncomputable def c_K_4 : List Nat := unpack 10 c_Kw_4

def c_Sw_4 : List Nat := [
0x1208244bc9c609e174258133ba0002617e1f0914378d419e469cea0e2e83b43997d0760080e02006e088d00b823c498d50551461e0cf8631ee3605e04900815c800c3014290e199d3420f0428eb3c8238de9a92e41883f91215c00cbd0da1605d0880fa14e6f0ee1310024dc998003889142611a49093128a5274e4b476873004070100370445f40012d3966883585e340002652234545f9142262cc430978020381649e0470004b49611a0d61ec06845236598004ca4468a8bf2262f06809709300407010037044000e41670f81ac2f00099488d132242f25f48512e0040703689008e000968f00d6148069a30c237c004ca4468a8bf2266fe5980101c30050c480470005a87805301a1147011d2b05b0004ca46282404a2a708498020572905990317d0142909315303a238d0000950805068042ac6840205727241cb317d014290931520012a100a0d008558ac9a01d24140205720030c051c224c544004a84020110415733e074d09a033e000ae3623c8048d782605c6b83f8621c2000263991f2770131ae0246bc478032f40640004c1e03c87a19a33867a549bd0065e8bd81914a368581112e80049b93328c0012284c4a532cde01235e298478a50ce2e872800996e98a31463b8509022034048050920535c000e31bb3e06b8001a535e7bcd70001f65e8f71ae00012c9b84f026774029d226e3fc168ca19202ce681037878c1d1af28c770fc1f73ec294bd1e437a778004ed35c174099dd00a7489ba003fc7f1090c937a02ce681037678c1d1ae3bc002769bf3c804c259dd3f2014e91373fe7f4fd9fa424002769bd37a7acde8004e85e0bc1bd0009ccf19e937a001381e23d06f40026e3c279cde8004d8780f31bd0009a8ef9e337a001341de3c06f4002673ba7d109000392770f9a1200047ce91f2424000369cd3d88480040a37a778de97914a774f21783b87c4ef9d23da7a8e68fe2f47d4f11e13ca00287a12,
0x109c07c010470004a4788612be0709e0009948886a22b0485e0bd90c004430858001ac350692d52be0343f07d1085549580030089cbf22504a5380209213e258459e10e42788a84d3be1c45d9130867780597f24457cdd9cd022140ee94e0142903498411c20cc98570008047b1a009868d112441e32a0b00053a432cb0944368328b00c9370490eb9a8398620ba008072054009371f018cd91991425243202a218008850931dc688ce83d0005480e05e0f6148a880a1481a4c208e10664c2b92917a17cc10a524457cdd8004023d8d004c346889220f1950460a70053a40bc0a1e129c5f4120250167341b1df0004708c22a77cf083717400a7481781600c78cbe81e02802cba1b03726e8ec14c362398188f515a73422008084054009370660f4061bb3c20002611c1e20248c224454e81df9992a648406199376000261a34444717911844c688098b13ba069091bb0009108e99d00a7486d84f194580258133ba60000222230899df11c332014e905129c5f4120250167341b1df000461133be2381b8c000126e75044000098bc9ce2492a6008a189008e0006b1782f45f06a02b2a4118c0000994024bf8d52a2074a99522a2000ae355308048d78262826b80019c33c130d00f93060342286d0b2080be00023132a541c23403d8bf182008610c19820002c9559930167340307a3c610cc99de0001b88a97d12a158ef8053a432c81944194324001bc37c700e20094921bcba0002da740000285b60a9c2a3025c0347011d0005f8c0178708440610bc0923607b8032f4074470ce19a0102b9041226f4880fa166300f18d710a1dc5185525e42c6e88c3c20049b8f812a158ef8053a4664ba02635c5143192e1263f4bc04f0ba12c099dd1c21883f84c03e08c1d8020380801b82214c0002617e346914379792f200cbd0d81781247b8ac1ae214880fa166300f180126e3e04a8563be014e91030143ac941e411c2a802057,
0x1346518004a9456091172222521280f802038240238002520acab80d08a160861a30d800254a2b0488b91117828c02ce681001c0b0329e307406c4385407000cbd05a032314d703d3441303f80128c4dc4400c3000b43189a2c2069091900ce68cdd9de0012a4cf9993323fc004a999668c0197a0b4064629ae07021c2a01b0747781e9531340301b1df016640339cd020038160650025189b9a33c66ec004a933e68a651610c23c4af9740100e40a80026c5381403501a1142c20d07607c11821022774539613000b4ce9310fe0304409a004070360d019e00cbd05a032314a31ae0f22283280e02078c059900ce7341d01b064150ef1bb0012a4cf9a299411cd19661b604cee8dc1187842c1171f67808b0563be65016800952e9e6506f3200049b9d110a001cc04c5dc9146b8032f435c6b0001ec3e07a2ef2f63988a0bf3bc0c45f02719665016867016734048070302b0ee9772485c4c80032f4168d70190e05684d04834a150dd9e20012a4cf84d28c00cbd0771121c02400126e0b032888134048d78a611e5b4070100100500f1e1278064bd80701277406025048014e901a424058031e32fa77c059cd310650169463760025491a9966646b8180065e8621ae0904f0009370582087c89b0003d87c2444a0934ce96d0303589e8032f44089f1ae0003d87c2443364f0ae96d1c0000358520246bc47867174394ca02d3324f0004a9446468150281fc0342293b0440080e06c3503f8d18580012a51182a0505f09e00d08a4f01b8002fd328be0d33501ec500000d408c068450763f80017e4460a81417c19e68c0101c0d84047f04e0462800006b0a400254a232340a81406e2fa664de81507c0e4870330024dc004a9492934cd19e3381202612d25a509090b11522542b1df1ba230f08b318078ca80fd2f0014e904f0ba12c099dd000461d391a0de650029d2034848dd994086778be82409a77c001182341b834988,
0x12f6064bf0fe1906640386c3760025484d05a0842c1343100b40599014c68ce68093ba00254bbb0d800cbd17e1fc0646419931c4c8060363be2b47b01b0747780599014c68ce680900e4a4ee9bb11e00254a220b002cc80a639a0400702c10478c2200808426c0a80126e828068450b08301d81f0460080e06c1a033c7f1a30065e8378191884fcd70b1376784004a9444130478032f460c0c90227c4f4d701235e3f8479990012a42619c162048d78fe11e19c5d0e50012a5d30a61585ec0c9831746405319911e35c5c0a9162014e90db1f00b42785d09604cee9610012a4d18fe2f6064ee04c0ee28c428b10022a49b9700aa3fc6e88c3c2014e912d05a13c2e84b026774b080095268d118f80024dc7c0633405e4548581622542b1df2e4390e78742be0705306c25e3f8b50b318078c029d225a0b42785d09604cee9610012a4d1a234543fcb30ff1b8230f085822e3ecf01160ac77c004a90de88c8d92d0065e8540fe26c2980c8c80e01209680c04a090ef808028078029d2034848c782d02c018f197d3c2384cc86210c130cb807012774059cd34a6ec004a93461b8b08420c85842002c02a6f43c85c0684b40602504877c9e1992da064131ae01c0400401403c014e901a42463c1681600c78cbe9e125201c049dd016734d29bb0012a4d186e44465cde81507c1082e03401c040009371f21900401405e584f093c032098948210226b8038093ba6ec410e402e018f19990012a4d186b23663cbd8192962b00c0009529111104d2526a02c1011e457c0e1a30d80a8948009528891722b2c200cbd18f32e768eb1b33b67800c8c80e01209680c06c020221e13764803185109a77ccc88023e0a0219de2c26201680095268c3706934a0381604011a05c9482f116784a70451fe144269df0b00a0219de28c78cdd80095268c3491b092584038860984d0109dd376000d18692361251194603e08c1d8020381b01b822,
0x1456801011782ca2647780014a2883a1a820207c2506c2a80011122e456820bc2241a85845114a0002408606c0044e85282a2be2980022245c8acbc2241a8348aa00008e294950730005e11202419e4e8668600f8064010a60400dc1106c0002b4aca022f24e40205825a30c61019000020ab92f008160968c31840640e8572724bc3c1290981003201235e1b8d706513656c0502d1fe2bc0788e12800026247092bb9cc3a45f4e847b90719c1803e00214c0801b8220d855c408870ea2744b8040b04e80c9073880280788e05a594aa00048e1247ba00418820d1a2245c8acad93919a1803e00214c0801b8220d855c408870ea2748c0040b04e49c00f11c064002470923dd002083468891722b0065649780214c4202504e03e11c978004008211122e456809129782ae0340e046290164361570008211122e456809129780544bc9b12f2900010422245c8ad012252f00a86a157000294159571081f80022e44a0a8be94805457c531a82181b00681c000889159781a85f8be1362be298559c71e2264000a51081800020845c8ad01225054350bf92f03a15c9d139200064000081624b49d01903a15c5a99b3800102c10620a0a42d80a05a3fc5780f11c2500197a3061142e03e02a000262ee5f4670cf2f72523080c81d0ae550cf165008160a410738a0010600800a3fc0205828e418148492c800104a050063f88401f2a4298002004445e8be1780563e0770930042989d86c000294159a40008b91382a1a4350bd8b10065e81706e35c1703c800098be8781a108a114360003020700e06c00035c531360d8000148a530815c003551487902b8006c423cc9858000aac470a50320026586c11c0640015d0ae15c0c8001661605201900001c168210227740599014c734478a73465782c06c1fc1bcd70b105a0025481908426c0a8032f41bc0c8c427e6b8040443c20049b8321002c41681b074778dd8009521a447818,
0x10701040d80126e4f0dd8000981b835bbd344684829482541cc000a505442c0681c16205c031e30a20ec0f823042044ee8a736c1b00006b3443e0690d419ef08bf3154562087f90801403c4702d184084088171c4048d78550ca364178053a40690909620a218038093ba208161a70f20d0070100ee5c00b0063c65f40f0140106ecf096f20e0002606e0d6ef42493c2806b89e0004883e0cd8650246bc330651044f057800488e917d1a21f08348400a05a3fc180053a40690902f0aa058031e329e0781495725a03c471060246bc9e007012774dd8032f460cae0780001303706b730670cf0f21e8bd9d03194124141495725a2700502d1fe1980788e1c4218091af20a56c211291e801c049dd0682083282c01c040f19bb00013035bbd0929348381f0460ec010a60400dc1106c272190841b7098100830032f4098d7107036218211291e801c049dd1041941605c0f20d0070103c66ec0004c0d6ef424a4d3464143a16b2a82103000014a0ac1f8461f0184298b616e6fc390040b01c4b1982060018f186c03248c828661fe028168292ae4b40788e0001addeba41ec8891722b412800bc1392c038826019000131223981ec68c78a0120c1989c8ff0140b41495725a03c470000d6e907b22245c8ad04978406800828040b041882800160accab8742d657c530460540007c07d0fc2605282b07e608180060d8064928103c6000358f64448b915a092f080d001a041a4e43e8982ca3e08d91c0002941583f1de264c10301fe0280788e05a308b00d7170358031e30d8064da89c0c80002606b786e847b1a34448b878a082102443007c0320085302006e088361652c43480205825a03c471390008891722b410800018c219c1803e00214c0801b8220d85944e89703a15c840c201e2380c8004448b915a0840000c569392725944e9180008891722b410800018ad2b24202301f2100340e06d0b21b0b09570008211122e,
0x177abdd1111b1c0000a90a62b0474701510d82945e85f2d847800222402025072312fe420000f80fa1f84c0df0a62941583f2565588408106405cd101a4241d8738de0920102c0d224e25c0e85716a3a0ab92d0b64bc3a8032f4098d702708206cdd83e02a0c07f9071b8414009372782080788e00c78c0004c0dc1addeaf744446d0013919c064010a60403581106c26c00112a2b4448b8ad8ad2fc4206680214c0806b0220d84d8408320364e4b1871008160969380320742b99c382420518550d2290470210227747201700a7480d2120603fc0b0063c65f40f10720a0049b93c104050041bb3c24bc858000981b835bbd340930778902342d8010a60da1b06b0472903bc002254568891717e2f04d82c86c01a0709b0004565f9111782f83bc7c07d0fc2608e00014a0ac1f8ef13200115a0041a889172084065fc9c8531be4e4c103000c1b00c92502078c3c0000d6ef5159a05ec80106a2245ce91049080065e8131ae0f04185185520a09c1c0410360049b93c21001c048b8042014e901a4241400788e0227740b0063c65f40f0140106ecf08820001303706b77a9300490b0005485305e0f6148a886c14a2f42f80f11c3bc4c9012ae3a40022b012889041061ac410002221625f88080d0381b42c8200d8404000b12fc3488200214c820820190002c4bf0d21a84048081f0946a0360004445f8698d612835883000098910d1a017303c4840c2042044ee81700a7480d2123762580b0063c653c0f0292ae4b44188e0140b40006e0d68ad8c80401041c1495725a2580502d1fe0c00788e0a0044ee8053a40690902f02c018f197d03c050040f90c86ecf08000dc1ac239a345441432807012774c181235e4142a08006406cdd80126e4f00004c0dc1adde9a2104028168ff060018f18bb0e22e4191640920102c1041220648a9740348484120f004298688d019e1b0129df0180cc1e8080720540197a05c1b8d7027,
0x148e9247b19f0983100a8421360049b83210000cbd13f0305ec378c419a6b80024749a3d8cd19d192450730cb17e7780011b77a1bc5e8e62282fcef0cb00a748548bd0622f81c14435a328d60c935602ce680900e774608682ec2c00197a09035c3117b0de310d71bb2f00007b19a33a914669952465fc5f9de000ef43791917a40cca0e528a0ec9781d0ae3386680d03882d048040b041048a0e032008530d11a033c3600b39a024038373ba5dc921712984f40197a2824089f1ae376788001a21ec66c4114135c194002443360dc1b86c23a0011117904405c720661de014e901a4240c07f90720a2088581600c78cbe81e0280201c8220024dc9e1bb3c20002606e0d6ef4408040b0348938970ea124738de03a15c5a8e825e1d81980c04a090029d2034848108110602b8948620fe058031e32fa77c0502d05255c9680f11c250b704c27201c049dd0b600cbd02635c208138410366ec009372780f80a8000981b835bbd5ee0889483c0be2f4450401441d00014314a2845590120a1f84c0750065e8131ae04e1041f0150442044100e02078c4005406406cdd80126e4f00004c0dc1addeaf74444e41583f15c100451290780005282a2be298230f81c01842985b23a1b00004c4a011cce19e3468ad7b8f74445fcbe0d2202000a90a517a17c1515f14c5443600a05a1a45208311c00115a222fe5e0bd17c1a48047009e0e40102c0d31d42bc3b033018094120053a4069090e00a0044ee81600c5f4ef80a05a1a45208e0784a44504026c2048291d1ac038081e3100150190292ae4042d8032f4098d708204e1040d9bb0024dc9e03e02a0002606e0d6ef57ba222fc0880f823076008530200441b0002221a45e48e891032008530201ac088361361020c80b8063c64205a1350d05cca68ec1a85e00205812427c831050e22ec3a8032f4098d708204e1040d9bb0024dc9e03e02a0281686914820c471390001303706b,
0x13443c03b8032f40e02081b0747781e8330180d8ef9bb0001a47c0f61e811c1000d0381b42c8200d8000bf0d508a0102c104122064010a61a23406782e35c1b0228341a63a869066058000d11a10985f9028020929401d80d2902c41d8ed0e61b0010a6132334a701c00089513a2b2fc3511706039424c0121019a05c4680e068114f18002a42986f8610a61f84c0b910e0e000937110604360032f435c1e9531940b8d70821581a0609782b438c62008088784060363762949595619c144269df00046d23869344824bf832000548531550c214c5b0b71a21b00197a1ae0e0438a50560fc0b88d01c0b0330d2002328171ae1581a0609782406984d95c26e0c85c8c40180d8ef808088784dd9e3108180658040b0124738de03a15c5a8e82ae4b49780a0ee0b47f0280867780011b48e1a4d12092fe8146700710c0046502e35c2b0340c11c2188711370642e45d8711880301b1df010110f09340424200788e1d82a80205812427c3909e1683f0bc1dd3760008da470d26890497f40a0243b8040b02484f87213c34c750d21fc3387195321c3100603607e0ac000a501a070a40b10763b43980219a144269df05457c5321121a1b04c8280867780b88d01c0d02e0011121dc0404426e104139bb3c60bc459e100046d238693443d46b80a05a3fc00002418020690001e4354528a20e82845580044a8ad170d31322647880014a0340e14816211c010cd05457c5300044a89d158d445c820bc0d219c000b410914a288a500044e8b8120d119a49c4b81d0ae4e00c92f0140b4b10d200080c040af1961dc448032f41c02400049a3e07b19a338134650040b04b46a0aa2500286602d1d623c891760dc6b8002533423dc5601235e31c6314035c2b00024949a91cd11a018800cbd05a35c1dc44870090310091af19220800247492934d11a01ec2b0bd8ac0003d87c2ef1340e04380126e0c82a0032f4168629ae07a54c4d000,
0x10009412684c1e615cc186f0b4060a582e35c001112441f21507a09401e238008cc03a4dcb994d00091129a0e1ee144010a60941381186a0002947980a08c514b306c1b604cee8dc1187848b8fb3c04582b1df3343f4bc0002361bc2200214c630c598a0003516d00a0065e81383817c0f4ea80126e2144d1910140012323048a921290481ec0c8c186f0b45d4171ae0065e86d0b0222001290f65f8028171ae3062e8339332ea00cbd00a1ea5bc6d0b0222764002464949312904905a55cc29be31a3a43c01d224001782f65f83dc050040b04b46a0aa250028168eb11e0010700803a4302c86c1081f41104728c074380752402002a0320aa0bc459e123e0a0219de0c6144269df0fc06cdd80b17a7340011b0d4ef42080014a0ac1f8d208203c4702a2be298230f808815c36136044264002254568891717a08e0085306d0d824023948000894bc22e1a45e8be8571c00882905f0008ad110d22fe5e9008441062381b0004568891700308255c9680f11c0a4610004448ad172000060d80702c0802340b9e33760008d8693461251781d03a15c4b918000559ab8260140b4348a4106238000084020801d8710b60e4040443c21d81980c06c77cdd82004c6b8138410024dc002470d268c260480e04347b0032f481c6407009000123a25334670cf1a009a1d40197a04c6b83a8270820f80a8390024dc00247492934d1a020901303883b17227071800742e6dce9a10640102c09213e1c84f0711760c8002034128141d81d0ae37873849008160658b51d055c9680a05a3f89780041280d028080642340703b1fc38ca98170c00a0219de05e22c1909c084054008f615a4dc198c40180d8040443c26ec6890f0a2134ef83d0d81dcf180023691c349a20fc05c300280867782884d05e22c1909c0840f8c086c11a0381a0790021c0648820065e89b82005c6b8560681825e06200c06c77c040443c235cdd9e300046d23869,
0x103001c049dd3760003584d446890041c22fc0a09d86c01a0708d8f00f859c010a608a354b4873254000152242fc8a8138210403301e00009abbc7b8170420bc089dd0540008d8151343302a01800e024ee9bb0ce0d4140152600281f0510b23b00e84702e018f19de0540008da2205e02c221cd074104ef0002361a81500014a4b08d0b11ac1144207d01a070a40220008881517e44a8b80a80126e3d45683902a00cbd02a2da1c42b80e0201c01885400e024ee8080280bc3a15f14c1a09800a07c1640b8063c60a01a9e1016110e683a0da080ef1bb00046d1100808e3481495725a2707c866114048d79050024dc1a05c01c040f19bb18a408d70000dc0203584c454934ce0f50544303603e05408823800444b51172254561d08606c05457c530682600281f05904411c8280126e74c8f82806a0c4091af0dc0601e007012774dd8c718c500d701700c78c0584439a0e8369de00046d112001ee1c44d03c030001002464883e0268701340f02a01800e024ee84137619c0011b444801de86d0002945107402e018f18a11560a01a80b0887341d1de00046c150d37781a0408440820008d84c77a19c0205830c350550005700740788e210074002314445fd070510302682886826a564970d60a801c049bb1020d4140a11560000f84a0e02947980a07c084089dd3bc02c221cd1f82d0bc0002368c02c8f80405442c86d044118360450008886a83e2200f80e02225c29405067042044ee80b0887347e0b42f00008da301a43503800214c1381181f000888690d405619c498ee3001400788e03a0301e8310ae038081e30100501782a2be7840d212004298a48a10500d440818134144341352b24b82a02102201c049dd3767780584439a3f05a1780002947980a00046d180d21a85fc1503e0024dc1a05c0664380197a07c001280f81ec131230f24920f4009371ea2b41983d000131232491e20f8009370681e41c83e,
0x102612c90888080228009370682bc091af0dc31c631ae07a0c40d05701c040f1808028078f080c04a090ef86500e024ee9bb01a0280006b22683401954044180228d600088915a2745c5f80100214c1146a8f22125a0908883127380181c20a04c0885b0ec0cc5703d0ae030128243be100451290c41fc1c808028078029d21640c41a81a3bc0600788e02e5b80b07a00c784070103c60049b88609801cdd8a70d8578049dd02a034050000d688c0e9871e45485311c0c214c5b0b70002941583f0d64640022345680104a0541a8b8bf81c13a0989791306a068ef0d2060018f18000d60208c8180ae0200a01e3c20f40701001a2500500c04a090029d21640c41a81a3bc054280113ba0583d0063c677cdd8000d6bb9008173061bc2d02e35c000260f901a0340e0520f61785000014a1a80d84500088c1517e0060340e0520f6178500001502943501b08a0842a0032f405c0c0270702f81881a0900dc038093ba6ec0006b09a028a38bc16e4b087932018094121df2ae3a4930f301436444808028078029d21640d4ef0150a00440b07a00c78cf091e1d8074101191400005286a0361185406c0a800cbd01703009c1c0be0620682403700e024ee9bb0001ac2697f0420085304a09c08c000d459a06c1405421a3d80d89a02e06003809376204098113ba00035bbd0340085304a09c08c350211505442f05f3041b00c92205c6b887932018094121df1b22240401403c014e901a4240542800f11c0583d0063c67844d0cc05406003809376204098113ba00035bbd4468901400214c354b49093920005293a0000a9120d42f0899150240423484e82625e48c928103c60a0108a81340f00c0070126ec40813022774100000d6ef511a240100a8010a608c1b02504e046280000a50d64640002a4468910017f0420085304a09c08c3500014a084540d91120200a09605255c968d2060018f197c0320b8d70453c22681e020,
0x107800c000004000085c002014001110081f4020028005f40244280400a001770032620100280073000819011006010068090040007b0000000180100008c014ae8050140011880305a044018070120002480200403c001a2014028078004a60240480f0009400400801e0012680700e03c0024b00600c0780048e0440980f0001340300601e0012480d33a03c002440080100680023803c0e00d000e9c028200240140011901a0340981101e000d111d0046500a802000e9c8c01c2a42980017a2f03501597c03454436000012354bf8192f20080004c2fc914d1979030680360002f05f911a2a44c05cd08190000110095641a058cf81900001100a082ae050548020001348e813206008000092320485386c02a000e20f8344044a12120007148e80f200064001571620386181900055c5780c0d229047000402014059500160012991d0142cc050004a0474048dd0120012691d010660040004964740389500e0012491d00c6580300048e474019920060010011900a014e901501e03806000230470020040b0000580ac15c0040093700013024046000000528000540901301009e00c0011701e1740180022a0382580300044c060fd2f00080031f016300f1802000c700508c3c2008003190123ecf0002000c5c040563be0080031500e2fcef002000c4c030133ba008003100060ec898433bc258459e122a134ef98802a02ce68080001b80107213c1d81980c04a090ef8040b02484f90620a04c009371e8048d786e18e318d709a02e1940380901a0280e8d31d400c029d21640c4dd8350347780a8500227740b07a00c78c100020001ac0403603a190210400580049b8390b60a4ab92d0246bc370c718c6b81e85701c0400401403c7840602504877c328070127740680a1a400c029d21640c4dd8350347780a81802c1e8031e301e2380006b4000087710a2020e45b0b70ec0cc0001f0360f85282b07e0080e905,
0x408000004010000000340180280100e000158000d40000400004a00878002006000138040a40100017d00e1ec020002f60182f0040005e40281b002001668000a6038000006fc0082f802000001bb00403202c000001aa0040b81800c010050080060040017e00018c0000a00089c008f700e0340280073a0006c001000001790070aa0240500045600c5e0030160010200114600403805000e8404849012001578030f0038000005ec0040080c006000560090280240100f0008200700e01e0005880c01803c000af00605804802006000ab00f0400080000801602c0100000a0245700900000106003]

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
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_4 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_4
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨3, by omega⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_125678__k9.Helpers

theorem PEqualNP.Outside.V_meta_125678__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10358278627811917568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10358278627811917568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125678__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_125678__k9.Helpers.lower_0⟩
