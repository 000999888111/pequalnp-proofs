import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125988__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (3617008641637687808 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (572663072 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (8784 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (37 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (858989856 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (13093 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 3 → Bool) : Bool := (37 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [13, 14]⟩], 15⟩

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
0x1bd66d0000046d7f9b2f400000bce6b000001404f311d8854008521375c00100309a8ee9a59f4d534bc8003b4ec8497e56dd6bc400002f0bbc00002ee0021129496569d546aed752ec2d10556668841d3bac0099e66baae90026500000562640020f0020e002e81e46e4657d55d335f1d21b46c4115621c7830c007457b741cf8340098c0000000002e74619e45d3240c004c60c6760b73800000000000000000b980000000b94007355598a0ab90007326172c8e55000b8ee2b84000000000000b8000b7c00b7addb700000000002db98000b6800b665fb6000b5ed6b54000007705d30126d4b4c000000000000002d26700082400000000000000000218001ac1266c1b8217a002d1000000004e10ca40e6d0b3eceb3400728000025e4bc005e40000000b32cbb2800308003ac4d9745fb2607b22c7b180000048080a30fd7866a5c81a050000016c0011c113a85796e5a0000096400961c9458953a5023a19954c00000000000095c00002560000045655178e71d9141d5521d000b15513044c250e6235012140000204b11c8b0ec24b95080c005dc005d97500202804b3b0400b00a22102b158a11743e4b400356540bca01a92c27ce54014f94e001cd135d0d43fc00002520000094650002bf539ff390d34acfe71c0093d98279972c94d1a400af8000024eaf5fe9340065abc7f5fcaed4c002ba7197338cfd1884b3f195650fb348834491138a4c714003e97234400000000024bae4004a800118e117000ae24a4a4822040000000002b7ad8000000000110ad54b926b4184603e6487eeb3529715c2b2ac6b0abc000000064eae201c40e1fa5bcb10c800ab647ab000aad0f91aaa70dc25baa9916447e5f8230150a8f80dc2e030080841909c0202c0e,
0x1cf000000000033bceb39ce000630000013f5a9b70000000337cd800a55e8a5000000ae000008b400000002f90c000bd000003d8ce62c00000008b000001696db35000006d400001e700000001b43340033000000dd32d8a000005a000000ca00000000ad1f6932f000a48ac0f4ab3250b00000cd000a45e600333000228ac00428aa1f2900f0bb00029001b324c41370ba2e40036c00003324fa8fcc730248000032f4f567cb9e54932d0b4002e0a914c7b228670d523001b2224716245214522791b1a3988128a836987a368ca2c00a2b2c0032b000664250878cf526cf4364f3598b73216531cc63c9863632aa268800329ca22ac9f2659229a1f25615b0c9323a18f129d8435c654f2852447a4842526845221af8a120068f0001e2002843bd836b800c880000000c8400c8000c7c59c79ad89e2641e2547d636b07058a834ee24a09e15871d0000000000c7000000004e800000000031b00000c6960111067822388b196adaa6a42357c6f887180031704c58c58b600000c571400000001a8000000000000000000288813900313c48000000069c24a0400c47100030fa027fc380000000000000000047a7e00000000000027dc35df0b1820030c9f0009ee7a00009070c5000000000035800475a677800c2c00774009e5a57700087c000000000000000000000000000690a6c29a3c2678c2277c1c00c1800265db76b050000000000c10000000057800c0c0000000000000000000000c095d9d9a2000000000000000000002621e605d9c040000000c02ff0000068464571809d674bfafd8761c86c0025c90472fc4e0009ce72bec00bea7100000000000021a000000ec3a86537002189c2179bc0023c632d616680004d8009b800be6f8bdef600000,
0x1000000000000000000000000000000000000000000000000000000000000e1b85000000000000000000000000000000000000000000000000000000000000000000038400000000000000000000e0c00e0b81e0000dfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bf7d77e000000000000000000000000000000000000000000000000008ff7d00000000000000000000df0000000000000000000000000000dec00000000000000000002a6deb79000000037800000ddc0000000000000000000000000000000000000000000000000000000000000000000dd8000000000000dd5f4000000000000000000000000000374000007cc000000000000000000037300000dc8000009d37d923787f22c9c52548dc400000d06f9f27c5bd6f0005b1bb2c147519ba8fb705156b300bf000000036f8f400dbb6d0036c1c9288f0000000000000000000007e49ea5a936bdab69da367a8f66a8aa10000000365d900000363d8800d87600035f000000000000000000007c23b7bf5ea835d645908ea398e1ee8de36a7e9e8d75cd6f5ad640000000000000001463d4450d0e0c4340d8427b5426398d6e5ec0000000000001eba769ca6d41d6234437577a800000000029ad5b558cf54a66988c9e909a9707a3116855d4ccf151260600a6e140074f72bf528c00407f51d434f00000d3b4dd334b00000d281600c078be2e0cc0d0040f0034949468014060000004348d1c00000000000000000a5b46000000000000000d14000000000000d10000034300000d0800d04000000000000d000000000000000033f000000033e0033d,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038700000000000000000000000000000000000000000016d706437dc000000000000000007da42702a8a9c0000000000000000000000000000000000000382419000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x1bd40214928c00aabc068b5628c4da58675c0010005ea010a6157020560abd570001c0dc1700f75c4b8570000371121a583666e33cde9f13e06f0dd8002ec9212124c49491123099694099178700b459d9c86608e32d9d07d70ea5c0007479ef40bbb49016008a18332220905f8be0022647a119120558006325aab71691fa3f87fda380b0045081a9412200905f00113261106890264003192d55acb48fd1fd5d40907080b0044342098d3700044c8f43a661575000c64b6d6e2d23f6bc00a0ec422568eaaf00008114cabd920d18131466668bc3d87410a2b59f0660b811c65b3a0fae1d4b8002ee52da282628a7dd17966164304da33b0cc0f4238cb6741f5c3a970005dca4b4404c2711787b0e621456b3e170210268bc67a1f5c3a970005dca3b4300633838a3a68422d4b34019ecccfbb381381f5c3a97000930bba2868200c0f1250e27b9a10004985d1142256800b518b5c46ea79adb596b0d080007443ece01309c45e2a53788515acf844a1308e32d9d07d70ea5c00177446ccc1309c45e4f1350c1368cec44a1208e32d9d07d70ea5c001774427dcfbb3824ca9151b6a6d2da1c3b6b68400127297698d080022b52cd2da10002a68c5a53420001cd1783666e8c41281d0b281465b3a3786ec0c33527cccd4a8ac4387dd9c2973d0a591801e0068bda0b406720032bb4206ccdd18aa16c8d89b038740832d9d1bb6800619a93e348a545621b6720032ba456822f0e483666e8c5503636c2d7daf38767a0619a93e3b6a545621a6720032ba436808c0fbb3852e7a14b27834876c0f00345e0032bcd8666d1999800652a554ab33000c9d9fb446660019233e686ccc0032367ad0599800642cf19fb33000c799db3e6660018eb3a676ccc0031a672d41c38004a2ce1a7b870005e59bb4e70e0004bb3568ee1c00520666cf4c080f03ccdd9e29566ad35a2b33692d01438326845849200345ed459d3396700033db87,
0x16840b518b12126230202553ca67c1183126a2490ca9004c8bd8882706ece0002f85fcc09822b0c64ab97b94601236d5c3010e8d30008a62e40647d31462c31c002b0c64ab94a2d35bab516d200098d2c790d20025100004e528b750004c252c580592a0ca530340b600231c0caee004003192d35bab682612a250c50059112203840012c2544a1d5aee002b540118e10c1dc611030107e16a28a512bb8d39921b0750138370018c8048db5bab7900b13116a58f7a3a684ce000074444891101516247bda108b52c3b50b9340a28581db3805a8c44f91313c140a88ba000ab97b946528c043a06f622098140841303d59ea2f0a44b04b8dc674a5c280ff0002557b9475a40a4061ea6e0a714da9a0018380490559c080021c23820accc8ca6740c411ace19acf5570595a45a54a80012a5c5881ea3500a4061ca11a54d8b007000524b80126140742416952ab4c1f0ca6740e066b3d0ac0004aa8b7e65cd878070007e8d40600860291188160678569800516ac3072b6578abc1330a3d40a40619c2747390628300e000941711dc02837800c1cad95e02a1fc099c73030141bc401614423e00916f000ac15b2af1feb4d852d3316a54de83666eb7cf89f06066f0d21bb3b6001244d82ed3484caf125e7746798b52a0026c0992eab7c4d82d4627b8c7b4228c4d0a2933372bc53400d00a3116b8671aaac002125000895458755bc3a5399bd2cece4004cb1325cd6d2321ee19d6fade6240800207f06ec44005ea0100154a2d91eeb692fa5e4f4b653e0001c0a35478036160619a8ca03ece83e0106720004c2d55a45d57102645e6c42880079c1d2532f75c20619a8ca07cce83e05667200158aae1305cd6e8010c8a100004e0a0eb642ad45ac02cb50bf17c0009612a3fc7f0fd1280a2b54181470018c900809252b507bad65aab50001b8876b5c102444867e0000e06c6ac1190f70ceb75882d76160800216e61e5b53d800,
0x1518ac16a84c250141668010482083c8fc0001394628a5a4b54261294ec1b46b0fc0280541800b004a251412a2966bce309a232834c21d31e80031928c5b8b59582d509a81c101c2382000700da6ca7c4100043847053ca5b196ce818a7f59a2f19e80d00ab642c8dd40e2b59f0001325c4dea7640e7c41b33710a2b59f1bd346a5d02a04196ce8e48bc67a000b9099602bf93b20715acf8f883666ed14deb003461ec3a02645e1982e1f05fe6f17f1c9178cf40c3351b825d4bb3a0001d0a58925f29dc351a219e2b59f000133354ba9bd3349dcde8ad67c0004ccd52e6c001312245e1ec3a1a34ee66856b3e0cc1710eb002ee32d9d1bd030cd55a0ac0c6cad9ca9700054026bcec64a2d6ae0e2085cca5ada00e000a48121c05880d10b67cc28242d307c6244bb1f36c4701e0e752ace81c18a130100460266321a51785067a1583e339030b68d029766aad00015009af3b1928b5ab83882173296bdd9580b0047006f9731a63f8248160e26010ea9709e2a00015009b8c96a94b0e30017c31f05a8c4170560f8ce43a0b2122570d9b3b0e6084528bd67c0616d1a0244cd54b8002a0f38a61731281d58c82d4626e8eb83e0d251909945424099178a809e1c4c001f19425c6e33a0a0b48318c961ece54b8002a0f3b1928b5aa5cc4aab40280543697c120004032ed004a243f3475d428416176122570f305e632ad00380059c4a1409300460c41c0cd494c7d311a7324820f3b3b5e05408a0211a80d016a3138e5e0da89b25a368ae9686784001434c12e3719d0981eacf50f29467e4709f2953545500181d1d22951601a23c6741383767cb48318c961ece54b80012a5cd4580951836c139dd5f202c689ae25452cd79c61340009628b5a4b716b12a09abb40a015026638006320a07e8fe1fe256a24098a6028055078c65daa24bd8640160084e8b118a93d958fb276d2c179b113e13c5408e6260e4848e65f222d4b190,
0x1118954f29f65881009a892432a410f2935e4ce1798983141099e81815a1a99f3353ce66d9fa976160907d2285762d8cba8921a508a18250004ad572b256cb7d6ea942eac3816a310965b0e016b0066dc8008405000095ab65fc8a03aaf31fe14188863158ce4528bd67ca5c1322f000ab94a0930e01d1790ff0a0c44318ac6722945eb3e52e0996e26d11cbc97991a42c85c1d22f5380606f33519a1099e8000a2ab9592d35aeb6d6ea942ea8a58582d4621f8dd0af28c514dc8000a2879112264408903aadc00e11487b1a0b641800106208ac95c0295b601c3005f352200b000020c4115bab104eb404b8a809e6240fb3a52e000ba8934521c56aacc1302484718a084cf54b8002ea24d148715b6a70038450be6a42da240148940002c054418822b15711a54d9ad2f415d7000d00a3116b867560010052203968ec348000580a8822002508912417055cf395edea004a2d0291c156258db01652aa5c001751268a438ae140813c5402645e48cba15c36622d4b1900580a8e28f01440d99b87d70e1794d0cc67642d9f2054089603e33912e6240c335194ce94b98f4728e11bb420001449594f130ac9faa5b0401fc1397921c474b69de01a014622d70ceac12cb0b0081652da06000fd5f9bf77fa5c54d1060b601c000600be77ca686502242d9f01866a3704b85252ece80500e3545511d80f302a89c398f6846385008358e14ca41720160087e06114c07c006320e226146051244490a7bf42e05d53fa991ee19d6e2db61c080020b00629fc005ea526020019ea052030f529c536a680060e0584156381866a3356633d198b1d9d8001305bd6501866a6d56533c216b419f0001305b58f8261388bc4405a2cece45c84d178cf43eb8752e00253cae2eeb34058021f4444880e1048b353b28640e20c270b70018c94628a452be4a787155cb71692d67a0bfcf581402a1b4be156264240058022e41842507900201800632,
0x10005d4952e112720c93afe908a5013b1e2f415d701ad1282ec8e1b602ca5416a312ec1306609b0e8084590911080a01480c2806ac0380037c490af081100581051cd3c0c780807c0c62b19c95c366cec528bd67ca5da78230627c41591801a3116b8671aaac00200f2705540a1d10d62183b97b0005d4952e112720c93afe908a5013aae6a0641a108b52c810cf9351249c455b3805a8c52b893118100cc152078470db01652aa5d790002eab8449afe528ab94987469e0b5188d406812c4d87404240042028000b4d7bafb602bf804ab60eac789391b1564541e0004944a98260e2e48095e87161c7a4af82901855130a0935401c000600be6a40060e04e411462b138c02c951c60004b09412a248ed15c28b4a2c795c0070c017cd4b0e326481681170520308b2093540296d9952c64094d80e000b1cdb9482e4298a6865512434a114304a000baad35aeb756a12b69c02cb98d31fc12400b2b032bb8002d35aeb742712c250b809534d0164a8a596338c194002d75ba4b09412a0a2cac9d8a6588c50006325a6b5d6e9285a8b80952da53802c010e35761943084a14c1a05b2c40201f19c84c198cec0890b67ca71022cc0001c44992ac645d514b1a0405b8d319621c474fda8506e09c06805188b5c338d55600100e082032004c1b1418ac695d8002558c969ad75bab69702d40a0b100580216234c248fb276c51621830004ab192d35bab69702d452a141d931a0401fc138b006208c06805188b5c338d55600100e0820320052a89d00013969ae05a8a54283b2252b10188233e2010158e2276ab80e072092001702d4252a4826a5506208c4e9f10080ac712ae01e4e03900b162314698491f64ed48255004000956325a6b5d6eada5c0b514a2bb1e43498a00118e000956325a6b756d2940a01314800d5b27a80793832c51c0592a0ca530340b60004a8962d75bab694a0514aa22d4b190684e180a01531c0b51896c,
0x12d6b356683f0c4d0493387000b69699775e2060da25c676cd4b484852a1f02b339000ab95eab32e6b614494821a508a1800c640b495abb004d355d83218e001702dd5b4b4c9412a5880340dad91c6194f519616c004638490e4ab80c882000b82f5008514b756d2d3252af80681b5b238c32b4f1f8298008490e4ab80c882576b6019183000b82f5008514b756d2d3254b514300b0042c46294b35e3f824b14064a18002e05bab696992a5ac4a15d87255c02158004038124009081a441c0c882000b81452dc528b4c94a9d00e001639492e0048dd800c1caf15b2af1fc0b0f8223606028b0800c1caf15b0fe058098dd8491a6ae0009083760657700206460c002e05b4b716992a5a84a0de00b57c184530fd0d02d80089a0001396d2dc254b509404a76a6ec1b33768ab7cd2a921cec651b34228c6f4f821c37886cdda1a3404884f01866a3704b82c0b8ce85e8a50421d14bb3e00052ca8075538061789dc34ad14ed3352d05746d12d6782f4528210e8a714bb3e000bf95b870296b81822994b0b60191b011cd380804c3cc57091a006760e41da570e822d4b0b41b62309b8aa1cea751a34267007c6533a06ccdc1c0cd67ac416531f4b03240c2f13b8695a29da66a2b03185013c09917a976720017f2b70e052d703045321d14e0651c6aed4e2c4000b4d6badd5a98c9702da254b600883a51e8b052a9767c001ec86f452254bab004ae061789dc34ad14ed3352d05746d12d6782f4528210e895d4bb3e000bf95b87049852d4cae16089e845a9612c2d06d88c26e2a87382645ea751a3426700017f2b70e052d4cae16081d12b82d46295c740e7330548002e1532539ee2796244d0cf1330a20b51892b13c3907f850000bdd4514e0e81bd1b88e1b60991784018022d4b19011463d1ca3846ed08002fe5b60b55b94f4bca607b8675b09793d1f10089e4005ea01000d46b4f00e91d6381e01e4e0d41492e05bc09350,
0x118e034028c45ae19c6aab0008071622cb000b816eada5a6a2d120200fe8900500e06e09d4822303c0500a830240344198350820c9568c701a014622d70ce35558004038b11658005c0b756d2d35160b1650d01dc028071bb1d861c598c6000b816d60e4060b01304d4460a40619c218dcdb60070004a1119f22604e8598f10023144e8231600500a8300660d42083259c0780e00009cb68948500120b0148dd44801c002c703c524b78120d647c008c513a08c5802006e09d1220a23c380b109536e034028c45ae19c6aab00080700a0150604806883306a1041900009cb756d2d3252a2c1602755a08c1882055a70d0f89d18ac580004e5bab68948094003794a224052b98a01316eadb4038003e66741387f59c078005ea0120b2349001be828100040381fc138d23c42c01882313a314008d80001396eada25214004c8c36e0342bae02f46b49c117448114622d70ce355580041ec0a40614000e00163881100581051cd3c065c0500e592aecc992029a195651ff3c63145b28921a508a180336e001702dd5b4b4c95acb2180a4061cb4404588122500e001638450b64180060e058ab95c28b052b240c0de66a3280fac96743302616332a0d99baf15b064c902db000b1c0500e4b26dd5d94d0ca65c5b28921a508a1ac658a72566b3b0018c96eada5a64ad5e84c514b2806ad922e890229ea4160a40614000e00163881100581051cd3c00215800401e06c0060e058ae15ba8a04e964038452180a4061174b2638c992022c4094d85b20c5343280a01cb40002c736eaeccb8b62e42994490d28450c006325bab696992b098a296a2c94167a806ad9010ac00200f270a08408290184588600708a16c8300a5a04094d9ac000b1da5800c64b756d2d3c1c800162ae5701315ba8a5a8a512c87c4b2ce40c1bd66ac400028a2e2b1915acb678b280016f58a6d16333b63e000b69c90302f0e4b3d66a6d564b3c198b159d800,
0x1438a5d9cac5392b34002da5a45c15cab794c1d0a814c2945397e02d4623907f8002a0530a514e79e8701b3371462f19e99a15acf9629c959a0016d1705725d84ca1b05a8c5a2343000540a614a29c5dd0d34a138bf10d17f61086d0e1a024494c0c3351ea2601415067a2f4528212280b5189ba15e518a29b952ecf8002dd5b4b49452b943c8811122444c1d5650cf0e2c240c33527c4705d89452a2f4528210ba8e06facb2d6b294bb3e0018c96eada5a44a501ab9578add142e637e5ac57800c644a501a280ea5356581819ecd47ab3d0f804038b041309a91c2d81bea5d1cb390018c96d2d225280d5ba280e8b281322f1242d0faa39116a58f6a3646ad099c000c644a501ab74501d17f14d4d4c49ae9ee53ed08000742a28e416a314808fc006322528a0a714a2985411c08b52c2d09b8ab2384f94a9351249b19895d2d0cf01322f46eb619c26a13a3c4598971b8ce9658981ea570f304c64498d9dad20c63240c0bc146cf59a87c020b296313921e1bc4080700007894b1608a16c2c0951b00042487255c021580040380500a8300482096203306a104190c7672a5c002e05bab6894a8a05a64045a9632063d1ca38684ce0002280e853d6c02d462228728285385ac590910000b5492f85fcbeca32280ea9a816a312a00a0dd0b415e4dc4794626a188a2a6a5200bcf217e000b816d2d2514a6416ab75acbf97daf728c8a5658c00800991782d4627bda112b13c39170800514add7f2f728c8a65306e0e8a400c33519a0e19e8cc0bc0d99b87d520e1d4bac5392b359d8005bab68b802d564adcba2ca04c271178a9074bf85c862682499c384d178cf41b337322b14e4acd000b756d17005a5d04ca90520b2c002dd5c0b6969ac4010ac0022be038891620005bab69702d3254a405802313a3c4008206e85e82bae039cdb81b8275203185986f10201c002ce03c1142d85812a6dd6501402a0c0900d10660d420832,
0x10f8bf036227002be88e90e0401fc1b82762c6b868ac45cc254db9470280556a00d00a3116b8671aaac00201c5940cc1a84106431d0db3952e001702dd5b44a584a385b037cf6b42116a58178ed2684ccf7b38472003192d2252ab9468987e41d18403666e0402b2c5392b34002d22ecab8b83f35f83310333b030cd58800051c260b8afa0aa1484b8dc6740991785105a8c51c89f13c39170ad20c63240c3350f8ce54b80055ca344c07494cfc8f79ef42c1881d34124ce1c002dd5b45dd0da1b37a0016d2b92ec2657307d138e1d4b8000ea5dd0b01866ac410b0ac6720016960e56caf016176994261409305024a01480c2808cc0060e526ad8160273b040cc81d03043e41480c2804c48f23300e001638e02c46ed849f003c2546c0140600cc1a84168c054190a7002090412c418e124392ae010ac00201c320001702dd5b44a5452ca052030e81cf3044c48f00a3c23b8681e90018394cab95780b07f9f0014584770d00245bcf8000c1caf0162b655ea3cf82d307c3299d05606ccdc080c9030cd45633958a725668005a5838b82bc058ad8bb0989948581322f15221456b3e1721345e33d0fae1d4b8000e92ba589773de2b442b040eac599f07d70ec0c31ae1256bf0f7b4251eb19842ca5f48581d13526e23c5a06205eb984a8d868c29c392ae010ac00201c0023185981402a0c0120825880cc1a84106431d4b8005c0b756d129514add848635c227981b4552e0016d2d22e0ae55bca60e852d47a901306280c33519a0e19e85105e18d81ac60fac00d1a8f1083018205d70ea5c002da5a4a295cab74532c43a14f6102614805105e18d818f567a0619a87c0200d99b87d5fce1d632c5392b359ca97000b696928a572add1487428cc04b928f04c8bc3da8f0012c43a3d9600c101b3370203241c0cd67a0610db35158ce5629c959a0016d2d22e0ae55bcca2ecc0c1b3370203241c0cd67a0610da1a66a2b031ae1,
0x15a6b80bb0987ea8ccea0e3288cad1ea1029a2543280040614569ae05aeb76469404c01b805029018500218606ae8cc03800248ac959905024ae40028a5604114a2b955e884050580b68847c000054ac15c8261feacc1480c33a898701ca0dc0280917021810c2fb562484140028a560a515caaf202ac821ab358e0030728c5604152380748eac8a49702de001453875720356c8e369e03c0d9471f8ae15c84a14c194002dd5a8a289505162c050e886b2aa2183b8c20880016a28a5a6ea95704d5aeae0390d3242194002dd258a64952e10a2310068c45ae19c6aab000803c0000800ca2d7580b104444880e10004b09528a756a1c130210e60b51885c07a8bc1e2790a07045082a000a65582e15eec05822d4298f454203666e058242c5392b34002bd2e05d970c003c07c0dd800c1cae54cab6578098161cd3a06087c8290185000380058e0242c0e02c4200b013123c734f02a90f0a107da66452931a32eb14e3f8058b11e23f479001048bb801032612b11438c6166001702dd5b44a815203572a6546a955a8b615bb1200e000922481f25c47700a0863e0e1000054ae546a95560ad15e02655201ca51290c017c2d8580148840002a572a555802671270806805188b5c338d55600100b92b3828e5651c2000b49573045ee0203a1ef55c4949b8ab04c8bc2808b52c0bc76934266b859c0005a4ab9822f70101d1e71c205a8c44f0e41fe000a814e298f3ce08930460c4102a9384704159ef0802607ab3d04c8bc2882d4628e44f0e45c2b48318c9030cd43e33952e0004c2ae7e40243a14e94cc217089f05eb60002d255cbdc3a14f59402c588f11fa3c87f0a71d8250008245dc00801809612b10638c616612c16a313902ec4d85c058400140005c0b756d12a5f0bf9821464060243a9b705a8c501b2549a9f9230da2ba5a19e04b1663c44e8231600a04c0f567a26c2e03d05825c6e33a6100acf8ad20c63240c335,
0x152a099178a809e96c4b8dc6740619aacc0fae1d4b800c641456a92855c260ba2df0e8c2c1b8272f27c40202b332a686633b216cf9758050b2b181b3370ac1f19cac5392b34002ae2ec5d049acc05a8c56c16c380908fb32b3426cd9d9a217acf80c3351b86019d071472008006320a2b54940982e81d11425b05a8c4b61c04847d8c9a3928018c5633914a2f44b98952e96cca9636561306633b02242d9f01866a3280fb3a004003190515aa4a169aae1305d56583704ebc8f88040561543d04f12e6240fb3a5d60140b9c14721411b863158ce54b82645eb30002d555c5d44994e0e88a4c999e0d20d01f96c15e0b51887e0b80f416073042003190515a6bdd80af82565383a94047012d2c80a044ae4829930501d0108a517ab2cb5b22006024520983141099ea9761655d071fc2c6af8ac9400983319d811216cf80c33519407c530fc230ce81b3370ac1b0aa94462ec7cbd86d466ac8120822421c9572c65d651c0281c58a725668004061455812964a4d88491314a2f59f297116a58f6935124bc91ab42470b606fa396700031912955c24d4a2b85fc8a03a3222d21201b33708cb14e4acd52a0619a87c672000b82d357a5d84c3f262e0990b22f1100fc2d16767232047b4124c1d8c5a950fae1d4b8005a6b80bbab25648cc002035601456a9705a6ab9702bd0525d8c99551a251005a3d3a264cb508617e1dc360be00080cfd051754abcb91181f8510059720c21285f17b0004b2422b00a2eb4ffad529c7fcad1d51d64498b8004067e828bb9578c7ca22115aa538ff95a3aa3ac002033f4a6428bb9578c5cbb8cb6740d99b8de58a725668005605c0289761328cc0c3352d21214a87c0ac0d99b81f466b1c0482262eb14e4acd67200101ab055c0a4b82d50a2b4d7017657a2615920e3f855ca232b29c78ccaadb0000245214002242d9f1630983319d81866a3299d03666e5dd629c959a00101ab0052410b8051,
0x100024dfdcd34568ad9e0007f0264b41686780004acd136a6d59e00012afe517b3467800049bf99a26d0da33b000fdc4c9e63cccec000957ed338d99b3676002670931983319d8007ec24c658cb674001fa0991b83719d00012b334650ca6740004abf53126259d000127335fa9672cece4003f313232464b39000fc84acca1582b19c80099424c3e07c672001f90932384714b8009b0c14d29a552e001824d943c8794b8009acc0cd19a352e0026a30114a2954b8006013544c09852e002692ff3b47694b8005fd34cae95d52e002682fd43ac054b80099cbecae15c52e0017d4cf12e25d4b800998be4e4a1d52e0017c4cd3406814b800994bdc3186352e00265af611622d4b0004448810f2284488981b03666eb14e4acd0005d8ba1702e40b416a31000528a814828c538a6018030cd4000981282481302645e0003a06e0e05ed47a5224223c64076316a55271650c42e4268bc67a0984e22f2f6b1ca434124ce1d199bd00183828ab0256abc4c9974421a43a87b4348e44e34505c1c02d1676727f88403a15221456b3e682499c3a3337a00028ab0256abc820990e25ecc80e52624780380058e380b12a920aaf594af766097515b3c3e07f88403a6081d56c80d00ad3c2bae000805c8090a0ec62d4a8a00cc11d0d23968a12d271655e22e0268bc67a0984e22f1100fc2d167672bf8bb8cb674d04933874a4aec05802006025929731a64855923337a65c5f17b0da00101851560b4d278af33cad01a03f5e60b51887e38e4b46d15d2d0400140981eab48318c90acce585a8b4a2820f3b3f5aa83c8203819acf5322652f06d59e03666ec400c3355981f5c3a97596298ff802006024b912058a7256697b0dac94002030a2ac16989832e0c4118931b62385b1970703344c0f567a7c40202b0aa1e9570173828e53c89f0a018c648566722a84b1e363edbc8680b00494127a8c1f63c02416906ccdd882c5392b348e13e,
0x105aa88178710065fc3e239292bac02995290003070512ecabd6912b2e824ef516f030a703f0b212225c660730422608582e06822c3e09b000145578930121d4a48072925c0b780020c411c39ca052728a98003bc760ee45f32e0a406260394234a986e014038092b90018395782c5146557594700a070410000a2eac9494d034885638751780b563069030a703f0b212225c660730422608582e06822c3e0260faaec019265c4534531ff0da65c048fa016651929112203841224f00080c28ab02c60dc139793e201015999534470658bc5d60142cac605aa881307d5763e8059942224407082424c0bd2d8035c4003070515aa4a1690980e8534100040fe4388ea0106e09c89aae02e3a00c09e4723907fae122a0f0d2a4e090a3ca429765c5f8b19950bc32c4b8cc2120e43294d0342f04c10b2f61444587c0018382892b55e24c3a22994c5cd510200081fc1391321c4750083104624d7580502e061002392a23002017b520769158385801444587c00024c3a22994c5cde9bd956ea5d4784836c0e0c502d6200030702c55e5d8ba0950fa1f5c3a97000260bb92624ce1c0024d2eea855238700092cbbaa0546e1c002492eea7db3b87000260baa4d53cd99c38004965d54b2a270e0012497552ad95c380048e5d54a2a170e00122975526a81c38004865d51d23a684001139513dc7b9a100044a54545a9f6840011095131e63da100044a53cf69ed6840003a22529a8d91b34200088ca6a3546ad080022129a9494f34200087ca6a34468d0800221296945ad3420001d0a4a2131662d4a8008002649f13e52a0004acd92d25a54a80012b004db1b652a00049c019b29399b33f000ff84ca33528cfc000959ae79cf3b3f000255ffa31526cfc000937ff35c568ad67c001fe8994588b19f00012b351fe0bd17acf8004d412642c85b3e000ff0498bc178cf4003fa1323d47ab3d000256698cd19acf4000957f6628c533d,
0x10fc400420283b43342e9fe2100844c0bd022b109024263e434018093c6058db02d620098a21260483e8781c547ab74b19ff00080c288982925c0fb2392d8818d29691302f408ac43c06d89002d620524006322ec5c96992b12aaf43a242030230201da19a8e4a7a0227a874da97b0760e4002d312ab718087429c5311496c022b100b1b62402f44c07d2d88e416b100018c8bb1725a64ac4a87429a525a704c1960445e2cc0005d9572d3256b504994406208c498403b4334f8804056154291c9194ab80b8e8078694b497b0760e56201636c0b5881200005d8b92d30e853514b0112a1f4bd83b0729a8290553800910331f0825c84a9595b203402b4f1302f4e89210e4ab80e1473b4334d2969208560cb0b6240724650261780458b0f01c45f0a202d24cb186887d2920080180917e4c8b51560f0b74b19ff00080c288982548f4bd83b072b601e115000af56e3046021d0a7a060802312c000532b817f30456e52ce881829e8089ea1d36a5ec1d8394708e4006325a64a56e0956021d0a614e2947000c0740fc400140730ba1d4108000a2a555caf85fcc043a9720221955c0bc5980989012616c1a00580025814492126130ab8b912a2505242118a05ac40001762e4b6c4a9200163e8a68e10004b02892424cab9d587d0304b46d21d36a1f88002805c0d04d9c02c6011758051ec65c0608d0dc0280701239400163995312c40e48ca3b43356908b1580403eabb006098a480924c48005a3d3a2534b916a10c2fc3b8be1841b0002030a2261579ff0460c4f882b1261000c09e47239170a7f2f6144b782f2e0003190515624904c1225a44ac700097e85c0baaf85fcbdca3074380060e02425b05b11c800c644aca30744505c00c09e472391708830aa148bd851000ac57c2f728c1d146ca62de234cb80c1ec5bc0811c0dc02807012394001639480018382897655eb48958932920800207f21c475030cb06e09cbc8bc,
0x15b08582e885458498002032ee53c25bb55724401d0f4148c102eadb00014c880854584996c21600080cbb90429e1bc1484d222cb48d1842aeb610b175182798930004065dca786f09aacc8800d270b648ba9b69e3d8e29c60140396d8002ea598609e60ba1ed7f14724cb1c0060e2ee0b0a7ab10101c47d00d5b238d5c09a69e0215800401e06d7680207e2202d0c902681c1d0a910a8b08d13c1827980096300c00c298900da1385b97b0cc0a8238dc24cb610b0004065dc9214f560384270900da2dc151c52f46b44a29111e618890575c00100097000c8b4d703f1101d89f00a044728af2db000b3804aeb00a07005911220384ba9661827982e87b10a8b00c345472d11a186950e6507d1480e0168648471b8498bda16292d05508004065ddd59aa204a6cd600005203130a0935400307104058ae0139dc5627141d0f4148004b800645a6188908f190c102eac9014088e515e5a0001670090962e0268f5054198238dc030d151ca16688d0c808575c00117580503802c889101c2a1cca0fa2904283b13e10a8b093341542001019777561bca480100c6b81f98830c4482bae0008bac0281c016444880e111e3203b13e2f68583814450e04cb822d32816864926682a84002032eeead579484728580c345688d0c170690005dd45aaf79c510381481f4090a21e61ea8b15d85a1925ec4e08909c3c0e294000400c5f9322d45583c34154211c6e02d1bc6f4a38092c6524002030a25c00c345472859a234305c1a4ca800c1c1444c977256abde702c29002ca68e1048ac8909480004b02892424c5dc951402807987aa2c322003072b11325cca3aae03851c3900b1fc00096051248498953b82905ec4484e1e07142388807e5c001b43138098c50bc0b40b4a014800183828ab17e4fd5fb3fb7f85c0ba2d32565100500e5b6970cd2d0000b1d67800c1cac5fb3fb7f80b0b99405bc2bc959222807246501825a3690e9b5,
0x15720b8258b809a3d4930e14348e50b1fe68a00101a8a2ee1bde71243feb640681b69e280330471b8498a489a074441a0aa10025c0030030127e15701701078c002035145dc3792429a7f803800012710941ab208614310b909a3d5253215deca9383325a28cc680ef1d6364478c80ec4f8ca04a0c21e42708908e3709334154200101a992ee1bc259f8040aa1222433f0001b19e32f6428808575c01d89f0700d20215800402e7f90d23942cd14f185a192498002032ee4909302c328028072db00055cc20a41e871963a070060241d1102344f0609e63ecbac1f8880b4324311b21ca7a8268f509c2dc5034f01a0156c8170ea1ec42a2c08e3709317b3288691ca1668a78da0aa100080cbb92424c0b0041fe0d035c0080b00404cb80324ec26400203248499452d2518b6d6a84c3ec01c2290c0520308b916204a6c2d9061483cc0500e5a00016390430a1885c84d1ea1b44804e112004b80060060244d1495b203402b4f02e280330471b84981d110682a84002032ee4901614d0101bcca2b800438c0997000602400203248a55da14901a0156c875608d3c2bae000805c8090a0ec4f85006608e370bda16152215161260005dca6cb1220028071112f62a41d2d842c215161265a0001639042c81a005a1b134ae0010130025c0030030a6650881aa292384002032ee4909302c29e78d5800403802068800754024949100140396d9752cc304f3110570b40002c70966c8bd8b90c435c3400b00404cb80030a6b610b04d1ea498708004065dc9212605853c259283285ec8529111e36475ad842c2503b13e24c0010197729e12d5e14801a0156c94869e0707e07909c224238dc016008098681ae1885cad80025c003003222028072d0000b1c258b809a3d49317b42c3e8298e100080cbb92424c0b0a78082924301480c22e4588122500e0016385308a16c831101c60010197705853d588290964a54a9486080e8798a4,
0x11580400c08c08076866a3905853c9ea1d36a4b0291c91943a15700f036020f183c34a5a51281f312108c501636c00101a8a2ea25438a3d002124392ae01e06c041e3378b100ca8700404cb803236000101a8a5a8b69702d344a8955700f036020f1ad86340040301950e009448252e03083b88602047013000406a2a418710e85d44c094466600510dc19e000bb4cc2ea26516872092d34260cb0222f0030024120986484610ea24129701841dc43000406a66418712ea250a704d44a695270160789e4002990e25d4a70935c2825a780d5b203c0d8083c691d109c201c0495c84307c59cca81a178098648e91940030728a55f334b98e1634098648460265c0128004061c44a2295a65d4429f60941843c8012e0018018090c46c8729ea09a3d4270b7140d3c06ad901e06c041e30ea1ec42a2c030d151cb446860b8380471b821c360225728241f8880b43249317b42c385a0aa100080d451773f0650250610f21385b8fa08e3700097000c00c049f85720fc4405a1920e8548854584689e0c13cc498bda161c2d0550800406a28bb82c4120356c8750f62151612669e03c0d8a00301711ca1607ad0cff8083c60030728a2ee1c4163d11f43e815000c1c020bb871058f44a79ff0441b0439942966bc9509a00080dc31775a4b716b04d3f021c3609f030d151ca16688d0c9583f3108242d0c924cd05508012e0018018093f0ab80781b01078c002035145dc378e100e0015b8e51704a0d58e063a3e0af9fe1483d01d1105b2035a78a00cc061a2a3942cd11a18e15721b46b04a09c224238dc208590a61ff0c42e4268f524cd05508012e0018018093f0ab80781b01078c002035145dc37bce4124301480c22e4588129b00e001638450b6418051ac4b20030728a562add5c2950587f80500e222b40002c70a608817000406e18bb86f09af3958ab729e3840500e222004b80060067e15700f036020f1ad0000b1c04822,
0x148e1802f8435a61e03201f2ce72525195012d3c598c60848aced0281ca7a806ad901e06c041e30ea0603a0d41642444b8cc0e60844c10b05c0d04587c04c324231cd0d611000806032a1c010132e0094002035145d5698754b043c9c97424625c662371161f01317b466324231cd00e000948450b6161221950121ac2200100c065438020265c012800406a28baad352a1d1278180b83501a03d0e6084450a00580016982d5eec057c28c0ea928730ba13042d1b88b0f8098bda330880040301950e0080997004a324231cd00080d451755a6ae03a2441ee19d4c8083c6d55aa00f036001450df486034041e33029ecb6b0c48a0014528c51e36d210f70cedc9b8a9801078c100043e67c8aa2e34780700380048e3889d8600be10c3c06432a0256b8012e060c0c88200080d452d3252b511e8490e4ab80781b01078da684c1960445e001360065438020265c0128102380989f12f39a00101a8a2eab8112a4255c03c0d8083c67246512e45e694b4ad25b08dc458ac0208940f9890846280b1b62f69111e800406a28ba89539a01c0012908a160408800de735218e568c05453b12026038048951b00445e8980421d40097000c124dd1bf48422c5601044a8f4128af5b2035a78a00301705083d1085195700f036020f1842314058db02c3923286d21d36a0a0ed0cd176694b481f3124b917800406a28ba8950ea910f82ae01e06c041e300e001639900b04c48f0e02c40030728a526af15cab604e90c058020265c0018092e634c7f0004064a1dc1ba016008098030a61c8538b11e22cc259fd452998e380130e3b04a0fb5ac6c0b807805400101a995a8b616d2e07a2f55ebbdd29e5188d894374060a32723902eca2a7115e4dc4797b0a20bc002995a8be16c2da5c0c11692f70e051914a421304241cad81cc2f4088d812a708072d901ad3d238070001804086f5a6300092b908620cca8090025c00302510e1b16508b,
0x12e021c3602113042d8c8341ca0a10383213222cbf87c3b48ac1c06f4927a806ad901e06c041e325201c000450b00685e10f272178658263120f87c15f32ab74a380935e0b4fc1f658c00101a8a5a49107fae1520144178714720031928a2e8b497ba4c56ebf83a2075700093b0130641283c8a11e62908a0180b80f43982113042c450a049001c000450b00685e10f272178658263120f87c15f32a0b0e48e10025c04c8870d8b74a380935e0b50b1f658c00101a8a5a44983a9cd69e0356c80f036020f1a474427088281257210cca81a178b30131490120b4fc1f658c81c00203514b49581af0304b501b264ca5e1178da2002101408a0ea084d78323923290e9b53b4334d10d812a004b189910e1b0112b91302f40d1c25b2035a7a4700e180408800de0e0c518208674082a330008940600955c03c0d8083c6120db02d3f073588000406a29692b012a81c0c08c08053c9e92c1cc4242a8522f60ec1c871472003191745f0bf17f28d570b71263010e86bcbb9471b8003071731325250382538c028072db00055cc20a449eb1c04a4469e0356c80f036020f19492966bc751e61341a9160a21b8098e691c0209652c000406a28ba9f601ab64ff0090da2408218514893d2234f01e06c041e33ec128308790025c0030251463d4510dc04c7348e0104b200101a8a2ea1312c00d5b252479b4f01e06c041e33ec128308790025c0030255cc254fc0a21b83d03522c04c7348e0104b200101a8a2eb2352780a5066080002a72b1b4162bc3a00a4e81cf39c830001de5331b1128eb1de8cc0000955c03c0d8083c6365128012e0018128870d80895ca5900080d4517505a910039c41f25c46800020ca65ca23339259c0f87a09e1903c2d810691da780d5b203c0d8083c693c0380008a43c9c97424625c6605b0b0910ca8090d68dc4587c04c5ed198440020180ca8700404cb80254b0324231cd00080d451755a696403800,
0x135e1903c02a09e1e91e995024ae4e48e113e1411ba0705a7e16317b35e1c5241f647273400806032a1c010132e000c04a4400080d4524f4420495c8430f0190c00e132a1ac2201a178098a48092d27742492a55c03c0d8083c60040301950e008099703d091016aa13ecb1800203514935240bd04c6445e0981743980d221036020f18431068dc0060e5145cc168260e8bdde806f47ad3c06ad901e709238072941802fab320a0030700601009958389572885a780d5b291d109c201c0495c8430f0190278a8392384ca81a178098a48092d2694558960924a95700f036020f182d3f07d96306b0880040301950e008099700a8910002035148a4389af3741c800203532ee0952c42d8258550e734a5a4470db118060a88ba1302f40d1c201cb6406b4f01e06c041e3024ae49502e31015523807000180218810de6556983e3120e0c50561586bced0cd04c524169f858c1f0bd88807e1c4018092b622cfb23939a91000203514bd9038493748f42787a3923284b0aa1d0ab80781b01078c0c05c07a4a81503e312694b48262920b4fc2c60f85ec4403f0e256c459f647273400806032a1c010132e000c04a4400080d452f67a26bc249ba47a13c3d096154548d296904c5243e0712b622d1b82e2f67342912c3923843584405ad0d631f61a83fc00806032a1c010132e000c04a4400080d451472540601e82c3923856931905a858fb2c62448714e12a114654358440020180ca8700404cb8003012910d7800406a283a9cd0926e8df9dd43ca48742ae02e26c3883f33c2bcfb12a0020180ca8700404cb8003012910002035141d4a69af1300848a09a1c602c3084a1ac1b45082c39232834164208540141da19a2f40d1c201cb6406b4f01e06c041e348e01c000600beb4c1c18a024ae42183e312098a487c1160d06a1950121ac2200100c065438020261f9a924405a858fb2c600080d450752a24a88a0f31484a8e6801,
0x100a734111ca17881c3788000e528d40600be10c0020305a01d5814b4605ed180504385156908b158040de01636c480352bb00607cc481c04c6e43602d43405c2c8bc3f48a8e6822394000048ae00080c16deb908ff0a714a4880046f00604a21c230c91202886e00040720e421751326e41322d3401981e82d4342f44c0ba2a20611c8172f68c0b58593722f000172bd6ff0a714a4528a8132fe454544651c90580f40c1f60d40b50b05902e2f000172bd6ff0a714a28c1d5180282a04810b1da19a0997f22a4a8000b90920ea5d56e1513ec4241ca2a4a81a816a164725145e16b0b2000b95eb7f8538a52290e26e4751a12b85985934a4608e94b293528798131b543a4f4a781805a8680b8590005caf589229c528a30712a0514132fe0f6328e48522585ecdca6e28a210398390d40b5a18bc0005c8b83fc45251cb59d91463d4ae8b819e0992b83b00024914bd67b25d65806f28a5ecdca6d11c7d8550962d602ca72bb0381846b06d07a60c0b9c92ce07ca28870d83f4f108b0f826085a7a53c9e4d2a4e02c8252f1da4561081312018c2cc378800924a85a8012c6018018091b02542c05b00e1802f81105a4991605900a734111ca29410cd40004060b403ab07fa81c1b381700dfc92b820060240c1fa02e00101deb09a538a51232908a0b596b472001141513f4140e0abf2f60b00014c5ee538382d55f0f40c19f80160080996306460c0e0fb2767d93c92c508124950b502e0140020300eac026ad3248bdd80b0429c1c0a52d428a5ad1c945000530a714a28d8c893a283f0e140c000c64530a714a28c49d1415028a3501a01828a4cc1f97b1542580014c5a6b857bb0429c1c1ee94a28c8a4fb2eb59c024028ae49e00101905350acc0701a178098c8b0f1d20480380003a7e9279a80c017c219af00080c1697355e7340380003a7e9279a85ba1142c01a17843c9c85e196098c898907c3e0af8004060b4b9ab1,
0x147803c0394a3501802f8435d68c1278004060b4ba94e124b49582482f62e8898401260003a2fe602a4d4a14d48802c890575c001007aeb4606189793e0c21283c8a21b81a06b8a31ea0046f0065da009278461921a9160ea3ccaec128004060b4ba8993807d51c97b0e01a41b2354a4ce03ea364882605e8113788900b1b62404992781015822c0997004a07cc482600080cb917529c1d0492f61305b06f96c4727000063229c1d04aad35b84a58094c4880591212042c94cdb0264581a8fb1cd04472800009350704911d12002bd6f24f00080c1697529c1d4c182c14207cc4983392328131b90c64000017529c1d4a62f73a25fc230c919e000baccb1326e41e82c3923280c29c5a4000a7075298bdca80953060603a0d40204701a08b0f82c8488971981cc10898216000ba94e0ea53049900030170bb09112e3301e98339259c0f87304226085a031161f1049b969a130658111781903c0012e00180caee29c4a95d8030380408e10005a4b40d8223946a077a330000245a85935e7440b80500080c16807460140e0a392f6000a62f729c1c03a2030f413c419c92ce07cbda045b02280002d5625d449ae15aa53cdc97b2142510d23942c05da287627c1c0a205a1924980028b55e5caf5abc2ee4b40097000cbb40101b08c3243522c1d47995d8251b23ac77a330000245a92f27c099180004060b4038922ea4000c12d4064b9178da43a6d4800283b433503925372604e89c9194b48458ac020065770025760700097000c0942492a16a058db01700a0010182d00e5d44aa3015030c1b134266ce01796f2f6140e0a39000a34a6224562be1692f728c5383a20705e5bd6c08a0000b546ab15f0b497b94629e6e4bd8ba1cc1602d89817a1006006f10001c3005f3b4334131b90d80b5a488a05c0a92206d460164029cd044728a50433502f1038004060b403ab03a27445a81636c768669a52d2098dc86c0da0b5a2859,
0x10deb48c1807000024d404521e4e4ba12312e3302d8581cc2e84c10b2f6c695d8255b0229008004060b4ba89318e9380b34d020470260cb0222f0030021bec695d82534a0f07394f47280c6388b0f86bcc18004060b4ba94e402060cc1520786952701669a0408e04c1960445e0060048e18d0132e0094002032ea538a80932981c4a514f0025c120a3969a0408e04c1960445e00600453cc2904168248ed22b084804111ca000024d403646a9491a31a2f61f575a3049e0100b9af5760951b18300080c1697529c534638eb2362acd2a4e02c3640097018e31859a1529e890088bc02047127800406abcba8930e289d6d20103e1903c0012e0018128d91d659ce48a8186c29278b42362acd2a4e02c048e500019c6a00020355e5d4498715c32b91394f0401fc8711d40248c4b8cc06e09c898ba13042c000091c024ca686f0fa0d91aa526708d8fa87d24c2605e8114725ed2a2eb00803d182535a45b187846306874da9da19a6f11201636c108c524f29eaec1281f312098e00004060b4ba94e1246bc1b8272262e84c0bd0223c87e80b004aec128d144e1b0111ca000024d42581f6b58009701321903c2e23e20ac2a87a1860d91aa526700bc28a36392328bda5400803d29ad22d86bd2418343a6d4ed0cd04c70175a3049e0010182d2ea538492d229e0604604047253c9ea030005383a2f728cbf17f14c4a62f44c03b26c0d91aa526700bc28a362f695175a4f00803d1825304ab48b61833b4334088d812a16022807000024d40810de2cc788b1240498d78261f057c009701321903c2485c47000020305a5d4a70925a449d2c03104624c201da19a7c4158550a4724650000123804a94d0e2950fc08c08080c17ae13828e40063229c1d17b9465fcb489394c4a60604604047253c9ea1d36a80d6908b158041221833b43344c0bd04c700088d812a1602d8012c62644386c0447281183104e0dc100043e67c8e5953,
0x10342f0051cd20a048e500003c6a0002032e77a84a2af126ac0cc896154454bdad80680b8002af5eeaf5820705c253cca34d05e144bf1e400c008690f240c2585511534a9382417b5b0644ca08b0f825c6609821655c2f0cb1480685e0132e000c0e8004065cc04894126a3d49a945fcaf43804b296ae0011fc0265c117210296c8cbb0911e645010b1906826c002032e60244a2f75f6c0643c8d51e12c3a99448826085a031161f000093526a517f07029c1d0c88181ce8e45d9982a40f06009308000149ab75fcc09820712f27c40203704e5e415999534969642fa178099882eb00a1640028b1305c4a415f5d60140205905a4980028b2e8260b90d51ec714052c90ba1ec150b740a5a0071a82061ac689aa3daa7c170702f62704484e0f2701a0aa1290004b80060068057f0471b8304f304d1ea6451607627c1686482d37a524048d53c693c002032e826488ad000012c5c06d1ac700ca00a2d0038299113505ece3ad842c00101b002eebe57d2ff5ec53c26a015da0092783f1100e85491a27804cb805400080d802fa5ec8a42687138e2dc150780c85ec4484e00080c3a2f945253c26ad4328650250612d00010197775a700808575c001175805454d055090a2f61c034a1a472859a2800516ff0b917760abd8a71912144042bae04348e5a29c00ec4f8bd89c0e05102d0c905a374afaeb49e01007a30490734111ca000024d40004060b4b41f106e09cbc82b332a692d0083c632c5e02618e0b4930002e40247017413057c0392835612c5c04d1eaad98e1c765e974b417b0e0168648f82be0a9a488a28893c111ca00014cd402d4906f4c88004060b4a78993804986e18905ac40001722e825463b0a106148e48ca180100ed0cd22a0f0d29692f66bd27ad8114108c502638031d00812044728000093500010182d2ea9204c03b0722f408a2402c6d8c18005165d5148955b41bcd788b1580402882f0005d514895,
0x13501588e026292074002032e62508208d32e3d83700a024728d42cc24c098db0483a00391980044a030048b501e6d0b40d549e444002032e834405802026344d70d4068184250d60d059082038314540141da19a004b80060060784806d1420602e03d5a422c5602a5ba3a46a82c392328131112386504daeb00a93cd50004065d2f51b40aa3f06b06d5ba1e827a5551a3ac241b622415d701915dc008098440025c00300303c47c3582f06c8d52933846c3b5841c91945ed2a2eb00a011299841d235527ad21162b10e9b53b433413111238650002032e97a83a1aa11c3144e8db1260017f14d4521bc269295266444ea5512c2acd29695688e5278c511c248ed0cd2f61404fad85dc008098440025c0030030a647c35aca00080cb9aae12abdc3a14f30817cef9543087c4159911504b04196300865c0608d0dc028b400e0247280001e350148bd9572961b04587c13042c5201a178724b383e3321581330f1aa3257580549e00101974bd4fccca0195dc008098e25ac81c0097000c00c048640f013c1b1342665bceb21418600101af7562be03a4a828c538a628d3226d0bc31b56a01c0001d350180ef9543bc5b50ea531161f0ed22b0704e8980230620010197301224c149dd5621d0a314e2984006d9844560e09d1303b49104c10b0460c4138373e20ac2a8002e6380048930527743a3d029a58c1b8271a43c81c83b13042cf882b1c4b5977002026064178510025c00300303c1903c04f0f420d6c1c14721f4020501161f17580549e00101dea126ac57c0740de55d5c0021a293d138130941e45082c1e6450108012e00191721010e3518c8341360010197301225241af76032357c075296c64bb1842ae1786589112e3301a09b3226504587c30e3b00096300c00ca5a7d48a5e4ed22b0704e89802306268c56a08640988d399234a938240ee1f201c7022633a09c1b9f10080ace62225d601527997018234372b3,
0x12383440020355c53849ae05fc8a44e05013e22c3e17b634098428132e000c298d15b01b40020355c260a789500e000049a81f25c468000406e503c09d4aa3140080623e1ad479683788900b1b60f0370600403b43348a83c34a5a4bd9af49eb603684231404cb80030a607cc48d100080c4a94f10a22d40926594a3c299680da0010189829ead95e2d20f00c41189d1e22cc258014465a0091ca0006a04f9f10080ac712d600c1e0152ae0386f11201015804cb80030125189722f2408583601636c3690e9b5050768668bb34a5a50e0a103e6246882c392328130850f822c57ade49e2789111100080c3a86d0da20d961a045a270e09f60d847057ade244444480a21b8004032ed00493c230c90d48b0751e61a204cb8003012001018751322141000401e1fc8711d3f6c913197512225c6604c1960dc138d23c42542e82113042c088bc0020188faee00404cb800301229035afc42c0b8e88690685208e026372344318855d6411278004061d57b9110bab241700a2d00396800035012c1402a0580844c0bd0226dc0b1b6240858360132e000c049c9194768669a52d2b49759043a234434a4f068001018755ee2544282a0f0214161c9194098dc863238bf05206b5dc538950b50265c001809038858170340b27446881700a001018755ee01c820060025c02201900602400203904ea9698a414ed18e800e4660011280c0125a09501636c004b800645cb9c3201f312344002035332144a8853a00391980044a0300e8b55d6215279680906d8820004065cc3602a07c624161c91947446889b0d822c5630f49e410002032e60244283646a9499c02f08c3451b2535a4874da9da19a3b58414903a6107488b158c3d2790400080cb98090e81b00caee00404c6f8012e00196d1c1006288a7ad810a04068a392c60102917b2ae52d7580549e1b04587c13042c5201a178724b383e3323d8cb80c11a1b80516801c048e5000,
0x115646c0980319c0011387151624c942bd012024a190d2840031912b0260500a8a431c000ff1fac647f0958091ce0f0d2a4e29e8e50189c1161f16c06c1ec65c0608d0dc028b400e024728001a80d6111770020265c00180910a0408e02612a6d80b1871d81e0688b30da001018a415646c1b2354a48d03623634a938bd86d0fabac02a4f00805c1309536c058c38ec0f02cc688004065344e03654ea999c1bf4822cc0c0df4808fd1c803012b603601c0da0010192910a06073a392a22e84c10b2a44545509634a9383eaeb00a93c0217b0da8101309536c058689871d81e0598004077a91486c4a8ab8950a71d81e00b1b60025c00305400805d29ad22d82150e9b53b4334bd86d35e93c6889c2404983602612a290002030982ccbd9f53f40d91aa526708d8dd25455c4a8538ec0f0058db0012e00180180900805d29ad22d81b068ad80da874da9da19a0984a8a400080c262281380800216e34c6586ba2449e4388e9fb50a1306583704e34879011178ab80e2ee00404c0c810238344950a71d81e04e0012e00180180900080c2609314815d70004224bac0281c5dc538c30132e000c048190204701309536c05868a4f00080c25ae113815d700042246189793e5d60140e00b0c21283c8a21b81a06b8a31ea004032ed0041186486a4583a8f30d10265c00180949e0010189912a004032ed00493c230c90d48b0751e60265c0018091b23ac9793e138344002035781e07685106c8d52933835e4809317b4a8bad2780401e2d51280c3a08d929ad22d81b06886d43a6d4ed0cd04c2cc4a812394000049a80145a0f08ee0f000101abc1302701b2a754cce0dfa4103037d2023f138a347591244a030e800123e7691584255a018088bc49e8e436aee00404cb80031481ac091ca000024d400a2d07847707802047068800406af0a70931666450188b0f85ed8d2553261b5a684c1960445e0020261500097036047c35810,
0x14a24cc0007429c5311091105a8b4de81d10a6804497b0f6438000749505d9ec8991a20b5169bd03a215999a011284cbd8a94de438130d10f822d709340001d1e73dd446295800a55fc0004cb0121c5ec5527234a5a4491353b4334000747ba88c4a8d104c6f4168c752c49c52013006000a72262ec24b071721382e04201807a198d00852ba764518f519e0b4de94904c4343c2380063390d0d10f822d0197b1387b96c0000e88a0a62272086f00b1b62401a80801300607cc482d6206689b03b1302f4820df19c2b08d8aa34a5a4003dd44e1be651282ec25486ac4022058db1200200b5880ec31400307176208255f9abc7fa410360560340e00060e208fe9f9abc7fa5cc76007000df1bd0a402600c0060e2083f8918eb7087e000150450538a663229449c7380b0046f8fa37d14804c01800c1c4a0828df1300ec9b0bd0348840d8083c60495c84307c624ca85661e2cc6f9ee0062b0d982610a339a29a00cc1703e0972468000007445089c37cca296344de12069a1300300202c6d80801303e62463800c645d8940957e6fdcb90b305a8b4de949001838bb4cc1322157f30014a098b48cc12a6941e0781be00c673450f61d0428002a08a0a714c44e1c44e07b0e6060591662b8bf8a48262d23304a9a50781e11c00319c86800150450538a62270e2528428055d6214aa93f028054520860ee30822001656684d110b00c065770020265fc3e0710d600d27026012338b48002a08a1138719b24a0bb4cf12a684751e619e0b4de949001838bb4cf13202436ace5980241686b0063392714801078c6491c00089c38cd92505d80489310a060739982a4000a814e298f703c1da4560e0490b40d80740d0bc00089c38904126abd5e1730da01c000450b02044006f51e0030710455eaf15cab60d8d340811c09832c088bc00c0080b0130018c8499288005d435b4d020130658111780b424006004780a4126192471271a5,
0x10408f00392835617c2180a01c338060c30f4154159f106208c498db168180cda31048bb80101304ac240b1b60222f44c104084628231c3224768669c9194048e500059c078768512f6951570e81d8694b488b1580100b83646a9499c2361ce0003a2282ea255f911d32e234e62220dc000ef38655ea355802919c0a4061cc4446709d08d2a61b8051225a630c3d0550567c4020310464740b961024728000df19c000a6a275f0b780486f55eb74940501b8ad8300070c017c2180020c4115b2b01fc0b49101402ac4c100042dc698f614131a02c0123e14804c1928a00e204758800de028b0911018048e50001be078005ea5bc02557add2501406e2b6526474038f91dec28041e31021bc0500e222030091ca000b38672d31861e82a82b3e2724650b41b624c118b00400100b87f06e7686680029a89c4a8090deabdb61120524c0ce13a11a54c370003bce1957a9356c0a4888290184c0ce13a16836c498231600803f9da19a234a986e01410ce113607630c3d0550567c40201706e09c898ba39232807012394001670ce000535138950121bd57b0120815d70004202bac028171ce8dd6c17b0780003a228608bddee8ec682a84002282ee2955012714804c0189c238324a481e24a0d8529c10f07e888ad8670410760000e88a0a60e752c49c520130060b4931481ce4705e24e34a0f16701e45647501aeb00a494cf2e11161f01311206c294e08783f44456c3382080003a228298260760ec090003073f37fb000823fa2e639c058e7706df80a0151482183b8c2088bb8013142fe1f0d11d96801ad271a50781e009a380060780c08c08054484a1704e1fc1000424a2c01882333e248ed098216000a822829c531128930e20266911d01078d878ac1384986e1890f822d0181e55c4949b8aa2f60f03c28b34a5a40007429c5311322512a448bda8e4d88090e9b50a44b0e48ca04c345091f70e6060c587c116b850e18f,
0x11ce0003a22855e1c40409d1681bd2489d2cab1c491da4561095f1210e4ab857011178090410300280545203306a104018df05ab1975ace00001b072272ec24cb907120a1b5238550a430c541c91c20748203646a9499c2360ac470bda371161f0302eb0da0140b8e75b00003a2282e6448bd87d00805c8203646a9499c2361ce1588e06059c074000744505cc0486d34a938240ab2361b40022755e24cb99040e2411842d81da3a587826292074041e32084481b2354a4ce11b0e70001d1140920c0a78af8d114a1a4041e320215d7000402e410738600001d1140922e4448bd90a43cb7c380633720b4de8000e85d9e7bdc2e426468ab80040c00984a1ac268008de00c240be34f01ab6468a33000ab88721e5be574ec81402a291a3aea4ea025781e81463d43522c2b66e4ec08553c0b452ac65d60145501e02e75c8903646a9499c2361ce18000074450248041041debec641fe69092d0a8b92f61ed0c3040ea0d91aa526708d8738000e88a145395562c0182aff52a344131473120f80060e124ac4b98aa1f88cc00225018ab86183646a948eb23658e078110125722a816a9e1a22943aad901ad3c8206058cbac028171ce0003a228124022541122f61985b8a03402154f02d14ab187e233000894062ae572bad2381e01e6046183646a948eb2361ce18000074450248044a85184104006f24492c1c18a3a0414241b604c5240060e124e5636b86560410b98fc1300ec9b17b0a4154e48ca17a0695480e03c30c1b2354a47590a17845e120db02605aa78688a50eab6406b4f0c0b197580502e39c00074450248044a804ca34552a901c4d81d89817a044691081861e82a8fc14c724652f651cb0926a8825c8bc1821d36a6091280c4660008d8aa2f60f0742ae5a80500a8a40660d4209bc588058db0423140408e81303e624d296904c33c3880303c05cfd03646a9499c2361ce0003a228124930302e45ca9f5551f3,
0x100613c541c9194238491da19a258559a52d2098a481d13a30c000740e2024b986c378b100012a5164a16a2da5c0b4c301f1562c54f82f90567318c0f8052030e78fc238c3c041e31a04c48f2b320a7a430022394000362ce03a120db038314000049735602555c8950407e50500f5002c0188233204c48f007000b1c7016237600004e0e56caf0162b91fc180038f92e23407704849c6941e07847220c291c92ce0f86702b3e20107b197018234370950c00281b05e1960685e00e024728000df03a0b4a40083c61b5661261924718d0130a830c000740e20244989d00e3e47022633a09c1b99711a1b8680ee090938d283c0f08e4140c0126100ed22b070444060230620281b05e1960685e00e024728002ce03a1588e0000e2024499731b62540384521e4e42d858000acd5c9062080b41b00708a1600d0bc1022003780a01c444060384567692209821608c1882706e7c40202b06c0b4a40083c6048e500059c0780bacc24c3248e31a026150618000e81c40489329a180038450b017c2180a19c0315980e07c59ce48520aa0685e0123940000e856238000388932e6410a6a8d06c68c5699b6267952b1a73247c40202b12a0500a8a410c1dc61044002cac260cb0222f0030195dc0080986d0060780811c5982957580502e4acd88ed1680d91aa526708d84587c0c039cbd89d0001d1140c35d61f40200502e39d1b88b0f81816c0000e88a03789d3462b4cdb133ca958d39923e20ac4a81402a2904307718411000b2b09832c088bc00c065770020261b40181e02057c8900402e3248e06013a39c00074450abc388b42ce7242905503e1908c00029a24c3897509a80546895028054522d40660d420800c640249486d26c1b0368ef466000ca8b4124769158425888256c010238424898e30ca0445e02d58cbac029120600500a8a40660d42080303c254fd1a51d822c3e0e855c05c528cc13042c3003646a9499c236,
0x119a68cf39a52d20998d01304a30c000740e25d84c2f72e4abcba86f02805452030048a1c010130660d42083213237c9100010606046040472390959b12f620037a9005e30cca81e01e06c000745eeabca32fe7a0b483728a0d8aa4070e62120e46189817a0453f8dc17c2fc1801402a0cc1a841620a74418523923296193d43a6d43c2391d0ab81e30e52c694b481e1480495caeb1c00140e1bc588058db1200260940f9890001d0389762e4abcba8955a6180300130da1500f98924018c7381636c0984e8d501078c5688807e30c360e30001d0388091c00e85a0dc3cc109819ac2c249045ae13820b4318083c61645490e04c5a4d283c0f08e42981703c380098321321b1348e705e274618000e81c404ad21c6c2841852392328600403b4335872961aa694b482615a1c01709c0c6020f18a4024728002ce0004a8388091245c957a26c1c3803814415a498000715165c9579770c6778b68200084fcb71a64ce70d0f9591e6ae00a0151487b0e91855e0718150b709c1e43080b29835c311b209638c7004d014b24111ca000b389215e0ba004122ee0da019768022344f06081308e8691c86901078c380740f60b45a0541b87987a83a1524386e82614a22c1f8880c630c4e86c0001d03880955c39c3c8610160091f0a402600c03881100580270b7054b40000004521c49460e20853d7c8270964895b8e3096580400eb3641886b8680008a438e0e20853d7f82709648c7000b0da184250791441a06b8a30023781318a19641d7680201078c750130018c804ad27eafd9fdadc2ea2d0080ac18e000b94ca5a4254528600261b42a0c303e6249012602c6d81309d1aa020f18ad0d8b28528000e81c404aae5ee18c1685a1926e4319bd0005c97b89915a168648d120215d700264a8010a289e1fe7051c9b11da49c9215e4e618c5206c0261506189d0001d03880955cbdca70a5610b287488b158c3c17860026020f186d,
0x1048209758050380c00a0151480cd760410d8150270b70c000114871010be56e2d25acab8a7bd00f60917700202610c006325b8b496ac8d2501b1a780d5b24fd7faeb2705640a0151484657505409c2dce98004521c4042f95b8b496b2ae29ef42460605700080984a0f23cc009071e8003192dc5aa4a02848d086ae00104a0f23cc008061e85656c80d69ebfcd022d0541b0052db2ea598ae1a119e1743d89c0c013cbf08e1be0c06f00e0000895caeb1c0014290130e022056a962380789f81402a291a3aea144370751e65e0150518f508c324169bd0780e85490e08630c000740e25d837ad901a015a79c622ea6cd614a3527140f0000117a88202c57009d5886c014b6d35a185a0854eb8009612a6554af2080a88302c44e18093a691480b80012a2e4f3a5324ac1cabc2914903a0004c97307891c2a8523923283c23905c1c01e1a52d2488002d307c6254781d0906d81c18a14abf01f888186c40560260f822c360000e81c4bb098086234cb80c1ec1b8050360bc32c0d0bc04cc3c7480e0247280001d15c015758e00861bc300000e81c4bb0985ee1b0840d22521618b04f150724708c30260c00a0151480cc1a84100637c1b05e1960685e026100000ca81d0de0003a071130bdcb9a8a0864241ca8612c2ac470920d8b48ed0cd47a1480980309e2a0e48ca1863983c2391d0ab80783c34a5a44c0bd0348840d8e0024ae42183e3126540e8000e81c57b97355ea284a880044ae5758053a05791980044a0315701c378b104b0ab11c248ed0cd3de694b4813006074278a8392328618e00906d81311c0ac0003a071130bdcb9aae0de0895caeb00a7411980044a0315701c378b100b1b62407bc0f9891c0c394b1a52d20998d01304a30c9215e0de100520000e81c4bb0985ee5c8302c61aa0b4001761305c8ba040244000572d32de60417a8f0a64541e14500a230202392f2a01758e00d8b48291c919460c301da,
0x12ea05c550fc001839c33958da4104917301e2c4b280b17e2f821919028054520785dc0080988f1901d89f0090c42e44605409c2241d3040bab240502201cb40000ae0962e0268f5054198238dc21c4984401c27e1640d80f02e18c3e08b0a027c400702f6168618000e8e1af588d280008219d337063409800c644a0bbad55b87ec460d32425000100100c1103b81928204c006327545dd70ad33fa1e000899134ae0c60245dc008098902640500a8a42321b178000c644a1002d55b6b716900902805452119086379751d810a9d4048635e0094518f50d48b0ad9b9694a551d296526a501307805a0003a1284005c1458922e45d84417b35e30c9005a0001d1459722ec5d44a87835e0b42c8c32400986892d0360b84a0ef4660005a80f0f01ec570700140383706f01818c7b0122f61680007470d7ad5788006c5d0918971983985d0982165ec2d0000a60003a10429e0b44987b06c1786581a17805c000ae001839c35eb05a5cc3c19711a000ef1dc8be1bc7e233000894060b501e2a857000c1ce1af597312405c550fc0f822d0185a4660011280c0c62d4078ae0a41bd1c8170001d1c35eb29c1c00c345688d0c00150298538bb86f4ee8a9161a010a0988687847249c31a9605a164520130a830cbd81c0f822d018170b40003a5eb29c5c8bb05235e3540d80f1864809301d04c8b02907c11680c0b81e0a65ec2d0000e983c31a570e8099169a04ee2f01d8390d40b5a2a2a0a61640f01d1865ec2d0000e983dfe0524540740f22c24c14c290e068a1bc618000e81c42d1ff0441800007b08e3701d0a921c0fc4405a1924689e0c13cc18c0d80f4540f04022c24cd14002290e2020bbe0e0a4028072db4d6860e32c70aa061a2a3942cd11a19d716e49c5207b08e3701d0a921c0fc8d13c1827987d2eb00a088300000a40f0380880b4324932a002600c002290e2020bbe0ebd420002aeb5722b8e5000010419c3860,
0x10280545203306a104018475b00a8550701240b811060000250779c455c2b9638531025ec2d0000e80208294f12c2f4130d10e02601d8391865ec2d01105a500010bf2d40c00a0151480cc1a8410260c883ac65d60140e0470001d0043cf7b8b70b909204c344a00023e86f8170220c00004a0ef388ab96386c15491c710f062cbac028ae0260c00a0151480cc1a84100614c238700001d00410529eb744081f2ce0b4930c9238b18709c90f413c41a471c43c18b03907604c1801402a29019835082150618362e848c4b8cc1cc2e84c10b0006543189f0a08dc4587c5d60140e0472f61680007401024c3819513e1403da371161f0bd85a0e0bac0288d3940006f8630001d00412808e82cf500d5b27f9410810524588600708a16c8300a5a012c5c04d1ea4094d8ef1284283b13e01c0a82eb0421c0613ba3907a1980b97b0b45ac8802d0d48b01306c58cbac0280f466894062ae11a728000df0c60e8238c30001d0041281241c0c18c32f61696201636c108c50c70001d16e97212a1b0169260222f58802602e2242707001e8cd1280c55c234e50001be18c858980760e46197b0b40003a008250b702388508e370d0000c1cbe04c817100234e50001be18c0b83220e2601d8391865ec2d0a31ea1186482631207c5e0110d80003a008250b716a870162594058bf0f023c6407627c2f8460010885540caee00404c4003220e1c0310b909a3d49302d58cbac0280f466894062ae11a728000df0c642c4c03b0725ec2d0c30001d0041285b8b54ba06c5701286b09a002091770020262644817c69e03402ad92b21b0006320117a8942dc5aa8056dad21001e14380202623c6407627c024310b909a3d49301b05a05c191071300ec1c8c32f6169630000e8a28942dc2e4b550007016259578b47016008098bf17c10c8c81402a29046000c644a16e2d54005dcfe01b01228c7a846192098c481f216003191285b93516aa00,
0x11960685e00e024728002ce0ac47000b2b2fc7904b8cc0120180caee00404c3680303a204178511161f01303c0365ec2d0c30001d0b983b18c5600a0151482183b8c20882386d8c04061f40208d3b48ac1c1110180281b05e1960685e00e024728002ce0ac47000b2b2fc7904b8cc0120180caee00404c3680303a204178511161f01303c0365ec2d0c30001d0b9a930640500a8a42301902787a0aa0acf88860ee308222ee004c50178510122386d8930462c01000411a728002ce0fe09d88b4c392328d19e734a5a44c0bd0342541f1890302791c8e45a427c748501162b1878083c67686697b0b430c0986d006074408000e85cc4a81b034254408aa0c62f41303c2162601d8391865ec2d01b0001d16e0090020917700202621c818083c6364be8575c0010469ca000b380486d06441c2708902e18c310b909a3d43808f1901d89f02d08e3744082603842c4c03b0725ec2d0c30001d16e1720360800208d3940016716e34c99cb214c5e270d0f9590865b4ef17c1ac1295c09a002b544310301078c46019036138448170c61e1770020261b4191075640b4238dd04c070858980760e46197b0b4204000745b85c96987016809440846192370f30f50001d16e0992ea11c088bd18e0016e4d42e42540e0980760e4bd85a17a044360261bc0b4a000217e5a81801402a2901983508204c2a0c358cbac0280f3948cc0022501818d5701c08e1c8380000e802040826694500fa1be3b876cad8241049d011060000b1c45a3712c6913c21e19023c6200255c5ec2d06c15491c318e21e0c5840aeb00a2b8098300280545203306a1042a0c308e1c0000740104143902d022b180d0582522f41334a280008fa1be026c1c6910860a56c120824e80883000058e18c45a375d60144b1a443c320479210e4ab8570300280545203306a1041910708ec18380980760e46197b0b40003a00820ab7040a3d0246201f824104bac02830,
0x110204c2a0c30001d00d8682c87490d8881ba0983600901078c1d8011320c8059413180500a8a407e10c0b8245dc0080986d0a830c4081b0001d04902f0160080984131a6e0f58541860003a0503f605d528a4476234e50005fa22c28a6805e4404403f1ba020f183a1d6b384080b3d81286b15609c2240b86304c1b00483b2f6168008245dc008098330a830c4c81b0640003a0923fe10c058020261843c84e11205c3197b0b43f4790681ae86c4406d0a830c1f8dd04c1b0048083c62041d8000e8248258320ec4f816adf43c320478d92fa15d7000427e3741306c0121f04585105e065770015aa008098860ee308818083c61b4408060a80c86197b0b40ec000744020fc601110180283d80e024728002ce0c627c2808b0f836c470c33b48ac210c62b008c2395f0760109f8c923806cbd85a09e21c818083c6204000744021341904b5a00a83301701403964822394001670630861758203a186438041e31701347a82d08c3246e88104c1b00483b2f6168278000e8b4c4901b0309dd1c83d0cc05c3197b0b45ac6e8814581d40d83f086c101d0c321c098360090760c8000745a6538278040fa2050188b0f85ec2d0520764986491c0001d0a709306480c3e97b1161f0130430360fc6186c0120ec19087206020f18270fe080580642300acf89f90622042d0000e880426b6b08e510168461926f4041e31026201f8c315a0f0bd85a0001d169aaf13210d5012714804c2a0c31383b57905a0c60ec0007494ea50a72ae03612d6802a0cc05c0500e592088e500059c14c2eb04074438041e31701347a82d08c3246e88104c1b004af20360fd6c03b2f6168000745a6a354a2d529e0c83d04f5b020c6700c0141ec070123940016705339259c1306c01207c6a8083c62045698805c0ecbd85a0001d253a8d5aa53d5781b0c84600a0151482183b8c208813c3d0834061f4e496707c3380602b3e27e4188230640281b05e,
0x106605c5f8be044050010a4000800fe1fa04a67c728185380f4420283b43341503e04a0b0e48625b89b81cb14048bb862af45ea5e117af8510af10ca705189400580602a5305b0fb1e01c40b980194098178df03a100048130fc06c001280a2b556d1740641a4ca8360bc32c0d0bc0000740c29c1642444b8cc0e60844c10b05cb30048341161f00d8002a05d0b99041260bc349955ba5dc1b05e1960685e00003ac643f0341161f01303c31206c000512e6411fa82505a0246f1bd07800028899026289a381707404c6e02d0126f41e0250007f0fd1ff0a00881f2b300e8f9bd8a402a1bc0606e014038091ca2ce724160a10301d05909112e3303982113042c1706932ab301b05e1960685e0001be074198341161f00d8400120408e02605e35ca634702e04c5395a1a60ec008031e8464110003f87e8ff8501300950a0a009c1c5811b525cc9cfea2f15e0602e0a11ac5582503d05872465084050768668943c0c40048491a6004018f21fa0ecdb0bb34a5a41302506605c0981b0007fc280985ba0881480c54a290e79ce01e340f48223940016983e3120e0c50eb1be0749000918c83c1303a04a2680080306404d5c0681fc02c030150667b00b8003fe1409203b05a0243522c37a0f0002dd1320e816809144370de83c04c0bc6b8902ac29cad02506605c799190007fd693b5764ee42583233e3943107102e7740b0af0301705083d05872465084050768668943c0c40049b6176694b481b000b696a2e112a0bcca8360bc32c0d0bc00037c0e8401921a40c0742282c8488971981cc108982160b9660090204701a08b0f806c001285a4b7449825088bb80301506605c0080323e218001ff0a0b4c0981302e0009581502a05c002050040080b80025a0180301700013c0185905a0241281d03c00c0063302e8580d8002ee0240a0151480fc43077088004030195dc0400bb2b09832c6a8083c63248e02f0760240106d,
0x1194b48458ac0200657700602ab05748041b4874da81b31266d188140846281313e0d605c978002ea4a025ae007202c030152e63f800128248ee01495469e03412ad903a020f19fe59277c2f8290004588603200e1142d906014b408129b06a03800104058ab958ab75700e00e0d83a809c3f82000a91955a7e5d02601085d5920b81a0083c6ab80ea1114e5cc0508a06ab40070df06412c1f02a03017050ae207a0b0e48ca5a422c56010032bb8729581e22c40580602a7f52622925c8bc2118a0280a0ed0cd0366241313e0d605c978002ea4a025ae09120112fa7c01a095579583a43dc0223201078da981d04001521a422061dc8c13241c8340a0003fa0300603200077c000000640008380e01c0c80002b06ab80028006e00780f01d00183c1906703a000dc804008074000e100a0140e80000e0949f8140017ac0e8a21204c8190250440e86e02d0126f41e03f0008000a2c402848004838048bb80301506a05c1d81636cca13212e45e0980e8250440e4002001300fc7f0a73aa0040180b00c0541a94131805c001fd5c01302803b002cac260cb0222f0018445dc0180a83502e47c3b810238000fe975126075bc8a40de0303700a06c1786581a178038091ca000b307580b00c054a098c0fc0bc6f81d06a0e02000903605c128220008004c1740721a0b21d22a0004018902642840580602a504c607e0301701e8840507686682a1540b0e48ca2020cc6f81d06a2ecd296904c06c0b825044001000982e62481c00f3948cc00225018074001732082494c8335700181a81531805c4d00102800c001fd094b701900b00c0541a94102e3f4840be044000feadc0a20510600f3940006802f0fc06c1480c6f0dddbb0a41d637c0e84001204cf58140160180a84131a6e00b8003f6088130133141085b06817804432ab83d602c03015082634dc0170007ecba81404c04cc481f17804432ab80642983096516202c03015,
0x10360bc200091924700580200024c0380701c0087c9711a0001ca0053940380100070e0106f83200000082802030a703f0300282c8488971981cc45195064b300480b5d61d56c80d04ad3c0e86d02e010108982160080d80025200010875030a703f03d058724650840507686688a1302f41301a0b04a56c80d04ad3c022c701e0c83023301c894002ae03a1b4200090260c00b81401606c00129124009238aa01e0c83023301c894002ae03a1b40104001204c1801702802c00129518010e48e10803248e24a0485341801432a0c966009016bac3681704a22c3e09821606c0012951824c0103858e6541924a1161f01504b0507691584257c310032ae03a090a685d042260859001403887802c39259c0d8260266240fb1600abac368170040940a8040005d4059fe064bac3681704a0a8259721140614e07e07a0b0e48ca1080a0ed0cd0ea348840020422605e8260260105e011036000baadc00a2cc0b80904c04c230245dc3a9142ba0162f8079ca466039128002fa5696a82202837c190bc0221955c00602a2fc060040005d4940021a60a42481000200c0103002e050001750a00118f00b00c0547e9e23a80445e0fb2767691584218c5601183104e0dcf88050564603201f2ce7241602a38a37cbd05703c6b44a0bb34a938050355920c84502e06822c3e05d0422608590013606c130c908c21c8180100600818017028020f180436c058001750a0b840808003a0e8ec085064d2804a95474a5949a941463d41311c020110aaaeb04abb80301500200c0103002e050001750a02500400410005c2b81e2fa3640e83a3b02141934a012a551d296526a500a0a31ea098db016072470080195dc0180a8002ea4a0258021e2560118b016202c759f2396020f1a200140d56800e0400155630d626ab80eb460042505d9a52d229c148fd1e40704c0210ba0e06f8321140b81a04b0507686683e0540602e0a15c40f4161c9,
0x4de801000000000400120100580013000416809016010001700000056a80602a5680602200000c439031a80d0458ac61e020f18d92fa050e40bb34a5a40c05c07a210141da19a0a8550320587246502607826d5701d0660080381b0005cc021c81b25f42b81e5d60940a0010fc00d7680632a0c86a0341161f08a02113042cbb09112e3300a8bb34a938240ee00a0281b05e1960685e00e06a048022cc]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨2, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 3 → Bool => f_5 (insertBit ⟨3, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨3, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 3 f_6 t → 6 ≤ t := lower_3
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_6_eq]; exact lower_6)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨2, by omega⟩
    ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_125988__k10.Helpers

theorem PEqualNP.Outside.V_meta_125988__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617008641637687808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3617008641637687808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125988__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_125988__k10.Helpers.lower_0⟩
