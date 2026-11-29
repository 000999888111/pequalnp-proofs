import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70699__k7.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (16909548241294100616 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (3939035784 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (60648 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 11]⟩], 12⟩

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

theorem upperHalf : HasCircuitSize 6 f0 7 :=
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

def F : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f2) (List.range (2 ^ 4))

def c_Kw : List Nat := [
0x1a800000000001cf0000000000001ce0000048c00594000029f000000029e2be9d11800a729b00000000000000000000a6800000000000035400000510002da66980029700000000ae000d4000000000073400000d33e4000e000730000000000000000000000000000a5a950000059000a5061a4c2c000000029200122002911c1cb098000029000000001211bd630c8000028f00000000f8001202491f0968ea340000000001ca2468c0ac00000007240000000348d1a2c310000000000000000011e721620a9c75856057d5e0015da2890571c6715c470c0000000a2400000000028800000001c270400a1d5b00000000003de86568f60000000000000000028500000a1000a0e82700ad56485a04ac0000000280000d000000560000027f4755755a7e9f67c0000000000000000000000000000009ecab2a80000050000000027a3d4f455460000000000047154000cf00000000009e51b2105f13d1a54c00000000c152001bf0dc0000000000a93cc0000000464009e1be4606e338f23c4f09ddbd001bc6edba3bc009d8006e5b89d67400000000000011700000002736dd169c9b600000000009c4000000000270000ee0003600000001b5000003340000000544000026f00000000000000000000000009b8000003c9b66c0026b0004e540000026a9a4a89a267002669945e1f26453c0098db4989b311661000006ca6097e5e23db19765c5394d53115001b06bdae3b4000000096e5a002596b54b960006b1140025700000000009580000255000a700000000003b0006ac000025400000000000000094daa000a600000000a50000094913945a9001a844a5069c0000000238eb0024f93a4d1ec0093111440a46980f064140200502c060040a02403,
0x10017800000000000000000000000002e400000000000000000000000f6ecbac00000000000000000000005dc000000000000000000000000012001fbba800ba400000000001e00000000000000000000ba0001c8000000000000b9c00000000000000000000000000000000000007e811001f9002e600000002e5001f805c00b9000b8c00002e200000055765d400000007dee1b81f600136034007d4007d2dfb7addb7000031f37c80000000000007c4000001ab6eda000000000000000000000d1f0b65efb61ee2e0b72d8b5001015d2d77b5354d1334c80000173000000000000000000007b0000000000000000007aed6b5400b52d30000000000b4800000000000000000b44650017200131002d0002cf002ce0017100000b34007a800000007a40000000000000000000000000000000000094001304bc0000100000002d000b3000001e80000024c0079c000012e00000002cb0baca4b4db3fc00000000cec9368000000036400000b3001e600000b20004b000796c700000791e3789e1002c65c1e077dde77400000000000000000000005bc0000000000004aec5771db0000000000000000000000000000b2000d8000fe002c4b0ec200000b0400b01da5b8000000000000000000000000000001d935c0000000002bf5b6be0016c000003f5d8001d700000001d62c4fc2c2bdaf000191d5000001f6bb000000000000000aeab9002b8adeb6ad6b4002b3acab1ac000abc0000000002ae001d40000074d6b00000000000000000000ab4fb002ac0016a00000aac004a800000000000000000000004a40000000000fa002aa00000aa5280000000063189d2aa000a9c0049c00001d1a9aa5498005a5254916800167000d659aa41c6a3a8aa174000,
0x100000000000010d0000015c000000012c29394000006b000000006a0e800390000002206cc1000001580000076000000001008400650000002f0808b00000000c0000001084128000000001a73a0002809f39000004300000338894e3cdd935080000000cd800cd40089000cd0000033300223002225073200000cc59220221cc0008800000000000000032f00191000001ff2e640001a09f00000cb4005009ecb00000000cac000013f2fc000021f00000000000000000000000008780027400ca800228408761c0010b0021b0013e1540000000000542721a0021963d8e00075ca50aca04a0fe1800000000390f87485d8dc9f260000022488c9400632162f800c921562c00c8c538500042400c88e24f58a0021300000000000000000321000000021200000003208440084000001896220f0031fc7800000000000000000c7400c731b2f4000000026c4900000838008349a0000000000c68000031961c0000000000000000000000000000000000000420000000083073618000020b0020a0020919c00c6317c593c3871500314c4f128218500207c44990d4004ec00c40661f907000000018400000c3c98000000000021f0e60c0000000c349712000608004193a414000000000000000000030c0030bc2b090000000000c22068170700306001816030500304c0c000000000000000000000000000c0b0100000410bc00000c00005fd39bfc0000204002fe0013800000002fd00000000000000000000002fcbec00be800be4005f903002f80000000000000e037ef7bd8000017d5f000002f580e02bd2f3bc80080447802f14dd7b0017a2ec00001ff7f800000005e496002f0bbc000600007c000000037886000ba149fdbb9fcbb4dd2550237000,
0x1693860000000000000000000000385e10000000000000000000000000000000000000000383000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc00000000000000000000000000000000000000000000000000000cb0000000000000000000000000000000000000000000000000028c000000000000000000000092f820000092b8100380dfc000008343f7edf4ca92400000c91746d1704d110000000000000000000024891e46915a300000911a252b7c288000000000000000000000016e4390b7bdeb79de37700000ddb75dd373dca41dc64000370dbf6e0036ddb000dac00000000000000000001a18ff6ada768d9c6c320c7318c58fa3d8f23b6823a67cc48e766000000000000000d96388de368d7648d3638cd498c99e3a9483a400000000000051d9d6719b8c59a6650e8c0a1d8946d84168bc1d1e80030c431e62ed822d0ef5fd7b5d00000d735bd6b5900000d601c038130022c51404008070000066357003560000000000d54000000000000d50000000000353000000000000000d48000000000000d44000000000000d434f0034e00000d34000000000000d30000000000000d2c0000000000000034a0000000000003490000000000d23470000000346d17440000000343d080000000d062b003400033f1e0000022a000000007716b3e00000cf400000008a73c8a00000144000000019750c0089c00000e81648d0000000000000000000000196cecc2000001300000000208240000000000160e72300000000398000008108d95000008980000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3b8de338b000000000000000000000000000000000000000000000000000000000000000000038ae24000000000000000000000000000000000000000000000000000000000000000000000000e21a5e1c0000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_Sw : List Nat := [
0x12e678404945212464290f0000ddc3837c2e26a804945212548290ef000ddc3837c2de680072943408f9128000e09c93a2764f05e4d080528c440878a303c008f000100c374b406d0006bf8f2118f65dca48091925148491a40269c7b855680878ab20335401521927550684932a6292494e80d21cad142d38e52a000d790e4225dc049e035480cab21e00a005219a1292008030dd2d004d58953430ac0a898c55e3c8c59055ba00cd29e03c2788f188f66c1b40222c530c88668f11e03bc2900928a890003770e0de5bdb7f70ee52ceab200a004ce1125ec684a480200c37492000e3cc3d8b80441483107ab100a004cd99911abc0a480200c37491800e3cc3d89804414835581fd0f40140099a3308bc010061ba59c0071e61ec440220b55e04d592b1560abc00212a68b74072943408f9129e33c4784f00000e15fcbca9834089407294184011160420001c0b71702e45d1392744ec9e38f9a534ace5212416f4de5bc37771cded12800564a55ad2250009fd4a35944a000bda2c6b08940006f28a01d9614502a0714c0c168e16c26043000c34402e668a03d6f1a5672d85b022e0748b14a2e45fed000078744a01d961456ea901b7b8e52a895a204c5c810d7f80061a0857034101eb75a0000f0eaad4a007658515ba3706dcdb1c729444ad1021aff000c34171f067e1a570b42001e1d54ae40ee73c03b2c28adcd1fb6d6d6da9c734c000c342bae768c12972343001e1d53aff6aabfc003c8698d517f80078cd2da9aff000f11a53525fe001e1b496a2bfc003c0690d417f80077cd1da7aff000ef5a334c5fe001ddb45696bfc003b8688d297f80076cd0da4aff000ed1a13485fe001d9b4168cbfc003b0680d0d7f80075ecfda0aff000eb51522a5fe001d5b3e6bce38002b5672d75c7000362cb1ae38e00028d86b5671c003142ff67cd1d153396b6d399635767ec34a234d5fe65c1d22c6bed15a2342680003ddb8e,
0x13e2a2cc9b3f5b4b65450bf4545d4ba1621c6d0575aea538899a48c800ecb04105c3da1b05b85b16c1305a84316800186827066cf83b051698a548588f2461086491742a001bb9770e259c0280135e6b8820023024156e8033c05240071e010c399612300a004d39113fe20cc69352202906f0f44367dd71a901c8d0852902154874fc9f8526431a18c800ecb04105c0d82dc2d8b60982d4218b4000c3413b3e0ec145a629500432403123084002d99770e21a95737b6f2dfdc7b94248014009ab2265fc7b33111a2e817a170f4254543260125147108f20ab7401800e3cde5bdb7f71ee50bb86a00a48cfa11f0aad00640076581703605b09810c001ae54caa1552ac55d6e4529100265a0921232ce0010951721e0152591021e0008310e8268f80280143c4408781e47c78c3685223a1a19f00928a388479055ba00c211660eed302d38e52a000831770e0014d7a43026490919670008490851747c1483681e24804d219a614028c049451c423c9c8ec0048f8031fd5ba00c003770e0de5bdb7c704e50bbf1e42041d2b80928a388479041d814836885146001bb8707285de9a9070067f40101e246214368520125148491a3fa018e88006ee1c1bdb7c2efc7a0941901082906a43004bc50000000d0640451d6287f4049456529e97d0a53163c8fe87a0001c1bcb822ee41c04a3e02600cce19b3340038f21021a8791801722004c019993300038f21061c42d019045ba00c0101721e6049c9ad001c798732c212780822dd0060080b8a33024e476000e3cc3996107292014a31ac4b4c2d57288668a7d9eb4b4aec1d569c144473513b4a00478000806600ab0df98f012514291490088b0d09312644cc9a2b21a22fd151c9326cfc900e368234872b452cc1dda61e21a8305a39e1242391a11aa3402087b855680169c72950006bdbbf1e42278c0494531e560290cd000ddc3838a2ea78804945434550290f1000ddc38380,
0x10003216c1ef61a8a4b290001ca516b1342664c8989d03180301f0db128370fd8760a264804945428a55a600065b1f23f48290d2298a4800e0d0ebfd9c6ec7dc03b2c0b4e394a8240ead00e582268aa682c34939007d9f9cc1ccd18001815b8c34003146f56e1532aa13cab1571ac3a0280098033a0a95522ef00a0052724d498bb80071e01000d889f347c28c0010e8263751f0a3002078010c900c374878030841b45e9670088b1be2173ee7e52900007a1c4c69f323c155a00076584383605b09810c880821682d45b0b726a6342f00061a09c198bd19acf8408113205614ab470000f43897542e7cc8f05568001d9610e0d816c260432202085a0b516c2dc9a98d09c001868270662f478b3e0d20590e15452ad080003d0e25ccfb9ca5c47dd0d85f30285c1b0e468401d9608221c1b05b85b16c1305a843168001868270662f47833e01e030c711952ad000003d0e25c4fcae5524431a19f943a13c2e0076582088706c16e16c5b04c16a10c5a00061a09c198bd1decf80780c31c5494ab400000f43896f4a40111606d19a3c07780061c5e0b947b4960615c2b756cad55a2b3000c3aa59ff0146c12d94d29852c8a00061d11cf019050414011811102d1c000c861aa54000711405e5581ad392061629df3bc774ee000490cb6b41ab342b306c03825a14cb813f0088b0678ce1360d81e95713a001bc3886f45d9bf0700da64c7d30114c04c019262f22800280143c80cc988d1740038f00861cc558db2300ac48d380500251888af20c42957c928001c780431563601484211326724c9b3f00ecb02e06c0b61302180054caa1552ac55cde8d60a5302014d597f08a448bd831180d04468ba0f42541809f454008bd1240020901034004a0e5a102b050d0c03b2c0b4e394aa9b118d254ba9e284d294b02368e00186800e3c020503123596d6dddcb1485a002a522227fc520de14a4080010e62ac658d803248490291f2,
0x10866340903a038334788f01de2f400071357119bb04c37a2dcffa4b1e20001e03a88d1ed8704300ecb02e0b40d83702d894098404218db001740d71ac14a4c82d08271ca540007135e4c42e0b400ecb04113520a048360dc0b62502610108636c0030d04e0cd9f0760a2a55a6000079d489db946ee44002a1e226c1942b30294c20e0a2239a89da500200c90c428dd0021b591ac612c4500494565eb558f1b501038477100142909c729d44cd252b963218d0c0222c3424c499133268ac8688bf454604900e368234872b453c435060b473c2484723423546807b85568078c03b2c0b82d0360dc0b62502610108636c3c11016c4140900061a09c19b3e0ec1454ab4c0000f3a913b728ddc38135010818a711f0aad004b1142c21a19f0000780e89d8a535a41403b2c20a6042e0b40d83702d894098404218db000c341383367c1d828a95698000a113b728ddc382463584412b963218d0c0222c34278c02801196328511a53406a87b855680784908e46847886a0c168e4c499133268ac8688bf45448071b411a4395a285a71ca5400142276e51bb87048cdecd7905010609860000780ea2354a6862dc0c01b6c88dd1b235468003a903c2862d80525c3766e8dc8ee1c20204b000074511b030f078d0e230b510a374009c6004df403b2c482e38b015f2bc5743433e00c4156e80345c7ec51800358295578b45d8a8c2e00765859828a950eed30b015f2bc5743433e0006b052dd114635196ad06369bc5d8a6182d1c880b416a2d85b9ed26aca1653114c85a013b3e3f20cd768b93fab74018191102c8c19b102814c493174d20f0c89ea41e9c981a560125142906d3ee3c8f9817146544ff0ea2a62a8810a52ac20cf20863c05cd099bc2920280683a0f0918b69d95f894d229d63aebd0d42445786895d8b001ca503598d18e318628c444aa540030e0065dc83a476280f50b800190c3413b3838ecf800343b66ac0d69f9,
0x1ea4d81bc37a6fce21c73950784e866ad34403d40729433e1311c99e44a001c706b4f49f0b98c901ca511e84c4788ed1d2250009e93e17517a0394a384706029c59a434630c2623844a003a914227491d3d27c2f05c45b80a714e19c2b82001d48a113a4f85e0b78b566e5cc072940d631c630c51888940484c28a504ad8006c0e55961770b87fc5a8b71900345b01520a438841610d0cf8001ad6c0294219ff16a2dc6400d16c5108298d21010cb086867c1703bb4c2160003884c03c43c018dd00292c010063e6108648f264a06420a2a0088b13f0f804401d961310983c0778820d83345e83304ecf93ea7c4f6ca83888068a3c54a8000e22908580200c0788780310a374009230843244790b0a21d9a6004458725bb38e00ecb09884c1e03bc4106c2b0a19998b832cd2940190022205a3a8343e5d8cab48000c354a8000e2290500f1000c34111cb68a08146b40000290d48f0000c340d28e68208146340000290d38ef000c340f9c867e0e547b42000290d2882000c34731cc68c0a148b43000290d186c00ecb09884c544a85501cf0001c4d64cc0b801d960821aa1dda604c2c057caf15d0d0cf8000716c22942180a3602d81d01c31a534a614b1e010c000713561305a0d50d81dda605c000c3413833098a559f0ef0001c4d5c461e0570360c801a2d81d01c31a10c858510ecd300222c2340901028443e5d8cab482a88700b069684464a918e01803da02950001c4d589f1de028a694c296000a214227511c640b41907b84b05c000c3413833098a559f0590e06ac0d93c0103842d80d16c5108418d086d3000071356d822306c0146ecdd1b9000510a113a8c816c381ab0364f0040121c23b8ae059698000519c93dc9dd0a80445859ce29c4386708858b92206341d01c61a09c1984c228a559f0000e26ac9d8432b82d4069bd2161443b34c0001716b9ef61a09814b3e52a011160c90040180f10f0062146e801,
0x126428c001ac6fc29499ab223a1a19f04c1a22fd151d03ea250fb0b42ea34872b452642e45180061a085a080f680a54001ac629676dc5bb262000519fc61a084ba34101e7d1a0000358d85a5b4856242cd084c6ccd9db436944a000bc908012130a285312412416800696d21bf37d4fa2dc098030c4184230830e80085d08d05e0f4049450920b4072940d6130638c618a3111290d45e0148810e1f8c505392a03006ceda0e22a2b82c34929010d1899d210018239050021085b90b02a06420a2a0160b99f8140420742bb460181d4488340f6d000884b00038cb134161a08c280481dad1d4a80035a0dda513f22804c0194633866ccd000e3c0208691060874809803460664cc113004c14bd912001c798b32601042c871a305a1240222c4f01781f084156278049453261300075227ed21bc37a6fce21beb8b2ec42c010950f42a0438bb14c2b03f00928a19c3200e5281ac260c718c31462225000d59bc38b00c02083977210014d79ae35a3b00010e860414040e014e0d03d8000740f1a4b4a27e3c41c03201ca50358c718c31462225012130a29412b60019639568ede8bb8ee00a93cd300021c4288641819a0600d96f312170eda0e22a2b82c349010048700a70dc069a09480868c4ce8150006b5960a127e2dc0100603c43c018851ba00491a2d4906f02d80d02a3b90985c0006b41e84303c43c018dd002780010063e68b5241b13063402022a1900340aa6e6323e01134510c71c1333e00010d868592cad305b80035ad802e0c344a0394a0643d864897089260b3c33804458a045483f02015830072076d0c420ab13c044258500900d5a380928a64c2e1ab0364f077008210264660cd02a06420a2a0160b99f81d0ae0f073b490a28a4568e668c05010b4100010d868592cad314a84c0006b5b003c16e011160bd1922dc0c1df3bc774ee1ec16a5ccc9289282024a29930b86ac0d93c0104207085b01a2d826000,
0x1628df5c0b830d64800500d16c1741a0f10240b43a08312414c268661664287a03b0e424c4e0aa3261300075206ec51bc37a6fce21be83c630c69c0b834fa1b46901300674553a0019a8786903a26805d018851ba0040071e358d58019ab42083885807658169c72951e03bc4106c0006b0d50a41c22b03f1930321051501d0aed180582e67e05010b41012130a28670c8284fd10802212c0005523cd0186823058d1d4a800ea46b1ab32262a6ac690670c82f0588ed02212c1613421c1142c3490c21882300202e3740082904ccf8031310061e0180404540a80fb3f062069a0837044d15a380061a394672191a46c803b2c0b4e38780ef1041b099809098514298921428ad3b174210050858b02401ec708e014ea54002473591949f83926a4340980355640c028012202985d800e3c0208500341c841919340264a49b9272f8498bc9252f000109310624c598f0052620c8328630e60bcd381e21e00c6e82c046d1c0104720a1c02cb4c00c4900081c04a0e4158280088b08405e07c03007b400be1500b06968413c1f810094d0d4a80048e0e58aa7d3561acb937a13e394151d461eb210b08a000c341700b52acfc002478940e45227d3561adbd8d25644743433e0983445fa2a3027d56f8943ec2d0ba8d21cad14990b952a4005083a0f07f0518b7210001239ac072d858adbb2160111602f0e61781f00c01ed004215a2802e0cb34a15627808881012130a28380642841d1f10ca18c8400b1140a8d381e21e00c6e82c046d1c0104720a1c02cb4c00c4900087804a0e5a102b050d0c03b2c0b4e38780ef1041b19f80061a085a0a9500091cd603962b6ec520b7048081a000061a0840a0b768201d9605a71c3c0778820d828c5ca24012130a284905a030719d52002841d0782166108429500091cd644c072d85a5d502400903a80061a03da0007658169c70f01de208361330284c54a800358c52cedb81c648071b41,
0x108635c5893421c3d83f83c1ced243086208c20ca200202e374009173140cc13b3e00c4c40184215021c1783d23626c8e0be0e2201a28fd13447da19930321051501d0aed180582e67e05010b41012130a284905a0303a8000ee3542e34c61a08048946680a540075206e9f4d693e27452c0c01b6c6d88007520788f9212462825249a10e1ec1fc1e0e769218431046106510010171ba0048b98a06609d9f00626200c210a810e0bc1e91b1364705f071100d145607e32606420a2a03a15da300b05ccfc0a021682024261450ce1900884b0a0d1c000771aa171a630d040245a02950009f4d6b486ac47c500130c4184230b03a68140291021c3d83f83c1ced24a5204380cc80104720a004b79890b8018988030f02a04386320c1104801f10a51c5789823626c8e0be0e2201a29930321051501d0aed180582e67e05010b41012130a2a213d62e0a1922420459a50000aa47da030d0721bc3304d0140345b0430ba0d1a1295001d481ba7d35a4f89d34928c0303a02d0ea245a02950001b64027d35a285a41441d20600d8fb130028068b60ba0d00075206e0f09f23e4849189d34910a3a40c01b1603ec578981fa2680500d16c0e82e8341e2c58430963c00d4240d223e0b43a0830181d54a80e5281ac260c718c31462225278000341c610a3740081c67cc34100246800018a06d2ee0dc01b4a35642c5607e3260642081d0aed180582e0280840484c28a19c320a1288c68fd10802212c161031f442c010171ba0041482667c018988030380c02022a05407d9f831034d041b82268ad1d4a8003566b050a106ac348072941a40e8430963c01ad1299303a15da31e827c1c44012d0a605010b411b00e00582e67e4ac440190828a80484c28a48006075048d000b06a04a37c7cb420201581597d2500080b8dd0020701482667cbcc9b92906e089a2b4352a000d58376282850893c0088b0840831521381f05f0a813c1f800,
0x1686a540037aea4cb4d5b1513e1ada33446a80d89d0a30c61a00104720a1c02cb4c00c4900081c04a0e5a102b050d0c2a91e6800b011b4703006d60a0c290028068b63682642207d0f81955cb0e0108340037aea46ad8a89f0d6d19a235406c4e81e06d2703ac02910352be0468d31ccd180030d0500acd3936174078878031ba005a1800e3c014521ab62ac8d8906834e078878031ba0b011b4700411c828700b2d3003124002070120206800941cb420560a1a182a1140018682e67e384478003596dc29013006ac4a9a18266ac0a898c55e1b4290f2316024a291f43c90d2b8d117e8a88d9011b63705a163218d0c5ca953c61080222c2107886a0c168e784908e46846a8d011d0d0cf87b855680130990a30006b05288f00a4450091a2122917ba79434008031045ba00c8280108423c71000728e01be1772184180206d23e46cf81f242c0018680f680b6c060495d0ba408867012130a291c52a000d6582b096485032312825051981000aa1bd0a5358a99562ae2366fcc78d4182d1c99004458420e29c4386708710b914646d4a800b09648501ac6461b48e0044584201785e0e80300788406c0f40588a05469c0f10f0063740104720a1c02cb4c00c4900081c048081a0025072d08158286863859f8ab0fc04440b47000c354a800359612c90a06461b45211b02e374008290040180e1372520dc1134508c1889e0d21c21a01333e0006b01bb561423d87b144001d481ba7d35a45c8f8340f61207694b0000dd3ef5235a4e87b13421c3d83f83c1ced247d1032505f45509c1260402b00202e374009173140cc13b3e00c4c40184215021c1783d23626c8e0be0e2201a28ac0fc64c0c8414540742bb460160b99f814042d040484c28a19c320110961402403568e0003b8d50b8d31868280c01c81db4352a0001ba7d35a4eca20aa2483d0850b302c1a83786609ad084e0930201583020b1ac0600d8e90140345b149,
0x1420c643400208e414380596981a01602368e490009972f40901034004a0e5a102b050d0c7088f0006b18909f0da2a00b0696840402534306c0bc1e86d01803da0011102d1c0030d03e0a87088f67e2184b0c801a2e42a83207002c291170f2a540006d06e9f49d31312818cd99062742d80c01b46e8d91aa340000dfa9346286154430961901540500d0f22500006d06e9f49d13c2842e41611c05a0d03d864046d1c0030d1ec120768e111e45c3c8000da0dd3e93f1284d0870450b0d247d1030c4118859930321040e85768c02c29014042a54263134d00080b8dd0020a41333e00c4c4018780601011502a03ecfc1881a6820dc113451c22c44d0f600023c8bb0d128525192330f2000368374fa0f0a085500411c828700b2d300306805808da382f07a02c290044584207984e0e80b41a05d01803c2f90a166199350160d213c4e0930e49b40804a52a4900081c0480941cb420560a1a18e122e1e42a820680000368374fa5044f8941280b41a07b0c81207680035828191d8206e9f49f8b403006c319060883590589313813c6b89a0c81f8558044584207990a166198268e928e003a9381706e2d8986d2e05d81b83c4fad18b913d150418318851fa2683207e1082bc4c0440140345b05d0f60d01687409c003a937d716c4c368370789f5a313a2e61b40500d16cc742e83405a9c18e2d165c5d8cab4822c840f5a21170659a52736405c911977450d2c3683a2723b01907305e2c9920a803227c180950f48a96732b4fe074458d32703ada300e5281ac262250088b08405e09c0f82f85409e0fc6d0fe09203007b403ce4f40b0696843fc44810094d0d4a8006f5c78029ab62ac4c4f9070d628c0413a4c08344c8cc146001bd75265a6ad8a89f0d6d19a235406c1b4072941666153582507202806a5f4bc974c186d0d6131128044584202f04e07c17c2a04f07e3687f04901803da01e727a05834b421fe2240804a,
0x11b23ac9c2c34182b44581d13a33da30021885b908916244509a52fd57e490008782581d02f00c01ed00b620a09a1bc1cb4203006cb6b181f0650ed18815c2301e07f2b2d247494725e27054810094d0c072940640e00588a1201f4220080860480a8a167e0005430d1001c45f15568aa551e84c4788ed1d2250001b4d693d2ea314669ac4b0c250100062ac6487329012310f31d762a5880404302405450853028300000a861a069a0a950001b4d6c4e4f691e5b8c10088b02b9590fe0f0460ae30e455a48ce13668c5a8b612414c0a0c00dc38053b410002a18689601010c09015142a54840000da6b49d13f17e011160572aa2f87a87f0782305718736cd24d21e927c1c4ca0f830c541a29082ae2740e88b15a264da3460002a18689601010c09015142a540006d35a5045c80a01a2d80a8432a06187c02268a29c7006e034d042207d12007d9f88e12e3402022a0006b41c8a112c2502a800150c344b0000da6b41b8a11e02a0001a911e3bc5400034e208410a80006943606c150000d185a0b42a1c72950006bc3b8a111e1dda600014a2a02e0d50006b6660a10140345b0150861743d834122081a004d0cc1bc1cb420761c8300286860001b89f35a258072940d6130638c618a311128004f85dc2b80e5281ad1299303a15da304c3d04f83888068a4b429814042d046c0380160b99f92b11006420a2a52a00036a7c142250509f8094180143432100013e34eea427c320044584201786d15227049872076040253431080d81e80b0a42ac3f064022205a380011ec347b1170f21201a89652a000368374fa1540b10a166198268b90aa0c81c0f40d40943410e08a161a48610c4118859930321040e85768c02c2904c12414c0a02100405c6e8010520999f13100665cbd0300808a81881a6820dc113451c2d080008f61a1b48b879128a540006d06e9f49d09614004c01aa91be014009101483780071e01042801a0e,
0x11384b80006d2ec5d1beb834f21e01611c1fc4c011b470002a1868076581dc3208f1041b02d0000da2813b86b0088b08405719e2751c8c309889407294164304b813f03a22c56899198d183f12b1104604381913e3404b88e11a0202181202a28515000150c341700b0d6cfd4a8000da6b4320c60c64389518815c2301e1915a4d245c8b11740043c1d81f84ec370c002814c96b4103006c6b1070761905909711cb1c6b8bc06a14011b470f81944808a0002a18682e0161ad4ab3f010048508e8086054468000da6b53b87e33e1311280e528304b813f1b00e0958044584202b8b211033c4e81d1162b44c8cc68c0d81e91810e0644f8d012e23846a2a0002a18689601010c09015142a540006d35ade8359712680089b0ea1b20e0030950f479444249494014008cb1942885b0c20fc2100222c2101ac2622519e2740e88b15a2646634606c0f40588a1201943e0180362fc6b107076180143431ae2f01a8500463a19f91810e0644f8d012e23846a2a022205a3800150c344b0080860480a8a152a000369ad4f6304868130065a4bf2cd27e074458ad132331a31272f8494bc005220448bd87a12a7944401913e3404b88e454a545c8b11780d42802368e2e8008783b041c1d860050d0c000a861a2587e13b0dc3053308d01010c09015142000369ad4f691c5f8054a26a57da50350bd40010e636c58048ba2689505d8fa2064a0be80200c0038f31b646010040b90d018431046004018630d921c3f09518815c2301e07f1ead246212c002308072941b41d02700c01ed00cf84c1b06791296e422458911426945b00c01b57a8282686f072d08eb13b0dc3000a09b19c0111605718a0d81e8b50640e00588a1201f42233f210a55a0800150c344b008024284749470140345b0150862e45f8000da6b49d08d14004c019d22d46009317900a0048808d1740038f31264c0208500518c0148810e1f84ec370c14ce4a8468ba,
0x1032a55a39310060c02022a05407d9f831034d041b82268a05c6e8010380a41333e000284d596f03a011161080bc1381f00c01ed002f85402c1a5a104f07e0402534352a0640017613e0240484c28a0740006a03236436800150c344a038016148322950fc0640006d03a434098032524dc1b9940e22f8aab452d46015517e00a4408997f08a2301e07f2b2d24759381a622c0e89d19e0111610805e1b44c83607a02c2907852ad185c82b050d0c1602368e310120206800941cb42002070b21426940005430d0b201d960770c823c4106c0b400036a7d032028068b62a0618f493e0e2201a28a71c024829814042d042207d0640e00582e67e2384b8b211006420a2a010218f002904c01d960770c823c4106c0b47910a03304ecf94a8120f21540006d4fa2842c89f0322205909711c0c04a87a00a440870311801144603c0fe3d5a48a20142d84388d16e1f0328440fa0203580d0640e0058520480801687409c03007b400241e42a8b90560a1a182c046d1c239050020703805969801d960770c823c4106c0b48a8000a861a0840a09b19ca55a08000da9f4b98991f66103d818036520ce800ea4d241e03948c9009f88d2928c919800ea40f12314110e02932a613644e93194e624000a234662ad241e86b0140353a9ce6766e0dba122e4cd543977450d2d389b541e020090790d60c81c00b0a41b4490530283001897c24ed04f5191078230229802d404c8680522080cb497e1a622c0e89d2aed180f10f0063743d09524a5e01809f1720ac1434305808da384720a0040e0700b2d3003b2c0ee190478820d8169a4800150c342081910e461152950aa00036a7d2de1e00500d0746d88a987088288318654c41f40071e68cc4c84b4a6b40e435804458420cf03607ad942622501ca503c05717a03007b40020129a1800150c34358941b00e0058520c8a540006d4f49f03f03607a02c2906452a0111610809c1d06d04f,
0x15283687f04904230c262250088b08402707413c1f8ff1120402b0600e40ec0a0080860480a89600ecb03b83811e2083605a6860005430d01215d4a8190009f1a483c4105ac0c01b160b259391901ca50971300ce044258500900d5a38c30988947f8891f62bc4c0e80de1a80b0540be0111610804e0e82783f0201583007207605048875018d01a181952ad08040430240544b0076581dc1c08f1041b02d000150c34048570009f1be0210de1982680a01a1741a0f10dc069a0808024258350160a817c0222c04e0e85a8b602a10c8401952ad08000a861a0242b8076581dc1c08f1041b02d0004f8d249d0140d018431046160008030c60c64182209003ecfc871e64323380a0215a88807a84720a0046116f312170428fd1342bc4c2cb27a0583506f0cc1340538c710e1c840f10dc069a08350901402581113c211a38080860480a89600ecb03b83811e2083605a6843241e0e76920005430d01215d4a8190009f1a4973074029c6b892101741a0f11221d40603e0bcd003701a6821343306f0d40582a0f36840ec390600ac0401f8a9032a55a18080860481d0c217a25803b2c0ee0e0478820d8168000a861a0242b8004f85d4139240481d40603e0bcd001286a02c15079b420561580803f1520111610806609c0e81952ad0c010171ba0041482667c018988030380c02022a05407d9f831034d041b82268a0005430d01215c0027c3560e09a10e08a161a48610c4118120750180f82734000405c6e8010520999f00626200c0e0300808a81501f67e0c40d34106e089a282c0960444f084032a55a38001426acb983301ca509792e1120402b02b204295a19300ce0442582c1762980291021c1142c349294810b2143170500ad34a00405c6e8010520999f00626200c0e0300808a81501f67e0c40d34106e089a2b470002a1868090aea540c8c30988e1128004f86acb88271720ac2b01007e13da182c0960444f0ab,
0x1004c092aa99674d20140a303602c120206800005430d03e0a80ab3f0327f87500083241d898181ac41c1d8931120402b02b204295a1a950320380c00d1ae2f01a8d22d2bf87580500c32c650a216c02c698e668c0080b8030520999f028262004180404540c40d34106e089a2800150c343682102a3a0c2a0929e01c000392769192031205c3740300082600c0180b00084c008010160008780600c02c00007050dc85438e02a001578276e2e380a80055a0792038e02a0015581c47ee380a80054e0440e015001c7c0580b022a540037b036384108a80006a80a852042002db8110300346b107076180140d71780d4280230f83a00d86334e078878031ba4800600f68005834b421722a81f810094d0c5609e022205a384720a0042115b2821443b34c52a06404800150c344b06502a0202181422e01c0700035a08446891040d00000a861a2583e0650140485b0870881f40a8080860508b80701c000d693a48c06cd381e21e00c6e92001803da00160d2d085c8aa07e040253431582780888168e11c828010843b8288766980bc3983201c02c45295032024000a861a07c4833f0006b5a381503601c0024901a0340380028a048090070000ec0a07901c003a98070de1982680a01a6908a06e034d0404207078258350160a817c0222c04e1381f02116a2d80a8430284200ca956840005430d01215c03b2c0ee0e0478820d81680027c01c69c0f10f0063745c92f2e219c0884b0a01201ab47404334008ca196755880b64569b0a78c2258364398360160b99f80e5283687f049186131128044584201384e07c0842783f1fe224080560c01c81d80808681d0314e07801d9607707023c4106c0b4d0c000a861a0242ba950320013e13b02869c0f10f006374b886702212c2804806ad1c010c42dcc7c91143170500ad34a00c490008c22585b00c01b1f62bc4c16b4101bc350160a817da10e825e364398360160b99f80e,
0x13a01183086821c02c228586923e46f8250720080b8030520999f028262004180404540c40d34106e089a2800150c340a81b0220703680407a0781382152a064070002e84e80e88500e1ec1a0fd1342bc4c0080280001c13a48cd5da483c0120285b0070ba0d05a02105808da384d0cc2cc9e8160d2d080406b0240c83982f01206c1202005a1240600f6800005430d03e0a80ab3f52a064070140000e09d3130080c89d1b30140492316d3b2914ed2c44880b8398360088b08421708c184340080280f44d0b117629802806220438058450b0d24520de1a43e46f8250720080b8030520999f028262004180404540c40d34106e089a283303a0005430d0da0840a81b0320380017427491d8900d0ba6105800a26a0e8168490f81942d81216c01c431823fe7802207d0641cc1b0044584204183e01838c108460c21a0870450b0d247c8df04a0e401028262004180404540a80fb3f062069a0837044d14803213560349180b02e00c1482667ca541981d0002a18683802a06c0c80e078000ba03907a028090b610e234038863047fcf002904ccf8000a861a0e00a8000724e9a493c4809181d08d0f8194050b610e01c3581205a1240600f52a39412020680054df0440fa0c83982f0da0840481b0320380003927427c1c0e50700901034001c0540c9be05e1b4108090360005430d074000ba0392760f0588bb14c0140311021c02c228586922906f0bc06a348108f91be0941c80202e00c1482667c0a0988010601011502a03ecfc1881a6820dc1134502a0e0001740724ec5083a0088b0840f43940cc2f85402c1a9a12950320740a8002e82865c0390002a18681f0547503e33f0720955f16b02ad08002474820b8a01c00088b08403306c1cc190650f80380d81d17050cb22053a60081437f0260052524905c2809b0ea02ad28000a861a1b41081819a014030cb1942885b00730a824a780b52a064001740724ed23038,
0x8020080a0000010000009200600e014040000060046300b00200c020090000140010e0160000180400042c048ba00c020000000120101580402a0018d00804a0240a8006300142280802a0019380306200c0a80062e0001500002a001898010ac005a18050012e80206a008d08028009700242c34900a00263808034d040280096e00c0fb3f00a002598000002a186803000280029d00360140881c00607813821000c500380f00ad000009f00604001a950016fc00816002a54005bd008030022950016e40283f00a0640038300615001819000e040083e0020640037d0082a40200090e014798040012140185e008002408010002a1868e61a6b096001568c1b4108635746880401407a00c0e8010005d00204a020224498720760380ca956860005430d1ec084240350004ec1b8030da0606680500c32c650a216c01c05800150c347b0210900d40400303a0501e8002e8918008a026c3a80c0cd026005c0b806fc68802806196328512470160009da4607a00c0501248e6e0dba744245c9119776787398525900a018880a41bcd2c0480d1a40b42480c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 11 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨2, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨2, by omega⟩ true x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f1 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_70699__k7.Helpers

theorem PEqualNP.Outside.V_meta_70699__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548241294100616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909548241294100616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_70699__k7.Helpers.upperHalf, PEqualNP.Outside.V_meta_70699__k7.Helpers.lower_0⟩
