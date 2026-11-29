import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70733__k7.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (18369900215343708906 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (3941133000 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (59592 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [0, 11]⟩], 12⟩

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
0x161a000001ce00000000000000c30001cd0009901126306e000000c500000000000074000108000005ec00000000498002620e2000bd125616000000000007300ba614c000000000248000000000000b00009c000000000002f2000000c4396c292f8001da00000000000c240030800000000000246488bc0001d8000e501e60e0f8000000003ac000004bc044e48140000000000060c000000ea136974e4000000970000000002680025b03071c130c31d2000000000003082b25a03a0000000060a000000001823a12c830000000000006080000008501239c6025817e2f85e8bc00095c000bb0000000000000000000000606c0800000000c040030000095819a554a8059298000000017f8004a426400000000000002fe5fa5dce3000000000000004a2000732fc174bec00000000940001210000005c8000000000024f170be97caf800000000000000bdc000000000017b0005ea3949017649c154000000002600000016e0007200000000126af45e638c00000000bc8001750c80ac178e223e0017880023cbc0e2a4c054bbc0000000071125aee5dabb0380004949247086f23a5d0b99720005c5759c32e0708e0800000001750005d2700002e80006fcdf02e37a000000005ce25d732e5000b900016f2dc6f1240000000012380037600000000000470002460a8000002e348a911712e100000000000000b816fade486b752111b2da18d208005b8b6c42240034000000000002d80000047e6e91f0530403805a8000008f4dca3c0a48ec000005b4b656c1b8106b5d1d2d64728e11b91a000b556a23636e001698005a4000001b62322586f8005a28d4000000005b168000468000002cf4660000000059c0006f0004648c566acc00000000000000000b5acb5942d00023036a000599b42d4375179690005a0b39b3164000d92c9362598002c858e8b85880045a594b20b04580d8070130200300080800c01c02804,
0x1000d580000000000000000000000001340620007e8006aa0000028d000000660003ec0000000000000000000000d50340003ea00000000000000000001f8a30c6800000000000006a6000000750007d000000000000000000000007db526a2000000006a0000000000000000000000000000000000000000002660ec0018c69ea2da7000000a28000595124c8000000000000000069a0003a2883e600000000000d30000000004c4138003e40009834b694000000001167c4f8000000000000000000000008a3de7b8000000000000000000000033b49196000c5b481f43287c8f8000a1d43000000628c498830e0000000000000000000000000002850700002c0000003dc000001ec000000003da00000000000d1c4f346508d140028350400039b44000000f600068600000066000a04001860000000000030ad0940000000000000000000000000000000000000000000f58f53d47a53f8006827a000023000325a01e71909f8c200025ecfd9f27d0009f000000000798269831e83cc7927b4f40002ba793049e00000067a000000c74ee9d99e0000000013a8001127953a00025c4b4c09e4000ced9d3394e6ce19b800000000000000000019b000086cd59a0f1000000c000018cccd99000000000f18006629c8000003c4cc0f08003c0000001df0002200000065e0019700065a0019600000000000000000000000006564b138a704de000000650000002632a4dc000ef0006529b53632864e774438860e477000000256000000003b6000001da64cc94003244d6000951d93b075ceb1d5000c8d913216400018f8000000000026a63c5fd8e8004d2c7000000000c6d8d0000000018c800630000001d40000000000062e0000000000000000000000c58e9800000c5400000252000e90004d04a18a0000003c093b1300000133b122fcc4400310000998e88003a05f4be1cf000274000ef1dc9958780000000187000,
0x1000000000000001f0000001ac0000000008017c001a5000001098390d60000000014a0000014c148690000000f6000000d50000000002508e0004900000052ca514900000000091000001091a31a80000000008ceb00007a0a0ae0000004220000000056e521d5ab600000000000000001d5000000ad4d12b4000179d4a100000d40c800000000001a121e51c0000041e00000000000acc00079340ac9d40000002408710d74e00000000000000479461460000000074c000003a5748431d1ab1000e88000000000000000000067d5800041cabd573a11a60fd56ba073e0001683c5580000039e73a0000014533c835ce39b1a4830000785565115505d048e69cc80073042c2788e72ee59ca800000e5085143284e4d54aa8144001c90d133a82d05045052a9c00391720a99c7800000a940000000000000000000824ce38e0005040038d71817022000716a90001094104200000020e00000000714a8c00207336e25c400070e668682a2000000002a170c0008307720a00000385280000003847060000000000000000000000e0800000000665c080040c815503804084fc0020353e000350280d20000037f6fc000001982080000000019e4f9be876404df1bd8340b6de8cb80000040c50a9e000de5bc196000ddd4e9026ec0000029c0166554d93d0000014d0ce00000100800202650c9800000dd4000000000000037400000046b736e4dc5b836f6dc80080000000db4002996d8dac000001fe000000006d4000003696d0001b3800000d994c000000000003650000014b93c6c8000002963fe000003630000000000000000000000000000000000007f8fe9926c4001b080052a4ec0029419a0009d0a06c0000001fc526001af9913f6001af35d13e4e49c1fa6b8001ad99026ed689b3590007e5490006b07e14898f3ee0014818e000a3c000000642302d0000000009a84e000d5c7f00051c0000000000000000000,
0x1000000b11b000000000000000000003fd7f8001fd800000000000000000000000000000000000000000000af0000000000000000000000000001fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f26bc000000000000000000000000000000000003f800000000000000001150ae00000000000000000003f7586000003f67ea0000000000000000000096000000000000000000000000114bf4000001143f37e4fc5f8000000144b0a272c057caf0000002086e1171b62b44a800000fbcae95c22c56c002c235c8991295a0000011222335afb84084a0000000000000000000000092455f6bec7d6fa9f4800444001f43e77cc884003e57c8f8c003e27c2f80003df7bc001ee80000000000000000000002200c487d0f21d438184ac9582ae559ee3db7b4f6560bd87ae6b1eb2c000000000000000001ea91443644caa9ab2a82b0d506e1566a436abf57c00000000000000d421a432861ea21742c2a8890947a669de900a7a207c401530840f43f8da7a0af40e3cf79cf3400000798f2de53c9000001e4012004054002bc42a0340180f0000000dbc7000f1800000000001e28000000000000078800000000000f0c000000000000000078400000000000f0400000000000003c000000000000000efc00000000000003be00000000000000ef400000000000003bc776001dd000000ee400000000001dc3b7000000003b676aed000000000ecdd9000000001d8abb000ec0003af08200000000000000001112a4eb80000075a00000000000ae8a88000001f8000000001b024000000000002b9126440000000fa00000150000000000d929e000a70000006983014d000000000000000010a0d815200000000150000000d714e0000000014c00000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081502400000000000000000000000000000000000000000000000000000000000000000000000001021632c5588000000000000000000080e0020340580900c00000000000000000000000000000000000000456460b18000000000000000000000402803001ffbfe000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_Sw : List Nat := [
0x14e49d13b2782f24d0039a72c858c57859006ad80100e26873c3700035fc7908c7b2ee6b00315e34c50cba1382ce2643d3b25609394aa3100e88c93a674445f5331ac3a0c3c618a776e1220534a0006bc872112ee0255b23152a9395800700488d111ac0060389a1cf024c8579b9a640bbdcab1f494aa08034f0188acf19802584b45d3aa0dc02d5e34c412470b99722e2110031a656c001bb8706f2dedbfb87729675910070048646e1fb4446b00180e2685f00071e61ec5c0220a41883d908070048610b1b06b26b00180e2685ec0071e61ec4c0220a41ac81480b000e0090ba1522200c0713439c0038f30f62201105b1f024c8990b2063e0010953469e0d586a1f0c2d249692c30078c00070afe5e5a621f6920d586841016af01e0000e05b8b81722e89c93a2764f1c7d1580b5785481e01b2385ccb9171088018d32b6456001bb870729d4da583561a1fc2081b312620c3986001d4ece22b456ebc8a3ec7d6fa9f4be8814fb5a4800564d29e53490009fd86bc9692000bdabc790d240006f34c03dd71a60120789207c7743685609400aeac6b34f76e091a522b75ef49e8bd0036af1a630d73cec80078769203dd71a67cef91f0c0a244295db0ac61a251cf00575652da5bb3048d25d9000f0eaada600f75c699f33e37c0f7a0512114aed84a39e00aeacd2b527721ad463bc001e1d54b0d080c3407bae34cf95f13df7baf72053be00aead0934c7680fd44bb5001e1d53b9e78ae78003c877cf11cf00078cef5e1b9e000f11de3c273c001e1bbb782e78003c0774f01cf00077eee5dfb9e000ef5dc3be73c001ddbb777ae78003b876cef1cf00076ced5ddb9e000ed5da3b873c001d9bb376ce78003b0764ecdcf00075eec5d8b9e000eb55d2ba73c001d5bb079d028002b575ef3605000362eb9e640a00028dd5bc68140031439e75cedd5d3ab796ee9cf3c775e6510a3b91980680dabc79eed5da3b2760003ddc0a,
0x12c82547f8325664cc7e2632a0ef05993a1c8abc9918b3921edda88101eeb8280db22c3e46d0c91583e04a0f700aeac3cbb02203f5df34a0065780717b078002d99770e21a95737b702dfdc5b9439c0498c127320931ceb176ca941589d127225d5600634c51c5d10069e0300071e6f6dfdc0b8b7285dc350052f64d0c31873106259100b57893918a2243e5ec003436f8dddbcb7b6fee05c1387716e31ca1762f802d5e24954e3945b0b956238d56000686dddbdb7f702e2cbb0712f67c52d07a76420407bae1b64586d0ac128000d72a6550aa9562aeb72294b201239e5f0bd9ce00084a8b96300e8b0b21630004188741336c01c012b62c858c2c9b652a1b82208408aec0031a628e2e88034f0180f04e04077c1220534a000418bb87000a6bd250122f85ece70004248428b9b60881b82c97c024a405889315e018d314717464cdb0035a20392534f018001bb8706f2dedbe3827285df8f21020eaa0031a628e2e8c91b60881b8268af000ddc383942ef4d48380349400c2c97b09a1b82200634c50cba24a01cc48003770e0dedbe177e3d04a0c808414835480036b6d68000068320228eb14494018d32ad5e87f059aa8494a40580000e0de5c117720e025688120188650c217001c790810d56cf4c189640240310b215001c790830e216ac8c934f01800c1896340064d1a800e3cc3996109560649a780c0060c457a003266d80071e61ccb0839ac00e69c8c2d16e6c79813a9618eb5de8de6da9a52aa0f398541de00356c00807369634bf55900634c110d600b5784d0c3187310625910c0120ae8608917623a4523b318629ddb89c080ef9271250f8ee9188eb0f6ed51121f0a02643d3b2091029a500035eddf8f21152a018d32b22ec1108e0006ee1c1c617549c018d32ad2ea110b98006ee1c1c1173462018d31431c2110b90006ee1c1be171444018d314323c110b88006ee1c1be16f43e0d586a1f0c2d2400070,
0x135c2b4251d96460038f1424824ed873112684d10da1c43a879a48000e05e4c30045343340003c07552a2334328e03408bd4226868891540000f3a91431741103704d36c0080195d01c92954295456018d3147174ba9532860008f82901f27a974e6150778ab0402146f84520500b5784d0c3187310625910c0120ae8608917623a4523b318629ddba4e24a1f1dd2311d61eddaa2243e210280990f4ec84e04077c03dd716017c2f45e0bb08aec0001aa14ad201eaad00c699571ea700189c92766ee2080003d0e0de5c127d276ab0031a6750a11c682d72c9e1bc8510000f43837b7209f49ea5d2f82643d3b2108115d80c0120ae8608917623a4523b34ba691da0eb0f6ed4618a776e72ca6bb924a270203be01eeb8b01240f8ee8911212ee295db2ac014464670b403c0f156abd000004aa1a9350af80075248c8fd0017c1321e9d908408aec0608917623a4523b34ba691da0c314eedce594d7724944e04077cb44280c0120ae87587b76a03dd71602481f1dd1222425dc52bb65580288c8ce168a40188af13c2c449812018fcd003ef00e008d70ad0940012323f2844ec1ef1e55a03dd700809eec0760a676e5e8493bb24617ddc9781aeee002bab54e1220534a000d0da41aa148ab007bae02e3087404676431023bbc1d4179da8006906a8d709f54e015133ab09e2fdd804604aec80000961ec50d5a907e4000009543526a15f01b001c7883a0f48c8fd0000d674ce13933766c0012432dad073c6089176203dd70db22c36856094000a99542aa558ab9bd1ac14a7380396a2cc4d84a8ff1664e80010e62ac6d94803358738221f03de96448bb15104c4e41a4768a1cf925c148ecd4598c4c0535dc88101eeb8280db68e4587c8da1922b07c0941ee015d58790ccec0880fd77cd29080ba2f60f0af0e054e001bb9770e2648038025a8b4cc9003400401a780c5606b00071e010c399617b00e008b396626c18d05930,
0x10e25ccc90032bc0382c963018135580020dc284c9000e3c1c4bba18016af0c30606920a81702302a0602a03e00c6980027b6fae0dc886c0e085c05abc0c2d24ba0d12b83c8ad8f13040018aa7b6fa5b8b807134e048061a74328610b800e3c02086ad43a4d845981201824c0071e010c6c02a0e41841d6980048c6e8001442844e89f45a5a2000b81c22de704e0028000511a4b4f6b2d859683d5a0000008ba0a407c2d02d0861889f004028003a934969ed741c03c590001211ad650468cc2244d656593800288d3ea9b1b07a98d318fc102541de000b9a6b452abe00a100773be75668c4d3b30016ec503616966b5471a7024030941d127201c011b416427c0071e01042002a0c630994498120183bc9318f4caa391580226c0038f008210c458a80356c01d682346d62c84f80021c4218c32600aac4698892129d473a9c3b29742114005a08423bbc0c85fc57802082604851e91e61dc17026048ec80681118a4201c90f1964384c3bb4d865c3637d00000562a2a16a40c4d1a30e6674713b303209d368690201a82c03b16c02d5e06169247d0683a07eed41484e694ed15d000ea49ed3e1760da0e4d689f2dcdeac51b600e5a8fe2c826a6c85889e0004398931a62a024579b615e00087413560048060ef24c7e4be9f83a0a3c01936456008c39893ec0038f31262aca58c3266200212e8072ce5980010e20c4220ca2b006a44d80ff12a00003312652020849890240307792631e5f8ff8033ec63458093001c798ab2962002083987016af0900b60761603502909c2e0a28741500ac3b05377001440bab070040138191007bc811da3e061c30b49768d28007522849049da7b61d60ac5039b309f0bb06d310204401ed202208f73936764d020aeb00aeaca508a7621ac1805d02a02d5e06169271125aee72ed29de000ea45092093b4f6c3ac1039b309f0bb06d6f661c0188b7e0a39328120188a1138930622bc03802,
0x10421f4180340ae230dabbc2e40040b8d403a355dac0701202d5e0610c05c5a49757407a4fe16a2643848f2a93044e0b39300e053c338785063f8b58f9694ee802bab048ec8001ad4f6026dc0a43549f035dbeb0e5cc0016e234660dda4720c000a234969e509ac83d2e401c010411b87ed3e2cc5967f93f9720006b53d809b70290d527c0d76fac390c1f2419238002c42b83814f0ce1e1418fe466ee9640171a80746abb50421f4180340ae2306f3bc1f00040b05f7720401c3b435eb0c0480b578184301716922dc858fa1acedc7120c0e652dd982911a6049a96500e008208dc3f69f11698e4ea3e44514a762015d5824764d28001ad4f6026dc0a43549f035dbeb0e432c79722f8d20650e608aec0f71ed4b02415d1f03de96448bb150e7c92e0a4766a20989c8348ed09918b3921eddab516a0c2453bb75166313014d772d4cfa2610f8ee9ab28d1dc101df081694000d69766f8294b200022eb957238a072b200b8d47640746abb50421f41801802aef07c00102c0401c3b42c2b113b0e734403dd70488143b05317a124eec9185f7725e06bbb803610405abc0c2180b8b4916e42c7d0d676e38906073296ecc379411128455d005756d280027b355606c3d8f0d76fadc09e1483e56881904e33c001446acd309f1420723e0031a6722824000708f55f9bb8f757c4cd5981539c3dc7c0c91f2d38f434022a0e8cf24d7320a402bab0f219850972760090130d11c202d5e06169286020973324591a53b20009ec389713da960482ba3dce503788101eeb8280db5147a4f395a264abc2a1161f2368648ac1f02507b8057561e4330a12e2ec0120261a2479a53b20009ec3896f2c8c21d0af614aed8b20f71f03247c92f34e1bd768293884c10582a00aeac3c866142471d80d80ce838bb34a7740013d8712ea5cc281641ee3e0648f925e69c37aec05292c9820b05c015d58790cc284b9bb007e0e8cf175694ed40027b,
0x1354290fd94e2f2ee8028db7560005032455c6acf80004708dd1b119000510a14473dc0011c23746c464669e4008050f70011747b40db4606ac35a297929cd117f9a10601adde00b5788600f15b2584554115a502018d30780ce361dd34a0006acba06caff6504f9ef0006f8de9bb5446f1c6000288509ac35c0727b805abc2be860ad91550456940800b29c781ea762e81c4f68062b86983b82a0009e2c206a6fa5d4f49e240c0100a00d0226a88316e2a62acd4800649d49ac8382827382182d00046c022a00000e8a23546ba0e09f142275160be0000022e95011b12c81cdd0cf0a61d8007526acd69aa03924a9384205024a1f1dd00f75c5f05f0bd1782ec22bb00005d4d60a539200d1300e200d3c06264080ef826ab00040792b845760000ba8a53565f00016e5449843e3ba5beb79c0b0714aed802bab324690be1201ca950000392884f8ba94235a69c0320e2ec19c6c3ba34c08c15026048ec9a50002ea1b04f9a41f00582fbb90200e1da0000725109f14235a284c92d10a61d8158a80e8515dc0cf02c53002abe26683dd59a51f6435a53b90000e4a213e91b23e4a94235a1b4be006738bc839a8e54a5bc818b534c439288cb21e0e50389677608c1517c0740fc0681110a1d40f81708c1b4cc11a1546a004826048ec80287b392ed5d583802009c41bb4694000d6a7c69e5e01c93f2ce0d586c007feff9fe80b5785ccb396135e003a927c2f00e49fb8348e5d0be03561a560ab9562aad240027c4f45dcb980b578180b8b49802584d7800ea49f0bc03927e91cba27b2ce2d48189a146ecc7c0160beee408038768b201087d0600d02b88c230ef0b900102e351d901d1aab140487029e19ccf9c5016af0308b72169fcff23000e5a47d0d676e3848f2a93044e1158020825a11729267a5cc1334a774014b20602e2d25d583f76a000d6a7b012df0d527c0d76f87c8b520626851bb31f00582fbb90200e1da2c8,
0x11e834800144706e441b9422804f93e86b4689205080b578570ad9152b4001bb3422ec9d13c2724ec1c50c80b5786185bba31f4359db8e233a1cca5bb30521384514a7621bca1089422ae9a500634c000509760d41c10a00000206c1684306e1740c8680440b0031a60300c81ab0d0c0860ac1572ac555a4800e3cc69c0383650e441b942aaa5009f17741e048061d36c63749435f1645f8ff89300e0096a0951fe0038f312630c8004003214ca5062686d48d159000e3cc39930032165a9591d252801c0116a1664e80071e61c00c8431b4166b0128467640f42f3b500043801b2935627d048005aa028d6a25448564001444809118724247cd081e9cc00c698162ab0001c242d8970070439a0c25c931471973ba7000180e3580083f0631c80c8e080b5780b811826048ec80a85407c0e81fbb56940001cb6148e5e13e9ad0102804fc952e81ace108a11a1588e9480aa408953b16940001ca474fa6b44f86b2eec4ce0ad324e640be9f800e0096a0dc3f4625ac000e3c0218db2900ac59891c02062d4c909a146ecc00144072508d68a12e802d5e0e03b0a69051a405c08c130247640540c0300d6ef02a03e0740fdda80634c340440e601eeb82440a17c2f45e0bb0ccadc02bab09eec1a5000073119239aa1485e13e87095e5bc068116725c1c809122686889154000004e116f38270000752073190608ba54c50c00aa5001d481cb60122a19910841802415d0c1122ec4748a476630c53bb71382008a40a30c14007bae1dc101df0be17a2f05d845760000d50a5ea4d84a80003845bce09c0000510a14642862e94d9ee5ac003a934388e3dc4ab724aa83ce61507788ac9c174286018d3209006929540c0120ae860891762270203be52a135580020341b87b9e4100850ca11481402d5e1863928c47587b76a8890f8840a02643d3b201eeb8730be17a2f05d845760000d50a500cd08fe2a7091029a500575600050348,
0x10004388610683c2cc0198d1604e85980000cc400431b20e400180180641f41b25d038525d88251a80982e006430699d9013070ed0100927760bcd12ba062ac00103c17e13dd83bc694000d58a10d9610bb8ac0a64104386511c1d109bb86940190c01e2006985600000244cd509620e0b42180454642062800ea40f1232456ba9f4d58a16b4470449423860190c1a60b8098120d305e61c1e02508cec81b0477783f9199f04410295d005128eada5000b086ac839771404590a0ac19244c0075207891922b5d6b49f4d5976142400000012a61b4168430321a00229e0d212c00142ea40f1a534c6ba90c6d827032000008ab1541b00229e0b63c000142ea40f1a635d4823689d0b300eb505683d1aa0e8690f44069c1a53b50060c5580bf09eec0072b10041280f0000026a84b10705a10c022a321031409838768080493bb0005085086bea40f0d5a7d6b4d7523245158034ec1d73ac754ea000490c3aa58813b02fc07bae0910280404f1d8298bd09277648c2fbb92f035ddc00d02275ceb1d53a851caf8141ee5492400b578470508660f2ec17caf85eee947d0d676e014563ab102d28001422ec1c4648042be050489524ac8407e91077c02d5e17641c19c6c3ba2ea6787091e1a2098123b239e0e81fbb50601adde34a000508bb07113e204f8a5a0f4ec89816469420407bae0a02505f0bd1782ec22bb00005d8388a515800d1300e200d3c06264080ef826ab00040792b845760000529ab128a298307b76a36c07bae0a0204c591669a368648ac5184cc4a2892648dd7a9430f21990c8cd3dc004a921c43c86d0eb49016af12a25349a679291a1694ec0000372ec50838b8372273ce78112a4c38a880f75c1220501d0bced461046764c28a73ba18811dde30b572ef5c72564203f4883be00aeada500006e1c4bcb4e8ca280522370005b1bfa6f378e2d9980006e5089f14069cd70a224346c0001684306e0d03113e,
0x101064c5481201899988b106ae01c012d403c594fb9930009f5a4b5d078d111f240072d3eb2d93b066ac850080065d906013070ed04d8d77700144a3ab4120080f1762c82e83fa770009f5a4b5d078d111f240072d3eb2d93b066ac85008006c48c989828c3d48e00d66a10825869196ae1dd80b5782e0510652a41fc111c12ea6181488d114529d88320300c03e8e5218161093b40e884ddc00634c23c7d9a57720144a3ab08e0d9de34a0009f5a4b5d078d111f240072d3eb2d93b066ac383282ec02d5e0b61c6000bc1702ec5d242175192fb8001424f41c4b21400840340888720a12c348da4d4a70168000022e88d87610609c41101590003a9328688d31aa3496bad3c1e15209e2fc18a2c7607c07f16b5a88804a40a001c78d590d26000cff2304bc299db96a17e13dd8020124eec9800e001c78d58042164e80188c2300d823bbc00aeadb3acf3e08804a40a000018d58042162809804604a7e477ab20b258c062b0456ec80289475628ce39fa1b801c012d403c4c8e828f766000d5808620418028e11c264d1a85c04c091d90d20740fdda8780ce361dd0340601adde2b51fa441df10c4a0018d304e23a0d586860430560ab9562aad24980a903c228a40fb29897d4ba327720144a3ab292071489b0762d28001ab010015051092641b4068113c077d002d1094784cc8ba19e1c9640375a00043f84c1e827542800e3ccb484b23b0b62ecad99b3b6493e8e1016af0af8ba036078649c4730bec708d104c091d934a5f4e9c990003560150520c13ede9c51762600480601e3a6a584d8a80e85145c3b82504e40986a0b00ec7180b57839486930052138031a623c619a53b40006ac02a0a41827dbd38a2ec1c0990120180793429804043c6590e130eec9399038e68c3999d1c4d29d98003560150520c13e1b4b9930016af01502e046098123b202a0601806b7781501f03a07eed5a500013e5d8bc06b23c01d652c9,
0x14568590a8070040038f10c62a014841063882cc5889e3fa0008631b62a4380494300a581d584f010028f73b02a23b41414335c0000080977c000a124627c4f09d1ad3602ace2000ea40f12314135c0d58684130a2383a0a80561d829bb818e0b0d5b492ea0ed3a10911234c73901104ae8031a623c0f0d492f34e468310580d404013bb400aeacba240032d28c30002840e4d50a461e6b43827c48c4f09d9aa13c2c4039ae15a1280180e0b258c0604d5600080014261e9189db15e3c6a42e857118378039ae15a128018592c603026ab00040689b8152ea6183034907685ccf1fb04c091d903a07eed41806b778015d5b4a0005081c9aa148c3c5007027c5d12313c276e018a12f06ac34c288e0e82a0158760a6ee0639ab6925d4d383b3060b02c06a02009c0c80000206c2907510c1240d13725e09007bae091028610e808cec8620477783a82f3b5768d28031a623c5ccd49860005081c9aa14827da4b1461e4f09f0704f46782c02c044018d30230c61240d13725e0981206a02009c0c8003880a0608913b44082b1b033c7b80087f01eeb82440a1843a0233b218811dde0ea0bced5da34a0005081c9aa14827d8a30f2784f83827a4fa6a40681135454cd4800ea40f1232402827100d1372649e0001423546b84fb140e09e93ea46b066c00413c2525bcc30000726a8521ad88cc3c3827d48e67807bae3243b0533b74b628dd9b04292ec5819a2574000a21423540e4d713e1425d88508a29015407bae1843a0230c408eef07505e76aec4031a604618c2492f04c091d934a001c78381424f4c50d51ae68f60d2309f2644440f1320006ac040052123847098e160b189d01e2ec0013eb496ba0f1a223e4800e5a7d65b2760cd5b10326278588072608b4c7290062ac00101e3260013eb496ba0f1a223e4800e5a7d65b2760cd5b102145d85818d1c200cfb1760009f5a4b5d078d111f240072d3eb2d93b066ad8810a,
0x134e004b381d0bced45d0442de619da00501eeac27bb00060382c963018135580020fc204068113ae758ea9d428e0100a0cd1ee0247309c694000d507095e0f03d000482814959fd1660b4a0042118460039b32d28b8b4000288d3dae94207291c9f00927506c371433624d45792a20467802bab3f603c288a00060382c963018135580020fc000d50701405081cb0f48e4f93d3460a0afda483561a9eca233c21402d5e1861c46741484e0001c13e1740da5d93d2786fcde82297342e098123b20740fdda8300d6ef1a511e30c018d30000e027d3e06c088010b00141223b8203be19a3dc048e608aec04e00035429407ad10028e437044558300482ba16adf99f39b1d2291d9b88686e98e594d772018d32aa3caab4401148140100a0912a03347b8a73f80381e00b578618e4a311d61eddaa2243e21022bb00a02643d3b201eeb89207c7744889097714aed85e8003546b04e005756298763b708c30807bae091029a50bc176271d90003546b0520bd00aeac51a5b766118743b2000290d38bc00aeac2f92377211c623bc000290d28bb00aeac1c305768178753b5000290d189c6962104e04077c03dd709417c2f45e0bb08aec000070359d4c528a700c699551e527a1484c87a764e89a0b844882008a40a30c30c53bb701eeb84a1240f8ee8911212ee295db1d839e6c0cb1b8548ba48316e3366f8caad80147b8d72bb000000a124627c4f09d14417e8304d803274ac4c480e038525d88315600080f0bf09e04c1c3b40400d83e8300680dc031a61a0220400ca30c1983cbb077803dd70ec14cedcbd09277648c2fbb92f035ddc0057567402440a694000381acea4d1daf3586b8d15a18a43b061c178d31124246300634c1e04e8803e8618338d8774d295d1c41c200ca193001c6b00101e04a0f41b00f75c3087404676431023bbc1d4179da8000e06b3a935e6b0d14d709f3a0590b88002841c4e78120183bc931f9,
0x1634c499417614a0498b36265acac939903ba9ac0188b132030431db3c49c4549110fc240323292569b8bfb310000218724148e290090ef31ec65b4000424c5592a0a41800c4cab100400d0581a6d80000430e630c6d931081200480622844efc449807004b505684a0005080471e4824ec1ba46108b01a483561a8d020a7e1ec0d0f38d2016af0c311f02a0601807d04216c783bc0a80f81d0d503a4f8310001562a8360040147b8040450285d0008d976ad290a07b01a0443d0594000244e07e0781b8001aa0e00218787c058088d52c83f60742f3b50002ac5506c0b01a8080da0147b8009120120202282108eef04e3b4694018d311e00a03dd59860006a83830f48c5d9208a00f602d5e1a703e1d44c10e19643c1c90818aeec5c90d1f65300b1993c0ee45c1450e82a01590510e010051ee00244c0a009066214fdbb8694018d311e00a03dd584d0101144e1860006a83817648a1e96885320821c158d7770258838c5072249ddaa13c00582fbb9008028f71942e8004280090006b5a12451421340a8180601f4108db13428dd9bbc016af01502304c3500bbb238a67c5709d0f019ca787040ccc1dd34a4280f0c30002a61b40c8680960401c3b43f60cc3880f008028f70011b202022814012270268003541c38fa430b20d58692e0827b0d00cb21e0e4843327769eca207351ce3d39197356d24ba9a70da98c00a044de9b0c881a0123641d9830581603534a00c6988f00501eeac1c0100d212c4e3b4078618001aa0e1c7d2183909a00c070592c603026ab00040000430fe3c1b80195d01c164b180c09aac0010d9398004891134345505d000ea4d08a18502f6364aea39536398b92d0002024fd81d0bced43814e7743b4a8bbe00a03dd584f7602703d0003541c2578450e6114f588f1f65300b0f8772a387695177c65ceea920dc08423bbc03209c0806a0b00ecba82909c228a40550a09cc683b11c0670332b7,
0x197e3546abb50012e850dbe07e0fdda800b7c27c2f05e76a0025d09f1cc849da0001436f41c03876800050cb90d41a9da00013f2e6de8e2296ecc000a1b7628c51bb30002865b8d4346ecc0009f96f6ec698d476400050cb4b70090123b20016e04f84608cec8004b413e32ca53b1000286db8c4292ec4000a196630ca43b100027e59db71848455d0001436d4601a257400050cb117c34d5d00013f2c6da8790f2ec0000a1b6613c27bb0000286578bd1fad2800394ba22f1aab4a000e4ae78bb266d28005cc7220c01834a000e42e68b0196d28005ca71e19c33b4a000e32e48af1f6d28005c67161d03a34a001711c48ad1f4d28005c270e0e81d34a000e0adf8580b0d28005bc7021cc39b4a0016e9bf82604cd280037cb722284534a0016d9bd889112d28005b46f21983334a0016c9bb83506ac34002724f49d13c27c4ec02c05abc0005d8ba1702f05c8b700500aeac000a41402780300634c0003806c0d42943404b01a044268a74000640803876801407bab572735041bf77a010051190101140a009138294001aa0e0021230036344ec498574187dcb2807004b50250c8058a00470741500ac3b0537702b42e8152ea618d3a402341881d8580d485c130247640c035bbc092068c8a2181424c1d03f76a224698e72022095d00501eeac1c01004e065da34a0a002404045138000d507001091801b1a2760e45290918c0d5868602b055cab155692018d303e1c80003831a68ae0dbc1771264246303561a180ac1572ac555a48891a639c80882574018d303e1c8294801f72ca7fcbf0120188a11389300663458007004b505684a2680e81fbb500a03dd59920080504201a1160005586c0147b8040451481f0008aa2240244e34a0006a83800848229cc40001562a836172002804eda044dce25389e80ae158811da4ee1240d3714430288900900c6988f00501eeac2f81633277c4e3b930c000d507061c90523039,
0x10006a83871e48d5409d3286280e418005052138170771e685c572840ae125aa03047a37cc301b0006a83871e48cca18a37d706d75c893d2e8de8bb04836c7a80e8e60a88350b88a08c2c0239e8092068c894929a1602f0891840182a8a00a2000d70281822440f87529804453a003f65d00080f09024c280090101144e0003541c004246006c68a710a0ac5cc920a507c39000070634e0da3b7a2ee534068850e20012424048c8faa894c01a044428710667eca580f008028f70010a00202281414e8000489c0006a83800848cc689d0380909748e84e1123103187741eab8f504b12e0ec398385fc43833892386508330c014a170261732481200d1910008d8369531601ac108db0147b8008501343500806a1140900b8330e20340884d0102f453a00012270001aa0e00212331a2740dc5094b15c0dcbe0140562a0c92dd13820d6e16c0328fd228340360141501503061817023428000d5070e3c9198d0a127ad3dc8b7d2ec1202440a694000521af2948860500055e6b4a49860009f4bc8700c2185a48004f65e4a421e6920013c979268875a48004ee5e499a1c6920013a97924e86da48004e65e430060692000381774f6491edb490001c0baa79246f69a48004ee5d4913d96920013a975242f61a48004e65d48d2c0692000381734ee465ebb490009d4b99147acd24002732e644cd5b490001c13a971224f55a48004e65c4882bf692000382732de100203be0013345290f220ef8005d013e3f4a8bbe0013304f8fb758ef4004ca1437383e87d77800050cc8b981ac35bbc0017304f84708eef0004c813e3e95c3bb000286e5892124eec000a198e3bc87bbb00027e63dcb1d853ddd000143312e40d81b0ee8005c813e3aca73ba0013104f8ea34aee4000a1b8e17c2fbb9000286618e9298ee40009f98771c7421377000050dc51ae35ddc000143304540a87700004fdc59823586b3b7000286e18a614cedc000a1,
0x10d45fc83896230228120170b407c330c0062ac0010e03380d4278a50f0274b99244300f0578d80e0668b680427e90ce50d5028494048161d20e47782b150000d68a148e4fcbb8485a214c822a102c3a40200a3dc00428009328414158a80006b5a113eabf5745083013425cb9924200b50030930600680188b0f81200f87529804453a003f65d0008500120202289c01e4986a0003541c00424616603408bf6584048061281527449c9b009401c012d436827d0001b0006b4a1008e3c9012300527c4198c03011a1588e98901c0c0feb6016601c012291123082a8a00a26c00c82714a23c391732481d0740161f00040d80035a1c0a171e2189180283913e4f883177698400568d60562883290510e0342586949e4ec6e8a511e1c83a0e802c3e04d00612e5cc9209313e2c80188b0f81200f87529804453a003f65d00080f0a00240404524c270001aa0e0021231071a81cc71010382088001ad0e027e42a7d69a268398e20201a42580d0221e853a000583202481a1161f0a48a523c01807974002498280090101144e1860006a83800848cc64bb0932ea6180a8181601ac108db134350150234287046409f164124a49181140900b866180400a580700425449ad406000c2422903422c3e00035c1b40c868096034268100d41cc1c1fb066530088a7400010051ee002140040450280244e00f0006a83800848c0e09305c0985cc920a528470c00070690df5bc3112ee4600900c584fd0bf37022201c011181bc000a171e218918028374864f594c2c1262a40900c4d2c758e36f00e0096a0de6dc0000471e00a429940300006b836bf501a134fd833008028f70010280c0a60111fe254c792601e29d0001262a74854b14528128280090101144e20b03422c3e14e0006a83800848c00c24056264528b9924090228230580bc0847d0b008e69c448c200c154500510006b8140c112207c3a9fb2e80042801b0101140789c,
0x10063304f9b400e6ccb496826c0018c008210c5c9cb136bc9940d003198d70003180104218bc1a26c4990a18639e124c504f2e6130198b1008028f70010102f40a125036058748391de0ac5409c1e6002c2f1e61e5098a1aa1424a05803406e5cc529643383802498a06a13c358211b4028f70010102f40806a01ac984287140006c4309c001c79879426286a93d0a1aa22c4020140ea5302d01f3f6134068110da028f7001010114e7bf74466c1149a9138800940315603fc0d9436c8b35b32ce01e4e8e20070042c44f000e3c0248410c62a255641fb03a398108fa00c03c4a9de3c24f09480a3dc0040404539e2700075261e5098d1aa642c8d239281745740075201250c7f8d15e2618003496fa5e4180300102f44980035a91eaed5f1422540291a02a0608984001615c7b0f206e0d05806b04216c2113224c2cc648040147b8008500102f40a125012058748391de0ac5400601e4784e0f10005d8359783556158c008024a58e98120184a09c8a92221f8ef0300102f4499e152e8c8018cc1fe2548e80035a2858c00848ec55949320164407991200a0a8170d4126324240231140900b8f20980cc430040147b8008500102f40a1250361f80b0e90723bc158a800c03c8f09c1e2000bb06b2f06aac2a476284980189f164ad8c381a20033000318010ca48431523a4d9158020067116a01a0000180410862a4188000427eb80e50d5028649041bf39a1f40309414e1601f0540c4002042c315c618048bb568c00001ad27c1c13e06b13c500b78d4008028f700808a050bb0010125289f01d07e0180780035a4f83809e2856fa291aa14e0141511705c588007522f05d93e4812821200282a046228120170b407cb09c533e6bc4e87815e3603819a2da0109fa433943540a12502c3a41c8ef0562a10a186192140040bd090024001ad14291c9f8931601741b8320d60842d8424ba4742708918818c3b84c0c81a041810,
0x100c03c529cf1740a0608910fe420000a035a0e4d527d1642c8008ba050304768fb01259c0e8e606005c6588a08c000d683913e9eac2a7c13e6d4460320302c0239431c80f82c05e0040f08f0303f62282300601e294840b313e4f00404539e2e8140c11221fc000a035a0e4d53154fa3b80c1c20c20c5580020fc4a4d20b008e018878ee14a73c5d0281822443f908000280d6839a949f52389f0e63880802c04409c4189f0022e8140c100c43c770910fe000501ad0729f4369080e63880982c190474708032864c0071ac0040781e8e606c3e80009f4f6c54369ab198000009ae0503044896703a3980300f290fe04a9b213c6a47f8092520c5580021984f0040452e2104000a035a0e53db154f86a881005454588001020c81a45981904e040710730765d43e12434e004b381d1cc520280090101142217100c03c000a035a0e53db154f86a8040cc3026246611d084500168211f4428448c20aa28028a171141182c05e16011cb880035a0e44fa7b62a02123b1827a40802a534a4000bc1762e85c24a0dc1904205a12b40a1880e8e63120382092a2041546108909c0a42b85d02a2c02382c0e63880802703200204ac422e585fd9480122cc2217100c03c000a035a0e53da7c354020b887c016440891640f83c878800b0a510a11ad13e0e49f27c4f42c80291308002da108f0e83a00b0f80203883983b2ea618b99a7088590790f1001614a214235a27c1c93e4f89e8b807c0e63880802c0443e03e000288508d689f0724f93e86d13e1d07401611e1c8001ad13e9f436b570f82c84f8034161f0e7807004b500d0dc26c3309c800630020a11aa1411358d908210014d382909c260870671d80e48417f2d401cd99692d02b82b10a14a478a68580bc22461055140144c30000a407c3120525682c0d07c0067e8599cf590aed1f01d1cc0847d006138338fd80f000018041423542822690862d06c9b35d4ceac83701a,
0x10c8034088850e20cc7805b57a0640002d086088160a539e8d0008580bc2c02385203e1680009fea4c65c01424fa0f01bb5d692115640fc08e5c8009f108c62c2f1f41d60004ff522840e15881a51a0a0b801a1743f40307b0fe06c3e0450002838f0082861800586029049c9a133100003a91ac5609f03f80522c4007080301c6b0010150ba0dccdae706c3e8580470c27b49602e0ee151068f43309081e8e60b0178f79e925a130671b904a32d5aa850505c00d0bc1fa228230880a0274832e32f23a84e07c1741fc0307b0002838f0082869f42284808a0183d8001406b43e14a0f6000d780f12803c000a50f6068ae8d92e4b40008701d43b47dac801205c6581d1cc0847d00035a0e04f8482f61b800008e3ccb00d1c813425c8f06114a73c5d02818224404908026474708032864c0071ac0040781e8e606c3e8128cb00c2505901a000280d683908a5d45c90d0e83a00b0e42e6330d38012ce074c303b0e63880991d1c200ca193001c6b00101e07a3981b0fa04a32c221cf1740a0608910120184a045000280d68394f8068068110f41643d8c91740a060891116068b9a000121f87700601e408570001406b41ca7c3541149493c010114978315600083e17507669c0096703a3985d028182244db8820e63880802703227c17048012520920771e685c450460b0178580472e23b80300f0344dc000a035a0e53e1aa6282b83a0e802c33d6890d172014d38ae000004b381d1cc0c00b8cb114118220c91740a0608ed1f6024001ad07227d3e1762e45009d09f000120573f90169e53d1eb11e124a480534e004b381d1cc2e4868741d00587203002e32c1707713e228230441922e8140c112206cb980035a0e44fa7c355c793d0ee30a238568d60561d82980048c6e805a794f427c6382c0e6388080f800259c0e8e606005c6588a08c110648ba70e33c049730006b41c89f4f89e9ab0e40c63b81191e0607ec45046,
0x107217c158601562a8068110f4165000091380783f21400c0f0e78d9001c7c338670f8001c78730e81ec0038b0bc2b4350007120e81d05e000e1c3307309e001c082604c11c0037f08c224230006f611033044000de41a835034001bb880124018005cb0f83bc0300098e17c2f80600171c3d8e900c002618791ae018005c50d42a0030009821805300600170c2f0d500c0025f838070018005bd09e1a803000972138518060016ec238c400c002db846186018004b308a30003000b6a1105f0060012c41404f00c002d981a17a018004af01e0784e07c034000500062864c01e8e604a32c0307b1381f00100f0002838f01a0169d0848660f20bcc38cc1ec1145804730a2386382c08873c0d01b0e63880991d15a3584d93b1ba4007080301c6b0010251960f4730361f40183d89c0f818023000141c780400f01a0443208720a1945124f096368140c11229b43482238225c8f06114a03c1b84516011ce780013fd498cb21700e20a10394fa068068110c821c258691b40a0608910440b1971050ca23800752632e01c41420729f5ae86d01e741522e820c6ecca9b7000004df1bd37866c2f03708a2c0238731c404c8e8ad1ac26c9d8dd2003840180e358008128cb07a3981b0fa13873c3f87c03406c3000f00c1ec000a0e3c0201c04600a25c9014502a174c30b61c60ec52834000e458cb807101c2cc04501a04432068106314838961ea680338ec040a618dad32fa7e07805b3502003288e15a3584d93b1ba36c9714404c34ce39c00383084484e0520141502e0ee130379420440b05291e230114398e2026474020141141183307905e61c800e1006038d600207a3981b0fa04a32c4e18639e1fc3e01a00c1ec0d8600002838f0080700f1ae85e20821c068111e016d0005317e178168430020018af526425081c0376bad21aa24227c2005a37a3b85f1c280120877800315ea4c84a103806ed75a435427c91c2f068,
0x11422000006b4fa1c41800543019cae12d22a6001813d47a2e84502400c0944e15b258568f18a51a02203f80801e3282800c082068400006281a81d8000a407c2d06c10801c3380d00221438a0010c0cc1d863008028f70141103404001e24a0303908f0bc3d4d00730ca2381d0a52e64910a00639e0018a06a2841044e02502e0900308a0ee130003140db2013eb480760340091c1ea680398db25c510230da0147b80a0881a02001102c04c0dc2e8b00d60181b0b339e01d0000c00050836a7d6512512303110200408800a9606c370070ce001878113383801881b428018400a539e3fc0603b0000240388c1bc01c070412cc4e0250000a407c2d06c0ae0d05806b0423680804e01a004268714002185883302e0904505c25019c0200a3dc0200781e2e80507f80c138a401881b022018000090d60ec4a86736427820800012c54088af0f02750a0c91b01c1031e21fc5ac2498a0349cc1881b3c80441d8040147b80400f03c5d00a0ff0180184e1300ce0000490d082000e716d3341c06c0af33ebf07f16b05a10c1086b1600601908c36a6fd041cd0fa2ed5a3016e8b481e15e5268bc0200a3dc0200781e2e80507f80c1384c0338060000248697707625c1d82614a850030000e0c643503c2485cd0a00607873c7f80c00002486a7c0221601f11f1f22701182a2ea5201488d3024d4d8844248704b88c85268bc0882626019c0000921a9f03583c01700a01c058080148ba2a2c4618648001261454e92a26a6c42a845104dd4ec98e58e124c5031036068b98e7050010051ee01003c0f1740283fc0609c26019c030000124353e06b4f40440880c00092400801018000a28140280300003b03cac00700082606c0d867001d4c0600c0ce0010980200419c0010f01c0383380000e0248c80523e0540c05407c02cf38411ec0d13f0d24681605391e30c1880006c1601ac108da0201380200a3dc0040400f0284940b079,
0x106e0c92e8670381142081309c0802f82f05001d0a0b014a73c282990360843f80c1f81ac030490b6000d59acac80dc128400163cc7b0341e40d47885c00a18c150150302c03586e038114c30d105c08c4502400c0941b03b000c50209260c608cc305c114090030170662180200a3dc0500f12502c1e41c85f0561801d8b339e1400600801e270038006286a81b00a3dc0502800801e0100f1250180583c8390be0ac3003310c2cd0c06700e05c4e025048018450230c61d01d8006289f41a80035c07c3a8511401640201e066530008da40012838152018988631410de0d4111c12ea098328a21700e82605c042028f701409a1043389000e0440984e07a0fc2c03e0a8014150150302c03586e0381143083005c08c4502400c0941d8200be0d8003144fa5d83a00403c8119503310c0018a03c692d398da470e0090030173ca2704505c24c1845983000e0ec003144fa5d8d503641826c3000327419d5880e3120240381309c0802f836001325891ab0dc2c01a0370d6018248000d69f5ae02141826c3000327419d5880e3120240e04500e04c270200be0d84e021000d72648492f80794f96c2a41302e2450006e11da3a092318a086f06a194510b80743680600a3dc0502084d0447041817504c0dc1a0b00d60d8c4809038240038110261381e83f0b00f82a0050540a57808d0ac110170231140900302504017c4e05508a0ec003144fa5d9a38590000505d00c2361d8418270a22088080403cde00003c68ed31a235448112824800028b69010223820c0ba8265ae654631410de0141502911a158cb04908211124a0a1102001702306a37c5a0ce0981704502400c0944e00801e0eca381e0363dc060006289f4bb34309a0000a1b847637d1d0002851322584900a0a81488d0ac6591e01c08a1103083005c08c4502400c0943794118c6556c82f0502700405001e2e8060350760018a27d2ec50c208880a0030e7a0a,
0x10006ad2303c060494060722183942f0f528c944398651444801d0000d69f41c9750365d4308e52181c8cc9df0bc704180221b403010826000508359702ec9f41e0394820680005203e1683600a3dc0514c81b1080a4038672980050000c066008001ab48c0dc0880035c07c2d06c10801c3394c00280019802008078ba07f018068051ee0280a4088060006ad2327c05c530008da0524c4278fc0d60183701c08a800198020080789280c3181ecfa87c3e61a8001ab48c0f15881a0fe0300400f1940680027c686044001ae12c41c629f50f80b42185320821c068011b6028f70140523280d1f208e4c4278fc0d6018370f004a800f986a0fe0300b9c60700b81b25d0ce070228410261381005f05e0a0038350006ada4002132008bc8d815e1e04e99a2da444548030123844801107a0fc030581a43d101a7001a0043693d03e2a818a000180b81b25d0ce070228410261381782800e0d41005f0006ada427d0700f4480110942fc168430420fc2c2341601ac0306e35c030050cd3dc0501482e06c9743381c08a1040984e04017c1782800e0d4001ab6909f49f031062294b9924064850031cf052001942460d40d85d2c1018001231430522dc85984706cb0068010da76d00a000cc5d4e08220fe4c4138830000505d1ae01837c5a37b0080a40b9c606a0541925d0ce1040984e04017c1782800e618d08181601ac0306e0381140f04f04c000d5b4806c1ac170b72166109fae10cc5d4e08c90448091f8000a407c9e9594001fc060ca0147b80a2c103409800348358918359702ec5e01e82900a2dc8598427eb892f0380cc0a44685632c8f0222140c22d8719c105c2c03586e3004b4560061a02204004c0448096d80035a895121590fe030651cc028290428110e29a99280403c804ee02502e7182125d0ce070228410261381005f05e0a00381a04c000d5b4848e0d46e15f2b8454d08007220f53a2782ec1c41705d,
0x113e04cf701402c0022381139e0580007102049406011026040000390341400600d00050c0b0390be0080035b0260583c802000d5c0882b0c00080035502004027002000d340785508a0080034701002007802000d0c0689c002000d60022485cc08a1400c088e78ba01a030001ab002260a31ec0e60141912301660c2b8f606831c0d8150302c03580630c350128424ba19c2081309c0802f82f05001c0081f39e2e8060111f41b80e0450a41680100401a0780d0003561ac1100b2349f4f31222ea619cf8150302c0358060dc07022973022cfc0984e556098001ab0d76240d9253181ecfa87c3e61a83f9740282e80680c00c044001ab072068028324ba19c2081309c0802f82f05001c0d8150302c0358060dc070228a52884b8818b508c1845b0e338273c5d00c04409c4180401a0782d01f058008130003569f40881170ccbd2f8791f00000a02d034064138223825d4308150640605806b00c1b80d8a539e0b85d00c04c0100681e0b61092e8670381142081309c0802f82f05001c008290006ad3e93e0583e00a07211e1781102c04c000a127d0724f83682e0ba0dc192624282c035806092294e78ba01a030108003569f5ae0290849743381c08a1040984e04017c1782800e5000200d03c10c00800357181ae81a00a0c92e8670261381005f05e0a0038181601ac0306e0381140d8b92181c86785e0c2260a30f540eb98398b81441943b11b074294e79b9082e90c23824880100681e0b4148010660006ad3ec5b282044000143726b442a250e2770208011be2d0670020006ac1e80d3366f45f8291be338011594000300a02106c9743381c08a1040984e04017c1782800e0b81800035691800993042dd9921b753e5b19a00d0961a4390f80ac280288000286b80f8752980040d2000180080c827044704ba86139e0a40a8320302c0358060dc06c1b25d0ce070228410261381005f00e0980201e0220b817828,
0x11600080080000017402005000001c88020d601801000b980041b801006002cc804092004004c900416c0100d000d74008320080040049500a1080201c0015940113200401802807038104003290080f008004000c6402a1400c010080002ec00452810008000360001a43d09f05814e04009a410000500b00a05a10c0c8680c84c80100600e1042105b04200c0e00f01a0040006b0080000a01622e029fe00c2ea014e08c804c064340640248500300402006c009820820440381c01e0340027c0063749da801444801d00335803895a032006240492a53a1440001480c06c310a701404c0b0010100340e0570682c0358495900300b82411408c1501d07e1601f11f0040680fa1400c0100801100e1040027c2ea0140591a4fa79891175036014b99c1020088130004f89e808932004190340190000500b117014fe80d80c016440891e604403c0384108416c2486b1600600aa1400c5cc0800d0380013e27a2e2014f590c1721790a00601660c8901000a5cc1001b03c044638004f89eac4022016468909230204880027c4f5620ba82028c7b00591322831c4c073428018b98100009f13d5882e60786a0020148500300402004cb101b0180013e16f022490081730009f0bb80400807c0f01a0000d8068930040180e00027e0280501101a0001e81f166004080070009180e186020000bc81b0900080d000]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 11 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨0, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨3, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f1 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_70733__k7.Helpers

theorem PEqualNP.Outside.V_meta_70733__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900215343708906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369900215343708906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_70733__k7.Helpers.upperHalf, PEqualNP.Outside.V_meta_70733__k7.Helpers.lower_0⟩
