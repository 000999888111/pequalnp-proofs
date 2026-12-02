import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125833__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (17832002724565679872 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3590322928 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (36860 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (62 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (190 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [5, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 13]⟩], 14⟩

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
0x1b28000000b20000163b1002c20000000000000000000000002c0000037c0000af802bc0000576b95bad564015800002ae00531ecc2000000000490008090600029400a45191c003c0000000000055aaa0000550f400a98000000000000152230000000a880000000000144000000000000000000a108379ba00a800000dc001e40adb6d001b27850360000822d3e9cd70027d3c9d002729a9b0053296000000000000035800000000294000000000000052690000051c0000000028c0000000000000514ee0000002880000354be006a269a60000179320000349a2000050c00d067d080000000000000000000000000000000675068000000027e009f0000000004f4000000000013c000000000004ee7539004e26f36000000000004d40000000026800000026600004c80000004c4000000174b85b00002600e4c4be5d2d963340000001100000004ae540000000012921ca000000000000970049ced266600000000000000002149648000000000960025432cb6500000940024c0041019d524914800000003a0511f23398a0462d00488002c64a391a5a00002420000320800000480000063c7d8c000000000c5001ca3d1d0000000c400000000000002391b8d2307659001c6327000160566f00001866e8c0fcae560000001176130400000030000000045800000000000000022e2a8a0000001140000000000044d7e890044a226d362f800002a950d688004421f0e0000000000043400bd0043216bc00000010a000010f09004220ebb834160903430cc30270201c263a008082426,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f13860035708000019148d2681c80383c0006fc0000006fb7ab8000000000de4080000000000000000004485ddeeb73b8006df6d018000001b5da00367b2006c40000000000000002dd6db0d7ebb5aff7f3f400b5d62d1f9ab000000000000a87037426ab53a8d3e99f6000000001a5d268f45a17d3e566f80fbdccfa0002c83c0028e7d621bcf67738000066f3599cc00001970b8741a00002c00c0c050032c66cae5326000000000007b0032400000000191000000000006400000000000000c78000000000031c0000000018dc662c00000062b1388000030f860019400001883c6000000000185000d8a18400001ea000060c0000002bcc88300001e800000010481c100001810000000f3278d40000270000000148583400000bc00000004416000480000150e2000000318030000bf8d0fe00790000000000007cf100000000000000017e005f55cad0000000f056002f8ef77000000000000017b000f6f400003b5d8003f13498eb003aaf2ab0012c4a0012002f07d74801542ebbdd952003e129d0000000000e700001cc0000002ea000000000000000000e500001c800ba002e772000000171000000000005c2de00b7002da000038ed8a8715ac00e100000c40010800000000002d4a770002d200b4002ce0000000000000000000000002cc00,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3aeb8c000000000000000000000000000000000000000000000b9000000000000000000000000000000000000000000000007140000]

noncomputable def c_K_3 : List Nat := unpack 9 c_Kw_3

def c_Sw_3 : List Nat := [
0x11bc3240a98917456c4880a30e214109c71ee438528f821e0000491a2040e482904206408002ab1f000cc289011e028c389302a6240011a2384603488507241cad06f1544285d9611882ac008b01e23206f935016074978641ea018590b62a8518421c710a3e0a198e12c208c598612a0d0c497f0e61484901930e00cc29c204e088160083100000491a0de43c0198504271c7b9220366209512909e6346600e1ea000c20004024683406e21c05c0b0293820dc1b083001328048d521a0e48790e21a000592b826a0989b93626a000ae36222a0a4ba11518c2b4a497c02e0581b83610667c000d534611c7ba4f24600cc282138e3dc0987f246138c509011e028c389302a624001840286200022340c1b9dd9422d62f47d01203820cd39a50013291297928205ca10cf19c5040018041ee10c78011602ac3882d07c0012284c4983d4c70011603ac1d02d0ac0012284c4903ccc30011602a83702d0aa0012284c48c3c4bf9010342c45a9540643d8001c4234670cf19a344518030b235a3f0d58fb3545500004c33650c008b01de518548d10009142624c33e3e0008b01d850c548d00009142624833a214429861086e8dc9b836e71cdd9540007187b9992a8000d28f6330550000fb16465caa0000962c01380831000cc28b203c198338380006101817f1ea0403b88530c3e07b8f60342c0c798e30e00276954044020c400330a2c8801b436471c1c18e0006101a95431a0404f9870013b4df98f0100b0019851643fcd99b136071cc40003080c0230f505036cc48009da6f4c70f610a6187c0f71462882301a16000276bc82fe64cbf8004ea3d47a97f0009ccc69902fe0013818c31e5fc0026e316638bf8004d8628c697f0009a8c498a2fe0013418730e5fc00267310674e3800392618ce1c700047cc299b38e0003698432871c0040a2fe6183d065034614c58f5308668c917f32c644730af160678c4988318002879c7,
0x10f86205c04109c62821063318488219830760f41f8010780e807828160090150040203dcc680201461c0c015312078004a82361a4798e604c0142e05b0b41801290d0121207c0540401745c91f18a0a40b81606e0d8a09030340025422544e8a5168f34608b9cc0b804014c2e8b82400fc088e61ca2fc3086c1f60026522544e3cd1822e730350818112165045404919843c0e00099489513a301a83487d8d60e4144019850d008804188070000c200e2544a48100926a02c8a8051ea0008e4a87746f0341c0234368088200d404c0d8610d60486000c2821d4798451dc474c58491980705c8b80e04047492228c368020240542cc6a8f000208c2b0070286205803d07e0ec1a98d1ee3ecaa0001e61ad129a21820445b97111200014178456098678c0024304600001ac350692da1984a80f1680ca068070f51980008e4cb202618398083101484a834312084e38f70003cc8e8e900661413822058020c410e0f41944281e0cc068004cb0d447066012182300248cc02242ca080c21e0705c0001f03cc6a1a244a89e650db0e834c7481930e00cc28680ee19c4f8381b6000c203005e17c9508438e4a48100926a02c8a80516240c0083c07403c6e8b00480a8020da2024887b8f50003e0799a244a89e6523119800cc292e2584ac6600023447107b1e254094b3966000020032b96c6838948010780e8078283122c01988c03e0bc1202a0080400001908061cc200e01a3d47b8001e68951891b24404835861110388000d644a89c6a0d204a43c5f16f0242dc000d644e5e06a0d205642c030b20e22b0228813166f83704b008040c38f70001a47b0f8338134850321ec6b07f0fd2a850c0004c3443dc838061641c0348711581144098b0740f0078283121b82580402061c7b8000128943484d20a0c87b0991a4000cd1a0344e6c820991d20a8190f6166550a180048e130249a03443cc8183901619885962196200c5886,
0x12785b44413f1c6224001802f089c13a2b2fc33c82812228224718cd0003586a2271a409d15a044105fc468061644848388d0b20cc008b0000689188f24a4118260ee1dc434004ca4528b4bc2221aa3e80f97e1360bc068f51ee0008d86909268d188f304c0142e05b0b4180128090a01207c0540400a40b81606e0d8004ca4528b4bc2220103547702600a1702d85a0c0094828b42a8024280481f01501005d0f87181481702c0dc1b1411f60600a9891720300f00201461c0682f03e0cc468010460f8580f71ea0012211b0d23d87c0461ea304000e50880b41f18409a03c2608b1dc3dc0a8183120008da261ec3e0238bf0080901502e004304030b20b01303b07d01e134c38001ca110168bf3080540c1891ee0008da261ec3e0238f41dc238a70310106200011b7741bc728061641582a8001ec3e07a2ef17e03c3e8761821340c0fb21a2e40601e0040b802024054018590bf30e034070f52046247b8001ec0247c0471e81ac710fa04021c600751e61147711c316124660120387102f04a0080b8010fb01a0387a90d22c0300981b31010c2798d0301340784c0b0624c38f703c408000091f011c358f117e044100531ca2fc711120000a11122e44e34c8b0010460f8038143102c01e8c70760d4c6800308414468b42a8018591161ee0007b0090dc3c87c04623a2e4060fb004028c381802a6240682f03e0cc0090a1603dc7a90d03c408000f60123e0232fd3381a4828b90183ec0c0153120341781f06616400905004028c38b01ee3d4001842064340f102000024370461e2458008230aa01c0a1881600cc2c81f0603d47b80008c3c4359031720307d80205c0602680f09822cc480d01c3d400184020010120571ee61c000d499446c370471ea2dc0906a0402dc000d62f03486a22205636c0001908061cc201b026080299881001d47208a0221248b0610d862c00028236895180d317236c5c87013004c3f807,
0x10003dc2611a0d21a4768c3284534038231162847918a00017c230a2146290238620566100712a10871ca30751fa3f87e15416c4a43480926a02c8a80503a3d47b8001ee3e026889006614288680ce0e0001bc37c700e111a2381bc2f8970be11c310991fe400da9b638e1907a800308050038231160ac948690124d40591500a0747b9881200007b84d2361d4d48200a605c0b1a81122340c0150ea2007d04109c1083198c28207801142032028038231160ac948690124d40591500a0743784b008040c391a07803c141891863b4508f23143105604510262c7b8001ee1348d869120048de9403784f40897219a300061411200709f00099489513a294563510120440c820bf88d2265c0468001ac89d14a2b1a88110417f6f809c4802600a4d0b18bc26457c848252c855c5d0f90012a00420240c8285688f0043506980330a084e38910de12c0201012023c05187126054c4800132118510a314817ca609a37e11c3118402801c1188b0564a43480926a02c8a80503a3dcc40001ee134d18b6006614290310a21a033838000134de1be380708e206f1320e4860861bc4645e16518c2b43c8ae3184a4049350164540281d0561f84d90703e0bc030b21523484c84a0ae09002010244008051870b0130078283120006418401c0347a8f700046d188470982d4190f616c2d4aa143000130ce19e1f22a4190f616c2d4aa00616422c788470be0c41f0560aa0b4688d0152110728f72860008da3108e130378c804c0142e05b0b4180128df26a02c6400903a1207c117000bbd7e8f7116230310470be0185911b1ba0c40018401c0347a82801e0f07b9891161600011b1ecbcd1884d1d62506e0a01d6004580f70620d0c4800308038068f51c60008daf3462118260ee1dc3cc008b02440080518703e0bc068f51ee0008da3108c130348e32765a83581734c0488281602242c0610f038504004ca44a351138d24565f844817,
0x131000026bbd2341bc0901205e0007b81c3802d8448001ee1340905324c208c588e010620001840240280102b0180680e9870d8070000f70980bc0700d1ea0000c84030e610088b90000a02611b1a6894158070f8174008b024641c3c8ae0fe04c7d04109c628210633185047d81a03a0600a989022620000190800cc361873080ac7b8001ee1306901c16a38c0004c2361a5188110da2947c1290124d40591500a63c0b0e71980446d81c0180bc740070280045807d0ec41c0784d0303ec0680e1ea114a081a03a0480981b3101b0c48f70003dc260d20d60ac2a06d1160ac9490d0124d40591500a0801481702c0dc1b01a0a00007b978444354228292ea05c0b0cf19c1ec6601c092002650d22f08c01382f222184700450382bc708940686241788e01062000184024028011870d80007b84c1a4890198a51f01b4740070286209480926a02c8a80503a0ac1981f0603d4008b00941788380405c008361871ee0007b84c4481ac0902902e0589d1392705a40901c15e1a8438a602270c0018403604cc400a0041b0c38e10003dc260d24480991182f0241a8438a60225d86606b31e0582281c2883b04a834312184378aa0a60300d0d42f02480c9872903bc4b082316260bb8011600b43980330a1c83688b05609c1102c010620179292040249a80b22a0140e86920e0007b84c2341b0090be2d82f4700001ac899120d41a409c22973114114000284488a9118d30a61145407b0a60026538544c891118d44601ac148a722005c0b03706c20c004ca4048906a8610241ac538882dc0445407b1ce3300e000994e15132244603486a05302229c360a60a60001422444609869845254084e38f701c3d400184000469078680dc0bc088e411451cbd84510262c0607b31e0583086c1f60683b07d01e0a0c489b0fc48c3c8ae318178250040200045803305607c1792a0420640518738e4a48100926a02c8a80503a3d47b907,
0x107e0ec1a98d1660e4aa01d3143dc000f82361ae5420f1e60d01f83d0760d4c68f70020e45811d01006cc40e20380007c0f40d6024198d60e41107b851006614398270440b0041880240012211a0280cc109c71ee0500011a0dc048180460243d40018400046837068028000c201400e6201983c0420d0e38f70003e07a2450323603a00330a09c1102c0106203c05f1382744f0071ee248bf83900c2c80e03a078064c38001f03d12286f06853c6503431200cc28270440b0041881406181c85f1382744f0071ee3a4002452341bc7983a00c2c80e03a1dc25c320f505a0e0bf8390f03642001930e0c400184028620118071ee0007c0f448a46c1e0fb030054c48111f41042718a08418cc61410261fcc402b0180781c80201461c003bb2361a411943072000cd81d00c2c85a1542140701d03c01e0a0c486e09601008187000074c201400e08c1c0493103dc0004d0720185901c07c1582a8001f0bbc1c1791d60704b8641ea2806e094068624188391ee0002686f03a290968641ea11c3105900c2c82481c0ae0a8750781ee144019850a409c110083100e0090d7020074c380009a4681c8862ba3281a18904a564240f80e40e40582f11e19881074032490c098a24e3d0c600330a148138220106201c0121ae0400e98708a000268f9092368109c71ee1943d10e028620aa83531a000c20003781a08d06e02408c6101303601c0a188000064201840200102587002461c7b80009a3e48d8450463080981b00e050c4000062364c200a0040743c0ea23061c7b80009a3e5120121b41943d10e028620230301ea000c2033042048e38f70ee00026bbd234074ac13004c014d09a004a024ab10607202c1781d2041986481531232c4018b122028c38850004688e069066098029a4346688000089502c41782600a4c4af1332c02ec128092b84207c8000112a102a0915a0746c07403261c2880330a148340770ce27c16008,
0x454839002008000000006bcaa00000067c011ae2a80000019d0020a80680e1ea0240582f21a1405b916018404109c702610c278bf0380081700404815c008391600f4638050760d4c68f730e0480401b006620000f8000000728140880b41c1840200101205700a0187b9870003e0350032a04940198504e088160083105442f89c13a278038141ee2585587100a0041c8b010462c0900a0003e03504600c4a0a91532fa478008391603dc188f4318000c200600a0007c06a08c46c05007182070118f70003e0230f52361a4030011601f02e8fa082138c50420c6630a09c5098160030b2038398280fb0300540882b0180781c80201461c0782831200072814088064c20171ee0007c0f400a0fc1e83b06a6347b8010722c0030b203840c02814032140588160003e07a06b02e1788201d094010170021f62d41c9160180780981b31010c2798d17e070c38f70003e08d86b1a8680238050081282f0321ec268a594a0fc1640f83003a0b80102a01a0387a82f22c0300d0130366202184f31a2fc818061640701a1290660249a80b22a0140a01930e3dc000f81e81ae5401604c014ca85c0b6168300250903e02a02005205c0b03706c5047d8009948891800800c2c8582271a4894150a12f4514c0041170008170040480a8c38bf038108c107915a314c600d01c10c2789802606cc40321ec2683f08c03e0c07a8d51e00045803d]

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

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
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
  exact size_ge_add_two_of_restrict f_2 ⟨0, by omega⟩
    ⟨(fun k : Fin 3 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_125833__k9.Helpers

theorem PEqualNP.Outside.V_meta_125833__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17832002724565679872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17832002724565679872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125833__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_125833__k9.Helpers.lower_0⟩
