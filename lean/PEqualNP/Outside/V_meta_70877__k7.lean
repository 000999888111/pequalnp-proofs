import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70877__k7.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (17215830639870274240 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (4276940012 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (59528 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 11]⟩], 12⟩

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
0x16c400554120006600000002ea00229000de03a28126e9ba2e700000000000f40037400002e6000000011e0011d00000b9627b90000000000000244dc36c0000000b8c00000000003c0002d0000000000b8800001b00ecda6bc008980000000000d90011c0000000000896e10000000000194d86b8000000000000000000003a35c2c000000000000000001ad1e2e046c00002df00000000ad001ac05c00122de002ddb700000154044d654c0000000b6eda000008901e35439002d9b62d7b58000011a240ac6aed54651845d16002230008f00000000000000000000889aab5000b4c2b00221b49a91dc00b44106a0000000069c004551400000002d0002cf0022000000000000000044c00548001dace000000015100112b351154000002cc87da61d6cb87aca002c9000000000087400b200000000694000014f3500000000001100000043e1c34c000000086e1a00064692c7001a3b190e2381d0a8742ac00002c5349a2b12c30a619000000014e861a185d0d0e00085a15850736819f2a90c002c2002c184ec0afc0000000afabd84863002bc000d12a48d0dc00000006788c676bb0000000000002baae40000000844005340000000002100000011c00002b8672b7ad99b0000000000002b5ad000000000019a42eb30000000000664000d800002b20020fac6b0002af0020e8359842aae002ad65e0c6599500000002acaaeaa532a90020b52d4a82994002a8a9ea664c000000082462a95492a0a7340006494882207002a400000000008180051c00002a3000002980064400000000000000000000000020564000002a2a86a033c000020400000000721860363c00a7e9e2969d000005180014400a71455110980807034140580301005004020180b,
0x158c56001cc00000000000032e00162082523a400000000032d0000015400584000000000000000000012d944004b000000000000000000300bf2f80000000cb0000000000023002500000000000cac00000001b46c1ac00000004af2a000000012a93c004a4000000000000000002f4bc2ec0000000ca728c9c00000403a095000000000000000c98002e92849c0000000c95260000000015025cb39c000024e934b92e0000b8941a800000009324bc924a0001f2dc540000000323c8b21c8000088e61e8000031f92648582470000000000001ca725c871c00918530031e00000c771c0015f148932d83f0f84a1a40024800718007171bc68000000000000000000000000000394000000091400000000012500244001c4c671800000578000000070c00000000000000000000000031700000490000000090dc200000000e4003160031570400c5000574000000090b1300000000e31a000904e2701bf0000019e40000006f80038400000b5c4b1100123c423f570006f63e000008f63c8ee3a0015b000000000000000001bc00000c3c00002392d238c3879c3400c30006ef0b0000000000002370000000000c28006e8000000000236000b3000000000000309c20000000000000000008d400003078d000001b9c180000305000002c80000000002330030400000001b8380b148a32c0c008c702000006dc00002300000000000c040000121c02ffbfafd002fcbeefabe400be000002f7bdaf5001b60000056a2f00000002f40000000000480008b800000b0000008b400bcc0000000000000000000000001b5bc800000002bc008b000bc5b400000000ae37ef000000bbeee566ed002ec000008ac006cd5855db2001560011f8a8000000000000bac00,
0x10000000277000003e0000017c4f93d00000000f7000003d89f32400000007b0000006f20a760000016800000c8000000000c0cc0016400000580c8f5000000009e00000098315ec000000003f680001910c00000007ac0000000d9cf4d980000365d9000d8f629d76115c255e93c001797a9789d04f0600000000002735dc9d000009c800000000027100000001e9d80000035f270c7000000013b000009c0f326c0000000d78000013a2075d000c69bc0000000d726e000000035b000000035a3c8f1d64009b66cd60007a1393140000000d5c00001e72026b9a8f02687f001767983079442090005d400001e4138c40017400269000005cc4d78de2785e010400001df9a0005c82fd58000000077b55d500000267000007775300000000991f9dc00352d44ef9984c4e00076f5000265262640000000000000000000098c000000000000002624df4f000000000000000d387d3b800000005c74d0000076800000000000000000000009840000000d3000002603b65f000000000000000d2c7c30c0000000d28000000097800d27485c0000016f00347764971b8005b800d19d875c00000000025d00000d15d6d10000000012f433b000000009734200000754004d9d45b40000341d025b000000033fcf87b25a5a0000000000cf5d34d400964000016c9625700000cf00000000cec00000000000000000001345af3a0000000000000005a9695a000001d200000003390000000000000000000000000000000000000000001d159f380000000337cd800599d059400002560000000255000000000073d6400335cd000cccc230654ccb31001ce4cc00cc00094c0000000cbd3200000000004c4003ac00000004c0ea0012f734004b800000000000000000,
0x1000000018d630000000000000000000000000000000000000000000000000000000000000000000022c0000000000000000000000eb7ac7ffab0000000299000000029800000ea8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f8000000000000000000000000000000000000000000000000000062c000000000000000000000000000000000000000000000000018a00000000000000000000001fd00000001fc0018900000000003398861dfb41fa900000071060d42806c1a003a87e9053346022800e9fa6e97a4e8c00e8a977e586e87a0a580000000000000000000104a5585a5293a4a9100143e7e907e184a3c00e7b9de7000e6f9ae6400e6397003960000000000000000000040d83291f77d9f528f95e5142e4d827d0cca398140a8d224a2a300000000000000028ba2a89a2287a1a857ce8450501501f2a0c340000000000001f1a0a81a03929fe7e7c27d287916039017def0238f0008802b8e21f8d9f17fe338be280000389e2387e1800003854007117b84003830841311800e093fe0400e0000000000037f00000000000037e0000000000df40000000000000037c0000000000dec000000000000de8000000000000de4000000000000de0000000000377000000000000376dd400dd000003730000000000dcb710000000370dbf6e000000036ddb00000000dae7b0036a003691c0000000000000001ee9e8ff0000032c00000003f827328000005d00000000fd114000000000086214fc00000170000000000000002799e0003ec000017e3e97d000000000000000280843e4000000020c000005b141ed000001100000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b3a6c00000000000000000ec800000000000000000000000000000000000000000000000a6bb18060000000000000000000000000000000000000000000000000000000000000000000003b06390800000000000000000000ebfae00000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_Sw : List Nat := [
0x12e68ec0097f05e1cc170a9000ddc3837c2e28e80097f05e2a81710b000ddc3837c2de7e0032e0204609928000e09c93a2764f05e4978043e0510a19081d40291c81208a4bcd90720006bf8f2118f65dcc280120c5fc1790d2c61c4560596d4314d29d13200114b1b35e07e0ac2ee30a8a9759af104dbc81bb35d4000d790e4225dc04a39320744d28c50080494b1f830a0282292f36404d7d2191debe4d09735f085cf013565808100a394748ed1e08e6ca1c80127b64c5c4cf99e15242c170012fed98003770e0de5bdb7f70ee52ceafb00804940a034aa7e0c280a08a4bcab800e3cc3d8b80441483107afa0080494027e14894cc280a08a4bcab000e3cc3d898044148357ca520a00100927f4fa9f00504525e6c40071e61ec440220b5f004d7dafa5f2be000212a68cb0032e020460992a3c4768e91c8000e15fcbcb26204c94032e010e0093d8090001c0b71702e45d1392744ec9e38fa01402d9d4a184526a4948a90766e8192800564ba9c3b250009fd7038664a000bda7b70ac940006f2fe055ab97f0bc01d1305b6e409c0d019000d082d12a6de02d26a016cee41c79ee2fc9ed702ea66ada80078764a055ab97f51ee75cd3b344810db701a5d40659a8006841b892b6b016931b5000f0eaad700156ae5fcfbb9c732e5dd9ae0086db80cb35000d08bdb266da3f196374001e1d54aea0deba80ab572fe60dcdb9872ce55d9b76000d087ab256d83f596b75001e1d53b356fecd4003c86ecdf99a80078cdd5beb35000f11ba37c66a001e1b736f6cd4003c06e4de99a80077edc5bcb35000ef5b837866a001ddb6f6eecd4003b86dcdd99a80076edb5bab35000ed5b637266a001d9b6b6e0cd4003b06d4db59a80075eda5b5b35000eb53d27a66a001d5b68716ecc002b56cee29d9800362d5dc4bb300028da1380766003143356d0dc53d367710dd1abb846d2d09c137366a4f8bf27b718dbdb736c6d4003ddbb3,
0x120c84cef8006ee5dc3896c00804953aa62d8028ea13565808138239001c780430e658558020120e21806008d0fc050a20a62681d89d9611d037464b740c21e8d4b632c472caa0fe6ea06c0ab5719a4141a24804e91c0d15f03291800342030da0f69cc6ecba80510608a55804800b665dc3886a55cdedc0b8b706e50d881323e2b9169332247a11596521e9b00097f1e62389ab2c0400038f37b702e0dc5b942ee1a80295625e718e39c8392bec0127b4788ed1d1f82ac001a1b7c6eede5bdb7f702e0dc2387716e31ca1762ae0093da153be544a735a0ea7a06926c000d0dbbb7b702e0dc59760e2558731ab0b2da80d8156ae4141a027034064001ae54caa1552ac55d6e4529440266c8ab956362001095172860114d9442860008310e826648020124fa510a18ea324a583902e232039b40012fe3cc47135658080049550dedd881bb35d4000831770e0014d79d302655cab1b1000849085173240b8390ea2ae04d1098e1404200097f1e6238e99920149f822a17658080003770e0de5bdb7c724e50bbf1e42041d290012fe3cc4716c3240b8390e9210001bb8707285de9a90700685c050ea2ac3a43902e0025fc1790d42e115778006ee1c1bdb7c2efc7a0941901082906a21014ccd9900000d0640451d62885c0097f4e88859f8613c085d290500001c1bcb922ee41c04a7e02608140a804fe0038f21021a9f5c893028804c1027e4fa0038f21061c42d5296c65808005130286750e9aa5001c798732c2129c0b632c040028981083a874cc9000e3cc3996107472010f80a7410cf97ba214e86c07f37519ecf17a1a82ee8a064b740148e409045674bcd672700025fc171850049ec979c638e720e4afb4462753d1530b0da4d61eb6d66bc4136f2aa1bdbb23c23a16db923b1b010db723a3f0334560596d440dd9aea0006bdbbf1e422a580097f4e087c1719f000ddc3838c2ea8f00097f4da8701719e000ddc38384,
0x11b010db723c19a4742db720d0c71b09b01fcdd41e83e3d24214f29d538cc501821232611d982d2a6161b48156ae6188c11722c454073685d46480000914a1b486804024640048602c6434178a64b26a13f13b2ee420b11cb2a83f9ba9570285114a1421ca1e45580e6d02d8298d413a9e8498691aa161b498503260c0d1f704ea3c1a39e766618738941ac3d9b60bb17435c7bb6d2524a08d8436dc1ac350d9104dbc5f0bd1b63e9b892c2564702db7225c4b48f06f6ec06d75000012294369ad3243a06e9615d406c0ab57450325ba00014a688d21a63506a9c890805e434b18710025fc84000e3c025bbb7c14a688d21a63501c0bb90d3204996f9275d406c0ab573587adb580014a688d21a63506a9bf1850d43644136f0d6314d29d1320ba80d8156ae615d082e30c0038f0096ee294d11a434c6a0bb86b21a420c910800043a099af1e6238ab0090025b0bf82e0e4001bbb942ee0218715f3de04c102ed5d8cbc022a51d2648052460249f4229d34a46c07f3750049ec97a964027e11d23947636021b6e4784742db7238c71ce41c95f639466a2313a9e849aea3587adb59af104dbcaa86f6ec055ab83449609d2501a2be06524a2142e061b40006276cd575b735880c0097f05e434b18601de8652aa0300829129800626df03837f2ee43886106012918560596d45112495f49492c0a2ea44285c0c368000c4ed99ac6fb6dd5723902ad5c81bb35d4b741936a5c69ddb92e6088dd1748266ea001a10001406b0d50a44423d0a9369000415a1000626282dbaae35685c0127b1466059290e1a4000bb1700e12113c9d42a6161b48156ae4141a027034064002a6550aa9562ae6f46b0529b20081c4300c014c4d03087a0004398ab2965600cd89b105c24c348d50b0da4738941ac3d9b60be17a36c7d3711762e86b8f76da06c0ab5719a4158f03449009d2381a2be0652300068406010b683da731bb2ea3d4238ab009,
0x13bc019700a264a0093d92f08099c108186d01d0400630fe0a0268370987089c86c0b4dbd891e61721b9b58e03c60b42bb692b65c80f0254f4ba8001ac142ca19506d30812c5980c1fea15421f2506015a61d9336003a93286a4d741e1412be0307f8b30966e93180569e25c459402004fc00752650d29ad35d0784fcaa8053ac6549b88c0000e9a335d0784f49a8053aa52c4c0620000e9a235f0784ec8e9aa41400d5414a292824c99a101c6a1b400035911c798a034ae0409af515a378609b53a4011520710c0300531340006b001b15652334d881200e11c1936a090111ba06504cdd4001ab00627c4700a66080c1082d364a4148a92526611d9aea26acb01008e1e63a4d781240257caa86f6ec0093d92f0d0c59ad83d07c7a4841634784742db7247636021b6e4747e08c8cd158165b51a102ad5cc811822e4588a9a50006b2579a8014114751430403a4d781200eb500000895e6acc800402401d51b3b5c89ddb90a712a12022374000d0821368404638e7190324684a9800358024d28156ae40dd9aea44a13db7ae5108dcd710f96e2b8441b70442000d60a4354684d781200e4c0d50000132b8d599208e0c9b5000684884213680002918a1ac95e6400034208423db403202cda800343690290d6986018bfd7f2fd5f800124246a964340695e4e61700faea6e8000d68a10d69f64ab901fc685230123200253f1623965507f3752e60048317f2ae050731ab0b2da8728791562d8298d413a9e8498691aa161b498522a4588b91801cda0738941ac3d9b60bb17435c7bb6d2524a08d8436dc1ac350d9104dbc5f0bd1b63e9b892c2564702db7225c4b48f06f6ec06cb198621aba80000914a54c0127b64c5c4d0a03042611d982d5d45cca98586d2004bfa3c23a16db923b1b010db723a3f0464668ac0b2da80ab5723045c8b11501cda0000a53541b0d616314c964d41770049ec97804024804fc23a158165b523b,
0x1190db0160f86e0001a10074420953d00e350da0005b5b7b714d61d53de04c100af2d22b8b2a2a65c010092a22d0a80e78502620282280001000988318641c78e98024f6678e58002ecdd9be9782e05b83612f25ee9cfa1f53ec28d928004f85e4e88024f662c0075227e5d93e1722e85c0bc19f002100cf97f046070003766fa1b0ba99e002100cf17f0460a4003766fa1b0b99cb14004c101b53a4010090a62680038f0080068390810a218ca4e400440a810b31462d41409880063443988312644014cd8033367650725d32a758a59d5000510a134468cd29a90391d40fcf38e31900e43d99800666cec9c800a1b4a18703584747501104cdd49a85d71c4f8068446e80581936a6d8ba8001ad4fa0f03689f3921b09c95d3d80e9b7aea0006b53e86d13ed4ce400341a830001442844e89e44d2860b4f18661e8041b4aea0006b44fa7d0dad1c9f01e2e42d0bd01d4f4ba8001ad13e9f436b451d4000c3b4208423c2520a6d09e514b555825589f1c775000d56996416845330113285b5bb00035b32da300607a3a4050ea286080749af0244f800006010c3ce38024f6880bc9f92083302f889000d753a2724ec9e13d3910e26c8d805304a9e8d901f0b8121ba055194194d080e350da1baaea308d49870ee06c1ec1a9d52961f0230050ba6209f25a0061c0d61f22007c5c1b0660a000d60a165041d9520d078919209c600cb80c10a33ec7d4fa32573e000d67525609f0d80024f6880bc9f916a578821221683318c05f62e2258da4536038c92000142ca1c8b2a7261b1afb5d69ad15aaa7d3640093d90264a1d88889a04427db810e1880fc7ab6c5d403c0b82a048004bf800142ca1c8b930d89f6c4d910e06c0060ff514a254428750c003a903c2866b0060ff514a254428750c00c3815f2ba554ae0914e415042b7326a198289780ec07c2e0486e84742e97e27c9685a0526c46a42a8ca0ca684071a86ea128799bc,
0x15a0004bf9ee0006aadc2790e1214b9a0130a0645b81a17009d938bb6b09081a12a0d6315650006842142a09c38844d75373016da934a410006aadc2792e61acf71850322dc0d0b804e494938342541ac62a1d000d08be8bf18c9103ab710160217536a1de68c0097f05e1cc001aa6f81c13c9712c46140c8b70342e01392524e0d1940006845ec5e0f038234db680b010ba9b50071de68c0097f05e1cc0127b0127ccc0325001c7dbe1782dc1c13b8fe0049ed46a8c142c94001762f05b93982e2864749a86d0ce014ec85109c3f8d3a015a4d81229622b6c447023f05c07812aea37e3842082903826411811194dd42e8ea0e01784301d0609e8080316d21dc40b6b07413db79a101c109b4007001c7c358a1b9cdf4b98065c021c440a164a0093d9d10124640071f6f09d93c1722e81c13e02e23a1740e8304f47640685c03e13824b7402232800342006a684310733e0250b1a0218228e885e342864f702e216050f21be00cb8043a1129e8298f8b61a469d918932e6860929271deb189506b18ab247e8550480a9baa8b64a2a80097f0980dd75007001c7d3e0706f05bc8c91901cda0a200055ca99bb2a8554ab2dc8a54326140c81a04e0d00034213e0884d1c35d4dc134a410006a95348d92a1ad542aa5582793ca112100640d027068001a10f507e310e02ea6d89cc1e800354a9a42c950d6aa1552ac13c9dd050065c048987a3e0009e93e272b023606c26d58e10db7144306ecd903216447b80a02f154001a10254f478001a9a10c41ccf88a0bc7540f04c06e0fc9c0d20443c8a7aea0049ece8809001c7d3e1702e85c836a0323a1742f01d2f49e8088266ea5bc84816064da8005b535a4ec4f9e00049ecd0216218780150240005d9c9b792f01acfc0024f687d38a504f0dc90e26e49c9d9b70731542640400b6d4ba80017613e5e0389eb006af55e2114cc0d83e800284511aeb5f07a764e99a511c0e0bd02b,
0x110e22050b256d80144c062006634c61c924a49c9a85d0203d01684d0500044c8732fe05c0781f1f8ba9b49d910c1c02f00d088dd0088266ea6842c8326d401c0071f6fa5c44f92200a1f02303b1f0089379c36e02603100331a6309a85d0203d0ec886764388950a364a178068446e804413375000d082b82d09a0a00085f1c06f49117f082385b49a104e05175007001c7dbea7924e0a4baa031c44a8c08013d602400027028ba9a1127146c94bf8411c20038fb7d4f25c0910892b64888c8e22543840f0254f4ba877809146c940071f6fa9e4b80a124e0093d8a364a024cf1cb042061b405f1c06f44495b244004bf9393841b02d36f000d081901634209c0a0076d4ba8208e124e0038fb7d6904a80097f0980dc2086723207812a7a1de494ba0ac0120401883410e0840c36805a15db48006840c80b1a104e05003b6a5d40038fb7d6909e09390264a744002780e05e4928024f61d04006c0b4dbc3187f1721b9b592f042061b42ea0005d9be8a12e05b8bc0ef0049ed622c35848600017668c5c23f8ac00cb80339bf082004bf84d050220200a9142c940027a6fad21bb37a4f05c41a144158021750596d460cfba4c49a509d99a801cda0005b914a09c8401916e0685c0276540d1958be3d01d40034213e0889d1106e002c042ea6d401c9d80f4020038fa782e2df0629850322dc0d0b804e494938342541ac62a1d3dc021750e23c8588038ef346004bf82f0e60038fa782e2df03820118e058d080068402db50003556e1a40a43dc3504ea7a2c6000d506c688294ea0fe3a20dc860065c021c440a164a0038fa782e2df03827c2c417cb10073a80038fb7c4f89d13c9770381f80127b3a2024661c148422589b142ee02175000e3edf13e2792e0750f09222320093d9d10025fd0198164a804039d40120038fdb84f89e4b80702ee4200c8b70342e013b290d84e4e1034648001a106e1721fc31aea6d602db5177,
0x106c1f45c000e3ed747080c1fee345812112c1e0258332864d4369ee00a174750700bc2180e8304f404018b690ee205b583a09edbc0034201602093aea6d46840c807001c7dae83c170388f7007010ba80c8e12ee49c701bd001c7d3c88700cb80438fe05c024e89192b607812a7a000065a100b01049db52ea001c7d3c2744f82dc0127b196405928002ec5b8b81784ea068ab9271ca1e4558b60a63504ea7a1261a46a8586d26148a91622e460038e71283587b36c1762e86b8f76da4a49411b086db83586a1b2209b78be17a36c7d3712584ac8e05b6e44b89691e0dedd80d9a801cda175009001c7c528192ae3943c8ab01cda05b0533a824c348d50b0da4c281916e0685c008448898738941ac3d9b60bb17435c7bb6d2524a08d8436dc1ac350d9104dbc5f0bd1b63e9b892c2564702db7225c4b48f06f6ec58c9100705e1f893800684510f592a5d40240071f0e256c0127b2540240e0290fc49c5490b0800840c3685d40038f871142511aeacb07413cd086c0b4dbc0012200e0bce52c50fcd080580824eda975000e3e1c4bc92a2c606c001aa0d8ac0529223d602400027028ba9a11223444a84c983001c7dbe927516c941700924a0197008724e588b9944392764430700bc03422374022099baa2100e004bf95b00009c0a2ea6844880071f6fa1c0c1a0319640592800e3e5c036a7c4ea5cd019f3300c940071f2e01c036a7c4ee5882a8240540093d92524e0240e0290465107eb7500009c0a342244ba80071f6fa1c03595b0aa090151730025fc260371de49493974158024080313420382136800e510168576d207812a7a5d40038fb7d142488a191d26a1b4950053b20342e01f02e03dba0520ac154b98065c021c939bf082004bf89b0ea2fcbeb71110264398a164a174750700bc2180e8304f404018b690ee205b583a09edbc00342244684138145d401c0071f6fa5c4a207b06a0e46403f3ce700032e0,
0x12584ac8e05b6e44b89691e0dedd80d80068431c0b0871c202c040b83a224862b6a5d40013e5986b85d87105c1d06c0100b76e8000071a86d0d080027c6b8ca04f1ac1c26156dadc5ceba006905284ecc0034218e05805b6a000d71a45b86fc6b4178b8282c94178aa3a20197003e07a1a00027cb30d713d0c50363a0b093b01e7540f2682180fd35a1b0444e888000684060108401522200127b28232c80b2518a6f9b400b010ba9b50002f09c9ae2756f82a8008892fe794f20aa0009cac2b7c2de314ff29500e509d9a2701a6c073087028ba80185d3fe41ccf88a0400093d941196404440723a2c94032e007c0f4340004f9661ae27a652df4178130247f0fd98800a178770360181c14c2970665bc848a012a33c020193fa628c49fe00e00c2e9ff20e67c808cb1140800d08864a019700921701cc391d105e0f81e8680009f2cc35c69221c7782809a0b42bb6906e1300f0254f40043917f09c07c2e0b76e821c138145d4000bc5986b8df4bb32817068406848000d70523289922dd1080d090111ba000684001ae0a4650280438065c02881f03d282c94340004f9660381770e60093d8862080f86603d0e62a84c8002f1661be8710e41c8e380920c100b60000e25dc431c701241839040042061b40024f67448203e1980f48813a04427db80890d02185c86e6d61b02d36f09c07c2e00d6e80000d9b0040729a100b010da9750004f9661ae3496f80bc5132500cb801f03d37c794340024f67443a0800c61fc398aa05e004bf8004f9661be37e70c1a8380861fe080002490e01c01000028a1742e8200000ec2f1af032002098452fc01c00753040080038004260480900700043c0c84500e000038093c28f88c81a0124940095b2fe5cc6292716e21c2f000e3e01c2705103e170068e1342dd000342016da80095b2fe794711ee00e0217501924e0038fa7d0bc00c3805e342218680a832e5bcf700701049d75019,
0x12800800185d0e61bce88004f85d93d9ad13e0f0369700725009e0d60049edd79073a20800027c2ec5c0ba1411aa00caf8200747b0360800e8dbcec85d022099ba88b12e0f07d8542ec451b994c26c240be0bf13654575371000d74a132835a27c3693a0725d4629762280093dbae0181c09f98b3a20802a0fb07825c45b735d40013e1764f66b44f86d2e00e5202424884fc5d8024f6444790221f00ec3e0466e04389c03f1900e43d83500a1784c062022099bab6c06e1300f1e05d4000bc17635a27c1e06d2e04ec3780c0e02cc590ed08c0ec41b701623081a83913cdb03c04b00a1787505d066d2d5906427adb41006f03a0c13d010062da43b8816d60e827b6f078211b98006ba509941ad1422082108f10424843b680003246e82f176dd1a100b6d40013e5980e09eedc0be1260bc398431241e40c1a53421a42bb690d4169b79260dcdacb00856e614c12a7a000038d436868402db51b00400013e5980e09eedc1ac176030380b31643b42324f13edc0588c206a2507ab6c0f012c0285e1d417419970334080378006ba50994342010ac4509ab68cd49a535a68824c000c91badd1a10c702c02db50006bb6e1a41ad10e1ac4381d0609e8080316d21dc40b6b07413db783c108dcc0001b68402db51b0040728398430009f2cc328b70d09a48820049ed4cbb04007fce88200009f0bb1430e6030380b31604844b0780960142f0ea0ba0ccb819a0401bc0035d650d25a134468cd29a935a2841ac0185d1a02a03e99c3b41ac0035d650d11a334a6a4d68a113a0de00c2e95f2aa0809a85e000d7594346694d49ad1422740f03580c0e037c5812112c1e0258050bc0cc3e836040001aeb496840e18a13b0b61cc430004f9660bb843144219928c51c40013e5986b80bcab8e50f22ac0736816c14c6a09d4f424c348d50b0da4178e71283587b36c1762e86b8f76da4a49411b086db83586a1b2209b78be17a36c7d371,
0x106e6805a81a00cb80c08683e632d46b255d40013e35d2e05d4648030ba674458972984d8001426a8d59ad13a0723140981215e8b8b58dc45a4cc6d22c2d20b0d080a34a02466800148ca58acc098d308d60153a66946684718eda81c02b13cdb00ab5720610dd98bb0103bc5132544a13d6f0816d6b6818b695aa0c13d2431340884fb700025fc4006c0b4dbd750070005e1ae8702e122e469422dc9ed948a117c00c680a80fa670ed03c108dcc4406b10e3a82e81d0609e8080316d21dc40b6b07413db78006ba5093db291436e035b2035a2eca185d26a1b40285e000d74a134968c0e09d03c110010a40a7410d00678953a66c40c85b11e109b431d0ac1546501123add57522f68652c0e8304f4c1061035072279b600c0e02c0908960f012c0285e0661f41b02000e001aea7b65228435b2035ad241c13b0d637464b74350039b40006ba2942180004e051753421de1f80e02f0be1240d0433d6218e88004f8d74388680366c01025103e5e4d380068406010840216ba9b41eb10c7440027c6ba1c4b784300009c0a2ea6843bc3f0290049ecf58860005e0389702e85b8178c91ba0bcea81e4d04301fa6b4360889d1106e8001a1018042100548024f64101f0cc07a224342ea6d07ac219d10d60013e5980340142f3a90961e0060703fca614b8330fa0d80185d0e6354cf9011962281001a086221929d100cb805d83e07a1a0178004f96603806b0d60bc73079030da0298254f41a42bb6924c1b9b586a0b4dbcb00856e6001a1044090248d082717cdd0d80c50401cc218004f96603827b17650c379d101e5e0461370da0581936a00a7642e81104cdd42f0bb0025fc2701f1f8dd00002717cd084102f0e610c492ea0009f2cc0704f66b4628bc1e25380127b1140809e0641d84286b0d518a248379d13b21cc2185d05e0441337501e5e00f8fc6e8db5750004f96613d9ad13e1b41c8bb1605b8a1816064da85d900,
0x14c8c2db980013e1b4d683948e9ed938c914001c0981223e4ccda1d02b07340201940a5a86d2042cc6b45213242ea39d980a34a02447221000d08000a41416de5d4c23581f4ea81e07e4e0690221e453c0097f3f03542a8fd6ea0093d8c90b6028d280911c684000436841f43986f0d06c0101d15d435c0027c6ba5c049813024564b58dc1f6150bb1136e66cd2a11a4ea2e43f8636d6bc4e81ad2782f07894e6da8acb282b1900fc9c10e0025fc1182901002db52ea6d8000381ab13e014b985b0b6220730c708e054499a52c021441b70108dcc7cb7134210db50ea0ba14c12a7a0d215db49260dcdac3505a6de12879879030da00035d2846b1588a10fa7104e1130a8215b98065c01ac410730025fc3f8631721b9b5a350181c0590ed1623081a83913cdb03c04b00a0cc100870103bc3e04607620db818064a0093d8c90920681706f3a23543401e04a1546501123a1780e8304f41f41b0d66ea00021b42196ba80027c6ba5c0d68d70025fc260370480a8000706f0e4cb78d51de0204388818a0ec41b701203e5b883c108dcd7518b04000c2e9350bc04018b6919a1cc6a86f0d03240e8304f400021b421967440027c6ba5c0d693a1ac00c2eaaa5529701b07d000d74a11406880f4668024f67446482904602005b6a0540902a8fd6eaba80097f19a1cc378680009f1ae97035a27c658065c0289ca393282e49928004f81c0bb86f75a019700d63001a02481a518c94060701605b8a19402004fccf820006354658c900a1785f016064da8379d13b2174088266ea0013e35d2e06b44f9420da5d8668f129c0093d88a3a20805e13c0c83b08536d5d40013e1702e86b44f86d2ec0e49e8cb1184dca185d0da001aeb492844e81b8be2862309b86d02c0c80285e18a0ec4803c0de288ec85d022099ba8154805d47c0221e4dc07d8542ec451b997c17e26ca8b710025fc1181c01002db5000086d085f074222a64e8820,
0x1000919ad03c06e4fc530ac10c17cba0004e8d19bd07114496c5580e6d0014c385e0006b41c54a14a24c901c701254d2d8ab01cda002987000d084984401a325ba05e0009f0d686c0709ed23878158218080310be1240d17405a15db4aea0025fc3c0004f86b4360384f691c5089376274410073006174a514911876c6499309423c2136800a178530004f86b4360384f691c5086b0f00100c94814e25503a064b028449a431344441109f6e07144e1140049ec3c2334bc4283213d6da37c4b1ee44e020978a22f2c941081801c109b400f02e07c2e00d6e8228e88200061755d8d01500d932a3816a0686485410adcd750004f86b43627b48e2843583714c02804868000ca58a8040102840201932251d2b98f2cc294b4000634c8193005126720038de15a3043007118000194b1501000c341c800e378568c10c01c46000a0d002435b151884381f8f56d87144e1130a8215b9aea0009ed948a10d6c698a9730f00100c99128e95cc796619c73c0031a630c980286b008065508a753ecd867895000ca58c0090d0900db9d82121ac208081762d51a80c0e02c87684607620db80b11840d41c89e6d81e0258051d41dc40b6b07413db7833006174c61350bc04018b6919a800c69d103a0c13d1b00409440f81701e0197024418c704780d31785edb68010d05fc4d87517e5f5b88a65d41240d0a164a24c0027c6ba3240214814e25503a064b0028cda33032c40b901e3c08c1848d63767705a8c90181c0dca611206e12f86436c75c198065c070d378221f00ec3e0466e0700f383f1900e43d83500a260310030ba800c698c3a20809a85e1d20407a369012044133750fa0b4268282782f0788d36da5f05f89b0eadc5b60010d05fc0b80f03e3f1ba000086d0975049034285928930009f1ae8a014c0100c99128e958659b53a4bd99e8a62681843d000656ca5930031ac04c0915945c0010620aa5c32c7d8544e47157503c,
0x11436dc188316d200050cb31ce3d1b480013f6de5989d13a9e8004b014a09412a7a000286da8300609e8000a1962394bd27a00027e58db501c039b400095c2940c0186d000050db3084109b40001432bc2293008a00004b0e1c4731750007297442a8555d4001c95cf1ba58575000b98e440f81f5d4001c85cd0a815175000b94e3c6da505d4001c65c917e2fd75000b8ce2c110225d4002e23890d81b175000b84e1c5e24e5d4001c25c11722f175000b7ce0c1f83f5d4002de38116c2e575000b74dfc0a0145d4002dc37d010021750006f96e41682d5d4002db37b03c07975000b68de4108b65d4001bc5b502608575000b64ddc030065c00013927a4f89d13b278018030380004849191f240488048098120008390820c4140080127b0005c0bc1762dc5d0b90030061740013a27c5089e1400080100c80021443084106000001a100013c290500010025fc0006c0e01a8028050bc0001c03c06c02805009000020020021b21240d0065c07118d0004f89e93959618404c091ef4f801c0000841c84084878026048fe1fb310030590ed08c0ec41b701623081a83913cdb0198201406482136852a509d98040327f4c518900e00c2e8ac14c0f0423731561909eb6d1203e5b88050f00741827a07413db78730de2882481a0200c4168576d20004990d0e0d082200d192dd17505e0009f0d68384f49186b8030baaad2e2b656a668b80006b8d11a914207a1e00185d74c528a484a11e109b419c5747685d8b50340e44f36c0c84f5b683b106dc0480f96e20f04237300024c868700f0d082200d192dd00027c35a1b01c27b19a04c091fc3f6620060701643b4230b11840d4198a012a33c020193fa628c4807006174d6020158298558050bc0001c32948cd31a73546acd681e0bb0181c142a843e4a0c1000048c0f0a08ac0181c0dcb4e2986e12f10a3e2a081000048cd39ab03c06e4f4559ba4c622c060702804009f820,
0x103266c0c800634c418932200a3a87505d000509a534468c0e5a90e9286174001422744f2268091d2024001ad68d32c1e93038e0240000861e080d60200000f0a192e2be0800003c6a4d759414123a554100006b4d281e35d27eca02f1350bc001a335d0784f48691d0bc0009d83c688d7c3810d0e00012354b25a55803800010c399612c4fa01c0021021a4ad52807000c390810b20e41c100004f85e0b794125462c100004f85e0b793f114228100004f85e0b793d252eb0100004f85e09da472de9e4943ab0400013e17827691cb7a7724eea8100004f85e09da472de9cc9298a00e0012314227642c9118900e001231422764248f1b00400013e1ac560471473b3000290d5aaf204409928000e09f4bc91b304c940027b2f228c51b250009e4bc9193ecc94002772f2460fab250009d4bc9173e8c94002732f2458a00200000f09fa432004001000027e9048a93f0400009fa3f21c7c4100000789049e90c5040800023f27a0cc198200000f09da3f2167c003800010844868a014001c0000820e82c831ed6ec002e809f20a9e5bb00099827c650ca6ea00050dce9943f47eb750017384f82604cdd4004ca13e1702e37400132050dcc1f83f1ba000b9827c220446e80026409f10a215b980014372c420846e600050cc71f63edb980013f72e639034f0dc8005c813e404beb71000286e38f91f2dc4000a19863fcbe37100027ee3cc313e27db8000143714418836e000050cc11f03e1b800013f7166085a0b4dbc000a1b8613c27b6f0002865f8fe3d8dbc0009fb872fc7d2766dc002e009f1ee5edb68001436fc7b13d6da00050cbb1ea4f1b680013f6fe5d8f41eadb0000a1b7a2784f36c0002865c8c8190db00009fb7b2e43706e6d600050dbb102205b58001432dc76a756d60004fcb7b761642cb6a0012d4528c718eda8000a1b712d00580b6d4002dc09f0640c9b500096827c2c0586d2002590a50ae15db4800,
0x16c00dc9e13a05c8dd328a8024400871150084b8560006b80f01b93c274918138124689815a1b73b065c1990c46c9895c800078c55a43506b00dc9e81f0084245419768c340770006b8509a40390361382880c0a8110029eb002060d401b0006b0bb06c2dcd70bc01a00617c5502e1704101f0cc07a014270510181507e0b70301140d0003585d83616e6b85e05081b036468769ae1fc0d04903e0a41586e8fd0ca3586e134056320160381ca694918f01a60fc7b0e418c1d4110f9026548738661860a097806084078188050e41441680b08e0547c0fb1fe6840c045018000d61760d85b9ae178142ca40d00406c3b8cc8ec32a759081360340018831663cca58a3496bed19a735c6ac5080d96d5584b80031268c50c09862130024558080da028098006b8c418b31e652c51a4b5f68cd39ab03828406802194416230ed9962da001ae3462840f409804744c09d2303464e8d18ba560ec20050961be0018831663cca58a3490705092380812c37c5d89413c2e87b24f1062f47c9601083980584702a3847c0fb1fe684050e90e604c930810a60c0348310d413c250f30f2108008441d03240c1a82380200027c01800c1404d03c0c4e881306e130108300e82005e04f0c61fc0a0810022140681b1d03240f9e90342280027c35a02006125092068939283a235c770360101cc648270de04c0027c35a1b04510c3b604986a3816a069862376a00101b0a80e604c680ee1923340027c35a1b13d86f0de2180027c2ee04c098c21b00b8e88004f86b43627a2dc5d8138041144a4951d10009f0a113a2de0200088504e0207787e0380bc2fb1900a44c068c93a20013e1ad0d85dacbd802dc04c298d404a04cf081b0022142e8002f06b66406c2ed65ec016e0d644c0180f02e1507e1142262706d8840005e264176b2e5b8358a10ba7642e800284d75af83d00e74c03800630c81880080044d0e400700043085003010ca507210,
0x102a0b81791b018000bc825210b642bad65aeb60129902a60609dad108646c060002f22941782d132688c3032002114478333f228c44916014d041392e3f446c060150005e4360a405c010c99494125280014288e09c13a2905c328d911722c4608c8a30a81100084200c1010a11b018000bc8a4684054022be4244b95fb5405c060d40eb25a3cc5602f3f446c060150006b0bb06c2dc0e41990b0086647612e21a2b02501237097c918f01a60fc7b1b63ae1986182803c0c4dca611c83183a92f05a02c2383d3420887c80106c5c51e8eb25a0bc79805068060d40492bc068060003585d83616e0725e00a80421622c4b92e066049851c60f418401106000180388c00f0378568c12680ac6402c070394d29ba4c82442e84802a3e07d8ff3420602280c1581287592d1e6000d61762dc0e5231780d62858a83d01e05c2a04425e0b4190002ec1b0b71780d6dd84f83601e05c2a04425e5c51e80c00a7ac168320020d8170183503ac900f33ba5689602034a000d61760d85b81ca4705e158291dc3761880492e21a1986182803c0c40d04a2dc37c338410183747e8651ac1207e05402e03c6e0fb2680ac6402c1f00e0728050802a49782d01611c179a105c060228eb2403ccee95a258080d2806084000d61760d85b81ca471420d8311dc3761482b0dd1fa1943d061000180388c00f0378568c12680ac6402c0703940208b25c128463511666744b8910ba1200a8f81f63fcd0805068124af01a05c060228eb2403ccee95a258080d280c0006b0bb06c2dc0e5238a162a0bc3f01c05e3bc009eb0be000521762dc5e13a071068004828553d4888210060808508d80c000291a13612f20b89012d000c3aa581f0248d1302b336e42d189d82128d9312b805c4b0101a54447a82a90503e11cd08c70b0b21370b91eeb3d388bf2020280d92e344264168323f446c06000358d70bc89f04e0110912e580d4cad027000cb5ae03c,
0x1064000d689f0d641c1e0020046d0e81a41e048c1f8f40c83b08511f266448630e404427c481362980101b0270142f80688502c1609715839a344618660180784e81006e2840488d0ec00c078170a81101282a0483741301c05208c168320006b44f86b4140f09d02f602d14cb0ac000d1d8903c0725041380014e521011ce19e25400315652024048cb2b07351802f36c75c908b02dc025161692a02689206c0b40ec3e20f2d66984e09101836c8183c12e6740202706c4b88681d02c160068850224c02e0a10ec2340180f02e150220250540906e8260380a41182d064000d689f0d6d18040370d66907812307e3d0320ec33243c620e316c1b81c87b3306984e09101836c8183c12e22c0180f02e150220250540906e8260380a41182d064000d689f0d60e40293f06c0108701225c2b00003c2789009d2424889181793421e310718b60dc0e43d8352a02689206c0b40ec3e04603a0580688529a7885a0702da6500885c0181a03b08d00603c0b8540880946a81518e160109e01ba0980e0290460b41900035a27c35b460104ec138621300284412e000d25aeb5f68c0f01c01d2604f82e1c9018000d689f0da020169750ce0304680b02c0210d21e1423a8d20f107e3d8a69121360887c8e242699c030421763a43b8ed03a3941d0fe05e0e4640641ea0ec7c0901fe0f07d84a04e04c688030501340f03104a0dc260210601d0400bc09e18c3f8141020141b0101ce23c2280035a1c0508340a85e02880c0ec3f05b8820263440182809a0781882506e130108300e82005e04f0c61fc0a08102039c0c0450006b45086d6500bc208670180b4438be0684b83801105c074728771da0e87f13002039c1780035a284358360a81382880c1f8034001ad1421adae0340ac148aa00c1ba3f4001ad1421ae6502f1d24b805000688d19a535206c0f0170e047e030510101ce078188013d6218128001486b4388153be854ef1bc,
0x106c2180000c0002904f8060fa3940f04d0503d01f8f11a627c1109b0ea00c6a82101c0e0988502223c83605a0585a05280b00a018168320a81106e8260b67ac128d934a238d08360002904f976000754108d516c4e06906c1e453c0182809a0790b932148408a889b04427c6d16a28c000178470b00800100500c0b4190540883741305b3d6024128d934a238d08010100d8000a420c02c0180f02e0941502403808c001766fae45c99720d60192b15920e6a822947000008031ad1ea3687f8dc1f64d0158c80583e01c0e53426941b000148418508080f06d19b98f23ece4a3000010c6991003212018001220046948f00441804ca90e715637c4b1236b20fc7b0e46bc0887ca0d0da19cba82e1685c8108300cc78c0f0312b87980a0812ba4e45e04f0943ccde1de00c108028860462341680b002160238083420d806000148418bb8090080d43d8e318843c5b06e0565945720e4ba5713521a0281648d2543664b886a1026c3906311204427c6d16a28c074330c304e19c2082d064144270540881482b0dd04c0040284d1a20790b8e72a44c8520d91823783c00020e080d292b012408d083610c030000a420c5dd8a8080104904d1500d81681616915e074330c31a20790b93214800017820004408720c62240884f8da26647c4889c34c36c818dc2d6564970270ce104168320a21382a0440a41586e82600a2010f0bc1f40047f1ae670bc86c9a51822b4d083610c030000a420c5dd8aa110121183e0c5000d501cb566b4508040a02560000410d0042809580005e080521321a230c3300c03c274080371420243b00204e0582c00d10a0442e08d00603c0b854088094150241ba0980e0290460b4190050100041a015000290d683615acd030107000c55870052160bd5716f00e001a4b5d6bec541e8273c42d0380110b8030a69310a02843b0213c00bc831ce31c2340180f02e150220250540906e8260380a41182d,
0x206c0180100000800000126014030040000e00112e004000a180103e0040054b00c61c028040000f4010200040018780135600402800692000d40000006b002843008001ae8032a60100000900431c0200096a0040c0040012b800003220094002cd6be0887cad36c83747e8655984e83608300a6100c80228a1405716419c2bcb38a50f418405934056320160f8070394008063426941b007000290020a646446876b48122174022af25cac1a380a066474041ae1fc1482b15d6b81d00180f02e1507e0480c62f02781a0007986ab564d45700480c028204108301ba3f43287a0c20940c80228a1405716419c2bcb38a50164d0158c80583e01c0e5002018d09a506c0005206b00eadcb8007000c79aeb5f6a40f4042b12343b5a4807010068290560666104885d04a1200c80228a1405716419c2bcb38a50000a8120dd1fa1943d0610164d0158c80583e01c0e534a6841b00100c030000a40d6d28048040c42602f12e1184dc560b3096028003286bad7c1c35a6940f004005308064011450a02b8b20ce15e59c528860486a46e8fd0ca1e83080b2680ac6402c1f00e07280100c694d0836000290bb80021804858b4a45ec01a20b269a010cc07b1c6310878b60dc0ace78ce41e1f09209a2a01b02d02c2d0294050be25c1c0138670820b41905109c150220470b02d0f10520ac374130050985341080e0704c42800b1b2694471a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 11 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨1, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨1, by omega⟩ false x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f1 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_70877__k7.Helpers

theorem PEqualNP.Outside.V_meta_70877__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830639870274240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830639870274240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_70877__k7.Helpers.upperHalf, PEqualNP.Outside.V_meta_70877__k7.Helpers.lower_0⟩
