import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125817__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (14974415930955369395 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3149730069 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (48405 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (189 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [11, 13]⟩], 14⟩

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

def F_3 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x1905277e400c8952aaeaa00321c82a9aa0000449140dc449aa7545837e0000e037a99500018240981900008ff1f002a5c78000031d2f12570e3e39580c7000a923d00000c6f1ac663ca8e3bc62a2c5c00a8400001c2c5800c5400000008ea39c52a07ddc18e000340af3914f405c02429f2b884a78e34017f53800c4d4dc4b11a7400490cf7da37a70008d9bfc414cc3c00a6e356f80000000a6a3448c0000000a6633001bd000003894b8cb0e8c4007d5bc5297e52400c370cc2c00a630ac2400001f4000005f400000007cc00000000017c000008c29700000a5b080000048800a542e520bb51df200000000000006405a2f099f12722e20c8200000518007c06fa504c001ef00000000006ec00000ff000fe001bac1f0600000484008b446a4c9b001ee000001b8008b0007b4ada489a001b9c1704c0c00c084b054ac03078115b80c0330b400387015ec2b3804a8acab1b46c2a800c02ff1dd452e8fd480fc5e800a44ce264761d4fb260df18c0047efe3e94450e2a00229000006dc007b290a3e8e33400a340050800479793e5b65068c378003e0006d628a2e8aa24dda20005e2fd2a4361894018456370005dc001ac6a1802a4751c2e6fc2a00046d1a5d93f5d68789ca75d09736cda0f6fb3defa7ae86be6266d00089400be2f77aaf6464006cef56ca246c4002e0006c00088ef4bce857a400460a623c8e08c1c1d0004f9af5cd3d889e86b8003d8005c97179c00a11ad204d906c006b0006acf56a800a0c007980045c006a4003d28233000a0400bc9e53ce808853c15459152f19fd706a16f5baf0bbeeebb6ec7916d110000027e14c00bac0045aea882e93c8000013b456e832cb74500087de378a7d1cc0e0744908817014030200d0680602419,
0x1da8000000000369da367d99d700000758000000075566000ebd94002d458b38000026a000005940000000b35a0b3000001d400000002cb83d350000074c0000000b28ea838000019f00000002696780009400000c61a66800000314000010c00000000c41a0400000099d9d3a59c230b4d9028d8f621783a30d0b22c940000066f61b25d25919a1c40000266b2265000009903f000003a2c7836633096313c00001d183360002c6b15990c400d7c2c120675888a11ce7000a31ed617404e048270035ed766242b5cb113473c39b0dce424c1d6ec2300a29860bb075a98359b035882800d5e5f8265e00000660669765c96c00aff5696a594cc0000258822be0035595c89078bf4c960176073587a4c4342cd9757e06d51cd170b200196001952855e6500064c5b39abd95992646052215dd4e04af352956bb4c190733510025457000d400080d2f002baae74f4bb4e4215b80b4d0025363f4cd2c00568d51352d94ab894559638a0804872f89f800000034a19418d25580000072e500000093d2c2f400d21cad1f462198dd16b70000024c007ff44d0e4ed080063000000007264dadb410000055c007fab562e4c0000062b40000007215635070cfc00cf80027a4bcf555092b40033c0000034c007f5890012b0033bceb39ce337cd80034a4a41c00cd40000000ace49000000012a002b200000000000000000000001880000000000000000000000000001870033400000000000000000000ccd2900332000000000000000000002c5860fb317f000ac400cc32f2c000920d171c920032e00000cb72ccac004185acaa477ef2971a467140015c854a2b05532841504c9c0061479abe450000061244ab800ab5fa00000c9800ab325c900054c9d90e4200323,
0x1000000000000000000000000000000000000000000000000000000000000b9ee600000000000000000000000000000000000000000000000000000000000000000002e500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021d870d8000000000000000003a10000000000000000000000000000009e8c9000000000000000e839f000000000000000000000000000000320000000000000002e4b8ee2b8400000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000001e10000000000000000000000000000000000044000000000000000000e7adf0039db7b9c0003c258f09e53a10d6c0d5a63bc00000a57827877d3931c00e6d381c90f3b9de002775ae769d4d7000000039a7740000000e6798149a586c000000000000000000008043adde5f96e579400274e4c00e4b9100390002dce3c00002dbe3800b6b8d0038c00000000000000000000436d986ad8b5f8b69219862739ca177721685400e2b89b5ad5b500000000000000013768d6a852711fc3b1448d9c2d384e12845690000000000002d2e23879be1076dda765a2290000000000386e17849ba6d0cb839b26b0878208381140951f9d817da104d68109670bced3b380b441f02b7fdfb7d00000df37bdeb7900000de01401029001361f40700410002d01f00f00841ddc0002f76003750000000000b3f74000000000000000dcc0000000000000037200000000000000000371000000000000000dc00000000000000036f0036edb76c0036b,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e8c00000000000000000000000027c00000000000000000000000000000000000000000011344a1e444000000000000000009efa269c000000000000000000000000000000000000000000328f12d80000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x12d8348f10075d287c005ea516a454b0da6d2cf40c24c1e2cf4898d23c20000328b522a306db12624db8002993bd1b1b90022dc5b400106204411c3b38004a046592e00041881104562ad416b21670518eb2ce4ee085b28a46427789c0c60005d9222464993652109967451d9d1df3acb38004d91325cd908190769ad05b2157aa1115a0d6d258448131036128123680fee8d960009084951497709adc4022741ac0009412c2547e8fe1260a2dc019a214de003191ff5a449db780400684d691e7066358028b240e7006a9bf0018c8942d55acb48fd1fd6220347f97e29a0010220040520d88002000200c93993b80205e98d46207003311620003071043b8ac55d82855cc34010003b45b8431dc0102f4c6b0d001838822b1050ab8eb1d9622218b6802000764d080817a8114d800c1c4115d82855c75d8801c622c414e0003bc7723636e0e4ca8862d86560003a220444879121516cc4319587265475cd00165a0178090090001d0a414a440888a321ec1e9f00b2d00fa1780900903c47c7d99b0c4228318ea6da0641da6b3389f0909d659c1fdd1b2c0005df19b620e4ca84a1d73400240f1c548a710006339689f13e36621ab71cb395728e4dd1b976560012732c6f4cac0022b654de5958002a6b41bc32b0001cd358216ca9ac1001f09e0bc1236827031806364168ac9b68c36589f1b33824d4e05c000903cb41953626ce0032bb2b042d9535b915b6b696cba3064091b40c66c4031b20b4490db461b2b6ce0032ba456544d0368216ca9adc838e71ae31c5ba36d4031b20c515eda061b2a6ce0032ba436c4dd1b1000650b3967362000c9db6b726c40019236c6e2d88003226d6dc1b1000640da9b7b62000c79b4b6e6c40018eb686d2d880031a6cedf9d18004a2d99beba30005e5b2b7c7460004bb646eae8c005206c4dac3780a012d95b52ce6c8dedb9b626eedb45f07c6d84b03d81e5a0dfdb43676cc0033dba3,
0x1656000a814629052911b1d02cb4139215656000a814629052910b0702cb40d1b2b742324780b55dc0031922825280c2687444ebfc020da1b23003985c00ab082d9c0006003192d35a8b782812a2507d8022213ce6b40012c2544a1d59c000abfc0183a2d223c801c03ec4a8fe028210390831cc1fe2442881e5dcc74688d06580018297453383a6b28a996be14b1ff5f8d99cd2d65aee290cb2b0008a0a8aee0560400e8226e00653588b0b2bfc0183a2d223c801c03ecc1d770285f8250003055338398128a5eebe14b1ff452c740405a03426007a500a6008638a808e1919c00019035c5686902cb408632b05225c6f0391702880ca6b09a0d9598281fe6b4020032d20e9378940018398128a5eebe0ffa292481d0283072ea099b80002584a0951fa3f8b8428aff29e1a8230376dedc01d0032d223ce01f626e0596813900a0a130b1d5ea354802ea1721802a8302f20fc003055338c97baf83fe8a43aafc48c1d88293702cb417f91f1f65e4002290eaf70a62e15ea014989000f206d7507164e0c07d91f07e0653585d0aca547204d06cacc7f9e76e0259430d92d28404a1c03ec7a57a80060a139812f75f0a58ffa2924abb88103526e059682fc3ba7dc480004521d4a63d12905296a2ea00a6582d80009d209d50505a6acc028c06b40002748f76e1416f2950900394ab07566060200d23c20c4038015d8ba8005ea010a2d7684801ce15c23830017a8040df5d8acd4a84801c9b536018080348f1000bd4021458dd5d401d772ed5d8000703705d201c0093a3146e0ceb6922655574ab45d0100dca0e6d6ba8278aa0ced9cf68e96d426d6680c6c82d1b68001305c54ccd76120c42400e52ec25a38070025b0e4818178002f52961bc008042b43c23499eab40017a945a9152c00d75018684ba8e49e31a487800006516a4d4b0df5d0060698ca39278c038015d0ad19eb120de002f528b522a59462e90309305e1c9,
0x12a0f45be8165a04708d80029c518a615079eb9c03ae71942d8698432560014b28c012af007808578069022cf4fe14c000ff8d40b15db7c0864ad5a0075be78087800bd40094b1041fe771bd9ca5d2004a31d659c0613c04009e000b8802132de8038016f42d9251b7048da02188545a3a9b680c6c8dec338aa6f0049b38000a24acb88ff29a8a5120710dc00d9e33c1a4bb4005ea006a2dbc03814cde1bd0126f21041a0560ba3445a36d6580002892b2e23fca6a294481c43700312adecaa0d243cbb0005ea00637dbd01c00cb45c3b864dc0030702c20ade52894a038019079da3b20200789f0a80030728c058ac481b70038018de95b448824fca6551a61ce99b9390455b59bc31c6bc991516e04a0cf1b838e4500380121e3384d8576daaf0093696580200788703428c1a0410005c46f0950068a42892b448aec3707129a4107fb785d41c4180ed21c0017c229440889122d40eaddc86139656001148512a2dd40c90e4d6741440004441b97dcaa296dd00c8ed4d6669140004401ba58301292dcc0c8714d6741448004481b9472fb954535b80193ba9ac238db000be10f06e28edbc0c9374d611c540005f08995886e29ed680e0062948c52880801e27c2c1d83420030728c058ac480b470044ec4f9712e0798ae808328000151068daa30162b1578bfc010f52e25c0ae81a10e2980403432829c1312a3f80100188d4ea06c0e83c070bfc6832c1220f4830515dc001829745320a8836328db359454cb998a30ff2286847d9098506840014ce32514bdcff2285a6b5182ade0a0bfc0681326c689381f65fe00182a99c64a297b9fe450b4d6a2de0a07f1a10165a01a841ab308c2e41fb3d01a04c3f08c00a0a02d93c1923c05aaee000c154ce32514bdcff2285a6140fe1295fe059682186566983932a5fec7583b271923c05aaee0018c9141294061343a33d02cb4138a14656000a81462905290fb2702cb410b9db,
0x10dee2802003068888990220360745b865138e18a88780ac0403306102cb41b307265454c8210354e00016e3251aa5d5c28f5f05203a06f9572b65894e44c518a54b270e034099363445a509a7000800d7938552cd5c5f000c64a355c2d75bab796a05070cafd1e00d0261f81d0501180145f05c11c0031928d570b756a050252bc8028c01b49597900009cb5d6f05024ee140285c0e6958f400009cb5d6a050246d5c028c01b2d5d1280009cb756f05024aa580c8300aa9ac1c8de3328a0002f8604c04a4a2f0908bd4b0003706ca1eb8409003917a9613a060490523560c4038015d8e0c9d8eb1dc08d3f200004000d515c0b0131c2000131838b9ab01fcae557b3e67c8bc2400e4da9b00c24a16c00146dea0100186eb8300e004650b61a63842918c37caec7a2ed1d86ec0e0062922799c1d8004001bcb83460adc0412c6fe0004c60e2e6ac07f2b955e0b1c2233624100038011942d8698e15da3b0dd89e34eae07989a1d2da8063640ae094c88806da02007b7f038019079da4600004c60e2e6abc16460206e0c0415c35294029800054ac15c8261fee055e09b0aedb4222ed15442c060246d0d9061b67000fd2655ea2e2b98683845cccb0003f42928a028b8001213dc081e700001fa228292146652e600806c0e81416e194228e96d4031b20b46da145c18d1072378fe0e81f6cb1d10f05cc8740f3825a8b5595901144065bf055048da06e26b02246d77000292fd1140515eee100213e2e8098950000a335e6c92c2504989524d7061c9951d73400240021e4408a11160f704085b2b6204007c0f3800d81ac8580c048da1b20c36ce0b0001497e88a028970994e04022e60360740a03c0700542bb6d018091b4364186d9c289c606670001a1d1e0bb8001497e88a028ccac64e00010006f2800d396e2da1900060e04eabdbf80c6c8314580306d09a09404e658da4003d0130f4c3ab7e02cb4030055000538a314c,
0x100af65eaad4564a102400e0245f0c5a8e0e061ce98fe32e461b597b312a282712833c2b1ab804360960229d230c0f9b52960dc590948936d80542bb6d066b7c019125dc1f05f3690329ac088d0216031b2067054c04148470c2a10160246d0111b3b2c0008a16914d51412c9428d364015ecbd55a8ac9fa2a9250b1554872654858eda15428cac0c8e648e9accf099042d943fba30d81ac85b69018d90618910a21f0592ee6cecb0002285a4535e72b20e05a84c1702e8c049e1c0000a289612a756b7c10b650942ac3ba7705e0c8630af30acb0063640d0da0002b05a8be1240927eaa7028b30160cb055a845dc0011463251ab51592d25f2a6c10b656020a84c99d6d21103606b0ced9c060246c83145832c6d00b00028d5a4ac97cbf4508270930ed1e01f12d8165a000094ad80ea538a314a2985411838401c0c403b83080274a523056848d4daec02eba40094c538a10ee002000024005ea52a0b480102208af41898c0a4120072de5ba01d6f9e021e002f52952083fceb9dc508008002831006487a3520a635138000c1ca555c297576ac52f81c00c8d587b5101080c4f8583b0684010006f26a8d4a5f0018394aab8576ac41627061ade51aaba6fe02101a540018394aab8576ac4163914be0152f9b317e0f00004e0a0b716f9234260155ea840f206c0004e0a0b556b1252d2034099363445a509a700018c82812b70c3545700d0261f81d0501180150525f3d4003192950a0b716aab0252be002a5f5f01e41100009c1416e2d524ec7c02abe16e2fc1e00009c1416fad8246a9c02003068888990220360745b86513839cbc3862a27411387833450c2b0100e4ca8d1b2b02cb41b307412e0e5178db08e54c821030ba7dc158194d6e280002dc64a354bab8568a3d592f8604c057eafb0e8a210cb2b6cc90d8faa702cb403a0c270e304b1a27552b154422f50eb100002dc64a354bab851eac97c302602bf57d874,
0x15764117c3055ee8a10f22429ec3c3932a43041081a7165669093800c1c4a95da024945c9144b2610059683756b449c530a50080880d81d078184238971bc0e4688b46da065bb903208210928900281a135b6f160315b41c4116164c41d5018255b216505a099628031280e16732c0005d56f22951a0094b1280a2c04010002e25c0ae80832a651b70066f60285e37919caa82083414c29c0217527c5d00012c004a589405176eee162802000de4b8970140020caa046f80030702c576af2352aa00a694601732664640004e5bc0254c2e152e4a5548022761502c00020ca307f3895380206a0534a86a40002a04cac55c0ff45ac21a2a2d1d4db5c209d36e091b437a0006e04c971536e049637f67c003072af1305cd582b9522bb40916b0523980014d5ec1d54700d0266983887e0741404600470ad5c5629b062114e918607c3e0ab0f16d4a585906e2c84a4499421241480c08508601c00aec706048b58231f409c688b40329ac23861160314088291a042d9636c02a15db680c048da1b2067054d9c0a29c066b7c019125dc080002285a45354528d5665d545197230010019a65dc6c12c0fe3a661c3828e3165f02400e2f6625b580540e8e4d20090249cdd1aaa640a282712833cda596291430cac38b860407b00022809c534282b32ea2543a9b200ab64923f653682d5533266206535a7a0e4ca90b0e605291c488a465876d0aa146560340987e0741404600463e7bd34b6c2d22acf620d6d2a9c19adf0064497707c1648b87536d4584d1b500c6c81a1b4067054d9d4d80e024001142d229aa2946ab37eaa702188545a3a9b6b7a00e005763834f0085b290d746a4506b6905e0c8369346d4031b20686d030c488510f82c977367080dd8002285a46e146ab37ea5d14d8216ca128ef9fb538ac1bd09d7080380902f06431857985536cb0063640d0da0618910a21f05f0ab552bb9b3800450b48a6a8a0964a1469b2,
0x14d61e81b96112000169af65f21d16a22949806535ac75588215135022c6e965b6b2c22409888d67a0781d84a042d9477a7805e0c8123680da4d1b533025610d859081761680d15e15a2199c25a38294111a4c1e20c42400e5bcb74038013c043cdf2bd0b0151872a42760b94e0002ce1306780040721016a8c252135988216ca1fdd1b2c1347b474b6a0d81ac548676cec30002b4576a5d48174130cc010b650fee8d96025136208408576da0b034368018d90002bb52e5d0490986180306217a6ced902b8156da3a422b6a000b7d69ad82eac2d4e00011c1700d05a098b11bf967106acc5d90819e57c0285b5bebb4172893ec00c9b07c17c0016f2d340614170ad4614b0c003790104b00060e04cae95802c588a706592e0980008328c560ad416a500042006c1910a694000106574ac082029586a70ee04c000419462b03ac0b552048618c2d850003711214685c11caf15480517c4cc8c8175d2004170005bc14170ad4252025448075d010146a6330e74c7f197230014af0ad29e135b593a314a256212833c2b1ab8044f43686ca951642ed619d705a754c40b31f805d7480159ca90018206d210c958745da048148165a0bb84b8de1842e0088d02160653585d1a22d1b680c0482adb43640ce0a9b3b2c0004a95dade2ea8a25994e5a889c3a2d2636700d28330004a8962d20121455200d0268f570ae06f6de0010001ae320638040060788c93300a4206d295636a905933002eba400aed0004a96f2d4c1cb4945dea52cb850105058603409a9d2bc390bf88f2be0159887c0004a8272d45a4a2d4c2e14044902848e54801001919266848b400d026a91618e42fe00095632530b85011240a123825b3101a04d522c300a300722951b28441313e4201f0590005bcb494c2e1404495980165a01c4870ed3ba000a821e29c891112200eac80ca36e00cc34672aa0bc1083b03f06a0c0350463461c9952174e4cac00296,
0x1096a44048492f43bc05b6c65800016ad32ea5cd7c5ea7e8d40d1b2b0e4ca8a9904206174fb82b02cb403a09707236c238194d60017c302290a354b86e2a08a03a2d702cb417e9433341d04b839032ddcc01833020dd35a2f6deab43c0005a6be16a2b85b8c0980a8a52e1b914ad66eeb596ba19218cad770005f0b50a8afd5ce1083102751c3980ca6b5fa00016aaf5f0c08a42970dcbd8a833002cb40351600e825c1c8db08e00157af86045214baf62a01c57e872654859958165a050d93afd332cc01f2430f0910b1a40182500b10005f0ae16e301290a357e86f68a494330db0e4ca969b2b000be14686f0e88811422644451d9801a0b40942bb6d5380000484c016085b2ae60d0da03606b15242c0633001c02837b64186d9c0002d5185da652422e8cc810b651dea6c17832048da06300005a6e0bb2422e8265982ed1dc5bc01000012028379a72dc218351cf02cb408632b27e1802a889094091b406211418c7536d0320ed3587a06e9e0700c46ce14c6a2dd1484347787f746cb198000c6521016ad32ee7840683a0a0701c32b3050c40099e14981281236839e8780188421418c7536d0320ed3587a06e380623674f02903fb2c21ae8c7188f0018ca4202d5a65dd46b300080d0b50da1b27386b0002587e816adf4001450f00426cbe18f9843a2508a2a696d8dc4028d554e0a16f00311e38c568862deaf4490520b015026084214549310f82ac3c40c08508601d763832a8c380085f0800487d0165a0430730116560d4678600aa224250246d0188450631d4db4901346d49e05207f658435d1800c65210169775aa1bde728d40678403a1e3c4784000e06c6c38020342d49d47fa742fc3580012c3f40b5004830a2b780b2d0218cac1a93f0c01544484a0c4228318ea6da0641da6b0f40dd3c10d74638062367042d94db82f064091b406d268da800632560b4cba0992e4a316e8515dc003191744988a13c019,
0x1002bb1c18ee0803ac006329080b56997520aa356a8165a0bb8210b907e620ea2ce1981c0c3aca6d6370271284d03741f2d530cb25b88d0186d9c94acc16099c0a27e158675b48451d2da83719f6d8da196000c647e816ad32eaa2946a00532ae15a0935a81c9951a342ecad6a3765a68a177000514a355c2b45eebf580af84501d16a8a2202b9db79db656065358c1480de969a285dc00146ab8568bdd7eb015f08a03a22429cb51b7a2809a60183ad5712cac002f75f05403a2215a6c9d69ad4710cac001500e887d142286cc1c99500051aae15a2fd602be1140744485391122043cde80ca6b05649426981000a2946af75f01d112b7602cb403084728039c0ca6b6e6911b78c148200146ab8568bf580af82a01d0a722043c89d140165a0d98a18292388a0cc8b8022065a923f304540c08374d60ac0800005ab4d452b85eec056aaf8452dc40b2d02ec1182107121c3b4ee80005ab4d7ba1e440889120756a4120be18b50472d1d25e2305ecc4a804028e12b9e8030275c200e06201c00aec7063b8200eb0000b482a8d5aeb6c26a03246cf8021b04b470512ac0478c4009ab300a16ce03865e4d5c5f1dc006003191fa05ab4d46a00570ad16bad95bab513f0040685a81101b03a3580012c3f40b5002d40a27719f00b4ce7713701f09667db600c6c83145827e1d6c8477b2c6d0124bd00005ab4cba9736a20942d01a0040002a05809815db680c6c867c25a9103ed41b600005a260b9aaf208c84f29cb1fa839b5b2100007c4d0e96d4031b2068016da00002d1305cc822b16a00607704039493d4680e5d20047a8b117459567002000024f29cb1fa839b59e4402264ceb690183bdb20686d014c6a0776a000016ad32ea5cd7c5ea4fcdf4210dd1f00f8182d75fab580a27e400d14f7a2f1a22d09496430c7484d12e3505587881810a10c038015d8e0d4e0ee0806b0010000a81602601a0b40942bb6d6d4031b219f,
0x10ac9e0830d1168db4060244ea0380506f6d0d913fb2c0018c94502d254b4d6a28c24720a432df2e85d96f321188125c40a90ced9c6ba394e802405023000a281692a247218ba1761269fc468e33b80100183404406c0ea7f1ac23c00051c64a2816c8459e3d4588ba2cab3990849042d943f8c4746cb1bb0266a400d6a0341ac23c5506c0d62a433b675bc00028e325140b6422d54fe7b95e964252dc5c080f2b2d31c58881a0cc8578b04f00f462b2c6d8085b2b2110c5b54e0000124ed678580a81313f88210215db680c048da1b202c4ea038050236ec099a92d41ac23cf08335be00c1a0000a38c94502d908b54492de0085a90e21b15a218b7ade1c60d00100003e0682d025042d940a044104204160d611e0002892c5140b6421765aafd1ff100204a35678216ca02c22389066b7c018341042042bb6d018091b43640589d40700a04600028e325140b4bb2d52e824958a7f0082390e21b15a218b7ade11e38d4e03459e0093f8540b03c8398000a24b14502d908eb1c5b89716de81902f536031b20686d0000dc02d2e85d8493f54ea085b289933ada45506c0d62a433b67000a28ba17656424d3a0044ea4013a1bf000144961282444aa42b8a008468ba93e0004b14c92a244ee1a90165a0dd4540660524708d8b8022065a90d02168fcc01013020dd3582b0209e01e8b018a030123686c819dc402c016e1d6a3676580031902d562a2969ad50a25d946174712085b28aa0d81ac0028a2ec5d0b51727e6e207a8b117459567350042d94548676ce031bd03205e6ddb20686d000016ab15325d9461747eae1c369346d4085b28ef0000b4bb1742d85b8b80996f40304ab640d0051b416505ab38002d50a2b80bab76030551871ca49ea34072e9002028ab800514a616a05c11c7d80a8576da0141405b5bee18ee0030281a1b400c1885e9b3b645a823d768e3394ba4ae1ab124148971a82ac3c40c09d70803818807,
0x11625c0010000120b93f9aa3525717d0ad0000b49528a5a64a64128d5a8b716c24a2e4be1813055fac0557ad74142d56b80005aa671912951aa5d7c30260a540a406e450e2cd2246116510598002558392517260a8095e06f7120596804217247c7d83f0000b54caf860a540a30754148c0329b100a1704705b2781085a8c90f88287c1561e20601f2d75acad04eb8401c0c403aec70608c0bae90020b96a34545ebf40002d514b4c94a8d5a8b717c30260abf580ab85f48c0210b51921f07c2234b80f96bad6568275c200e06201c00aec7063ac118ee68a570d5a854c00152d85c11c16c9e22f5fa00016a8a5a64a546ad45b8b617c30260abf580aaf20a9fd3a80e01408cee07c41419c62367048da13f80005aa2969ae051ab516e1745bc8806a3500eee203fba36582a433b67018d90342de6d000016a8a5a6b8146ad45b85d04c27f5220240502309202c2599f6d8e203fba36580b033b67018d913f80005aa2969ae051ab516e174130fd16f1630f0b58688b425259025a9110c5bdb61ac0a21f10512a3aa2e8588f55a80080000901408c2a05809802c0d05a04a085b287f048e8c2208210215db682c59cbf4580c56d0cb00002d514b4d7028d5a8b70ba3f412a9fd5e8920a40604eb8406201d7638302eba400ad418e3206b8ae016085b28445bc208408576da030123686c80b13a80e4fe8dcee1355f46cc440736160e01e03335a1945b88f1ac0d00480a0460002882d51448da624c1c0311b384a048da01d87f6589e086ba30018c969ad42e85dcee30b0ca2dda60335be5351b9dc29cb3c1c03c00800c1a08d04406c0e8000a38c94502d5a8a316f24c1c0311b384a048da01d87f6589e086ba35bc0014502d254b4d6a28c24720a436325be5d1a600200035c640c715a1a40481a0b42600b2d05fa0a44b8de1842e0088d06642bc0cb771603149309c0ca2dcc18781426ccfd2d40b2098ba2b317c6b53585d,
0x10402dc328451d2da81302d2cab38060956c80002882d1285d50f0216ca128123681de7789c0c666ac2c2780e698b3c432755f496c002d706800d5933666e7510f2ce00014416a8d5f0c099d0216ca1fdd1b2c642208408576da0b034368018d900002d208248ba2af2e026185b3a6160001690451abe04917455e6e1a600234e5b8b6800208419c3a754ea128338c46ce091b400005abe0ba1b8132ce810b650fee8d96321088208408576da0b034368018d900002d208a3449174370abc4c30b5da3ac7700005aa2c82afa0080d13fa5b04406c0e8140d0da01e03802a15db680c12ad90ea2ce00014416cd82585d56780405c0241101b03a050343680780e00a8576da0304ab6459e751670000a24a97c24448d3609660f5ae085b284a048da00f84f3bc4e0630af30acb1860e50f62f005009000be12224612583cba2cf6f4d889c1de09ec307287b1780280481e04000016a4448c24b19ab2042d940f84f0d81ac548676cec307287b1780280481e040ce9b1248564925352fa3102bcc2b2c00014416a8d5f0c0a6ca1e5aedd4e21032082110f08f1c6e28158101161653c37604cb781a27f4b600c3988807ab3cc2b2c00014416a8d5f0c0982e325f4010ba93e0004a89412c244ee16f1531f409c0b2d021c3b5b7b200840653580005abe181150964879102220e01b96bb7724c270c18781426cc928900329ac2e856116164131744f0c2c199c00ca2dc83038078010018344fe96c1101b03a925960000a20b546af8604c17192d459ebb4171a5000145459294fece0001aa3565717d0865ae38939ba36a22c062b681a22d1b69883aa0b5671863a44a4b206e6d80304ab641d2114329b12ac3c56f0335be099a908811c284f50920a40604eb8401c0c403aec70605d748015a8538b538a006d301a2cf03c024050236d4cb00005105aa292db5a098160d22ae0f0e2c3e096070c2d6f026234b5159a5b278bf517b89,
0x16f40c8178c545442d6ba5b00014416a8dc645d16c1f102eba400aed09e3a80ca470881fd7d00005aa2d46974130b5c0b10d152c843586c3f8c2c432750000b4821741305c03f87f746cb0000982ee43486ba3000934bbad05b8e8c0024b2ee9cd39ba300092cbaacf724e8c002492eab39c7ba3000924b9acd5b6e8c002452e6b316d3a3000914b8acb5b2e8c002452de4308632b0008a4a8874594b619580044e5450ca196560011295134668d958000e889ca7a18430cac0022529e85d0bb2b00088ca7a724e4cac0022129e9c538b2b00087ca7a1642ccac0007429a894ed9db6560011194d42a855958004425350a2146560010f94d3ac75967000802264ea9d559c0026c40012a750ea2ce001360499652cab38004001263a87536d000ff84c8b4168db4000959ae15c2bb6d000255ffac959adb4004d7126ffd34a696d8001fe8992c8591b600012aff26a2b2598db0004d412667ccfb6c000ff049a6b596dac003fb13274ce9b6b000255fd4d24d0b29b58009a424d0720e6d6001fd0932684d1b50007f2264e91d26d40004abf89a099d64b6a001340498e91d2da8003f812683506b69000fdc4c99e33cda40009599cfd924a686d20026709333a675b48007ec24c120246d0001fa09918a315b400012b334340686d00004abf548e99db4000126fd6668c4188d9c003f313242c85b67000fc84acca18630db380099424c338676ce001f90933f87f1960009b0c14c4188658001824d91a2345960009acc0cd3a49658001814d72524a596000601354c39876580017f4d330c619960005f9344941286580017d4cf1602c196000998be4c29856580017c4cd2dc91d96000994bdc680d06580017b4cb0e41c99500044889914220444878108216ca000b81762e85a8b916c2dc0580b2d0000540a314e298528a400c018d90000941242600c8194d60003806e0e85b4012f034e5b8b6800208e1d3aade0689fd2d803,
0x11d48b4078f61421b935802000de5b8347012028379e114a0100182011a0880d81d16e19422a0d03296c4a8000a25d56a28c36e8601f11d0429ed3b30763ac9c06110224444dbb7c04c29d7fb7200c4a1338450ca6c8968cb01005d748015a88797ea2f30a1a0d385730eac8370a11ec8b407887034298010006f2dc1a38090141bcf08a500800c1008d04406c0e83c070055648000a25d56a28c12a96c2400e3e47f4da9f33fc8a4cd0785680c4038015d843c670740720317eb6f3f0d688109028039cb68c16ee4984e1c53f4165178005a97a8822f85bcc09588ff8d6b71702d8602bf54c8084526dc739b5624031b79f86b4909ba0b04922b0a893235e6394c24b2285b4609284ce115bb926138194d912d196aad929f9412890ada9a49a454038011942d869aed038018a497d13c9d451808068bf5179850d069c2b9875641b8508f645a03dbf802000de5b8347012028379e114a074d71c00060813f8330e430c151b7000144baad451825545a1e4301183502142ec1d8eb27018440891110018c8a812b290abd7ba280689ed0d27601844089111068b38d11284ce114329b225a32c4dabc62401c008ca16c34d769f43fe4f4980085fa8bcc286834e15cc3ab20dc2847b22d01e21c0d0a6004001bcb7068e0240506f3c2294020030409fc1101b03a0f01c015592000289755a8a304aa8b5a66dc739b54345b46089c6ee600808372a6210002485a84a2f51045f0b79002dc5b0c057ea972e0a41699dc4520d0020030400d13fa5b04406c0e81448e0f01c015592878db8000a20b4f081959226d5e0ea3e205d748015da0283787f18a7857d25b5b4b600005105a5d0db87f6f40c8179b70000b48228c2e85d9fa9e10e6220ee38a3c20cce00036c40d13fa5b000144169742eeb61bd3625b00c8178c545442d6ba5b43cb640005105aa356d33a30a1a0d385700014416a8d12ab64398883b8e28f083338000c1a27f,
0x15b8c0558a242987e16a1722600a8fe00404406c0e8146a400c1020316e19422a0d04c0b4750000a25d5fa093068008003792e26a45281d3cc574041e101e651b70060823b05382605a3a80cac902a7e0091a056c0281a01443e314000512eafd095a0343024c7c82160ec759380c220444e52fd0408bcc286834e15cc3ab20329ac4a86e1423d93804114c0e05281d3c2000289755a84aca622452ab78fc0970725b5bb90310860c062fd6deab5ad10212058c3c22f000b515894c448b796e2f8604c05149ca018dbcfc35a484184239401ce8bcd38576c0610e50a503a5b460b7724c2708208402ab24929b712080c101284cebf4c2868032834228653643140a0000a25d5fa12b56a87cab21d000147193f4256ad57e95045080c0636f3f0d692106108e5007396d182ddc9309c3061e0928902ac0809426708abf5179850d069c2b9875641b8001755a8a3495ab156ab604aadc3948601f11d04285d83b1d64e030881122220031912b56abf4a8148450558039e32d893889955000a34702970123c40412d19621c0d002000de4048f15fa614341a93c2ae45303802ab240ca6b0dc2847b23536e2940e895000144baad42577a95a0340e40d1179850d069c2b987564c04e72263222006924e2d801d0fab5226554b51a204030c1513027a7fcfa15461c004d529969c0700320f3b4764048085b4ae44f8540329ac370a11ec8d44a8000a25d54692b5637a95a1502063c44eb8401c0c40c1561e201c00aec706d000028dbd4a40041aa010950d509f0a8008003790126a56d2033940002897551a4ad58dea568ae11a8195920541c0a610e069168ea05a09853a1e40601804895000144baa8d256ac6f52b45703fce500825aa044f8580000b15882a568404d480743ead54cb4d1969f5a22355746a5b71132aa060201ca49ea34072e9002dc8ae9e645a00146ab105477af52b4570af07fa1e31a529b70065fe29c1302d,
0x16eac8ce50d12ca29c1305d0ac904d906548054822a0d648ab07f13436e45c44171040dd85583445e614621a74d20541c18330e67c0ca47484254000512eaa60a61e3166510b6937000c155e07044c53ce52180600d410b0763ac9c06110222bb8006325f04ad58148298891141b70184410b91120aca0d1800c64b8495a98290531129712d6bb4092d42da11c308b31f800182af8530a34a69700045c4b81e60004188239434403088217222874a904541ac89891a3434b38d112627a4c0151fc35e4c8560244488247f13401e0005324b2289348a8073c65b1271f15285a86896530a3100ca4712a3c400ac550cde0133761569097680a2ae9fd6a37908278410034000144baa9876e60c158102245dcb68b31f80c09f800c64b5582af8256a614614d2d4008f2b4f3c8d294c01a10e020ada9a0000b1572b256c0a883104516aed47a933ba4993fad46a4b78018200e622013376156908000512ea4a81a0e12b014c0e00624441ca592f146008003791e6568bc0e71e863d620980725b5bb92630669157078526b5819adf1822711aa1f59e0249426708a194d89aa15c38cb51ca3f0bf4689d405a0988d2d44fe8bcc286834e15cc3ab20dc284f50920a40604284300e0057638336e6942002e12c010018204060880d81d0280f01c0155920641a0c53c2000289757e89090c03006a08583b1d64e0305a8c90018c97c150252521122b02988a11a8e12b014c0e00624441ca592f146008003791e6569208c10428510a9d61e863d62308526d15178782c6308b68390e81c40002c494a34952f8604a5f072e05fac156e3fc6028915820229a87c1f8b93b60305aa17192210a9800c64b78a812952ea658294844a7e0109020cc1e0b196d08e18438a1442a758fc0000598c96a28d5f0b798112952eb814ab055b8c0558a243949c00482e1f224c3a82743008583b1d64e0305a8c9394bf5178000598c96a2f85bcc0894a95,
0x100014495a995aa444060dd07c4a0748761720fc689651981c0c320e1b81385819d000a655e8752a024c8829109212d35b885da05d74801024031651111302981c0560ba25c6f03934e44020917110434b882c3f806434185056040b69b73c6314ca0000a24ad4cad50e84480bae9002bb4278160581249e93006c2885c0720ce1ac361fc4e85c4868c535e4c8a89d050e2c0ce8000a24ad4cbf44521c4499472220598490d2e260cf0a690d61b0fe0000a38394cab02d426049cd72200853da764300308930763a441c011103c105142ee00014495bf40e88a0f193d0d2b9c6d8660206143416a6ea0449803609a1c8d9117110064b28d1116164130a7068785b9006082314ca0000a24ad4cad50de8a4db84f5cc059800d02e20b0c19e15921ac360c3000147072b07e8256651b2588dfc248250000b3072b07fcfccb99830c89d5bc849186b10128165cc1c8088295da05d7480102443462971058204412c93c200028e0e532ac1fa06f12a534b50e12b014c0e12220e52c978a30040007995a5e8970a92621f06a8900f431ebe5301843a250849052030214218075d8e0c78add002100090fa6fa1d43108a112514b216d0f40dc199ae0c89d5bc8e0216b11131ce10860c318b4242b281da785a0058a31d52e21b4e901948e310c296a03c098538346e4018208770640bc8b8883c20002892b532b55fa994018189b087617247c7d8e82da4280029957a1d181b042a12c8c18164eece4250c615e065239651a222cb682b2badd5229c5386040e21fa0b29e0b883d2dc1dc1902f000147192995c0b55583f55f05a9901370005411022244c879120752ba574d10006f2020ca9940000b30746d5780d00400f140575b916a00c68800379082784538266ec2ad21034000144ba9712e22ac6896530a3100ca4712a9081a0203c6000289755305a8b5170000b5582af82578c94c14d2e20314626330c838a01622503a4b6b20,
0x101003c501a2000de4f09b72e21049c96b5da028abad4406444000512561d44a21f02c434548490d61b0fe0190005d04a17055c260f88191d47c54d80e09e0014c0942e280d4884901612d3581621a0b03586c3f8064629f80005d3070752a05304a2bd2e06dc060dd07c4a07487607e344b28600aa0c0c28c40326dc001740ea540a609457a5c1fa9f802c0ec369d228e7541902f0005d03aabd2e0fd44c9b7068785b9006082558b89f827289000051256a648880c5945e5018a503a7e02c82614e2e48f8fb36e24088a7803cb400b1710da748a38343c2dc8030410640bc629463aa87c00051256a643a22402eba400aed1d86ec0e0062925f4a409e01003c322756f2104f084902c874869711521ac361fc0327e000051256a643a09843e05d748015da13c55000532fccb8a1d28c754db8760327e90c0002e8a655eab112853c3a4a8968fd501b5a30a310458d12ca0015894f44d2d1fa8933f45b4741212c21280b06d3a451cea83205e000ba2bd7ba1d2543f52e0264db81628c0ec369d228e7541902f18a064880002e8a655e8942a01d4ab04801c7c8fe9ed4ce4a0ab12d1960217e9f33fc7b9592b11423d91680f10e0693c01e5d44fc2a8605680c4038015d8af0878ce136df03a8273cc11c541b7388614341a70ae1c97304f004001bcb7068e1042201621a314b882c01691c408825927845281d2220002892b532254fc13027a1a40883609a5b4f18000a24adfa2f729e1c03a1e62da11c6d81117009c310005f0c097b947388cf0010006f2dc1a38413c278ced96d0220a57699434e15c181125fa614340725ccad17604f57826c2201621a314b882c0162940e91148e204412c900014495a9912a538a31b701825c6f0392da045738006045417b94e28c1d0a61940184fc300550005414614e28cf44893203880d48b888060614fd1c548a164130a70a20781e8680324401a1e16e4018208c53285c49c912,
0x1000147074ca2eca284a86b02c3d8548490d61b0618190ce45cb88a73f6444b70000a2aba652f8488a2c980161ec1b4e91df2700bc628002e8be1221704942648b8c5094434002f82ee3d86284a21a3d85796e14e00028aae994be145ab02228750fa2a000a2cb88a70326c83d92c0ce31453971000145574ca484ac0bb1701ec3180b0770640bcf8a470005d1572425605d8b83f514e0316506206a3e878add22e2207b0015da028abad411418c5a0600aa2242516d0f40dc199ae6fe4c13c01e082b407010b02c87c889710da7485383205e314f19b70001449593d018b286e876140688741213aa17d6a1601c042c6626437474d45a0c2405b48508439c8996180022e2207b37901078407a7803c105680631680590f9112e21b4e90a70640bc629e336e0002892b04c4c0062ca1ba1d8501a2000020078644eade4209e135c0ccee0e82427542fad42c0380858cc4c86e8e9a8b418480b69611209e03e0be5a01280b21f2225c4369d214e0c8178c53c66dc00051256b507b27803c07cb89c64980ccd70d065a37c8596e3f677cdb88822e1dc629e30001449597314e3f1330d12ca5b40636f4507e83baa56e87142c82614e280d100001003c322756f27845819d2a24c8d7899048dcd69985188b28db84d06c1c83c0a11ec12d3581621a2a4fe03205e2953c01e0822449813d3e25c50f9110ce61ccf8194060002892b13078d489f101612d3581621a0b03586c3f8064628002e9838b80947e82955e0741841581c0a604a1843316d328b28f302b020074529e3388614341a70ae1c8d90410160590f90d18a5c416081104b25239b75da028abad42220002892b12a80d5e09b59211123a035da13d6a0005305c50fabc1361100b10d18a5c41600b06a0309c86204e69c2b96b0c0154181850d091c4088259287d7680a2aeb50888000a24ac3a9b70041504f9a90eea480d0873e02d00b03b0da7481902f18a7c432275,
0x14caa3cc32681fa8088b17b312888991513a089c58249132564790000a28a44a97304e1c4a79293640147f946038019079da3b20001660e3b840c6b1f53203600e0063b06840002cc1cae8139dc20223c0100019031c5708f1ac0100189427a9fc1101b03a0403306130a1a1bdb781e244400aed0240c9bc94c3262e8ea0d11663f0b500c5942e03491c2360456207b17a0956480b05e1ac162473e25c4441301c07840005155c1d11486f270e6c0e00624441ca592f730008003791e65684d267250588dab120de3d0c784b56461ccca293181496202559202d238070023285b0d35da0480002cc1c254b986f516534ee28c2220c9650a738846c089302da2540189434ec242224730a1a00c9fc43a87cea8c6000145570744525c47000427a2341101b03a0401583c0701582e8000a24b114b02518be0388950181a41491c000ab8a828a28c521e783202c204412c93e2000ba2ae2ec260b916a2e00bc0b0c63aa1ac4a86d3a4430f083205e3140005155cbdc4c888216380868005ee5dc3591117a480a29642e64496508e0084f46d0d939c210850731109303108a0c62d00b0c63aa5c4369d22187849c32e3bccbc0c86830a19c4486b0e45b43d0370661b00189400014557074452bd89804801c7c8fea234b85493111d25a32c041f33fca15301843a23e516887034ad018807002bb15e10f19cdf03a82e004001bcb7068e178f0835000144152290def457e3007b64a54629629e4440105413e6a43b8c55247480d0873e02d0040bd1406880037903e51cea800058ab84c9732185190f8008005c4633343e02d0ef800133358b98a94feb7c0213d44279cd68000a24b1d586c02c3d8630af2dc06433acc064294b887b17ab2c2ba482181b00005155d3297c06b02ca6c0700a0465c4630af2dc51c1a1e16e4b50031d52700bc628190d61ec5e8f626019c0005155d3297c2440d8058550c32e20b0059b248e204412c9,
0x13f04e4501a2000de4041e101edfc5281f0e419c0cac921637c9c01614e074409710ca0b03686c000145ff8260c22542396d116344b29945947e83bb291406880037901078407b7f0b20993c135064bec19a7f388614620a503e69d348720ce0656490b1be4e00b0a703a204b88650581b4000517fe1d03601e03e058538812e21941606d0060109ea7f03a5d49f174000145dc0336fa1a89c06211418c5a05f03a73d650891ec5b43d0370661b001b620705c43583b21a0002897710206564882048c10e9b060005bc368195922049a30533cc0c0016d0580652382c048c08e906d0005ac32a786c4b40001744505dc1c01c00c6eca497d2902793ab7901078407b7f012028119380001454501d090039ceb9c0302142181c1c25602992220e26933b330ca6c4d50a3004001bc8e0264b11861100160bd6802c08891c4b03820c15c18807002bb1c188d03a0f434156068785b92d42e4018d284005c0c84407238c9e0b88370661b00181e0f62f49813914200028aae2705ac061dd26e43876aed340604ae98020253d1f80055c1d4a84a7260718199c027a1c8440320064e13c01e0f62f4b8947000145570741420642b9060700f0cfab11426cc98000258934288982500c806076068785b90061723a0c412a04c4696a16d0220c85a87238c0cc9e27f4f05c4648f05dc51c0f00905c00028aae0e84a49c00404406c0e83d0d0064b292a04cb789e8000a24b12689825048898096246640402c404ab2405a471ac07c020034d44f41101b03a0f43403c0704182b8193f8124861e10001455724d2065cc7019024635840002000de499146328dbd142ca0c211c1881810a10c038015d8e0c4a9a50800b84b0040062509e8220360740802b30a1a01e0380ac174d38572da4e16207b17a0956480b05e1ac162473e25c4441301c07840005155c1d1149472466406c08f0000b3072ba04ea5c809320900381717c316bdd049f9,
0x103e058868b40ca0b0368321c0001ff0742a0530ba17012aacc1408301a04c3f03a0a02316faed05c7d80802b0ac174d3857006e180f07b17a0c81b0a22da0443482142e861699850d09c8508721861241790d0ca7c44a8b4450001ff0742a0530ba1700103805828803c614341a70ae61d5904b25099c4d249132805401892f61200717c316a08e59305222c47aad425c6a0d503103021421807002bb1c193b0983ac11afa35816990ac46fe07c05a471100940b10d1681941606d000ff83a1502985d0b800855e25410a174302540f01f1a27505d2714e4381179850d069c2b98756412c94267134619340fd4500003a1502985cc4aaaf5700b54ba8d578ad15b130018a31319402c4cc0c286834e15c508000e8540a609555e0b54b9485fabfca70e03886143419434e15c000742a05304a94e5ee2840285c0e665c8c004006e19790100561b04e0e72f0a581407833450c2b05d0647e532a8f39486000074c64be1812b851ac055e2b460abf55b2ff45253c4a8050643006d258360000272d95bc49c360260f6394f88bc0141fc75aed0d8208000982e85c15d094110881c3ad414a351a800801e2780e8060c82054880901408cf884b4d60640b10d0ca0b0368001305d0b8094514208b7a75000a29c38810386eca497d290000ef28a8be0740bae95d64ac0e8990483f49a01902c4343282c0daaf01307b1ca7c4198001305d0b82ba1280243607f1dc0004c1742e002416833038018919f546c954a409e4eade4040e56fe003072ba55ea5c1602600eba11a25322c4e8c52324a43c9bd80a2ae92878aef69000800379100360c88085aeb5072b7f226554000982e98395d2af566adc04a9851a074038015d02f11a25322c3f49a13a3148c9290f2004000400d83222641201948e02cc18df16810c959235da3b00e0063ea8d92a94813c9d5bc8083c2394128266fe07c0b0a71025c43282c0da4e00e8000a20c82305f,
0x128e730418644eade562098072d68028be4c28f8a22662da22c2c8d13a80b58500d0261f81d0501187d9c30940640003a1755bc899812f8c1c0b114ad412a53d6994601a04d8502d1d41f81d0501187d8151fc70c080190002eab796a093280034098bb5882a0e110800a16c7f97e566700151fc2d001001b86128aa40bae90020b4752bc5da0740309e01003c322756f20240506f0d2044ca0720ce36c3316d056041c28ac048a596106e4d6065238140640004c0742a0530baade604be14602c452b54700a84a05e0b11281d21980802142eb4d392281c00000480a0de650e20720ce065238142800004c0742a0530baade44cc097c28c05a4f410a17018c1d8e8b51e0324fb02a2704f5c30200648a0000980e8540a61755bc899812f85180b56a14004285d69a721421c8618193f88a0000980e8540a62265f08a1f91381c00000480a0de284268360e430c0c9fc0544e0000980e8540a61755bcc097c28c05ab511493d142380000090141bc3d0372da22c2c8d13a80647502d6140340987e074140461f670c250190001301d0a814c2eab79812f85180b56a2295a64e0c3b71702a70262b23dcaf4d09d94dca90540660204e00285b6203895983609a380d3b090001112380801e2780e8060c82045e828026b7c5380370c0780484f0640850ba185a6614342721421c8618193f88750fa280002603a1502985c49c8980b40694e04c19e3082b1f626c0c99895f000c088363251853d1482d0deb4c26a035a84e19895f3ec040158560ba4d8190006058c9462f84520b56984d4061c49801a0b42601c96d538131ad2180001d181106518be0a782d0dc380068831c43fcbf14d5660c81b0a22da044348000e8a2827204754bdca7a2955c2f55e1731802382e0050507304180d0261f81d0501187d81b0a20200ac2b05d34e15cb68110d21913ab795880850ba185a6614342721421c86198306602d2388804a8a1c301e,
0x15605240200370c0c86d0d90018c89412276c2780409e6920001602a70d17957948038524be948000778ee45f3226284689605c0101101b0780009612a75aa2ddb98b1e200576800516a354bdea3142780e80601003c0480a04619040883620a787100090b20c1628a312064340c402842cbd00099ab4d6a9753105e41fa0a000a657c02d2a0c143a981042604808005148a10f22044d29cbe16d056408852af000ae958af86061d11397b090038be18b2f66240c34110a10c18800bd40214ba8e52436cb78081ca5bd1db7f001838fd1fe3f8abe43dea916ae8161712e20780400f00183a4182690f7aa45c8e2460b095807002ba0202a12746294f843256709768e200120e43c8b91d7a90096a6f6349870013840080037919031dc30320127d07100d47620d501ff2d45fc72000c6448e41c8791723af502c0525c57100d038018a497d2902793a802000de4640c71765bd1daa070c0c804800c6448cfe1fe90f22e475ea0580a55796a47494d1a11601aa857404000e0049d18a2d4070faa364aa28c790021b010c958265da0740309e670000401916f2024002043f47f0ff4879177a81602955eae8b7a384a48c806a9f000810fd1fc3fd21c149dd714a38b50955920649c96a0005403a14c3705d8494d62e82a40b29b0ca2a41606d0006e0bb4d62e8264b52c90322900aa7820c001146321253596f95704285d0c2714e4858002280e853ca882142e86169a72328711142ee000c097c2280e85317b9381428609c2ee0e430c151f670c0c8700192802d1170005f18c9142d40e8530baade27a0850ba18018c1d8e8b51e0325142ee0018c9140742984a4700d1116164b687a06e75016b0a01a04c3f03a0a0230fb02a1861c85094701202837b861280c80c9401c04f4000980e8540a61755bc899812f85188a4a30644eade4348a25882601c96d6b41341b0721860a8a30002eab79133025f1838162295a81d04a94f,
0x11942d869ac404ab2405a47000b544ae0e5165cc160752a2b48030e0012775461b300a0c8af29d1aa5390d0a735e2c8788016f6de0010001ac23d76b79000b570728b490ae816027298891695ea3b86c80283240a5c83c88d000b542728b5a4a30949af12ab281f85f34a29c000985aa5d1ff229516c15ee87f0febe8538001305d14582d35cbe9909830920004c3fec1ca2cb9ab07e62501781448e124a409401e2040e8060120281186515430c0c8670e4044b682b30a2a400176130b56548742a0f39451ad104050620aa3f806434000130b55454cd152185990af0cc614340a901c15c0a24703219c390110005d84c2d59521d0a83cebd40b4378941eab50d10004f8608a80104502c4a21af018b285c02923846c8683f12800114b05130b55eebcf34a05d748011f8bb40900c34a0013e1822a00405c2285940fc8e11b0008a5828985aaf75e7a8b1286897d0b12882500022960a2616abdd20ca2ca79a51e8aecdf18c0a4008000f35708cd8904000e004650b61a63855baed1d8644031482f0588940e9010e04078a80cc50ccc98733e1913ab790bc1a4088720ce5b4159851880652381435a041b32714e48590b9af21a0fcd700045253d828985aa0b04a2df006e184a03234a0011494f2ec2616a82c0e8a28d79ca056614341c301691cf882f17a2cc2fad40d21913a80801e280d10006f243432a1f6e40181a05e0ec0400022929ec144c2d5058f70d716d056040c28c45ea0b47501948e05000229130b55ee06e2985d45eb5a4301985407730a3100c8a50bc2f40b0a70ca0b03680029e5d84c4a90581d0a828b2e86b4348df30607c05a470be255648a700053c160742a0a2cba17312a2f41781448e124328aa1860643387217a0a00989429003c4081d00c1780022929e5d96a82c0e8ea84c28a34a7549090d000c14bb9a403291c0a0b445c0016a8925bc5d4beb8603c0c8d21c306a00307172952929e8a02,
0x114c3687a18f22c8087ea6830c1c0db25d3d20143c82258821840a9103e02d2384b564064cf9871264798f8280fa0c9652ee000b54a88985145cd5d1271640152e9e90f20880200370c5a4140323641f46682734e15cbb0460e430c4a1661ee13858249132564791b60e0619340fd404458010001d6358478ec36eb100f82559202d238b235c0585390d0ca0b036aca5dc0016a951250260ba28b3660340992439ac59040056ac2fc1e3112d00c8002d5c644a15d2df5a48016b2da2466c8d9840002bb4d92cd5880948b8713465d8230721862516480901691d65066020bb8bb9850d00016a951130a2c1617312b7a8dbaa719a09cd3a6904a2200b10d0ca0b03694107c4a074804006e198f91e12661ccf9690501f4190f709c2c0ce819594bb8002d52a24a04c1742e0250590573e22f57f13323205d748015da29c56b5301a04c3f03a0a02303e9a704e3345f896314014190b240a5c8dbaca5dc00145ad52985456906e1317a9469170ee7ecb711718a0587b0a40ca0b0368002e0be1262441321fc0ca470287f01507f000b54a61515a57a946a8b250260dbaa719a09cd3a6904a2200b0a721a1941606d2820f8940e900800dc307d63e4784998733e5a4590321ee1385819d0326ed652ee000a2d6a94c2a2b4af528d250260ba07f00a4256f07903601001b860fac7d098b20644784998756412cc78f4004001bc9b75ea1fc689d417464ca60175d2005768532b0384d92b00d068d6200904ab2405a475ae0585390d0ca0b0368cd04e69c2baca5dc00145ad5298545695ea51a4a04c17412a6ec029095bc1e411004006e183e9691ee1385824913256578aa76ba0c86682734e15ca083e25099c4d15a1e6b29770005aa5449417312a09d7010336e5a47b84e1609244c9591e4008002d11006409193257801001b860fa6bd8f91e12661d5904b25e6f8c605254e2c8190cd04e69c2b94107c4a13389a20e8cd89007,
0x12dc660bbaca5dc0016a9512e8250530e12b014c0e00624441ca592f146008003791e65684d2672500f8a0abe3626a8992c410c2054881f096ac8c389323cbe049052030214218075d8e0c4695461c004c580370c4c42002e12c73492025592334139a70aeb29770050503545700b01a04c3f0320741404607d104315238005aa544b98950feb303f81618c7547b0a40ca0b0368005f09304c8481a20fc5e866020660bb871346b297716503291c0a048000b54a8928130208668a61ca058868651040b03682734e264d9aca5dc0016a951250260ba048090038f91fd3da99c9403e282a9cf99fe3dcac8c389323c84c1407d0643c9652ee5680c4038015d813d5e04448e2c84dac9000b54a8928514b7c4a97114c01001b8604406c3c8050640a03e8a6000b54a892812a5c4018db2443c94bb46030724b604801c9b4aa1e24d80285e000514a586e8b23d2974db07030c9a0dc9c822a01001b862d20a03e8321ee1385824937071c8a2ca5dc0016a951250254b88032441346d8a616429812ac91ca334139a71326cd652ee000b54a89281305d0b98821547f00c882000260ba28a128395848820aeb50000982e8a2a6b899030cfc9d3434fa01d7616f02eba40080a046b511eb1340e3dc270b0492264ac8f262e820db07030c9a07ea0222c03409ae15c05a0df01c00c4888389a4ce52c9784b56461c4991e426b1005a470323a49403e282a9d652ee1461680d00200035c640c72487340282817e0f1c307d06407c00151130a28b9aba246b7c59132568275c200e06201d7638329c034099004228400bae9002028118024f23c8ac899492020589a21747506883f5ea1c4d19096a4b5072ac300086c5700b48e064ce8b009c3dcb4aca5dc4c4028280f206c0f804006e183e8321640016a9512502614517357448853123568275c200e06201d7638329c03409a6f5a48480bae900202811ad43202006b00200087057131,
0x142a3f43e84830a065238141480f4530bd3ee0016a97509a80e474a81e8008002fa3ca72d1d1e44028e0298d42566801097b1ee3c8158bb6fee0841b100263d12b9e815809159ad3202288b681119a5451425e2303f89a10813c3000aa6934e4e03906700a0a02d9c0006e18190e00400a8fe0002a05d43a2f81268a0a60fd0040017d0540b01300d05a5880030728b574099580f72d45980048391d21e45a011e8cf8010540b0a700001a0b413081171704404a68e42fe53cbe2573d002811a5e2302ed880e20008110f2d75b68811448309b23891ca894ea28792e7170000a814e298f3c669a5166344b28110e419c0ca470282901e96d056040c28a60900016a9754522f401000440234400d8324491608531a82b86a8346e40180482e47cd6c8d2d43161e45f8051046214a1d501a04c3f03a0a02300200370cc7cf79642d27b0cf2a70500801917d4587480c868188050002d52eb334532d42e48148d109000b497012909a2096237f0120b8348e61302a02123000800dc331f3de590b49ec33ca9c140200648b0e90db3305b81e8976c64a48317d51c3404897a2162900ca470fe0503e8005aa5d43a8482e02e48900c1ba1201f1281d224cc399f07e344b283030a3106607030c8386e04e160674001507ea1d44987f43c528c68ec6dc0181a0f90041504f808140688003790ec6a42103501e1788e8000eaf51ec3dc7a253c240d107e2f4330100e268cb281948e0507904807a5b8cc177594bb8002d52a21f40e00619cdf0de95b544820db07030c9a0dc9c822a6f0c723940e3dc270b04926e0e391400e004592b45d8af00400f10e068921cd12c26d648cd04e69c2b8a3004001bcb7068e0244308114e2b4af17608c1c97302e15c4c4028280f2234220161ec660bbaca5dc1943f82c0da0340987e0640e82808c0fa20862a4714c0016a9512e83c88b8713461980802e35e0a03e8e52ec118390670322082403d,
0x10265a01900200035c640c70f64b0020bd26a6fc800220361e43e8ae1aa0016a92a25812c382b005e0bc868c50ca1100017451a5c9573f4118c9ce218534e15c7690e2ba40c821c302054c4216d09a0d82883d0d01f4390c33061680f9f06183d00c8a418a1dc002d5c64b48382b05bce494b9730fc0340987e064230006323f87f90112917a1fc05a9103e1248584b4d6080fe16d09a0d8288911e81f439067000b57192d20e024c520a77100588690b0ca0b0368002e8fccb90201161642892a1a2594b687f0fa02c0b10d0ca0b0368480403d05f98b0f2290538ae1aa20d8829e0fc0c89a9cc2664640bae9002bb4172df38016c002d52544b025ad314c428420380c62d0b683b02c1946f90b0581b4001742e0b79578701320801b87a0d60e00b0651be42c240f40400b0368005ab8c969970562abd7007114802d2381902c4343282c0da000ba1705622484c04830a3100581621a42cfe0650581b4158100a24a8b28f40fa0016ae322e0ac5700711260800bae90024649982d1d4701768121fa1f42418517ab7c01b860b60a8fe01948e0505203d14c01419028040478002d52ea3d0cb3103843d0e02a922c5b4790720ce0b4752bc2e0344b28175d2005768121fa1f42418517a45c14003026e181003220c0a8fe01948e0505203d14c0016a97509a47871310566b7c1900009c4b10212a5a6809451171c4bb4092bc62004ccb1c0006e181003212c1d01c9a74d2054e68f40547f00017512653438a8c09a8096f9165bebb4092bc006e181003232cc418e23d0e80e4d3a6902a420151fc0005d44994d0e2a3026a0291e3d0d3a6902a4202e9272483d0158213b68510aa282da3c8390671a25947e87d30a065238141480f4530bd0900016a97509a80c830175d20047e0b35da04814811000bdd8294d0de3c8020220364c4570f20262b0120fe268a947b8bb6fe59c4199638000c9b03267a080151fc204084eda14,
0x108001001b8605cc7d09828064610e88f94be06d5b0bc0141d40607d0c4228090600aa2247b1452c8210850631684353c3621e8b40002d52ef7ad5886f03cdf43108a0c62d0868891ec5b44319662004cb31673800b8200410060389607b1cc3343e85e0241ac0b04f0123d03281f0581b4002d5c1e06c278166c41940f82c0da0240f0002e98cc072c62a4d558a9aa16e0e0901d202ca6c070f40ca0bc54aed2aa44c038013c043d719660040006b8c818e1ec9614e01a04cb400417a6fc800ae10c2986a8220361e43f02c0da0f0028320504d4002d50984a89604013a9f15420b2a00401c2280764747cac828a5903b0a40d40303e8dd418480e908d2c01ac74121198990dd1d31b8d7d1599e02c318ea8190d01f8fe0201e81942002c0da0016ae325a41c5588865f42053a8860000b5570a443c528c68ec6dc0181a0020a827c040a0344001bc9a932a00158e0e568ae15e02c13ab502f8b9000f39ee14d11a17c0e9480181a80015079c518a414a0547781638655e2300802b30a9e07a03d000b57190719981f80802b30a310288910ce0652380b05e3d03e8005ab8c9690715625cc2010c1de37c858002e6264178df2183bc8581948e02c178a426a2983f0005aa4a89604b0e00f09387504e0303888417e0f00208d04406c3c95d64e710c286834e15c7698221c5415304448e120178102da1341b0511221f4390c30403d00c8a426a298200005aa4a89604b0e05c83f00c1f2508e89846b0a8d2fa7c304540080621148a03e9245820bc5e93537e4006a9ea1241480c08508601d763831e22340080a04662c4b00404406c3c83c17e210850631680e0a29640c01544484a18a5b41d81618c7547a0650581b4002d52544b0258702e4264201492c29cc4484a02ca6c728650581b4b69565a8bb41a36e48e2307a07e14c2fc1e01a6f65215e8920a40602009d7080381895522601c009e021e598a73383220197180d,
0x1378638da04e160924dc1c722801c592b4136b25760175d200427a1f01003c4381a0ea09c51802000de5b83470361081a830018710d38990e2a982224721c540769822da1f80f1850e430c100e50201440703d152754630a702c1043282c0da3d03e8005aa5c8141393aa3182302914e044001502e2be17bca90de0781a8281123d80f16d078101c30320061ad3c3621e8b40d2079076434002d52ee104410370f4414ce00009abd914b042521c41e03710c1e83596d03c1041d90d4f0d887a2d0000b54bbab10504687e00c0c41802a90920a66c1107d0502247b08a0c62d0869a44f03d16804070c0c801b620f20016a97729c1bc0f1cf06e5785696d2c01a85201e078101c30320069e07a2d03482f42803a6c41e43583b21a0016a97756253c2099b20a9851f16d1d01d80004d4521d18220329eaf41e07510e068010540b027c041951406880037911418c5a16d0f40dd029725a8dc8030340bc1e42038606400d3c3621e8b403583b21a0016a97756253c162bc03c3381e0355541d5b70060681040d8760441f4140891ec228318b43365b4ce1052120782038606400d3c3621e8b40d203b21a0016a9772501e40221c43635c5695e06e73c350a40d60080001b100360c90750a63501a8220fa0a0448f611418c5a19b2da6708290903c101c30320069e1b10f45a06901d90d000b54bb92805a104010005062006c1920a63501a3725a810403000c1d7a958abb578a5c1e008140689bc98d294db8032ff32a6281e00000183af52b1576af14ba8b0820097d0801b0648298d400041958abb5160b41e18a052234890fa6fa5e400150bd4f45edbdc29c0880607d0c4228318b406a088448f602447c7d99b2da6708290903c0b82038606400d3c3621e8b40d203b21a0016a977bd60a00200370c0c8ba93e2e8003191287700781b8860f41acb681e0764353c3621e8b40002d52ef7ad5882242203409aa32ccc698c359,
0x1418480e908d2c03a0909d50c0155af16d2c22401c0ab0201281d82805e065238670e40f0003f503c0780f8280d6001faaf7078754630160ca0b03681948e7f0100ab020001fa9762e40a0fb01406c13409a890ac3084c35a064164fd2183287109c1705780a03b8d12ca1fd7e98518869d3482511029c0bae9002bb47619100c52007a756f26b8249fc032394178ab02091c003f55ef838b981e328bf4080a808e7103a0392da078002f7562c157c2bb0e8c0804a9852e0a0fb01406c134190135520382b0c21303357e810022164459381e40017bb055f0aec3a302012a614b86f03ce180a0320004ac09813028001028030060500012d0361f007000c660505f01000013c071a50a20f4598d12ca044390672da1f8070f40801fc3e81948e0f017828000b540814c02eba400aed02464c5d1d41a23c87b825016444d70c50360a0148110c21980805107a614b687e01c1004aac90c61ec3901e0fa0503c8005aafd01e02935a1044a0c503602c140c312ab243183c0201440703d0801f40a079000b55fa4ca03c078c28100a20f43e96d0fc0380a0400f61c97304f000b55fa1710f229c728c514a0500d8005aafd04a06314a3d00d8a71523100c86805e0a0002d599a100059c326e3343ea8e1cc91c0c8670e41ec17828000b565487507817c200460c60c0c286814a3d00d8770501e41e0005aa1d57b87b0903d03f87d0160bc140005aa1d4b82b10f215c528f40361dc141a73880303e8350c0154002d55ee5c1e8af8298ac0318e12b014c0e00624441ca592f146008003791e65684d2672500f87c1aa264b1012ac9148a440d84b56461c499421241480c08508601d7638322405d74801014b50118fa04e0303e9c433069c4c83501691c7282f1e80a030055000b543aaf77a2a28200350160a08907d08891c729c434e2647a03030a2a4ea8c614e0016a8755ee5c41e01c00c339be1bd2b67ac381864d06e4e4115,
0x101c4c0d388c6cc8510a9d63b636c9f8de12e3e84088306e16d6f81b0260d85134201e0000a37200c1100f2fc1d02e4b68110520e0b3b0943e080c2868136b247282814e058178650780b0368002e81d0a6a030662388894c02eba400993174750688f258807c0581e148170080053987000d8135660381903604276ca784d0705b41d98534ebb40902906e20c6f8680ae39092025592064fe0330508510a9d60005d03a14d4065cc1e2bc0e80e4308470005357c3020121c41da78028244100365660396f85f03604c190a22da0441c0002e81d0a6c82999358ff3ce06e11c3093b098c84c19850d05b408829128b240ca6b096a442482803e02c0f0380001d0a69737e60cc680380013281025938235c0285c0e60100d8135e40503609c182a580734525099c4d12e3506a99902f15e028118330ac3083a0213b6911219636608bcd385730eac825a9135816812a1512a2a9141815fa614340d13a82e8588f55a82519084930607c0581e5920801b8c303219c39028064040002f6070af0b9a9501c2ec3a82734e15d7680a0de0f0c48cf0762b4348bd0a00e8fb01405430c0aac906404c210cd5fa614340190ce1c81401051c398200005ec5d41b80501ccf41b87a0b6b7c2f9602da0e01e9850d0344ea02d6142f42803a3ec0500aac90640400d81305430c0c8670501c8002f62ea1d02002134c9e85e85007438183b1d16a3c064859116051142fd0200fc598005f05d56f1295c0c143783d0b222c1c0e007633d031701a275016b0a17a1401d1850d005d748015da0b89e05b00a0382e08e3ec050150c3020055648190ce1c8140320260017b17551a0f01a83019abf4c286803219c39028020398002f65605303a83b27a6143401406e0a86187a2da0400aac903219c39028000bd8ba94c0dc1d01c10d050000bb82f18a078000990502741aa7c55082d1599e556b1cdd1d34504747cac828a5903b0a40d4031650dd,
0x119031c09800c1c411010fe246070068037400200789f0a88480a0040360793c8c8026008003790bc1080e0000eaa295894f12ab79010fe3ba7f8fe02201a00dcf0200d41181c07504e69c2b85300806c360454ce4a01f11d3528ddaa0ac4922c0271b46967900404201e27c2c01600a0c8070c013c0500f0c702617800075514ac4a78955bc808ff1fc20207118a510b0c340e0063b0684010006f23580060e5620b1572bb1fc770101bd2b67ac381864d03f8cb9180380197100d006c512cb1957e0142e0732d0050de18e36813858249158d5c0800403604c0f06c08a99c9403e23a4b465a9601c1b9591871263e51683202c0200788703428c210000eb8395894f5762556f2021fe07c5e850074050002022520780e00619cdf0de95b3d61c0c32681fc65d7b1c822a6f0c71b409c2c1248ac4acbcce391400e2c95a1735d805d7480101408d6a01601003c4381a146008003796e0d1cb388e00806c098da1b2a5439a0619e0400283201c4205d8420001d5452b129eaec4aade40602c4186a08c0e159adf06445c0701b00604c488204f0051bb9850d0394142714e485c0581006e0940017402c6988b80e03600cfb0910409e0ab89024a44838b7d0c4050b28d107e0897e81001408c181850d0394139a706e2641402506404c0017429c02c062fd020710d385706a02c2f8460701802a83030a1a05281f02c0bc3282c0da29c0f0370005d14582503e058178650581b4128a7066000ba07406e4e57e9850d03941401006e0940480a046000ba0745140cd7e9850d00404aac914a0781b8002e81d30717004adec6930e1e2444010006f23584794c02eba400aed3262e8ea2c401204812ac9032058178650581b4240a72ca344791ae0500a4088382da0f0198002e81d0a6837076614341a70ae294048a703cbb4090370005d0a6a020e20f13c0141220801b11701c06c018131440a41c0002e8535010715140dc02832,
0x141c370270b033a0789991902eba400aed05c0cc1002d1d405800075126020041c003604d7a83f1a25942f83305a3a80b3270441181c00b1b81385819d1981c0c320e03207c140000ea4a01002f0bc0d5be80b0be0cc110460700c0c28680001d49409503e498da1eb01e001bc87504e69d3481528092c8a24d22a01c008ca16c34c7195f0200142daed2cc034018830d43fcbf14d5660381902a3f8059b70060681082f07607e344b280c5dc02c2f83308c0e06607030c8386e04e160674000757548a10f093010338e100d0065fd0900403604c163791c80146020401003cff9f40660802106a08c0e00f8bb0ea09cd385752a0384f01404a0c80aac902c0003a92829f8395889505ee7c068034220c9080140040013c813001838821fe40412c7f1dd24a0b00e37908407c3a82734e15c0aac902c33d030050640382e0730200003a94fc1cac44a92304a3006c82c0d81153392807c014072840625084905203021421807002bb1c18fa04e69c2b8f83540281196b5147d80a0155920c80982f1200409287127e0c0c28680325946883f11a0a01282208c0e0058160001d54503334c0500f00044a8a0a814d2520bca10920a4a100283201c1703980403604c18807002bb1c18231f06a80915467604145016000a28a6a8d450014931245a44a0160190d06157e8103f80a8bb016050001e71510440642b9a704e1887492807c374140000ea51c059860e0330060dc6fc8380c86830a0c1be80b0440a00028a2981d4a814604a064341850600d488034084dc96a0060bc0a0000755145415814f0160d02137d6e40180480a0464416a0190ae094058280001d54514c2a05195882230c1c06600c150371bf20e0321a0c28300500003a94c2a051958bd00160881006a08c0e07217f52a0384f01e038de40f80b0ea09cd38190500c8abaea0aa180080142200d0213725a80182f37d0001d54514c2a051958cd67a209401000,
0x10500004900704caf1768200c2198810f705204403b7f012048a784d070084ed81e428854eb1850d05b40c01f0160004a80c5120b4ea0d11e47d80a31b24e030109db03c8510a9d60200556481606404d768120520441c16d03007c0580012aaec03a0619e3dc3220014807004afa034168938c20e8af0d385704276c0f21442a7580285c0e60100d8135120b4ea0d11e41b022a67250588dab1252c038372b230e6651498c0a401c008ca16c34d7680a0de0a4088380165b40c01f02ab240b0320200004a82d5180800d05a24e1754e0000c211c26102056231771c41bc25c1c80f00c0244094f1440a576812076614341a70ae0e0109db03e0790a2153ac02c000950e20608491a5a87d80a30a02ab240b1170060400283201c16d6f81b0260d8510295da0481d9850d069c2b80b0705b40c01f0002551481e05aa24fb01406c134080155920c809aed0240a4089d41a23c81c00b02c0004aa290de0614482d3a8344e50b1010000fb01406c1341c16d0760c809aed0240a4350a428e0556481643069c2b9850d0178a881003e02c0009529e0300f30a3ec0d82696d338414169d41a2080a20b1010000a3a1834e15c2f0a15fa0e09e9850d00500f81002ab240b0320260004a94c016b517d0f53440008302d7280212c9c11ae0142e07300806c09af20d82707397825c6a0d500b52c038041432b86ac4905203021421807002bb1c19460503ac770231eedfc521ac0040002a0580982a02381a0b42601c96d16651d0c1a70ae1789e81403e0317e9850d05e48f8fb02ab240b0320200004a94c60af70100452a4b193392802c0004aa290e2bf0059873341e15906e02c0004aa290e2f616e0082e6c3dbc809084344ea02d512bb4172ea020c9c2a86042ea54070bb0ea09cd38576fa02c2f8330441181c03030a1a00f03202ab240c808050058100000ea07c0283201cd718f07607e344b280c04402c2f84607033038186,
0x1006001da0004fc0500680903c044010000160300c010000a34031c10000200048900a8f0010080012340092e002024002b5000e040280000c048002b900432c090007180056a81400e0240f01600403c0729c014004000fe0241500080020603c2c0010004040704c000024003880025200280101c0480002c01233c03808000ac40001d0000240045f01c57c08003001214038640020480002700c018038003be0000000700041c0500f00e0001580500a0c80700a00013001883006020002ae024388048030008040894d006000fd80d2ce0200060f00e16c0381e00012c052b301c01c1901e0012080191701c06c0181303c02400202010b7c0481b026001d5807102024003870020100d8131c0b957201432801c1c1513b6084009032088a1770560380200f815000a2c04aed0142f0068261301a4049441663354801c1843c80c8004f846c8e1802021345c0110705b42e80703ec980028b96602058808000af48302d0120141900e0b8238080bf12c7000d8130343dc4c37f0120285e06919aa40610f20320441c16d0ba01c0fabc03800145cb3012a58068cd432860790190220e0b685d24e0880381f000a2d138010040006b08f6f6de03a03900ede45237f29864d232661f805d748015da048b68f20700640f8f73ae03410056038abc0028b44eae81100403604c702e55c8050ca0075dc0e0a881f02a00113a282980800283201c1704701017e258e001b0260695e07407201cb68f20700640faed0240700028b450ac4a680d01a00c678e32be0400285b1fe5f8a6ab301c0c80f000562a35d501a34e0800030300e9a40381a00135c1035701c02c0803200048c0a815038058003fe0343440d0006080643701902c0016e01808a0600b0005b00305600c02c0016b00b05402c0b0005a4078a001602001c002de038594038009b006935807000ff00ca0d00e001fc01804801c003f60187f0038007e402c0c80c,
0x40201b0260080000302a000001b00020009380044a00000125006cc404007012018018002520092d00501800c003b0002b0000818]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_125817__k9.Helpers

theorem PEqualNP.Outside.V_meta_125817__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415930955369395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415930955369395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125817__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_125817__k9.Helpers.lower_0⟩
