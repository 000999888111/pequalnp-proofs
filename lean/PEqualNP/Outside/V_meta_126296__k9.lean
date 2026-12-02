import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126296__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (18374948167465623569 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (4037066885 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (49283 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (129 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [12, 13]⟩], 14⟩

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
0x10027d768000b8dd4b8009f27b001d9000000909f2167ac080088f018880025818c00f5bfd102549e370001d452bfa799e277bf4003d2fc88400bec0000000be80000000be4000000067d9e5de76be2f700000bd99d9d674bd6f4000003190f5daf3bc80000000168c554a2087ef1000002306d9cc743110e3cdd89c97587a1d9c400bc27087000bbc009bc009b80000000436ee002ed0000075e1b001d6868004b52c866ec9b66c5d10c546189ac005cd5030cc22b800baeeaba40085ee8000009a80000000b9e6900000b9ae50000085ae4000009a2e300000b8ae1b80002100022c1642c216717299edfb78000010a11a660640066c000000000000002152b6650ec009900000000000000014f0b66316400988001280000000000db1466118800668000026085000002dd055091261320c00420820f800002dc031070754e1b0002043d4ac002b0005340fb6c1200050756dab64002019913c452287f530f212000002d8368c184ad7661d4000000021174e1074ad665ed583c00001964a8c02ad294a1955c4000010697cf1745d052dcf65000839052a83a18527739260a400b507310c393c06b1a8583bc0011c000c8604102c1c903364008340017c578320b97800001cd52a0a2a49d00000000000025d494005c000001cc491933b99272c0000209971497299164000820bf360ed48c4e3b1c996d6f4087e2f8eb48800271c826cbd1789a4854851c004814651400b4e0763cea63800b4800636d147c00001c75ba06512d0b3c0071a5a50e59b39421c5c52a18c9618b29c9435c0095ce95056d50256b36cc954000025494c00b2c007100094a0535800b29c3812c95b13f24c002f08962ac89465093e4e22027080a61f41c020100981105c020107c,
0x1d18000000000345d1343d09010000040000000002e05400341000006d53b3440000000d033f00183aad1b00000002aa00000394b74e80000000aa400001647bd820000000181000002d89234000000000e000000673fd1a000008f000000a4000000005c0d41a000003f91933d800d04d0011800000338a358f3e6d0006cc00002a8391eea9ea6000870033d198913f73c6cb3b1e400001173f1ed8edb1a941ece9b00dc31459af25dec06c006b842130cd7aca208e3a000b57a9e97a04105162a90534557f100cc1bca1ce57ea8f384e4785840000337cdb35003344533300332000fb5f5e75f0b479aa2a8731582396b40057e386b3306ac6e7955e32c656a9e44e2370fcfa44c644dda94d8f92cce3a8044388ca8d9e3038130015d00235088e14d4008d1e25729fcbd5b8cc00a7b2ecb72c0032b569e100000a75597829c56232a6c0077dde0029a8c72a55d56000008c077555344ce990022f5eddd324f84c9a869e98a5da6a5833448905e800001540bc28a5486000008ba94000000032969400a4f28a4800c9e910022d00326a432500000a3d31a3a8dc900000000a328bc8f22000008b321c8000690b24468ac7e890031e8ae2a23c8ea2000a1c00a1a85001a35e629000000031da1000a0c63000b10000000000c731bc68003df194c000c6000000000000000000323178a000000000000000000000002c3165e0000000000000c5400000003831489c0000000000000000000000237133d80000000c480000311000001d9a22bc00c400000000c3f0ea0800c345b000a00000000000c330bc280031c2bc25dcc21dba0707c180037e804bc000000089a25000006867fc140000000000000000012e7e54c00c1000c0c0000000379a08900000000,
0x19300000000000000000000000e1b850000000000000000000000000000000000000000e116b00000000000000000000000000000000000000000000000000000000000000000001c20000000000000000000092c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002007fe4a000000000000000000000000000000000000000000000000005a9fe00000000000000000383b0b82e04000000000000000000000070400000000000000380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037f00000000000000000000df800000000000070000000000000000000df77c00000dec000024929648de8d51a468174bb3500000169de400b05fd7f00091d682e8e861d8600000de2466fe4500000ddec0afc000000000376479676f80000000000000000000185afb75dd373dcb71001fbdc000dbf6e0036d0036cdac000036ada400af7680036700000000000000000000af1bd7eabbaeab94f5f97e1bc7deb8adeb6ad400d9ab400365d90000000000000002b3599654f1bb7da447d6437d1f3909ba7cb630000000000000d3acab1ac11d39cb990640abc000000000362d87606e5847c75f8ff5e0ab5d0975c3487b7c1b82663e0d9b72611c02c7015b5bab81f0175ad675800000d5f56d575400000d4c3001c0900000398060040aab63d1547a03403001b60f352003510000000000d40000000000000002ac000000034f00000d38000034d00000d3000d2c00000000034ad24000000000348000000000000347,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000389002c7b1ac5000000000000000000000000000000000000018980f88e1c0000000000000000080a4d622c4002c3000000000000000000000000000000000004fa01]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x1598b2d2a0001c0dc1750252d62c5020d52600007028e524025748890ac2800daad0fe52c78847000539ee129096b85740a55d4ba57400037112188140064cd8000032228b90c01f00ad31882f1000acf071dc55c0a1a68a72f400c8880f480cd8003101cc00159e0e208ab8141d96985b01900f57c0008310455c7588102d66c01d039aa2485bd9b000258b556badd250acc9205169607c02ab1560abc0060e3b8415788eb2babc40080800e018b21f30018c8942d73fe128920505ec004df1121d44d40004e5aa7f2421255e03884c9b900e0189d9f2684a7d9caf626abc000632250b556dad23fad2800a443cc7280004e5b67ea4504a246d08711206c401c031ba4827c400632250b48fdb3904c30c868f200081100202906c501913f01e0005c23f0064451726c001838822b3050ab8ebb1003e8750e270000778ee46c57621d84abb378c28000744408890f2242a2c195db0a10ec24dba3d036ab44c0350080003a1482948811114643d83d2681b55a7bc4c035008078a51b01b4aa1a31942e06c4a72a968e0592423e23093441900692611c4b0b0005df19b0510ec243d1b747a0100f28060cc140063396893526b4257add1b9b726e2dc1c4b756140012730b6aac280022b612d51850002a6ab5a9b0a0001cd1f07c6828f8148241a22001bb443f87ec0833e1c8c51a385b616935a135e6bad71ad80403cab584b396860032bb0a0f8d051f36e6d6da55e3890780dda21fb6720419f0b5620d142db0a6860032ba456126001e87c6828f9b6b6a6d0d9db338968a0419f066502d102db096860032ba43672d419c800650d25a7b39000c9d55aab67200192b4869ace40032368ed2d9c800642d19a4b39000c7da2b476720018eb4468ace40031a686d65c48004a2d09ac3890005e5a0b577120004bb3e6a2e2400520672d05a32ab67cd59a43396a4d291c0e569877c2a34e4580ec0201e55ad69a23436840033db89,
0x1374003192d55624ad7081b55a0c4f414b1e211c670002a0abd7b3042981c57001647c7a08189624c00145a8e0e8bed7b14d5be29570ae05be000dc43b6aa1f1a0984712c2c101710a6d24ea0346860419f3555b0d40000515784ad14874012a61ee174130d5c0b23e08208c1f16e0383f83a866688130310ff0401f1a0984712b6c248b668eb61a834961600028abc2568a43a0097b85d04c0956aa05c2001647c12c210750ccd1043b092780882d0a3020cf81a00e16426c2fb55686c2cfc1f73767d9850002ea2630728b0a24ad58abc29ed581683602c8f80985a0b6d0c43b092780741c88c19e0419f0910281b45f354126298d28030b85717a005062d15859f83ee6ecfb30a0005d44c60e51614495ab157853de735514e5e80191101e0006934d001838162ae050400812b36a80045d1362022802b0000121396a2985c2a3494b53596d340060e55cacdc59da3b8d497480c1a220848b454c22d9a3800012254b8adb06eb6da2184712c2c002f82eed3d5d9722f28d0001de516af1570295e8098ce2735e8001022905687e8fe48960a0952824f49c000703635b21edbc80245aa4d880795d40306899b200d24000992e2af03e34160a0906880403caf1c4b4f0780dda203d300d156c8002e98cda881067c2d824b470687503e34160a0906880403cb61a83430005d3198985b20419f091102d141a2d96860004c16d5b00419f1ee426d181a2d86860004c16b6a01f1a0b050483440201e1000dda21fc07a601a28002e98cd2209969e06d569ef1300d40201e2963c423800c66f71a7306574ae0fcb0a0001d110151698c18fcb0a23a079268f139a2744a0281b61002d0a31ea0b48a81647c0c0460b568a0419f034686c2c003dc2e82616bbd30e8fc99b01647c0c0460cf0981885bb490208eca634367c2440a34561600169ad77b8f4c3a17559807c02a4045ea611f80f4b0bc4380a7001838ed1dc052e2d65825,
0x1130ac5b380f6bcd54002b105441957902208ad81436214015813aea018d740100a00218c2c82605e7d5219f448401d75b626b49740409f0b6d0dae00604014da48ae232071a20005c38c926ab12e624c923660060488f8200a6d241714001ed782c1392ee2cc76b476aa0256c8003fe164318ae232071a22eb0480606812f0ee2a15583a23489c899240020200685d13e16da4011068d0c0063249aac4b98930a0a2c93b620065610282e2d8000152af56c0a080b5e0067706b02e27e0015882a55e0a07fb5501e6307495a23c56400106208ae95c0295b20049b12101a4800004e5a6b50281234ba18c2c82605e7ccf92410023e40685d0018c958ad35a81410012745c8b92e8002584a8943b8506a0d6c80c6aa1e41d8005160200335d6b22145d05e00e83105a5d2c20017092c57a49028b5c01e000a335923e514a20214185854980417c26c5935800c2084883e0dad691400815c199a20f516ad144f8a309ed0d41adb11a1ad40ad9018d543c8d10f8d04248b668e0419f30f5b0d40002e12ed8c8ba24d130ac4b935b04c0bc2c8630e630c868f20860047c80d63801975800c64ac56a28a5a64902835a00e2f02e9200004b145124254ead8e00107c3a83204d01a2640004e5a8b59699254501ed1431c00002003362874a2d4187b04eba8b885369223435a81450d543ca835b20306884f0f8d04ea034686b61a80002ec5d04c172126c3c3d8275d45c429b490048a1aa879506b64060d109e0d1a181067c3f9a207c6822001e3500005d8ba0982e4fd540b0f29ade03e3415782001e0376887ed408002ec5d266099620ae58534c0001d0a8ab204c0bd591652c84ecdd000c6414095aeb00e82d050002584a0951227708b8078001d05015faeb27e0c80191145c4ada6800c1cacd472ae5140a14987b45aa4d880795d40301d80000c0214c35900e3b0910ea1d60009612a51ceb5d7b585648d92d02605e594b213b,
0x128cd64010551a60482886e002384458d25e26d9b58111460609d2ab020cf82d89f6860017084e49a261581730a080d6920a6d6da81236902228c0c13a5560419f05b13e829510066d0021a18005c38c9268985605cc952023ea00c0914404014da48f734c3581713f01e000fe9c04844bc680186d6da8030246d2aac088346860419f06615c7d5a2000c649344c2b02e64a828202248b4d0505d41401c033690018c89505040449169ade244908ad18e48203c000542b690d2100056041157aba6d601cffa490004b30712a404490941056d400c640932b65687482e2d8001582af574405218033c2634ad9a61ac0b89f800560abd5d0ff48400c640a61ee0b8a0000560abc1410348200c640a61eeb64000181a00e88d227226491a402e280d98ff82409033c7a8ca2ea2c4490250182ec4408e2a218dae8730860088d82605e7ccf92410020342e80700cda52e8f968a0441a343020cf8da12f6b6aac0063249a26158173254141011245a6b50fa82605e7d5219f4484003190504044a5b4b5910a2e82f2832c20017092c2541455102605e7d5219f448401c0305d41497551000c644a9011245a8b79698506b601c031f56280bc218a80ee0055100d0018c895202248b7969850244ea90522815c199a20f516ad144f8a3020cf81a0116cc5a4ff024090d6c4c84d2c2829a18005c2139268985605cc9520224ada0018c81260b8b600f0001514c1546c400158102208ac957b660061d85382e27e000152b2050abc7fa9801e0002a154388a606b1a6000ac0811045640a5b10010c83d46780d13e16da181067c245a280009c9344c3aa75e141fbb5b01e3a4ad0181a04bc3b89c556508ab061302898af19068cd88048002d27f84d8110680902c1392ee5ecbb1301aa0940611b1762204735d0e6234a882605e164318ae23230c219b93e2004b0a0a0100344cb6613e16da1b47020cf87f01c688d6c002e12ed8c8ba24d,
0x109ab5db901b55a1fc340892963c423819000b8416a995f0be97e3050eadc4ae90e6d43ac0380603c003071055644a826ad72484989437000e721b481e17a3a87c2491884d40060e20aac0950505aa12db70072924904e0772de44c0012c254a5d6f2dc09adb40daad088130779973a6588770cc0460591f0cd1bc47559000c64af0ba2f85f4c0982a4c51ab556badf0e8d5db50061884480080803c3e08098a19034978800c1c4a82812420aac16abac48634978b6b02228c2d3573ea02c1f16e0ea198460b50c27b86f96368c1887f86d17c12048b4548625c2e03a554d2185b430304e95581006e535a233e0a6081ae00637c4ed75b49000b87191735604adb42bb00a1bd05055001838162bc570aeaf5a4301e0008f9452883800195b4680030702c578ae15d46d2088280daad08813015b5d0e204ce71933d80591f1161ba57d0411d56482975b5900490d7500c0018c84c24c256af16a9745f0be95a2fc60ab5d7bdea6ae06d568d41e01e04494b1e211c0c8000a2be17d2b45f8c154c87541406d568d45d63c03c06739a15c0d02803a82813800c642612612b578b54ba2f85f4ad17e2d75eedc404a43036ab42207e6aebac389021b004c0b23e08208c8eab20018c84c24c256af16a9745f0be96baf7012a603a20a0200dca6b3e0cc2b81f16e68814c1035c00c6f89daeb6dad24002e1c645cd5824d3ea09d7500c0141585035d638690a496000e1744c92001a0049c0f325e3400c36b0220d1a1aab020cf9b420a010a88031f506e535a2243000b87191735609349536d5d2030050d70c8d758e28d2462ccbb8e468e01c0305d086004f106c6d60609d2ab4503d45ab454ba020570666880031917356093495050406b4c820956d001c8098a1904d8768b32ee391a38010dc145140f516ad152ea0a0107d4570660200dca6b4467c14c1001228cd64010551a634978824692a88030005c38c8b9ab049a4a882a43,
0x147c04c2fb736e43d8da2a200cda00bb5715e391a385a146045b59ff0304e955b4323a7d40f024114ac9248750cc2305ab450c27b86f96368c1887f81006e535a233e0a6081a4b0b000b84b9abc560dd00daad0e24086c01302c8f9642b2000be17d2fe5ee1d0a614e6e606d56927120494180ee0960017c2fa5fc540a614e0e2b200b23e060181b884c0fc09d7500c6bab200bb570040d4006322541417c2fa5fcc0982aae5ee1d11494d6e40042186c48437866a5d01ac700322801008c2082d06c0591f0130560031912a0a0be17d30255cbdc3a2295a6535452c802c8f8480aa5d21303f0275d4b20588005fcc143a14d51c025b8ae9018180180aa6ba0ac01035036ab55905f24e240810d81680591f040000be17d2fe55cbdc3a4a66aed64010350ce2240daad0fe3c03c14b1e211c0c8005c2be17d2b45f8c143aa4902c8f81b02d08005c8eab20018c8ba24c5f4bdd6bad20e890c0daad088130301410ec65cb10de0ee270929153267b06e95e32001c809362445748725d1c222c190e86ba0591f03605a90c578e4314320e31580b02d9a3b57090244639826903d8da2063c20609d2ab002020370516e0a880336823a7d40f01c1fc229593710ea199a20df2c6d18310ff1182d5a281048ecf829820024519ac8020aa34c692f1048d25858005c25cc829ff00e019b481e3fe7f924800c1c41495050404dc00daad564110260aa24e3f0e99621bc1dc5420e3da6808992402c8f83284a1663b40390109a190909360004b15e2fe600c098292a51aa4c3a2295a8b5826a43036ab42201228cd64010551a6130779963da6808996f39c7b06e95e31e01c030d72821d85ea4309a191b918a19034978801010db8770cc02c8f82082323ad4559000c1c414ba2b05f0ac97d2fc600c0982a4c2541414b8745aad5db809c1505243bb576a2048a3359004154698d25e2003071052e8be1592fa604c152612a51aa5c3a2d5,
0x155aac81c8960e24086c01302c8f8002f7564530382fb0e8cb81319e2ec5ec6190d1e410c0080d5e8b1c0004e25881095050526add699285b4ca0038992400009612a250499d5af404c0bc2c9510c630c2180101a264dc9f100e0192e8f9000ac71912a0a0a356992824cb5106161418bac002e1c64af495aef002578c800d13201d63a5d2f8a88030005c38c969ad85a8b689412a5b4004598ed01a1740004e5a6b682812758e06d5687f0321885b8312f25c8d13780441682db430ce1a42b81a0ea4640e344050074460cf0204008534967c24424345616b1c002e15625cd5e8293ba0247fab34a00591f0300c04ac998a711833c2607e04eba80606f4a01885b810200429a4b3e122121a2b0b000b855897357a0a4ee8091feacc3a2c7036ab55904232c38c6391a0745648f34824a0c0460cf1dc12c3a919038d1008100214d259f091090d158581647cb1c002e15625cd5e8293ba0247fab30e8531280012264900685d00ebada988e1760949f1a32564cc53a52650bbd972503407b4e90c72340e8ac91e6904fd2eb5c00c8a00401e04808c660420ea4640e34405a4545488c19e05c43b09278c280daad5641c4810d802676813aea0181bc1986216e2504e8db0801682db430204008534967c2442434561600170ab12e6af4149dd0123fd598742981bd6380729258079a420ba03400b346da01975a6f53c6346f1621b200170e320527754c0ff0de53d14ad35b849028122604aed280181806cc680f6616aac001731261bca7b0327e03ca016c27e0008210670e93c01a472b89396d23b686015ba800048848c0345020cf87f01c68814c10349000ac4821735788d1ac978344de17a2715768d0002ae3bcaf014a4e04ab1d2824f49c001b1b7801e1c0499a514e5e800106208ac5598276eaba40603b1ae190918b30941940385d6bac70219a46da681538c7304d20009e20d89091402d06c37866a5d01008c20816,
0x1562b84952f70e81bd280676b2215280005f0c154c28d29ad540791f28a0480182e49e001aa80900183958abd208abc142bf01e000121ff6ec8755fa1c0064d0ba3552b6d8c00298562b855e97355eae8eeaff5fed644280f000090ff98e1d256800298562b855e97357477414b63036ab43f84e0ce73478819050075b18005638c95eaf760abe004a98566aed46afa5c2bf1813644f01d12122805a454548de2c43652ea2e418a88032ef02ed4c0402319810843b09278c280daad0e24086c0133b40cc4a09d0800591f303564ae5280005c2ac7192bd5eec157c009530acd5da8d5f4bf1810746c606d5684209665ce98a23263ec002b15f0bf1811502981c58181647c12c7784c0fc00182af8530a343a14d4a019db8b63010018179792e4689bc05a0b6d0c310b70ea4657781e04809d750df302184ab14268c31c8d03a2b2479a40af272160ab90c5d203037b470204008534967c3f80e3446164b099250000b855897357a0a4ee8091febfc0daad0fe064b3aff2941e0ca17010cc082001765cc0c002e15621389620457aabd7bb055f04a94c2fc600ac949ab75fc531b181b55aac82104b32c38ce71931f60591f000562be17e3002981b83a3020022cc918a00acca15104a6b8c084a8005c21389620457abdd82af8254a615929356ebf8a62295a6cb8948fc02c8f9b9b2e0ca0017baf8564add7f14c0e92bdae01b55a1fc270191ce250c309d30a36c002e157ac14a64a70eac080daad48c1380c94a0f0650b808660400158abd5eec157c2985f8ac949afe2988a181b2e22c9f1b99bb61421d8491d570ae95c800562bdd82af8530bf1592935fc531140746040591f0656041004a0005eebf83a22357406d56ab23ecacdb2363614000a607443eae40b23e0cac0c199da000c154c2935fc1d112ab865c10442373278c28002b15eebe1592fe2981d11391d10ec24de1f9574ae55c30a23a001266322e88a19a01b,
0x102a14da48290004ac14975126ac413aea0181f9ae82b0040d40daad564111778150a6130310b76921c46c0130b416da18104f0b843d33e122051588f524a455a281647c0d81688c70ec2c0012b5621d17c2295ae90c4d811068c3d8834f3422c92185a0b6d0dc530b5d6d440012b5621d17c2d75f4930379482e8ac42f89b16490d7581b55aac8158711b004c2d0a309ed7558ae16a22343587c6820707f3440922d9a3ad86a0d0c0831069e6859f30b0004ad588745f0b5d7d24c0de520ba09271409d7500c0de1f87e81b55aac82104b0e24086c0b402e2c84d85a0b60591f033054bbc310b7692c2dae94f2204b09920735407c028c21822b447a4f000afd1a29f12e17175811068d0d87b4f02833c082785c21e99f0b568a00095ab10e8be114ad799ee1c463765c233c0a06d17cdd40029f006170ae24e1362c8070346860144bb450202917587a67c1983ab4461600095ab10e8af0baa295f2e180daad310809c3b8603c25c0012b2a05391437902c8f81b02d3d4278002d40e8be56bafa452dd83e34169e0707f3445b61245b347020cf96c3504f000004ab15a85d0492f85621f87e81647cc083a86668837cb1b4618e609a40330c43fc080a467c14c0ab496160014c2b15c12d0288742eaac00daad1a859c338e71286184e98500087804ca744c1443aaaf03e014692b1560abc0060e0584154f8d269add4000be0da00c2e00949c26c592eb00a0101d8855dea7d1417c0018c96a2985a6ac56b2d85bcb6970b630c6165ad801544018be0a00acb68006325a8a6169ab15b0b796d1245c24a94f90606ed118834f342c2c002f85a82653c0e14e4689bc35910a0054f86e4f00014c2e10a0b4900a4d036ab43f84e2941e0788470320017c305298b855eafc0ea768008632a28b80685d418a88033536b22140401e49a08c6604202e21d8493c61406d56ab26aa1c4810d80267681989413a36c200005f0c154c28d,
0x15f0739b39f51602dda4b0f69e4099a351278000a814c450538389465f024cdd00709a1900a0cf1180c092b4531e578281811be3ece730b68c005510150a6d240400d5e80190038305206d568d86f20381a343000540a622829c1c4a30932ea4f00389c0ee114680f614465d5596f2262b08d0c71c6659a400101abd09eac70100b09c8af12049d85b4754405429b4900c0a407034686000a82282541c4499752963609e0d8000540a614e79e500b40ae4f0c41a79a16160017c09920406d56871204000a814c29c519e793c10ec249e1f83ee6ed850000e88791414f1a421d8493c614b1962ac404c0bcb29642766e9bcab931090c368be6ea000690030b8024a02eb5640784b8005621d17c28d3ba2604992b2b4c086f9810c2558a134618e4681d15923c03cb638c690d5413aea018d74a788f49e348090000220d1a1b0f69e00837833054cd0582ef042e1c0f0975621885bb49616001588745f0a34ee8981264ac14940036ab5591296aa09d7500c6ba53c479400220d1a18020de49c480af2721611896d68e74c510f61a0060ad18e556838718c72340e8ac98c61ed200b23e0660a99a0b05de0848f86216ed240833e710d3da82d84f0b840f38b21607c02950262298730b812ec2c0012b5621d17c0292065b1818df302184ab25968c3d8680182b43a555ab26aa09d7500c6ba53c4796c0220d1a1b0f0041bc0b23e0660a99a0b05de084a286216ed240833e710d3da82d84f0b840f38b216b2c4b95026224ce230b0004ad588745f00a480b8c0f8d040e06b1fcd10248b668e001589762d45b14697412ae2043b09710b1962ac404c0bcb29642766e9bcab93100a8198621fe0557782170ed2585b8a0209e170b3e562ac814800256ac43a2f8052a34bab8b1de12c0b23e60437cb1b4618e609a430b000ac43a2f851a2543738a0b8a7c0780023e514a22eb03c25c0012b728e1d2709b1640381a3435d60144baef,
0x1008b10149fa712070210690161c47389412a03959837688808001757e8ac4a5a262541416320c11a0ec0522e236003192d4562b4c95050bd6b111711b4180a4a589711a0ec072b306ed100500458c02c001757e8ac4a5a26450808068995889740094b27a020318592cc7e9c481c0841a50104601cacc1bb440e2078058002eafd15894b44c8a3072c600e0196382c16cd1d14014122d152e8f901c9e03883768852d0113d13c02da60e76000a4001757e8ac4a5a2212b2a562a5d1f20395983768852d0113d052b104f00b108108349bc6146dc001757e8ac4a592444eaf40b01a0d21d43334447c240938af1c8d1c098710b428c0833e068d0d8580013052df92b301c0342e801296020318590169e03883768821043b0970ad9559b0a1cee115e80700cde49e81e0008a0a71502ea52d58e0e7e8488922c40b404c0b23e3a640dad16a0b6d0c0833e2741152101e07c2f40580e4f01c41bb441ce888421663f4e240e3793943b555b0b0008a0a71502ea52d58e0e7e849093a0257a0591f0410ea199a20130b428c0833e068d0d8580079c262548747e49e0078003fa7002c9a80024d89080025413958904c1c3f96a05024691c5b02c1f4728038bd1d40f805b470202919f05302aa880302969200095175250fd02894b00e9150f0596d40187586d6b4d7469a9f0080082aa283c8000956325a6b516b12856241478a8219c6e87894b616000a814c450538a30713a6b203a8666882305ab4515e391a39d3616000a622829c540a307113052c5808a200d24b414d0008a26c8991e206d5694b1e2000a814c29c519ee1ba0f8d055eb89668d449e2bc1000f01bb4407a601a2800450264ba14d4685341bb4453e0912390a200d24000992e64f0fa8b016ed240e1190ea6e9a230f308e2585b346a24f00833e000540a622829c1c4a309413074d6408c16ad14578e468e0408133e374c2d590d25720003a14c4501c57b946,
0x16160017d4cf0ea1d585800998be4d09a16160017c4cd43ac3185800994bdc2d05a6160017b4cb10e21d8480043c899112204488a03e07c682000b51762e05b0b71722e806c0daad000540a514e298518a4010020cf8000941302480b01647c0003a06e0e08700fa7143a871380003bca66362430d890c032eb242d684e07707c4d98a02f0e610c006325a6ea96f28ac1cb509304d5003d8668de1a011555b0b0005d449871452b7d2d1e140c5240389c0eea7db58f32700009660e2544989104d75880d582af5bc90c0b23e0ca128579390261682db43020cf85b02c58e3e46c03720cd1043b09486add5b2b5568c29a3b0b0001d1e714d2eab502812736e0591f0b402e04c2d0a3020cf81a00e686c2c0007479c5d44c2295a4360ac1c6154240a906515e391a3a9f36edac422781e82d0970cd1ec6d15581647c04c2d0a30200dc8334467c0d00700d0ba0047c8d8686c2c0007479c534baad40a049d13a432b0718550902a41945793953e6ddb5b5a3221b18a02f0521cc818430ba0381a12e19a3d8680450ee2a15581647c04c2d05b6860401b906688cf85b02c1663b5a3b0b0001d1e714d2eab502812744e1346c0270fc131ae82b28004c0015029cbdd828066e21bc388130e21682db4361605873a3e1b06f18509e016968752bd0200dda233e58a888422c60005d5fa2b129680921b865de05429b490da2f9ba80053e00c2e00912eac40833e50049c7389412a0395983768880975829596000babf456252d132c60c40cc1501647c240578e468e3fc0aaef042e1c018096ea0014f8970b82f836814122d157587a692c2c00175562f5d14874256255400330c43fdc50e75000a9010750ccc2c3e83e01652c08037688cf82981554401814ac6692000babf456252d1312a5960cc150621fec083a8661be58da30c7304d200833e0a60545005604eba80635d00401c2ea5d692c2c81b1c00c2640680101018c2c966,
0x10280dd1f01d072dd40606f03e5410ba9655c0b15427110c2fcef14301e0014f8a6126694018682b89381882210e0d002898438130220f60a612c211a147605555816232000baab129e26095050012af1fab0b5d25d4651762f60981786c186434790430025f006800c6414004ad355cb58702da754c29758296ac25c0017556253c4c2bc5164ad8481020a1e0b386a034614c30005185290f2265f0b617e2200eac0c3e83e01652c8c816148aac0aaa200c0a400175254a3028b005d61700063205a4aca300f28c47ca29440004194cb94308611c4b0b000260bb9fa3f4e240024b2eab2db7b89000924baac66d8e24002492e66f0de30a00089ca89f93f2c28002252a27e0fc30a000894a79f73eec280022329e6ecddb0a000884a79f63ecc280021f29eadd5bb0a0001d0a6a2556cad9850004465355aab56140011094d568ad18500043e53480100692002008991fe3fda480012b0026c0b716ed24004d812614c29b4900100049aab680aac003fe1326d0da2ab0002566b93a274aac000957fe340682ab00024dffcd758acfda40007f8264c11826900004acd5554aa9a400012aff48d11a69000049bfd9aaaa554b47000fe84c8e41c8d1c000959a62d85b347000255fd939272d1c000937f734d542a868c001fc0992c658da300012b344f71ee68c0004abf9302605a3000127345fc980300d14003f61322d45ab4500025667891122d14000957ee33c67b4500024e67bf706e0dda20007e8264330666880004accd1fc3f9a200012afd48c91968800049ccd7ea8ed1db43000fcc4c8a3146d0c003f212b3282d85b686002650930680d1a18007e424cd11a26f000004a8a504a09858009b0c14310626160026cb041ec3d9858009acc0d5eb18616001814d718e31d858009a8c0556b16616001804d515e2bd858009a4bfd38b156160017f4d31be37d858009a0bf5383136160017e4d11182318580099cbed1f312,
0x169e054ed02159a00155816554ab4d92ca2040003a94c60abe0148fec1c4117e2f15e20102a90b4ae001c446120ac59418065d6028a221020a1e0658010105f83a14503c3503901a374138238193b4085668000001d4a63055f00a47f60e5f8f64822ca07ea0c032eb6d2004290f8618003190fec1c411700505aa808a2825018b294825c66270901a8a290cbdac8020bca0c032eb1960042917e0018c9700505bab66f54912881801821c6040017d28f5f8ac57c3000dc1d08f80f23e514a200020c411ca2cd45eb354f800c1ca3d5990562ad64338890000183abdc29a874089a261e0598934f6a0b60959330065e88715d620008378570d2cd05721d2047ac0063205480dc53ae058774ba14e0ea1356aae155c519e8b130362082493909033c001742ec5a8b62b351e255890161228f80e9040a63d80c87f0207f46e00000c5383aae128c520a5098452b59880161228f80e9264f62e4298f6032225ac8670000183a898954534fe80f0007f4e0007390badb481e17a3a80060e2081407f3ad404c30078003fa700039c82dcda40f0c426a2f4750f8001838820505603f96a84b6021684fb3413cc04350b94720adae8670040d4080720d215c006322e85383aad27a25196a2f71b017c6901a0706847f0163440395b80055cac0baad213053d5702605e079c12c1702e000012a24a80b070292027752c80f4b250800106208409c629655c0101d88d03e9ac8595042ea580798b126694002b15184108102c04e8b81280c0762ec4408e1aa4c0bb35d0e610d7a02605ebdcbd9b900e01975ac72f8234006320a04a0269223f4809462d35b4830038060523b45982c2721343201419e000ba92a250134910951f20047c8632a28b80685d418908006325624a8282d451ab4c9b1a80b2da4008f926c404006325621416a28d252908009140a29084c84558aaf48b8c053a634900a00ac90c701445e8019638086140a4071a2,
0x1126754aaa9631629935297001838822b0568ae013a8d712bf02d8116d60708c8181a006d6d84927221c11046192269412b2000544bb16a2d8254ba04d25241004af11922694126b00ab340183249e0256c8000480e88d002014118110870b6045b59d41727e00c0d00024d46201c232da54e80800cbada70d42080751f0910fe1c80d2b2000be0a897312af716500717a3a87c0eb26e0041fa830001402712c254b556bae0250a741302f0e838121afd6b29dd3b2fc2887bc6a210364ab5551050f09c0f72b2076000a89de12ab81ca8270100193585e5060181f801010db80e11902c409558200246100035942e1fc458321d0d74698026e0519a70d40e4068dd06853e0102a8470001d4a63dc5f0414ea35800c208678f826e4100ea3e1220046a0521c2118110870b613c0db5069eb60249390161c80d11902c408ea0000eb8c97c12a514545704832e485d87b4f02aaac810005f0b80b90933a80810b8091d0611ac9a63b806da834f09ed74698020aab60ea1a202a1fcdd06853e8f0c5a6b08eaac0b1ee2040003a94c7b8be268b8928a02db181406e8f80e8396a80c42804558aaf48b8c053a634162a84e22185f9de28603c49b0b5440540334e6120e00d2826b2215218051c000c341ba08c038d104761ed3c102170128f1279453000884383459aa58c58a6556058f71020001d4a63dc5f1345c49044d6c3da78150fe6e8270475564080882e006048d1000298f717c093054e19ca82857a85c2300e344c3da79630c2558dd04e04211c0014c7b8be049bf879ce55c682928a268a781f2a085c5688f49e8d445811344c3da781555611811087068058f72705e2409418065c232c008082fc1d0a2b4e1ac3503901a0fe6e82702159a0015626b62c4c423819000ac43a94c60abe014b883b453c4d23511611811087068a0c032eb1960040417e0e85140f0d40e4068dd04e08e0640f8051843045688f49e044d130f,
0x10680647b05302c4f000075298250a81462e6840dd03102268987b4f04421c1a0470323d8298162040003a94c2e8250a82f83ded685709f0b613daeadb004134763122fa824cd0d00364a8fd06610233c249390384649793a668d4415308042b34018096ea0014f80401484c1c0392ce0410b8695340a00ea3e12215c0d1a11fc00094ae00ea5d04a9d40421d0a2210364ab5551050f09c0f73693dec5801a130129ac02acd000010ea29a5b606c951fa0cc464408cf0924e5651a11fc6600100a0004a5700752e8254a8a176ba85ca308b06493cfe800008da5a8b165b606c951fa0cc464408cf0924e5651980201a43429a0500751f0910ae068d08fe004028001295c01d4ba09505a84c081983a81a43429f0500751f0910ae068d08fe00183970075298254829fd53e048c2000040cc52f8046247e9a82d8250219388b60b04e57a8824f47f46781516e6040b2136d261c153076b219cfc0e50a42e4298f6032874010350004a57007529aa688629a00677d1896d03e0148e0760e03985c000c1cac949ab620697ca68a40008a0288994263597e03a2341a80d1a11fcbf4308181a000c091846b219c100096c40708c81b10433c249396240545b9fa42697d3d1fd17273c3c2703dc058b18531ec0650e80252c00002000bd4b803a94d208409fc3310204f4692b94968000f004014000949500e85311424001e0014f8e64800030702c1fc7659793902cc3c2481b4267e8b1a5f0005c9fc1702e8bd51baf56d20051c15e0018c95a929762b60283181083307787c200ad55a2b6000ac546af80e81bd1414d1a8351590000a25458b10c324798cea9a2da1600f8052383985c2965fa520d619c1acbf030803012b640029f0300e83e912188071b481e1a8ac800151c1cb55fa3f87f4ff1ff2d95b6134251290585cd67a1b4643a407acf38a07c029d63aa864aa800c1c4115a2ba04ea447f38d5fa07c029734da7808f00f,
0x13080004c07e4f49ac3314f49002c8c8503020b09c8420966847f0a90608f848a5e1f69c0f71d21c6ab5550441fa4a44827116c364512bd2748701982a1a47515b8f616e054001295c0254ba94f534d64010d353e0100536b4d61982f0cb0e8da41480149002c8c8503020b09cb021520c12f0fb4e07b8e90e355aaa86c8a257a4e8948900a453c220fd5906847f23e1229c45b21c0660a9202b23a83d85b8150004a5700952ea5313d17e55c000948982eaac0a784c0a0ab935ad953e8d43e83e29057d2f9921f4048c20000a877dac8020142e8001295a8b616d2b0564ad15c2bd574ad828a481acbf17e8032b6a580029f001839582b4570ae946a912040a0162353c41b1b48010100782a1110004a4262ae5a6140bf3691ca1495183f0e85f8001295c0af42694f0060c9279114d60856684e6ea000fe8040140e01c9ba0e402c8c81a3423f94d02803a8f8488191ec2dc0b235556054a7800252b803a9d46b200805282134324a60a30bc0fcea29a29e00094ae00ea2651a8c91348d4a60a33a805924004014a695581529e00094ae00eaabd358030d002410acd09c0647b0b702a0403900b2321a41401d47c2442b81a3423f81724f3fa0000060e5c01d4a617555e255240683741c8059190346847f02803a8f8488191ec2dc0180911e93cfe8163a8a681f85e6b25e1412ab02a53c001534260140200a0004a57007555ea291a8421884d4008086d20a4521405a6418331eb2048e42d09f29828cb40002521d4a6175098264ea3590040294109a46a22c089a208c088438340bc32c008522fc1d0102ab02c4f1083696a2c590ba9a3a800094ae00ea5d0a781f29e308608ad0007794545f42606c1e8b5490af01e0800cc7bc000752e8250b921061e7e80b0002e8250b90983dec3cfd016426c35871a14203b8f59ef000530ba0751285410b81b07a2d5242bc3f8b00000752e89112317213284cdd03102268811087,
0x12541988c8810924e4b2b510e6d745d08d6ee3b86602307c1f4d08fe3da1507ba3e1229018b0cf0004a43a0952e8ac0a606f0a2a312f0a96cc90447a1300a93c0016662e9e4458186d697892800c1c1d1ff4d62d4260b616e2e8ac0a628a25520a54946208f48c501b3f413c0898a0001d0b50982d85b8ba14c5152a4a314855c978082b256617d3c0000e8260a64a928c521573f2314320c529f0018395828c20a7b40083e0463302137347c2441f85e6b20345e017080c08d08fe4e07b956aaa480ac8e30e50a41983e86b09a3b0410cf57421c2d84f6bab6c0100a5ea0708c9814b89c45b1d40004a5700955627b1ad0171688700983e0461f0800844f00ad5a2b60018c83a098562eb1453f2248bdd1114d38cda5801881a86847f2015640a43e10056aad15b02a0667b0ea0f616e054e31ed4f400094ae012a5d52e0d80561983e1001081050e2b5568ad9ad0296badc5388b60040d4268ec23e8f848a703dcab55503e0fae28d08fe016464001290e8254bab0529aac4371ec00257ca41d01f69c0f70503021481f85e6b20345e0d8056d757480c0c00c0550904e22d80100a0cc1f08012d06c870f623e12202c8c81419e3d85b815534ad55a2b63a89e8001295c0254baab33dad60033790c04549683e0dada500998098394f207c200ad55a2b63a80a819800252b817d2d45acc14a694e5661bcf6248016465119ec3a0520af8503029c0f73043da7452e33515846956aaa3b64b8b12114125f4228d057a4e8a90fc1546487d02c2729c45b369402ac81487c200ad55a2b60540cc7b0b702a870ea25e4f400094ae012a5d5582b238cdace30aa120560a90650060847024300a610000542a81d065b690523d05a0870b6038970cd57a4e83e10056aad15b0d8056198068bc6ba0041f07d1de12cd08fe0164642903f0bcd640100a6e29c45b0f616e054ea0600608f848a7a0004a5700952eaac1590714bcdad4f812,
0x16baba4060600608f8488aa1209c45b0020146290e1d44d6970001295c025514a4810e04c1598a0b613daeadb0040297aa48302970001295c02551486f4d60adae8ba0049e09e02307c1f4efa6b022dacbe00a3a8970f60181a0628001295c02551486f2e69200982b6ba2e93580210e16c08b6b2f8028f60181a0bd4c086b2329710e1d40963bcc51a11fc00094ae012a8a5469df0540cc7b21c0963bcf68043423f99a0b016e9788c88119e1249cb510017a97007412a5d15814d20a5f02210a5ea604359ed0083f4152401ec2dd2f00a23220467849272970f617c5906847f23e1229c45b2b24387513d000252b804a94c314ba40600a1ae190168362462ccbf0ba53408c2084819e1846e9164e07b81d11a0b04e4250654389e80bb573423f91f0914e22d84385b022dacf60181a0bd4c098a4b8901591d40004a570095298410be2484140c9278006d690c028543be004be03f0bcd64068bc6ba00805000252b81582d4564ad16c2b8574ad96d1045a60214d0172fc0fc2f3592be520cc9811ba459381ee6aedacf60d9144af49d2c83423f91f0914e22d90e27a10e16c27b5d5b600868a40564750001295c0254a61042e26280b80d1780042903f0bc5c4200870b613daeadb00406c951fa0cc061b5a5e014464408cf0924e53598a3d82dc7b0330543412e240564750001295c0254a606f4f4048c20006b2008698200364a8fd0ff0d67b54f8040017a9fa16c2dc5d15840120a9780b97e07e179acb573423f91f0914e22d84385b09ed756d802014bd52f1814b8750001295c02551486f0a0ab93594f0402dc7b0330545f80bb573423f91f0914e22d84385b022750001295c02551486f0a0ab8b9a5e0be04db99a11fc8f848a7116c21c2d8116d6a7c091840001507bb590040285d0200303417a9810d69788c8002521d04a97456053037c010a262808b6b0309e0a00396247e97a9811043b03682d22a6286813a,
0x1314d64010df01407c028c21822b447803024b34102ab0120b927800048044d10002528a4499730e212c821e80ca128f299e6d21e85d35900437c051234e2aa02c15721807c028c21822b447803024b34102ab0120b927800048044d10002528a4499730e212c8229331423d27a9f006048c200001254d09805008d7413aea018008005ea57aabd4c8df00602447a4f53e048c2020556000a9a1300a011ae8275d40303f0fd054cd0580e50a43d829811344058f78f51be0081a9df438750c5000252b80a6977504d64448ce1063fc819e815628c0d83d16aaf01e0800cc4f00000629a1c4ba0991eaa09ac88919c188581033d01684f94c1465a00b2ab02a000032e0128534389751be5dd310df2d006cfdb1929c6c49428e4a20949f1a324c258571894521a8509021c8af0fe31a580c6c9e0163be14c7b04c0fc09d7500c06a3d4001295c05343798a52cc54871e31b86b8b6a9c33aa853eb3b29c390ee99c35667d1d0da2c606c1e8b55780f04006627800c048211c01d0658016d2394292362021a85089e3d4408a6875308001218050080fc2f35924c258570163be0d043813056d74010350004a57014d0de0207aa9628ec54871e32102d4b6a9c33aa85310e43ba670d58010a400c04aac3ae08470074288990c12602c6029b482914800094ae072b1b42609951e5d43a8f52101d4b401b07ab705aabc0782003313c0002657d0ae534c48fd06625420467b580da3d430a263dc0e88d0181a01609caf53021ac3e83e15c3f88c9772f87b07131c00cd74011be3e86205d369402ac90e1480148f848a7116c188583341ca1492e07c200ad55a2b63a8920c5000252b804a9df5d203030030154241ac802112338005ea5f4bf8a6b040e25200c36b06493c018f70423812180559a0000217c3d81d065b691a0bd4c084f0b621c5a01701ac70031902907407da703dcbac3d00107c1f4ef8230826847f05207e179ac82b,
0x140200094ae00ead60031461caa7c3a98400090c028f820c1989b90816a004520163beaac0aa010a40fc2f35900453c020550004a570105314004710bc12a79c1885207e179ac9371d8c541c8100d20a04b0571424086e1ae15c871702b23a80c87435d3f60094f804014634558a31063fc0d83d16aaf01e0800cc4f0bb94d31400094ae02e88050d25b66067d1d23038a3c0d82931ae6a86e1ae06279c0f8052383985c25c3d0000020831fe368b18380722fcd894e1c8300d98105641a4bb82812c2b82b8a12028d84f1ea2045259c27f67a424da21c3a87a44a8e2178d74fd8020142ac5181b07a2d55e03c1001989e14d314804001295c05d08218d03e0148595026224d97a3f01e000c6a4800602517000c1c410162b1566add5da8c52c4092e01f00a9bd0c13314ebb14d94301e00074aee53c00307104566add5d82952c409c92484387b0a6a14304da5a89fc564611218056b2008fd9e8000010051d42ee408570831fe2ac518da2c6424da01b07a2d55e03c1001989e18a0004a570174208141008030120847004e37411c67000c1c540a63045ece563682c0e27f06e1e321c6bc1cb753e8004290c9134a084a9e900602410acd09c6e8238ce4387b159214304da5a88ba3d0000ea1772042b8418ff15628c6d1632126d00d83d16aaf01e0800cc4f0a7804014534c5000252b80ba0093f62789a8c435a0e0002295f280c3894f096ac0fa003012085668742881e93f2a633e8e9ba80036c0e050839020528d802812cb5152800bd4b80a814c452be57dafd602141019040581bcf618e466300d9a963ba3c0d80100d20a04b057142871702b206493c001060e85317cafb608bd97eb032080b4f429f1a60030700920a53d4aa56504d640129f0087a10e033054901591d42ee3d8298015461586f80a0226882914f040aac0b1ef3be00094ae02e8260c503605a6a462b690f43e9501921ae8f81b8482644b17480c,
0x12221b02197e0004a4283aa55cb4cb407c1b63d15d09d21e05dab9a11fc8f848a7116c21c2d81634403800175130a29570745a4530c3b100040280a0cf1720403900b232acc1401d47c2442b81a3423f80b0ff114750d100e2fc53036369052000948502eaea95714e0ea188070430c400094975755208a707509a5300188f2a600015386059179579010201c805919566b59b68065d60a4710c9298114680ac23445d5e93a0500751f0910ae068d08fe02c3fc451d43440009497529c1d426bf20c46e83f97010c06480b550c4bac6489a5041448a0c519421c1a0f60a69c5541a14760589c82c16648d748ff11402da988e1100940616b1242c46b8642d093c00004014da4008080522802b0756b2214001292080b0281755305103284a480ac85780a0004a56d8935fc530a707420217db32504becb83a8083904041781e130d5409a1c0ca1286901909cadc001292084a94c2d357aac949adb51abdd82afe5f053c3101f00a5d0a20c21822b4478030126d81705f02621c1a21c06c0b46901909c1448a0561ec14d5b8626b22151f03702c33c7f88a0ea0500012970c0b1019755301356b9680f8b09262c33b061c0f1b64808341683615e0746380a1922694100025280c0484d5ae24d7d14e0c41f16112d586760c381e4808341683615e0746380a192268460870685e4b92820c4aec028030126d89a0002520b10180909aaf56b8935f51b0a21ba08c088438340ce0a00c8f60a62bc18000bd4025698935f4539e98c70e2ac8438341ec14c012ea018870005ea1265383807415e454168d256e870110310602a4002d75eebe957ab329e2307612c2645748700025280c26ad73ba0a55906221cdd4fa1ba08e3390e1ec480ac857a273c64205a8011922694135900490c028e00067a0ea1772042b8310b00b427c4622618e4bd329b42d002410acd000010c5074288990c12602c6028a60a36d2394290a402c77d55815,
0x10cc4f0002e12e8a2d69abd0e82642d0030426102737507028481039374ac844b592f0a081409615c5fd0e11818c1d4a68831fe06c1e8b55780f0400662784d42d10e2d02f08080949e00109805008028bb800252410160505145103e0db1e82504e90f02e001452ae5a529c873573423f91f0914e22d84385b02c6880890e000a29570742e82625313510ed5cd08fe47c245388b60b613d7a9813de000ba28a55c1d04c4a62e44390d199460714780784e07b94988219e40404a4f00084c0f8052383985c25c0080281c01a3423f81c81d47c2445f8864e22d86011757a4e89a86b232668682f5302840a21770004a48202c0a0a283a85a03ec4c381d42383985c25c1884483eaf721c5747608219e410ce9e63249849c99510c9c45b2fb66e8256b91757a4e8080690d40a00ea3e12215c0d1a11fc0040405a2d02f08080949e00109805008028313696a21ac8c99a1a0bd4c0a102885dc001292080b02828a0ea5389aa5f09033c9405846a1843e91218873c081350020202d3693024e43c2703dc219388b65ee078b40bc5660e00e09f2ee0a00ea3e12215c0d1a11fcb640c0d00744680b13c3440448080949e0010980504800094904058141450752e65116782420a6540012905812826bf42e6fe1fd3fc7fcf55ebad52a24d4089a202c7bc8c8002e8ab84c3f513e4650813c0cc000ba075132189c40c426a7e9a82d80fa3e17bb510346847f02803a8f8488160a63d80cae80c4750001294065d1572d20ea12c4c05a1f01f5c41fa6a0b604f084070068d08fe42e2e4fb9f92cecd04f85a47217da88002525d1572d20ea12c4c14f0c48692db180a0605181c51e01e1381ee006dd40f91c1cc2e12e03903a8f8488bf10c9c45b242292580798c022eaf49d0451a0004040630b2ab83114c6d20a40591902c3fc45075344038b40bc202025278004260140235d04eba806144004028001292080b0281752eeda40f054,
0x11fe2ac518da2c6424da01b07a2d55e03c1001989e0a02280040406e0a204966800008028b43696a21683a800252410ba05e08c088082b32ce76c630b921e6146d98613a2547088b06493c4d1a11fc8f848a7116c1f5c43505b01347608219e21c2d84f6ba2f0012f53027bd1a0230c6164008080dc144092cd000010051686d21699a3670ea7e82f3510004a482174130280210cc438105b99c64440031928a130be17d2fe7e4eb0922f75632a43a09a14a1e5bdb7a3e02f01280c6fc6fc8586b5027e97a9813dedd03a81259a9a95f00a01e0002a0f714c24c641680b4000949042e82615805e0bcd640100a1745843a8002521442d12f2703cd62818668525b48161665880f805184304569011781686489a002021a88a00ac09d7500c042b340180905c93c0000426a1d5ae80201448cbb9440004a48202c0a05a17fb6b000b848229857aabcee9735745886c9624382bc668de2703cd5eac5030002f520309a1d0b9893452aeca48190fe85c338f60a6058598bc0c4001709042e80255787526adac0e1190303400010455e5cc4a8b3020bc4fd3505b00040435114015813aea0181d55983803827c3382803a8f8488570346847f0163440445e35d004028310b30004a4820502e8a2d571233ea0704f8bc6684d42d0c91341448a0010102802b0275d4031ae8020141d5b4b510004a428174516ab83a0b35d235c3202d06c48c5984a0ca8700985f6e66847f23e1229c45b14910e16c0b1a20222f0008080f42802b0275d4030050750004a428174012ab83a0984524d4250b32463f0552e90c04d4008081401583f0275d40301aa1c2303183ab725d61e8d08fe47c245388b657a4e84385b02c688088bc0004a428174012ab83a098452534a48641ae4999b0002525d026874130fc8a6bdc7a64d57a9815b67bc00174012260b90bc374ac8819e712a2ac5184e0502585717f4384606314d1063fc0d83d16aaf01e080,
0x109a3b0410cf574dccd08fe47c245388b610e16c27af53fe77cc08560620c87435d29e0094f8040142e80012979c5d04a81e0dc14409184000d640114f53e2e83a8010109303e10056aad15b36903c0100505a480ac82b0002528a02f0b930eda42d01027a1a14f8ba4968012305e03c010050002521d42b0461c222c190e800202037051024610003596d21e82d02210e16c27b5d29e008080690d0a7c0200a0d41ac8caf53020a00ea3e12215c0d1a11fc8402b1ff3a82e8001290ea8a42f03410e0882301017243c0b0cf028c40341851b66184e8e71282547088b0643a1ae8010101b828812308001ac80229ea7c0200a174da41485a1fe228ea0002521d5149750ac21c110460202e487b5d04eba8060562280d00b0cf028c400106830a36cc309d1ce2504a8e11160c9278010101b82881259a0000200a2d0da41485a1402687f88a0ea178001292082e85c9876d20409e8682d016925a0048c0a42f0a00004a4822281341b82881259a0000200a2d01d4008084981f0802b5568ad9b48290bc169202b2134000949040e8281ae0870686851da715500588c80b6b4d99ae8275d40302b1140043844584d0c80b05004a2f6679af00f0e01d94c00918a3280a0621fe2282f02106493c008080dc144092cd000010051686d21e82d0750004a4820744522682204c1ec14d0e0af06c0b48423e06e05867800bd4af0ba8980e88a5fb86215e058678140bc2b81b02d134110448562280040406e0a2049668000080d4b43690f41683a8620004a482074452534500410466851d8af02c46405b5a6cc1c03b0c5194d7413aea0181588a0021c222c1924f09a190009e40dc144092cd000010051686d21e83a85a16a4202f0002524103a22929cb584d1261ae190008080dc144092cd0000101a9686d21e82d1af4386b86e01406e058488ff1141d51f05e0004a4820744525357d8620ac224bfa1c230318a69e80c440857083,
0x10e9004a60952e21f5ac03e0da0051c03f506b682d00d0ac0180063251ca2969ad45acb696c12a0bcd9920a5e2321249cb024e07b956aaa1520c10e0756a2084c200000837db99a11fc8f848a7116c000ba16c0e9004a6095bd4a3147299514bdd5780a0020280403f5061682f00001a15803146006570a9a1300a05c200d2572501590130018c83a14c12aa314760e514bdd57abc0501bc3a8070b4914619be21a9107908b0ea0004aa8c51d8397b94f452abc1402d2544b03785101401c2d0bd1d40f8118cc084d98d08fe38003c001410e01d94c00901400096095518a3b072f729e8a55782805a4a8378514041d49495828603c001fe2d2711178fc0943e8c88070b44887586d1188f848a7116c00096095c1cbdca7a2955e0b49506f0a28095980a6280bc3981e1188f84880a0860055100801a1580314602e100692b9280ac809800c641d0a6095518a394502a20cbdd57abc0500b437ae10bcc704c800258a28953ab0ac004650c50dc1440004e578b84282b35ac80c0f0590c68300080d5e80182d2c748e5180423c3e2d68118cc084d980b840094d70d08fe6bc03ca08700eca61388b61a4ae4a02b2026003190742982554628e5140a8832f755e0a01686f0a0ac8050a90ec50441336088048c20006b2a7c4004f6ba53c02002014bd4c09405641583e81e3de268ff8751742d450000252168189e712a384458321d0d74008080dc14409184000d640114f53e010053690f4168558a3374ac83e82812c2b8bfa1c0ac4606305e1063fc0d83d5780f0331ef19e41cff875174268001297ee28009184000d640114f0c43fc450750ac1780a08053e010050ba0004a4ba89a0ec5046b86418a3280086e0a2048c20006b2008a78756d2394f205a53e010050ba0004a56b0801065fc6305e112d650e0561ea3fc0d83d16aaf01e0800cc7bc0f02b6ba53c0200206a7fc3a8ba0004a4a69740fa719a88663da1f435919,
0x11664b09900305c07c028c21822b48095449e0496680029e091ae87d0040d4000980e8534b9abd564abc4d01f00a1bc610c115a40404a4f0aa008091840000904288b6a212010011344058f789a1fe000ba3f60e9004a60801005680b87c5724755d09d07c21c1a1a1476070d397311c2201296b1242c55c0f60a69c5540582ae4317480c2584c80f805184304569010060496695405c93ca7b591be0ec00024022688006321301d0a6173126af559006116108259405642d10e0400001d0a62f7562be25303e07c2f4039913943e8118414380cc1532e6500200302f0b4129ae000c641d0a62bd564bdd82a98526add7f2f82548a5698801be0edac9785040015eaaf5141f4038bd07c3ac3680107ea0d6d0dd22c9c0f704a0ca16806b1c00c22cfba280100b41b21c026029a88234f017c0bb571a4ae5b99a11fc8f848a7116c21c2d8116d69781d87a048081891fa1fe4a8400610b00e88d0810924e40e1190303417a9810fa000ba3f60e9004a60951348d446b214bea356c855004048c200010a003072bd564ac15a2b6570ae80387a00e019228c34883c9ad87a0d89c8deb1110033cba0275d40309a003024b34100095b20000c0d00744682d0de19aaf49d21c02617db99a11fc8f848a7116c21c2d81116653c0203b6babd4c08002e85b03a401298254b828b2548a569ad42488900308b46486c0f8053aa864aaa960c23a407a5f090ba42c1bf2e809d751340400940616b1242c5ae85e02ed5c168360941946e9164e07b90e013014d4411a780be3fc692b96e66847f23e1229c45b0870b60440183249edac04ad90000112f03b220204249390384640c0d00744697a9810fa000ba3f60e9004a609551c2001f16e5d6003192b05a84ac0503e2dcc0956aaa5d6179a88176ae08d3c2bc05a0d8250651ba459381ee43804c2f80a1021ac8c8822e23495cb733423f91f0914e22d84385b09ed756d8021a2000ba3f6,
0x1100d64428bc1ba280c091a1a02000b0b55561507b8b313435c001747ec1d0582c83423f91f0914e22d95907e0883f50e033054cd058374214d447b0b70005d03a40012aac14c1731ba8288503a030bd4cda4300a000ba4007f0ff1ff104c1c0b14c8a01902805989a0005d1fb07405a35dac88d7102f0cd81b5ba7e96f2660384640b0b5556000ba3f6800ac459b59220c483b0a701e298498bc33606da81fa1029985983249e200c581616aaac4d0002e8fd83a02d712280220123080014f8fd5906847f23e1229c45b2b22f80708ca1c0660a99a0b03febd4c099b6b2008a78040aad447b0b70005d03a40012a414400f128ca7c0b82305a1f0800844f0ad55a2b60b47b450351308000023593423f835a813f4208cd0d01680d91f09122c9c0f70654e22d866abd2748700982b10e16c27b5d1780081a8805ea604f78d71fe000ba3f60e90044d05e02e08c1684a1ba1f0ec8846d60c9279471bc084092780568951210f28c268006321301d0a6a8a72abe14628e52cfca53caa9592ba59104140358ee0a002e1f06d92e44a8908780f0000101a98e1d28cc006321301d0a6a8a7e529e5910405a0a15d8de2d8a4d2e0be0da72c7d1cc2fa379ad0a04500202f10e0469e01582d0943743e1d91e840404a4f00084c0280406a8951210f0018c84c07429aa297c28c51ca59f94a79552b2574b22080b04d01f65e5085c2962aa3240297404eba80635d140d440b87c2003d1ab9a11fc8f848a7116c21c2dab5568ad801134174184c080306493c04ad90000912f0351021249c81c13e0606803a234058d10111344f040020090000ba3f60e9004b98d703e7550c8003bc770ed46419203c0011c1d28c90d91e3c000cadb2a4da003072b8574410161db1741783003005a0d91f091094195388b61ba459381ee43804c4385b02c688050234f00ac006321301d0a6bf25608a569a8a140160ab90c5d2031542716e23d829816,
0x13c09b86086b5d6724d60010106ad8282f0018c80460e2097a8eeab0568ad95c0271b6a30282d55aeb656d9fc3f4a406bac12c8bd82d000c65838ee8505ae12880a023fe344038060b4bc06234201067400632560ad96aadb2547f0fd04a24c80c35825018308688c10d6665318007ec021fa5ea7f0ff0b88c91821ac4f9994c64697a8dd30213c5a8250183085687a1001506b8002e8fd81602a55c7705d01f65e5085c2962aa324028ba0c260401ad9000a7c120181a00e88d0000580a84a9dc2e637407800170df40f8051740e88d0181a0bd4c084f16a345978a50f26e05698337ea7c3d0800a8000ba3f60580a9571dc1ba35c089a202c7bc00174130ab84a04f02c340cd0a0104af0d104f6ba008003f60117a86e9711a22943cb616c0d7c00008bd437c610a50f29a5921c35c8c810187b458a18c49f0000022f528c520a506d8c15228585287937060d2987b348a209f0000117a9472961ba280c09ef5ea2804f8ff076344001747ed007072aebd61e83d020090070309810b04e41d11a0303400b13c344044003f6803839573f400e5cc5007a0402002401c13e184c08582720e88d0181a0058d101120202527a9f000268028240de2f05a83b018ba8138a00005d1fb02c0122b40f8c21822b4001de3b917c4d1450329c03c1053569cd451c204c0bc3a2774ec32d9c84604421c1a0010100fd418065d6d458b05a26a85ced0f60a66851d81c34e5cc4708804a9554a16b1242c49613209007c028c21822b4808030120b927a9f0000101d8850226880b09a0ce2c0101711002f05a8002e8fd81600953028126998594c582302210e16c08b6b37a0ec429bc3f0040348380384641401d47c2442b81a3423f8ba1340060256c8000303401d11a0b4a7c120001301d416173298af54c17012a269651ba43a0e00d1a11fc0a00ea3e1222f1ac8851406048d0d053e1507b8b30323d85b81616aaac580002e8fd816400,
0x10d6000ba3f65785cc40b66468048c20850e01d82407a16a2088803249e154010000a8124358002e8fd8038803027bd7a8002e8260b81720f4441891fa6a0204f78482a82d41d804012000ba3f6056124883123f4d40409ef0905505ab5d0fa5708884915a000ba3f60581ac0135d4262b43789a00a40527a9f000150708002e8fd81602a092bc10f2f6208098688de5d6a104428b4081ed159c23926b000808356c14178dd004b95730a50f26e0c1825018308358ba006b640029f672d29a885a0e46542302210e16c0890562c040348381ae1e1381ee10c9c45b0480381842c03a0303400db503f43245689f0f42002a181234204249390500751f0910ae068d08fe09e2d4580002e8fd81602a55c384038060b4bc10fb420109d4006325aab6c951fc3f41294629224c8046f25f6461ed8fa96000554eb000011838820063baac95a2b604f10221a911ba8d4351cf4be4a16c80053e0001660e7a2f55ebab2560ad15b2b85745346ba5f2508d4e78101ae0086e94a17e5c0ca2d9000a7c006320ea0b00460ebd4f45e9bd57ae775592b0568ad95c2ba04ef386d86b4542497915d24401cb49040f6a3ce1a6e3c06311ab050d60189082605e8788930c1a241575801010c054fb161aca5da507232ace42d04634e5cc006320ea0b00460e00cf45e9bd57ae775582b456cae15d02779c36d469511ae9d5458d50f68ad01a743cc6440385a3926b00012c0100186dad95b64a826922403220359c935867035800c64ac15a2b65aab656d92a0947f0fd04d406344913136561c01900b232058810531ec924f5aa46740054e80800c0b92786b5d63454b000602508aa9d61aec58821056946559c85a08c1c80814a0d45c0ca000c641d40460e2097a9e8bd37aaf5ceeab0568ad95c14e04ef386da8c1ba09817a1f224c30008085ec168b4aeb0018cb071045181416aad73f87e87f10309480868a1f224c30130d101e000c611e,
0x10f40e8100002e8530a7024020ac9081cd05025857057142408f78cf0f40e8001742985383782001e5a52c8072443ac9b8741960041fa831ac6980e23b3420697b83108c08843834050a74040065d6c588201d42e19c9a85a0b0d450923e06e37dae87d0041bc4d0052029c0c00610fe00c0482e49ea7c240205560580002409e4f06787a0005d0b983a476685b2087068588102ab022688150331ec14c9f81c34e5cc470bb04a9554a2041aa4c01d0d2572870180a91001bc24800c645cd598935f4410149dd5300257e0740b0ca00402f5440197782a0663d82982055605c20087068168250fc2529c5540582ae430006322e624c149dd29e8a437a93074b6400004030b155e8a232e0e954aad1c6658082b23263ec9283015e000b98935f441014dea5f81d0a614e100160ab90c5d2031542716e23d8298600602bc1a84e040aac3f0002e624d7d0293baa600487429a124579d25aaa40e18300c0201a8a312daab55483a2b2630980d526242d1498904a03164b223acca49f1a32564cc382126ba1f40106f134014808a652c55801a9905c93d4f848040aac0002409e8f81b81619e4f03d0490005d0b9ab40fea899400800c0bdb402a0663d82981708021c1a05a0943f094a1c0602a4458ae040aac010d25721fd38aa80b000319173126beaf52b7600a4d58074298200082b224e241070e324a0c057800126beaf52fe6001d0a614e0fe6e827047000af4a814c7b81acb487419601c910eb26e4100080807ea0c032eb6a2c582d07f37440c3e83104421c1a02803a8f81b8191ec14d4b156006a641724f53e120102ab02c0001204f27833c3d0002e85cd5a0750929583ea9559a0480010655eaf416848024b340005409234c408bc0902d4358002e8fd83d0c95027e81d9812347bc3d0b5102048c20000a8125ac8800d6000ba3f60101210e8800323d85b9fd6e82c00b13c55603c000240e024c640b304029c3b048,
0x14388407a8023de33c3d03a3e0094060c20480d42403f0005d02487b50e22142a6714a1e4dc0243061a8509024388407a80206a7bc6787a074120001741ba0fc1280c4a2a38941b129c3909f1a35bea08570ab14606c1eabc0781988387a3128a4350a1204870338f50040d45e03a090000ba009048134d534b4fca994e80800cb85a889e3d4370d70c62fe1ac1f8201300e44b0ae1e06c06d1631806cc849b40702848120f54a850c13063ec6ed5b9f704820c7f81b07aaf01e06620e8710805229a7bc6787a074168001742981201280c1842818aad2466304a78554ae771671dd5a2cb54f800c1cacd5aabb562ae482820040085668000a85701c89615c0e0509023de871080cf0f40e8290240005d0a62bc2080fdba83835a2787c0bd0726bc6e1372440047104900c254f48086a20fd0584818c460a68033d0000810ae1b458c849b409e025272e015628c028980d6c19081f6376adcfb82419c20c7f81b07aaf01e0663de33c8387a074000ba14c0e21487435d29e0082a83253e003072ae20a13d5019100e3ac9b8dc35e0e5baa7d6782fcef14301e298499a509eaec029fc0067a0810ae1b458c849b4012085668001301ac6714e1c80040403f506bac7104900cd45703064207d8ddab73ee0904a9e915628c2d0c623020c7f81b07aaf01e06620e534f78cf0f40e8001742981c4931040900e4bd0a709000cf40ab146368b19093683dc10acd00026035b064207d8ddab73ee3d40106f19c6bc6e29d01001975b5113c6b41c10218c460418ff0360f55e03c0cc41c2d14d15c7bc6787a074000ba14f0e2140931043baac02780738e1682e899240000962ae7561241fa8300cbac2d0010a4c0400632c1cb80822b01fcb54280483d0840810ae1063fc558a31b458c849b40360f55e03c0cc7bc679070f40e8018096ea0004c0240005d0a6028566ac48202008e6e9590ce1063fc0d83d5780f0331ef20e871080cf,
0x153a0e8042eb0364183310816a2287f851072148048580921680060e514e5636a8d51ea5ca786102c18424000514a3547a9729ef48280980a2ab5548ac54e681b6a5a1a4add0e02206221c1a04c08837c1d86c628018398430020e806856010bac0d80e344125ac9785043d829800514a5ca78501261207b0b702a3f41506e0a20980304802833c0591907a0fc28181672168220df076531ac978504870200171a40751f09156e21c2d80e01a1580083a6da0217581b08a3405611a0920014528d51ea5ca7bd20a02604a8610281b45f0cf02c2902a03c092000153958daac8288521ec2dc0aaef032139271017166847f0030b8dd40501b0164640b0a40a80f02900942675d27b1528e1240060e514e5636a8d51ea5ca7ab30b03817781555600ca301b5621240002a72b1b4958930a80588c94b0b429155815544020248000a24a81e04002e3495ba1c0440c42784d3523141300609002c8c83d07e140c0b390b40041d36d08a3405611a10e16c180a947c2440b0b52106880702f0ac0217581b0781240028a05517946a8f52e53d59b860a0148f299e17e219388b62983b4038080b4484d405955c02c8c82c272058d100e0920014514f2542616904b4064915704f00e0202d0a8138581101213505440028d51ea5c952d65a8b7825a0109063d1baf300e0209d85a3e46e40d8000a0b60259fd07e01c041640b47cc0d89c2c0be8b7b325f0000282dc5bc12cff83d04c0186297519430c868f20860041d00d000a3d59850754b596982f04c0183608c10e0d11f0370e630c868f20860041d00d0ac0217581b01c6880b0cf0283fc4502f0920014514f5661416b83c0cc4194e83a010bac0d85a02c33c0a2ab02a124000505aeb801782f0360010280600c06c0012d0100200d80009e0e96584900092c14ac609200124824052124006330362943ca155129a1460d52506c4a70e40360f55e03c0cc41c3da2a1244984b0ae,
0x13aed992083e056360d08fe04237dac9105042a41823e122870200171a4adc4385b01c5302f00b2320506782c272140c08160901fc24aeb0360a002000bd4a29cac6d51aa55472970e82603a007010bac2d16a38206ce9ab20c20112e83a01c68805a3b34215c4383405a0d91f03715e058678140e8124005ea514a354aa970e82602814e0fea0022ac557a289089b70560041d00d0ac0217581b01c68824800c1ca294b8740a024c38ad429a1847784b0b0001468740e2bdd142f80aee2c0501b016464d08fe02c1514985220202527a9f28e1701e2133ae1240060e514e5636a8d51c1d04c05105000c2e38b0506847f37528ec540501b0164640b0a40a81241e05201215d462680c20118f2e3524b9c005ea514e5636b6a51a0154a9b50d21d0370280a2002f528a51aa5547a9252e538280573423f80d06602c0403f80051ea48a75ea1301d4141ba08c038d104904421c1a0470323d82980029c1d4a60930200a00ea3e1220403900b232124348570005383a94c7a22543301616c9c4431280cca9030000bd4a3d4914e1301d4a687f05604d0e3733423f91f0914e22d84385b01c0340083a6da114680ac2341240b05115e1e82b0085d606c005ea514a354aa9729c1416b0740e89680b0f90ee2a0038085d606c2d2284ba08c208010740346c140092144e98ef1dc12cd087456400146a9529c141d52d60e81c43d1d11c6ab5548ac226490e996a4b41dc5400101a01c042eb0361691425d074038d100b4760587f0510920014a94e0a0ea96b1500e33343a0070b45a8e0a4a0f8ae44a0b428021c1a1d84f6c50030730860041d00d0ac0217581b01c688e9a0d0c00b41b0af03a1991f03702c33c28814092002f528a51e538282d70dc6e82300e34412411087068874010280323d8298af060002f514e126be9e98661dc12ce70005f08a0a62f70e81c42c29d0740217581b20c198840b51143fc2485a0001404c851,
0x1016464291cb1f40b09c9cc2fa114680160501500498400090c0280460012440800bd4a294ca8c51ca594894e0fe104420c42242f58a0060e610c3e10056aad15b0740086851d80b36e01c2d19031e578281804e03ec0083a01a1580400e3441250e0191123d82981310e0d00b07f5d606c159d00d420014000bd4a294ca8c51ca44a705010221c09a1c0346847f0fb4e07b82d80e0bc06c0591902833c161390a060424800514a38953ce7aaf404a87f6e66847f23e1229c45b0870b6058141a201c1fc248510017a94514e0a05304024a0f8ae44a09d21e2d0a0087068c500307308601c2d16a38274d590740082bc0b0100020e806856010bac0d8280a2002f528a29c140a62d30fe6851d80b08208d4001b1501dd2d049001839453aa5a6134498714521d12e83a0164647c8495d606c2d0000a0b4c268950206847f01a0cc05814010000538a60750a21ec28b5d30800121805008d64012850901e4f80000117a86da8d0d229533ae20006e0d943d09022516a540323d8298100900f02a0090080583f8745128544929242c2943c8691aaa3ce18280017a9453958da36cd928d00a144959330e007c8e0e61701440a0cf20293d098055b40b09c85a07e140c083d0020f01d36d010bbc0a8b71ec064358720164640d821308d64882820061a004b75000080020f00f09c0f70c022eaf49d20f364ab5550380721989301d47c2440d1a11fc114680ac234124005ea51436cdba8e52e1d44a87f6f807c0292b4309b09980f0007103f8980017a9450db36ea394bad45acb78a7ab156641014aae254b482804b3f87f8810512ecbb54da0517e219388b62987947680701091c1d02c2720582404904c018278280a2d48a813112603d2c0a767206c2d000c1ca294bad45acb78a7ab156641014aae254b482804b3f87f88138b0fe314d484d4b2003072d65660a49504b20277492851148124288001320a0a0876006024a9a13,
0x100090c02804092bac0d883182179aeb59454249932520f6009431890d2000045ea1b610c07a063c24b866abd58a1143b89c0e01d96832c5f2ccd8a0060e600ca9a1300aa600492d06c8f81b8140c81340385a2485bc898ac552ab47187c200ad55a2b60e88700c8891ec14c0988706805808001074034140211be208428560100380f82b3a21a8400433080000203c092002f528a532a314729652a4a841a1c0346847f01310e16c71aad554058141a2000f39ecbd07e407c0b01f55c0a0d100e10a0f02b00810440404a4f53e51c3408342601424800c1ca29caa8c51ca589514f0860041d0433c4000283aa904b4c42b1400c1cc36000514aba4188204c01836073186434790430020f01d00d0ac020a60490502080060e514e554628e52c4a8a78741060c054b66482084f681f47c2450e04002e21c2d8160506880707f078158040d256e1103e84900183945395518a394b12a29e1d1578820983d829a1c0e80580800107403414000c1ca28283aa0e88a5ee2d30fe1d10e04c08837c7b0531a40881886c628018398430020f01d00d0ac0202a00901c688248870680584118400090c02804050adc3f800bd4a294ca8c51ca594885e4381d40d0383423f81583110e16c070211bed64d2282144365b59ed55c07c4c05e02833c282eb036204059193326041613908a3402482857a4e8005ea514e5636a8c51ca594894f12a2080b83e0d41084385b01c124d08fe1a41a04123e1229c45b2bd274adc0060e514e554628e52c53c4aad256207c8593114ca4c0f91c1cc2e12e03903a2fc430c022e5302482820202527a9f00084c02800c1ca294628e52c53d7d2fe604b495882c1044c4859bd0487dcb286a0841685325c3963e8e617d006dd4a3a9f0b80280d83c0a40244c000bd4e5636a8c51ca58a7ad42e0b696f0511025b181a02442278968503029c0f71d81b86a903b7962c6847f29320293d09a5c53e1700501b,
0x109003824b250017a9453676d2dbe22a8c5a40142f0070101685409c2c0880c7a374e80016b2d85bc4a947a9152e12d0084f072314d484d09e0506781d47c2440b1a201c53024828000a296912a09653d572030ac1a080847000a281545e5a453c8238655e07c0f82b3a21a80028a518fc94a94d090365b583e0560c4d08fe144af49d21c08005c692b710e16c0b02834403824800514b48822af0e853c2390101293d4f80028c71c712eb0360030745e5a44ac19a870901e4c187b004a10440251841a4da800010381468201a4ae4c43795640a8198f616e05577a4e1362c88fa3e1224ac998a737e03cb638c006dd54f9460a4024c2000486015acaeb04a30821a703dc0280d80b232124101a11fcab55505e0086d5ae88d02c0a02380001038169a8c08c0041d0100780342b008000a2969a8c12a4a8101a147602c318596e0124208843da1983e10056aad15b0800e80041d00d15e1181e056010150048206ba6100024300a010dab5911a000040e05a6a3049847108d983807625a0d91f037028104d0a3b0161845006e08ec5003073202025278004260144108504a308218490f84015aab456c2003a001074034578460081580435d0046d57581b000020702d30e824c281040cc6851d80b6b406c26864092104423660e01d8628ca000a29698930a080d5784d05a1c5139045ac11c2207d1042143f8d256e0030728a5a61d0283aa29e118dd04643a0c441085078158040540120884383408e0647b05302c1781400000d839453958dab4d460750403d85b8155de06435a4e1362c8a585a6b406d1403a02833c028030d0025ba8000403c03c2703dc3008babd27483cd92ad5540e01c81d47c244330720164642486a0346847f000c1ca2969a8c0ea2542f30340476511a082be9c0f727c33e141bcb16102324679812345b0d08fe52640527a134b8a7ca300a016464291cb1f40b09c9cc2fa1146801605015004984,
0x1016464d08fe02c0a02a34d0a4e1d5d90101293c2a8000b8268028970780803788d076124005eb07a01c0405a2d4705250010740343e2b91282745a23d6280188d88501c688e982d06c8f81b81619e0a00a07a11a8b01d81f5d606c24a1c0265015905106a0f4438330017ac280204b4870508381a408818ab72703cdb5ac40168ec2a86c6280188d8850020e80681f5d606c071a202c3f8d082010e0cc140490017ac2814f07a0041d01001a07d7581b01c16c0b028068124000509940cd0e0220626cc6004b084dac2a86c1e64e022ac50020e806b1400c46c4281f5d606c071a202c4e95e833050124005eb0a053d7c2f7040dac2104b1b22890e0220621302201259a40404a4f0aa0004d0051301bc3631400c46c428f60a6058080010740340faeb03608014000bd6140a7af85eec08198070101682e899240000953ab03e365b583e06a1545121c08005c6902206207c4682600c46c1e83f0a06040083a6da021759a4076114680ac234058141a201c1259c81b0b4adc005eb0a053d7c2f7604b4810007010168769e533c2fc4327116c0b09c84d3523141c81d47c245c50130be050679213501655700b232058141a201c1240028d25453d7c2f75a412d01aae03edfcdfa4755c07c04a4f6e002c8c807150270b022004c01824184000d658ea1510011cd08fe57a4e84385b07a0fc2818167206c2d0010780e9b680806684c028045228583d85e6ba0089f1c24a69a45287937060c128c20866d4228d01584680b02834403823020092000040e00568700d06a0260ac51211000a29462f8604bdd4b94d08ec08f68473423f9381ee55aaa83a81b0560846f83b6b24414102206215819a1300a21c2d8160506880704900183945395518b494704b40653c2403e3da11cd08fe02e348110310ac0980304f02833d4422b07a0fc281810020e9b680864e114680ac234ce40d85a10e16c0b028344adc4003c06684c02804,
0x11a8238440250045ac490b10400d40bada02a2dc7b01b0a0604059190584e42485a0141010e14807a0d1b99a11fc8f848a7116c07c1500012a5382189a0005ccd388f04e00157a8d5600a41e15828603c0483b6bc00c1582e04e00157ab62040a0180d52602a87e1526bc03c04a9804a0085d88e1a8d98380760060ac0202e04e0ec969150c03d03e100574ad15b0175b40545b8f6036140c080b2320b09c8490b40282021c2900f41a3733423f91f0914e22d80f82a27c68c1a80012a539478201340009613211e09c002af51eac8148040c0dc41a8304381c559020008dccd08fe47c245388b603e0a80009529cc141a0670a20d40014e0ea0a84382a000bd80f81f014001d5833066118004ca054bac0d8460004ac050b95fc0140b8515600f80500b232058141a201c0a97781b0420fc0185c0560b8139c71c410dbc83c62c0d0248000a2118152b007c028059195de06c1083f0061701582e04e3481103138e3881e0870b6058141a201c10c24ab7000144a783406821c2381608c0a0000515a610c208231a4add0e01a0706851d80b01406d849340a80fc0185c056ac40b046050014248130be26c5903c08600028ad35ee11cd0a3b0161041180a036dd40483b17c1b40a06207a4d02a03f00617015ab1092871578db06a3d04d8b212ade41e07162c3d82981608c0a01000400014569af729c10d579d912a88d0415f33eac01536307c140c08451a00b09cb7962c10cb2adb06a5c8029791362c80185c056dd40483b01406c0591917c1b40a0cf078124000515a62542310300a17cde83d0487dc2d03b000801571703b853c21acd0120ec0039407e93c1d809000e1c138270080d40029907c53c060350004141da8206a0014500500a030001df0000000600020e0240480c0000ac1582b004000040355d4008003700080101e800c1e0300603d0003840100207a000038201ec2dc0aaef0321ad2731606ae2c0501b,
0x10480342004901400157874562038692b70001d11414f0003f0251292ae430980d504a0085d88811c0d44d0002020ac1381207eafc060440980ed38aa800a0b10601b0b49741d04601a164318231983495b8404a00541f00e01407c1004943812c2102d03c001578745f00bc038080141685409c0ee968248404ba0e81002302eac9108840823b8258af07a014230000e8be15894e05a1f15aab456c0a8e98002a053838a1e44c5191401704a0085d88811c15c490b10c031c1005805a0d91f0370280bc2481f15e0f40281706a001578745f0ac00f0f36d60ec9c35b0360282686408008c20a5a0922bc1e80503c05c10046000abc3a2f8560b581780405e2c4490250042ec4408e0ae0d42303304000c0903f3b6005590ee0961f11084156aad15b05803e2bc1e8050560b81380055e1d17c14e5ac8a00f07e07c3f40a9d318c0380015029c1c4a34b4002d6c0d80a03c0e8073664820ec268640281881e82808008c20a5a0920150e04c0880481f8030560041702702a3495b82008c001578745f0ac0a781747c0dc02814092230178460660800f804162248128021762204703c06a00157ab029e0a40080108c0e80b800098100618160007fc1a10d02c000fe8241e4058001fb01a0341982000012c0b88508c0cc100009040587b017000c100a81502c124002e001c03808049000b481005300a0026c0175560140040002c688028007e40400b0100500004900502e0142001f4380906902056e10c000950200041d01008c0341980012ab4c02b6b08412cd08fe0760146c8a257a4e82180012a1c4120d80be0a06902056e10d8501b08c0d40a0cf0040b09c8490660004aaae00a0552683e61406c2301419e008161390666f41e8243ee5c8029795b61685b8f60321ad2703104407c000030d00adba8090760e00d1a11fc0e40ea3e1227e4b382a0ce0d42480012a1d4102410605487e0aa5d20f07a07c200ae95a2b6,
0x41600200212400000550014000007f6004bd8010800016d0024e2008004d20005d80000800122800b7102a0040180406a0017f0025d200802035000a48002cc040328ba808080000300030021240028f0081f81f003000f74001400080180000029800c5a00703e00c003ce0003d00000900129c03ab2002000a88042cc030148070080180500044c0245783d00a018008000e000c150060001d400a1c02617c0001f00634800ab700053c031a147602c208236b606c050071381dc2025a092014100460008a4388030340e1858280141181a84e032054d0a3b00a02c0304900053c3a8010725e83800f0120ed029433bc2fc432715500b10601b0b49741d04601a01c100030020ac1083f09c0640a81d47c0dc028141945d45889204a0085d88811c544318350101002480029e1d56a006628018038160008000406c0000580020300e044000100005cc0203204e0000002d0020c41101f054004002af0006b44f00b476014d08490008705083801c0101780055e1d0009660180a49727f1e64e0200186d60381da654b42bc1e8050021240500055e1d0a700457ab142287715001c0400a0b48a00a03747c070200cd25cdac0703b02e400e98045649741d0200168ecd082f0921185783d00a0015787429c8a00083c0d46b53c80e0060481f9db00205c801d315e0f4022b24ba0e81000b476014d082f0921181582e04e0015787429c8a17d01c00e0200505a2d47040d8002a0489141470080c12f9301aa54832a715500b10605a4ba0e80212d06c2bc1e9660180a40e0006ec8f81b8141945d45889204a0085d88811c4d80d8460400d4130060b218c05a3b00a68417834]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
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
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126296__k9.Helpers

theorem PEqualNP.Outside.V_meta_126296__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374948167465623569 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374948167465623569 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126296__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126296__k9.Helpers.lower_0⟩
