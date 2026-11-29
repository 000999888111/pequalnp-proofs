import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70845__k7.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (16755818338319900672 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (3934300800 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (59560 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [9, 11]⟩], 12⟩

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
0x12880019080d0000500000000025c001eb000000f500031e000001e9000000001e80a4c804b0004d8c7c0000000036c0031e08e0006d26b2860000000000041815b1d03e0013500020a0000000000019c0018e000000000004d20000018d638000c60002840000000000000000000636000000004d099d8d0000004101531905e000001e74cc000000850005040e26502c990f30513ca000001400a0000c580000098c0000000025400262024c6008846206000000000002fc1731727e0000000062c0000000014e0658a829000000000004c2000000be17a790371e314c25052893000c50000d900000000000000001898004c0211890000002480000000078988800000000000000000008118a27c0f98830f000c380025f61a784f025e4ba0000025c122c305230b09e000000004b6c2800189000c258400000000183a5a3109640000000000000000000000000000000000000027a0000008320200000000000c18801871fe20800000000000001df0001b582800000960ef0fe146198121dd3b800000000278618002571fa000003046061b07e25627676c40800604954ed03a1f66147d13a000c04001d9600951298004a4000ec2514a006c002ff000bf97ea4f0000017e0003ae240c224e0009357d98327293125800000000eb2fa0ca000000000007557c8001780000024a3a8be0c1000000000000005ee000002f63a6bd4c08f91b0000002495e84e07c06b490bcc002f23a423cc02f148e744000bb0722e87baf00000017797f1ecbb89b80048c74122a440c8000002431ea35c6b136000bb5762eb39e000e71cd2fc114002ea39872d7480000072800000000725742424820006a8001e8900000000000007980047eb9c0023e000000000000000000017d0c68f4002e64784d5728005c8b8d1d97c5c4110169c82f6001709c71e44d00023a4724cc0f2e04705e8bc8f146e2000c00b0260400280701001001801,
0x16f2161bc37700000000000000dd80000052c001ba80000000000000000000630000000000000000000000000000000558003400000000000000000000068dd14a800000000000000000000020c00000000000000000000006e6000aa000416000000006e4000000000000000000000000000000000000000000ecdc505000000000000006e0000002940ae001b7800000db80036d0000003a8006d800000000526dad49000000da813369522001b43676cc0000000018aa4147800000000000006ca000000696c8d8c0000000000000000000000438006c4001b0b6051ca354628b000a29afb5e00082544a0840e000898335103840000000054c0000040c001ae8006b80000000015467c6235b50e81400000000000892046b4d64003580000002b19e152d5ccea862a4d5800151000a140019c6aa00000000222d5101800404d4ca828400000000000000000000000000002419b29ed48a714d4028000019a0e8530ff9993fc52da88001c0a0cfe8000007f0fda820007e8180df0e644087998294000871f9292a04002802900000005518651cfc3504fe7dc8680010c3088634f1341a039054000d380034d698d2da527e4fa14d3e3496907d8003474f600000346000000a334532e7d4000000000013d0004f2000000001bc000cb000000000003446867d000000684001a08006800000000000000000000000000000002169e19f9f34ee0000027632acf80033d000000f900067800000000000cec6e9f1328000000004ea0019d000672000001930000000033800000038a74214424f8273000cdd9b335668ccd99000000cc400330000cbc002720e037138a70000cb996b2c000000378003de0000026f000000000003240000000000000000000000000000a81320000032b0004200000065441c0000000026060b29000000f732828ac9c0026e64cc94c88003207b4f626d00030000000648c8c0000000000191000,
0x1000000000007980003e8000003a4b70d0000000310000006e8000000001f0190002460000009d2445b4000000c2000000e80000000003703a00059000000484b61b90000000009c0000009011f11a0000000006cf2c0008c0f6b18000003700000000058a8a1e53c9000b11e400036ef1d618000861a800000000f1800227000b080000078a0016091e16226de200044c000003c3000b01e116b44af04db000780108260cf0000000022477e0008ea23444000003be57e0000016a57c884002bd0000000000000000000000000ef4000000002c0300e70000015e3bc000471dd9b577417c3d3b9000001dc0e619c5a5dba20368ed8000415765a1da8310bc0000000057422c66ab900087dda1670008781a85d236eccd9bb20b8000d908a570adcb304b43a00000000000ad9d8800000469d80001caad5d78000f20b10e000000eb800000000eb5d63ab75486c001b11c86c0001652c8000003a9000868002192c6ad1d42b300046466118000000003a774c001d28e34300000000022e000003a4564e8c003a27420000000000000000000000e80d7ab1000588659ae560abcb0aae35a85dcfa1673c58057b9d22c854002ad194e71cda141926b1561ab73457c000ae0b600155aaa732aa4af3980006a9541a90000015395d54ce5d098000b4225cb088000000000c8000000d40002b8848d380000056dcab940000000039372410108aa500000000000722e41c7aa471c3880003f71ae300000034c00000000716001c5389710e1c001150001e056aa3000a880000070c000001a5542000002a0420000001a40000000000000000000000000000000000000014fb850001dc2529e0000014eb8400000000000000450d1b832b4000001590000000000018ea700029b704a69c08ac2b0a64ab9a270083cab0006fedf94c20e6faa5d06820000df0000000920941d8006f6000aa859000000d08006f40000000000000000000,
0x1000000e30d4000000000000000000042500000212000000000000000000000000000000000000000000000b900000000000000000004230000016e422000000000008420000000084107e0f00083a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b64c400000000000000000000000000000000000000000000000000000016d130000000000000000000000000000000000000000000000000000000017000000000000000000000000000041c00106e0d4190000011a8000001fd6cc18468714978000007111992e38634c968000004b06903d09c0f00000082e0016c4160000016b9c23830560a17800000000000000000000000fc2de09c128230420780081c00206c0c8160000040a8130200040780d0140040480600201000000000000000000000017709a700bb1bf4648c51822f37c8ba00a2d800ffd6b2d57fcb51febfc00000000000000001fdad37f4b49fc9757f0fdd689742e64ac7712a25200000000000000942d059eb39fb2cd5982d8938287ea6f5fa01a7e603c0abf211c08c5a9727e2b2c13bf07defb8000007dafb1f5bea000001f481700c0280000e1440240100c000000113e8000f9c00000000001f3000000000000007ca00000000000f9000000000000000007c600000000000f8800000000000003e17c0001ef800000f7800000000000003dd000000000007b800000000000000003db00000000000000f6800000000001ecbd8000000003d77acf5400000000f51e9800000001e92ca000f44003d0142000000000000000017179e4980000024a0000000016808516000000b2400000000f38768003780000012479a8ac00000140000001700000000009f070000760000002cc7589e00000000000000001150ea59000000000376000000d12deb1c0000045200000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000216c2c5bf0ac00000000000000000000000000000000000000000000000000000000000000000000000000000992de854000000000000000000000000214c2800109c000000000000000000000000000000000000001e08d877800000000000000000016ec2600000000000000000000000000000000000000000000]

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_Sw : List Nat := [
0x14e49d13b2782f2550031272f25e07803a0008d80080b2a863c1c80035fc7908c7b2ee700019c437859c7ea9b086250303d25789654fa3e00cb5883329382510f69c03209b4c61ba7ae1f616b660006bc872112ee0251b23e53e9655e006002b58e09c000002caa18f014cd4ef21f6686150f3331f66c8adb6f0108d8298710ce2646c3c907203d6536c2ca3e8c20f9272128019bc588001bb8706f2dedbfb8772967571006002b3d713823827000000b2a87b00071e61ec5c0220a41883d9a806002b39660f15307000000b2a87ac0071e61ec4c0220a41acd14b81d00c00566acb24c000059544d80038f30f62201105b33014cd99ab34666001095346de1fd90976098d944c8670e214c00070afe5e5b61766ca1fd9088d01eb28110000e05b8b81722e89c93a2764f1c7d1b00f594fc4110261f46107c93909400cde2c446c001bb870729d4db507f64205046826410a2103a06001d4ece23646cf3c5b41282304207c0e85b051b2800564d99f5b650009fd90bea6ca000bdaca7d2d940006f378049e51bc0320393509f7b47086912c00eef8683717ae0d9b323679efd1f9bf204cb29b632170af48007876ca049e51bc8190260342d4ce8a1eb0d26424b1c280777c271b53d306cd95e9000f0eaadb60127946f205c0880b00e16a66450f589638500eef87436f7aa1edb63d4001e1d54b21140c84093ca37902a03c0480500616bde00eef914b727b02cdbabdd001e1d53b857cce14003c87bcf95c280078cf75f2385000f11ee3e370a001e1bdb7c4e14003c07b4f85c280077ef65f0385000ef5ec3dd70a001ddbd77b8e14003b87acf6dc280076ef55ed385000ed1ea3d970a001d9bd37aee14003b07a4f51c280075ef45e9385000eb564ac970a001d5bd07df0b4002b579efba16800362f29f6c2d00028ddf3e785a0031438579ef6164bca7d8f7ddf3e87a022050bde70a084132ca7e0f59eabd37a2003ddc2d,
0x10004398ab1965600c96227094a3d47316162f45b1b6262826d64b73528c7075bd96e08258c07c7aa70c093ca0fc8c9af92d51a709460d25164b14500777c22c433d02e0681ef36636e360f5822388765d88006ee5dc389a600c005762eb34c000d395b6de0211b1c0001c780430e6587ac030010860b0ab8a276ada4f59343443fddda936dc50030bd40880fc41bc76f0dd9901257ba70c093ca0fc8c896a8d384a306928b258a2803bbe116f40b81a07bcd98001c40167b011000b665dc3886a55cdedbcb8b706e5113806002350be049278ef0798ac120f000e81f0d6ecc019bc44e360adb6f0100038f3796f6e0dc5b942ee1a8029ec520984303d2386049e523225a7086912c0006b9532a8554ab1575b914a7ac0518f3d87ad3600042545d0880646e5e4bc00020c43a099ce0940e41d1ec014a5cbd0271e000cde2271b0844e700059602d2fb6f010001bb8706f2dedbe3927285df8f21020eb08019bc44e360d31ce0940e42c0f0000ddc383942ef4d4838034be0001d1eb0b00e42500337859c7ea5f016ca0003770e0dedbe177e3d04a0c8084148354b800702e00000068320228eb144be00cde2c24bee50221b21f6a5c0e8000e0de5c917720e0256580a010b3d672cd001c790810d57efd424179014021662cb001c790830e216a20d336f0100002417834e84575000e3cc399610946c699b7808000120781a74227380071e61ccb0839c000c49ce597d724cc52fac2286495eeae8720cbcf0a263d48adee00046c00405b8a65a9795f803378128e000f59455103207510821710a6136b245f0b17a24fc913d33186e9eb8bf140f795e0da13ef694f8840c2f512ca3e0fc250303d20fb0b5b300035eddf8f21158800cde2bf3c01287d0006ee1c1c617557800cde1b41fc128c20006ee1c1c017353e00cde1673b81287c8006ee1c1be1714b200cde1673b61289c8006ee1c1be16f47c1fd90976098d9400070,
0x10821556b2942300cdb3000ea44ecd65c664757dbeb81726c56b38395d03f4d980f5943441e04d076001beb154e89d93c2722f01c5729b34ae8c80037d6929f4bcae30fec84261bf2ea6f918b65826000d67525609f16b00272a31c0003aa951181e34359e019719c62ac8e8bd95900043989316012b382d8f95a603d651bd5a9084df365001d492393b6ec9f0ba27559a00d4b9bf6ca6f01810f0fec8400322714df53e1744f41b13b2744e4b30e1230006a5c2636529452ca63512926f018072000c6991310628c65bc37e714df4ba27b596c2cda80f5940f02683b000c89c51742f09d13b2720e2a5c060e40a40fc000762145840d0207ba01ddf0e90cc3885dbd800001a1724701148c9d9ad148d381ca8d0080156812a25209a0c000e3c41d0794248c8fd4601769ad31a5b4a6920012432dad0a2c791a431a97c0f000e3c01587108985300d5a8a058a684b87200c004938486f49a40e81f28c0038f00561c422c2d804f69b00300157ea200071e61c420832104d2a203707700c0046a0ac001c7802b0e2104199125f0066f02584e0943e400070714ddcb8a362a88c4df17537ed94000702f28c8aa10c068544fd8e533810407aca1461b06684e0962002e000714de0bb37e0e01b4e12880dc1dc030d4158240258333843c4aa81d03e0a0462c9000684960010440400a8317a804c093ca0fb0b5b3045038f48a10377b47a0763dc12c081ee80777c000bbb0e01028036b12358292daa2700c3505601e2f81249e05f0ea7007895503a07c1408c592000d092c0020880801c7a405418bd4026049e507d85ad993494206ef688209d7b2258103dd00eef80017701028036b12358292dadc73840186a0ac03c5f02482e19ef547895503a07c1408c592000d092c0020400e3d202a0c5ea013024f283ec2d6cc9a4a10377b44104ebd912c081ee80777c0038f008140c48d65b5b8f6fc521c000cb94161572686882203f,
0x10a49cc1696b7a2ca0150ea7b29c8048292daf542316f00e70ddf09e154f696b0266ee15c210e06cc0038f00885d48d95325078d7d3e5954f6e3035acb2d4cbc132b81f8310900ce09c0fc22030598b2c1716d03c3a81411e5926c8ed21f6080cc593d904a39c0832d7a4530731000ea3a1ea8aa2de365c432c014020838274d21b43d3d02686899511302a6e42b079102f50002ce0024f8b5bd1314485e980b01cca5ed3660000f0d58a16be9d1391740d81acb8b31008015758ba0706a86e02f1ea5740d0e40041e02927321aca02aa7201211c88800079d49afd82b156498a32ab0b6553eb2f04e028040c015601800abf05855c0071e01000c8420c420c55968f12aa4f8b5bd15140383687a7a03a9ec8e97b0000d58a100aca4020055a45d09c1620c845c0d02b004ac88c1950000f3a935f6acd6522b28004584f92184f00001e03a69cd6521a726284a09481702c9c975800079d49afb4648c91121273056069858ed004aa5543380000f3a935f68c50920a7202e9cc849083de9c80024861d52d9000f5943e82d886116f412c2be2a6341eb80777cc4895b186cc1341d800ea40f13935f4e86ac5227a0e2c7007aca3c08945509e7b43f95d8560f6f51b30000e25c0b71762f027d8901702c9cc849083de9c96780962c0143687a4a816c4308b7a001ddf0b30aeb0d893dd6cc003a903c6be6ac520712f2c60022421e83586a9350005118744762c01002bf72e6003a913a0785089e2435a001002ad0254003a913a2844f11fb14008015fb172001d489d13c2849058581702cfe968bf8001d492124407850d7580400a740eba502320080485a1723d975800ea4d258ab45620d7c1c2ec008919228ba07090d0901a05600864009001d49a4b45620d7c1c44d5d600cde0342340003847db02de1750033786d8210000e125acd39352803d6509014608c2e84e19c244348035ca7d93f34f0a857031b555c65787b1bc,
0x1001d4b8f10d27c0f12326400c004071c8396840c70ec7b8905201a51b20dded00777c1e836bd0000025878a435698803bbe242989e981c204f48000a434e98c03bbe1d29a1ec02012cf74000a4346794093ca08a071e91e81d8f7003bbe2841f616b66000290d61aa34c688f21424c047964a620da1e9e804f242f4c0030f35cd2c509c4460711b28004f6024bb9ce39c3c00010e8264b56b04606e67cb113813cf68038614c66d07f1942be00a12a92522f51df09c0e833436003378b71193667a6a3c04800ea44fc1e24769a9ecb98701a4049e5084280990969e51a401ddf0317a87900034d702c65560a05512e131812794210da0fe25aa48f28d252201ddf09c0e83343600337898d321fe332501b33d3062f50f23040000e89f83c69a9ecb98704faa3c093ca25adb5498d26c8a3d0f2566cc01ddf1423ca211dc8fe062f50f20002e76265c1aa3581ad31812794504b73d762a5ade8800344698d51ac35c284a10d9406444093ca0fb0b4231622700087188f1522681e8c5246f6d319422de2a9121df7b4141340e97b001c30bd477c0d81285d04600cde2eb6ccf480003a27e0f13d9730e09f65cb0412ad68548127941f6168511c623c01162270445e11df154279150c51600f5eda632840dded05012c081ee8070c2f51df09c0e8334363667a60001d13f0789ecb9a7d9721b57580777c3a03a8e6200f543d8560f2205b33d40005c6c58a40d6b80019bc198310903d10600bc128e700eef80e0117a4d980027d8fe1c0d68a4690b4975bf95a4003a903c286b3807aca38a34c2636504c2340027b2ec9f0b917427eb300115c0c60ac0d0000740f1a235f276a600115d1ea2b8350000740f1a334d27a9785aa98014020f6b2764cdf8030015c071899b7d00000f8f3133c016c1c9a601eb286899c078134a883b000c393b5924e45e0389c3008014988ef5b803d6504c6ca978f025d4b8f047a95d51ae4c01078,
0x13780c03902506cd985c0c1216131b28f04e4220230377b47901abd05d6be88101c7a4258103dd18c9a16c8014c81c02412d210b40bc82600027c04b4227c4e81e243e3c5e0578470fec8517a2e37a8b5b287519e0a5ea8035226f02e8a22f012096b6702206c18bd43c80d5e82eb5f44080e096040f74440052f2098128367a4d980009f012d089f13a69fc798a27a1e021c3801702cc2d8a0f0110010029ef000c3fa934969a509a113e2740f12224246e21c3801702c3b4948021102b83500061fd49a6b420789112113d3de4b967000013d48a1979004b5cf78ae0d40107810910e1c0bb80061e6a95734969a0e8a2342e3c9e8bb13a27c508bc00282c1685d0006920e9220382823c0032df46e5e4bc0f000104c9692d0020382406d000026571ab5d6bacf2060038f48f18931240004f8096852bd7d2623c40005200995e6ad75a411821fd908990ceb14430896ccf400009f4f41b404a744e55fd6e00f5941941185d04a0d9e90810f21583dbd41221a42b8b37bad980009f2f05d835a9225a004070484c47905e2633ca0d5e800013e025a1cae482c482683b00027cbc1764e49d038a3a6241343883b0a642d2b82506c1583d857166738263655241a04601854c649069325921d0b604f5587c4aca3a7a60cc4e82a19619002005032be9d427934a904230377b42e8d50dc022071e901a1c8148ad17d018081eebd96cc01c3094073c9d5c19347a8ef83d0bc10e1c1e8000012c3c1c9ad27cc5084a475261517506b0fec8517a2e37a8b5b2a5704a0d9e90560f6f502b8b37bad9948800622d144fb496f0df9c527a52403d652320ca08c2e8810f2244348033787080037d702e4dbc37e7141c0bb257624770ed92b4ae6cc128367a4d980009f6929e838a9100c71cbd000214438864184d000cde268000c4dbc37e6f4e283507051e4ec661c2000c4dbc37e6f4e283806d4d05d00b8165a0c2d8a00400ab68982ce,
0x1480001be01f03a3f4118006925e0b9cbae3c9ec0431562041cbcacb0b22f03d3d00184902b8421c0f74cc81b024f283e87c7ab0b40a9b90ac179ea1412dcf5cf32654c0478ff20344800cde1c20662c9ec86823eb243a09c7a6d9800490975c793d8082ec1c21732a88d48d8c3251425e00000b03e0742c12d6085b03a2570ac1edea057166f75e98cf0ea17c413d54543145803d7b60182182c2f27bcbc001150104a30340e41001180f59428c2704b100170128367a4d98019bc5248c80009f693c793d9760e0e29bc28d004a344c0041a40f0872df2be650899075f45180500812e3005587204e1181bbda09e0a428acf012c800b31646c014779312240307004c6ca0980d8317a8049e507d85ad980983f0880001226c040f7535b1e4ca794913d300027da4f1e4f65d8ba5802dc5ce5b5859753180410820ec39820041ee2e4642472c0001a494469a500a103d46c0086488e0b40e00200504cb7d1b2720b222000349e3cc418a90788c835a6b596bed29a735a280509233425f4008650d715c1a80003a69ad381e13d5be05c0b02632c6c13b1610041649a8880560691a000693c798831520e835afb4e6b4509233424844ed1b00a01025c600ab000450560f316a4980071e644c54041093de0e90880825a97ce397a000450ab800e3cc898a8088305e5342384728346300021cc89883150125e002005142220970f41aa164bc00013e025a113e2743c10b06a008014ba0022becf51b84825a044bc8a11103c00d8317a87901abd05d6be88101c7a4258103dd00027c04b4227c4e81e17801eb285184b066274150cb0c8008569937b22082f87519e0a53904606ef69ea8fc1982e08688a1886e016a5e0360c5ea3d16cc00cde2920448c9488113c80d5e82eb5f44080e3d212c081ee88d5a0284441712f00004f8096844f89d03c4863c007aca0ca08c20236066274150cb0c800856993022f644480347473829871,
0x17b29c91b01100a3bc988c2030131b280904c0a4230377b406c093ca0fa1821682803e230340344d84c80e95519e1d42f8827aa1201d2110104b4390400066f02e82304a0d964845204071e9050062258103dd5763f82b07b7a8d9800173e3c9ec0289f2ae0086488e09e5b03a0cd0d8f4c2d038008b7d4c00946c0140d8317a83bc9899a0525380c08c0d00d0019bc524131b286b3ee4e9b32c9018081ee811038f4803bbe2ae0f41e27e1860f86d9e405c1d8539e63ca1f1ea8002e72eba927b62a016c0a0f31e3480201702cca01509d7b29c8230377b4c2d8a298018081eeadf0120a51b011038f48028ef2623080c08c5920980d8317a8701bf9332aa1a01a0330822a03b86e0ea17c41003378a4803bbe2ae0f53603a31e4b5201443da30c1f06f098d947e8236cc1f1ea83c21c37800173975c793d80862a015089df0066f01a06823eb244d0c5246f6db30009261c2c0d9714255d200000165e05a8f10005ce5d71e4f60218a9062aa0b14d09700c00493a690748440412d00002cbc000e3c0218a9062103c40183c21c378de16940468cc89531a0f5c4d0c307c1bc1e8c5246f6c03bbe2ae5214b26d01477c1d2110104b4f79551e23bc9899a052790171e63ca1f1ea94e0921882636504c498993660005ce5d71e4f60218a805418425200030789fcde0411500cc593d913430c1f0db07a31491bdb00eef8ab94852cc95b30002e6293a927b62a01587414646c4cd6b4e280509079df5d8a60020d25beaa13a273650030103dd05427419841150f6539236022071e90050360c5ea2b008c0dded02d370310450030789fcde292098d949da804acd99e88002e7d493db1561cc8ec19ad69c500a131013e55c0500812e300558b524c0180084305855c0071e010c54830032f0a35dfb565428fd8521d3ee4e8019bc52401c3e3d577c5e0ef83c21c3781f84462c0141305825a26089907712cac0500812e30055827,
0x15783684fbda53e21030bd44b28f85e87e128181e90127944c4690a5126290490357a000052b4c0784ec8119e2c860c0100956a94d44ae217a2984dac917c2c5e893f244f4cc61ba7ae2fc503de78679cddbdb0061f8de2ba3f24084a0607a4b5806af51ae2da168127944c4690a5126290490357a00005283c27a3f40300157e0b14d8fd2ce7059a1855727e0d497e6663ed0e8c24249100000b1fc40c3e3d520a3adec85825a0e4d8803378594608c71ac0090a8f75ac284d60b685ab085309b5922f858bd1286495ee8bf140f796202201eb29192bc1b427ded29f108185ea25947c2f43f0940c0f48093ca262348528931482481abd0000295a603c27e5000300157e72551989580678b21833ce6eded9ca548785131ea456f700000b1fc40c3e3d520a3adec85825a0e4d8803378594608c71aa008af0b95ac285558b685ab085309b5922f858bd1286495ee8bf140f796202201eb29192bc1b427ded29f108185ea25947c2f43f0940c0f48093ca262348528931482481abd00002941e34827a408020f41ac31cf18357a060d2696463e6eded802012409308607a450030bd463a27ded00559c0656c00014a6b4988043043dd0aa4b49486400348698d60a21420724081c83a4220209684a3d80880037b6eede5c1b8b7285dc028fe00105c0595b6de02007322140f782c12d3c40d5e800014a6ac6925f0748440412d1e62b0791a4508d50542850783f800173e3c9ec0289653e2f4420617a8049e50d2012c5802b2002c098f103a422020968357a09a84fbda4ce9998ca287ac01ddf0962ae000b9f1e4f6014380fe3c6b3d6c0357a00001d446a94294d68d204e120051062b07f0b40980ec9a41d2110104b43104929c398410751d0f543783e1862681e8c5246f6c019bc19a1b03a09c7a6d9800173e3c9ec02870142258690044bca613982d3703104514841c511e8b280180a84e8330822a03b9ee01477cc7827,
0x100c0056d2d968c638763dc68ab456b80e03a07c1408c0d00d02a1a848600c3e01003814c388671322142c8d53780c0178c8172b58cf963496279ed02506cf49b32c900eef9949e41fa18025000ea40f49e8053581f519ae50000f58ab7d4e49d13b2780e21f01d2110100013100b01c049e501108a071e90603d03b1ee0071faef8e203509416096800690d2d878614c63f4001a70c07947e8003461283e8fd85ad98001af06a028042c466a7790f93f244f4d9a18543cccc110390943ecd9003378ee8cc9255acda85b42d1fc2f858bd114c26d649030f8f54828eb7b22fc503de01eb29192bc1b427ded29f108185ea25947c2f43f0940c0f48093ca262348528931482481abd00002947e84a0721609680025c02cb88fe17c2c5e88a6136b248187c7aa41475bd917e281ef0033786d182af3008014509ac26e3f4352ad20455c07aca464af06d09f7b4a7d2ca3e17a1f84a0607a421030bd4024f28988d214a24c5209206af40000a56984940187e378f18893af03450c92bdd76430953ad601a4d8318b685a2984dac9024f28988d214a24c5209206af40000a507a4ec810030fc6f15d1f93560e04a0607a4ed94139c5ac0357908e16d0b49f9227a6049e51311a4294498a41240d5e800014a0f49f8fd014021623353bcedd412133a2cd0c2ab93f06a57733316805c0b1745a0c2d8a0393623ed0e8c242473c019bc2ca304638f4004ad4ec00400ab38a00fd204a257113f244f4cc61ba7aeb58509ac16d0b47f0be162f445309b59240c3e3d520a3adec8bf140f7807aca464af06d09f7b4a7c420617a89651f0bd0fc250303d2024f28988d214a24c5209206af40000a56980f0ab806002afce4aa3312b00cf16449a79cddbdb394a90f0a263d48adee0000163f88187c7aa41475bd90b04b41c9b10066f0b28c118e4d40121548eb58509ac16d0b5610a6136b245f0b17a250c92bdd17e281ef2c404403d65232,
0x11321f4f584825a19c4285926ad790e2525ac211552ed3c83f43f0600947d60a821048184640f622abc00075207a5089d89f46624c0f0ea0662c9ec8033782244308b7a0d980003d3575fd392744ec9e0350a113601c7ebbe240a39e8836520f4800347690ac44200a01025c600ab468d08c68e97b0d041397801c040738250600bc3fb216ba82103a067a4001948071faef8b81a0790d99ef0002844ed1fb4800c020d5b2d0d69dace07d01eb28513170ca08c2e8fc5704355517e188481e88033782244308b7a02017509303c3a8f20600940cc593d95c6094739ab07014c388671322142c8d60a8b59051165ee341eb86823eb24038fd77c0704207d350911d02f67a4d980075207a4fc4a2971a20019138a2f09c93a2764f01c4498071faef88f018592f2d8d3d6000d15a81ad0fa7bc0f28a0748440412d000b70a580b2580040701506204c103dd13a0cc2085574ebe5ecac7416470a83a65f000d728710ce264298850b23597182506cf48d5838378178399601eeb59ba21b5f8f35ee0560f6f51b33d800eef83e8103c83f43004a001d481e93f96a6b04200f5948cc95b4e0da3444c83c0ce1343883b0a600cde08910a218210322329416b3610b23584585724804c1f8441e27bc0f0ea7b20017587a7a002c07329284128300357bad980075207a4fcd63151421f52d9b50662c9ec9c30ce675598640a600cde08910a1646a886116f402103223293d6b20a22c604683d70ae49003bbe04004c1f8442f0038080000904b41206122a5fc3e9e41fa044640b9108180253dd6cc003a903d27a2492d9b50662c9ec9c30c219cceab30c814c019bc1122142c8d510c22de803005eb583f0c8172454bfa0a22c604683d704a39c038fd77c071e9366001d481e93d968210038fd77c48427bd3038045e9000690d2cd687e16a12096861014020c89a3316b18a9969220458c0bd720c560c516c0e83946f9152fef4cc820c,
0x110246c2b07b0066f0180915281f01283629265c178c83a00400e3d23fa1ccb024802a0c5ea3582220c88ca510260816b00d33e58d260d906e279ed057166f7403bbe2da0b97a1ae0c2210f20fd0c0129eab660005101e9ac0fa248ff94f2204592498b2dcf5ca68475ac035048e87aa01ddf0371b2930b187d1087907e860094f680014407a6b1a78610b81ac07aca2ecd94328230800bc641d010246c399604901583d8915280c88ca510ae2cc3408c05007c0e8f10c41240012e708749cf92c0025c40a8317a804c103dd59200c3e0100380941b3d26b68150dafe31c3b1ee0843785a85509e7b401ddf0923c83f43004a3fed5c8894d08eb58068616cc000a203d358d3dac07d0ae1a4419240260fc221780fa03d6530156c218459874404408b2493165b8a98d07ae1b0b40df22abc4c51210e8271e9ae01fa2008d0543509141411e0d047d6489b0ce2142cb160da1e9e800025c2100580e652f75b30002880f4d5a7db169c93a2781422481285d14439c083d26cc000d58a10d65dd8a07d0081f44a09213e0340014407a508420071faef8742097aa278cfbda000d3dac2b10c201c7ebbe138dac8a9d17a65c1bca1c3b0b58309ae30058cc10847bc003a903d2821f43e8850b23d02a1a839e444191193ae8150dafd3fe11ca520433cea8eb198332ab49b9e41fa184d71802c66083004a0000f4a0a7d10801c7ebbe2da0a5ea83708cf680034f6b06b4309274d21b4030015cee1c6c96f1545a9ed1ca71c63964295582f702203f0264902b842136d99ee8005d61e9e800b01cca4038fd77c1840003daff606ca59ab3162d392744ec9e0d587d1e20740f8281181a01a2c90c4124170cf0ea2bdea8005b880c6c8370061f0128363785a85509e7b4d980592c0020380801c7a405418bd4026081ee80007b5fec0d94b169c93a2764f06ac4f8610140220da8c46809c78810038f485ba7c026081ee80777c26c29871,
0x10002865d8cf19ef540009f9776fc759b97a800050dbc9701ec3dbd40016f04f831062f50004b813e2704e3d3000286dd8e7242f4c000a196e368b63d300027eddcb71b239de90001436e25a03606cf48005b813e0700e3d20012d04f8d6240f44000a1b6e354b5bd1000286598d2370f440009fb6f2cc6411f59200050db518a479648001432c44608c5920004fdb596222c45bd0000286d987a0f4f40000a195e31162bd000027ed9caf09012096800012c381d03a25a00187d1600a1602c12d000c3c018bf340d9800394ba215c2bb66000e4ae78be52ad9800390b9a2f462b66001729c78aa154d980038cb920cc19b66001719c58b6416d98005c47122c4a9b66001709c38750ead98005be7061582b366000e02de8740e8d980037fb7409412b66000df2dc8a6188d98005b66f61a0343660016d1bc88610cd98005b26ee1fc3fb210009d13d2764e49e13e012024f281a860094000d21a83546b00780f594000bb1782e85c8b717000e01c7ebbe000278500030066f00006c0d41c0520910d203d65175458b55b2ae02983f4018a4378394fd8002ecde1bf3934e49d13b8a501eb28baa2c6ca4e8b304d076000bb3784e49d13b87114803d6525a0cc3a511a0b452f60110d10787f42683b51e6841086823eb243a09c7a6310903d10662c9ec85e0e6158dc81b2841283000e06af51b3000e3e285a62724e89e13e8a035e6580b8162e65c89500d11e0083e21a19223849000288919a535a2784e84f81702c6548b8643e46b4012b219435c7687c2520340014448cd19a735627a26cba01702cb4185b14008b380687c0005112313a27c4f0492ce01a1f0020f41ac3549a80028911c4203a4220200000b0b04b40030f011c782c8000160e9088080b04b5210591781e9e80071faef9e7323438c003092e2e2f783e8840005101e87c00069cadb6f010160969eb0000238f32c0c203d651766ca4f02f87519e19411840,
0x16f4df9c9b486fa9c8b8985148170400691220ec003787269c8b78fd83c308860072b64b491921001d48bb34427690d39860838309cb33721801c1115b25a48c9086017c2cc0602b0345d80715f678003a971f1424ec1ba4114001c1116325c4901db084462c4748a411451c340d50bc528500740f606cbb00e001c7c50b936989c8300072cec456183c076134521694021d48105e3301805282210c314128e70e81ec0d97601c0038f8a1726d3139274140048468a0001c7c50b4c4e49d13b2780c09887e80061e6ac0484a3c83f43004a0006b0d50353880d40030f142d2ca11420941801a8001426a8d61765c03f40058b0d65c4baad21fa0013e87035ad223f9746383f4007520786adafa724f49d0389706303f400752078d7cd58712f25bd138fd000c38045b51401b4d63122ee5b8e00fd001c78040a0b7e6b2dadc76245b606c2d000abcd696c4640013e8702f2130263650009ecbc96b37ed94002792f259cbab650009dcbc96537cd94002752f258d18b650009ccbc95b460d94000702ee9ecaba2f6ca0013c9772a68b9b28004ee5dca19bd6ca0013a9772808b5b28004e65dc9fc006ca000381754f24d5163650009dcba9317fed94002752ea4b9ff3650009ccba92d5aad94002770e05cc92ad46ca0013a973248ff5b28004e65cc91ad36ca000381714ea489fe3650009ccb89217f6d94000704e65bc901707bc002e809f23e491ee80014332ae70b3166f74005ce13e080103dd0013284f91e590f70000a1b99320760ec7b80026409f23248ded80014372c8b3cc7b600050cc722a8a9ed80013f31ee59112def68000a19897204f09e7b4002e409f06e0dded00098827c590b27b200050dc71d43a9ec80014330c4e89d7b20004fcc3b8e41514bd8000286e28e91d2f60000a198240d63bd800027e60dc51a0341eb80014370c8116e7ae00050cbf1fcb19eb80013f2fee18e81d0f54000a1b7e3d0b6bd5,
0x106e3185105d14c07052291022358bb96c06a000a171e0126a92309f0d89e8500f021866c8e0540685c45301c0c03193412f0024c1670806065982e0861160614c1884442c4680661c42ec0107c0120341581a31c0440d8a0018478078501381146b04a0b263c0014461e9184f86d30a08c2007200e55c0037d0da5c18a16e2f01c0ba27b2e2048a01432ee5b01a800285c78d52464e49e13e27a1e05dcb61481144ecab13300c0049812f16e5c4088cc0d03201680f0a0270228d6094164c7ace01a1f00014461e9184f86d68e2800b816212421678091083c07b86a1da1f09480d140000a200948c27da4b472745c5cc33902e058b99722540083e00901a6a4bf0920005112334968e4e89e0a00085c4770d3170334c701b138a600480d0f8060458860b8200039851401805a0a45248c8112910223584680c23c00cc603501c000a230fe3e63cd51f002e0596830b628b38068020b40e04925e5521f00014448cd25a6b5f274d18c70020126c0fa0512222a85813d4309e1398cd0244b89892d26aef55e9876501f00c80c23c0a8828b609628c230b20005112327a35a27c3697530a1a06402d114434001ad13e1b53eb4719a218458180681514c00c23c27c278d904a144888aa1600f56f80903206c4e0291d61582f8820f8048921257703343612321e100118a6038000a22464f46b44f86d2e62813982d1901a0660fc6500308f02a20a2d82584e4e41f0048190523ac2b05f20011859000288918d689f0da5c4302234b42c474a3200e6103a9021f23f4c287f0f4218628681aa094738be1660314c0a606c044569930c00880b8163e685c5d866206280012142b818c0c08c2501f00689f2841448a89b1680b46902919e0a84e97601c000a230fe3e284c60a457a61c2e8650b63e80037670cdf4ba9841483343605d04616cc20006ecdf9be9731f243c180a4198048468a5044488ba05b1f20d4070fc001c7dbb378,
0x1ea491d3d1782ec9f13a1411108dc0dace01a0e02d0110340ac0611e01e1404e0451ac1282c98f0042204387c212420380a00005118789f6842c91b8111ac06c4e2ce270588230b20340ac0611e06a1280100901a21d20859044120019740fe5dc3e1092101c050000288c3d3d1771e03c0008350940083e00901a21c380a010aad8091402864fca995a1061a45f0200065d0522b73b24ac2c82200051187a7a2eedd8bb9d956e7085b0ea04a39cc61330fe1e80c08c01e4104e9411fc1b46208618a000a230f4f4284ba007256c092a93a27216ced1660009e9bb3446f01c4998074644b491920242048c387f0f45dcc29332e80042c98f0041f10a14210e1c0500bc01e4104e9411fc1b4620a400051187a7a1421b03818c008b383e0ee1a62e0039632484896680d25c000a22476ec1c0bb27c4ea61c0396726a0f44d28615445983a213362c47484e19c6705b0ea0002843806b2ec9e4c280459c1f0770d3170b6c068072ca4c492975298000a22470e01acbb27c4ee5dc5303005e0d8088ad1b8319341cc39a568290782e20008700935a91c508370d69f4ba0be0840c85980c0006b45086b4fad78b88b30181e0290be0d220cad0f0024500a193f2a60008700935a91d3d0a106e1c0359772665d0568dc18c9a09d956266018e69cc2fa0008700935a91c1b8702ee9f6170f00840c8091402864fca9a8f2ac4cc430c504a39c340d516c3a8959776c01e8b61592f6a791e20f47a0180093025e2dc5f0b3018a600481811827ca105122a26c168d205233c1509d2ec00c7804a0b263d6700d0f8000a230f48c280038d129a0f1a904d29e290b4875204280b59ce3f85387e88618aa0d0100061e02450b17636c7dc9a7b2d801cc3a200ea4083616804a39cba8001425e0bb587b1763cb706b1402914923a2d6738298712162816700d0f81282c98f30a000a230f48c27c78268476a707f8790e80c4009c834ac3112033,
0x1030230001441426b4bc06c4e49d13d83748e1c0380b30181e0290be084380000a135a9ec1ba470d6ca83685207e0001d0244d82d1750800f0030598be1fa2186280061c284d6a724f60dd23870b0b0b88416f0ce2008d26c10c31403957146258468000740915084e19c2a05b0ea000c38509784f61c035d8584c42191853844674038a319c2a05b0ea2aa5d4a700459c0643e1d51f06b4850490c40000597805233c321171ba7bc788b40742201509d000510509ad2f09ec1ba472ec1ad8a9060943c4108240745e8e380061cc560c04613c1190c2790665a9ac9a539029049b861a89a05900118c120e70890fe1e80107c012034438701402f062176094164c78b61d400c3696b0a61c4338992164240014461e221661ce1820f0338d11322904490b0fe1e960b5c2122f4761e97589e9081cb008b38e9ba268083d7331b1fc3d5cba742ac718168d20041f00480d10e1c0500bc1885d82505931e2200186d0005118790b16401cb59840ea4087c87f0f40947383b09a2901807214c0d8088ad1b8000d6a474f65d9392741421b01bb140901fc242411642244296b39c164c78530e242c84800288c3c4f86d2d8564bda9e47883d1e8060028e51c13241a6495286300421c380bc140164c78be1660314c2142841f00c08c01e4104e9411fc1b4621090005118793b14222052292474000bc1764e49d03609f10a13d561f12b25ec031cd3985f4ad0521c80686c82514a2f8100122180d04308b030a600611e336470588d00cc3885d80459c220c39080022800d89c3d2464778020f8024068c71082144487f090904590a45248c8782910223580197406a1282c98f00051187a7a212a4c1a84a18c9a0032e94209e9d6a4e476b914e19442c1a80030f21c02523b4d6ba0e49f13d2104f4580aa2221447188f00e3e4128d909e324470a603834ce2800ea46b44f9782ec1b41cb764f84fc7781284f09a140071de3b91a800,
0x108c7bc5a0900962d8750870741ac2e08618a001870a135a0dc369774fa91c4c80a01025c600ab65ce3d883c540a2f4761e97569380000b03e0743585c10c314138f13de0884804b16c3a8438020f80240a0cb0c826c168d205233c1509d074220001441426b4369774fa4f4498a60800bc510360222b46e0001426b41b86d2ee9f523b1410e07c0e8060860b0f78210000e88a12c5c21180030e620c898cb2b62a1c02d93924001c9f92d246484003762f09cc3681702d0820fc1d14801c971242444a03e01913e13c6d05122a26cc39330942203f87a030230430c5280674a882d1a40a46782a13a000a20a135a5e0362750ce02804191346808a79062b07f0fd0b54d865cc820c28c7d80003a04878046a8028e001872754f6128250700241c45f0b301821cb88a45301b4338020f80240c853030230168d209e36833103090220001441426b4bc06c4e49d0449852a6000508700d69e4438a5286218628251ce00050a724e8e4d3b87100e50cc31250241c0010cb0c826c148cf054274cc0b80e6178408790e81ec0da5e0120643e02d1a429024088000510509ad2f01b13927427a19c022ce1740e02d0671481c04f85122a120440020f80240c853030230168d209e36833103000510509ad2f01b1392742744f03681221c43c1783014c0d8088001426b5392740d69e9a4067008b380687c3a8238648f52ba2ec71000288d11a334a6a80e42981702c7cd0b8bb0cc40c0115c0c706a0c80a0101b8f70770a63794ca6847e0000583f088380210be1660314c0090302301383a1100180093025e2dd6708d2501f00c89f09e368289151360b46902919e0a84e800288284d69784e41c035a7b48c128038391f416c3f87a4b0af83a9020761340030e1425e1392740e2122120070ce011670190f87510bb430cc40d660c24d84c86f096310885421a41e42c47486354a6480f81d0000e84400b1680fc2204a09055c368a4,
0x11141a06a84715e1587a0550822d8752980120343e054068218628a40d20c94a08317c2cc0989305c33c0f09d12a4540003a048ca4bb067024500ab85b0722203f87a2864fca98a0000510508360045787b02b0342646f9680d82a44d03d1544596f87308e3984100730c2043c8561e80c8090712941783a07b02a44c83b2d0429b9500f21120fcc69030200d8530441fa380210be16604c4982e19e0784e89522a0001d024652614521c216c3a8128e710e218628281185d83386d090b3d5589e640058068881081f03f87a000510509761401487201a5f4865252ec5300c8e786313237cb406c1522681e8aa22cb7c3985e08e3984100730c1e43a07b02a44c83b2d0429b9500f21120fcc69030200d8ee3b43f21587a2d66d0298220fd1c01085f0b302624c170cf03c2744a9150000e8123291487085b0ea04a39c4388618a0a0461760ce1b42407f0f4b3967809640058068881081f0001441425d9a489e008b380693742c238648020f8868af99413e000a231869ad29ad13c2742640910e06061419331244290e10b61d421c430c5050230a90073081d4810f90fe1e8128e70000f0509ab2f05b8bb59b4f4df42200a0101b9510f314e2614e86224c0848a00061cc69910032120fc053320dca88798a753a1885a83a0423844484407ecc1c880061cc6991326006cac499c97161bc0300124e0e9348211c2001873260064188408900e3ed2a93a076768b30006f0c40bc2720e221c2da54464001a13762f21209996b0fe1e80c08c10c31519048000510509ad0ce228a38681aa19c43800288284d69780900fc2208336c0c85f0b3018a600003a03e074030012604bc5bace0420904f8990041f0048190a60604602d1a41988184f1b41448a89302455cfd8e54025a43a9020d6170e10b61d4218628251ce120440890da1fc3d000288284d69784e821c5f1b606420c5980c0f01481f8440000900f81d00c0042182c,
0x10f8050fa8780ac2bc5205e0e80c54882f0ce304638842a44482394b02a03c2809c08a3580183607e0681598055c14c398ae0d4120001444fad7da535a06e1b00386b0b8550fe94d0ca08c200fd10c22c1401f03a0182182c08c1882482e1d6158578000742200592c0020380a89c0264785f02010246c3a0311480c05301c2e00343e0de0203580183632e000a257e6be9cac59abb11610338a415e11c2b0eb05c9dd5789f0602980e1702a44486f01001e1404e0451ac00c1b03f05e1681c1473f06a4bf00459c0503e18055c14c0d02b0005113eb5f694d681b93c090011670190f80e02d0111ac1a85701b13800c1b0002880dc9d14035a0fc022ce0281f05d0380b40446b00306c0d43384807e1e00d02b0005113eb5f694d681bb4e0a609c050080de0f8a29af11e418ac1f17362384c07600c10c160460c4124851ad1f0011670140f84dc570534006684f8480000e84400b258004070101ac0544e00306c0fc3c01a056000a227d6bed29ad03769c6ac338410aa45c6e9d516c4140f0441100406b03e28a6bceb00459c3ddcea750340ac5205e0e80c4b80140f8d40a581513800d948730005113eb5f6b40dd3a13c48e6ac02b4c0a609c050080de36cf70771e20848a03a1e62b00030e62a016973220881042a9171ba2d88281e0ee1b80500814e2603b02700c10c160460c4124850174fa11032154298805a9ba13027c8d68d71da7d43c0000744b000821048220080a40bc1d0189700281f0a91122960540785008a3580d89c0060d8398ae0d4800cd0002889f5af83769ccac9e84800e1ac2e065046100178ad3e02980e0fd10c22c14070110078828b60821548b99502a270080d617c0804091b0e80c4018360005113ea7206ecae2dd883565e036a4508803c280451ac04c8f01b5beac03e09f0a427001836000511a535aace4e9a732a07e27c5491d1544584d8520f0008298df1ca094739502382c47490d,
0x107800c1b0050280013e83927c9c89d053000a28f781e0743405891c258004108241100400a81323c03c2809c08a358151050060d85b041000511abd91b261b4251a41e43c4f789019c1545b105054c2510950162340330350ce0001d0880164b0008b41441745301c1fe1e43a0311061a45f02052400c1b0050288c8520004fa0e5392476aad5d3a0700d80345205e2941d018a91094220352e314c070018365de5785c80d2ba3d4238ca1ae154658640009f41ca7227a0f02d8391100140a1a600e344a6847078a142a83b09a14c0027d4e4d3dab9780d89d03500a0101b83b8a70ec0b87585615e5110713e1901a04510d0004b00081513804c8f0271e27bc1082403c414080d606a334018ea16c1041d08800a0500027d68f62ec986d01a0280406e0ee29c4c07601a1587582908e000960011fe1e43a0311061a45f02004e3c4f78210482406705516c414150350ce2882e8a6038a48018361480e8440050280013ea7269ed5cbc2740e01b02980459c74d58910440c183a8e831668cc888f1c62a44d1011544444a83e0de1906585519c2405b10503c1dc3700a01029c4c07604e0082402f0602980e0730bc1d018a980121f02a11a0d6a484308b05007c0e8060860b02306209214d190000742200592c002038080d602a2700991e0641085f0200060d8028140009f43806b35619c0200559c5809b8380b41a857000ea4d25a693a06e120022ce1740e02d02f0602980e2df0e61783a0310340ac1904217c0800107c00a0240a04808e3989e2920ac3ac018cf05c0013e9780d66ad8d85310c22c1411a0a85703186b03e0740326435c4bc5b9d2124428b08f81ae3280003a1100140a00b258004070101ac0544e01323c00c6782e0009f435977356c6da70390904f07329200027cbc31b70562c3580d2501f00b81601a4293b1610087486b8ca0005101ca4227c5012231b69c0fc7582e4ee05d3eb3e55e64c568ed,
0x10de1882482e1d61582f88200e241718a603828c48a9409c12c5b10503c1105204217c08148a870640882d0020fa024058000740904412c002038080d602a2700991e0060d80281406a0340027d6934b81286c4265fcb2183008b385d0380340ac0107c48c0240a00b0009f626b5f0440681580c23c120088d6036270018360041f00280903202c0027d35a0342203e202268548aa2221447188f0000e896001042090440dc1fe1e43a0311061a45f0201480f0428dd2301a9408ca1f0b8c5301c1ca0946c80306c014279fa1be05c0b1f03540e03f0c911c0d41c9731285c89501401a0013e83901609c050080de0f84a911154474548e311e418ac18a1b2094728980ec0182182c08c1882482e1d6158578471943e052067078a05718a6038e659d01702c088b98942e44a8fd0df192238068000742200592c002038080d602a2700991e0060d8028140009f41c9ab0725bc4a2b44f6130352831943e00684a00a050a83a43e61548c19529e441d1b3f0009f41c9ab48a0893e01301e1404e0451ac0308f00306c05c0b27b690d1d5a128008b383e00502875d27bae0440013e83927c0345b8dd5d04140f0700e80c45f0201c8069670060860b02301d03e0a00003a258004108241100400a81323c03c2809c08a3580c08b10c0d042ae314c070af0f601a7d82a2980121f02995222400c1b0050280013e83927cd7c110681904f81a8cc2765b81d08803022c0183626c18c430340a80e40027d0729c89db452ee0348c0dd0e00345bace028a9c030430581180e81f0d64682a086116060078501381146b06700002c960011441745301c1fe1e43a0311061a45f0201483885d94036e3603083a1100882b91f0060d89b0630009f41ca72276d14bb86c07216c1c88834cc482683b0060d8001444e45e13a07107821586a19304894198371b01841d0881686dc2b91f01a248a791056274c251501c47502a8cb3aa0116707c,
0x112e2ac0071e632c5401815648decbc8111ac028040971802ac0009604e554758560be208108e10742203901224a43c2002314c0704298907a48c9200306d0ac0581906a0181100064c1c0b981300e02c96923240484001760e09cc0800701648c900252a2670540411466d42704b16c4140f04407c0001d0881c24b0008101ac0544e01323c034018360280141300e000c98d580603a07c1408b10c3f45f02000c0042182c08c1610880802035801b2916eb6c022ce0f8014770d31700980394301649409022001c78d58054e89e13d1702e81c1390252ae0f00581228050c9f953044000a2177028c492ea5c44a0cc1b8a452402c0009f0d85d8068122c65acb295b2ce08800179016011671d85fe94d293b05160583083a1100381ab1336e15c8f83c29265c520250600bc1c0a603800c1b0020fa0140680902802c0027d0442d4050080de36cc820c00c10c1604603a07c1408b10c3f45f02029201c481dd0ca08c2002f0702980e04e0962d88281e0880f80003a1103841112c002038080d602a2700991e0060d80281406a0340027d0da094128440000e812088258004070101ac0544e01323c078828b609613803901160774328230800bc1c0a6038244db03205c2a48e8aa2222545f0200060d80281406a0340027d0dac9c111af28a05c0b33b734b4185b1411e011671d14261b0028141723d8011ab0440e10d00b0009f593b5a6be0b82b0eb05c1d85380a4e21b83ba704de0001d12c0020848a05f20001cee8650461005301c1fa218458280e02200a89c026478080d606a0345f0200060d8028142920bc1c0004fa1b4bb52f644094052710dc1dc0f10516c12c270a70ec0b8758560be400039015c62980e13d07a2c05511112a0f848a941481085f020522a1c190220b40083e8090160001d0241104b00080e0203580a89c0264780183600a0501a80d4e09bc128004fad241c0270140206d8980ec0195fa88,
0x115e800430fd17c0800380b27a0f4910b60825449f0c80d0228a3812186810083c4160a188e8aa2222540082201a0500282601c0d40200013e0000503d16030c0091d154444288000041f0048480223580d89c00c0340a0050320004f9ad00805c0b14532c7d0d80ed7524a4020055f6004eb08f1c6003a913a072d680001225c4c4081355220446b0070280140c80b0000201100013e6b4b927a0140489129102235a11860008b796ea3538a02c0c8062426608d8810e80c406901002c3c1100013e6b53d171010048911660b830d0211d154444289b028a00430007016621110080004301a0861160614c19b2382c4680661c42ec0107c0120641581a0184780681426c18c1100013e6b49d80600c3ac2b05f1040841203a1100446b07228c0d04308b030a60048190f80308f01224a0f0878400462980e0850160509b0632464901100013e6b49d9730105e4059550009ee5d71e2e6021a4b15620018458860b820006901002c380c2980121f00611e0090aa148ee1a62e01100b0320004f9ad2de000d99db6240200a00b14c0700183600a0641a80600000193001030a600480c23c0116707c1dc34c5c0221162182e08000e02c0f013010034018360280140c83500c00193070000a653417c092004108d41581101f0000743844988807e7d0cb3440523ac2b05f2003748c02a20a2d82584e0a43900102b0340116ea3538a9780487c05a320340cc1f806c4e00c23c1800680306c0516f0220160641a806000c98b8808014020378db07c2d49301d0cc34058a223100001d08802a084709fe2366183a0310e4100328a6038214c493d0060da1600b0320d40301225c4c496935044001930702ea078c91f754c0082418e0223580d89c5301f00c08b10c0d136059018478168c80d0228a420e2880280406f1b60f8138f111ae35c607201a00c1b01400a285d283500c001935854f6d500290803acb41d0bf26868883913,
0x40c8030020000000f0040000300035800c02804001d480089500200c001ab00c9ac018003520008200000069401036004000a200422a008004c700627401000986000018000002800116d0742208a856]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 11 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨1, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨1, by omega⟩ true x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f1 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 5 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (7 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_70845__k7.Helpers

theorem PEqualNP.Outside.V_meta_70845__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755818338319900672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16755818338319900672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_70845__k7.Helpers.upperHalf, PEqualNP.Outside.V_meta_70845__k7.Helpers.lower_0⟩
