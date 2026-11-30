import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94444__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (4439484091699034641885550605940258679 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (249676512888321911 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (117913463 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (1847 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 6 → Bool) : Bool := (240669175387215703 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 5 → Bool) : Bool := (524230655 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 4 → Bool) : Bool := (4895 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [14]⟩], 15⟩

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

theorem upperHalf : HasCircuitSize 7 f_0 9 :=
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

def F_3 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_3) (List.range (2 ^ 4))

def c_Kw_3 : List Nat := [
0x10000087000000000000000000000000016786e1a0021900000000000008409a18599650000000000000002d463002170000059000000003dc00000f600000000002d00000163000000000000000000003d4003d000858b358961000f35815f0000057a15000008515d000000000000213572128455b00210000000020f000002c8000000000000838003c8008348356a0c82c0082a090000056417820b1560b02be07818003c40055c623c205559552ba0400203001542b55380800002012b000548000dc1b544470d8611805f00200001ff095fe7f5fc7ec00000007e800000000000000000001f9000000000000000000003bc243b8ed1788200000001f87dc002ac0000000000002a800000007d80000000000a900000000007d400000003b1503ac0000000000007d1f3000a80000000000000000003500000001f2000000014f00000000000000000000539f17c0ea7bdee000007b54d07d4c52ce93a000000000b1ec7adea529e900000000e77a1e7799e552400399e429ca6294a428ca2001e3001e278548780000000000000001df0000000000001de77400000e551ddc1744600000001db114000000000000518002840000000001da0000076400760001700000000000000000000000001d70014500000759d551000001d450c002040039000000800000074d427485b280e3505d11fd403893f1f93e0009f7413d73c004f0004ed3a384e02789d001ce73539730000000072c0000000729c900000000000d05a000004e1c80000071c0027000001c60000037c0016400001c50000000000000004dc00000de000004d8004d40000058000000009b0acdd371c470dc208dc100000000000a8007009a4d09936c1902c1600811018080040401403,
0x19d00000000000000000000000002730000000000000000000000000062729c400000009c26f9ba6d000bd00000000000000000000000000017e00000000000000000000000009b000000000000000000000000006800000000000026b00000000bc9a800002690000000000000004080000000000000000000000000000000000000000000000000000000bb00000000009a00099e66000135f665000002e97c5ee6498c000004b000000000000000000000000021800000000000000000000001281d9897a986602e4b82dcb60025f5e40000000000000000000000000000000000000000000000000000000000000097849000009765c96c00000005e00000000968000000040400002590025895c0000100000000000000000000005dc0000000958000000000000000000025500000000000025400000000000000000176000000000000000000005d6530000094a5194000000ff19e4f0000000000000003fa4e000009364c000000017492c000024a926480000091cfd00173198851940000172002469164490c00000000000000000000000000000000000003f171000005c2420000000000000000000000000904000000000000002400000000000000008fc000000000000000000000000000000008f8000000000000000000000000000000000016f000000023d8f23b8e800000008e56e8e2378da350016d8d00000000000000002e0b438190fb002338ca318c0000000000000000000000000000000008bc00000008b800000008b4008b00000000000008ac005b22a8a40000000000000000000000002280000089c00898000016b00000894fa8900000000000003e40000000000005a8003e22388a21000005a448001680022087e1e87400,
0x1346c1000000000034000001ac47ec0000006ac0000000000000000033c7600000afc00000001d43f0003e000000801a0c0000003d000006a8000000024c921d000001a9000000011e47414000006a000000000a00c000ce00000001a7af9a61cc000000000000af4000000000000af000002bb00000000001c800335a51c4003304e0011c002ba002b9001a4ae2b700000002b6ad51bad000acc0000000002b246800000cb00000001a3ac6b0001a2abcca0000000000002aeab40046400ab000000000009100000000000000068400001a0000000019f462abaa99e6747000117324900011623c8e00000002a92359caa19b4540000000a9ea6a96a46691413400231993200031c3c6600000000319131bc0000000a8ea200000000000000000000a8400002a000000a7c000ee9ea7512444004408b0008a000000029c0000065d0f000000029b438000000000000a6800a659600000000c5000000029843400000000000000000000000000000000654000000000000a5e9643000000000019400000a546e00000001936480000000a50c4a4e92a450b002901b489a3c0064590428000028e30e8d0028c63d8e000000018d4268ba280000000a24271b00000000000c263000000000000000000a20000000000287000000028600000000001ac000000000000a148800284a0c000028200281a027f000000018b420000000000000000009f8c1000000018a000009f589300000000000000000000000000000000009f27b00000000009e90700000000009e588000000018700000001862fc00000006144c0be78001060018421d0500277001040e8000000040c000000060c6a00000000002f98207000000009d83900069000000000000275605805fc00,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030e00000000000000000000000000000000000000000000000000001bf6f8000000000000000000000000000000000000000000000000030d000000000000000000000000000000000000000000000000000cdbd15c001f47c00000369bc1584410c32000000030cc2f0a000004c80000000c24000000000000c230700000000000000000000000074c706c1704c0f023640000301c02ff00000bfafdbf000beefabe400be2f7002f600000000000000000000360d7bd6f46eef3359304bd2ebc80000000bc400002f0002efbb8000000000000000551ec7a150536e9b94b52c4ad2a4a52835527000000000000079260d434c976e1266deed6d9b5349b4079b30a5b2002ec056eb496ea49010ba6e8b9c00002e6b96e4b8c00002e20280903c0048db10380d04ae100042b82df000000000000000001b0002de0000000000b76dc0000000000002db0000000000002da00000b640000000002d8000000000000000b5c000000000000002d6000000000000000b54000000000000002d4000000000000000b4c000000000000002d2000000000000000b44000000000000002d0000000000000000002cf000000000000000b3acd00000002ccb2ecab26c8001af00000104226b80000000002c700000002c600000002c50000000122b10000000010000000211489600000000780000048477b0c00000510000000000000006b520254000000000000002c20005000000000000000013c310009400000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cc0000313c48000000000000000000000000000000000000000311c430f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x1000290d2a08000a8410a1c35e0f9042cb000290d1a42006344cc151026b1cd296835c6bc033132fe002bf870b386bcfa908138498028080a44ac940d4001d49a123f366028b8a4548890d21000490cb6b415d006c2cd98d15603a87984f59eab05395d126b38033132fe000d797536400d851b21a245c748f10eab2d5b8aa1681dd690066265fc001af2e636801b091b43455a1f51ec1416884d0ba20c1fad300cc4cbf80035e5c4fa003064345589f42c42516804d10220c1fad300cc4cbf80035e5bd2830601ebac6c8d6300060bf1b3364368da03200cc4cbf8005606bd3e20d02048d792f15e0bbd772ed3000003827336800c190d13449547984f59eab52a15d126b38033132fe000d7a7936600c190d133c9407887559668d2c8b40eeb48033132fe000d7a7736400c190d156a9587b0505a232d2d08307eb4c033132fe000d7a751b43696313060ac1181b02602c4d83980000ac8bfae43000013f97e5c66000017b246b88c00000de34400abb1a20741415c126b3821842062001508405046bc3a2671b4b18da1b336403c9197f2fc9d165800f0e60000abb1a2c017eafa62658c3bad20845f818a74000a842018035e139352cf001e1d5597f002aec68aff5f8be57bb13166141688314e8001508402fe6bc3a266596003c3aa92fc6a9068015763457f2fb5f0bd97ab13598001508402fc6bc3a265596003c3aa74e86c86d2c63686cd3a1802fe5f807923001e1ee82825bca08003c935e6bd4100078eb556e282000f156a2da504001e1ad35b2a08003c15a4b5d4100077cb456b282000ef1682d5504001dd2cf5a8a08003b959cb4d4100076eb3569282000ed1662d1504001d92cb5a0a08003b1594b3d4100075cb2567282000eb1642cc504001d52c75d0c4c002b558cb9d89800362aed7331300028d50adf626003142825b0a082080f58eb34d7ac65cab6d5dae15baa84d81235d2b2d652c9590003ddb13,
0x1542064582ca0040449c09836a6106d9c9050000d58a420e59517a7b1ba4081480205c4146d93813001c0618b05059cb28003562918a1c90f012c4d01501a25c698d2001c798a10d31602c2301b1ee0540689636e494142c7000a8490a1950a7240104b0540b89c0995a8000d58a462842cb396731687c068b80180a0109af000a8405846070b1c001ab14904801938000a841096731687c068282706bc058460704cc011cb05c4146e2c70006ac52314212594002a10a2594350335a624502104044b24001ab148424049cb00e734e61383960008743017001c0602813412c580195944dd41a160ecb48198590d459428ad3000159508b604eb1d3081c226394081230f88c1081f13c65fc000090e2d0c5b9f3428b0000abb00cc4d0e209410908648bb1a0b38000b55425fc000712f2279581aa16c0055d8321b22bc5703d5942b41e2c91561cd640000e2ac0d50a516a0055d9b206c04d638560aa2e0218b70842d8188b50921305200054207c0906f296b28270671943a8bfacf00002438b432ea8c000abb1b40d809ac70ac1545c04316e1085b03116a124260a3000a840f8120de5296507417467c7497f596000048716865cd080015767d01b01358e1582a8b80862dc210b60622d42484c1440015082002e1c42ead3124128469492feb24000090e2d0cb89f1002aed28036026b1c2b05517010c5b84216c0c45a849098284002a13564048c1f159a474429142905fd640000121c5a196f3c6040919e314828c510a10005d9a147b4020002b2a123c8416691c402b2000009636c40d5a2f02a8c918a3045e0010953443e22d050d730000c688c60009f587377afc1c10f004512a200003a07911aa53433a2150619d10140243d0790a614800752628d20a1a1d02048c528a41462885080061c5e23da0a000a8410a1f35e0f9052cb000290d4a1c000a8410a1e35e0c0792cf000290d3a09000a8410a1d35e0f904acb,
0x159c2a88d8bc240b482e8810e205c102d3000394c08b5542130bf8000e25d8190070b02fcb084f59e15c5f1590eab2c110391de0a4349520042dc9c00c08255cad0cf59a5901fad3002aec1903636004d638af15c0f5650ad078b24558735900003880614a39400abb0640d8d801358e2c02a97b0865e8598505a23d04a2d0000a840f8120de520bfaca0980003897661e2d4a80e933e2e83a2cb1d43283384e59e394d811303809d6397f0001c4bb09f0980409185d1021c40b8205a60005a8b02f86715095029452c2617f0001c4bb30f90252008123292234250925925208a08523ab20bf8000e25d8b91742f027ca80015760c81b1b0026b1c578ae07ab2821263062988000713556e0528b502654163960000c3cd58b016c09d63a643d85f0ce0494c0070898e53605fc0007161f204bc84c2c06ec001ab55c1240812316c29c648bb1a0b385511b1784816905d1021c40b8205a60015080b0340055d80662687104a084842d4bc849098804999bf160b1cbf8000e2d08d80f70182604c81b0041f008a752ce0340a0000e2c3cbb93300a4e470108088224310760b80e8128516106cc020c50dc574049650106c14502419a1a0200102462d8538c9176341670aa2362f0902d20ba20438817040b4c2382135e0015080b034b1c00abb00cc4d0e2094109085a9790921309997f16000038b4261c6fc029e23c2780a39df00051196c642ca01c9b1060542181985910e00087315636c9c019384022940034261d1ec99a013e4ab934a6842624d6704c09297ca801358e6ecb017f0001c5a11ab160008c30574160f96581103659c0682808c02d63800542064581c95944e04c9330006ac5216000e160c4960060b3ce580202206cb380d08c02d63800542064581c95944e07b80c050594001ab1484289980737e4cc0010e20c42a098f702a3dd11221440001095172ce054068f703611805ac74528a13e1c42c00c167800,
0x1596280870f523eb444010b1623396600054229c00abb00cc4cbf960438825042421ca0440a032102000389420800b4999d101c380d800a0126e4dc12c2560140400f0280c838840098000389420782040500905a4cc1902c3a20386f9b02544a494122286508000710784fc3880a0120b4998320580dc319d101c270d812624450c400000e20f09d84c014024169330640b01b9d101c274d81271a8488eb1d50001c41e13d0807440700f0802741693337c014e813f0562342509259200072811028a845397f0643849f13d0986c000071216174028082584a43e9bd0a60280496d0562342509246e8d91a1900081000700f51a18448ac9000a84538015760198997f2c087104a08484394088140640003890b8941300906f03c0bc0b21d10c0a8011882d6054068960f86dc928eb19419c2700501003c2d8c41640c16787f0da2081f2cb1404387a91f5a2200858b119cb3000abb00cc4cb021c412821212ca00039408814064a845397f0001c48583d0803e53b82a02a0344b0071020881c8290d23e08187e110184b498213c308560050b430c0b019088224310765a41702283a04a1440200e18a1b8ae8092ca0200782419a1a0200470426bc00abb00cc4cb003c592554aa2000ba80c260020f80449c00c0280783781203eb281a1182026ad668230e205c102d32fe0c80007114229c0a80d0f01f04b8d31a4050190000e22848688100a73c7311410a6a16413c51854c220890c41d96905c08a0e8128515a6010070c50dc5740496501003c0a02419a1a02003208e084d78015760198997f2c00f1649552a8131030195942ac000711432c02e80527e0ac468e151c558220890c41d96905c08a0e8128515a6010070c50dc5740496501003c0a02419a1a02003208e084d78015763c0251a95925fcb003d4304856a20f23cb3456a05032b28000711432c8260102462d86c00157601989a1c4128212116014e3245d8d0,
0x1122b240d001576019899600260d43005f0bc02d639af2fe10000002e3d0c60910913e224081233fe7f4fe1fb3f4000bb361930204028e01be2744e00028850a2387c0721f8440020f6150050090f41e42985201e04400002e3d05da39430981503d80a0f41e4298520f80944a8170e03b8350335a659961a725747e1431c80060c86899a3d64100104c01c0200482209424964ad4002aec033132fe580098350c017c2f00b58e0000143182401ba951621227cbb86f008440a32943a60143886f0baa800d0460102c4672cc002aec033132fe580098350c017c2f00b58e003a909f64ed69ae1420f8010881db04c37c0003a686d681e13f0e23ec8880404c0280482c06e7454e89d24e35000752686c9dad03c27a1bc0229f3b80984e000074d0dae03c2761740285b1882c8182cf0fe1b44103e596280870f523eb444010b162339660015760198997f2c004c1a8600be17805ac70005104f94207a1180287e0721686181605e0484794c20a37165044112189610bc5707dd409c75a41f444061122b24ef2a2436b1539abc3f2a1ce5007386708e09c05aa0108906e2ba594239ad0d0698ff0c10060c86883b14a070139af002aec030136265fc2301b06a1802f85e016b1c004318254581d14449105c4f97700a130da0320009cc201b00800003883200e0302c0bf1d63283384e59e1744d907152ad8be9ac5a2378600a85649ad60ad0000395508a72fe0085b8110280c83e0000e2d0c2006f3068740784c08001c060140644d82e8dd20c1c4000710061f0ca1442b6afc809180680c96680054229c00abb00cc4cbf960438825042421ca150050090f41e42985201e1053d0400001c58d07102a3e5119b60f80c9762e044800038d1d2121bc3781e282a4c2a00a0121e83c8530a403c2001205e05800abb00cc4cb021c412821212ca00039408814064a845397f0001c5a484c00a0200785b1882c8182cf0fe1b44103e,
0x10005d836c922f0c501885406c03c2082e3780055d849172154bd8432f4109368314d80015081f5941e8001aeb72c52e585e00a5188807104a255698e22804280204601c0983e00843a03c2082e02c0bd6501a002aec248b906a1802f85e016b1c001aeb72c52e589f0f40055d85303458027835016b1c7915f2bc0c16786e4e25fc3d1a4000c51a11760db249c70810305f86b8321ac9712d9ba300100005962f21e93821707eb4c6c80157614c248b90aa9bc21a6e166141688f4128b40002a103e048478472feb28003142ec1b6495ca13c5e0370102463b4760e81ce000bb4922f1200238d6300060bf0fc0ca2103208b080040918ed1d81c0740e711e00c190d107680423800219c798a38e6f8d09bb86800e0a8258330b21a8770700063446300205c06cb380d0700840621e1f8060bf0d525e4b8969800800c80010ce3cc51c73426ee5dc238f71302640010e8260840200e2241b8b89650103042382135e001508015760198997f2c087104a084841a11c039001d4a1894207891e0bc1913c0143c8050101683606622a560221962ee68c5a0775a41702288a09032c4183f5a60100718f1fa66c018d11180ac081231ae0c8c01b21b47d1280f041a4c189801576150778af15c0f5650ad078b2455873590003a9142078c4ea78a50d00140405a13e1b10383d5947754f21a588b50ea29542233d6680401c1a0007522840f0529ad0a8040919b21b47d1280002ec5e0d785300a0201b12c25249c007520784e9208520140242a07a0f214c29000ea40f0a18360a802804a3e52e5b8c923531e6cc1b01358e0140405b21885427acf0fe645060755961f484956078b249d98d2a61cd64000ea40e45283c35a1a00c17e4bcaf52c27e1361952bab32fa6b16886418c07013803064344d30810de1a0d684722451c028e127c4f4c816d2080080881b2ce0341680a0120b01b8631f47440204601c0983e00801e13011061,
0x113e0040c17e1fc3200902f2e44e8c601a016144328840c822c018321a20ec2a81c04eb1c002a103205800abb00cc4cb021c412821212ca2fe100001761480f5a48461861b81d05c1b0c4c0b01959400150846010074001ad1480f4a1051002aec2895c126b38b18775a42cc282d11e82516805f0006b8d6081002aecb021c4128212100035c6b05205f014024b618e4748e54880401c1b0370360cc454290450be5d155173548398348291fe464540c01bc01c110390c065cb28083623045c17834a00c190d122e534c296a0049d8438560182584b814000de1beb956fce20bbb5b4fa0218932741e1e82f09f0b4000a21428bf134370050100d8959281a8498007520788fc3000a0125b0c723f5305b8c916f482a7002299114001adf52622d281e3446a91782f8070661640010e2144321585600440c7c28445c00003008624c9d0682800e1605f96109eb3c2b8be2b21d5658220723bc1e2c90521a4a90735900082b1811604e0060282ae0f56515a19eb34b203f5a6000529ab0a20006caa10a20956980013cac1ad9ad0b80142e045000510a113e28117c2f010246124520a3144284001768f61540c17e1ae0c86b2f45e66e8c00400005e424810246530768ec0e03a07388f000c55be38e2f01b42381501a1e04b8d31a41084f0c21c61b49207b1c80e92e9a40305f8b9065108190458030643441da0a2746300e02758e5fc200460005e18ab8e13ed0da2b4b2880f4218070ae2f8448b80420a4348020220d40600062a27d88316e3c0219390c08401c150860661644380062a4399390c0060d51e290008098050090580dc318fa3a2a483e00806c0018af52686d201e00f00a4f0e728b466408148073160a8258891700080d96701a0e01080c05a0280482c06e18c7d1d1158471640e22804280204601c0983e00843a03c2082e02c0bd650015761245c835016b1c7915f2bc0c16786e10205c2f05302423c2397f,
0x159405c102d32fe1242000035a0f050b1504a0a825829008098448b800406cb380d0700840602d014024160370c67440707c0100d80d00b58e1800e83a316104170250006b41e09f0029386401205e059650182fc0040781d03402c328840c822c018321a20ec2a83a03809d6397f080000d683c13ec541289502e1c01884930836c038030643441d85503809d6397f04a4447d86a0ac031752d30006b44f83948e42004976218428148070b0624a79a10ce1396785730c7c0ce8ba0e8b2c378b803a0a4811e73322148eac80040440d96701a0e01080c0282941d81c04eb1cbf8030643441800035a0f04f9770742540b8701dc5fc129111f61a82b02a09662c078010305f86a83225e4b8969800800080881b2ce0341c0210180501680a0120b01b8633a21800200e04c1f00403603a06805ac75a6000d683c13e5dc368300243207f02f02cb28bf80035a27d3e86d692004640fe0305f86a92f25c4b4c00400240bc0b2ca0060c8689a129e75c620b20601190e81d0021443384e59e128bf80035a2901e81002048c990182fc925242470804c4f31e53c86658724a546214d40ac1842781f0020441309c00c288650ad91e59a0a0089240f61f8440431c80e82e0d862638c3684259000c190d108e8740b01902407d65017040b4c002a12fe1240e8510006b45203d13c1280c17e26493125b112620d8081233d47a587a4d54e7a0cd04a3521856480306434423a1d03a0580c81203eb280b8205a65fc248400006b4a18a168c10c0c17e2649458913106c040919ef620948f71ed33a93d548ba57c2096580306434423a1d03a0580c81203eb280b8205a65fc248400006b4a18a16941083c01501a5a8c296930401c0605717c0a434800e3c02002b102108318b03e02a0343c0970500443f0880c2245648d2084278610e30da4903d8e40740944a8170861240d00b58e2b08e2c81040f9659d22825fd6980035a0f4a1b15,
0x13108acc50a9234400869450388a93e8070b02fc75aaf2ec4302d8191bc300541191fe654ec810034008358090481c8100252700440f08e0260d0480180461340f8060001ac840392820b00a80c0f08986980f00e4d49a18744a9e0a71a02ea64ca101002e008358090481c8100252700440f08e0260d0480180461340f8060001ac8403927e0983c80906c050110dc04c0001e00548e4241500738c4944d90736a03c0a80c4586285491a2004345001c0044e00881e11c0d0480180f4004098160341206582804a1ac048240e40801599b1fa4243e81002408c2681f00c0003583927a0a4b380c00145c1082102200209827170044004300120240a000492020040140005140700e0280001d80d01a03c002130180300780021e0440880f00001c1296804a0000039404020c10000000e380f8b403e0000038c03a3d80e800000e2c0e162038000003890343cc0d000000e1c0ca12032000003820308380c000000e040b8f102e0000037f02c5600b000000df0098f00260000037b02480809000000de4009510020000037701602c00ac700027c131b1020003a98140280180071f01e6b8d780f0013301283f5a603c004c60401dd6900f0013100f8505a203c004c303a2516800f0013040e04f59e03c004bf03433d6680f0012e80c9aa59803c004b90301d56580f0012dc0b83d59403c004b402c0f16480f0012cc0987359003c004b102404d6380f0012bc00a0d0020000027c02014c248000005d8030066265fc0000014803c9831300000158801102004001ae00003c0000035a004090010006b41e00f378040001ad07a000029da5361883b2d20e21706c3131c44280b0195940101307c0101740700f04a59890ad40001501b01d542000d689e0780483418b0820b80b8205a60480faca03869c0d2c72fe000d68a1628d08078182fc3f06a9804020ec328840c83180e1a703403c0e816032b1c018321a211c0901f,
0x1006094008000000000d82104e010000050020e01380400000c001390020000030e0081ec000080000240187c01c004001420004200000800111800a4600204000343000090b280e32e5e0fa800020020390200060c8689980160180057f002070de80706c0502b01131603c4380217a09c530c70160940285a13e1b03311603c004118cc0900240f80602600c190d10340400200d02e0001e008014020039b93700702288a0245bc8780401a05c300140000f1ad80909043cb800401a05c660230020240301f0060c86881a0200001e24700e6d8078150183e4c1a2d50089d3c807022268431374fe7d95c97732c1100e8dd20c0d155a5352c8f4050082e043c240cc0460580f1160cc1b04f81303e4a8300140080340b8100300085e82714c31c0580604a014018321a20680003c4804fc091031f00641588c0240180006d00a0140c8280562300900217a09c530c7016018128160001b58ab2700200402887012058010190500945e82714c31c0582b118048118cc0902282f00e06c0500200d02e0400f8030643440d0060000f09d14027c0704d08606a0440000364ec540b06651e8ec0200d02e4580f00602600c190d10340400003c48ec5004807022c34df00f0661640014227b0ad230010440e41588c0240f80786b182024732a50025348b81600c00036a0c00a0640280e06c0502d90c2ec6880c87f3225d0cf0160fa4247eaa80244ecc697354c004018321a2068080000780e40b92a0140212029a0a41800280e28a4348011a15241c4d81c0200a58602a0041ac048240e408012938022078470130682400c02309a07c0300f05a0100681706c0500003c0d60683700e1141206581f0d81988a813020000a106b06e05c039c51802a08c8ff32a7600d13526861ca71a02ea64c4000501c0b01302902005c0106b0120903902004a4e00881e11c04c1a09003008c2681f00c000a106b2100e41689601e0540616b,
0x802]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_6 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_6) (List.range (2 ^ 4))

def c_Kw_6 : List Nat := [
0x1000000021885e160000000000000003861526a1484c0000052000002640084a118400000000000000000083e0e380000000000000000000003f1b9458360c00051000000006d000981b20b00000000001ac001400013c6a0020a00000000000000051000000000004e00000000000009713496000000c80000209000000f869132080020700206000000f4000f04b002050003181203000df0020237800002018000000000254001a0677fdfe000000c000000dd000947f4007f000000000bc001980050c937edfa371f936df80000000142368000000000000000000000000000000000000000000000000014100000000007dc00001407d9f50000000000000000000000000000007d13f7cc657c9f100000000d97c0d80000035c00000007bdee7b5ec000000000000000001eb0000000000001ea000927a5e879de6000007953e0ed3d0013c4ec00000004e9e478c000000000000000d6001e2784000000000000001e0000003540000000000004e400000000000077dde4e1dd244d434cd234537000d04d8cf338000000000000001dc0000000000000640000076c00001da0000000000000002400076400000004d4634d0cd001d80000075dd6188007540023c00001d400000000000000000000000cc4cccb4c82574d312384a2342e329d24c0007448c4bd2e001d0001cf739cd4b400000007312c124c900000000000000022dcb000c80b42c0e82b001ca725c871c00000004ad2a00000000c70000000129000000000000000000000004800128000c6719c51840031400000000000000000000007100000127001260008a70c00000470000000000001c27040000000180000000000000701bf6f889494c430c1c020160040700c0f018040080e,
0x1000000000000000000000000000251000000000000000000000000000164000000000000000000000000000000000000000000000000000840000000000000000000000000001c80000000000000000000000001630000000000000000000000000000000000000000000000000007800000000000000000000000001100000000009400000000000000016200000000000000093e4e0000093400000000024c92c0000000000f4000000000000000000000000058400000000000000000000002901d000f30016028cf2288f10015f28400578009280092400000000000000000000000000092000000000024700000574000000000246000000000091400000000000000000000a000000002440000000033570000000090e42000001c40000241900000000000000000000023f00000000008f8f00000000000000000015b27c000023d000000000027800000000000000000000ef8f0000000000000000005680000000000008ec00000ee0000000000000000000009d59000ed274ec3acea09a3a8e55855d568e0000000000000000000023700000002360000000000555540000000000000008d400000003a4000023400000002333a0e78c80000000001535480000000000000000000000000005455053c0000000000e6396318c22f8b800000e40014e000000014d530000014b0022d0009c52a2c104000000000000000000022b0022a14c701bd49002298a22789800002250000000000000000000089223000000000000000000000022200000000e30000088400520000000000000000000000051c000000000220000000000000000000000000000000000000021f0000000000000000000038946878000000026c400021d0021c86e1a86400,
0x100000000000000006000000576907d0000000020000000a47c68c000001000000a600000000448372c8000029700000001a21ec0c000000000000000444560a0000000000000001a1680170000044000000000d80b000000000067d9e0029643c00000000000000000000000029500000000000019da5293000000019ca4a91002900000000000000000028f000002c40066c0066800439992c0000028e6628d65e8c0000000000000afa2e8a0019600000000000000000289a200043400656876500064d9200055a190c6450ba15901e80000000000ae63c000018ea100000283a098d632810018b000000010aa00000027f0000000000424000000062a7e088009f5896200061c791500000000000432b67c000000027b00000000000027a00000000009e400002781e27700000001869d80000000000000000000275002742b0009cc0000108614009c8772ac009c5842aa709be6e60d82001816017f41c000000000000000000000000000000001da6d9b17e4180041435411030017d409010017c0d100000003fd7b3f800000009ac009a97a5e5789a400001775d9752a4753f6680000099c0000000000fc000000000007e665d0000000099442990005cc00001725c40000263988000000000261002600017000000000000000097c00000000025e5bc000000000000974000000000000000001d0000000000000970fb2a0000000029d6e00000000fa000000016d000000000000000000000000000000000005b00000000000005ae5b968a69640000000002585a8f900000000003e000000005a40000000000f700000000f600257000005a000958009540000000000000000000000952533d4000000000073000a500000000000025259d6659400,
0x1000000000000000bbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ee00000bb400000000000000000000000012448c00000000000000000000000000000000bb0000000000000002eb000000000000000000000000000000000000000000000000000241548aea222e90000021ee84852021885002e747d1e475b56d0006cc00002e66c8000000000000b941b000000000000000000000000502ae4b8ee2b86e06c400002dfb7add00000b72dbb6800b66d8b5c00b5ad5002d40000000000000000000017c84308c1300bf20d1c46d1a2f80000000b4c00002d2002d1b4000000000000000046208bd2f0bb2e881201191fd1845ecf6c1af0000000000002ceb36ccb2c5e1745c459aeb29ad2e5ac2e1ab16ec9002c8b1ec6456c54502ab12c3b0800002c1b02bfaf800002bd0680d06400af1aa0e44511000aecb7aeab9000000000000000001a9002b80000000000adc00000000000000000ad8000000000000ad400002b400000002b3000000000000000ac8000000000000002b1000000000000000ac0000000000000002af0000000000002aeab4000000000000ab000000000000000000aac000000000000002aa000000000000000002a9000000000000000aa2a700000002a6a96a4a8ea2000b600000168246a0000000069ea100000a80000000000014000000029fa78000005900000a740000000a7000000b5000000029b00000000000480000058698b40000004c00001a500000001132cc2300000a680000000a647e0003800000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f5bc6edba000000000000000000000000000000000006e5b86ddb600000000000000000000000000000000000000000000000000000000000000000002f4bcef200000000000000000000000000000000000000000000000000000000000000000002f1bc00000000000000000000000000000000000000000000000000000]

noncomputable def c_K_6 : List Nat := unpack 10 c_Kw_6

def c_Sw_6 : List Nat := [
0x110cb9c9011f10a210001ae560a99542ae554ab0529ea0062e0c406502ca854a89a16a6a0022f42ca002bf870b386bcd501e0546b80100c1744608b1af001d49a123f34201d1c9572ac5551b800490cb6b4143006474d50b85147b027822552a1cf514306eaa0022f42ca000d797533000c8e1a1170a449f8980b0ab4cc06407c045558045e8594001af2e6308019b41842e13f8d412802d51a9328038009aae008bd0b280035e5c4f80030102e1460d60d8049551983e00f808aab008bd0b280035e5bd0401a052b1c430832cc06cb21aa342308d5808008bd0b28005606bd3e1ac00c44c5f0bd5a4b45682cf2cc0003827335600c040b815c8fc27822552a211f14306eaa0022f42ca000d7a7935400c040b83369144c05855a4352183e022aac022f42ca000d7a7734200c040b82128e84a00b546671230e0026ab8022f42ca000d7a75184309500095c6b8970ae05bebd172166000ac8b2abf2cc0013f96457c5980017b226af4b30000de2e0002851702dc2d04d06eaa08f8851080153d0594b86a0d0a4b184a80d61ab3540a4899652c894552000f0e59800285170b796dad85e814008aab10a5904225100a9e82c966350685252a4001e1d55965000a145c2dd5b4b5d6aaf40a204d570844a20153d0592ca6a088a4e54a003c3aa92c805d0400050a2e16e2d95acb5169af454e0153d0592c86a088a4d54a003c3aa74a26a8612a03586ad289662ca59014913001e1ee825c570970003c93506a12e00078eabd5b25c000f15572b54b8001e12ad568970003c1558ac92e00077eaad58a5c000ef1552b04b8001dd2a955e970003b9550ab92e00076ea9d56a5c000ed5532ab4b8001d92a5554970003b0548aa52e00075ca8d5425c000eb1512a64b8001d52a1586bd0002b5540b097a000362a1560af400028d3d2b95e80031425c5669705b029542a9cd42a0580ab142abc56e9e8d4913588a95522a3544003ddaf4,
0x1146084ee965000a140405e036590418c11802fc5f1663920c40baa706003d5282f016a8c1702754400052b422f2168070441c25c46325e42404d571294be854d32af01a48402a7a38c47c2185a390000d59c901c1107085a2425c42f9673fc02d518602da828092aa00a9e8e311f0006ac029c801a4842185a2dc4a10785855a3e823a0b022aac02a7a38c47c001ab2165c40684328a1c84400e1c23d0b813b3f667d511fd0aaa8d0203654a8243eaa9088168fc80a542000d589f23e0342191f0e430c0071e61e020839703f46b40071e61e020848f402a0e166acc596b280071e010434708e11e82200a8380ba1702d800e3cc3c040052165140a8381c25150e8f4186b240071e61e0200290723e034b91712e047c1c1bf0880038f00865871c0712514a81c3daa608e1cd061a5556318b7a1353cab894a6142ca7d5780d0865c4b811f0706fc2205a43808cd4000356284e300e392720e39c600043a181bf01c3107c8461f017c7a9bf4a800188b1362ec7c87009276018899e80c82c0100575564ec2a010050a98f290c03a159539650005e0389761427dc02016542bd0b280050a2486d9f81b47dc003423552bd12815070384a28f401a10c3912422a0038f20a61e424041fa02a8a113a2644a0010953423e4b13414a0040303f91700e8b0a4a2b09099c0075247cd19a414248c0dea78843f457cf50165420014280810c4805111f1e2214508841e000038db35602950d9ea3e03c050a4f1e228802a7a0500402a13b54c4407998a1a8595518000e36cd583182e2868009734c80001d03c88d529a1a190040b015839054000a21428a111d0c045204234038191022f05d8ba001d498c34c286770031133b8240698d21a2001871788f680002a7a04686cd407a400a90000a43527fc02a7a046868d407a3fea90000a434e80c02a7a046864d4036406a94000a434a80802a7a046860d4036404a94000a43467b000285,
0x13fe80d011ec54e595001020005118731a1480f46597e04832c001446342901ec5330006cb205e5d220c608c017e2f8b300007a5e48101b2c88f5430ec1383ac7527c0062e03c1ab000c39a7b777051e83808605a408430022e257c001441480f49d1422fc0153d07b0d040824aa60fa1a4c088e000a14022f42ca724ffa034047b1548001480f4a097100a9e8d286d4e4189558360943fc4580050a0117a1653927fd01a023d8a94000a407a4fcaf8482ec3c80108c206000a20a407a4e8a114069a2180b086542003a930e634c898c8a52a20153d07b0d0a982a866000a14022f42ca724ffa034047b15180068cd34520f200e8a42906f0dc5200024861d52c7800226c33c9a8ce19a001969448c8210c889100c44c2f166330308f820812c00c040b8310098d60095e819400285284210e483102ea9c1800f54a0bc05aa305c09d51000ea4c398d3226332b8528861e425449867076138112a92880455584b03ea9800285012bd0a891f4001689480c3427241881754e0c007aa505e02d5182e04ea880075261cc699131914ad08420401083b9408de162a906583400e53ca71044669c400a651e0064790ef3283b4840dc2b24244a09d15a0f0380ae09e0895489f3344f81f01155600c5c191122018899981847c104096000a14e483102ea9c1800f54a0bc05aa305c09d5101a10c168d0800ea4c699131914ad083803c560544010c70580ac1c81e362000a230e6848f81e92900e394a897e45e404200740009218ca3e68cd49a60391e0008471061181207e00103c860981801923c4d08f0018003a931a632d09a7b4468cd29a935769a3c822807032544bf14d2f41003a0023a4124458fd05a2287d8012066000075247cd11a334a6a4d341b4511e200865834092188168331981d800144634d3dabb4d06e3c0f50651e43c05095f1e228851965000c3a570a5684ddc90a1b1e428c10965000295a147a0e247c430f2,
0x13b08354d2ac1580fc119a800a9e805225432060150f004aa8400285008bd0b29c93fe80d011ec212003a95698cac398d3220784ec8f803042800908165422e0840ed0340257a0dc0f20e8a8806226168cc0c23e08201e81f54c001428931f6228008340484fd0c8180543c00c9c906205d5383001ea941780b5460b813aa2001d498731a6440f09d8a521200c5c10b074018899981847c10418f13c0cc1681a012bd01e80050a2643b8630023f02414f016a8c0faa62a20850005a2421341baa80a004555851026ab83501255447c052254320601c8f004a72550933001d4ab4c6561cc699103c27a250018b82125640d02916c96004af41281e41d006226660611f04100f4002850ce725032050012ca5c978630688d307068e53c00a6b3004603f8800684c89f91f0148950c8180583c0129c95424d000752ad31958731a078504a70010842b01f8233500153d00050a0117a1653927fd01a023d80001d5698ca0f04f45b14847c1183f158004828ca000a14022f42ca7fd01a023d86a00293f29c9e805225432060158f004a72550800ea55a632b0e634c881e13f12200c8fa0017065048806226660611f04106487781a3529b004af40b42580028512a7241881754e0c007aa505e02d5182e04ea880030e634d09a70a527e35005225432060158f0392a849f88b2086001291622e1f800752ad2c398d3220784fda794e00e53ca7000490c691f24048555cc0003042800908165422e05689d0340257a03c0f20e8a88062261690c8863a23c0129981847c10403d03ea98002850763f4008183920c40baa706003d5282f016a8c17027544003a956961cc699103c89e2941b13f09868d538054f4001428045e8594e49ff406808f600013cd3c520d400431c1602b0720a80014461d11c43006226244860d727ea48b1a9b55a350c50f3220a8c6b0af0e2449550860380d55081d0f80153d1a30981d4c000050a0117a1c9,
0x1e3c42507b1207a5089e8250042343102d0663303b09f3344f81f0010462745683c06465c360300e02b82789e21600c5c079074018899981847c10403d0340257a00050a1341baa80a204d5703134203d5281754e0895494f016a8c0faa60d404955050022aac10a00242168178cb014894e4aa1432060430d01e009400752ad3195873186440f03a00120c238198490000e81e35269a504180012e8418470330920c0a20950761384b84b001d498c03c47d2da5ccbb97d30261b4635a0c40100c11a1883b02d0660901a0014e008c007526300f11f34669ad5da7b4a6a4d50a003008a01c0c8e6152534bd0400e80080608b1fa1207e0614de003a903c47cd19a53526a85001c82307e08cd40054f4001428045e8594e49ff406808f60006c22785202f0460fc6580050a0117a1653fe80d011ec3500146e14e4f402912a19030250430d01e0094e4aa1001d4ab4c6561cc618d02e00e390be0f11260ec271542a66150885855a1003a00115812c002852080895493f29e07d53021400168908165427241881754e0c007aa505e02d5182e04ea88d0a19030218060f0032003a930e630c681e14014a370038191c85f0788ed2103704e8ad0781c05704f2a854cc295c3362602c2ad008594200740025d05609e21600c5c079074018899981847c10403d3580257a000ea4c618d03c2808fa584b69732f8bc34f0e0d18d79040fc6000ca2e2f64100100c11a0b419824068003a93186340f0a023e69ed341b8ac002108560000755a63283c6c032cd502603c218040a00a60695d8095e8408002850287242683755014008aab0a204d5706a024aa8658002891958731a07a250d502603c218040a00a606804af4204001428143921341baa80a004555851026ab83501255432c84943032210e380c0525c12d1261f449c00008007c788389100e094228811782ec5d0021a05384889423e003a95698cac398d32207842400a74,
0x10883ec4509304ea881a02412a05d5380047c2949d9ad0320641c000492030060380005140c0180700001d84437e100004300520a435000ea60e01c06a00084c218440d4000878400861a8000070740bc65943032210b90b6018028492190302dc2805108022c022f42ca1341baa10740038f86a1641ac550615543503a8242fc0305b88b008bd0b284d06e4501d000e3e0f4280500580038fc470a214437000e3f52c200402900038fd4b480144011ca2280ac1c82a001c7ca04470a001d152c50a41bc0071f47c902a58400040308a08f15637c5a2ac0c61dc4c81355c76d3ca1734cabc008233422dca101654219c05aa307603d52897024aa8182694022c55201409c0895484b03ea984583158c1341b800e3e2941d05e010598d60095e8018899981847c1040002ec294d78310e46f95d25216c1400000821400c17008116050201022ea72c268372e20c52aa1e4c08909503a0a214c3a25b4420541c1462d40b8a181910871c060291e85a44491535a038220e11220000410a007c7828008116050201022ea4ac268372be0018c03d27e0e800285010050e4920144134428a1146085000250201501d0822cc06cb21bc3766e8dc9b200c44cdc1b736c6d42801e18e7708116506e003a930e6300f5b01430a21a0d10054f40a15300050a0117a1653927fc26a0206e001a6dbd1480940311323c3b08ea3c2389250d1b05e84c0bf00c590324819b349000c5c1902b4040d10784004080e0355420140a27a0f61a04582504c2802683754c5940030e07ad0db034d4fa1400885055680c001a709a048352aa3d8000d1837000a14e484d06eaa02881355c1e4001ac35c698d108b000a14e49ff404000d71ac34c6885207929e02d5181f54c0018c17868e698d107014a100041aa008bd0b2800aff670d782545a390b488901a988952562ce17d751b100403014825001c7884a0f624cac1e94027c5081889b080bad72800,
0x1214000bc380704e28bb06d0a056d45803170674a081b2c8208578d82364688c8bd2cc00196b21728d51c49770900080c12f1fe1281b2a52e257c0a0482ec1982aaa3114998fe19f5440001e9ad62e27c1a05838e3d8138e10d40341d02e432110430181e00301a050000020850511641ac550615543503a8242fc1440a08b02e14c4201809a0dc0032d62ac39a183d0b0209418d52cc06cb21bc3766e8dc9b200c44cdc1b736c6d42c24c52c0140a27a0f4375351cf11605c2993609a0dd521652040e00032d62ac39a183d286144031133c2781411e63260742b2a72744280802854c00cfb851148164d41651d80985c28047600196b0e6865e1a40a16fa9f42c19d28200c8f0b8000cb5ca27a0d45dc289aa04c020021651406b004af4000d0db01af02e4a40c0343420e00b800010429a105001c100708f42e01a800008214c3c1a02f196110a180c10871c35018014894e4aa10686841c000010429a103c02e01c060451022f05d83802e0008523e0100f052834004060478ab1be2d1560630ee26409aae00208c1c067016a8c1d80f54a25c092aa0601102702255212c0faa603222c3c84d06e0000410a47c0f05294202e0080c08f1569114720e168ab03187748e6707001355c0042203407803d5286c024aa84c05855a4c8288ef3242580baa71dc62c018081706306a8311bc2c5521ac012bd0280f604e3843500d0740b8000082148f81e0a52846bc3c91502a10d11a224ba7d94815c4ea765100a601c1003016d1b0658190a91cc01c0614c1ec09c7086a0fc0e0010183985dca517801a0e8170000104291f03c274509bf38871c5dd3e86b6905001c8342985e00084406801c060b91001fc1c0020303289880062a8f81e13a284d3da44520a2004221772583b8c587619827c8683e022aac018081706306a8311bc2c5521ac012bd04581909a0dc0031547c0f05293b0a0038201c13800008610a83009c00814,
0x1050a9810057556618ac01c21e5940280f0649e805225392a840003c6ab0911f3424fa04c2805e2cc00c5c0004fae01c138a0d45d83801201c100628470e67cccc88914a4f48500310e2e004860001091c038a0d45dc088030102e0cb86c024aa8870d901a0c44d0b535022c0b84d06e0001e23eb2229407a630520240032d01a0341d1450d41c8440510220000400932c0c81681a012bd06c0a61c40542185d0b816c3601255400c10a000b44845c18e2723dc2305101a0e80983107803d5288b02e6841c02f196110a180c10871c3501e10c060052250b07255084d06e0000430e022008180705127b8b614709e08954aec03248c9123214c3880a8430ba1702d82313c63c1e81f54c27c8683e022aac018214004845c18e2723dc2300d07404c1883c01ea940d0095e822c2683702e168178cb08850c0608438e029129c954202cd083803c2180c0580d41440000861cd50168020301243107605a0cc30a6e00211054800078509a6b576a957411a5743e0542185d0b816c3a038286030421c70d43e82382e03c2180c058000021870030260084007e00e0300992324402cd083803c2180c0580d41440000861cd51202460320085caed002078430180b0110548e602a10c2e85c0b648c910810701a828800010c39aa24648a04c0380c08a2045e0bb0700011f03c28602c228070188c0bda344e68d53b80203023c558df168ab03187713204d570010460e03380b5460ec07aa512e04955030088138112a909607d530190008f81e0a535a05c031133c4634b0a970943fc97aa53d6654b12990d2604ea16c28eaa4fa9f451e58d4e2104ec768b712855a00cfb8b80a04080802854c0742b2a704015d55848148164d40713481ac551d714c388bf0240ea351550050289e81a08b02e14c268371ee1180683a2d45180a8430ba1702d851128210e386a432110430181e0030b2800010c39a185800c44cf91e73267c4cc93a,
0x10520080c12e25a000a114027d13c1380203002c1602b0720a8170000790911f3434f806c0101825c4b47f0e31f0118070400520805986d04e1982aaa304606c62aab0c00240380c0a41bc372190940d95282f04402c0028500805409af42ca7246d84d1b40641b8010881040003c8488f9a1a7c88c0b8031131ae2bc38912554190581405289414ea144f08d8b78c655c0680981004a404728a51120743e04c20a4c55381c06aa857702d0700080c0c815026c7a85f0121982aaa3000a14022f42ca724ff84d4040dc001424f82904f94007291c9f38a2120a47a85f01c100628470e63a0838601362a0640020304ccc2009001090a13472800e52393e6ac09c838e80e611c139682965e4e68dd0f4a900486d1660801481c06aa84080252002300e87c098414652a705aaac00285008bd0b29c93fe135010370004313e0a413e0e52393f03606cb20831823005f8be2cc0013e17905a0188993c0a81905801a026bc1778380009f1bb93f714e01c11780521187c0e31fc7402503654a09cb414b2f27386e87a5480bc1100b000a14022f42ca724ff84d4040dc008440820b00380c1722003f8380120001e10c47cd0c521410460042204219e10416023000d0c1e1426c0088008440844d42082b044000a1343078501b0023004060670cd084004220410420001e142686501b013e0440080c039054000a113e28111c1080622634c690d10005d8ba1788f607c0d96410421c0491b2344645e9660009f0bb813032894e48130000f1aac2447cd080f08210e0240d9642364688c8bd2cc0780023e0792b93e019036590418c11802fcb301a0200a15301d0aca9c1005755607087965356064028154f4029508000788fa5727c2ec0780311312034c690d10f000c5c0500005d9c0382714ddc38178034b98fb8004f85d85087103222c0b83109a0dc0003c47c5d8528153c81a03d88b008bd0268370a87dc0901d0aca9c08810,
0x109a8081baaa2ca0001e0a40047a4861f7024040142a603a159538200aeaacb2800142d393e86a2ec004a48a82563c88008c00e030738a7058024c1801088608eb07e22e0e00f8060040001e35547c0281900f03206c0b2a10000f1aa8a50040a9200f91881c03487d5523a4750eb138098c815a056008100b30da6109a2ab020094808e514a4940e87c0985f4a816b38608c4900a0120042227b4700340380c1722003f838036001428045e8724ff84d4040dd5381c06aa841782e19e5940003c6aa504520062781500d00622604d79af25e20b41c000282dddc53807049f00100622635c320b04346c12c9c21ac2bc389125540680981004a4006481d0f8130be9502d6499538201661b4838e80e649c070401883e4a917f0d21f5549c53880b0048070181483786e4320042204144a001428045e87246d84d1b40dd5581c06a0bc0b0195425941683004e320e982e19a0080c01e04202c0d800078d549f14003e07c9c13b1362a03305554638c7f04a06ca94a917f0d21f55480108201c060520de1b90c844080024c4960340a88480780060a4ae80d1d29052109c04c0ad129c90140701aaa1170678af0a434e0fc458045e81341b9a805e03c0d8322ca0001e35588d13a254566c29f4180e714e0b004a6d0021080380c2ae558aa8cb08806c0003c6ab195b002e01e0c80c82f084338052252e61480380c1ce29c1600946260d67038036004221823aa72550800078d562313d03c0080c0ba230458d79ae0700001e23f0364ec9c1892c0681511df4fc3cc882a33c6634b091154a7b4ca962530aa40f8900f000c1495d01a3a4750eb1380981581c06aa845c19e2bc290d383f1160117a04d06e6a01782201603c1901b03c594200090000f1aac2447c0b13e9de0bc598003434faddcbc82b27aa10018b80340a40027a4e49d13b2786ee1b1c5319b12e01c11780540188991e23a470da1b30009e9392744ec9e0bc071,
0x459003554000000000d60040100098200c6a00300a0004f000154010000006aa0043a801000001a70030c200c00458008090018008a60044580109a0dc001ac0045f80c0050000080013a00601002af42ca000d78010060205c18726e004328165424386c80d0622685a9a81160500004d06e000528055d002400000286008018870122e0c39370021940b2a121c364068151342d4d408b02e06c0104d06e0001e0004a60000480061c0040704037a220920c300104c0028d2b67bc538110200a1530200aeaac389a400621c008d40122e0c31580320708789204402c17aa100a9e85906b01406c00285008bd0e49ff]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW2_sound F_6 c_K_6 11 c_Sw_6 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨2, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨2, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨4, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨4, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 5 => (20 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 4 f_6 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_6 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_6
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_6_eq]; exact lower_6)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (13 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨4, by omega⟩
    ⟨(fun k : Fin 6 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_94444__k9.Helpers

theorem PEqualNP.Outside.V_meta_94444__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439484091699034641885550605940258679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439484091699034641885550605940258679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94444__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_94444__k9.Helpers.lower_0⟩
