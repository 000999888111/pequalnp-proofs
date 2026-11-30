import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95676__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (22685493823062885048885163944723158335 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (1239357648713749823 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (355931455 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (5431 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (288559423 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (4895 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [14]⟩], 15⟩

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
0x1002250000089000000000022300000000f3002220000000000000003c800002210015900000000000000000158000000000000000000003c400000000000000000000000000020427881573c21f2b8ad000003bc00879563ba1d000ed555540000054cec00000870ac00000000000021b09952868eb0021900000002180000085c000000000000544002ac00858803a8008540085213002122a81a540a93a54f53a118400083c00534485320e0000052c00000a80020d1fd4a83000000005240082c000e81d29c331f8e839ce600000000001f4000000000000000000000000000000a600000000000020a824000000000000294000020800000000000000000207000000000000000520000000051c0000000000e5184e41f060518000000038c0038800000000000081a05000a48100051400000005107b000a380d4300000000e1000008080000000000001ea015094100000000005007911ca23805f17800000001e0004fd3e4f60000000000777fdfe7f4df28400281fc7ecde374dc1185d0013c001fa7e5f87dc0000000000000000000000001f67d5f400000000007ccdb0000000000000007c9f100000000000000036800000000009f0005c4edf000000364000000000000000007bc007b800001ed4e9394e07600000001ec7ac00000004dcd80009e7a8000009d7a4d71d49c26c004d8007a1e71d1e600135358000000016c00795e4355e378934001e17813377c0000000001de0000077400000004c931000000000000000000007700000000000003505a000004c000001db0000000000000004bc0076845000000000076400000730000076072269d74b800000000e400759d5751d311000748994b45934c320141100c060200c004020100b,
0x13f8000000000000000000000000179000000000000000000000000000000000000000000000000000027000000000000000000000000000026f00000000000000000000000189b800000000026d9b0009ac00000fd00000000000026a00000000679a400002680000000000000000a40000000000000000000000000005e000000000000000000000005dc8600000000005da675d4fc000120ed749997300265990852d8000002300000000000000000000001720b0000000098e6298400000000d0285c5709825f1986521083000005bc000000000000000000000000000000000000000000000000000000000000002d400000000025e0000000000000000000000000000003ec000000000000974000016e2d000000009725b000005b4000000096800000000000000000002590000000000960fa000000000000000002570000000000000000000019256000000000000000000f920a550000000254000003e0b30000094e520000000063944000000000000000009416c0024f5ad6a938000024d0024c92e4a9240000000000000000000000000000000000000000005a64800000000000000000000000000000091c000000000168918002ca45000009100090c00000000000000000000000000059e42598000000000000904000000000000594009016400000000b10016358800000008fc008fa3d8f0000000000000000000023b0016112c4a1263a002398e2378d80000000000000000000000000003dd600000000000000000000057c0000000000000015e00000002358d0000000000000000000000000233000008c8008c400000f600000574b03d4000000000000188008c22f8ba2d570003d22c8ae2a0000056caf0015a002298a22789800,
0x132eb76c400000001bc000006e0dc9500000474000000000000001b0ad854000006bc000000014c520002e000000b4191b4000006c0000047000000000d8510fc00001ae000000003e2501b0000046c00000000f40d000ca0000000000001adad400468000000000000002b40000000000001ac000000000000000001ab6a919000000000000000002b300000002b200000001a9ac5a800000ac050abd18ab84fab5174591500000001a769aac00000aacc900000001a5002aaaa40032000692a81ac00a9ea668c0000000002a5a90000011400000a8cc7689a1a8aa144c93001a067c4e67912248c600000676a0a7d9c44510244000029e3159b66a9d664c40d4002429ca6c0043c8f660000000030c00a680000000002990000000000000000029800000001970000000297001960019565296000000029500000002940000000000000000000064e930000000292002916486a0008e309910000000190a40000000000000000000018f0000000000438000028f4368e4308d000000028d0028c00000000c142cc0a2cbf63800000002f98d0018c42909a2a894208c0018b0018a62400a228722d07000000010600000002862f6851a400000002f04da100000000002836200000000a080000000000000000000000000000028100000001870000000105a027f00000000009f80000000000000000000000001869f400000000010400000000000018540c00000009f0006100000000000000000000000000000027b60c0000000000009e88a000009e4009e0009dc0000000000bb001022240000000608ba2e400001810010140276002750006813000000003fe74600005fc88002739c8002e17e0f000000005f487000b70000000000002715f17b5e800,
0x1000000000000000c14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003047440000000000000000000000000000000000000000000000000303740000000000000000000000000000000000000000000000000012b0000000000000000000000302000000000000000000000000010cd110800261cf000004a9ce0c42b088170000000301c02ff000000000000000bf8000000000000bf5cd0000000000000000000000009342fcbeefabe6f8bdc00002f6bd6f400000bcef2bc400bc1cc72c00729c9001c800000000000000000000094cf4a52849eef71dc6715c4bb800bb400bb2eb002ea70ee9ba0000000000000000210801f0781c709c149897b9ee6701bf495be000000000000124b96e4b8dbd6f1bb6eae2161b9339b8259b70a810002e105857092e048c15b7edeb7400002dcb6edab6400002d801c0f05000b5ccd0380a0c2d600122b56d4000000000000000001b6002d30000000000b4800000000000000000b44000000000000b4000002cf0000000000b38000000000000b36cc0000000000002cb000000000000000b28000000000000002c9000000000000000b20000000000000002c7000000000000000b18000000000000002c5000000000000000002c4000000000000000b0ec200000002c1b02bfafabd001b5000001042f00000000006d2bc00121aec00000000000000000001b36c800001200000000000000000011f0000000000002baae4000011e000000000000000ae00000013000000e0401c40000056000000000000000330700005500000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2b094b0d20000000000000000000000000000000000000000000000000000000000000000000000c200000000000000000000000000000000000000000000000000000000000000000000003070000000000000000000000306000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x15300b9139b50de3b16200014869d098005300b9131b50a284d60000148695090005300b9129b50a28496000014868d038bc2666f40380e036258df924001d49a123f36e0112624b49492524000490cb6b4152002c00db8cd34a38477055588aa0519520a8b0c0430a2f4000d797536c0057f9b619a6a5038f123eb208a87b100049628086145e8001af2e634800afe1a4335581461e0475631150be200092c5010c28bd00035e5c512001084334cd0a014e0f95eab314a890d9aca010c28bd00035e5bd2c9cc028b80948ce2f60c4bc9b736c348dc042010c28bd0005606bd3e25800a489772ed5d6ba5742e72f600038273370004210cd34c96477055588aa52c1520a8b0c0430a2f4000d7a7936e004210cd3549747891f5904592d880024b140430a2f4000d7a7736c004210cd3509707811d58c4592d080024b140430a2f4000d7a751a43495d8cf5f6be97caf85eec297e17b000ac8bd2da2f60013f9795b25ec0017b244b60bd8000de334012ae19a254148ab0a8b0c1502102c0014c0404fa6d4291751a4aecdc1b736c0509117a2f29c160000f0e5ec012ae19abd5792ef6142b4092c50425e40b270000a602017b36a32d34ac4001e1d5597a004ab866af45e272ce4b0a158049628164e00014c0402f46d429174580003c3aa92f2470a800255c33579af0394720e3b0a5820014c0402f26d4290fb580003c3aa74e06d8692bb3706dd3817b2f45e40a122001e1ee827d5a69f4003c936a6d53e80078eb2968a7d000f1564ad04fa001e12c859e9f4003c158eb353e80077cb196627d000ef562aca4fa001dd2c45929f4003b9586b213e80076eb0963a7d000ed160ac64fa001d92c058a9f4003b157eb113e80075caf961a7d000eb15eac14fa001d52bc5bcc28002b5576b7585000362ab96e30a00028d4c2d46140031427d59c9f490814578b08daabb5b6b2d572d75a4a60661225beb015fabe57a003ddb0a,
0x13b487037ac4000a600c0a857e028179320b015cc092d30e0a4001ab14841c81a353041107f0430142e0c012d264160058092b20a4ab1030006ac5231430e48c5c871020035722e35c40038f31421a564060320763cc0800d3786ecdd0295780014c1b2442a00ee00a1722645c132130b24001ab148c50859562b261d1400d3ba0241482e36a0014c00c0642195e000356292090032640014c02e2b261d1400d0524c8da80c0642189600a3bc2e0c01d6578000d58a4628424818005300fcab1030b2b142820d4ea0e15f000356290848093bc02cf01df2647780010e8607740592e1a61648184430400087314634c80048db016024148711722a00c2bf1a61648195607eb14eea81446ae965000082a611b83c5785c0138c313e014910971b68d90c9fb2f400004871686815028eb56c0095700861489509a1240e320330ca5860006e2982f40003897913cac0d5237004ab82112929c53416abf2941ad5f14807caf4000715606a8528dc004ab8db039034af0208300ca0a8320211060584103306837000298058044490a157e32c7e1141c25e9620000121c5a19751b6009570d20720695e0410601941506404220c0b0820660d06d8005300b0088921beafc29085226500bd2c000002438b432e68d8012ae4480e40d2bc0820c03282a0c8084418161040cc1a045000a601b81709e17d628350443149e17a57c000048716865c50c80255c9641c81a578104180650541901088302c208198340b80014c06d05031ca12c207a0ac480a02f4af4000090e2d0cb79fb00a488fd8dc1b61142e0002ecd0a3da0b0001054c036432b0849a0b57a00004b1b6206ad1a8104708dd1b23500084a9a22811e8501217b002334870004fac39bbd7e0e089c018681760001d03c88d529a19e8040630f400400c07c0f01d036003a931469050d130052443746e0db08a1700030e2f11ed0a0005300b9141b50a2851600001486a512800,
0x10dcb087781258a009570420725580d2bc29c53416abf2941ad5f14807caf40007100c294320a6034af0320005300b0088922f4afc199420001c4bb30f06830c4f95606809c1e2bc2f40003897690027c199702ac0cc6e0000e36e4d50a50c8014910e12283f065ac4402688bb9af5825e82f05d0001c4bb4802f027c1a00255c1081c956034af0180650541901088302c20800071b726aad98a5066009572240725585301a5780c0328330681141526b0422100b0b50744480029806e05c27ac506a0886293c00a488970a11be514ac17a57c0003897661f204a100255c9641c95614c0695e0304d80a832033068170108840744480b26a4daabc002980da0a0639425840f4158901400149112e1421ec2f97a57a0003897661f2064695846e0f15e17327e0e8890a84be09c6189f2ac5e80007161f204bc92e206734001ab55c2a00292246e28c64066194b0c3d85f09e05c1bac514a4647e9205940014c00c0380095700861489509a1240e370b783306882c9612e150af0bd0000e2d08ab0f30121604c03b01425c1797c25a0340a8000e2c3cbb92c00e78c6a0bc3e2a50abab958e7cd4b8f2364b257e9b70063094c95200c34c070cc5081f0648b608001491237146320330ca5861ec2f84f02e0dd628a52323f4902ca15c0b8da8005300300e2bc004ab80430a44a84d092071b85bc198342585e8540000e2d098712e00e4ecfc9f83ee7d80014465b1906980b25c34c2c9020882240010e62ac6d9080326482c6e800684c3a3d92c416811552684ce86c2a2c30680cd2f0a6034af0e69032f400038b423562a0051862605608f2c805e0ec9680d0520c8062bc000a600c0a830eafc99098258000d58a420602c989862b0479641de0140bc1d92d01a0c8062bc000a600c0a830eafc990f30120a4818003562908512c0167449600021c418854131e604079a2b4548a400212a2e4b40800d1e60ec1900c5788d119a7b,
0x10320615f803026308a90060281f0648b60802b8171b5000a605080255c0218517a20689509a1240e190178150682ec411560001c58b839246040068f52021843395b2fc02c3908807012c2188701425c9900924211849011058afc3d0c70501b56106009e05c1bac50001905d2981425e81a0000e2c498831606401c1c8da52c8808f2c80e622c2385057c1684507e126af4f40130f60391301402a06436011124118502bf004ab80401a6145e81912c0681f4738e61ca0315e0822ac0003889f142580960340088e8250490908e400071a96209200e03445dcd7a8c3d68595aac100604c260d42ac010031c132055437ac4004ab80401a6145e81912c0681f4738e61ca0315e1c024a2596b1ef1b00003889f2820e40190d2721a44f00713e1fc2888308e140410130fc24c1307002e13c301842ba040068af1e815d6284c0f60382101404a250140c70f42242200b0e22647f8392000284b82f0660240a8761200ac1eabd0ee3141103557c1e4898850a4b00711141f832d622c2004ab80401a6145e81912c0681f4738e61ca0315e1560001c44fb1514000c6009d2184e00003a696d381b13f13e00c458732184dc0003a68ed381b13d10600c4505a0d24e80003a68ad501b13b10401c6a1e23c24cc0014428511c3d8071ac1d0c605b5221d486800288d39aa1426900f43280713c1a49c10c13626884000288d39aa1426900e42f82021a7b00200603e0780e81b001d498d34e286108080af1e86e44b8345c2b54ae0000e3474848390164bcc18721100e02584310e00087310624c598f0050660149109f2ac30c1383c5782846f83328cac5372b758c2804802b07aaf41c97a0001c4bb03400a4891baf6004ab80430a44a84d0920720628c64066194b0c3d85f09e05c1bac514a4647e9205940003217d068a60bd0000e25d84f0390164bcc18ed0aab10390881d214d6003809652c2188729202902932012484740ea,
0x10d81f4062bc1d8550a986f58819131a64058afc7d97618c18c542622e231031001120334888813989941d17a001d49a5b1068a6b1a4178b720a8012ae14e0f95e8300542b0092c502c0014c000358aa9560a06f2a98d509e0c80046699f1022f44e0200080180f81e03a06c6618a1220e8500390c418c1a8220c82c8278241205ec200780ba1795f17a00050da5b4568cc564009205a2a408abf010c28492604c25c4620011203344b8b51082a0b917a0006b18a96e2e05dac0d872f027adc0a0004ab81802a04205800298104000d609e54caa0d52aa5586b84900255c2ac2a2c305499842aa02825e810816000a60411b600a488490003585b8b8176b0e5e04f2a65506a835897004ab8181752ec680a017a15a0496282102c0014c0821a4000d658713ca99541aa0d65cc4900255c8781fac54300d96121041e0615f8003586a8d70a1104004480cd33843c005828fcdec320052444f89e8002dc5c0bb1788fe13c029220485ec9f13d338004480cd2202c8200320bc1741a0110580888d97a44c0640c2bf0003401000400c07c0f01d0362554c05008eaf80014368c6b41c8312f23389412724c5ec1c82e0005d8b71432e09f020005244c2584014046000a19762dc5c13e1780720c4bc8b24a8949289104a66740089019a1341700068cdf1bdb159020d0880b20625e4e31c538870cbd82e0022406684d0f0001a337c6f6c54bb8323702400027305c4d4458472360886287706413d5f06501c0941b2c204c0fd62819030afc018131845480301402a1f0648b60800d05702e36a0014c0a1004ab80430a2f440d12a1342481c320ba0722ec411560001c4481341141f8d682b1201d95e86501c0941b2c204c0fd62819030afc018131845480301402a1f0648b60800d05702e36a0014c0a1004ab80430a2f440d12a1342481c320ba0722ec411560001c58884f26c3003f9ae10a44c3cac00ca038128365840981fac5,
0x125a03411827078af0000d05300600ca2608011044a324f21081287d014738bf8140424286b8200080180f81e03a06c07897054afcbd000286c5988052372604118102b82bc7a10001675c388991fe000a180320c8298a8402469cc0800d1ea404308672b65f8058090461c844038096148850d70400100301f03c0740d80f12e10c43800286c59880050281001c8d1256338bd8312f22104908205c050118002869f04b8052440e5762ea1204ac689272f6050118002869f13b8920800e46892b2505ec0a02300050d3e279108344930140461001c9c21205ec001434f89d4410312f2718481c538870cbd82e0009f0bb8390625e52b95154e0a04a24e2d45a52688f0022406688e0607914281c0180800200603e0780e81b12a09c1e2bc0001aca603957ca601b2c22f40b80014335b2ec3e8241205ec200dd0b81150a000286c3a3d830014104bf8330c83b42aac4264024148e805aafc7506e5843bc092c5206000a1b166206ac1509c08c2441d00119a318318aa0a6b000417a00a488db0d24489645e82a20c354120902f696067b0a02c0c01000400c07c0f01d03605011800286d2d881ac35408448846042014910242f66d8692244b20e8180011203346206220c3552c0cf14e0f95e8086145e80b0391164d41000400c07c0f01d0360501186400050da5b106261488e150004ab8e51c838ec2960800530208290fb0fab00001ac3546b80b00255c72ce4b0a15804962816000a60410522e8249600003586a8d72a60fa0d00897a1242d4420003586aadc030004ab83e80c5783b0aa1530deb101800054caa0d61ae3542483594b57c40c00313356190168a957e0218517a000df0d783405a2a55f8086140c05a8841505c81a8220680441503927e2f44e09220c3541000400c07c0f01d036330c517a57c000a1b4b620d198a821004ab8558545862b4092c504205800298104000d62a65506a84f1ae06000957211,
0x15167a80181301e41c3a0004fade9c038e2ee1ada483c00a4292393f04015c0800d2bc614308670160242b1db4f851cd38fa3243641c04b01000c0980f18216c0027d6f4e28bb86b6aa0201e0052148392393d03e5b0c7a43556388198090ac1d8cc86220a1680400302603c460750009f5bc37a70c5dc35b4f0780158b2472760787b98947c66c3b8004fade8bb86b48e0e58980800e0380105b1821d4460030262f8b201b0e83580400f40018cd00004fade1bd37e714e38bb86b692d3daa8080780164181d2be41052118168650b400400c58c5f1be2480400695e30a51cd38fa324364308670ae02c04b036040541c04b0ee66c7b9880e600c5f8c10b601c0700f0040500027d6f0de9c538e2ee1ada7b550100f002b4a27c5012301b3321888285a00604c0788c0ea1d843843016024e81cf2540080a8004fade0bb86b69e0f002a46276050020062c82f8b11613164944b00701c0084e98d0062fc8389b134003a9349078c5da544c0100100300803e0780e81b01e25c001430042f44e046122204888a905aafc008cd3421e402922048240bd9b61a48912c8aa004ab8748300a6b00558545862b45601258a888d9aca0460504b820001d48a1a47010009570086145e881a254268490380035829011805244090bd87844c0640c141544288350280da1782e84d0220b15f80112033550a5512e214d70000dc1f5612980a21fc601360600800200603e0780e81b12ab00bd0002866b40a005244090bd87844c0640c1fd3f83794e85d09a044162bf00224066a9c4a00acd68001a0a604987e1144d00b02105418c850d72dc65c9da823ba0241180a39c2e80a0520400100301f03c0740d80f12eaf4bd000286c5818001120334630aa0a6b00d615a3686d40430a2f4002c3d9c35e0a81f14957a40c003113560842b8fe04604117a2e45a8b13900b3aa750e99d24e2000a1b110060500089019a6787c0110d82381817c,
0x1100049628f023ab187891f590568da1b500a488120902f66d8692244b296067b0a000294d78141f242d209a30f40013eb832ee1b523837634040038021b0a3c4e98d0e66202d105000511a5346688d481c8080066512388d1620100300f010654599170c0610ae81001a10918a763b015c0582a040050050b703e0240aa780009f5beb837125dc36b4a68cc398c3526acd691f03c008429230400066251d88d4880001d346078d552080803cc04010150100100300f0802fc4099f08c400578004fadf4bb86d6948f81e00348c91083a1108400c5f1635105840003a6940f1a4a430803d93f130020034de1bb3740038f32601000c858301fe1c4ac800e3c00c8682a1e61604c00021d04c0f80317e07c468b10080180f12a0040540400f16645c301020b20013eb892ee1b5a523e07891922003212080050b70b02242200000cc380231b20e074050b70b05f444844016024e81cf2540540380e004020078da52a5a06ca9248c1e8d18f92165940199531e9080027d7065dc36b0e6a4d59ad03c0089192281400604c1010b2ca0100303003c0500402a0f207440911166458052833ba0bc9900902a1184887a54a1808a81b32e34c0700f0f8ad0b71ac1f2a980027d6fade1bd37e700e0dc3389714e39ca9770d60e00181303e23458800ea4d25aa83c2745012183000e0380109637e490de800ea40f11f81b3d2a291f81b00e0380100801e1d0c59620280013eb786f4e29c71770d6d25a7b550100f002a460729141005b5202c40380e004b98007526aa0f09d14007290c0f80701c009729be001d481e13a2809040f00400c704e012512c003a903c48c504040570200347b1040c219c058090ac4c53f8a42302d0c99f207012c040030262309c80701c03c0102003e1c8440f52020780027d6f0de9c0386714e38bb86b692d3daa8080780158b247054040068561ec57c820a42302d0c98da0c219c042304ee38151a56,
0x113e5d9a480801004d0a85358053035abe4180f95ea1d0aab1007800072294058b00244240c86c02202cbd2bf008038250490901a00301c018af0078030280740d8100000f13e97761e27c0a9091600100704a092120340060380315e00f0360407c19d0022406684d0f00480001a0745e94c0200060500e8000789f4bbb0f6f802c218fe3fc078a180b2b22645c9d94f40840200e0941242406800c070062bc01e00c0a01d036040050b80764b40688603e0240a8000789f4bbb0f13ec5009001120334272ac2da3900b87004c644b38120ac03d6297a0009f41c97761e27d23b146340842f81304a0d96102607eb1401019030afc078000722841002551c5980200e0941242406800c070062bc0360404a0280d4004480cd3300ac1eabd2f4b08078000780e58dc878f827c0f14f2e64a416abf01e002dc0a503439009227160a244d819030afcb328d26e01c098023cc0941b2c20ac0100723d478a1c0f0bc3ca79d4301a36e0402701706eb150588f0022406690e2d609c8d00002ca600601c09801807abc2f40013e83703a049138320220b15f82223650c350280dab087204e02e0dd6281541623c0089019a438b5827234070260065780000b2980a011c07abe2f40013e83768c068050db05e0ec9680d10c07c0480061ec518d320e3c048038130043583a10729e0b55f85b18287c092c50ea230a886e58403c0003714a0583d8130040022380600c0400024901c0380800028a04c098100000ec0a09501e003a98100141053a033042190748535803b42aac4264024148e805aafc7506e5843bc092c502c0501180035803c5988d48a45c301020b202c1501d020100702a41f46a05a1aa36e0c0521a90062f03d80249ea6c0980801c03c318c61eea7c310c42d8698050b703e7e94d20a034af0178330120543b19a0eea783c9a11c4694008cd0700d05383e57a83835abe15414d60217238b050d06e5843b82aac4,
0x101e001a30000fc0000780068801037ac40080025f0050a2b000200096c00c282be00800259001126af4020009600000000153000c0009e0081940982506cb081303f58a0080c81857e03c0500014200c6800f0140005280100a488040e309c05c1bac51441a81406d5841782e84d0220b15f8011203344720b0720a41391a0381300300f5780000b0030280114c0092f40001e00a00002d4c0200002781c80402a00c2600401c128248483d00500301c018af00781b0200201480007827c048312f23389412724c5ec170004f85e40430402008c029220140340089019a0481583d57a0881aabe2f40241c8080009f04f83948e5e00a88302811c282be04a2501406a1445e9610210980180e00c57803c0009f0721b49d17301a55d499f0034ae137ab240c5e96380f00027c1c86d2745d40500524438c270170e00983493a58a80ca21a40cc6c07598e3da03d618011203340902b07aaf41103557c5e80017613e0e4bc1702760244d1080321b00884d0bcafc0780702600983b0660a040189792d45a44780119a23822827078af0bd1c21205ec170004f827c1ca472f05c40401755a5b43802632259c6d8b0212079010de00a4880d0210462684d90801000466812048240bd82b07aaf41103557c0540502f0764b40688603e0242b160008038250490901a00301c018af00d81001eb140000b5300800181403a5e80003c4fa0a403813004278348260e005c2714558a7b8c70eb360198d21442f4b0c0000b530080078000724e89e06d2de08cfa9961e46c4bc1ab410b240381300427c0a07f0a2b00128940501a85117a58400005a9804003c000360724e89e06d2e608403813004278348260e005c270e358a7d0cb0f23625e0d5a092f4b240000b530080078000724e89e06d2ea068279ff1bc660878002f0de5bd9760d60482785c08a2381383c578090bd90f0440d55f001120334cf0f80221b00c80f57e5e80027d,
0x201c09802000010028030000006c0010005040009d0000009f8040e60100013d00a1680280027600cc80030140022b8011800040500089e000458000140022580411401005000892014aa80501e001a90030fe00c0780069400423801]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_5 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_5) (List.range (2 ^ 4))

def c_Kw_5 : List Nat := [
0x1000000021885e160000000000000003861526a1484c0000052000002640084a118400000000000000000083e0e380000000000000000000003f1b9458360c00051000000006d000981b20b00000000001ac001400013c6a0020a00000000000000051000000000004e00000000000009713496000000c80000209000000f869132080020700206000000f4000f04b002050003181203000df0020237800002018000000000254001a0677fdfe000000c000000dd000947f4007f000000000bc001980050c937edfa371f936df80000000142368000000000000000000000000000000000000000000000000014100000000007dc00001407d9f50000000000000000000000000000007d13f7cc657c9f100000000d97c0d80000035c00000007bdee7b5ec000000000000000001eb0000000000001ea000927a5e879de6000007953e0ed3d0013c4ec00000004e9e478c000000000000000d6001e2784000000000000001e0000003540000000000004e400000000000077dde4e1dd244d434cd234537000d04d8cf338000000000000001dc0000000000000640000076c00001da0000000000000002400076400000004d4634d0cd001d80000075dd6188007540023c00001d400000000000000000000000cc4cccb4c82574d312384a2342e329d24c0007448c4bd2e001d0001cf739cd4b400000007312c124c900000000000000022dcb000c80b42c0e82b001ca725c871c00000004ad2a00000000c70000000129000000000000000000000004800128000c6719c51840031400000000000000000000007100000127001260008a70c00000470000000000001c27040000000180000000000000701bf6f889494c430c1c020160040700c0f018040080e,
0x1000000000000000000000000000251000000000000000000000000000164000000000000000000000000000000000000000000000000000840000000000000000000000000001c80000000000000000000000001630000000000000000000000000000000000000000000000000007800000000000000000000000001100000000009400000000000000016200000000000000093e4e0000093400000000024c92c0000000000f4000000000000000000000000058400000000000000000000002901d000f30016028cf2288f10015f28400578009280092400000000000000000000000000092000000000024700000574000000000246000000000091400000000000000000000a000000002440000000033570000000090e42000001c40000241900000000000000000000023f00000000008f8f00000000000000000015b27c000023d000000000027800000000000000000000ef8f0000000000000000005680000000000008ec00000ee0000000000000000000009d59000ed274ec3acea09a3a8e55855d568e0000000000000000000023700000002360000000000555540000000000000008d400000003a4000023400000002333a0e78c80000000001535480000000000000000000000000005455053c0000000000e6396318c22f8b800000e40014e000000014d530000014b0022d0009c52a2c104000000000000000000022b0022a14c701bd49002298a22789800002250000000000000000000089223000000000000000000000022200000000e30000088400520000000000000000000000051c000000000220000000000000000000000000000000000000021f0000000000000000000038946878000000026c400021d0021c86e1a86400,
0x100000000000000006000000576907d0000000020000000a47c68c000001000000a600000000448372c8000029700000001a21ec0c000000000000000444560a0000000000000001a1680170000044000000000d80b000000000067d9e0029643c00000000000000000000000029500000000000019da5293000000019ca4a91002900000000000000000028f000002c40066c0066800439992c0000028e6628d65e8c0000000000000afa2e8a0019600000000000000000289a200043400656876500064d9200055a190c6450ba15901e80000000000ae63c000018ea100000283a098d632810018b000000010aa00000027f0000000000424000000062a7e088009f5896200061c791500000000000432b67c000000027b00000000000027a00000000009e400002781e27700000001869d80000000000000000000275002742b0009cc0000108614009c8772ac009c5842aa709be6e60d82001816017f41c000000000000000000000000000000001da6d9b17e4180041435411030017d409010017c0d100000003fd7b3f800000009ac009a97a5e5789a400001775d9752a4753f6680000099c0000000000fc000000000007e665d0000000099442990005cc00001725c40000263988000000000261002600017000000000000000097c00000000025e5bc000000000000974000000000000000001d0000000000000970fb2a0000000029d6e00000000fa000000016d000000000000000000000000000000000005b00000000000005ae5b968a69640000000002585a8f900000000003e000000005a40000000000f700000000f600257000005a000958009540000000000000000000000952533d4000000000073000a500000000000025259d6659400,
0x1000000000000000bbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ee00000bb400000000000000000000000012448c00000000000000000000000000000000bb0000000000000002eb000000000000000000000000000000000000000000000000000241548aea222e90000021ee84852021885002e747d1e475b56d0006cc00002e66c8000000000000b941b000000000000000000000000502ae4b8ee2b86e06c400002dfb7add00000b72dbb6800b66d8b5c00b5ad5002d40000000000000000000017c84308c1300bf20d1c46d1a2f80000000b4c00002d2002d1b4000000000000000046208bd2f0bb2e881201191fd1845ecf6c1af0000000000002ceb36ccb2c5e1745c459aeb29ad2e5ac2e1ab16ec9002c8b1ec6456c54502ab12c3b0800002c1b02bfaf800002bd0680d06400af1aa0e44511000aecb7aeab9000000000000000001a9002b80000000000adc00000000000000000ad8000000000000ad400002b400000002b3000000000000000ac8000000000000002b1000000000000000ac0000000000000002af0000000000002aeab4000000000000ab000000000000000000aac000000000000002aa000000000000000002a9000000000000000aa2a700000002a6a96a4a8ea2000b600000168246a0000000069ea100000a80000000000014000000029fa78000005900000a740000000a7000000b5000000029b00000000000480000058698b40000004c00001a500000001132cc2300000a680000000a647e0003800000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f5bc6edba000000000000000000000000000000000006e5b86ddb600000000000000000000000000000000000000000000000000000000000000000002f4bcef200000000000000000000000000000000000000000000000000000000000000000002f1bc00000000000000000000000000000000000000000000000000000]

noncomputable def c_K_5 : List Nat := unpack 10 c_Kw_5

def c_Sw_5 : List Nat := [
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
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨4, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨2, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨4, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨4, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨3, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_5 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨4, by omega⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (6 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 6 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (6 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_95676__k9.Helpers

theorem PEqualNP.Outside.V_meta_95676__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685493823062885048885163944723158335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685493823062885048885163944723158335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95676__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_95676__k9.Helpers.lower_0⟩
