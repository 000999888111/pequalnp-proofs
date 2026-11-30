import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94092__k7.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (4997898911380473582765397579071 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (2101679826106231 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (22369621 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (8191 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩], 13⟩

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

theorem upperHalf : HasCircuitSize 7 f_0 7 :=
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


def F_3 : List (List Nat) := LinkN.enc2 4 3 (LinkN.rowFun 4 f_3) (List.range (2 ^ 4))

def c_Kw_3 : List Nat := [
0x10002040000000000000000000000070000001000000000064c1114a000000000000000000000001a000000000000000018f17c040000000000000000031810c4b800000000000000000440b8000000000000030400000000000000000000000000006709a000000d30006609c000062130cc800000604ad0000944a000000000000000002c6000000000000000000000000088927000000000000000000008c24c000ca8000004dc4580024049400000000000000002c40000000000000000000000000838000000000000000000000085000000c9000000000830002421a800000000000000000000000000031a000000002005740000000062800000000000ae000000000bc800000644288000002e45e0000000000019a000298000001425d4000000005580015f1520a8ba0d50002e8528a72bc2a82c8000000004a96615e000000000000000000000000000000286000000000000000000000051000000000000b6800000000be03c0001b0ac0000000000d0000000000000000000000000000000000000000000000000000000000000000b6000000000171230001a4000000000000000000066c000000c85440000018200000000000000000000001080000000000000000000000000380000f400000000000a7000300000000001dc3b4760eb00000000000000000000000000005000000065000000000000000000a60000000025e000000000000000000000000000000000000950000000000012e00000000129000000000000004b4000000a40000012b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e00000000000000000000000000000000000000000000000c7000000000000000000000018b000000000000000000013607c0000007a0f21e03b8000000000000000000000000072000001490000000002b32e5207f9470001405111000000000000000000000000000000000028a43c00000000000b794621c000000000000a0138892fe5f8be800000000000000000000000000000082800000000b7000000410000000004885c196206000000000000000000000000000000000000000fe00000000000000000000000000e85b8c2312620c380022e4588a914000000000002c20001d94f2c0000000362ce00000000000000000000000000000000000000000000000001570de1b8368000000000000000000000000000000000000000000003523600000000000000a80000004700011d0000008f00000047c00070000000000000000003080000000000000000000100ac2a400000134000000000191505504d1350004cc00032000564618000000000000016c000000000000000000000042c00000000000000000000004380000000000000000000000880002ec0e8152644c498000168000000000000000000000040800000000000000000000004100000000000000000000000830005cc0c00002800000000000000a5800000000000000002000000017e00000013000000ad80000011000000000048000980000003009e13a2704d800000000c3185000000000000000000000009e0000000027800027000000000000b0096610c1800000000b28000000000000000000000113000000000002e200000112000000000932764e89c800000000001640000000000000000000109000000000000005c00010800000000000128000000000000000000000000000000000000000b200000000000000000000b1000000001782ee2f4bb000000000aa94d000508000ab0c6000a082d0ca1740014005800000000000000000000004fc000000000009f0000005ac0017b124244480000000000000000000000000000000000000005a8000960465e834000000000a985e000000000c0000000000000001040013d0d65c82f84703e0280080301000802806,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003243904600000000000000000000000000000000000000000000000000000000e2114000000000000000000000000000000000000000000000000000000064000000000000000000000000000000000000000000000000000000000c13228c0000011a4903d848060000000a40b816c2d0000004688c9181f0238000000000000000000001c3e0fc1f63e87c800000000000000003d0798f10003c8780001de00000000000000000000360d0198c511e228248c60fe2106387e3201f47e8000000000000006e1602b8560cc2b8569692d05303b02f0ea0948690c1a00786d8da1b2000000cf1ee3d87a80000034804804016000000741b03a800000000000000001d200000000000000398d41ae000000000003a000000000000000e7000000000001cc0000000000000072800000000000001c800000000000000000e3000000000001c40000000000000070800000000000001c000000000000000000df0000000000000037800000000000000001ba00000000000000650dc000000658cc19a3386b000000000000240c40000000000007000000000154000000000000b0d100027c108000000001300000031000000000000000b500000000000000000000002140000000000000000000000218000000000000000000000007800000150000000004b0148b300000000000000000000002020000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_Pw_3 : List Nat := [
0x105c8003aad91b4b386a86b1944ec6583903b6b46f80039b0b004c1d2700d01d0990021a41006702ce804cb8713a1ac652d91b4af8668000d84d46e8010d2080338167404d1c389c0d63296c8da57c3340006c266228008690a819c0b3a2266e1c4d86b194b6c392be19a000361310f4004348200ce059d013270e268358ca5b23695f0cd0001b0978470004d44c9370384cc989312604bc97ba1040e58298680021b4439fb25c7e4969f725819c959fd25519c294632531849445f0a2a9493aa124ca7c92a9d2484ec65ad91b4b386a86b1948003a8008589a804c3085d0d09c03505e0009b89826a48c9987a26211c9782f27632c000092707f0fb1f83f41b44380406a0c01b85054c0614689707602dd001570e258360060720756c8da57c336ef99b4001d40043683a4e4411220100d9958951a001c678e019a378658dd00a2513984f4c64861a84984a481b604a6b824c800022062487e84e1fe135b291f6e0131b704b0680101b88a4d40980380a1a600e01035326479f691d32a471f791b32e469f983452a209c780d53a21dcb80e54a0c5cf82554c061d001555007dd101b20a0681d80b0d80188382e072076d68df4001d6ef99b5b61c96c8da5ac365670d558c3440057a3327349cc2d1c20140181901246599891000018cb26b00833c7000500606404918666240000063289ac020cd1bc0140181901245d9988f000018c926b00832c6e809332458cb91532a450c991300066a040dc03c72c199c90647144710411a4dc4606c00c71c64d7b1a673c3a5ad1be8003addf336000ff13939835c011010943fc890fd222db424b69220d9c458340080dc451031130d087c3021d0b886c2c1107280f1c9198714231cd2184148583b016a7443b9701ca7c4339910aa848539b212a9418b9f04a1b0031c719241c1703903b6b46f9cf0e8b586ca000eb77ccdad21aeb406b2ce1aa0009cd7b1a60087f9081fa41db09066be2101a00406e4148184820220e1410484c40e1210207602d4a88271e0354b8817222014c9017264003600620e0b81c81db5a37d650d34001d6ef99b590349630d10004e4821c91980101a83006e3fe1b8fe8403f41d80b5221fdc580c54c061d00150d80181c81d5b236900075bbe66d610cf0004e4e38c900440c3f1010fa3fc3e0fd1f841c175ad1be0001d10438a118231ff0f67f47d9fb1f47e47c9f71f04e07ba0319977ccddad1be001000751ed6b46f80039e1d07adad1be0008382e1e96b46f800072074001350284cc3d13108e4bc17b9701c1b00086702113c3c9fc08c7ec6f1f91ba7dc6e0690471b0649ff0e84dc122010ea4e41757a03a4ec65ace1aa1ac652be19a80c662dd1b6002d68df0004cc0993108e4bc17b8f01a1b0008670204d479c4f0f04e4171370495e80e8690471b0649f71b87e46e93b196b186886b194af866ddf336b746d800b5a7ec6f0002620489782f716030360010ce0409a8f22663c6278772720b89b824af4074348238d8324fb8dc27632d610cf0d63295f0cdbbe66d6e8db0016b4fc8dd01ee200886c0024b8000670204d4781331de4c47744f0ec4e4171370495e80e8690471b064ac019c1ac6513b196af866ddf336b746d800b5a7dc6e0463fa3b4fd8ec3f23acfb8ea4021d4ff874af4075018cc0016b6360c91d32f8648005ba36c744be1920016d8720e52f8648005b236873cbe1920016b0d91cd2f8648005a836072cbe192001690d71c92f8648005a035871cbe192001670d51c52f86480059835070cbe192001650d31c12f8648005903486fcbe192001630d11bd2f8648005883406ecbe192001610cf1b92f8648005803386dcbe1920015f0cd1b577ccd8004063306cddf3360009d8cb1b177ccd8000d63286bddf3360025f0c91ad2e86aa741a92f4698060e6a98694bf0e55e80e8381a2b60685ac19e1a8674b319b2d4664b71972e4654c1192002ef99b,
0x1194c8c188010d20fdc78170ce0422b83e26c0022783d52a1a49a8dd2662289887a25e11d468b884a2dc3687783a2d9318684c018d2d83c65619d9405d646178358ca58c3455f0cd4001d49d8cb0007341a8057d4fc89c0cb04e008819702025bdb388b6be2121716e84c5b53616c4c85ac020050062a19f8626685a9961691941353b0388701981a00406e1307f84a1fa1248281a55007d518b553e2194d8b352e2041d80b74406dce8b4732215ca8b2722200360062701e00483b6660bc688764d609c0380a1a600c8382e072076d68df5b61c96a0d85a0359660d459034aef99b4001d40057a39b0b01280932a5a0c996719801ccc83532e5986782b8062519d9650080140184b00e028cd8080120ed9982f1a600d3984f86a1e55401f74406d530187400555283173e0941a00406e1307f84a1fa1248281a5462d5ce8b45362cdca8b207602c360062701e0688764d609d00075bbe66c1c81d5983516a0d8b5a37d6b0d95b23696d8720015e8e6c2c194134011032c8404b1b6b2c4d8cb090705c0014d2a22083f07f0370980d4cc0098062b8cb8656740ac67007326580ca95f19a1920315e8085759e0a94ec0e13a02a87019a1b0303360200483b6660bc698034e613e1a87920a0695401f74406d530187400555283173e0941d80b0d80189c0781a21d9358274001d6ef99b5ac3656c8da5b61cad68df0015e8e6c2c19400c1a84b0080d4258372b8dbc26b581620ec05a910fee2c062a6030e800a86c00c0e40ead91b48003addf336b08678002723fc2500406a1301b95b6e2139ab0b007602d4795a71203d5401f74406c360060720756d8724001d6ef99b580338001391fa1240110315e404250fd09c3fc26b6d092dc02636e0960d0020372b241c1703903a0001d2a454eaa4824350f20009b95826a050998132620489781173e095cb80e71e035c580c71203c360794e42b93a0a6004014029578080ea010357f4558cc00932e194ca8ad3262b19e02c6740ac6700719a2206588700e028cd8080120ed9982f1a600c9d8cb5ac365670d558c345610cf5803380057a4d43409c07800a00c528052aa9e430277156e9430ba30a81a000867050e5c0e1360004d46e9331144c43d12f08e1b43c3402a8cf8550070150206e19b010b746dadb0e41ac652ce1aa4ec65800af49a80413819a22054a742a600802936000014319350284cc099310244bc08a610eee800ab9701ce3c06b8b018e2407b282a4cf43213b196b646d2ce1aab1868ac219eb006700000c0209c0cd0da1e0542762a200802936000014319350284cc099310244bc08a610eee880db9701ce3c06b8b018e240786c0f29d03c33f0c4ca02e8070144ec65adb0e4b386aac61a2b0867ac019c002bd26a0104e0658870021a410067050e8053b970384d8001351ba4cc451310f44bc2386b194b646d2ce1aa4ec658004d44e13a86c0f2004348610ce059d206070e17c9b00026a3749988a2621e8978470da1dd301507e053cca0093320e8cb94e4b6536028a64f02940100500a2900380a810370cd8086461799405d678171a014c32652c358ca5ba36d5f0cd27632c0057a0104e065a740f00009a81426604c9b94a2620489781172e039c780d71a525c580c71203c9d8cb59c355630d1588341610cf580338001384c21b43b80719e2446689019623c000d21a0ccc1780220628c8085b1fe1687e85920a2881d09906a0bc9c88238e520e494738a51a1a8a18380e6179458625121c83886e0a9398584b40dd369434de5093b8a04ea0a404036330024cb85732a158c985567c5059e1406744fd9b13e6684f59193c336020e58884d609c8382e0015e8e6c2c1a21d8011032764049d0ff2723f49c36f26ed909b2a713ea7028c6913d1782986800219c143970384d8001351ba4cc451310f44bc2386d10e7f43c9fb0f07e43b9f70ed1389aa8c0a00d8021050349ac13907,
0x120220c6980383a018e680b2061209c8cc20a0c87e80d0720750007557c3348382eb5a37c0057a0127241d00f08697420b88084c9020066094328038d108a33c220cd18e34c019cd0164d8001351ba4bc239331144c43d06d04e4e466105064b006713b1976b46f800af4024e48fd01a10d2e841710109920400cc128650071a21146784419a31c7e0021fe63c1d80d26c0009a8dd2662289887a25e11c36827272324828c4206314808c61a600ce680b5803388382eb5a37c9d8cb0015e8049c701c63a2998d0cc1294898c1a21c4678706b02c47f0021fa1646980339a02ce280c202318818c520a3109c8c958433d0007520e0bad68df0015e8049c7076034c5c513141982528f3124e4248d108a33c223561600e8230fc004414471030fc4043e8ff0f834c019cd016b00672000ea41c175ad1be002bd00938a0300f1cb182724c41c730e714c31cf0e8000e641d00c008819852026107f9831fa609b99816d86001b00420a0681d8065481495597f8cc30e368230d00043382173e309c781726c0009a8dd2662289887a25e11c36827272208e58c186e0aa1a8a18380e53a8294e61613182d4b40dd9e02c6740ad950226461a86700f0100140280c0060641a8156660bc688184d4098e497e38e5f4e297c8580940380a1a600c8382e072076d68df4001d56b0d95ba36c358ca58c3449d8cb0015e8e680b00440c519010b63fc2d0fd0b24145110705c000e21c6390024e503b00c1401b00451a25c1d80b70e258360062700392f8c08380e5930bf4b40dc660076460c46580d0720755f0cdbbe66d00075000348e68d00680246700f17c4d80038a17a4d46e9331144c43d12f08e1982506d04e4ec65ac219e000690d00123392f13801c10c9b0007101089a8dd2662289887a25e11c3304a0da09c9c88286e0aa0e0394ea0a52e8414b40dd9e05c6481019185e27632d600ce000348e68d00123386580d062c881e0cb0ce9682fb2a0d0e180b1360009880d86606a4d46e9331144c43d12f08e1b40fa741724e470c04074fcc1a3eb0de660049970dc654369930d8fe83599b010ccc178d10309a81342c04a34c01abe19a4ec65800af47340280c0004dc5d1350284cc099310244bc08b9701ce3c06b8b018e240793b196b386aac61a2b0867ac019c001359380da07c0bb8e0424d80006606a4d46e9331144c43d12f08eb186893b1960009c2754c41b00d8363300240497b32e15cca8563261559917a3360200057a4d63440c04b010014028200060659982f00e028698034d409a160250015e8e68351a0054038cd15432c2e0cf058cfc5033d0529d81c2740550e033436060aa00faa6030e880dba002a1b0031380988003addf336b646d2db0e4000e68351a43400484b00e334bc8cb0ce000690d019ccac1d81771c0ed3182d26c0019502226a3749988a2621e89784719c128368270ce0422783d51a12c9d8cb57c33500075000348e68351a00249c04c0344100103b2f040cbb9012ec3fc5e0fd2ead505ddad1be41c1700039a0d54684b0c4cf8ba0ca00e9dc558cd0c8e8c2a33c2e61a000a7506a4d8001351ba4bc239331144c43d06d04eb6c3906b1944ec658001a43400493819c1982503e52a1a62b03f84a2dc340014c65c8338214001d5630d10d6328001cd06a1b09bb8e0760009a81426604c9881225e0449b89872e039c780d716031c480f27632d670d558c345610cf580338000092701b41380026e2e89a81426604c9881225e045cb80e71e035c580c71203c360350ce0422783d51a2e20e8b64b60f19183119609d3a0b92723860203a7e60d1f586f330024cb86e32a1b4c986c7f41accd8084d409a160256660bc6980327632d670d558c345610cf5803395f0cd4001d40057a39a0d46800504029dd082026c0003400126a3749988a2621e8978475b23689d8cb0d6328001384ea1983603500e33c350cd2e2000690d0,
0x80027632c988052660189b8032720109780226a01c000001ba1b40080026a01c4506d002000998060f41b4008002620142386d002000978020ee4e40226000400036801334018008004c000869d7a0040009c8040495e80100026e00c39d7a004000030010063440093901e73405800af4008001351ba4cc451310f44bc2386d03e4dc0126a0f04ec658002715e8680030126641b1970ae6542b1930aa66c0400900e002bd0d1002181d28614f0664340010080143681f006065350786660bc0380a1a600e040dc3360209c80f39a02c048070ce0116e8db0d63280057a26e340010093320d0cb86e32a1b4c986c7e41a1fd06b008014018196560ed9982f1a20613501c4c405c9b00026a2749989c26226c9789a72c0a1c702170c0580380a1a600ccd80827203ce680b01201c6780227632d670d558c3455f0cd0015e83380402ce1c2f86606a4d80025b0789d0521351ba4cc451310f44bc238041c01b40fbeb0de9a83c1980123444a9970ca65456993158cf01632a044c8c3500701466c0413901e7340580900eaf86693b196002bd0cf0042bc810026da6608085b0740101a8695481494a03e8cc30e2b03f0d00043382106e65dcf8c271e05d5389f4e61613182d8d20347f8701fa1119d02b6540886701126c0009a8dd2662289887a25e11c3682720a0ce1b19684a654e501e392018e380e38a0309c80f39a02c8382e072075000755ac365630d10d63289d8cbb5a37ce78740015e80480700e3345f8cb0803440c327180c9420a6a0389785f25c086e581438a17ae202106602034c019360004d46e92f08e4cc451310f41b41393901e73405ace1aab0867ac019c4ec65800af402467011328a702883a112d904945e0a6408013970383fc388fd08a9ac0c1011901a0008d009434c019050667280f1c900c71c071c50184d8001351ba4bc239331144c43d06d04e4e4079cd0168003adad1beb386a90705c1ac6513b19673c3a000af40246706602035cff87bbbe66c001cc27203c10866002e3c0b86d1184d8469ff3269d414a6305acf01632a044414199ca03c724031cd01671c071c50181a44f2c61a21ac652d91b56b46f9cf0e8002bd0098d233c068174c60b5c703f6540883400119c128339928ae0f94a9911a2321ae0932000087f85a07403c7e80d26c0009a8dd2662289887a25e11c36827272330828322061206980339a02ce380e58c344358ca4001d48382e27632ed68df0015e8049c900c0101b99006a2ed4603d89c0403304a1a21c4678706aa2f07f002]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_Pw_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 4 ≤ t :=
  LinkN.size_of_unsat2 4 3 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 5 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (13 : ℕ).testBit k.val), by decide +kernel⟩
    4 (by rw [f_3_eq]; exact lower_3)

theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide +kernel⟩
    5 (by rw [f_2_eq]; exact lower_2)

theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 6 => (4 : ℕ).testBit k.val), by decide +kernel⟩
    ⟨(fun k : Fin 6 => (0 : ℕ).testBit k.val), (fun k : Fin 6 => (3 : ℕ).testBit k.val), by decide +kernel⟩
    6 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_94092__k7.Helpers

theorem PEqualNP.Outside.V_meta_94092__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4997898911380473582765397579071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4997898911380473582765397579071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_94092__k7.Helpers.upperHalf, PEqualNP.Outside.V_meta_94092__k7.Helpers.lower_0⟩
