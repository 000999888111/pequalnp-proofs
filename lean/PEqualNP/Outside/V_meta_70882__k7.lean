import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70882__k7.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (17216961118282115818 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (2863179912 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (43136 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [0, 11]⟩], 12⟩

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
0x100000368001d40000000a9c00002010000009aa60f8000008f00000000002ea0060000002a500000001ff002a40540014ea316c000000000000a88005fc00a8400a800000000a7c8300064a79fea769c1a4000017e7f400000005f400000000012b0029b0400018c747f17c7ec000000036400408000029aa640000000a6037000497e800a5c0018800001f92e4004a8000017b00000001f87dc1e5e82a7d9794052920800001f57d000a580000000a5400000007cdf200000000000000028800002942e1f11ce93a4a917c1ef00178000a13600000290a3c00000004a0005dcb7a380000000001ee204000002d00000000005d8005d48e000000028d001ed201ec1ca8ca2c0000000a2800a240035c0000000a20a0a1cd6000001480000000001eb27c00000000000000286234517a9747a40000000a1400001e82d80000284a0c61a08001200014000000005cde70007fa06800027f5c88c799715c014094000027e7956f0000049c000027d9f1e478c00001e2278000016e9ecb540126495249ea79784d5350d32d000000009e2777800000000000009d87e00000000000012377dde000000016d0d9dd4880000000000009d40000000000b3000002c8000000077000000009d0000003d485db5b0000000000273768009c8009c400168001f40000000001d900000001d89c16b75c9d34800000009be6e000000000075800000005a8000026d3fcfe5a4fd001d59b1d45a00074cfc59c000026b598b1480000026a9a4000026847dd25940099c0059000001d100000344007400000000001cf58d623ec00001ce3e80000161271601a000000f9000000011e57c7c1ec00999cd579cc00000001cb728009955d5711d724290282e0480b0180901c0800803,
0x121800000000000000000000000000008400b9c0000000002e60000021400b940000000000000000000000076e40000000000b8c0000000384000000000000000000000000030002e200000000000000000000308000000000000b8400000000000005c0000000002e00000000000380000000000000b7c00b780000013000c10000000000000000000019add0000000000002200000000065414a687d350000000000000001dedc000000000000000b6c00000c0b6800000000000000000b64002fc00b62d7002d60000000000002d51700064d926459063c004d000b5000b4c0000000002d215e1e37c000006c000004cc00b44008740000000000001040037800250000000000000000004c8000000000038872d0000930000000000b3c00b380000000000000000012c002f8a5b340000000000000000000104000000002b86cdd0000029000000006380000000002cc0000000040634926318b6283f24400b2e1ab2800002c986400000bdb2000000000000000000b1c00b18008621785a15002c54c61484e12b1000000000000000000000002f0000004a000000000084400b0c00002c224189158000000000000b04000000000188b01030000000000000000000000000afebe1542f0000000000af400002bc000000006b4c0002ec0000000000000000000000aec543721083c6a61c00aeab9ae0000000000000adc00000000000083ab64beb5834000020c82e0aad0008260800000002b3002b200000ac6b000000002af36c00000006180000000000840000000000ab800000000012e000000000000185000000000028c004b400ab607000000000000206ab000816ab81000002aa00000aa4006112c60e030020200182070001d800002a860400,
0x1000000002003c00000000011353da9000000032e000002b4990f000000009340000098538ec000000005e000002b0cb5340000000930000008b6a32d000000024b0000044a4a69c00000002ac00000ca3af2c00000324000032b92511ca84f4400000000003292290f00000ca0000010ec9e480002707c0000000003262a8ea00000698000014c001a50001913800000000000052d4a00000003250032425c790cf230000000000003223232100247690000010d00149c80231140000000000004310b000000031fc7b1d1342c0ef1c00000000000031b225a300148001a2001a11c016111a091800c68000024551e4467e4300319003183a4c790800678003a00000241c5c00c586f19e4051800c54a94299d00000c5313000005140000000c480000000000000003a2200000000000008fe3ec463d510000031067000c3c3210c0000000000000030e00000c34008f00050cc650b0c0000000000000008ec0000000504000019b0030bc2822174000000000000c263a00000c2000c1c00314583119ac180000000000008e400000008e2371e3051b84221d40c1000000008db030000000000c0a35000000023400301000002a0004fe330000039d3e06000258004f632398000000000000002314f230000006670000000002ffbfafd39400bf0000022fbec0000000662fa00000be6f8000e465c000000000000bdd96000008b8000000029d3b8b4000022c00000002f6000000000038ef5bd000002f30013abc80000000000004e595000008ad0930c00388958a8008a62800000002f16500000000421071b4000004c89c0000226bc2ef002ee00000bb6ec896eb000000000000000ba8000e5384dc000000041936000000c6e900000ba22488e2288400,
0x1000000015a3e0000000000000000000000000000000000000000000000000000000000000000000046c0000000000000000071b820038100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000dff7edf400000000000000000000000026371400000000000000000000000000000000000000000000000001c40000000000000000000000000000000000000000000000000098a61df11a70e60000004665f70959460f70025edef7ade4000000000378ddf76dd4000025d70517dd0d03d8000000000000000000015855e5cdcf72dc770001c00036fdbb6d00000db36bda800da768d9c00d9b6500364d8c00000000000000000459bfd8956d87603d75f6fb5ed775c4575bd68f46f55596e5a3cc000000000000000f26f1bb965ba6e658d665726db895b58d5f560000000000000f16ddb66d6556d1b333cb05535554e54180710d4f06c8591e8ef33b5494c11d4f52d440000350d3f4ed34000034c0300506c0000114034010100000034d2c00d28000000094800d24000000000000d20000000000347000000000000000d180000000003450000000000003440000000000003430000000000d0b410000000340cfc000000000000cfb3d0033c00000cec0000000ceb390000000000003380000000337cd80000000cd7340000000333268000033200000000470a00000331001b1944af0000094000000ee00000000460680093c0000152cc0cd000006c0000015100000000240380000000001af6b9ad000000032f000003b5ac17c00000006ac00000cc6aa4e000002b80000150,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2f8ae240000000000000000000000000000000000000000000000000000000000000000000e23879915b00000000000000000386000000000000000000000000000000000000000000000001c871d1c00000000000000000385003840000000000e0c0000000000000000000000]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_Sw : List Nat := [
0x1050a888a9be5c4000382724e89d93c17920a0207815c2b64709b002428000019053062d0001afe3c8463d97738001ce1152290a157a1ce2542b59d2463d48ace78084b8819561c04068108b2a85525f4d533b2aee2d6e80035e43908977012850e7a2b3d4918040004b87008b002006414c182d664798a3b122dc909599e233a4f17280c3908510aa1642e281948b4014949703151fe494921230dc01ca9248000ddc383796f6dfdc3b94b3ad080400036c3e1139c022c008019052560038f30f62e0110520c41ecc80400036a6ccaea2522c008019053040038f30f6260110520d624890e48080006d0d90af00400c82a02001c7987b1100882d5982d41682904ab300084a9a2e5050a888a9be5c485d0b2154280003857f2f2b808aae2050a882c00a4a41e4000702dc5c0b91744e49d13b278e3e720052523621e4080ff24a4909186e00e549241c8000ddc38394ea6b7c142a21de1600819132063cc7000ea7670e41c86645592db726e2dc1b7b8b6e6b88002b25bad39710004fea89a6ae20005ed2934c5c400037952022cc0a905f068a88d7b3e2b045c7b00663a32d7033b03eb7ce43326a894c380104a4b75a1312674003c3ae2022cc0a936e6d6da1c59fb15ace88bb421ecc480331d12e87d9b8235c4cf800787556b7408b302a4db5b53676cae2cbd8ad6743d98900663a4496eb3908ab95a0000f0eaa5a1099300945b1011660549b63696ccd91b1b8b001e1d53b12692c48003c84a29458900078ed05a3b12000f11a0346624001e1b3f68ac48003c067cd118900077ecf5a1b12000ef59e342624001ddb3b680c48003b8674cf98900076ece59eb12000ed59c33a624001d9b37670c48003b166ccdd8900075ecd59ab12000eb599b33624001d5b346a4e2c002b5664d45c5800362cc1a838b00028d8eb4a71600314312664d0528b3069ecf18eb4b690c4889b3b1840cc082526a6cfd9cb36668003ddb8b,
0x122001ca9110140394f106e1684d401003364b949582d0186cc5795b010690e99ed3ec1759b29765ace14f32e67880127b405a833d6f91800082d0b1c80149488298e31e640c8b423e4929999f4496cd4fc24c66e5f4d533b402265289483fc6bd9f2153d473d3092a15ace8abb8b5baa4c002b095e6bcb38072a4440500e52ce1b85a13500400cd92e52560b4061b3416690a991c000ddc383942efc790800820e74c03952220280729e20dc2d09a8020066c904982238020000ce000ddc383942efc7886008214834d98072a44405013c0dc2d09b0006ee1c1ca177a6b45a090053640b4062543666c80071e420020859a400e548d21ec5f2478a39e644e3e0041d33c0000383796f6df5bfb81712e31c87524fad80bb90e218024f68072a491cf6aff160908b72252ba0003837b7205dc049093a6021359d32ce0008710c8607880480b4286ecdd258372014020d41a634859800ea4d82321c960a9c0028d41a63485980147e8ac0218c3407948387a434c7140a2a0ce86d91a8645a340a2b1442e05cb3ac762e01ca919d3c4890e48000e0de5beb81713d493eb602ee41c049e000a7805930c0b2c1c4e2372d2c04008a82120001d1446c0cb1a2b4969ad56b4c65456014021e06eedd9bab7400251454214600ad80480b42684908ac3001d49b0310658d16b421700a01078a3f1a834c690b3001d49b02478c88501680c36c6d4da000e3c84086a0b4a80e0ae02d0186ccd9000e3c8418710b380020781653a6395058a022047d7eab23da91d0024f6800090a000006be1571ec34801ca906e3800292910531c63cc81916847c9253333e892d9a9f8498cdcbe9aa6768044ca512907f8d7b3e42a7a8e7a612542b59d157716b74001af6efc7908a1600e548d21eb0dc3fc003770e0e30ba94800e548a41e90dc494003770e0e10b9a1500e548a41730dc490003770e0e10b89ea00e548a41e80dc48c003770e0e10b79cf,
0x14800e6a813f3bc0152f96c240500ee121286000a23516b20241e8e61e20240592e1cc63cc718300a0107f0350841f4438fc27a0043b800ea4d0da8b596bad201c03c29859cab38b154cd008b303a6604e71cf2f0400bd9fa15ace80331d194530322dd66c001becb53baa48a437b154cd0000a5e3c6acc08f101202c970e631eb098818300a0107f0fd27a7c0553343bc7751e1ff49ccfc00a600342a0e49811329440075214a6b4e980519a3f87e93d3e0778eea3c3fe9399f8014c0068541900082541998113294408b302ace2c880700687bcf70aa668003a91a63502978f9ce22094c38010154cd00331d194530322dd39ccd80037dea673c08b303ee17c1a0100e60399d05a01acf80305d63a2ac322dd66c4a0408006fbd4e5a1ce050a89ad3595c40013e2764f09e8ba9c8050a88de1545c40013e2764f09e8b99b300c264c0a5163a2aca601d66c001a4b61b726b4d900a4a42806403008c945bc98a6f062545a8a34a07011b3e00c4618e8ca03a33c529044bacd96e8072a41bc0027cb0ad2596f520d4df0d780663a6ac41141204cf00700f0420b99d0008b26b45224506e6a80093e1cc0001d03c88d529a199100a9e06a0d31a42cc0014465b190c80050086e92b89a2d03f09f0010343995a000ea4d0c1e24331e004368691cc8300003a690d0c1e24131c014021b94ac955ab355001d481e23f306014020f11fc3f4b40fc27c0040d0e656a003a930e6860f12398203a630cf94c0c8b759b00035a27c35a7d6fa5f41b21a6360ec092dd6700004fa7d35a1adc095c10486d9105e05eb759e00013e9f4d686b71256ca982d0184b49c8da1c6ac57e0080007397891e32c2c072000e3c0218eb2565200c9a8020064d88e00c26a4ac00000e3c021879482b660800212a2e470a411c00043a0992b05a60c95a02000849065172b60213215c2b60008710682652008b302ce4612f2915207bcf7000560aba578a5,
0x18a2c513d982010000781080663088809b0f612c33894000c398a31800a5a01d8120983716e8361861a99c00013e1b4d683748f1453db1927a0144e0d10005109f1402851309180800082ce003326e1ec3d00061d061081100109997b17e39a4e08087b0f412c1480226e4d41c12b0000d03105207a001874bd98b3265a4c29746ac7e92325c00196f5261c1c4728062ce0c06428f63a07c0b1a32e63947e8c917c39c883345bace8000712f04b8031670603214731d03e058d19e85bace8000711405bc7e9771500040d0fd3202d0020a001660c6403008c944030f15acb558e8c917c39cb68fe232cd16e800ea4cb5870712f248c0480b3044b8c7a0c3220685a004306003a930e078d0c7f00663a3245f0e72da4f59a046060320bb9095ba9440046588c1c4bcd691480dc7e8054d83f87e9681f8000a230e88e2d004ac442684908800490cb51f568140018b3b1d08c0c0640a024a70801ae501849000079014948918b41922f873910668b75288000e25c0b71781ca009188e500002003535862cb0929e23a8000874302480182e9dd3425c19b31d046070d29eb5bacf8000711405d4918060ba774d096f66cc740f8163467a56eb3a0001c4501731685203c9c2168029290ff24a490918002f01c63d910022cc0fb1dd0bacd8e998139c44ca291038288cac22222e8847b220001740529673021c07881166059c55334230ba0e0a232b08888ba211ec880005d014ad84880aa220cd0002b055c294788090163c4dda58372003a903c48450cc71d43c4000728021cc2549e2e5018334028d41a6348599900cc000a23516b2d841e94c01202c789bb00a4f8ef06d1383442094c31e6383b9831cc01000752686d45acb5d21cd20049e0010474830532c45847d0e20a86681e0090166e0c3000ea4d448700907890121039aa05049f0084ce578830533a2590cb88f61e0d40480b25c4f87e89a30c003a93436b24380483c,
0x163a6a4be33b000278d492a00c1748033663a534bd337000278d389900c264c025163a26030b38000278d191c00c26553a5163a5394c339000278d291700c264c025163a26030b3808ad00005cc3463d808b30254c7d6617315ace8e98101dc9789a10433e624e0ade2b087d6e14750045d6d2db33cb207b2d85b2674f080663a4486f90a2062d59c823038060498072a44d96580a4a4554de9141e6b888e2dd67c00123b0e0e0c553e2773720749e8116607dc14aa0358380a50d667a16806b3e00c1759b31d12e1958d2dd66e4a0409dd02a04c0030e62a9f2c39710da4d802b882b446c7b91a700555710101dc00123a7c4ee5bc8e0f31cab88142a207e2484b03e1201bc052524fc22c6a87805e1784114130e4dc0b9242606703389b1284b0510e11620143e887678b740982402a7740e8860a65a0c8936238030958001dc0240582e0421241c825032d00c192306a1081e05c31c5300205f01e0399d01b04e9442a8310280359f0000da9e80289f35a0dcd18ce05a030418a6010000e813a0000178f00820c4290520e6404dc320150266c89e80a4a4a0c3018f1ca4941c12b5ca030920000664dc5184709e0ac1504c0240ec1b0c30d40240582e0421241c9830f8014c714c00817c2a8310781700780e6740d42101401acf83e88704a065a033803609d28add0001b53d09f35a0dd87319322d6d711c80009e8382764f85d4c78961240a15118221a28c260120760d86186a2d01f19c25a4b2b881785e104504c38a61064402585310c0089a838256000199370a823c5d8090160b8108550621241c9831620143e88704a0640094c01e0399d01401acf80d8274a21dc20923008564e32630becf00392e2e204ca901e05808022b405ba0018709f2e26b5a427c27a0083616827a4d41c12b0001602a08f01202c170210aa0c42483904a065a01830be5313880f01cce80a00d67c06c13a511bc0018709f0db664d6837,
0x135a0e5239422785009f1af0149493e2332d21b85184c07c6bc6a87808e0ac0981513a31803952384003a903948ecb43838571ae449db496f8de1c03884f8750142a2702290110f25c4029291570dc24c0c06b04c1402207109a0b00f000ea40e52387070ae35c893b4f81ace112300817cec2381705359b9db4747f0d4b3b082074653360006b41c942142704049303380b8108550621241c800490d65963616a2d751f037376029291570dc3fc090ac67086122076114cd44f0c718232d9d87e1101944bb3713a3185f911666b74000a14f85c03806d33a9f58c92e000d19bd071300029291155c4790a3076114cd44f0c718232d9d87e1101944bb3713a3185f911666b7403952000c4c50a7d0d45c03817301202c811421743103486d0028ecc1800ea4d31a435448c0d81e14107413c052522aa6f48a0f35c401ca904c146001bf3800e05c13b8ff014948ab86e4309104f0c718232d9d87e1101944bb372ac1d845335040274630bf222ccd6e8071ca4941c12b006b94061240000401a0721d4cd0a90ff0006b0d58a1b9a9f13b10501202ce28285442481905105e3c9711022822c5708ec6782e86187c00a468600ac6701241cae6002068209231ee46cad00a4a41b8ac10505829455b3630629c5a0040e43a96b8c966833c080342aec9c0f06b04c0816e8003586ac50dcd4f89d8358ff050a887a35e6b8b88000704f89d93a1770dc0700c0dd26a18801038256000018342d00a4240986705407e8721d4cd0a78160881419d2a51bc63c7386e1fe3299b1ad67a5399cb3e5ba000d58a14f89d835d992ea5600b02217a53c311350a45400e04d0e2cf86f0285448707488d1085459f86b2a8b8801038256000018342d01c8753340523299b048130ce19d2dd0006ac50a7c4ec1aecc97320a415afb615c4000382764e85e4ab8072a45189301e058001bd0707225c4ab0f12ac96cabb8b5ba000d793600c174bc336,
0x10de244c121d1760240582e0421541884907260ca601b04e9443e0050080f02e00f01cce81a8420280359f07d10e0940cb405ba003a906d2849ed8709f35a0dcf30054ee164ef9440f815c00144284d69af34c072788e980663a70800752141c784f1d83a60198e9c20662540f8163c47608a9de5bace8007521409f0381700dacb0aa9572aad81710000e05e4ef1bb01606c13a5101e0399d025032d00c18012864840a00d67c0182e9dd02a0919b31d03415c3e0050085688d8f72345a4ea01205613c052523bcb74007526589f0bb06d2e0280ba1783b07608605005e1e06aadd31e45171000ea4cb13e0700dae14501753c4835190b76562f9202c50704ad9a001034504b481d1041799e1bb01606c13a5104a065a01831cc0100780e67405006b3e00c174ee86f1224188eb3663a7500904c1b8420b00082c45847d0e217ab74928955ca030920000b0003a932c0da282c6dc54f676002b8638e7611c0b81d61944407e66e765840d835037c859e76721f02b969002068dd80b03609d28825032d00c18e671403c0733a0280359f0063a6c74ea01205611d6e9255ca03092000066254007526589f0368a02f05ccef0116604d83a8274a21cc0733a0b40359f08e032d003083b67070819895000cb0505bd358750c080663a045981362542648b91c001c78501ac13c70808b3026c1883980e674a58470196801841db380016f4d631c13e6f4031d363a0ec1b338001d48505bd69a6b4b486e37ad75710004f81c0bb915014948370500880580fb3a0e21341601e1ee55c4981803808d9f06b04c08022b405ba003a909f27e1c13e06b1ca008b408b0c04d44607f09a2000f00a4a44557105008811c1d02a02610c1f89d48201ca90e817875072925006b94061240005207701603ece80e02367c08022b403ba074209230240ec1b0570f8ce01785e10431458b3c17e698f8a332d20140233300c74c2fb1d382b7400008,
0x161c0158c1ef134024058532045083486d30648c020b218a75c00752078c55aa3488980e4f71370ce26c4a12c144384010c226a05c920000f235c8783008c9444604402c07d9d07f09a07011b3e100078100f613e0c81785e0d0cf08e2dd0005dec886b63068cf68116604d8b487301cce82d00d67c2380cb400c20ecec010158ce00071e354d36de9ec01202c2982e0421541886910c0043b841306003a9315078d45acb4889a7ac9180406a1081e05c10c0040d06d0a63d4ab8ef07e10c1200a4a4000d537c4f4c555771e2f01acba1722e09f5a8b590785d8dd1ba31c003a903c28655c792e2050a88052522ae1b80027a0e09e0ba1724ec5c13a27c3d4045981360521cc0705a01a2380c8813ba10c4884b0f4021bf9c4386714028042363948d0020064d40b9240006482703008c9445e82202c07d9d0dd030378130240149483884d03808d9f02c03c08022b405ba01ca91e91e84b971000ea46b13e1742f05084ff1e4f6748418a60c6440a404b3d00080193502e4900007504e9443100e6741481e8116604d8fe85a01acf8470196801a0e90003585d0bc17613fc793d86d3d21bc489dd0520013d86d356c54f400a4a411c158120761859c01302a774408116604d94eacf12c1cc0733a538a6c2887805e1799e2dd0006b0ba1782ec27d3d86d982748040003a43ecb313b0e83409d06300400c9a86201cce82900d67c0f40cb40022cc09b1fd548a983400035827f8f00899531a601820107487d9662761d06813a0c60080193517a4302801603ece82903d032d0008b3026c609c39de29005c920001982105497467e2b8428892ecd04be24d18231c4f33b0b40359f29f358380a528867a1a02f02f0f03556eb3c3b0160c79145c4003a90a04f81c036b2d2ea77c028b22448f85c9df288364588c5104004a600401e0399d01401acf80d8274a2068f3000ea41b4a127b61c27e604c69946b4c11b210c14c91864,
0x14f5c785037c3581c0d19f61703ac328880fccdcb481205611c5c8cc1082a446b3f1b22b84288916c029291153be04c120156820043319000806c13a5103468c039523020580fb3a03808d9f09007c33c529045ba0fcef000ea4281be09f65a1c002d844f4d24fe82854429011093030001c2b8d4e49d13d27c0d6604fa08b3bc0900984300e5483780062adf04f870b0a5980400041659917a070e8941a086745228824098670018c0b1d01a148718da3c4cf80106c096440a41f7001c78d5b14358c740410a3f0020000f00f61e8258020d84e496800e3cc518e808214844fb82d01881555a260041b0259102900038f314010839081e22aec4ca21e24f2003a9465694d31ad35e0727d8052520a01100b01f6741c42681c046cf96e8002ec1acbc16e2e027cfa063356cf0e10116604d89509922e4700071e358c844f1cf3e41642b8ba0d43100081a3e0158131832ae530021cf0940880b01f0800600e0230b6138180460540e827812076120b433806e0c82880a4a45c0b7a450580781004505e178318a6106440a404b0520080193502e4900007504e9443105207a065a00116604d80e87301cce82d00d67c4a040b3c00c174eeb1d1561919b2dd001c793e9760d6d24bc37d3de024059b82461043486d07e10c4584b22020c5309f0640dcf90590ae2e8350c405e1783433c3ba2040081a3e0158130201ec55c1503a0c07bca40020064d40b92400035c878120761859c1832980107784a0440580fb3a0800600e02367c16c2703008c9448e2dd001c78bb9a34fac9594b1d0d6409ab809016408a118300a010ab8b2162314007520780e49f24248cd50f90c30d40240582e042154188490721f0028040781701a8420fa21c007526a2d65aea3e284c65a60373e048c1a8420781700081a3dc0dcf69573d65300205b09c0c0232510940880b01f6741000c01c046cf88e2dd07e10c459683ba204007522ee68d3e86b,
0x103c0b0641770b00480b01f67407011b3e040115a00061e23009407063ab740071fea4281a687028e0a15102a074290110ff28e9fcf089d0d60980395205613c792e20009e9a6b8070ae35c88702de5dc15847014948c78581460a8bc0125ba01ca91f40f2778030f11804a03831d001c7fa90a069a1c0b816e1905dc6412e000e55b08712f8070d2a8c3366209717c0548651aab74da80411b3e00c3c4601280ae1643831d3700040d02105c024058ee1346dd2aadd001c7fa903c6a24fcd49782ac67810045680018788c00e0c742783a00e54826012250b740071fea4d36c4d821401c0be0116604d8e08cd0685f0d4b3b2f45359ba9434ecd450a496660038f8391426e0fa07900e548260125ba778030f11804a03831d001c7fa934db121c0b816e1405e008b3026c2380cb400c20ed9c00639c400bc1140685a58e800e3fd49a68a0b7a4a008b3026c1cc0733a0b40359f0060bacd98e928102000d50a03592d08a1145c463c052520f26e02c1591ee778ff000e3fd489fa450729f100828544e08ef0f33fc6f0aa2e20009eba913f48a0e53e173370024059b84aed612b000ea49181e1414005300d8274a27ac0780e67405006b3e00c174eeb3663a7fc67a1e0c80556e923712564e317102644c3b80062ad213e06d2845c4ce94624c674ff076114cd56e8004f81b4509ff2460d42103c0b80043b86d0a63d4dfb8b0527748a9573d65300201b04e9440780e67405006b3e3b033c0821e0c87fd6e9de3fc0018ab484f81a93d71e1406e5c18285446e4a40172480001f0902cc3d49a1045ba0a4bc92338e029291de22a77caa813048054039522ae7aca600403609d2880f01cce80a00d67c760d18103fc0018ab484f81a93d71e140df0ffa5d25c0013e0713fc178178961240a1510f35c40f84806f30405c9200015c214448b6682330420a911a029291de22a77caa813048054039525bacfd9e1c2001d493e06a,
0x113c31c608cb676234548842a2cfcab076114cd4100ed0a21e0178ec678018e9b1d032d016e8071ce548b3825001d48d683c06ed238f0084f4c5192b1d6b85b405252150454c788d1d28704215167e1441909228e3fc3289766e048563382ac1d8453351ce514358260403b4178ec678018e9b1d032d016e800ea46b41e037691c780427a9901acb39ea1ce720d98004f45c13b27c4e89e0a382004c1587682522c0d84c33801202c170210aa0c4348862460101a842078170ab983250465a02dd001d48d683c06ed238f0081421ad3e9451fa5214d2a32f23d4dfb8b22c0d84c33804a3b41001e058d0094119050a88989491ac380d733d2064285a8df224ce56e83e12055c0075235a0f01bcba984d238f0081421ad3d176b085c497016044128a780f674b74001ad1421ad3eb502500700c0402a00519f2dd0006b45086b4fad608c9682907ac9180406a1081e05c3e060cab8020064d42a02111e0c45d839001d481e037691c780434c6ba91da8b5922c789552045d8008611682900038f314626c60040fe604ae4a0801476003a9346690d31aa3130780d8601de1ce000bc8a801074116abf616a1d9202f0bc1a19e09b4544bccca8263c0481d8616701ec838db27e5c4d09dd1020040d0a83924595983825685d3db1817e698508116604d80d87301cce82d00d67c2380cb406664c07aae70ea09dbd1be5c455cd891925c8c4928035ca03092000250300be03008c944a2add0001c4738721fc464b68e717c32475334022cc09b1f33001d8452dd34ecd4ec1b125c4a09509922e4700007113c514c01f334e045981360684a84c9172381d84533500c59d8e8460605f0600950669456e8000e3c7c9410914002cc18012324b8541c92265140007165ad80600010342a0848a001660c8c92e3200104a8332f80c02325100c3c4601280e0c756e947001c7fa90a069a3200e99d0d80cc1504c19a4501a1dd02a04c03952,
0x168013c1d0071ce548260dc0245a46206a5ba003a900835a2804f8396929ed8ca473325987389100027dbe27b62a5c4fe9255ca0309200000400c9a85404203c0733a11e0c40a00d67c2ec489661b602405a0f41c4fc2483904a065a018346ec0cee81d3b017c73971001c78041ad1400dcc884f074370979990245a48b0090160b8108550621241c82503260c052521503d1710500880580f87109a0701182c03c08022b405ba01c739523cc55cb394c00806c13a5101e0399d01401acf8a41d80be0038f00835a2801bb482e259c0780e67405006b3e3b0644001ad0780dda471eea40213d16d05a030c29952c6a24a50e035ccf4c21941f2a10858df224ce4670af010000c00f024e224429b0682008019682905f0458150c82ad9b09f0f00bc7633c0c00ac090ac670029290a813c31c608cb6761f84406512ecdcab076114cd4b689d18c2fc88b335ba01c739522e2003a91ad0780dda471e0109e8509914108bc7d9c0001c798732a00642c7802d0183c0db1b53680038f00821a6001680c1068b0680a245219d02a260043082587a2a60038f008628c818c1072f834116083010000781e21b438c8f196001c780431464000c843252f009568b263fe3b4102dd680000d68a10dae40b68285442481905105e3b19e03e086090320ab66c3c97100a4a42a08a98f25c214d834128a3fc3289766e048563385ba39cb6800ea46b41e037691c780427a1421acb8ad221c2d8d98004f4e4835a7c4ec5cc9704325c5399c9ad67a454a28e702619055b365ba003a91ad0780dda471e0109e85086b2e25b41d02a28e24c0c06b04c290110603e82a0bb81603ece80e02367c0b00f02008ad00091695ba01c73952322018e9b1d1300d99c14825e6648b16d3d623c2a0090160b8108550621a4431230080d42103c0b855cc1800ea46b41e037691c780427a6a2d64b38020d85a0a40600560485633826a200868563fe029290a8,
0x103808c00866320010928035ca030920000b6138180464a2b743b991022cc09b0fd0e60399d05a01acf84701968076077800e3c0205027d0d66898ab1964321646b138fed20601f00940880b01f6741000c01c046cf82b026040115a01832ae301652430eccb14ab350540e80903b090ce01b83205e17831b3c0cc6400207504e16c2703008c9456e800ea427d3e86b632c8642c8d6271fda41ab1fa10c1f8243e87bca382c03c24c0c01c046cf835826040115a00a40440580fb3a3b00416e8a82a80038f0081409e9a49761e63f4a400e6740359f0196806b07014a1accf4d40df2162d56eb393b00408a01d3ba054098f323c01c73952001c78040a04f4d24bb06a2a8008019682900a42403b6704d4de81205613d6e85201acf81e8196807600811403a7740a824001c78040a06921b4b791e0149485417616c224428ae0e84ec7d9f8052008019350c40399d05201acf81e8196804500e9dd0de0fc8f3413b00416e8071ce5480071e0102813d3492ec1a8b816e1e60043301b04e9440d1f63200105c0eb0ca2203f3372d204815847172330420a911acfc6c8ae10a2245b2dd682760c89a3340628142a21e66f0aa2e22de029290a83be554080072a439c0071e0102813d1760d45c0b727c23c7d8c80b81d61944407e66e5a40902b08e2e4660841522359f8d915c214448b6014948541df0260900a8072a40885e9f723c658f10da1c6374cc9255ca0309200003808c7a0e75c40fcc59713ba0740100333a0580fadd682004a600401e0399d01401acf80d8274a27600d05f3220038f00835a281a4a7b342029290a83be1c4a5813048054038e72a40600075265a281c6b7c2ec9f2ca19901202dbf37d6f844002a004c4710cc801034644b41482ae020001800f61e8259713ba074c194c00803c0733a0280359f01b04e944ec05f001c78041ad140d253d80533a029290a81e8b882804402c07d9d04705807810045,
0x1143714a99ab67800050cc10bc1799e00013f716608cb196cec000a1b8654926b3b00027ee1cbf15a2b59d00097a294a794f67400050cbcb8007c0fb3a0017004f80e01cce8004bc13e44889339000286df94e29cce4000a1976534d433900027edfcbb1582b19c0001436f44c09867000050cb90760ed9c00013f2e6de89712ecdc000a1b76528a6b370002865b8eb1d6cdc0009fb772dc2e85d66c0025a0a51562ad9b0001436e4650ca66c00050cb51142299a8001436dc8891166600050db5278925998001432c49b1a66660004fdb59622a8553340012b8528c9192cd0000a1b663a87533400028657830060b7400394ba221442add001739c9820040b7400390b9a210422dd001729c781c038b740038cb92380702dd001719c582f05eb74005c471230460add001709c381602cb7400384b8237c6fadd0016f9c1812024b74005bc70219432add0016e9bf8640c8b74005b86fa410822dd000df2dc8760ecb74005b66f62fc5fadd0016d1bc8be17cb74005b26ee0a0142a20009e93c2764e89c93e011022cc09b000350698d21a23586a80500a4a42a0001742ec5c0b717200c0198e8001482804f00700e39ca90000d81a89d0010347d8c69a22e4194759295e08199b9321d25d4420cc2fe8b957b3f2664389388515c1d1182076827c02502202c07d9d04003007011b3e0ac0981004568060cab8663200109e20a0b6138180464a20a81d0600240ec240e1144ce16e9151ce003a917713e1ac029ab41e30101aed3c85280100326a2302201603ece83f84d03808d9f08003c08022b4005a030a9808416690600172480006b90f060119289d8020b740071e2ee28035b48420c55070d005a030670af001c780421041c424600c020445473af72c8bf88faf21f41804a06713e4e86800220e1e801aeb3965b80071e2ee28035b4862b1fc8394a2280a4be9dd0002804fa7d0d6c55be8fd3dc0dc1915b3d603c20018,
0x101027cd63556b6d7c36a7d1ea450f41dd2e20018a8a013e6b036a7b1e811c158652d215c2c8062aa4e8b9925006b94061240004f4a411a3182447a8f40525e491a000a61b40087732255cf594c00806ccb00f224050b71d80be0038f00862a5d85034835a5dc9180406a1081e05c2ae7ac0075262ad201e0376a2d64680fd3b00402183f1a039445800e3c841073152ee280358e72ee39c0027a7225bdc2b8d700d34b31661ce0018a89fb0adf0541f4150000bb09f0d65c0b71b33742a00006b6f8abb8f1722e85c13e9766a2d653d03c62a6a8d89470009e93b2742e85c8b827c4f06c0e90a8001d493e27b13e5d38f1423586b8f48a80006b0ba17613fc7836a7b35a77c73800ea428036b2d4f85d4aa9551ce003a90a02e01b53e32c22a454738004f85dc728e51ce003a909f0d69f09f9732e639c001700d49f450b131fe3fc738002e0e01bf2770dc1b8738004e89d93e1772ac55873800722de8b898f31e39c0027c4f49d8ba9ac4c62a000171ea49f0a195a2b42a00016fea49f0a19ab70a2a00027bea491ca086b4f85d4d41c71500013e7522e6504d39c6150000b8f524f85048d91b150000b7f524f8504d33841500013e7520d69ed2393f2e6564ac8a80005c7a927c27e3dc7b8a80005bfa927c27e4688d0a80005bfa927c27a694e28a80009f13df522761ad2396f19e33c54000ea46b13e2b03486fdc580055e6b47a0f41ceb88001774f668d2d0e75c4000b8a7533a965710004e65c4790f21ceb880016f4e666598a51000286e84cc08c11928800ba027c138274a20026609f32c6c1a080014373cbea5068200050ccb15c2b9a080013f73e658ed1dad00000a199173022845680002e609f032065a000099027ca895167e00050dcb2decbd9f80014331c660cc67e0004fdcb98e540a833e000286625c804608d9f000b9027c0680d67c0026209f2dc6b99e80014371caa1ad67a00050cc31d83b19e000,
0x1e3c580918590ae2c862841000510a1344690d31aa0392044083c87f09a3800688003c2107b08c08837c0711c00068c35a7d2ee4a8d99ed058078420f60a20c89d09618232c8e068000c60d1d9122e5b82d0990006b0d51a711c544471170006948380a0f47ecbd9fa0006a8d64bc0e64483992a0006a43d0080005808406a2ca6605d87b0f441c6d80957483d07000e3c0251f554481596a891e2c43882a19a078020001602101a83d87a20e36d8211e4000140218e0202e84e0d1001c7804b510780e6aa13e8984f89180427c0003486d31c04020800e3c025a883c0724f92134823c6bca0957138104590c510432c608780a21642b9ec002198c800424a00d7280c2480000d9960ee478c891428825cec0100ca0ac279dd02a0900071e1401b4b78082ec008019682900a4241350c44482916e07a5440071e13f2d25c0083565100418002e490000340ea6587c193252174320880fc3e49c101158048859e70ce250240970ca0ac2380042427cd58050da5cc6a9821da080449762a0070549741963043c0d5001c784f8083581b4ba93400c3543c0c11961a02382b0ca25c308002ec27c3696e2e068c7e8292280018a9ac1412d07a0481c22889b8af0106004d8671e818c658c10640dcf70510044d4311120a45b81e95112e194b31b30ae16491a000a61b4ab9eb0021dc681b12681d87e84a080198c800402049401ae50184900005b09c214139b0126060358260a01103884d1c00341601e108064520221be038e1177001c78043156905d85006b4f43d4010031281204b93537a194b31b30ae1642916e07a544d89340ec1c4268e001a140220df01c0b00f084032c289019b3100240589a0d2618b88fd2e6708bc9773dc8f8911444ec48c0220002014c369d70820038f00862b074bb0a06900f01c8f43723d47a1c22740038f00862a281a41ac6aad6daf86a2f2608768206504cca801c64a4c8658c112c0dc0071e,
0x101c158130840321000c0e001a01c558006921ac5071e4fb1940448564ecad8bc9392f20e5a0f32740ac301f90ca25ca22453ca3cc0b9240000cc3607532c01c5591403a7746510431626400349b0adf4848172480003a9962283ccd681d3ba5c0d01d80203288213a33e4247283f000d278f5841b63ccd08172480006d89007c37c070e001a214138072302280e9a40202943b0e507e001a4f1eb08df08499209c6049d0a0001d49392744f8df05038571ae55960db0260548a800ea49f1be0a06581b4501150260549d1811be0387000d1200f80b9240003cc4501d3482943b1711ca0fc540a002026400349e3cc542a817248000dd81b32c644d20a50ec7fc9d1811be0387000d1200f8b883f1502804c8db27e0240582e04215418849072003a971e47cd25a8b5d6b20dc841140523288201d3ba001a4b156fa2640507a13241c8e01d052228ec000ea5c79a4b1513c2800e88a3b073c9b867136250960a21c20089a85411e2ec5403f21036c848a024a4789780957c0b8108550621241c93f2547c001ae501849000183020500598054e60f02e0350841f4438004fbc79aeb596a25081bb4c2f23d0d90ca2087740034962ad85be908010474af1061a057c840fa1c41500480b05c0842a8310920e4c1925184b940612400058000752e3cd75acb510780dda63186904a80296c286480ed16b280000a23596a25081e8f665416cdd80b30635cb0010002c180027de3cd75acb510dae55a434c2ee0e01e09d35c140221ab3663940805828e0b00f0930303800686b04c2107b0a404437c0711c2c4000d61a30d62041986c1a0580dd80b0ac098c1801034408ab94c0083bc250221be038200181c00342d84e10a09c5e24113a2f8550a107e10c121dd1020a81d04f0ca25c30837064144d992a058078420f618232c8e06800068c35a7d2c44580b9240000240582e0421541884907260c007526a2d65ae83c690d301bb2d,
0x1016580250221be038200181c00342b026108064080010cc16c2708504e7600d1f603a6401f98d3445c81503a0c04c8749752664389d08924e3943c800140cb58cb8062ec9d95b7e71ce48bb80718232c3183206e7b8f5801034340080663200fc2d84e10a09c250221be038200181c00347289f14c20c738c003a0080193502e4900007532c188890522dc0f4a880a0f4400838073841549d01511602cee8f4000280d63150b40189a01302a5d86a80c00400c9a862224148b703d2a24e87a8172480003a9960141e88010700e040b89c20aa7747a0001406b18a9760163f4458240260549d08100027cd63156f868c038fd0f201ca787304804c0a9dd2284e84080a0f42388380b0680005071f0aa48cd4a001dc7ac360331ec0fc6680f224050b70073a607408000141c7cd680b016074002490080100e80028a0fc8981a001d4c0e8770200001d81a03a154003490207d8c80b80ba1904407e1725400e0a911a364768201122d80315512a0040d1f004a544c194c00803c89014036658668c219017c0507a0b45b8838fd1ca090098152746046f80e1c0034038f114a1d84c86c0661c04803e0b00fc1a0db020001a48a003a0b40618532a58cbf0ec3086507c90119c2bc041801e01d0570020065a0be0382560001a0720600a4318480760283d29929a41c3405e03a22800349142154038f114a1d8380a80d80cc55909000d26c28a00207c82c8571743101503a2b861ca1001034420c194c0b6138250220ac1000c03706427c530832b60283d05a2dc41cb11f51e6640020602d05d5172b024e8c1041723263e0fb91029012c0100326a05c920001ae43c428271181fc4001e366090d818b0aa62435826108064280441be0383884d1c0034ec01002610c9d06f21262800349b0a2838f0ab002068fb18d3441902e9290540e8328972884c87481c2a05fc9990e0403b43a11403a420c18ef0cc16c2708504e128110df,
0x12ae5301f80f224050b701b32c7600e8550160005027d6980548103f2ae2f07403712c3046586813a1588688033047c4201908052c3f9972c83800688504e0401504c0ca7500384a218230710fa010474af1060b4729751e318c2f8550a11fa090098151be038e10a003a7748a0172480002a85d2742040507a11c41c2d8001406b00580507e755749ca4685b13ab113b8484a185c0540dc8ba282be2f0740be1542842b10d10039058084032100a587f1c63681680c3ee148e615d19c2bc010030961ec0585a1c0034ab03e0de28c2606512e1847e9c22ec154098153ba4509d0810141e8471070b6000501ac01017402a0006a1083e88738623c188010344081f8102ae0740071e698d51a21096bac91ac83c0b82680480405c1241c98300a0f02e07d10e158868801c82c042019386150108010344081f8bc1d02f8550a10200a81b91745057c012f30961ecab81d00e1682510c11837c0715607c1bc5184c0ca6f47e9c22ec04c0a9dd2284e84080a0f42388385b0aa02c000a03580218e05200a0fd3796a46c040901da2d6500003146a20f4039d53c63191a0f607e01c1503712c2f0740be1542842014b0fe5e07000d0944304613925a700040003005f04f87818232c340020065a0a405a0c00ac6f80e2ac0f8378a30981944b8611fa708bb055026054ee9142742040507a11c41c2d8001406b0041080160141e05c06a109311c40a80840081a2040fc0815703a0038f34c6a8d1085b1c6b2d441e00716a42c090ac2024e0e68062685d86a80c27402c608cb0c6298419c029001cfc86512e510fa8640ba4a4c98f8038540bfafa4d2080768742763ecfc05a00400c9a8172480003a9960c44482916e07a544e1034000280d61ab0b61a8620010345041b8320a2580250400ac040b30663200fc2d84e10a09ca38dc07413cd982c03c24c0c0e001a1ac13084032290110df01c7600e85500028196b19700e20bb06b,
0x14f80f09fa7b2e6178e09a45c60040d0422ae0740f0004f80f22e5c86b216c031ac1ca4b80e13a3fe078370400da0013e1702dc9e82b9a83581b82006d4004e8ff81e00c394d31a703a0013e170078504100200c4001c981c0381800038f05e0bc2f0007161546085b000e240b0160ae001c3812024154003830761941d80070210032040000dfc3697a078000d38302080c00037d04e2fc138006f60545f015000de4140a101c000d180d050034003770d63240580014a1a0be81e00173c310ae03c002658612de078005cb0c03300f00098e17caa01e00171c2f0ec03c0026185d2a6078005c50b61780f000982168a901e00170c2b94e03c002df85529a078004bb0a42600f000b7a0ec1d81e0012e42514a03c002dd8401d6078004b70783280f000b720c04501e0012d41611103c002db827278078005b502a4d80f0009620387501e0016cc0683003c0025780b00a0fcab9a700c554928035ca0309200027a520bb13a01a1642b9690ca0384e0d1082004039771ca0f00800f2247600e81a3221540a80b0002800f13a22a3dcb983c246801068382568c8f01570820400081a3760100b92400006ccb0252a260c7303f01e4480a16e3b00742a80b0002800481500c554928035ca030920001ca4f4a41d803a02c0803c2ec1542382b274034000a0700020070412460fcb99a63566cc9e94800201cbb8e5078040079123b00740d1910aa02c000a00101ac0689f26e19c4d8942582887083206e7b8b41480c0008019351181106f80e0fe1347000d1001040081a2ce5301f81b32c0400b92400035c8788504e68c079120285b8ad9b3058078420193b01542783a274130150652d20740a80b0002813e83c3661fc718da3c44b49c8543340f0010032d0520268e001a63c4201933c8651aab81fc14c3686a27c3110026e0a20c81b8c1196208628b2274c856701615a7f11d1db00a1642b89c1a2104080010345e412951,
0x12625246b0552064285a83b33a3c89d1ff03c0283d03020e034390382560001880b0009f38f171032020001801e0b4c8728d0382c07203d00400cb41482f873c2c0190901280507a06041c0682e1ee46cad01d08a210c781512210c098270224c4a48d60aa40c850b50764e8ff81e33a3c8108004f802018916612af42596b61cb041a809008110210360943602906910c48c0818303a4840287d10e094008a71680fca405816e02c0d1c103c0003580827c500a14c94f6c50d682e0222481905102c1b82006d07c10c120272747fc0f1990ae160170004f8020b8021010000c00f00e8184580e407a1148281e0dc100368020065a0a417c0520b03185a0901280507a06041c068210009f004170e3c0b8030311ca13c2383a1b85a0298020064d4258350b6024020440840d8250d80a455c348863065b4008a71680fca40b70160682082e0200742013a3fe0780027c0105c38f1ad04207c0f00f0421506f82217a000359ad06e9ed23b1c0960141f96a3ac9d186ac0542174589aa0d0002269ad2840dd2284400a0fcb51d63b28e55d87c1862e80044d698d38a103748610956af559ac804f01222012c298020064d42a02101e07c0f0df0881401a85b2da29c5a03f2902dc0581003a00035808e3c6b41bd502ea91c1882303c0501888f1c00606e8000d66b41ba7b48ec901a8181ba180c18594e46dc4d00f03e37c220501c008c0a04206a0040d1c109a1b82006d00c3942f0572340141f95703a0811b0101383449d1ff03c0013e0082e1c7a2602e010000c009b1f24e15e2391b0148338940d430c1b04a00400c9a8540b60240202e04200035808e3c8fa28c534809093d9ad6a2c941b86008a07812839176210130de0001ad3d9ad06e91d9405b07a874ac13a3fe1148281e0141e81810701a0013e2764f65d4d604d47a840912e40c06900a023002068cd988012010ac89a36e60c0e85b06a380268712747fc0f000,
0x10800080048500a13020002001624018ff01c00c0381e000c4c0213a006000360021080982b04504a0147303f2504640f0070040283d03020e034048040001ac018010347d8c8125006b94061240002e01e0360942e42f8d90c25140e8a71680fca40b70160283d03020e03404810008078038000d60200102d018614ca9632fc174c21941f2404290ce15e020c00f00e8184010032d05f01c12b0001c80582905818c2d0480940038f1ab012020c00f00e8184580e407a1140f08431e054010032d05f01c12b0000d03900b0520b03185a0901280507a06041c068090005c4071481cc2d01f8a716e02c028042504649d14624c01c1284503c210c78150005c4d6809002068e081e2f201cab81d06c1280071e35ad45acb5d0780146801d0d80cc080011ec0fc6681a3704a08c80a0f40c08380d068078038000d7c7c020110b0010989491ac1548190a16a0ec9d1ff03c674790050009f0038111240c8288160dc1003683e0860901393a3fe078cc8570b00100027c2e0014088920641440b06e0801b41f04304809c9d1ff03c6642b8190120013e71e0080213516500a0640391f3303781308408a0940780406c1280d84610a138c90172480283d03020e034390382560000593a3fe078188004f9c793d80900c5d0d188d1d2b417da680620bc9d1ff03c0013e1704f65b88480500a0fd2f8d41a634859866000025a636107a0110823d2442e42f8090082689183f0400640713002e490ce0490720040d1c10141e81810701a1c81c12b0000c40595703c60c0e8004f9c79b0b5d07803c2103609436029009008110001ad47c5081ba464811340706910c0400480419e4e8ff84408448c1b04a1b01480081a382078c18a71f80141f9ab34c468d281d16e02c0027c35a9ecb78070b80d8250820b47c40702508a210c78140463800c0dd32e7440389108604c1380f03e37c110bd1c45840426539872d77ac94864980a811,
0x24081f8030160400200f00a0000000100406800000070014ab81d004000a18032da00c0101000e074040060000dc000a70000140003d0040e001009000024040b407e024004470000283d03020e0340000035800c9580300104c0127a0100080030f01268c010004f6018048070006ac0000000e0008780300c03007003024000bb0020660080071f00e0dc08807000d540789e01e000ba80c1780300380068a02d6300b00e001a180508e0140017302413c028002de00c1500300e001a68045dc010000070042580b002001644088c70240080048b01e3a014002001604062400d60080057f016c58358020011ec0402b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 11 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨0, by omega⟩ false x)) = f1 := by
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
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (7 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_70882__k7.Helpers

theorem PEqualNP.Outside.V_meta_70882__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961118282115818 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961118282115818 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_70882__k7.Helpers.upperHalf, PEqualNP.Outside.V_meta_70882__k7.Helpers.lower_0⟩
