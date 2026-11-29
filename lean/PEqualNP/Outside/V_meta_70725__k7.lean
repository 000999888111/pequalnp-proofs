import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_70725__k7.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f0 (x : Fin 6 → Bool) : Bool := (18368752325199833770 : ℕ).testBit (tableIndex x)
def f1 (x : Fin 5 → Bool) : Bool := (3901284352 : ℕ).testBit (tableIndex x)
def f2 (x : Fin 4 → Bool) : Bool := (59616 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [8, 11]⟩], 12⟩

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
0x1aac000020b000c500000002aa002a9000004fc0000000002a8000000000041400148000020a00000001040020904800144afa9ea6a94000000021aa4270000000082000000000002ba8c24a8a07a86a04f800001964f4004f0006540000000001940029f0000000000310dd40c004ec0000017a789b0000000000000dc0029d03e9c0ca9b00000000000013a0a80021400002060000000000000200001f814000000000000001392b8004e00000000810000000036c50001370000000000a6800001933693680d02649916418f00299001010018ea6297a580000000a5500000000018d000000029400000a4e02000000000063000364840000000000000ff2b4fe0c692a4400000000000062c001c400000000018a00135002902680000000001893f68fa3a8d000000028c0028b0028a0000000000a24fc362888047000287001883ec9961cac618000028635d343e829802850000000083000000003e2080000000a1185002832600000000001844cc00a09ff30c00a05837f897198ab2a8a9a01820027f9fa7d7f4000027c9ee7a9e53200000000000013100000000007f18100000001fb001800c0f94c000000007e8001bc009e0009dd2f7e5f8195f7000004ba769d400000000000000000002749cc00358007d8645fdf59c92d3e04f30a7100270000475f800000009bdf45f42f0f5f3001f29b80025800000005f0009b40018e6c0012c4ad2a5ecc1000009ae6a9a400000009a267000009980099400001f199263001f04a5ef98800000007b8000026100000354007b400000000000000000980000025f9784e0017a5e5783dc0097481001ec00000001282a0007ae5c5dd7696e5a001ea201e97a0f63009579c19038100700a0140b0100900803,
0x1000b50000000000000000000000000530000000000000000000000015c00000000000000000000000031104c0044c0000000c40000000015b0fc38000000000000c34000004188512000000000000000c3000220008800000000c2e1f87a1d0030a00000c2400000000000000000c2039001110030700000003060000005b056c000003040030300000068006bc0000000c0b01c02ff00025001ae000000000000000000000e0000000000000bfafd002fc00040bed4b00000002fabe6f80000021dad52a1cbdc000000000000002f66b000002f5bd2f3bc80000110002f100000002f0000000000000000002ef0000086c00bb800bb61a00000002191221838800524000000052000000006ac00bb00000068001aabaeea00000ba4006a4000000000000000000000000000000000000000000ba055b9e176a00000000000000fc002d0c8000e1000000de16b9a15002e500000000360010f00000002e4000004380069c00b8c00b880000072b8400002e0b7c0000000436deb7400699a569214b72db002dab66d8b5c00002d6002d50021300000b50000000000000b4c00b4ad100000002d031ecf15212b3800002cd43000b3000001a3b2ce0000000000000000844000000000000000000000000000b28df27c00001a2b25a114cc66810b8400042ac8000b300000000b2b1c000014742400b180000000b140000108b10000000051800b0d455119f83c00002c2b06c0afc00af80000000002bd002bc000006799d000000019c0d6bb0000066eba838000010700000ae400ae0000000000000adeb60000037ab500000ad06750c9eacc005089dac800000000019aac4006640083400002b083000abeae419415019800197000b10ccb0ab40000000ab000,
0x1000000000000120000001fc00000001f8ef17c000004c000000004408c007280000027178ee0000000249000002402d1b40000000724000007d290ed0000000163000001746c58800000000f35d0007c23f5c000007200000000d6cecd69c70000000000d6400d600047cebd5c000000000356003559200000000001c612e4700000717540008e9191ed4c6b1ef5200000001611e96000000d4400d434f1e4a33a80000000d38000024557f4d002440034c0000000243000000034b0000057b4a90b4917078710000011d0011c0007716c00d200070c5a128cdd1d5d0000000000164492880000000d18000011b4695c0024100345003443311970b437074270000000e9d04006fc3b06000d0000cfd5b9033ecf63f00000cf000000008f95a000000033b00000000006f800000000033a6f63d00000234000015900339ce0431600000000003372dd58000000023c6f00055c8c558008ec008eb36002398e000000000000000000000000000000237000006ec000000022c7632c00000e8001bacd475228008da35cd0741ab3300234001b900000554222d800000008cc000033239f3100000cc1540000054c898c8000000010a314632f00000000a1cb80045c0054a306e000cb40000000000000032c0032b000000000000000cab2900000ca32700151c9b25000006df248bc008b800c8c3a6d80000000001b50022dc8800000008b0005414f8ac000022a00000003210000000000000000000000320c7c0000000c7a2900000c771c39869539b46cf1b8a227898736cb1a001b1c64e528000003180000045800c5cca8940000316534000000089000c571488f1300000000e400222000000981408400c480038c2c001154500032400000000000000000,
0x100000795e40000000000000000000000000eb80000000000000000000000000000000000000001740000000000000000000000000eb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000eb25800000000000000000000000000000000000000000000000000eade3000000000000000000000000000000eaba90000000000000003500000000000000000000000003a800000e9fa600000e9400001e25cde195d7295800000bf955e0498f534c000000000000000000000077d713d170000007796f5bba411ba300000000000000000000189dde8ba1e839fe7a54e7400e739be680000399e639700396e579400393e4800e4400000000000000000001dc94f90e3f8ee34945b4d25b38ce2d6b94b8a5a9dbe2525e2387000000000000000769d9761d7759d53cdd42f8a73452424cbd48c00000000000074d69749d1e1a517416894034e15675981be10111340048892340f2e0e4f03382e078000000dff7edf77c00000dec0d01c060006e73c080041edea4e05779003780000000000ddc000000000000dd8000000000375000000000000000dd0000000000373000000000000372dc400dc0000036f00000000000036e00000000000036d00000000000036cdac0000000da800da40000000da3670000000000003660000000365d900000000d8e4d00362003610a0000000000000000f173b6000000484000000059564d7c000024c000000024b7340000000000cf298f000000244000002e00000000452f000d7800000bb184ce000000024a000001801d2e8000000073000000b92e1cb000002940000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b4964000000000000000000000000000000000000000000000000000000000000000000000000ecde60000000000000000000000000003b2000000000000000000000000000000000000000049d75ec40000000000000000000000003b000000003af0000000000000000000000000]

noncomputable def c_K : List Nat := unpack 10 c_Kw

def c_Sw : List Nat := [
0x12e690c041664828001d0a9000ddc383822e28a4041662366141d0a8000ddc383802de76c0c2ab3b6949800000e09c93a2764f05e4f600a3a43d45f8940400090980003a388828960006bf8f2118f65dcb68082e25988d9873665e46d85e6cc90cc42293d8028ee89c2825b9061982daab957995396da430bb4604000d790e4225dc04a133d88a4c4243014000ee96e2da0080e8e220a03d601332b8afcc224057c4c8e015160a01cf3213346690d29006b225804a4e6066f8328aa1522a01d0082ccd68003770e0de5bdb7f70ee52ceac1014000b40806325b8b680203a388a0000e3cc3d8b80441483107ac0014000e8a502ecc54b680203a3889f800e3cc3d898044148355fa220fe028001d039e93c0101d1c465c0071e61ec440220b57c03d60ac057eaf800212a68c140c2ab3b6949801a534868d098000e15fcbcb033b6c000c2ab242025270910001c0b71702e45d1392744ec9e38f9e63ccd84ee3a1740e7dcf39d768e8d80000564c09beb000009fd55b7c600000bda4e6f6c000006f2cc06db0166034040570906d84947a0d2006d705c30a6d210d819e66c2e10b2b83016939812ab69ed980078760006db0166736e61cabb4186291b40f4556349a78036b809980365088c3db6000f0eaad8101b6c0599cd397728e49da0dc148da06934f006d705d30c6d610d81366001e1d54aab04eaac0db602cce65cb393722e41da370006d702fb0b6d41f582b67001e1d53b4f6eed3c003c86e0dd9a780078cdbdbab4f000f11b737469e001e1b6d6e6d3c003c06d8dc9a780077edadb8b4f000ef5b536e69e001ddb696dad3c003b86d0db1a780076cd9db534f000ed1b336869e001d9b656ccd3c003b16c8d95a780075ed8db1b4f000eb52624c69e001d5b62702ed0002b56c2e01da000362d81bfbb400028dae3787680031434f6c0dad2635c6fcdc1a7b7a6c28c0e736f45605005a4e704da5b3b646c4003ddbb4,
0x1e3cc5084b0e64cc4190318b656d2dd5c2b7a83d925c9562a5095841008778b80f32de000a230e6848f9202444840f54580400c5fc461701e60059aa384201d0628d33b00340600b516a2142800e3c42507b42694d49a6b5948ca4c020061e44a4208f30028d0398b208414c699d70160038f109684d29aca4648090d4580400c74c683a81a675805800e3c42507a46482a206980400c7545e92317802c0071e2129191fa8501ab696cad85aeb580024865b5a13000a4c02004f927192350a700021cc519031600aa100db60404239b119416eda50285d6ca80c51b635321ad2600061e6b8d60a13d87b1c638d71ce3d800000e05e53487a060025272851f27fd420082cc124000702ece35bf34a9069a17b1014a806db024f322640c798e076d88001aeb642952f9352922f81db620016c8529ad49e020f096623636c2f3660746481db620c2ed1810008f5214d79cf014000e7a4f001c788310c41690407807580af80071e420c3d88b174180111100204050015896074020b322203aad8078074822507b25f066994003770e0de5bdb7f700e09c2177e3c84083a670040809f82b12c0e8041664440755a8006ee1c1bdb807085df8f41283b0840420a41a9040131f63ca2d21000700e10bb80683b084045250da88804166482a218e84d3804c91107f0001c1bcb822ee41c04a6501e01cb41d13a00038f21021a941c28251ea03c03a5039e0038f21061c42d179b760a01c0102517e45917a69001c798732c212990dbb0500e0081289422c8bd34000e3cc3996107426028e92654cecad5ea946aeaa9afb6f4c8ca55e2936aaaa1af36e00484c0001d45a66c7f11d0105981d16d012938f62f15e4bcd7a2c11b458926138390d8c9c9c96ca654e5b6932c09db8252206241b62434524e88fb673b67846d85e6cc185da3020006bdbbf1e422ab80416623a3f41d065000ddc3838c2ea948041662366181d0aa000ddc38380,
0x141eb2d66321572008128bf45c279649db44e508b407f3d25044e19f00a1303a052526430740360b26a12204711a2b01f11c1f4025270d81061281e8481322880071e61cc6084b766f0c49be37e63ce19c438e70283d9238d2f09f436a0501e01c8322a1a8509128f6332890538024560cc12894001c798c30e628c8002107406094f3a99001c798710d3da03c0399b2848947b2ba6449840122e0660944a000e3cc618700464841ceeb2433a7c0011dd1385040500040676d14000e3cc3991326008c68861062dc008b720c3308b0cd1ed0000199100442242501ab46369740122801e01cb382517e0280022f4820038f30e008c688610642076c8026401400117a671b458926138390d8c9c9c96ca64d570140263accb0276e0020b303a12c025272694a440d21a2927447db39db3240edb10db0bcd980db6015c241b60c31b8408523683a20018710c0e06b0d51d2036d8030bb4604a6811366540a7d549636de00dae01c3a4da8001ac354290e881b6c0819530bb6d8a9ce636e006d70e8861768c089e8003586a8524c03a406db020640a175b2a03146d8c9e8003586a8d74c0142744041660f019c2005f0b6150dd0de08a9a41c07e006925b535c1dc2683404d55e0a950a99020d9d81000ea491e292b0072d15a4b5561c1c0018086406ace800f00e748b41d13a00038f00821aa64cd22c3da26c3036b01e01c1a0392ce0280012836a140168125320fc2e24c04823db20400beda80a84b604db00183b202d89ae022062aa9b3241001d4b8f2b068ad25aab0e0e000c041ab358418862af45e1983900a0005dcd8800e3cc3801906218c655500949c6084b0651542a454000684c3a3daa80129387d05a2680c03d03d1420d44c8e90ce020b30cb0e211534800ea4ac1a2b496aa6b18c3786f8e21c0b8d0e0a64021d92580bcac04e1ce1884414a002a2c0320f4223186faca33e014b28740a4a4ca49ae43e448d7800,
0x11506fc4307b6c4c0800071142758050f517e2500010e21904c711051c40080ea2257eaf80030fe3c02188b1362e010c400949c758c413b16e744329bf10c1edb128e51aa31a6887170da4eb9d8604000389ac3b2028002991ea2fc4a02b202008f01162a2c140381015e09db801b6c0784c899031e6381db620001c4d60a53b08fca20064860052b00567c9800600b020ab0e6a9838e44c783700129387f0501767447ea926ac52d2536e522a40e2012088db001b5c604000389ac140290eb9d53d81841d88e768958c11bf10c1edb13020001c4bc9ac1427580227e4fa9f0fe00028850a3214401a030a214333c8388b80100a280601220080192180b02804d1722c4560018703c6867540680c3b2760eb9d63aa003a903c28690ca21170020145012a01a030ea0f23a62f4369f625a0018703c6865051700d018510a19170020145012914c3409186d2fc3dc0030e078d0c9fa2c01a030a214333c45c008051405e8490bc0da9ccfa80061c0f1a193d456034061d41e40100316801667d4428502804c0030e20c4250783c2784f9232280026e47b8a02520001d34c6860f09fa2508a6bc25b6607c81934800ea4d30d6318970284382113a20381885e044d98003186986b84fa0f1d6450640b004edc05f0082cc0e8d624f3a47b40a0132020edb1302000c3a3d4990e0294dba6a36ec140380a0007b53201422c00187106006cb10600949c9a47d0982380a02481904cd944b91906e1f1b18c22300fc2e24c0105983b015096d9981000631620384b8142818050003da788699680da5f8608140260018710648c4eccf80d018760eb9d63aa003a92462865a00217b2a67796717033e3cd0896f59a004dd96800c148210c6001d498c310624c799234d6b2d11a435448e76c022711ce4b81795805c0843208b0005118c34d6b2d11a4354aa95801c968008764fd9bc4347141795818c0b8108350b01884407119600545806,
0x11b01281404907a1200413f2cc74c0009f6f85d9bf38e2dc75004a4e1ea2601807a024111b60ab0b405421b666040004f9762dc1ace9ba6386010031983885a0df80b001c79a6b4f0780e50790727c919211c70080185e80b74a0038f14241e41c9f2462788fce21ba13c03406063008018b4198001d49a783c0724f9232422789011f1c318a39c2700d0182485e000ea4d341e03948c9089e9bf01a030ea1d3001d481e24248c8f8a099807e7043896109e9318100013e6b63ea7d0d6d14cb94009e5841f91849807c36024090d90150b90802898136a0005104f9ad2840e63ec8191ad28369820104fcb30491980d80c8ed052d958100013e6b641a7d6965c4020d505e15c270890c61d40014469ad3dac94206e5080212e08c1a4170210c822c00144284d29a23486a80e4a020b44238c3f80f5661984e87206609588aaa02804cbc9b1280001870050063d8cc3144465d80780728459cd980a0007b40a1b22f03d9132b244e00187005006c60a026927e000bc8f520054582807122608e39131e0dc0019716b8759810f52800003893f3aa4fcb9135076d88ec8000e2294b8a0c3ba244c39c302a10db30fe3880482236c0045c40993f20071c898f06e0c087a9400001c40209f304008b881d0403880382b20a000488f528000038b0f27ea009a83b6c4d04d624f006d70eb13f3b2c08000712f2500e1a8601c088ec815086d99810000e25e44f93f0145e07b00021c4308441c17e0252728a696c258429e148da018353620449040906d81c1a8b0e61aa8daeb6b132d4110111544925b50be3b200dae1d617ec08000712ec5e07a80949c3f4e2012088db0c32006940e03eb6730a70c0a8436ccc08000712ec5e04f8bf01479c7a8bf1280008741320a03c8294027e65c00212a2e3880780720a5009f99704038800299310aa048971264d101f85c498611a28370f8d8c99b47032099b280949c6086c88e3b2194550a9,
0x1464434ad8973bc5c07996f002014f380618c0d45083d28e57c3804721e2282a018556384d385b2901a8923000129387a8ac1ae1dc1807a0240b428039068db0c60ea5de4785a1200104fcb31e0016428629a05a8b546f0860f6d881f85c4980dc3e36304823db201904cd94438b86d21002fb6a0aa2e9b585619cdb41c07e1341a026b670061794db666b858c621ac6dec08a2ac344282c078070cc2743903329aaa8159050005e4d8800e3c91cd58036325600227b6767e4179580dc2d81e02100051195566ac0d21ab3596be0e4f39404860d82c8711960d42c067002a2c0310c1d0014450542ba3ec0c2ab1264fd8000949c3d46c0830941c03c899144bb10c9c55d658174078001d4987240488c69215566ecde1bd37c6fce19c438a71ce0d1f06d3c02fcf79ee36c1405db6c29a0c411366006781ae08e40409482b62000438d58093c203cce99c2a0665583160008498a32600a775552666547b40071e632cad870033586a1a60fc10ec0822a1f170da4019d90741940413f2cc761ae0f5001d48ba9ac6a601a0951613c6492f992076d88d6302000dd8529d93c006db010323a3f4570906d84950f0f443a3490e0020400acdb86531a4fc01b5c17021caf0fc604da40017500d04a8b1ac13c1b4ec00400c7ccbe06e16c214668550f2629b58641160a85c8401444d004a4e1ea0a02483d0900903601f042761b21d6604da8007522846b4bb09f0721b5bf1d716c7e4020460d20d82c98205c0f0428cd0aa1e43800949c3d4eb806050124eb3026d6003a914235a5d84f8390dadfa261d80084b51b93c39421caf0fc6d2600de1041de158250d8604db41703c000510a11ad13e0e436c4c2ea75c020062e87907a82e078003a91428989f0b89823c60d82c8191da0a4c13651ea0100312e1160a85c840144265b502e04207c36024090205b206211013cb083f2303098124c001d48a11ad13e0e43696f3ac025270f5,
0x100609c581166e0d705d8110ae0bdb60f50340018703c6300dcd693f3021685580949c344b5169600eb07a81a02a12db30082cc7150c8185560f8598c71c08189f80e0e8148cf92b0ac339b68036b83b80b0750c6d9d8100061c4198c03735a2909d9780129387ab8b712e21c3b8627ec0000273256004ad23f4c0030bc94400c7399f99b000c381e36022c05ca200601666c8b0412a2748f681422a4fc9580061c00c8331407a4a40226b3364a89497a180001874472a2010bf8f71f02302386a0105990288607e4dc51b6304823c0c93b16e21c2005f0ac3380a8126041154a00a0004d835823038da83db620b893013365170da42582d0a00e41a17045e3747296e136181b585114adb47b36c1ea3046521106405ca200601666c57979006921023646b808818aaa3da041b313f000c38019066280f4d592b55e5243db622a65ec9b06b4986e13723b4ec80ca8823038da80182715edc1ae022062560b400204a414000136cc7489f9160824ac0b9812f290c059783da3c40030e28666c0500036249c538c92a209c579d23da4fc8b04125605cc097948602c78b70000c38a18052f0025270d61300a0248191da2ac8e06f2ba1511b2726389781c07d6ce020b307607c328fa2262f01148908c3f48b4cda2f088db07a815086d980182715edc1ae05d10827ce925c1004fc8b04125605cc097948602c78b656040018714300a42cd880949c2084c11c07c328fa03104405421b660602342388c3f41405da43024111b603d1021201206c0104fcb31c6356114640f52263c1b80036b80b00f364604003a91436c06b0d58a462a544019726b82386cb6239a0c9b800007ad0db01ad22c008129050005458280741884c0a116000c3996179036d8030bb46043644736203c0b1b219416eda5048a56da81c3036b27a071b50036b8001a1b1513c290b396704a4140780748202800250001c798720e420428831700087c589975,
0x105a0488b3026d80018703c20c9f5bf0a10066ac9e9700680e42802d024459b622f1ba394b709b0a206db0061768c081485d6ca6505bb69412295b6a070c0dac9e81c6d400cec83a5507540413f2cc1641b35c364aa8008050986047b1ed02804c0030e07800c8327d6fcd2ce28400f019c0413f2cc6c45c82a1161900200609866c9604e1ce1487d0b20e611834901024111b620f0c2ed0e88310bc089b336a6040018703c20cc601ca7d6fc27cd90bd3300100319b37e02c0a01333e0018703c20c0e5a6a4227c9187d1d31f41680a8436cc1bc3b8380fad9d81000630e344f86b36274c7d05a02a10db318c1d42d0b236f006d702e8296cac080413f2cc1641b0006309f5bf38d35a291a590114c034060df2ac518aa1452a48a017021002014c09db0984d83583e40c11c350713823081a8a110219c74899012938560980601e85585a0104fcb32050140004307b07e17126137146d8c1208f6c84ec5b887170da42005f6d415867015096c081c8342e08bc6e8e52dc26c3036b0a2295b6803076405b135c0440c5553661ec7b4080f5000c381e00320c9f5bf38d3564585300b01ab6d9e91618a42942a28014000270890a41d01f0185562cc63978032099b281205a1401c8342e08bc6e8e52dc26c3036b0a2295b68f66d8c087020627e00c138af2f2dc1ae022062715551ed02804db312b000c381e00320c0dcc080827e5982cae40d45200037e71a9dcbc00949c345803b1030aac598c71c04accc0f217a498ba3b007c818070036b883c4492c0c2ed1810f50160113fb3c336604d897804e2c08b1d23da050d913f6e00018703c20cc601b9aa38aeb5d1014364e70cd80949c344b5169600061558b318e3809597307c8189f80e006d710788909c185da3021ea068e880061cc601b9aa1484f4d880949c344b530075e061558b318e380959823365f0f183e40c4fc070740a4034062d1478600820a56da29868123,
0x110e5787e369338540288ef0ac1286c36d41a6d04d8cd0aa1e4c536b57053c118b90802889a3026d400cdb86531a4fdae0af00e0400006d61c6ac02975334025270f5316360250561de144eeb6d0e01e42a8cd1366d0cd36b132288200b904653c8322f014000f692714e325b5003490811b235c15e01c083020001b5871ab00a5c98a0f65080000801e058d901181c6d42102eb65000848d58051422bc168123b60fc2e24c06e1f1b18473bc1401c83401e01c3309d0e480c0f02c6c808c0e36a1ec0cd96b2c27a104a890c1d02183db62032099b2b026d800c138af2f2dc1ae1163a47b40a01327e000d627d0dac38019d8358040188226cc310b1b6f000c38d580313e4584900d0185604f08a0a61090923d0083543a8542ba3ec1c07e1341a026b6705e15c9895921ed607f80949c3d4ec105000388038830941586736d0e01e42a8ba6d6264510b4240310d620303c0b01181c1ec45922a186de004209512183a04307b6c4014a000609866c1b059032099b28711960fc2e24c06a1601208f6c819c3c0400beda80182715e5e4e91ed02804c9fb706b8c08001ac4fa1b5870036b2278ef00949c3d4561d820a000710070280c0468972323088c00827e5983500000c6b04f3786f4c91c6d943b60209f9662c051cab90b0b61504509e000e281bb834fb16d229c51240340609e0a6108d088a008018b299b1aa0bc2b9120c61d48800061c0f01ba46b7f725589b2280018cd9ae294171261ad11ed908885f6d4114058140266c80c8266cac08ca0f5000c381e1061420e4b71dd00e078163640a2295b68023c20000a1d13280ec473620265b80030e0784181ca7d6fc284d914000c068cd8290bad942786b49807c16364054071b500061c0e4509ad3285000304c3367142786b49807c16364054071b51d127a0ec47362000c381e1060729f5bf0a10065b8b80340723747296e136181b585114adb47b1ed0204a0da850,
0x101a030628530840448507401c0746c0036b83b80b0756ce94c2f3667680013e171ea51262945947dc7a62cb935a0dce70bf4b27a58914d0004398cb100125e80217a180000a214227c502239bb0085d0f20f825e23000a302ce4540a1404b03d41485d09e1ad2602a038da8ca0cf03e0b1b200e0960542d0ab6cc030c101a1e2044168122f006413365030aac909aa2be020b30790e01545d36b2484fd8012b604db001b5c3a20400027c148278b8f1f35c034628530844283a10816a0012334869a92226b5906e650159e849a04c0a1bb0005c450cb95609f2628031b06b80380c3047945383304a604008d80220a80e36a00a65015905000114058f50009f0b88a1972ac262803e3c6ecef111000292e20a15626c8078660680e46309d0e4148068c50e803829842022518840b503e0b1b20010825446c88e6c4650000a197331401a120749218744d832828d69ae0ee1bc04a4e1ea5ad289da248c000413f2cc469708006f4e0d3a95d0129387a8fb1ae0a02481904cd944b91906e1f1b1b020de5740413f2cc16c000a1706c6ac51651240340615813c228298424248f4020063363543a8540b60e03f09a0d0135b382f0ae11ced83f0b89301b87c6c6048168500720d00786613a1c819b6c2625648791e168480621ac40607816364046071b5181082280a8b6f0104fcb31d83d8185da3020047840001d15e01c081d108a738dd9de006d707a800148279aa0373585242803906803c0386613a1c81982d3645610187e1341a026981002104a89490f6d88dd94000c594cd9ae04c5282e24c35a23c011e10267b0ee2840000400f02c6c808c0e36a108175b2b676d874529bb400029050b5456277801b5c0be445b507d2201149d8f56ce003a90a469c9f1aa9d2006d700e0b96d4000525c59825fc01b5c0380a9b50ee02cd9c000a469cd54d693b0089dccd97f3f07dd1d92f118001873596a80f46c00f56ec809d9ca,
0x16c80040b9441903c1b8005284018d78432201f5b3912088db0228f53363d8e885e044d980027cea46b04f8e01264fd8001855631ca406a024111b60e00ec05421b6625674c378770701f5b3b020009f04f86b248144ee8070047840001022a4587785609420c920f6604db40009f3561b58a1270047840e8201c401c15905000040001ab61e3d8f0800020008098f622c0004f9ab2e41b58a30e24817cd936a000291588a122292ca5a474020209f9660f21c02a8ba6044f8de9300022d8370043e490c0d26d1ee304428606d6db801b5c1b0000b883a07912e280a435a2ac7603723225c0413f2cc16855815086c08568e6002224070226ccd8c001710740f225c5035a27c6c01f0420f0008052b24c5051636de1b01204807a0209f9663a6244611fe604d90d70d82222409236c0009f0b8f520784ec62b0653a47db3b074527649fb024a806db01dc7681147a8ae186291b42a5548444628004f85c7a903c277310920022985d4d315b12e0dc3e36303a3245390e1420f41208f6c81a02680a00095cf10d359e384353374866b90b05b0701f80b0750c6d9c0c2ab35457c041660f21c02a8ba6d65e00c8266ca048168030764d4500c00020159c12f410d89ae0bb6d8c089213f6004ac0027c2e3d481e13b9886b46280827e5983c8700aa2e9b585a156054258036b808862911120db1b33020009f0b8f52079c789dcc51b05243e9106ce7483a8630020146c1d108a3d40027c2e3d481e13b1486b088818556ba81197f69ca3d101111161916fade6867f97d14a110188041660b42ac0ab043723058112427ec00958004f85c49d8a4356ac41c8d80104fcb304807a0903601f0420f1b224740252d2536e006179b335c0d613c4400100a738310630c8489263020009f0b8f520784ef8f4c59726b462a2f20c53cd11552760807100720a0294c9271922c45a9823ca3d40f82c6c81fc718022f40002910746213c35a4c,
0x14e85b8ba170e3cc6592b20628022cdb8cb2a2881c05b0a81f80b14200c1712184c1942241db67604000358a135a0dd3e87b0241a82382d022db1810000d6284d6a7d6b01700a87607c12c07366604000358a135a9f5a603b124034060de13c14c211a11140106a82f0ae11c468ac0720d00786613a1c9019891440cc1d8630ea150b28be3b01a0269810040948280003a7740388209062c2505619cdb4008412a243074005280018058913367f5a00860f6d881b059032099b28711960fc2e24c06a1601208f6c819c3c0400beda8018b06b8c080c2ab1264fcb60d12d6c0004a4e1ea4645c13b1a44ac0009e0da3200b2e76921f81c3026ce00036a7d1426b5c10be0228612282d024c09b60000da9f4509ad7180ec052502da4a1918fe23a40c4836c2ee6ccc391b1b6179b326527e368b124c27447db381b6c03ac058f6322640c798e076d880101d0403880382b20a000488961900003697714a2c0dda25538179b312a14086d278be002014ad14400c90cb90b004edc00075214a6b4759002f26dcfe93f0005dc52c7a190320580276e0450758be036d80e79851ec6dc5429527e77d7c9255f03d17b902148da001b5c0b80fc8c0c26049300009e0da5bc690c816009db81141d62f80db6039e6187b1b7154a5c9f9df60230c523681e8bfc692fe006d70130190920a18136500027836973170320580276e0450758be036d808191d1fa3d8db86531a4fc570906d84950f0f443a3490e0036b82e04395e1f8c09b480013c1b4ba9191902c013b702283ac5f01b6c064d212891ec6dc54a9627e77d7e9255f8370523681a4bec01b5c0f80dc8c897604d8c0009e0da5c49d8185565a49f9da6004ac002784f89e8b9935030aacb52516004ac002784f89e8ba91201a03058bae030aac87169600b8c2c12b14c0109300949c208cd0023c20000801322c0f440848048c081703c0425188415435a1b00f1270104fcb3124,
0x13169190d1d31022841a80827e5988d10d0760903601f0420b9b215d0701f5b38191da0a4398b26ca15877904672b40df80e044d99b68371d800c75b5c1462b4730950020140d0b86c6c08001ad0784f5230bf17e7b8db14d000c659290e2180246301855624c9f96c600750b98f52f00482236c6044ac0075227a27dbe2746fce393e03b0a61080882d0249a00c8266ca8ccbe8286d8034060de5ccd214380949c24d800b018e1d97735429692c9f1bd260db8b98f51301680a84b1560144a88a02c1f81c0c50760209f966190c09b390b2ae1b8428606d600c75b5c0440384484e6cc2485e01a0006b41e13d06e2e0859570dc2143036b01a030632171242f002006486498178571440680f82c6c80a80e36a0a61085987602a12c070b80220b40906a1a4025270f51264fd8036c6cc2c0d385b2ba0dc3e3636041bc6b877184000d68371429f035b830783145580512a138022583ca5d0f20f518a3ac0d00035a9f01e171184028f525b298b159809515a28db1a634c4c9c0101d3ba01c588b505c0340610b2ae1b8428606d62485e004766ec8930f505e15c5101a03e0b1b202a038da8298421661d80a84b01c2e00882d0241e81836c6ccbb5230830ac339b6b0217c858828002422c0d385b3b4c00612811f20a04ba820006b41b8a14f81adc183cb2a5cc6904d0d06041580006e0f18dc120062f80680c340cd0608df2aa190a30b50784880075206ed21aa03c6989098c93b144288d11550c80a80e36a1622d4bd00019e14883a310c413c35a4c23c2d09020a2b24c5b7a680320981485d6ca0a004a4e1ea24c9fb0042e3182119403e0b1b22c80e80f05815d06e1f1b1b020de35c3b8c50f6010bf2430343289602f0ae138448000d6284d68374f0e0dacb4d170345800185564ac04a4e1ea4d40027c4f09d0b71742e09e8581ac5e00ac8280222aa10002e51980a004a4e1ea3f9a9018556520958000d6df93e278,
0x110a425990465a48f0c010414adb4d48e92681002f8be1bc414000cf0e8038258150b426004a4e126c003c9780320981807a0240b40885705edb0611e31ead980680c13c298680041aa170318753422280b07e0703143d80827e598643026ce0040294000c90c1485d6ca13c35a4c03e0b1b202a038da8018eb034d70001ad13c0f05817004038803905000670a810629e7c1928d429c0018b326e3cc80028851605b0b5b000129387a8600009f0b816e4ec5c93d0797144fd801120009f13d1750c0004028b60dc2143036b1708e53a13c16eda4018eb034d706300035a4f42e00f00e19839034072aed942d36744c09f1cc6dc0cd5502b20a31c848730523b40c9d7486d94d311a21c1601206c03e084173645320ec000cf1c22341800949c24d80012088db0581aa2c05741b8ec15a399b18380fa5cc7a98a0f21546688516c1b9b5b020104fcb31240b83604a8521ce0040281a112138070226cc2fd1b1f502c3b9b380035a4f44f8c63de6d86300021cc6592809076854b895c68c338e98811420d41206c03e0841736417e0482200827e5988d10d06e3b0568e612a004460f80222edb60050986f49813e398db9b183b604000d693d4fa1700088c1f0170028b60dc2143036b0f60209f96619000c7584c6b8000d693d4fa2781d9ea2983185607a00031c8487350656c868371d8208508350481b00f82105cd90558cf0a439c2700e044d987f8ea168591b780827e598b01470aa334428b60dcdac018eb6b828c568e612a0040284c1708d4be83b6c6c08001ad27a9f4bbb7e48ee346700a000a644009f2ec88c538c90044540071e62cc498a00201031c828000566b00071e632cac018ab666b1c6b0cc0104fcb305906c0047990a340404758050988ccbe80035a4f53e9776fc91dc6b4b0766b07f8ea168591b782b20a008631011581e8003ab2d0074ee8073cc2ac270282e22602d0150864acbc012088db171082,
0x120e841c171e700e10772c127e002ceb796f6dfdbbb877283b4f313f2560013b1704f05d13a16e2e5c7c761261ea003a927c2e6504228451ea003a92b04f86b030861768c08000a435e24c4993f600000bba7b1d65b1800004f25dc688d16000013b9771ce5ad800004ea5dc138276e0002668a51b03c1b8000ba027c6a9cd6e00026609f1a4481b780014332ae70ce2c8dbc005ce13e33477b6d00027e63dcb120241b600098a2941682d6d800050dc89881102236c0017204f8bb176db0004c413e2e85d36b000286e38c619adac0009f98771c2f85f6d400050dc5038071b50001433045c8b96d40004fdc5982314e5b690012f8528bf394da40009fb872fc520a46d00025e8a517047db38009762943f07e6ce00050cbab7c1f43eb670016f84f8b71dcd9c004ba13e1782f3660012e45284b096d98000a19716f0218436cc002de09f044089b300097027c5b1c96ca0025b0a504c099b28001436ec2e85d6ca00050cb71683b5b280013f6ee5b88f11ed90000a1b720b0163640002865a86c0d8d900009f96b6e4581c86c6002590a50f81f1b18001436dc518a36c600050cb314a3b1b180013f2cedb88e2c4930004b014a21cb0a4c00027edacb110cd6db100013f2bed987b226c0800394ba21e45a302000e4ae78560acc08005ca71e04809302000e32e48550aac08005c671610020302001711c487410ec08005c270e0e01c302000e0adf81502ac0800380b7a0640cb020016e9bf824048c08005b86fa0dc1bb020016d9bd83f07ec08005b46f21ac433020016c9bb818030aac958004ec9e93e2744f006c0db60000690d41ae344698d51ac012025270f50005c8b71702e85d8018036b80005209e1400200413f2cc0003606a0b40807100720a000c41511e2954bd95309e1ad261f14642b451b634de8d41485d6ca6ec0301a4ea8e49e0b76d24a8208d911cd88019726b82c0001ad13c1482903b1c21a801326,
0x1e3c3443a0c50543a4339561be034060a61a0010139070b8188441452a465cc18e30fe0040b9440643480294200c02c070b602c178088ba3360807100720a0009218929c3501c1b10aa2ec300520006b402f1e2188388506b1963c8cc000ea40f11f24628209ccc0b20e641ca29520081703108832e60c7187f0702707208013e6c42a8bb1a28542d04f04e1183480102e510190d24685080300b01c2d80b05e0222e82919b04038803905000000d6805e3c4318b34a1481998d1770145c0100e200e4140000000bc788620e214c64830380702909e2443508dc968040b8188440e700205ca20321a4014a10060980385b0160bc0445d0c80006b4a113e4fa1b42786b10c320278cb0e2000d6a7d0dad147386b10c13c65871110188021fb3784104801209420c019d63fe3e4e11d70b80040b9440643480294200c130070b602c178088ba0b41802900035a5089f27db0c5d8688770de74c0a8b700027cbb06b0c0a108705806e2c00f8210786a43c07418a0a845864008114019d61843e4e12143ae3c02e00102e510190d200a5080301a01c2d80b05e0222e82d1240a406c001ad00a438a131627c9f01382a116190020450b83143a0785d24d4019d6002014a100e16c0582f0111743080b94400c068190d20c03c02d1240a4000d694227c9f13d01b03639c758271a20013e1771e03c0230690e63d0008172880c8690052840180580e16c0582f011174148cd8201c401c828000006b402808e3cc5c799d71ac124008172880c8690052840180d00e16c0582f011174168920f304823c290290006b4a13176963d03787702a2dce98d62e21682c83604823c290290006b58bb4b4fa3cc0794138eac58c1eb0663e8100e200e4140000102e510190d200a508030160bc0445d1680160385b052164424001ad00a0238f31727d548781d027e003a9320560d25aac52072c38d580848ed14018ef4ce4fc003776f2dedbf977,
0x13363d80702e0780841a85806e2c00f1271c002c081d10962d80e8c80001b41c8110ce5586f80d0182c4aa0a61a048c009b82f80d42c0050ae0bc2388d0601545d8780e83141188510823c120490501444801209420c0188107a6684104806e2c00f127004784000100264587b1d10962d87006d4e01180e8c80001b49f80e0d21180d8a40b413c908f4360050008172880c8690052840180d00e16c0582f0111741487887b0006b40e8e51ba5c01a0392506d47088d0601545d8de37418c7d20321c1601b8b003e0841e1a90f01d06282a11619002045006758610982382cc2c8190441700d8b20e61183482911e090eb8f01481682780102e510190d200a5080300b01c2d80b05e0222e82919b056414000020760746580035bc783d8030602347083906803c0386613a1c819855176758610f93848518b9eb554a640d8460d20a4478243ae0040b9440643480294200c02c070b602c178088ba0a43c05219b056414000020760746585a09e000d6f1e632164559b10aa2ec7f8ea0ac3340103b03a24430052196000d686b09e000260910c01482d0590006b40483b0d21180d8a42423d0d801409e0040b9440643480294200c0385b0160bc0445d0c8076068001ad0121b42ca434aa003a90092860ec5603b3621e82a8bb0c00004f80921c1ac2603f11c2b598ac43864888d1a62985d4052573c434c0204c1641cd6132e1b21ec0c0e85b8094828000b806c2306905223c121d71e00040b9440643480294200c02c070b602c178088ba190290001ad013c78a106d09e2f4cc000ea40f1212462821301208f0521641b06908c004a9a6c1ce0142605705e13c088ba190000d69420da9f4520201c401c129050003445200035a0146582055ade4f424d02605000005e3e290780360b275c008172880c8690052840180580e16c0582f01117466c100e200e4140005a1962707208013e090478520522914c8f30006b402808,
0x1b025dd8b09f0520d8399091983580700007291d3e9776fcc5c0f88f01017412084266570071d103a000521776fe04476af51e000c550a81521941d00e1b421c9c07c272098ca8bf32c360048dc15c0b4810c31703d8ea8113b207400752078d845281a01a030a199e41c45c600113b2068008050284880013eea44ec1e2460361a02689a0fa008f08000262bc038100102dc0a8180420f0dc8c10020140a19f1ec7440e8160004fba913b0789185201a222184040e003a003a90a44f8058508823a61bc1b8b00102bc0381003c324538023c29683f8131ec0583b8540b60d4e881d01c0009f03c072d25a6a4614841dc1a7d0301cc591c701e01c8322a1a808c5c99944829c0f06c066094080361980a00186f07a2841b82c1ae3ec3404d04817404116056250e881d01c0009f03c072d35230a420f21d3eb4fb0a00c0b0540b6054070612201d4318123b2044500c003a003a913b0780dc0a0c71082d09b8a503c1b05f09a0fa0205b9053c2000081d103a0001e0371496f8090614360616e9be01c07400752684ddc0885a0340003500e0f019c511941622d41a8580180f0298420022309784711a0c02a8bb00a0441880400c66c0b00e0283800587418a08c4288411e090248280a22400904a10600c4083d33420824037160078938023c20000801322c3d8e881d0962d8640000da0683c0672aa688cc0f217a4b8009b83e60d42c005022380369f625a1d06282310a210478240920a028890024128418031020f4cd0820900dc5801e24e008f080002004c8b0f63a2074258b61900003694102c26cda20d01e01cce9500a22400904a1060cc1c1ed1383904009f10823c120490500c42f84038a0545b86e01a030588b505c0d42c053084004028111242307c04711a0c00188107a668011e1000040099161ec20824037160078938551763805e06d3e4254e881d0962d8640000da4f40a02702e568a210816255002006,
0x100050c03006008000a280701606c007530080100380f014004160052840f83b0190441502d81516e11c3505517609c070160da0500d00027c508a20131c61fc1c0261383904009f0622d8839520e20a40d81f0220503000e0040ac101160200240027d13e0e52380a7526fc1c0020560808b0100622d80480a026099d501b030084170010580144484e07c1d80c82201c0545b82702c1b40a00027c508a213d48c03d1d1f7292074008051cc254020072b00688695b12e00c1807a0aa1102803906803c3309d0e40ccc60d70ee0543e89a0d01347f8ea0ac338621ac40606c0f06c0462e49e82c04817408002056080578000120fc5180801c058368140004f8a114413c09c138bd001d481e24628201c0227a4f08f88791e0ac338621ac40606c118b925259c208070200081582015e000040d50f2718d5817288024070160da0500d00027c508a203d05838800000a2e0941282a0200000482b20a04c004130547b40d810000434131510200022380700e06c002130000000d80021e04c0981000001c100f6012001878100200240071f0367440e8140006a804abf308901208ee2701f09d07e1b612cc9a504445b4991c01b421c9995c272098048dc15c0b4810c31703d80e8201c401c828001d8690d29a337c258018aa1502a43283a3b2038000a5028369a12e065e188780870123705702d20430c5c0f612c00c550a81521941d1d9028104600ca1825bc1586d3f80380e80027c508a213b03403c03ba73882f1d20333c20000819f1ec7440eac62ce0880c87607c058071080004f8a1752276d0da623f1480500f81105233ce881d0e20583000e0100a83182107822c320880c406c0d15a0020140a00027dd4a3293b0780ac77823172444f609318e2105a13714a078361e100033ce881d001d4a29039692d55a2a471482841506b10c4d8e09831c61fc1c1ed1383904009f0622d80104c0006c08b0f601c0038f1ab,
0x9ac03600400010006000000c40080240032a0000c400009000c60008020560800080000400c6700300a0026500408600c020009700005780001200c000050020200a001000280018d50060004f8010ac004005cf00a06402800b7a0103c8040017440191e006038003930021d80080e000e04029c600a0380039500843c0200c00166c0183e006030005890026ac0080c00167402a3e0340440035f00832803811000d340181701e0440036100280cac01b0040ac1001e0d808c5c8af000024b70100100500500c01a014018a60080581081f00202c030000780442a86a08e15c0c00c01c2eca481447404c0e80006e0182d85411427806015024004058110280380003c48a00c3b8fb0060a0660240ba264748740381c0af94766c42c200c63240100ea384200a8128150fa2683404d2dc0400102b0402bc000080280881b06900c19cab0df018024070000789141c8110e8314118e93125386a0380360984e0e410027c6b0cc022050188b60040ac101160200243000e00161ec889f04434002016000904109230080580023f03e9e40b0008c4068178160011740c1f802c0022c8131ee0580045000e1180b00089c0180980600e0009f01628801c030008c803c0b0040280013e00c0180100024900a0140200007602ccd810]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW2_sound F c_K 11 c_Sw (by decide +kernel)

theorem f1_eq : (fun x : Fin 5 → Bool => f0 (insertBit ⟨0, by omega⟩ false x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem f2_eq : (fun x : Fin 4 → Bool => f1 (insertBit ⟨2, by omega⟩ true x)) = f2 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f2 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f1 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f0 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (13 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_70725__k7.Helpers

theorem PEqualNP.Outside.V_meta_70725__k7 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752325199833770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368752325199833770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_70725__k7.Helpers.upperHalf, PEqualNP.Outside.V_meta_70725__k7.Helpers.lower_0⟩
