import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96083__k8.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (4042189782680893089836510287167 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (938291726865759 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (56562527 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (863 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [13]⟩], 14⟩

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

theorem upperHalf : HasCircuitSize 7 f_0 8 :=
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
0x100000524000020e0000000000000008360c0000082c0000000000000002d2a0008280000000054000000082548000000000000000000000002229ca682207000130000000043000e351e06000000000004800210003884c00146000000000000000516050000000011000000000012c0000000000000000000000000000d02151204000e10020300000188008084280543000e0801ff001fe000007f400001fc7ec000000010400508407e9410000037c0000061001f9294003780000000374000cc000c8277e140290a3288a100000000dc4fdf77d9f57d0000000000000000000000000000000007cc000000000000000000002c7c9f17c1ef00000000007b8000000000000001ed7b03f7ad3e0013d000000003e00000000007a80000000001e936de8000000000000000001e70013c7980000000368000000000000000007953b0f53a7913978c0000000789e1780a04e1df00000001de0000000000000000000020d37775dc27ddb000000009e769d9761d74d800759d50c5d4208812007f001d300135181340f00000000000004cc000000000000001d274400001d073d32739cd0000000000000004c530730d91f84a17c7d001cb001ca00000360007240035dc84bdc70000000000001c60000000000001c500000000007107c1787b0ec004b80070c9d4b5c200000000000012c704004ac00700d6271bf001be001bd4a9bc26c006edba1e8791741f001b96e1b76d800000000012900000000d5000006d5b41e077000006cc006c8006c43a0007600000000003500034db0001af001ae0000000000001ad4a1ac0007500039001ab0005c0000000000000006a800001a90e0006a00069c001d00049c73268723481b060490040401c100140301809,
0x10000000000000000000000000000000000000000000000000000000570000000000000000000000000000000000000000000000000000021c00000000000000000000000000093c000000000000000000000000066000000000000000000000015b000000000000000000000000000000000000000000000000000002300000000009380000000000000002e0000000000000009364c0000000000000000024b92800000000004400000000000000000000000002cc00000000000000000000003d81c000b20015a3d4f43ccf200249564000024891e4600000000000000000000000000000091400000000000000000910f1000000000090c000000000000000000000000000908b100000906400000000065000000000000000000003c000000008fe3e0000000000000000023d0000000000560000000000000000000023c3be3b0000000000000003b957000008ea395580000238000000000000000000002c000002378da358d000000af8cc00002328c6300000019155001542b8ed3b0000022f000863acea8b8008b40000153000000022c8ac000022a0000054a2900000000000022800000000000000089cad3a626002250015100224000000000088cac54000000000022200000000000000088400000000000053cab000e88814e87c00000e7000000000000000000000000000000534aa0000000000000005300000000000002a61e18c8539a1d0021c86e1a8640000000000000000000000000000000000000000000000000000000000000000218000000000085c00000000000000000000000000000000002160000000000002150000000000000000000000000000000000000000000003954b85000000003902884d4a002128461083c00,
0x16418f0000000056000000000000000000000001d00000154541b8000003000000240000000014c47a400000000000000018e4602500000310000000030c6d0d8000028f0000000117148190000045800000000a416a380000000a358da328b6300000000000000000000000000000028a000000000000000a240045688a1c00a185100000000000000000000a14004500062d8aa100023c50a0c0000000001891b0000018800000000c2a0800a0587000000000000186002809fc0000000000009f98500000000c19f58460d13001821ad1200000000c060400601110000000000000009f000000bf000000008e4417f5f90f43800000002f97d0027b5f04f2f4002f08d2327a2ec6a4340000000000465ec000000000279000000017a000000000000000000009e2779d8009d400000009d1799cd780000000000001779c800000692e8204317642d0a9c5755d000000004250800000001730000041d065c8009c26f0000000000000009b80000000000000026d9b000000009acb90026a4148b5c66941103000005c000408009a16f99c00000000016e000000016d000004056c2e0009996b5a800001690010000000001680be652dcb69900059c35598002d40098d655900000000988000000000000002610026000000000000000058d623fc000000000000000b497e5e9740000000000000025c22800000000000000045000000000096cfe00000000fd584000025a0000000000002590000000000000000000096000000003f000000000004e0025700000000001a0fb00000002563e8000000000000000000025500000000f9950000000022400000005825300000000f80000000000090883dc00000000004d0006794a51000000025057d5e57400,
0x100000000000000069800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b9c00000000000000000000000000000000000000000000000001a5b9800000000000000000000000000000000000000000000000002e50000000000000000000000000000000000000000000000000002ee4498d1264d000000262e36912533c9700000002e2b86e00000068c00002df000000000000000b782b0000000000000000000000002052ddb72dbb6ad9b6000002d7b5ad500000b52d3b4800b46d0b3c00b3acd002cc000000000000000000001207125895251a23380000000b2c00b2ac9b22c7b1ac5002c4b0c0000000000000005b685a067d2433523678cc24d222499d32d210000000000002c2b06c0afd9c66d9a66598af9973292047d9616abd002bc1642647abb474c9aeab9ae000002b7adab5ad000002b30781a47195000170dc0803c0046c58acab100000000000000000194002b00000000000abc000000000000002ae0000000000002ad00000ab00000000aac000000000000002aa000000000000000aa4000000000000002a8000000000000000002a70000000000002a6a94000000000000a9000000000000000000a8c000000000000002a2000000000000000002a1000000000000000a829f000000029ea769ca6e9a000c8000002442a1c00000000a66980000064c00000000019200000002970000000000034000029631e9500000002940000000191000000000002800000c6316930000003000002920000000000a44570000046800000004646f0000e00000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bac0000000000000000000000000000000000000000000000000000002ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e9ba00000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x112eb88d192419c258001ae560a99542ae554ab0529ef00432446032030a65450e318e64c00aeb2ba002bf870b386bcf302e03c4800301924632c488ca001d49a123f32a05d170851d43a516800490cb6b4144004b84ca8c9502368418565429f8f314401aa8000aeb2ba000d797531a0097018d1926004f86105ea742793d042025518015d6574001af2e6344012df1a23248789e0800914d8503de0b0062a5002bacae80035e5c4f4802014324c41e908402d5104f27808404aa3002bacae80035e5bc6402a190aec4b8702bc068ae19531a344cb00a002bacae8005606bd3e233006470d0aca58eb1161ac22bc0003827332c008050c91828f8418565429fd1e14401aa8000aeb2ba000d7a7932a008050c917e8e03082f53a2391f821012a8c00aeb2ba000d7a7731a008050c911a8cc20024536a152102c018a9400aeb2ba000d7a751a23454b8135b8b6d6d2d95b0bad6e95e000ac8aeab52bc0013f95c5685780017b238accaf0000de3240027c1924782c81001aa80920ce12c0113c0904b864cc6a4a1a2a5ccb11f32a3208e15d2b893d4e000f0e5780027c192b5969ad05d604804aa319c5704b24f0089e04815e32663524a9c001e1d5595d0009f064ad55a4b3d66aeb0280315289649e0113c0902ba64c2924c53a003c3aa92b802c088004f83256a2d159cb3165aeb5440113c0902b864c2924b53a003c3aa749e65468a9732c47d2795e2ba5706411c001e1ee825c560970003c932664d2e00078ea9d5725c000f15532ad4b8001e1aa5558970003c1548aa92e00077ea8d54a5c000ef1512a84b8001dd2a154e970003b9540a992e00076ca7d52a5c000ed54f2a34b8001d929d544970003b0538a852e00075ca6d5025c000eb14d29e4b8001d5299572bac002b552eae1758003629f15baeb00028d3c2b15d60031425c5569702b8c8532a7cc9a9756ca913e2b255e9e00b11c574a754e29b534003ddaeb,
0x11ba0200714a0981c8078e41ec3389e0dd0a2a68a006c5365082329d28a1b9508070b24fc0aa990006ac4f8960100384b04c0e20038f30f01041c670ce32e0038f30f0104247b04806cb05602bf57c0038f00821a390720f60e41201b19b3346640071e61e0200290b2941201b0e429484c7b07157a0038f30f010014838960102d0b216312c0d89e807001c780432c36c00c8e09d1ba14492015532368c3865230a844f91105a1494e89e17c10c6129b26a43459116534574fb80068427d8797829203c3a04d40614d4f03911281c622a30ee1d87f20918ca940400e2c858c4b03627a01c2c94905264c001ab1426d4079b836e6d8da80021d0c09e80f24c1c84c8710984fc0413c1ba1454d1400d8a6ca104653a514372a100e0393109606c1649e924006470408800fe1f85d8021922e8aa02a02c9905882602a06c142992ba001a11780e027cfb86631836c379493265740009f3561b4bbb2d27a03c690fc0b63e81b8f80e657c00311626c5d8f90e0124f00027c01450c0e29e02003550012012a8c0a00c54a04405aa20089e00a924532001a134c0e2280d51380064709c93d2703001105453c4f08988618aa8cae8002f01c4bb0a13460040c2995d65740027c04c28c510a1140001a11aa95e490240361c85287b00801c1304c998001c790530f212020670484368690ca1800084a9a0963ee564f78185320013e00a12e68c7a1241e6338790961e200038db3560295081ef3d23c47924d1e63d0022780a80886013853c308218be13c5754d8000e36cd583182e283c028b62cc0001d03c88d529a1a0e00c1e43c05c03c000a21428a111ce185a17070c0b81d34067ccf123001d498c34c28674c0191c3a62044007f0fc001871788f67ec02278052844c99173f6a70000a43527e802278052840c99173f4a70000a434e7fc0227805283cc98463fea74000a434a7f802278052838c98463fca74000a43468b40027c,
0x119e21c338383a608029a9e53a5740075235ac388483d286c8c509420345702387012a2504995e28465800323142deda537f0e05146695e034570ab2354685f4aa97f32c00c8e1dc3b64dc881da21c00864926000c8c50b7b694dfc3817828400c8e1eb3d4a0c430c554678c9d9852b463d501e22240882a29e2ba001918a12f01b49300f24c1c84c87100043a0993f08a3c40c80522e0580003a078d81969252f45100e8f1032003a936006ecb48b80508a5e8138293260113c0004f80057595d2807e8ff9fe45a0001d5698ca0f04f45114828c530c45460113c0004f80057595d2807e8ff9fe45a0004f357148288031b90f21e02e01e00051187447140068ae0470e02544a0932bc7ec50196000c39abb777141c05081a2b8904c495315a3b0758bb00432434996000c39abb777141c23d0a00089e0298201701ed4f06e0965c86b0004f80040c2995d6574a00a3144284502a10012bc1e9411ea0113c0c414c2e424aa308c1048109c0009f000818532bacae940146288508a053a0025783d27e3d0022780a60805c07a53c45cfe2662560013e001030a657595d28028c510a1140a70004af07a4f47981743a188420e54380012430ea963c8031d226817c9983b000cb4a24641e21401580323811caf18d1a27a46402c018a940100a19223031a33026bac190004f80c4a00e0038a786f82f53a3781229b1b80d54d00064d2b852b431627bc190b11e23c8ac8f31e83d4ae80061d2b852b426ee375080b11ea2f0ae80014ad0a3d07112c25c588f5178750ae8004f80282381a2b81c04a894126684af1401c00714f0df05ea746f0245363701aa9a000295a11790b203c038e41ba350b120a322a989426041aa615380824a0113c1b512c0382c93f0006aca000f00e3902c9251ba0dc441f9048a6c698fd40a02d510044f06d44b0003560149f80824a0382c8f90b680017a9d0880e5030095460113c1b512c000d590b,
0x10e04f5a137748e9e93c17612800c8e2c858a5797381a2b8250cb1a5254003a907027a91d3d2782ec9f068002192625200ba15a0003838a6ee9e45c803238b256315e5d069495000ea41c09ea472ec9f13b894004324c123a2fa8d800070700c498cb7b4f60d81705c0623cc0312f06c1204a0490f82e40027c002bacae9403f47fcff22d000d585203d12a0c4170791ea000d683d2822507211a01e0008400820c4288709301e01c7209301c3607b0ce23a33c000a461e0f62d94306c00c8e2ea03457118a3045e658d11d83ae758bdae94649e8010c924c4a81b0b251c0113c0511485a4de8f70e60202207501e3904982327e01c2b8872a63614d0061ea1247983105c2800c8160009f000aeb2ba500fd1ff3fc8b43e0b913207c00356148c38241a31a02748680007ac4450b790e20d8d18d007aa092729128c5cce525a42ea883802d11e1948c84b2e47212ca160900d8cd99a332475508044f01182090225a3e42d8080880e40027c002bacae9403f47fcff22d53a000520060100f4a1b2321624c6695e034570ab23947aa00aa97f32c00c8e1df3ce6189b9de2200086492625400191b4a142dfdc38700e0068ae0470e02544a0932bc658000702f24a81482724a6d81193f00e15c439930089e00a82641c2800c8f203a0580027c002bacae9403f47fcff22d5320001d0a461c0f04c81a2b811c3809512824caf1fb27206ccb1595ae0a14c82d0a4a741106d04074c3383853c56d4a0a74e873c5987701008c4c8871100dc9516c07e1b14daa50089e0a101603e360030f50923cc1882e1404bc0027c002baca01fa3fe7f91687c17257400356148c388483d2a6068ae24350e54c568ec1d62ec010c90d26580030e6eed6dc70708f44e40191c1a00ac9c8c013e445079ee5100015803db66dfd8c326700e3838959346340410be28a10c6183f2d84a8440375360b4478412044b52aa140900d90aa5633065c8e808,
0x12ec4c0a39905480113c0004f8005759403f47fcff22d02e214750e936c15c5a14403a28cfb87f03c6f8e09c60764800b01b0e00883f0661005749503a0000e85230f0781c09d81a1b66d89e1d92f62c88b29a1524001f86c536398b784108ca74559060961b9508044f00a4139930009f000aeb2ba500fd1ff3fc8b40382502e0740b0621083950728b4901140d15c19a578568ec1d62e8cb0b92541a4010c9102228028340000e85203c0e111a2544e8a315a32a3e6eee01ca3430fe334af01a2b88ecc124748c915461960fe4a8f99f531800038380728d343688100a1141d8270de0013e0015d6574a01fa3fe7f91683403c5240227812064c0003a148c3c1e178277744400032387d8fa0002f05d8b71729301fc0288a074080368004f80057595d2807e8ff9fe45a0d00f1490089e02a29e0000e85230f0785e09ddbd0fc00c8e0811001fc3f0002f05da3d8b900a5d898147320a901a01e04c45402278050a640027c002bacae9403f47fcff22d0000e85203c2776c8380032382044007f0fc1a40d91504ca64010c90e0568c7aa02b6a541b0220a8a78268740ca46425a6f1563f06900f00e0e444a262121dc3b0fe2a25e0e70a718ca94db02522e09c1499302e0746612233a32c0b0004f8005759403f47fcff22d5420113c1f70681e40289503e4283e92a2ba001ab0a40e05044a0032387c4f8286276794c28002f0e01c238e2ec1b4380021924489d1863d000038380632c79c397706c008649122744389b09406c0882a29e09a0e05c88618aa8c0d91504ca64218c307e994548f806e03c039ad4b0885369c5408639500391121c01688f0825b89629d0ca46425a6e25ca84942614586d82b8b422e09c1499302e074741092a45e499148324a9cce0ca02c0013e0015d6500fd1ff3fc8b54d8044f07dc1a05c00a2540f90a0bc4a8ae8006ac2903813d17600c8e12a1022003f87e176008648ba2a834000752,
0x11421c0030190fc0584a08017623c0f84812a001ab0a40e0150601e43462601105453c574000a16980243881a2267b0511a310c315518044f02141804e0361c0ae81a0000e85230f0784ec478032387549214002aa646d1870ca4615089f2220b42929d13c2f8218c25364d4868b222ca68ae8000e31e8bb09f10a0990701e0c40554c8a310a05c0e89011e4800b01f0762541d0a70009f000aeb2ba500fd1ff3fc8b4003561489185682641c0784201553228c7503b0740013e0015d6574a01fa3fe7f9168000742901e13b4862401320e03c3940aa991463a41d83a0009f000aeb2ba500fd1ff3fc8b40003a1480f09da4111e0180c87e1962446501703a2404788902c07c4a8006ac2912313a14e28c4285f02a098b30620009f000aeb2ba500fd1ff3fc8b54c85d00c0643f0cc02c1788480512a07cba8e8000d585213a48a240c91482f2548990004f80057595d3f47fcff22d54e4e10705c10840c3d0052141785d8060321f89109212a0580f940000d585213a48623c030190fc6749099c001d481e13a4822240b81d0b4680cf99e246003a903c2861f83f8250360a14c82d0a4a741106d0402282ea9e2965a0948a40a2a68549001aa0fc3629b156418e384b0dca840b81d1d05d4491211220583306f04e1142f9930089e0630a74e64c40287e03e2540027c002baca01fa3fe7f916aa52ba001ab0a40e04fc4000f1c85280400e0984fc7b0ce3f64f0f01101724a834802192204038000e0d85a6f1e6eedfdc0311626c7dca07f11e0b4a288907210c6183f2d43554d8414ce3987d05b01e01c3a04d1545c01005353c1dc3b0fe2a25e0988a718ca94db0571685100b81d10a28c2f85d124484488160009f000aeb2ba500fd1ff3fc8b54e8044f07dc1a0782540001d0a40781c09f8370fc1d44494508630c1f96a5360b4478412dca74078070e81345517004014d4f1b24ba89d388d44be8ad3b9d0416a5953005,
0x1001d4c2a0004f80057595d23c500fd1ff3fc8b40075314814c030190fa1783402900a46c000362744f81c142ea4058042543527753da372da4acfea8f5381103a89303e0f035033038a78070822fc5949e93e31638c6399334801c2c03e09e0840100a1922345782a026bac20003238164c68d13d23200027c2822dc4d82453604006aa002402551814018a940880b5442880a92416c2100b8e719470c02ade29a0180c81a02c1741d11b328538a02990520001b2468a1554240081100dc33838000c64033120104240f9a20fc001237522860680b8e72445346599429c001235552820580307e1ac5c4778c11061595089c2023b45f86105ea744d8b715e234200245362687f8ae17a1801aa9a00a0b85001902c0c0458032384a8c68d13d23203188c0640614c802014324470b00428cc09aeb0009f05294002003550012012a8c0a00c54a04405aa203407c298006ac0a44901703a8a873a684529d8ca8060fc0b85001902c07c3188c0f640c7718307819c1c033038a78e8a75488a24f91621a8830c8aa63985dc781140562cc3b80801c2201b8930464fc1808b0640614c84805201c2c08221e1001229b0064709518d1a27a46402c0040286488e160085198135d60013e0a528004006aa002402551814018a940880b5440680035606e14c040230e20c045832030a640711a34e3dc3989d2f81801aa9a0881d41f18a004324470b046604d758210064709500a31a344f48c80009f05294002003550012012a8c0a00c54a04405aa2034001ab1070900201187206022c190185320388d1aa1f216cf09800c20bd4e8440720f8c500219223858233026bac108032384a80518d1a27a4640004f8294a001001aa8009009546050062a502202d5101a000d588582910a0c02404e0360a14c8044f01c00f8004f80057595d2807e8ff9fe45a254128ad0a8001ab0a40346d80d0200a6a789282705264c0003a35a0f38f071,
0x1014561198135d60013e2e32803800e29e1be0bd4e8de048a6c6e0355340001eb436c0294221e60c6028ac10c0be8cc09aeb0009f01882e0f05000800d54004804aa302803152811016a88510151e8a641480007a4fc1d0022706386488d15e2dc4d8441981001229b3023b8150135d61641981c53c0013e0e120a53c2b2a102003550012012a8c0a00c54a04405aa2144054920b60c405c0ca1f1120e90f1043861c03f05411412002853280a641480006c9181e01d0881e83d8054d40742980006c919a68480e23fc4d16d38041c6b8480004f0a02460780e42212a01400c8e05831a344f48c80009f07114002003550012012a8c0a00c54a04405aa211e14c438570880001e13b68a919a4b550e2a10f6a5e36200c8e12a31a344f48c8410a4d520020143245e8ae46604d7586006aa680027c1c45000800d54004804aa302803152811016a88478530464fc3881e01e01d732e55c81f82a00048c0f09db45692d578f0440100387e8d307a1ac320420881d41f04f0420085e1fb1ba0614c8c917a2b815054026bac3003553400c8e05941c3c80c98d1a27a4640004f8388a001001aa8009009546050062a502202d510990a63380003c88cd15a4b55e3c41c040710103ec938670700e4070d930855d359c40941554f83e09e084158500580f43586421088c2116527a01c2c13e31638c639930781a81981c53c008050c917e3b48089c05404d7586105ea740191c0b2634689e91900013e0e120a53c2b2a102003550012012a8c0a00c54a04405aa2144054920b60c405c0c8921122443c0060e01f82a1405320a4002462785001e039274120498d31fa6b07d8080900000310e634c8d93b200104201c8930ec2cc1c84400043991b270104200184802c0e82ea690900682a00006c919a6c5003a0742a0004920640c8540005143811b0a80001d8530009f11991f578478a001001aa8009009546050062a502202d51053,
0x10ae054000360100690705303a280380f20320b80003661c0540f83c0d40cc0e29e2985ac1c80e02c1282aa9f15842c3e02b0a00b01e86b0c841c6b842004258fd8c917a2b8150135d61800191c0b2634689e91900013e1f81fe268030700b41500f0211362dc1303553404006aa002402551814018a940880b5442880a924280a641482327e01c540b500a068128530ae0001b34205c190841500d60f41c8160941554f8ac2161241585005807c1e06a0660714f00e2985ac1302327e01c12803238634689e9190108010bc3f6374540b50ae3245f8ed0c20a82a0135d60013e01001aa8009009546050062a502202d512012022700283a0a60bd4e859144054921405320a4000366844fc108642105403583d0720582505553e0f8278210561401601f0781a81981c53c0384117e0464fc038a816a0140d0250a615c0191c31a344f48c8084008050c911a2bc2002a0a804d758004f804006aa002402551814018a940880b5445041229b0b22880a924280a641480006cd09a38260103ec938670700e4070160941554f83e09e084158500580f43586420e7242102327e01c1283c0d40cc0e29e004258fd8a816a15c648c11de0a82a0135d620c0191c0b2634689e91900013e0e12e2358028680fa14c2b2a102003550012012a8c0a00c54a04405aa2144054921405320a4000366845040f26c44015cab9841b20140d0580a60001b27d7045dc35b1b02c03c7214a0100382613f00e3d8670a00e033c0b1740d00a40f03a4c60b80e854001c781e81a19e0183e83a0bc1a01483b36c0942b8342ce3c43810c0880680003d6860744284e07c72c898a137459c1301500c1c03e83a0bc1a06b97328ca415101b050a644329214c0013e0015d6500fd1ff3fc8b55195d1440a40003d148068521691341454d0a20520013e0015d6574a01fa3fe7f91684405c0788603b00c1c00d0540f60e83d0b80900740003648c15cf3063,
0x106c5740007114a0685c85912c2880f02905a000389760301f82a01000050c0b0890a8040028004820551280400090c092240080011f8010d00041480007a040248010004fc0687c0020009d8054e00a401800abc010ba0290060022d0011300b41701a0020001b00321c4d81301b05010c610021922041106d040a783306f04e114998060e01682a1bf1aa400548f806e0fc3629b11e054c98a2052060188004f8034a00090740441b2992ba4105504d07003c0382505e0840201a0ae0140e82e0a60001b0700029e4180150064702395e31a344f48c80040286488c0c60b9198130640614c8015d65740003635e0340b04a0aaa7c0191c08e578c68d13d23200100a19230477905444580d700503a0b829a3302620c2b2a1002bacae8004f8034a595f0e615ca00090740441b2573560680003620e010030700b41502b9bc2526ecb40a40a2a680227818829814aa300a23c29818062a640a81d05c0001b54c35a034068105407e8001a9012024092a33fe000d383a0388094f1fe0006940880b022a89168003460d80191c31a344f48c80005d8bc1af0280013e00a0620614c94002003550012012a8c0a00c54a04405aa2144078148006865d83882d03613842828532574001760e227c0f08509c2603f8250360a14c82d0a4088368201141754f25234c94cd416035e1983782708a17c030700b4150e112c2de3987d05b0ae1042329d11e0540281d0a60013e0015d6500fd1ff3fc8b4c995d1440a40f02e2c26cc0d00006c42c1088509c0980d8285321983782708a4d0030700b41502490b15896cd812e20c2ac2586e11e054c98211f834832918542088368202082a8268740ae0140e8530009f000aeb2807e8ff9fe45aa78ae8a2052078171613680680003621a0bc348b925400864881000d35bbb807285d8380261300d800009632c79c3b802ee0840c0b1532001a1b2614a0780400e29424c7b0ce0984fc03825,
0x8b300800c000000000200c01e004000010000560040000064c00c7b803014000028022280080e00700124800876002002158040e6004004140063c00200900165c0100f01c02c028020004180097700200c0035b008690098160360100010b00a734020008be0040307002c004068050004f0020cc020150020002820040b8190260480a8010009100203903c0380a0ac00804406018004001238131e09c9140032280ac0001c00e0240024764c0447201b0300008680b03e04c0f01103000084802046008058000120601e0180000018c0131b204c000006360504101a0000018981107a044000006420304e80c0000018880a0600280000061e02cc180b02801c004840309f40c00700121c0990f02601c0047f0346200d0070012340897c02201c0047d01822c060070011ec0513f01c002098020040286481d0001b0038070360008780e01c06c0000703c604058140001ac0e8580000038f81b1dc06c04800b1202c1600b044001c701c084084110007120682501c044001c1818066080110007000502001e044001bd8130c0074110006f20441901a044001bb80c028060110002ec000150540000300c0004f802409aeb044001588000009f0061400120e8088360006b811143036080001ad01840c06003000d340d8060e00583d80d0f4014004510180315281b0013180580b54406c004c10421554f81b0012ec0e01c53c06c004b80400914d81b0012cc0f03553406c004b103a2880e8290002900d9f70360600500013e0749201b2800025781a0680680180068606c0307002c1e40685c00a0022381a25402800179030138180990a60400c01b050a645102903457400071014945468db36c1604c0184a08486399312e0013e00a2800241d011]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨4, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨2, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨2, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 6 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (5 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_96083__k8.Helpers

theorem PEqualNP.Outside.V_meta_96083__k8 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4042189782680893089836510287167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4042189782680893089836510287167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96083__k8.Helpers.upperHalf, PEqualNP.Outside.V_meta_96083__k8.Helpers.lower_0⟩
