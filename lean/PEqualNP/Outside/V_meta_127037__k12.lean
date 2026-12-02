import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127037__k12.Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
namespace ElevenGateFamily
def Exact (n : Nat) (f : (Fin n → Bool) → Bool) (k : Nat) : Prop :=
  HasCircuitSize n f k ∧ ∀ s, s < k → ¬HasCircuitSize n f s
end ElevenGateFamily
namespace FreshGate
def pin (useAnd a b : Bool) : Bool := if useAnd then a && b else a || b
end FreshGate
namespace InputWiring
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity ElevenGateFamily
variable {n m : ℕ}

private def wire (p : Fin n → Fin m) (i : ℕ) : ℕ :=
  if h : i < n then (p ⟨i,h⟩).val else m + (i - n)

private def renameGate (p : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wire p)⟩

private def renameCircuit (p : Fin n → Fin m) (c : Circuit) : Circuit :=
  ⟨c.gates.map (renameGate p), wire p c.output⟩

private theorem readWire (p : Fin n → Fin m) (x : Fin m → Bool)
    (tail : List Bool) (i : ℕ) :
    (List.ofFn x ++ tail).getD (wire p i) false =
    (List.ofFn (x ∘ p) ++ tail).getD i false := by
  by_cases h : i < n
  · simp only [wire, dite_eq_left h]
    rw [List.getD_append _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · simp only [wire, dite_eq_right h]
    rw [List.getD_append_right _ _ _ _ (by simp),
      List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
    simp

private def step (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]

private theorem trace (p : Fin n → Fin m) (x : Fin m → Bool) (gs : List Gate)
    (tail : List Bool) : ∃ more : List Bool,
      (gs.map (renameGate p)).foldl step (List.ofFn x ++ tail) = List.ofFn x ++ more ∧
      gs.foldl step (List.ofFn (x ∘ p) ++ tail) = List.ofFn (x ∘ p) ++ more := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, rfl, rfl⟩
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    simp only [step, renameGate, List.map_map, Function.comp_def, readWire, List.append_assoc]
    exact ih _

theorem rewire_ops (q : Fin n → Fin m) (g : (Fin n → Bool) → Bool) (c : Circuit)
    (fit : FanInTwo c) (computes : ∀ x, c.eval (List.ofFn x) = g x) :
    ∃ d : Circuit, FanInTwo d ∧ d.size = c.size ∧ d.gates.map Gate.op = c.gates.map Gate.op ∧
      ∀ x, d.eval (List.ofFn x) = g (x ∘ q) := by
  refine ⟨renameCircuit q c, ?_, ?_, ?_, ?_⟩
  · intro gate hg
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    simpa [renameGate] using fit w hw
  · simp [Circuit.size, renameCircuit]
  · simp [renameCircuit,renameGate,List.map_map,Function.comp_def]
  · intro x
    obtain ⟨more, left, right⟩ := trace q x c.gates []
    simp only [List.append_nil] at left right
    change (renameCircuit q c).eval (List.ofFn x) = g (x ∘ q)
    rw [← computes (x ∘ q)]
    change ((c.gates.map (renameGate q)).foldl step (List.ofFn x)).getD (wire q c.output) false =
      (c.gates.foldl step (List.ofFn (x ∘ q))).getD c.output false
    rw [left, right, readWire]

theorem rewire_size (q : Fin n → Fin m) (g : (Fin n → Bool) → Bool) {s : ℕ}
    (h : HasCircuitSize n g s) : HasCircuitSize m (fun x => g (x ∘ q)) s := by
  obtain ⟨c,fit,size,computes⟩ := h
  obtain ⟨d,hd,sz,_,eq⟩ := rewire_ops q g c fit computes
  exact ⟨d,hd,sz.le.trans size,eq⟩

theorem embedding_size (q : Fin n → Fin m) (r : Fin m → Fin n) (inverse : Function.LeftInverse r q)
    (g : (Fin n → Bool) → Bool) (s : ℕ) :
    HasCircuitSize n g s ↔ HasCircuitSize m (fun x => g (x ∘ q)) s := by
  refine ⟨rewire_size q g, fun h => ?_⟩
  have hi (i : Fin n) : r (q i) = i := inverse i
  simpa [Function.comp_def, hi] using rewire_size r (fun x => g (x ∘ q)) h

end InputWiring

namespace PhysicalRestriction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev St := Bool ⊕ ℕ

def sv (nv : ℕ → Bool) : St → Bool
  | .inl b => b
  | .inr j => nv j

def simpAnd : List St → St ⊕ Gate
  | [] => .inl (.inl true)
  | [s] => .inl s
  | [.inl b, s] => .inl (bif b then s else .inl false)
  | [.inr j, .inl b] => .inl (bif b then .inr j else .inl false)
  | [.inr j, .inr l] => .inr ⟨.and, [j, l]⟩
  | _ => .inl (.inl false)

def simpOr : List St → St ⊕ Gate
  | [] => .inl (.inl false)
  | [s] => .inl s
  | [.inl b, s] => .inl (bif b then .inl true else s)
  | [.inr j, .inl b] => .inl (bif b then .inl true else .inr j)
  | [.inr j, .inr l] => .inr ⟨.or, [j, l]⟩
  | _ => .inl (.inl false)

def simpNot : List St → St ⊕ Gate
  | [] => .inl (.inl true)
  | .inl b :: _ => .inl (.inl (!b))
  | .inr j :: _ => .inr ⟨.not, [j]⟩

def simpG (op : GateOp) (ins : List St) : St ⊕ Gate :=
  match op with
  | .and => simpAnd ins
  | .or => simpOr ins
  | .not => simpNot ins
  | _ => .inl (.inl false)

def okG (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

lemma simpG_inl (nv : ℕ → Bool) {op : GateOp} (hop : op = .and ∨ op = .or ∨ op = .not)
    (ins : List St) (hl : ins.length ≤ 2) (s : St) (h : simpG op ins = .inl s) :
    op.eval (ins.map (sv nv)) = sv nv s ∧ ∀ j, s = .inr j → .inr j ∈ ins := by
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;>
      simp [GateOp.eval, sv]
  · rcases a with (_ | _) | j <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;> simp [GateOp.eval, sv]
  · rcases a with (_ | _) | j <;> rcases b with (_ | _) | l <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot] at h <;> subst h <;> simp [GateOp.eval, sv]
  · simp only [List.length_cons] at hl
    omega

lemma simpG_inr (nv val : ℕ → Bool) (st : ℕ → St) (hw : ∀ a j, st a = .inr j → val a = nv j)
    {op : GateOp} (hop : op = .and ∨ op = .or ∨ op = .not)
    (l : List ℕ) (hl : l.length ≤ 2) (g' : Gate) (h : simpG op (l.map st) = .inr g') :
    okG g' ∧ (∀ j ∈ g'.inputs, ∃ a, st a = .inr j) ∧
      op.eval (l.map val) = g'.op.eval (g'.inputs.map nv) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rcases hop with rfl | rfl | rfl <;> simp [simpG, simpAnd, simpOr, simpNot] at h
  · rcases hsa : st a with (_ | _) | j <;> rcases hop with rfl | rfl | rfl <;>
      simp [simpG, simpAnd, simpOr, simpNot, hsa] at h
    subst h
    refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa]⟩
    intro j' hj'
    rw [List.mem_singleton] at hj'
    exact ⟨a, hj' ▸ hsa⟩
  · rcases hop with rfl | rfl | rfl
    · rcases hsa : st a with (_ | _) | j <;> rcases hsb : st b with (_ | _) | k <;>
        simp [simpG, simpAnd, hsa, hsb] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa, hw b k hsb]⟩
      intro j' hj'
      rw [List.mem_cons, List.mem_singleton] at hj'
      rcases hj' with hj' | hj'
      · exact ⟨a, hj' ▸ hsa⟩
      · exact ⟨b, hj' ▸ hsb⟩
    · rcases hsa : st a with (_ | _) | j <;> rcases hsb : st b with (_ | _) | k <;>
        simp [simpG, simpOr, hsa, hsb] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa, hw b k hsb]⟩
      intro j' hj'
      rw [List.mem_cons, List.mem_singleton] at hj'
      rcases hj' with hj' | hj'
      · exact ⟨a, hj' ▸ hsa⟩
      · exact ⟨b, hj' ▸ hsb⟩
    · rcases hsa : st a with (_ | _) | j <;> simp [simpG, simpNot, hsa] at h
      subst h
      refine ⟨⟨by simp, by simp⟩, ?_, by simp [GateOp.eval, hw a j hsa]⟩
      intro j' hj'
      rw [List.mem_singleton] at hj'
      exact ⟨a, hj' ▸ hsa⟩
  · simp only [List.length_cons] at hl
    omega

def ostep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun a => w.getD a false)]

def sstep (m : ℕ) (acc : List St × List Gate) (g : Gate) : List St × List Gate :=
  match simpG g.op (g.inputs.map fun a => acc.1.getD a (.inl false)) with
  | .inl s => (acc.1 ++ [s], acc.2)
  | .inr g' => (acc.1 ++ [.inr (m + acc.2.length)], acc.2 ++ [g'])

lemma difP {α : Type} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬p → α) : dite p a b = a h := by
  simp [h]

lemma difN {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a : p → α) (b : ¬p → α) : dite p a b = b h := by
  simp [h]

lemma getD_big {α : Type} (l : List α) (d : α) (a : ℕ) (h : l.length ≤ a) : l.getD a d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

lemma getD_snoc_lt {α : Type} (l : List α) (v d : α) (a : ℕ) (h : a < l.length) :
    (l ++ [v]).getD a d = l.getD a d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_snoc_eq {α : Type} (l : List α) (v d : α) (a : ℕ) (h : a = l.length) :
    (l ++ [v]).getD a d = v := by
  subst h
  simp [List.getD_eq_getElem?_getD]

lemma getD_snoc_gt {α : Type} (l : List α) (v d : α) (a : ℕ) (h : l.length < a) :
    (l ++ [v]).getD a d = d :=
  getD_big _ _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)

lemma getD_fn {α : Type} {m : ℕ} (F : Fin m → α) (d : α) (a : ℕ) :
    (List.ofFn F).getD a d = if h : a < m then F ⟨a, h⟩ else d := by
  by_cases h : a < m
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [difN h]
    exact getD_big _ _ _ (by simpa using h)

lemma ostep_len (G : List Gate) : ∀ Y : List Bool, (G.foldl ostep Y).length = Y.length + G.length := by
  induction G with
  | nil => intro Y; simp
  | cons g G ih =>
    intro Y
    simp only [List.foldl_cons, ih, ostep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma ostep_length (w : List Bool) (g : Gate) : (ostep w g).length = w.length + 1 := by
  simp [ostep]

lemma ostep_lt (w : List Bool) (g : Gate) (a : ℕ) (h : a < w.length) :
    (ostep w g).getD a false = w.getD a false := getD_snoc_lt _ _ _ _ h

lemma ostep_eq (w : List Bool) (g : Gate) (a : ℕ) (h : a = w.length) :
    (ostep w g).getD a false = g.op.eval (g.inputs.map fun a => w.getD a false) :=
  getD_snoc_eq _ _ _ _ h

lemma ostep_gt (w : List Bool) (g : Gate) (a : ℕ) (h : w.length < a) :
    (ostep w g).getD a false = false := getD_snoc_gt _ _ _ _ h

def Inv (c0 m : ℕ) (A : Prop) (Y w : List Bool) (S : List St) (G : List Gate) : Prop :=
  Y.length = m ∧ S.length = w.length ∧ c0 + G.length ≤ w.length ∧ (∀ g ∈ G, okG g) ∧
  (∀ a j, S.getD a (.inl false) = .inr j → j < m + G.length) ∧
  ((w.length = c0 + G.length ∨ A) → ∀ a j, S.getD a (.inl false) = .inr j →
      w.getD a false = (G.foldl ostep Y).getD j false) ∧
  (A → ∀ a b, S.getD a (.inl false) = .inl b → w.getD a false = b)

lemma inv_step {c0 m : ℕ} {A : Prop} {Y w : List Bool} {S : List St} {G : List Gate} (g : Gate)
    (hg : okG g) (h : Inv c0 m A Y w S G) :
    Inv c0 m A Y (ostep w g) (sstep m (S, G) g).1 (sstep m (S, G) g).2 := by
  obtain ⟨hY, hlen, hcnt, hok, hval, hw, hc⟩ := h
  have hnl : (G.foldl ostep Y).length = m + G.length := by rw [ostep_len, hY]
  have hol := ostep_length w g
  unfold sstep
  cases hs : simpG g.op (g.inputs.map fun a => S.getD a (.inl false)) with
  | inl s =>
    dsimp only
    have h1 := fun nv => simpG_inl nv hg.1 _ (by simpa using hg.2) s hs
    have hsj : ∀ j, s = .inr j → j < m + G.length := by
      intro j hj
      obtain ⟨a, _, ha⟩ := List.mem_map.1 ((h1 (fun _ => false)).2 j hj)
      exact hval a j ha
    have hA : A → (g.op.eval (g.inputs.map fun a => w.getD a false)) =
        sv (fun j => (G.foldl ostep Y).getD j false) s := by
      intro hA
      have hv : ∀ a, sv (fun j => (G.foldl ostep Y).getD j false) (S.getD a (.inl false)) =
          w.getD a false := by
        intro a
        rcases hsa : S.getD a (.inl false) with b | j
        · exact (hc hA a b hsa).symm
        · exact (hw (Or.inr hA) a j hsa).symm
      rw [← (h1 _).1, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact (hv a).symm
    refine ⟨hY, ?_, ?_, hok, ?_, ?_, ?_⟩
    · simp [ostep, hlen]
    · show c0 + G.length ≤ (ostep w g).length
      omega
    · intro a j ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        exact hval a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        exact hsj j ha
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hP a j ha
      have hA' : A := by
        rcases hP with hP | hP
        · exfalso
          have hP' : (ostep w g).length = c0 + G.length := hP
          omega
        · exact hP
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hw (Or.inr hA') a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        rw [ostep_eq w g a (by omega), hA hA', ha]
        rfl
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hA' a b ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hc hA' a b ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        rw [ostep_eq w g a (by omega), hA hA', ha]
        rfl
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        rw [ostep_gt w g a (by omega)]
        exact Sum.inl.inj ha
  | inr g' =>
    dsimp only
    obtain ⟨hg'ok, hg'in, _⟩ := simpG_inr (fun _ => false) (fun _ => false)
      (fun a => S.getD a (.inl false)) (fun _ _ _ => rfl) hg.1 g.inputs hg.2 g' hs
    refine ⟨hY, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ostep, hlen]
    · show c0 + (G ++ [g']).length ≤ (ostep w g).length
      rw [List.length_append, List.length_singleton]
      omega
    · intro g2 hg2
      rcases List.mem_append.1 hg2 with h2 | h2
      · exact hok g2 h2
      · rw [List.mem_singleton] at h2
        rw [h2]
        exact hg'ok
    · intro a j ha
      show j < m + (G ++ [g']).length
      rw [List.length_append, List.length_singleton]
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        have := hval a j ha
        omega
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        have := Sum.inr.inj ha
        omega
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hP a j ha
      have hP' : w.length = c0 + G.length ∨ A := by
        rcases hP with hP | hP
        · left
          have hP2 : (ostep w g).length = c0 + (G ++ [g']).length := hP
          rw [List.length_append, List.length_singleton] at hP2
          omega
        · exact Or.inr hP
      have hev := (simpG_inr (fun j => (G.foldl ostep Y).getD j false) (fun a => w.getD a false)
        (fun a => S.getD a (.inl false)) (hw hP') hg.1 g.inputs hg.2 g' hs).2.2
      show (ostep w g).getD a false = ((G ++ [g']).foldl ostep Y).getD j false
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        have := hval a j ha
        rw [ostep_lt w g a (by omega), ostep_lt (G.foldl ostep Y) g' j (by omega)]
        exact hw hP' a j ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        have := Sum.inr.inj ha
        rw [ostep_eq w g a (by omega), ostep_eq (G.foldl ostep Y) g' j (by omega)]
        exact hev
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        exact absurd ha (by simp)
    · intro hA' a b ha
      rcases Nat.lt_trichotomy a S.length with h2 | h2 | h2
      · rw [getD_snoc_lt _ _ _ _ h2] at ha
        rw [ostep_lt w g a (by omega)]
        exact hc hA' a b ha
      · rw [getD_snoc_eq _ _ _ _ h2] at ha
        exact absurd ha (by simp)
      · rw [getD_snoc_gt _ _ _ _ h2] at ha
        rw [ostep_gt w g a (by omega)]
        exact Sum.inl.inj ha

lemma inv_run {c0 m : ℕ} {A : Prop} {Y : List Bool} : ∀ (gs : List Gate) (w : List Bool) (S : List St)
    (G : List Gate), (∀ g ∈ gs, okG g) → Inv c0 m A Y w S G →
    Inv c0 m A Y (gs.foldl ostep w) (gs.foldl (sstep m) (S, G)).1 (gs.foldl (sstep m) (S, G)).2
  | [], _, _, _, _, h => h
  | g :: gs, w, S, G, hg, h => by
    simp only [List.foldl_cons]
    exact inv_run gs _ _ _ (fun g' hg' => hg g' (by simp [hg'])) (inv_step g (hg g (by simp)) h)

def st0 (i : ℕ) (c : Bool) (a : ℕ) : St :=
  if a = i then .inl c else if a < i then .inr a else .inr (a - 1)

lemma st0_lt (i : ℕ) (c : Bool) (a : ℕ) (h : a < i) : st0 i c a = .inr a := by
  simp [st0, Nat.ne_of_lt h, h]

lemma st0_eq (i : ℕ) (c : Bool) : st0 i c i = .inl c := by
  simp [st0]

lemma st0_gt (i : ℕ) (c : Bool) (a : ℕ) (h : i < a) : st0 i c a = .inr (a - 1) := by
  simp [st0, Nat.ne_of_gt h, Nat.not_lt_of_gt h]

lemma succAbove_val {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  unfold Fin.succAbove
  by_cases h : j.val < i.val
  · simp [Fin.lt_def, h]
  · simp [Fin.lt_def, h]

lemma inv_start {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin (n + 1) → Bool) :
    Inv (n + 1) n (x i = c) (List.ofFn fun j => x (i.succAbove j)) (List.ofFn x)
      (List.ofFn fun k : Fin (n + 1) => st0 i.val c k.val) [] := by
  have hi := i.isLt
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro a j ha
    rw [getD_fn] at ha
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inr j at ha
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        have := Sum.inr.inj ha
        simp only [List.length_nil]
        omega
      · rw [h2, st0_eq] at ha
        exact absurd ha (by simp)
      · rw [st0_gt _ _ _ h2] at ha
        have := Sum.inr.inj ha
        simp only [List.length_nil]
        omega
    · rw [difN h1] at ha
      exact absurd ha (by simp)
  · intro _ a j ha
    rw [getD_fn] at ha
    rw [List.foldl_nil, getD_fn, getD_fn]
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inr j at ha
      rw [difP h1]
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        have hj := Sum.inr.inj ha
        subst hj
        rw [difP (by omega)]
        congr 1
        apply Fin.ext
        rw [succAbove_val]
        simp [h2]
      · rw [h2, st0_eq] at ha
        exact absurd ha (by simp)
      · rw [st0_gt _ _ _ h2] at ha
        have hj := Sum.inr.inj ha
        subst hj
        rw [difP (by omega)]
        congr 1
        apply Fin.ext
        rw [succAbove_val]
        have h3 : ¬ (a - 1 < i.val) := by omega
        simp only [h3, ite_false]
        omega
    · rw [difN h1] at ha
      exact absurd ha (by simp)
  · intro hA a b ha
    rw [getD_fn] at ha
    rw [getD_fn]
    by_cases h1 : a < n + 1
    · rw [difP h1] at ha
      change st0 i.val c a = .inl b at ha
      rw [difP h1]
      rcases Nat.lt_trichotomy a i.val with h2 | h2 | h2
      · rw [st0_lt _ _ _ h2] at ha
        exact absurd ha (by simp)
      · subst h2
        rw [st0_eq] at ha
        have hb := Sum.inl.inj ha
        rw [← hb, ← hA]
      · rw [st0_gt _ _ _ h2] at ha
        exact absurd ha (by simp)
    · rw [difN h1] at ha
      rw [difN h1]
      exact Sum.inl.inj ha

theorem elim_one {n : ℕ} (i : Fin (n + 1)) (c : Bool) {f : (Fin (n + 1) → Bool) → Bool} {t : ℕ}
    (h : HasCircuitSize (n + 1) f t)
    (yd : Fin n → Bool) (hdep : f (i.insertNth true yd) ≠ f (i.insertNth false yd))
    (y0 : Fin n → Bool) (hy0 : f (i.insertNth c y0) = false) :
    HasCircuitSize n (fun y => f (i.insertNth c y)) (t - 1) := by
  obtain ⟨C, hfan, hsize, hcomp⟩ := h
  have hok : ∀ g ∈ C.gates, okG g := by
    intro g hg
    have := hfan g hg
    simpa [okG] using this
  have hrem : ∀ (b : Bool) (y : Fin n → Bool),
      (fun j => (i.insertNth b y : Fin (n + 1) → Bool) (i.succAbove j)) = y := by
    intro b y
    funext j
    simp
  have hinv := fun x : Fin (n + 1) → Bool => inv_run C.gates _ _ _ hok (inv_start i c x)
  generalize hR : C.gates.foldl (sstep n) (List.ofFn fun k : Fin (n + 1) => st0 i.val c k.val, []) = res
    at hinv
  have hwl : ∀ x : Fin (n + 1) → Bool, (C.gates.foldl ostep (List.ofFn x)).length = n + 1 + C.gates.length := by
    intro x
    rw [ostep_len]
    simp
  have hev : ∀ x : Fin (n + 1) → Bool, (C.gates.foldl ostep (List.ofFn x)).getD C.output false = f x :=
    fun x => hcomp x
  change C.gates.length ≤ t at hsize
  rcases hst : res.1.getD C.output (.inl false) with b | j
  · have hconst : ∀ y : Fin n → Bool, f (i.insertNth c y) = b := by
      intro y
      obtain ⟨_, _, _, _, _, _, hc⟩ := hinv (i.insertNth c y)
      rw [← hev]
      exact hc (by simp) _ _ hst
    cases b
    · refine ⟨⟨[], n⟩, by simp [FanInTwo], by simp [Circuit.size], ?_⟩
      intro y
      show (List.ofFn y).getD n false = f (i.insertNth c y)
      rw [hconst y]
      exact getD_big _ _ _ (by simp)
    · rw [hconst y0] at hy0
      exact absurd hy0 (by simp)
  · have hlt : res.2.length < C.gates.length := by
      obtain ⟨_, _, hcnt, _, _, _, _⟩ := hinv (i.insertNth c y0)
      rw [hwl] at hcnt
      by_contra hge
      have heq : res.2.length = C.gates.length := by omega
      apply hdep
      obtain ⟨_, _, _, _, _, hw1, _⟩ := hinv (i.insertNth true yd)
      obtain ⟨_, _, _, _, _, hw0, _⟩ := hinv (i.insertNth false yd)
      rw [hwl] at hw1 hw0
      have e1 := hw1 (Or.inl (by omega)) _ _ hst
      have e0 := hw0 (Or.inl (by omega)) _ _ hst
      rw [hev, hrem] at e1 e0
      rw [e1, e0]
    refine ⟨⟨res.2, j⟩, ?_, by simp only [Circuit.size]; omega, ?_⟩
    · obtain ⟨_, _, _, hokr, _, _, _⟩ := hinv (i.insertNth c y0)
      intro g hg
      have := hokr g hg
      simpa [okG] using this
    · intro y
      obtain ⟨_, _, _, _, _, hw, _⟩ := hinv (i.insertNth c y)
      have e := hw (Or.inr (by simp)) _ _ hst
      rw [hev, hrem] at e
      exact e.symm

end PhysicalRestriction
namespace FreshInputExact
open ElevenGateFamily PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {n : ℕ}

def extend (f : (Fin n → Bool) → Bool) (i : Fin n) (op : Bool)
    (x : Fin (n+1) → Bool) : Bool :=
  f (Function.update (x ∘ Fin.castSucc) i (FreshGate.pin op (x i.castSucc) (x (Fin.last n))))

private theorem at_snoc (f : (Fin n → Bool) → Bool) (i : Fin n) (op b : Bool) (y : Fin n → Bool) :
    extend f i op (Fin.snoc y b) = f (Function.update y i (FreshGate.pin op (y i) b)) := by
  simp [extend, Fin.snoc_comp_castSucc]

private theorem neutral (f : (Fin n → Bool) → Bool) (i : Fin n) (op : Bool) (y : Fin n → Bool) :
    extend f i op (Fin.snoc y op) = f y := by
  rw [at_snoc]
  have e : FreshGate.pin op (y i) op = y i := by cases op <;> simp [FreshGate.pin]
  rw [e, Function.update_eq_self]

private theorem changed (f : (Fin n → Bool) → Bool) (i : Fin n) (op b : Bool) (x : Fin n → Bool) :
    extend f i op (Fin.snoc (Function.update x i op) b) = f (Function.update x i b) := by
  rw [at_snoc, Function.update_self, Function.update_idem]
  cases op <;> simp [FreshGate.pin]

private theorem genericRead {a : ℕ} (x : Fin a → Bool) (j : Fin a) :
    (List.ofFn x).getD j.val false = x j := by
  simp [List.getD_eq_getElem?_getD]

private theorem upper {f : (Fin n → Bool) → Bool} {k : ℕ} (h : HasCircuitSize n f k)
    (i : Fin n) (op : Bool) : HasCircuitSize (n+1) (extend f i op) (k+1) := by
  let route (l : Fin n) : Fin (n+1+1) := if l = i then Fin.last (n+1) else l.castSucc.castSucc
  obtain ⟨c, fit, size, computes⟩ := InputWiring.rewire_size route f h
  let first : Gate := ⟨if op then .and else .or, [i.val,n]⟩
  refine ⟨⟨first :: c.gates,c.output⟩, ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · cases op <;> simp [first]
    · exact fit g hg
  · simpa [Circuit.size] using Nat.succ_le_succ size
  · intro x
    let v := FreshGate.pin op (x i.castSucc) (x (Fin.last n))
    let y : Fin (n+1+1) → Bool := Fin.snoc x v
    have arr : List.ofFn y = List.ofFn x ++ [v] := by
      rw [List.ofFn_succ']; simp [y, List.concat_eq_append]
    have wire (j : Fin (n+1)) : (List.ofFn x).getD j.val false = x j := by
      exact genericRead x j
    have head : first.op.eval (first.inputs.map fun j => (List.ofFn x).getD j false) = v := by
      change (if op then GateOp.and else .or).eval
        [(List.ofFn x).getD i.castSucc.val false,(List.ofFn x).getD (Fin.last n).val false] = v
      rw [wire, wire]
      cases op <;> simp [GateOp.eval, v, FreshGate.pin]
    have eq : y ∘ route = Function.update (x ∘ Fin.castSucc) i v := by
      funext l
      by_cases e : l = i
      · subst l; simp [y, route]
      · simp [y, route, e, Function.update_of_ne]
    change _ = f (Function.update (x ∘ Fin.castSucc) i v)
    have computes_y : c.eval (List.ofFn y) = f (y ∘ route) := computes y
    rw [← eq, ← computes_y]
    unfold Circuit.eval Circuit.wires
    simp only [List.foldl_cons, arr, head]

private theorem zero_form {a : ℕ} {f : (Fin a → Bool) → Bool} (h : HasCircuitSize a f 0) :
    f = (fun _ => false) ∨ ∃ i : Fin a, f = (fun x => x i) := by
  obtain ⟨⟨gs,o⟩, _, sz, computes⟩ := h
  change gs.length ≤ 0 at sz
  have empty : gs = [] := List.length_eq_zero_iff.mp (by omega)
  subst gs
  change ∀ x, (List.ofFn x).getD o false = f x at computes
  by_cases ho : o < a
  · exact Or.inr ⟨⟨o,ho⟩, funext fun x => (computes x).symm.trans (genericRead x ⟨o,ho⟩)⟩
  · exact Or.inl (funext fun x => (computes x).symm.trans
      (PhysicalRestriction.getD_big _ _ _ (by simpa using Nat.le_of_not_gt ho)))

private theorem extend_not_zero {f : (Fin n → Bool) → Bool} (i : Fin n) (op : Bool)
    (x : Fin n → Bool) (hx : f (Function.update x i false) ≠ f (Function.update x i true)) :
    ¬HasCircuitSize (n+1) (extend f i op) 0 := by
  intro small
  have dep : extend f i op (Fin.snoc (Function.update x i op) false) ≠
      extend f i op (Fin.snoc (Function.update x i op) true) := by
    simpa only [changed] using hx
  rcases zero_form small with eq | ⟨j,eq⟩
  · rw [eq] at dep
    exact dep rfl
  · refine Fin.lastCases ?_ (fun l => ?_) j eq
    · intro last
      have e (y : Fin n → Bool) : f y = op := by
        rw [← neutral f i op y, last]; exact Fin.snoc_last ..
      exact hx ((e _).trans (e _).symm)
    · intro old
      rw [old] at dep
      apply dep
      simp only [Fin.snoc_castSucc]

theorem contract_size {f : (Fin n → Bool) → Bool} (i : Fin n)
    (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) {s : ℕ} (small : HasCircuitSize (n+1) (extend f i op) s) :
    HasCircuitSize n f (s-1) := by
  obtain ⟨x,hx⟩ := depends
  obtain ⟨y,hy⟩ : ∃ y, f y = false := by
    cases h : f (Function.update x i false) with
    | false => exact ⟨_, h⟩
    | true =>
      refine ⟨Function.update x i true, ?_⟩
      cases e : f (Function.update x i true) <;> simp_all
  have restricted := PhysicalRestriction.elim_one (Fin.last n) op small (Function.update x i op)
    (by simpa only [Fin.insertNth_last', changed] using Ne.symm hx) y
    (by simpa only [Fin.insertNth_last', neutral] using hy)
  simpa only [Fin.insertNth_last', neutral] using restricted

theorem exact_extension {f : (Fin n → Bool) → Bool} {k : ℕ} (base : Exact n f k)
    (i : Fin n) (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Exact (n+1) (extend f i op) (k+1) := by
  refine ⟨upper base.1 i op, ?_⟩
  rintro s lt small
  obtain ⟨x,hx⟩ := depends
  have hs : s ≠ 0 := fun eq => extend_not_zero i op x hx (eq ▸ small)
  exact base.2 (s-1) (by omega) (contract_size i ⟨x,hx⟩ op small)

theorem exact_extension_iff {f : (Fin n → Bool) → Bool} {k : ℕ}
    (i : Fin n) (depends : ∃ x, f (Function.update x i false) ≠ f (Function.update x i true))
    (op : Bool) : Exact (n+1) (extend f i op) (k+1) ↔ Exact n f k := by
  refine ⟨fun extended => ⟨?_, ?_⟩, fun base => exact_extension base i depends op⟩
  · simpa using contract_size i depends op extended.1
  · intro s lt small
    exact extended.2 (s+1) (by omega) (upper small i op)

end FreshInputExact

open ElevenGateFamily
def tab (n w : Nat) (x : Fin n → Bool) := w.testBit (tableIndex x)
theorem reindex {n m : Nat} (q : Fin n → Fin m) (r : Fin m → Fin n)
    (inv : Function.LeftInverse r q) (f : (Fin n → Bool) → Bool) (k : Nat) :
    Exact m (fun x => f (x ∘ q)) k ↔ Exact n f k := by
  have b := InputWiring.embedding_size q r inv f
  exact ⟨fun h => ⟨(b k).mpr h.1,fun s lt small => h.2 s lt ((b s).mp small)⟩,
    fun h => ⟨(b k).mp h.1,fun s lt small => h.2 s lt ((b s).mpr small)⟩⟩

namespace CheckedLower

namespace Gates

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 7) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 7) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 7) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

def LI (i : Fin 7) (f : F) : Prop := Ind i f ∨ ∃ e, f = fun x => xor (x i) e

def Prog (s : Set F) (f : F) : ℕ → Prop
  | 0 => Av s f
  | k + 1 => ∃ (t : Bool) (a b : F), Av s a ∧ Av s b ∧ Prog (insert (comb t a b) s) f k

theorem Prog.done {s f} (h : Av s f) : Prog s f 0 := h

theorem Prog.gate {s f a b k} (t : Bool) (ha : Av s a) (hb : Av s b)
    (tail : Prog (insert (comb t a b) s) f k) : Prog s f (k + 1) :=
  ⟨t, a, b, ha, hb, tail⟩

theorem av_mem {s : Set F} {f} (h : f ∈ s) : Av s f := Or.inr ⟨f, h, Or.inl rfl⟩

theorem av_ins {s : Set F} {f} (g) (h : Av s f) : Av (insert g s) f := by
  rcases h with h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, Set.mem_insert_of_mem _ hu, h⟩

theorem av_not {s : Set F} {f} (h : Av s f) : Av s (fun x => !f x) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨_, hu, Or.inr rfl⟩
  · exact Or.inr ⟨u, hu, Or.inl (by funext x; simp)⟩

theorem av_rs {s t : Set F} {i c} (hs : ∀ u ∈ s, Av t (rs i c u)) {f} (h : Av s f) :
    Av t (rs i c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact hs _ hu
  · exact av_not (hs _ hu)

theorem av_cheap {s : Set F} (t) {a b : F} (ha : Av s a) (hb : Av s b) (h : Cst a ∨ Cst b) :
    Av s (comb t a b) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e (fun _ => e) b = b by funext x; cases e <;> simp [comb]]
      exact hb
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e a (fun _ => e) = a by funext x; cases e <;> simp [comb]]
      exact ha
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩

theorem smp_av {s : Set F} {i c} (hs : ∀ u ∈ s, Smp i c u) {f} (h : Av s f) : Smp i c f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨b, h⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!b, by funext x; exact congrArg not (congrFun h x)⟩

theorem li_av {s : Set F} {i} (hs : ∀ u ∈ s, LI i u) {f} (h : Av s f) : LI i f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨e, rfl⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!e, by funext x; cases e <;> simp⟩

theorem restrict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → (∀ u ∈ s, Smp i c u) → Smp i c f) := by
  induction k generalizing s with
  | zero =>
    have h : Av s f := p
    exact fun t hs => ⟨0, le_rfl, .done (av_rs hs h), fun _ h' => smp_av h' h⟩
  | succ k ih =>
    obtain ⟨tag, a, b, ha, hb, tail⟩ := p
    specialize ih tail
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs _ hu)
      exact ⟨j, by omega, q, fun he => by omega⟩
    · obtain ⟨j, hj, q, act⟩ := ih (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hs _ hu))
      refine ⟨j + 1, by omega, .gate tag pa pb q, fun he ss => act (by omega) ?_⟩
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have sa := (smp_av ss ha).resolve_right (fun h => hc (.inl h))
        have sb := (smp_av ss hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x e => by simp only [comb, sa x e, sb x e]
      · exact ss _ hu

theorem strict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

theorem li_smp {i c f} (h : LI i f) : Smp i c f := by
  rcases h with h | ⟨e, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨xor c e, by funext x; simp [rs]⟩

theorem kill {i : Fin 7} {t : Bool} {a b : F} (h : (∃ e, a = fun x => xor (x i) e) ∨
    ∃ e, b = fun x => xor (x i) e) : ∃ c, Cst (rs i c (comb t a b)) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]

theorem double {i : Fin 7} {s : Set F} {f k} (p : Prog s f k) (hs : ∀ u ∈ s, LI i u)
    (hf : ∀ c, ¬ Smp i c f) :
    ∃ c, ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) → ∃ j, j + 2 ≤ k ∧ Prog t (rs i c f) j := by
  induction k generalizing s with
  | zero =>
    have h : Av s f := p
    exact absurd (li_smp (li_av hs h)) (hf true)
  | succ k ih =>
    obtain ⟨tag, a, b, ha, hb, tail⟩ := p
    specialize ih tail
    by_cases hl : (∃ e, a = fun x => xor (x i) e) ∨ ∃ e, b = fun x => xor (x i) e
    · obtain ⟨c, hc⟩ := kill (t := tag) hl
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := strict tail t (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl hc
        · exact ht _ hu) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inr hc
        · exact li_smp (hs _ hu)) (hf c)
      exact ⟨j, by omega, q⟩
    · have ia := (li_av hs ha).resolve_right (fun h => hl (.inl h))
      have ib := (li_av hs hb).resolve_right (fun h => hl (.inr h))
      obtain ⟨c, hc⟩ := ih (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl fun x e => by simp only [comb, ia x e, ib x e]
        · exact hs _ hu)
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := hc (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (ht _ hu))
      exact ⟨j + 1, by omega, .gate tag (av_rs ht ha) (av_rs ht hb) q⟩

def stock : Set F := Set.range fun (i : Fin 7) (x : X) => x i

theorem stock_li (i) : ∀ u ∈ stock, LI i u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨false, by simp⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

theorem stock_rs (i c) : ∀ u ∈ stock, Av stock (rs i c u) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inl ⟨c, by funext x; simp [rs]⟩
  · exact Or.inr ⟨_, ⟨j, rfl⟩, Or.inl (by funext x; simp [rs, Function.update_of_ne h])⟩

def pt (n : ℕ) : X := fun i => n.testBit i

theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (pt a)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha (hi _ _)
  · rw [e] at hb
    simp at hb

def Low (n : ℕ) (f : F) : Prop := ∀ k, Prog stock f k → n ≤ k

theorem zero (f : F) : Low 0 f := fun _ _ => Nat.zero_le _

theorem one {n f} (i c) (h : ¬ Smp i c f) (t : Low n (rs i c f)) : Low (n + 1) f := by
  intro k p
  obtain ⟨j, hj, q⟩ := strict p stock (stock_rs i c) (fun u hu => li_smp (stock_li i u hu))
    h
  have := t j q
  omega

theorem two {n f} (i) (h0 : ¬ Smp i false f) (h1 : ¬ Smp i true f)
    (t0 : Low n (rs i false f)) (t1 : Low n (rs i true f)) : Low (n + 2) f := by
  intro k p
  obtain ⟨c, hc⟩ := double p (stock_li i) (by
    intro c
    cases c
    · exact h0
    · exact h1)
  obtain ⟨j, hj, q⟩ := hc stock (stock_rs i c)
  cases c
  · have := t0 j q
    omega
  · have := t1 j q
    omega

def rd (w : List F) (i : ℕ) : F := fun x => (w.map fun f => f x).getD i false

def gv (w : List F) (g : Gate) : F := fun x => g.op.eval (g.inputs.map fun i => rd w i x)

theorem rd_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (i : ℕ) : Av s (rd w i) := by
  by_cases h : i < w.length
  · have e : rd w i = w[i] := by funext x; simp [rd, h]
    rw [e]
    exact hw _ (List.getElem_mem h)
  · exact Or.inl ⟨false, by funext x; simp [rd, Nat.le_of_not_lt h]⟩

theorem gv_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2) :
    Av s (gv w g) ∨ (g.op ≠ .not ∧ ∃ t a b, Av s a ∧ Av s b ∧ gv w g = comb t a b) := by
  obtain ⟨op, args⟩ := g
  simp only at hop hl
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, r⟩⟩⟩
  · left
    exact Or.inl ⟨op.eval [], by funext x; simp [gv]⟩
  · left
    rcases hop with rfl | rfl | rfl
    · rw [show gv w ⟨.and, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.or, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.not, [i]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨by simp, true, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · exact Or.inr ⟨by simp, false, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · left
      rw [show gv w ⟨.not, [i, j]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · simp at hl

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

theorem toProg (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (o : ℕ) :
    ∀ (w : List F) (s : Set F), (∀ u ∈ w, Av s u) →
    ∃ k ≤ (gs.filter fun g => !isNot g).length,
      Prog s (rd (gs.foldl (fun w g => w ++ [gv w g]) w) o) k := by
  induction gs with
  | nil => exact fun w s hw => ⟨0, le_rfl, .done (rd_av hw o)⟩
  | cons g gs ih =>
    intro w s hw
    have hg' := hg g (by simp)
    have ih := ih fun v hv => hg v (by simp [hv])
    have hlen : (gs.filter fun g => !isNot g).length ≤
        ((g :: gs).filter fun g => !isNot g).length := by
      rw [List.filter_cons]
      split <;> simp
    rcases gv_av hw g hg'.1 hg'.2 with h | ⟨hn, t, a, b, ha, hb, e⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) s (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact hw _ h'
        · rw [List.mem_singleton.mp h']
          exact h)
      exact ⟨k, hk.trans hlen, p⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) (insert (comb t a b) s) (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact av_ins _ (hw _ h')
        · rw [List.mem_singleton.mp h', e]
          exact av_mem (Set.mem_insert _ _))
      refine ⟨k + 1, ?_, .gate t ha hb p⟩
      have : isNot g = false := by
        rcases hg'.1 with h | h | h
        · simp [isNot, h]
        · simp [isNot, h]
        · exact absurd h hn
      simp [this]
      simpa using hk

theorem fold_eval (gs : List Gate) (x : X) : ∀ w : List F,
    (gs.foldl (fun w g => w ++ [gv w g]) w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil]
    rfl

theorem all_not_not {n : ℕ} {f : F} (hl : Low n f) (gs : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hn : gs.length ≤ n)
    (he : ∀ x : X, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  obtain ⟨k, hk, p⟩ := toProg gs hg o
    (List.ofFn fun (i : Fin 7) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 7) (x : X) => x i)) o = f := by
    funext x
    rw [← he x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at p
  have h := hl k p
  have hle := List.length_filter_le (fun g => !isNot g) gs
  have hall : ∀ g ∈ gs, (!isNot g) = true := by
    rw [← List.length_filter_eq_length_iff]
    omega
  intro g hm
  have h2 := hall g hm
  refine ⟨?_, (hg g hm).2⟩
  rcases (hg g hm).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp [isNot, h] at h2
namespace CoreSearch

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 64

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 32 := ((x >>> 32) ^^^ x).setWidth 32
def cuts (ws : List W) : BitVec 32 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 32) ++ (0 : BitVec 32)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 32) (w : W) : Prop :=
  w.getLsbD (32+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 32) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 32+i.val < 64 := by omega
  have hi' : i.val < 64 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 32) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 32)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 64)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def natSep (w : Nat) : Nat := ((w >>> 32) ^^^ w) % 4294967296

private def natCuts (ws : List Nat) : Nat := ws.foldr (fun w v => natSep w ||| v) 0

private def natOps (x y : Nat) : List Nat :=
  [x &&& y, x ||| y, x &&& (18446744073709551615 - y), y &&& (18446744073709551615 - x)]

private def natDispatch (extra : Nat) (next : Nat → List Nat → Bool) (a b : Nat) (r : List Nat) : Bool :=
  let base := natCuts r
  (natOps a b).any fun w =>
    let v := natSep w ||| base
    ((v == 4294967295) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| natSep a == 4294967295) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| natSep b == 4294967295) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| natSep a ||| natSep b == 4294967295) && next (extra - 2) (w :: a :: b :: r))

private def natOptimized : Nat → Nat → List Nat → Bool
  | 0, _, ws => (ws == [18446744069414584320] || ws == [4294967295])
  | k + 1, extra, ws => (ws == [18446744069414584320] || ws == [4294967295]) ||
    (pairs ws).any (fun (a, b, r) => natDispatch extra (natOptimized k) a b r)

def replay (n : Nat) (roots : List Nat) : Bool :=
  roots.sublists.any fun ws =>
    decide (ws.length ≤ n + 1) && (natCuts ws == 4294967295) && natOptimized n (n + 1 - ws.length) ws

private theorem natSep_eq (w : W) : natSep w.toNat = (sep w).toNat := by
  simp only [natSep, sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]

private theorem natCuts_eq (ws : List W) : natCuts (ws.map BitVec.toNat) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, natCuts, cuts, List.foldr_cons] at ih ⊢
    rw [natSep_eq, ih, BitVec.toNat_or]

private theorem natOps_eq (a b : W) : natOps a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [natOps, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not]

private theorem beqNat {n : ℕ} (x y : BitVec n) : (x.toNat == y.toNat) = (x == y) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, BitVec.toNat_inj])

private theorem beqSingle (ws : List W) (w : W) :
    (ws.map BitVec.toNat == [w.toNat]) = (ws == [w]) := by
  cases ws with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simpa [List.beq] using beqNat a w
    | cons b other => simp [beqNat]

private theorem singles_map {α β : Type} (f : α → β) (ws : List α) :
    singles (ws.map f) = (singles ws).map (fun (a, r) => (f a, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, singles, ih, List.map_map]; rfl

private theorem pairs_map {α β : Type} (f : α → β) (ws : List α) :
    pairs (ws.map f) = (pairs ws).map (fun (a, b, r) => (f a, f b, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, pairs, singles_map, ih, List.map_append, List.map_map]
    rfl

private theorem natDispatch_eq (extra : ℕ) (a b : W) (r : List W)
    (natNext : Nat → List Nat → Bool) (wordNext : Nat → List W → Bool)
    (next_eq : ∀ e ws, natNext e (ws.map BitVec.toNat) = wordNext e ws) :
    natDispatch extra natNext a.toNat b.toNat (r.map BitVec.toNat) =
      dispatch extra wordNext a b r := by
  simp only [natDispatch, dispatch, natOps_eq, List.any_map]
  congr 1
  funext w
  have hmask : 4294967295 = (-1 : BitVec 32).toNat := rfl
  have h0 := next_eq extra (w :: r)
  have ha := next_eq (extra - 1) (w :: a :: r)
  have hb := next_eq (extra - 1) (w :: b :: r)
  have hab := next_eq (extra - 2) (w :: a :: b :: r)
  simp only [List.map_cons] at h0 ha hb hab
  simp only [Function.comp_apply, natSep_eq, natCuts_eq, ← BitVec.toNat_or, hmask, beqNat, h0, ha, hb, hab]

private theorem natOptimized_eq (fuel extra : ℕ) (ws : List W) :
    natOptimized fuel extra (ws.map BitVec.toNat) = optimized fuel extra ws := by
  have h1 : 18446744069414584320 = goal.toNat := rfl
  have h2 : 4294967295 = (~~~goal).toNat := rfl
  induction fuel generalizing extra ws with
  | zero => simp only [optimized, natOptimized, h1, h2, beqSingle]
  | succ n ih =>
    simp only [optimized, natOptimized, h1, h2, beqSingle, pairs_map, List.any_map]
    congr 1
    congr 1
    funext p
    obtain ⟨a, b, r⟩ := p
    exact natDispatch_eq extra a b r (natOptimized n) (optimized n) ih

theorem replay_eq (n : ℕ) (ws : List W) : replay n (ws.map BitVec.toNat) = search n ws := by
  have hmask : 4294967295 = (-1 : BitVec 32).toNat := rfl
  simp only [replay, search, List.sublists_map, List.any_map]
  congr 1
  funext ws
  simp only [Function.comp_apply, List.length_map, natCuts_eq, hmask, beqNat, natOptimized_eq]

private def viable (n : Nat) (ws : List Nat) : Bool :=
  decide (ws.length ≤ n + 1) && (natCuts ws == 4294967295)

private def doneGoal (ws : List Nat) : Bool :=
  ws == [18446744069414584320] || ws == [4294967295]

def replayDone (n : Nat) (roots : List Nat) : Bool :=
  roots.sublists.any fun ws => viable n ws && doneGoal ws

def replaySlice (n : Nat) (roots : List Nat) (i : Nat) : Bool :=
  roots.sublists.any fun ws =>
    viable n ws && match n with
    | 0 => false
    | k + 1 =>
      match (pairs ws)[i]? with
      | none => false
      | some (a, b, r) => natDispatch (k + 2 - ws.length) (natOptimized k) a b r

def sliceCount (roots : List Nat) (m : Nat) : Bool :=
  roots.sublists.all fun ws => decide ((pairs ws).length ≤ m)

theorem replay_split {n m : Nat} {roots : List Nat}
    (cover : sliceCount roots m = true) (done : replayDone n roots = false)
    (part : ∀ i : Nat, i < m → replaySlice n roots i = false) :
    replay n roots = false := by
  cases e : replay n roots
  · rfl
  · unfold replay at e
    obtain ⟨ws, hws, hw⟩ := List.any_eq_true.mp e
    have hvi : viable n ws = true := (Bool.and_eq_true_iff.mp hw).1
    have hopt := (Bool.and_eq_true_iff.mp hw).2
    have notDone : doneGoal ws ≠ true := by
      intro yes
      have htrue : replayDone n roots = true := List.any_eq_true.mpr
        ⟨ws, hws, Bool.and_eq_true_iff.mpr ⟨hvi, yes⟩⟩
      rw [done] at htrue
      contradiction
    cases n with
    | zero => exact (notDone hopt).elim
    | succ k =>
      obtain ⟨⟨a, b, r⟩, mem, hit⟩ := List.any_eq_true.mp
        ((Bool.or_eq_true_iff.mp hopt).resolve_left notDone)
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp mem
      have le : (pairs ws).length ≤ m :=
        of_decide_eq_true (List.all_eq_true.mp cover ws hws)
      have htrue : replaySlice (k + 1) roots i = true := List.any_eq_true.mpr
        ⟨ws, hws, Bool.and_eq_true_iff.mpr ⟨hvi, by
          rw [List.getElem?_eq_getElem hi, he]
          exact hit⟩⟩
      rw [part i (hi.trans_le le)] at htrue
      contradiction

def columnBit (w : W) (i : Fin 64) : Bool := w[i.val]

def point (columns : List W) (i : Fin 64) : X :=
  fun j => columnBit (columns.getD j.val 0) i

def Rep (queries : Fin 64 → X) (f : F) (w : W) : Prop :=
  ∀ i, f (queries i) = columnBit w i

theorem rep_not {queries f w} (h : Rep queries f w) :
    Rep queries (fun x => !f x) (~~~w) := by
  intro i
  simpa only [columnBit, BitVec.getElem_not] using congrArg not (h i)

theorem rep_comb {queries a b wa wb} (ha : Rep queries a wa) (hb : Rep queries b wb) (t : Bool) :
    Rep queries (comb t a b) (if t then wa &&& wb else wa ||| wb) := by
  intro i
  cases t <;> simp [comb, columnBit, ha i, hb i]

theorem rep_av {queries : Fin 64 → X} {s : Set F} {f : F} {roots : Finset W}
    (inv : ∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) (h : Av s f) :
    ∃ w, Rep queries f w ∧ holds roots w := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · cases b
    · exact ⟨0, fun i => by simp [columnBit], .inl rfl⟩
    · refine ⟨~~~0, ?_, .inr (.inl rfl)⟩
      intro i
      exact (BitVec.getElem_allOnes i.val i.isLt).symm
  · exact inv _ hu
  · obtain ⟨w, hw, hav⟩ := inv _ hu
    exact ⟨~~~w, rep_not hw, holds_not hav⟩

theorem project_prog {queries : Fin 64 → X} {g : W}
    (nonzero : g ≠ 0) (nonone : g ≠ ~~~0)
    {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) (target : Rep queries f g) :
    ∀ roots : Finset W, (∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) →
      build basicOps g k roots ∨ build basicOps (~~~g) k roots := by
  induction k generalizing s with
  | zero =>
    have av : Av s f := p
    intro roots inv
    obtain ⟨w, hw, hp⟩ := rep_av inv av
    have e : w = g := BitVec.eq_of_getElem_eq (fun i hi => (hw ⟨i, hi⟩).symm.trans (target ⟨i, hi⟩))
    subst w
    rcases hp with h | h | ⟨v, hv, h | h⟩
    · exact (nonzero h).elim
    · exact (nonone h).elim
    · exact .inl (h.symm ▸ hv)
    · right
      change ~~~g ∈ roots
      rw [h, BitVec.not_not]
      exact hv
  | succ k ih =>
    obtain ⟨t, a, b, ha, hb, tail⟩ := p
    specialize ih tail
    intro roots inv
    obtain ⟨wa, hwa, ava⟩ := rep_av inv ha
    obtain ⟨wb, hwb, avb⟩ := rep_av inv hb
    let z := if t then wa &&& wb else wa ||| wb
    have hz : Rep queries (comb t a b) z := rep_comb hwa hwb t
    have hreach : reachable roots z := by
      cases t
      · exact or_reach ava avb
      · exact and_reach ava avb
    rcases hreach with old | ⟨u, hu, v, hv, ne, w, hw, new⟩
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ w, Rep queries y w ∧ holds roots w := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, old⟩
        · exact inv _ hy
      rcases ih roots h with l | r
      · exact .inl (.inl l)
      · exact .inr (.inl r)
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ v, Rep queries y v ∧ holds (insert w roots) v := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, new⟩
        · obtain ⟨v, hv, hav⟩ := inv _ hy
          exact ⟨v, hv, holds_insert hav⟩
      rcases ih (insert w roots) h with l | r
      · exact .inl (.inr ⟨u, hu, v, hv, ne, w, hw, l⟩)
      · exact .inr (.inr ⟨u, hu, v, hv, ne, w, hw, r⟩)

theorem root_at (columns roots : List W)
    (h : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (i : ℕ) : holds roots.toFinset (columns.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : columns[i]? with
  | none => exact .inl rfl
  | some w =>
    have ok := List.all_eq_true.mp h w (List.mem_of_getElem? e)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    rcases ok with (h0 | h1) | hw
    · exact .inl h0
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨w, List.mem_toFinset.mpr hw, .inl rfl⟩)

theorem build_extend {g : W} {k a : ℕ} {roots : Finset W}
    (h : build basicOps g k roots) (le : k ≤ a) : build basicOps g a roots := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem lower {n : ℕ} {f : F} (columns roots : List W)
    (distinct : roots.Nodup)
    (valid : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (sample : Rep (point columns) f goal)
    (reject : replay n (roots.map BitVec.toNat) = false) : Low (n + 1) f := by
  intro k p
  by_contra! small
  have repr : ∀ u ∈ stock, ∃ w, Rep (point columns) u w ∧ holds roots.toFinset w := by
    rintro u ⟨i, rfl⟩
    exact ⟨columns.getD i.val 0, fun _ => rfl, root_at columns roots valid i.val⟩
  have h := project_prog (queries := point columns) (g := goal)
    (by decide) (by decide) p sample roots.toFinset repr
  have bound : k ≤ n := by omega
  have yes : search n roots = true := by
    rcases h with h | h
    · exact search_complete (.inl rfl) n roots distinct (build_extend h bound)
    · exact search_complete (.inr rfl) n roots distinct (build_extend h bound)
  rw [← replay_eq, reject] at yes
  contradiction

end CoreSearch

end Gates
namespace MonotoneReplay.Frontier
open Gates.CoreSearch
def insertWire (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertWire x ys

def canonical : List W → List W
  | [] => []
  | x :: xs => insertWire x (canonical xs)

def hashState (ws : List W) : Nat :=
  ws.foldl (fun n w => let a := w.toNat % 65521; n + a*a) 0

end MonotoneReplay.Frontier

namespace FreeFrontier
open Gates
open CoreSearch

def permitted (k : Nat) (ws : List W) : Bool :=
  decide (ws.length ≤ k+1) && (cuts ws == -1)

theorem permitted_of_live {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (h : live basicOps g k ws.toFinset) : permitted k ws = true := by
  have sz := live_card h
  rw [List.toFinset_card_of_nodup hn] at sz
  simp [permitted,sz,cuts_full hg h]
def step (k : ℕ) (blocked : List W → Bool) (ws : List W) : Bool :=
  (!ws.contains goal && !ws.contains (~~~goal)) && (pairs ws).all fun (a,b,r) =>
    (ops a b).all fun z =>
      ws.contains z || (keepChoices a b r).all fun kept =>
        !permitted k (z :: kept) || blocked (z :: kept)

theorem step_sound {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {blocked : List W → Bool}
    (ih : ∀ ws, ws.Nodup → blocked ws = true → ¬live basicOps g k ws.toFinset)
    {ws : List W} (hn : ws.Nodup) (check : step k blocked ws = true) :
    ¬live basicOps g (k+1) ws.toFinset := by
  intro h
  simp only [step, Bool.and_eq_true] at check
  obtain ⟨absent, all⟩ := check
  rcases first_live h with done | ⟨a, ha, b, hb, ne, z, hz, fresh, needed, eq, tail⟩
  · have mem : g ∈ ws := List.mem_toFinset.mp (done ▸ Finset.mem_singleton_self _)
    rcases hg with rfl | rfl <;> simp [mem] at absent
  obtain ⟨r,pair,perm⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) ne
  have close {a b : W} (member : (a,b,r) ∈ pairs ws) (hp : ws.Perm (a::b::r))
      (hs : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
    obtain ⟨kept,hk,hnd,hfin⟩ := recover_kept hp hn hs
    have hzout : z ∉ kept := by
      intro hm
      apply fresh
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hm))
    have nd := List.nodup_cons.mpr ⟨hzout,hnd⟩
    have hl : live basicOps g k (z :: kept).toFinset := by simpa [hfin] using tail
    have one := List.all_eq_true.mp all (a,b,r) member
    have two := List.all_eq_true.mp one z (by simpa [basicOps] using hop)
    have notin : z ∉ ws := by simpa using fresh
    have notcontains : ws.contains z = false := by simpa using notin
    simp only [notcontains, Bool.false_or] at two
    have child := List.all_eq_true.mp two kept hk
    simp [permitted_of_live hg nd hl] at child
    exact ih _ nd child hl
  rcases pair with hp | hp
  · exact close hp perm eq hz
  · apply close hp (perm.trans (.swap ..)) (by rw [eq, Finset.insert_comm])
    rwa [ops_swap]

def start (ws : List W) : Bool := !ws.contains goal && !ws.contains (~~~goal)

def Sound (k : Nat) (blocked : List W → Bool) : Prop :=
  ∀ g, g = goal ∨ g = ~~~goal → ∀ ws, ws.Nodup → blocked ws = true → ¬live basicOps g k ws.toFinset

theorem start_sound : Sound 0 start := by
  intro g hg ws _ pass hl
  have eq : ws.toFinset = {g} := hl
  have mem : g ∈ ws := List.mem_toFinset.mp (eq ▸ Finset.mem_singleton_self _)
  rcases hg with rfl | rfl <;> simp [start,mem] at pass

open MonotoneReplay.Frontier (canonical insertWire) in
private theorem canonical_perm (ws : List W) : (canonical ws).Perm ws := by
  have insert_perm (x : W) (l : List W) : (insertWire x l).Perm (x :: l) := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [insertWire]
      split
      · rfl
      · exact (ih.cons y).trans (.swap ..)
  induction ws with
  | nil => rfl
  | cons a t ih => exact (insert_perm a (canonical t)).trans (ih.cons a)

def checkedLookup {p : List W → Bool} (count : Nat)
    (pick : Nat → {b : List (List W) // b.all p = true}) (ws : List W) : Bool :=
  (pick (MonotoneReplay.Frontier.hashState ws % count)).val.contains
    (MonotoneReplay.Frontier.canonical ws)

theorem checkedLookup_sound {k : Nat} {blocked : List W → Bool}
    (ih : Sound k blocked) (count : Nat)
    (pick : Nat → {b : List (List W) // b.all (step k blocked) = true}) :
    Sound (k+1) (checkedLookup count pick) := by
  intro g hg ws nd ok
  let sorted := MonotoneReplay.Frontier.canonical ws
  let entry := pick (MonotoneReplay.Frontier.hashState ws % count)
  have mem : sorted ∈ entry.val := List.contains_iff_mem.mp ok
  have good := List.all_eq_true.mp entry.property _ mem
  have hp : sorted.Perm ws := canonical_perm ws
  have eq : sorted.toFinset = ws.toFinset := by
    ext w
    simpa only [List.mem_toFinset] using hp.mem_iff
  rw [← eq]
  exact step_sound hg (ih g hg) (hp.nodup_iff.mpr nd) good
theorem exclude_build {g : W} (hg : g = goal ∨ g = ~~~goal) {k : Nat} (roots : List W) (distinct : roots.Nodup)
    (blocked : List W → Bool)
    (deads : ∀ ws, ws.Nodup → blocked ws = true → ¬live basicOps g k ws.toFinset)
    (check : roots.sublists.all (fun ws => !permitted k ws || blocked ws) = true) :
    ¬build basicOps g k roots.toFinset := by
  intro b
  obtain ⟨s, hs, hl⟩ := compress b
  let ws := roots.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have nd : ws.Nodup := distinct.filter _
  have hl' : live basicOps g k ws.toFinset := eq.symm ▸ hl
  have pass := List.all_eq_true.mp check ws (List.mem_sublists.mpr (List.filter_sublist ..))
  simp [permitted_of_live hg nd hl'] at pass
  exact deads ws nd pass hl'

theorem lower {n : ℕ} {f : F} (columns roots : List W)
    (distinct : roots.Nodup)
    (valid : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (sample : Rep (point columns) f goal)
    (blocked : List W → Bool) (sound : Sound n blocked)
    (check : roots.sublists.all (fun ws => !permitted n ws || blocked ws) = true) : Low (n+1) f := by
  intro k p
  by_contra! small
  have repr : ∀ u ∈ stock, ∃ w, Rep (point columns) u w ∧ holds roots.toFinset w := by
    rintro u ⟨i,rfl⟩
    exact ⟨columns.getD i.val 0, fun _ => rfl, root_at columns roots valid i.val⟩
  have h := project_prog (queries := point columns) (g := goal)
    (by decide) (by decide) p sample roots.toFinset repr
  have bound : k ≤ n := by omega
  rcases h with h | h
  · exact exclude_build (.inl rfl) roots distinct blocked (sound _ (.inl rfl)) check (build_extend h bound)
  · exact exclude_build (.inr rfl) roots distinct blocked (sound _ (.inr rfl)) check (build_extend h bound)

end FreeFrontier

namespace RowSeparation
open Gates.CoreSearch

def compatibleRows (i : Fin 32) : List W → W
  | [] => goal
  | w :: ws => (if w[i.val]'(by omega) then w else ~~~w) &&& compatibleRows i ws

private theorem compatibleRows_bit (i : Fin 32) (j : Fin 64) (ws : List W) :
    (compatibleRows i ws)[j.val] = true ↔ goal[j.val] = true ∧
      ∀ w ∈ ws, w[i.val]'(by omega) = w[j.val] := by
  induction ws with
  | nil => simp [compatibleRows]
  | cons w ws ih =>
    cases a : w[i.val]'(by omega) <;> cases b : w[j.val] <;>
      simp [compatibleRows,a,b,ih]

private theorem wire_diff (i j : Fin 64) {g : W} {k : Nat} {ws : List W}
    (d : g[i.val] ≠ g[j.val]) (h : live basicOps g k ws.toFinset) :
    ∃ w ∈ ws, w[i.val] ≠ w[j.val] := by
  have step (a b : W) : ∀ z ∈ basicOps a b,
      z[i.val] ≠ z[j.val] → a[i.val] ≠ a[j.val] ∨ b[i.val] ≠ b[j.val] := by
    intro z hz diff
    by_contra! same
    simp [basicOps,ops] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [same.1,same.2] at diff
  simpa using live_separates (fun w : W => w[i.val] ≠ w[j.val]) d step h

private theorem lowBits : ∀ a : Fin 32, goal[a.val]'(by omega) = false := by decide +kernel

theorem of_live {g : W} {k : Nat} {ws : List W}
    (which : g = goal ∨ g = ~~~goal) (h : live basicOps g k ws.toFinset)
    (i : Fin 32) : compatibleRows i ws = 0 := by
  have hi : i.val < 64 := by omega
  apply BitVec.eq_of_getElem_eq
  intro j hj
  by_contra! bad
  have bit : (compatibleRows i ws)[j] = true := by simpa using bad
  obtain ⟨one, same⟩ := (compatibleRows_bit i ⟨j,hj⟩ ws).mp bit
  change goal[j] = true at one
  have zero := lowBits i
  have d : g[i.val] ≠ g[j] := by
    rcases which with rfl|rfl <;> simp [zero,one]
  obtain ⟨w,hw,diff⟩ := wire_diff ⟨i.val,hi⟩ ⟨j,hj⟩ d h
  exact diff (same w hw)

def prune (rows : List (Fin 32)) (blocked : List W → Bool) (ws : List W) : Bool :=
  rows.any (fun i => compatibleRows i ws != 0) || blocked ws

theorem prune_sound {k : Nat} {blocked : List W → Bool} (sound : FreeFrontier.Sound k blocked)
    (rows : List (Fin 32)) : FreeFrontier.Sound k (prune rows blocked) := by
  intro g which ws nd result live
  have none : rows.any (fun i => compatibleRows i ws != 0) = false := by
    simp only [List.any_eq_false]
    intro i _
    simp [of_live which live i]
  have marked : blocked ws = true := by simpa only [prune,none,Bool.false_or] using result
  exact sound g which ws nd marked live

end RowSeparation

namespace SampledCircuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Gates
open CoreSearch

private def query (i : Fin 64) : X := fun j => i.val.testBit j.val
private def index (x : X) : Fin 64 :=
  ⟨(List.range 6 |>.foldl (fun n j => if x ⟨j%7, Nat.mod_lt _ (by decide)⟩ then n + 2^j else n) 0)%64,
    Nat.mod_lt _ (by decide)⟩
private theorem roundtrip : ∀ i : Fin 64, index (query i) = i := by decide +kernel

theorem cost {k : Nat} (columns : List W) (C : Circuit) (basis : FanInTwo C)
    (agrees : ∀ i, C.eval (columns.map (fun w => columnBit w i)) = columnBit goal i)
    (distinct : columns.Nodup) (blocked : List W → Bool) (sound : FreeFrontier.Sound k blocked)
    (check : columns.sublists.all (fun ws => !FreeFrontier.permitted k ws || blocked ws) = true) :
    k+1+PEqualNP.NotBracket.notCount C ≤ C.size := by
  obtain ⟨gs,o⟩ := C
  let read : W → F := fun w x => columnBit w (index x)
  let ws := columns.map read
  let stock : Set F := {f | f ∈ ws}
  have fit : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    exact ⟨by simpa using (basis g hg).1, (basis g hg).2⟩
  obtain ⟨n,hn,prog⟩ := toProg gs fit o ws stock (fun _ hu => av_mem hu)
  have sample : Rep query (rd (gs.foldl (fun w g => w ++ [gv w g]) ws) o) goal := by
    intro i
    have vals : ws.map (fun f => f (query i)) = columns.map (fun w => columnBit w i) := by
      simp [ws,read,List.map_map,Function.comp_def,roundtrip]
    have eq := fold_eval gs (query i) ws
    rw [vals] at eq
    change _ = columnBit goal i
    rw [← agrees i]
    change _ = (gs.foldl _ (columns.map (fun w => columnBit w i))).getD o false
    exact congrArg (fun w : List Bool => w.getD o false) eq
  have inv : ∀ f ∈ stock, ∃ w, Rep query f w ∧ holds columns.toFinset w := by
    intro f hf
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
    exact ⟨w,fun i => by simp [read,roundtrip],Or.inr (Or.inr ⟨w,List.mem_toFinset.mpr hw,Or.inl rfl⟩)⟩
  have limits := project_prog (queries := query) (g := goal) (by decide) (by decide) prog sample columns.toFinset inv
  have hard : k < n := by
    by_contra! small
    rcases limits with h|h
    · exact FreeFrontier.exclude_build (.inl rfl) columns distinct blocked (sound _ (.inl rfl)) check (build_extend h small)
    · exact FreeFrontier.exclude_build (.inr rfl) columns distinct blocked (sound _ (.inr rfl)) check (build_extend h small)
  have total := List.length_eq_length_filter_add (l := gs) isNot
  have same : (gs.filter isNot).length = PEqualNP.NotBracket.notCount ⟨gs,o⟩ := by
    unfold PEqualNP.NotBracket.notCount
    congr 2
    funext gate
    cases e : gate.op <;> simp [isNot,e]
  change k+1+_ ≤ gs.length
  omega

def reject (rows : List (Fin 32)) : Nat → List W → Bool
  | 0 => FreeFrontier.start
  | k+1 => RowSeparation.prune rows (FreeFrontier.step k (reject rows k))

theorem reject_sound (rows : List (Fin 32)) (k : Nat) : FreeFrontier.Sound k (reject rows k) := by
  induction k with
  | zero => exact FreeFrontier.start_sound
  | succ k ih => exact RowSeparation.prune_sound (fun g hg ws nd => FreeFrontier.step_sound hg (ih g hg) nd) rows

end SampledCircuit

namespace MonotoneEvaluation
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PhysicalRestriction

theorem readGate (op : GateOp) (good : op = .and ∨ op = .or)
    (inputs : List Nat) {u v : Nat → Bool} (le : ∀ i, u i ≤ v i) :
    op.eval (inputs.map u) ≤ op.eval (inputs.map v) := by
  rcases good with rfl | rfl
  · induction inputs with
    | nil => exact le_rfl
    | cons i is ih =>
      exact (by decide : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a && c) ≤ (b && d))
        _ _ _ _ (le i) ih
  · induction inputs with
    | nil => exact le_rfl
    | cons i is ih =>
      exact (by decide : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a || c) ≤ (b || d))
        _ _ _ _ (le i) ih

theorem fold (gs : List Gate) (good : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (xs ys : List Bool) (size : xs.length = ys.length)
    (le : ∀ i, xs.getD i false ≤ ys.getD i false) (i : Nat) :
    (gs.foldl ostep xs).getD i false ≤ (gs.foldl ostep ys).getD i false := by
  induction gs generalizing xs ys with
  | nil => exact le i
  | cons g gs ih =>
    apply ih (fun h hh => good h (List.mem_cons_of_mem _ hh)) _ _ (by simpa [ostep_length] using size)
    intro a
    rcases lt_trichotomy a xs.length with h | h | h
    · rw [ostep_lt _ _ _ h, ostep_lt _ _ _ (by omega)]
      exact le a
    · rw [ostep_eq _ _ _ h, ostep_eq _ _ _ (by omega)]
      exact readGate g.op (good g (by simp)) g.inputs le
    · rw [ostep_gt _ _ _ h, ostep_gt _ _ _ (by omega)]

theorem computes {n : Nat} {c : Circuit} (fit : Monotone2 c) :
    Monotone (fun x : Fin n → Bool => c.eval (List.ofFn x)) := by
  intro x y hxy
  apply fold c.gates (fun g hg => (fit g hg).1) _ _ (by simp)
  intro i
  rw [getD_fn, getD_fn]
  split
  · exact hxy _
  · exact le_rfl

end MonotoneEvaluation

namespace TwoDrops
open ElevenGateFamily PhysicalRestriction PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Gates

abbrev Ordered (x y : List Bool) := ∀ i, x.getD i false ≤ y.getD i false
abbrev value (g : Gate) (x : List Bool) := g.op.eval (g.inputs.map (fun i => x.getD i false))

theorem advance (g : Gate) {x y : List Bool} (len : x.length = y.length)
    (order : Ordered x y) (gate : value g x ≤ value g y) : Ordered (ostep x g) (ostep y g) := by
  intro i
  rcases lt_trichotomy i x.length with h | h | h
  · rw [ostep_lt _ _ _ h,ostep_lt _ _ _ (by omega)]
    exact order i
  · rw [ostep_eq _ _ _ h,ostep_eq _ _ _ (by omega)]
    exact gate
  · rw [ostep_gt _ _ _ h,ostep_gt _ _ _ (by omega)]

private theorem after_one (gs : List Gate)
    (fit : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (budget : (gs.filter isNot).length ≤ 1)
    (a b c d : List Bool) (ab : a.length = b.length) (bc : b.length = c.length) (cd : c.length = d.length)
    (lab : Ordered a b) (lbc : Ordered b c) (lcd : Ordered c d) :
    Ordered (gs.foldl ostep a) (gs.foldl ostep b) ∨ Ordered (gs.foldl ostep c) (gs.foldl ostep d) := by
  induction gs generalizing a b c d with
  | nil => exact Or.inl lab
  | cons g gs ih =>
    have tail := fun h hh => fit h (List.mem_cons_of_mem g hh)
    by_cases hn : g.op = .not
    · have none : gs.filter isNot = [] := by
        simpa [List.filter_cons, isNot, hn] using budget
      have mono : ∀ h ∈ gs, h.op = .and ∨ h.op = .or := by
        intro h mem
        rcases tail h mem with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · have bad : h ∈ gs.filter isNot := List.mem_filter.mpr ⟨mem,by simp [isNot,e]⟩
          simp [none] at bad
      have survive : value g a ≤ value g b ∨ value g c ≤ value g d := by
        cases inp : g.inputs with
        | nil => simp [value,hn,inp]
        | cons i rest =>
          simpa [value,hn,inp,GateOp.eval] using
            (by decide : ∀ s t u v : Bool, s ≤ t → t ≤ u → u ≤ v → (!s) ≤ (!t) ∨ (!u) ≤ (!v))
              _ _ _ _ (lab i) (lbc i) (lcd i)
      rcases survive with keep | keep
      · exact Or.inl (MonotoneEvaluation.fold gs mono _ _ (by simpa [ostep_length] using ab) (advance g ab lab keep))
      · exact Or.inr (MonotoneEvaluation.fold gs mono _ _ (by simpa [ostep_length] using cd) (advance g cd lcd keep))
    · have good : g.op = .and ∨ g.op = .or := by rcases fit g (by simp) with h|h|h <;> tauto
      have keep {x y : List Bool} (len : x.length = y.length) (ord : Ordered x y) :=
        advance g len ord (MonotoneEvaluation.readGate g.op good g.inputs ord)
      have budget' : (gs.filter isNot).length ≤ 1 := by
        rcases good with h|h <;> simpa [List.filter_cons,isNot,h] using budget
      apply ih tail budget' (ostep a g) (ostep b g) (ostep c g) (ostep d g)
        (by simpa [ostep_length] using ab) (by simpa [ostep_length] using bc) (by simpa [ostep_length] using cd)
        (keep ab lab) (keep bc lbc) (keep cd lcd)

def Drops {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ a b c d, a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ f a = true ∧ f b = false ∧ f c = true ∧ f d = false

theorem two_negations {n : Nat} {f : (Fin n → Bool) → Bool} (drops : Drops f) (C : Circuit)
    (fit : FanInTwo C) (eq : ∀ x, C.eval (List.ofFn x) = f x) : 2 ≤ (C.gates.filter isNot).length := by
  by_contra! small
  obtain ⟨a,b,c,d,ab,bc,cd,va,vb,vc,vd⟩ := drops
  have ord {s t : Fin n → Bool} (h : s ≤ t) : Ordered (List.ofFn s) (List.ofFn t) := by
    intro i
    rw [getD_fn,getD_fn]
    split
    · exact h _
    · exact le_rfl
  have pairs := after_one C.gates (fun g hg => by simpa using (fit g hg).1) (by omega)
    (List.ofFn a) (List.ofFn b) (List.ofFn c) (List.ofFn d) (by simp) (by simp) (by simp)
    (ord ab) (ord bc) (ord cd)
  rcases pairs with h|h
  · have bad : C.eval (List.ofFn a) ≤ C.eval (List.ofFn b) := h C.output
    simp [eq,va,vb] at bad
    exact (by decide : ¬ (true ≤ false)) bad
  · have bad : C.eval (List.ofFn c) ≤ C.eval (List.ofFn d) := h C.output
    simp [eq,vc,vd] at bad
    exact (by decide : ¬ (true ≤ false)) bad

end TwoDrops

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Gates Gates.CoreSearch
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def target (x : Fin 4 → Bool) := (3768 : Nat).testBit (tableIndex x)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def columns : List W := [15832244910864106818, 11329496358394730892, 16267994774393573864, 1016749671844143600]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def negatives : List (Fin 32) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire0 : Gates.CoreSearch.W := 100860288
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire1 : Gates.CoreSearch.W := 1016749669650432320
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire2 : Gates.CoreSearch.W := 1016749669684052416
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire3 : Gates.CoreSearch.W := 1016749669692457440
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire4 : Gates.CoreSearch.W := 1016749671297817036
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire5 : Gates.CoreSearch.W := 1016749671306222060
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire6 : Gates.CoreSearch.W := 1016749671718068240
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire7 : Gates.CoreSearch.W := 1016749671743283312
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire8 : Gates.CoreSearch.W := 1016749671760093360
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire9 : Gates.CoreSearch.W := 1016749671802118480
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire10 : Gates.CoreSearch.W := 1016749671810523504
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire11 : Gates.CoreSearch.W := 1016749671818928528
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire12 : Gates.CoreSearch.W := 1016749671844143600
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire13 : Gates.CoreSearch.W := 1016749672919986680
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire14 : Gates.CoreSearch.W := 10167496731200262536
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire15 : Gates.CoreSearch.W := 1016749673457908220
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire16 : Gates.CoreSearch.W := 10312746686172361208
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire17 : Gates.CoreSearch.W := 10457996639908921344
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire18 : Gates.CoreSearch.W := 10457996640177882114
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire19 : Gates.CoreSearch.W := 10457996641522685964
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire20 : Gates.CoreSearch.W := 10457996641623546252
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire21 : Gates.CoreSearch.W := 10457996641648761324
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire22 : Gates.CoreSearch.W := 10457996643682777148
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire23 : Gates.CoreSearch.W := 10603246592720928832
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire24 : Gates.CoreSearch.W := 10603246596469569564
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire25 : Gates.CoreSearch.W := 10603246596494784636
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire26 : Gates.CoreSearch.W := 10748496547113080844
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire27 : Gates.CoreSearch.W := 10748496547146700940
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire28 : Gates.CoreSearch.W := 10748496547213941132
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire29 : Gates.CoreSearch.W := 10748496549306792124
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire30 : Gates.CoreSearch.W := 11038996451089711104
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire31 : Gates.CoreSearch.W := 11038996451156951296
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire32 : Gates.CoreSearch.W := 11038996451173761344
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire33 : Gates.CoreSearch.W := 11038996451190571392
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire34 : Gates.CoreSearch.W := 11038996452266414472
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire35 : Gates.CoreSearch.W := 11038996452770715916
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire36 : Gates.CoreSearch.W := 1109463176
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire37 : Gates.CoreSearch.W := 1117868200
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire38 : Gates.CoreSearch.W := 11184246403952148736
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire39 : Gates.CoreSearch.W := 11184246403968958784
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire40 : Gates.CoreSearch.W := 11184246404153869314
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire41 : Gates.CoreSearch.W := 11184246404221109506
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire42 : Gates.CoreSearch.W := 11184246404237919554
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire43 : Gates.CoreSearch.W := 11184246405086826984
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire44 : Gates.CoreSearch.W := 11184246405582723404
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire45 : Gates.CoreSearch.W := 11184246406129049968
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire46 : Gates.CoreSearch.W := 11329496356780966272
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire47 : Gates.CoreSearch.W := 11329496357285267716
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire48 : Gates.CoreSearch.W := 11329496357856809352
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire49 : Gates.CoreSearch.W := 11329496358293870604
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire50 : Gates.CoreSearch.W := 11329496358327490700
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire51 : Gates.CoreSearch.W := 11329496358361110796
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire52 : Gates.CoreSearch.W := 11329496358394730892
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire53 : Gates.CoreSearch.W := 11329496358403135916
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire54 : Gates.CoreSearch.W := 11329496358411540940
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire55 : Gates.CoreSearch.W := 11329496358419945964
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire56 : Gates.CoreSearch.W := 11329496358941057456
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire57 : Gates.CoreSearch.W := 11329496360554822076
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire58 : Gates.CoreSearch.W := 11474746309592973760
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire59 : Gates.CoreSearch.W := 11474746311189928332
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire60 : Gates.CoreSearch.W := 11474746311206738380
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire61 : Gates.CoreSearch.W := 11474746311215143404
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire62 : Gates.CoreSearch.W := 11474746311458889102
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire63 : Gates.CoreSearch.W := 11474746311475699150
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire64 : Gates.CoreSearch.W := 11474746311753064944
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire65 : Gates.CoreSearch.W := 11474746312022025714
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire66 : Gates.CoreSearch.W := 11474746313240754204
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire67 : Gates.CoreSearch.W := 11474746313341614492
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire68 : Gates.CoreSearch.W := 11474746313366829564
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire69 : Gates.CoreSearch.W := 11619996267750576552
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire70 : Gates.CoreSearch.W := 1161999626925507586
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire71 : Gates.CoreSearch.W := 1161999627194468356
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire72 : Gates.CoreSearch.W := 1161999628270311436
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire73 : Gates.CoreSearch.W := 126075360
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire74 : Gates.CoreSearch.W := 1307249579720705026
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire75 : Gates.CoreSearch.W := 13653495611716229548
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire76 : Gates.CoreSearch.W := 13943995519878561792
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire77 : Gates.CoreSearch.W := 13943995519895371840
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire78 : Gates.CoreSearch.W := 13943995519962612032
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire79 : Gates.CoreSearch.W := 13943995519996232128
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire80 : Gates.CoreSearch.W := 13943995520004637152
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire81 : Gates.CoreSearch.W := 13943995521072075208
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire82 : Gates.CoreSearch.W := 14089245473026770242
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire83 : Gates.CoreSearch.W := 14089245474136233418
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire84 : Gates.CoreSearch.W := 14234495427746718192
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire85 : Gates.CoreSearch.W := 145249952812007488
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire86 : Gates.CoreSearch.W := 145249952921272800
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire87 : Gates.CoreSearch.W := 145249953064158210
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire88 : Gates.CoreSearch.W := 1452499532784863236
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire89 : Gates.CoreSearch.W := 1452499533894326412
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire90 : Gates.CoreSearch.W := 145249954946883600
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire91 : Gates.CoreSearch.W := 145249954955288624
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire92 : Gates.CoreSearch.W := 145249954972098672
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire93 : Gates.CoreSearch.W := 145249955039338864
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire94 : Gates.CoreSearch.W := 145249955072958960
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire95 : Gates.CoreSearch.W := 14670245283938599232
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire96 : Gates.CoreSearch.W := 14960745191722705392
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire97 : Gates.CoreSearch.W := 15105995146535108608
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire98 : Gates.CoreSearch.W := 15105995146619158848
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire99 : Gates.CoreSearch.W := 15105995146804069378
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire100 : Gates.CoreSearch.W := 15105995146888119618
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire101 : Gates.CoreSearch.W := 15105995148148873228
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire102 : Gates.CoreSearch.W := 15105995148417833998
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire103 : Gates.CoreSearch.W := 15251245099599266818
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire104 : Gates.CoreSearch.W := 15251245099616076866
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire105 : Gates.CoreSearch.W := 15251245099683317058
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire106 : Gates.CoreSearch.W := 15396495054546150418
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire107 : Gates.CoreSearch.W := 15396495054588175538
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire108 : Gates.CoreSearch.W := 15686994957783138560
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire109 : Gates.CoreSearch.W := 15686994957799948608
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire110 : Gates.CoreSearch.W := 15686994958052099330
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire111 : Gates.CoreSearch.W := 15832244910595146048
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire112 : Gates.CoreSearch.W := 15832244910780056578
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire113 : Gates.CoreSearch.W := 15832244910796866626
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire114 : Gates.CoreSearch.W := 15832244910847296770
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire115 : Gates.CoreSearch.W := 15832244910864106818
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire116 : Gates.CoreSearch.W := 15832244910872511842
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire117 : Gates.CoreSearch.W := 15832244910897726914
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire118 : Gates.CoreSearch.W := 15832244910906131938
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire119 : Gates.CoreSearch.W := 15832244911973569994
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire120 : Gates.CoreSearch.W := 15832244912477871438
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire121 : Gates.CoreSearch.W := 15832244913024198002
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire122 : Gates.CoreSearch.W := 15977494863432368608
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire123 : Gates.CoreSearch.W := 15977494865020918156
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire124 : Gates.CoreSearch.W := 15977494865037728204
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire125 : Gates.CoreSearch.W := 15977494865046133228
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire126 : Gates.CoreSearch.W := 15977494865289878926
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire127 : Gates.CoreSearch.W := 16122744816370451458
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire128 : Gates.CoreSearch.W := 16122744816454501698
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire129 : Gates.CoreSearch.W := 16122744816488121794
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire130 : Gates.CoreSearch.W := 16122744816496526818
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire131 : Gates.CoreSearch.W := 16122744816992423238
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire132 : Gates.CoreSearch.W := 16122744817832925644
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire133 : Gates.CoreSearch.W := 16122744817984216078
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire134 : Gates.CoreSearch.W := 16122744818068266318
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire135 : Gates.CoreSearch.W := 16122744818085076366
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire136 : Gates.CoreSearch.W := 16122744818101886414
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire137 : Gates.CoreSearch.W := 16122744818110291438
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire138 : Gates.CoreSearch.W := 16122744818379252208
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire139 : Gates.CoreSearch.W := 16122744818606187858
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire140 : Gates.CoreSearch.W := 16122744818648212978
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire141 : Gates.CoreSearch.W := 16122744819993016828
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire142 : Gates.CoreSearch.W := 16122744820261977598
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire143 : Gates.CoreSearch.W := 1613764620
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire144 : Gates.CoreSearch.W := 16267994773275705664
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire145 : Gates.CoreSearch.W := 16267994773284110688
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire146 : Gates.CoreSearch.W := 16267994773317730784
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire147 : Gates.CoreSearch.W := 16267994774267498504
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire148 : Gates.CoreSearch.W := 16267994774292713576
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire149 : Gates.CoreSearch.W := 16267994774309523624
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire150 : Gates.CoreSearch.W := 16267994774351548744
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire151 : Gates.CoreSearch.W := 16267994774368358792
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire152 : Gates.CoreSearch.W := 16267994774385168840
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire153 : Gates.CoreSearch.W := 16267994774393573864
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire154 : Gates.CoreSearch.W := 16267994774931495404
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire155 : Gates.CoreSearch.W := 16267994776545260024
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire156 : Gates.CoreSearch.W := 16413244727457732074
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire157 : Gates.CoreSearch.W := 16413244729340457464
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire158 : Gates.CoreSearch.W := 16558494680521890284
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire159 : Gates.CoreSearch.W := 16558494682135654904
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire160 : Gates.CoreSearch.W := 16558494682673576444
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire161 : Gates.CoreSearch.W := 16994244538369561064
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire162 : Gates.CoreSearch.W := 17139494491164758504
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire163 : Gates.CoreSearch.W := 17284744445985566744
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire164 : Gates.CoreSearch.W := 17284744446111642104
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire165 : Gates.CoreSearch.W := 1742999437837336576
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire166 : Gates.CoreSearch.W := 17429994399974277600
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire167 : Gates.CoreSearch.W := 17429994400117163010
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire168 : Gates.CoreSearch.W := 17429994400924045320
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire169 : Gates.CoreSearch.W := 17429994401050120680
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire170 : Gates.CoreSearch.W := 17429994401193006090
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire171 : Gates.CoreSearch.W := 17429994401319081450
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire172 : Gates.CoreSearch.W := 17429994401461966860
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire173 : Gates.CoreSearch.W := 17429994401588042220
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire174 : Gates.CoreSearch.W := 17429994401730927630
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire175 : Gates.CoreSearch.W := 17575244354114278890
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire176 : Gates.CoreSearch.W := 17720494307178437100
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire177 : Gates.CoreSearch.W := 18010994211121447264
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire178 : Gates.CoreSearch.W := 18010994212230910440
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire179 : Gates.CoreSearch.W := 18156244164177200450
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire180 : Gates.CoreSearch.W := 18156244164185605474
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire181 : Gates.CoreSearch.W := 18156244164219225570
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire182 : Gates.CoreSearch.W := 18156244165026107880
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire183 : Gates.CoreSearch.W := 18156244165253043530
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire184 : Gates.CoreSearch.W := 18156244165295068650
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire185 : Gates.CoreSearch.W := 18156244165832990190
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire186 : Gates.CoreSearch.W := 18301494117249763684
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire187 : Gates.CoreSearch.W := 18301494118233151500
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire188 : Gates.CoreSearch.W := 18301494118334011788
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire189 : Gates.CoreSearch.W := 18301494118350821836
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire190 : Gates.CoreSearch.W := 18301494118359226860
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire191 : Gates.CoreSearch.W := 18446744069809620450
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire192 : Gates.CoreSearch.W := 18446744070885463530
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire193 : Gates.CoreSearch.W := 18446744071154424300
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire194 : Gates.CoreSearch.W := 18446744071423385070
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire195 : Gates.CoreSearch.W := 18446744071961306610
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire196 : Gates.CoreSearch.W := 18446744073037149690
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire197 : Gates.CoreSearch.W := 18446744073180035100
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire198 : Gates.CoreSearch.W := 18446744073306110460
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire199 : Gates.CoreSearch.W := 1888249390632534016
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire200 : Gates.CoreSearch.W := 1888249390716584256
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire201 : Gates.CoreSearch.W := 1888249390901494786
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire202 : Gates.CoreSearch.W := 1888249390985545026
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire203 : Gates.CoreSearch.W := 2033499343965652996
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire204 : Gates.CoreSearch.W := 2033499344066513284
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire205 : Gates.CoreSearch.W := 2033499345041496076
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire206 : Gates.CoreSearch.W := 2033499345075116172
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire207 : Gates.CoreSearch.W := 2033499345142356364
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire208 : Gates.CoreSearch.W := 2160091184
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire209 : Gates.CoreSearch.W := 2178749296491889666
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire210 : Gates.CoreSearch.W := 2178749296760850436
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire211 : Gates.CoreSearch.W := 2178749296844900676
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire212 : Gates.CoreSearch.W := 2178749297029811206
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire213 : Gates.CoreSearch.W := 2178749298139274382
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire214 : Gates.CoreSearch.W := 2178749298374615056
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire215 : Gates.CoreSearch.W := 2178749298500690416
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire216 : Gates.CoreSearch.W := 2178749298643575826
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire217 : Gates.CoreSearch.W := 2178749298769651186
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire218 : Gates.CoreSearch.W := 2178749298912536596
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire219 : Gates.CoreSearch.W := 2178749299038611956
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire220 : Gates.CoreSearch.W := 2178749300114455036
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire221 : Gates.CoreSearch.W := 2323999253321498656
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire222 : Gates.CoreSearch.W := 2323999253355118752
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire223 : Gates.CoreSearch.W := 2323999253439168992
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire224 : Gates.CoreSearch.W := 2323999254388936712
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire225 : Gates.CoreSearch.W := 2323999254397341736
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire226 : Gates.CoreSearch.W := 2323999254430961832
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire227 : Gates.CoreSearch.W := 2323999254498202024
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire228 : Gates.CoreSearch.W := 2323999254515012072
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire229 : Gates.CoreSearch.W := 2323999254968883372
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire230 : Gates.CoreSearch.W := 25215072
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire231 : Gates.CoreSearch.W := 2614499160559278252
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire232 : Gates.CoreSearch.W := 2614499162173042872
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire233 : Gates.CoreSearch.W := 2614499162710964412
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire234 : Gates.CoreSearch.W := 290499905624014976
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire235 : Gates.CoreSearch.W := 290499905716470240
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire236 : Gates.CoreSearch.W := 290499906128316420
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire237 : Gates.CoreSearch.W := 290499907204159500
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire238 : Gates.CoreSearch.W := 290499907237779596
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire239 : Gates.CoreSearch.W := 290499907246184620
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire240 : Gates.CoreSearch.W := 290499907305019788
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire241 : Gates.CoreSearch.W := 290499907742081040
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire242 : Gates.CoreSearch.W := 290499907775701136
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire243 : Gates.CoreSearch.W := 290499907784106160
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire244 : Gates.CoreSearch.W := 290499907800916208
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire245 : Gates.CoreSearch.W := 290499907868156400
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire246 : Gates.CoreSearch.W := 290499908280002580
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire247 : Gates.CoreSearch.W := 290499909389465756
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire248 : Gates.CoreSearch.W := 290499909397870780
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire249 : Gates.CoreSearch.W := 3050249018490999272
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire250 : Gates.CoreSearch.W := 3340748926233080312
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire251 : Gates.CoreSearch.W := 3773855804
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire252 : Gates.CoreSearch.W := 42025120
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire253 : Gates.CoreSearch.W := 4212248645332456618
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire254 : Gates.CoreSearch.W := 435749860049787084
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire255 : Gates.CoreSearch.W := 435749860301937806
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire256 : Gates.CoreSearch.W := 435749860596113648
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire257 : Gates.CoreSearch.W := 435749860663353840
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire258 : Gates.CoreSearch.W := 4647998506642997312
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire259 : Gates.CoreSearch.W := 4647998506710237504
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire260 : Gates.CoreSearch.W := 4647998506895148034
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire261 : Gates.CoreSearch.W := 4793248459690345474
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire262 : Gates.CoreSearch.W := 4793248459707155522
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire263 : Gates.CoreSearch.W := 4793248459715560546
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire264 : Gates.CoreSearch.W := 4793248459774395714
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire265 : Gates.CoreSearch.W := 4793248461867246706
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire266 : Gates.CoreSearch.W := 5083748366944935118
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire267 : Gates.CoreSearch.W := 5374248270955185474
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire268 : Gates.CoreSearch.W := 5664748176579200450
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire269 : Gates.CoreSearch.W := 5664748178192965070
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire270 : Gates.CoreSearch.W := 5664748178739291634
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire271 : Gates.CoreSearch.W := 580999811248029952
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire272 : Gates.CoreSearch.W := 6536247897544492098
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire273 : Gates.CoreSearch.W := 6971997759939280896
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire274 : Gates.CoreSearch.W := 6971997759947685920
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire275 : Gates.CoreSearch.W := 6971997759964495968
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire276 : Gates.CoreSearch.W := 6971997760031736160
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire277 : Gates.CoreSearch.W := 6971997760065356256
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire278 : Gates.CoreSearch.W := 6971997761057149096
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire279 : Gates.CoreSearch.W := 6971997761073959144
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire280 : Gates.CoreSearch.W := 6971997761141199336
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire281 : Gates.CoreSearch.W := 6971997762116182128
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire282 : Gates.CoreSearch.W := 7117247713028654178
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire283 : Gates.CoreSearch.W := 7117247714138117354
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire284 : Gates.CoreSearch.W := 7117247714911379568
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire285 : Gates.CoreSearch.W := 7117247715180340338
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire286 : Gates.CoreSearch.W := 726249763975987200
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire287 : Gates.CoreSearch.W := 726249764043227392
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire288 : Gates.CoreSearch.W := 726249764060037440
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire289 : Gates.CoreSearch.W := 726249764068442464
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire290 : Gates.CoreSearch.W := 726249764102062560
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire291 : Gates.CoreSearch.W := 726249764244947970
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire292 : Gates.CoreSearch.W := 726249766220128624
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire293 : Gates.CoreSearch.W := 7843497476836540896
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire294 : Gates.CoreSearch.W := 7988747431682564208
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire295 : Gates.CoreSearch.W := 7988747431783424496
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire296 : Gates.CoreSearch.W := 84050240
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire297 : Gates.CoreSearch.W := 871499716771184640
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire298 : Gates.CoreSearch.W := 871499716804804736
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire299 : Gates.CoreSearch.W := 871499716872044928
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire300 : Gates.CoreSearch.W := 871499716888854976
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire301 : Gates.CoreSearch.W := 871499716897260000
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire302 : Gates.CoreSearch.W := 871499718418569356
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire303 : Gates.CoreSearch.W := 871499718485809548
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire304 : Gates.CoreSearch.W := 871499719032136112
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire305 : Gates.CoreSearch.W := 9005497103930148964
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire306 : Gates.CoreSearch.W := 9295997013319614720
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire307 : Gates.CoreSearch.W := 9295997013336424768
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire308 : Gates.CoreSearch.W := 9295997014328217608
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire309 : Gates.CoreSearch.W := 9295997014361837704
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire310 : Gates.CoreSearch.W := 9295997014429077896
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire311 : Gates.CoreSearch.W := 9295997014445887944
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire312 : Gates.CoreSearch.W := 9295997014454292968
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire313 : Gates.CoreSearch.W := 9441246969401176568
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
abbrev wire314 : Gates.CoreSearch.W := 9586496920557394316
open Gates.CoreSearch
namespace MemoK1
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire5, wire173]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 0 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] FreeFrontier.start)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 0 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] FreeFrontier.start)) = true} :=
  ⟨b0,ok0⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 1 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 1 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound FreeFrontier.start_sound [0, 1, 2, 3, 4, 5, 6, 7, 8]) 1 pick
end MemoK1
open Gates.CoreSearch
namespace MemoK2
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire12, wire136, wire166], [wire15, wire136, wire173], [wire213, wire215, wire153], [wire277, wire64, wire136], [wire277, wire68, wire129]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 1 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK1.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b1 : List (List W) := [[wire251, wire12, wire173], [wire238, wire290, wire173], [wire3, wire153, wire177], [wire4, wire12, wire169], [wire4, wire12, wire173], [wire4, wire153, wire172], [wire5, wire19, wire153], [1016749671482727566, wire12, wire173], [wire12, wire212, wire177], [wire12, wire173, wire191], [wire220, wire129, wire153], [wire68, wire127, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok1 : b1.all (FreeFrontier.step 1 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK1.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 1 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK1.blocked)) = true} :=
  (if i<1 then ⟨b0,ok0⟩ else ⟨b1,ok1⟩)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 2 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 2 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK1.sound [0, 1, 2, 3, 4, 5, 6, 7, 8]) 2 pick
end MemoK2
open Gates.CoreSearch
namespace MemoK3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire94, wire52, wire115, wire173], [wire94, wire52, wire128, wire153], [wire248, wire12, wire203, wire144], [wire248, wire12, wire206, wire153], [wire248, wire12, wire75, wire153], [wire290, wire48, wire115, wire153], [wire301, wire60, wire115, wire153], [wire3, wire282, wire115, wire153], [wire3, wire52, wire109, wire153], [wire12, wire205, wire115, wire190], [wire12, wire20, wire128, wire153], [wire12, wire41, wire52, wire173], [wire12, wire49, wire115, wire173], [wire12, wire49, wire115, wire178], [wire12, wire49, wire128, wire153], [wire12, wire52, 11765246220814734762, wire115], [wire12, wire52, wire115, 17139494491063898216], [wire12, wire52, wire115, wire163], [wire12, wire115, wire136, wire169], [wire250, wire53, wire115, wire153], [wire24, wire68, wire115, wire153], [wire52, wire115, wire173, wire174]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b1 : List (List W) := [[wire73, wire52, wire140, wire161], [wire248, wire12, wire277, wire52], [wire301, wire52, wire111, wire153], [wire9, wire52, wire115, wire150], [wire12, wire165, wire213, wire153], [wire12, wire206, wire118, wire153], [wire12, 4212248645374481738, wire52, wire153], [wire12, wire277, wire52, wire113], [wire12, 7262497669353961724, wire52, wire153], [wire12, wire305, wire153, wire180], [wire12, wire52, 15396495054672225778, wire153], [wire12, wire52, wire129, wire152], [wire12, wire52, wire153, 17575244352937575522], [wire12, wire60, wire115, wire152], [wire12, wire62, wire64, wire153], [wire218, wire52, wire115, wire172], [wire228, wire52, wire96, wire115], [wire52, wire102, wire115, wire152]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok1 : b1.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b2 : List (List W) := [[wire238, wire12, wire132, wire153], [wire12, wire206, wire129, wire153], [wire12, wire206, wire153, wire184], [wire12, wire253, wire124, wire153], [wire12, wire275, wire49, wire112], [wire12, wire277, wire42, wire52], [wire12, wire277, wire52, wire118], [wire12, wire35, wire115, wire155], [wire12, 11184246407238513144, wire115, wire153], [wire12, wire49, wire104, wire153], [wire12, wire55, wire115, wire173], [wire12, wire55, wire153, wire179], [wire13, wire201, wire52, wire153], [wire13, wire115, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok2 : b2.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b3 : List (List W) := [[726249765673802060, wire12, wire52, wire153], [wire12, 1888249392010957962, wire52, wire153], [wire12, wire206, wire153, wire180], [wire12, wire223, wire115, wire124], [wire12, wire265, wire277, wire115], [wire12, wire277, wire19, wire129], [wire12, wire277, wire52, wire129], [wire12, wire277, wire60, wire115], [wire12, wire285, wire153, wire180], [wire12, wire41, wire49, wire153], [wire12, wire52, wire106, wire153], [wire12, wire75, wire153, wire180], [wire12, wire153, wire179, wire190], [wire12, wire153, wire190, wire191], [wire214, wire52, wire115, wire147]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok3 : b3.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b4 : List (List W) := [[wire238, wire12, wire200, wire153], [wire238, wire12, wire115, wire173], [wire248, wire9, wire52, wire153], [wire248, wire12, wire27, wire153], [wire12, wire212, wire52, wire180], [wire12, wire277, wire52, wire180], [wire12, wire49, wire115, wire159], [wire12, wire53, wire112, wire153], [wire12, wire55, wire104, wire153], [wire12, wire60, wire112, wire153], [wire12, wire60, wire139, wire153], [wire12, wire98, wire136, wire153], [wire15, wire52, wire115, wire173], [wire52, wire96, wire112, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok4 : b4.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b5 : List (List W) := [[wire86, wire52, wire140, wire153], [wire238, wire12, wire61, wire153], [wire248, wire12, wire218, wire190], [wire257, wire52, wire115, wire178], [wire10, wire206, wire115, wire153], [wire12, 4212248645416506858, wire52, wire153], [wire12, wire280, wire40, wire52], [wire12, wire27, wire118, wire153], [wire12, wire28, wire115, wire173], [wire12, wire41, wire55, wire153], [wire12, wire52, wire56, wire153], [wire12, wire52, 14379745379155086662, wire153], [wire12, wire52, 15977494865836205490, wire153], [wire12, wire52, wire153, wire181], [wire12, wire67, wire128, wire153], [wire217, wire52, wire95, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok5 : b5.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b6 : List (List W) := [[wire251, wire12, wire68, wire153], [wire238, wire12, wire136, wire173], [wire4, wire12, wire19, wire153], [wire4, wire12, wire52, wire153], [wire6, wire55, wire112, wire153], [wire9, wire53, wire115, wire153], [wire12, wire268, wire277, wire115], [wire12, wire269, wire19, wire153], [wire12, wire269, wire52, wire153], [wire12, wire277, wire51, wire115], [wire12, wire27, wire129, wire153], [wire12, wire35, wire129, wire153], [wire12, 11329496358319085676, wire115, wire153], [wire12, wire52, 15105995148964160562, wire153], [wire12, wire52, 15251245099624481890, wire153], [wire12, wire52, wire118, wire158], [wire12, wire115, wire123, wire171], [wire12, wire115, wire124, wire156], [wire12, wire115, wire132, wire153], [wire280, wire52, wire64, wire115], [wire19, wire68, wire129, wire153], [wire52, 14960745191638655152, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok6 : b6.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b7 : List (List W) := [[wire248, wire12, wire68, wire155], [wire248, wire13, wire52, wire153], [wire12, wire203, wire153, wire181], [wire12, wire277, wire40, wire49], [wire12, wire27, wire153, wire180], [wire12, wire40, wire52, wire184], [wire12, wire49, wire115, wire146], [wire12, wire51, wire112, wire153], [wire12, wire115, wire124, wire157], [wire16, wire52, wire112, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok7 : b7.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b8 : List (List W) := [[wire247, wire6, wire12, wire190], [wire248, wire12, wire52, wire173], [wire257, wire49, wire115, wire153], [wire290, wire52, wire106, wire153], [wire303, wire12, wire39, wire153], [wire4, wire12, wire203, wire153], [wire12, wire253, wire115, wire124], [wire12, 5519498225380957582, wire115, wire153], [wire12, 6681497851718113484, wire115, wire153], [wire12, wire280, wire52, wire112], [wire12, wire41, wire59, wire153], [wire12, wire49, wire115, wire145], [wire12, wire49, wire115, wire150], [wire12, wire50, wire115, wire153], [wire12, 11329496358377920844, wire115, wire153], [wire219, wire52, wire128, wire153], [wire277, wire25, wire52, wire115]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok8 : b8.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b9 : List (List W) := [[wire304, wire52, wire64, wire153], [wire2, wire39, wire68, wire153], [wire2, wire68, wire115, wire153], [wire3, wire52, wire140, wire153], [wire10, wire27, wire115, wire153], [wire12, wire228, wire115, wire124], [wire12, 9005497103904933892, wire115, wire153], [wire12, wire26, wire115, wire176], [wire12, wire39, wire52, wire153], [wire12, wire39, wire61, wire153], [wire12, 11184246404279944674, wire52, wire153], [wire12, wire52, wire115, wire153], [wire12, wire52, wire118, wire173], [wire12, wire61, wire115, wire153], [wire12, 14960745190907418058, wire115, wire153], [wire12, wire115, 15977494865004108108, wire153], [wire12, wire115, wire124, wire152], [wire13, wire52, wire153, wire184], [wire268, wire68, wire115, wire153], [wire16, wire27, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok9 : b9.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b10 : List (List W) := [[wire238, wire290, wire19, wire153], [wire238, wire292, wire115, wire173], [wire256, wire280, wire52, wire115], [wire290, wire26, wire140, wire153], [wire303, wire12, wire60, wire153], [wire10, wire52, wire115, wire158], [wire12, wire201, wire52, wire146], [wire12, 4502748550351309862, wire52, wire115], [wire12, wire277, wire40, wire190], [wire12, wire277, wire49, wire112], [wire12, wire277, wire52, wire117], [wire12, wire280, wire27, wire115], [wire12, 7407747620266433774, wire52, wire153], [wire12, wire19, wire129, wire173], [wire12, wire52, wire103, wire153], [wire12, wire52, 16122744816387261506, wire153], [wire12, wire52, wire129, wire173], [wire12, wire60, wire107, wire153], [wire12, wire60, wire115, wire173], [wire12, wire115, wire136, wire173], [wire12, wire115, wire146, wire190], [wire12, wire115, wire153, 18301494116745462240], [wire13, wire52, wire153, wire180], [wire39, wire52, wire153, wire172]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok10 : b10.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b11 : List (List W) := [[wire248, wire12, wire49, wire153], [wire300, wire68, wire115, wire153], [wire4, wire12, wire31, wire153], [wire12, 3340748924619315692, wire52, wire153], [wire12, wire277, wire26, wire115], [wire12, wire277, wire115, wire124], [wire12, 8279247342105847924, wire115, wire153], [wire12, 8714997198911295720, wire52, wire115], [wire12, wire31, wire59, wire153], [wire12, wire31, wire63, wire153], [wire12, wire49, wire113, wire153], [wire12, wire52, wire111, wire173], [wire12, wire52, wire112, wire161], [wire12, wire52, 15977494865584054768, wire153], [wire12, wire52, wire173, wire180], [wire215, wire39, wire52, wire153], [wire215, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok11 : b11.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
end MemoK3
open Gates.CoreSearch
namespace MemoK3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b12 : List (List W) := [[wire73, wire248, wire12, wire190], [wire238, wire201, wire215, wire153], [wire301, wire39, wire68, wire153], [wire301, wire68, wire115, wire153], [wire12, wire15, wire60, wire153], [wire12, wire31, wire52, wire155], [wire12, wire49, wire114, wire153], [wire12, wire49, wire118, wire153], [wire12, wire54, wire118, wire153], [wire12, wire60, wire104, wire153], [wire12, wire108, wire136, wire153], [wire12, wire112, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok12 : b12.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b13 : List (List W) := [[wire94, wire52, wire129, wire153], [wire248, wire12, wire55, wire153], [wire301, wire68, wire103, wire153], [wire6, wire52, wire115, wire168], [wire12, wire201, wire203, wire145], [wire12, wire20, wire129, wire153], [wire12, wire41, wire60, wire153], [wire12, wire49, wire118, wire190], [wire12, wire49, wire129, wire153], [wire12, wire52, wire118, wire159], [wire12, wire55, wire113, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok13 : b13.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b14 : List (List W) := [[wire73, wire102, wire115, wire190], [wire248, wire12, wire153, wire190], [wire300, wire115, wire141, wire153], [wire12, wire89, wire201, wire153], [wire12, 9005497104005794180, wire115, wire153], [wire12, wire42, wire55, wire153], [wire12, 11184246404254729602, wire52, wire153], [wire12, wire49, wire153, wire180], [wire12, wire52, wire105, wire153], [wire12, wire55, wire114, wire153], [wire12, wire55, wire118, wire153], [wire12, wire62, wire115, wire173], [wire12, 15396495053856938444, wire115, wire153], [wire12, wire153, wire177, wire194], [wire219, wire14, wire115, wire153], [wire52, wire115, wire153, 17575244356408850460], [wire52, wire153, wire174, wire180]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok14 : b14.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b15 : List (List W) := [[wire73, wire12, wire180, wire190], [290499909355845660, wire12, wire52, wire153], [wire248, wire12, wire52, wire146], [290499909414680828, wire12, wire52, wire153], [wire255, wire12, wire52, wire153], [1016749671281006988, wire12, wire52, wire153], [wire12, wire207, wire153, wire183], [wire12, wire229, wire136, wire173], [wire12, 7843497476735680608, wire52, wire115], [wire12, wire34, wire129, wire153], [wire12, wire55, wire129, wire153], [wire16, wire52, wire104, wire153], [wire25, wire52, wire115, wire173], [wire55, wire102, wire115, wire153], [wire60, wire107, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok15 : b15.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b16 : List (List W) := [[wire251, wire12, wire19, wire153], [wire251, wire12, wire52, wire153], [wire238, wire12, wire38, wire153], [wire12, 2178749297954363852, wire115, wire153], [wire12, wire253, wire52, wire153], [wire12, wire280, wire52, wire104], [wire12, 6971997761679120876, wire52, wire115], [wire12, wire314, wire39, wire153], [wire12, 9731746873621552526, wire115, wire153], [wire12, wire31, wire60, wire153], [wire12, 11038996454930807100, wire115, wire153], [wire12, wire52, wire118, wire146], [wire12, wire52, wire153, 18156244164118365282], [wire12, wire55, wire130, wire153], [wire12, wire55, wire153, wire180], [wire12, wire59, wire100, wire153], [wire12, wire132, wire140, wire153], [1452499534793663986, wire52, wire115, wire153], [wire215, wire52, wire82, wire153], [wire16, wire49, wire115, wire153], [wire52, wire112, wire153, wire163]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok16 : b16.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b17 : List (List W) := [[wire238, wire288, wire153, wire172], [wire248, wire12, wire52, wire155], [wire254, wire12, wire52, wire153], [wire12, wire265, wire115, wire146], [wire12, wire266, wire52, wire153], [wire12, wire280, wire41, wire52], [wire12, wire280, wire49, wire115], [wire12, 7262497669337151676, wire52, wire153], [wire12, wire14, wire111, wire153], [wire12, wire38, wire59, wire153], [wire12, wire41, wire52, wire171], [wire12, wire49, wire115, wire162], [wire12, wire51, wire115, wire159], [wire12, wire52, wire112, wire163], [wire12, wire52, wire115, wire197], [wire12, wire52, wire129, wire146], [wire12, wire52, wire153, 18156244164093150210], [wire12, wire153, wire180, wire190], [wire15, wire52, wire129, wire153], [wire23, wire25, wire52, wire153], [wire25, wire52, wire104, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok17 : b17.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b18 : List (List W) := [[wire238, wire12, wire43, wire153], [wire238, wire12, wire111, wire153], [wire238, wire12, wire120, wire173], [wire245, wire59, wire115, wire153], [wire6, wire206, wire115, wire147], [wire12, wire216, wire285, wire115], [wire12, wire284, wire115, wire173], [wire12, wire34, wire131, wire153], [wire12, wire52, wire146, wire180], [wire12, wire67, wire129, wire153], [wire12, wire115, wire124, wire173], [wire215, wire314, wire115, wire153], [wire293, wire68, wire115, wire153], [wire52, wire106, wire140, wire153], [wire52, wire115, wire172, wire197], [wire68, wire129, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok18 : b18.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b19 : List (List W) := [[wire2, wire57, wire115, wire153], [1016749671213766796, wire12, wire52, wire153], [wire4, wire12, wire17, wire153], [wire12, wire206, wire153, wire183], [wire12, 4793248461320920142, wire52, wire153], [wire12, wire269, wire99, wire153], [wire12, 7407747619156970598, wire115, wire153], [wire12, 9005497104031009252, wire115, wire153], [wire12, wire22, wire115, wire153], [wire12, wire52, 11329496358957867504, wire153], [wire12, wire52, 15541745005240091842, wire153], [wire12, wire52, wire129, wire155], [wire12, wire59, wire99, wire153], [wire12, wire60, wire115, wire155], [wire12, wire61, wire140, wire153], [wire68, wire99, wire129, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok19 : b19.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b20 : List (List W) := [[wire255, wire12, wire201, wire153], [wire255, wire12, wire31, wire153], [wire6, wire52, wire112, wire147], [wire12, 2033499345083521196, wire115, wire153], [wire12, wire207, wire115, wire153], [wire12, 4357498597287151652, wire115, wire153], [wire12, 7988747431657349136, wire52, wire115], [wire12, wire305, wire41, wire52], [wire12, wire21, wire115, wire190], [wire12, wire31, wire62, wire153], [wire12, wire49, wire117, wire153], [wire12, wire52, wire99, wire155], [wire12, 14379745380264549838, wire115, wire153], [wire12, wire104, wire124, wire153], [wire12, wire115, 15977494864953677964, wire153], [wire12, wire136, wire140, wire173], [wire217, wire39, wire52, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok20 : b20.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b21 : List (List W) := [[wire238, wire12, wire201, wire156], [wire248, wire12, wire53, wire153], [wire248, wire12, wire60, wire153], [wire303, wire12, wire115, wire169], [wire6, wire15, wire115, wire190], [wire6, wire52, wire115, wire172], [wire10, wire52, wire115, wire145], [wire12, wire89, wire153, wire184], [wire12, wire203, wire145, wire180], [wire12, 4793248463481011326, wire115, wire153], [wire12, wire277, wire52, wire181], [wire12, 7988747429900699106, wire115, wire153], [wire12, 8133997387259824612, wire52, wire115], [wire12, wire25, wire39, wire153], [wire12, wire25, wire115, wire153], [wire12, wire46, wire60, wire153], [wire12, wire51, wire115, wire150], [wire12, wire60, wire100, wire153], [wire15, wire52, wire115, wire154], [wire219, wire52, wire129, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok21 : b21.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b22 : List (List W) := [[wire254, wire12, wire31, wire153], [wire301, wire39, wire52, wire153], [wire6, wire27, wire115, wire147], [wire12, wire253, wire52, wire115], [wire12, wire277, wire47, wire115], [wire12, wire293, wire115, wire173], [wire12, wire305, wire115, wire153], [wire12, wire39, wire52, wire169], [wire12, wire42, wire60, wire153], [wire12, wire52, wire115, 16558494679412427108], [wire12, wire52, wire115, wire169], [wire12, wire53, wire118, wire153], [wire12, wire55, wire117, wire153], [wire12, wire60, wire118, wire153], [wire12, wire68, wire128, wire153], [wire12, wire115, wire126, wire169], [wire12, wire115, wire145, wire186], [wire52, wire102, wire118, wire153], [wire52, wire115, wire170, wire173]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok22 : b22.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b23 : List (List W) := [[wire245, wire60, wire115, wire153], [wire12, wire203, wire115, wire186], [wire12, wire233, wire52, wire153], [wire12, 3776498789098550458, wire52, wire153], [wire12, wire40, wire52, wire153], [wire12, wire49, wire116, wire153], [wire12, wire52, 15832244910805271650, wire153], [wire12, wire52, wire115, wire152], [wire12, wire58, wire60, wire153], [wire12, wire60, wire129, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok23 : b23.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
end MemoK3
open Gates.CoreSearch
namespace MemoK3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b24 : List (List W) := [[wire238, wire3, wire153, wire190], [wire290, wire52, wire64, wire153], [wire290, wire52, wire140, wire153], [wire290, wire61, wire140, wire153], [726249767833893244, wire52, wire115, wire153], [wire304, wire15, wire52, wire153], [wire12, wire203, wire115, wire144], [wire12, wire206, wire39, wire153], [wire12, wire206, wire115, wire153], [wire12, wire265, wire153, wire180], [wire12, wire277, wire50, wire115], [wire12, wire285, wire115, wire153], [wire12, wire17, wire60, wire153], [wire12, wire60, wire99, wire153], [wire12, wire60, wire111, wire153], [wire12, wire60, wire153, wire180], [wire12, wire111, wire136, wire153], [wire12, wire115, wire123, wire153], [3340748926191055192, wire52, wire115, wire153], [wire270, wire99, wire136, wire153], [wire16, wire52, wire113, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok24 : b24.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b25 : List (List W) := [[wire248, wire6, wire12, wire190], [wire248, wire12, wire52, wire154], [wire248, wire12, wire153, wire189], [wire4, wire12, wire27, wire153], [wire12, wire201, wire203, wire180], [wire12, wire203, wire115, wire177], [wire12, wire206, wire272, wire153], [wire12, wire277, wire39, wire52], [wire12, wire277, wire52, wire115], [wire12, wire40, wire52, wire181], [wire12, wire46, wire62, wire153], [wire12, wire50, wire112, wire153], [wire12, wire51, wire118, wire153], [wire12, wire55, wire116, wire153], [wire49, wire115, wire153, wire163], [wire99, wire136, wire153, wire172]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok25 : b25.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b26 : List (List W) := [[wire143, wire12, wire60, wire153], [wire247, wire12, wire52, wire153], [wire248, wire25, wire52, wire153], [wire299, wire220, wire115, wire153], [wire12, wire212, wire282, wire115], [wire12, 5374248272568950094, wire52, wire153], [wire12, 8860247151975453930, wire52, wire153], [wire12, 10603246592973079554, wire52, wire153], [wire12, 11184246403884908544, wire52, wire153], [wire12, wire49, wire115, wire163], [wire12, wire52, wire112, wire153], [wire12, wire118, wire125, wire153], [wire12, wire136, wire138, wire153], [wire206, wire215, wire115, wire153], [wire19, wire64, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok26 : b26.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b27 : List (List W) := [[wire248, wire12, wire45, wire153], [wire257, wire279, wire52, wire115], [wire299, wire277, wire68, wire115], [wire3, wire34, wire115, wire153], [wire3, wire55, wire115, wire153], [wire6, wire52, wire115, wire197], [wire10, wire52, wire153, wire180], [wire12, wire277, wire115, wire188], [wire12, wire280, wire52, wire184], [wire12, wire52, wire129, wire154], [wire12, wire98, wire136, wire173], [wire55, wire115, wire153, wire163]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok27 : b27.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b28 : List (List W) := [[wire251, wire12, wire25, wire153], [wire238, wire243, wire12, wire173], [wire238, wire12, wire173, wire185], [wire247, wire12, wire203, wire153], [wire299, wire68, wire112, wire153], [wire1, wire68, wire115, wire153], [wire3, wire31, wire52, wire153], [wire6, wire12, wire180, wire190], [wire6, wire52, wire104, wire147], [wire12, wire201, wire205, wire153], [wire12, wire277, wire49, wire118], [wire12, wire17, wire62, wire153], [wire12, wire27, wire39, wire153], [wire12, wire27, wire115, wire153], [wire12, wire52, wire173, wire181], [wire12, wire55, wire115, wire163], [wire13, wire47, wire115, wire153], [7988747431758209424, wire52, wire115, wire153], [wire25, wire52, wire129, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok28 : b28.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b29 : List (List W) := [[wire238, wire291, wire12, wire173], [wire248, wire12, wire124, wire153], [wire2, wire22, wire115, wire153], [wire2, wire52, wire64, wire153], [wire6, wire49, wire115, wire147], [wire11, wire52, wire115, wire151], [wire12, wire205, wire115, wire146], [wire12, wire206, wire105, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok29 : b29.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b30 : List (List W) := [[wire245, wire52, wire115, wire161], [wire7, wire277, wire52, wire115], [wire12, wire231, wire60, wire153], [wire12, wire26, wire118, wire153], [wire12, wire52, 15251245099725342178, wire153], [wire12, wire118, wire124, wire153], [wire52, wire99, wire130, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok30 : b30.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b31 : List (List W) := [[wire238, wire245, wire68, wire153], [wire290, wire52, wire139, wire153], [wire303, wire12, wire115, wire173], [wire7, wire52, wire112, wire153], [wire12, wire206, wire253, wire153], [wire12, wire305, wire52, wire180], [wire12, wire48, wire129, wire153], [wire12, wire49, wire153, wire181], [wire12, wire68, wire115, wire155], [wire12, 15396495053772888204, wire115, wire153], [wire12, wire124, wire129, wire153], [wire13, wire52, wire115, wire153], [wire219, wire136, wire140, wire153], [10893746500505034992, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok31 : b31.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b32 : List (List W) := [[wire73, wire68, wire129, wire153], [wire302, wire12, wire115, wire173], [wire303, wire12, wire57, wire153], [wire12, wire212, wire275, wire31], [wire12, 3485998881440519658, wire52, wire115], [wire12, wire277, wire31, wire136], [wire12, wire284, wire111, wire153], [wire12, wire285, wire80, wire115], [wire12, wire19, wire128, wire153], [wire12, wire19, wire153, wire191], [wire12, 10748496547693027504, wire52, wire153], [wire12, wire39, wire52, wire173], [wire12, wire52, 11474746309845124482, wire153], [wire12, wire52, wire107, wire153], [wire12, wire52, wire115, 16413244729315242392], [wire12, wire52, wire115, wire173], [wire12, wire52, wire128, wire153], [wire12, wire52, wire153, wire179], [wire12, wire52, wire153, wire191], [wire12, wire111, wire124, wire153], [wire12, wire115, wire126, wire173], [wire12, wire124, wire153, wire180], [wire13, wire272, wire52, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok32 : b32.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b33 : List (List W) := [[wire238, wire12, wire201, wire173], [wire238, wire12, wire201, wire178], [wire2, wire52, wire115, wire152], [wire12, wire204, wire153, wire179], [wire12, 4212248645290431498, wire52, wire153], [wire12, wire52, wire110, wire155], [wire12, wire52, wire112, wire151], [wire12, wire52, wire153, 18156244164160390402], [wire13, wire203, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok33 : b33.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b34 : List (List W) := [[wire238, wire12, wire203, wire159], [wire238, wire12, wire210, wire153], [wire238, wire12, wire44, wire153], [wire238, wire15, wire115, wire173], [wire248, wire12, wire312, wire190], [wire3, wire52, wire118, wire153], [wire12, wire203, wire153, wire179], [wire12, wire205, wire118, wire153], [wire12, wire23, wire52, wire153], [wire12, wire49, wire112, wire164], [wire12, wire52, wire104, wire153], [wire12, wire52, 15832244910822081698, wire153], [wire12, wire52, wire127, wire153], [wire12, wire153, wire179, wire188], [wire12, wire153, wire181, wire190], [wire52, wire118, wire153, wire163]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok34 : b34.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b35 : List (List W) := [[wire238, wire12, wire153, wire193], [wire3, wire52, wire129, wire153], [wire3, wire60, wire115, wire153], [wire4, wire12, wire153, wire190], [wire6, wire52, wire115, wire187], [wire12, wire205, wire129, wire153], [wire12, wire205, wire153, wire184], [wire12, 2178749297870313612, wire115, wire153], [wire12, wire277, wire46, wire115], [wire12, wire39, wire49, wire153], [wire12, wire39, wire54, wire153], [wire12, wire41, wire52, wire153], [wire12, wire49, wire115, wire153], [wire12, wire52, 15251245099716937154, wire153], [wire12, wire52, wire118, wire163], [wire12, wire52, wire146, wire181], [wire12, wire54, wire115, wire153], [wire12, wire58, wire68, wire153], [wire12, wire68, wire129, wire153], [wire12, wire115, wire124, wire171], [wire52, wire115, wire153, wire174], [wire52, wire129, wire153, wire170], [wire55, wire112, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok35 : b35.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
end MemoK3
open Gates.CoreSearch
namespace MemoK3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b36 : List (List W) := [[wire94, wire19, wire115, wire190], [wire238, wire12, wire59, wire153], [wire248, wire12, wire203, wire160], [wire3, wire52, wire99, wire153], [wire3, wire52, wire130, wire153], [wire3, wire52, wire153, wire180], [wire12, wire49, wire112, wire147], [wire12, wire49, wire115, wire190], [wire12, wire68, wire130, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok36 : b36.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b37 : List (List W) := [[wire238, wire12, wire52, wire155], [wire290, wire52, wire115, wire173], [wire299, wire41, wire68, wire153], [wire12, wire201, wire206, wire184], [wire12, wire206, wire253, wire115], [wire12, wire207, wire112, wire153], [wire12, wire277, wire25, wire115], [wire12, wire294, wire41, wire52], [wire12, wire313, wire39, wire153], [wire12, wire39, wire55, wire153], [wire12, wire47, wire115, wire145], [wire12, wire52, wire105, wire173], [wire12, wire55, wire115, wire153], [wire12, wire60, wire110, wire153], [wire12, 14089245476296324602, wire115, wire153], [wire12, wire99, wire136, wire169], [wire52, wire107, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok37 : b37.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b38 : List (List W) := [[wire73, wire295, wire115, wire190], [wire292, wire52, wire115, wire173], [wire2, wire31, wire68, wire153], [wire12, wire228, wire115, wire123], [wire12, 2759749113623436462, wire52, wire153], [wire12, wire281, wire31, wire153], [wire12, wire14, wire39, wire153], [wire12, wire31, wire61, wire153], [wire12, 11184246407742814588, wire115, wire153], [wire12, wire48, wire95, wire153], [wire12, wire52, wire112, wire157], [wire12, wire55, wire103, wire153], [wire12, 11474746311122688140, wire115, wire153], [wire19, wire61, wire115, wire153], [wire22, wire68, wire115, wire153], [wire60, wire140, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok38 : b38.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b39 : List (List W) := [[wire238, wire243, wire219, wire153], [wire238, wire288, wire12, wire173], [wire238, wire12, wire267, wire173], [wire238, wire12, wire39, wire153], [wire7, wire52, wire104, wire153], [wire12, 4938498414132927630, wire115, wire153], [wire12, wire277, wire40, wire52], [wire12, wire314, wire115, wire173], [wire12, wire24, wire115, wire153], [wire12, 11329496358335895724, wire115, wire153], [wire12, wire52, wire115, wire146], [wire12, wire52, wire153, 18156244163916644704], [wire12, 11474746311089068044, wire115, wire153], [wire295, wire55, wire115, wire153], [wire60, wire99, wire140, wire153], [wire64, wire99, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok39 : b39.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b40 : List (List W) := [[wire238, wire12, wire173, wire184], [wire248, wire12, wire47, wire153], [wire257, wire52, wire115, wire153], [wire12, wire201, wire52, wire181], [wire12, 2033499345159166412, wire115, wire153], [wire12, wire216, wire52, wire180], [wire12, wire269, wire115, wire153], [wire12, wire277, wire17, wire136], [wire12, wire277, wire75, wire115], [wire12, wire28, wire115, wire153], [wire12, wire39, wire59, wire153], [wire12, wire49, wire105, wire153], [wire12, wire59, wire115, wire153], [wire12, wire115, wire133, wire190], [wire277, wire52, wire64, wire115]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok40 : b40.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b41 : List (List W) := [[wire238, wire12, wire211, wire153], [wire238, wire12, wire60, wire153], [wire238, wire215, wire115, wire153], [wire12, wire203, wire115, wire146], [wire12, wire206, wire112, wire153], [wire12, wire19, wire115, wire155], [wire12, wire27, wire115, wire169], [wire12, wire52, wire115, wire155], [wire12, wire57, wire115, wire155], [wire12, wire112, wire123, wire153], [wire15, wire19, wire136, wire153], [wire52, wire64, wire112, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok41 : b41.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b42 : List (List W) := [[wire3, wire231, wire52, wire153], [wire4, wire12, wire60, wire153], [wire12, wire203, wire115, wire145], [wire12, wire277, wire52, wire112], [wire12, wire27, wire40, wire153], [wire12, wire41, wire52, wire151], [wire12, wire52, wire112, wire187]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok42 : b42.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b43 : List (List W) := [[wire248, wire2, wire68, wire153], [wire248, wire12, wire52, wire153], [wire12, wire89, wire115, wire153], [wire12, 4938498416293018814, wire52, wire153], [wire12, 6536247898653955274, wire52, wire153], [wire12, wire46, wire57, wire153], [wire12, wire47, wire153, wire180], [wire12, wire50, wire118, wire153], [wire12, wire52, wire113, wire153], [wire12, wire99, wire132, wire153], [wire12, wire111, wire132, wire153], [wire27, wire64, wire115, wire153], [wire48, wire115, wire153, wire170], [wire52, 15105995150577925182, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok43 : b43.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b44 : List (List W) := [[wire238, wire12, wire153, wire182], [wire248, wire12, wire204, wire153], [wire255, wire12, wire153, wire190], [wire256, wire277, wire52, wire115], [wire2, wire15, wire52, wire153], [wire12, wire202, wire207, wire153], [wire12, wire277, wire27, wire115], [wire12, wire282, wire46, wire153], [wire12, wire25, wire115, wire173], [wire12, 10893746499958708428, wire115, wire153], [wire12, wire38, wire52, wire153], [wire12, 11184246404010983904, wire52, wire153], [wire12, wire42, wire52, wire153], [wire12, wire52, 13508245657542608162, wire153], [wire12, wire52, wire114, wire153], [wire12, wire52, wire118, wire153], [wire12, wire61, wire118, wire153], [10312746686071500920, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok44 : b44.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b45 : List (List W) := [[wire238, wire12, wire156, wire190], [wire239, wire12, wire61, wire153], [wire245, wire39, wire52, wire153], [wire248, wire12, wire203, wire153], [wire248, wire12, wire153, wire188], [wire256, wire52, wire112, wire153], [wire2, wire68, wire129, wire153], [wire12, wire207, wire104, wire153], [wire12, wire213, wire31, wire153], [wire12, wire232, wire48, wire153], [wire12, wire19, wire129, wire153], [wire12, wire27, wire112, wire153], [wire12, wire39, wire60, wire153], [wire12, wire52, 11329496358932652432, wire153], [wire12, wire52, wire58, wire153], [wire12, wire52, 16122744816471311746, wire153], [wire12, wire52, wire129, wire153], [wire12, wire52, wire153, 18156244163908239680], [wire12, wire53, wire115, wire153], [wire12, wire57, wire129, wire153], [wire12, wire60, wire115, wire153], [wire12, 13653495610606766372, wire115, wire153], [wire12, wire97, wire136, wire153], [1307249582267427316, wire52, wire115, wire153], [wire270, wire60, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok45 : b45.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b46 : List (List W) := [[wire73, wire295, wire52, wire180], [wire238, wire12, wire29, wire153], [wire248, wire301, wire68, wire153], [wire248, wire12, wire203, wire190], [wire2, wire68, wire99, wire153], [wire12, wire223, wire115, wire190], [wire12, wire233, wire52, wire173], [wire12, 4502748553032512538, wire52, wire115], [wire12, wire282, wire129, wire153], [wire12, wire19, wire130, wire153], [wire12, wire23, wire25, wire153], [wire12, wire25, wire104, wire153], [wire12, 11038996453317042480, wire52, wire153], [wire12, wire40, wire52, wire173], [wire12, wire41, wire52, wire156], [wire12, wire52, 15396495054630200658, wire153], [wire12, wire52, wire111, wire153], [wire12, wire52, 15832244910880916866, wire153], [wire12, wire52, wire130, wire153], [wire12, wire52, wire153, wire180], [wire12, wire60, wire109, wire153], [wire12, wire61, wire99, wire153], [wire12, wire61, wire153, wire180], [wire12, wire109, wire136, wire153], [wire13, wire206, wire115, wire153], [wire13, wire75, wire115, wire153], [wire60, wire115, wire153, wire172]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok46 : b46.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b47 : List (List W) := [[wire238, wire12, wire199, wire153], [wire2, wire55, wire115, wire153], [wire3, wire68, wire115, wire153], [wire12, wire200, wire206, wire153], [wire12, wire204, wire153, wire180], [wire12, wire206, wire115, wire173], [wire12, wire206, wire115, wire178], [wire12, wire206, wire119, wire153], [wire12, wire277, wire49, wire181], [wire12, wire41, wire52, wire157], [wire12, wire52, wire104, wire169], [wire12, wire99, wire136, wire173], [wire215, wire115, wire136, wire153], [wire249, wire52, wire140, wire153], [wire52, wire111, wire153, wire172]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok47 : b47.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
end MemoK3
open Gates.CoreSearch
namespace MemoK3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b48 : List (List W) := [[wire290, wire46, wire52, wire153], [871499720645900732, wire12, wire52, wire153], [wire5, wire12, wire52, wire153], [wire7, wire52, wire113, wire153], [wire10, wire52, wire115, wire153], [wire12, wire202, wire206, wire153], [wire12, wire203, wire153, wire180], [wire12, wire277, wire52, wire179], [wire12, wire305, wire41, wire153], [wire12, 10748496547155105964, wire115, wire153], [wire12, wire51, wire115, wire153], [wire12, wire153, wire180, wire188], [wire52, wire81, wire115, wire174], [wire52, wire115, wire153, 17720494308935087130]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok48 : b48.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b49 : List (List W) := [[wire143, wire12, wire136, wire173], [wire255, wire12, wire115, wire153], [wire301, wire68, wire130, wire153], [wire12, wire201, wire207, wire153], [wire12, wire203, wire180, wire190], [wire12, wire206, wire104, wire153], [wire12, wire280, wire39, wire52], [wire12, wire280, wire52, wire115], [wire12, 10748496547230751180, wire115, wire153], [wire12, wire39, wire62, wire153], [wire12, wire40, wire49, wire153], [wire12, wire46, wire115, wire146], [wire12, wire52, wire112, wire173], [wire12, wire52, wire112, wire178], [wire12, wire52, wire115, wire154], [wire12, wire52, wire115, 16994244538285510824], [wire12, wire52, wire121, wire155], [wire12, wire55, wire115, wire157], [wire12, wire115, 15977494864920057868, wire153], [wire12, wire115, wire125, wire153], [wire12, wire115, wire153, wire186], [wire15, wire46, wire115, wire153], [wire52, wire64, wire104, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok49 : b49.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b50 : List (List W) := [[wire238, wire12, wire212, wire190], [wire255, wire12, wire109, wire153], [wire290, wire52, wire129, wire153], [wire12, wire206, wire41, wire153], [wire12, wire277, wire52, wire104], [wire12, wire277, wire181, wire190], [wire12, 10603246596570429852, wire115, wire153], [wire12, wire52, wire115, 18301494118258366572], [wire12, 11474746311173118284, wire115, wire153], [wire12, wire59, wire140, wire153], [wire12, wire62, wire109, wire153], [wire215, wire52, wire131, wire153], [wire250, wire55, wire115, wire153], [wire25, wire39, wire52, wire153], [wire25, wire52, wire115, wire153], [wire49, wire64, wire115, wire153], [wire52, wire115, wire171, wire172]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok50 : b50.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b51 : List (List W) := [[wire238, wire6, wire115, wire172], [wire255, wire12, wire136, wire153], [wire12, wire266, wire115, wire153], [wire12, wire277, wire41, wire52], [wire12, wire277, wire49, wire115], [wire12, 10603246596595644924, wire115, wire153], [wire12, wire27, wire107, wire153], [wire12, wire27, wire115, wire173], [wire12, wire52, wire114, wire151], [wire12, wire52, wire115, 16558494682093629784], [wire12, wire52, wire140, wire155], [wire12, wire122, wire136, wire153], [wire212, wire52, wire115, wire174], [wire215, wire62, wire115, wire153], [wire216, wire52, wire115, wire170], [wire217, wire59, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok51 : b51.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b52 : List (List W) := [[wire73, wire60, wire140, wire153], [wire238, wire12, wire115, wire169], [wire301, wire24, wire115, wire153], [wire12, wire305, wire52, wire115], [wire12, 9150747058851817492, wire52, wire115], [wire12, 11184246404246324578, wire52, wire153], [wire12, wire49, wire112, wire153], [wire12, wire52, wire117, wire153], [wire12, wire54, wire112, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok52 : b52.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b53 : List (List W) := [[wire143, wire290, wire52, wire153], [wire238, wire3, wire52, wire153], [wire248, wire2, wire52, wire153], [wire248, wire12, wire46, wire153], [wire254, wire12, wire60, wire153], [wire301, wire67, wire115, wire153], [wire12, wire201, wire206, wire153], [wire12, 2033499345167571436, wire115, wire153], [wire12, wire277, wire55, wire115], [wire12, wire284, wire39, wire153], [wire12, wire26, wire115, wire153], [wire12, wire48, wire115, wire153], [wire12, wire49, wire112, wire190], [wire12, wire55, wire115, wire187], [wire12, wire60, wire121, wire153], [wire12, wire115, wire124, wire153], [wire12, wire136, wire153, wire177]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok53 : b53.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b54 : List (List W) := [[wire4, wire12, wire68, wire153], [wire12, wire206, wire115, wire146], [wire12, wire277, wire115, wire190], [wire12, wire27, wire41, wire153], [wire12, wire52, wire115, wire166], [wire12, wire55, wire112, wire153], [wire12, wire66, wire115, wire190], [wire12, wire103, wire124, wire153], [wire13, wire52, wire119, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok54 : b54.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b55 : List (List W) := [[wire245, wire52, wire64, wire153], [wire247, wire12, wire153, wire190], [wire248, wire12, wire25, wire153], [290499909481921020, wire12, wire52, wire153], [wire255, wire12, wire62, wire153], [wire257, wire206, wire115, wire153], [wire292, wire52, wire115, wire154], [wire12, wire19, wire128, wire173], [wire12, 11184246403977363808, wire52, wire153], [wire12, wire49, wire115, wire158], [wire12, wire52, 11329496358899032336, wire153], [wire12, wire52, 15686994960212190514, wire153], [wire12, wire52, wire116, wire153], [wire12, wire52, wire128, wire173], [wire12, wire60, wire64, wire153], [wire12, wire60, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok55 : b55.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b56 : List (List W) := [[wire298, wire220, wire115, wire153], [wire9, wire55, wire115, wire153], [wire12, wire207, wire153, wire184], [wire12, wire46, wire153, wire180], [wire12, wire52, wire114, wire157], [wire217, wire60, wire115, wire153], [wire27, wire107, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok56 : b56.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b57 : List (List W) := [[wire251, wire25, wire52, wire153], [wire235, wire68, wire115, wire153], [wire245, wire52, wire115, wire157], [wire248, wire12, wire52, wire152], [wire257, wire52, wire112, wire153], [wire304, wire39, wire52, wire153], [wire3, wire19, wire115, wire153], [wire3, wire52, wire115, wire153], [wire3, wire61, wire115, wire153], [wire6, wire115, wire136, wire172], [wire12, wire205, wire115, wire153], [wire12, wire25, wire129, wire153], [wire12, wire28, wire112, wire153], [wire12, 10748496547239156204, wire115, wire153], [wire12, wire52, wire104, wire173], [wire12, wire59, wire112, wire153], [wire12, wire59, wire139, wire153], [wire12, wire115, wire153, 18156244166068330864], [wire250, wire52, wire118, wire153], [5519498225927284146, wire52, wire115, wire153], [wire52, wire115, wire153, wire163]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok57 : b57.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true := by decide +kernel
end MemoK3
open Gates.CoreSearch
namespace MemoK3
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 2 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK2.blocked)) = true} :=
  (if i<29 then (if i<14 then (if i<7 then (if i<3 then (if i<1 then ⟨b0,ok0⟩ else (if i<2 then ⟨b1,ok1⟩ else ⟨b2,ok2⟩)) else (if i<5 then (if i<4 then ⟨b3,ok3⟩ else ⟨b4,ok4⟩) else (if i<6 then ⟨b5,ok5⟩ else ⟨b6,ok6⟩))) else (if i<10 then (if i<8 then ⟨b7,ok7⟩ else (if i<9 then ⟨b8,ok8⟩ else ⟨b9,ok9⟩)) else (if i<12 then (if i<11 then ⟨b10,ok10⟩ else ⟨b11,ok11⟩) else (if i<13 then ⟨b12,ok12⟩ else ⟨b13,ok13⟩)))) else (if i<21 then (if i<17 then (if i<15 then ⟨b14,ok14⟩ else (if i<16 then ⟨b15,ok15⟩ else ⟨b16,ok16⟩)) else (if i<19 then (if i<18 then ⟨b17,ok17⟩ else ⟨b18,ok18⟩) else (if i<20 then ⟨b19,ok19⟩ else ⟨b20,ok20⟩))) else (if i<25 then (if i<23 then (if i<22 then ⟨b21,ok21⟩ else ⟨b22,ok22⟩) else (if i<24 then ⟨b23,ok23⟩ else ⟨b24,ok24⟩)) else (if i<27 then (if i<26 then ⟨b25,ok25⟩ else ⟨b26,ok26⟩) else (if i<28 then ⟨b27,ok27⟩ else ⟨b28,ok28⟩))))) else (if i<43 then (if i<36 then (if i<32 then (if i<30 then ⟨b29,ok29⟩ else (if i<31 then ⟨b30,ok30⟩ else ⟨b31,ok31⟩)) else (if i<34 then (if i<33 then ⟨b32,ok32⟩ else ⟨b33,ok33⟩) else (if i<35 then ⟨b34,ok34⟩ else ⟨b35,ok35⟩))) else (if i<39 then (if i<37 then ⟨b36,ok36⟩ else (if i<38 then ⟨b37,ok37⟩ else ⟨b38,ok38⟩)) else (if i<41 then (if i<40 then ⟨b39,ok39⟩ else ⟨b40,ok40⟩) else (if i<42 then ⟨b41,ok41⟩ else ⟨b42,ok42⟩)))) else (if i<50 then (if i<46 then (if i<44 then ⟨b43,ok43⟩ else (if i<45 then ⟨b44,ok44⟩ else ⟨b45,ok45⟩)) else (if i<48 then (if i<47 then ⟨b46,ok46⟩ else ⟨b47,ok47⟩) else (if i<49 then ⟨b48,ok48⟩ else ⟨b49,ok49⟩))) else (if i<54 then (if i<52 then (if i<51 then ⟨b50,ok50⟩ else ⟨b51,ok51⟩) else (if i<53 then ⟨b52,ok52⟩ else ⟨b53,ok53⟩)) else (if i<56 then (if i<55 then ⟨b54,ok54⟩ else ⟨b55,ok55⟩) else (if i<57 then ⟨b56,ok56⟩ else ⟨b57,ok57⟩))))))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 58 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 3 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK2.sound [0, 1, 2, 3, 4, 5, 6, 7, 8]) 58 pick
end MemoK3
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire92, wire12, wire52, wire115, wire173], [wire286, wire12, wire31, wire52, wire153], [wire6, wire310, wire52, wire115, wire147], [wire12, 1161999627463429126, wire52, wire115, wire153], [wire12, wire229, wire52, wire115, wire153], [wire12, wire282, wire52, wire115, wire153], [wire12, wire305, wire52, wire115, wire153], [wire12, wire52, wire96, wire115, wire153], [wire12, wire52, wire115, wire123, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b1 : List (List W) := [[wire238, wire243, wire12, wire68, wire153], [wire238, wire12, wire201, wire153, wire190], [wire291, wire12, wire52, wire115, wire173], [wire299, wire52, wire68, wire129, wire153], [wire12, wire206, wire115, wire153, wire190], [wire12, wire228, wire275, wire52, wire115], [wire12, wire277, wire52, wire68, wire115], [wire12, wire19, wire52, wire153, wire181], [wire12, wire52, wire103, wire153, wire190], [wire12, wire52, wire115, wire155], [wire52, wire115, wire153, wire174, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok1 : b1.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b2 : List (List W) := [[wire73, wire49, wire115, wire153, wire164], [145249955241059442, wire12, wire52, wire115, wire153], [wire238, wire12, wire19, wire115, wire173], [wire299, wire12, wire25, wire115, wire153], [wire12, wire212, wire52, wire115, wire194], [wire12, wire275, wire27, wire115, wire153], [wire12, wire275, wire75, wire115, wire153], [wire12, 9586496922734295548, wire52, wire115, wire153], [wire12, wire31, wire39, wire52, wire153], [wire12, wire31, wire52, wire115, wire153], [wire12, wire31, wire62, wire153], [wire12, wire31, wire115, wire126, wire153], [wire12, 11038996452703475724, wire52, wire115, wire153], [wire12, wire52, 11474746313635790334, wire115, wire153], [wire12, wire52, wire115, wire187, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok2 : b2.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b3 : List (List W) := [[wire92, wire12, wire115, wire124, wire153], [wire239, wire12, wire55, wire115, wire153], [wire6, wire12, wire115, wire136, wire190], [wire12, wire250, wire52, wire153, wire184], [wire12, wire284, wire115, wire153, wire198], [wire12, wire46, wire136, wire140, wire153], [wire12, wire49, wire115, wire140, wire153], [wire12, wire52, wire56, wire140, wire153], [wire12, wire52, wire115, wire140, wire154], [wire12, wire68, wire115, wire153, wire157]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok3 : b3.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b4 : List (List W) := [[wire252, wire12, wire52, wire115, wire153], [wire0, wire12, wire55, wire115, wire153], [wire238, wire12, wire262, wire153, wire190], [wire238, wire12, wire115, wire153, wire173], [wire248, wire12, wire15, wire52, wire153], [wire6, wire12, wire52, wire115, wire147], [wire7, wire19, wire52, wire115, wire153], [wire12, wire165, wire52, wire115, wire153], [wire12, wire206, wire115, wire124, wire153], [wire12, wire253, wire52, wire115], [wire12, wire260, wire99, wire136, wire153], [wire12, 4793248459438194752, wire52, wire115, wire153], [wire12, wire262, wire314, wire115, wire153], [wire12, wire277, wire17, wire52, wire115], [wire12, wire277, wire52, wire99, wire115], [wire12, 7698247524007723360, wire52, wire115, wire153], [wire12, 7988747432859267576, wire52, wire115, wire153], [wire12, wire27, wire52, wire115, wire153], [wire12, 11038996452232794376, wire52, wire115, wire153], [wire12, wire50, wire78, wire115, wire153], [wire12, wire52, wire75, wire115, wire153], [wire12, wire52, 15396495054041848974, wire115, wire153], [wire12, wire52, wire115, wire153, 17284744446649563644], [wire12, wire60, wire99, wire153], [wire13, wire310, wire52, wire115, wire153], [wire52, wire115, wire153, wire174, wire194]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok4 : b4.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b5 : List (List W) := [[wire296, wire12, wire55, wire115, wire153], [wire0, wire12, wire52, wire118, wire153], [wire234, wire12, wire52, wire129, wire153], [wire238, wire12, wire19, wire120, wire153], [wire238, wire12, wire68, wire136, wire153], [wire246, wire12, wire52, wire115, wire153], [wire247, wire6, wire12, wire52, wire153], [wire248, wire12, wire52, wire140, wire153], [wire12, wire74, wire52, wire115, wire153], [wire12, wire203, wire52, wire129, wire153], [wire12, wire212, wire52, wire140, wire153], [wire12, 2178749299181497366, wire52, wire115, wire153], [wire12, 5664748178470330864, wire52, wire115, wire153], [wire12, wire310, wire52, wire104, wire153], [wire12, wire310, wire52, wire153, wire180], [wire12, wire311, wire52, wire115, wire153], [wire12, wire49, wire55, wire115, wire153], [wire12, wire52, wire62, wire140, wire153], [wire12, wire52, 13943995521080480232, wire115, wire153], [wire12, wire55, wire115, wire153, wire164], [wire52, wire140, wire153, wire170, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok5 : b5.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b6 : List (List W) := [[wire296, wire12, wire52, wire118, wire153], [wire6, wire12, wire52, wire115, wire157], [wire12, wire226, wire78, wire115, wire124], [wire12, wire282, wire52, wire140, wire153], [wire12, wire49, wire52, wire118, wire153], [wire12, wire52, wire104, wire153, wire162], [wire12, wire52, wire118, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok6 : b6.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b7 : List (List W) := [[wire0, wire12, wire52, wire117, wire153], [wire73, wire12, wire277, wire49, wire115], [wire73, wire12, wire55, wire115, wire153], [wire90, wire12, wire52, wire115, wire151], [wire297, wire12, wire49, wire115, wire153], [wire12, wire216, wire275, wire52, wire115], [wire12, wire226, wire52, wire112, wire153], [wire12, wire226, wire52, wire153, wire183], [wire12, wire232, wire52, wire153, wire184], [wire12, wire76, wire115, wire124, wire153], [wire12, wire81, wire115, wire136, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok7 : b7.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b8 : List (List W) := [[wire73, wire12, wire52, wire118, wire153], [wire91, wire12, wire52, wire115, wire153], [wire301, wire12, wire52, wire103, wire153], [wire4, wire12, wire52, wire153], [wire12, wire13, wire52, wire115, wire153], [wire12, 1742999438106297346, wire52, wire115, wire153], [wire12, wire279, wire52, wire78, wire115], [wire12, wire310, wire60, wire115, wire153], [wire12, wire312, wire115, wire153, wire190], [wire12, 10312746686710282748, wire52, wire115, wire153], [wire12, wire19, wire52, wire115, wire173], [wire12, wire19, wire115, wire153, wire190], [wire12, wire52, wire81, wire115, wire147], [wire12, wire52, 14089245472959530050, wire115, wire153], [wire12, wire52, wire115, wire134, wire153], [wire12, wire52, wire115, wire148, wire153], [wire12, wire52, wire115, wire153, 18010994212172075272], [wire12, wire52, wire153, wire167, wire180], [wire52, wire115, wire147, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok8 : b8.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b9 : List (List W) := [[wire73, wire6, wire52, wire115, wire164], [wire73, wire12, wire52, wire116, wire153], [wire92, wire299, wire19, wire115, wire153], [wire92, wire12, wire25, wire115, wire153], [wire234, wire292, wire52, wire115, wire153], [wire12, wire18, wire41, wire52, wire153], [wire12, wire55, wire68, wire115, wire153], [wire12, wire115, wire145, wire153, wire190], [wire12, wire115, wire153, wire180, wire190], [wire13, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok9 : b9.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b10 : List (List W) := [[0, wire12, wire52, wire104, wire153], [0, wire12, wire52, wire153, wire180], [wire73, wire12, wire52, wire112, wire147], [wire73, wire12, wire52, wire115, wire150], [wire73, wire12, wire52, wire115, wire178], [wire73, wire12, wire52, wire117, wire153], [wire236, wire12, wire52, wire115, wire158], [wire238, wire288, wire12, wire68, wire153], [wire243, wire12, wire17, wire52, wire153], [wire243, wire12, wire52, wire99, wire153], [435749860562493552, wire12, wire52, wire115, wire153], [1016749669566382080, wire12, wire52, wire115, wire153], [wire6, wire12, wire52, wire129, wire153], [wire12, wire203, wire275, wire31, wire115], [wire12, wire203, wire305, wire52, wire115], [wire12, 2033499344234613766, wire52, wire115, wire153], [wire12, wire226, wire41, wire52, wire153], [wire12, wire273, wire42, wire52, wire153], [wire12, wire280, wire31, wire52, wire115], [wire12, wire310, wire52, wire113, wire153], [wire12, wire31, wire49, wire115, wire153], [wire12, wire31, wire52, wire56, wire153], [wire12, wire52, wire68, wire118, wire153], [wire12, wire52, wire104, wire153], [wire12, wire52, 15251245101229841486, wire115, wire153], [wire12, wire52, wire115, wire153, 17284744446380602874], [wire12, wire52, wire115, wire153, wire173], [wire12, wire52, wire115, wire153, 18301494117821305320], [wire12, wire52, wire115, wire173, wire184], [wire12, wire52, wire131, wire153, wire184], [wire12, wire52, wire153, wire180], [wire217, wire52, wire115, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok10 : b10.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b11 : List (List W) := [[wire234, wire12, wire57, wire115, wire153], [wire243, wire52, wire107, wire115, wire153], [wire288, wire301, wire52, wire115, wire153], [wire297, wire12, wire68, wire115, wire153], [wire303, wire12, wire201, wire52, wire153], [wire6, wire52, wire115, wire153, wire172], [wire7, wire12, wire275, wire52, wire115], [wire12, wire203, wire57, wire115, wire153], [wire12, wire212, wire68, wire115, wire153], [wire12, wire225, wire52, wire129, wire153], [wire12, wire228, wire52, wire115, wire164], [wire12, wire275, wire310, wire115, wire190], [wire12, wire295, wire52, wire153, wire180], [wire12, wire19, wire115, wire124, wire153], [wire12, wire62, wire68, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok11 : b11.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b12 : List (List W) := [[wire252, wire12, wire49, wire115, wire153], [wire296, wire12, wire27, wire115, wire153], [wire296, wire12, wire52, wire115, wire161], [wire208, wire12, wire19, wire115, wire153], [wire238, wire4, wire12, wire52, wire153], [wire243, wire250, wire52, wire115, wire153], [wire248, wire12, wire31, wire52, wire153], [wire303, wire12, wire19, wire115, wire153], [wire304, wire262, wire52, wire99, wire153], [wire12, wire201, wire52, wire115, wire157], [wire12, wire210, wire52, wire115, wire153], [wire12, wire212, wire31, wire52, wire153], [wire12, wire218, wire115, wire136, wire153], [wire12, wire270, wire115, wire136, wire153], [wire12, wire27, wire115, wire153, wire164], [wire12, wire31, wire52, wire62, wire153], [wire12, wire52, 11474746312248961364, wire115, wire153], [wire12, wire52, wire105, wire115, wire153], [wire12, wire52, 15251245101776168050, wire115, wire153], [wire12, wire52, wire115, 16122744819144109398, wire153], [wire12, wire52, wire115, 16267994773216870496, wire153], [wire12, wire52, wire115, wire153, wire160], [wire12, wire52, wire115, wire153, wire175], [wire12, wire52, wire115, wire153, 18446744073575071230], [wire12, wire55, wire99, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok12 : b12.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b13 : List (List W) := [[0, wire12, wire60, wire115, wire153], [wire73, wire12, wire52, wire115, wire172], [wire238, wire13, wire52, wire115, wire153], [wire288, wire16, wire52, wire115, wire153], [wire299, wire16, wire52, wire115, wire153], [wire299, wire25, wire52, wire115, wire153], [wire12, wire260, wire60, wire115, wire153], [wire12, wire260, wire115, wire136, wire153], [wire12, wire277, wire52, wire78, wire115], [wire12, wire277, wire52, wire115, wire147], [wire12, wire282, wire31, wire52, wire153], [wire12, wire284, wire19, wire115, wire153], [wire12, wire310, wire52, wire115, wire190], [wire12, wire39, wire60, wire153], [wire12, wire52, wire82, wire99, wire153], [wire12, wire52, wire99, wire118, wire153], [wire12, wire60, wire115, wire153], [wire12, wire60, wire115, wire153, wire193], [wire12, wire78, wire124, wire153, wire184], [wire12, wire115, wire124, wire153, wire184], [wire15, wire52, wire115, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok13 : b13.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b14 : List (List W) := [[wire73, wire12, wire27, wire115, wire153], [wire73, wire12, wire52, wire115, wire161], [wire238, wire12, wire203, wire131, wire153], [wire238, wire12, wire52, wire104, wire153], [wire238, wire12, wire52, wire145, wire184], [wire238, wire12, wire52, wire153, wire180], [wire257, wire203, wire52, wire115, wire153], [wire292, wire6, wire52, wire115, wire153], [wire303, wire12, wire262, wire52, wire153], [wire6, wire52, wire115, wire153, wire170], [wire12, wire201, wire314, wire31, wire153], [wire12, wire17, wire52, wire136, wire153], [wire12, wire52, wire60, wire99, wire153], [wire12, wire52, wire99, wire136, wire153], [wire12, wire52, wire153, wire179], [wire217, wire52, wire68, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok14 : b14.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b15 : List (List W) := [[wire238, wire12, wire52, wire153, wire184], [wire244, wire12, wire41, wire52, wire153], [wire246, wire248, wire12, wire52, wire153], [wire301, wire12, wire19, wire115, wire153], [wire12, wire275, wire294, wire52, wire115], [wire12, wire52, wire113, wire153], [wire12, wire99, wire115, wire123, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok15 : b15.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b16 : List (List W) := [[wire73, wire12, wire49, wire118, wire153], [wire73, wire52, wire64, wire115, wire153], [wire238, wire12, wire82, wire115, wire153], [wire286, wire12, wire59, wire115, wire153], [wire301, wire52, wire115, wire153, wire198], [wire12, wire201, wire46, wire52, wire153], [wire12, wire201, wire52, wire129, wire153], [wire12, wire258, wire115, wire124, wire153], [wire12, wire27, wire68, wire115, wire153], [wire12, wire49, wire115, wire134, wire153], [wire12, wire68, wire75, wire115, wire153], [wire52, wire115, wire153, wire170, wire196]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok16 : b16.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b17 : List (List W) := [[wire238, wire12, wire60, wire115, wire153], [wire12, wire89, wire115, wire153], [wire12, wire216, wire52, wire115, wire164], [wire12, wire218, wire52, wire115, wire190], [wire12, wire19, wire25, wire115, wire153], [wire12, wire19, wire46, wire115, wire153], [wire12, wire19, wire115, wire129, wire153], [wire12, wire53, wire115, wire153], [wire217, wire52, wire99, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok17 : b17.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b18 : List (List W) := [[wire143, wire12, wire19, wire136, wire153], [wire92, wire301, wire52, wire115, wire153], [wire238, wire12, wire272, wire52, wire153], [wire238, wire12, wire52, wire153, wire194], [wire243, wire290, wire52, wire115, wire153], [wire12, wire203, wire19, wire115, wire190], [wire12, wire203, wire52, wire115, wire148], [wire12, wire275, wire52, wire104, wire153], [wire12, wire275, wire52, wire153, wire180], [wire12, wire52, wire111, wire153], [wire12, wire52, wire115, wire169], [wire12, wire52, wire115, wire173, wire185]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok18 : b18.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b19 : List (List W) := [[wire296, wire52, wire96, wire115, wire153], [290499905632420000, wire12, wire52, wire115, wire153], [wire241, wire12, wire52, wire100, wire153], [wire243, wire12, wire39, wire52, wire153], [wire243, wire12, wire52, wire115, wire153], [wire288, wire12, wire17, wire52, wire153], [wire288, wire12, wire52, wire99, wire153], [wire12, 2033499344032893188, wire52, wire115, wire153], [wire12, 2178749298685600946, wire52, wire115, wire153], [wire12, wire262, wire46, wire52, wire153], [wire12, wire262, wire52, wire129, wire153], [wire12, wire266, wire52, wire153], [wire12, wire267, wire17, wire52, wire153], [wire12, wire267, wire52, wire99, wire153], [wire12, wire277, wire52, wire115, wire140], [wire12, wire309, wire27, wire115, wire153], [wire12, 9295997014866139148, wire52, wire115, wire153], [wire12, wire17, wire27, wire115, wire153], [wire12, wire27, wire99, wire115, wire153], [wire12, 11184246405767633934, wire52, wire115, wire153], [wire12, wire52, 11329496360571632124, wire115, wire153], [wire12, wire52, wire115, wire153, 18010994212499871210], [wire12, wire60, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok19 : b19.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b20 : List (List W) := [[wire92, wire25, wire52, wire115, wire153], [wire288, wire52, wire107, wire115, wire153], [wire12, wire203, wire52, wire115, wire173], [wire12, wire265, wire310, wire115, wire153], [wire12, wire20, wire52, wire115, wire173], [wire12, wire20, wire115, wire153, wire190], [wire12, wire55, wire118, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok20 : b20.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b21 : List (List W) := [[wire252, wire12, wire52, wire115, wire159], [wire73, wire12, wire52, wire115, wire158], [wire73, wire52, wire96, wire115, wire153], [wire85, wire304, wire52, wire115, wire153], [wire290, wire12, wire26, wire115, wire153], [wire8, wire12, wire115, wire124, wire153], [wire12, wire206, wire310, wire115, wire153], [wire12, wire226, wire253, wire52, wire153], [wire12, wire233, wire52, wire153, wire198], [wire12, wire261, wire52, wire112, wire153], [wire12, wire275, wire60, wire115, wire153], [wire12, wire310, wire31, wire136, wire153], [wire12, wire52, wire112, wire153, wire190], [wire12, wire55, wire78, wire115, wire153], [wire12, wire55, wire115, wire147, wire153], [wire12, wire95, wire115, wire132, wire153], [wire17, wire52, wire64, wire115, wire153], [wire52, wire64, wire99, wire115, wire153], [wire52, wire99, wire115, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok21 : b21.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b22 : List (List W) := [[wire238, wire12, wire267, wire115, wire153], [wire248, wire12, wire52, wire153, wire160], [wire297, wire12, wire52, wire105, wire153], [871499716880449952, wire12, wire52, wire115, wire153], [wire12, wire275, wire41, wire153, wire190], [wire12, wire275, wire52, wire153, wire179], [wire12, wire35, wire115, wire136, wire153], [wire12, wire52, wire78, wire118, wire153], [wire12, wire52, wire82, wire115, wire153], [wire12, wire52, wire115, wire118, wire153], [wire12, wire52, wire115, 15977494863928265028, wire153], [wire12, wire52, wire118, wire147, wire153], [wire12, wire109, wire115, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok22 : b22.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b23 : List (List W) := [[wire230, wire12, wire55, wire115, wire153], [wire87, wire12, wire115, wire124, wire153], [wire90, wire12, wire67, wire115, wire153], [wire238, wire12, wire266, wire52, wire153], [wire6, wire12, wire19, wire115, wire190], [wire6, wire12, wire52, wire115, wire148], [wire6, wire52, wire115, wire147, wire164], [wire12, wire71, wire115, wire136, wire153], [wire12, wire165, wire279, wire52, wire115], [wire12, wire202, wire52, wire76, wire153], [wire12, wire203, wire83, wire115, wire153], [wire12, wire203, wire115, wire124, wire153], [wire12, 2178749300030404796, wire52, wire115, wire153], [wire12, wire221, wire52, wire115, wire153], [wire12, 2614499160550873228, wire52, wire115, wire153], [wire12, wire274, wire52, wire115, wire153], [wire12, wire26, wire115, wire153], [wire12, wire39, wire52, wire60, wire153], [wire12, wire39, wire52, wire136, wire153], [wire12, wire52, wire60, wire115, wire153], [wire12, wire52, 13798745566679923196, wire115, wire153], [wire12, wire52, 14089245475220481522, wire115, wire153], [wire12, wire52, wire115, wire116, wire153], [wire12, wire52, wire115, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok23 : b23.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b24 : List (List W) := [[wire230, wire12, wire52, wire118, wire153], [wire243, wire12, wire15, wire52, wire153], [wire243, wire12, wire52, wire139, wire153], [wire245, wire288, wire52, wire115, wire153], [wire286, wire217, wire52, wire115, wire153], [wire300, wire12, wire52, wire115, wire153], [871499717409966468, wire12, wire52, wire115, wire153], [wire303, wire12, wire203, wire115, wire153], [wire12, wire71, wire14, wire115, wire153], [wire12, wire201, wire250, wire52, wire153], [wire12, 2033499346117339156, wire52, wire115, wire153], [wire12, 2614499161097199792, wire52, wire115, wire153], [wire12, wire232, wire52, wire153, wire196], [wire12, wire285, wire115, wire153], [wire12, 10022246777312411968, wire52, wire115, wire153], [wire12, wire14, wire52, wire115, wire153], [wire12, wire41, wire52, wire153, wire190], [wire12, wire52, wire78, wire115, wire178], [wire12, wire52, wire79, wire115, wire153], [wire12, wire52, wire84, wire115, wire153], [wire12, wire52, wire115, wire117, wire153], [wire12, wire52, wire115, 15977494865306688974, wire153], [wire12, wire78, wire115, wire123, wire153], [wire12, wire115, wire123, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok24 : b24.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b25 : List (List W) := [[wire230, wire12, wire52, wire116, wire153], [wire73, wire6, wire52, wire115, wire147], [wire87, wire238, wire12, wire52, wire153], [wire243, wire12, wire52, wire64, wire153], [wire243, wire12, wire52, wire140, wire153], [wire247, wire12, wire52, wire67, wire153], [wire257, wire201, wire52, wire115, wire153], [wire6, wire12, wire52, wire115, wire173], [wire12, wire203, wire284, wire115, wire153], [wire12, wire277, wire19, wire52, wire181], [wire12, wire19, wire40, wire52, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok25 : b25.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b26 : List (List W) := [[0, wire12, wire206, wire115, wire153], [wire73, wire55, wire115, wire153, wire164], [wire238, wire243, wire12, wire31, wire153], [wire286, wire12, wire27, wire115, wire153], [wire286, wire12, wire52, wire115, wire161], [871499719023731088, wire12, wire52, wire115, wire153], [wire12, wire206, wire115, wire153], [wire12, wire207, wire115, wire153], [wire12, wire275, wire52, wire115, wire156], [wire12, wire277, wire31, wire52, wire115], [wire12, 6971997761015123976, wire52, wire115, wire153], [wire12, wire27, wire115, wire153, wire176], [wire12, wire31, wire60, wire153], [wire12, wire49, wire115, wire190], [wire12, wire52, wire103, wire153], [wire12, wire52, wire115, wire138, wire153], [wire12, wire52, wire115, wire153, 17429994401857002990], [wire12, wire68, wire99, wire136, wire153], [wire52, wire96, wire99, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok26 : b26.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b27 : List (List W) := [[wire0, wire12, wire52, wire104, wire153], [wire73, wire12, wire273, wire55, wire115], [wire73, wire52, wire118, wire153, wire164], [290499905691255168, wire12, wire52, wire115, wire153], [wire238, wire12, wire34, wire115, wire153], [wire238, wire12, wire68, wire153, wire184], [wire238, wire12, wire115, wire153, wire198], [wire243, wire12, wire49, wire115, wire153], [wire243, wire12, wire52, wire56, wire153], [wire243, wire12, wire52, wire115, wire152], [wire290, wire299, wire52, wire115, wire153], [wire299, wire12, wire35, wire115, wire153], [wire12, wire89, wire52, wire115, wire153], [wire12, 1742999438375258116, wire52, wire115, wire153], [wire12, 2033499344091728356, wire52, wire115, wire153], [wire12, 2178749296592749954, wire52, wire115, wire153], [wire12, wire222, wire52, wire115, wire153], [wire12, wire228, wire52, wire78, wire115], [wire12, wire228, wire52, wire115, wire147], [wire12, wire277, wire52, wire153, wire181], [wire12, wire32, wire52, wire115, wire153], [wire12, wire52, wire53, wire115, wire153], [wire12, wire52, wire80, wire115, wire153], [wire12, wire52, wire80, wire115, wire184], [wire12, wire52, 14089245474917900656, wire115, wire153], [wire12, wire52, 15686994958068909378, wire115, wire153], [wire12, wire55, wire115, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok27 : b27.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b28 : List (List W) := [[wire92, wire250, wire52, wire115, wire153], [wire288, wire12, wire39, wire52, wire153], [wire288, wire12, wire52, wire115, wire153], [wire288, wire270, wire52, wire115, wire153], [wire299, wire12, wire39, wire52, wire153], [wire299, wire12, wire52, wire115, wire153], [wire2, wire12, wire52, wire129, wire153], [wire3, wire52, wire115, wire153, wire190], [wire6, wire12, wire115, wire124, wire153], [wire12, wire15, wire52, wire136, wire153], [wire12, wire201, wire232, wire52, wire153], [wire12, wire203, wire275, wire52, wire180], [wire12, wire224, wire52, wire118, wire153], [wire12, wire267, wire52, wire115, wire153], [wire12, wire27, wire78, wire115, wire153], [wire12, wire27, wire115, wire147, wire153], [wire12, wire52, wire78, wire115, wire161], [wire12, wire52, 13943995521055265160, wire115, wire153], [wire12, wire52, wire82, wire140, wire153], [wire12, wire52, wire104, wire153, wire164], [wire12, wire52, wire115, wire153, 17720494307094386860], [wire12, wire52, wire118, wire140, wire153], [wire12, wire52, wire136, wire139, wire153], [wire12, wire52, wire153, wire164, wire180], [wire16, wire19, wire52, wire115, wire153], [wire19, wire25, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok28 : b28.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b29 : List (List W) := [[wire238, wire243, wire15, wire52, wire153], [wire238, wire12, wire265, wire115, wire153], [wire243, wire248, wire12, wire52, wire153], [wire303, wire12, wire262, wire99, wire153], [wire12, wire203, wire16, wire115, wire153], [wire12, wire218, wire68, wire115, wire190], [wire12, wire17, wire99, wire136, wire153], [wire12, wire19, wire115, wire153, wire162], [wire12, wire52, wire60, wire140, wire153], [wire12, wire52, wire64, wire136, wire153], [wire12, wire52, wire115, wire151, wire190], [wire12, wire52, wire136, wire140, wire153], [wire12, wire81, wire115, wire153, wire190], [wire12, wire115, wire119, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok29 : b29.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b30 : List (List W) := [[wire73, wire12, wire52, wire104, wire153], [wire73, wire12, wire52, wire153, wire180], [wire238, wire12, wire206, wire115, wire153], [wire238, wire12, wire31, wire136, wire153], [wire6, wire52, wire99, wire115, wire147], [wire12, wire273, wire115, wire153, wire190], [wire12, wire49, wire115, wire118, wire153], [wire12, wire51, wire115, wire153], [wire12, wire52, wire55, wire118, wire153], [wire12, wire52, wire84, wire140, wire153], [wire12, wire52, wire128, wire153], [wire52, wire64, wire115, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok30 : b30.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b31 : List (List W) := [[wire296, wire12, wire60, wire115, wire153], [wire92, wire245, wire52, wire115, wire153], [wire12, wire201, wire52, wire115, wire173], [wire12, wire201, wire52, wire131, wire153], [wire12, wire312, wire52, wire115, wire198], [wire12, wire49, wire115, wire136, wire153], [wire12, wire52, wire115, wire136, wire152], [wire12, wire60, wire115, wire153, wire164], [wire12, wire102, wire115, wire153, wire190], [wire203, wire215, wire52, wire115, wire153], [wire19, wire52, wire68, wire115, wire173], [wire19, wire68, wire115, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok31 : b31.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b32 : List (List W) := [[wire0, wire12, wire52, wire113, wire153], [wire73, wire238, wire12, wire115, wire190], [wire36, wire12, wire52, wire115, wire145], [wire90, wire12, wire52, wire115, wire157], [wire236, wire12, wire34, wire115, wire153], [wire238, wire12, wire52, wire153, wire159], [wire243, wire12, wire31, wire52, wire153], [wire12, wire277, wire19, wire115, wire190], [wire12, wire19, wire115, wire131, wire153], [wire12, wire52, wire68, wire104, wire153], [wire12, wire52, wire68, wire153, wire180], [wire12, wire81, wire115, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok32 : b32.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b33 : List (List W) := [[wire73, wire12, wire60, wire115, wire153], [wire36, wire12, wire52, wire115, wire153], [wire240, wire12, wire52, wire115, wire153], [290499908859949240, wire12, wire52, wire115, wire153], [wire248, wire12, wire52, wire136, wire153], [wire288, wire12, wire15, wire52, wire153], [wire288, wire12, wire52, wire139, wire153], [wire4, wire12, wire52, wire99, wire153], [wire6, wire12, wire275, wire52, wire180], [wire12, wire209, wire52, wire115, wire153], [wire12, wire216, wire52, wire115, wire147], [wire12, wire265, wire275, wire115, wire153], [wire12, wire26, wire52, wire115, wire153], [wire12, wire34, wire52, wire115, wire153], [wire12, wire39, wire52, wire153, wire198], [wire12, wire48, wire115, wire153], [wire12, wire52, 11474746311996810642, wire115, wire153], [wire12, wire52, wire80, wire140, wire184], [wire12, wire52, wire115, wire153, wire198]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok33 : b33.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b34 : List (List W) := [[wire143, wire12, wire52, wire129, wire153], [wire208, wire12, wire52, wire110, wire153], [wire92, wire12, wire35, wire115, wire153], [wire238, wire12, wire52, wire119, wire153], [wire288, wire12, wire52, wire64, wire153], [wire288, wire12, wire52, wire140, wire153], [wire12, wire201, wire78, wire124, wire153], [wire12, wire201, wire115, wire124, wire153], [wire12, wire206, wire275, wire115, wire153], [wire12, 2323999253338308704, wire52, wire115, wire153], [wire12, wire262, wire52, wire115, wire173], [wire12, wire267, wire52, wire140, wire153], [wire12, wire275, wire31, wire136, wire153], [wire12, wire277, wire52, wire115, wire173], [wire12, wire277, wire115, wire153, wire190], [wire12, 6971997760233456738, wire52, wire115, wire153], [wire12, wire285, wire52, wire115, wire153], [wire12, wire310, wire52, wire115, wire162], [wire12, 9586496920019472776, wire52, wire115, wire153], [wire12, 9876996824500404480, wire52, wire115, wire153], [wire12, wire27, wire115, wire140, wire153], [wire12, wire31, wire55, wire115, wire153], [wire12, wire33, wire52, wire115, wire153], [wire12, wire52, wire115, wire153, wire163], [wire12, wire52, wire115, wire153, 17429994401235031210]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok34 : b34.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b35 : List (List W) := [[wire0, wire12, wire52, wire115, wire190], [wire73, wire12, wire52, wire113, wire153], [wire92, wire12, wire39, wire52, wire153], [wire92, wire12, wire52, wire115, wire153], [wire92, wire270, wire52, wire115, wire153], [wire238, wire288, wire12, wire31, wire153], [wire6, wire12, wire20, wire115, wire190], [wire12, wire70, wire52, wire95, wire153], [wire12, wire89, wire115, wire153, wire164], [wire12, wire211, wire52, wire115, wire153], [wire12, 4647998506651402336, wire52, wire115, wire153], [wire12, wire265, wire52, wire115, wire153], [wire12, wire293, wire19, wire115, wire153], [wire12, wire17, wire52, wire104, wire153], [wire12, wire31, wire52, wire82, wire153], [wire12, wire31, wire52, wire118, wire153], [wire12, 11038996451425912066, wire52, wire115, wire153], [wire12, wire39, wire60, wire68, wire153], [wire12, wire39, wire68, wire136, wire153], [wire12, wire52, wire99, wire104, wire153], [wire12, wire52, wire99, wire153, wire180], [wire12, wire52, wire115, wire146], [wire12, wire60, wire68, wire115, wire153], [wire12, wire68, wire115, wire136, wire153], [wire15, wire52, wire115, wire140, wire153], [wire52, wire96, wire115, wire147, wire153], [wire52, wire115, wire153, wire163]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok35 : b35.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b36 : List (List W) := [[33620096, wire12, wire52, wire115, wire153], [wire252, wire12, wire55, wire115, wire153], [wire73, wire12, wire275, wire115, wire190], [wire36, wire10, wire52, wire115, wire153], [2193711280, wire12, wire52, wire115, wire153], [wire238, wire12, wire201, wire52, wire153], [wire238, wire12, wire201, wire52, wire184], [wire288, wire12, wire49, wire115, wire153], [wire291, wire12, wire52, wire115, wire153], [wire299, wire12, wire49, wire115, wire153], [wire299, wire310, wire68, wire115, wire153], [wire12, wire206, wire52, wire115, wire153], [wire12, wire207, wire52, wire115, wire153], [wire12, wire14, wire68, wire115, wire153], [wire12, wire17, wire52, wire153, wire184], [wire12, wire31, wire52, wire60, wire153], [wire12, wire31, wire52, wire136, wire153], [wire12, wire31, wire62, wire115, wire153], [wire12, wire49, wire52, wire115, wire190], [wire12, wire52, wire68, wire153, wire179], [wire12, wire52, wire69, wire115, wire190], [wire12, wire52, wire99, wire153, wire184], [wire12, wire52, 15105995146820879426, wire115, wire153], [wire12, wire52, 15105995147341990918, wire115, wire153], [wire12, wire52, wire111, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok36 : b36.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b37 : List (List W) := [[wire252, wire12, wire52, wire118, wire153], [wire73, wire12, wire53, wire115, wire153], [wire90, wire52, wire115, wire153, wire172], [wire92, wire295, wire52, wire115, wire153], [wire238, wire288, wire12, wire27, wire153], [wire238, wire12, wire19, wire115, wire153], [wire12, wire165, wire52, wire82, wire153], [wire12, wire201, wire213, wire52, wire153], [wire12, wire262, wire115, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok37 : b37.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b38 : List (List W) := [[wire73, wire12, wire52, wire115, wire190], [wire143, wire292, wire52, wire115, wire153], [wire248, wire288, wire12, wire52, wire153], [wire248, wire299, wire12, wire52, wire153], [wire271, wire12, wire27, wire115, wire153], [wire303, wire12, wire262, wire115, wire153], [wire12, wire165, wire62, wire115, wire153], [wire12, wire226, wire52, wire78, wire115], [wire12, wire253, wire52, wire78, wire115], [wire12, wire310, wire115, wire153, wire188], [wire12, wire17, wire115, wire136, wire153], [wire12, wire60, wire99, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok38 : b38.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b39 : List (List W) := [[wire252, wire12, wire52, wire115, wire150], [wire85, wire238, wire12, wire52, wire153], [145249952879247680, wire12, wire52, wire115, wire153], [wire238, wire12, wire262, wire52, wire153], [wire238, wire12, wire52, wire115, wire146], [435749860537278480, wire12, wire52, wire115, wire153], [wire6, wire52, wire78, wire115, wire147], [wire11, wire12, wire52, wire115, wire153], [wire12, wire165, wire52, wire115, wire178], [wire12, wire216, wire224, wire52, wire115], [wire12, 2178749298937751668, wire52, wire115, wire153], [wire12, wire262, wire284, wire115, wire153], [wire12, wire264, wire52, wire115, wire153], [wire12, wire272, wire52, wire99, wire153], [wire12, wire52, wire76, wire115, wire153], [wire12, wire52, wire99, wire153, wire194]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok39 : b39.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b40 : List (List W) := [[wire73, wire12, wire55, wire118, wire153], [537921540, wire12, wire52, wire115, wire153], [wire271, wire52, wire64, wire115, wire153], [wire299, wire12, wire39, wire68, wire153], [wire299, wire12, wire68, wire115, wire153], [wire12, 1888249391027570146, wire52, wire115, wire153], [wire12, 1888249391439416326, wire52, wire115, wire153], [wire12, 2033499343528591744, wire52, wire115, wire153], [wire12, wire203, wire310, wire115, wire153], [wire12, wire51, wire52, wire115, wire153], [wire12, wire52, wire68, wire111, wire153], [wire12, wire52, 13362995705587913128, wire115, wire153], [wire12, wire52, 13943995520147522562, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok40 : b40.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b41 : List (List W) := [[wire245, wire12, wire52, wire112, wire153], [wire288, wire12, wire31, wire52, wire153], [wire12, wire267, wire31, wire52, wire153], [wire12, wire310, wire52, wire112, wire153], [wire12, wire27, wire31, wire115, wire153], [wire12, wire68, wire136, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok41 : b41.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b42 : List (List W) := [[wire236, wire12, wire19, wire115, wire153], [wire289, wire12, wire52, wire115, wire153], [wire290, wire19, wire52, wire115, wire153], [wire297, wire12, wire19, wire115, wire173], [wire4, wire12, wire52, wire115, wire153], [wire12, wire221, wire52, wire81, wire115], [wire12, 3340748926149030072, wire52, wire115, wire153], [wire12, 4647998506752262624, wire52, wire115, wire153], [wire12, wire285, wire115, wire153, wire164], [wire12, wire52, 14960745192798548472, wire115, wire153], [wire201, wire215, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok42 : b42.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b43 : List (List W) := [[wire73, wire12, wire284, wire52, wire115], [wire73, wire226, wire52, wire115, wire164], [wire92, wire12, wire49, wire115, wire153], [wire92, wire12, wire52, wire115, wire152], [wire238, wire12, wire45, wire115, wire153], [wire241, wire52, wire115, wire153, wire170], [wire243, wire12, wire277, wire52, wire115], [wire248, wire12, wire52, wire153, wire198], [wire288, wire12, wire50, wire115, wire153], [wire301, wire6, wire52, wire115, wire153], [wire12, wire266, wire115, wire153], [wire12, wire281, wire52, wire115, wire153], [wire12, wire312, wire39, wire52, wire153], [wire12, wire312, wire52, wire115, wire153], [wire12, wire314, wire115, wire153, wire190], [wire12, 10312746685096518128, wire52, wire115, wire153], [wire12, wire17, wire52, wire115, wire169], [wire12, wire19, wire39, wire52, wire153], [wire12, wire19, wire52, wire115, wire153], [wire12, wire19, wire115, wire126, wire153], [wire12, wire48, wire52, wire115, wire153], [wire12, wire52, 14960745191991666162, wire115, wire153], [wire12, wire52, wire99, wire115, wire169], [wire12, wire52, wire115, wire122, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok43 : b43.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b44 : List (List W) := [[wire296, wire12, wire206, wire115, wire153], [wire12, wire203, wire115, wire145], [wire12, wire206, wire115, wire153, wire164], [wire12, wire226, wire52, wire129, wire153], [wire12, wire310, wire41, wire52, wire153], [wire12, wire52, wire78, wire104, wire153], [wire12, wire52, wire78, wire153, wire180], [wire12, wire52, wire80, wire115, wire196], [wire12, wire52, wire104, wire115, wire153], [wire12, wire52, wire104, wire147, wire153], [wire12, wire52, wire115, wire145, wire153], [wire12, wire52, wire115, wire145, wire184], [wire12, wire52, wire115, wire153, wire180], [wire12, wire52, wire115, wire153, 18446744071414980046], [wire12, wire52, wire147, wire153, wire180]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok44 : b44.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b45 : List (List W) := [[wire92, wire248, wire12, wire52, wire153], [wire243, wire52, wire99, wire115, wire153], [wire248, wire12, wire68, wire136, wire153], [435749860579303600, wire12, wire52, wire115, wire153], [wire286, wire12, wire60, wire115, wire153], [wire12, 3340748925157237232, wire52, wire115, wire153], [wire12, 7988747432052385266, wire52, wire115, wire153], [wire12, wire39, wire52, wire153, wire184], [wire12, wire52, wire78, wire153, wire184], [wire12, wire52, 15105995148232923468, wire115, wire153], [wire12, wire52, wire115, wire153, wire184], [wire12, wire67, wire115, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok45 : b45.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b46 : List (List W) := [[0, wire12, wire52, wire112, wire153], [wire230, wire12, wire52, wire153, wire180], [109265312, wire12, wire52, wire115, wire153], [wire73, wire12, wire206, wire115, wire153], [wire73, wire12, wire49, wire115, wire190], [1075843080, wire12, wire52, wire115, wire153], [wire208, wire52, wire102, wire115, wire153], [wire87, wire12, wire52, wire99, wire153], [wire242, wire12, wire52, wire153, wire180], [871499719048946160, wire12, wire52, wire115, wire153], [wire12, wire72, wire206, wire115, wire153], [wire12, wire203, wire295, wire115, wire153], [wire12, 2469249209394655480, wire52, wire115, wire153], [wire12, wire275, wire310, wire52, wire115], [wire12, 10457996641556306060, wire52, wire115, wire153], [wire12, wire29, wire52, wire115, wire153], [wire12, wire52, wire112, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok46 : b46.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b47 : List (List W) := [[wire73, wire12, wire52, wire115, wire187], [wire92, wire12, wire39, wire68, wire153], [wire92, wire12, wire68, wire115, wire153], [wire238, wire12, wire266, wire115, wire153], [wire238, wire12, wire115, wire153, wire188], [wire12, wire203, wire115, wire120, wire153], [wire12, wire264, wire49, wire115, wire153], [wire12, wire265, wire68, wire115, wire153], [wire12, wire265, wire115, wire142, wire153], [wire12, wire277, wire52, wire115, wire136], [wire12, wire39, wire60, wire115, wire153], [wire12, wire39, wire115, wire136, wire153], [wire12, wire60, wire78, wire115, wire153], [wire12, wire60, wire115, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok47 : b47.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b48 : List (List W) := [[wire238, wire2, wire12, wire52, wire153], [wire238, wire12, wire201, wire68, wire153], [wire238, wire12, wire203, wire115, wire145], [wire238, wire12, wire109, wire115, wire153], [wire6, wire12, wire52, wire115, wire198], [wire12, wire206, wire68, wire115, wire153], [wire12, wire212, wire226, wire52, wire115], [wire12, 4647998506626187264, wire52, wire115, wire153], [wire12, wire258, wire52, wire115, wire153], [wire12, wire272, wire52, wire78, wire153], [wire12, wire272, wire52, wire115, wire153], [wire12, wire31, wire68, wire136, wire153], [wire12, wire52, 13943995520954404872, wire115, wire153], [wire12, wire52, wire115, wire144, wire153], [wire12, wire52, wire115, wire153, wire179], [wire12, wire52, wire115, wire153, wire192], [wire12, wire52, wire115, wire153, wire194], [wire12, wire52, wire115, wire172, wire173], [wire12, wire52, wire147, wire153, wire179]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok48 : b48.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b49 : List (List W) := [[0, wire12, wire41, wire52, wire153], [268960770, wire12, wire52, wire115, wire153], [wire143, wire12, wire52, wire115, wire173], [wire143, wire12, wire115, wire153, wire190], [wire87, wire238, wire12, wire115, wire153], [wire238, wire12, wire203, wire115, wire153], [wire238, wire12, wire20, wire115, wire153], [wire299, wire275, wire68, wire115, wire153], [wire6, wire12, wire52, wire115, wire163], [wire12, 2323999255473184816, wire52, wire115, wire153], [wire12, 6826747805294978162, wire52, wire115, wire153], [wire12, wire277, wire19, wire40, wire52], [wire12, wire41, wire52, wire153], [wire12, wire45, wire52, wire115, wire153], [wire12, wire52, 11474746313358424540, wire115, wire153], [wire12, wire52, wire76, wire115, wire171], [wire12, wire52, wire77, wire115, wire153], [wire12, wire52, wire113, wire115, wire153], [wire12, wire52, wire115, wire121, wire153], [wire12, wire52, wire115, 16122744820253572574, wire153], [wire12, wire52, wire115, 16267994774334738696, wire153], [wire12, wire52, wire115, wire153, 16558494679983968744]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok49 : b49.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b50 : List (List W) := [[wire73, wire12, wire51, wire115, wire153], [wire73, wire12, wire68, wire115, wire190], [wire238, wire12, wire282, wire153, wire184], [wire238, wire12, wire52, wire112, wire153], [wire238, wire12, wire52, wire153, wire183], [wire248, wire299, wire12, wire68, wire153], [wire290, wire52, wire140, wire153, wire184], [wire12, wire15, wire52, wire153, wire184], [wire12, wire218, wire275, wire52, wire115], [wire12, wire295, wire41, wire52, wire153], [wire12, wire52, wire104, wire140, wire153], [wire12, wire52, wire139, wire153, wire184], [wire12, wire52, wire140, wire153, wire180]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok50 : b50.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b51 : List (List W) := [[wire243, wire12, wire55, wire115, wire153], [wire243, wire52, wire99, wire140, wire153], [wire299, wire12, wire52, wire105, wire153], [wire299, wire39, wire52, wire68, wire153], [wire299, wire52, wire68, wire115, wire153], [wire12, wire204, wire310, wire115, wire153], [wire12, wire206, wire99, wire115, wire153], [wire12, wire207, wire99, wire115, wire153], [wire12, wire222, wire277, wire52, wire115], [wire12, wire224, wire52, wire153, wire184], [wire12, wire231, wire136, wire153, wire190], [wire12, wire275, wire115, wire153, wire188], [wire12, wire277, wire40, wire52, wire153], [wire12, wire280, wire19, wire52, wire115], [wire12, wire306, wire115, wire124, wire153], [wire12, wire19, wire49, wire115, wire153], [wire12, wire19, wire52, wire115, wire154], [wire12, wire31, wire99, wire136, wire153], [wire12, wire48, wire115, wire153, wire164], [wire12, wire52, wire64, wire153, wire184], [wire12, wire52, wire140, wire153, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok51 : b51.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b52 : List (List W) := [[wire143, wire12, wire52, wire120, wire153], [wire235, wire12, wire52, wire115, wire153], [wire238, wire12, wire31, wire153, wire184], [wire243, wire12, wire52, wire118, wire153], [wire288, wire12, wire277, wire52, wire115], [wire299, wire12, wire277, wire52, wire115], [871499717947888008, wire12, wire52, wire115, wire153], [wire3, wire12, wire52, wire115, wire153], [wire12, wire231, wire52, wire115, wire153], [wire12, wire267, wire277, wire52, wire115], [wire12, 10167496731738184076, wire52, wire115, wire153], [wire12, wire38, wire52, wire153], [wire12, wire52, 11619996267641311240, wire115, wire153], [wire12, wire52, wire78, wire115, wire156], [wire12, wire52, wire111, wire115, wire153], [wire12, wire52, wire114, wire153], [wire12, wire52, wire115, wire153, 16267994774536459274]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok52 : b52.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b53 : List (List W) := [[145249952820412512, wire12, wire52, wire115, wire153], [wire238, wire12, wire41, wire52, wire153], [wire245, wire201, wire52, wire99, wire153], [wire248, wire12, wire312, wire52, wire153], [wire248, wire12, wire19, wire52, wire153], [wire256, wire12, wire52, wire115, wire153], [wire290, wire12, wire61, wire115, wire153], [wire3, wire52, wire115, wire153], [wire8, wire12, wire52, wire115, wire153], [wire12, wire203, wire275, wire115, wire153], [wire12, wire263, wire52, wire115, wire153], [wire12, wire266, wire52, wire115, wire153], [wire12, 5083748367491261682, wire52, wire115, wire153], [wire12, wire280, wire52, wire115, wire153], [wire12, wire49, wire115, wire153, wire184], [wire12, wire52, wire97, wire115, wire153], [wire12, wire52, wire99, wire153, wire159], [wire12, wire52, wire115, wire152, wire153], [wire12, wire52, wire115, wire153, wire154], [wire12, wire52, wire115, wire153, 18156244165286663626], [wire12, wire52, wire115, wire153, wire185], [wire12, wire52, wire115, wire153, wire188], [wire12, wire60, wire115, wire140, wire153], [wire12, wire64, wire115, wire136, wire153], [wire12, wire109, wire136, wire153, wire190], [wire52, wire115, wire153, wire163, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok53 : b53.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b54 : List (List W) := [[wire86, wire12, wire52, wire115, wire153], [wire234, wire12, wire35, wire115, wire153], [wire238, wire304, wire12, wire52, wire153], [wire238, wire12, wire219, wire115, wire153], [wire238, wire12, wire52, wire153, wire161], [wire271, wire12, wire52, wire104, wire153], [wire297, wire12, wire52, wire104, wire153], [wire12, 1016749672382065140, wire52, wire115, wire153], [wire12, wire203, wire35, wire115, wire153], [wire12, wire203, wire52, wire115, wire145], [wire12, wire214, wire52, wire115, wire153], [wire12, 3340748926771001852, wire52, wire115, wire153], [wire12, wire272, wire52, wire140, wire153], [wire12, wire275, wire52, wire112, wire153], [wire12, 6971997759998116064, wire52, wire115, wire153], [wire12, 7117247713020249154, wire52, wire115, wire153], [wire12, wire49, wire112, wire153], [wire12, wire52, wire109, wire115, wire153], [wire12, wire52, wire112, wire135, wire153], [wire12, wire52, wire115, wire149, wire153], [wire12, wire52, wire115, wire157, wire190], [wire12, wire52, wire140, wire153, wire194], [wire12, wire55, wire115, wire118, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok54 : b54.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b55 : List (List W) := [[wire73, wire288, wire52, wire140, wire153], [wire73, wire52, wire115, wire153, wire163], [wire87, wire12, wire52, wire115, wire153], [wire234, wire12, wire52, wire115, wire153], [290499907851346352, wire12, wire52, wire115, wire153], [wire248, wire12, wire203, wire153], [wire248, wire12, wire52, wire153, wire184], [wire12, wire203, wire39, wire52, wire153], [wire12, wire203, wire52, wire115, wire153], [wire12, wire203, wire115, wire126, wire153], [wire12, wire282, wire52, wire153, wire180], [wire12, wire20, wire52, wire115, wire153], [wire12, wire30, wire52, wire112, wire153], [wire12, wire52, 12491495986673447352, wire115, wire153], [wire12, wire52, wire99, wire119, wire153], [wire12, wire52, wire115, wire153, 16413244727188771304], [wire12, wire52, wire115, wire153, wire171], [wire12, wire55, wire115, wire136, wire153], [wire12, wire61, wire115, wire153], [wire52, wire99, wire136, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok55 : b55.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b56 : List (List W) := [[wire0, wire12, wire52, wire115, wire162], [wire238, wire288, wire12, wire60, wire153], [wire238, wire12, wire52, wire95, wire153], [wire245, wire6, wire52, wire115, wire153], [wire299, wire12, wire19, wire129, wire153], [wire12, wire52, wire96, wire153, wire184], [wire12, wire52, wire118, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok56 : b56.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b57 : List (List W) := [[wire92, wire248, wire12, wire68, wire153], [wire271, wire12, wire60, wire115, wire153], [wire288, wire12, wire59, wire115, wire153], [wire12, wire201, wire17, wire52, wire153], [wire12, wire201, wire52, wire99, wire153], [wire12, wire201, wire52, wire99, wire184], [wire12, wire275, wire41, wire52, wire153], [wire12, wire31, wire52, wire104, wire153], [wire12, wire31, wire52, wire153, wire180]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok57 : b57.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b58 : List (List W) := [[wire143, wire12, wire46, wire115, wire153], [wire208, wire2, wire52, wire115, wire153], [wire243, wire12, wire27, wire115, wire153], [wire248, wire12, wire52, wire144, wire153], [wire288, wire12, wire17, wire27, wire153], [wire288, wire12, wire27, wire99, wire153], [wire12, wire282, wire115, wire136, wire153], [wire12, wire31, wire52, wire153, wire184], [wire12, wire52, wire129, wire153, wire190], [wire12, wire115, wire153, wire177, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok58 : b58.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b59 : List (List W) := [[wire73, wire12, wire52, wire115, wire162], [wire92, wire299, wire52, wire129, wire153], [wire92, wire12, wire277, wire52, wire115], [wire238, wire241, wire12, wire52, wire153], [wire243, wire15, wire52, wire115, wire153], [wire290, wire6, wire52, wire115, wire153], [wire6, wire12, wire52, wire115, wire145], [wire12, wire226, wire52, wire115, wire173], [wire12, wire308, wire115, wire153, wire188], [wire12, wire32, wire55, wire115, wire153], [wire12, wire101, wire115, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok59 : b59.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b60 : List (List W) := [[wire73, wire11, wire52, wire115, wire153], [wire85, wire12, wire52, wire99, wire153], [145249955005718768, wire12, wire52, wire115, wire153], [wire238, wire12, wire204, wire115, wire153], [wire238, wire19, wire68, wire115, wire153], [wire288, wire12, wire55, wire115, wire153], [wire288, wire52, wire99, wire140, wire153], [wire299, wire12, wire55, wire115, wire153], [wire6, wire12, wire39, wire52, wire153], [wire6, wire12, wire52, wire115, wire153], [wire6, wire12, wire67, wire115, wire190], [wire12, wire74, wire52, wire104, wire153], [wire12, wire206, wire78, wire115, wire153], [wire12, wire206, wire78, wire115, wire184], [wire12, wire206, wire115, wire147, wire153], [wire12, wire207, wire78, wire115, wire153], [wire12, wire207, wire115, wire147, wire153], [wire12, wire218, wire52, wire115, wire164], [wire12, wire219, wire52, wire115, wire153], [wire12, wire220, wire52, wire115, wire153], [wire12, wire253, wire52, wire153], [wire12, wire262, wire17, wire52, wire153], [wire12, wire262, wire52, wire99, wire153], [wire12, wire262, wire99, wire126, wire153], [wire12, wire275, wire52, wire114, wire153], [wire12, wire276, wire52, wire115, wire153], [wire12, wire31, wire60, wire115, wire153], [wire12, wire31, wire78, wire136, wire153], [wire12, wire31, wire115, wire136, wire153], [wire12, wire52, 11474746313350019516, wire115, wire153], [wire12, wire52, wire80, wire118, wire153], [wire12, wire52, wire103, wire115, wire153], [wire12, wire68, wire115, wire153, wire194], [wire262, wire270, wire52, wire99, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok60 : b60.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b61 : List (List W) := [[wire73, wire299, wire68, wire115, wire153], [wire87, wire12, wire52, wire140, wire153], [wire238, wire12, wire277, wire19, wire115], [wire238, wire12, wire52, wire158, wire184], [wire248, wire299, wire52, wire68, wire153], [wire288, wire12, wire52, wire118, wire153], [wire290, wire52, wire115, wire153, wire196], [wire299, wire12, wire52, wire118, wire153], [wire9, wire12, wire52, wire115, wire153], [wire12, wire203, wire308, wire115, wire153], [wire12, wire225, wire52, wire115, wire153], [wire12, wire272, wire31, wire52, wire153], [wire12, wire313, wire52, wire115, wire153], [wire12, wire14, wire31, wire115, wire153], [wire12, wire31, wire52, wire153, wire194], [wire12, wire45, wire68, wire115, wire153], [wire12, wire52, 12781995894877804716, wire115, wire153], [wire12, wire52, wire115, wire153, 16994244538638521834], [wire12, wire52, wire115, wire153, 18156244165790965070], [wire12, wire68, wire115, wire121, wire153], [wire203, wire219, wire19, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok61 : b61.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b62 : List (List W) := [[wire208, wire12, wire52, wire129, wire153], [wire94, wire12, wire52, wire115, wire153], [wire297, wire12, wire52, wire115, wire190], [1016749671785308432, wire12, wire52, wire115, wire153], [wire11, wire52, wire68, wire115, wire153], [wire12, wire165, wire115, wire136, wire153], [wire12, wire212, wire52, wire115, wire190], [wire12, wire221, wire75, wire115, wire153], [wire12, wire226, wire115, wire124, wire153], [wire12, wire275, wire52, wire115, wire151], [wire12, 7698247524310304226, wire52, wire115, wire153], [wire12, wire27, wire60, wire115, wire153], [wire12, wire27, wire115, wire136, wire153], [wire12, wire52, wire115, wire153, wire159], [wire12, wire52, wire115, wire153, wire196], [wire12, wire52, wire115, wire159, wire184], [wire12, wire75, wire115, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok62 : b62.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b63 : List (List W) := [[wire0, wire12, wire52, wire112, wire153], [wire94, wire203, wire19, wire115, wire153], [wire238, wire243, wire288, wire52, wire153], [wire238, wire12, wire262, wire115, wire153], [wire299, wire12, wire282, wire115, wire153], [wire299, wire12, wire52, wire117, wire153], [wire12, wire203, wire49, wire115, wire153], [wire12, wire273, wire312, wire52, wire115], [wire12, wire305, wire52, wire115, wire190], [wire12, wire311, wire60, wire115, wire153], [wire12, wire52, wire104, wire148, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok63 : b63.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b64 : List (List W) := [[wire296, wire12, wire52, wire112, wire153], [wire73, wire12, wire295, wire52, wire115], [wire12, wire204, wire275, wire115, wire153], [wire12, 2323999254422556808, wire52, wire115, wire153], [wire12, wire231, wire68, wire115, wire153], [wire12, wire279, wire52, wire115, wire153], [wire12, wire285, wire115, wire140, wire153], [wire12, wire49, wire52, wire112, wire153], [wire12, wire52, wire78, wire119, wire153], [wire12, wire52, wire81, wire115, wire153], [wire12, wire52, wire81, wire115, wire184], [wire12, wire52, wire112, wire153, wire164], [wire12, wire52, wire115, wire119, wire153], [wire12, wire52, wire115, wire128, wire153], [wire12, wire57, wire115, wire153, wire190], [wire52, wire115, wire153, wire174, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok64 : b64.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b65 : List (List W) := [[wire243, wire12, wire52, wire115, wire155], [wire248, wire12, wire203, wire52, wire153], [wire288, wire217, wire52, wire115, wire153], [726249766253748720, wire12, wire52, wire115, wire153], [wire12, wire259, wire52, wire115, wire153], [wire12, wire273, wire39, wire52, wire153], [wire12, wire273, wire52, wire115, wire153], [wire12, wire31, wire52, wire115, wire169], [wire12, wire52, wire61, wire115, wire153], [wire12, wire52, wire115, 15832244911402028358, wire153], [wire12, wire52, wire115, wire137, wire153], [wire12, wire68, wire115, wire153, wire188]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok65 : b65.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b66 : List (List W) := [[wire252, wire12, wire53, wire115, wire153], [wire73, wire12, wire52, wire112, wire153], [290499907750486064, wire12, wire52, wire115, wire153], [wire299, wire68, wire99, wire115, wire153], [wire12, wire201, wire39, wire52, wire153], [wire12, wire201, wire52, wire78, wire153], [wire12, wire201, wire52, wire78, wire184], [wire12, wire201, wire52, wire115, wire153], [wire12, wire201, wire52, wire115, wire184], [wire12, wire204, wire52, wire115, wire153], [wire12, wire206, wire115, wire140, wire153], [wire12, wire266, wire31, wire52, wire153], [wire12, wire19, wire115, wire136, wire173], [wire12, wire28, wire115, wire153], [wire12, wire31, wire136, wire140, wire153], [wire12, wire41, wire52, wire65, wire153], [wire12, wire52, wire102, wire115, wire153], [wire19, wire39, wire52, wire68, wire153], [wire19, wire52, wire68, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok66 : b66.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b67 : List (List W) := [[wire92, wire12, wire55, wire115, wire153], [wire234, wire12, wire68, wire115, wire153], [wire238, wire243, wire12, wire19, wire153], [wire288, wire12, wire27, wire115, wire153], [wire299, wire12, wire27, wire115, wire153], [wire12, wire201, wire52, wire99, wire171], [wire12, wire203, wire275, wire41, wire52], [wire12, wire203, wire39, wire68, wire153], [wire12, wire203, wire68, wire115, wire153], [wire12, wire203, wire115, wire142, wire153], [wire12, wire267, wire27, wire115, wire153], [wire12, wire277, wire19, wire52, wire115], [wire12, wire33, wire52, wire118, wire153], [wire12, wire41, wire52, wire153, wire164], [wire12, wire46, wire52, wire129, wire153], [wire12, wire52, wire81, wire115, wire194], [wire12, wire52, wire104, wire153, wire175], [wire273, wire295, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok67 : b67.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b68 : List (List W) := [[wire0, wire12, wire275, wire52, wire115], [wire208, wire12, wire57, wire115, wire153], [wire87, wire12, wire31, wire52, wire153], [wire92, wire12, wire52, wire118, wire153], [wire299, wire15, wire52, wire115, wire153], [wire6, wire12, wire49, wire115, wire153], [wire6, wire12, wire52, wire115, wire188], [wire12, wire52, wire68, wire112, wire153], [wire12, wire52, wire140, wire153, wire159], [wire12, wire115, wire132, wire153], [wire12, wire115, wire136, wire153, wire173]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok68 : b68.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b69 : List (List W) := [[wire73, wire12, wire41, wire52, wire153], [wire85, wire12, wire39, wire52, wire153], [wire85, wire12, wire52, wire115, wire153], [wire85, wire270, wire52, wire115, wire153], [wire90, wire301, wire52, wire115, wire153], [wire92, wire12, wire52, wire116, wire153], [wire93, wire12, wire52, wire115, wire153], [wire238, wire12, wire52, wire57, wire153], [wire288, wire52, wire64, wire115, wire153], [wire288, wire52, wire78, wire140, wire153], [wire288, wire52, wire115, wire140, wire153], [wire288, wire52, wire140, wire147, wire153], [wire299, wire52, wire64, wire115, wire153], [wire2, wire12, wire52, wire99, wire153], [wire6, wire12, wire52, wire115, wire149], [1016749671751688336, wire12, wire52, wire115, wire153], [wire12, wire262, wire39, wire52, wire153], [wire12, wire262, wire52, wire115, wire153], [wire12, wire262, wire115, wire126, wire153], [wire12, 6826747803672808518, wire52, wire115, wire153], [wire12, wire275, wire49, wire52, wire115], [wire12, wire275, wire52, wire69, wire115], [wire12, wire277, wire52, wire115, wire153], [wire12, wire277, wire52, wire115, wire184], [wire12, wire310, wire47, wire115, wire153], [wire12, wire19, wire115, wire153, wire157], [wire12, wire52, 12636745939485454840, wire115, wire153], [wire12, wire52, wire115, wire133, wire153], [wire12, wire52, wire115, wire136, wire155], [wire12, wire52, wire115, 16267994774376763816, wire153], [wire12, wire52, wire115, wire153, 17139494493316444664], [wire12, wire52, wire115, wire153, 18301494118342416812], [wire52, wire115, wire147, wire153, wire163]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok69 : b69.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b70 : List (List W) := [[wire73, wire12, wire55, wire115, wire190], [wire92, wire12, wire282, wire115, wire153], [wire94, wire12, wire49, wire115, wire153], [wire248, wire6, wire12, wire52, wire153], [wire12, wire210, wire60, wire115, wire153], [wire12, wire52, wire119, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok70 : b70.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b71 : List (List W) := [[wire73, wire12, wire275, wire52, wire115], [wire73, wire12, wire52, wire118, wire190], [wire238, wire12, wire19, wire136, wire153], [wire299, wire12, wire19, wire115, wire173], [wire12, wire15, wire201, wire52, wire153], [wire12, wire201, wire52, wire139, wire153], [wire12, wire206, wire96, wire115, wire153], [wire12, wire249, wire52, wire99, wire153], [wire12, wire41, wire52, wire68, wire153], [wire12, wire52, wire99, wire112, wire153], [wire12, wire52, wire99, wire153, wire183], [wire71, wire219, wire52, wire115, wire153], [wire68, wire115, wire153, wire172, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok71 : b71.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b72 : List (List W) := [[wire296, wire8, wire52, wire115, wire153], [wire73, wire12, wire52, wire114, wire153], [wire36, wire12, wire75, wire115, wire153], [wire92, wire217, wire52, wire115, wire153], [wire6, wire12, wire275, wire41, wire52], [wire12, wire201, wire224, wire52, wire153], [wire12, wire201, wire52, wire64, wire153], [wire12, wire201, wire52, wire140, wire153], [wire12, wire201, wire52, wire140, wire184], [wire12, wire203, wire52, wire115, wire159], [wire12, wire204, wire308, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok72 : b72.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b73 : List (List W) := [[wire73, wire275, wire295, wire52, wire115], [wire94, wire71, wire52, wire115, wire153], [wire238, wire12, wire201, wire31, wire153], [wire288, wire12, wire27, wire140, wire153], [wire12, wire206, wire31, wire115, wire153], [wire12, wire313, wire68, wire115, wire153], [wire12, wire48, wire115, wire140, wire153], [wire12, wire52, wire115, wire173, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok73 : b73.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b74 : List (List W) := [[wire73, wire256, wire52, wire115, wire153], [wire73, wire8, wire52, wire115, wire153], [wire73, wire12, wire49, wire112, wire153], [wire73, wire12, wire52, wire115, wire151], [wire92, wire12, wire27, wire115, wire153], [wire94, wire12, wire68, wire115, wire153], [wire238, wire12, wire67, wire115, wire153], [wire238, wire12, wire115, wire153, wire178], [wire243, wire12, wire52, wire104, wire153], [wire243, wire12, wire52, wire153, wire180], [wire288, wire52, wire96, wire115, wire153], [wire297, wire12, wire52, wire128, wire153], [wire6, wire52, wire115, wire172, wire190], [wire11, wire52, wire115, wire147, wire153], [wire12, wire15, wire262, wire52, wire153], [wire12, wire201, wire203, wire275, wire115], [wire12, wire201, wire49, wire115, wire153], [wire12, wire203, wire279, wire52, wire115], [wire12, wire262, wire52, wire139, wire153], [wire12, wire41, wire52, wire99, wire153], [wire12, wire76, wire115, wire123, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok74 : b74.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b75 : List (List W) := [[wire85, wire12, wire52, wire140, wire153], [wire238, wire12, wire165, wire201, wire153], [wire248, wire12, wire273, wire52, wire153], [wire299, wire68, wire115, wire147, wire153], [wire304, wire12, wire52, wire99, wire153], [wire12, wire165, wire206, wire115, wire153], [wire12, wire201, wire52, wire115, wire149], [wire12, wire262, wire52, wire64, wire153], [wire12, wire262, wire52, wire140, wire153], [wire12, wire277, wire19, wire49, wire115], [wire12, wire312, wire55, wire115, wire153], [wire12, wire19, wire55, wire115, wire153], [wire12, wire31, wire52, wire153, wire159], [wire12, wire52, wire99, wire153, wire161], [wire12, wire52, wire115, wire140, wire146]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok75 : b75.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b76 : List (List W) := [[wire230, wire11, wire52, wire115, wire153], [wire237, wire12, wire52, wire115, wire153], [wire238, wire288, wire12, wire19, wire153], [wire238, wire12, wire262, wire31, wire153], [wire238, wire12, wire267, wire19, wire153], [wire248, wire12, wire201, wire52, wire153], [wire248, wire19, wire52, wire68, wire153], [871499718964895920, wire12, wire52, wire115, wire153], [wire4, wire12, wire52, wire136, wire153], [wire12, 1742999437904576768, wire52, wire115, wire153], [wire12, wire201, wire52, wire115, wire171], [wire12, wire218, wire52, wire115, wire147], [wire12, wire226, wire52, wire80, wire115], [wire12, 4793248461598285936, wire52, wire115, wire153], [wire12, wire19, wire52, wire118, wire153], [wire12, wire28, wire52, wire115, wire153], [wire12, 11038996451694872836, wire52, wire115, wire153], [wire12, wire52, 13653495611733039596, wire115, wire153], [wire12, wire52, wire115, 15977494864113175558, wire153], [wire12, wire52, wire115, wire153, 18301494118628187630], [wire12, wire115, wire124, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok76 : b76.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b77 : List (List W) := [[wire238, wire12, wire115, wire153, wire172], [wire238, wire15, wire19, wire115, wire153], [wire243, wire12, wire60, wire115, wire153], [wire248, wire12, wire203, wire68, wire153], [wire288, wire12, wire60, wire99, wire153], [wire297, wire12, wire19, wire115, wire153], [wire303, wire12, wire115, wire153, wire190], [wire6, wire12, wire52, wire115, wire159], [wire12, wire201, wire52, wire96, wire153], [wire12, wire203, wire262, wire275, wire115], [wire12, wire212, wire19, wire115, wire153], [wire12, wire228, wire52, wire76, wire115], [wire12, wire262, wire49, wire115, wire153], [wire12, wire262, wire52, wire56, wire153], [wire12, wire277, wire49, wire115, wire153], [wire12, wire19, wire62, wire115, wire153], [wire12, wire31, wire52, wire119, wire153], [wire12, wire52, wire95, wire99, wire153], [wire12, wire55, wire115, wire153, wire184], [wire52, wire99, wire140, wire153, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok77 : b77.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b78 : List (List W) := [[wire92, wire12, wire19, wire115, wire173], [wire238, wire12, wire47, wire115, wire153], [wire238, wire12, wire52, wire153, wire156], [wire247, wire12, wire52, wire153], [wire286, wire12, wire52, wire112, wire153], [wire288, wire6, wire52, wire115, wire147], [wire299, wire6, wire52, wire115, wire147], [wire2, wire12, wire52, wire115, wire153], [wire12, wire70, wire232, wire52, wire153], [wire12, wire202, wire226, wire52, wire153], [wire12, wire203, wire52, wire105, wire153], [wire12, wire204, wire68, wire115, wire153], [wire12, wire221, wire52, wire153, wire180], [wire12, wire268, wire52, wire115, wire153], [wire12, wire284, wire115, wire153, wire190], [wire12, wire310, wire52, wire129, wire153], [wire12, wire314, wire52, wire115, wire153], [wire12, wire42, wire52, wire153], [wire12, wire52, 13943995519971017056, wire115, wire153], [wire12, wire52, wire82, wire153, wire184], [wire12, wire52, 14234495427200391628, wire115, wire153], [wire12, wire52, wire104, wire136, wire153], [wire12, wire52, wire115, wire132, wire153], [wire12, wire52, wire118, wire153, wire184], [wire12, wire52, wire136, wire153, wire180], [wire12, wire55, wire112, wire153], [wire12, wire109, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok78 : b78.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b79 : List (List W) := [[wire252, wire12, wire51, wire115, wire153], [wire73, wire12, wire275, wire49, wire115], [wire36, wire12, wire52, wire115, wire158], [wire238, wire243, wire12, wire203, wire153], [wire243, wire12, wire52, wire121, wire153], [wire248, wire12, wire262, wire52, wire153], [wire256, wire17, wire52, wire115, wire153], [wire256, wire52, wire99, wire115, wire153], [wire6, wire12, wire279, wire52, wire115], [wire8, wire52, wire99, wire115, wire153], [wire12, wire201, wire31, wire52, wire153], [wire12, wire201, wire31, wire52, wire184], [wire12, wire203, wire277, wire52, wire115], [wire12, wire52, wire129, wire153, wire162], [wire219, wire52, wire115, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok79 : b79.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b80 : List (List W) := [[wire241, wire12, wire52, wire99, wire153], [wire288, wire12, wire27, wire31, wire153], [wire6, wire12, wire273, wire52, wire115], [1016749671726473264, wire12, wire52, wire115, wire153], [wire12, wire249, wire52, wire115, wire153], [wire12, wire52, wire67, wire115, wire153], [wire12, wire52, wire78, wire112, wire153], [wire12, wire52, wire78, wire153, wire183], [wire12, wire52, wire112, wire115, wire153], [wire12, wire52, wire112, wire147, wire153], [wire12, wire52, wire115, wire150, wire153], [wire12, wire52, wire115, wire150, wire184], [wire12, wire52, wire115, wire153, wire178], [wire12, wire52, wire115, wire153, wire183], [wire12, wire52, wire115, wire153, wire195], [wire12, wire82, wire115, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok80 : b80.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b81 : List (List W) := [[wire73, wire6, wire52, wire115, wire153], [wire73, wire12, wire52, wire115, wire164], [wire92, wire12, wire52, wire115, wire155], [wire94, wire52, wire115, wire153, wire164], [wire243, wire12, wire53, wire115, wire153], [wire288, wire4, wire12, wire52, wire153], [wire12, wire274, wire60, wire115, wire153], [wire12, wire52, wire98, wire115, wire173], [wire12, wire60, wire115, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok81 : b81.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b82 : List (List W) := [[wire230, wire12, wire52, wire112, wire153], [wire73, wire9, wire52, wire115, wire153], [wire208, wire238, wire12, wire52, wire153], [wire85, wire12, wire31, wire52, wire153], [wire238, wire12, wire203, wire82, wire153], [wire243, wire12, wire231, wire52, wire153], [wire288, wire31, wire52, wire64, wire153], [wire12, wire206, wire153, wire184], [wire12, wire262, wire31, wire52, wire153], [wire12, wire275, wire47, wire115, wire153], [wire12, wire16, wire115, wire153, wire190], [wire12, wire19, wire27, wire115, wire153], [wire12, wire19, wire75, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok82 : b82.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b83 : List (List W) := [[0, wire12, wire52, wire129, wire153], [2176901232, wire12, wire52, wire115, wire153], [wire238, wire12, wire203, wire136, wire153], [wire238, wire12, wire34, wire153, wire184], [wire288, wire12, wire52, wire104, wire153], [wire288, wire12, wire52, wire153, wire180], [wire297, wire12, wire52, wire115, wire162], [wire299, wire12, wire52, wire104, wire153], [wire299, wire12, wire52, wire153, wire180], [wire6, wire12, wire52, wire105, wire153], [wire12, 1888249393078396018, wire52, wire115, wire153], [wire12, wire228, wire52, wire115, wire153], [wire12, wire282, wire115, wire153, wire194], [wire12, wire305, wire310, wire52, wire115], [wire12, wire306, wire52, wire115, wire153], [wire12, wire41, wire52, wire78, wire153], [wire12, wire41, wire52, wire115, wire153], [wire12, wire41, wire52, wire147, wire153], [wire12, wire52, 13653495611707824524, wire115, wire153], [wire12, wire52, wire80, wire153, wire184], [wire12, wire52, wire115, wire153, 17284744445035799024], [wire12, wire52, wire115, wire153, wire172], [wire12, wire52, wire121, wire136, wire153], [wire12, wire52, wire129, wire153], [wire15, wire19, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok83 : b83.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b84 : List (List W) := [[92455264, wire12, wire52, wire115, wire153], [wire143, wire12, wire52, wire115, wire153], [wire237, wire12, wire49, wire115, wire153], [wire243, wire288, wire52, wire99, wire153], [wire243, wire12, wire52, wire109, wire153], [wire298, wire12, wire52, wire115, wire153], [wire304, wire12, wire52, wire115, wire153], [wire2, wire12, wire52, wire140, wire153], [wire6, wire12, wire277, wire52, wire115], [wire9, wire52, wire68, wire115, wire153], [wire12, wire15, wire203, wire115, wire153], [wire12, wire88, wire52, wire115, wire153], [wire12, wire27, wire115, wire153, wire184], [wire12, wire47, wire52, wire115, wire153], [wire12, wire52, wire115, wire153, wire161], [wire19, wire52, wire64, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok84 : b84.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b85 : List (List W) := [[wire230, wire12, wire41, wire52, wire153], [wire73, wire52, wire112, wire153, wire164], [wire304, wire260, wire52, wire115, wire153], [wire12, wire201, wire279, wire52, wire115], [wire52, wire76, wire96, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok85 : b85.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b86 : List (List W) := [[wire90, wire12, wire52, wire115, wire153], [wire288, wire12, wire39, wire60, wire153], [wire288, wire12, wire60, wire115, wire153], [wire292, wire12, wire52, wire115, wire153], [wire299, wire12, wire60, wire115, wire153], [wire12, wire224, wire52, wire153, wire183], [wire12, wire231, wire52, wire136, wire153], [wire12, wire263, wire52, wire118, wire153], [wire12, 5374248270887945282, wire52, wire115, wire153], [wire12, wire267, wire115, wire136, wire153], [wire12, wire275, wire42, wire52, wire153], [wire12, 7262497667202275564, wire52, wire115, wire153], [wire12, wire38, wire52, wire115, wire153], [wire12, wire52, wire95, wire115, wire153], [wire12, wire52, wire112, wire140, wire153], [wire12, wire52, wire114, wire115, wire153], [wire12, wire52, wire115, 16267994774284308552, wire153], [wire12, wire52, wire115, wire153, wire170], [wire12, wire52, wire140, wire153, wire183], [wire12, wire115, wire132, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok86 : b86.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b87 : List (List W) := [[wire73, wire52, wire102, wire115, wire153], [wire36, wire13, wire52, wire115, wire153], [wire238, wire12, wire52, wire129, wire153], [wire238, wire12, wire115, wire153, wire177], [wire12, wire203, wire55, wire115, wire153], [wire12, wire266, wire52, wire136, wire153], [wire12, wire275, wire52, wire115, wire157], [wire12, wire54, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok87 : b87.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b88 : List (List W) := [[wire230, wire12, wire52, wire114, wire153], [wire36, wire12, wire52, wire153, wire180], [wire238, wire288, wire12, wire203, wire153], [wire241, wire290, wire52, wire115, wire153], [wire256, wire52, wire115, wire147, wire153], [wire288, wire12, wire52, wire121, wire153], [wire299, wire12, wire52, wire113, wire153], [wire299, wire31, wire68, wire115, wire153], [wire8, wire52, wire115, wire147, wire153], [wire12, wire203, wire52, wire118, wire153], [wire12, 2323999256582647992, wire52, wire115, wire153], [wire12, wire305, wire52, wire115], [wire12, wire49, wire112, wire115, wire153], [wire12, wire52, wire55, wire112, wire153], [wire12, wire52, 12781995894835779596, wire115, wire153], [wire12, wire52, wire78, wire115, wire151], [wire12, wire52, wire109, wire136, wire153], [wire12, wire52, wire115, 16122744818614592882, wire153], [wire12, wire52, wire115, wire153, 16848994585574363624], [wire12, wire52, wire115, wire153, wire174]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok88 : b88.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b89 : List (List W) := [[wire73, wire6, wire49, wire115, wire153], [wire73, wire12, wire49, wire115, wire164], [wire36, wire12, wire52, wire153, wire184], [wire87, wire12, wire62, wire115, wire153], [wire92, wire19, wire52, wire115, wire173], [wire241, wire12, wire52, wire115, wire153], [wire248, wire12, wire203, wire115, wire153], [wire287, wire12, wire41, wire52, wire153], [wire297, wire12, wire20, wire115, wire153], [wire6, wire12, wire59, wire115, wire153], [wire12, 1016749672113104370, wire52, wire115, wire153], [wire12, wire203, wire62, wire115, wire153], [wire12, wire216, wire52, wire115, wire153], [wire12, wire216, wire52, wire115, wire184], [wire12, wire259, wire277, wire52, wire115], [wire12, wire273, wire277, wire52, wire115], [wire12, wire41, wire52, wire140, wire153], [wire12, wire52, 11619996267683336360, wire115, wire153], [wire12, wire52, wire110, wire115, wire153], [wire52, wire68, wire102, wire115, wire153], [wire52, wire102, wire115, wire142, wire153], [wire52, wire115, wire153, wire174]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok89 : b89.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b90 : List (List W) := [[wire230, wire12, wire52, wire115, wire151], [wire92, wire12, wire52, wire104, wire153], [wire92, wire12, wire52, wire153, wire180], [wire243, wire12, wire206, wire115, wire153], [wire304, wire12, wire52, wire140, wire153], [wire2, wire12, wire68, wire115, wire153], [wire12, wire201, wire277, wire52, wire115], [wire12, wire203, wire282, wire115, wire153], [wire12, wire203, wire305, wire115, wire153], [wire12, wire203, wire52, wire115, wire150], [wire12, wire203, wire52, wire115, wire178], [wire12, wire266, wire31, wire115, wire153], [wire12, wire314, wire68, wire115, wire153], [wire12, wire52, wire57, wire99, wire153], [wire12, wire52, wire80, wire115, wire190], [wire12, wire52, wire107, wire153], [wire12, wire52, wire140, wire153, wire161], [wire277, wire19, wire52, wire68, wire115]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok90 : b90.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b91 : List (List W) := [[wire257, wire12, wire52, wire115, wire153], [435749862209878268, wire12, wire52, wire115, wire153], [wire288, wire12, wire231, wire52, wire153], [wire2, wire12, wire31, wire52, wire153], [wire2, wire68, wire115, wire153], [wire12, wire199, wire39, wire52, wire153], [wire12, wire199, wire52, wire115, wire153], [wire12, wire205, wire115, wire153], [wire12, 6536247897527682050, wire52, wire115, wire153], [wire12, wire275, wire52, wire129, wire153], [wire12, wire310, wire52, wire115, wire148], [wire12, wire34, wire115, wire136, wire153], [wire12, wire52, wire101, wire115, wire153], [wire12, wire52, wire115, wire153, wire155], [wire12, wire52, wire115, wire153, wire158], [wire12, wire52, wire115, wire153, 18156244167446754810], [wire12, wire52, wire115, wire158, wire184], [wire12, wire52, wire130, wire153, wire190], [wire12, wire52, wire153, wire181], [wire12, wire115, wire136, wire153, wire198]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok91 : b91.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b92 : List (List W) := [[wire36, wire12, wire272, wire52, wire153], [wire143, wire12, wire52, wire115, wire154], [wire238, wire12, wire115, wire173], [wire257, wire52, wire115, wire153], [wire288, wire12, wire60, wire140, wire153], [wire6, wire12, wire55, wire115, wire153], [wire12, wire206, wire52, wire153, wire184], [wire12, wire14, wire115, wire153, wire198], [wire12, wire17, wire19, wire136, wire153], [wire12, wire19, wire99, wire136, wire153], [wire12, wire52, wire95, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok92 : b92.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b93 : List (List W) := [[wire92, wire12, wire60, wire115, wire153], [wire238, wire12, wire19, wire153, wire184], [wire238, wire12, wire57, wire115, wire153], [wire243, wire288, wire52, wire115, wire153], [726249763992797248, wire12, wire52, wire115, wire153], [wire288, wire12, wire52, wire109, wire153], [wire6, wire12, wire52, wire118, wire153], [wire6, wire19, wire52, wire115, wire147], [wire7, wire12, wire52, wire115, wire153], [wire12, 1016749673365452956, wire52, wire115, wire153], [wire12, wire206, wire82, wire115, wire153], [wire12, wire226, wire52, wire115, wire145], [wire12, wire262, wire277, wire52, wire115], [wire12, wire265, wire115, wire136, wire153], [wire12, wire310, wire52, wire115, wire173], [wire12, wire310, wire115, wire153, wire190], [wire12, wire18, wire52, wire115, wire153], [wire12, wire27, wire115, wire149, wire153], [wire12, wire31, wire52, wire112, wire153], [wire12, wire31, wire52, wire153, wire183], [wire12, wire41, wire52, wire62, wire153], [wire12, wire52, wire115, wire153, wire177], [wire12, wire52, wire115, wire153, wire189]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok93 : b93.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b94 : List (List W) := [[wire143, wire248, wire12, wire52, wire153], [wire234, wire12, wire27, wire115, wire153], [wire241, wire12, wire52, wire139, wire153], [wire243, wire12, wire51, wire115, wire153], [wire11, wire12, wire52, wire153, wire180], [1016749671835738576, wire12, wire52, wire115, wire153], [wire12, wire203, wire27, wire115, wire153], [wire12, wire206, wire115, wire136, wire153], [wire12, wire226, wire39, wire52, wire153], [wire12, wire226, wire52, wire78, wire184], [wire12, wire226, wire52, wire115, wire153], [wire12, wire253, wire52, wire78, wire153], [wire12, wire253, wire52, wire115, wire153], [wire12, wire253, wire52, wire115, wire184], [wire12, 10312746686147146136, wire52, wire115, wire153], [wire12, 10457996641791646734, wire52, wire115, wire153], [wire12, wire43, wire52, wire115, wire153], [wire12, wire52, wire115, 15832244911981975018, wire153], [wire201, wire217, wire52, wire99, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok94 : b94.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b95 : List (List W) := [[wire252, wire12, wire52, wire112, wire153], [wire234, wire15, wire52, wire115, wire153], [wire238, wire12, wire203, wire115, wire158], [wire241, wire12, wire52, wire140, wire153], [wire286, wire12, wire52, wire100, wire153], [wire297, wire12, wire275, wire52, wire115], [wire299, wire12, wire68, wire104, wire153], [wire6, wire12, wire52, wire115, wire150], [wire6, wire12, wire52, wire115, wire178], [wire6, wire52, wire115, wire147, wire153], [wire12, wire201, wire228, wire52, wire99], [wire12, wire201, wire59, wire115, wire153], [wire12, wire212, wire275, wire52, wire115], [wire12, wire216, wire52, wire140, wire184], [wire12, wire52, wire69, wire78, wire115], [wire12, wire52, wire76, wire153, wire184], [wire12, wire68, wire129, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok95 : b95.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b96 : List (List W) := [[wire73, wire12, wire115, wire136, wire190], [wire299, wire12, wire34, wire115, wire153], [wire9, wire52, wire115, wire147, wire153], [wire12, wire233, wire52, wire153, wire190], [wire12, wire275, wire305, wire52, wire115], [wire12, wire310, wire115, wire124, wire153], [wire12, wire31, wire41, wire52, wire153], [wire12, wire47, wire68, wire115, wire153], [wire12, wire52, wire111, wire153, wire198]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok96 : b96.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b97 : List (List W) := [[wire73, wire12, wire52, wire115, wire147], [145249955215844370, wire12, wire52, wire115, wire153], [wire238, wire12, wire262, wire136, wire153], [wire289, wire12, wire52, wire153, wire180], [wire304, wire12, wire31, wire52, wire153], [wire6, wire217, wire52, wire115, wire153], [wire10, wire226, wire52, wire115, wire153], [wire12, 1161999626656546816, wire52, wire115, wire153], [wire12, 5809998133551694850, wire52, wire115, wire153], [wire12, wire273, wire55, wire115, wire153], [wire12, wire294, wire52, wire115, wire153], [wire12, 10457996640446842884, wire52, wire115, wire153], [wire12, wire31, wire52, wire153, wire161], [wire12, wire52, wire54, wire115, wire153], [wire12, wire52, 14670245284207560002, wire115, wire153], [wire12, wire52, wire100, wire115, wire153], [wire12, wire52, wire115, wire153, wire168], [wire12, wire55, wire115, wire137, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok97 : b97.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b98 : List (List W) := [[0, wire12, wire52, wire115, wire173], [wire73, wire12, wire55, wire112, wire153], [wire90, wire12, wire68, wire115, wire153], [wire238, wire245, wire12, wire52, wire153], [wire256, wire271, wire52, wire115, wire153], [wire286, wire12, wire28, wire115, wire153], [wire292, wire12, wire68, wire115, wire153], [wire301, wire12, wire52, wire130, wire153], [wire6, wire12, wire52, wire115, wire172], [wire12, wire201, wire279, wire31, wire52], [wire12, wire201, wire55, wire115, wire153], [wire12, wire203, wire19, wire115, wire173], [wire12, wire19, wire52, wire104, wire153], [wire12, wire19, wire52, wire153, wire180], [wire12, wire52, wire115, wire173], [wire12, wire52, wire118, wire137, wire153], [wire201, wire52, wire99, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok98 : b98.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b99 : List (List W) := [[wire73, wire2, wire52, wire115, wire153], [wire73, wire12, wire52, wire115, wire157], [wire238, wire12, wire232, wire52, wire153], [wire243, wire288, wire52, wire140, wire153], [wire244, wire12, wire52, wire115, wire153], [290499908322027700, wire12, wire52, wire115, wire153], [wire288, wire12, wire206, wire115, wire153], [wire288, wire12, wire31, wire60, wire153], [wire299, wire12, wire206, wire115, wire153], [wire6, wire12, wire27, wire115, wire153], [wire6, wire12, wire52, wire115, wire161], [wire6, wire52, wire115, wire172], [wire12, wire201, wire52, wire82, wire153], [wire12, wire201, wire52, wire118, wire153], [wire12, wire265, wire136, wire140, wire153], [wire12, wire276, wire27, wire115, wire153], [wire12, wire295, wire115, wire153, wire190], [wire12, wire31, wire52, wire95, wire153], [wire12, 11038996452804336012, wire52, wire115, wire153], [wire12, wire52, wire57, wire115, wire153], [wire12, wire52, 11619996267742171528, wire115, wire153], [wire12, wire52, wire99, wire153, wire156], [wire12, wire52, wire115, wire153, 18446744072768188920], [wire12, wire52, wire145, wire153, wire180]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok99 : b99.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b100 : List (List W) := [[wire0, wire12, wire52, wire129, wire153], [wire6, wire15, wire52, wire115, wire153], [wire12, wire203, wire153, wire180], [wire12, wire293, wire115, wire153, wire190], [wire12, wire42, wire52, wire68, wire153], [wire12, wire52, wire104, wire153, wire184], [wire12, wire52, wire115, wire120, wire173], [wire12, wire52, wire145, wire153, wire184], [wire12, wire52, wire153, wire180, wire184], [wire12, wire115, wire120, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok100 : b100.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b101 : List (List W) := [[0, wire12, wire115, wire124, wire153], [67240192, wire12, wire52, wire115, wire153], [wire238, wire290, wire12, wire52, wire153], [wire2, wire52, wire68, wire115, wire153], [wire2, wire52, wire115, wire142, wire153], [wire12, wire201, wire52, wire84, wire153], [wire12, wire201, wire52, wire115, wire178], [wire12, wire203, wire52, wire115, wire158], [wire12, wire205, wire52, wire115, wire153], [wire12, wire227, wire52, wire115, wire153], [wire12, wire262, wire55, wire115, wire153], [wire12, wire275, wire310, wire52, wire180], [wire12, wire19, wire60, wire115, wire153], [wire12, wire19, wire115, wire136, wire153], [wire12, wire52, wire129, wire153, wire164], [wire12, wire115, wire124, wire153], [wire219, wire52, wire115, wire140, wire153], [wire262, wire52, wire99, wire140, wire153], [wire52, wire102, wire115, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok101 : b101.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b102 : List (List W) := [[wire238, wire12, wire52, wire115, wire173], [wire238, wire12, wire52, wire131, wire153], [wire238, wire12, wire115, wire153, wire156], [wire238, wire12, wire115, wire153, wire190], [wire241, wire12, wire31, wire52, wire153], [wire303, wire12, wire260, wire115, wire153], [wire9, wire224, wire52, wire115, wire153], [wire9, wire52, wire115, wire140, wire153], [wire12, wire226, wire49, wire115, wire153], [wire12, wire262, wire52, wire118, wire153], [wire12, wire279, wire306, wire52, wire115], [wire12, wire310, wire46, wire115, wire153], [wire12, wire14, wire19, wire115, wire153], [wire52, wire115, wire153, wire164, wire172]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok102 : b102.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b103 : List (List W) := [[wire73, wire12, wire275, wire55, wire115], [wire73, wire12, wire52, wire129, wire153], [wire208, wire12, wire52, wire99, wire153], [wire92, wire12, wire34, wire115, wire153], [wire94, wire52, wire115, wire140, wire153], [wire299, wire12, wire52, wire128, wire153], [wire301, wire68, wire115, wire153, wire190], [wire12, wire201, wire206, wire153], [wire12, wire203, wire310, wire115, wire190], [wire12, wire258, wire52, wire153, wire180], [wire12, wire262, wire62, wire115, wire153], [wire12, wire52, wire153, wire180, wire194], [wire12, wire60, wire115, wire153, wire184], [wire12, wire68, wire115, wire153, wire158], [wire12, wire115, wire125, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok103 : b103.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b104 : List (List W) := [[wire73, wire12, wire275, wire52, wire118], [wire36, wire12, wire206, wire115, wire153], [wire248, wire12, wire226, wire52, wire153], [wire12, wire201, wire228, wire52, wire115], [wire12, wire201, wire52, wire80, wire153], [wire12, wire203, wire99, wire136, wire153], [wire12, wire52, wire77, wire104, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok104 : b104.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b105 : List (List W) := [[wire296, wire12, wire54, wire115, wire153], [wire73, wire12, wire49, wire115, wire147], [wire238, wire12, wire203, wire153, wire184], [wire238, wire12, wire52, wire120, wire153], [wire238, wire12, wire115, wire124, wire153], [wire292, wire52, wire115, wire153, wire164], [wire297, wire219, wire52, wire115, wire153], [wire6, wire203, wire52, wire115, wire147], [wire12, wire201, wire27, wire115, wire153], [wire12, wire201, wire52, wire115, wire161], [wire12, wire212, wire52, wire115, wire164], [wire12, wire52, wire57, wire140, wire153], [wire12, wire52, wire68, wire129, wire153], [wire12, wire52, wire121, wire153, wire184], [wire52, wire115, wire153, wire164, wire170]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok105 : b105.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b106 : List (List W) := [[wire92, wire12, wire206, wire115, wire153], [wire241, wire12, wire52, wire115, wire159], [wire243, wire288, wire31, wire52, wire153], [wire299, wire12, wire19, wire115, wire153], [wire299, wire52, wire68, wire104, wire153], [wire301, wire6, wire52, wire115, wire190], [wire6, wire12, wire52, wire115, wire158], [wire12, wire216, wire52, wire115, wire196], [wire12, wire275, wire52, wire115, wire173], [wire12, wire275, wire115, wire153, wire190], [wire12, wire312, wire52, wire115, wire190], [wire12, wire19, wire52, wire115, wire169], [wire12, wire115, wire124, wire141, wire153], [wire52, wire68, wire115, wire153, wire172]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok106 : b106.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b107 : List (List W) := [[wire73, wire12, wire54, wire115, wire153], [wire94, wire297, wire52, wire115, wire153], [wire236, wire12, wire52, wire131, wire153], [wire304, wire52, wire68, wire115, wire153], [wire12, wire19, wire136, wire140, wire153], [wire12, wire25, wire115, wire153], [wire12, wire35, wire115, wire153, wire190], [wire52, wire102, wire115, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok107 : b107.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b108 : List (List W) := [[wire36, wire12, wire52, wire119, wire153], [wire143, wire12, wire277, wire52, wire115], [145249952795197440, wire12, wire52, wire115, wire153], [wire85, wire12, wire27, wire115, wire153], [wire238, wire12, wire213, wire52, wire153], [wire248, wire12, wire153, wire190], [wire288, wire27, wire115, wire140, wire153], [1016749671734878288, wire12, wire52, wire115, wire153], [wire12, 1016749672255989780, wire52, wire115, wire153], [wire12, wire71, wire52, wire115, wire173], [wire12, wire203, wire275, wire153, wire180], [wire12, wire215, wire52, wire115, wire153], [wire12, wire231, wire52, wire153, wire184], [wire12, wire261, wire52, wire115, wire153], [wire12, wire262, wire27, wire115, wire153], [wire12, wire39, wire52, wire153, wire190], [wire12, wire44, wire52, wire115, wire153], [wire12, wire52, wire99, wire129, wire153], [wire12, wire52, wire115, 16267994774359953768, wire153], [wire12, wire52, wire115, wire153, wire156], [wire12, wire52, wire115, wire153, 16413244729609418234], [wire12, wire52, wire115, wire153, wire169], [wire12, wire52, wire115, wire153, 18156244165261448554], [wire12, wire52, wire115, wire153, wire190], [wire12, wire115, wire126, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok108 : b108.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b109 : List (List W) := [[wire92, wire299, wire52, wire115, wire153], [wire237, wire12, wire52, wire118, wire153], [wire248, wire12, wire52, wire57, wire153], [wire12, wire206, wire226, wire78, wire115], [wire12, wire275, wire115, wire124, wire153], [wire215, wire52, wire115, wire153], [wire52, wire99, wire115, wire153, wire172]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok109 : b109.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b110 : List (List W) := [[wire36, wire12, wire201, wire52, wire153], [wire234, wire12, wire52, wire104, wire153], [wire243, wire12, wire52, wire112, wire153], [wire304, wire52, wire99, wire115, wire153], [wire7, wire308, wire52, wire115, wire153], [wire12, wire203, wire52, wire104, wire153], [wire12, wire203, wire52, wire153, wire180], [wire12, wire206, wire76, wire115, wire153], [wire12, wire207, wire76, wire115, wire153], [wire12, wire52, wire109, wire153, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok110 : b110.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b111 : List (List W) := [[wire252, wire9, wire52, wire115, wire153], [wire0, wire7, wire52, wire115, wire153], [wire208, wire12, wire35, wire115, wire153], [wire238, wire12, wire46, wire115, wire153], [wire12, wire226, wire52, wire115, wire159], [wire12, wire231, wire52, wire153, wire194], [wire12, wire258, wire52, wire115, wire156], [wire12, wire266, wire115, wire136, wire153], [wire12, 5374248270686224704, wire52, wire115, wire153], [wire12, 7262497667740197104, wire52, wire115, wire153], [wire12, 7407747621611237624, wire52, wire115, wire153], [wire12, wire52, wire83, wire115, wire153], [wire12, wire52, wire115, wire124, wire153], [wire12, wire52, wire115, wire153, 16558494682051604664], [wire12, wire52, wire115, wire153, 17575244354013418602], [wire12, wire115, wire136, wire153, wire188]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok111 : b111.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b112 : List (List W) := [[wire208, wire12, wire52, wire115, wire153], [wire238, wire12, wire203, wire115, wire190], [wire245, wire70, wire52, wire115, wire153], [wire247, wire12, wire52, wire115, wire153], [wire303, wire12, wire52, wire115, wire153], [wire6, wire12, wire294, wire52, wire115], [wire12, 2614499160021356712, wire52, wire115, wire153], [wire12, wire307, wire39, wire52, wire153], [wire12, wire307, wire52, wire115, wire153], [wire12, wire31, wire52, wire57, wire153], [wire12, 11038996451215786464, wire52, wire115, wire153], [wire12, wire42, wire52, wire115, wire153], [wire12, wire42, wire52, wire147, wire153], [wire12, wire52, 13943995520231572802, wire115, wire153], [wire12, wire55, wire112, wire115, wire153], [wire12, wire60, wire115, wire149, wire153], [wire12, wire109, wire115, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok112 : b112.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b113 : List (List W) := [[wire0, wire12, wire52, wire115, wire148], [wire73, wire6, wire55, wire115, wire153], [wire73, wire12, wire55, wire115, wire164], [wire87, wire12, wire115, wire136, wire153], [wire92, wire12, wire19, wire115, wire153], [wire243, wire12, wire41, wire52, wire153], [580999811281650048, wire12, wire52, wire115, wire153], [wire1, wire12, wire52, wire115, wire153], [wire2, wire52, wire115, wire147, wire153], [wire12, wire71, wire284, wire115, wire153], [wire12, wire201, wire206, wire52, wire153], [wire12, wire201, wire31, wire62, wire153], [wire12, wire203, wire221, wire115, wire153], [wire12, wire203, wire60, wire115, wire153], [wire12, wire203, wire115, wire136, wire153], [wire12, wire226, wire52, wire81, wire115], [wire12, 4357498598396614828, wire52, wire115, wire153], [wire12, wire265, wire19, wire115, wire153], [wire12, wire284, wire52, wire115, wire153], [wire12, wire20, wire115, wire136, wire153], [wire12, wire26, wire115, wire153, wire184], [wire12, wire52, wire78, wire115, wire157], [wire12, wire52, 14089245472757809472, wire115, wire153], [wire12, wire52, wire109, wire153, wire194], [wire12, wire52, wire112, wire118, wire153], [wire12, wire52, wire115, wire125, wire153], [wire12, wire52, wire115, 16122744817026043334, wire153], [wire12, wire52, wire115, wire153, 17429994400142378082]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok113 : b113.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b114 : List (List W) := [[wire73, wire6, wire52, wire118, wire153], [wire73, wire7, wire52, wire115, wire153], [wire73, wire12, wire52, wire118, wire164], [wire143, wire243, wire12, wire52, wire153], [wire238, wire12, wire201, wire19, wire153], [wire288, wire299, wire68, wire115, wire153], [wire297, wire12, wire67, wire115, wire153], [wire12, wire201, wire31, wire52, wire178], [wire12, wire203, wire14, wire115, wire153], [wire12, wire206, wire19, wire115, wire153], [wire12, wire285, wire115, wire153, wire184], [wire12, wire308, wire52, wire115, wire173], [wire12, wire308, wire115, wire153, wire190], [wire12, wire19, wire31, wire136, wire153], [wire12, wire52, wire112, wire136, wire153], [wire12, wire52, wire140, wire153, wire156]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok114 : b114.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b115 : List (List W) := [[wire230, wire12, wire52, wire115, wire157], [wire301, wire12, wire52, wire115, wire153], [wire6, wire12, wire52, wire104, wire153], [wire6, wire12, wire52, wire153, wire180], [wire12, wire201, wire226, wire52, wire78], [wire12, wire201, wire226, wire52, wire115], [wire12, wire201, wire253, wire52, wire115], [wire12, wire206, wire115, wire145, wire153], [wire12, wire275, wire46, wire115, wire153], [wire12, wire277, wire52, wire181], [wire12, wire283, wire52, wire115, wire153], [wire12, wire314, wire31, wire115, wire153], [wire12, wire40, wire52, wire153], [wire12, wire52, wire99, wire107, wire153], [wire12, wire52, wire115, 16122744818639807954, wire153], [wire12, wire52, wire115, wire153, 16558494680429435020]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok115 : b115.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b116 : List (List W) := [[wire73, wire12, wire19, wire115, wire190], [wire73, wire12, wire52, wire115, wire148], [wire73, wire52, wire115, wire147, wire164], [145249954963693648, wire12, wire52, wire115, wire153], [wire6, wire201, wire52, wire115, wire147], [wire12, wire70, wire52, wire115, wire153], [wire12, wire201, wire52, wire76, wire153], [wire12, wire203, wire275, wire115, wire190], [wire12, wire206, wire78, wire153, wire184], [wire12, wire206, wire115, wire153, wire184], [wire12, wire34, wire115, wire153, wire194], [wire12, wire49, wire115, wire153, wire190], [wire12, wire52, 11329496358663691662, wire115, wire153], [wire12, wire52, wire98, wire115, wire153], [wire12, wire52, wire115, 15832244913057818098, wire153], [wire12, wire52, wire115, 16267994774301118600, wire153], [wire12, wire52, wire115, wire164, wire173], [wire12, wire52, wire130, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok116 : b116.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b117 : List (List W) := [[wire238, wire6, wire12, wire115, wire190], [wire12, wire165, wire314, wire115, wire153], [wire12, wire221, wire41, wire52, wire153], [wire12, 4793248459816420834, wire52, wire115, wire153], [wire12, 6971997761040339048, wire52, wire115, wire153], [wire12, 9295997013378449888, wire52, wire115, wire153], [wire12, 9876996825609867656, wire52, wire115, wire153], [wire12, 10022246778421875144, wire52, wire115, wire153], [wire12, wire16, wire52, wire115, wire153], [wire12, wire25, wire52, wire115, wire153], [wire12, wire41, wire52, wire136, wire153], [wire12, wire46, wire52, wire115, wire153], [wire12, wire52, wire78, wire129, wire153], [wire12, wire52, wire115, 15977494863676114306, wire153], [wire12, wire52, wire115, wire129, wire153], [wire12, wire52, wire115, wire153, wire187], [wire12, wire52, wire129, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok117 : b117.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b118 : List (List W) := [[wire73, wire12, wire52, wire115, wire173], [wire143, wire12, wire52, wire136, wire153], [wire208, wire12, wire52, wire140, wire153], [wire87, wire12, wire231, wire52, wire153], [wire87, wire12, wire52, wire115, wire156], [wire90, wire12, wire55, wire115, wire153], [wire248, wire12, wire52, wire153, wire190], [wire299, wire12, wire20, wire115, wire153], [wire6, wire12, wire60, wire115, wire153], [wire12, wire203, wire52, wire115, wire190], [wire12, wire219, wire115, wire136, wire153], [wire12, wire226, wire277, wire52, wire115], [wire12, wire262, wire99, wire136, wire153], [wire12, wire306, wire52, wire115, wire178], [wire12, wire312, wire68, wire115, wire190], [wire12, wire20, wire52, wire115, wire190], [wire12, wire52, wire115, wire171, wire190], [wire25, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok118 : b118.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b119 : List (List W) := [[wire296, wire12, wire115, wire124, wire153], [wire238, wire12, wire262, wire153, wire184], [wire243, wire12, wire52, wire110, wire153], [wire245, wire12, wire52, wire99, wire153], [wire288, wire12, wire52, wire112, wire153], [wire299, wire12, wire52, wire112, wire153], [wire2, wire52, wire115, wire140, wire153], [wire7, wire52, wire99, wire115, wire153], [wire12, wire203, wire136, wire140, wire153], [wire12, wire206, wire258, wire115, wire153], [wire12, wire115, wire124, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok119 : b119.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b120 : List (List W) := [[wire208, wire12, wire52, wire115, wire152], [wire87, wire12, wire52, wire109, wire153], [wire92, wire11, wire52, wire115, wire153], [wire12, wire212, wire115, wire136, wire190], [wire12, wire218, wire52, wire115, wire198], [wire12, wire232, wire52, wire99, wire153], [wire12, wire273, wire52, wire153, wire180], [wire12, wire279, wire52, wire153, wire184], [wire12, wire39, wire68, wire153, wire190], [wire12, wire52, wire68, wire115, wire173], [wire12, wire68, wire115, wire153, wire190], [wire12, wire115, wire142, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok120 : b120.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b121 : List (List W) := [[wire73, wire12, wire115, wire124, wire153], [wire92, wire299, wire68, wire115, wire153], [wire238, wire243, wire292, wire52, wire153], [wire238, wire12, wire202, wire52, wire153], [wire3, wire52, wire115, wire136, wire153], [wire6, wire12, wire275, wire115, wire190], [wire12, wire201, wire52, wire104, wire153], [wire12, wire201, wire52, wire145, wire153], [wire12, wire201, wire52, wire153, wire180], [wire12, wire212, wire52, wire115, wire147], [wire12, wire233, wire52, wire153], [wire12, wire31, wire52, wire153, wire156], [wire12, wire54, wire78, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok121 : b121.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b122 : List (List W) := [[wire73, wire52, wire115, wire140, wire164], [wire208, wire248, wire12, wire52, wire153], [wire241, wire12, wire52, wire118, wire153], [wire288, wire12, wire41, wire52, wire153], [wire290, wire12, wire52, wire99, wire153], [wire299, wire12, wire41, wire52, wire153], [1016749671776903408, wire12, wire52, wire115, wire153], [wire12, wire200, wire52, wire115, wire153], [wire12, 6536247897611732290, wire52, wire115, wire153], [wire12, wire277, wire115, wire190], [wire12, wire52, wire115, wire153, 18156244166337291634], [wire12, wire52, wire115, wire163]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok122 : b122.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b123 : List (List W) := [[wire36, wire12, wire203, wire115, wire153], [wire143, wire288, wire12, wire52, wire153], [wire143, wire12, wire267, wire52, wire153], [wire238, wire243, wire12, wire57, wire153], [wire6, wire12, wire52, wire115, wire190], [wire12, wire88, wire27, wire115, wire153], [wire12, wire203, wire34, wire115, wire153], [wire12, wire275, wire52, wire80, wire115], [wire12, 9295997013353234816, wire52, wire115, wire153], [wire12, wire17, wire52, wire115, wire173], [wire12, wire19, wire52, wire115, wire146], [wire12, wire27, wire115, wire153, wire161], [wire12, wire48, wire115, wire153, wire184], [wire12, wire52, 13943995519945801984, wire115, wire153], [wire12, wire52, wire99, wire115, wire173], [wire12, wire52, wire99, wire131, wire153], [wire12, wire52, wire110, wire136, wire153], [wire12, wire52, wire115, wire153, 16267994774805420044], [wire12, wire52, wire129, wire140, wire153], [wire12, wire68, wire115, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok123 : b123.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b124 : List (List W) := [[wire143, wire15, wire52, wire115, wire153], [wire208, wire12, wire68, wire115, wire153], [wire85, wire12, wire52, wire104, wire153], [wire92, wire19, wire52, wire115, wire153], [wire240, wire12, wire52, wire112, wire153], [wire241, wire12, wire52, wire115, wire150], [wire303, wire12, wire68, wire115, wire153], [871499718922870800, wire12, wire52, wire115, wire153], [wire8, wire12, wire206, wire115, wire153], [wire12, wire201, wire60, wire115, wire153], [wire12, wire204, wire115, wire136, wire153], [wire12, wire262, wire52, wire104, wire153], [wire12, wire262, wire52, wire153, wire180], [wire12, wire273, wire52, wire153, wire179], [wire12, 10457996639976161536, wire52, wire115, wire153], [wire12, wire52, 15105995146871309570, wire115, wire153], [wire12, wire52, 15105995147879912458, wire115, wire153], [wire12, wire52, wire107, wire115, wire153], [wire19, wire68, wire115, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok124 : b124.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b125 : List (List W) := [[wire208, wire12, wire31, wire52, wire153], [wire92, wire12, wire20, wire115, wire153], [wire94, wire12, wire52, wire115, wire190], [wire243, wire219, wire52, wire115, wire153], [726249766211723600, wire12, wire52, wire115, wire153], [wire292, wire12, wire27, wire115, wire153], [wire12, wire250, wire52, wire115, wire153], [wire12, 5664748178630026322, wire52, wire115, wire153], [wire12, wire277, wire19, wire115, wire136], [wire12, wire284, wire68, wire115, wire153], [wire12, wire52, 11474746311694229776, wire115, wire153], [wire12, wire52, wire115, 16122744818522137618, wire153], [wire12, wire52, wire115, wire146, wire153], [wire12, wire52, wire115, wire153, wire181], [wire52, wire107, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok125 : b125.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b126 : List (List W) := [[wire73, wire12, wire275, wire52, wire180], [wire87, wire238, wire12, wire201, wire153], [wire92, wire12, wire52, wire112, wire153], [wire238, wire12, wire201, wire203, wire153], [wire238, wire12, wire218, wire115, wire153], [wire238, wire12, wire270, wire115, wire153], [wire243, wire9, wire52, wire115, wire153], [wire12, wire70, wire52, wire115, wire171], [wire12, wire201, wire52, wire121, wire153], [wire12, wire203, wire206, wire115, wire153], [wire12, wire226, wire55, wire115, wire153], [wire12, wire17, wire52, wire120, wire153], [wire12, wire19, wire115, wire153, wire194], [wire12, wire52, wire99, wire120, wire153], [wire12, wire99, wire115, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok126 : b126.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b127 : List (List W) := [[wire85, wire12, wire60, wire115, wire153], [wire94, wire243, wire52, wire115, wire153], [wire238, wire12, wire260, wire115, wire153], [wire238, wire12, wire39, wire153], [wire243, wire12, wire52, wire100, wire153], [wire256, wire288, wire52, wire115, wire153], [wire256, wire299, wire52, wire115, wire153], [wire271, wire12, wire52, wire129, wire153], [wire288, wire8, wire52, wire115, wire153], [wire288, wire60, wire115, wire140, wire153], [wire292, wire52, wire115, wire140, wire153], [wire297, wire12, wire52, wire129, wire153], [wire301, wire12, wire68, wire115, wire153], [wire303, wire12, wire17, wire115, wire153], [wire12, wire226, wire52, wire118, wire153], [wire12, wire262, wire60, wire115, wire153], [wire12, wire262, wire115, wire136, wire153], [wire12, wire310, wire52, wire115, wire145], [wire12, wire19, wire115, wire121, wire153], [wire12, wire52, wire81, wire115, wire190], [wire52, wire115, wire140, wire153, wire170]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok127 : b127.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b128 : List (List W) := [[117670336, wire12, wire52, wire115, wire153], [wire245, wire12, wire52, wire115, wire153], [wire288, wire12, wire52, wire110, wire153], [wire301, wire68, wire115, wire153], [wire6, wire12, wire284, wire52, wire115], [wire7, wire52, wire115, wire147, wire153], [wire12, wire262, wire14, wire115, wire153], [wire12, wire283, wire31, wire52, wire153], [wire12, wire310, wire39, wire52, wire153], [wire12, wire310, wire52, wire115, wire153], [wire12, 9586496922179563960, wire52, wire115, wire153], [wire12, 11184246405330572682, wire52, wire115, wire153], [wire12, wire52, 15105995148535504334, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok128 : b128.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b129 : List (List W) := [[wire73, wire12, wire52, wire112, wire190], [wire73, wire12, wire55, wire115, wire147], [wire85, wire12, wire52, wire121, wire153], [wire92, wire12, wire41, wire52, wire153], [wire238, wire12, wire203, wire262, wire153], [wire299, wire19, wire68, wire115, wire153], [1016749671827333552, wire12, wire52, wire115, wire153], [wire12, wire201, wire231, wire52, wire153], [wire12, wire201, wire52, wire115, wire156], [wire12, wire226, wire52, wire115, wire150], [wire12, wire232, wire52, wire115, wire153], [wire12, wire262, wire52, wire121, wire153], [wire12, 5955248086363702338, wire52, wire115, wire153], [wire12, 10167496730124419456, wire52, wire115, wire153], [wire12, wire25, wire68, wire115, wire153], [wire12, wire46, wire68, wire115, wire153], [wire12, wire46, wire115, wire142, wire153], [wire12, wire52, 11474746312828908024, wire115, wire153], [wire12, wire52, wire66, wire115, wire153], [wire12, wire52, wire115, 15832244913015792978, wire153], [wire12, wire52, wire115, 16122744819724056058, wire153], [wire12, wire52, wire115, wire153, wire162], [wire12, wire68, wire115, wire129, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok129 : b129.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b130 : List (List W) := [[wire73, wire12, wire52, wire118, wire147], [wire248, wire12, wire68, wire153, wire190], [wire299, wire12, wire277, wire19, wire115], [wire12, wire203, wire52, wire128, wire153], [wire12, wire203, wire68, wire115, wire190], [wire12, wire231, wire19, wire115, wire153], [wire12, wire31, wire52, wire129, wire153], [wire12, wire52, wire76, wire112, wire153], [wire12, wire52, wire76, wire153, wire183], [wire12, wire52, wire107, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok130 : b130.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b131 : List (List W) := [[wire243, wire52, wire102, wire115, wire153], [580999811306865120, wire12, wire52, wire115, wire153], [wire290, wire12, wire52, wire115, wire153], [726249764328998210, wire12, wire52, wire115, wire153], [wire6, wire12, wire206, wire115, wire153], [wire10, wire310, wire52, wire115, wire153], [wire12, wire201, wire52, wire109, wire153], [wire12, wire205, wire115, wire140, wire153], [wire12, wire206, wire220, wire115, wire153], [wire12, 2323999254447771880, wire52, wire115, wire153], [wire12, wire285, wire115, wire153, wire196], [wire12, wire19, wire115, wire153, wire188], [wire12, wire52, 13653495613867915708, wire115, wire153], [wire12, wire52, wire100, wire136, wire153], [wire12, wire52, wire115, wire153, wire167]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok131 : b131.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b132 : List (List W) := [[wire92, wire12, wire52, wire114, wire153], [wire238, wire243, wire12, wire153, wire190], [wire243, wire288, wire27, wire115, wire153], [wire12, wire218, wire39, wire52, wire153], [wire12, wire218, wire52, wire115, wire153], [wire12, wire231, wire262, wire52, wire153], [wire12, wire270, wire52, wire115, wire153], [wire12, wire277, wire52, wire115, wire190], [wire12, wire278, wire39, wire52, wire153], [wire12, wire278, wire52, wire115, wire153], [wire12, wire52, wire78, wire115, wire173], [wire12, wire52, wire108, wire115, wire153], [wire12, wire52, wire115, 15832244912511491534, wire153], [wire12, wire52, wire115, wire131, wire153], [wire12, wire52, wire115, wire147, wire173], [wire12, wire52, wire115, wire153, 16413244727348466762]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok132 : b132.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b133 : List (List W) := [[0, wire12, wire39, wire52, wire153], [0, wire12, wire52, wire115, wire153], [wire234, wire12, wire19, wire115, wire153], [wire302, wire12, wire52, wire115, wire153], [wire11, wire12, wire41, wire52, wire153], [wire12, wire203, wire312, wire115, wire153], [wire12, wire203, wire19, wire115, wire153], [wire12, wire226, wire27, wire115, wire153], [wire12, wire260, wire39, wire52, wire153], [wire12, wire260, wire52, wire115, wire153], [wire12, wire260, wire115, wire126, wire153], [wire12, wire262, wire266, wire52, wire153], [wire12, wire262, wire136, wire140, wire153], [wire12, wire39, wire52, wire153], [wire12, wire52, wire80, wire115, wire164], [wire12, wire52, wire115, wire153], [wire12, wire52, wire115, wire153, wire193], [wire260, wire270, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok133 : b133.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b134 : List (List W) := [[wire37, wire12, wire52, wire115, wire153], [wire208, wire248, wire12, wire68, wire153], [290499905590394880, wire12, wire52, wire115, wire153], [wire245, wire12, wire52, wire140, wire153], [wire299, wire219, wire52, wire115, wire153], [wire301, wire52, wire115, wire153, wire164], [871499717309106180, wire12, wire52, wire115, wire153], [wire12, 1888249390968734978, wire52, wire115, wire153], [wire12, wire203, wire115, wire145, wire153], [wire12, wire203, wire115, wire153, wire180], [wire12, 2033499343999273092, wire52, wire115, wire153], [wire12, wire262, wire52, wire109, wire153], [wire12, wire295, wire52, wire115, wire153], [wire12, wire19, wire52, wire112, wire153], [wire12, 10457996641589926156, wire52, wire115, wire153], [wire12, wire52, 11619996267767386600, wire115, wire153], [wire12, wire52, wire115, wire153, 16267994774662534634], [wire308, wire16, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok134 : b134.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b135 : List (List W) := [[wire0, wire16, wire52, wire115, wire153], [wire238, wire286, wire12, wire52, wire153], [wire6, wire12, wire52, wire128, wire153], [wire6, wire12, wire68, wire115, wire190], [wire10, wire12, wire52, wire115, wire153], [wire12, 2323999254926858252, wire52, wire115, wire153], [wire12, wire232, wire52, wire140, wire153], [wire12, 6826747805395838450, wire52, wire115, wire153], [wire12, wire293, wire52, wire115, wire153], [wire12, wire52, 11474746312290986484, wire115, wire153], [wire12, wire52, wire115, wire120, wire153], [wire12, wire52, wire115, 16122744819186134518, wire153], [wire12, wire52, wire115, wire153, 18301494120510913020], [wire12, wire52, wire153, wire180, wire195], [wire12, wire78, wire115, wire124, wire153], [wire12, wire78, wire115, wire124, wire184], [wire12, wire115, wire124, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok135 : b135.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b136 : List (List W) := [[wire92, wire19, wire68, wire115, wire153], [wire94, wire299, wire52, wire115, wire153], [wire238, wire12, wire35, wire115, wire153], [wire238, wire12, wire136, wire153, wire190], [wire288, wire12, wire52, wire100, wire153], [wire2, wire12, wire60, wire115, wire153], [wire10, wire52, wire115, wire153], [wire12, wire203, wire275, wire310, wire115], [wire12, wire249, wire52, wire153, wire184], [wire12, wire268, wire115, wire136, wire153], [wire12, wire310, wire49, wire115, wire153], [wire12, wire52, wire112, wire153, wire184], [wire12, wire52, wire129, wire148, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok136 : b136.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b137 : List (List W) := [[8405024, wire12, wire52, wire115, wire153], [wire92, wire12, wire277, wire19, wire115], [290499906699858056, wire12, wire52, wire115, wire153], [wire238, wire12, wire71, wire115, wire153], [wire238, wire12, wire39, wire52, wire153], [wire238, wire12, wire52, wire115, wire153], [580999811180789760, wire12, wire52, wire115, wire153], [wire290, wire12, wire52, wire140, wire153], [wire12, wire15, wire115, wire153, wire190], [wire12, wire201, wire206, wire78, wire153], [wire12, wire201, wire206, wire115, wire153], [wire12, 2178749299307572726, wire52, wire115, wire153], [wire12, 3195498971269386664, wire52, wire115, wire153], [wire12, 9586496920490154124, wire52, wire115, wire153], [wire12, wire19, wire41, wire52, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok137 : b137.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b138 : List (List W) := [[wire73, wire16, wire52, wire115, wire153], [1176703368, wire12, wire52, wire115, wire153], [wire248, wire12, wire310, wire52, wire153], [wire290, wire52, wire140, wire153], [wire301, wire52, wire68, wire115, wire153], [wire8, wire52, wire76, wire115, wire153], [wire12, 2033499346159364276, wire52, wire115, wire153], [wire12, wire213, wire52, wire115, wire153], [wire12, wire216, wire226, wire52, wire115], [wire12, 9295997014966999436, wire52, wire115, wire153], [wire12, wire41, wire52, wire153, wire180], [wire12, wire52, wire115, wire140, wire173], [wire12, wire52, wire115, wire141, wire153], [wire12, wire52, wire115, wire153, 18010994212474656138], [wire12, wire52, wire131, wire140, wire153], [wire12, wire67, wire115, wire136, wire153], [wire12, wire115, wire136, wire153, wire178]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok138 : b138.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b139 : List (List W) := [[wire257, wire31, wire52, wire115, wire153], [wire288, wire12, wire28, wire115, wire153], [wire304, wire12, wire52, wire104, wire153], [wire12, wire203, wire52, wire115, wire162], [wire12, wire228, wire52, wire153, wire184], [wire12, wire233, wire52, wire153, wire164], [wire12, wire275, wire312, wire52, wire115], [wire12, wire277, wire40, wire52], [wire12, wire306, wire52, wire153, wire184], [wire12, wire41, wire52, wire153, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok139 : b139.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b140 : List (List W) := [[wire143, wire12, wire52, wire153, wire184], [wire93, wire12, wire206, wire115, wire153], [wire94, wire12, wire19, wire115, wire153], [wire238, wire10, wire52, wire115, wire153], [wire238, wire12, wire201, wire262, wire153], [wire256, wire288, wire31, wire52, wire153], [wire297, wire12, wire52, wire115, wire148], [wire6, wire52, wire115, wire153, wire163], [wire12, wire206, wire262, wire115, wire153], [wire12, wire226, wire52, wire115, wire158], [wire12, wire261, wire55, wire115, wire153], [wire12, wire262, wire31, wire136, wire153], [wire12, wire275, wire310, wire41, wire52], [wire12, wire47, wire52, wire153, wire184], [wire12, wire48, wire115, wire153, wire196], [wire12, wire52, wire115, wire163, wire164], [wire12, wire55, wire115, wire153, wire190], [wire25, wire52, wire68, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok140 : b140.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b141 : List (List W) := [[0, wire12, wire49, wire115, wire153], [wire73, wire12, wire52, wire115, wire198], [wire236, wire12, wire52, wire115, wire145], [wire238, wire288, wire12, wire153, wire190], [wire245, wire12, wire31, wire52, wire153], [wire257, wire165, wire52, wire115, wire153], [wire301, wire52, wire99, wire115, wire153], [wire12, wire201, wire279, wire52, wire153], [wire12, wire275, wire39, wire52, wire153], [wire12, wire275, wire52, wire115, wire153], [wire12, wire280, wire52, wire115], [wire12, 8860247150865990754, wire52, wire115, wire153], [wire12, wire49, wire115, wire153], [wire12, wire52, wire56, wire153], [wire12, wire52, 14960745191680680272, wire115, wire153], [wire12, wire52, wire115, 16122744817563964874, wire153], [wire12, wire52, wire115, wire135, wire153], [wire12, wire52, wire115, 16267994774275903528, wire153], [wire12, wire52, wire115, wire152], [wire12, wire52, wire115, wire153, 16413244729239597176], [wire12, wire52, wire115, wire154], [wire12, wire52, wire118, wire153, wire190], [wire12, wire52, wire120, wire140, wire153], [wire12, wire68, wire115, wire153, wire162], [wire12, wire115, wire124, wire140, wire153], [wire12, wire115, wire136, wire153, wire172], [wire52, wire102, wire136, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok141 : b141.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b142 : List (List W) := [[58835168, wire12, wire52, wire115, wire153], [wire73, wire12, wire52, wire115, wire163], [145249953080968258, wire12, wire52, wire115, wire153], [wire92, wire9, wire52, wire115, wire153], [wire236, wire12, wire52, wire115, wire153], [wire243, wire303, wire12, wire52, wire153], [wire248, wire12, wire218, wire52, wire153], [wire248, wire12, wire115, wire153, wire190], [wire256, wire19, wire52, wire115, wire153], [wire297, wire12, wire52, wire115, wire173], [wire12, wire202, wire52, wire99, wire153], [wire12, wire221, wire47, wire115, wire153], [wire12, wire232, wire31, wire52, wire153], [wire12, wire258, wire41, wire52, wire153], [wire12, wire272, wire306, wire52, wire153], [wire12, wire30, wire52, wire115, wire153], [wire12, wire35, wire52, wire115, wire153], [wire12, wire39, wire52, wire153, wire182], [wire12, wire47, wire115, wire136, wire153], [wire12, wire52, 11329496360546417052, wire115, wire153], [wire12, wire52, wire95, wire153, wire184], [wire12, wire52, wire115, wire153, wire182], [wire12, wire60, wire115, wire153, wire161], [wire12, wire62, wire115, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok142 : b142.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b143 : List (List W) := [[0, wire248, wire12, wire52, wire153], [1201918440, wire12, wire52, wire115, wire153], [wire243, wire2, wire52, wire115, wire153], [wire248, wire12, wire260, wire52, wire153], [wire248, wire12, wire52, wire153], [wire299, wire12, wire67, wire115, wire153], [wire3, wire52, wire115, wire153, wire184], [wire12, wire71, wire52, wire115, wire153], [wire12, wire226, wire253, wire52, wire115], [wire12, wire229, wire52, wire115, wire173], [wire12, wire233, wire52, wire68, wire153], [wire12, 7117247712759693408, wire52, wire115, wire153], [wire12, wire282, wire115, wire153, wire190], [wire12, wire305, wire115, wire153, wire190], [wire12, 10457996640984764424, wire52, wire115, wire153], [wire12, wire52, wire115, wire126, wire153], [wire12, wire52, wire115, wire153, 17284744443959955944], [wire12, wire115, wire125, wire140, wire153], [wire16, wire52, wire99, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok143 : b143.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b144 : List (List W) := [[wire73, wire6, wire52, wire115, wire190], [wire37, wire248, wire12, wire52, wire153], [wire290, wire12, wire31, wire52, wire153], [wire6, wire12, wire52, wire115, wire162], [wire12, wire204, wire19, wire115, wire153], [wire12, wire52, wire115, wire151, wire153], [wire12, wire52, wire115, wire153, 17139494491139543432], [wire12, wire52, wire115, wire153, 18010994212768831980], [wire12, wire68, wire115, wire131, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok144 : b144.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b145 : List (List W) := [[wire238, wire12, wire49, wire115, wire153], [wire238, wire12, wire52, wire115, wire154], [wire12, wire203, wire20, wire115, wire153], [wire12, wire310, wire52, wire115, wire159], [wire12, wire31, wire52, wire115, wire173], [wire12, wire31, wire52, wire131, wire153], [wire12, wire52, wire110, wire153, wire184], [wire12, wire61, wire115, wire153, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok145 : b145.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b146 : List (List W) := [[wire73, wire243, wire52, wire115, wire164], [wire73, wire250, wire52, wire115, wire153], [wire303, wire12, wire52, wire136, wire153], [wire3, wire52, wire115, wire153, wire194], [wire12, wire203, wire52, wire112, wire153], [wire12, wire228, wire52, wire115, wire190], [wire12, wire96, wire115, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok146 : b146.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b147 : List (List W) := [[wire92, wire52, wire102, wire115, wire153], [wire238, wire248, wire12, wire52, wire153], [wire238, wire12, wire212, wire52, wire153], [wire238, wire12, wire52, wire62, wire153], [wire243, wire12, wire46, wire52, wire153], [wire243, wire12, wire52, wire129, wire153], [wire245, wire52, wire115, wire153, wire164], [wire301, wire12, wire55, wire115, wire153], [wire12, wire165, wire52, wire131, wire153], [wire12, wire203, wire275, wire41, wire153], [wire12, wire279, wire310, wire52, wire115], [wire12, wire27, wire115, wire153, wire190], [wire68, wire102, wire115, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok147 : b147.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b148 : List (List W) := [[wire92, wire277, wire19, wire52, wire115], [wire238, wire12, wire282, wire52, wire153], [wire12, wire89, wire95, wire115, wire153], [wire12, wire31, wire52, wire120, wire153], [wire12, wire31, wire115, wire124, wire153], [wire12, wire50, wire115, wire153], [wire13, wire226, wire52, wire115, wire153], [wire250, wire52, wire68, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok148 : b148.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b149 : List (List W) := [[16810048, wire12, wire52, wire115, wire153], [wire87, wire12, wire41, wire52, wire153], [wire238, wire12, wire39, wire68, wire153], [wire238, wire12, wire68, wire115, wire153], [wire239, wire12, wire52, wire115, wire153], [wire303, wire12, wire31, wire115, wire153], [wire6, wire12, wire295, wire52, wire115], [wire12, 1888249390918304834, wire52, wire115, wire153], [wire12, wire203, wire41, wire52, wire153], [wire12, wire226, wire52, wire104, wire153], [wire12, wire226, wire52, wire153, wire180], [wire12, 4647998506911958082, wire52, wire115, wire153], [wire12, wire275, wire49, wire115, wire153], [wire12, wire277, wire52, wire115, wire181], [wire12, 9295997013252374528, wire52, wire115, wire153], [wire12, wire308, wire52, wire115, wire153], [wire12, wire312, wire52, wire115, wire164], [wire12, wire21, wire52, wire115, wire153], [wire12, wire40, wire52, wire115, wire153], [wire12, wire52, 11474746313610575262, wire115, wire153], [wire12, wire52, wire80, wire115, wire147], [wire12, wire52, wire115, wire153, 16994244540521247224], [wire219, wire19, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok149 : b149.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b150 : List (List W) := [[wire0, wire12, wire52, wire115, wire153], [wire92, wire12, wire67, wire115, wire153], [290499907330234860, wire12, wire52, wire115, wire153], [wire290, wire52, wire115, wire153, wire164], [wire11, wire273, wire52, wire115, wire153], [wire12, wire226, wire52, wire153, wire184], [wire12, wire253, wire52, wire153, wire184], [wire12, wire284, wire31, wire115, wire153], [wire12, wire30, wire49, wire115, wire153], [wire12, wire52, wire65, wire115, wire153], [wire12, wire52, wire115, wire130, wire153], [wire52, wire99, wire107, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok150 : b150.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b151 : List (List W) := [[wire296, wire12, wire52, wire115, wire153], [wire94, wire19, wire52, wire115, wire153], [wire243, wire288, wire60, wire115, wire153], [wire243, wire292, wire52, wire115, wire153], [wire243, wire52, wire115, wire153, wire170], [wire245, wire52, wire68, wire115, wire153], [wire248, wire12, wire275, wire52, wire153], [wire288, wire303, wire12, wire52, wire153], [wire6, wire12, wire52, wire112, wire153], [wire12, wire202, wire52, wire78, wire153], [wire12, wire202, wire52, wire115, wire153], [wire12, wire203, wire275, wire52, wire115], [wire12, wire203, wire313, wire115, wire153], [wire12, wire223, wire52, wire115, wire153], [wire12, wire275, wire20, wire52, wire115], [wire12, wire275, wire52, wire115, wire171], [wire12, 9295997014395457800, wire52, wire115, wire153], [wire12, 10457996641085624712, wire52, wire115, wire153], [wire12, wire19, wire115, wire173, wire190], [wire12, wire39, wire52, wire153, wire164], [wire12, wire46, wire52, wire136, wire153], [wire12, wire49, wire52, wire115, wire153], [wire12, wire52, wire69, wire115, wire153], [wire12, wire52, 15105995147980772746, wire115, wire153], [wire12, wire52, 15686994957984859138, wire115, wire153], [wire12, wire52, wire115, wire153, wire164], [wire12, wire52, wire129, wire136, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok151 : b151.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b152 : List (List W) := [[wire73, wire12, wire52, wire115, wire145], [wire36, wire12, wire47, wire115, wire153], [wire238, wire12, wire17, wire115, wire153], [wire12, wire216, wire52, wire115, wire190], [wire12, wire218, wire273, wire52, wire115], [wire12, wire226, wire60, wire115, wire153], [wire12, wire277, wire310, wire52, wire115], [wire12, wire52, wire79, wire129, wire153], [wire16, wire52, wire115, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok152 : b152.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b153 : List (List W) := [[wire73, wire12, wire39, wire52, wire153], [wire73, wire12, wire52, wire115, wire153], [726249764093657536, wire12, wire52, wire115, wire153], [871499716838424832, wire12, wire52, wire115, wire153], [wire2, wire52, wire136, wire140, wire153], [wire12, wire72, wire52, wire115, wire153], [wire12, wire226, wire272, wire52, wire153], [wire12, wire273, wire115, wire153, wire188], [wire12, 9295997014437482920, wire52, wire115, wire153], [wire12, 11329496357318887812, wire52, wire115, wire153], [wire12, wire52, wire100, wire153, wire184], [wire12, wire153, wire180, wire190], [wire70, wire217, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok153 : b153.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b154 : List (List W) := [[wire143, wire12, wire265, wire115, wire153], [2151686160, wire12, wire52, wire115, wire153], [wire91, wire12, wire115, wire124, wire153], [wire236, wire12, wire68, wire115, wire153], [wire243, wire12, wire52, wire107, wire153], [wire245, wire52, wire99, wire115, wire153], [580999811264840000, wire12, wire52, wire115, wire153], [1016749669667242368, wire12, wire52, wire115, wire153], [wire6, wire12, wire41, wire52, wire153], [wire12, wire70, wire228, wire52, wire115], [wire12, 1888249393053180946, wire52, wire115, wire153], [wire12, wire203, wire81, wire115, wire153], [wire12, wire203, wire115, wire119, wire153], [wire12, wire206, wire306, wire115, wire153], [wire12, wire258, wire52, wire69, wire115], [wire12, 11329496356747346176, wire52, wire115, wire153], [wire12, wire52, wire63, wire115, wire153], [wire12, wire52, 14524995331143401792, wire115, wire153], [wire12, wire52, 15105995146930144738, wire115, wire153], [wire12, wire52, wire115, wire153, 17429994401487181932]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok154 : b154.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b155 : List (List W) := [[wire73, wire295, wire52, wire115, wire153], [wire298, wire12, wire206, wire115, wire153], [wire299, wire262, wire68, wire115, wire153], [wire12, wire203, wire273, wire115, wire153], [wire12, wire212, wire221, wire52, wire115], [wire12, wire224, wire52, wire80, wire115], [wire12, wire233, wire52, wire115, wire153], [wire12, wire39, wire52, wire68, wire153], [wire12, wire39, wire52, wire142, wire153], [wire12, wire52, wire68, wire115, wire153], [wire12, wire52, wire115, wire142, wire153], [wire12, wire52, wire115, 16267994774326333672, wire153], [wire12, wire52, wire115, wire153, 17139494491702680044], [wire12, wire52, wire115, wire153, 18010994212726806860], [wire12, wire68, wire115, wire126, wire153], [wire270, wire52, wire68, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok155 : b155.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b156 : List (List W) := [[wire73, wire11, wire275, wire52, wire115], [wire286, wire12, wire52, wire99, wire153], [wire288, wire12, wire46, wire52, wire153], [wire288, wire12, wire52, wire129, wire153], [wire299, wire12, wire52, wire129, wire153], [wire2, wire12, wire19, wire115, wire153], [wire6, wire12, wire275, wire52, wire115], [wire7, wire12, wire52, wire115, wire190], [wire12, wire203, wire102, wire115, wire153], [wire12, wire226, wire53, wire115, wire153], [wire12, wire227, wire52, wire104, wire153], [wire12, wire268, wire19, wire115, wire153], [wire12, wire314, wire19, wire115, wire153], [wire12, wire52, wire105, wire153], [wire12, wire52, wire115, wire147, wire163], [wire12, wire115, wire136, wire173], [wire203, wire19, wire68, wire115, wire153], [wire215, wire31, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok156 : b156.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b157 : List (List W) := [[0, wire12, wire277, wire52, wire115], [wire288, wire52, wire115, wire153, wire172], [wire6, wire12, wire38, wire52, wire153], [wire12, wire201, wire52, wire112, wire153], [wire12, wire202, wire224, wire52, wire153], [wire12, wire202, wire52, wire140, wire153], [wire12, wire203, wire277, wire19, wire115], [wire12, wire262, wire266, wire115, wire153], [wire12, wire277, wire52, wire115], [wire12, wire308, wire49, wire115, wire153], [wire12, wire57, wire115, wire136, wire153], [wire12, wire99, wire136, wire153, wire190], [wire295, wire52, wire68, wire115, wire153], [wire52, wire115, wire136, wire153, wire174]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok157 : b157.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b158 : List (List W) := [[wire0, wire12, wire49, wire115, wire153], [wire208, wire12, wire52, wire115, wire155], [2277761520, wire12, wire52, wire115, wire153], [wire94, wire12, wire275, wire52, wire115], [wire238, wire12, wire153, wire184, wire190], [wire288, wire304, wire52, wire115, wire153], [wire12, wire277, wire295, wire52, wire115], [wire12, wire279, wire41, wire52, wire153], [wire12, wire306, wire52, wire119, wire153], [wire12, wire309, wire52, wire115, wire153], [wire12, wire17, wire39, wire52, wire153], [wire12, wire17, wire52, wire115, wire153], [wire12, wire17, wire115, wire126, wire153], [wire12, wire39, wire52, wire99, wire153], [wire12, wire50, wire52, wire115, wire153], [wire12, wire52, wire99, wire115, wire153], [wire12, wire52, wire115, wire153, 16703744634930852344], [wire12, wire52, wire115, wire153, 16994244538327535944], [wire12, wire52, wire115, wire153, 16994244539411784048], [wire12, wire52, wire115, wire153, 18301494118602972558], [wire165, wire215, wire52, wire115, wire153], [wire270, wire52, wire99, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok158 : b158.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b159 : List (List W) := [[wire296, wire12, wire49, wire115, wire153], [wire92, wire2, wire52, wire115, wire153], [wire238, wire248, wire12, wire68, wire153], [wire2, wire68, wire115, wire136, wire153], [wire6, wire12, wire52, wire115, wire151], [wire12, wire203, wire277, wire115, wire153], [wire12, wire273, wire41, wire52, wire153], [wire12, wire277, wire52, wire115, wire120], [wire12, wire49, wire115, wire153, wire164], [wire12, wire52, wire95, wire153, wire196]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok159 : b159.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b160 : List (List W) := [[wire296, wire12, wire52, wire115, wire149], [wire288, wire12, wire54, wire115, wire153], [wire292, wire299, wire52, wire115, wire153], [wire299, wire52, wire115, wire153, wire170], [wire12, wire201, wire228, wire52, wire153], [wire12, wire201, wire306, wire52, wire153], [wire12, wire201, wire41, wire52, wire153], [wire12, wire262, wire52, wire112, wire153], [wire12, wire275, wire52, wire81, wire115], [wire12, wire310, wire55, wire115, wire153], [wire250, wire52, wire115, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok160 : b160.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b161 : List (List W) := [[wire73, wire12, wire49, wire115, wire153], [wire73, wire12, wire52, wire115, wire188], [wire143, wire12, wire201, wire52, wire153], [wire87, wire12, wire52, wire69, wire115], [wire238, wire12, wire277, wire52, wire115], [wire238, wire12, wire39, wire115, wire153], [wire238, wire12, wire60, wire153], [wire238, wire12, wire153, wire190, wire194], [wire245, wire286, wire52, wire115, wire153], [wire248, wire12, wire52, wire153, wire164], [wire299, wire12, wire19, wire104, wire153], [wire12, wire201, wire47, wire52, wire153], [wire12, wire209, wire52, wire129, wire153], [wire12, wire275, wire153, wire180, wire190], [wire12, wire310, wire52, wire118, wire153], [wire12, wire19, wire129, wire153], [wire12, wire52, wire115, wire164, wire171]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok161 : b161.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b162 : List (List W) := [[wire73, wire12, wire275, wire52, wire112], [wire73, wire12, wire52, wire115, wire149], [wire243, wire12, wire52, wire115, wire173], [wire299, wire12, wire57, wire115, wire153], [wire12, wire19, wire47, wire115, wire153], [wire12, wire59, wire115, wire153], [wire52, wire115, wire153, wire172, wire198]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok162 : b162.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b163 : List (List W) := [[wire73, wire248, wire12, wire52, wire153], [wire92, wire12, wire52, wire129, wire153], [wire288, wire12, wire52, wire107, wire153], [wire12, wire201, wire52, wire95, wire153], [wire12, wire205, wire80, wire115, wire153], [wire12, wire262, wire41, wire52, wire153], [wire12, wire305, wire310, wire115, wire153], [wire12, wire310, wire52, wire115, wire150], [wire12, wire310, wire52, wire115, wire178], [wire12, wire310, wire52, wire117, wire153], [wire12, wire49, wire68, wire115, wire153], [wire12, wire52, wire104, wire153, wire190], [wire12, wire52, wire153, wire180, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok163 : b163.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b164 : List (List W) := [[wire143, wire12, wire262, wire52, wire153], [wire143, wire12, wire52, wire115, wire146], [wire90, wire12, wire19, wire115, wire153], [wire92, wire299, wire52, wire104, wire153], [wire92, wire52, wire115, wire153, wire172], [wire290, wire12, wire52, wire118, wire153], [wire292, wire12, wire19, wire115, wire153], [wire12, wire202, wire31, wire52, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok164 : b164.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b165 : List (List W) := [[0, wire12, wire55, wire115, wire153], [wire73, wire12, wire275, wire41, wire52], [wire92, wire304, wire52, wire115, wire153], [wire243, wire12, wire115, wire124, wire153], [wire248, wire12, wire52, wire68, wire153], [wire248, wire12, wire52, wire142, wire153], [wire286, wire12, wire52, wire115, wire153], [726249766152888432, wire12, wire52, wire115, wire153], [wire12, wire201, wire52, wire115, wire151], [wire12, wire206, wire226, wire115, wire153], [wire12, wire226, wire31, wire136, wire153], [wire12, 4793248461858841682, wire52, wire115, wire153], [wire12, wire275, wire277, wire52, wire115], [wire12, wire277, wire49, wire115], [wire12, wire312, wire52, wire115, wire147], [wire12, wire52, wire115, wire153, wire176], [wire12, wire55, wire115, wire153], [wire52, wire107, wire115, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok165 : b165.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b166 : List (List W) := [[0, wire12, wire52, wire118, wire153], [wire296, wire12, wire50, wire115, wire153], [wire238, wire243, wire12, wire35, wire153], [wire6, wire12, wire52, wire115, wire164], [wire6, wire219, wire52, wire115, wire153], [wire12, wire201, wire52, wire110, wire153], [wire12, wire204, wire273, wire115, wire153], [wire12, wire221, wire115, wire153, wire190], [wire12, wire280, wire17, wire52, wire115], [wire12, wire280, wire52, wire99, wire115], [wire12, wire49, wire99, wire115, wire153], [wire12, wire52, wire115, wire136, wire173], [wire12, wire52, wire118, wire153], [wire12, wire60, wire115, wire153, wire190], [wire12, wire115, wire136, wire153, wire156], [wire12, wire115, wire136, wire153, wire190], [wire224, wire250, wire52, wire115, wire153], [wire250, wire52, wire115, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok166 : b166.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b167 : List (List W) := [[wire238, wire243, wire12, wire52, wire153], [wire238, wire12, wire64, wire115, wire153], [wire288, wire7, wire52, wire115, wire153], [wire299, wire7, wire52, wire115, wire153], [wire303, wire12, wire52, wire104, wire153], [wire12, wire71, wire277, wire52, wire115], [wire12, 2323999253313093632, wire52, wire115, wire153], [wire12, 6971997759956090944, wire52, wire115, wire153], [wire12, 6971997760208241666, wire52, wire115, wire153], [wire12, wire310, wire27, wire115, wire153], [wire12, wire310, wire75, wire115, wire153], [wire12, wire14, wire115, wire153, wire190], [wire12, wire39, wire52, wire78, wire153], [wire12, wire39, wire52, wire115, wire153], [wire12, wire39, wire52, wire147, wire153], [wire12, wire52, wire78, wire115, wire153], [wire12, wire52, wire78, wire115, wire184], [wire12, wire52, wire115, wire147, wire153], [wire12, wire52, wire115, wire153, 18156244165168993290], [wire12, wire52, wire116, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok167 : b167.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b168 : List (List W) := [[wire73, wire12, wire50, wire115, wire153], [wire87, wire238, wire12, wire153, wire190], [wire87, wire12, wire314, wire115, wire153], [wire94, wire6, wire52, wire115, wire153], [wire248, wire12, wire52, wire99, wire153], [wire299, wire12, wire68, wire129, wire153], [wire303, wire12, wire52, wire153, wire184], [wire12, wire203, wire314, wire115, wire153], [wire12, wire212, wire52, wire99, wire153], [wire12, wire305, wire115, wire153], [wire12, wire52, wire62, wire99, wire153], [wire12, wire52, wire117, wire153], [wire12, wire115, wire123, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok168 : b168.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b169 : List (List W) := [[wire230, wire12, wire52, wire115, wire153], [wire85, wire12, wire52, wire110, wire153], [wire92, wire12, wire57, wire115, wire153], [290499906161936516, wire12, wire52, wire115, wire153], [wire238, wire292, wire19, wire115, wire153], [wire238, wire12, wire55, wire115, wire153], [wire242, wire12, wire52, wire115, wire153], [wire12, 1016749671987029010, wire52, wire115, wire153], [wire12, 2033499343427731456, wire52, wire115, wire153], [wire12, wire217, wire52, wire115, wire153], [wire12, wire221, wire115, wire124, wire153], [wire12, wire226, wire51, wire115, wire153], [wire12, wire226, wire52, wire119, wire153], [wire12, 3195498971824118252, wire52, wire115, wire153], [wire12, wire262, wire52, wire110, wire153], [wire12, wire282, wire52, wire99, wire153], [wire12, wire19, wire115, wire153, wire158], [wire12, 11329496357218027524, wire52, wire115, wire153], [wire12, wire52, 14815495236767416768, wire115, wire153], [wire12, wire52, wire115, wire153, wire157], [wire12, wire83, wire115, wire136, wire153], [wire12, wire115, wire124, wire136, wire153], [wire295, wire52, wire115, wire147, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok169 : b169.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b170 : List (List W) := [[wire73, wire12, wire52, wire115, wire159], [wire208, wire12, wire60, wire115, wire153], [wire238, wire12, wire52, wire82, wire153], [wire238, wire12, wire52, wire118, wire153], [wire286, wire12, wire52, wire139, wire153], [wire300, wire12, wire115, wire124, wire153], [wire12, wire203, wire67, wire115, wire153], [wire12, wire52, wire81, wire115, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok170 : b170.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b171 : List (List W) := [[wire230, wire295, wire52, wire115, wire153], [wire238, wire12, wire52, wire60, wire153], [wire238, wire12, wire52, wire136, wire153], [wire286, wire12, wire52, wire140, wire153], [wire288, wire12, wire52, wire115, wire173], [wire299, wire12, wire52, wire115, wire173], [wire6, wire12, wire28, wire115, wire153], [wire12, wire201, wire226, wire52, wire153], [wire12, wire201, wire226, wire52, wire184], [wire12, wire201, wire253, wire52, wire153], [wire12, wire267, wire52, wire115, wire173], [wire12, wire283, wire52, wire153, wire184], [wire12, wire19, wire52, wire129, wire153], [wire12, wire52, wire111, wire153, wire190], [wire12, wire52, wire115, wire156, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok171 : b171.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b172 : List (List W) := [[0, wire12, wire27, wire115, wire153], [wire73, wire6, wire52, wire112, wire153], [wire73, wire12, wire279, wire52, wire115], [wire73, wire12, wire52, wire112, wire164], [wire73, wire52, wire115, wire153, wire164], [wire73, wire52, wire115, wire164, wire184], [wire208, wire12, wire52, wire121, wire153], [wire238, wire12, wire282, wire115, wire153], [wire290, wire52, wire115, wire140, wire153], [726249766127673360, wire12, wire52, wire115, wire153], [wire12, wire15, wire52, wire115, wire153], [wire12, wire201, wire52, wire69, wire115], [wire12, wire27, wire115, wire153], [wire12, wire52, wire59, wire115, wire153], [wire12, wire52, 14960745190638457288, wire115, wire153], [wire12, wire52, wire104, wire129, wire153], [wire12, wire52, wire115, wire139, wire153], [wire12, wire136, wire140, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok172 : b172.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b173 : List (List W) := [[wire73, wire12, wire273, wire52, wire115], [wire287, wire12, wire52, wire115, wire153], [wire12, wire224, wire52, wire115, wire153], [wire12, wire275, wire55, wire115, wire153], [wire12, wire277, wire308, wire52, wire115], [wire12, wire277, wire40, wire52, wire115], [wire12, wire39, wire52, wire64, wire153], [wire12, wire39, wire52, wire140, wire153], [wire12, wire46, wire52, wire153, wire184], [wire12, wire52, wire64, wire115, wire153], [wire12, wire52, 13943995521038455112, wire115, wire153], [wire12, wire52, wire115, 15832244911939949898, wire153], [wire12, wire52, wire115, wire140, wire153], [wire12, wire52, wire115, 16267994773191655424, wire153], [wire12, wire52, wire129, wire153, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok173 : b173.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b174 : List (List W) := [[wire0, wire12, wire277, wire52, wire115], [wire143, wire12, wire203, wire115, wire153], [wire238, wire12, wire31, wire115, wire153], [wire286, wire12, wire52, wire115, wire149], [wire288, wire12, wire115, wire124, wire153], [wire288, wire226, wire52, wire140, wire153], [wire299, wire12, wire115, wire124, wire153], [wire12, wire201, wire52, wire100, wire153], [wire12, wire228, wire52, wire112, wire153], [wire12, wire275, wire52, wire118, wire153], [wire12, wire310, wire52, wire115, wire158], [wire12, wire49, wire118, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok174 : b174.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b175 : List (List W) := [[wire252, wire250, wire52, wire115, wire153], [wire236, wire12, wire52, wire82, wire153], [wire292, wire19, wire52, wire115, wire153], [wire12, wire203, wire275, wire78, wire115], [wire12, 2469249208285192304, wire52, wire115, wire153], [wire12, wire275, wire52, wire116, wire153], [wire12, wire277, wire49, wire52, wire115], [wire12, wire277, wire52, wire115, wire164], [wire12, wire46, wire115, wire136, wire153], [wire12, wire49, wire78, wire115, wire153], [wire12, wire49, wire115, wire147, wire153], [wire12, wire52, wire55, wire115, wire153], [wire12, wire52, wire56, wire115, wire153], [wire12, wire80, wire115, wire125, wire153], [wire19, wire52, wire115, wire153, wire170]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok175 : b175.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b176 : List (List W) := [[wire36, wire12, wire115, wire153, wire190], [wire90, wire12, wire20, wire115, wire153], [wire238, wire288, wire12, wire52, wire153], [wire238, wire12, wire165, wire115, wire153], [wire238, wire12, wire267, wire52, wire153], [wire238, wire12, wire27, wire115, wire153], [wire238, wire12, wire75, wire115, wire153], [wire12, wire203, wire115, wire136, wire190], [wire12, wire275, wire305, wire115, wire153], [wire12, wire34, wire115, wire153, wire190], [wire12, wire52, wire78, wire115, wire149], [wire12, wire52, wire115, wire173, wire198], [wire12, wire52, wire129, wire153, wire192]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok176 : b176.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b177 : List (List W) := [[wire230, wire12, wire49, wire115, wire153], [wire73, wire6, wire275, wire52, wire115], [wire73, wire12, wire277, wire52, wire115], [1647384716, wire12, wire52, wire115, wire153], [wire236, wire12, wire282, wire115, wire153], [wire248, wire12, wire39, wire52, wire153], [wire248, wire12, wire52, wire78, wire153], [wire248, wire12, wire52, wire115, wire153], [wire248, wire12, wire52, wire147, wire153], [wire271, wire12, wire52, wire115, wire153], [wire297, wire12, wire52, wire115, wire153], [wire12, wire201, wire28, wire115, wire153], [wire12, wire212, wire52, wire115, wire153], [wire12, wire212, wire52, wire115, wire184], [wire12, 2178749297147481542, wire52, wire115, wire153], [wire12, wire262, wire52, wire100, wire153], [wire12, wire306, wire41, wire52, wire153], [wire12, wire38, wire52, wire67, wire153], [wire12, wire52, wire62, wire115, wire153], [wire12, wire52, wire78, wire115, wire171], [wire12, wire52, wire115, wire147, wire171]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok177 : b177.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true := by decide +kernel
end MemoK4
open Gates.CoreSearch
namespace MemoK4
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 3 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK3.blocked)) = true} :=
  (if i<89 then (if i<44 then (if i<22 then (if i<11 then (if i<5 then (if i<2 then (if i<1 then ⟨b0,ok0⟩ else ⟨b1,ok1⟩) else (if i<3 then ⟨b2,ok2⟩ else (if i<4 then ⟨b3,ok3⟩ else ⟨b4,ok4⟩))) else (if i<8 then (if i<6 then ⟨b5,ok5⟩ else (if i<7 then ⟨b6,ok6⟩ else ⟨b7,ok7⟩)) else (if i<9 then ⟨b8,ok8⟩ else (if i<10 then ⟨b9,ok9⟩ else ⟨b10,ok10⟩)))) else (if i<16 then (if i<13 then (if i<12 then ⟨b11,ok11⟩ else ⟨b12,ok12⟩) else (if i<14 then ⟨b13,ok13⟩ else (if i<15 then ⟨b14,ok14⟩ else ⟨b15,ok15⟩))) else (if i<19 then (if i<17 then ⟨b16,ok16⟩ else (if i<18 then ⟨b17,ok17⟩ else ⟨b18,ok18⟩)) else (if i<20 then ⟨b19,ok19⟩ else (if i<21 then ⟨b20,ok20⟩ else ⟨b21,ok21⟩))))) else (if i<33 then (if i<27 then (if i<24 then (if i<23 then ⟨b22,ok22⟩ else ⟨b23,ok23⟩) else (if i<25 then ⟨b24,ok24⟩ else (if i<26 then ⟨b25,ok25⟩ else ⟨b26,ok26⟩))) else (if i<30 then (if i<28 then ⟨b27,ok27⟩ else (if i<29 then ⟨b28,ok28⟩ else ⟨b29,ok29⟩)) else (if i<31 then ⟨b30,ok30⟩ else (if i<32 then ⟨b31,ok31⟩ else ⟨b32,ok32⟩)))) else (if i<38 then (if i<35 then (if i<34 then ⟨b33,ok33⟩ else ⟨b34,ok34⟩) else (if i<36 then ⟨b35,ok35⟩ else (if i<37 then ⟨b36,ok36⟩ else ⟨b37,ok37⟩))) else (if i<41 then (if i<39 then ⟨b38,ok38⟩ else (if i<40 then ⟨b39,ok39⟩ else ⟨b40,ok40⟩)) else (if i<42 then ⟨b41,ok41⟩ else (if i<43 then ⟨b42,ok42⟩ else ⟨b43,ok43⟩)))))) else (if i<66 then (if i<55 then (if i<49 then (if i<46 then (if i<45 then ⟨b44,ok44⟩ else ⟨b45,ok45⟩) else (if i<47 then ⟨b46,ok46⟩ else (if i<48 then ⟨b47,ok47⟩ else ⟨b48,ok48⟩))) else (if i<52 then (if i<50 then ⟨b49,ok49⟩ else (if i<51 then ⟨b50,ok50⟩ else ⟨b51,ok51⟩)) else (if i<53 then ⟨b52,ok52⟩ else (if i<54 then ⟨b53,ok53⟩ else ⟨b54,ok54⟩)))) else (if i<60 then (if i<57 then (if i<56 then ⟨b55,ok55⟩ else ⟨b56,ok56⟩) else (if i<58 then ⟨b57,ok57⟩ else (if i<59 then ⟨b58,ok58⟩ else ⟨b59,ok59⟩))) else (if i<63 then (if i<61 then ⟨b60,ok60⟩ else (if i<62 then ⟨b61,ok61⟩ else ⟨b62,ok62⟩)) else (if i<64 then ⟨b63,ok63⟩ else (if i<65 then ⟨b64,ok64⟩ else ⟨b65,ok65⟩))))) else (if i<77 then (if i<71 then (if i<68 then (if i<67 then ⟨b66,ok66⟩ else ⟨b67,ok67⟩) else (if i<69 then ⟨b68,ok68⟩ else (if i<70 then ⟨b69,ok69⟩ else ⟨b70,ok70⟩))) else (if i<74 then (if i<72 then ⟨b71,ok71⟩ else (if i<73 then ⟨b72,ok72⟩ else ⟨b73,ok73⟩)) else (if i<75 then ⟨b74,ok74⟩ else (if i<76 then ⟨b75,ok75⟩ else ⟨b76,ok76⟩)))) else (if i<83 then (if i<80 then (if i<78 then ⟨b77,ok77⟩ else (if i<79 then ⟨b78,ok78⟩ else ⟨b79,ok79⟩)) else (if i<81 then ⟨b80,ok80⟩ else (if i<82 then ⟨b81,ok81⟩ else ⟨b82,ok82⟩))) else (if i<86 then (if i<84 then ⟨b83,ok83⟩ else (if i<85 then ⟨b84,ok84⟩ else ⟨b85,ok85⟩)) else (if i<87 then ⟨b86,ok86⟩ else (if i<88 then ⟨b87,ok87⟩ else ⟨b88,ok88⟩))))))) else (if i<133 then (if i<111 then (if i<100 then (if i<94 then (if i<91 then (if i<90 then ⟨b89,ok89⟩ else ⟨b90,ok90⟩) else (if i<92 then ⟨b91,ok91⟩ else (if i<93 then ⟨b92,ok92⟩ else ⟨b93,ok93⟩))) else (if i<97 then (if i<95 then ⟨b94,ok94⟩ else (if i<96 then ⟨b95,ok95⟩ else ⟨b96,ok96⟩)) else (if i<98 then ⟨b97,ok97⟩ else (if i<99 then ⟨b98,ok98⟩ else ⟨b99,ok99⟩)))) else (if i<105 then (if i<102 then (if i<101 then ⟨b100,ok100⟩ else ⟨b101,ok101⟩) else (if i<103 then ⟨b102,ok102⟩ else (if i<104 then ⟨b103,ok103⟩ else ⟨b104,ok104⟩))) else (if i<108 then (if i<106 then ⟨b105,ok105⟩ else (if i<107 then ⟨b106,ok106⟩ else ⟨b107,ok107⟩)) else (if i<109 then ⟨b108,ok108⟩ else (if i<110 then ⟨b109,ok109⟩ else ⟨b110,ok110⟩))))) else (if i<122 then (if i<116 then (if i<113 then (if i<112 then ⟨b111,ok111⟩ else ⟨b112,ok112⟩) else (if i<114 then ⟨b113,ok113⟩ else (if i<115 then ⟨b114,ok114⟩ else ⟨b115,ok115⟩))) else (if i<119 then (if i<117 then ⟨b116,ok116⟩ else (if i<118 then ⟨b117,ok117⟩ else ⟨b118,ok118⟩)) else (if i<120 then ⟨b119,ok119⟩ else (if i<121 then ⟨b120,ok120⟩ else ⟨b121,ok121⟩)))) else (if i<127 then (if i<124 then (if i<123 then ⟨b122,ok122⟩ else ⟨b123,ok123⟩) else (if i<125 then ⟨b124,ok124⟩ else (if i<126 then ⟨b125,ok125⟩ else ⟨b126,ok126⟩))) else (if i<130 then (if i<128 then ⟨b127,ok127⟩ else (if i<129 then ⟨b128,ok128⟩ else ⟨b129,ok129⟩)) else (if i<131 then ⟨b130,ok130⟩ else (if i<132 then ⟨b131,ok131⟩ else ⟨b132,ok132⟩)))))) else (if i<155 then (if i<144 then (if i<138 then (if i<135 then (if i<134 then ⟨b133,ok133⟩ else ⟨b134,ok134⟩) else (if i<136 then ⟨b135,ok135⟩ else (if i<137 then ⟨b136,ok136⟩ else ⟨b137,ok137⟩))) else (if i<141 then (if i<139 then ⟨b138,ok138⟩ else (if i<140 then ⟨b139,ok139⟩ else ⟨b140,ok140⟩)) else (if i<142 then ⟨b141,ok141⟩ else (if i<143 then ⟨b142,ok142⟩ else ⟨b143,ok143⟩)))) else (if i<149 then (if i<146 then (if i<145 then ⟨b144,ok144⟩ else ⟨b145,ok145⟩) else (if i<147 then ⟨b146,ok146⟩ else (if i<148 then ⟨b147,ok147⟩ else ⟨b148,ok148⟩))) else (if i<152 then (if i<150 then ⟨b149,ok149⟩ else (if i<151 then ⟨b150,ok150⟩ else ⟨b151,ok151⟩)) else (if i<153 then ⟨b152,ok152⟩ else (if i<154 then ⟨b153,ok153⟩ else ⟨b154,ok154⟩))))) else (if i<166 then (if i<160 then (if i<157 then (if i<156 then ⟨b155,ok155⟩ else ⟨b156,ok156⟩) else (if i<158 then ⟨b157,ok157⟩ else (if i<159 then ⟨b158,ok158⟩ else ⟨b159,ok159⟩))) else (if i<163 then (if i<161 then ⟨b160,ok160⟩ else (if i<162 then ⟨b161,ok161⟩ else ⟨b162,ok162⟩)) else (if i<164 then ⟨b163,ok163⟩ else (if i<165 then ⟨b164,ok164⟩ else ⟨b165,ok165⟩)))) else (if i<172 then (if i<169 then (if i<167 then ⟨b166,ok166⟩ else (if i<168 then ⟨b167,ok167⟩ else ⟨b168,ok168⟩)) else (if i<170 then ⟨b169,ok169⟩ else (if i<171 then ⟨b170,ok170⟩ else ⟨b171,ok171⟩))) else (if i<175 then (if i<173 then ⟨b172,ok172⟩ else (if i<174 then ⟨b173,ok173⟩ else ⟨b174,ok174⟩)) else (if i<176 then ⟨b175,ok175⟩ else (if i<177 then ⟨b176,ok176⟩ else ⟨b177,ok177⟩))))))))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 178 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 4 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK3.sound [0, 1, 2, 3, 4, 5, 6, 7, 8]) 178 pick
end MemoK4
open Gates.CoreSearch
namespace MemoK5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b1 : List (List W) := [[0, wire12, wire52, wire115, wire136, wire153], [0, wire12, wire52, wire115, wire147, wire153], [0, wire12, wire52, wire115, wire153], [wire230, wire12, wire52, wire115, wire153], [wire73, wire12, wire49, wire115, wire153], [wire73, wire12, wire52, wire115, wire147], [wire92, wire12, wire19, wire115, wire153], [wire92, wire12, wire68, wire115, wire153], [wire238, wire12, wire52, wire136, wire153], [wire248, wire12, wire52, wire153], [wire286, wire12, wire52, wire115, wire153], [wire12, wire212, wire52, wire115, wire136, wire153], [wire12, wire212, wire52, wire115, wire153], [wire12, wire228, wire52, wire115, wire153], [wire12, wire232, wire52, wire115, wire153], [wire12, wire262, wire115, wire136, wire153], [wire12, wire275, wire41, wire52, wire153], [wire12, wire20, wire52, wire115, wire153], [wire12, wire34, wire52, wire115, wire153], [wire12, wire39, wire52, wire68, wire153], [wire12, wire41, wire52, wire115, wire153], [wire12, wire52, wire78, wire153, wire184], [wire12, wire52, wire110, wire115, wire153], [wire12, wire52, wire115, wire136, wire147, wire153], [wire12, wire52, wire115, wire136, wire153], [wire12, wire52, wire115, wire147, wire153], [wire12, wire52, wire115, wire147, wire153, wire188], [wire12, wire52, wire115, wire153, wire188], [wire12, wire52, wire136, wire140, wire153], [wire12, wire55, wire115, wire153], [wire12, wire78, wire115, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok1 : b1.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b2 : List (List W) := [[0, wire12, wire310, wire52, wire115, wire153], [0, wire12, wire31, wire52, wire115, wire153], [0, wire12, wire52, wire99, wire115, wire153], [0, wire12, wire52, wire115, wire153, wire190], [wire252, wire12, wire52, wire115, wire153], [wire73, wire288, wire12, wire52, wire115, wire153], [wire73, wire6, wire12, wire52, wire115, wire153], [wire73, wire12, wire201, wire52, wire115, wire153], [wire73, wire12, wire52, wire115, wire190], [wire143, wire12, wire52, wire115, wire153], [wire208, wire12, wire52, wire115, wire136, wire153], [wire208, wire12, wire52, wire115, wire153], [wire87, wire12, wire201, wire52, wire115, wire153], [wire94, wire12, wire203, wire52, wire115, wire153], [wire236, wire12, wire203, wire52, wire115, wire153], [wire236, wire12, wire52, wire115, wire153, wire184], [wire238, wire12, wire31, wire115, wire153], [wire238, wire12, wire115, wire153, wire190], [wire243, wire288, wire12, wire52, wire115, wire153], [wire243, wire6, wire12, wire52, wire115, wire153], [wire243, wire12, wire201, wire52, wire115, wire153], [wire245, wire12, wire52, wire115, wire153], [wire271, wire288, wire12, wire52, wire115, wire153], [wire288, wire12, wire203, wire52, wire115, wire153], [wire288, wire12, wire19, wire52, wire115, wire153], [wire288, wire12, wire52, wire60, wire115, wire153], [wire288, wire12, wire52, wire68, wire115, wire153], [wire288, wire12, wire52, wire115, wire153, wire164], [wire288, wire12, wire52, wire115, wire153, wire184], [wire292, wire12, wire52, wire115, wire153], [wire303, wire12, wire52, wire115, wire153], [wire6, wire12, wire203, wire52, wire115, wire153], [wire6, wire12, wire19, wire52, wire115, wire153], [wire6, wire12, wire52, wire68, wire115, wire153], [wire6, wire12, wire52, wire115, wire153, wire164], [wire6, wire12, wire52, wire115, wire153, wire184], [wire12, wire201, wire203, wire52, wire115, wire153], [wire12, wire201, wire19, wire52, wire115, wire153], [wire12, wire201, wire52, wire68, wire115, wire153], [wire12, wire201, wire52, wire115, wire153, wire164], [wire12, wire201, wire52, wire115, wire153, wire184], [wire12, wire203, wire52, wire115, wire190], [wire12, wire204, wire52, wire115, wire147, wire153], [wire12, wire204, wire52, wire115, wire153], [wire12, wire206, wire52, wire115, wire153], [wire12, wire218, wire52, wire115, wire153], [wire12, wire228, wire52, wire99, wire115, wire153], [wire12, wire231, wire52, wire115, wire153], [wire12, wire262, wire31, wire52, wire153], [wire12, wire262, wire52, wire99, wire153], [wire12, wire267, wire52, wire115, wire153], [wire12, wire272, wire52, wire115, wire153], [wire12, wire275, wire115, wire153, wire190], [wire12, wire279, wire52, wire115, wire153], [wire12, wire282, wire52, wire115, wire153], [wire12, wire310, wire52, wire115, wire136, wire153], [wire12, wire310, wire52, wire115, wire147, wire153], [wire12, wire310, wire52, wire115, wire153], [wire12, wire17, wire19, wire52, wire115, wire153], [wire12, wire19, wire52, wire115, wire153, wire173], [wire12, wire31, wire52, wire115, wire136, wire153], [wire12, wire31, wire52, wire115, wire147, wire153], [wire12, wire31, wire52, wire115, wire153], [wire12, wire35, wire52, wire115, wire153], [wire12, wire47, wire52, wire115, wire153], [wire12, wire52, wire96, wire115, wire153], [wire12, wire52, wire99, wire115, wire136, wire153], [wire12, wire52, wire99, wire115, wire147, wire153], [wire12, wire52, wire99, wire115, wire153], [wire12, wire52, wire102, wire115, wire136, wire153], [wire12, wire52, wire102, wire115, wire153], [wire12, wire52, wire109, wire115, wire153], [wire12, wire52, wire115, wire118, wire153], [wire12, wire52, wire115, wire131, wire153], [wire12, wire52, wire115, wire136, wire153, wire190], [wire12, wire52, wire115, wire139, wire153], [wire12, wire52, wire115, wire145, wire153], [wire12, wire52, wire115, wire147, wire153, wire190], [wire12, wire52, wire115, wire148, wire153], [wire12, wire52, wire115, wire149, wire153], [wire12, wire52, wire115, wire153, wire159], [wire12, wire52, wire115, wire153, wire161], [wire12, wire52, wire115, wire153, wire190], [wire12, wire52, wire115, wire153, wire196]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok2 : b2.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b3 : List (List W) := [[wire299, wire12, wire52, wire104, wire115, wire153], [wire303, wire12, wire52, wire99, wire115, wire153], [wire12, wire231, wire52, wire115, wire153, wire190], [wire12, wire272, wire310, wire52, wire115, wire153], [wire12, wire279, wire31, wire52, wire115, wire153], [wire12, wire310, wire31, wire52, wire115, wire153], [wire12, wire310, wire52, wire99, wire115, wire153], [wire12, wire310, wire52, wire115, wire153, wire190], [wire12, wire31, wire52, wire99, wire115, wire153], [wire12, wire31, wire52, wire115, wire153, wire190], [wire12, wire52, wire99, wire115, wire153, wire190], [wire12, wire52, wire109, wire115, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok3 : b3.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b4 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok4 : b4.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b5 : List (List W) := [[0, wire238, wire12, wire52, wire115, wire153], [0, wire12, wire262, wire52, wire115, wire153], [0, wire12, wire275, wire52, wire115, wire153], [0, wire12, wire52, wire115, wire140, wire153], [wire230, wire12, wire275, wire52, wire115, wire153], [wire296, wire12, wire52, wire115, wire153], [wire73, wire92, wire12, wire52, wire115, wire153], [wire73, wire12, wire275, wire52, wire115], [wire73, wire12, wire49, wire52, wire115, wire153], [wire73, wire12, wire52, wire78, wire115, wire153], [wire85, wire12, wire52, wire115, wire153], [wire92, wire243, wire12, wire52, wire115, wire153], [wire92, wire12, wire203, wire52, wire115, wire153], [wire92, wire12, wire19, wire52, wire115, wire153], [wire92, wire12, wire52, wire68, wire115, wire153], [wire92, wire12, wire52, wire115, wire153, wire164], [wire92, wire12, wire52, wire115, wire153, wire184], [wire238, wire12, wire262, wire52, wire153], [wire238, wire12, wire262, wire115, wire153], [wire238, wire12, wire52, wire115, wire136, wire153], [wire238, wire12, wire52, wire115, wire147, wire153], [wire238, wire12, wire52, wire115, wire153], [wire241, wire12, wire52, wire115, wire153], [wire243, wire12, wire52, wire57, wire115, wire153], [wire243, wire12, wire52, wire78, wire115, wire153], [wire248, wire12, wire52, wire115, wire153], [wire256, wire12, wire52, wire115, wire153], [wire297, wire12, wire52, wire115, wire153], [wire301, wire12, wire52, wire115, wire153], [wire8, wire12, wire52, wire78, wire115, wire153], [wire12, wire71, wire52, wire115, wire153], [wire12, wire203, wire275, wire52, wire115], [wire12, wire203, wire52, wire78, wire115, wire153], [wire12, wire217, wire52, wire115, wire153], [wire12, wire262, wire52, wire115, wire136, wire153], [wire12, wire262, wire52, wire115, wire147, wire153], [wire12, wire262, wire52, wire115, wire153], [wire12, wire262, wire52, wire140, wire153], [wire12, wire265, wire52, wire115, wire153], [wire12, wire273, wire52, wire115, wire147, wire153], [wire12, wire273, wire52, wire115, wire153], [wire12, wire275, wire41, wire52, wire115, wire153], [wire12, wire275, wire52, wire115, wire136, wire153], [wire12, wire275, wire52, wire115, wire147, wire153], [wire12, wire275, wire52, wire115, wire153], [wire12, wire277, wire19, wire52, wire115, wire153], [wire12, wire306, wire52, wire78, wire115, wire153], [wire12, wire308, wire52, wire115, wire147, wire153], [wire12, wire308, wire52, wire115, wire153], [wire12, wire312, wire52, wire115, wire153], [wire12, wire19, wire52, wire78, wire115, wire153], [wire12, wire39, wire52, wire68, wire115, wire153], [wire12, wire52, wire55, wire115, wire153], [wire12, wire52, wire62, wire115, wire153], [wire12, wire52, wire64, wire115, wire153], [wire12, wire52, wire68, wire78, wire115, wire153], [wire12, wire52, wire68, wire115, wire153, wire198], [wire12, wire52, wire76, wire78, wire115, wire153], [wire12, wire52, wire78, wire115, wire124, wire153], [wire12, wire52, wire78, wire115, wire153, wire164], [wire12, wire52, wire78, wire115, wire153, wire184], [wire12, wire52, wire100, wire115, wire153], [wire12, wire52, wire115, wire126, wire153], [wire12, wire52, wire115, wire136, wire140, wire153], [wire12, wire52, wire115, wire140, wire147, wire153], [wire12, wire52, wire115, wire140, wire153], [wire12, wire52, wire115, wire153, wire157], [wire12, wire52, wire115, wire153, wire158], [wire12, wire52, wire115, wire153, wire162], [wire12, wire52, wire115, wire153, wire164, wire198], [wire12, wire52, wire115, wire153, wire172]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok5 : b5.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b6 : List (List W) := [[wire143, wire238, wire12, wire52, wire115, wire153], [wire143, wire12, wire52, wire115, wire140, wire153], [wire238, wire292, wire12, wire52, wire115, wire153], [wire238, wire12, wire310, wire52, wire115, wire153], [wire238, wire12, wire31, wire52, wire115, wire153], [wire238, wire12, wire52, wire99, wire115, wire153], [wire238, wire12, wire52, wire115, wire145, wire153], [wire238, wire12, wire52, wire115, wire153, wire190], [wire256, wire12, wire31, wire52, wire115, wire153], [wire301, wire12, wire52, wire115, wire153, wire190], [wire12, wire262, wire310, wire52, wire115, wire153], [wire12, wire262, wire31, wire52, wire115, wire153], [wire12, wire262, wire52, wire99, wire115, wire153], [wire12, wire262, wire52, wire115, wire153, wire190], [wire12, wire275, wire310, wire52, wire115, wire153], [wire12, wire275, wire31, wire52, wire115, wire153], [wire12, wire275, wire52, wire99, wire115, wire153], [wire12, wire275, wire52, wire115, wire153, wire190], [wire12, wire308, wire310, wire52, wire115, wire153], [wire12, wire310, wire52, wire115, wire140, wire153], [wire12, wire31, wire52, wire64, wire115, wire153], [wire12, wire31, wire52, wire115, wire140, wire153], [wire12, wire52, wire99, wire115, wire126, wire153], [wire12, wire52, wire99, wire115, wire140, wire153], [wire12, wire52, wire115, wire140, wire153, wire190], [wire12, wire52, wire115, wire140, wire153, wire196], [wire12, wire52, wire115, wire153, wire172, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok6 : b6.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b7 : List (List W) := [[wire288, wire12, wire27, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok7 : b7.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b8 : List (List W) := [[wire73, wire52, wire115, wire153, wire164], [wire19, wire52, wire68, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok8 : b8.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b9 : List (List W) := [[wire85, wire12, wire262, wire52, wire115, wire153], [wire238, wire12, wire262, wire52, wire115, wire153], [wire238, wire12, wire275, wire52, wire115, wire153], [wire238, wire12, wire52, wire115, wire140, wire153], [wire238, wire12, wire52, wire115, wire153, wire158], [wire6, wire52, wire115, wire147, wire153], [wire12, wire262, wire275, wire52, wire115, wire153], [wire12, wire262, wire52, wire115, wire140, wire153], [wire12, wire265, wire52, wire115, wire140, wire153], [wire12, wire273, wire275, wire52, wire115, wire153], [wire12, wire275, wire52, wire115, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok9 : b9.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b10 : List (List W) := [[0, wire12, wire226, wire52, wire115, wire153], [wire0, wire12, wire52, wire115, wire153], [wire299, wire12, wire52, wire129, wire153], [wire304, wire12, wire52, wire115, wire153], [wire12, wire70, wire52, wire115, wire153], [wire12, wire226, wire52, wire115, wire136, wire153], [wire12, wire226, wire52, wire115, wire147, wire153], [wire12, wire226, wire52, wire115, wire153], [wire12, wire295, wire52, wire115, wire153], [wire12, wire52, wire67, wire115, wire153], [wire12, wire52, wire115, wire119, wire153], [wire12, wire52, wire115, wire150, wire153], [wire12, wire52, wire115, wire151, wire153], [wire12, wire52, wire115, wire153, wire170]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok10 : b10.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b11 : List (List W) := [[wire252, wire12, wire226, wire52, wire115, wire153], [wire0, wire12, wire310, wire52, wire115, wire153], [wire90, wire6, wire12, wire52, wire115, wire153], [wire288, wire299, wire12, wire52, wire115, wire153], [wire288, wire12, wire27, wire52, wire115, wire153], [wire299, wire6, wire12, wire52, wire115, wire153], [wire299, wire12, wire201, wire52, wire115, wire153], [wire12, wire70, wire52, wire99, wire115, wire153], [wire12, wire165, wire201, wire52, wire115, wire153], [wire12, wire201, wire314, wire52, wire115, wire153], [wire12, wire226, wire310, wire52, wire115, wire153], [wire12, wire226, wire31, wire52, wire115, wire153], [wire12, wire226, wire47, wire52, wire115, wire153], [wire12, wire226, wire52, wire99, wire115, wire153], [wire12, wire226, wire52, wire115, wire153, wire190], [wire12, wire310, wire52, wire115, wire119, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok11 : b11.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
end MemoK5
open Gates.CoreSearch
namespace MemoK5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b12 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok12 : b12.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b13 : List (List W) := [[wire288, wire52, wire115, wire140, wire153], [wire12, wire203, wire115, wire136, wire153], [wire12, wire19, wire115, wire136, wire153], [wire12, wire60, wire115, wire153], [wire12, wire68, wire115, wire136, wire153], [wire12, wire115, wire124, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok13 : b13.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b14 : List (List W) := [[wire73, wire12, wire52, wire118, wire153], [wire90, wire92, wire12, wire52, wire115, wire153], [wire92, wire299, wire12, wire52, wire115, wire153], [wire238, wire12, wire226, wire52, wire115, wire153], [wire243, wire12, wire31, wire52, wire153], [wire243, wire12, wire52, wire99, wire153], [wire299, wire12, wire52, wire78, wire115, wire153], [wire299, wire12, wire52, wire115, wire129, wire153], [wire304, wire12, wire262, wire52, wire115, wire153], [wire12, wire203, wire310, wire115, wire153], [wire12, wire226, wire262, wire52, wire115, wire153], [wire12, wire226, wire275, wire52, wire115, wire153], [wire12, wire226, wire52, wire115, wire140, wire153], [wire12, wire275, wire295, wire52, wire115, wire153], [wire12, wire19, wire115, wire153, wire190], [wire12, wire31, wire52, wire153, wire184], [wire12, wire52, wire99, wire153, wire184], [wire12, wire68, wire115, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok14 : b14.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b15 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok15 : b15.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b16 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok16 : b16.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b17 : List (List W) := [[0, wire73, wire12, wire52, wire115, wire153], [0, wire243, wire12, wire52, wire115, wire153], [0, wire12, wire203, wire52, wire115, wire153], [0, wire12, wire19, wire52, wire115, wire153], [0, wire12, wire52, wire68, wire115, wire153], [0, wire12, wire52, wire115, wire153, wire164], [0, wire12, wire52, wire115, wire153, wire184], [wire230, wire73, wire12, wire52, wire115, wire153], [wire73, wire12, wire52, wire115, wire136, wire153], [wire73, wire12, wire52, wire115, wire147, wire153], [wire73, wire12, wire52, wire115, wire153], [wire73, wire12, wire52, wire115, wire164], [wire73, wire12, wire55, wire115, wire153], [wire36, wire12, wire52, wire115, wire153], [wire87, wire12, wire52, wire115, wire153], [wire234, wire12, wire52, wire115, wire153], [wire238, wire243, wire12, wire52, wire153], [wire238, wire12, wire203, wire115, wire153], [wire238, wire12, wire19, wire115, wire153], [wire238, wire12, wire52, wire153, wire184], [wire238, wire12, wire68, wire115, wire153], [wire243, wire12, wire52, wire115, wire136, wire153], [wire243, wire12, wire52, wire115, wire147, wire153], [wire243, wire12, wire52, wire115, wire153], [wire243, wire12, wire52, wire140, wire153], [wire248, wire12, wire52, wire68, wire153], [wire271, wire12, wire52, wire115, wire153], [wire290, wire12, wire52, wire115, wire153], [wire299, wire52, wire68, wire115, wire153], [wire7, wire12, wire52, wire115, wire153], [wire8, wire12, wire52, wire115, wire153], [wire12, wire203, wire275, wire115, wire153], [wire12, wire203, wire52, wire115, wire136, wire153], [wire12, wire203, wire52, wire115, wire147, wire153], [wire12, wire203, wire52, wire115, wire153], [wire12, wire221, wire52, wire115, wire136, wire153], [wire12, wire221, wire52, wire115, wire153], [wire12, wire224, wire52, wire115, wire147, wire153], [wire12, wire224, wire52, wire115, wire153], [wire12, wire232, wire52, wire115, wire153, wire164], [wire12, wire250, wire52, wire115, wire153], [wire12, wire260, wire52, wire115, wire153], [wire12, wire284, wire52, wire115, wire153], [wire12, wire306, wire52, wire115, wire153], [wire12, wire19, wire52, wire115, wire136, wire153], [wire12, wire19, wire52, wire115, wire147, wire153], [wire12, wire19, wire52, wire115, wire153], [wire12, wire34, wire52, wire115, wire153, wire184], [wire12, wire46, wire52, wire115, wire153], [wire12, wire52, wire60, wire115, wire153], [wire12, wire52, wire68, wire115, wire136, wire153], [wire12, wire52, wire68, wire115, wire147, wire153], [wire12, wire52, wire68, wire115, wire153], [wire12, wire52, wire76, wire115, wire147, wire153], [wire12, wire52, wire76, wire115, wire153], [wire12, wire52, wire80, wire115, wire153], [wire12, wire52, wire115, wire120, wire153], [wire12, wire52, wire115, wire124, wire153], [wire12, wire52, wire115, wire136, wire142, wire153], [wire12, wire52, wire115, wire136, wire153, wire164], [wire12, wire52, wire115, wire136, wire153, wire184], [wire12, wire52, wire115, wire142, wire153], [wire12, wire52, wire115, wire147, wire153, wire164], [wire12, wire52, wire115, wire147, wire153, wire184], [wire12, wire52, wire115, wire153, wire164], [wire12, wire52, wire115, wire153, wire171], [wire12, wire52, wire115, wire153, wire184], [wire12, wire52, wire140, wire153, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok17 : b17.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b18 : List (List W) := [[wire252, wire73, wire12, wire52, wire115, wire153], [wire252, wire243, wire12, wire52, wire115, wire153], [wire73, wire12, wire310, wire52, wire115, wire153], [wire73, wire12, wire31, wire52, wire115, wire153], [wire73, wire12, wire52, wire99, wire115, wire153], [wire73, wire12, wire52, wire115, wire118, wire153], [wire73, wire12, wire52, wire115, wire153, wire190], [wire36, wire12, wire310, wire52, wire115, wire153], [wire143, wire12, wire19, wire52, wire115, wire153], [wire208, wire243, wire12, wire52, wire115, wire153], [wire87, wire12, wire52, wire115, wire153, wire190], [wire243, wire12, wire310, wire52, wire115, wire153], [wire243, wire12, wire31, wire52, wire115, wire153], [wire243, wire12, wire35, wire52, wire115, wire153], [wire243, wire12, wire52, wire99, wire115, wire153], [wire243, wire12, wire52, wire115, wire153, wire159], [wire243, wire12, wire52, wire115, wire153, wire190], [wire271, wire12, wire31, wire52, wire115, wire153], [wire6, wire12, wire52, wire115, wire147], [wire7, wire12, wire310, wire52, wire115, wire153], [wire12, wire201, wire52, wire78, wire153], [wire12, wire203, wire310, wire52, wire115, wire153], [wire12, wire203, wire31, wire52, wire115, wire153], [wire12, wire203, wire52, wire99, wire115, wire153], [wire12, wire203, wire52, wire115, wire131, wire153], [wire12, wire203, wire52, wire115, wire153, wire190], [wire12, wire218, wire52, wire68, wire115, wire153], [wire12, wire260, wire52, wire99, wire115, wire153], [wire12, wire267, wire19, wire52, wire115, wire153], [wire12, wire282, wire52, wire115, wire153, wire184], [wire12, wire306, wire310, wire52, wire115, wire153], [wire12, wire306, wire31, wire52, wire115, wire153], [wire12, wire310, wire19, wire52, wire115, wire153], [wire12, wire310, wire52, wire68, wire115, wire153], [wire12, wire310, wire52, wire115, wire153, wire164], [wire12, wire310, wire52, wire115, wire153, wire184], [wire12, wire19, wire31, wire52, wire115, wire153], [wire12, wire19, wire52, wire99, wire115, wire153], [wire12, wire19, wire52, wire115, wire153, wire190], [wire12, wire31, wire52, wire68, wire115, wire153], [wire12, wire31, wire52, wire115, wire153, wire164], [wire12, wire31, wire52, wire115, wire153, wire184], [wire12, wire52, wire68, wire99, wire115, wire153], [wire12, wire52, wire68, wire115, wire153, wire190], [wire12, wire52, wire76, wire99, wire115, wire153], [wire12, wire52, wire99, wire115, wire153, wire164], [wire12, wire52, wire99, wire115, wire153, wire171], [wire12, wire52, wire99, wire115, wire153, wire184], [wire12, wire52, wire115, wire153, wire164, wire190], [wire12, wire52, wire115, wire153, wire164, wire196], [wire12, wire52, wire115, wire153, wire184, wire190], [wire12, wire52, wire115, wire153, wire184, wire196], [wire12, wire52, wire115, wire173]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok18 : b18.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b19 : List (List W) := [[wire288, wire6, wire12, wire52, wire115, wire153], [wire288, wire12, wire201, wire52, wire115, wire153], [wire6, wire12, wire201, wire52, wire115, wire153], [wire6, wire12, wire52, wire115, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok19 : b19.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b20 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok20 : b20.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b21 : List (List W) := [[wire296, wire73, wire12, wire52, wire115, wire153], [wire73, wire238, wire12, wire52, wire115, wire153], [wire73, wire12, wire262, wire52, wire115, wire153], [wire73, wire12, wire275, wire52, wire115, wire153], [wire73, wire12, wire52, wire55, wire115, wire153], [wire73, wire12, wire52, wire115, wire140, wire153], [wire36, wire238, wire12, wire52, wire115, wire153], [wire87, wire12, wire262, wire52, wire115, wire153], [wire234, wire238, wire12, wire52, wire115, wire153], [wire238, wire243, wire12, wire52, wire115, wire153], [wire238, wire12, wire203, wire52, wire115, wire153], [wire238, wire12, wire19, wire52, wire115, wire153], [wire238, wire12, wire52, wire68, wire115, wire153], [wire238, wire12, wire52, wire115, wire153, wire164], [wire238, wire12, wire52, wire115, wire153, wire184], [wire241, wire243, wire12, wire52, wire115, wire153], [wire241, wire12, wire52, wire115, wire153, wire184], [wire243, wire12, wire262, wire52, wire115, wire153], [wire243, wire12, wire275, wire52, wire115, wire153], [wire243, wire12, wire52, wire115, wire140, wire153], [wire248, wire12, wire52, wire68, wire115, wire153], [wire297, wire12, wire203, wire52, wire115, wire153], [wire12, wire71, wire203, wire52, wire115, wire153], [wire12, wire71, wire19, wire52, wire115, wire153], [wire12, wire71, wire52, wire115, wire153, wire164], [wire12, wire203, wire262, wire52, wire115, wire153], [wire12, wire203, wire275, wire52, wire115, wire153], [wire12, wire203, wire52, wire115, wire140, wire153], [wire12, wire221, wire275, wire52, wire115, wire153], [wire12, wire224, wire52, wire115, wire140, wire153], [wire12, wire260, wire262, wire52, wire115, wire153], [wire12, wire262, wire19, wire52, wire115, wire153], [wire12, wire262, wire52, wire68, wire115, wire153], [wire12, wire262, wire52, wire115, wire153, wire164], [wire12, wire262, wire52, wire115, wire153, wire184], [wire12, wire273, wire52, wire68, wire115, wire153], [wire12, wire275, wire19, wire52, wire115, wire153], [wire12, wire275, wire52, wire68, wire115, wire153], [wire12, wire275, wire52, wire115, wire153, wire164], [wire12, wire275, wire52, wire115, wire153, wire184], [wire12, wire277, wire52, wire115], [wire12, wire308, wire19, wire52, wire115, wire153], [wire12, wire312, wire52, wire68, wire115, wire153], [wire12, wire19, wire52, wire115, wire140, wire153], [wire12, wire46, wire52, wire115, wire140, wire153], [wire12, wire52, wire68, wire115, wire140, wire153], [wire12, wire52, wire80, wire115, wire140, wire153], [wire12, wire52, wire115, wire140, wire142, wire153], [wire12, wire52, wire115, wire140, wire153, wire164], [wire12, wire52, wire115, wire140, wire153, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok21 : b21.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b22 : List (List W) := [[wire92, wire288, wire12, wire52, wire115, wire153], [wire92, wire6, wire12, wire52, wire115, wire153], [wire92, wire12, wire201, wire52, wire115, wire153], [wire288, wire12, wire52, wire78, wire115, wire153], [wire6, wire12, wire275, wire52, wire115], [wire6, wire12, wire52, wire78, wire115, wire153], [wire12, wire201, wire52, wire78, wire115, wire153], [wire12, wire226, wire52, wire153, wire184], [wire12, wire258, wire52, wire78, wire115, wire153], [wire12, wire27, wire115, wire153], [wire12, wire52, wire104, wire153], [wire12, wire52, wire112, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok22 : b22.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b23 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok23 : b23.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
end MemoK5
open Gates.CoreSearch
namespace MemoK5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b24 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok24 : b24.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b25 : List (List W) := [[wire73, wire6, wire52, wire115, wire153], [wire92, wire12, wire52, wire78, wire115, wire153], [wire92, wire12, wire52, wire115, wire121, wire153], [wire243, wire288, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok25 : b25.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b26 : List (List W) := [[0, wire299, wire12, wire52, wire115, wire153], [wire0, wire73, wire12, wire52, wire115, wire153], [wire73, wire12, wire226, wire52, wire115, wire153], [wire36, wire12, wire226, wire52, wire115, wire153], [wire90, wire12, wire52, wire115, wire153], [wire243, wire12, wire226, wire52, wire115, wire153], [wire243, wire12, wire52, wire115, wire150, wire153], [wire299, wire12, wire52, wire115, wire136, wire153], [wire299, wire12, wire52, wire115, wire147, wire153], [wire299, wire12, wire52, wire115, wire153], [wire2, wire12, wire52, wire115, wire136, wire153], [wire2, wire12, wire52, wire115, wire153], [wire12, wire15, wire52, wire115, wire153], [wire12, wire70, wire52, wire115, wire153, wire164], [wire12, wire165, wire52, wire115, wire153], [wire12, wire203, wire226, wire52, wire115, wire153], [wire12, wire219, wire52, wire115, wire153], [wire12, wire221, wire226, wire52, wire115, wire153], [wire12, wire224, wire226, wire52, wire115, wire153], [wire12, wire226, wire250, wire52, wire115, wire153], [wire12, wire226, wire19, wire52, wire115, wire153], [wire12, wire226, wire52, wire68, wire115, wire153], [wire12, wire226, wire52, wire115, wire153, wire164], [wire12, wire226, wire52, wire115, wire153, wire184], [wire12, wire270, wire52, wire115, wire153], [wire12, wire314, wire52, wire115, wire153], [wire12, wire14, wire52, wire115, wire153], [wire12, wire27, wire52, wire115, wire153], [wire12, wire52, wire81, wire115, wire136, wire153], [wire12, wire52, wire81, wire115, wire153], [wire12, wire52, wire82, wire115, wire153], [wire12, wire52, wire95, wire115, wire153], [wire12, wire52, wire104, wire115, wire153], [wire12, wire52, wire112, wire115, wire153], [wire12, wire52, wire115, wire136, wire153, wire194], [wire12, wire52, wire115, wire147, wire153, wire183], [wire12, wire52, wire115, wire153, wire170, wire184], [wire12, wire52, wire115, wire153, wire183], [wire12, wire52, wire115, wire153, wire194]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok26 : b26.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b27 : List (List W) := [[wire90, wire12, wire52, wire115, wire153, wire190], [wire299, wire12, wire310, wire52, wire115, wire153], [wire299, wire12, wire31, wire52, wire115, wire153], [wire299, wire12, wire52, wire99, wire115, wire153], [wire299, wire12, wire52, wire115, wire148, wire153], [wire299, wire12, wire52, wire115, wire153, wire190], [wire12, wire165, wire31, wire52, wire115, wire153], [wire12, wire201, wire226, wire52, wire115], [wire12, wire52, wire115, wire153, wire190, wire194]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok27 : b27.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b28 : List (List W) := [[wire92, wire19, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok28 : b28.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b29 : List (List W) := [[wire12, wire203, wire19, wire115, wire153], [wire12, wire203, wire68, wire115, wire153], [wire52, wire99, wire115, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok29 : b29.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b30 : List (List W) := [[wire238, wire299, wire12, wire52, wire115, wire153], [wire238, wire12, wire15, wire52, wire115, wire153], [wire297, wire299, wire12, wire52, wire115, wire153], [wire299, wire12, wire262, wire52, wire115, wire153], [wire299, wire12, wire275, wire52, wire115, wire153], [wire299, wire12, wire52, wire115, wire140, wire153], [wire299, wire12, wire52, wire115, wire153, wire162], [wire12, wire226, wire52, wire78, wire115], [wire12, wire262, wire270, wire52, wire115, wire153], [wire12, wire52, wire153, wire180]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok30 : b30.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b31 : List (List W) := [[wire288, wire12, wire31, wire52, wire153], [wire288, wire12, wire52, wire99, wire153], [wire12, wire201, wire31, wire52, wire153], [wire12, wire201, wire52, wire99, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok31 : b31.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b32 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok32 : b32.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b33 : List (List W) := [[wire73, wire243, wire12, wire52, wire115, wire153], [wire73, wire12, wire203, wire52, wire115, wire153], [wire73, wire12, wire19, wire52, wire115, wire153], [wire73, wire12, wire52, wire68, wire115, wire153], [wire73, wire12, wire52, wire115, wire153, wire164], [wire73, wire12, wire52, wire115, wire153, wire184], [wire234, wire243, wire12, wire52, wire115, wire153], [wire243, wire12, wire203, wire52, wire115, wire153], [wire243, wire12, wire19, wire52, wire115, wire153], [wire243, wire12, wire52, wire68, wire115, wire153], [wire243, wire12, wire52, wire115, wire153, wire164], [wire243, wire12, wire52, wire115, wire153, wire184], [wire290, wire12, wire52, wire115, wire153, wire184], [wire12, wire203, wire19, wire52, wire115, wire153], [wire12, wire203, wire52, wire68, wire115, wire153], [wire12, wire203, wire52, wire115, wire153, wire164], [wire12, wire203, wire52, wire115, wire153, wire184], [wire12, wire260, wire52, wire68, wire115, wire153], [wire12, wire284, wire52, wire115, wire153, wire164], [wire12, wire19, wire52, wire68, wire115, wire153], [wire12, wire19, wire52, wire115, wire120, wire153], [wire12, wire19, wire52, wire115, wire153, wire164], [wire12, wire19, wire52, wire115, wire153, wire184], [wire12, wire39, wire52, wire153], [wire12, wire49, wire115, wire153], [wire12, wire52, wire68, wire115, wire142, wire153], [wire12, wire52, wire68, wire115, wire153, wire164], [wire12, wire52, wire68, wire115, wire153, wire184], [wire12, wire52, wire115, wire153, wire164, wire184], [wire12, wire52, wire129, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok33 : b33.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b34 : List (List W) := [[0, wire288, wire12, wire52, wire115, wire153], [0, wire6, wire12, wire52, wire115, wire153], [0, wire12, wire201, wire52, wire115, wire153], [wire94, wire12, wire52, wire115, wire153], [wire236, wire12, wire52, wire115, wire153], [wire238, wire288, wire12, wire52, wire153], [wire238, wire12, wire201, wire52, wire153], [wire286, wire288, wire12, wire52, wire115, wire153], [wire286, wire6, wire12, wire52, wire115, wire153], [wire286, wire12, wire201, wire52, wire115, wire153], [wire288, wire12, wire52, wire115, wire136, wire153], [wire288, wire12, wire52, wire115, wire147, wire153], [wire288, wire12, wire52, wire115, wire153], [wire288, wire12, wire52, wire140, wire153], [wire6, wire12, wire20, wire52, wire115, wire153], [wire6, wire12, wire52, wire115, wire136, wire153], [wire6, wire12, wire52, wire115, wire147, wire153], [wire6, wire12, wire52, wire115, wire153], [wire6, wire12, wire52, wire115, wire164], [wire12, wire201, wire52, wire115, wire136, wire153], [wire12, wire201, wire52, wire115, wire147, wire153], [wire12, wire201, wire52, wire115, wire153], [wire12, wire201, wire52, wire115, wire184], [wire12, wire201, wire52, wire140, wire153], [wire12, wire206, wire78, wire115, wire153], [wire12, wire258, wire52, wire115, wire153], [wire12, wire275, wire52, wire153, wire180], [wire12, wire17, wire52, wire115, wire153], [wire12, wire19, wire52, wire115, wire173], [wire12, wire52, wire75, wire115, wire153], [wire12, wire52, wire115, wire153, wire156], [wire12, wire52, wire115, wire153, wire173], [wire12, wire52, wire115, wire153, wire178], [wire12, wire52, wire115, wire153, wire180]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok34 : b34.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b35 : List (List W) := [[wire0, wire299, wire12, wire52, wire115, wire153], [wire245, wire12, wire201, wire52, wire115, wire153], [wire288, wire12, wire310, wire52, wire115, wire153], [wire288, wire12, wire31, wire52, wire115, wire153], [wire288, wire12, wire52, wire99, wire115, wire153], [wire288, wire12, wire52, wire115, wire149, wire153], [wire288, wire12, wire52, wire115, wire153, wire161], [wire288, wire12, wire52, wire115, wire153, wire190], [wire299, wire12, wire226, wire52, wire115, wire153], [wire6, wire12, wire310, wire52, wire115, wire153], [wire6, wire12, wire31, wire52, wire115, wire153], [wire6, wire12, wire52, wire99, wire115, wire153], [wire6, wire12, wire52, wire115, wire139, wire153], [wire6, wire12, wire52, wire115, wire153, wire190], [wire12, wire201, wire310, wire52, wire115, wire153], [wire12, wire201, wire31, wire52, wire115, wire153], [wire12, wire201, wire52, wire99, wire115, wire153], [wire12, wire201, wire52, wire115, wire153, wire190], [wire12, wire310, wire52, wire115, wire190], [wire12, wire17, wire31, wire52, wire115, wire153], [wire12, wire17, wire52, wire99, wire115, wire153], [wire12, wire31, wire52, wire115, wire153, wire178]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok35 : b35.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
end MemoK5
open Gates.CoreSearch
namespace MemoK5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b36 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok36 : b36.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b37 : List (List W) := [[0, wire92, wire12, wire52, wire115, wire153], [0, wire12, wire52, wire78, wire115, wire153], [wire230, wire92, wire12, wire52, wire115, wire153], [wire92, wire299, wire52, wire115, wire153], [wire92, wire12, wire52, wire110, wire115, wire153], [wire92, wire12, wire52, wire115, wire136, wire153], [wire92, wire12, wire52, wire115, wire147, wire153], [wire92, wire12, wire52, wire115, wire153], [wire9, wire12, wire52, wire115, wire153], [wire11, wire12, wire52, wire115, wire153], [wire12, wire202, wire52, wire115, wire147, wire153], [wire12, wire202, wire52, wire115, wire153], [wire12, wire216, wire52, wire115, wire153], [wire12, wire277, wire19, wire52, wire115], [wire12, wire277, wire52, wire115, wire153], [wire12, wire16, wire52, wire115, wire153], [wire12, wire39, wire52, wire115, wire153], [wire12, wire49, wire52, wire115, wire153], [wire12, wire52, wire57, wire115, wire153], [wire12, wire52, wire69, wire115, wire153], [wire12, wire52, wire78, wire115, wire136, wire153], [wire12, wire52, wire78, wire115, wire147, wire153], [wire12, wire52, wire78, wire115, wire153], [wire12, wire52, wire78, wire115, wire184], [wire12, wire52, wire115, wire121, wire153], [wire12, wire52, wire115, wire129, wire153], [wire12, wire52, wire115, wire153, wire198]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok37 : b37.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b38 : List (List W) := [[wire296, wire288, wire12, wire52, wire115, wire153], [wire73, wire12, wire52, wire112, wire153], [wire208, wire92, wire12, wire52, wire115, wire153], [wire85, wire288, wire12, wire52, wire115, wire153], [wire92, wire12, wire310, wire52, wire115, wire153], [wire92, wire12, wire31, wire52, wire115, wire153], [wire92, wire12, wire52, wire99, wire115, wire153], [wire92, wire12, wire52, wire115, wire153, wire190], [wire236, wire238, wire12, wire52, wire115, wire153], [wire238, wire288, wire12, wire52, wire115, wire153], [wire238, wire6, wire12, wire52, wire115, wire153], [wire238, wire12, wire201, wire52, wire115, wire153], [wire241, wire6, wire12, wire52, wire115, wire153], [wire288, wire12, wire262, wire52, wire115, wire153], [wire288, wire12, wire275, wire52, wire115, wire153], [wire288, wire12, wire52, wire115, wire140, wire153], [wire297, wire6, wire12, wire52, wire115, wire153], [wire299, wire12, wire19, wire115, wire153], [wire299, wire12, wire68, wire115, wire153], [wire6, wire12, wire262, wire52, wire115, wire153], [wire6, wire12, wire275, wire52, wire115, wire153], [wire6, wire12, wire52, wire100, wire115, wire153], [wire6, wire12, wire52, wire115, wire140, wire153], [wire12, wire201, wire217, wire52, wire115, wire153], [wire12, wire201, wire262, wire52, wire115, wire153], [wire12, wire201, wire275, wire52, wire115, wire153], [wire12, wire201, wire52, wire62, wire115, wire153], [wire12, wire201, wire52, wire115, wire140, wire153], [wire12, wire206, wire52, wire78, wire115, wire153], [wire12, wire258, wire262, wire52, wire115, wire153], [wire12, wire258, wire275, wire52, wire115, wire153], [wire12, wire262, wire52, wire115, wire153, wire156], [wire12, wire275, wire310, wire52, wire115], [wire12, wire275, wire52, wire115, wire153, wire180], [wire12, wire310, wire16, wire52, wire115, wire153], [wire12, wire310, wire52, wire78, wire115, wire153], [wire12, wire31, wire52, wire78, wire115, wire153], [wire12, wire52, wire78, wire96, wire115, wire153], [wire12, wire52, wire78, wire99, wire115, wire153], [wire12, wire52, wire78, wire115, wire153, wire190], [wire12, wire52, wire115, wire153, wire190, wire198]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok38 : b38.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b39 : List (List W) := [[wire12, wire201, wire226, wire52, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok39 : b39.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b40 : List (List W) := [[wire52, wire115, wire147, wire153, wire164]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok40 : b40.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b41 : List (List W) := [[wire296, wire12, wire52, wire78, wire115, wire153], [wire85, wire92, wire12, wire52, wire115, wire153], [wire92, wire238, wire12, wire52, wire115, wire153], [wire92, wire12, wire262, wire52, wire115, wire153], [wire92, wire12, wire275, wire52, wire115, wire153], [wire92, wire12, wire52, wire115, wire140, wire153], [wire92, wire12, wire52, wire115, wire153, wire157], [wire238, wire12, wire52, wire78, wire115, wire153], [wire243, wire52, wire99, wire115, wire153], [wire11, wire12, wire275, wire52, wire115, wire153], [wire12, wire216, wire52, wire115, wire140, wire153], [wire12, wire262, wire52, wire69, wire115, wire153], [wire12, wire262, wire52, wire78, wire115, wire153], [wire12, wire275, wire52, wire78, wire115, wire153], [wire12, wire52, wire78, wire115, wire140, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok41 : b41.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b42 : List (List W) := [[wire73, wire299, wire12, wire52, wire115, wire153], [wire73, wire12, wire52, wire112, wire115, wire153], [wire234, wire299, wire12, wire52, wire115, wire153], [wire243, wire299, wire12, wire52, wire115, wire153], [wire271, wire299, wire12, wire52, wire115, wire153], [wire299, wire12, wire203, wire52, wire115, wire153], [wire299, wire12, wire19, wire52, wire115, wire153], [wire299, wire12, wire52, wire68, wire115, wire153], [wire299, wire12, wire52, wire115, wire153, wire164], [wire299, wire12, wire52, wire115, wire153, wire184], [wire12, wire165, wire203, wire52, wire115, wire153], [wire12, wire203, wire219, wire52, wire115, wire153], [wire12, wire203, wire52, wire82, wire115, wire153], [wire12, wire14, wire52, wire115, wire153, wire164], [wire12, wire52, wire95, wire115, wire153, wire164], [wire12, wire52, wire115, wire153, wire184, wire194]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok42 : b42.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b43 : List (List W) := [[wire288, wire12, wire226, wire52, wire115, wire153], [wire6, wire12, wire226, wire52, wire115, wire153], [wire6, wire12, wire52, wire67, wire115, wire153], [wire12, wire70, wire201, wire52, wire115, wire153], [wire12, wire201, wire226, wire52, wire115, wire153], [wire12, wire226, wire52, wire75, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok43 : b43.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b44 : List (List W) := []
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok44 : b44.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b45 : List (List W) := [[wire12, wire41, wire52, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok45 : b45.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b46 : List (List W) := [[wire92, wire12, wire226, wire52, wire115, wire153], [wire92, wire12, wire52, wire115, wire151, wire153], [wire288, wire12, wire60, wire115, wire153], [wire9, wire12, wire226, wire52, wire115, wire153], [wire12, wire206, wire115, wire153], [wire12, wire226, wire52, wire78, wire115, wire153], [wire12, wire31, wire52, wire136, wire153], [wire12, wire31, wire115, wire136, wire153], [wire12, wire52, wire99, wire136, wire153], [wire12, wire52, wire118, wire153], [wire12, wire115, wire136, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok46 : b46.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b47 : List (List W) := [[wire299, wire12, wire52, wire104, wire153], [wire12, wire310, wire115, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok47 : b47.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true := by decide +kernel
end MemoK5
open Gates.CoreSearch
namespace MemoK5
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 4 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK4.blocked)) = true} :=
  (if i<24 then (if i<12 then (if i<6 then (if i<3 then (if i<1 then ⟨b0,ok0⟩ else (if i<2 then ⟨b1,ok1⟩ else ⟨b2,ok2⟩)) else (if i<4 then ⟨b3,ok3⟩ else (if i<5 then ⟨b4,ok4⟩ else ⟨b5,ok5⟩))) else (if i<9 then (if i<7 then ⟨b6,ok6⟩ else (if i<8 then ⟨b7,ok7⟩ else ⟨b8,ok8⟩)) else (if i<10 then ⟨b9,ok9⟩ else (if i<11 then ⟨b10,ok10⟩ else ⟨b11,ok11⟩)))) else (if i<18 then (if i<15 then (if i<13 then ⟨b12,ok12⟩ else (if i<14 then ⟨b13,ok13⟩ else ⟨b14,ok14⟩)) else (if i<16 then ⟨b15,ok15⟩ else (if i<17 then ⟨b16,ok16⟩ else ⟨b17,ok17⟩))) else (if i<21 then (if i<19 then ⟨b18,ok18⟩ else (if i<20 then ⟨b19,ok19⟩ else ⟨b20,ok20⟩)) else (if i<22 then ⟨b21,ok21⟩ else (if i<23 then ⟨b22,ok22⟩ else ⟨b23,ok23⟩))))) else (if i<36 then (if i<30 then (if i<27 then (if i<25 then ⟨b24,ok24⟩ else (if i<26 then ⟨b25,ok25⟩ else ⟨b26,ok26⟩)) else (if i<28 then ⟨b27,ok27⟩ else (if i<29 then ⟨b28,ok28⟩ else ⟨b29,ok29⟩))) else (if i<33 then (if i<31 then ⟨b30,ok30⟩ else (if i<32 then ⟨b31,ok31⟩ else ⟨b32,ok32⟩)) else (if i<34 then ⟨b33,ok33⟩ else (if i<35 then ⟨b34,ok34⟩ else ⟨b35,ok35⟩)))) else (if i<42 then (if i<39 then (if i<37 then ⟨b36,ok36⟩ else (if i<38 then ⟨b37,ok37⟩ else ⟨b38,ok38⟩)) else (if i<40 then ⟨b39,ok39⟩ else (if i<41 then ⟨b40,ok40⟩ else ⟨b41,ok41⟩))) else (if i<45 then (if i<43 then ⟨b42,ok42⟩ else (if i<44 then ⟨b43,ok43⟩ else ⟨b44,ok44⟩)) else (if i<46 then ⟨b45,ok45⟩ else (if i<47 then ⟨b46,ok46⟩ else ⟨b47,ok47⟩))))))
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 48 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 5 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK4.sound [0, 1, 2, 3, 4, 5, 6, 7, 8]) 48 pick
end MemoK5
open Gates.CoreSearch
namespace MemoK6
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire288, wire12, wire52, wire115, wire153], [wire299, wire12, wire52, wire115, wire153], [wire6, wire12, wire52, wire115, wire153], [wire12, wire201, wire52, wire115, wire153], [wire12, wire226, wire52, wire115, wire153], [wire12, wire310, wire52, wire115, wire153], [wire12, wire31, wire52, wire115, wire153], [wire12, wire52, wire99, wire115, wire153], [wire12, wire52, wire115, wire153, wire190]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 5 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK5.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b1 : List (List W) := [[wire73, wire12, wire52, wire115, wire153], [wire92, wire12, wire52, wire115, wire153], [wire238, wire12, wire52, wire115, wire153], [wire243, wire12, wire52, wire115, wire153], [wire12, wire203, wire52, wire115, wire153], [wire12, wire262, wire52, wire115, wire153], [wire12, wire275, wire52, wire115, wire153], [wire12, wire19, wire52, wire115, wire153], [wire12, wire52, wire68, wire115, wire153], [wire12, wire52, wire78, wire115, wire153], [wire12, wire52, wire115, wire136, wire153], [wire12, wire52, wire115, wire140, wire153], [wire12, wire52, wire115, wire147, wire153], [wire12, wire52, wire115, wire153, wire164], [wire12, wire52, wire115, wire153, wire184]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok1 : b1.all (FreeFrontier.step 5 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK5.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 5 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK5.blocked)) = true} :=
  (if i<1 then ⟨b0,ok0⟩ else ⟨b1,ok1⟩)
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 2 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 6 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK5.sound [0, 1, 2, 3, 4, 5, 6, 7, 8]) 2 pick
end MemoK6
open Gates.CoreSearch
namespace MemoK7
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def b0 : List (List W) := [[wire12, wire52, wire115, wire153]]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem ok0 : b0.all (FreeFrontier.step 6 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK6.blocked)) = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def pick (i : Nat) : {b : List (List W) // b.all (FreeFrontier.step 6 (RowSeparation.prune [0, 1, 2, 3, 4, 5, 6, 7, 8] MemoK6.blocked)) = true} :=
  ⟨b0,ok0⟩
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
def blocked := FreeFrontier.checkedLookup 1 pick
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sound : FreeFrontier.Sound 7 blocked := FreeFrontier.checkedLookup_sound (RowSeparation.prune_sound MemoK6.sound [0, 1, 2, 3, 4, 5, 6, 7, 8]) 1 pick
end MemoK7

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (fit : HasCircuitSize 4 target s) : 10 ≤ s := by
  obtain ⟨C,hf,hs,hr⟩ := fit
  have binary : 8 + PEqualNP.NotBracket.notCount C ≤ C.size := by
    apply SampledCircuit.cost (k := 7) columns C hf ?_ (by decide +kernel)
      (RowSeparation.prune negatives MemoK7.blocked)
      (RowSeparation.prune_sound MemoK7.sound negatives) (by decide +kernel)
    intro z
    have sample := (by decide +kernel : ∀ i : Fin 64, ∃ x : Fin 4 → Bool,
      columns.map (fun w => columnBit w i) = List.ofFn x ∧ target x = columnBit goal i) z
    obtain ⟨x,hx,hbit⟩ := sample
    rw [hx,hr,hbit]
  let pt (r : Nat) : Fin 4 → Bool := fun j => r.testBit j.val
  have neg := TwoDrops.two_negations (f := target)
    ⟨pt 4,pt 6,pt 7,pt 15,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩ C hf hr
  have same : (C.gates.filter isNot).length = PEqualNP.NotBracket.notCount C := by
    unfold PEqualNP.NotBracket.notCount
    congr 2
    funext gate
    cases e : gate.op <;> simp [isNot,e]
  omega

end CheckedLower

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem targetStep0 : Exact 6 (tab 6 1012763153650347656) 12 ↔ Exact 5 (tab 5 247000712) 11 := by
  let q : Fin 6 → Fin 6 := (![0,1,2,3,5,4])
  let r : Fin 6 → Fin 6 := (![0,1,2,3,5,4])
  have eq : tab 6 1012763153650347656 = (fun x => (FreshInputExact.extend (tab 5 247000712) 3 false) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  exact FreshInputExact.exact_extension_iff 3 (by decide +kernel : ∃ x : Fin 5 → Bool, tab 5 247000712 (Function.update x 3 false) ≠ tab 5 247000712 (Function.update x 3 true)) false

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem targetStep1 : Exact 5 (tab 5 247000712) 11 ↔ Exact 4 (tab 4 3768) 10 := by
  let q : Fin 5 → Fin 5 := (![0,1,2,3,4])
  let r : Fin 5 → Fin 5 := (![0,1,2,3,4])
  have eq : tab 5 247000712 = (fun x => (FreshInputExact.extend (tab 4 3768) 2 true) (x ∘ q)) := funext (by decide +kernel)
  rw [eq, reindex q r (by decide +kernel : ∀ z, r (q z) = z)]
  exact FreshInputExact.exact_extension_iff 2 (by decide +kernel : ∃ x : Fin 4 → Bool, tab 4 3768 (Function.update x 2 false) ≠ tab 4 3768 (Function.update x 2 true)) true

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private def smallCircuit : Circuit := ⟨[⟨.and,[1,3]⟩,⟨.or,[0,4]⟩,⟨.or,[1,3]⟩,⟨.and,[2,3]⟩,⟨.and,[5,6]⟩,⟨.not,[6]⟩,⟨.and,[2,9]⟩,⟨.not,[7]⟩,⟨.or,[8,10]⟩,⟨.and,[11,12]⟩],13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem smallOptimum : Exact 4 (tab 4 3768) 10 := by
  constructor
  · exact ⟨smallCircuit,by simp [smallCircuit,FanInTwo],by decide +kernel,by decide +kernel⟩
  · intro j lt fit
    exact (Nat.not_le_of_lt lt) (CheckedLower.lower j fit)

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem result : Exact 6 (tab 6 1012763153650347656) 12 := by
  exact (targetStep0.mpr (targetStep1.mpr smallOptimum))
end PEqualNP.Outside.V_meta_127037__k12.Transfer

theorem PEqualNP.Outside.V_meta_127037__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1012763153650347656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1012763153650347656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  have h := PEqualNP.Outside.V_meta_127037__k12.Transfer.result
  exact ⟨h.1, fun s small => Nat.le_of_not_gt (fun lt => h.2 s lt small)⟩
