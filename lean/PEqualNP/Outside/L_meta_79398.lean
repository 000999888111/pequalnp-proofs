import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79398
open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun xs g => xs ++ [g.op.eval (g.inputs.map fun i => xs.getD i false)]) w

lemma otherWire (w : List Bool) (b : Bool) (i : ℕ) (hi : i ≠ w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]
  · have hn : (w ++ [b]).length ≤ i := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn,
      List.getElem?_eq_none (Nat.le_of_not_gt h)]

lemma newWire (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

lemma supports (gs : List Gate) (n : ℕ) (T : Finset ℕ)
    (hm : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∃ S : Finset ℕ, S.card ≤ T.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ S, x.getD i false = y.getD i false) →
        ∀ i ∈ T, (run gs x).getD i false = (run gs y).getD i false := by
  classical
  induction gs generalizing n with
  | nil => exact ⟨T, by simp, fun _ _ _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨U, hu, hU⟩ := ih (n+1) (fun z hz => hm z (by simp [hz]))
    let P := g.inputs.toFinset
    let S := if n ∈ U then U.erase n ∪ P else U
    refine ⟨S, ?_, ?_⟩
    · by_cases hn : n ∈ U
      · have h1 := Finset.card_union_le (U.erase n) P
        have h2 := Finset.card_erase_of_mem hn
        have h3 : P.card ≤ 2 := le_trans (List.toFinset_card_le g.inputs) (hm g (by simp))
        have h4 : 0 < U.card := Finset.card_pos.mpr ⟨n,hn⟩
        simp only [S, if_pos hn, List.length_cons]
        omega
      · simpa [S,hn] using (show U.card ≤ T.card + (gs.length + 1) by omega)
    · intro x y hx hy h
      apply hU
      · simp [hx]
      · simp [hy]
      · intro i hi
        by_cases eq : i = n
        · subst i
          rw [← hx, newWire, hx, ← hy, newWire]
          congr 1
          apply List.map_congr_left
          intro j hj
          exact h j (by simp [S,hi,P,hj])
        · rw [otherWire _ _ _ (by omega), otherWire _ _ _ (by omega)]
          apply h
          by_cases hn : n ∈ U <;> simp [S,hn,hi,eq]

def target (x : Fin 5 → Bool) :=
  Nat.testBit 2827526272 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)

lemma sensitive : ∀ i : Fin 5, ∃ x y : Fin 5 → Bool,
    (∀ j, j ≠ i → x j = y j) ∧ target x ≠ target y := by decide +kernel

lemma floorSize (gs : List Gate) (o : ℕ) (hm : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (ev : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    4 ≤ gs.length := by
  obtain ⟨S,hs,h⟩ := supports gs 5 {o} hm
  have sub : Finset.range 5 ⊆ S := by
    intro v hv
    have hv5 := Finset.mem_range.mp hv
    by_contra absent
    let i : Fin 5 := ⟨v,hv5⟩
    obtain ⟨x,y,hxy,diff⟩ := sensitive i
    apply diff
    rw [← ev x, ← ev y]
    apply h (List.ofFn x) (List.ofFn y) (by simp) (by simp) _ o (by simp)
    intro j hj
    by_cases hj5 : j < 5
    · have ne : j ≠ v := by intro he; exact absent (he ▸ hj)
      have eq := hxy ⟨j,hj5⟩ (by intro he; exact ne (congrArg Fin.val he))
      interval_cases j <;> exact eq
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none, hj5]
  have hc := Finset.card_le_card sub
  simp only [Finset.card_range, Finset.card_singleton] at hc hs
  omega

def pin (x : Fin 5 → Bool) (i : Fin 6) :=
  if h : i.val < 5 then x ⟨i.val,h⟩ else false

def addr (i : ℕ) : Fin 6 := if h : i < 5 then ⟨i,by omega⟩ else 5

lemma readPin (x : Fin 5 → Bool) (i : ℕ) :
    (List.ofFn x).getD i false = pin x (addr i) := by
  by_cases h : i < 5
  · interval_cases i <;> rfl
  · have hn : (List.ofFn x).length ≤ i := by simp; omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hn,pin,addr,h]

def bitGate (op : Fin 3) (a b : Fin 6) (x : Fin 5 → Bool) :=
  if op = 0 then pin x a && pin x b else if op = 1 then pin x a || pin x b else !(pin x a)

lemma gateShape (g : Gate)
    (h : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    ∃ op : Fin 3, ∃ a b : Fin 6, ∀ x : Fin 5 → Bool,
      g.op.eval (g.inputs.map fun i => (List.ofFn x).getD i false) = bitGate op a b x := by
  rcases g with ⟨op,ins⟩
  rcases h with ⟨hop,hl⟩
  change op = .and ∨ op = .or ∨ op = .not at hop
  change ins.length ≤ 2 at hl
  cases ins with
  | nil =>
    rcases hop with rfl|rfl|rfl
    · exact ⟨2,5,5,fun _ => rfl⟩
    · exact ⟨1,5,5,fun _ => rfl⟩
    · exact ⟨2,5,5,fun _ => rfl⟩
  | cons a tl =>
    cases tl with
    | nil =>
      rcases hop with rfl|rfl|rfl
      · exact ⟨0,addr a,addr a,fun x => by simp [bitGate,GateOp.eval,← readPin]⟩
      · exact ⟨1,addr a,addr a,fun x => by simp [bitGate,GateOp.eval,← readPin]⟩
      · exact ⟨2,addr a,addr a,fun x => by simp [bitGate,GateOp.eval,← readPin]⟩
    | cons b tl =>
      cases tl with
      | cons _ _ => simp at hl
      | nil =>
        rcases hop with rfl|rfl|rfl
        · exact ⟨0,addr a,addr b,fun x => by simp [bitGate,GateOp.eval,← readPin]⟩
        · exact ⟨1,addr a,addr b,fun x => by simp [bitGate,GateOp.eval,← readPin]⟩
        · exact ⟨2,addr a,addr b,fun x => by simp [bitGate,GateOp.eval,← readPin]⟩

def row (r : ℕ) : Fin 5 → Bool := fun j => r.testBit j.val
def cols (x : Fin 5 → Bool) (b : Bool) (i : Fin 6) :=
  if h : i.val < 5 then x ⟨i.val,h⟩ else b

lemma readCols (x : Fin 5 → Bool) (b : Bool) (i : Fin 6) :
    ((List.ofFn x) ++ [b]).getD i.val false = cols x b i := by
  fin_cases i <;> rfl

def codes0 : Array ℕ := #[0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,428,227,420,611,230,428,0,227,421,611,229,227,227,0,417,227,227,420,421,417,0,611,421,611,611,227,611,0,611,230,229,227,421,611,0,0,229,626,421,610,230,229,0,229,229,609,229,626,229,0,421,611,227,421,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes1 : Array ℕ := #[0,428,227,420,611,230,428,0,227,421,611,229,227,227,0,417,227,227,420,421,417,0,611,421,611,611,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,230,230,420,610,230,230,0,425,421,609,229,230,425,0,417,611,227,420,421,417,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes2 : Array ℕ := #[0,229,626,421,610,230,229,0,229,229,609,229,626,229,0,421,611,227,421,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,230,230,420,610,230,230,0,425,421,609,229,230,425,0,417,611,227,420,421,417,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes3 : Array ℕ := #[0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes4 : Array ℕ := #[0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes5 : Array ℕ := #[0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes6 : Array ℕ := #[0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,229,226,421,610,230,229,0,225,229,609,229,226,225,0,417,227,227,421,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,227,420,611,230,228,0,225,229,609,229,227,225,0,417,227,227,420,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0]

def codes7 : Array ℕ := #[0,229,226,421,610,230,229,0,225,229,609,229,226,225,0,417,227,227,421,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,227,229,611,229,226,227,0,227,227,227,420,229,227,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,230,226,230,610,230,230,0,227,819,611,229,226,227,0,227,227,227,230,819,227,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0]

def codes8 : Array ℕ := #[0,228,227,420,611,230,228,0,225,229,609,229,227,225,0,417,227,227,420,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,227,229,611,229,226,227,0,227,227,227,420,229,227,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,230,420,230,230,228,0,229,229,229,229,230,229,0,421,813,227,420,229,421,0,421,421,230,229,813,421,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0]

def codes9 : Array ℕ := #[0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,230,226,230,610,230,230,0,227,819,611,229,226,227,0,227,227,227,230,819,227,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,230,230,230,228,0,225,229,229,229,226,225,0,227,227,227,230,229,227,0,619,421,230,229,227,619,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes10 : Array ℕ := #[0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,228,230,420,230,230,228,0,229,229,229,229,230,229,0,421,813,227,420,229,421,0,421,421,230,229,813,421,0,611,230,229,227,421,611,0,0,228,226,230,230,230,228,0,225,229,229,229,226,225,0,227,227,227,230,229,227,0,619,421,230,229,227,619,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0]

def codes11 : Array ℕ := #[0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes12 : Array ℕ := #[0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0,0,229,227,421,611,230,229,0,225,229,609,229,227,225,0,417,227,227,421,229,417,0,611,421,611,609,227,611,0,611,230,229,227,421,611,0]

def codes13 : Array ℕ := #[0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0,0,230,226,420,610,230,230,0,227,421,611,229,226,227,0,417,227,227,420,421,417,0,611,421,610,611,227,611,0,611,230,229,227,421,611,0]

def codes14 : Array ℕ := #[0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0,0,228,230,420,610,230,228,0,229,229,609,229,230,229,0,421,611,227,420,229,421,0,611,421,610,609,611,611,0,611,230,229,227,421,611,0]

def codes15 : Array ℕ := #[0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,230,610,230,228,0,225,229,609,229,226,225,0,227,227,227,230,229,227,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes16 : Array ℕ := #[0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0,0,228,226,420,230,230,228,0,225,229,229,229,226,225,0,417,227,227,420,229,417,0,421,421,230,229,227,421,0,611,230,229,227,421,611,0]

def codes17 : Array ℕ := #[0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0,0,228,226,420,610,230,228,0,225,229,609,229,226,225,0,417,227,227,420,229,417,0,611,421,610,609,227,611,0,611,230,229,227,421,611,0]

def codes (op : Fin 3) (a : Fin 6) : Array ℕ := match op.val*6+a.val with

  | 0 => codes0

  | 1 => codes1

  | 2 => codes2

  | 3 => codes3

  | 4 => codes4

  | 5 => codes5

  | 6 => codes6

  | 7 => codes7

  | 8 => codes8

  | 9 => codes9

  | 10 => codes10

  | 11 => codes11

  | 12 => codes12

  | 13 => codes13

  | 14 => codes14

  | 15 => codes15

  | 16 => codes16

  | _ => codes17

def code (op : Fin 3) (a b i j : Fin 6) :=
  (codes op a)[b.val*36+i.val*6+j.val]?.getD 0
def good (op : Fin 3) (a b i j : Fin 6) : Prop :=
  let n := code op a b i j
  let x := row (n % 32)
  let y := row (n / 32)
  i = j ∨ ((∀ k : Fin 6, k ≠ i → k ≠ j →
      cols x (bitGate op a b x) k = cols y (bitGate op a b y) k) ∧ target x ≠ target y)
instance (op : Fin 3) (a b i j : Fin 6) : Decidable (good op a b i j) := by unfold good; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block0_0 : ∀ b i j : Fin 6, good 0 0 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block0_1 : ∀ b i j : Fin 6, good 0 1 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block0_2 : ∀ b i j : Fin 6, good 0 2 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block0_3 : ∀ b i j : Fin 6, good 0 3 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block0_4 : ∀ b i j : Fin 6, good 0 4 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block0_5 : ∀ b i j : Fin 6, good 0 5 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block1_0 : ∀ b i j : Fin 6, good 1 0 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block1_1 : ∀ b i j : Fin 6, good 1 1 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block1_2 : ∀ b i j : Fin 6, good 1 2 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block1_3 : ∀ b i j : Fin 6, good 1 3 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block1_4 : ∀ b i j : Fin 6, good 1 4 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block1_5 : ∀ b i j : Fin 6, good 1 5 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block2_0 : ∀ b i j : Fin 6, good 2 0 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block2_1 : ∀ b i j : Fin 6, good 2 1 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block2_2 : ∀ b i j : Fin 6, good 2 2 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block2_3 : ∀ b i j : Fin 6, good 2 3 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block2_4 : ∀ b i j : Fin 6, good 2 4 b i j := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma block2_5 : ∀ b i j : Fin 6, good 2 5 b i j := by decide +kernel

lemma splitRows (op : Fin 3) (a b i j : Fin 6) (hne : i ≠ j) :
    ∃ x y : Fin 5 → Bool, (∀ k : Fin 6, k ≠ i → k ≠ j →
      cols x (bitGate op a b x) k = cols y (bitGate op a b y) k) ∧ target x ≠ target y := by
  have h : good op a b i j := by
    fin_cases op <;> fin_cases a

    · exact block0_0 b i j

    · exact block0_1 b i j

    · exact block0_2 b i j

    · exact block0_3 b i j

    · exact block0_4 b i j

    · exact block0_5 b i j

    · exact block1_0 b i j

    · exact block1_1 b i j

    · exact block1_2 b i j

    · exact block1_3 b i j

    · exact block1_4 b i j

    · exact block1_5 b i j

    · exact block2_0 b i j

    · exact block2_1 b i j

    · exact block2_2 b i j

    · exact block2_3 b i j

    · exact block2_4 b i j

    · exact block2_5 b i j

  exact ⟨_,_,h.resolve_left hne⟩

lemma twoAbsent (S : Finset ℕ) (hS : S.card ≤ 4) :
    ∃ i j : Fin 6, i ≠ j ∧ i.val ∉ S ∧ j.val ∉ S := by
  let E := Finset.range 6 \ S
  have hsub : Finset.range 6 ⊆ E ∪ S := by
    intro v hv
    by_cases h : v ∈ S <;> simp [E,h,hv]
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le E S
  simp only [Finset.card_range] at hc
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (show 1 < E.card by omega)
  obtain ⟨ha',haS⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hb',hbS⟩ := Finset.mem_sdiff.mp hb
  exact ⟨⟨a,Finset.mem_range.mp ha'⟩,⟨b,Finset.mem_range.mp hb'⟩,
    fun h => ne (congrArg Fin.val h),haS,hbS⟩

lemma floorFive (gs : List Gate) (o : ℕ)
    (hm : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (ev : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    5 ≤ gs.length := by
  by_contra short
  cases gs with
  | nil =>
    have h := floorSize [] o (by simp) ev
    simp at h
  | cons g gs =>
    obtain ⟨op,a,b,shape⟩ := gateShape g (hm g (by simp))
    obtain ⟨S,hs,agree⟩ := supports gs 6 {o} (fun z hz => (hm z (by simp [hz])).2)
    simp only [Finset.card_singleton] at hs
    simp only [List.length_cons] at short
    obtain ⟨i,j,hij,hi,hj⟩ := twoAbsent S (by omega)
    obtain ⟨x,y,rest,diff⟩ := splitRows op a b i j hij
    apply diff
    rw [← ev x, ← ev y]
    change (run gs (List.ofFn x ++ [_])).getD o false = (run gs (List.ofFn y ++ [_])).getD o false
    rw [shape x, shape y]
    apply agree _ _ (by simp) (by simp) _ o (by simp)
    intro v hv
    by_cases small : v < 6
    · let k : Fin 6 := ⟨v,small⟩
      exact (readCols x _ k).trans ((rest k (by intro h; exact hi (congrArg Fin.val h ▸ hv))
        (by intro h; exact hj (congrArg Fin.val h ▸ hv))).trans (readCols y _ k).symm)
    · have xlen : (List.ofFn x ++ [bitGate op a b x]).length ≤ v := by simp; omega
      have ylen : (List.ofFn y ++ [bitGate op a b y]).length ≤ v := by simp; omega
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none xlen,List.getElem?_eq_none ylen]


def witness : List Gate := [⟨.and, [1,4]⟩,⟨.or, [2,5]⟩,⟨.and, [0,6]⟩,⟨.or, [3,1]⟩,⟨.and, [7,8]⟩]

end PEqualNP.Outside.L_meta_79398

open PEqualNP.Outside.L_meta_79398 in
theorem PEqualNP.Outside.L_meta_79398 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 2827526272 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 2827526272 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0) := by
  intro gs o h _ ev
  refine ⟨witness, 9, ?_, ?_, ?_⟩
  · simp [witness]
  · exact floorFive gs o h ev
  · decide +kernel
