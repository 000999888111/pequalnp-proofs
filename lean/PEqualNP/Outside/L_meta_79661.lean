import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79661_aux

open PEqualNP.CircuitLowerBounds

def isMono : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

def eff (g : Gate) : Finset ℕ :=
  match g.op with
  | GateOp.not => (g.inputs.take 1).toFinset
  | _ => g.inputs.toFinset

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def needs : List Gate → ℕ → ℕ → Finset ℕ
  | [], _, out => {out}
  | g :: gs, n, out =>
    if n ∈ needs gs (n + 1) out then (needs gs (n + 1) out).erase n ∪ eff g
    else needs gs (n + 1) out

theorem getD_snoc_lt (w : List Bool) (v : Bool) (i : ℕ) (h : i < w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (w : List Bool) (v : Bool) :
    (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_snoc_gt (w : List Bool) (v : Bool) (i : ℕ) (h : w.length < i) :
    (w ++ [v]).getD i false = false := by
  have h2 : (w ++ [v]).length ≤ i := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h2]

theorem gate_congr (g : Gate) (x y : List Bool)
    (h : ∀ i ∈ eff g, x.getD i false = y.getD i false) :
    g.op.eval (g.inputs.map fun i => x.getD i false)
      = g.op.eval (g.inputs.map fun i => y.getD i false) := by
  obtain ⟨op, inputs⟩ := g
  cases op with
  | not =>
    cases inputs with
    | nil => rfl
    | cons a l =>
      have := h a (by simp [eff])
      show (!(x.getD a false)) = !(y.getD a false)
      rw [this]
  | and =>
    have e : (inputs.map fun i => x.getD i false) = inputs.map fun i => y.getD i false :=
      List.map_congr_left (fun i hi => h i (by simp [eff, hi]))
    simp only [e]
  | or =>
    have e : (inputs.map fun i => x.getD i false) = inputs.map fun i => y.getD i false :=
      List.map_congr_left (fun i hi => h i (by simp [eff, hi]))
    simp only [e]
  | mod m =>
    have e : (inputs.map fun i => x.getD i false) = inputs.map fun i => y.getD i false :=
      List.map_congr_left (fun i hi => h i (by simp [eff, hi]))
    simp only [e]
  | maj =>
    have e : (inputs.map fun i => x.getD i false) = inputs.map fun i => y.getD i false :=
      List.map_congr_left (fun i hi => h i (by simp [eff, hi]))
    simp only [e]

theorem dep (gs : List Gate) : ∀ (n out : ℕ) (x y : List Bool), x.length = n → y.length = n →
    (∀ i ∈ needs gs n out, x.getD i false = y.getD i false) →
    (gs.foldl step x).getD out false = (gs.foldl step y).getD out false := by
  induction gs with
  | nil =>
    intro n out x y _ _ h
    exact h out (by simp [needs])
  | cons g gs ih =>
    intro n out x y hx hy h
    simp only [List.foldl_cons]
    apply ih (n + 1) out
    · simp [step, hx]
    · simp [step, hy]
    · intro i hi
      rcases Nat.lt_trichotomy i n with hlt | heq | hgt
      · have hm : i ∈ needs (g :: gs) n out := by
          simp only [needs]
          split_ifs with hn
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by omega, hi⟩)
          · exact hi
        have := h i hm
        simp only [step]
        rw [getD_snoc_lt _ _ _ (by omega), getD_snoc_lt _ _ _ (by omega)]
        exact this
      · subst heq
        have hm : ∀ j ∈ eff g, x.getD j false = y.getD j false := by
          intro j hj
          apply h
          simp only [needs]
          rw [if_pos hi]
          exact Finset.mem_union_right _ hj
        have e := gate_congr g x y hm
        simp only [step]
        have ex := getD_snoc_eq x (g.op.eval (g.inputs.map fun i => x.getD i false))
        have ey := getD_snoc_eq y (g.op.eval (g.inputs.map fun i => y.getD i false))
        rw [hx] at ex
        rw [hy] at ey
        rw [ex, ey, e]
      · simp only [step]
        rw [getD_snoc_gt _ _ _ (by omega), getD_snoc_gt _ _ _ (by omega)]

theorem eff_card (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (eff g).card + (if isMono g.op = false then 1 else 0) ≤ 2 := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop hlen
  have h1 : inputs.toFinset.card ≤ inputs.length := List.toFinset_card_le inputs
  have h2 : (inputs.take 1).toFinset.card ≤ (inputs.take 1).length :=
    List.toFinset_card_le (inputs.take 1)
  have h3 : (inputs.take 1).length ≤ 1 := by simp
  rcases hop with rfl | rfl | rfl
  · simp only [eff, isMono]
    simp
    omega
  · simp only [eff, isMono]
    simp
    omega
  · simp only [eff, isMono]
    simp
    omega


def charge : List Gate → ℕ
  | [] => 0
  | g :: gs => (if isMono g.op = false then 1 else 0) + charge gs

theorem totalBound (gs : List Gate) :
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    ∀ n o, (needs gs n o).card + charge gs ≤ gs.length + 1 := by
  induction gs with
  | nil => simp [needs, charge]
  | cons g gs ih =>
    intro h n o
    have H := ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (n+1) o
    have E := eff_card g (h g (by simp))
    simp only [needs, charge, List.length_cons]
    by_cases hn : n ∈ needs gs (n+1) o
    · rw [if_pos hn]
      have U := Finset.card_union_le ((needs gs (n+1) o).erase n) (eff g)
      have D := Finset.card_erase_of_mem hn
      have P := Finset.card_pos.mpr ⟨n, hn⟩
      omega
    · rw [if_neg hn]
      split <;> omega

theorem basisOfZero {gs : List Gate} (h : charge gs = 0) :
    ∀ g ∈ gs, g.op = .and ∨ g.op = .or := by
  induction gs with
  | nil => simp
  | cons a gs ih =>
    simp only [charge] at h
    have ht : charge gs = 0 := by omega
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hm
    · cases e : g.op <;> simp [e, isMono] at h ⊢
    · exact ih ht g hm

def word (r : Fin 32) (i : Fin 5) : Bool := r.val.testBit i.val

theorem indexWord : ∀ r : Fin 32, (∑ i : Fin 5, if word r i then 2^(i:ℕ) else 0) = r.val := by
  decide +kernel

def sensitive (T i : ℕ) : Prop := ∃ a b : Fin 32,
  T.testBit a.val ≠ T.testBit b.val ∧ ∀ j : Fin 5, j.val ≠ i → word a j = word b j

theorem mustRead {T i : ℕ} (gs : List Gate) (o : ℕ)
    (hc : ∀ x : Fin 5 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      T.testBit (∑ j : Fin 5, if x j then 2^(j:ℕ) else 0))
    (hi : sensitive T i) : i ∈ needs gs 5 o := by
  obtain ⟨a,b,hd,he⟩ := hi
  have run (r : Fin 32) : (gs.foldl step (List.ofFn (word r))).getD o false = T.testBit r.val := by
    change Circuit.eval ⟨gs,o⟩ (List.ofFn (word r)) = _
    rw [hc, indexWord]
  by_contra hn
  apply hd
  rw [← run a, ← run b]
  apply dep gs 5 o _ _ (by simp) (by simp)
  intro j hj
  by_cases h : j < 5
  · have ne : j ≠ i := fun e => hn (e ▸ hj)
    have casesj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases casesj with rfl | rfl | rfl | rfl | rfl <;> exact he ⟨_, h⟩ ne
  · simp [List.getD_eq_getElem?_getD, h]


def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 8]⟩], 9⟩

def essential : Finset ℕ := {0, 1, 2, 3, 4}

lemma flipTests : ∀ i ∈ essential, sensitive 4008373984 i := by
  unfold sensitive
  decide +kernel

lemma witnessBasis : PEqualNP.MetaComplexity.Monotone2 witness := by
  simp [PEqualNP.MetaComplexity.Monotone2, witness]

lemma witnessValues : ∀ x : Fin 5 → Bool, witness.eval (List.ofFn x) =
    Nat.testBit 4008373984 (∑ i : Fin 5, if x i then 2^(i:ℕ) else 0) := by
  decide +kernel

theorem solve : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 4008373984 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 4008373984 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro gates o basis _ computes
  by_cases h : charge gates = 0
  · exact ⟨gates, o, fun g hg => ⟨basisOfZero h g hg, (basis g hg).2⟩, le_rfl, computes⟩
  · have H := totalBound gates (fun g hg => ⟨(by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (basis g hg).1), (basis g hg).2⟩) 5 o
    have B : essential ⊆ needs gates 5 o := fun i hi => mustRead gates o computes (flipTests i hi)
    have C := Finset.card_le_card B
    have E : witness.gates.length ≤ essential.card := by decide +kernel
    refine ⟨witness.gates, witness.output, ?_, by omega, witnessValues⟩
    intro g hg
    exact witnessBasis g hg

end PEqualNP.Outside.L_meta_79661_aux

theorem PEqualNP.Outside.L_meta_79661 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 4008373984 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 4008373984 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_79661_aux.solve
