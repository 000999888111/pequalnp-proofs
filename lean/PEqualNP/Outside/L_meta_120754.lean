import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120754

namespace Support

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def agrees (x y : List Bool) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, x.getD i false = y.getD i false

def gateValue (x : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => x.getD i false)

def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [gateValue x g]

theorem lengthStep (x : List Bool) (g : Gate) :
    (step x g).length = x.length + 1 := by
  simp [step]

theorem stepAt (x : List Bool) (g : Gate) :
    (step x g).getD x.length false = gateValue x g := by
  rw [step, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem stepOther (x : List Bool) (g : Gate) (i : ℕ) (hi : i ≠ x.length) :
    (step x g).getD i false = x.getD i false := by
  by_cases h : i < x.length
  · exact List.getD_append _ _ _ _ h
  · have h1 : x.length ≤ i := by omega
    have h2 : (step x g).length ≤ i := by rw [lengthStep]; omega
    rw [List.getD_eq_default _ _ h2, List.getD_eq_default _ _ h1]

def pull (n : ℕ) (g : Gate) (S : Finset ℕ) : Finset ℕ :=
  if n ∈ S then S.erase n ∪ g.inputs.toFinset else S

theorem pullCard (n : ℕ) (g : Gate) (S : Finset ℕ) :
    (pull n g S).card ≤ S.card + (g.inputs.length - 1) := by
  classical
  unfold pull
  split
  · rename_i h
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨n, h⟩
    have hu := Finset.card_union_le (S.erase n) g.inputs.toFinset
    have hg := List.toFinset_card_le g.inputs
    rw [Finset.card_erase_of_mem h] at hu
    omega
  · omega

theorem pullCorrect (n : ℕ) (g : Gate) (S : Finset ℕ) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n)
    (h : agrees x y (pull n g S)) :
    agrees (step x g) (step y g) S := by
  intro i hi
  by_cases hn : n ∈ S
  · have hU : pull n g S = S.erase n ∪ g.inputs.toFinset := by simp [pull, hn]
    rw [hU] at h
    by_cases he : i = n
    · subst i
      have hv : gateValue x g = gateValue y g := by
        unfold gateValue
        congr 1
        apply List.map_congr_left
        intro j hj
        exact h j (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hj)))
      rw [← hx, stepAt, hx, ← hy, stepAt, hv]
    · rw [stepOther _ _ _ (by simpa [hx] using he), stepOther _ _ _ (by simpa [hy] using he)]
      exact h i (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨he, hi⟩)))
  · have he : i ≠ n := fun e => hn (e ▸ hi)
    have hh : pull n g S = S := by simp [pull, hn]
    rw [hh] at h
    rw [stepOther _ _ _ (by simpa [hx] using he), stepOther _ _ _ (by simpa [hy] using he)]
    exact h i hi

def excess (gs : List Gate) : ℕ :=
  (gs.map fun g => g.inputs.length - 1).sum

theorem foldSupport (gs : List Gate) (n : ℕ) (S : Finset ℕ) :
    ∃ T : Finset ℕ, T.card ≤ S.card + excess gs ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        agrees x y T → agrees (gs.foldl step x) (gs.foldl step y) S := by
  induction gs generalizing n with
  | nil =>
    refine ⟨S, ?_, ?_⟩
    · simp [excess]
    · intro x y hx hy h
      exact h
  | cons g gs ih =>
    obtain ⟨T, hc, ht⟩ := ih (n+1)
    refine ⟨pull n g T, ?_, ?_⟩
    · have hp := pullCard n g T
      simp only [excess, List.map_cons, List.sum_cons] at *
      omega
    · intro x y hx hy h
      exact ht (step x g) (step y g) (by simp [lengthStep,hx]) (by simp [lengthStep,hy])
        (pullCorrect n g T x y hx hy h)

theorem outputSupport (C : Circuit) (n : ℕ) :
    ∃ T : Finset ℕ, T.card ≤ excess C.gates + 1 ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        agrees x y T → C.eval x = C.eval y := by
  obtain ⟨T,hc,ht⟩ := foldSupport C.gates n {C.output}
  refine ⟨T, ?_, ?_⟩
  · simp only [Finset.card_singleton] at hc
    omega
  · intro x y hx hy h
    exact ht x y hx hy h C.output (Finset.mem_singleton_self _)

def Essential (n : ℕ) (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∃ x y : Fin n → Bool, (∀ j : Fin n, j ≠ i → x j = y j) ∧ f x ≠ f y

theorem ofFnAgrees {n : ℕ} (x y : Fin n → Bool) (T : Finset ℕ) (i : Fin n)
    (hi : i.val ∉ T) (h : ∀ j : Fin n, j ≠ i → x j = y j) :
    agrees (List.ofFn x) (List.ofFn y) T := by
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, List.getElem?_ofFn]
  split
  · rename_i hjn
    simp only [hjn, dite_true, Option.getD_some]
    apply h
    intro he
    apply hi
    have heq : j = i.val := congrArg Fin.val he
    simpa [heq] using hj
  · rename_i hjn
    simp [hjn]

theorem essentialBound (C : Circuit) (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hC : ∀ x, C.eval (List.ofFn x) = f x)
    (hE : ∀ i, Essential n f i) : n ≤ excess C.gates + 1 := by
  obtain ⟨T, hc, ht⟩ := outputSupport C n
  have hs : Finset.range n ⊆ T := by
    intro j hj
    by_contra hn
    let i : Fin n := ⟨j, Finset.mem_range.mp hj⟩
    obtain ⟨x, y, hxy, hneq⟩ := hE i
    have ha := ofFnAgrees x y T i hn hxy
    have heq := ht (List.ofFn x) (List.ofFn y) List.length_ofFn List.length_ofFn ha
    rw [hC, hC] at heq
    exact hneq heq
  have hh := Finset.card_le_card hs
  rw [Finset.card_range] at hh
  exact le_trans hh hc

theorem excessLeLength (gs : List Gate)
    (h : ∀ g ∈ gs, g.inputs.length ≤ 2) : excess gs ≤ gs.length := by
  induction gs with
  | nil => simp [excess]
  | cons g gs ih =>
    have hg := h g (List.mem_cons_self)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem g ha))
    simp only [excess, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem fanInTwoLowerBound (n s : ℕ) (f : (Fin n → Bool) → Bool)
    (h : HasCircuitSize n f s) (hE : ∀ i, Essential n f i) : n ≤ s + 1 := by
  obtain ⟨C, hf, hs, hc⟩ := h
  have ha := essentialBound C n f hc hE
  have hb := excessLeLength C.gates (fun g hg => (hf g hg).2)
  change C.gates.length ≤ s at hs
  omega

end Support

namespace NotSupport

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_120754.Support

def normGate (g : Gate) : Gate :=
  match g.op with
  | .not => ⟨.not, g.inputs.take 1⟩
  | _ => g

def notCharge (g : Gate) : ℕ :=
  match g.op with
  | .not => 1
  | _ => 0

def notCount (gs : List Gate) : ℕ :=
  (gs.map notCharge).sum

theorem normStep (x : List Bool) (g : Gate) :
    step x (normGate g) = step x g := by
  cases g with
  | mk op ins =>
    cases op <;> try rfl
    case not =>
      cases ins <;> rfl

theorem foldNorm (gs : List Gate) (x : List Bool) :
    (gs.map normGate).foldl step x = gs.foldl step x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [normStep, ih]

def normCircuit (C : Circuit) : Circuit :=
  ⟨C.gates.map normGate, C.output⟩

theorem normEval (C : Circuit) (x : List Bool) :
    (normCircuit C).eval x = C.eval x := by
  change ((C.gates.map normGate).foldl step x).getD C.output false =
    (C.gates.foldl step x).getD C.output false
  rw [foldNorm]

theorem chargeGate (g : Gate) (h : g.inputs.length ≤ 2) :
    ((normGate g).inputs.length - 1) + notCharge g ≤ 1 := by
  cases g with
  | mk op ins =>
    cases op <;> simp [normGate, notCharge, List.length_take] at * <;> omega

theorem chargedExcess (gs : List Gate)
    (h : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    excess (gs.map normGate) + notCount gs ≤ gs.length := by
  induction gs with
  | nil => simp [excess, notCount]
  | cons g gs ih =>
    have ha := chargeGate g (h g List.mem_cons_self)
    have hb := ih (fun a ha => h a (List.mem_cons_of_mem g ha))
    simp only [excess, notCount, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem essentialWithNotCount (C : Circuit) (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hfan : FanInTwo C)
    (hc : ∀ x, C.eval (List.ofFn x) = f x)
    (he : ∀ i, Essential n f i) :
    n + notCount C.gates ≤ C.size + 1 := by
  have ha := essentialBound (normCircuit C) n f (fun x => (normEval C _).trans (hc x)) he
  have hb := chargedExcess C.gates (fun g hg => (hfan g hg).2)
  change n ≤ excess (C.gates.map normGate) + 1 at ha
  change n + notCount C.gates ≤ C.gates.length + 1
  omega

def below (x y : List Bool) : Prop :=
  ∀ i : ℕ, x.getD i false ≤ y.getD i false

theorem gateMono (x y : List Bool) (g : Gate)
    (hg : g.op = .and ∨ g.op = .or) (h : below x y) :
    gateValue x g ≤ gateValue y g := by
  rw [Bool.le_iff_imp]
  unfold gateValue
  rcases hg with hg | hg
  · rw [hg]
    simp only [GateOp.eval, List.all_eq_true]
    intro hx b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact (Bool.le_iff_imp.mp (h i))
      (hx _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · rw [hg]
    simp only [GateOp.eval, List.any_eq_true]
    rintro ⟨b, hb, hbt⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, Bool.le_iff_imp.mp (h i) hbt⟩

theorem stepMono (x y : List Bool) (g : Gate)
    (hg : g.op = .and ∨ g.op = .or)
    (hl : x.length = y.length) (h : below x y) :
    below (step x g) (step y g) := by
  intro i
  by_cases hi : i = x.length
  · rw [hi, stepAt, hl, stepAt]
    exact gateMono x y g hg h
  · rw [stepOther _ _ _ hi, stepOther _ _ _ (by simpa [← hl] using hi)]
    exact h i

theorem foldLengthEq (gs : List Gate) (x y : List Bool)
    (h : x.length = y.length) :
    (gs.foldl step x).length = (gs.foldl step y).length := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [lengthStep, lengthStep, h]

theorem foldMono (gs : List Gate) (x y : List Bool)
    (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (hl : x.length = y.length) (h : below x y) :
    below (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact fun a ha => hg a (List.mem_cons_of_mem g ha)
    · rw [lengthStep, lengthStep, hl]
    · exact stepMono x y g (hg g List.mem_cons_self) hl h

theorem zeroCharge (gs : List Gate) (hz : notCount gs = 0) :
    ∀ g ∈ gs, g.op ≠ .not := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have h : notCharge g + notCount gs = 0 := by simpa [notCount] using hz
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · intro he
      have ht : notCharge a = 1 := by simp [notCharge, he]
      omega
    · exact ih (by omega) a ha

theorem ofFnBelow {n : ℕ} (x y : Fin n → Bool) (h : ∀ i, x i ≤ y i) :
    below (List.ofFn x) (List.ofFn y) := by
  intro i
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, List.getElem?_ofFn]
  split
  · rename_i hi
    simpa using h ⟨i, hi⟩
  · simp

theorem zeroNotMonotone (C : Circuit) (hfan : FanInTwo C)
    (hz : notCount C.gates = 0) (n : ℕ) (x y : Fin n → Bool)
    (hxy : ∀ i, x i ≤ y i) :
    C.eval (List.ofFn x) ≤ C.eval (List.ofFn y) := by
  have hg : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hm
    have hp := (hfan g hm).1
    have hn := zeroCharge C.gates hz g hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    tauto
  exact foldMono C.gates _ _ hg (by simp) (ofFnBelow x y hxy) C.output

theorem nonmonotoneLowerBound (n s : ℕ) (f : (Fin n → Bool) → Bool)
    (h : HasCircuitSize n f s)
    (he : ∀ i, Essential n f i)
    (hn : ∃ x y : Fin n → Bool, (∀ i, x i ≤ y i) ∧ f x = true ∧ f y = false) :
    n ≤ s := by
  obtain ⟨C, hf, hs, hc⟩ := h
  obtain ⟨x,y,hxy,hx,hy⟩ := hn
  have hpos : 0 < notCount C.gates := by
    by_contra hn
    have hz : notCount C.gates = 0 := by omega
    have hm := zeroNotMonotone C hf hz n x y hxy
    rw [hc, hc, hx, hy] at hm
    exact (by decide : ¬ true ≤ false) hm
  have hb := essentialWithNotCount C n f hf hc he
  omega

end NotSupport

namespace Tight

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_120754.Support PEqualNP.Outside.L_meta_120754.NotSupport

def back : List Gate → ℕ → Finset ℕ → Finset ℕ
  | [], _, S => S
  | g :: gs, n, S => pull n g (back gs (n+1) S)

theorem excessCons (g : Gate) (gs : List Gate) :
    excess (g :: gs) = (g.inputs.length - 1) + excess gs := rfl

theorem countCons (g : Gate) (gs : List Gate) :
    notCount (g :: gs) = notCharge g + notCount gs := rfl

theorem backCard (gs : List Gate) (n : ℕ) (S : Finset ℕ) :
    (back gs n S).card ≤ S.card + excess gs := by
  induction gs generalizing n with
  | nil => simp [back, excess]
  | cons g gs ih =>
    rw [back, excessCons]
    have h := pullCard n g (back gs (n+1) S)
    have h' := ih (n+1)
    omega

theorem backCorrect (gs : List Gate) (n : ℕ) (S : Finset ℕ) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n)
    (h : agrees x y (back gs n S)) :
    agrees (gs.foldl step x) (gs.foldl step y) S := by
  induction gs generalizing n x y with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (n+1) (step x g) (step y g)
      (by rw [lengthStep, hx]) (by rw [lengthStep, hy])
      (pullCorrect n g (back gs (n+1) S) x y hx hy h)

def ordOn (x y : List Bool) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, x.getD i false ≤ y.getD i false

theorem gateEqOn (x y : List Bool) (g : Gate)
    (h : ∀ i ∈ g.inputs, x.getD i false = y.getD i false) :
    gateValue x g = gateValue y g := by
  unfold gateValue
  congr 1
  exact List.map_congr_left h

theorem gateMonoOn (x y : List Bool) (g : Gate)
    (hg : g.op = .and ∨ g.op = .or)
    (h : ∀ i ∈ g.inputs, x.getD i false ≤ y.getD i false) :
    gateValue x g ≤ gateValue y g := by
  rw [Bool.le_iff_imp]
  unfold gateValue
  rcases hg with hg | hg
  · rw [hg]
    simp only [GateOp.eval, List.all_eq_true]
    intro hx b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact (Bool.le_iff_imp.mp (h i hi))
      (hx _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · rw [hg]
    simp only [GateOp.eval, List.any_eq_true]
    rintro ⟨b, hb, hbt⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, Bool.le_iff_imp.mp (h i hi) hbt⟩

theorem stepAtN (x : List Bool) (g : Gate) (n : ℕ) (hx : x.length = n) :
    (step x g).getD n false = gateValue x g := by
  simpa only [hx] using stepAt x g

theorem stepOtherN (x : List Bool) (g : Gate) (n i : ℕ) (hx : x.length = n)
    (hi : i ≠ n) :
    (step x g).getD i false = x.getD i false := by
  exact stepOther x g i (by simpa only [hx] using hi)

theorem pullLeft (n : ℕ) (g : Gate) (S : Finset ℕ) (hn : n ∈ S)
    (i : ℕ) (hi : i ∈ S) (hne : i ≠ n) : i ∈ pull n g S := by
  rw [pull, if_pos hn]
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hne, hi⟩))

theorem pullRight (n : ℕ) (g : Gate) (S : Finset ℕ) (hn : n ∈ S)
    (i : ℕ) (hi : i ∈ g.inputs) : i ∈ pull n g S := by
  rw [pull, if_pos hn]
  exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hi))

theorem pullOrdered (n : ℕ) (g : Gate) (S : Finset ℕ) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n)
    (hg : g.op = .and ∨ g.op = .or) (h : ordOn x y (pull n g S)) :
    ordOn (step x g) (step y g) S := by
  intro i hi
  by_cases he : i = n
  · subst i
    rw [stepAtN x g n hx, stepAtN y g n hy]
    exact gateMonoOn x y g hg (fun j hj => h j (pullRight n g S hi j hj))
  · rw [stepOtherN x g n i hx he, stepOtherN y g n i hy he]
    by_cases hn : n ∈ S
    · exact h i (pullLeft n g S hn i hi he)
    · exact h i (by simpa only [pull, if_neg hn] using hi)

theorem backOrdered (gs : List Gate) (n : ℕ) (S : Finset ℕ) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n)
    (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (h : ordOn x y (back gs n S)) :
    ordOn (gs.foldl step x) (gs.foldl step y) S := by
  induction gs generalizing n x y with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (n+1) (step x g) (step y g)
      (by rw [lengthStep, hx]) (by rw [lengthStep, hy])
      (fun a ha => hg a (List.mem_cons_of_mem g ha))
      (pullOrdered n g (back gs (n+1) S) x y hx hy (hg g List.mem_cons_self) h)

theorem tightLive (n : ℕ) (g : Gate) (S : Finset ℕ)
    (hn : n ∈ S)
    (ht : (pull n g S).card = S.card + (g.inputs.length - 1)) :
    g.inputs ≠ [] ∧ ∀ j ∈ g.inputs, j ∉ S.erase n := by
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨n, hn⟩
  have hsum := Finset.card_union_add_card_inter (S.erase n) g.inputs.toFinset
  have hc := Finset.card_erase_of_mem hn
  have hl := List.toFinset_card_le g.inputs
  rw [pull, if_pos hn] at ht
  have hlen : 0 < g.inputs.length := by omega
  have hz : ((S.erase n) ∩ g.inputs.toFinset).card = 0 := by omega
  have hd := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)
  refine ⟨?_, ?_⟩
  · intro hnil
    simp [hnil] at hlen
  · intro j hj he
    exact (Finset.disjoint_left.mp hd he) (List.mem_toFinset.mpr hj)

def singleUp (x y : List Bool) (S : Finset ℕ) (i : ℕ) : Prop :=
  x.getD i false ≤ y.getD i false ∧
    ∀ j ∈ S, j ≠ i → x.getD j false = y.getD j false

theorem liftSingle (n : ℕ) (g : Gate) (S : Finset ℕ) (i : ℕ)
    (hi : i ∈ S) (hg : g.op = .and ∨ g.op = .or)
    (ht : (pull n g S).card = S.card + (g.inputs.length - 1)) :
    ∃ j ∈ pull n g S, ∀ x y : List Bool, x.length = n → y.length = n →
      singleUp x y (pull n g S) j → singleUp (step x g) (step y g) S i := by
  by_cases hn : n ∈ S
  · obtain ⟨hnil, hd⟩ := tightLive n g S hn ht
    by_cases he : i = n
    · subst i
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil g.inputs hnil
      refine ⟨j, pullRight n g S hn j hj, ?_⟩
      intro x y hx hy h
      constructor
      · rw [stepAtN x g n hx, stepAtN y g n hy]
        apply gateMonoOn x y g hg
        intro a ha
        by_cases haj : a = j
        · simpa only [haj] using h.1
        · exact le_of_eq (h.2 a (pullRight n g S hn a ha) haj)
      · intro a ha han
        rw [stepOtherN x g n a hx han, stepOtherN y g n a hy han]
        apply h.2 a (pullLeft n g S hn a ha han)
        intro haj
        apply hd j hj
        exact Finset.mem_erase.mpr ⟨by simpa only [haj] using han, by simpa only [haj] using ha⟩
    · refine ⟨i, pullLeft n g S hn i hi he, ?_⟩
      intro x y hx hy h
      constructor
      · rw [stepOtherN x g n i hx he, stepOtherN y g n i hy he]
        exact h.1
      · intro a ha hai
        by_cases han : a = n
        · subst a
          rw [stepAtN x g n hx, stepAtN y g n hy]
          apply gateEqOn
          intro j hj
          apply h.2 j (pullRight n g S hn j hj)
          intro hji
          apply hd j hj
          simpa only [hji] using (Finset.mem_erase.mpr ⟨he, hi⟩ : i ∈ S.erase n)
        · rw [stepOtherN x g n a hx han, stepOtherN y g n a hy han]
          exact h.2 a (pullLeft n g S hn a ha han) hai
  · have he : i ≠ n := fun h => hn (h ▸ hi)
    refine ⟨i, by simpa only [pull, if_neg hn] using hi, ?_⟩
    intro x y hx hy h
    constructor
    · rw [stepOtherN x g n i hx he, stepOtherN y g n i hy he]
      exact h.1
    · intro j hj hji
      have hjn : j ≠ n := fun h => hn (h ▸ hj)
      rw [stepOtherN x g n j hx hjn, stepOtherN y g n j hy hjn]
      exact h.2 j (by simpa only [pull, if_neg hn] using hj) hji

theorem flipNot (n : ℕ) (g : Gate) (S : Finset ℕ)
    (hn : n ∈ S) (hg : g.op = .not) (hlen : g.inputs.length ≤ 1)
    (ht : (pull n g S).card = S.card + (g.inputs.length - 1)) :
    ∃ j ∈ pull n g S, ∀ x y : List Bool, x.length = n → y.length = n →
      singleUp x y (pull n g S) j → ordOn (step y g) (step x g) S := by
  obtain ⟨hnil, hd⟩ := tightLive n g S hn ht
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil g.inputs hnil
  have hs : g.inputs = [j] := by
    cases e : g.inputs with
    | nil => exact False.elim (hnil e)
    | cons a t =>
      have htl : t.length + 1 ≤ 1 := by simpa only [e, List.length_cons] using hlen
      have he : t = [] := List.length_eq_zero_iff.mp (by omega)
      have ha : j = a := by simpa only [e, he, List.mem_singleton] using hj
      simp only [e, he, ha]
  refine ⟨j, pullRight n g S hn j hj, ?_⟩
  intro x y hx hy h i hi
  by_cases he : i = n
  · subst i
    rw [stepAtN y g n hy, stepAtN x g n hx]
    simp only [gateValue, hg, hs, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
    exact (by decide : ∀ a b : Bool, a ≤ b → (!b) ≤ (!a)) _ _ h.1
  · rw [stepOtherN y g n i hy he, stepOtherN x g n i hx he]
    apply le_of_eq
    symm
    apply h.2 i (pullLeft n g S hn i hi he)
    intro hij
    exact hd j hj (by simpa only [hij] using (Finset.mem_erase.mpr ⟨he, hi⟩ : i ∈ S.erase n))

def eraseGate (g : Gate) : Gate :=
  match g.op with
  | .not => ⟨.or, []⟩
  | _ => g

theorem eraseGateEq (g : Gate) (h : g.op ≠ .not) : eraseGate g = g := by
  cases g with
  | mk op ins => cases op <;> simp_all [eraseGate]

theorem eraseMapEq (gs : List Gate) (h : notCount gs = 0) :
    gs.map eraseGate = gs := by
  calc
    gs.map eraseGate = gs.map id := List.map_congr_left (fun g hg => eraseGateEq g (zeroCharge gs h g hg))
    _ = gs := List.map_id _

theorem eraseGateAO (g : Gate)
    (hg : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hl : g.inputs.length ≤ 2) :
    ((eraseGate g).op = .and ∨ (eraseGate g).op = .or) ∧
      (eraseGate g).inputs.length ≤ 2 := by
  cases g with
  | mk op ins =>
    cases op <;> simp_all [eraseGate]

theorem allAOOfZero (gs : List Gate)
    (hb : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hz : notCount gs = 0) : ∀ g ∈ gs, g.op = .and ∨ g.op = .or := by
  intro g hg
  rcases hb g hg with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (zeroCharge gs hz g hg h)

def outVal (gs : List Gate) (o : ℕ) (x : List Bool) : Bool :=
  (gs.foldl step x).getD o false

theorem tightEraseOrNegative (gs : List Gate) (n o : ℕ)
    (hb : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hn : ∀ g ∈ gs, g.op = .not → g.inputs.length ≤ 1)
    (hcnt : notCount gs ≤ 1)
    (ht : (back gs n {o}).card = 1 + excess gs) :
    (∀ x : List Bool, x.length = n →
        outVal (gs.map eraseGate) o x = outVal gs o x) ∨
    (∃ i ∈ back gs n {o}, ∀ x y : List Bool, x.length = n → y.length = n →
        singleUp x y (back gs n {o}) i → outVal gs o y ≤ outVal gs o x) := by
  induction gs generalizing n with
  | nil => left; intro x hx; rfl
  | cons g gs ih =>
    let S := back gs (n+1) {o}
    have hbc : S.card ≤ 1 + excess gs := by
      simpa only [Finset.card_singleton] using backCard gs (n+1) {o}
    have hpc := pullCard n g S
    change (pull n g S).card = 1 + excess (g :: gs) at ht
    rw [excessCons] at ht
    have htail : S.card = 1 + excess gs := by omega
    have hpull : (pull n g S).card = S.card + (g.inputs.length - 1) := by omega
    have hbt : ∀ a ∈ gs, a.op = .and ∨ a.op = .or ∨ a.op = .not :=
      fun a ha => hb a (List.mem_cons_of_mem g ha)
    have hnt : ∀ a ∈ gs, a.op = .not → a.inputs.length ≤ 1 :=
      fun a ha => hn a (List.mem_cons_of_mem g ha)
    rw [countCons] at hcnt
    have hct : notCount gs ≤ 1 := by omega
    by_cases hg : g.op = .not
    · have hcz : notCount gs = 0 := by
        have hcg : notCharge g = 1 := by simp [notCharge, hg]
        omega
      have hao := allAOOfZero gs hbt hcz
      by_cases hmem : n ∈ S
      · right
        obtain ⟨j, hj, hflip⟩ := flipNot n g S hmem hg (hn g List.mem_cons_self hg) hpull
        refine ⟨j, hj, ?_⟩
        intro x y hx hy h
        exact backOrdered gs (n+1) {o} (step y g) (step x g)
          (by rw [lengthStep, hy]) (by rw [lengthStep, hx]) hao
          (hflip x y hx hy h) o (Finset.mem_singleton_self _)
      · left
        intro x hx
        rw [List.map_cons, eraseMapEq gs hcz]
        simp only [outVal, List.foldl_cons]
        have heq : agrees (step x (eraseGate g)) (step x g) S := by
          intro i hi
          have hiN : i ≠ n := fun e => hmem (e ▸ hi)
          rw [stepOtherN x (eraseGate g) n i hx hiN, stepOtherN x g n i hx hiN]
        exact backCorrect gs (n+1) {o} (step x (eraseGate g)) (step x g)
          (by rw [lengthStep, hx]) (by rw [lengthStep, hx]) heq o (Finset.mem_singleton_self _)
    · have hao : g.op = .and ∨ g.op = .or := by
        rcases hb g List.mem_cons_self with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hg h)
      rcases ih (n+1) hbt hnt hct htail with he | ⟨i, hi, hanti⟩
      · left
        intro x hx
        rw [List.map_cons, eraseGateEq g hg]
        exact he (step x g) (by rw [lengthStep, hx])
      · right
        obtain ⟨j, hj, hsingle⟩ := liftSingle n g S i hi hao hpull
        refine ⟨j, hj, ?_⟩
        intro x y hx hy h
        exact hanti (step x g) (step y g)
          (by rw [lengthStep, hx]) (by rw [lengthStep, hy]) (hsingle x y hx hy h)

end Tight

namespace TightRemoval

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_120754.Support PEqualNP.Outside.L_meta_120754.NotSupport
open PEqualNP.Outside.L_meta_120754.Tight

theorem normCharge (g : Gate) : notCharge (normGate g) = notCharge g := by
  cases g with
  | mk op ins => cases op <;> rfl

theorem normCount (gs : List Gate) : notCount (gs.map normGate) = notCount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, countCons, normCharge, ih]

theorem normOp (g : Gate) : (normGate g).op = g.op := by
  cases g with
  | mk op ins => cases op <;> rfl

theorem normLen (g : Gate) (h : g.inputs.length ≤ 2) :
    (normGate g).inputs.length ≤ 2 := by
  cases g with
  | mk op ins =>
    cases op <;> simp_all [normGate, List.length_take] <;> omega

theorem normNotLen (g : Gate) (h : (normGate g).op = .not) :
    (normGate g).inputs.length ≤ 1 := by
  cases g with
  | mk op ins =>
    cases op <;> simp_all [normGate, List.length_take]

theorem fanBasis (C : Circuit) (hf : FanInTwo C) :
    ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  intro g hg
  have h := (hf g hg).1
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h

theorem rangeInBack (C : Circuit) (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hc : ∀ x, C.eval (List.ofFn x) = f x)
    (he : ∀ i, Essential n f i) :
    Finset.range n ⊆ back C.gates n {C.output} := by
  intro j hj
  by_contra hn
  let i : Fin n := ⟨j, Finset.mem_range.mp hj⟩
  obtain ⟨x, y, hxy, hneq⟩ := he i
  have ha := ofFnAgrees x y (back C.gates n {C.output}) i hn hxy
  have h := backCorrect C.gates n {C.output} (List.ofFn x) (List.ofFn y)
    List.length_ofFn List.length_ofFn ha C.output (Finset.mem_singleton_self _)
  change C.eval (List.ofFn x) = C.eval (List.ofFn y) at h
  rw [hc, hc] at h
  exact hneq h

theorem singleOfFn {n : ℕ} (x y : Fin n → Bool) (S : Finset ℕ) (i : Fin n)
    (h : x ≤ y) (heq : ∀ j : Fin n, j ≠ i → x j = y j) :
    singleUp (List.ofFn x) (List.ofFn y) S i.val := by
  constructor
  · exact ofFnBelow x y h i.val
  · intro j hj hji
    exact ofFnAgrees x y (S.erase i.val) i (by simp) heq j
      (Finset.mem_erase.mpr ⟨hji,hj⟩)

theorem smallMonotoneRemoval (C : Circuit) (n : ℕ) (f : (Fin n → Bool) → Bool)
    (hfan : FanInTwo C) (hs : C.size ≤ n)
    (hc : ∀ x, C.eval (List.ofFn x) = f x)
    (he : ∀ i, Essential n f i) (hm : Monotone f) :
    ∃ D : Circuit, (∀ g ∈ D.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      D.size ≤ C.size ∧ ∀ x, D.eval (List.ofFn x) = f x := by
  by_cases hz : notCount C.gates = 0
  · refine ⟨C, ?_, le_rfl, hc⟩
    intro g hg
    exact ⟨allAOOfZero C.gates (fanBasis C hfan) hz g hg, (hfan g hg).2⟩
  · have hcharge := essentialWithNotCount C n f hfan hc he
    have hcount : notCount C.gates = 1 := by omega
    let N := normCircuit C
    have hnc : ∀ x, N.eval (List.ofFn x) = f x :=
      fun x => (normEval C _).trans (hc x)
    have hnb : ∀ g ∈ N.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not := by
      intro g hg
      change g ∈ C.gates.map normGate at hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      rw [normOp]
      exact fanBasis C hfan a ha
    have hnl : ∀ g ∈ N.gates, g.inputs.length ≤ 2 := by
      intro g hg
      change g ∈ C.gates.map normGate at hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      exact normLen a (hfan a ha).2
    have hnn : ∀ g ∈ N.gates, g.op = .not → g.inputs.length ≤ 1 := by
      intro g hg
      change g ∈ C.gates.map normGate at hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      exact normNotLen a
    have hnt : notCount N.gates ≤ 1 := by
      change notCount (C.gates.map normGate) ≤ 1
      rw [normCount, hcount]
    let T := back N.gates n {N.output}
    have hsub : Finset.range n ⊆ T := rangeInBack N n f hnc he
    have hlo : n ≤ T.card := by
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    have hup : T.card ≤ 1 + excess N.gates := by
      simpa only [Finset.card_singleton] using backCard N.gates n {N.output}
    have hcap := chargedExcess C.gates (fun g hg => (hfan g hg).2)
    change excess N.gates + notCount C.gates ≤ C.gates.length at hcap
    change C.gates.length ≤ n at hs
    have ht : T.card = 1 + excess N.gates := by omega
    have hcard : T.card ≤ n := by omega
    have hT : Finset.range n = T :=
      Finset.eq_of_subset_of_card_le hsub (by simpa only [Finset.card_range] using hcard)
    rcases tightEraseOrNegative N.gates n N.output hnb hnn hnt ht with hr | ⟨j,hj,ha⟩
    · let D : Circuit := ⟨N.gates.map eraseGate,N.output⟩
      refine ⟨D, ?_, ?_, ?_⟩
      · intro g hg
        change g ∈ N.gates.map eraseGate at hg
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
        exact eraseGateAO a (hnb a ha) (hnl a ha)
      · change (C.gates.map normGate |>.map eraseGate).length ≤ C.gates.length
        simp
      · intro x
        exact (hr (List.ofFn x) List.length_ofFn).trans (hnc x)
    · exfalso
      have hjn : j < n := Finset.mem_range.mp (by simpa only [hT] using hj)
      let i : Fin n := ⟨j,hjn⟩
      have heq : ∀ x y : Fin n → Bool, x i ≤ y i →
          (∀ k : Fin n, k ≠ i → x k = y k) → f x = f y := by
        intro x y hxy hother
        have hle : x ≤ y := by
          intro k
          by_cases hk : k = i
          · simpa only [hk] using hxy
          · exact le_of_eq (hother k hk)
        have hsingle := singleOfFn x y T i hle hother
        have hanti := ha (List.ofFn x) (List.ofFn y) List.length_ofFn List.length_ofFn hsingle
        change N.eval (List.ofFn y) ≤ N.eval (List.ofFn x) at hanti
        rw [hnc, hnc] at hanti
        exact le_antisymm (hm hle) hanti
      obtain ⟨x,y,ho,hne⟩ := he i
      rcases le_total (x i) (y i) with h | h
      · exact hne (heq x y h ho)
      · exact hne (heq y x h (fun k hk => (ho k hk).symm)).symm

theorem smallUpperNoSaving (n : ℕ) (f : (Fin n → Bool) → Bool)
    (he : ∀ i, Essential n f i) (hm : Monotone f)
    (D : Circuit)
    (hd : ∀ g ∈ D.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (hs : D.size ≤ n+1)
    (hc : ∀ x, D.eval (List.ofFn x) = f x)
    (C : Circuit) (hfan : FanInTwo C)
    (hC : ∀ x, C.eval (List.ofFn x) = f x) :
    ∃ E : Circuit, (∀ g ∈ E.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      E.size ≤ C.size ∧ ∀ x, E.eval (List.ofFn x) = f x := by
  by_cases h : C.size ≤ n
  · exact smallMonotoneRemoval C n f hfan h hC he hm
  · exact ⟨D,hd,by omega,hc⟩

end TightRemoval

namespace MaskBoundary

def decode (n : ℕ) (m : ℕ) : Fin n → Bool := fun i => m.testBit i.val

def encode : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, x => 2 * encode n (fun i => x i.succ) + (if x 0 then 1 else 0)

theorem encodeBound (n : ℕ) (x : Fin n → Bool) : encode n x < 2 ^ n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i => x i.succ)
    rw [encode, Nat.two_pow_succ]
    split <;> omega

theorem encodeBit (n : ℕ) (x : Fin n → Bool) (i : Fin n) :
    (encode n x).testBit i.val = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (2 * encode n (fun j => x j.succ) + (if x 0 then 1 else 0)).testBit 0 = x 0
      cases hx : x 0 <;> simp [Nat.testBit_zero]
    · change (2 * encode n (fun j => x j.succ) + (if x 0 then 1 else 0)).testBit j.val.succ = x j.succ
      rw [Nat.testBit_succ]
      have h : (2 * encode n (fun j => x j.succ) + (if x 0 then 1 else 0)) / 2 =
          encode n (fun j => x j.succ) := by
        split <;> omega
      rw [h]
      exact ih (fun j => x j.succ) j

theorem decodeEncode (n : ℕ) (x : Fin n → Bool) :
    decode n (encode n x) = x := by
  funext i
  exact encodeBit n x i

theorem submaskBelow (n a b : ℕ) (h : a &&& b = a) :
    decode n a ≤ decode n b := by
  intro i
  have hb := congrArg (fun m : ℕ => m.testBit i.val) h
  rw [Nat.testBit_land] at hb
  change a.testBit i.val ≤ b.testBit i.val
  cases ha : a.testBit i.val <;> cases hc : b.testBit i.val <;> simp_all

def covers (truth : ℕ → Bool) (pos neg : List ℕ) (m : ℕ) : Bool :=
  if truth m then pos.any (fun a => a &&& m == a)
  else neg.any (fun b => m &&& b == m)

theorem boundarySound (n : ℕ) (f g : (Fin n → Bool) → Bool) (pos neg : List ℕ)
    (mono : Monotone g)
    (hp : ∀ a ∈ pos, g (decode n a) = true)
    (hn : ∀ b ∈ neg, g (decode n b) = false)
    (hcov : ∀ m : Fin (2^n), covers (fun t => f (decode n t)) pos neg m.val = true) :
    ∀ x, g x = f x := by
  intro x
  let m := encode n x
  have hm : decode n m = x := decodeEncode n x
  have h := hcov ⟨m, encodeBound n x⟩
  unfold covers at h
  change (if f (decode n m) then pos.any (fun a => a &&& m == a)
    else neg.any (fun b => m &&& b == m)) = true at h
  rw [hm] at h
  cases hf : f x with
  | true =>
    simp only [hf, ite_true] at h
    obtain ⟨a, ha, hab⟩ := List.any_eq_true.mp h
    have hle := submaskBelow n a m (beq_iff_eq.mp hab)
    rw [hm] at hle
    have hz := mono hle
    rw [hp a ha] at hz
    exact (Bool.le_iff_imp.mp hz) rfl
  | false =>
    simp only [hf] at h
    obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
    have hle := submaskBelow n m b (beq_iff_eq.mp hab)
    rw [hm] at hle
    have hz := mono hle
    rw [hn b hb] at hz
    cases hg : g x
    · rfl
    · rw [hg] at hz
      exact False.elim ((by decide : ¬ true ≤ false) hz)

end MaskBoundary

namespace GraphInstance

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_120754.Support PEqualNP.Outside.L_meta_120754.NotSupport
open PEqualNP.Outside.L_meta_120754.TightRemoval PEqualNP.Outside.L_meta_120754.MaskBoundary

def edges : List ℕ := [0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]

def target (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    (List.ofFn x).getD (edges.getD (2*i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2*i+1) 0) false = true)

theorem targetMono : Monotone target := by
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  intro hx
  unfold target at hx ⊢
  obtain ⟨i,hi,h1,h2⟩ := of_decide_eq_true hx
  apply decide_eq_true
  refine ⟨i,hi,?_,?_⟩
  · exact Bool.le_iff_imp.mp (ofFnBelow x y hxy _) h1
  · exact Bool.le_iff_imp.mp (ofFnBelow x y hxy _) h2

theorem allEssential : ∀ i : Fin 8, Essential 8 target i := by
  intro i
  fin_cases i
  · exact ⟨fun k => (32 : ℕ).testBit k.val, fun k => (33 : ℕ).testBit k.val, by decide, by decide⟩
  · exact ⟨fun k => (32 : ℕ).testBit k.val, fun k => (34 : ℕ).testBit k.val, by decide, by decide⟩
  · exact ⟨fun k => (32 : ℕ).testBit k.val, fun k => (36 : ℕ).testBit k.val, by decide, by decide⟩
  · exact ⟨fun k => (32 : ℕ).testBit k.val, fun k => (40 : ℕ).testBit k.val, by decide, by decide⟩
  · exact ⟨fun k => (32 : ℕ).testBit k.val, fun k => (48 : ℕ).testBit k.val, by decide, by decide⟩
  · exact ⟨fun k => (1 : ℕ).testBit k.val, fun k => (33 : ℕ).testBit k.val, by decide, by decide⟩
  · exact ⟨fun k => (1 : ℕ).testBit k.val, fun k => (65 : ℕ).testBit k.val, by decide, by decide⟩
  · exact ⟨fun k => (1 : ℕ).testBit k.val, fun k => (129 : ℕ).testBit k.val, by decide, by decide⟩

def candidate : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [12, 7]⟩,
    ⟨.or, [14, 15]⟩],16⟩

theorem candidateFan : FanInTwo candidate := by simp [FanInTwo,candidate]
theorem candidateAO : ∀ g ∈ candidate.gates,
    (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by simp [candidate]
theorem candidateSize : candidate.size ≤ 9 := by decide
theorem candidateNoNot : notCount candidate.gates = 0 := by decide

def positive : List ℕ := [33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 160, 192]
def negative : List ℕ := [31, 96, 128]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cover : ∀ m : Fin (2^8),
    covers (fun t => target (decode 8 t)) positive negative m.val = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem positiveCorrect : ∀ a ∈ positive,
    candidate.eval (List.ofFn (decode 8 a)) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem negativeCorrect : ∀ a ∈ negative,
    candidate.eval (List.ofFn (decode 8 a)) = false := by decide

theorem candidateCorrect : ∀ x, candidate.eval (List.ofFn x) = target x := by
  apply boundarySound 8 target (fun x => candidate.eval (List.ofFn x)) positive negative
  · intro x y h
    exact zeroNotMonotone candidate candidateFan candidateNoNot 8 x y h
  · exact positiveCorrect
  · exact negativeCorrect
  · exact cover

end GraphInstance

end PEqualNP.Outside.L_meta_120754

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_120754.TightRemoval PEqualNP.Outside.L_meta_120754.GraphInstance

theorem PEqualNP.Outside.L_meta_120754 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 1, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hfan hone hc
  let C : Circuit := ⟨gates,o⟩
  have hf : FanInTwo C := by
    intro g hg
    refine ⟨?_,(hfan g hg).2⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hfan g hg).1
  have heval : ∀ x, C.eval (List.ofFn x) = target x := hc
  obtain ⟨D,hd,hs,hD⟩ := smallUpperNoSaving 8 target allEssential targetMono
    candidate candidateAO candidateSize candidateCorrect C hf heval
  exact ⟨D.gates,D.output,hd,hs,hD⟩
